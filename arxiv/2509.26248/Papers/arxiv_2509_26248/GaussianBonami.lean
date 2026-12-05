module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katzper Michno, "On Boolean PCSPs with
   Polynomial Threshold Polymorphisms", arXiv:2509.26248, https://arxiv.org/abs/2509.26248.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Probability.Multilinear.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Foundations.BooleanAnalysis.Bonami
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian `L^{2m}` Bonami Hypercontractivity and PSD Quadratic Form Small-Ball Bounds

This module proves two foundational Gaussian inequalities used in the inductive proof of the
multilinear Carbery–Wright theorem, completely under standard Lean axioms:

## Main results

* `integral_multilinearEval_pow_two_mul_le`: Gaussian `L^{2m}` Bonami hypercontractivity for
  multilinear polynomials of degree at most `d`.
* `measureReal_pi_gaussianReal_quadForm_le`: Small-ball upper bound for positive semidefinite
  quadratic forms of independent standard Gaussians (`Pr[Yᵀ M Y ≤ t² · tr(M)] ≤ √e · t`).
-/

public section

namespace Papers.arxiv_2509_26248

open MeasureTheory ProbabilityTheory Cslib.BitString Finset
open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace

/-! ### Part 1: Gaussian Moments and `L^{2m}` Bonami Hypercontractivity -/

private def doubleFactEven : ℕ → ℕ
  | 0 => 1
  | ℓ + 1 => (2 * ℓ + 1) * doubleFactEven ℓ

private theorem integral_pow_gaussianReal_odd (ℓ : ℕ) :
    ∫ x : ℝ, x ^ (2 * ℓ + 1) ∂gaussianReal 0 1 = 0 := by
  have hneg : ∫ x : ℝ, (-x) ^ (2 * ℓ + 1) ∂gaussianReal 0 1 =
      ∫ x : ℝ, x ^ (2 * ℓ + 1) ∂gaussianReal 0 1 := by
    have hmap := gaussianReal_zero_map_neg 1
    have h := integral_map measurable_neg.aemeasurable
      (continuous_pow (2 * ℓ + 1)).aestronglyMeasurable (μ := gaussianReal 0 1)
    rw [hmap] at h
    exact h.symm
  have hodd : (fun x : ℝ ↦ (-x) ^ (2 * ℓ + 1)) = fun x : ℝ ↦ -(x ^ (2 * ℓ + 1)) := by
    funext x
    rw [Odd.neg_pow ⟨ℓ, rfl⟩]
  rw [hodd, integral_neg] at hneg
  linarith

private theorem iteratedDeriv_const_zero_fun : ∀ (k : ℕ) (x : ℝ),
    iteratedDeriv k (fun _ : ℝ ↦ (0 : ℝ)) x = 0
  | 0, _ => by simp
  | k + 1, x => by
    rw [iteratedDeriv_succ']
    have h0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) := by
      funext t; exact deriv_const t 0
    rw [h0]
    exact iteratedDeriv_const_zero_fun k x

private theorem iteratedDeriv_id_at_zero : ∀ k : ℕ, iteratedDeriv k (id : ℝ → ℝ) 0 =
    if k = 1 then 1 else 0
  | 0 => by simp
  | 1 => by simp [iteratedDeriv_one]
  | k + 2 => by
    rw [iteratedDeriv_succ']
    have h1 : deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := by
      funext x; exact (hasDerivAt_id x).deriv
    rw [h1, iteratedDeriv_succ']
    have h2 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ (0 : ℝ) := by
      funext x; exact deriv_const x 1
    rw [h2, iteratedDeriv_const_zero_fun]
    simp

private theorem integral_pow_gaussianReal_even (ℓ : ℕ) :
    ∫ x : ℝ, x ^ (2 * ℓ) ∂gaussianReal 0 1 = (doubleFactEven ℓ : ℝ) := by
  rw [integral_pow_gaussianReal_eq_iteratedDeriv]
  induction ℓ with
  | zero => simp [doubleFactEven]
  | succ k ih =>
    have hg : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) :=
      Real.contDiff_exp.comp ((contDiff_id.pow 2).div_const 2)
    have hdg : deriv (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) =
        (id : ℝ → ℝ) * (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) := by
      funext t
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2)
      simpa [mul_comm] using (h1.exp).deriv
    have hstep : iteratedDeriv (2 * (k + 1)) (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) 0 =
        ((2 * k + 1 : ℕ) : ℝ) * iteratedDeriv (2 * k) (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) 0 := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, iteratedDeriv_succ', hdg]
      rw [iteratedDeriv_mul (contDiff_id.of_le le_top).contDiffAt (hg.of_le le_top).contDiffAt]
      rw [Finset.sum_eq_single 1]
      · simp [iteratedDeriv_id_at_zero, Nat.choose_one_right]
      · intro i _ hi
        simp [iteratedDeriv_id_at_zero, hi]
      · intro h1
        exact absurd (Finset.mem_range.2 (by omega)) h1
    rw [hstep, ih, doubleFactEven]
    push_cast
    ring

private theorem integrable_pow_gaussianReal_local (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hmem : MemLp (id : ℝ → ℝ) (n : ℝ≥0) (gaussianReal 0 1) :=
      memLp_id_gaussianReal (n : ℝ≥0)
    have hnorm := hmem.integrable_norm_pow (by positivity)
    refine hnorm.mono' (continuous_pow n).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    simp [Real.norm_eq_abs]

private theorem expect_fin_prod_signVal {M a : ℕ} (f : Fin a → Fin M) :
    (𝔼 x : Fin M → Bool, ∏ j : Fin a, signVal (x (f j))) =
      if ∀ r : Fin M, Even (Finset.univ.filter fun j : Fin a ↦ f j = r).card then 1 else 0 := by
  have hprod : ∀ x : Fin M → Bool,
      (∏ j : Fin a, signVal (x (f j))) =
        chi ℝ (Finset.univ.filter fun r : Fin M ↦
          Odd (Finset.univ.filter fun j : Fin a ↦ f j = r).card) x := by
    intro x
    rw [chi_eq_prod_signVal]
    have hfiber : (∏ j : Fin a, signVal (x (f j))) =
        ∏ r : Fin M, signVal (x r) ^ (Finset.univ.filter fun j : Fin a ↦ f j = r).card := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := f) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.1 hj).2]]
      rw [Finset.prod_const]
    rw [hfiber, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun r : Fin M ↦ Odd (Finset.univ.filter fun j : Fin a ↦ f j = r).card)]
    have hsq : ∀ b : Bool, signVal b ^ 2 = 1 := fun b ↦ by cases b <;> norm_num [signVal]
    have h1 : (∏ r ∈ Finset.univ.filter (fun r : Fin M ↦
        Odd (Finset.univ.filter fun j : Fin a ↦ f j = r).card),
        signVal (x r) ^ (Finset.univ.filter fun j : Fin a ↦ f j = r).card) =
        ∏ r ∈ Finset.univ.filter (fun r : Fin M ↦
          Odd (Finset.univ.filter fun j : Fin a ↦ f j = r).card), signVal (x r) := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      obtain ⟨k, hk⟩ := (Finset.mem_filter.1 hr).2
      rw [hk, pow_add, pow_mul, hsq, one_pow, one_mul, pow_one]
    have h2 : (∏ r ∈ Finset.univ.filter (fun r : Fin M ↦
        ¬Odd (Finset.univ.filter fun j : Fin a ↦ f j = r).card),
        signVal (x r) ^ (Finset.univ.filter fun j : Fin a ↦ f j = r).card) = 1 := by
      refine Finset.prod_eq_one fun r hr ↦ ?_
      obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.1 (Finset.mem_filter.1 hr).2
      rw [hk, ← two_mul, pow_mul, hsq, one_pow]
    rw [h1, h2, mul_one]
  simp_rw [hprod, expect_chi]
  congr 1
  rw [eq_iff_iff]
  simp only [Finset.filter_eq_empty_iff, Finset.mem_univ, forall_true_left, Nat.not_odd_iff_even]

private theorem descFactorial_succ_eq_mul (N ℓ : ℕ) :
    N.descFactorial (ℓ + 1) = N * (N - 1).descFactorial ℓ := by
  induction ℓ with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ N (m + 1), ih, Nat.descFactorial_succ (N - 1) m]
    have : N - 1 - m = N - (m + 1) := by omega
    rw [this]
    ring

private theorem exactPairings_card : ∀ (ℓ : ℕ) (S : Finset ℕ),
    (Finset.univ.filter fun f : Fin (2 * ℓ) → S ↦
      ∀ r : S, (Finset.univ.filter fun j : Fin (2 * ℓ) ↦ f j = r).card = 0 ∨
        (Finset.univ.filter fun j : Fin (2 * ℓ) ↦ f j = r).card = 2).card =
      doubleFactEven ℓ * S.card.descFactorial ℓ
  | 0, S => by
    have : Unique (Fin 0 → S) := inferInstance
    rw [Finset.filter_true_of_mem (fun _ _ r ↦ Or.inl (by simp)), Finset.card_univ,
      Fintype.card_unique, doubleFactEven, Nat.descFactorial_zero, mul_one]
  | ℓ + 1, S => by
    classical
    let P (m : ℕ) (T : Finset ℕ) := Finset.univ.filter fun f : Fin (2 * m) → T ↦
      ∀ r : T, (Finset.univ.filter fun j : Fin (2 * m) ↦ f j = r).card = 0 ∨
        (Finset.univ.filter fun j : Fin (2 * m) ↦ f j = r).card = 2
    change (P (ℓ + 1) S).card = doubleFactEven (ℓ + 1) * S.card.descFactorial (ℓ + 1)
    have hsplit : (P (ℓ + 1) S).card =
        ∑ r₀ : S, ∑ _j₁ : Fin (2 * ℓ + 1), (P ℓ (S.erase r₀.1)).card := by
      have hbi : (P (ℓ + 1) S).card =
          (Finset.univ.sigma fun r₀ : S ↦
            Finset.univ.sigma fun _j₁ : Fin (2 * ℓ + 1) ↦ P ℓ (S.erase r₀.1)).card := by
        let removeTwo (j₁ : Fin (2 * ℓ + 1)) : Fin (2 * ℓ) ↪ Fin (2 * ℓ + 2) :=
          (Fin.succAboveEmb j₁).trans (Fin.succEmb (2 * ℓ + 1))
        have hrem_ne0 : ∀ j₁ i, removeTwo j₁ i ≠ 0 := fun _ _ ↦ Fin.succ_ne_zero _
        have hrem_nej : ∀ j₁ i, removeTwo j₁ i ≠ j₁.succ := fun j₁ i h ↦
          Fin.succAbove_ne j₁ i (Fin.succ_injective _ h)
        have hrem_mem : ∀ j₁ (k : Fin (2 * ℓ + 2)), k ≠ 0 → k ≠ j₁.succ →
            ∃ i : Fin (2 * ℓ), removeTwo j₁ i = k := by
          intro j₁ k hk0 hkj
          obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.2 hk0
          have hk' : k' ≠ j₁ := fun h ↦ hkj (congrArg Fin.succ h)
          obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hk'
          exact ⟨i, congrArg Fin.succ hi⟩
        have hpartner : ∀ f ∈ P (ℓ + 1) S,
            ∃! j₁ : Fin (2 * ℓ + 1), f j₁.succ = f 0 := by
          intro f hf
          have hcard := (Finset.mem_filter.1 hf).2 (f 0)
          have h0mem : (0 : Fin (2 * ℓ + 2)) ∈ Finset.univ.filter fun j ↦ f j = f 0 := by simp
          have hpos : 0 < (Finset.univ.filter fun j ↦ f j = f 0).card :=
            Finset.card_pos.2 ⟨0, h0mem⟩
          have h2 : (Finset.univ.filter fun j ↦ f j = f 0).card = 2 := by omega
          have herase : ((Finset.univ.filter fun j ↦ f j = f 0).erase 0).card = 1 := by
            rw [Finset.card_erase_of_mem h0mem, h2]
          obtain ⟨k, hk⟩ := Finset.card_eq_one.1 herase
          have hkmem : k ∈ (Finset.univ.filter fun j ↦ f j = f 0).erase 0 := by rw [hk]; simp
          have hk0 : k ≠ 0 := (Finset.mem_erase.1 hkmem).1
          have hfk : f k = f 0 := (Finset.mem_filter.1 (Finset.mem_erase.1 hkmem).2).2
          obtain ⟨j₁, rfl⟩ := Fin.exists_succ_eq.2 hk0
          refine ⟨j₁, hfk, fun j₂ hj₂ ↦ ?_⟩
          have hj2mem : j₂.succ ∈ (Finset.univ.filter fun j ↦ f j = f 0).erase 0 :=
            Finset.mem_erase.2 ⟨Fin.succ_ne_zero _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj₂⟩⟩
          rw [hk, Finset.mem_singleton] at hj2mem
          exact Fin.succ_injective _ hj2mem
        let mkPair (r₀ : S) (j₁ : Fin (2 * ℓ + 1)) (g : Fin (2 * ℓ) → ↥(S.erase r₀.1)) :
            Fin (2 * ℓ + 2) → S := fun k ↦
          if hk0 : k = 0 then r₀
          else if hkj : k = j₁.succ then r₀
          else let i := Classical.choose (hrem_mem j₁ k hk0 hkj)
            ⟨(g i).1, Finset.mem_of_mem_erase (g i).2⟩
        refine (Finset.card_bij (fun t _ ↦ mkPair t.1 t.2.1 t.2.2) ?_ ?_ ?_).symm
        · rintro ⟨r₀, j₁, g⟩ ht
          simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at ht
          have hg := (Finset.mem_filter.1 ht).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun r ↦ ?_⟩
          dsimp only
          by_cases hrr0 : r = r₀
          · subst hrr0
            right
            trans ({0, j₁.succ} : Finset (Fin (2 * ℓ + 2))).card
            · congr 1
              ext k
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton, mkPair]
              by_cases hk0 : k = 0
              · simp [hk0]
              · by_cases hkj : k = j₁.succ
                · simp [hkj]
                · simp only [hk0, hkj, ↓reduceDIte, false_or, iff_false]
                  intro heq
                  exact (Finset.mem_erase.1 (g _).2).1 (congrArg (Subtype.val : ↥S → ℕ) heq)
            · exact Finset.card_pair (Fin.succ_ne_zero j₁).symm
          · have hrne : r.1 ≠ r₀.1 := fun h ↦ hrr0 (Subtype.ext h)
            let r' : ↥(S.erase r₀.1) := ⟨r.1, Finset.mem_erase.2 ⟨hrne, r.2⟩⟩
            have hcard_eq : (Finset.univ.filter fun j : Fin (2 * ℓ + 2) ↦
                mkPair r₀ j₁ g j = r).card =
                (Finset.univ.filter fun i : Fin (2 * ℓ) ↦ g i = r').card := by
              refine (Finset.card_bij (fun i _ ↦ removeTwo j₁ i) ?_ ?_ ?_).symm
              · intro i hi
                have hgi : g i = r' := (Finset.mem_filter.1 hi).2
                refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
                simp only [mkPair, hrem_ne0 j₁ i, hrem_nej j₁ i, ↓reduceDIte]
                have hch : Classical.choose (hrem_mem j₁ (removeTwo j₁ i)
                    (hrem_ne0 j₁ i) (hrem_nej j₁ i)) = i :=
                  (removeTwo j₁).injective (Classical.choose_spec (hrem_mem j₁ (removeTwo j₁ i)
                    (hrem_ne0 j₁ i) (hrem_nej j₁ i)))
                rw [hch]
                exact Subtype.ext
                  (show (g i).1 = r.1 from congrArg (Subtype.val : ↥(S.erase r₀.1) → ℕ) hgi)
              · intro i₁ _ i₂ _ h; exact (removeTwo j₁).injective h
              · intro k hk
                have hfk : mkPair r₀ j₁ g k = r := (Finset.mem_filter.1 hk).2
                have hk0 : k ≠ 0 := by intro h; subst h; simp [mkPair, Ne.symm hrr0] at hfk
                have hkj : k ≠ j₁.succ := by
                  intro h; subst h; simp [mkPair, hk0, Ne.symm hrr0] at hfk
                simp only [mkPair, hk0, hkj, ↓reduceDIte] at hfk
                refine ⟨Classical.choose (hrem_mem j₁ k hk0 hkj),
                  Finset.mem_filter.2 ⟨Finset.mem_univ _,
                    Subtype.ext (show (g _).1 = r'.1 from congrArg (Subtype.val : ↥S → ℕ) hfk)⟩,
                  Classical.choose_spec (hrem_mem j₁ k hk0 hkj)⟩
            rcases hg r' with h0 | h2
            · left; exact (by convert hcard_eq : _ = _).trans h0
            · right; exact (by convert hcard_eq : _ = _).trans h2
        · rintro ⟨r₁, j₁, g₁⟩ _ ⟨r₂, j₂, g₂⟩ _ heq
          dsimp only at heq
          have hr : r₁ = r₂ := by simpa [mkPair] using congrFun heq 0
          subst hr
          have hj : j₁ = j₂ := by
            by_contra hne
            have hval := congrFun heq j₁.succ
            have hne' : j₁.succ ≠ j₂.succ := fun h ↦ hne (Fin.succ_injective _ h)
            simp only [mkPair, Fin.succ_ne_zero, ↓reduceDIte, hne'] at hval
            exact (Finset.mem_erase.1 (g₂ _).2).1 (congrArg (Subtype.val : ↥S → ℕ) hval).symm
          subst hj
          congr 1; congr 1
          funext i
          have hval := congrFun heq (removeTwo j₁ i)
          simp only [mkPair, hrem_ne0 j₁ i, hrem_nej j₁ i, ↓reduceDIte] at hval
          have hch : Classical.choose (hrem_mem j₁ (removeTwo j₁ i)
              (hrem_ne0 j₁ i) (hrem_nej j₁ i)) = i :=
            (removeTwo j₁).injective (Classical.choose_spec (hrem_mem j₁ (removeTwo j₁ i)
              (hrem_ne0 j₁ i) (hrem_nej j₁ i)))
          rw [hch] at hval
          exact Subtype.ext (show (g₁ i).1 = (g₂ i).1 from congrArg (Subtype.val : ↥S → ℕ) hval)
        · intro f hf
          obtain ⟨j₁, hj1_eq, hj1_uniq⟩ := hpartner f hf
          let r₀ := f 0
          have hne_r0 : ∀ i : Fin (2 * ℓ), (f (removeTwo j₁ i)).1 ≠ r₀.1 := by
            intro i h
            have hfeq : f (removeTwo j₁ i) = f 0 := Subtype.ext h
            obtain ⟨k', hk'⟩ := Fin.exists_succ_eq.2 (hrem_ne0 j₁ i)
            rw [← hk'] at hfeq
            have hk'j := hj1_uniq k' hfeq
            rw [hk'j] at hk'
            exact hrem_nej j₁ i hk'.symm
          let g : Fin (2 * ℓ) → ↥(S.erase r₀.1) := fun i ↦
            ⟨(f (removeTwo j₁ i)).1, Finset.mem_erase.2 ⟨hne_r0 i, (f _).2⟩⟩
          refine ⟨⟨r₀, j₁, g⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_univ, true_and]
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun r' ↦ ?_⟩
            let r : S := ⟨r'.1, Finset.mem_of_mem_erase r'.2⟩
            have hrr0 : r ≠ r₀ := fun h ↦ (Finset.mem_erase.1 r'.2).1 (congrArg Subtype.val h)
            have hcard_eq : (Finset.univ.filter fun i : Fin (2 * ℓ) ↦ g i = r').card =
                (Finset.univ.filter fun k : Fin (2 * ℓ + 2) ↦ f k = r).card := by
              refine Finset.card_bij (fun i _ ↦ removeTwo j₁ i) ?_ ?_ ?_
              · intro i hi
                have hgi : g i = r' := (Finset.mem_filter.1 hi).2
                exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
                  Subtype.ext (show (f (removeTwo j₁ i)).1 = r.1 from
                    congrArg (Subtype.val : ↥(S.erase r₀.1) → ℕ) hgi)⟩
              · intro i₁ _ i₂ _ h; exact (removeTwo j₁).injective h
              · intro k hk
                have hfk : f k = r := (Finset.mem_filter.1 hk).2
                have hk0 : k ≠ 0 := by intro h; subst h; exact hrr0 hfk.symm
                have hkj : k ≠ j₁.succ := by
                  intro h; subst h; rw [hj1_eq] at hfk; exact hrr0 hfk.symm
                obtain ⟨i, hi⟩ := hrem_mem j₁ k hk0 hkj
                refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, Subtype.ext ?_⟩, hi⟩
                change (f (removeTwo j₁ i)).1 = r'.1
                rw [hi, hfk]
            rw [hcard_eq]
            exact (Finset.mem_filter.1 hf).2 r
          · funext k
            dsimp only [mkPair]
            by_cases hk0 : k = 0
            · subst hk0; simp [r₀]
            · by_cases hkj : k = j₁.succ
              · subst hkj; simp [hk0, r₀, hj1_eq]
              · simp only [hk0, hkj, ↓reduceDIte, g]
                exact Subtype.ext (congrArg (fun a ↦ (f a).1)
                  (Classical.choose_spec (hrem_mem j₁ k hk0 hkj)))
      rw [hbi, Finset.card_sigma]
      refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
      rw [Finset.card_sigma]
    rw [hsplit]
    have hinner : ∀ r₀ : S, (P ℓ (S.erase r₀.1)).card =
        doubleFactEven ℓ * (S.card - 1).descFactorial ℓ := by
      intro r₀
      have h := exactPairings_card ℓ (S.erase r₀.1)
      rw [Finset.card_erase_of_mem r₀.2] at h
      exact h
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_coe,
      smul_eq_mul]
    rw [doubleFactEven, descFactorial_succ_eq_mul]
    ring

private theorem tendsto_finset_prod_local {α β : Type*} {l : Filter α} {s : Finset β}
    {f : β → α → ℝ} {c : β → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (c i))) :
    Filter.Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (nhds (∏ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem descFactorial_cast_eq_prod (M : ℕ) : ∀ ℓ : ℕ, ℓ ≤ M →
    (M.descFactorial ℓ : ℝ) = ∏ t ∈ Finset.range ℓ, ((M : ℝ) - (t : ℝ))
  | 0, _ => by simp
  | k + 1, hk => by
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul,
      descFactorial_cast_eq_prod M k (by omega), Nat.cast_sub (by omega), mul_comm]

private theorem expect_mul_right {α : Type*} [Fintype α] (f : α → ℝ) (c : ℝ) :
    (𝔼 x : α, f x * c) = (𝔼 x : α, f x) * c := by
  rw [Finset.expect_univ, Finset.expect_univ, ← Finset.sum_mul, smul_mul_assoc]

private theorem expect_mul_left {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    (𝔼 x : α, c * f x) = c * 𝔼 x : α, f x := by
  rw [Finset.expect_univ, Finset.expect_univ, ← Finset.mul_sum, mul_smul_comm]

private theorem expect_sum_finset {α β : Type*} [Fintype α] (s : Finset β) (f : β → α → ℝ) :
    (𝔼 x : α, ∑ i ∈ s, f i x) = ∑ i ∈ s, 𝔼 x : α, f i x := by
  simp only [Finset.expect_univ, Finset.smul_sum]
  rw [Finset.sum_comm]

private theorem tendsto_finset_sum_local {α β : Type*} {l : Filter α} {s : Finset β}
    {f : β → α → ℝ} {c : β → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (c i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_expect_rademacherSum_pow (a : ℕ) :
    Filter.Tendsto
      (fun M : ℕ ↦ 𝔼 x : Fin M → Bool, ((∑ r : Fin M, signVal (x r)) / √(M : ℝ)) ^ a)
      Filter.atTop (nhds (∫ z : ℝ, z ^ a ∂gaussianReal 0 1)) := by
  classical
  have hexp : ∀ M : ℕ, 1 ≤ M →
      (𝔼 x : Fin M → Bool, ((∑ r : Fin M, signVal (x r)) / √(M : ℝ)) ^ a) =
        ((Finset.univ.filter fun f : Fin a → Fin M ↦
          ∀ r : Fin M, Even (Finset.univ.filter fun j : Fin a ↦ f j = r).card).card : ℝ) /
          √(M : ℝ) ^ a := by
    intro M _
    simp_rw [div_pow, div_eq_mul_inv, expect_mul_right]
    congr 1
    simp_rw [Fintype.sum_pow, expect_sum_finset]
    rw [Finset.sum_congr rfl fun f _ ↦ expect_fin_prod_signVal f]
    simp [Finset.sum_boole]
  rcases Nat.even_or_odd a with ⟨ℓ, hℓ⟩ | ⟨ℓ, rfl⟩
  · have ha : a = 2 * ℓ := by omega
    subst ha
    rw [integral_pow_gaussianReal_even]
    have hpow : ∀ M : ℕ, 1 ≤ M → √(M : ℝ) ^ (2 * ℓ) = (M : ℝ) ^ ℓ := fun M _ ↦ by
      rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg M)]
    have hpair_card : ∀ M : ℕ, (Finset.univ.filter fun f : Fin (2 * ℓ) → Fin M ↦
        ∀ r : Fin M, (Finset.univ.filter fun j ↦ f j = r).card = 0 ∨
          (Finset.univ.filter fun j ↦ f j = r).card = 2).card =
        doubleFactEven ℓ * M.descFactorial ℓ := by
      intro M
      let e : Fin M ≃ ↥(Finset.range M) :=
        ⟨fun i ↦ ⟨i.1, Finset.mem_range.2 i.2⟩, fun i ↦ ⟨i.1, Finset.mem_range.1 i.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      have h1 := exactPairings_card ℓ (Finset.range M)
      rw [Finset.card_range] at h1
      rw [← h1]
      refine Finset.card_bij (fun f _ ↦ fun j ↦ e (f j)) ?_ ?_ ?_
      · intro f hf
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun r ↦ ?_⟩
        have heq : (Finset.univ.filter fun j ↦ e (f j) = r) =
            (Finset.univ.filter fun j ↦ f j = e.symm r) := by
          ext j; simp [Equiv.eq_symm_apply]
        rw [heq]
        exact (Finset.mem_filter.1 hf).2 (e.symm r)
      · intro f₁ _ f₂ _ h; funext j; exact e.injective (congrFun h j)
      · intro g hg
        refine ⟨fun j ↦ e.symm (g j), Finset.mem_filter.2 ⟨Finset.mem_univ _, fun r ↦ ?_⟩,
          by funext j; simp⟩
        have heq : (Finset.univ.filter fun j ↦ e.symm (g j) = r) =
            (Finset.univ.filter fun j ↦ g j = e r) := by
          ext j; simp [Equiv.symm_apply_eq]
        rw [heq]
        exact (Finset.mem_filter.1 hg).2 (e r)
    have hlim_main : Filter.Tendsto
        (fun M : ℕ ↦ ((doubleFactEven ℓ * M.descFactorial ℓ : ℕ) : ℝ) / (M : ℝ) ^ ℓ)
        Filter.atTop (nhds (doubleFactEven ℓ : ℝ)) := by
      have hdesc_lim : Filter.Tendsto (fun M : ℕ ↦ (M.descFactorial ℓ : ℝ) / (M : ℝ) ^ ℓ)
          Filter.atTop (nhds 1) := by
        have heq : ∀ᶠ M : ℕ in Filter.atTop,
            (M.descFactorial ℓ : ℝ) / (M : ℝ) ^ ℓ =
              ∏ t ∈ Finset.range ℓ, (1 - (t : ℝ) / (M : ℝ)) := by
          filter_upwards [Filter.eventually_ge_atTop (max ℓ 1)] with M hM
          have hMpos : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          have hprod := descFactorial_cast_eq_prod M ℓ (by omega)
          have hden : (M : ℝ) ^ ℓ = ∏ _t ∈ Finset.range ℓ, (M : ℝ) := by simp
          rw [hprod, hden, ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun t _ ↦ ?_
          rw [sub_div, div_self hMpos]
        rw [Filter.tendsto_congr' heq]
        have hlim := tendsto_finset_prod_local (s := Finset.range ℓ)
          (f := fun t (M : ℕ) ↦ (1 : ℝ) - (t : ℝ) / (M : ℝ)) (c := fun _ ↦ (1 : ℝ)) fun t _ ↦ by
            have hsub : Filter.Tendsto (fun M : ℕ ↦ (1 : ℝ) - (t : ℝ) / (M : ℝ)) Filter.atTop
                (nhds (1 - 0)) :=
              (tendsto_const_nhds (x := (1 : ℝ))).sub
                ((tendsto_const_nhds (x := (t : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
            simpa only [sub_zero] using hsub
        simpa using hlim
      simpa [Nat.cast_mul, mul_div_assoc] using hdesc_lim.const_mul (doubleFactEven ℓ : ℝ)
    have hlim_err : Filter.Tendsto
        (fun M : ℕ ↦ ((ℓ : ℝ) ^ (2 * ℓ)) / (M : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_main
      (by simpa using hlim_main.add hlim_err) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      rw [hexp M hM, hpow M hM]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hle_nat : doubleFactEven ℓ * M.descFactorial ℓ ≤
          (Finset.univ.filter fun f : Fin (2 * ℓ) → Fin M ↦
            ∀ r : Fin M, Even (Finset.univ.filter fun j : Fin (2 * ℓ) ↦ f j = r).card).card := by
        rw [← hpair_card M]
        refine Finset.card_le_card fun f hf ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, fun r ↦ ?_⟩
        rcases (Finset.mem_filter.1 hf).2 r with h0 | h2
        · rw [h0]; exact ⟨0, rfl⟩
        · rw [h2]; exact ⟨1, rfl⟩
      exact_mod_cast hle_nat
    · filter_upwards [Filter.eventually_ge_atTop (max ℓ 1)] with M hM
      rw [hexp M (by omega), hpow M (by omega)]
      let EvenF := Finset.univ.filter fun f : Fin (2 * ℓ) → Fin M ↦
        ∀ r : Fin M, Even (Finset.univ.filter fun j : Fin (2 * ℓ) ↦ f j = r).card
      let PairF := Finset.univ.filter fun f : Fin (2 * ℓ) → Fin M ↦
        ∀ r : Fin M, (Finset.univ.filter fun j ↦ f j = r).card = 0 ∨
          (Finset.univ.filter fun j ↦ f j = r).card = 2
      have hsub : PairF ⊆ EvenF := fun f hf ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, fun r ↦ by
        rcases (Finset.mem_filter.1 hf).2 r with h0 | h2
        · rw [h0]; exact ⟨0, rfl⟩
        · rw [h2]; exact ⟨1, rfl⟩⟩
      have hdiff_le : ((EvenF \ PairF).card : ℝ) ≤ (ℓ : ℝ) ^ (2 * ℓ) * (M : ℝ) ^ (ℓ - 1) := by
        rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
        · have hempty : EvenF \ PairF = ∅ := by ext f; simp [EvenF, PairF]
          simp [hempty]
        · have himg : ∀ f ∈ EvenF \ PairF, (Finset.univ.image f).card ≤ ℓ - 1 := by
            intro f hf
            have hev := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hf).1).2
            have hnp := (Finset.mem_sdiff.1 hf).2
            simp only [PairF, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
              not_or] at hnp
            obtain ⟨r₀, hr0_ne0, hr0_ne2⟩ := hnp
            have hr0_ge4 : 4 ≤ (Finset.univ.filter fun j ↦ f j = r₀).card := by
              obtain ⟨k, hk⟩ := hev r₀; omega
            have hr0_mem : r₀ ∈ Finset.univ.image f := by
              have hpos0 : 0 < (Finset.univ.filter fun j ↦ f j = r₀).card := by omega
              obtain ⟨j, hj⟩ := Finset.card_pos.1 hpos0
              exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, (Finset.mem_filter.1 hj).2⟩
            have hsum_eq : ∑ r ∈ Finset.univ.image f,
                (Finset.univ.filter fun j ↦ f j = r).card = 2 * ℓ := by
              simpa using (Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
                (t := Finset.univ.image f)
                (fun j _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ j))).symm
            have hge2 : ∀ r ∈ (Finset.univ.image f).erase r₀,
                2 ≤ (Finset.univ.filter fun j ↦ f j = r).card := by
              intro r hr
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_erase.1 hr).2
              have hpos : 0 < (Finset.univ.filter fun j' ↦ f j' = f j).card :=
                Finset.card_pos.2 ⟨j, by simp⟩
              obtain ⟨k, hk⟩ := hev (f j); omega
            have hsum_ge : 4 + 2 * ((Finset.univ.image f).card - 1) ≤
                ∑ r ∈ Finset.univ.image f, (Finset.univ.filter fun j ↦ f j = r).card := by
              rw [← Finset.add_sum_erase _ _ hr0_mem]
              have h2 := Finset.sum_le_sum hge2
              rw [Finset.sum_const, Finset.card_erase_of_mem hr0_mem, smul_eq_mul,
                mul_comm] at h2
              omega
            omega
          have hcov : EvenF \ PairF ⊆
              ((Finset.univ : Finset (Fin M)).powersetCard (ℓ - 1)).biUnion
                (fun T ↦ Finset.univ.filter fun f : Fin (2 * ℓ) → Fin M ↦ ∀ j, f j ∈ T) := by
            intro f hf
            obtain ⟨T, hsubT, hcardT⟩ := Finset.exists_superset_card_eq (himg f hf)
              (by simp; omega)
            refine Finset.mem_biUnion.2 ⟨T,
              Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcardT⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j ↦
                hsubT (Finset.mem_image_of_mem f (Finset.mem_univ j))⟩⟩
          have hcard_le : (EvenF \ PairF).card ≤ M.choose (ℓ - 1) * (ℓ - 1) ^ (2 * ℓ) := by
            calc (EvenF \ PairF).card
                ≤ (((Finset.univ : Finset (Fin M)).powersetCard (ℓ - 1)).biUnion
                    (fun T ↦ Finset.univ.filter fun f : Fin (2 * ℓ) → Fin M ↦
                      ∀ j, f j ∈ T)).card := Finset.card_le_card hcov
              _ ≤ ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard (ℓ - 1),
                    (Finset.univ.filter fun f : Fin (2 * ℓ) → Fin M ↦ ∀ j, f j ∈ T).card :=
                  Finset.card_biUnion_le
              _ = ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard (ℓ - 1),
                    (ℓ - 1) ^ (2 * ℓ) := by
                  refine Finset.sum_congr rfl fun T hT ↦ ?_
                  have hTcard := (Finset.mem_powersetCard.1 hT).2
                  have hbij : (Finset.univ.filter fun f : Fin (2 * ℓ) → Fin M ↦
                      ∀ j, f j ∈ T).card = Fintype.card (Fin (2 * ℓ) → T) := by
                    rw [← Finset.card_univ]
                    refine Finset.card_bij (fun f hf j ↦ ⟨f j, (Finset.mem_filter.1 hf).2 j⟩)
                      (fun _ _ ↦ Finset.mem_univ _)
                      (fun f₁ _ f₂ _ h ↦ funext fun j ↦ congrArg Subtype.val (congrFun h j))
                      (fun g _ ↦ ⟨fun j ↦ (g j).1,
                        Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j ↦ (g j).2⟩, rfl⟩)
                  rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hTcard]
              _ = M.choose (ℓ - 1) * (ℓ - 1) ^ (2 * ℓ) := by
                  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
                    Fintype.card_fin, smul_eq_mul]
          have hch : M.choose (ℓ - 1) ≤ M ^ (ℓ - 1) := by
            calc M.choose (ℓ - 1) ≤ M.descFactorial (ℓ - 1) := by
                  rw [Nat.descFactorial_eq_factorial_mul_choose]
                  exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
              _ ≤ M ^ (ℓ - 1) := Nat.descFactorial_le_pow M (ℓ - 1)
          have hle_nat : (EvenF \ PairF).card ≤ ℓ ^ (2 * ℓ) * M ^ (ℓ - 1) := by
            calc (EvenF \ PairF).card ≤ M.choose (ℓ - 1) * (ℓ - 1) ^ (2 * ℓ) := hcard_le
              _ ≤ M ^ (ℓ - 1) * ℓ ^ (2 * ℓ) :=
                  Nat.mul_le_mul hch (Nat.pow_le_pow_left (by omega) _)
              _ = ℓ ^ (2 * ℓ) * M ^ (ℓ - 1) := mul_comm _ _
          exact_mod_cast hle_nat
      have heven_eq : EvenF.card = PairF.card + (EvenF \ PairF).card := by
        rw [Finset.card_sdiff_of_subset hsub]
        have := Finset.card_le_card hsub; omega
      have hcast : (EvenF.card : ℝ) = (PairF.card : ℝ) + ((EvenF \ PairF).card : ℝ) := by
        exact_mod_cast heven_eq
      change (EvenF.card : ℝ) / (M : ℝ) ^ ℓ ≤ _
      rw [hcast, add_div, hpair_card M]
      refine add_le_add (by simp [Nat.cast_mul]) ?_
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (by omega)
      rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
      · have hempty : EvenF \ PairF = ∅ := by ext f; simp [EvenF, PairF]
        simp [hempty]
      · have hpow' : (M : ℝ) ^ ℓ = (M : ℝ) * (M : ℝ) ^ (ℓ - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hℓpos]
        rw [hpow', div_le_div_iff₀ (by positivity) hMpos]
        calc ((EvenF \ PairF).card : ℝ) * (M : ℝ)
            ≤ ((ℓ : ℝ) ^ (2 * ℓ) * (M : ℝ) ^ (ℓ - 1)) * (M : ℝ) :=
              mul_le_mul_of_nonneg_right hdiff_le hMpos.le
          _ = (ℓ : ℝ) ^ (2 * ℓ) * ((M : ℝ) * (M : ℝ) ^ (ℓ - 1)) := by ring
  · rw [integral_pow_gaussianReal_odd]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    rw [hexp M hM]
    have hempty : (Finset.univ.filter fun f : Fin (2 * ℓ + 1) → Fin M ↦
        ∀ r : Fin M, Even (Finset.univ.filter fun j : Fin (2 * ℓ + 1) ↦ f j = r).card) = ∅ := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hev
      have hsum : ∑ r : Fin M, (Finset.univ.filter fun j : Fin (2 * ℓ + 1) ↦ f j = r).card =
          2 * ℓ + 1 := by
        simpa using (Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
          (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
      have hev_sum : Even (∑ r : Fin M,
          (Finset.univ.filter fun j : Fin (2 * ℓ + 1) ↦ f j = r).card) :=
        Finset.even_sum _ fun r _ ↦ hev r
      rw [hsum] at hev_sum
      obtain ⟨k, hk⟩ := hev_sum
      omega
    simp [hempty]

private theorem expect_prod_bool_factor {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (g : ι → (Fin M → Bool) → ℝ) :
    (𝔼 ε : ι × Fin M → Bool, ∏ i : ι, g i (fun r ↦ ε (i, r))) =
      ∏ i : ι, 𝔼 x : Fin M → Bool, g i x := by
  let e : (ι × Fin M → Bool) ≃ (ι → Fin M → Bool) := Equiv.curry ι (Fin M) Bool
  have h1 : (𝔼 ε : ι × Fin M → Bool, ∏ i : ι, g i (fun r ↦ ε (i, r))) =
      𝔼 y : ι → Fin M → Bool, ∏ i : ι, g i (y i) := by
    simp only [Finset.expect_univ]
    rw [Fintype.card_congr e]
    congr 1
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  rw [h1]
  simp only [Finset.expect_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast]
  rw [← Fintype.prod_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    inv_pow, Nat.cast_pow]

private theorem fourierCoeff_finset_sum {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (F : α → (ι → Bool) → ℝ) (U : Finset ι) :
    fourierCoeff (fun x ↦ ∑ a ∈ s, F a x) U = ∑ a ∈ s, fourierCoeff (F a) U := by
  classical
  induction s using Finset.induction with
  | empty => simp [fourierCoeff]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [fourierCoeff_add, ih]

/-- **Gaussian `L^{2m}` Bonami Hypercontractivity** for multilinear polynomials: if `c` has degree
at most `d` and `m ≥ 1`, then
`∫ z, multilinearEval c z ^ (2 * m) ∂γ_n ≤ (2 * m - 1) ^ (d * m) * (∑ S, c S ^ 2) ^ m`. -/
theorem integral_multilinearEval_pow_two_mul_le {ι : Type*} [Fintype ι]
    {d : ℕ} {c : Finset ι → ℝ} (hc : ∀ S : Finset ι, d < S.card → c S = 0)
    (m : ℕ) (hm : 1 ≤ m) :
    ∫ z, multilinearEval c z ^ (2 * m) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
      ((2 * m - 1 : ℕ) : ℝ) ^ (d * m) * (∑ S, c S ^ 2) ^ m := by
  classical
  let radAvg (M : ℕ) (x : Fin M → Bool) : ℝ := (∑ r : Fin M, signVal (x r)) / √(M : ℝ)
  let FM (M : ℕ) (ε : ι × Fin M → Bool) : ℝ :=
    multilinearEval c (fun i ↦ radAvg M (fun r ↦ ε (i, r)))
  have hdeg : ∀ M : ℕ, 1 ≤ M → ∀ U : Finset (ι × Fin M),
      d < U.card → fourierCoeff (FM M) U = 0 := by
    intro M _ U hU
    have hexpand : FM M = fun ε ↦ ∑ S : Finset ι, (c S * (1 / √(M : ℝ) ^ S.card)) *
        ∑ φ : S → Fin M, chi ℝ (S.attach.image fun i ↦ (i.1, φ i)) ε := by
      funext ε
      rw [show FM M ε = multilinearEval c (fun i ↦ radAvg M (fun r ↦ ε (i, r))) from rfl,
        multilinearEval_def]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      simp only [radAvg, div_eq_mul_inv]
      rw [Finset.prod_mul_distrib, Finset.prod_const, inv_pow, ← one_div, one_mul]
      have hrearr :
          c S * ((∏ i ∈ S, ∑ r : Fin M, signVal (ε (i, r))) * (1 / √(M : ℝ) ^ S.card)) =
          (c S * (1 / √(M : ℝ) ^ S.card)) * ∏ i ∈ S, ∑ r : Fin M, signVal (ε (i, r)) := by ring
      rw [hrearr]
      refine congrArg ((c S * (1 / √(M : ℝ) ^ S.card)) * ·) ?_
      rw [Finset.prod_sum]
      refine Finset.sum_bij (fun (φ : ∀ i ∈ S, Fin M) _ ↦ fun i : S ↦ φ i.1 i.2)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun φ₁ _ φ₂ _ h ↦ by funext i hi; exact congrFun h ⟨i, hi⟩)
        (fun ψ _ ↦ ⟨fun i hi ↦ ψ ⟨i, hi⟩, Finset.mem_pi.2 fun _ _ ↦ Finset.mem_univ _, rfl⟩)
        fun φ _ ↦ ?_
      rw [chi_eq_prod_signVal, Finset.prod_image]
      intro a _ b _ hab; exact Subtype.ext (congrArg Prod.fst hab)
    rw [hexpand, fourierCoeff_finset_sum]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    rw [fourierCoeff_const_mul]
    by_cases hS : d < S.card
    · simp [hc S hS]
    · simp only [mul_eq_zero]
      right
      rw [fourierCoeff_finset_sum]
      refine Finset.sum_eq_zero fun φ _ ↦ ?_
      rw [fourierCoeff_chi]
      have hcard_le : (S.attach.image fun i ↦ (i.1, φ i)).card ≤ d := by
        calc (S.attach.image fun i ↦ (i.1, φ i)).card ≤ S.attach.card := Finset.card_image_le
          _ = S.card := Finset.card_attach
          _ ≤ d := not_lt.1 hS
      have hne : S.attach.image (fun i ↦ (i.1, φ i)) ≠ U := by
        intro heq; rw [heq] at hcard_le; omega
      simp [hne]
  have hL2 : ∀ M : ℕ, 1 ≤ M → (𝔼 ε : ι × Fin M → Bool, FM M ε ^ 2) = ∑ S, c S ^ 2 := by
    intro M hM
    have hMpos : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hrad1 : (𝔼 x : Fin M → Bool, radAvg M x) = 0 := by
      simp only [radAvg, div_eq_mul_inv, expect_mul_right, expect_sum_finset]
      have h0 : ∀ r : Fin M, (𝔼 x : Fin M → Bool, signVal (x r)) = 0 := fun r ↦ by
        simpa [chi_singleton] using expect_chi (ι := Fin M) ({r} : Finset (Fin M))
      simp [h0]
    have hrad2 : (𝔼 x : Fin M → Bool, radAvg M x ^ 2) = 1 := by
      have hsq : ∀ x : Fin M → Bool,
          radAvg M x ^ 2 = ((∑ r : Fin M, signVal (x r)) ^ 2) / (M : ℝ) := fun x ↦ by
        simp only [radAvg, div_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
      simp_rw [hsq, div_eq_mul_inv, expect_mul_right, sq, Finset.sum_mul, Finset.mul_sum,
        expect_sum_finset]
      have hpair : ∀ r₁ r₂ : Fin M,
          (𝔼 x : Fin M → Bool, signVal (x r₁) * signVal (x r₂)) = if r₁ = r₂ then 1 else 0 := by
        intro r₁ r₂
        by_cases h : r₁ = r₂
        · subst h
          have h1 : ∀ x : Fin M → Bool, signVal (x r₁) * signVal (x r₁) = 1 := fun x ↦ by
            cases x r₁ <;> norm_num [signVal]
          simp [h1]
        · have heq : (fun x : Fin M → Bool ↦ signVal (x r₁) * signVal (x r₂)) =
              chi ℝ {r₁, r₂} := by
            funext x; rw [chi_eq_prod_signVal, Finset.prod_pair h]
          rw [heq, expect_chi]
          simp [h]
      simp_rw [hpair, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hMpos]
    have hsq_exp : ∀ ε : ι × Fin M → Bool,
        FM M ε ^ 2 = ∑ S : Finset ι, ∑ T : Finset ι,
          (c S * c T) * ∏ i : ι,
            ((if i ∈ S then radAvg M (fun r ↦ ε (i, r)) else 1) *
             (if i ∈ T then radAvg M (fun r ↦ ε (i, r)) else 1)) := by
      intro ε
      simp only [FM, multilinearEval_def, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
      rw [Finset.prod_mul_distrib]
      have hS : (∏ i ∈ S, radAvg M fun r ↦ ε (i, r)) =
          ∏ i : ι, if i ∈ S then radAvg M (fun r ↦ ε (i, r)) else 1 := by
        simp [Finset.prod_ite_mem]
      have hT : (∏ i ∈ T, radAvg M fun r ↦ ε (i, r)) =
          ∏ i : ι, if i ∈ T then radAvg M (fun r ↦ ε (i, r)) else 1 := by
        simp [Finset.prod_ite_mem]
      rw [hS, hT]; ring
    simp_rw [hsq_exp, expect_sum_finset, expect_mul_left]
    have hfac : ∀ S T : Finset ι,
        (𝔼 ε : ι × Fin M → Bool, ∏ i : ι,
          ((if i ∈ S then radAvg M (fun r ↦ ε (i, r)) else 1) *
           (if i ∈ T then radAvg M (fun r ↦ ε (i, r)) else 1))) =
        ∏ i : ι, 𝔼 x : Fin M → Bool,
          (if i ∈ S then radAvg M x else 1) * (if i ∈ T then radAvg M x else 1) :=
      fun S T ↦ expect_prod_bool_factor fun i x ↦
        (if i ∈ S then radAvg M x else 1) * (if i ∈ T then radAvg M x else 1)
    simp_rw [hfac]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_eq_single S]
    · have hprod1 : (∏ i : ι, 𝔼 x : Fin M → Bool,
          (if i ∈ S then radAvg M x else 1) * (if i ∈ S then radAvg M x else 1)) = 1 := by
        refine Finset.prod_eq_one fun i _ ↦ ?_
        by_cases hi : i ∈ S
        · simp [hi, ← sq, hrad2]
        · simp [hi]
      rw [hprod1, mul_one, sq]
    · intro T _ hTS
      have hne : ∃ i : ι, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
        by_contra hall
        push Not at hall
        exact hTS (Finset.ext fun i ↦ ⟨fun h ↦ by_contra fun h' ↦ (hall i).2 h' h, (hall i).1⟩)
      obtain ⟨i₀, hi₀⟩ := hne
      have hzero : (𝔼 x : Fin M → Bool,
          (if i₀ ∈ S then radAvg M x else 1) * (if i₀ ∈ T then radAvg M x else 1)) = 0 := by
        rcases hi₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hrad1]
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hzero, mul_zero]
    · intro hS; exact absurd (Finset.mem_univ S) hS
  have hbonami : ∀ M : ℕ, 1 ≤ M →
      (𝔼 ε : ι × Fin M → Bool, FM M ε ^ (2 * m)) ≤
        ((2 * m - 1 : ℕ) : ℝ) ^ (d * m) * (∑ S, c S ^ 2) ^ m := by
    intro M hM
    have hq2 : (2 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * m)
    have hlp := lpNorm_le_sqrt_pow_mul_lpNorm_two_of_fourierCoeff_eq_zero hq2 (hdeg M hM)
    have hpow := pow_le_pow_left₀ (Cslib.lpNorm_nonneg _ _) hlp (2 * m)
    have hsub : (((2 * m : ℕ) : ℝ) - 1) = ((2 * m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hc_pow : (√(((2 * m : ℕ) : ℝ) - 1) ^ d) ^ (2 * m) =
        ((2 * m - 1 : ℕ) : ℝ) ^ (d * m) := by
      rw [hsub, ← pow_mul, show d * (2 * m) = 2 * (d * m) by ring, pow_mul,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    have h2_pow : (Cslib.lpNorm 2 (FM M)) ^ (2 * m) = (∑ S, c S ^ 2) ^ m := by
      rw [pow_mul, Cslib.lpNorm_two_sq, hL2 M hM]
    rw [mul_pow, hc_pow, h2_pow] at hpow
    have hlhs : (Cslib.lpNorm ((2 * m : ℕ) : ℝ) (FM M)) ^ (2 * m) =
        𝔼 ε : ι × Fin M → Bool, FM M ε ^ (2 * m) := by
      rw [← Real.rpow_natCast, Cslib.lpNorm_rpow (by positivity)]
      refine Finset.expect_congr rfl fun ε _ ↦ ?_
      rw [Real.rpow_natCast, Even.pow_abs (even_two_mul m)]
    rwa [hlhs] at hpow
  have htend : Filter.Tendsto (fun M : ℕ ↦ 𝔼 ε : ι × Fin M → Bool, FM M ε ^ (2 * m))
      Filter.atTop
      (nhds (∫ z, multilinearEval c z ^ (2 * m) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1))) := by
    have hF_expand : ∀ (z : ι → ℝ),
        multilinearEval c z ^ (2 * m) =
          ∑ f : Fin (2 * m) → Finset ι, (∏ j : Fin (2 * m), c (f j)) *
            ∏ i : ι, z i ^ (Finset.univ.filter fun j : Fin (2 * m) ↦ i ∈ f j).card := by
      intro z
      rw [multilinearEval_def, Fintype.sum_pow]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      have hswap : (∏ j : Fin (2 * m), ∏ i ∈ f j, z i) =
          ∏ j : Fin (2 * m), ∏ i : ι, if i ∈ f j then z i else 1 := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp [Finset.prod_ite_mem]
      rw [hswap, Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hG_int : (∫ z, multilinearEval c z ^ (2 * m)
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) =
        ∑ f : Fin (2 * m) → Finset ι, (∏ j : Fin (2 * m), c (f j)) *
          ∏ i : ι, ∫ x : ℝ, x ^ (Finset.univ.filter fun j ↦ i ∈ f j).card ∂gaussianReal 0 1 := by
      simp_rw [hF_expand]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [integral_const_mul,
          integral_fintype_prod_eq_prod
            (f := fun i (x : ℝ) ↦ x ^ (Finset.univ.filter fun j ↦ i ∈ f j).card)]
      · intro f _
        refine Integrable.const_mul ?_ _
        exact Integrable.fintype_prod fun i ↦ integrable_pow_gaussianReal_local _
    have hR_exp : ∀ M : ℕ, (𝔼 ε : ι × Fin M → Bool, FM M ε ^ (2 * m)) =
        ∑ f : Fin (2 * m) → Finset ι, (∏ j : Fin (2 * m), c (f j)) *
          ∏ i : ι, 𝔼 x : Fin M → Bool,
            radAvg M x ^ (Finset.univ.filter fun j ↦ i ∈ f j).card := by
      intro M
      simp_rw [FM, hF_expand, expect_sum_finset, expect_mul_left]
      refine Finset.sum_congr rfl fun f _ ↦ congrArg _ (expect_prod_bool_factor
        fun i x ↦ radAvg M x ^ (Finset.univ.filter fun j ↦ i ∈ f j).card)
    rw [hG_int]
    simp_rw [hR_exp]
    refine tendsto_finset_sum_local fun f _ ↦ ?_
    refine (tendsto_finset_prod_local fun i _ ↦ tendsto_expect_rademacherSum_pow _).const_mul _
  exact le_of_tendsto htend (Filter.eventually_atTop.2 ⟨1, hbonami⟩)

/-! ### Part 2: PSD Quadratic Form Laplace Transform & Small-Ball Bound -/

private theorem integral_exp_neg_mul_sq_gaussianReal {a : ℝ} (ha : 0 ≤ a) :
    ∫ x : ℝ, Real.exp (-a * x ^ 2) ∂gaussianReal 0 1 = 1 / √(1 + 2 * a) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have hrew : (fun x : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * Real.exp (-a * x ^ 2)) =
      fun x : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 + a) * x ^ 2) := by
    funext x
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hrew, integral_const_mul, integral_gaussian (1 / 2 + a)]
  have h1a : 0 < 1 + 2 * a := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [show Real.pi / (1 / 2 + a) = (2 * Real.pi) / (1 + 2 * a) by field_simp,
    Real.sqrt_div (by positivity), ← mul_div_assoc,
    inv_mul_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne']

private theorem one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) {u : ι → ℝ}
    (hu : ∀ i ∈ s, 0 ≤ u i) :
    1 + ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 + u i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hua : 0 ≤ u a := hu a (Finset.mem_insert_self a s)
    have hsum : 0 ≤ ∑ i ∈ s, u i :=
      Finset.sum_nonneg fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    have ihs := ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- **PSD Quadratic Form Small-Ball Bound**: for any real positive semidefinite matrix `M` with
positive trace and any `t > 0`,
`Pr_{Y ~ N(0, I)}[Yᵀ M Y ≤ t² · tr(M)] ≤ √e · t`. -/
theorem measureReal_pi_gaussianReal_quadForm_le {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (hTr : 0 < M.trace) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).real
      {y : ι → ℝ | y ⬝ᵥ (M *ᵥ y) ≤ t ^ 2 * M.trace} ≤ √(Real.exp 1) * t := by
  classical
  let γ := Measure.pi (fun _ : ι ↦ gaussianReal 0 1)
  let b := hM.1.eigenvectorBasis
  let lam := hM.1.eigenvalues
  have hlam_nn : ∀ i, 0 ≤ lam i := hM.eigenvalues_nonneg
  have hlam_sum : ∑ i, lam i = M.trace := by simpa using hM.1.trace_eq_sum_eigenvalues.symm
  let s : ℝ := 1 / (2 * t ^ 2 * M.trace)
  have hs : 0 < s := by positivity
  have hquad_diag : ∀ x : ι → ℝ,
      (∑ i, x i • b i).ofLp ⬝ᵥ (M *ᵥ (∑ i, x i • b i).ofLp) = ∑ i, lam i * x i ^ 2 := by
    intro x
    have hofLp : (∑ i, x i • b i).ofLp = ∑ i, x i • (b i).ofLp := by
      simp [WithLp.ofLp_sum, WithLp.ofLp_smul]
    rw [hofLp, Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul]
    have heig : ∀ i, M *ᵥ (b i).ofLp = lam i • (b i).ofLp := hM.1.mulVec_eigenvectorBasis
    simp_rw [heig, smul_smul, dotProduct_sum, sum_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · have hinner : (b i).ofLp ⬝ᵥ (b i).ofLp = 1 := by
        have h1 : inner ℝ (b i) (b i) = 1 := by
          rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
        exact h1
      rw [hinner]; ring
    · intro j _ hji
      have hinner : (b j).ofLp ⬝ᵥ (b i).ofLp = 0 := by
        have h0 : inner ℝ (b i) (b j) = 0 := b.orthonormal.2 (Ne.symm hji)
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h0
        exact h0
      rw [hinner, mul_zero, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hlaplace : ∫ y : ι → ℝ, Real.exp (-s * (y ⬝ᵥ (M *ᵥ y))) ∂γ =
      ∏ i : ι, 1 / √(1 + 2 * (s * lam i)) := by
    let φ : EuclideanSpace ℝ ι → ℝ := fun v ↦ Real.exp (-s * (v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)))
    have hφ_cont : Continuous φ := by
      have h1 : Continuous fun v : EuclideanSpace ℝ ι ↦ v.ofLp :=
        (EuclideanSpace.equiv ι ℝ).continuous
      have h2 : Continuous fun v : EuclideanSpace ℝ ι ↦ v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
        simp only [dotProduct, Matrix.mulVec]; fun_prop
      exact Real.continuous_exp.comp (continuous_const.mul h2)
    have htoLp := measurePreserving_toLp_pi_gaussianReal ι
    have hmap1 : ∫ y : ι → ℝ, Real.exp (-s * (y ⬝ᵥ (M *ᵥ y))) ∂γ =
        ∫ v : EuclideanSpace ℝ ι, φ v ∂stdGaussian (EuclideanSpace ℝ ι) := by
      rw [← htoLp.map_eq, integral_map htoLp.measurable.aemeasurable hφ_cont.aestronglyMeasurable]
    have hbas := stdGaussian_eq_map_pi_orthonormalBasis b
    have hmeas_b : Measurable fun x : ι → ℝ ↦ ∑ i, x i • b i := by fun_prop
    rw [hmap1, hbas, integral_map hmeas_b.aemeasurable hφ_cont.aestronglyMeasurable]
    have hprod_eq : (fun x : ι → ℝ ↦ φ (∑ i, x i • b i)) =
        fun x : ι → ℝ ↦ ∏ i : ι, Real.exp (-(s * lam i) * x i ^ 2) := by
      funext x
      dsimp only [φ]
      rw [hquad_diag x, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 1; ring
    rw [hprod_eq, integral_fintype_prod_eq_prod (f := fun i u ↦ Real.exp (-(s * lam i) * u ^ 2))]
    refine Finset.prod_congr rfl fun i _ ↦
      integral_exp_neg_mul_sq_gaussianReal (mul_nonneg hs.le (hlam_nn i))
  have hlaplace_le : ∫ y : ι → ℝ, Real.exp (-s * (y ⬝ᵥ (M *ᵥ y))) ∂γ ≤ t := by
    rw [hlaplace]
    have hprod_ge : 1 / t ^ 2 ≤ ∏ i : ι, (1 + 2 * (s * lam i)) := by
      have h1 := one_add_sum_le_prod_one_add Finset.univ (u := fun i ↦ 2 * (s * lam i))
        (fun i _ ↦ by have := hlam_nn i; positivity)
      have hsum : ∑ i : ι, 2 * (s * lam i) = 1 / t ^ 2 := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hlam_sum]
        dsimp only [s]
        field_simp [ht.ne', hTr.ne']
      linarith
    have hsqrt_prod : ∏ i : ι, √(1 + 2 * (s * lam i)) = √(∏ i : ι, (1 + 2 * (s * lam i))) := by
      rw [← Real.sqrt_prod _ fun i _ ↦ by have := hlam_nn i; positivity]
    rw [Finset.prod_div_distrib, Finset.prod_const_one, hsqrt_prod]
    have hsqrt_ge : 1 / t ≤ √(∏ i : ι, (1 + 2 * (s * lam i))) := by
      have hsq : √(1 / t ^ 2) = 1 / t := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq ht.le]
      rw [← hsq]
      exact Real.sqrt_le_sqrt hprod_ge
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hsqrt_ge)]
    have := mul_le_mul_of_nonneg_left hsqrt_ge ht.le
    rw [mul_one_div_cancel ht.ne'] at this
    exact this
  let f (y : ι → ℝ) : ℝ := Real.exp (-s * (y ⬝ᵥ (M *ᵥ y)))
  have hf_cont : Continuous f := by
    have h2 : Continuous fun y : ι → ℝ ↦ y ⬝ᵥ (M *ᵥ y) := by
      simp only [dotProduct, Matrix.mulVec]; fun_prop
    exact Real.continuous_exp.comp (continuous_const.mul h2)
  have hf_int : Integrable f γ := by
    refine Integrable.of_bound hf_cont.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hnn : 0 ≤ y ⬝ᵥ (M *ᵥ y) := by
      simpa using hM.dotProduct_mulVec_nonneg y
    exact Real.exp_le_one_iff.2 (by nlinarith)
  have hsub : {y : ι → ℝ | y ⬝ᵥ (M *ᵥ y) ≤ t ^ 2 * M.trace} ⊆
      {y : ι → ℝ | Real.exp (-(1 / 2)) ≤ f y} := by
    intro y hy
    change Real.exp (-(1 / 2)) ≤ Real.exp (-s * (y ⬝ᵥ (M *ᵥ y)))
    refine Real.exp_le_exp.2 ?_
    have : s * (y ⬝ᵥ (M *ᵥ y)) ≤ s * (t ^ 2 * M.trace) := mul_le_mul_of_nonneg_left hy hs.le
    have hsval : s * (t ^ 2 * M.trace) = 1 / 2 := by
      dsimp only [s]; field_simp [ht.ne', hTr.ne']
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun y ↦ (Real.exp_pos _).le)
    hf_int (Real.exp (-(1 / 2)))
  have hmeas_le : γ.real {y : ι → ℝ | y ⬝ᵥ (M *ᵥ y) ≤ t ^ 2 * M.trace} ≤
      γ.real {y : ι → ℝ | Real.exp (-(1 / 2)) ≤ f y} :=
    measureReal_mono hsub
  have hexp_pos : 0 < Real.exp (-(1 / 2)) := Real.exp_pos _
  have hinv : (Real.exp (-(1 / 2)))⁻¹ = √(Real.exp 1) := by
    rw [← Real.exp_neg, neg_neg, Real.sqrt_eq_rpow, ← Real.exp_mul, one_mul]
  calc γ.real {y : ι → ℝ | y ⬝ᵥ (M *ᵥ y) ≤ t ^ 2 * M.trace}
      ≤ γ.real {y : ι → ℝ | Real.exp (-(1 / 2)) ≤ f y} := hmeas_le
    _ ≤ (Real.exp (-(1 / 2)))⁻¹ * ∫ y, f y ∂γ := by
        rw [inv_mul_eq_div, le_div_iff₀' hexp_pos]; exact hmarkov
    _ = √(Real.exp 1) * ∫ y, f y ∂γ := by rw [hinv]
    _ ≤ √(Real.exp 1) * t := mul_le_mul_of_nonneg_left hlaplace_le (Real.sqrt_nonneg _)

end Papers.arxiv_2509_26248
