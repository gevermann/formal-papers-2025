module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Khalfaoui-Hassani, Stefan
   Kesselheim, "Polynomial, trigonometric, and tropical activations", arXiv:2502.01247 (v3),
   https://arxiv.org/abs/2502.01247v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2502_01247.Basic
public import TauCeti.Analysis.Convex.Conjugate
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Tropical Activation Function, Convex Conjugation, and ReLU Limit

This module formalizes Section 3.4 ("Variance Preserving Initialization for the Tropical
Activation Function"), Appendix E ("Proof of Theorem `thm:tropical`"), and Appendix H
("Rational Tropical Activation") of *Polynomial, trigonometric, and tropical activations*
(`arXiv:2502.01247v3`).

## Main definitions

* `Papers.arxiv_2502_01247.tropicalPolynomial`: univariate max-tropical polynomial
  `x ↦ max_{0 ≤ k ≤ n} (a k + k * x)`.
* `Papers.arxiv_2502_01247.tropicalRealPolynomial`: univariate max-tropical polynomial with
  finite real exponents `s : Finset ℝ`, `x ↦ max_{r ∈ s} (a r + r * x)`.
* `Papers.arxiv_2502_01247.tropicalCoeffFun`: extended-real coefficient function equal to
  `-a k` at integers `k ∈ {0, ..., n}` and `⊤` elsewhere.
* `Papers.arxiv_2502_01247.scaledTropicalActivation`: scaled tropical activation
  `x ↦ (√2 / n) * max_{0 ≤ k ≤ n} (a k + k * x)`.
* `Papers.arxiv_2502_01247.tropicalQuot` and
  `Papers.arxiv_2502_01247.tropicalRational`: tropical quotient `x - y` and tropical rational
  activation `F₁ x - F₂ x`.

## Main results

* `Papers.arxiv_2502_01247.maxTropical_add_eq`, `minTropical_add_eq`, `maxTropical_mul_eq`,
  `maxTropical_pow_eq`, `maxTropical_zero_eq_bot`, `minTropical_zero_eq_top`,
  `max_withTop_top_ne_zero`: max- and min-tropical semiring identities (documenting that
  `MaxTropical (WithBot ℝ)` has additive identity `⊥ = -∞`, not `+∞`).
* `Papers.arxiv_2502_01247.convexOn_tropicalRealPolynomial`,
  `Papers.arxiv_2502_01247.continuous_tropicalRealPolynomial`, and
  `Papers.arxiv_2502_01247.tropicalPolynomial_eq_tropicalRealPolynomial`: convexity, continuity,
  and embedding of natural-exponent tropical polynomials into real-exponent ones.
* `Papers.arxiv_2502_01247.fenchelConjugate_tropicalCoeffFun`: Legendre–Fenchel conjugate of
  `tropicalCoeffFun` equals `tropicalPolynomial`.
* `Papers.arxiv_2502_01247.scaledTropicalActivation_ones_eq` and
  `Papers.arxiv_2502_01247.tendsto_scaledTropicalActivation_ones`: with `a_k = 1`, the scaled
  tropical activation satisfies `F_n(x) = √2 * relu x + √2 / n → √2 * relu x`.
* `Papers.arxiv_2502_01247.tendsto_forwardGain_scaledTropicalActivation_ones` and
  `Papers.arxiv_2502_01247.backwardGain_scaledTropicalActivation_ones`: unitary forward limit
  gain and exact unitary backward gain (`α → 1`, `α' = 1`).
* `Papers.arxiv_2502_01247.continuous_tropicalRational_tropicalPolynomial` and
  `Papers.arxiv_2502_01247.continuous_tropicalRational_realPolynomial`: continuity of natural-
  and real-exponent tropical rational activations.
-/

public section

namespace Papers.arxiv_2502_01247

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped Topology

/-! ### 1. Max-Tropical and Min-Tropical Semiring Operations (Section 3.4) -/

/-- Max-tropical addition corresponds to `max` on `ℝ` (`x ⊕ y = max x y`). -/
theorem maxTropical_add_eq (x y : ℝ) :
    (MaxTropical.trop x + MaxTropical.trop y).untrop = max x y := by
  simp [MaxTropical.untrop_add]

/-- Max-tropical multiplication corresponds to real addition (`x ⊗ y = x + y`). -/
theorem maxTropical_mul_eq (x y : ℝ) :
    (MaxTropical.trop x * MaxTropical.trop y).untrop = x + y := by
  simp [MaxTropical.untrop_mul]

/-- Max-tropical power corresponds to natural multiplication (`x^{⊗ a} = a * x`). -/
theorem maxTropical_pow_eq (x : ℝ) (a : ℕ) :
    ((MaxTropical.trop x) ^ a).untrop = (a : ℝ) * x := by
  rw [MaxTropical.untrop_pow, MaxTropical.untrop_trop, nsmul_eq_mul]

/-- Min-tropical addition corresponds to `min` on `ℝ`. -/
theorem minTropical_add_eq (x y : ℝ) :
    (MinTropical.trop x + MinTropical.trop y).untrop = min x y := by
  simp [MinTropical.untrop_add]

/-- The additive identity of `MaxTropical (WithBot ℝ)` is `⊥` (`-∞`), whereas `+∞` (`⊤`) is
the additive identity of `MinTropical (WithTop ℝ)`. -/
theorem maxTropical_zero_eq_bot :
    MaxTropical.untrop (0 : MaxTropical (WithBot ℝ)) = ⊥ :=
  MaxTropical.untrop_zero

/-- The additive identity of `MinTropical (WithTop ℝ)` is `⊤` (`+∞`). -/
theorem minTropical_zero_eq_top :
    MinTropical.untrop (0 : MinTropical (WithTop ℝ)) = ⊤ :=
  MinTropical.untrop_zero

/-- Verification that `+∞` is not the identity for `max` on `WithTop ℝ`: `max 0 ⊤ = ⊤ ≠ 0`. -/
theorem max_withTop_top_ne_zero :
    max (0 : WithTop ℝ) (⊤ : WithTop ℝ) ≠ (0 : WithTop ℝ) := by
  simp

/-! ### 2. Tropicalization of Univariate Polynomials (Section 3.4) -/

/-- The max-tropicalization of a degree-`n` polynomial with real coefficients `a : ℕ → ℝ`:
`F(x) = max_{0 ≤ k ≤ n} (a k + k * x)` (Section 3.4). -/
noncomputable def tropicalPolynomial (n : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => a k + (k : ℝ) * x)

/-- Definitional equality for `tropicalPolynomial`. -/
theorem tropicalPolynomial_def (n : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    tropicalPolynomial n a x =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => a k + (k : ℝ) * x) := by
  rfl

/-- Pointwise evaluation equality for `tropicalPolynomial`. -/
@[simp]
theorem tropicalPolynomial_apply (n : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    tropicalPolynomial n a x =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => a k + (k : ℝ) * x) := by
  rfl

/-- Upper bound for every term in `tropicalPolynomial`. -/
theorem le_tropicalPolynomial {n k : ℕ} (hk : k ≤ n) (a : ℕ → ℝ) (x : ℝ) :
    a k + (k : ℝ) * x ≤ tropicalPolynomial n a x := by
  rw [tropicalPolynomial_def]
  exact Finset.le_sup' (fun j => a j + (j : ℝ) * x)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Every `tropicalPolynomial` is convex on `ℝ`. -/
theorem convexOn_tropicalPolynomial (n : ℕ) (a : ℕ → ℝ) :
    ConvexOn ℝ Set.univ (tropicalPolynomial n a) := by
  refine ⟨convex_univ, fun x _ y _ a' b' ha hb hab => ?_⟩
  rw [tropicalPolynomial_def]
  refine Finset.sup'_le Finset.nonempty_range_add_one _ fun k hk => ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hlin : a k + (k : ℝ) * (a' • x + b' • y) =
      a' * (a k + (k : ℝ) * x) + b' * (a k + (k : ℝ) * y) := by
    simp only [smul_eq_mul]
    calc
      a k + (k : ℝ) * (a' * x + b' * y)
          = (a' + b') * a k + (k : ℝ) * (a' * x + b' * y) := by rw [hab, one_mul]
      _ = a' * (a k + (k : ℝ) * x) + b' * (a k + (k : ℝ) * y) := by ring
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_tropicalPolynomial hk_le a x) ha)
    (mul_le_mul_of_nonneg_left (le_tropicalPolynomial hk_le a y) hb)

private lemma continuous_sup'_affine (s : Finset ℕ) (hs : s.Nonempty) (a : ℕ → ℝ) :
    Continuous (fun x => s.sup' hs (fun k => a k + (k : ℝ) * x)) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert k s hks ih =>
      have hk : Continuous (fun x : ℝ => a k + (k : ℝ) * x) := by fun_prop
      by_cases hs' : s.Nonempty
      · have h_eq : (fun x => (insert k s).sup' (Finset.insert_nonempty k s)
            (fun j => a j + (j : ℝ) * x)) =
            (fun x => a k + (k : ℝ) * x) ⊔
              (fun x => s.sup' hs' (fun j => a j + (j : ℝ) * x)) := by
          ext x
          exact Finset.sup'_insert (f := fun j => a j + (j : ℝ) * x) hs'
        rw [h_eq]
        exact hk.sup (ih hs')
      · have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
        have h_eq : (fun x => (insert k s).sup' (Finset.insert_nonempty k s)
            (fun j => a j + (j : ℝ) * x)) = fun x => a k + (k : ℝ) * x := by
          ext x
          simp [hs_empty]
        rw [h_eq]
        exact hk

/-- `tropicalPolynomial` is continuous everywhere. -/
@[fun_prop]
theorem continuous_tropicalPolynomial (n : ℕ) (a : ℕ → ℝ) :
    Continuous (tropicalPolynomial n a) := by
  have h_eq : tropicalPolynomial n a = fun x =>
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => a k + (k : ℝ) * x) := by
    ext x
    exact tropicalPolynomial_apply n a x
  rw [h_eq]
  exact continuous_sup'_affine (Finset.range (n + 1)) Finset.nonempty_range_add_one a

/-- Agreement of `tropicalPolynomial` with a finite sum in `MaxTropical (WithBot ℝ)`
(`⨁_{k=0}^n a_k ⊗ x^{⊗ k}`). -/
theorem tropicalPolynomial_eq_maxTropical_sum (n : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    (∑ k ∈ Finset.range (n + 1),
      MaxTropical.trop ((a k : WithBot ℝ)) * (MaxTropical.trop (x : WithBot ℝ)) ^ k) =
      MaxTropical.trop ((tropicalPolynomial n a x : WithBot ℝ)) := by
  rw [tropicalPolynomial_def]
  have h_pow : ∀ k : ℕ,
      ((MaxTropical.trop (x : WithBot ℝ)) ^ k).untrop = (((k : ℝ) * x : ℝ) : WithBot ℝ) := by
    intro k
    induction k with
    | zero =>
        rw [pow_zero, MaxTropical.untrop_one]
        simp [WithBot.coe_zero]
    | succ k ih =>
        rw [pow_succ, MaxTropical.untrop_mul, ih, MaxTropical.untrop_trop, ← WithBot.coe_add]
        congr 1
        push_cast
        ring
  have h_term : ∀ k : ℕ,
      MaxTropical.trop ((a k : WithBot ℝ)) * (MaxTropical.trop (x : WithBot ℝ)) ^ k =
        MaxTropical.trop (((a k + (k : ℝ) * x : ℝ) : WithBot ℝ)) := by
    intro k
    apply MaxTropical.untrop_injective
    rw [MaxTropical.untrop_mul, MaxTropical.untrop_trop, MaxTropical.untrop_trop, h_pow k,
      ← WithBot.coe_add]
  simp_rw [h_term]
  have h_sum_sup : ∀ s : Finset ℕ, (hs : s.Nonempty) →
      (∑ k ∈ s, MaxTropical.trop (((a k + (k : ℝ) * x : ℝ) : WithBot ℝ))) =
        MaxTropical.trop (((s.sup' hs (fun k => a k + (k : ℝ) * x) : ℝ) : WithBot ℝ)) := by
    intro s hs
    classical
    induction s using Finset.induction with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | insert k s hks ih =>
        by_cases hs' : s.Nonempty
        · rw [Finset.sum_insert hks, ih hs', Finset.sup'_insert hs']
          apply MaxTropical.untrop_injective
          rw [MaxTropical.untrop_add, MaxTropical.untrop_trop, MaxTropical.untrop_trop,
            MaxTropical.untrop_trop, ← WithBot.coe_max]
        · simp [Finset.not_nonempty_iff_eq_empty.mp hs']
  exact h_sum_sup (Finset.range (n + 1)) Finset.nonempty_range_add_one

/-- Max-tropical polynomial with arbitrary finite real exponents `s : Finset ℝ` (`hs : s.Nonempty`)
and real coefficients `a : ℝ → ℝ`: `F(x) = max_{r ∈ s} (a r + r * x)` (Appendix H). -/
noncomputable def tropicalRealPolynomial (s : Finset ℝ) (hs : s.Nonempty) (a : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  s.sup' hs (fun r => a r + r * x)

/-- Definitional equality for `tropicalRealPolynomial`. -/
theorem tropicalRealPolynomial_def (s : Finset ℝ) (hs : s.Nonempty) (a : ℝ → ℝ) (x : ℝ) :
    tropicalRealPolynomial s hs a x = s.sup' hs (fun r => a r + r * x) := by
  rfl

/-- Pointwise evaluation equality for `tropicalRealPolynomial`. -/
@[simp]
theorem tropicalRealPolynomial_apply (s : Finset ℝ) (hs : s.Nonempty) (a : ℝ → ℝ) (x : ℝ) :
    tropicalRealPolynomial s hs a x = s.sup' hs (fun r => a r + r * x) := by
  rfl

/-- Every `tropicalRealPolynomial` is convex on `ℝ`. -/
theorem convexOn_tropicalRealPolynomial (s : Finset ℝ) (hs : s.Nonempty) (a : ℝ → ℝ) :
    ConvexOn ℝ Set.univ (tropicalRealPolynomial s hs a) := by
  refine ⟨convex_univ, fun x _ y _ a' b' ha hb hab => ?_⟩
  rw [tropicalRealPolynomial_def]
  refine Finset.sup'_le hs _ fun r hr => ?_
  have hlin : a r + r * (a' • x + b' • y) =
      a' * (a r + r * x) + b' * (a r + r * y) := by
    simp only [smul_eq_mul]
    calc
      a r + r * (a' * x + b' * y)
          = (a' + b') * a r + r * (a' * x + b' * y) := by rw [hab, one_mul]
      _ = a' * (a r + r * x) + b' * (a r + r * y) := by ring
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun t => a t + t * x) hr) ha)
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun t => a t + t * y) hr) hb)

private lemma continuous_sup'_realAffine (s : Finset ℝ) (hs : s.Nonempty) (a : ℝ → ℝ) :
    Continuous (fun x => s.sup' hs (fun r => a r + r * x)) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert r s hrs ih =>
      have hr : Continuous (fun x : ℝ => a r + r * x) := by fun_prop
      by_cases hs' : s.Nonempty
      · have h_eq : (fun x => (insert r s).sup' (Finset.insert_nonempty r s)
            (fun t => a t + t * x)) =
            (fun x => a r + r * x) ⊔ (fun x => s.sup' hs' (fun t => a t + t * x)) := by
          ext x
          exact Finset.sup'_insert (f := fun t => a t + t * x) hs'
        rw [h_eq]
        exact hr.sup (ih hs')
      · have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
        have h_eq : (fun x => (insert r s).sup' (Finset.insert_nonempty r s)
            (fun t => a t + t * x)) = fun x => a r + r * x := by
          ext x
          simp [hs_empty]
        rw [h_eq]
        exact hr

/-- `tropicalRealPolynomial` is continuous everywhere. -/
@[fun_prop]
theorem continuous_tropicalRealPolynomial (s : Finset ℝ) (hs : s.Nonempty) (a : ℝ → ℝ) :
    Continuous (tropicalRealPolynomial s hs a) := by
  have h_eq : tropicalRealPolynomial s hs a = fun x => s.sup' hs (fun r => a r + r * x) := by
    ext x
    exact tropicalRealPolynomial_apply s hs a x
  rw [h_eq]
  exact continuous_sup'_realAffine s hs a

/-- Every natural-exponent `tropicalPolynomial n a` equals a `tropicalRealPolynomial` supported
on `{0, ..., n} ⊆ ℝ` via `k ↦ (k : ℝ)` and `r ↦ a (Nat.floor r)` (Appendix H). -/
theorem tropicalPolynomial_eq_tropicalRealPolynomial (n : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    tropicalPolynomial n a x =
      tropicalRealPolynomial ((Finset.range (n + 1)).image (Nat.cast : ℕ → ℝ))
        (Finset.nonempty_range_add_one.image (Nat.cast : ℕ → ℝ))
        (fun r => a (Nat.floor r)) x := by
  rw [tropicalPolynomial_def, tropicalRealPolynomial_def, Finset.sup'_image]
  congr 1
  ext k
  simp [Nat.floor_natCast]

/-! ### 3. Fenchel–Legendre Conjugate and Epigraph Convex Hull (Section 3.4) -/

/-- Extended-real coefficient function encoding `f(k) = -a_k` for integers `0 ≤ k ≤ n`
and `+∞` (`⊤`) elsewhere (Section 3.4, iclr2026_conference.tex:339). -/
noncomputable def tropicalCoeffFun (n : ℕ) (a : ℕ → ℝ) (t : ℝ) : EReal :=
  (Finset.range (n + 1)).inf (fun k => if t = (k : ℝ) then ((-a k : ℝ) : EReal) else ⊤)

/-- Definitional equality for `tropicalCoeffFun`. -/
theorem tropicalCoeffFun_def (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    tropicalCoeffFun n a t =
      (Finset.range (n + 1)).inf
        (fun k => if t = (k : ℝ) then ((-a k : ℝ) : EReal) else ⊤) := by rfl

/-- At `t = (k : ℝ)` for `k ≤ n`, `tropicalCoeffFun n a (k : ℝ) = (-a k : EReal)`. -/
@[simp]
theorem tropicalCoeffFun_natCast {n k : ℕ} (hk : k ≤ n) (a : ℕ → ℝ) :
    tropicalCoeffFun n a (k : ℝ) = ((-a k : ℝ) : EReal) := by
  rw [tropicalCoeffFun_def]
  refine le_antisymm ?_ ?_
  · refine Finset.inf_le_of_le (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) ?_
    simp
  · refine Finset.le_inf fun j _ => ?_
    split_ifs with h
    · have hjk : k = j := Nat.cast_injective h
      subst hjk
      exact le_rfl
    · exact le_top

/-- Outside `{0, ..., n}`, `tropicalCoeffFun n a t = ⊤`. -/
theorem tropicalCoeffFun_eq_top_of_notMem {n : ℕ} (a : ℕ → ℝ) {t : ℝ}
    (ht : ∀ k ≤ n, t ≠ (k : ℝ)) :
    tropicalCoeffFun n a t = ⊤ := by
  rw [tropicalCoeffFun_def, Finset.inf_eq_top_iff]
  intro k hk
  simp [ht k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- The Fenchel–Legendre conjugate of `tropicalCoeffFun n a` (using `TauCeti.fenchelConjugate`
with the canonical scalar pairing `LinearMap.mul ℝ ℝ`) equals `tropicalPolynomial n a`
(Section 3.4, iclr2026_conference.tex:320-324, 339). -/
theorem fenchelConjugate_tropicalCoeffFun (n : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (tropicalCoeffFun n a) x =
      (tropicalPolynomial n a x : EReal) := by
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun t => ?_
    by_cases ht : ∃ k ≤ n, t = (k : ℝ)
    · rcases ht with ⟨k, hk, rfl⟩
      rw [tropicalCoeffFun_natCast hk]
      simp only [LinearMap.mul_apply', ← EReal.coe_sub, sub_neg_eq_add, EReal.coe_le_coe_iff]
      rw [add_comm]
      exact le_tropicalPolynomial hk a x
    · push Not at ht
      rw [tropicalCoeffFun_eq_top_of_notMem a ht]
      simp
  · rw [tropicalPolynomial_def]
    obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
      (fun j => a j + (j : ℝ) * x)
    have hk : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
    rw [hk_eq]
    refine le_trans ?_ (le_iSup _ (k : ℝ))
    rw [tropicalCoeffFun_natCast hk]
    simp only [LinearMap.mul_apply', ← EReal.coe_sub, sub_neg_eq_add, add_comm]
    exact le_rfl

/-- Convexity and epigraph minorant property of the Fenchel biconjugate of `tropicalCoeffFun`:
the biconjugate `(tropicalCoeffFun n a)⋆⋆` has a convex epigraph, lies below
`tropicalCoeffFun n a`, and dominates every affine minorant of `tropicalCoeffFun n a`
(encoding the closed convex hull of its epigraph, Section 3.4). -/
theorem biconjugate_tropicalCoeffFun_properties (n : ℕ) (a : ℕ → ℝ) :
    (TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ).flip
        (TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (tropicalCoeffFun n a)) ≤
      tropicalCoeffFun n a) ∧
    Convex ℝ {p : ℝ × ℝ |
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ).flip
        (TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (tropicalCoeffFun n a)) p.1 ≤
          (p.2 : EReal)} ∧
    ∀ (y c : ℝ),
      (∀ t, ((t * y + c : ℝ) : EReal) ≤ tropicalCoeffFun n a t) →
      ∀ t, ((t * y + c : ℝ) : EReal) ≤
        TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ).flip
          (TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (tropicalCoeffFun n a)) t := by
  refine ⟨TauCeti.fenchelConjugate_flip_fenchelConjugate_le (LinearMap.mul ℝ ℝ) _,
    TauCeti.convex_epigraph_fenchelConjugate (LinearMap.mul ℝ ℝ).flip _, ?_⟩
  intro y c hc t
  exact TauCeti.coe_add_le_fenchelConjugate_flip_fenchelConjugate (LinearMap.mul ℝ ℝ)
    (fun t' => by simpa [LinearMap.mul_apply'] using hc t') t

/-! ### 4. Scaled Tropical Activation and ReLU Limit (Section 3.4 & Appendix E, `thm:tropical`) -/

/-- The scaled tropical activation `F(x) = (√2 / n) * max_{0 ≤ k ≤ n} (a_k + k * x)`
(Theorem `thm:tropical`, iclr2026_conference.tex:333). -/
noncomputable def scaledTropicalActivation (n : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  (Real.sqrt 2 / (n : ℝ)) * tropicalPolynomial n a x

/-- Definitional equality for `scaledTropicalActivation`. -/
theorem scaledTropicalActivation_def (n : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    scaledTropicalActivation n a x = (Real.sqrt 2 / (n : ℝ)) * tropicalPolynomial n a x := by rfl

/-- Pointwise evaluation equality for `scaledTropicalActivation`. -/
@[simp]
theorem scaledTropicalActivation_apply (n : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    scaledTropicalActivation n a x = (Real.sqrt 2 / (n : ℝ)) * tropicalPolynomial n a x := by rfl

/-- `scaledTropicalActivation` is continuous everywhere. -/
@[fun_prop]
theorem continuous_scaledTropicalActivation (n : ℕ) (a : ℕ → ℝ) :
    Continuous (scaledTropicalActivation n a) := by
  have h_eq : scaledTropicalActivation n a =
      fun x => (Real.sqrt 2 / (n : ℝ)) * tropicalPolynomial n a x := by
    ext x
    exact scaledTropicalActivation_apply n a x
  rw [h_eq]
  exact continuous_const.mul (continuous_tropicalPolynomial n a)

/-- Explicit piecewise formula when `a_k = 1` for all `k` (`1 ≤ n`, Appendix E):
`F_n(x) = √2 * x + √2 / n` for `x > 0` and `√2 / n` for `x ≤ 0`, i.e. `√2 * ReLU(x) + √2 / n`. -/
theorem scaledTropicalActivation_ones_eq {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    scaledTropicalActivation n (fun _ => 1) x =
      Real.sqrt 2 * relu x + Real.sqrt 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_sup : tropicalPolynomial n (fun _ => 1) x = 1 + (n : ℝ) * relu x := by
    rw [tropicalPolynomial_def]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.nonempty_range_add_one _ fun k hk => ?_
      have hk_le : (k : ℝ) ≤ n := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      rcases le_total x 0 with hx | hx
      · have hkx : (k : ℝ) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hx
        simp [relu_apply, max_eq_left hx]
        linarith
      · have hkx : (k : ℝ) * x ≤ (n : ℝ) * x := mul_le_mul_of_nonneg_right hk_le hx
        simp [relu_apply, max_eq_right hx]
        linarith
    · rcases le_total x 0 with hx | hx
      · simp only [relu_apply, max_eq_left hx, mul_zero, add_zero]
        have h0 := Finset.le_sup' (fun k : ℕ => (1 : ℝ) + (k : ℝ) * x)
          (Finset.mem_range.mpr (Nat.succ_pos n))
        simpa only [Nat.cast_zero, zero_mul, add_zero] using h0
      · simp only [relu_apply, max_eq_right hx]
        exact Finset.le_sup' (fun k : ℕ => (1 : ℝ) + (k : ℝ) * x)
          (Finset.mem_range.mpr (Nat.lt_succ_self n))
  rw [scaledTropicalActivation_apply, h_sup]
  field_simp [hn_pos.ne']
  ring

/-- Uniform approximation error `|F_n(x) - √2 * ReLU(x)| = √2 / n` for `1 ≤ n`. -/
theorem abs_scaledTropicalActivation_ones_sub {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    |scaledTropicalActivation n (fun _ => 1) x - Real.sqrt 2 * relu x| =
      Real.sqrt 2 / (n : ℝ) := by
  have hsub : scaledTropicalActivation n (fun _ => 1) x - Real.sqrt 2 * relu x =
      Real.sqrt 2 / (n : ℝ) := by
    rw [scaledTropicalActivation_ones_eq hn x]
    ring
  rw [hsub, abs_of_pos (div_pos (Real.sqrt_pos.mpr (by norm_num)) (Nat.cast_pos.mpr hn))]

/-- Pointwise convergence `F_n(x) → √2 * ReLU(x)` as `n → ∞` (Appendix E). -/
theorem tendsto_scaledTropicalActivation_ones (x : ℝ) :
    Tendsto (fun n => scaledTropicalActivation n (fun _ => 1) x) atTop
      (𝓝 (Real.sqrt 2 * relu x)) := by
  have h_ev : (fun n => scaledTropicalActivation n (fun _ => 1) x) =ᶠ[atTop]
      fun n => Real.sqrt 2 * relu x + Real.sqrt 2 / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact scaledTropicalActivation_ones_eq hn x
  refine Tendsto.congr' h_ev.symm ?_
  simpa using tendsto_const_nhds.add
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))

/-- Exact forward second moment of `scaledTropicalActivation n 1` under `N(0, 1)` for `1 ≤ n`:
`𝔼[F_n(x)^2] = 1 + (2 * √2) / (n * √π) + 2 / n^2`. -/
theorem scaledTropicalActivation_ones_sq_integral {n : ℕ} (hn : 1 ≤ n) :
    ∫ x, (scaledTropicalActivation n (fun _ => 1) x) ^ 2 ∂gaussianReal 0 1 =
      1 + (2 * Real.sqrt 2) / ((n : ℝ) * Real.sqrt π) + 2 / (n : ℝ) ^ 2 := by
  have h_eq : (fun x => (scaledTropicalActivation n (fun _ => 1) x) ^ 2) =
      fun x => (2 : ℝ) * (relu x) ^ 2 +
        (4 / (n : ℝ)) * relu x + (2 / (n : ℝ) ^ 2) := by
    ext x
    rw [scaledTropicalActivation_ones_eq hn x]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [h2]
    ring
  rw [h_eq]
  have h1 : Integrable (fun x => (2 : ℝ) * (relu x) ^ 2) (gaussianReal 0 1) :=
    integrable_relu_sq_gaussianReal.const_mul 2
  have h2 : Integrable (fun x => (4 / (n : ℝ)) * relu x) (gaussianReal 0 1) :=
    integrable_relu_gaussianReal.const_mul _
  have h3 : Integrable (fun _ : ℝ => (2 / (n : ℝ) ^ 2)) (gaussianReal 0 1) :=
    integrable_const _
  have h12 : Integrable (fun x => (2 : ℝ) * (relu x) ^ 2 + (4 / (n : ℝ)) * relu x)
      (gaussianReal 0 1) := h1.add h2
  rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
    relu_sq_integral_gaussianReal, relu_integral_gaussianReal]
  have hpi : 0 < π := Real.pi_pos
  have hsqrt_pi : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [Real.sqrt_mul (by norm_num) π]
  have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [hsqrt_pi, hsqrt2, hn0]
  nlinarith [h2sq]

/-- Forward gain of `scaledTropicalActivation n 1` under `N(0, 1)` converges to `1` as
`n → ∞` (`thm:tropical`, Section 3.4 & Appendix E). -/
theorem tendsto_forwardGain_scaledTropicalActivation_ones :
    Tendsto (fun n => forwardGain (gaussianReal 0 1) (scaledTropicalActivation n (fun _ => 1)))
      atTop (𝓝 1) := by
  have h_ev : (fun n =>
      forwardGain (gaussianReal 0 1) (scaledTropicalActivation n (fun _ => 1))) =ᶠ[atTop]
      fun n => (1 + (2 * Real.sqrt 2) / ((n : ℝ) * Real.sqrt π) + 2 / (n : ℝ) ^ 2)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [forwardGain_eq_inv_of_variance_eq_one (by simp),
      scaledTropicalActivation_ones_sq_integral hn]
  refine Tendsto.congr' h_ev.symm ?_
  have h_t1 : Tendsto (fun n : ℕ => (2 * Real.sqrt 2) / ((n : ℝ) * Real.sqrt π)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (Real.sqrt_pos.mpr Real.pi_pos)
  have h_t2 : Tendsto (fun n : ℕ => (2 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  have h_mom : Tendsto
      (fun n : ℕ => 1 + (2 * Real.sqrt 2) / ((n : ℝ) * Real.sqrt π) + 2 / (n : ℝ) ^ 2)
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add h_t1).add h_t2
  simpa using h_mom.inv₀ one_ne_zero

/-- Derivative of `scaledTropicalActivation n 1` agrees a.e. with `√2 * deriv relu`. -/
theorem deriv_scaledTropicalActivation_ones_ae {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ x ∂gaussianReal 0 1,
      deriv (scaledTropicalActivation n (fun _ => 1)) x = Real.sqrt 2 * deriv relu x := by
  have h_sing : gaussianReal (0 : ℝ) 1 {(0 : ℝ)} = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      withDensity_apply _ (MeasurableSet.singleton 0)]
    simp
  have h_ne : ∀ᵐ x ∂gaussianReal 0 1, x ≠ (0 : ℝ) := by
    simpa [ae_iff] using h_sing
  filter_upwards [h_ne] with x hx
  have h_eq : scaledTropicalActivation n (fun _ => 1) =
      fun t => Real.sqrt 2 * relu t + Real.sqrt 2 / (n : ℝ) := by
    ext t
    exact scaledTropicalActivation_ones_eq hn t
  rw [h_eq, deriv_add_const]
  rcases hx.lt_or_gt with hx_neg | hx_pos
  · have h_ev : (fun t => Real.sqrt 2 * relu t) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx_neg] with y hy
      simp [relu_apply, max_eq_left hy.le]
    rw [h_ev.deriv_eq, deriv_const, deriv_relu_eq_of_ne_zero hx]
    simp [hx_neg.not_gt]
  · have h_ev : (fun t => Real.sqrt 2 * relu t) =ᶠ[nhds x] fun t => Real.sqrt 2 * t := by
      filter_upwards [Ioi_mem_nhds hx_pos] with y hy
      simp [relu_apply, max_eq_right hy.le]
    rw [h_ev.deriv_eq, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one,
      deriv_relu_eq_of_ne_zero hx]
    simp [hx_pos]

/-- Exact backward second moment of `scaledTropicalActivation n 1` under `N(0, 1)` equals `1`
for every `1 ≤ n` (`thm:tropical`, Section 3.4 & Appendix E). -/
theorem deriv_scaledTropicalActivation_ones_sq_integral {n : ℕ} (hn : 1 ≤ n) :
    ∫ x, (deriv (scaledTropicalActivation n (fun _ => 1)) x) ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h_congr :
      (fun x => (deriv (scaledTropicalActivation n (fun _ => 1)) x) ^ 2) =ᵐ[gaussianReal 0 1]
      fun x => (2 : ℝ) * (deriv relu x) ^ 2 := by
    filter_upwards [deriv_scaledTropicalActivation_ones_ae hn] with x hx
    rw [hx, mul_pow, Real.sq_sqrt (by norm_num)]
  rw [integral_congr_ae h_congr, integral_const_mul, deriv_relu_sq_integral_gaussianReal]
  norm_num

/-- Backward gain of `scaledTropicalActivation n 1` under `N(0, 1)` equals `1` for every `n ≥ 1`
(and hence converges to `1` as `n → ∞`, `thm:tropical`). -/
theorem backwardGain_scaledTropicalActivation_ones {n : ℕ} (hn : 1 ≤ n) :
    backwardGain (gaussianReal 0 1) (scaledTropicalActivation n (fun _ => 1)) = 1 := by
  rw [backwardGain_eq_inv_of_variance_eq_one (by simp),
    deriv_scaledTropicalActivation_ones_sq_integral hn, inv_one]

/-- Limit of backward gain for `scaledTropicalActivation n 1` under `N(0, 1)` is `1`
(`thm:tropical`). -/
theorem tendsto_backwardGain_scaledTropicalActivation_ones :
    Tendsto (fun n => backwardGain (gaussianReal 0 1) (scaledTropicalActivation n (fun _ => 1)))
      atTop (𝓝 1) := by
  have h_ev : (fun n =>
      backwardGain (gaussianReal 0 1) (scaledTropicalActivation n (fun _ => 1))) =ᶠ[atTop]
      fun _ => (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact backwardGain_scaledTropicalActivation_ones hn
  exact Tendsto.congr' h_ev.symm tendsto_const_nhds

/-- The limit activation `x ↦ √2 * ReLU(x)` has unitary forward gain under `N(0, 1)`
(Appendix E). -/
theorem forwardGain_sqrt_two_mul_relu :
    forwardGain (gaussianReal 0 1) (fun x => Real.sqrt 2 * relu x) = 1 := by
  rw [forwardGain_eq_inv_of_variance_eq_one (by simp)]
  have h_eq : (fun x => (Real.sqrt 2 * relu x) ^ 2) = fun x => (2 : ℝ) * (relu x) ^ 2 := by
    ext x
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rw [h_eq, integral_const_mul, relu_sq_integral_gaussianReal]
  norm_num

/-- The limit activation `x ↦ √2 * ReLU(x)` has unitary backward gain under `N(0, 1)`
(Appendix E). -/
theorem backwardGain_sqrt_two_mul_relu :
    backwardGain (gaussianReal 0 1) (fun x => Real.sqrt 2 * relu x) = 1 := by
  rw [backwardGain_eq_inv_of_variance_eq_one (by simp)]
  have h_eq : deriv (fun x => Real.sqrt 2 * relu x) =ᵐ[gaussianReal 0 1]
      fun x => Real.sqrt 2 * deriv relu x := by
    have h_sing : gaussianReal (0 : ℝ) 1 {(0 : ℝ)} = 0 := by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ (MeasurableSet.singleton 0)]
      simp
    have h_ne : ∀ᵐ x ∂gaussianReal 0 1, x ≠ (0 : ℝ) := by simpa [ae_iff] using h_sing
    filter_upwards [h_ne] with x hx
    rcases hx.lt_or_gt with hx_neg | hx_pos
    · have h_ev : (fun t => Real.sqrt 2 * relu t) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hx_neg] with y hy
        simp [relu_apply, max_eq_left hy.le]
      rw [h_ev.deriv_eq, deriv_const, deriv_relu_eq_of_ne_zero hx]
      simp [hx_neg.not_gt]
    · have h_ev : (fun t => Real.sqrt 2 * relu t) =ᶠ[nhds x] fun t => Real.sqrt 2 * t := by
        filter_upwards [Ioi_mem_nhds hx_pos] with y hy
        simp [relu_apply, max_eq_right hy.le]
      rw [h_ev.deriv_eq, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one,
        deriv_relu_eq_of_ne_zero hx]
      simp [hx_pos]
  have h_sq : (fun x => (deriv (fun t => Real.sqrt 2 * relu t) x) ^ 2) =ᵐ[gaussianReal 0 1]
      fun x => (2 : ℝ) * (deriv relu x) ^ 2 := by
    filter_upwards [h_eq] with x hx
    rw [hx, mul_pow, Real.sq_sqrt (by norm_num)]
  rw [integral_congr_ae h_sq, integral_const_mul, deriv_relu_sq_integral_gaussianReal]
  norm_num

/-! ### 5. Rational Tropical Activation and Tropical-Laurent Example (Appendix H) -/

/-- Tropical quotient `x ⊘ y := x - y` (Appendix H). -/
def tropicalQuot (x y : ℝ) : ℝ := x - y

/-- Definitional equality for `tropicalQuot`. -/
theorem tropicalQuot_def (x y : ℝ) : tropicalQuot x y = x - y := by rfl

/-- Pointwise evaluation equality for `tropicalQuot`. -/
@[simp]
theorem tropicalQuot_apply (x y : ℝ) : tropicalQuot x y = x - y := by rfl

/-- Compatibility of `tropicalQuot` with division in `MaxTropical ℝ`. -/
theorem tropicalQuot_eq_maxTropical_div (x y : ℝ) :
    (MaxTropical.trop x / MaxTropical.trop y).untrop = tropicalQuot x y := by
  rw [MaxTropical.untrop_div, MaxTropical.untrop_trop, MaxTropical.untrop_trop,
    tropicalQuot_apply]

/-- Tropical rational activation `F(x) = F₁(x) ⊘ F₂(x) = F₁(x) - F₂(x)` (Appendix H). -/
def tropicalRational (F₁ F₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  tropicalQuot (F₁ x) (F₂ x)

/-- Definitional equality for `tropicalRational`. -/
theorem tropicalRational_def (F₁ F₂ : ℝ → ℝ) (x : ℝ) :
    tropicalRational F₁ F₂ x = F₁ x - F₂ x := by rfl

/-- Pointwise evaluation equality for `tropicalRational`. -/
@[simp]
theorem tropicalRational_apply (F₁ F₂ : ℝ → ℝ) (x : ℝ) :
    tropicalRational F₁ F₂ x = F₁ x - F₂ x := by rfl

/-- Any tropical rational activation formed from two `tropicalPolynomial` functions is
continuous everywhere (Appendix H). -/
theorem continuous_tropicalRational_tropicalPolynomial (m n : ℕ) (a₁ a₂ : ℕ → ℝ) :
    Continuous (tropicalRational (tropicalPolynomial m a₁) (tropicalPolynomial n a₂)) :=
  (continuous_tropicalPolynomial m a₁).sub (continuous_tropicalPolynomial n a₂)

/-- Any general real-exponent tropical rational activation formed from two
`tropicalRealPolynomial` functions is continuous everywhere
(Appendix H, `iclr2026_conference.tex:1211`). -/
theorem continuous_tropicalRational_realPolynomial (s₁ s₂ : Finset ℝ)
    (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty) (a₁ a₂ : ℝ → ℝ) :
    Continuous
      (tropicalRational (tropicalRealPolynomial s₁ hs₁ a₁) (tropicalRealPolynomial s₂ hs₂ a₂)) :=
  (continuous_tropicalRealPolynomial s₁ hs₁ a₁).sub
    (continuous_tropicalRealPolynomial s₂ hs₂ a₂)

/-- Tropical-Laurent polynomial `max_{k=-3}^3 (k * x - k^2 / 2)` from
Figure~\ref{fig:x_squared_tropical} (`fig:x_squared_tropical`, Appendix H). -/
noncomputable def tropicalLaurentHalfSq (x : ℝ) : ℝ :=
  (Finset.Icc (-3 : ℤ) 3).sup' ⟨0, by simp⟩ (fun k => (k : ℝ) * x - (k : ℝ) ^ 2 / 2)

/-- `tropicalLaurentHalfSq x ≤ x ^ 2 / 2` everywhere, with exact equality at `x = k` for
integers `k ∈ {-3, ..., 3}` (Appendix H, Figure~\ref{fig:x_squared_tropical}). -/
theorem tropicalLaurentHalfSq_le_sq_div_two (x : ℝ) :
    tropicalLaurentHalfSq x ≤ x ^ 2 / 2 := by
  rw [tropicalLaurentHalfSq]
  refine Finset.sup'_le ⟨0, by simp⟩ _ fun k _ => ?_
  nlinarith [sq_nonneg (x - (k : ℝ))]

/-- Exact interpolation of `x ^ 2 / 2` by `tropicalLaurentHalfSq` at integer knots `-3..3`. -/
theorem tropicalLaurentHalfSq_eq_at_int {k : ℤ} (hk : k ∈ Finset.Icc (-3 : ℤ) 3) :
    tropicalLaurentHalfSq (k : ℝ) = (k : ℝ) ^ 2 / 2 := by
  refine le_antisymm (tropicalLaurentHalfSq_le_sq_div_two (k : ℝ)) ?_
  rw [tropicalLaurentHalfSq]
  refine le_trans ?_ (Finset.le_sup' (fun j : ℤ => (j : ℝ) * (k : ℝ) - (j : ℝ) ^ 2 / 2) hk)
  ring_nf
  exact le_rfl

end Papers.arxiv_2502_01247
