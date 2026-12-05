module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Bose, Abhay Kumar Singh,
   "Weight distributions of two classes of linear codes with few weights derived from Weil
   sums", arXiv:2510.25578 (v2), https://arxiv.org/abs/2510.25578. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.PAryBent
public import PaperLib.FieldTheory.Finite.QuadraticWalsh
public import Mathlib.RingTheory.Trace.Defs
public import Papers.arxiv_2510_25578.Defs

import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Papers.arxiv_2510_25578.Cyclotomic

/-!
# Weakly Regular Bent Functions and Dual Value Distributions

This module formalizes the theory of $p$-ary weakly regular bent functions in $\mathcal{RF}$,
quadratic duals $f^*$, Galois conjugation of shifted Walsh sums, and Lemma `LX3` from
`main.tex` (Section 2.3), reusing the canonical `PaperLib`
carriers `FiniteField.walshTransform`, `BooleanFunction.IsPAryBent`,
`BooleanFunction.IsWeaklyRegularBent`, and `BooleanFunction.paryBentDual` on
`Algebra.traceForm (ZMod p) Fq`:

* `walshTransform`, `walshTransform_def`, `walshTransform_eq_paryWalshTransform`, `IsBent`,
  `isBent_def`, `IsRegularBent`, `IsWeaklyRegularBent`, `IsRF`, `IsQuadraticDual`: Walsh
  transform and bent-function predicates (`S1`).
* `IsWeaklyRegularBent.isPAryWeaklyRegularBent`, `IsWeaklyRegularBent.paryBentDual_eq`,
  `paryWeaklyRegularBent_iff_exists`: equivalence between the paper's $\sqrt{p^*}^m$-normalized
  `IsWeaklyRegularBent` formulation and `BooleanFunction.IsWeaklyRegularBent` /
  `BooleanFunction.paryBentDual` (`PaperLib.Combinatorics.BooleanFunction.PAryBent`).
* `IsRegularBent.isBent`, `IsWeaklyRegularBent.isBent`, `IsRF.isWeaklyRegularBent`,
  `IsRF.map_zero`, `IsRF.map_neg`, `fStar_zero_eq_zero`: basic structural properties of
  $\mathcal{RF}$, including $f^*(0) = 0$.
* `walshTransform_zero_of_isRF`, `sum_stdAddChar_mul_walsh`, `sum_stdAddChar_mul_walsh_of_even`:
  Walsh evaluation at $0$ and Galois conjugation via $\sigma_z$ (`S1`, `LX3`).
* `sum_stdAddChar_dual_of_isRF`, `card_dual_eq_of_isRF_even`, `card_dual_eq_int_of_isRF_even`,
  `card_dual_eq_int_of_isRF_eTot`, `card_dual_eq_of_isRF_odd`, `card_dual_eq_int_of_isRF_odd`:
  dual character sums and Lemma `LX3(1)–(2)` value distributions for $N_{f^*}(\lambda)$.

## Source correspondence

* `main.tex`:
  * Section 2.3 (`S1`): `walshTransform`, `IsBent`, `IsRegularBent`,
    `IsWeaklyRegularBent`, `IsRF`, `IsQuadraticDual`, `fStar_zero_eq_zero`,
    `sum_stdAddChar_mul_walsh`, `card_dual_eq_of_isRF_even`, `card_dual_eq_int_of_isRF_eTot`,
    `card_dual_eq_of_isRF_odd`.
-/

public section

namespace Papers.arxiv_2510_25578

open Finset NumberField

/-! ### Weakly Regular Bent Functions (`S1`) and Dual Fiber Counts (`LX3`) -/

section BentFunctions

open IsCyclotomicExtension

/-- The Walsh transform $\mathcal{W}_f(\lambda) = \sum_{x \in \mathbb{F}_{p^m}}
\zeta_p^{f(x) - \mathrm{Tr}_1^m(\lambda x)}$ (`S1`), reusing `FiniteField.walshTransform`. -/
public noncomputable abbrev walshTransform (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [Algebra (ZMod p) Fq] (f : Fq → ZMod p) (lam : Fq) : ℂ :=
  FiniteField.walshTransform f lam

/-- Unfolding lemma for `walshTransform`. -/
theorem walshTransform_def (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod p) Fq] (f : Fq → ZMod p) (lam : Fq) :
    walshTransform p f lam =
      ∑ x : Fq, ZMod.stdAddChar (f x - Algebra.trace (ZMod p) Fq (lam * x)) :=
  FiniteField.walshTransform_def f lam

/-- Agreement between `walshTransform` and `BooleanFunction.paryWalshTransform` on
`Algebra.traceForm (ZMod p) Fq`. -/
theorem walshTransform_eq_paryWalshTransform (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [Algebra (ZMod p) Fq] (f : Fq → ZMod p) (lam : Fq) :
    walshTransform p f lam =
      BooleanFunction.paryWalshTransform (Algebra.traceForm (ZMod p) Fq) f lam := by
  rw [walshTransform_def, BooleanFunction.paryWalshTransform_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [BooleanFunction.pRootOfUnityZMod_eq_stdAddChar, Algebra.traceForm_apply]

/-- A $p$-ary function $f : \mathbb{F}_{p^m} \to \mathbb{F}_p$ is bent if
$|\mathcal{W}_f(\lambda)|^2 = p^m$ for all $\lambda \in \mathbb{F}_{p^m}$ (`S1`), realized via
`BooleanFunction.IsPAryBent` on `Algebra.traceForm (ZMod p) Fq`. -/
public abbrev IsBent (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod p) Fq] (f : Fq → ZMod p) : Prop :=
  BooleanFunction.IsPAryBent (Algebra.traceForm (ZMod p) Fq) f

/-- Unfolding lemma for `IsBent`. -/
theorem isBent_def (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod p) Fq] (f : Fq → ZMod p) :
    IsBent p f ↔ ∀ lam : Fq, ‖walshTransform p f lam‖ ^ 2 = (Fintype.card Fq : ℝ) := by
  rw [IsBent, BooleanFunction.isPAryBent_iff]
  refine forall_congr' fun lam ↦ ?_
  rw [walshTransform_eq_paryWalshTransform]
  have hrhs : ((p : ℝ) ^ ((Module.finrank (ZMod p) Fq : ℝ) / 2)) ^ 2 =
      (Fintype.card Fq : ℝ) := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ ((Module.finrank (ZMod p) Fq : ℝ) / 2)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg p)]
    have hexp : (Module.finrank (ZMod p) Fq : ℝ) / 2 * (2 : ℕ) =
        (Module.finrank (ZMod p) Fq : ℝ) := by
      push_cast
      ring
    rw [hexp, Real.rpow_natCast, ← Nat.cast_pow, FiniteField.pow_finrank_eq_card p Fq]
  rw [← hrhs, sq_eq_sq₀ (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg p) _)]

/-- A $p$-ary function $f$ is regular bent with dual $f^*$ if
$\mathcal{W}_f(\lambda) = \sqrt{q}\,\zeta_p^{f^*(\lambda)}$ for all $\lambda$ (`S1`). -/
def IsRegularBent (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod p) Fq] (f : Fq → ZMod p) : Prop :=
  ∃ fStar : Fq → ZMod p,
    ∀ lam : Fq,
      walshTransform p f lam = (Real.sqrt (Fintype.card Fq) : ℂ) * ZMod.stdAddChar (fStar lam)

/-- Unfolding lemma for `IsRegularBent`. -/
theorem isRegularBent_def (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod p) Fq] (f : Fq → ZMod p) :
    IsRegularBent p f ↔
      ∃ fStar : Fq → ZMod p,
        ∀ lam : Fq,
          walshTransform p f lam =
            (Real.sqrt (Fintype.card Fq) : ℂ) * ZMod.stdAddChar (fStar lam) :=
  Iff.rfl

/-- A $p$-ary function $f$ is weakly regular bent with dual $f^*$ and sign $\varepsilon \in
\{\pm 1\}$ if $\mathcal{W}_f(\lambda) = \varepsilon \sqrt{p^*}^m \zeta_p^{f^*(\lambda)}$
for all $\lambda \in \mathbb{F}_{p^m}$ (`S1`). -/
def IsWeaklyRegularBent (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod p) Fq] (f fStar : Fq → ZMod p) (ε : ℤ) : Prop :=
  (ε = 1 ∨ ε = -1) ∧
    ∀ lam : Fq,
      walshTransform p f lam =
        (ε : ℂ) * sqrtPStar p ^ Module.finrank (ZMod p) Fq * ZMod.stdAddChar (fStar lam)

/-- Unfolding lemma for `IsWeaklyRegularBent`. -/
theorem isWeaklyRegularBent_def (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod p) Fq] (f fStar : Fq → ZMod p) (ε : ℤ) :
    IsWeaklyRegularBent p f fStar ε ↔
      (ε = 1 ∨ ε = -1) ∧
        ∀ lam : Fq,
          walshTransform p f lam =
            (ε : ℂ) * sqrtPStar p ^ Module.finrank (ZMod p) Fq * ZMod.stdAddChar (fStar lam) :=
  Iff.rfl

/-- The class $\mathcal{RF}$ of weakly regular bent functions satisfying $f(0) = 0$ and
$f(cx) = c^{k_f} f(x)$ ($c \in \mathbb{F}_p^*$) for an even $k_f > 0$ with
$\gcd(k_f - 1, p - 1) = 1$ (`S1`). -/
def IsRF (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    (f fStar : Fq → ZMod p) (ε : ℤ) : Prop :=
  IsWeaklyRegularBent p f fStar ε ∧
    f 0 = 0 ∧
    ∃ kf : ℕ, 0 < kf ∧ Even kf ∧ Nat.Coprime (kf - 1) (p - 1) ∧
      ∀ c : ZMod p, c ≠ 0 → ∀ x : Fq, f (c • x) = c ^ kf * f x

/-- Unfolding lemma for `IsRF`. -/
theorem isRF_def (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod p) Fq] (f fStar : Fq → ZMod p) (ε : ℤ) :
    IsRF p f fStar ε ↔
      IsWeaklyRegularBent p f fStar ε ∧
        f 0 = 0 ∧
        ∃ kf : ℕ, 0 < kf ∧ Even kf ∧ Nat.Coprime (kf - 1) (p - 1) ∧
          ∀ c : ZMod p, c ≠ 0 → ∀ x : Fq, f (c • x) = c ^ kf * f x :=
  Iff.rfl

/-- The quadratic-form dual condition $f^*(cx) = c^2 f^*(x)$ for all $c \in \mathbb{F}_p^*$
(`S1`). -/
def IsQuadraticDual (p : ℕ) {Fq : Type*} [Field Fq] [Algebra (ZMod p) Fq]
    (fStar : Fq → ZMod p) : Prop :=
  ∀ c : ZMod p, c ≠ 0 → ∀ x : Fq, fStar (c • x) = c ^ 2 * fStar x

/-- Unfolding lemma for `IsQuadraticDual`. -/
theorem isQuadraticDual_def (p : ℕ) {Fq : Type*} [Field Fq] [Algebra (ZMod p) Fq]
    (fStar : Fq → ZMod p) :
    IsQuadraticDual p fStar ↔ ∀ c : ZMod p, c ≠ 0 → ∀ x : Fq, fStar (c • x) = c ^ 2 * fStar x :=
  Iff.rfl

private lemma norm_stdAddChar {p : ℕ} [NeZero p] (x : ZMod p) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

private lemma norm_sqrtPStar (p : ℕ) : ‖sqrtPStar p‖ = Real.sqrt p := by
  rw [sqrtPStar_def, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg p)]

/-- Every regular bent function is bent (`S1`). -/
theorem IsRegularBent.isBent {p : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod p) Fq] {f : Fq → ZMod p} (hf : IsRegularBent p f) : IsBent p f := by
  rw [isRegularBent_def] at hf
  rw [isBent_def]
  obtain ⟨fStar, hfStar⟩ := hf
  intro lam
  rw [hfStar lam, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    norm_stdAddChar, mul_one, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Every weakly regular bent function with sign $\varepsilon = 1$ and $p \equiv 1 \pmod 4$ is
regular bent (`S1`). -/
theorem isRegularBent_of_isWeaklyRegularBent_one {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {Fq : Type*} [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq] {f fStar : Fq → ZMod p}
    (hf : IsWeaklyRegularBent p f fStar 1) : IsRegularBent p f := by
  refine ⟨fStar, fun lam ↦ ?_⟩
  obtain ⟨r, hr⟩ := Nat.even_iff.mpr (by omega : ((p - 1) / 2) % 2 = 0)
  have hI4 : Complex.I ^ 4 = 1 := by norm_num
  have hsqrt : sqrtPStar p = (Real.sqrt p : ℂ) := by
    rw [sqrtPStar_def, hr, show (r + r) ^ 2 = 4 * r ^ 2 by ring, pow_mul, hI4, one_pow, one_mul]
  have hrpow : Real.sqrt p ^ Module.finrank (ZMod p) Fq = Real.sqrt (Fintype.card Fq) := by
    rw [← FiniteField.pow_finrank_eq_card p Fq, Nat.cast_pow]
    symm
    rw [Real.sqrt_eq_iff_mul_self_eq (pow_nonneg (Nat.cast_nonneg p) _)
      (pow_nonneg (Real.sqrt_nonneg p) _), ← pow_two, ← pow_mul, mul_comm _ 2, pow_mul,
      Real.sq_sqrt (Nat.cast_nonneg p)]
  rw [hf.2 lam, Int.cast_one, one_mul, hsqrt, ← Complex.ofReal_pow, hrpow]

/-- Every weakly regular bent function is bent (`S1`). -/
theorem IsWeaklyRegularBent.isBent {p : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod p) Fq] {f fStar : Fq → ZMod p} {ε : ℤ}
    (hf : IsWeaklyRegularBent p f fStar ε) : IsBent p f := by
  rw [isWeaklyRegularBent_def] at hf
  rw [isBent_def]
  obtain ⟨hε, hwalsh⟩ := hf
  intro lam
  have hnorm_eps : ‖(ε : ℂ)‖ = 1 := by
    rcases hε with rfl | rfl <;> simp
  rw [hwalsh lam, norm_mul, norm_mul, hnorm_eps, one_mul, norm_pow, norm_sqrtPStar,
    norm_stdAddChar, mul_one, ← pow_mul, mul_comm (Module.finrank (ZMod p) Fq) 2, pow_mul,
    Real.sq_sqrt (Nat.cast_nonneg p), ← Nat.cast_pow, FiniteField.pow_finrank_eq_card p Fq]

private lemma complex_I_pow_sq (k : ℕ) : Complex.I ^ (k ^ 2) = Complex.I ^ (k % 2) := by
  rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hmod : (r + r) % 2 = 0 := by omega
    have hsq : (r + r) ^ 2 = 4 * r ^ 2 := by ring
    rw [hmod, pow_zero, hsq, pow_mul, show Complex.I ^ 4 = 1 by norm_num, one_pow]
  · have hmod : (2 * r + 1) % 2 = 1 := by omega
    have hsq : (2 * r + 1) ^ 2 = 4 * (r ^ 2 + r) + 1 := by ring
    rw [hmod, pow_one, hsq, pow_add, pow_mul, show Complex.I ^ 4 = 1 by norm_num,
      one_pow, one_mul, pow_one]

private lemma sqrtPStar_pow_eq_ksw {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) :
    sqrtPStar p ^ n =
      (-1 : ℂ) ^ (((p - 1) / 2) * (n / 2)) * BooleanFunction.kswBaseFactor p n *
        Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) := by
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  rw [sqrtPStar_def, mul_pow, complex_I_pow_sq,
    BooleanFunction.I_pow_pred_div_two_mod_two_pow hp_odd n, ← Complex.ofReal_pow,
    ← Real.rpow_natCast (Real.sqrt p) n, Real.sqrt_eq_rpow (p : ℝ),
    ← Real.rpow_mul (Nat.cast_nonneg p)]
  congr 2
  ring

private lemma isWeaklyRegularBent_paryWalsh_ksw {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {Fq : Type*} [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsWeaklyRegularBent p f fStar ε) :
    ∃ s : Bool, ∀ lam : Fq,
      BooleanFunction.paryWalshTransform (Algebra.traceForm (ZMod p) Fq) f lam =
        (if s then 1 else -1) *
          BooleanFunction.kswBaseFactor p (Module.finrank (ZMod p) Fq) *
          Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) Fq : ℝ) / 2)) *
          BooleanFunction.pRootOfUnityZMod p (fStar lam) := by
  let m := Module.finrank (ZMod p) Fq
  let σ : ℤ := ε * (-1 : ℤ) ^ (((p - 1) / 2) * (m / 2))
  let s : Bool := decide (σ = 1)
  have hσ_pm : σ = 1 ∨ σ = -1 := by
    rcases hf.1 with hε | hε <;>
      rcases Nat.even_or_odd (((p - 1) / 2) * (m / 2)) with hk | hk
    · left; simp [σ, hε, hk.neg_one_pow]
    · right; simp [σ, hε, hk.neg_one_pow]
    · right; simp [σ, hε, hk.neg_one_pow]
    · left; simp [σ, hε, hk.neg_one_pow]
  have hs_eq : (if s then (1 : ℂ) else -1) = (σ : ℂ) := by
    rcases hσ_pm with h1 | hm1
    · simp [s, h1]
    · simp [s, hm1]
  refine ⟨s, fun lam ↦ ?_⟩
  rw [← walshTransform_eq_paryWalshTransform, hf.2 lam,
    sqrtPStar_pow_eq_ksw hp2 (Module.finrank (ZMod p) Fq),
    BooleanFunction.pRootOfUnityZMod_eq_stdAddChar, hs_eq]
  dsimp only [σ, m]
  push_cast
  ring

/-- For an odd prime $p$, `IsWeaklyRegularBent p f fStar ε` implies the canonical
`BooleanFunction.IsWeaklyRegularBent (Algebra.traceForm (ZMod p) Fq) f` predicate. -/
theorem IsWeaklyRegularBent.isPAryWeaklyRegularBent {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {Fq : Type*} [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsWeaklyRegularBent p f fStar ε) :
    BooleanFunction.IsWeaklyRegularBent (Algebra.traceForm (ZMod p) Fq) f := by
  rw [BooleanFunction.isWeaklyRegularBent_iff]
  obtain ⟨s, hs⟩ := isWeaklyRegularBent_paryWalsh_ksw hp2 hf
  refine ⟨hf.isBent, s, fun lam ↦ ?_⟩
  exact (BooleanFunction.eq_paryBentSign_and_paryBentDual_of_eq hp2 (hs lam)).1

/-- For an odd prime $p$, the dual $f^*$ in `IsWeaklyRegularBent p f fStar ε` equals the canonical
KSW dual `BooleanFunction.paryBentDual (Algebra.traceForm (ZMod p) Fq) f`. -/
theorem IsWeaklyRegularBent.paryBentDual_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {Fq : Type*} [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsWeaklyRegularBent p f fStar ε) :
    fStar = BooleanFunction.paryBentDual (Algebra.traceForm (ZMod p) Fq) f := by
  obtain ⟨s, hs⟩ := isWeaklyRegularBent_paryWalsh_ksw hp2 hf
  funext lam
  exact ((BooleanFunction.eq_paryBentSign_and_paryBentDual_of_eq hp2 (hs lam)).2).symm

/-- For an odd prime $p$, `BooleanFunction.IsWeaklyRegularBent (Algebra.traceForm (ZMod p) Fq) f`
is equivalent to the existence of `fStar` and `ε` satisfying `IsWeaklyRegularBent p f fStar ε`.
-/
theorem paryWeaklyRegularBent_iff_exists {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {Fq : Type*} [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq] (f : Fq → ZMod p) :
    BooleanFunction.IsWeaklyRegularBent (Algebra.traceForm (ZMod p) Fq) f ↔
      ∃ fStar ε, IsWeaklyRegularBent p f fStar ε := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · obtain ⟨hf_bent, s, hs⟩ := BooleanFunction.isWeaklyRegularBent_iff.mp hf
    let m := Module.finrank (ZMod p) Fq
    let ε : ℤ := (if s then 1 else -1) * (-1 : ℤ) ^ (((p - 1) / 2) * (m / 2))
    have hε_pm : ε = 1 ∨ ε = -1 := by
      cases s <;> rcases Nat.even_or_odd (((p - 1) / 2) * (m / 2)) with hk | hk
      · right; simp [ε, hk.neg_one_pow]
      · left; simp [ε, hk.neg_one_pow]
      · left; simp [ε, hk.neg_one_pow]
      · right; simp [ε, hk.neg_one_pow]
    refine ⟨BooleanFunction.paryBentDual (Algebra.traceForm (ZMod p) Fq) f, ε, hε_pm,
      fun lam ↦ ?_⟩
    rw [walshTransform_eq_paryWalshTransform,
      BooleanFunction.paryWalshTransform_eq_ksw hp2 hf_bent lam, hs lam,
      sqrtPStar_pow_eq_ksw hp2 m, BooleanFunction.pRootOfUnityZMod_eq_stdAddChar]
    have hsq1 : ((-1 : ℂ) ^ (((p - 1) / 2) * (m / 2))) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have hε_coe : (ε : ℂ) = (if s then 1 else -1) * (-1 : ℂ) ^ (((p - 1) / 2) * (m / 2)) := by
      dsimp only [ε]
      cases s <;> simp
    rw [hε_coe]
    calc (if s then (1 : ℂ) else -1) *
          BooleanFunction.kswBaseFactor p (Module.finrank (ZMod p) Fq) *
          Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) Fq : ℝ) / 2)) *
          ZMod.stdAddChar
            (BooleanFunction.paryBentDual (Algebra.traceForm (ZMod p) Fq) f lam)
        = (if s then (1 : ℂ) else -1) *
            (((-1 : ℂ) ^ (((p - 1) / 2) * (m / 2))) ^ 2) *
            BooleanFunction.kswBaseFactor p m *
            Complex.ofReal ((p : ℝ) ^ ((m : ℝ) / 2)) *
            ZMod.stdAddChar
              (BooleanFunction.paryBentDual (Algebra.traceForm (ZMod p) Fq) f lam) := by
          rw [hsq1, mul_one]
      _ = ((if s then (1 : ℂ) else -1) * (-1 : ℂ) ^ (((p - 1) / 2) * (m / 2))) *
            ((-1 : ℂ) ^ (((p - 1) / 2) * (m / 2)) * BooleanFunction.kswBaseFactor p m *
              Complex.ofReal ((p : ℝ) ^ ((m : ℝ) / 2))) *
            ZMod.stdAddChar
              (BooleanFunction.paryBentDual (Algebra.traceForm (ZMod p) Fq) f lam) := by
          ring
  · rintro ⟨fStar, ε, hf⟩
    exact hf.isPAryWeaklyRegularBent hp2

/-- Extract `IsWeaklyRegularBent` from `IsRF`. -/
theorem IsRF.isWeaklyRegularBent {p : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod p) Fq] {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) :
    IsWeaklyRegularBent p f fStar ε :=
  (isRF_def p f fStar ε).mp hf |>.1

/-- Extract `f 0 = 0` from `IsRF`. -/
theorem IsRF.map_zero {p : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod p) Fq] {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) :
    f 0 = 0 :=
  (isRF_def p f fStar ε).mp hf |>.2.1

/-- Even symmetry `f (-x) = f x` for functions in `IsRF` when `p ≠ 2`. -/
theorem IsRF.map_neg {p : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod p) Fq] {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (x : Fq) :
    f (-x) = f x := by
  obtain ⟨_, _, kf, _, hkf_even, _, hhom⟩ := (isRF_def p f fStar ε).mp hf
  have hm1 : (-1 : ZMod p) ≠ 0 := by
    intro h0
    have h1 : (1 : ZMod p) = 0 := by simpa using congrArg Neg.neg h0
    exact (Fact.out : p.Prime).ne_one (ZMod.one_eq_zero_iff.mp h1)
  have hneg := hhom (-1 : ZMod p) hm1 x
  rw [neg_one_smul, hkf_even.neg_one_pow, one_mul] at hneg
  exact hneg

/-- For $f \in \mathcal{RF}$ ($p \ne 2$), the dual vanishes at $0$: $f^*(0) = 0$ (`S1`). -/
theorem fStar_zero_eq_zero {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {Fq : Type*} [Field Fq]
    [Fintype Fq] [Algebra (ZMod p) Fq] {f fStar : Fq → ZMod p} {ε : ℤ}
    (hf : IsRF p f fStar ε) : fStar 0 = 0 := by
  classical
  by_contra hne
  have := cyclotomicField_isCyclotomicExtension p
  let F := CyclotomicField p ℚ
  let hζ := zeta_spec p ℚ F
  let z0 : 𝓞 F := hζ.toInteger
  have hz0_prim : IsPrimitiveRoot z0 p := hζ.toInteger_isPrimitiveRoot
  have hz0_pow : z0 ^ p = 1 := hz0_prim.pow_eq_one
  let e : Fq ≃ Fin (Fintype.card Fq) := Fintype.equivFin Fq
  let S : Finset Fq := Finset.univ.filter (fun x : Fq ↦ e x < e (-x))
  let S' : Finset Fq := S.image (fun x : Fq ↦ -x)
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    rw [← Nat.cast_two, ZMod.natCast_eq_zero_iff] at h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h0)
  have hx_ne_neg : ∀ x : Fq, x ≠ 0 → x ≠ -x := by
    intro x hx hneg
    have h2x : (2 : ZMod p) • x = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hneg
    have h0 := smul_eq_zero.mp h2x
    exact hx (h0.resolve_left h2ne0)
  have hdisj : Disjoint S S' := by
    rw [Finset.disjoint_left]
    intro y hyS hyS'
    rw [Finset.mem_image] at hyS'
    rcases hyS' with ⟨x, hxS, rfl⟩
    have hx1 : e x < e (-x) := (Finset.mem_filter.mp hxS).2
    have hy1 : e (-x) < e (- -x) := (Finset.mem_filter.mp hyS).2
    rw [neg_neg] at hy1
    exact (lt_asymm hx1 hy1).elim
  have hunion : S ∪ S' = Finset.univ.erase (0 : Fq) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_erase, S, S']
    constructor
    · rintro (hx | ⟨y, hy, rfl⟩)
      · refine ⟨fun h0 ↦ ?_, trivial⟩
        subst h0; simp at hx
      · refine ⟨fun h0 ↦ ?_, trivial⟩
        have hy0 : y = 0 := neg_eq_zero.mp h0
        subst hy0; simp at hy
    · rintro ⟨hx0, _⟩
      have hne_ex : e x ≠ e (-x) := fun h ↦ hx_ne_neg x hx0 (e.injective h)
      rcases lt_or_gt_of_ne hne_ex with hlt | hgt
      · exact Or.inl hlt
      · refine Or.inr ⟨-x, by simpa [neg_neg] using hgt, neg_neg x⟩
  let embInt : 𝓞 F →+* ℂ := (cyclotomicComplexEmbedding p).toRingHom.comp (algebraMap (𝓞 F) F)
  have hz0_alg : algebraMap (𝓞 F) F z0 = zeta p ℚ F := rfl
  have hz0_emb : ∀ a : ZMod p, embInt (z0 ^ a.val) = ZMod.stdAddChar a := fun a ↦ by
    dsimp only [embInt]
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, hz0_alg,
      cyclotomicComplexEmbedding_zeta_pow]
  let B : 𝓞 F := ∑ x ∈ S, z0 ^ (f x).val
  let A : 𝓞 F := 1 + 2 * B
  have hemb_A : embInt A = walshTransform p f 0 := by
    have hwalsh0 : walshTransform p f 0 = ∑ x : Fq, ZMod.stdAddChar (f x) := by
      simp [walshTransform_def]
    rw [hwalsh0, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fq)), ← hunion,
      Finset.sum_union hdisj, hf.map_zero, AddChar.map_zero_eq_one]
    have hS' : ∑ x ∈ S', ZMod.stdAddChar (f x) = ∑ x ∈ S, ZMod.stdAddChar (f x) := by
      rw [Finset.sum_image (fun a _ b _ h ↦ neg_inj.mp h)]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [hf.map_neg x]
    rw [hS', ← two_mul]
    simp only [A, B, map_add, map_one, map_mul, map_ofNat, map_sum, hz0_emb]
  let m := Module.finrank (ZMod p) Fq
  let r := m / 2
  let k : ZMod p := fStar 0
  have hk_ne : k ≠ 0 := hne
  let quadGaussInt : 𝓞 F :=
    ∑ u : (ZMod p)ˣ, quadraticChar (ZMod p) (u : ZMod p) • z0 ^ u.val.val
  have hqg_coe : embInt quadGaussInt = sqrtPStar p := by
    have h1 : (quadGaussInt : F) = quadGaussElem p := by
      rw [quadGaussElem_def]
      dsimp only [quadGaussInt]
      change algebraMap (𝓞 F) F (∑ u : (ZMod p)ˣ,
        quadraticChar (ZMod p) (u : ZMod p) • z0 ^ u.val.val) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [zsmul_eq_mul, map_mul, map_intCast, map_pow, hz0_alg]
    change cyclotomicComplexEmbedding p (quadGaussInt : F) = sqrtPStar p
    rw [h1, cyclotomicComplexEmbedding_quadGaussElem p hp2]
  have hwalsh_eq := (hf.isWeaklyRegularBent).2 0
  let rhs : 𝓞 F :=
    if Even m then
      (ε * pStar p ^ r : ℤ) • z0 ^ k.val
    else
      (ε * pStar p ^ r : ℤ) • (quadGaussInt * z0 ^ k.val)
  have hemb_rhs : embInt rhs = walshTransform p f 0 := by
    rw [hwalsh_eq]
    by_cases hm : Even m
    · simp only [rhs, hm, ite_true, zsmul_eq_mul, map_mul, map_intCast, hz0_emb]
      have hsqp := sqrtPStar_even_pow (p := p) hm
      dsimp only [m, r] at hsqp ⊢
      rw [hsqp]
      push_cast
      ring
    · have hodd : Odd m := Nat.not_even_iff_odd.mp hm
      have hm_eq : m = 2 * r + 1 := by
        have := Nat.div_add_mod m 2
        have hmod := Nat.odd_iff.mp hodd
        omega
      have hsqp : sqrtPStar p ^ m = ((pStar p ^ r : ℤ) : ℂ) * sqrtPStar p := by
        rw [hm_eq, pow_add, pow_one, sqrtPStar_even_pow (p := p) ⟨r, by ring⟩,
          show (2 * r) / 2 = r by omega]
      simp only [rhs, hm, ite_false, zsmul_eq_mul, map_mul, map_intCast, hqg_coe, hz0_emb]
      dsimp only [m, r] at hsqp ⊢
      rw [hsqp]
      push_cast
      ring
  have hA_eq_rhs : A = rhs := by
    apply Subtype.val_injective
    apply (cyclotomicComplexEmbedding p).injective
    exact hemb_A.trans hemb_rhs.symm
  have hp3 : 3 ≤ p := by
    have := hp.out.two_le
    omega
  have hk_lt : k.val < p := ZMod.val_lt k
  have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk_ne (by
    rw [← ZMod.natCast_zmod_val k, h, Nat.cast_zero])
  let j : Fin (p - 1) := if k.val = 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hj_ne : j.1 + 1 ≠ k.val := by
    dsimp only [j]
    split_ifs with h <;> dsimp <;> omega
  have hlhs_mod2 : (((cyclotomicIntBasis p).repr A j : ℤ) : ZMod 2) = 1 := by
    have h2B : (2 : 𝓞 F) * B = (2 : ℤ) • B := by simp [zsmul_eq_mul]
    have hrepr : (cyclotomicIntBasis p).repr A j = -1 + 2 * (cyclotomicIntBasis p).repr B j := by
      dsimp only [A]
      rw [map_add, h2B, map_zsmul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, cyclotomicIntBasis_repr_one]
    rw [hrepr, Int.cast_add, Int.cast_neg, Int.cast_one, Int.cast_mul,
      show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul, add_zero]
    decide
  have hrhs_mod2 : (((cyclotomicIntBasis p).repr rhs j : ℤ) : ZMod 2) = 0 := by
    by_cases hm : Even m
    · simp only [rhs, hm, ite_true, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [cyclotomicIntBasis_repr_zeta_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h hk_ne),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hj_ne), mul_zero, Int.cast_zero]
    · simp only [rhs, hm, ite_false, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hmul_sum : quadGaussInt * z0 ^ k.val =
          ∑ y : ZMod p, quadraticChar (ZMod p) (y - k) • z0 ^ y.val := by
        dsimp only [quadGaussInt]
        rw [Finset.sum_mul]
        let s : Finset (ZMod p) := Finset.univ.filter fun x ↦ IsUnit x
        have hstep1 : (∑ u : (ZMod p)ˣ, (quadraticChar (ZMod p) (u : ZMod p) • z0 ^ u.val.val) *
              z0 ^ k.val) =
            ∑ x : ZMod p, quadraticChar (ZMod p) x • z0 ^ (x + k).val := by
          calc (∑ u : (ZMod p)ˣ,
                (quadraticChar (ZMod p) (u : ZMod p) • z0 ^ u.val.val) * z0 ^ k.val)
              = ∑ x ∈ s, quadraticChar (ZMod p) x • z0 ^ (x + k).val := by
                  refine Finset.sum_bij (fun u _ ↦ (u : ZMod p))
                    (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
                    (fun _ _ _ _ h ↦ Units.ext h)
                    (fun x hx ↦ ⟨Units.mk0 x (isUnit_iff_ne_zero.mp (Finset.mem_filter.mp hx).2),
                      Finset.mem_univ _, rfl⟩)
                    (fun u _ ↦ ?_)
                  simp only [zsmul_eq_mul, mul_assoc, ← pow_add]
                  congr 1
                  refine pow_eq_pow_of_modEq ?_ hz0_pow
                  rw [← ZMod.natCast_eq_natCast_iff]
                  simp
            _ = ∑ x : ZMod p, quadraticChar (ZMod p) x • z0 ^ (x + k).val := by
                  refine Finset.sum_subset (Finset.subset_univ s) fun x _ hx ↦ ?_
                  have hx0 : x = 0 := by
                    by_contra hne0
                    exact hx (Finset.mem_filter.mpr
                      ⟨Finset.mem_univ x, isUnit_iff_ne_zero.mpr hne0⟩)
                  subst hx0
                  simp
        rw [hstep1]
        refine Fintype.sum_equiv (Equiv.addRight k) _ _ fun x ↦ ?_
        simp
      have hrepr_prod : (cyclotomicIntBasis p).repr (quadGaussInt * z0 ^ k.val) j =
          quadraticChar (ZMod p) (-k) * (-1) +
            quadraticChar (ZMod p) (((j.1 + 1 : ℕ) : ZMod p) - k) * 1 := by
        rw [hmul_sum, map_sum]
        simp only [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_apply']
        let y0 : ZMod p := ((j.1 + 1 : ℕ) : ZMod p)
        have hy0_val : y0.val = j.1 + 1 := by
          dsimp only [y0]
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have hy0_ne : y0 ≠ 0 := by
          intro h0
          have hv := congrArg ZMod.val h0
          rw [hy0_val, ZMod.val_zero] at hv
          omega
        have hzero : ∀ y : ZMod p, y ≠ 0 → y ≠ y0 →
            quadraticChar (ZMod p) (y - k) * (cyclotomicIntBasis p).repr (z0 ^ y.val) j = 0 := by
          intro y hy1 hy2
          rw [cyclotomicIntBasis_repr_zeta_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h hy1)]
          have hne_val : j.1 + 1 ≠ y.val := by
            intro heq
            apply hy2
            rw [← ZMod.natCast_zmod_val y, ← heq]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_val), mul_zero]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hy0_ne, Finset.mem_univ y0⟩)]
        have hrem : ∑ y ∈ (Finset.univ.erase (0 : ZMod p)).erase y0,
            quadraticChar (ZMod p) (y - k) * (cyclotomicIntBasis p).repr (z0 ^ y.val) j = 0 := by
          refine Finset.sum_eq_zero fun y hy ↦ ?_
          have hy' := Finset.mem_erase.mp hy
          have hy'' := Finset.mem_erase.mp hy'.2
          exact hzero y hy''.1 hy'.1
        rw [hrem, add_zero]
        have h0val : (cyclotomicIntBasis p).repr (z0 ^ (0 : ZMod p).val) j = -1 := by
          rw [ZMod.val_zero, pow_zero, cyclotomicIntBasis_repr_one]
        have hy0val : (cyclotomicIntBasis p).repr (z0 ^ y0.val) j = 1 := by
          rw [cyclotomicIntBasis_repr_zeta_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h hy0_ne),
            hy0_val, ite_eq_left rfl]
        rw [h0val, hy0val, zero_sub]
      rw [hrepr_prod]
      have hk_neg_ne : -k ≠ 0 := neg_ne_zero.mpr hk_ne
      have hy0_k_ne : ((j.1 + 1 : ℕ) : ZMod p) - k ≠ 0 := by
        intro h0
        have heq := sub_eq_zero.mp h0
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
        exact hj_ne hv
      have hz2_1 : (quadraticChar (ZMod p) (-k) : ZMod 2) = 1 := by
        rcases quadraticChar_dichotomy hk_neg_ne with h | h <;> rw [h] <;> decide
      have hz2_2 : (quadraticChar (ZMod p) (((j.1 + 1 : ℕ) : ZMod p) - k) : ZMod 2) = 1 := by
        rcases quadraticChar_dichotomy hy0_k_ne with h | h <;> rw [h] <;> decide
      push_cast
      rw [show ((j.1 : ZMod p) + 1) = ((j.1 + 1 : ℕ) : ZMod p) by push_cast; rfl, hz2_1, hz2_2]
      ring
  rw [hA_eq_rhs] at hlhs_mod2
  rw [hlhs_mod2] at hrhs_mod2
  exact absurd hrhs_mod2 (by decide)

/-- At $\lambda = 0$, the Walsh transform of $f \in \mathcal{RF}$ is
$\mathcal{W}_f(0) = \varepsilon \sqrt{p^*}^m$ (`LX3`). -/
theorem walshTransform_zero_of_isRF {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {Fq : Type*} [Field Fq]
    [Fintype Fq] [Algebra (ZMod p) Fq] {f fStar : Fq → ZMod p} {ε : ℤ}
    (hf : IsRF p f fStar ε) :
    walshTransform p f 0 = (ε : ℂ) * sqrtPStar p ^ Module.finrank (ZMod p) Fq := by
  rw [(hf.isWeaklyRegularBent).2 0, fStar_zero_eq_zero hp2 hf, AddChar.map_zero_eq_one, mul_one]

/-- Galois conjugation of the shifted Walsh sum for $z \in \mathbb{F}_p^*$:
$\sum_{x \in \mathbb{F}_q} \zeta_p^{z(f(x) - \mathrm{Tr}_1^m(\lambda x))} =
\varepsilon \eta_1(z)^m \sqrt{p^*}^m \zeta_p^{z f^*(\lambda)}$ (`S1`, `LX3`). -/
theorem sum_stdAddChar_mul_walsh {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {Fq : Type*} [Field Fq]
    [Fintype Fq] [Algebra (ZMod p) Fq] {f fStar : Fq → ZMod p} {ε : ℤ}
    (hf : IsWeaklyRegularBent p f fStar ε) {z : ZMod p} (hz : z ≠ 0) (lam : Fq) :
    ∑ x : Fq, ZMod.stdAddChar (z * (f x - Algebra.trace (ZMod p) Fq (lam * x))) =
      (ε : ℂ) * (quadraticChar (ZMod p) z : ℂ) ^ Module.finrank (ZMod p) Fq *
        sqrtPStar p ^ Module.finrank (ZMod p) Fq * ZMod.stdAddChar (z * fStar lam) := by
  let u : (ZMod p)ˣ := Units.mk0 z hz
  have hgal := congrArg (galSigma p u) (hf.2 lam)
  rw [walshTransform_def, map_sum] at hgal
  simp only [galSigma_stdAddChar, map_mul, map_intCast, map_pow, Units.val_mk0, u] at hgal
  rw [← map_pow, galSigma_sqrtPStar_pow p hp2 u (Module.finrank (ZMod p) Fq)] at hgal
  simpa [u, mul_assoc] using hgal

/-- Specialization of `sum_stdAddChar_mul_walsh` when $m = [\mathbb{F}_q : \mathbb{F}_p]$ is
even (`S1`). -/
theorem sum_stdAddChar_mul_walsh_of_even {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {Fq : Type*}
    [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq] {f fStar : Fq → ZMod p} {ε : ℤ}
    (hf : IsWeaklyRegularBent p f fStar ε) (hm : Even (Module.finrank (ZMod p) Fq))
    {z : ZMod p} (hz : z ≠ 0) (lam : Fq) :
    ∑ x : Fq, ZMod.stdAddChar (z * (f x - Algebra.trace (ZMod p) Fq (lam * x))) =
      (ε : ℂ) * sqrtPStar p ^ Module.finrank (ZMod p) Fq * ZMod.stdAddChar (z * fStar lam) := by
  rw [sum_stdAddChar_mul_walsh hp2 hf hz lam]
  obtain ⟨r, hr⟩ := hm
  have hsq : quadraticChar (ZMod p) z ^ Module.finrank (ZMod p) Fq = 1 := by
    rw [hr, ← two_mul, pow_mul, quadraticChar_sq_one hz, one_pow]
  rw [← Int.cast_pow, hsq, Int.cast_one, mul_one]

private lemma sum_stdAddChar_neg_trace_mul_zero {p : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [Algebra (ZMod p) Fq] :
    ∑ a : Fq, ZMod.stdAddChar (-Algebra.trace (ZMod p) Fq (a * 0)) = (Fintype.card Fq : ℂ) := by
  simp

private lemma sum_stdAddChar_neg_trace_mul_ne_zero {p : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [Algebra (ZMod p) Fq] {x : Fq} (hx : x ≠ 0) :
    ∑ a : Fq, ZMod.stdAddChar (-Algebra.trace (ZMod p) Fq (a * x)) = 0 := by
  have : CharP Fq p := (RingHom.charP_iff_charP (algebraMap (ZMod p) Fq) p).mp inferInstance
  let _ : DecidableEq Fq := Classical.decEq Fq
  have heq : ∑ a : Fq, FiniteField.traceAddChar p Fq (-x * a) =
      ∑ a : Fq, ZMod.stdAddChar (-Algebra.trace (ZMod p) Fq (a * x)) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← AddChar.FiniteField.stdAddChar_eq_traceAddChar Fq p, stdAddChar_eq_zmod_trace,
      neg_mul, mul_comm x a, map_neg]
  rw [← heq, FiniteField.sum_traceAddChar_mul p (Fq := Fq) (-x),
    ite_eq_right (neg_ne_zero.mpr hx)]

/-- Character sum of the dual $f^*$:
$\sum_{a \in \mathbb{F}_{p^m}} \zeta_p^{f^*(a)} = \varepsilon \eta_1(-1)^m \sqrt{p^*}^m$
(`LX3`). -/
theorem sum_stdAddChar_dual_of_isRF {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {Fq : Type*}
    [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq] {f fStar : Fq → ZMod p} {ε : ℤ}
    (hf : IsRF p f fStar ε) :
    ∑ a : Fq, ZMod.stdAddChar (fStar a) =
      (ε : ℂ) * (quadraticChar (ZMod p) (-1) : ℂ) ^ Module.finrank (ZMod p) Fq *
        sqrtPStar p ^ Module.finrank (ZMod p) Fq := by
  let m := Module.finrank (ZMod p) Fq
  have hsum_walsh : ∑ a : Fq, walshTransform p f a = (Fintype.card Fq : ℂ) := by
    simp only [walshTransform_def]
    rw [Finset.sum_comm]
    have hterm : ∀ x : Fq,
        ∑ a : Fq, ZMod.stdAddChar (f x - Algebra.trace (ZMod p) Fq (a * x)) =
          ZMod.stdAddChar (f x) *
            ∑ a : Fq, ZMod.stdAddChar (-Algebra.trace (ZMod p) Fq (a * x)) := by
      intro x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
    simp_rw [hterm]
    rw [Finset.sum_eq_single (0 : Fq)]
    · rw [hf.map_zero, AddChar.map_zero_eq_one, one_mul, sum_stdAddChar_neg_trace_mul_zero]
    · intro x _ hx
      rw [sum_stdAddChar_neg_trace_mul_ne_zero hx, mul_zero]
    · intro h; exact absurd (Finset.mem_univ (0 : Fq)) h
  have hsum_dual : ∑ a : Fq, walshTransform p f a =
      (ε : ℂ) * sqrtPStar p ^ m * ∑ a : Fq, ZMod.stdAddChar (fStar a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ (hf.isWeaklyRegularBent).2 a
  have hmul : (ε : ℂ) * sqrtPStar p ^ m * ∑ a : Fq, ZMod.stdAddChar (fStar a) =
      ((p : ℂ) ^ m) := by
    rw [← hsum_dual, hsum_walsh, ← FiniteField.pow_finrank_eq_card p Fq]
    push_cast
    rfl
  have hfactor : (ε : ℂ) * sqrtPStar p ^ m ≠ 0 := by
    refine mul_ne_zero ?_ (pow_ne_zero _ ?_)
    · rcases (hf.isWeaklyRegularBent).1 with rfl | rfl <;> norm_num
    · rw [sqrtPStar_def]
      refine mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) ?_
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hp.out.pos))
  have hneg1 : (quadraticChar (ZMod p) (-1) : ℂ) = (-1 : ℂ) ^ ((p - 1) / 2) := by
    have hchar : ringChar (ZMod p) ≠ 2 := by simpa [ZMod.ringChar_zmod_n] using hp2
    rw [quadraticChar_neg_one hchar, ZMod.card]
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
    have hχ4 : ZMod.χ₄ p = (-1 : ℤ) ^ ((p - 1) / 2) := by
      rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
      · have hval : (p : ZMod 4) = 1 := by
          rw [← ZMod.natCast_mod, h1, Nat.cast_one]
        have hev : Even ((p - 1) / 2) := Nat.even_iff.mpr (by omega)
        rw [hval, show ZMod.χ₄ 1 = 1 by decide, hev.neg_one_pow]
      · have hval : (p : ZMod 4) = 3 := by
          rw [← ZMod.natCast_mod, h3]; rfl
        have hodd : Odd ((p - 1) / 2) := Nat.odd_iff.mpr (by omega)
        rw [hval, show ZMod.χ₄ 3 = -1 by decide, hodd.neg_one_pow]
    rw [hχ4]
    push_cast
    rfl
  have hcheck : (ε : ℂ) * sqrtPStar p ^ m *
      ((ε : ℂ) * (quadraticChar (ZMod p) (-1) : ℂ) ^ m * sqrtPStar p ^ m) = (p : ℂ) ^ m := by
    have heps2 : (ε : ℂ) ^ 2 = 1 := by
      rcases (hf.isWeaklyRegularBent).1 with rfl | rfl <;> norm_num
    have hsq2 : sqrtPStar p ^ m * sqrtPStar p ^ m = (pStar p : ℂ) ^ m := by
      rw [← mul_pow, ← sq, sqrtPStar_sq]
    have hpstar : (pStar p : ℂ) = (quadraticChar (ZMod p) (-1) : ℂ) * (p : ℂ) := by
      rw [pStar_def, hneg1]
      push_cast
      rfl
    have hchar2 : (quadraticChar (ZMod p) (-1) : ℂ) ^ 2 = 1 := by
      rw [← Int.cast_pow, quadraticChar_sq_one (by
        intro h0
        have h1 : (1 : ZMod p) = 0 := by simpa using congrArg Neg.neg h0
        exact hp.out.ne_one (ZMod.one_eq_zero_iff.mp h1)), Int.cast_one]
    calc (ε : ℂ) * sqrtPStar p ^ m *
          ((ε : ℂ) * (quadraticChar (ZMod p) (-1) : ℂ) ^ m * sqrtPStar p ^ m)
        = ((ε : ℂ) ^ 2) * (quadraticChar (ZMod p) (-1) : ℂ) ^ m *
            (sqrtPStar p ^ m * sqrtPStar p ^ m) := by ring
      _ = 1 * (quadraticChar (ZMod p) (-1) : ℂ) ^ m *
            ((quadraticChar (ZMod p) (-1) : ℂ) * p) ^ m := by
            rw [heps2, hsq2, hpstar]
      _ = ((quadraticChar (ZMod p) (-1) : ℂ) ^ 2) ^ m * (p : ℂ) ^ m := by ring
      _ = (p : ℂ) ^ m := by rw [hchar2, one_pow, one_mul]
  exact mul_left_cancel₀ hfactor (hmul.trans hcheck.symm)

private lemma sum_stdAddChar_mul_dual_of_isRF {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {Fq : Type*} [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq] {f fStar : Fq → ZMod p} {ε : ℤ}
    (hf : IsRF p f fStar ε) {z : ZMod p} (hz : z ≠ 0) :
    ∑ a : Fq, ZMod.stdAddChar (z * fStar a) =
      (ε : ℂ) * (quadraticChar (ZMod p) (-1) : ℂ) ^ Module.finrank (ZMod p) Fq *
        (quadraticChar (ZMod p) z : ℂ) ^ Module.finrank (ZMod p) Fq *
          sqrtPStar p ^ Module.finrank (ZMod p) Fq := by
  let u : (ZMod p)ˣ := Units.mk0 z hz
  have hgal := congrArg (galSigma p u) (sum_stdAddChar_dual_of_isRF hp2 hf)
  rw [map_sum] at hgal
  simp only [galSigma_stdAddChar, Units.val_mk0, map_mul, map_intCast, map_pow, u] at hgal
  rw [← map_pow, galSigma_sqrtPStar_pow p hp2 u (Module.finrank (ZMod p) Fq)] at hgal
  simpa [u, mul_assoc] using hgal

private lemma card_dual_mul_p_eq {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {Fq : Type*}
    [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (lam : ZMod p) :
    (p : ℂ) * (#{a : Fq | fStar a = lam} : ℂ) =
      (p : ℂ) ^ Module.finrank (ZMod p) Fq +
        (ε : ℂ) * (quadraticChar (ZMod p) (-1) : ℂ) ^ Module.finrank (ZMod p) Fq *
          sqrtPStar p ^ Module.finrank (ZMod p) Fq *
          ∑ z ∈ Finset.univ.erase (0 : ZMod p),
            (quadraticChar (ZMod p) z : ℂ) ^ Module.finrank (ZMod p) Fq *
              ZMod.stdAddChar (-z * lam) := by
  let m := Module.finrank (ZMod p) Fq
  have hchar_orth : ∀ a : Fq,
      ∑ z : ZMod p, ZMod.stdAddChar (z * (fStar a - lam)) =
        if fStar a = lam then (p : ℂ) else 0 := by
    intro a
    by_cases ha : fStar a = lam
    · simp [ha, ZMod.card]
    · have hne : fStar a - lam ≠ 0 := sub_ne_zero.mpr ha
      have hψ : ZMod.stdAddChar.mulShift (fStar a - lam) ≠ 1 :=
        (ZMod.isPrimitive_stdAddChar p) hne
      have hsum := AddChar.sum_eq_zero_of_ne_one hψ
      have heq : ∑ z : ZMod p, ZMod.stdAddChar (z * (fStar a - lam)) =
          ∑ z : ZMod p, (ZMod.stdAddChar.mulShift (fStar a - lam)) z := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        simp [AddChar.mulShift_apply, mul_comm z]
      rw [heq, hsum, ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]
  have hlhs : ∑ z : ZMod p, ZMod.stdAddChar (-z * lam) *
      ∑ a : Fq, ZMod.stdAddChar (z * fStar a) =
      (p : ℂ) * (#{a : Fq | fStar a = lam} : ℂ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ a : Fq,
        ∑ z : ZMod p, ZMod.stdAddChar (-z * lam) * ZMod.stdAddChar (z * fStar a) =
          ∑ z : ZMod p, ZMod.stdAddChar (z * (fStar a - lam)) := by
      intro a
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [hinner, hchar_orth, Finset.sum_ite, Finset.sum_const, smul_zero,
      add_zero, nsmul_eq_mul, mul_comm _ (p : ℂ)]
  rw [← hlhs, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  have hz0 : ZMod.stdAddChar (-(0 : ZMod p) * lam) *
        ∑ a : Fq, ZMod.stdAddChar ((0 : ZMod p) * fStar a) =
      (p : ℂ) ^ m := by
    dsimp only [m]
    simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, one_mul, ← FiniteField.pow_finrank_eq_card p Fq,
      Nat.cast_pow]
  rw [hz0]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz_ne : z ≠ 0 := (Finset.mem_erase.mp hz).1
  rw [sum_stdAddChar_mul_dual_of_isRF hp2 hf hz_ne]
  ring

/-- Lemma `LX3(1)` (complex form): value distribution of $f^*$ when $m = [\mathbb{F}_q :
\mathbb{F}_p]$ is even (`LX3`). -/
theorem card_dual_eq_of_isRF_even {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {Fq : Type*}
    [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε)
    (hm : Even (Module.finrank (ZMod p) Fq)) (lam : ZMod p) :
    (#{a : Fq | fStar a = lam} : ℂ) =
      if lam = 0 then
        (p : ℂ) ^ (Module.finrank (ZMod p) Fq - 1) +
          (ε : ℂ) * ((p : ℂ) - 1) * (sqrtPStar p ^ Module.finrank (ZMod p) Fq / p)
      else
        (p : ℂ) ^ (Module.finrank (ZMod p) Fq - 1) -
          (ε : ℂ) * (sqrtPStar p ^ Module.finrank (ZMod p) Fq / p) := by
  let m := Module.finrank (ZMod p) Fq
  have hm_pos : 0 < m := Module.finrank_pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hmul := card_dual_mul_p_eq hp2 hf lam
  obtain ⟨r, hr⟩ := hm
  have hchar_m : (quadraticChar (ZMod p) (-1) : ℂ) ^ m = 1 := by
    have hm1 : (-1 : ZMod p) ≠ 0 := by
      intro h0
      have h1 : (1 : ZMod p) = 0 := by simpa using congrArg Neg.neg h0
      exact hp.out.ne_one (ZMod.one_eq_zero_iff.mp h1)
    dsimp only [m]
    rw [hr, ← two_mul, pow_mul, ← Int.cast_pow, quadraticChar_sq_one hm1, Int.cast_one, one_pow]
  have hterm_m : ∀ z ∈ Finset.univ.erase (0 : ZMod p),
      (quadraticChar (ZMod p) z : ℂ) ^ m * ZMod.stdAddChar (-z * lam) =
        ZMod.stdAddChar (-z * lam) := by
    intro z hz
    have hz0 := (Finset.mem_erase.mp hz).1
    dsimp only [m]
    rw [hr, ← two_mul, pow_mul, ← Int.cast_pow, quadraticChar_sq_one hz0, Int.cast_one,
      one_pow, one_mul]
  rw [hchar_m, mul_one, Finset.sum_congr rfl hterm_m] at hmul
  have hp_pow : (p : ℂ) ^ m = (p : ℂ) * (p : ℂ) ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hm_pos]
  apply mul_left_cancel₀ hp_ne
  rw [hmul, hp_pow]
  by_cases hlam : lam = 0
  · subst hlam
    simp only [ite_true, mul_zero, AddChar.map_zero_eq_one,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub hp.out.pos, Nat.cast_one]
    dsimp only [m]
    field_simp [hp_ne]
  · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hlam)]
    have hψ : ZMod.stdAddChar.mulShift (-lam) ≠ 1 :=
      (ZMod.isPrimitive_stdAddChar p) (neg_ne_zero.mpr hlam)
    have hsum_er := AddChar.sum_erase_zero_of_ne_one hψ
    have heq : ∑ z ∈ Finset.univ.erase (0 : ZMod p), ZMod.stdAddChar (-z * lam) =
        ∑ z ∈ Finset.univ.erase (0 : ZMod p), (ZMod.stdAddChar.mulShift (-lam)) z := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [AddChar.mulShift_apply]
      congr 1; ring
    rw [heq, hsum_er]
    dsimp only [m]
    field_simp [hp_ne]
    ring

/-- Lemma `LX3(1)` (integer form): exact $\mathbb{Z}$-valued dual fiber counts when $m$ is
even (`LX3`). -/
theorem card_dual_eq_int_of_isRF_even {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {Fq : Type*}
    [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε)
    (hm : Even (Module.finrank (ZMod p) Fq)) (lam : ZMod p) :
    (#{a : Fq | fStar a = lam} : ℤ) =
      if lam = 0 then
        (p : ℤ) ^ (Module.finrank (ZMod p) Fq - 1) +
          ε * ((p : ℤ) - 1) *
            ((-1 : ℤ) ^ (((p - 1) / 2) * (Module.finrank (ZMod p) Fq / 2)) *
              (p : ℤ) ^ (Module.finrank (ZMod p) Fq / 2 - 1))
      else
        (p : ℤ) ^ (Module.finrank (ZMod p) Fq - 1) -
          ε * ((-1 : ℤ) ^ (((p - 1) / 2) * (Module.finrank (ZMod p) Fq / 2)) *
            (p : ℤ) ^ (Module.finrank (ZMod p) Fq / 2 - 1)) := by
  let m := Module.finrank (ZMod p) Fq
  have hm_pos : 0 < m := Module.finrank_pos
  obtain ⟨r, hr⟩ := hm
  have hm_ge2 : 2 ≤ m := by omega
  have hr_eq : m / 2 = r := by omega
  have hr_pos : 0 < r := by omega
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hdiv : sqrtPStar p ^ m / (p : ℂ) =
      ((((-1 : ℤ) ^ (((p - 1) / 2) * (m / 2)) * (p : ℤ) ^ (m / 2 - 1) : ℤ) : ℂ)) := by
    rw [sqrtPStar_even_pow (p := p) ⟨r, hr⟩, pStar_def, mul_pow, ← pow_mul, hr_eq]
    have hp_pow : (p : ℤ) ^ r = (p : ℤ) ^ (r - 1) * (p : ℤ) := by
      rw [← pow_succ, Nat.sub_add_cancel hr_pos]
    rw [hp_pow]
    push_cast
    field_simp [hp_ne]
  have hC := card_dual_eq_of_isRF_even hp2 hf ⟨r, hr⟩ lam
  rw [hdiv] at hC
  apply Int.cast_injective (α := ℂ)
  simpa using hC

/-- Specialization of `card_dual_eq_int_of_isRF_even` when `#Fq = p ^ eTot ℓ k`, expressed
directly in terms of `spsDivP p ℓ k` (`LX3(1)`). -/
theorem card_dual_eq_int_of_isRF_eTot {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {f fStar : Fq → ZMod p}
    {ε : ℤ} (hf : IsRF p f fStar ε) (lam : ZMod p) :
    (#{a : Fq | fStar a = lam} : ℤ) =
      if lam = 0 then
        (p : ℤ) ^ (eTot ℓ k - 1) + ε * ((p : ℤ) - 1) * spsDivP p ℓ k
      else
        (p : ℤ) ^ (eTot ℓ k - 1) - ε * spsDivP p ℓ k := by
  have hm : Module.finrank (ZMod p) Fq = eTot ℓ k := finrank_zmod_eq_eTot hcard
  have hev : Even (Module.finrank (ZMod p) Fq) := hm ▸ even_eTot hℓ hℓ2 hk
  have hZ := card_dual_eq_int_of_isRF_even hp2 hf hev lam
  rw [hm, ← eHalf_def, ← spsDivP_def] at hZ
  exact hZ

/-- Lemma `LX3(2)` (complex form): value distribution of $f^*$ when $m = [\mathbb{F}_q :
\mathbb{F}_p]$ is odd (`LX3`). -/
theorem card_dual_eq_of_isRF_odd {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {Fq : Type*}
    [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε)
    (hm : Odd (Module.finrank (ZMod p) Fq)) (lam : ZMod p) :
    (#{a : Fq | fStar a = lam} : ℂ) =
      if lam = 0 then (p : ℂ) ^ (Module.finrank (ZMod p) Fq - 1)
      else if quadraticChar (ZMod p) lam = 1 then
        (p : ℂ) ^ (Module.finrank (ZMod p) Fq - 1) +
          (ε : ℂ) * (quadraticChar (ZMod p) (-1) : ℂ) *
            sqrtPStar p ^ (Module.finrank (ZMod p) Fq - 1)
      else
        (p : ℂ) ^ (Module.finrank (ZMod p) Fq - 1) -
          (ε : ℂ) * (quadraticChar (ZMod p) (-1) : ℂ) *
            sqrtPStar p ^ (Module.finrank (ZMod p) Fq - 1) := by
  let m := Module.finrank (ZMod p) Fq
  have hm_pos : 0 < m := Module.finrank_pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hm1_ne : (-1 : ZMod p) ≠ 0 := by
    intro h0
    have h1 : (1 : ZMod p) = 0 := by simpa using congrArg Neg.neg h0
    exact hp.out.ne_one (ZMod.one_eq_zero_iff.mp h1)
  have hmul := card_dual_mul_p_eq hp2 hf lam
  obtain ⟨r, hr⟩ := hm
  have hchar_m : (quadraticChar (ZMod p) (-1) : ℂ) ^ m = (quadraticChar (ZMod p) (-1) : ℂ) := by
    dsimp only [m]
    rw [hr, pow_add, pow_one, pow_mul, ← Int.cast_pow,
      quadraticChar_sq_one hm1_ne, Int.cast_one, one_pow, one_mul]
  have hterm_m : ∀ z ∈ Finset.univ.erase (0 : ZMod p),
      (quadraticChar (ZMod p) z : ℂ) ^ m * ZMod.stdAddChar (-z * lam) =
        (quadraticChar (ZMod p) z : ℂ) * ZMod.stdAddChar (-z * lam) := by
    intro z hz
    have hz0 := (Finset.mem_erase.mp hz).1
    dsimp only [m]
    rw [hr, pow_add, pow_one, pow_mul, ← Int.cast_pow,
      quadraticChar_sq_one hz0, Int.cast_one, one_pow, one_mul]
  rw [hchar_m, Finset.sum_congr rfl hterm_m] at hmul
  have hp_pow : (p : ℂ) ^ m = (p : ℂ) * (p : ℂ) ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hm_pos]
  apply mul_left_cancel₀ hp_ne
  rw [hmul, hp_pow]
  by_cases hlam : lam = 0
  · subst hlam
    simp only [ite_true, mul_zero, AddChar.map_zero_eq_one, mul_one]
    have hsum0 : ∑ z ∈ Finset.univ.erase (0 : ZMod p), (quadraticChar (ZMod p) z : ℂ) = 0 := by
      have hchar : ringChar (ZMod p) ≠ 2 := by simpa [ZMod.ringChar_zmod_n] using hp2
      have htot := quadraticChar_sum_zero hchar
      have heq : ∑ z ∈ Finset.univ.erase (0 : ZMod p), quadraticChar (ZMod p) z =
          ∑ z : ZMod p, quadraticChar (ZMod p) z := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), quadraticChar_zero,
          zero_add]
      have h0 : ∑ z ∈ Finset.univ.erase (0 : ZMod p), quadraticChar (ZMod p) z = 0 :=
        heq.trans htot
      exact_mod_cast (by simpa [← Int.cast_sum] using congrArg (Int.cast (R := ℂ)) h0 :
        (∑ z ∈ Finset.univ.erase (0 : ZMod p), (quadraticChar (ZMod p) z : ℂ)) = 0)
    rw [hsum0, mul_zero, add_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlam)]
    have hmlam_ne : -lam ≠ 0 := neg_ne_zero.mpr hlam
    have hgauss : ∑ z ∈ Finset.univ.erase (0 : ZMod p),
        (quadraticChar (ZMod p) z : ℂ) * ZMod.stdAddChar (-z * lam) =
        (quadraticChar (ZMod p) (-1) : ℂ) * (quadraticChar (ZMod p) lam : ℂ) * sqrtPStar p := by
      have h1 : ∑ z ∈ Finset.univ.erase (0 : ZMod p),
          (quadraticChar (ZMod p) z : ℂ) * ZMod.stdAddChar (-z * lam) =
          ∑ y ∈ Finset.univ.erase (0 : ZMod p),
            (quadraticChar (ZMod p) ((-lam)⁻¹ * y) : ℂ) * ZMod.stdAddChar y := by
        refine Finset.sum_bij (fun z _ ↦ -lam * z) (fun z hz ↦ ?_) (fun a _ b _ hab ↦ ?_)
          (fun y hy ↦ ?_) (fun z _ ↦ ?_)
        · exact Finset.mem_erase.mpr
            ⟨mul_ne_zero hmlam_ne (Finset.mem_erase.mp hz).1, Finset.mem_univ _⟩
        · exact mul_left_cancel₀ hmlam_ne hab
        · refine ⟨(-lam)⁻¹ * y, Finset.mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero hmlam_ne)
            (Finset.mem_erase.mp hy).1, Finset.mem_univ _⟩, by
            rw [← mul_assoc, mul_inv_cancel₀ hmlam_ne, one_mul]⟩
        · rw [← mul_assoc, inv_mul_cancel₀ hmlam_ne, one_mul]
          congr 2; ring
      rw [h1]
      have h2 : ∑ y ∈ Finset.univ.erase (0 : ZMod p),
          (quadraticChar (ZMod p) ((-lam)⁻¹ * y) : ℂ) * ZMod.stdAddChar y =
          (quadraticChar (ZMod p) (-lam)⁻¹ : ℂ) *
            ∑ y ∈ Finset.univ.erase (0 : ZMod p),
              (quadraticChar (ZMod p) y : ℂ) * ZMod.stdAddChar y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [map_mul (quadraticChar (ZMod p)), Int.cast_mul, mul_assoc]
      rw [h2]
      have h3 : ∑ y ∈ Finset.univ.erase (0 : ZMod p),
          (quadraticChar (ZMod p) y : ℂ) * ZMod.stdAddChar y = sqrtPStar p := by
        rw [← gaussSum_quadraticChar_zmod_eq_sqrtPStar p hp2, gaussSum]
        calc (∑ y ∈ Finset.univ.erase (0 : ZMod p),
                (quadraticChar (ZMod p) y : ℂ) * ZMod.stdAddChar y)
            = ∑ y : ZMod p, (quadraticChar (ZMod p) y : ℂ) * ZMod.stdAddChar y := by
                refine Finset.sum_subset (Finset.subset_univ _) ?_
                intro y _ hy
                have hy0 : y = 0 := by
                  by_contra hne
                  exact hy (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ y⟩)
                subst hy0
                simp
          _ = ∑ a : ZMod p,
                ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) a) *
                  ZMod.stdAddChar a := by simp
      have hinv : quadraticChar (ZMod p) (-lam)⁻¹ =
          quadraticChar (ZMod p) (-1) * quadraticChar (ZMod p) lam := by
        have hsq_inv : quadraticChar (ZMod p) (-lam)⁻¹ = quadraticChar (ZMod p) (-lam) := by
          have hmul1 : quadraticChar (ZMod p) (-lam)⁻¹ * quadraticChar (ZMod p) (-lam) = 1 := by
            rw [← map_mul, inv_mul_cancel₀ hmlam_ne, map_one]
          rcases quadraticChar_dichotomy (inv_ne_zero hmlam_ne) with h | h <;>
            rcases quadraticChar_dichotomy hmlam_ne with h' | h' <;>
            rw [h, h'] at hmul1 ⊢ <;> omega
        rw [hsq_inv, show -lam = (-1) * lam by ring, map_mul]
      rw [h3, hinv, Int.cast_mul]
    rw [hgauss]
    have hsqrt_prod : sqrtPStar p ^ m * sqrtPStar p =
        sqrtPStar p ^ (m - 1) * (pStar p : ℂ) := by
      have hm_eq : m + 1 = (m - 1) + 2 := by omega
      rw [← pow_succ, hm_eq, pow_add, sqrtPStar_sq]
    have hpstar_eq : (pStar p : ℂ) = (quadraticChar (ZMod p) (-1) : ℂ) * (p : ℂ) := by
      have hchar : ringChar (ZMod p) ≠ 2 := by simpa [ZMod.ringChar_zmod_n] using hp2
      have hneg1 : (quadraticChar (ZMod p) (-1) : ℂ) = (-1 : ℂ) ^ ((p - 1) / 2) := by
        rw [quadraticChar_neg_one hchar, ZMod.card]
        have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
        have hχ4 : ZMod.χ₄ p = (-1 : ℤ) ^ ((p - 1) / 2) := by
          rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
          · have hval : (p : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, h1, Nat.cast_one]
            have hev : Even ((p - 1) / 2) := Nat.even_iff.mpr (by omega)
            rw [hval, show ZMod.χ₄ 1 = 1 by decide, hev.neg_one_pow]
          · have hval : (p : ZMod 4) = 3 := by rw [← ZMod.natCast_mod, h3]; rfl
            have hodd : Odd ((p - 1) / 2) := Nat.odd_iff.mpr (by omega)
            rw [hval, show ZMod.χ₄ 3 = -1 by decide, hodd.neg_one_pow]
        rw [hχ4]; push_cast; rfl
      rw [pStar_def, hneg1]; push_cast; rfl
    have hsq_neg1 : (quadraticChar (ZMod p) (-1) : ℂ) * (quadraticChar (ZMod p) (-1) : ℂ) = 1 := by
      rw [← Int.cast_mul, ← sq, quadraticChar_sq_one hm1_ne, Int.cast_one]
    have hprod_simp :
        (ε : ℂ) * (quadraticChar (ZMod p) (-1) : ℂ) * sqrtPStar p ^ m *
            ((quadraticChar (ZMod p) (-1) : ℂ) * (quadraticChar (ZMod p) lam : ℂ) * sqrtPStar p) =
          (p : ℂ) * ((ε : ℂ) * (quadraticChar (ZMod p) lam : ℂ) *
            (quadraticChar (ZMod p) (-1) : ℂ) * sqrtPStar p ^ (m - 1)) := by
      calc (ε : ℂ) * (quadraticChar (ZMod p) (-1) : ℂ) * sqrtPStar p ^ m *
            ((quadraticChar (ZMod p) (-1) : ℂ) * (quadraticChar (ZMod p) lam : ℂ) * sqrtPStar p)
          = (ε : ℂ) * ((quadraticChar (ZMod p) (-1) : ℂ) * (quadraticChar (ZMod p) (-1) : ℂ)) *
              (quadraticChar (ZMod p) lam : ℂ) * (sqrtPStar p ^ m * sqrtPStar p) := by ring
        _ = (ε : ℂ) * 1 * (quadraticChar (ZMod p) lam : ℂ) *
              (sqrtPStar p ^ (m - 1) * ((quadraticChar (ZMod p) (-1) : ℂ) * (p : ℂ))) := by
            rw [hsq_neg1, hsqrt_prod, hpstar_eq]
        _ = (p : ℂ) * ((ε : ℂ) * (quadraticChar (ZMod p) lam : ℂ) *
              (quadraticChar (ZMod p) (-1) : ℂ) * sqrtPStar p ^ (m - 1)) := by ring
    rw [hprod_simp]
    rcases quadraticChar_dichotomy hlam with hq | hq
    · rw [hq, ite_eq_left rfl]
      dsimp only [m]
      simp only [Int.cast_one, mul_one]
      ring
    · rw [hq, ite_eq_right (by decide : (-1 : ℤ) ≠ 1)]
      dsimp only [m]
      simp only [Int.cast_neg, Int.cast_one]
      ring

/-- Lemma `LX3(2)` (integer form): exact $\mathbb{Z}$-valued dual fiber counts when $m$ is
odd (`LX3`). -/
theorem card_dual_eq_int_of_isRF_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {Fq : Type*}
    [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε)
    (hm : Odd (Module.finrank (ZMod p) Fq)) (lam : ZMod p) :
    (#{a : Fq | fStar a = lam} : ℤ) =
      if lam = 0 then (p : ℤ) ^ (Module.finrank (ZMod p) Fq - 1)
      else if quadraticChar (ZMod p) lam = 1 then
        (p : ℤ) ^ (Module.finrank (ZMod p) Fq - 1) +
          ε * quadraticChar (ZMod p) (-1) *
            pStar p ^ ((Module.finrank (ZMod p) Fq - 1) / 2)
      else
        (p : ℤ) ^ (Module.finrank (ZMod p) Fq - 1) -
          ε * quadraticChar (ZMod p) (-1) *
            pStar p ^ ((Module.finrank (ZMod p) Fq - 1) / 2) := by
  obtain ⟨r, hr⟩ := hm
  have hev : Even (Module.finrank (ZMod p) Fq - 1) := ⟨r, by omega⟩
  have hC := card_dual_eq_of_isRF_odd hp2 hf ⟨r, hr⟩ lam
  rw [sqrtPStar_even_pow hev] at hC
  apply Int.cast_injective (α := ℂ)
  simpa using hC

end BentFunctions

end Papers.arxiv_2510_25578
