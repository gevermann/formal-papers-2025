module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: César Bautista-Ramos, "Multiple breaks of
   log-concavity in the independence polynomials of trees", arXiv:2511.00334,
   https://arxiv.org/abs/2511.00334. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Equivalence of Generating-Function Sequences Modulo $x^m$

This module formalizes coefficientwise exact-order ($\Theta$) asymptotic equivalence modulo $x^m$
for sequences of formal power series in $\mathbb{R}\llbracket X \rrbracket$ indexed by a natural
number parameter $t \to \infty$, together with preservation under addition, multiplication,
powers, and finite sums for sequences of eventually nonnegative power series, as well as
elementary polynomial-versus-exponential asymptotic building blocks. All declarations hold under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_00334.IsEventuallyNonnegSeries`: each coefficient sequence
  $t \mapsto a_k(t)$ is eventually nonnegative as $t \to \infty$.
* `Papers.arxiv_2511_00334.SeriesThetaMod`: coefficientwise exact-order equivalence
  $S_A(x) \asymp S_B(x) \pmod{x^m}$, requiring $a_k(t) = \Theta(b_k(t))$ for all $k < m$.
* `Papers.arxiv_2511_00334.mkSeries`, `Papers.arxiv_2511_00334.polySeqToSeries`: constructors
  turning coefficient families and integer-polynomial sequences into power-series sequences.
* `Papers.arxiv_2511_00334.SeriesThetaMod.add`, `Papers.arxiv_2511_00334.SeriesThetaMod.mul`,
  `Papers.arxiv_2511_00334.seriesThetaMod_add_and_mul`: compatibility of $\asymp \pmod{x^m}$
  with sums and Cauchy products of eventually nonnegative generating functions.
* `Papers.arxiv_2511_00334.isTheta_add_nonneg`,
  `Papers.arxiv_2511_00334.isTheta_sum_nonneg`,
  `Papers.arxiv_2511_00334.isTheta_add_right_of_isBigO`,
  `Papers.arxiv_2511_00334.isTheta_add_left_of_isBigO`,
  `Papers.arxiv_2511_00334.isTheta_sub_of_isLittleO`,
  `Papers.arxiv_2511_00334.isTheta_sum_eq_max_term`: exact-order compatibility and absorption
  helpers for eventually nonnegative sequences.
* `Papers.arxiv_2511_00334.isTheta_choose_pow`,
  `Papers.arxiv_2511_00334.isTheta_choose_mul_pow`,
  `Papers.arxiv_2511_00334.isTheta_two_pow_mul_sub`,
  `Papers.arxiv_2511_00334.isTheta_two_pow_sub`,
  `Papers.arxiv_2511_00334.isLittleO_pow_two_pow`,
  `Papers.arxiv_2511_00334.isLittleO_pow_mul_two_pow_of_lt`,
  `Papers.arxiv_2511_00334.isLittleO_two_pow_of_lt`,
  `Papers.arxiv_2511_00334.isBigO_pow_mul_two_pow_of_le`,
  `Papers.arxiv_2511_00334.eventually_pos_of_isTheta_two_pow`,
  `Papers.arxiv_2511_00334.eventually_sub_pos_of_isTheta_two_pow_of_lt`: binomial, polynomial,
  and exponential asymptotic estimates.

## Source correspondence

* Definition 4 (`TreeMultipleBLCarXiv.tex`, lines 223–225, `arXiv:2511.00334`):
  `IsEventuallyNonnegSeries`, `SeriesThetaMod`.
* Equivalence-relation remark (`TreeMultipleBLCarXiv.tex`, line 228, `arXiv:2511.00334`):
  `SeriesThetaMod.refl`, `SeriesThetaMod.symm`, `SeriesThetaMod.trans`,
  `seriesThetaMod_equivalence`.
* Proposition 1 (`TreeMultipleBLCarXiv.tex`, lines 230–237, `arXiv:2511.00334`):
  `SeriesThetaMod.add`, `SeriesThetaMod.mul`, `seriesThetaMod_add_and_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_00334

open Asymptotics Filter
open scoped BigOperators

/-! ### Sequences of Eventually Nonnegative Power Series and Equivalence Modulo $x^m$ -/

/-- A sequence of formal power series $S : \mathbb{N} \to \mathbb{R}\llbracket X \rrbracket$ is
eventually nonnegative if for every degree $k$, its $k$-th coefficient is eventually nonnegative
along `Filter.atTop`. -/
@[nolint defsWithUnderscore]
def IsEventuallyNonnegSeries (S : ℕ → PowerSeries ℝ) : Prop :=
  ∀ k : ℕ, ∀ᶠ t in atTop, 0 ≤ PowerSeries.coeff k (S t)

theorem isEventuallyNonnegSeries_def (S : ℕ → PowerSeries ℝ) :
    IsEventuallyNonnegSeries S = ∀ k : ℕ, ∀ᶠ t in atTop, 0 ≤ PowerSeries.coeff k (S t) := by
  rfl

@[simp]
theorem isEventuallyNonnegSeries_iff {S : ℕ → PowerSeries ℝ} :
    IsEventuallyNonnegSeries S ↔ ∀ k : ℕ, ∀ᶠ t in atTop, 0 ≤ PowerSeries.coeff k (S t) := by
  rfl

/-- Asymptotic equivalence of power-series sequences modulo $x^m$: for every $k < m$, the $k$-th
coefficient of $S(t)$ has the same exact asymptotic order $\Theta$ as the $k$-th coefficient of
$T(t)$ as $t \to \infty$. -/
@[nolint defsWithUnderscore]
def SeriesThetaMod (m : ℕ) (S T : ℕ → PowerSeries ℝ) : Prop :=
  ∀ k < m, (fun t ↦ PowerSeries.coeff k (S t)) =Θ[atTop] (fun t ↦ PowerSeries.coeff k (T t))

theorem seriesThetaMod_def (m : ℕ) (S T : ℕ → PowerSeries ℝ) :
    SeriesThetaMod m S T =
      ∀ k < m, (fun t ↦ PowerSeries.coeff k (S t)) =Θ[atTop]
        (fun t ↦ PowerSeries.coeff k (T t)) := by
  rfl

@[simp]
theorem seriesThetaMod_iff {m : ℕ} {S T : ℕ → PowerSeries ℝ} :
    SeriesThetaMod m S T ↔
      ∀ k < m, (fun t ↦ PowerSeries.coeff k (S t)) =Θ[atTop]
        (fun t ↦ PowerSeries.coeff k (T t)) := by
  rfl

/-- Any two power-series sequences are trivially asymptotically equivalent modulo $x^0$. -/
theorem seriesThetaMod_zero (S T : ℕ → PowerSeries ℝ) : SeriesThetaMod 0 S T := by
  intro k hk
  exact absurd hk (Nat.not_lt_zero k)

/-- Extracts the coefficientwise `IsTheta` relation at degree $k < m$. -/
theorem SeriesThetaMod.coeff_isTheta {m k : ℕ} {S T : ℕ → PowerSeries ℝ}
    (h : SeriesThetaMod m S T) (hk : k < m) :
    (fun t ↦ PowerSeries.coeff k (S t)) =Θ[atTop] (fun t ↦ PowerSeries.coeff k (T t)) :=
  h k hk

/-- Constructs a sequence of real formal power series from its coefficient functions
$a : \mathbb{N} \to \mathbb{N} \to \mathbb{R}$, sending $t$ to $\sum_{k \ge 0} a_k(t) X^k$. -/
@[nolint defsWithUnderscore]
noncomputable def mkSeries (a : ℕ → ℕ → ℝ) (t : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun k ↦ a k t

theorem mkSeries_def (a : ℕ → ℕ → ℝ) :
    mkSeries a = fun t ↦ PowerSeries.mk fun k ↦ a k t := by
  rfl

theorem mkSeries_apply (a : ℕ → ℕ → ℝ) (t : ℕ) :
    mkSeries a t = PowerSeries.mk fun k ↦ a k t := by
  rfl

@[simp]
theorem coeff_mkSeries (a : ℕ → ℕ → ℝ) (t k : ℕ) :
    PowerSeries.coeff k (mkSeries a t) = a k t :=
  PowerSeries.coeff_mk k _

/-- Embeds a sequence of integer polynomials $P : \mathbb{N} \to \mathbb{Z}[X]$ into a sequence of
real formal power series $\mathbb{N} \to \mathbb{R}\llbracket X \rrbracket$. -/
@[nolint defsWithUnderscore]
noncomputable def polySeqToSeries (P : ℕ → Polynomial ℤ) (t : ℕ) : PowerSeries ℝ :=
  ((P t).map (Int.castRingHom ℝ)).toPowerSeries

theorem polySeqToSeries_def (P : ℕ → Polynomial ℤ) :
    polySeqToSeries P = fun t ↦ ((P t).map (Int.castRingHom ℝ)).toPowerSeries := by
  rfl

theorem polySeqToSeries_apply (P : ℕ → Polynomial ℤ) (t : ℕ) :
    polySeqToSeries P t = ((P t).map (Int.castRingHom ℝ)).toPowerSeries := by
  rfl

@[simp]
theorem coeff_polySeqToSeries (P : ℕ → Polynomial ℤ) (t k : ℕ) :
    PowerSeries.coeff k (polySeqToSeries P t) = ((P t).coeff k : ℝ) := by
  simp [polySeqToSeries]

/-- Embedding integer-polynomial sequences commutes with pointwise addition. -/
theorem polySeqToSeries_add (P Q : ℕ → Polynomial ℤ) (t : ℕ) :
    polySeqToSeries (fun n ↦ P n + Q n) t = polySeqToSeries P t + polySeqToSeries Q t := by
  simp [polySeqToSeries, Polynomial.map_add, Polynomial.coe_add]

/-- Embedding integer-polynomial sequences commutes with pointwise multiplication. -/
theorem polySeqToSeries_mul (P Q : ℕ → Polynomial ℤ) (t : ℕ) :
    polySeqToSeries (fun n ↦ P n * Q n) t = polySeqToSeries P t * polySeqToSeries Q t := by
  simp [polySeqToSeries, Polynomial.map_mul, Polynomial.coe_mul]

/-- Embedding integer-polynomial sequences commutes with pointwise powers. -/
theorem polySeqToSeries_pow (P : ℕ → Polynomial ℤ) (n t : ℕ) :
    polySeqToSeries (fun s ↦ P s ^ n) t = polySeqToSeries P t ^ n := by
  simp [polySeqToSeries, Polynomial.map_pow, Polynomial.coe_pow]

/-- The constant polynomial sequence $1$ embeds to the constant power series $1$. -/
theorem polySeqToSeries_one (t : ℕ) :
    polySeqToSeries (fun _ ↦ 1) t = 1 := by
  simp [polySeqToSeries]

/-- The indeterminate polynomial sequence $X$ embeds to the power-series indeterminate $X$. -/
theorem polySeqToSeries_X (t : ℕ) :
    polySeqToSeries (fun _ ↦ Polynomial.X) t = PowerSeries.X := by
  simp [polySeqToSeries]

/-- Constant integer polynomials embed to constant real power series. -/
theorem polySeqToSeries_C (c : ℕ → ℤ) (t : ℕ) :
    polySeqToSeries (fun s ↦ Polynomial.C (c s)) t = PowerSeries.C (c t : ℝ) := by
  ext k
  rw [coeff_polySeqToSeries, PowerSeries.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

/-- Integer-cast constant polynomials embed to constant real power series. -/
theorem polySeqToSeries_intCast (c : ℕ → ℤ) (t : ℕ) :
    polySeqToSeries (fun s ↦ (c s : Polynomial ℤ)) t = PowerSeries.C (c t : ℝ) := by
  have h : (fun s ↦ (c s : Polynomial ℤ)) = fun s ↦ Polynomial.C (c s) :=
    funext fun s ↦ (Polynomial.C_eq_intCast (c s)).symm
  rw [h, polySeqToSeries_C]

/-- Natural-cast constant polynomials embed to constant real power series. -/
theorem polySeqToSeries_natCast (c : ℕ → ℕ) (t : ℕ) :
    polySeqToSeries (fun s ↦ (c s : Polynomial ℤ)) t = PowerSeries.C (c t : ℝ) := by
  have h : (fun s ↦ (c s : Polynomial ℤ)) = fun s ↦ ((c s : ℤ) : Polynomial ℤ) :=
    funext fun s ↦ (Int.cast_natCast (c s)).symm
  rw [h, polySeqToSeries_intCast, Int.cast_natCast]

/-! ### Equivalence Relation and Monotonicity Properties of `SeriesThetaMod` -/

/-- Asymptotic equivalence modulo $x^m$ is reflexive. -/
@[refl]
theorem SeriesThetaMod.refl (m : ℕ) (S : ℕ → PowerSeries ℝ) : SeriesThetaMod m S S :=
  fun _ _ ↦ isTheta_rfl

/-- Implicit-argument reflexivity of `SeriesThetaMod`. -/
theorem SeriesThetaMod.rfl {m : ℕ} {S : ℕ → PowerSeries ℝ} : SeriesThetaMod m S S :=
  SeriesThetaMod.refl m S

/-- Asymptotic equivalence modulo $x^m$ is symmetric. -/
@[symm]
theorem SeriesThetaMod.symm {m : ℕ} {S T : ℕ → PowerSeries ℝ} (h : SeriesThetaMod m S T) :
    SeriesThetaMod m T S :=
  fun k hk ↦ (h k hk).symm

/-- Symmetry of `SeriesThetaMod` as an equivalence. -/
theorem SeriesThetaMod.comm {m : ℕ} {S T : ℕ → PowerSeries ℝ} :
    SeriesThetaMod m S T ↔ SeriesThetaMod m T S :=
  ⟨SeriesThetaMod.symm, SeriesThetaMod.symm⟩

/-- Asymptotic equivalence modulo $x^m$ is transitive. -/
@[trans]
theorem SeriesThetaMod.trans {m : ℕ} {S T U : ℕ → PowerSeries ℝ}
    (hST : SeriesThetaMod m S T) (hTU : SeriesThetaMod m T U) :
    SeriesThetaMod m S U :=
  fun k hk ↦ (hST k hk).trans (hTU k hk)

/-- Transitivity instance enabling `calc` chains with `SeriesThetaMod m`. -/
@[nolint defsWithUnderscore]
instance instTransSeriesThetaMod (m : ℕ) :
    Trans (SeriesThetaMod m) (SeriesThetaMod m) (SeriesThetaMod m) where
  trans := SeriesThetaMod.trans

/-- Asymptotic equivalence modulo $x^m$ is an equivalence relation on power-series sequences. -/
theorem seriesThetaMod_equivalence (m : ℕ) : Equivalence (SeriesThetaMod m) :=
  ⟨SeriesThetaMod.refl m, SeriesThetaMod.symm, SeriesThetaMod.trans⟩

/-- Asymptotic equivalence modulo $x^m$ restricts to any smaller modulus $m' \le m$. -/
theorem SeriesThetaMod.of_le {m' m : ℕ} {S T : ℕ → PowerSeries ℝ}
    (hm : m' ≤ m) (h : SeriesThetaMod m S T) :
    SeriesThetaMod m' S T :=
  fun k hk ↦ h k (lt_of_lt_of_le hk hm)

/-- Eventual coefficientwise equality below degree $m$ implies `SeriesThetaMod m`. -/
theorem SeriesThetaMod.of_eventuallyEq {m : ℕ} {S T : ℕ → PowerSeries ℝ}
    (h : ∀ k < m, (fun t ↦ PowerSeries.coeff k (S t)) =ᶠ[atTop]
      (fun t ↦ PowerSeries.coeff k (T t))) :
    SeriesThetaMod m S T :=
  fun k hk ↦ (h k hk).isTheta

/-! ### Closure Properties of `IsEventuallyNonnegSeries` -/

private lemma eventually_finset_sum_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, ∀ᶠ t in atTop, 0 ≤ f i t) :
    ∀ᶠ t in atTop, 0 ≤ ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_nn := hf a (Finset.mem_insert_self a s)
    have hs_nn := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    filter_upwards [ha_nn, hs_nn] with t hta hts
    rw [Finset.sum_insert ha]
    exact add_nonneg hta hts

/-- The zero power-series sequence is eventually nonnegative. -/
theorem IsEventuallyNonnegSeries.zero : IsEventuallyNonnegSeries (fun _ ↦ 0) :=
  fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp

/-- The constant power-series sequence $1$ is eventually nonnegative. -/
theorem IsEventuallyNonnegSeries.one : IsEventuallyNonnegSeries (fun _ ↦ 1) := by
  intro k
  refine Filter.Eventually.of_forall fun _ ↦ ?_
  rw [PowerSeries.coeff_one]
  split_ifs <;> norm_num

/-- The indeterminate power-series sequence $X$ is eventually nonnegative. -/
theorem IsEventuallyNonnegSeries.X : IsEventuallyNonnegSeries (fun _ ↦ PowerSeries.X) := by
  intro k
  refine Filter.Eventually.of_forall fun _ ↦ ?_
  rw [PowerSeries.coeff_X]
  split_ifs <;> norm_num

/-- A sequence of constant power series `C (c t)` is eventually nonnegative whenever `c` is
eventually nonnegative. -/
theorem IsEventuallyNonnegSeries.C {c : ℕ → ℝ} (hc : ∀ᶠ t in atTop, 0 ≤ c t) :
    IsEventuallyNonnegSeries (fun t ↦ PowerSeries.C (c t)) := by
  intro k
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using hc
  · exact Filter.Eventually.of_forall fun t ↦ by simp [PowerSeries.coeff_C, hk]

/-- Eventual nonnegativity of power-series sequences is preserved under addition. -/
theorem IsEventuallyNonnegSeries.add {A B : ℕ → PowerSeries ℝ}
    (hA : IsEventuallyNonnegSeries A) (hB : IsEventuallyNonnegSeries B) :
    IsEventuallyNonnegSeries (fun t ↦ A t + B t) := by
  intro k
  filter_upwards [hA k, hB k] with t htA htB
  simpa using add_nonneg htA htB

/-- Eventual nonnegativity of power-series sequences is preserved under Cauchy multiplication. -/
theorem IsEventuallyNonnegSeries.mul {A B : ℕ → PowerSeries ℝ}
    (hA : IsEventuallyNonnegSeries A) (hB : IsEventuallyNonnegSeries B) :
    IsEventuallyNonnegSeries (fun t ↦ A t * B t) := by
  intro k
  have hsum : ∀ᶠ t in atTop,
      0 ≤ ∑ p ∈ Finset.antidiagonal k,
        PowerSeries.coeff p.1 (A t) * PowerSeries.coeff p.2 (B t) := by
    refine eventually_finset_sum_nonneg (Finset.antidiagonal k) fun p _ ↦ ?_
    filter_upwards [hA p.1, hB p.2] with t ht1 ht2
    exact mul_nonneg ht1 ht2
  simpa only [PowerSeries.coeff_mul] using hsum

/-- Eventual nonnegativity of power-series sequences is preserved under natural powers. -/
theorem IsEventuallyNonnegSeries.pow {A : ℕ → PowerSeries ℝ}
    (hA : IsEventuallyNonnegSeries A) (n : ℕ) :
    IsEventuallyNonnegSeries (fun t ↦ A t ^ n) := by
  induction n with
  | zero => simpa using IsEventuallyNonnegSeries.one
  | succ n ih =>
    simpa only [pow_succ] using ih.mul hA

/-- Scaling an eventually nonnegative power-series sequence by a nonnegative constant preserves
eventual nonnegativity. -/
theorem IsEventuallyNonnegSeries.const_mul {c : ℝ} (hc : 0 ≤ c) {A : ℕ → PowerSeries ℝ}
    (hA : IsEventuallyNonnegSeries A) :
    IsEventuallyNonnegSeries (fun t ↦ PowerSeries.C c * A t) :=
  (IsEventuallyNonnegSeries.C (Filter.Eventually.of_forall fun _ ↦ hc)).mul hA

/-- Eventual nonnegativity of power-series sequences is preserved under finite sums. -/
theorem IsEventuallyNonnegSeries.finsetSum {ι : Type*} (s : Finset ι)
    {A : ι → ℕ → PowerSeries ℝ} (hA : ∀ i ∈ s, IsEventuallyNonnegSeries (A i)) :
    IsEventuallyNonnegSeries (fun t ↦ ∑ i ∈ s, A i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha' := hA a (Finset.mem_insert_self a s)
    have hs' := ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha] using ha'.add hs'

/-- `mkSeries a` is eventually nonnegative when each coefficient function `a k` is eventually
nonnegative. -/
theorem IsEventuallyNonnegSeries.mkSeries {a : ℕ → ℕ → ℝ}
    (ha : ∀ k : ℕ, ∀ᶠ t in atTop, 0 ≤ a k t) :
    IsEventuallyNonnegSeries (mkSeries a) := by
  intro k
  simpa using ha k

/-- An integer-polynomial sequence with nonnegative coefficients embeds to an eventually
nonnegative power-series sequence. -/
theorem IsEventuallyNonnegSeries.of_polySeq_nonneg {P : ℕ → Polynomial ℤ}
    (hP : ∀ k t : ℕ, 0 ≤ (P t).coeff k) :
    IsEventuallyNonnegSeries (polySeqToSeries P) := by
  intro k
  refine Filter.Eventually.of_forall fun t ↦ ?_
  rw [coeff_polySeqToSeries]
  exact_mod_cast hP k t

/-! ### Nonnegative Exact-Order Helpers and Algebraic Compatibility Modulo $x^m$ -/

private lemma eventually_finset_forall_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, ∀ᶠ t in atTop, 0 ≤ f i t) :
    ∀ᶠ t in atTop, ∀ i ∈ s, 0 ≤ f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_nn := hf a (Finset.mem_insert_self a s)
    have hs_nn := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    filter_upwards [ha_nn, hs_nn] with t hta hts i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hta
    · exact hts i hi'

private lemma isBigO_left_add_of_eventually_nonneg {f g : ℕ → ℝ}
    (hf : ∀ᶠ t in atTop, 0 ≤ f t) (hg : ∀ᶠ t in atTop, 0 ≤ g t) :
    f =O[atTop] (fun t ↦ f t + g t) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hf, hg] with t hft hgt
  rw [one_mul, Real.norm_of_nonneg hft, Real.norm_of_nonneg (add_nonneg hft hgt)]
  linarith

/-- Exact-order $\Theta$ equivalence is preserved under pointwise addition of eventually
nonnegative real sequences. -/
theorem isTheta_add_nonneg {f₁ f₂ g₁ g₂ : ℕ → ℝ}
    (hf₁ : ∀ᶠ t in atTop, 0 ≤ f₁ t) (hf₂ : ∀ᶠ t in atTop, 0 ≤ f₂ t)
    (hg₁ : ∀ᶠ t in atTop, 0 ≤ g₁ t) (hg₂ : ∀ᶠ t in atTop, 0 ≤ g₂ t)
    (h₁ : f₁ =Θ[atTop] g₁) (h₂ : f₂ =Θ[atTop] g₂) :
    (fun t ↦ f₁ t + f₂ t) =Θ[atTop] (fun t ↦ g₁ t + g₂ t) := by
  have hg₁_le : g₁ =O[atTop] (fun t ↦ g₁ t + g₂ t) :=
    isBigO_left_add_of_eventually_nonneg hg₁ hg₂
  have hg₂_le : g₂ =O[atTop] (fun t ↦ g₁ t + g₂ t) := by
    simpa only [add_comm] using isBigO_left_add_of_eventually_nonneg hg₂ hg₁
  have hf₁_le : f₁ =O[atTop] (fun t ↦ f₁ t + f₂ t) :=
    isBigO_left_add_of_eventually_nonneg hf₁ hf₂
  have hf₂_le : f₂ =O[atTop] (fun t ↦ f₁ t + f₂ t) := by
    simpa only [add_comm] using isBigO_left_add_of_eventually_nonneg hf₂ hf₁
  exact ⟨(h₁.isBigO.trans hg₁_le).add (h₂.isBigO.trans hg₂_le),
    (h₁.isBigO_symm.trans hf₁_le).add (h₂.isBigO_symm.trans hf₂_le)⟩

/-- Exact-order $\Theta$ equivalence is preserved under finite sums of eventually nonnegative real
sequences. -/
theorem isTheta_sum_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, ∀ᶠ t in atTop, 0 ≤ f i t)
    (hg : ∀ i ∈ s, ∀ᶠ t in atTop, 0 ≤ g i t)
    (h : ∀ i ∈ s, f i =Θ[atTop] g i) :
    (fun t ↦ ∑ i ∈ s, f i t) =Θ[atTop] (fun t ↦ ∑ i ∈ s, g i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isTheta_rfl]
  | insert a s ha ih =>
    have hf_s : ∀ i ∈ s, ∀ᶠ t in atTop, 0 ≤ f i t :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hg_s : ∀ i ∈ s, ∀ᶠ t in atTop, 0 ≤ g i t :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have h_s : ∀ i ∈ s, f i =Θ[atTop] g i :=
      fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha] using
      isTheta_add_nonneg (hf a (Finset.mem_insert_self a s))
        (eventually_finset_sum_nonneg s hf_s)
        (hg a (Finset.mem_insert_self a s))
        (eventually_finset_sum_nonneg s hg_s)
        (h a (Finset.mem_insert_self a s)) (ih hf_s hg_s h_s)

/-- Adding an eventually nonnegative $O(f)$ term on the right preserves exact order $\Theta(f)$
when $f$ is eventually nonnegative. -/
theorem isTheta_add_right_of_isBigO {f g : ℕ → ℝ}
    (hf : ∀ᶠ t in atTop, 0 ≤ f t) (hg : ∀ᶠ t in atTop, 0 ≤ g t)
    (h : g =O[atTop] f) :
    (fun t ↦ f t + g t) =Θ[atTop] f :=
  ⟨(isBigO_refl f atTop).add h, isBigO_left_add_of_eventually_nonneg hf hg⟩

/-- Adding an eventually nonnegative $O(g)$ term on the left preserves the exact order $\Theta(g)$
when $g$ is eventually nonnegative. -/
theorem isTheta_add_left_of_isBigO {f g : ℕ → ℝ}
    (hf : ∀ᶠ t in atTop, 0 ≤ f t) (hg : ∀ᶠ t in atTop, 0 ≤ g t)
    (h : f =O[atTop] g) :
    (fun t ↦ f t + g t) =Θ[atTop] g := by
  simpa only [add_comm] using isTheta_add_right_of_isBigO hg hf h

/-- Subtracting a lower-order term $g = o(f)$ preserves the exact order $\Theta(f)$. -/
theorem isTheta_sub_of_isLittleO {f g : ℕ → ℝ} (h : g =o[atTop] f) :
    (fun t ↦ f t - g t) =Θ[atTop] f := by
  have h' : (f + fun t ↦ -g t) =Θ[atTop] f := isTheta_rfl.add_isLittleO h.neg_left
  exact (Filter.EventuallyEq.of_eq (funext fun t ↦ sub_eq_add_neg (f t) (g t))).trans_isTheta h'

/-- Scaling a sequence by a nonzero constant preserves its exact asymptotic order $\Theta$. -/
theorem isTheta_const_mul_left {c : ℝ} (hc : c ≠ 0) (f : ℕ → ℝ) :
    (fun t ↦ c * f t) =Θ[atTop] f :=
  (Asymptotics.isTheta_const_mul_left hc).mpr isTheta_rfl

/-- A finite sum of eventually nonnegative sequences all bounded by $O(f_{i_0})$ for a member
$i_0 \in s$ has exact order $\Theta(f_{i_0})$. -/
theorem isTheta_sum_eq_max_term {ι : Type*} {s : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ s)
    {f : ι → ℕ → ℝ} (hf : ∀ i ∈ s, ∀ᶠ t in atTop, 0 ≤ f i t)
    (hdom : ∀ i ∈ s, f i =O[atTop] f i₀) :
    (fun t ↦ ∑ i ∈ s, f i t) =Θ[atTop] f i₀ := by
  refine ⟨(IsBigO.sum hdom).congr_left (fun t ↦ Finset.sum_apply t s f),
    IsBigO.of_bound 1 ?_⟩
  filter_upwards [hf i₀ hi₀, eventually_finset_sum_nonneg s hf,
    eventually_finset_forall_nonneg s hf] with t hfi₀ hsum htall
  rw [one_mul, Real.norm_of_nonneg hfi₀, Real.norm_of_nonneg hsum]
  exact Finset.single_le_sum htall hi₀

/-- Addition of eventually nonnegative formal power-series sequences preserves asymptotic
equivalence modulo $x^m$. -/
theorem SeriesThetaMod.add {m : ℕ} {A B C D : ℕ → PowerSeries ℝ}
    (hA : IsEventuallyNonnegSeries A) (hB : IsEventuallyNonnegSeries B)
    (hC : IsEventuallyNonnegSeries C) (hD : IsEventuallyNonnegSeries D)
    (hAC : SeriesThetaMod m A C) (hBD : SeriesThetaMod m B D) :
    SeriesThetaMod m (fun t ↦ A t + B t) (fun t ↦ C t + D t) := by
  intro k hk
  simpa only [map_add] using
    isTheta_add_nonneg (hA k) (hB k) (hC k) (hD k) (hAC k hk) (hBD k hk)

/-- Cauchy multiplication of eventually nonnegative formal power-series sequences preserves
asymptotic equivalence modulo $x^m$. -/
theorem SeriesThetaMod.mul {m : ℕ} {A B C D : ℕ → PowerSeries ℝ}
    (hA : IsEventuallyNonnegSeries A) (hB : IsEventuallyNonnegSeries B)
    (hC : IsEventuallyNonnegSeries C) (hD : IsEventuallyNonnegSeries D)
    (hAC : SeriesThetaMod m A C) (hBD : SeriesThetaMod m B D) :
    SeriesThetaMod m (fun t ↦ A t * B t) (fun t ↦ C t * D t) := by
  intro k hk
  simp only [PowerSeries.coeff_mul]
  refine isTheta_sum_nonneg (Finset.antidiagonal k) ?_ ?_ ?_
  · intro p _
    filter_upwards [hA p.1, hB p.2] with t ht1 ht2
    exact mul_nonneg ht1 ht2
  · intro p _
    filter_upwards [hC p.1, hD p.2] with t ht1 ht2
    exact mul_nonneg ht1 ht2
  · intro p hp
    have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
    have hp1 : p.1 < m := lt_of_le_of_lt (Nat.le.intro hsum) hk
    have hp2 : p.2 < m := lt_of_le_of_lt (Nat.le.intro (add_comm p.1 p.2 ▸ hsum)) hk
    exact (hAC p.1 hp1).mul (hBD p.2 hp2)

/-- Combined compatibility of asymptotic equivalence modulo $x^m$ with addition and Cauchy
multiplication of eventually nonnegative power-series sequences. -/
theorem seriesThetaMod_add_and_mul {m : ℕ} {A B C D : ℕ → PowerSeries ℝ}
    (hA : IsEventuallyNonnegSeries A) (hB : IsEventuallyNonnegSeries B)
    (hC : IsEventuallyNonnegSeries C) (hD : IsEventuallyNonnegSeries D)
    (hAC : SeriesThetaMod m A C) (hBD : SeriesThetaMod m B D) :
    SeriesThetaMod m (fun t ↦ A t + B t) (fun t ↦ C t + D t) ∧
      SeriesThetaMod m (fun t ↦ A t * B t) (fun t ↦ C t * D t) :=
  ⟨SeriesThetaMod.add hA hB hC hD hAC hBD, SeriesThetaMod.mul hA hB hC hD hAC hBD⟩

/-- Natural powers preserve asymptotic equivalence modulo $x^m$ for eventually nonnegative
power-series sequences. -/
theorem SeriesThetaMod.pow {m : ℕ} {A C : ℕ → PowerSeries ℝ}
    (hA : IsEventuallyNonnegSeries A) (hC : IsEventuallyNonnegSeries C)
    (hAC : SeriesThetaMod m A C) (n : ℕ) :
    SeriesThetaMod m (fun t ↦ A t ^ n) (fun t ↦ C t ^ n) := by
  induction n with
  | zero => simp [isTheta_rfl]
  | succ n ih =>
    simpa only [pow_succ] using SeriesThetaMod.mul (hA.pow n) hA (hC.pow n) hC ih hAC

/-- Multiplying on the left by a positive constant power series preserves asymptotic equivalence
modulo $x^m$. -/
theorem SeriesThetaMod.const_mul_left {m : ℕ} {c : ℝ} (hc : 0 < c)
    (A : ℕ → PowerSeries ℝ) :
    SeriesThetaMod m (fun t ↦ PowerSeries.C c * A t) A := by
  intro k _
  simpa only [PowerSeries.coeff_C_mul] using isTheta_const_mul_left hc.ne' _

/-- Finite sums of eventually nonnegative power-series sequences preserve asymptotic equivalence
modulo $x^m$. -/
theorem SeriesThetaMod.finsetSum {ι : Type*} {m : ℕ} (s : Finset ι)
    {A B : ι → ℕ → PowerSeries ℝ}
    (hA : ∀ i ∈ s, IsEventuallyNonnegSeries (A i))
    (hB : ∀ i ∈ s, IsEventuallyNonnegSeries (B i))
    (hAB : ∀ i ∈ s, SeriesThetaMod m (A i) (B i)) :
    SeriesThetaMod m (fun t ↦ ∑ i ∈ s, A i t) (fun t ↦ ∑ i ∈ s, B i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isTheta_rfl]
  | insert a s ha ih =>
    have hA_s : ∀ i ∈ s, IsEventuallyNonnegSeries (A i) :=
      fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    have hB_s : ∀ i ∈ s, IsEventuallyNonnegSeries (B i) :=
      fun i hi ↦ hB i (Finset.mem_insert_of_mem hi)
    have hAB_s : ∀ i ∈ s, SeriesThetaMod m (A i) (B i) :=
      fun i hi ↦ hAB i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha] using
      SeriesThetaMod.add (hA a (Finset.mem_insert_self a s))
        (IsEventuallyNonnegSeries.finsetSum s hA_s)
        (hB a (Finset.mem_insert_self a s))
        (IsEventuallyNonnegSeries.finsetSum s hB_s)
        (hAB a (Finset.mem_insert_self a s)) (ih hA_s hB_s hAB_s)

/-- Multiplying on the left by $X^r$ shifts asymptotic equivalence from modulus $m - r$ to
modulus $m$. -/
theorem SeriesThetaMod.X_pow_mul_of_sub {m r : ℕ} {A B : ℕ → PowerSeries ℝ}
    (hAB : SeriesThetaMod (m - r) A B) :
    SeriesThetaMod m (fun t ↦ PowerSeries.X ^ r * A t) (fun t ↦ PowerSeries.X ^ r * B t) := by
  intro k hk
  simp only [PowerSeries.coeff_X_pow_mul']
  split_ifs with hrk
  · exact hAB (k - r) (Nat.sub_lt_sub_right hrk hk)
  · exact isTheta_rfl

/-- Multiplying on the left by $X^r$ preserves asymptotic equivalence modulo $x^m$. -/
theorem SeriesThetaMod.X_pow_mul {m r : ℕ} {A B : ℕ → PowerSeries ℝ}
    (hAB : SeriesThetaMod m A B) :
    SeriesThetaMod m (fun t ↦ PowerSeries.X ^ r * A t) (fun t ↦ PowerSeries.X ^ r * B t) :=
  SeriesThetaMod.X_pow_mul_of_sub (hAB.of_le (Nat.sub_le m r))

/-! ### Elementary Binomial, Polynomial, and Exponential Asymptotic Estimates -/

private lemma sub_pow_le_descFactorial (n k : ℕ) :
    (n - k) ^ k ≤ n.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    have hsub : n - (k + 1) ≤ n - k := Nat.sub_le_sub_left (Nat.le_succ k) n
    exact Nat.mul_le_mul hsub ((Nat.pow_le_pow_left hsub k).trans ih)

private lemma descFactorial_le_pow (n k : ℕ) :
    n.descFactorial k ≤ n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le n k) ih

private lemma pow_le_two_pow_mul_factorial_mul_choose {n k : ℕ} (hn : 2 * k ≤ n) :
    n ^ k ≤ (2 ^ k * k.factorial) * n.choose k := by
  have hn_le : n ≤ 2 * (n - k) := by omega
  calc
    n ^ k ≤ (2 * (n - k)) ^ k := Nat.pow_le_pow_left hn_le k
    _ = 2 ^ k * (n - k) ^ k := mul_pow 2 (n - k) k
    _ ≤ 2 ^ k * n.descFactorial k := Nat.mul_le_mul_left (2 ^ k) (sub_pow_le_descFactorial n k)
    _ = 2 ^ k * (k.factorial * n.choose k) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ = (2 ^ k * k.factorial) * n.choose k := by ring

private lemma choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  calc
    n.choose k = 1 * n.choose k := (one_mul _).symm
    _ ≤ k.factorial * n.choose k := Nat.mul_le_mul_right _ (Nat.factorial_pos k)
    _ = n.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose n k).symm
    _ ≤ n ^ k := descFactorial_le_pow n k

/-- For any positive integer multiplier $c \ge 1$ and fixed $k \in \mathbb{N}$, the binomial
coefficient $\binom{c t}{k}$ has exact asymptotic order $\Theta(t^k)$ as $t \to \infty$. -/
theorem isTheta_choose_mul_pow {c : ℕ} (hc : 1 ≤ c) (k : ℕ) :
    (fun t : ℕ ↦ (((c * t).choose k : ℕ) : ℝ)) =Θ[atTop] fun t : ℕ ↦ (t : ℝ) ^ k := by
  refine ⟨IsBigO.of_bound ((c ^ k : ℕ) : ℝ) ?_,
    IsBigO.of_bound ((2 ^ k * k.factorial : ℕ) : ℝ) ?_⟩
  · refine Filter.Eventually.of_forall fun t ↦ ?_
    have hle : (c * t).choose k ≤ c ^ k * t ^ k := by
      simpa only [mul_pow] using choose_le_pow (c * t) k
    have hleR : (((c * t).choose k : ℕ) : ℝ) ≤ ((c ^ k * t ^ k : ℕ) : ℝ) := by exact_mod_cast hle
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg t) k)]
    simpa only [Nat.cast_mul, Nat.cast_pow] using hleR
  · filter_upwards [eventually_ge_atTop (2 * k)] with t ht
    have hct : 2 * k ≤ c * t := le_trans ht (Nat.le_mul_of_pos_left t hc)
    have hle : t ^ k ≤ (2 ^ k * k.factorial) * (c * t).choose k :=
      le_trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left t hc) k)
        (pow_le_two_pow_mul_factorial_mul_choose hct)
    have hleR : ((t ^ k : ℕ) : ℝ) ≤
        (((2 ^ k * k.factorial) * (c * t).choose k : ℕ) : ℝ) := by exact_mod_cast hle
    rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg t) k),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    simpa only [Nat.cast_mul, Nat.cast_pow] using hleR

/-- For fixed $k \in \mathbb{N}$, the binomial coefficient $\binom{t}{k}$ has exact asymptotic
order $\Theta(t^k)$ as $t \to \infty$. -/
theorem isTheta_choose_pow (k : ℕ) :
    (fun t : ℕ ↦ ((t.choose k : ℕ) : ℝ)) =Θ[atTop] fun t : ℕ ↦ (t : ℝ) ^ k := by
  simpa only [one_mul] using isTheta_choose_mul_pow le_rfl k

/-- Shifting the base of a $k$-th power by a constant $d$ preserves exact asymptotic order
$\Theta(t^k)$. -/
theorem isTheta_add_const_pow (d k : ℕ) :
    (fun t : ℕ ↦ ((t + d : ℕ) : ℝ) ^ k) =Θ[atTop] fun t : ℕ ↦ (t : ℝ) ^ k := by
  refine ⟨IsBigO.of_bound ((2 ^ k : ℕ) : ℝ) ?_, IsBigO.of_bound 1 ?_⟩
  · filter_upwards [eventually_ge_atTop d] with t ht
    have hle : (t + d) ^ k ≤ 2 ^ k * t ^ k := by
      calc
        (t + d) ^ k ≤ (2 * t) ^ k := Nat.pow_le_pow_left (by omega) k
        _ = 2 ^ k * t ^ k := mul_pow 2 t k
    have hleR : (((t + d) ^ k : ℕ) : ℝ) ≤ ((2 ^ k * t ^ k : ℕ) : ℝ) := by exact_mod_cast hle
    rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) k),
      Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg t) k)]
    simpa only [Nat.cast_mul, Nat.cast_pow] using hleR
  · refine Filter.Eventually.of_forall fun t ↦ ?_
    have hle : (t : ℝ) ^ k ≤ ((t + d : ℕ) : ℝ) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg t) (by exact_mod_cast Nat.le_add_right t d) k
    rw [one_mul, Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg t) k),
      Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) k)]
    exact hle

/-- Subtracting a fixed shift $k$ in the exponent of $2^{c t - k}$ (for $c \ge 1$) preserves exact
asymptotic order $\Theta(2^{c t})$. -/
theorem isTheta_two_pow_mul_sub {c : ℕ} (hc : 1 ≤ c) (k : ℕ) :
    (fun t : ℕ ↦ (2 : ℝ) ^ (c * t - k)) =Θ[atTop] fun t : ℕ ↦ (2 : ℝ) ^ (c * t) := by
  have heq : (fun t : ℕ ↦ (2 : ℝ) ^ (c * t - k)) =ᶠ[atTop]
      fun t : ℕ ↦ ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ (c * t) := by
    filter_upwards [eventually_ge_atTop k] with t ht
    have hct : k ≤ c * t := le_trans ht (Nat.le_mul_of_pos_left t hc)
    have hpow : (2 : ℝ) ^ (c * t) = (2 : ℝ) ^ k * (2 : ℝ) ^ (c * t - k) := by
      rw [← pow_add, Nat.add_sub_of_le hct]
    have hne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
    rw [hpow, inv_mul_cancel_left₀ hne]
  exact heq.trans_isTheta (isTheta_const_mul_left (inv_ne_zero (pow_ne_zero k two_ne_zero)) _)

/-- Subtracting a fixed shift $k$ in the exponent of $2^{t - k}$ preserves exact asymptotic order
$\Theta(2^t)$. -/
theorem isTheta_two_pow_sub (k : ℕ) :
    (fun t : ℕ ↦ (2 : ℝ) ^ (t - k)) =Θ[atTop] fun t : ℕ ↦ (2 : ℝ) ^ t := by
  simpa only [one_mul] using isTheta_two_pow_mul_sub le_rfl k

/-- Every polynomial growth $t^k$ is asymptotically negligible compared to $2^t$:
$t^k = o(2^t)$ as $t \to \infty$. -/
theorem isLittleO_pow_two_pow (k : ℕ) :
    (fun t : ℕ ↦ (t : ℝ) ^ k) =o[atTop] fun t : ℕ ↦ (2 : ℝ) ^ t := by
  rw [isLittleO_iff]
  intro ε hε
  let C : ℕ := 2 ^ (k + 1) * (k + 1).factorial
  obtain ⟨N, hN⟩ := exists_nat_gt ((C : ℝ) / ε)
  filter_upwards [eventually_ge_atTop (max (2 * (k + 1)) (max N 1))] with t ht
  have ht1 : 2 * (k + 1) ≤ t := le_trans (le_max_left _ _) ht
  have htN : N ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have ht_pos : 0 < (t : ℝ) := by
    have : 1 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
    exact_mod_cast this
  have hchoose_le : t.choose (k + 1) ≤ 2 ^ t := by
    rw [← Nat.sum_range_choose t]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hpow_le : t ^ (k + 1) ≤ C * 2 ^ t :=
    le_trans (pow_le_two_pow_mul_factorial_mul_choose ht1)
      (Nat.mul_le_mul_left C hchoose_le)
  have hpow_leR : (t : ℝ) * (t : ℝ) ^ k ≤ (C : ℝ) * (2 : ℝ) ^ t := by
    have hcast : ((t ^ (k + 1) : ℕ) : ℝ) ≤ ((C * 2 ^ t : ℕ) : ℝ) := by exact_mod_cast hpow_le
    simpa only [pow_succ', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hC_le : (C : ℝ) ≤ ε * (t : ℝ) := by
    have hlt : (C : ℝ) / ε < (t : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast htN)
    linarith [((div_lt_iff₀ hε).mp hlt).le]
  rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg t) k),
    Real.norm_of_nonneg (by positivity)]
  have hmul : (t : ℝ) * (t : ℝ) ^ k ≤ (t : ℝ) * (ε * (2 : ℝ) ^ t) := by
    calc
      (t : ℝ) * (t : ℝ) ^ k ≤ (C : ℝ) * (2 : ℝ) ^ t := hpow_leR
      _ ≤ (ε * (t : ℝ)) * (2 : ℝ) ^ t :=
        mul_le_mul_of_nonneg_right hC_le (by positivity)
      _ = (t : ℝ) * (ε * (2 : ℝ) ^ t) := by ring
  exact le_of_mul_le_mul_left hmul ht_pos

/-- Whenever $p < q$, any polynomial-exponential product $t^a 2^{p t}$ is strictly dominated by
$t^b 2^{q t}$ as $t \to \infty$: $t^a 2^{p t} = o(t^b 2^{q t})$. -/
theorem isLittleO_pow_mul_two_pow_of_lt (a b : ℕ) {p q : ℕ} (hpq : p < q) :
    (fun t : ℕ ↦ (t : ℝ) ^ a * (2 : ℝ) ^ (p * t)) =o[atTop]
      fun t : ℕ ↦ (t : ℝ) ^ b * (2 : ℝ) ^ (q * t) := by
  have hdom : (fun t : ℕ ↦ (2 : ℝ) ^ t) =O[atTop]
      fun t : ℕ ↦ (t : ℝ) ^ b * (2 : ℝ) ^ ((q - p) * t) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have htb : (1 : ℝ) ≤ (t : ℝ) ^ b := one_le_pow₀ htR
    have hqp : t ≤ (q - p) * t := Nat.le_mul_of_pos_left t (Nat.sub_pos_of_lt hpq)
    have h2 : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ ((q - p) * t) :=
      pow_le_pow_right₀ one_le_two hqp
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc
      (2 : ℝ) ^ t = 1 * (2 : ℝ) ^ t := (one_mul _).symm
      _ ≤ (t : ℝ) ^ b * (2 : ℝ) ^ ((q - p) * t) :=
        mul_le_mul htb h2 (by positivity) (by positivity)
  have ho : (fun t : ℕ ↦ (t : ℝ) ^ a) =o[atTop]
      fun t : ℕ ↦ (t : ℝ) ^ b * (2 : ℝ) ^ ((q - p) * t) :=
    (isLittleO_pow_two_pow a).trans_isBigO hdom
  have hmul := ho.mul_isBigO (isBigO_refl (fun t : ℕ ↦ (2 : ℝ) ^ (p * t)) atTop)
  refine hmul.congr' Filter.EventuallyEq.rfl (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel hpq.le]

/-- Whenever $p < q$, $2^{p t} = o(2^{q t})$ as $t \to \infty$. -/
theorem isLittleO_two_pow_of_lt {p q : ℕ} (hpq : p < q) :
    (fun t : ℕ ↦ (2 : ℝ) ^ (p * t)) =o[atTop] fun t : ℕ ↦ (2 : ℝ) ^ (q * t) := by
  simpa only [pow_zero, one_mul] using isLittleO_pow_mul_two_pow_of_lt 0 0 hpq

/-- Lexicographic big-$O$ comparison for polynomial-exponential products $t^a 2^{p t}$ and
$t^b 2^{q t}$ when $p < q$ or ($p = q$ and $a \le b$). -/
theorem isBigO_pow_mul_two_pow_of_le {a b p q : ℕ}
    (h : p < q ∨ (p = q ∧ a ≤ b)) :
    (fun t : ℕ ↦ (t : ℝ) ^ a * (2 : ℝ) ^ (p * t)) =O[atTop]
      fun t : ℕ ↦ (t : ℝ) ^ b * (2 : ℝ) ^ (q * t) := by
  rcases h with hpq | ⟨rfl, hab⟩
  · exact (isLittleO_pow_mul_two_pow_of_lt a b hpq).isBigO
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hpow : (t : ℝ) ^ a ≤ (t : ℝ) ^ b := pow_le_pow_right₀ htR hab
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)

/-- An eventually nonnegative sequence of exact order $\Theta(2^{p t})$ is eventually strictly
positive. -/
theorem eventually_pos_of_isTheta_two_pow {f : ℕ → ℝ} {p : ℕ}
    (hf : f =Θ[atTop] fun t : ℕ ↦ (2 : ℝ) ^ (p * t))
    (hnn : ∀ᶠ t in atTop, 0 ≤ f t) :
    ∀ᶠ t in atTop, 0 < f t := by
  obtain ⟨c, hc_pos, hc⟩ := hf.isBigO_symm.exists_pos
  rw [isBigOWith_iff] at hc
  filter_upwards [hc, hnn] with t ht hft
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hft] at ht
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (p * t) := by positivity
  have hcf : 0 < c * f t := lt_of_lt_of_le hpos ht
  exact pos_of_mul_pos_right hcf hc_pos.le

/-- Subtracting an $O(2^{p t})$ sequence from a $\Theta(2^{q t})$ sequence with $p < q$ preserves
exact order $\Theta(2^{q t})$. -/
theorem isTheta_sub_of_isTheta_two_pow_of_lt {f g : ℕ → ℝ} {p q : ℕ} (hpq : p < q)
    (hf : f =Θ[atTop] fun t : ℕ ↦ (2 : ℝ) ^ (q * t))
    (hg : g =O[atTop] fun t : ℕ ↦ (2 : ℝ) ^ (p * t)) :
    (fun t ↦ f t - g t) =Θ[atTop] fun t : ℕ ↦ (2 : ℝ) ^ (q * t) := by
  have hgf : g =o[atTop] f :=
    (hg.trans_isLittleO (isLittleO_two_pow_of_lt hpq)).trans_isTheta hf.symm
  exact (isTheta_sub_of_isLittleO hgf).trans hf

/-- If $f(t) = \Theta(2^{q t})$ is eventually nonnegative and $g(t) = O(2^{p t})$ with $p < q$,
then $f(t) - g(t) > 0$ for all sufficiently large $t$. -/
theorem eventually_sub_pos_of_isTheta_two_pow_of_lt {f g : ℕ → ℝ} {p q : ℕ} (hpq : p < q)
    (hf : f =Θ[atTop] fun t : ℕ ↦ (2 : ℝ) ^ (q * t))
    (hf_nn : ∀ᶠ t in atTop, 0 ≤ f t)
    (hg : g =O[atTop] fun t : ℕ ↦ (2 : ℝ) ^ (p * t)) :
    ∀ᶠ t in atTop, 0 < f t - g t := by
  have hgf : g =o[atTop] f :=
    (hg.trans_isLittleO (isLittleO_two_pow_of_lt hpq)).trans_isTheta hf.symm
  have hf_pos : ∀ᶠ t in atTop, 0 < ‖f t‖ := by
    filter_upwards [eventually_pos_of_isTheta_two_pow hf hf_nn] with t ht
    exact norm_pos_iff.mpr ht.ne'
  filter_upwards [hgf.eventuallyLT_norm_of_eventually_pos hf_pos, hf_nn] with t hlt hft
  rw [Real.norm_of_nonneg hft] at hlt
  have hgle : g t ≤ ‖g t‖ := le_abs_self (g t)
  linarith

end Papers.arxiv_2511_00334
