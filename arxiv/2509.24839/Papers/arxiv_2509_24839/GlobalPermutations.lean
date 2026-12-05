module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Björn Kriepke, Gohar Kyureghyan,
   "There are siblings of χ which are permutations for n even", arXiv:2509.24839 (v1),
   https://arxiv.org/abs/2509.24839. Original paper copyright (c) 2025 Björn Kriepke and
   Gohar Kyureghyan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24839.MonoidIso

import Mathlib.Algebra.CharP.Two
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part I): Global Shift-Invariant Maps, Divisor Closure, `ξ(f)`, and `ord(F)`

Formalizes the foundational global shift-invariant and polynomial-order machinery of Section 3 of
Kriepke and Kyureghyan (`arXiv:2509.24839v1`):

- **Global shift-invariant cellular automaton maps & divisor closure**:
  - `caGlobal`, `shiftLeft_caGlobal`, `eq_of_shiftInvariant_of_coord_zero_eq`,
    `exists_caGlobal_eq_of_shiftInvariant`: characterization of shift-invariant maps on
    $\mathbb{F}_2^n$ ($n \ge 1$) via their first coordinate local rule.
  - `gammaLocalRule`, `caGlobal_gammaLocalRule_eq`: local rule inducing `evalGammas n F`.
  - `invSet`, `polyInvSet`: $\mathrm{inv}(f) = \{n \in \mathbb{N}_{\ge 1} \mid f \text{ is a
    permutation on } \mathbb{F}_2^n\}$.
  - **Lemma 7** (`lem:inv_closed_divisors`, `bijective_caGlobal_of_dvd`,
    `bijective_evalGammas_of_dvd`): if $d \mid n$ with $d \ge 1, n \ge 1$ and $f : \mathbb{F}_2^n
    \to \mathbb{F}_2^n$ is a shift-invariant permutation, then $f : \mathbb{F}_2^d \to
    \mathbb{F}_2^d$ is also a permutation.
- **Generating sets and unique minimal generating set $\xi(f)$**:
  - `IsGenSetForNonInv`, `IsDivAntichain`, `minimalDivElements`, `xiMinSet`,
    `eq_xiMinSet_of_isGenSet_of_isDivAntichain`, `xiMinSet_eq_minimalDivElements_of_isGenSet`.
- **Polynomial order $\mathrm{ord}(F)$ over $\mathbb{F}_2$**:
  - `polyOrder`, `dvd_X_pow_add_one_iff_polyOrder_dvd`, `odd_polyOrder_of_irreducible`,
    `polyOrder_dvd_two_pow_sub_one_of_irreducible`.

## Main declarations

- `Papers.«arxiv-2509.24839».caGlobal`,
  `Papers.«arxiv-2509.24839».exists_caGlobal_eq_of_shiftInvariant`: global shift-invariant maps.
- `Papers.«arxiv-2509.24839».invSet`, `Papers.«arxiv-2509.24839».polyInvSet`: invertibility sets.
- `Papers.«arxiv-2509.24839».bijective_caGlobal_of_dvd`,
  `Papers.«arxiv-2509.24839».bijective_evalGammas_of_dvd`: Lemma 7 (`lem:inv_closed_divisors`).
- `Papers.«arxiv-2509.24839».xiMinSet`: minimal generating set $\xi(f)$.
- `Papers.«arxiv-2509.24839».polyOrder`: polynomial order $\mathrm{ord}(F)$ in $\mathbb{F}_2[X]$.

## Source correspondence

- `siblings_chi_n_even.tex` (`arXiv:2509.24839v1`): Section 3
  (shift-invariant local rule characterization, Lemma 7, generating sets $\xi(f)$, and polynomial
  order $\mathrm{ord}(F)$).
-/

@[expose] public section

namespace Papers.arxiv_2509_24839

open BooleanFunction Polynomial

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma poly_two_eq_zero : (2 : (ZMod 2)[X]) = 0 := by
  rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]

private lemma poly_neg_eq_self (P : (ZMod 2)[X]) : -P = P := by
  ext k
  rw [coeff_neg]
  rcases zmod2_eq_zero_or_one (P.coeff k) with h | h <;> rw [h] <;> decide

private lemma poly_sub_eq_add (P Q : (ZMod 2)[X]) : P - Q = P + Q := by
  rw [sub_eq_add_neg, poly_neg_eq_self]

private lemma poly_add_self (P : (ZMod 2)[X]) : P + P = 0 := by
  ext k
  rw [coeff_add, coeff_zero]
  rcases zmod2_eq_zero_or_one (P.coeff k) with h | h <;> rw [h] <;> decide

private lemma poly_add_sq (P Q : (ZMod 2)[X]) : (P + Q) ^ 2 = P ^ 2 + Q ^ 2 := by
  calc (P + Q) ^ 2 = P ^ 2 + (P * Q + P * Q) + Q ^ 2 := by ring
    _ = P ^ 2 + 0 + Q ^ 2 := by rw [poly_add_self]
    _ = P ^ 2 + Q ^ 2 := by ring

private lemma zmod2_poly_ne_zero_of_eval_zero_eq_one {P : (ZMod 2)[X]} (hP : P.eval 0 = 1) :
    P ≠ 0 := fun h ↦ by
  rw [h, eval_zero] at hP
  exact absurd hP (by decide)

private lemma eq_of_associated_zmod2 {a b : (ZMod 2)[X]} (h : Associated a b) : a = b := by
  rcases h with ⟨v, rfl⟩
  have hvu := v.isUnit
  rw [Polynomial.isUnit_iff] at hvu
  rcases hvu with ⟨r, hr, hr_eq⟩
  rcases zmod2_eq_zero_or_one r with rfl | rfl
  · simp at hr
  · rw [← hr_eq, map_one, mul_one]

/-! ### Global Shift-Invariant Maps and Divisor Closure (Lemma 7) -/

section GlobalShiftInvariant

/-- Global periodic cellular-automaton map on $\mathbb{F}_2^n$ induced by a local coordinate rule
$\Phi : (\mathbb{N} \to \mathbb{F}_2) \to \mathbb{F}_2$. -/
def caGlobal (Φ : (ℕ → ZMod 2) → ZMod 2) (n : ℕ) (x : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fun i ↦ Φ (fun j ↦ x ⟨(i.val + j) % n, Nat.mod_lt _ i.pos⟩)

/-- Definitional unfolding of `caGlobal`. -/
lemma caGlobal_def (Φ : (ℕ → ZMod 2) → ZMod 2) (n : ℕ) (x : Fin n → ZMod 2) (i : Fin n) :
    caGlobal Φ n x i = Φ (fun j ↦ x ⟨(i.val + j) % n, Nat.mod_lt _ i.pos⟩) := rfl

/-- Coordinate evaluation of `caGlobal`. -/
@[simp, grind =] lemma caGlobal_apply (Φ : (ℕ → ZMod 2) → ZMod 2) (n : ℕ)
    (x : Fin n → ZMod 2) (i : Fin n) :
    caGlobal Φ n x i = Φ (fun j ↦ x ⟨(i.val + j) % n, Nat.mod_lt _ i.pos⟩) := rfl

/-- Every global map `caGlobal Φ n` commutes with cyclic left shifts. -/
theorem shiftLeft_caGlobal (Φ : (ℕ → ZMod 2) → ZMod 2) (n : ℕ) (x : Fin n → ZMod 2) :
    shiftLeft n (caGlobal Φ n x) = caGlobal Φ n (shiftLeft n x) := by
  ext i
  simp only [shiftLeft_apply, caGlobal_apply]
  congr 1
  ext j
  congr 1
  ext
  simp [Nat.add_right_comm]

private lemma shiftLeft_iterate_comm {n : ℕ} (f : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (hshift : ∀ x, shiftLeft n (f x) = f (shiftLeft n x)) (r : ℕ) (x : Fin n → ZMod 2) :
    (shiftLeft n)^[r] (f x) = f ((shiftLeft n)^[r] x) := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply' (shiftLeft n) r (f x), ih x, hshift,
      ← Function.iterate_succ_apply' (shiftLeft n) r x]

/-- A shift-invariant function on $\mathbb{F}_2^n$ ($n \ge 1$) is uniquely determined by its
`0`-th coordinate function. -/
theorem eq_of_shiftInvariant_of_coord_zero_eq {n : ℕ} (hn0 : 0 < n)
    {f g : (Fin n → ZMod 2) → (Fin n → ZMod 2)}
    (hf : ∀ x, shiftLeft n (f x) = f (shiftLeft n x))
    (hg : ∀ x, shiftLeft n (g x) = g (shiftLeft n x))
    (h0 : ∀ x, f x ⟨0, hn0⟩ = g x ⟨0, hn0⟩) :
    f = g := by
  ext x i
  have hfi : f x i = f ((shiftLeft n)^[i.val] x) ⟨0, hn0⟩ := by
    rw [← shiftLeft_iterate_comm f hf i.val x, shiftLeft_iterate_apply]
    congr 1
    ext
    simp [Nat.mod_eq_of_lt i.isLt]
  have hgi : g x i = g ((shiftLeft n)^[i.val] x) ⟨0, hn0⟩ := by
    rw [← shiftLeft_iterate_comm g hg i.val x, shiftLeft_iterate_apply]
    congr 1
    ext
    simp [Nat.mod_eq_of_lt i.isLt]
  rw [hfi, hgi, h0]

/-- Every shift-invariant function `f : (Fin n → ZMod 2) → (Fin n → ZMod 2)` ($n \ge 1$) equals
`caGlobal Φ n` for the local rule `Φ σ := f (fun j ↦ σ j.val) ⟨0, hn0⟩`. -/
theorem exists_caGlobal_eq_of_shiftInvariant {n : ℕ} (hn0 : 0 < n)
    (f : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (hf : ∀ x, shiftLeft n (f x) = f (shiftLeft n x)) :
    ∃ Φ : (ℕ → ZMod 2) → ZMod 2, f = caGlobal Φ n := by
  refine ⟨fun σ ↦ f (fun j : Fin n ↦ σ j.val) ⟨0, hn0⟩, ?_⟩
  refine eq_of_shiftInvariant_of_coord_zero_eq hn0 hf (shiftLeft_caGlobal _ n) fun x ↦ ?_
  rw [caGlobal_apply]
  congr 2
  ext j
  simp [Nat.mod_eq_of_lt j.isLt]

/-- Local coordinate rule corresponding to $F(X) = \sum_k a_k X^k \in \mathbb{F}_2[X]$. -/
noncomputable def gammaLocalRule (F : (ZMod 2)[X]) : (ℕ → ZMod 2) → ZMod 2 :=
  fun σ ↦ ∑ k ∈ F.support,
    F.coeff k * (σ (2 * k) * ∏ j ∈ Finset.range k, (1 + σ (2 * j + 1)))

/-- Definitional unfolding of `gammaLocalRule`. -/
lemma gammaLocalRule_def (F : (ZMod 2)[X]) :
    gammaLocalRule F = fun σ ↦ ∑ k ∈ F.support,
      F.coeff k * (σ (2 * k) * ∏ j ∈ Finset.range k, (1 + σ (2 * j + 1))) := rfl

/-- Equivalence between `caGlobal (gammaLocalRule F) n` and `evalGammas n F`. -/
lemma caGlobal_gammaLocalRule_eq (F : (ZMod 2)[X]) (n : ℕ) :
    caGlobal (gammaLocalRule F) n = evalGammas n F := by
  ext x i
  rw [caGlobal_apply, gammaLocalRule, evalGammas_def, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, gamma_two_mul_apply]

/-- The invertibility index set $\mathrm{inv}(f) = \{n \ge 1 \mid f_n \text{ is a permutation on }
\mathbb{F}_2^n\}$. -/
def invSet (f : ∀ n, (Fin n → ZMod 2) → (Fin n → ZMod 2)) : Set ℕ :=
  { n : ℕ | 0 < n ∧ Function.Bijective (f n) }

/-- Definitional unfolding of `invSet`. -/
lemma invSet_def (f : ∀ n, (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    invSet f = { n : ℕ | 0 < n ∧ Function.Bijective (f n) } := rfl

@[simp, grind =] lemma mem_invSet_iff (f : ∀ n, (Fin n → ZMod 2) → (Fin n → ZMod 2)) (n : ℕ) :
    n ∈ invSet f ↔ 0 < n ∧ Function.Bijective (f n) := Iff.rfl

/-- The invertibility index set $\mathrm{inv}(\psi([F]))$ for a polynomial
$F \in \mathbb{F}_2[X]$. -/
noncomputable def polyInvSet (F : (ZMod 2)[X]) : Set ℕ :=
  invSet (fun n ↦ evalGammas n F)

/-- Definitional unfolding of `polyInvSet`. -/
lemma polyInvSet_def (F : (ZMod 2)[X]) :
    polyInvSet F = invSet (fun n ↦ evalGammas n F) := rfl

@[simp, grind =] lemma mem_polyInvSet_iff (F : (ZMod 2)[X]) (n : ℕ) :
    n ∈ polyInvSet F ↔ 0 < n ∧ Function.Bijective (evalGammas n F) := Iff.rfl

private def repPeriodic (d q : ℕ) (hd : 0 < d) (x : Fin d → ZMod 2) : Fin (d * q) → ZMod 2 :=
  fun i ↦ x ⟨i.val % d, Nat.mod_lt _ hd⟩

private lemma repPeriodic_injective {d q : ℕ} (hd : 0 < d) (hq : 0 < q) :
    Function.Injective (repPeriodic d q hd) := by
  intro x y hxy
  ext j
  have hjlt : j.val < d * q := by
    calc j.val < d := j.isLt
      _ = d * 1 := (mul_one d).symm
      _ ≤ d * q := Nat.mul_le_mul_left d hq
  have h := congrFun hxy ⟨j.val, hjlt⟩
  simpa [repPeriodic, Nat.mod_eq_of_lt j.isLt] using h

private lemma caGlobal_repPeriodic (Φ : (ℕ → ZMod 2) → ZMod 2) {d q : ℕ}
    (hd : 0 < d) (x : Fin d → ZMod 2) :
    caGlobal Φ (d * q) (repPeriodic d q hd x) = repPeriodic d q hd (caGlobal Φ d x) := by
  ext i
  simp only [caGlobal_apply, repPeriodic]
  congr 1
  ext m
  simp only [Nat.mod_mod_of_dvd _ ⟨q, rfl⟩, Nat.mod_add_mod]

/-- Divisor closure of invertibility for shift-invariant global maps: if $d \mid n$ with
$d \ge 1$ and $n \ge 1$, and `caGlobal Φ n` is a permutation on $\mathbb{F}_2^n$, then
`caGlobal Φ d` is also a permutation on $\mathbb{F}_2^d$. -/
theorem bijective_caGlobal_of_dvd (Φ : (ℕ → ZMod 2) → ZMod 2) {d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) (hdvd : d ∣ n) (hbij : Function.Bijective (caGlobal Φ n)) :
    Function.Bijective (caGlobal Φ d) := by
  rcases hdvd with ⟨q, rfl⟩
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hqp
    · simp at hn
    · exact hqp
  have hinj_comp : Function.Injective (repPeriodic d q hd ∘ caGlobal Φ d) := by
    have hcomm : repPeriodic d q hd ∘ caGlobal Φ d = caGlobal Φ (d * q) ∘ repPeriodic d q hd :=
      funext fun x ↦ (caGlobal_repPeriodic Φ hd x).symm
    rw [hcomm]
    exact hbij.injective.comp (repPeriodic_injective hd hq)
  exact (Finite.injective_iff_bijective).mp (Function.Injective.of_comp hinj_comp)

/-- $\mathrm{inv}(\mathrm{caGlobal}\;\Phi)$ is closed under taking positive divisors. -/
theorem dvd_mem_invSet_of_mem_invSet (Φ : (ℕ → ZMod 2) → ZMod 2) {d n : ℕ}
    (hd : 0 < d) (hdvd : d ∣ n) (hn : n ∈ invSet (caGlobal Φ)) :
    d ∈ invSet (caGlobal Φ) :=
  ⟨hd, bijective_caGlobal_of_dvd Φ hd hn.1 hdvd hn.2⟩

/-- Divisor closure of invertibility on $G$: if $d \mid n$ with $d \ge 1, n \ge 1$ and
`evalGammas n F` is bijective, then `evalGammas d F` is bijective. -/
theorem bijective_evalGammas_of_dvd {F : (ZMod 2)[X]} {d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) (hdvd : d ∣ n) (hbij : Function.Bijective (evalGammas n F)) :
    Function.Bijective (evalGammas d F) := by
  rw [← caGlobal_gammaLocalRule_eq] at hbij ⊢
  exact bijective_caGlobal_of_dvd (gammaLocalRule F) hd hn hdvd hbij

end GlobalShiftInvariant

/-! ### Generating Sets and Minimal Generating Set `ξ(f)` -/

section MinimalGeneratingSet

/-- `S` generates the non-invertibility set $\{n \ge 1 : n \notin \mathrm{inv}(f)\}$ by positive
multiples. -/
def IsGenSetForNonInv (f : ∀ n, (Fin n → ZMod 2) → (Fin n → ZMod 2)) (S : Set ℕ) : Prop :=
  S ⊆ { n : ℕ | 0 < n } \ invSet f ∧
    ∀ n : ℕ, 0 < n → (n ∉ invSet f ↔ ∃ d ∈ S, d ∣ n)

/-- Definitional unfolding of `IsGenSetForNonInv`. -/
lemma isGenSetForNonInv_def (f : ∀ n, (Fin n → ZMod 2) → (Fin n → ZMod 2)) (S : Set ℕ) :
    IsGenSetForNonInv f S =
      (S ⊆ { n : ℕ | 0 < n } \ invSet f ∧
        ∀ n : ℕ, 0 < n → (n ∉ invSet f ↔ ∃ d ∈ S, d ∣ n)) := rfl

/-- A set of natural numbers is a divisibility antichain if no element properly divides another. -/
def IsDivAntichain (S : Set ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ∣ b → a = b

/-- Definitional unfolding of `IsDivAntichain`. -/
lemma isDivAntichain_def (S : Set ℕ) :
    IsDivAntichain S = ∀ a ∈ S, ∀ b ∈ S, a ∣ b → a = b := rfl

/-- The divisibility-minimal elements of a set $S \subseteq \mathbb{N}$. -/
def minimalDivElements (S : Set ℕ) : Set ℕ :=
  { d ∈ S | ∀ d' ∈ S, d' ∣ d → d' = d }

/-- Definitional unfolding of `minimalDivElements`. -/
lemma minimalDivElements_def (S : Set ℕ) :
    minimalDivElements S = { d ∈ S | ∀ d' ∈ S, d' ∣ d → d' = d } := rfl

@[simp, grind =] lemma mem_minimalDivElements_iff (S : Set ℕ) (d : ℕ) :
    d ∈ minimalDivElements S ↔ d ∈ S ∧ ∀ d' ∈ S, d' ∣ d → d' = d := Iff.rfl

/-- The canonical minimal generating set $\xi(f)$ of $\{n \ge 1 : n \notin \mathrm{inv}(f)\}$,
defined as its divisibility-minimal elements. -/
def xiMinSet (f : ∀ n, (Fin n → ZMod 2) → (Fin n → ZMod 2)) : Set ℕ :=
  minimalDivElements ({ n : ℕ | 0 < n } \ invSet f)

/-- Definitional unfolding of `xiMinSet`. -/
lemma xiMinSet_def (f : ∀ n, (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    xiMinSet f = minimalDivElements ({ n : ℕ | 0 < n } \ invSet f) := rfl

@[simp, grind =] lemma mem_xiMinSet_iff (f : ∀ n, (Fin n → ZMod 2) → (Fin n → ZMod 2)) (d : ℕ) :
    d ∈ xiMinSet f ↔
      (0 < d ∧ d ∉ invSet f) ∧ ∀ d', 0 < d' → d' ∉ invSet f → d' ∣ d → d' = d := by
  simp only [xiMinSet_def, mem_minimalDivElements_iff, Set.mem_sdiff, Set.mem_ofPred_eq, and_imp]

/-- `xiMinSet f` is always a divisibility antichain. -/
theorem isDivAntichain_xiMinSet (f : ∀ n, (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    IsDivAntichain (xiMinSet f) := fun a ha _b hb hab ↦
  hb.2 a ha.1 hab

/-- Every positive integer in a subset of $\mathbb{N}$ has a divisibility-minimal divisor in that
subset. -/
theorem exists_mem_minimalDivElements_dvd {S : Set ℕ} (hpos : ∀ x ∈ S, 0 < x)
    {n : ℕ} (hn : n ∈ S) : ∃ d ∈ minimalDivElements S, d ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hmin : ∀ d' ∈ S, d' ∣ n → d' = n
    · exact ⟨n, ⟨hn, hmin⟩, dvd_rfl⟩
    · push Not at hmin
      rcases hmin with ⟨d', hd'S, hd'dvd, hd'ne⟩
      have hd'pos : 0 < d' := hpos d' hd'S
      have hn_pos : 0 < n := hpos n hn
      have hd'le : d' ≤ n := Nat.le_of_dvd hn_pos hd'dvd
      have hd'lt : d' < n := lt_of_le_of_ne hd'le hd'ne
      rcases ih d' hd'lt hd'S with ⟨m, hm, hmd'⟩
      exact ⟨m, hm, dvd_trans hmd' hd'dvd⟩

/-- If $\{n \ge 1 : n \notin \mathrm{inv}(f)\}$ is upward-closed under positive multiples, then
`xiMinSet f` is a generating set for $\{n \ge 1 : n \notin \mathrm{inv}(f)\}$. -/
theorem isGenSetForNonInv_xiMinSet_of_closed
    (f : ∀ n, (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (hclosed : ∀ d n, 0 < d → d ∣ n → d ∉ invSet f → n ∉ invSet f) :
    IsGenSetForNonInv f (xiMinSet f) := by
  refine ⟨fun d hd ↦ hd.1, fun n hn ↦ ⟨fun hn_not ↦ ?_, ?_⟩⟩
  · exact exists_mem_minimalDivElements_dvd (fun _ hx ↦ by rw [Set.mem_sdiff] at hx; exact hx.1)
      ⟨hn, hn_not⟩
  · rintro ⟨d, hd, hdn⟩
    exact hclosed d n hd.1.1 hdn hd.1.2

/-- Uniqueness of the minimal generating set: if `S` generates
$\{n \ge 1 : n \notin \mathrm{inv}(f)\}$ and is a divisibility antichain, then
`S = xiMinSet f`. -/
theorem eq_xiMinSet_of_isGenSet_of_isDivAntichain
    {f : ∀ n, (Fin n → ZMod 2) → (Fin n → ZMod 2)} {S : Set ℕ}
    (hgen : IsGenSetForNonInv f S) (hanti : IsDivAntichain S) :
    S = xiMinSet f := by
  ext d
  constructor
  · intro hdS
    obtain ⟨hdpos, hdnot⟩ := hgen.1 hdS
    refine ⟨⟨hdpos, hdnot⟩, fun d' hd'mem hd'dvd ↦ ?_⟩
    obtain ⟨hd'pos, hd'not⟩ := hd'mem
    obtain ⟨e, heS, hed'⟩ := (hgen.2 d' hd'pos).mp hd'not
    have hed : e ∣ d := dvd_trans hed' hd'dvd
    have hed_eq : e = d := hanti e heS d hdS hed
    subst hed_eq
    exact Nat.dvd_antisymm hd'dvd hed'
  · rintro ⟨⟨hdpos, hdnot⟩, hdmin⟩
    obtain ⟨e, heS, hed⟩ := (hgen.2 d hdpos).mp hdnot
    have hed_eq : e = d := hdmin e (hgen.1 heS) hed
    rwa [← hed_eq]

/-- For any generating set `S` of $\{n \ge 1 : n \notin \mathrm{inv}(f)\}$, `xiMinSet f` equals
`minimalDivElements S`. -/
theorem xiMinSet_eq_minimalDivElements_of_isGenSet
    {f : ∀ n, (Fin n → ZMod 2) → (Fin n → ZMod 2)} {S : Set ℕ}
    (hgen : IsGenSetForNonInv f S) :
    xiMinSet f = minimalDivElements S := by
  ext d
  constructor
  · rintro ⟨⟨hdpos, hdnot⟩, hdmin⟩
    obtain ⟨e, heS, hed⟩ := (hgen.2 d hdpos).mp hdnot
    have hed_eq : e = d := hdmin e (hgen.1 heS) hed
    rw [← hed_eq]
    refine ⟨heS, fun e' he'S he'e ↦ ?_⟩
    rw [hed_eq] at he'e ⊢
    exact hdmin e' (hgen.1 he'S) he'e
  · rintro ⟨hdS, hdmin⟩
    obtain ⟨hdpos, hdnot⟩ := hgen.1 hdS
    refine ⟨⟨hdpos, hdnot⟩, fun d' hd'mem hd'dvd ↦ ?_⟩
    obtain ⟨hd'pos, hd'not⟩ := hd'mem
    obtain ⟨e, heS, hed'⟩ := (hgen.2 d' hd'pos).mp hd'not
    have hed_eq : e = d := hdmin e heS (dvd_trans hed' hd'dvd)
    subst hed_eq
    exact Nat.dvd_antisymm hd'dvd hed'

end MinimalGeneratingSet

/-! ### Polynomial Order `ord(F)` over `F_2` -/

section PolynomialOrder

private lemma exists_pos_dvd_X_pow_add_one {F : (ZMod 2)[X]} (hF0 : F.eval 0 = 1) :
    ∃ l : ℕ, 0 < l ∧ F ∣ X ^ l + 1 := by
  by_cases hF1 : F = 1
  · exact ⟨1, by decide, by rw [hF1]; exact one_dvd _⟩
  have hF_ne : F ≠ 0 := zmod2_poly_ne_zero_of_eval_zero_eq_one hF0
  have hF_monic : F.Monic := by
    rw [Monic, leadingCoeff]
    rcases zmod2_eq_zero_or_one (F.coeff F.natDegree) with h | h
    · exact absurd h (leadingCoeff_ne_zero.mpr hF_ne)
    · exact h
  have hF_pos : 0 < F.natDegree := by
    by_contra h0
    have hdeg0 : F.natDegree = 0 := by omega
    have hFc : F = C (F.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
    have hlc1 : F.coeff 0 = 1 := by
      rw [Monic, leadingCoeff, hdeg0] at hF_monic
      exact hF_monic
    rw [hFc, hlc1, map_one] at hF1
    exact hF1 rfl
  let rem : ℕ → { P : (ZMod 2)[X] // P.natDegree < F.natDegree } :=
    fun k ↦ ⟨(X ^ k) %ₘ F, natDegree_modByMonic_lt (X ^ k) hF_monic hF1⟩
  let toVec : { P : (ZMod 2)[X] // P.natDegree < F.natDegree } → (Fin F.natDegree → ZMod 2) :=
    fun P i ↦ P.1.coeff i.val
  have htoVec_inj : Function.Injective toVec := by
    intro P Q hPQ
    ext k
    by_cases hk : k < F.natDegree
    · exact congrFun hPQ ⟨k, hk⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.1.natDegree < k),
        coeff_eq_zero_of_natDegree_lt (by omega : Q.1.natDegree < k)]
  have : Finite { P : (ZMod 2)[X] // P.natDegree < F.natDegree } :=
    Finite.of_injective toVec htoVec_inj
  obtain ⟨a, b, hab, hrem⟩ := Finite.exists_ne_map_eq_of_infinite rem
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm hrem.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hab.symm)
  obtain ⟨d, hdpos, rfl⟩ : ∃ d, 0 < d ∧ b = a + d := ⟨b - a, by omega, by omega⟩
  have hdvd_diff : F ∣ (X ^ (a + d) - X ^ a : (ZMod 2)[X]) := by
    have h1 := modByMonic_add_div (X ^ (a + d)) F
    have h2 := modByMonic_add_div (X ^ a) F
    have hrem_eq : ((X ^ (a + d) : (ZMod 2)[X]) %ₘ F) = ((X ^ a : (ZMod 2)[X]) %ₘ F) :=
      congrArg Subtype.val hrem.symm
    refine ⟨X ^ (a + d) /ₘ F - X ^ a /ₘ F, ?_⟩
    calc (X ^ (a + d) - X ^ a : (ZMod 2)[X])
        = (X ^ (a + d) %ₘ F + F * (X ^ (a + d) /ₘ F)) -
            (X ^ a %ₘ F + F * (X ^ a /ₘ F)) := by rw [h1, h2]
      _ = F * (X ^ (a + d) /ₘ F - X ^ a /ₘ F) := by rw [hrem_eq]; ring
  have hprod_eq : (X ^ (a + d) - X ^ a : (ZMod 2)[X]) = X ^ a * (X ^ d + 1) := by
    calc (X ^ (a + d) - X ^ a : (ZMod 2)[X])
        = X ^ (a + d) + X ^ a := poly_sub_eq_add _ _
      _ = X ^ a * X ^ d + X ^ a * 1 := by rw [pow_add, mul_one]
      _ = X ^ a * (X ^ d + 1) := by ring
  rw [hprod_eq] at hdvd_diff
  have hcop : IsCoprime F (X ^ a) := (isCoprime_X_of_eval_zero_eq_one hF0).pow_right
  exact ⟨d, hdpos, hcop.dvd_of_dvd_mul_left hdvd_diff⟩

/-- Multiplicative order $\mathrm{ord}(F)$ of a polynomial $F \in \mathbb{F}_2[X]$ with
$F(0) = 1$, defined as the least $\ell \ge 1$ such that $F \mid X^\ell + 1$ (and `0` if $F(0) = 0$).
-/
noncomputable def polyOrder (F : (ZMod 2)[X]) : ℕ :=
  @dite ℕ (∃ l : ℕ, 0 < l ∧ F ∣ X ^ l + 1) (Classical.propDecidable _)
    (fun h ↦ @Nat.find (fun l ↦ 0 < l ∧ F ∣ X ^ l + 1) (Classical.decPred _) h)
    (fun _ ↦ 0)

/-- Definitional unfolding of `polyOrder`. -/
lemma polyOrder_def (F : (ZMod 2)[X]) :
    polyOrder F =
      @dite ℕ (∃ l : ℕ, 0 < l ∧ F ∣ X ^ l + 1) (Classical.propDecidable _)
        (fun h ↦ @Nat.find (fun l ↦ 0 < l ∧ F ∣ X ^ l + 1) (Classical.decPred _) h)
        (fun _ ↦ 0) :=
  rfl

/-- Positivity of `polyOrder F` whenever `F.eval 0 = 1`. -/
lemma polyOrder_pos {F : (ZMod 2)[X]} (hF0 : F.eval 0 = 1) : 0 < polyOrder F := by
  classical
  have hex := exists_pos_dvd_X_pow_add_one hF0
  rw [polyOrder_def, dite_eq_left hex]
  exact (@Nat.find_spec _ (Classical.decPred _) hex).1

/-- Divisibility property `F ∣ X ^ polyOrder F + 1` whenever `F.eval 0 = 1`. -/
lemma polyOrder_dvd_X_pow_add_one {F : (ZMod 2)[X]} (hF0 : F.eval 0 = 1) :
    F ∣ X ^ polyOrder F + 1 := by
  classical
  have hex := exists_pos_dvd_X_pow_add_one hF0
  rw [polyOrder_def, dite_eq_left hex]
  exact (@Nat.find_spec _ (Classical.decPred _) hex).2

private lemma X_pow_add_one_dvd_X_pow_mul_add_one (l q : ℕ) :
    (X ^ l + 1 : (ZMod 2)[X]) ∣ X ^ (l * q) + 1 := by
  have hdvd := sub_dvd_pow_sub_pow (X ^ l : (ZMod 2)[X]) 1 q
  rw [one_pow, ← pow_mul, poly_sub_eq_add, poly_sub_eq_add] at hdvd
  exact hdvd

/-- Divisibility criterion: for $F \in \mathbb{F}_2[X]$ with $F(0) = 1$ and any $m \in \mathbb{N}$,
$F \mid X^m + 1$ if and only if $\mathrm{ord}(F) \mid m$. -/
theorem dvd_X_pow_add_one_iff_polyOrder_dvd {F : (ZMod 2)[X]} (hF0 : F.eval 0 = 1) (m : ℕ) :
    F ∣ X ^ m + 1 ↔ polyOrder F ∣ m := by
  classical
  constructor
  · intro hm
    set l := polyOrder F
    have hlpos : 0 < l := polyOrder_pos hF0
    have hldvd : F ∣ X ^ l + 1 := polyOrder_dvd_X_pow_add_one hF0
    have hdiv : m = l * (m / l) + m % l := (Nat.div_add_mod m l).symm
    have hdvd_lq : F ∣ X ^ (l * (m / l)) + 1 :=
      dvd_trans hldvd (X_pow_add_one_dvd_X_pow_mul_add_one l (m / l))
    have hdecomp : (X ^ m + 1 : (ZMod 2)[X]) =
        X ^ (m % l) * (X ^ (l * (m / l)) + 1) + (X ^ (m % l) + 1) := by
      conv_lhs => rw [hdiv, pow_add]
      calc X ^ (l * (m / l)) * X ^ (m % l) + 1
          = X ^ (m % l) * (X ^ (l * (m / l)) + 1) + (X ^ (m % l) + 1) -
              (2 : (ZMod 2)[X]) * X ^ (m % l) := by ring
        _ = X ^ (m % l) * (X ^ (l * (m / l)) + 1) + (X ^ (m % l) + 1) - 0 := by
            rw [poly_two_eq_zero, zero_mul]
        _ = X ^ (m % l) * (X ^ (l * (m / l)) + 1) + (X ^ (m % l) + 1) := sub_zero _
    have hdvd_rem : F ∣ X ^ (m % l) + 1 := by
      have hadd : F ∣ (X ^ m + 1 : (ZMod 2)[X]) - X ^ (m % l) * (X ^ (l * (m / l)) + 1) :=
        dvd_sub hm (dvd_mul_of_dvd_right hdvd_lq _)
      rwa [hdecomp, add_sub_cancel_left] at hadd
    by_contra hnot
    have hrpos : 0 < m % l :=
      Nat.pos_of_ne_zero fun h ↦ hnot (Nat.dvd_of_mod_eq_zero h)
    have hrlt : m % l < l := Nat.mod_lt m hlpos
    have hex := exists_pos_dvd_X_pow_add_one hF0
    have hl_eq : l = @Nat.find (fun k ↦ 0 < k ∧ F ∣ X ^ k + 1) (Classical.decPred _) hex := by
      change polyOrder F = _
      rw [polyOrder_def, dite_eq_left hex]
    have hrlt' : m % l < @Nat.find (fun k ↦ 0 < k ∧ F ∣ X ^ k + 1) (Classical.decPred _) hex :=
      hl_eq ▸ hrlt
    exact @Nat.find_min (fun k ↦ 0 < k ∧ F ∣ X ^ k + 1) (Classical.decPred _) hex
      (m % l) hrlt' ⟨hrpos, hdvd_rem⟩
  · rintro ⟨q, rfl⟩
    exact dvd_trans (polyOrder_dvd_X_pow_add_one hF0) (X_pow_add_one_dvd_X_pow_mul_add_one _ q)

/-- Every irreducible polynomial $g \in \mathbb{F}_2[X]$ with $g(0) = 1$ has odd order
$\mathrm{ord}(g)$. -/
theorem odd_polyOrder_of_irreducible {g : (ZMod 2)[X]} (hg : Irreducible g)
    (hg0 : g.eval 0 = 1) : Odd (polyOrder g) := by
  by_contra hnot
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hnot
  have hlpos : 0 < polyOrder g := polyOrder_pos hg0
  have hkpos : 0 < k := by omega
  have hdvd2 : g ∣ (X ^ k + 1 : (ZMod 2)[X]) ^ 2 := by
    rw [poly_add_sq, one_pow, ← pow_mul, mul_comm k 2, two_mul, ← hk]
    exact polyOrder_dvd_X_pow_add_one hg0
  have hdvd1 : g ∣ X ^ k + 1 := hg.prime.dvd_of_dvd_pow hdvd2
  have hle : polyOrder g ≤ k :=
    Nat.le_of_dvd hkpos ((dvd_X_pow_add_one_iff_polyOrder_dvd hg0 k).mp hdvd1)
  omega

/-- For any irreducible polynomial $g \in \mathbb{F}_2[X]$ with $g(0) = 1$,
$\mathrm{ord}(g) \mid 2^{\deg g} - 1$. -/
theorem polyOrder_dvd_two_pow_sub_one_of_irreducible {g : (ZMod 2)[X]} (hg : Irreducible g)
    (hg0 : g.eval 0 = 1) : polyOrder g ∣ 2 ^ g.natDegree - 1 := by
  classical
  rw [← dvd_X_pow_add_one_iff_polyOrder_dvd hg0, ← AdjoinRoot.mk_eq_zero]
  have : Fact (Irreducible g) := ⟨hg⟩
  have hg_ne : g ≠ 0 := hg.ne_zero
  let pb := AdjoinRoot.powerBasis hg_ne
  have : Module.Finite (ZMod 2) (AdjoinRoot g) := pb.finite
  have : Finite (AdjoinRoot g) := Module.finite_of_finite (ZMod 2)
  have hcardK : Nat.card (AdjoinRoot g) = 2 ^ g.natDegree := by
    rw [Nat.card_congr (pb.basis.repr.toEquiv.trans Finsupp.equivFunOnFinite)]
    simp only [Nat.card_pi, Nat.card_zmod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [AdjoinRoot.powerBasis_dim hg_ne]
  have hroot_ne : AdjoinRoot.root g ≠ 0 := by
    intro h0
    have hgx : g = X :=
      eq_of_associated_zmod2 (hg.associated_of_dvd Polynomial.irreducible_X
        (AdjoinRoot.mk_eq_zero.mp h0))
    rw [hgx, eval_X] at hg0
    exact absurd hg0 (by decide)
  let u : (AdjoinRoot g)ˣ := Units.mk0 (AdjoinRoot.root g) hroot_ne
  have hpow_unit : u ^ (2 ^ g.natDegree - 1) = 1 := by
    have hord_dvd : orderOf u ∣ 2 ^ g.natDegree - 1 := by
      rw [← hcardK, ← Nat.card_units (AdjoinRoot g)]
      exact orderOf_dvd_natCard u
    exact orderOf_dvd_iff_pow_eq_one.mp hord_dvd
  have hpow_root : AdjoinRoot.root g ^ (2 ^ g.natDegree - 1) = 1 := by
    have h := congrArg Units.val hpow_unit
    simpa [u] using h
  rw [map_add, map_pow, map_one, AdjoinRoot.mk_X, hpow_root]
  have h11 : (1 + 1 : AdjoinRoot g) = 0 := by
    rw [← map_one (AdjoinRoot.of g), ← map_add, show (1 + 1 : ZMod 2) = 0 from rfl, map_zero]
  exact h11

end PolynomialOrder

end Papers.arxiv_2509_24839
