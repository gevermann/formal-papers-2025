module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Gonçalves, João Paulo Ferreira,
   "On a Sharp Fourier Extension Inequality on the Circle with Lacunary Spectrum",
   arXiv:2510.20934, https://arxiv.org/abs/2510.20934v1, DOI: https://doi.org/10.1112/mtk.70139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20934.Exceptions

import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Multiset.Count
import Mathlib.Tactic.Push

/-!
# Partition of $A_E^3$ into $A_1^3 \cup A_2^3$, Structural Lemmas, and Base-$4$/$5$ Examples

This module partitions the $P(3)$ exception set $A_E^3$ into $A_1^3$ (`p3ExceptionsBothRep`, both
representations repeated) and $A_2^3$ (`p3ExceptionsOneRep`, one distinct-summand representation
and one repeated-summand representation), proves the structural constraints required in the
main-theorem case analysis, and evaluates $A_E^3$ explicitly for the base-$4$ and base-$5$
geometric spectra, under standard Lean axioms:

- **Partition $A_E^3 = A_1^3 \sqcup A_2^3$**: `p3ExceptionsBothRep`, `p3ExceptionsOneRep`,
  `p3ExceptionsBothRep_union_p3ExceptionsOneRep`, `disjoint_p3ExceptionsBothRep_p3ExceptionsOneRep`,
  and `exists_nodup_and_not_nodup_of_mem_p3ExceptionsOneRep`.
- **Structural constraints on repeated representations**:
  `three_lt_natAbs_of_mem_p3ExceptionsOneRep_two_zero`, `rep3_two_zero_eq_two_other`,
  `natAbs_eq_one_four_of_mem_p3ExceptionsBothRep`, `ne_zero_of_rep3_two_eq_three`,
  `eq_of_rep3_triple_eq_triple`, and `eq_of_rep3_two_zero_eq_two_zero`.
- **Base-$4$ and base-$5$ geometric spectra**: `lam4`, `lam5`, `isLacunaryThree_lam4`,
  `isLacunaryThree_lam5`, `p3Exceptions_lam5`, and `p3Exceptions_lam4`.

## Main declarations

- `Papers.arxiv_2510_20934.p3ExceptionsBothRep`, `Papers.arxiv_2510_20934.p3ExceptionsOneRep`,
  `Papers.arxiv_2510_20934.exists_nodup_and_not_nodup_of_mem_p3ExceptionsOneRep`.
- `Papers.arxiv_2510_20934.three_lt_natAbs_of_mem_p3ExceptionsOneRep_two_zero`,
  `Papers.arxiv_2510_20934.rep3_two_zero_eq_two_other`,
  `Papers.arxiv_2510_20934.natAbs_eq_one_four_of_mem_p3ExceptionsBothRep`,
  `Papers.arxiv_2510_20934.ne_zero_of_rep3_two_eq_three`,
  `Papers.arxiv_2510_20934.eq_of_rep3_triple_eq_triple`,
  `Papers.arxiv_2510_20934.eq_of_rep3_two_zero_eq_two_zero`.
- `Papers.arxiv_2510_20934.lam4`, `Papers.arxiv_2510_20934.lam5`,
  `Papers.arxiv_2510_20934.isLacunaryThree_lam4`,
  `Papers.arxiv_2510_20934.isLacunaryThree_lam5`,
  `Papers.arxiv_2510_20934.p3Exceptions_lam5`, `Papers.arxiv_2510_20934.p3Exceptions_lam4`.

## Source correspondence

Formalizes `SFE.tex` (`arXiv:2510.20934v1`):
- Section 2 base-$4$/$5$ Example (following `\label{P3exceptions}`): `lam4`, `lam5`,
  `isLacunaryThree_lam4`, `isLacunaryThree_lam5`, `p3Exceptions_lam5`, `p3Exceptions_lam4`.
- Section 3 structural decomposition of $A_E^3 = A_1^3 \cup A_2^3$:
  `p3ExceptionsBothRep`, `p3ExceptionsOneRep`,
  `exists_nodup_and_not_nodup_of_mem_p3ExceptionsOneRep`,
  `three_lt_natAbs_of_mem_p3ExceptionsOneRep_two_zero`, `rep3_two_zero_eq_two_other`,
  `natAbs_eq_one_four_of_mem_p3ExceptionsBothRep`, `ne_zero_of_rep3_two_eq_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_20934

/-! ### Decomposition of $A_E^3$ and structural lemmas -/

/-- The subset $A_1^3 \subseteq A_E^3$ of exceptions for which both threefold representations
contain a repeated element. -/
def p3ExceptionsBothRep (A : Set ℤ) : Set ℤ :=
  {D ∈ p3Exceptions A | ∀ m ∈ rep3 A D, ¬ m.Nodup}

/-- The subset $A_2^3 = A_E^3 \setminus A_1^3$ of exceptions for which one threefold
representation has distinct elements. -/
def p3ExceptionsOneRep (A : Set ℤ) : Set ℤ := p3Exceptions A \ p3ExceptionsBothRep A

@[simp] theorem mem_p3ExceptionsBothRep {A : Set ℤ} {D : ℤ} :
    D ∈ p3ExceptionsBothRep A ↔ D ∈ p3Exceptions A ∧ ∀ m ∈ rep3 A D, ¬ m.Nodup := by rfl

@[simp] theorem mem_p3ExceptionsOneRep {A : Set ℤ} {D : ℤ} :
    D ∈ p3ExceptionsOneRep A ↔ D ∈ p3Exceptions A ∧ D ∉ p3ExceptionsBothRep A := by rfl

/-- $A_1^3$ and $A_2^3$ partition $A_E^3$. -/
theorem p3ExceptionsBothRep_union_p3ExceptionsOneRep (A : Set ℤ) :
    p3ExceptionsBothRep A ∪ p3ExceptionsOneRep A = p3Exceptions A := by
  ext D; simp only [Set.mem_union, mem_p3ExceptionsBothRep, mem_p3ExceptionsOneRep]; tauto

/-- $A_1^3$ and $A_2^3$ are disjoint. -/
theorem disjoint_p3ExceptionsBothRep_p3ExceptionsOneRep (A : Set ℤ) :
    Disjoint (p3ExceptionsBothRep A) (p3ExceptionsOneRep A) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁

/-- Every element of $A_2^3$ has exactly one `Nodup` representation and one non-`Nodup`
representation in `rep3 (lacunarySpec lam) D`. -/
theorem exists_nodup_and_not_nodup_of_mem_p3ExceptionsOneRep {lam : ℕ → ℕ}
    (hlam : IsLacunaryThree lam) {D : ℤ} (hD : D ∈ p3ExceptionsOneRep (lacunarySpec lam)) :
    ∃ m₁ m₂, m₁ ≠ m₂ ∧ m₁.Nodup ∧ ¬ m₂.Nodup ∧ rep3 (lacunarySpec lam) D = {m₁, m₂} := by
  have ⟨m₁, hm₁, hnd₁⟩ : ∃ m₁ ∈ rep3 (lacunarySpec lam) D, m₁.Nodup := by
    by_contra h; push Not at h; exact hD.2 ⟨hD.1, h⟩
  rcases exists_not_nodup_of_mem_p3Exceptions hlam hD.1 with ⟨m₂, hm₂, hnd₂⟩
  have hne : m₁ ≠ m₂ := fun heq ↦ hnd₂ (heq ▸ hnd₁)
  rcases exists_lt_abs_lt_of_mem_p3Exceptions hlam hD.1 with ⟨n, hn1, hlo, hhi⟩
  exact ⟨m₁, m₂, hne, hnd₁, hnd₂, rep3_eq_pair_of_lt_abs_lt hlam hn1 hlo hhi hm₁ hm₂ hne⟩

/-- If $D \in A_2^3$ admits a representation $\{m_1, m_1, 0\}$, then $|m_1| > 3$. -/
theorem three_lt_natAbs_of_mem_p3ExceptionsOneRep_two_zero {lam : ℕ → ℕ}
    (hlam : IsLacunaryThree lam) {D m₁ : ℤ}
    (hD : D ∈ p3ExceptionsOneRep (lacunarySpec lam))
    (hrep : ({m₁, m₁, 0} : Multiset ℤ) ∈ rep3 (lacunarySpec lam) D) :
    3 < m₁.natAbs := by
  rcases isLacunaryThree_iff.mp hlam with ⟨hlam0, _, hlam3⟩
  have ⟨U, hU, hUnd⟩ : ∃ U ∈ rep3 (lacunarySpec lam) D, U.Nodup := by
    by_contra h; push Not at h; exact hD.2 ⟨hD.1, h⟩
  rcases mem_p3Exceptions_cases hlam hD.1 with ⟨n, m, k, s, hn1, hs, hcases⟩
  have hn0 := pos_of_isLacunaryThree hlam hn1; have h3n := hlam3 n hn1
  have hnotT₁ : ∀ {a b : ℤ}, a.natAbs ≤ lam n → b.natAbs ≤ lam n →
      ({m₁, m₁, 0} : Multiset ℤ) ≠ {s * lam (n + 1), a, b} := by
    intro a b ha hb heq
    have hcnt := congrArg (Multiset.count (s * lam (n + 1))) heq
    have hs1 : (s * lam (n + 1)).natAbs = lam (n + 1) := by rcases hs with h | h <;> simp [h]
    have hne0 : s * lam (n + 1) ≠ 0 := by omega
    have hnea : s * lam (n + 1) ≠ a := fun h ↦ by rw [h] at hs1; omega
    have hneb : s * lam (n + 1) ≠ b := fun h ↦ by rw [h] at hs1; omega
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
      ↓reduceIte, hne0, hnea, hneb] at hcnt
    split_ifs at hcnt <;> omega
  have hstep : ∀ {T₁ : Multiset ℤ} {x y : ℤ},
      rep3 (lacunarySpec lam) D = {T₁, {s * lam n, x, y}} →
      ({m₁, m₁, 0} : Multiset ℤ) ≠ T₁ →
      T₁.Nodup ∧ m₁.natAbs = lam n ∧ ({x, y} : Multiset ℤ) = {s * lam n, 0} := by
    intro T₁ x y hr hne1
    have hrep' : ({m₁, m₁, 0} : Multiset ℤ) = {s * lam n, x, y} := by
      have := hr ▸ hrep; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      exact this.resolve_left hne1
    have hT1nd : T₁.Nodup := by
      have := hr ▸ hU; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      rcases this with rfl | rfl
      · exact hUnd
      · rw [← hrep'] at hUnd; simp at hUnd
    have hmem : s * lam n ∈ ({m₁, m₁, 0} : Multiset ℤ) := hrep' ▸ by simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    have hsn0 : s * lam n ≠ 0 := by rcases hs with h | h <;> simp [h] <;> omega
    have hm1eq : m₁ = s * lam n := by rcases hmem with h | h | h <;> omega
    refine ⟨hT1nd, by rw [hm1eq]; rcases hs with h | h <;> simp [h], ?_⟩
    rw [hm1eq] at hrep'; simp only [Multiset.insert_eq_cons] at hrep' ⊢
    exact ((Multiset.cons_inj_right (s * lam n)).mp hrep').symm
  have hdone : ∀ {u : ℕ}, 0 < lam u → lam u < lam n → 3 < lam n := by
    intro u hu hlt
    rcases u with _ | u
    · rw [hlam0] at hu; omega
    · have h3u := three_mul_lt_of_lt hlam ((strictMono_of_isLacunaryThree hlam).lt_iff_lt.mp hlt)
      have h1u := pos_of_isLacunaryThree hlam (Nat.succ_pos u); omega
  have hpair_zero : ∀ {a b : ℤ}, ({a, b} : Multiset ℤ) = {s * lam n, 0} →
      (a = 0 ∧ b = s * lam n) ∨ (b = 0 ∧ a = s * lam n) := by
    intro a b hab
    have h0 : (0 : ℤ) ∈ ({a, b} : Multiset ℤ) := hab ▸ by simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h0
    have hsum := congrArg Multiset.sum hab
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
    rcases h0 with rfl | rfl
    · exact Or.inl ⟨rfl, by omega⟩
    · exact Or.inr ⟨rfl, by omega⟩
  have hsn : ∀ u : ℕ, (-(s * (u : ℤ))).natAbs = u := fun u ↦ by rcases hs with h | h <;> simp [h]
  have hsp : ∀ u : ℕ, (s * (u : ℤ)).natAbs = u := fun u ↦ by rcases hs with h | h <;> simp [h]
  rcases hcases with ⟨hmk, hkn, hkpos, _, h4⟩ | ⟨hmk, hkn, _, h4⟩
  · rcases h4 with ⟨_, _, hr⟩ | ⟨_, _, hr⟩ | ⟨_, _, hr⟩ | ⟨_, _, hr⟩
    · rcases hstep hr (hnotT₁ (by rw [hsn]) (by rw [hsn])) with ⟨hnd, _, _⟩; simp at hnd
    · rcases hstep hr (hnotT₁ (by rw [hsn]) (by rw [hsn]; omega)) with ⟨_, _, hp⟩
      rcases hpair_zero hp with ⟨h0, _⟩ | ⟨h0, _⟩ <;> rcases hs with rfl | rfl <;>
        simp at h0 <;> omega
    · rcases hstep hr (hnotT₁ (by rw [hsn]) (by rw [hsn]; omega)) with ⟨hnd, hm1, _⟩
      simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_singleton] at hnd
      have hne_kn : -(s * lam n) ≠ -(s * lam k) := hnd.2.1
      have hlt : lam k < lam n := by rcases hs with rfl | rfl <;> simp at hne_kn <;> omega
      rw [hm1]; exact hdone hkpos hlt
    · rcases hstep hr (hnotT₁ (by rw [hsn]; omega) (by rw [hsn]; omega)) with ⟨_, _, hp⟩
      rcases hpair_zero hp with ⟨h0, _⟩ | ⟨h0, _⟩ <;> rcases hs with rfl | rfl <;>
        simp at h0 <;> omega
  · rcases h4 with ⟨_, _, hr⟩ | ⟨_, _, hr⟩ | ⟨_, _, hr⟩ | ⟨_, _, hr⟩
    · rcases hstep hr (hnotT₁ (by rw [hsn]) (by rw [hsn])) with ⟨hnd, _, _⟩; simp at hnd
    · rcases hstep hr (hnotT₁ (by rw [hsn]) (by rw [hsp]; omega)) with ⟨_, _, hp⟩
      rcases hpair_zero hp with ⟨h0, _⟩ | ⟨h0, _⟩ <;> rcases hs with rfl | rfl <;>
        simp at h0 <;> omega
    · rcases hstep hr (hnotT₁ (by rw [hsn]) (by rw [hsn]; omega)) with ⟨hnd, hm1, _⟩
      simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_singleton] at hnd
      have hne_kn : -(s * lam n) ≠ -(s * lam k) := hnd.2.1
      have hlt : lam k < lam n := by rcases hs with rfl | rfl <;> simp at hne_kn <;> omega
      rw [hm1]; exact hdone (by omega) hlt
    · rcases hstep hr (hnotT₁ (by rw [hsp]; omega) (by rw [hsn]; omega)) with ⟨_, _, hp⟩
      rcases hpair_zero hp with ⟨h0, _⟩ | ⟨h0, _⟩ <;> rcases hs with rfl | rfl <;>
        simp at h0 <;> omega

/-- If $\{n_1, n_1, 0\}$ and $\{m_1, m_1, m_2\}$ are two distinct representations of $D$ in
$A_{\lambda, q}$, then $m_1 = -n_1$, $m_2 = 4 n_1$, and $m_2 \neq 0$. -/
theorem rep3_two_zero_eq_two_other {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam) {D n₁ m₁ m₂ : ℤ}
    (hn : ({n₁, n₁, 0} : Multiset ℤ) ∈ rep3 (lacunarySpec lam) D)
    (hm : ({m₁, m₁, m₂} : Multiset ℤ) ∈ rep3 (lacunarySpec lam) D)
    (hne : ({n₁, n₁, 0} : Multiset ℤ) ≠ {m₁, m₁, m₂}) :
    m₁ = -n₁ ∧ m₂ = 4 * n₁ ∧ m₂ ≠ 0 := by
  have hlam3 := (isLacunaryThree_iff.mp hlam).2.2
  rcases triple_mem_rep3_iff.mp hn with ⟨hn₁A, _, _, hnsum⟩
  rcases triple_mem_rep3_iff.mp hm with ⟨hm₁A, _, hm₂A, hmsum⟩
  rcases natAbs_mem_range_of_mem_lacunarySpec hn₁A with ⟨a, ha⟩
  rcases natAbs_mem_range_of_mem_lacunarySpec hm₁A with ⟨b, hb⟩
  have hab : a = b := by
    have := Int.natCast_natAbs m₂
    rcases lt_trichotomy a b with hlt | heq | hgt
    · have := three_mul_lt_of_lt hlam hlt; have := hlam3 b (by omega)
      exact absurd hm₂A (not_mem_lacunarySpec_of_lt_abs_lt hlam (n := b) (by omega) (by omega))
    · exact heq
    · have := three_mul_lt_of_lt hlam hgt; have := hlam3 a (by omega)
      exact absurd hm₂A (not_mem_lacunarySpec_of_lt_abs_lt hlam (n := a) (by omega) (by omega))
  subst hab
  rcases Int.natAbs_eq_natAbs_iff.mp (show m₁.natAbs = n₁.natAbs by omega) with rfl | hneg
  · have hm₂0 : m₂ = 0 := by omega
    subst hm₂0; exact absurd rfl hne
  · have hn₁0 : n₁ ≠ 0 := fun h0 ↦ by
      subst h0
      have hm10 : m₁ = 0 := by omega
      have hm20 : m₂ = 0 := by omega
      rw [hm10, hm20] at hne; exact hne rfl
    exact ⟨hneg, by omega, by omega⟩

/-- If $\{n_1, n_1, 0\}$ and $\{m_1, m_1, m_2\}$ are distinct threefold representations of $D$ in
$A_{\lambda, q}$, then $m_2 \neq 0$, and moreover $|n_1| = 1 \implies (|m_1|, |m_2|) = (1, 4)$ and
$|n_1| = 2 \implies (|m_1|, |m_2|) = (2, 8)$. -/
theorem natAbs_eq_one_four_of_mem_p3ExceptionsBothRep {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {D n₁ m₁ m₂ : ℤ} (hn : ({n₁, n₁, 0} : Multiset ℤ) ∈ rep3 (lacunarySpec lam) D)
    (hm : ({m₁, m₁, m₂} : Multiset ℤ) ∈ rep3 (lacunarySpec lam) D)
    (hne : ({n₁, n₁, 0} : Multiset ℤ) ≠ {m₁, m₁, m₂}) :
    m₂ ≠ 0 ∧ (n₁.natAbs = 1 → m₁.natAbs = 1 ∧ m₂.natAbs = 4) ∧
      (n₁.natAbs = 2 → m₁.natAbs = 2 ∧ m₂.natAbs = 8) := by
  rcases rep3_two_zero_eq_two_other hlam hn hm hne with ⟨hm₁, hm₂, hm₂0⟩
  exact ⟨hm₂0, fun _ ↦ ⟨by omega, by omega⟩, fun _ ↦ ⟨by omega, by omega⟩⟩

/-- If $\{n_1, n_1, n_2\}$ and $\{m_1, m_1, m_1\}$ represent the same $D$ in $A_{\lambda, q}$ with
$m_1 \neq 0$, then $n_2 \neq 0$. -/
theorem ne_zero_of_rep3_two_eq_three {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {D n₁ n₂ m₁ : ℤ} (hn : ({n₁, n₁, n₂} : Multiset ℤ) ∈ rep3 (lacunarySpec lam) D)
    (hm : ({m₁, m₁, m₁} : Multiset ℤ) ∈ rep3 (lacunarySpec lam) D) (hm₁ : m₁ ≠ 0) : n₂ ≠ 0 := by
  intro hn₂0; subst hn₂0
  rcases triple_mem_rep3_iff.mp hn with ⟨hn₁A, _, _, hnsum⟩
  rcases triple_mem_rep3_iff.mp hm with ⟨hm₁A, _, _, hmsum⟩
  rcases natAbs_mem_range_of_mem_lacunarySpec hn₁A with ⟨a, ha⟩
  rcases natAbs_mem_range_of_mem_lacunarySpec hm₁A with ⟨b, hb⟩
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have := three_mul_lt_of_lt hlam hlt; omega
  · omega
  · have := three_mul_lt_of_lt hlam hgt; omega

/-- At most one pure triple $\{n_1, n_1, n_1\}$ can represent a given integer $D$. -/
theorem eq_of_rep3_triple_eq_triple {A : Set ℤ} {D n₁ m₁ : ℤ}
    (hn : ({n₁, n₁, n₁} : Multiset ℤ) ∈ rep3 A D)
    (hm : ({m₁, m₁, m₁} : Multiset ℤ) ∈ rep3 A D) : n₁ = m₁ := by
  have := (triple_mem_rep3_iff.mp hn).2.2.2; have := (triple_mem_rep3_iff.mp hm).2.2.2; omega

/-- At most one representation of the form $\{n_1, n_1, 0\}$ can represent a given integer $D$. -/
theorem eq_of_rep3_two_zero_eq_two_zero {A : Set ℤ} {D n₁ m₁ : ℤ}
    (hn : ({n₁, n₁, 0} : Multiset ℤ) ∈ rep3 A D)
    (hm : ({m₁, m₁, 0} : Multiset ℤ) ∈ rep3 A D) : n₁ = m₁ := by
  have := (triple_mem_rep3_iff.mp hn).2.2.2; have := (triple_mem_rep3_iff.mp hm).2.2.2; omega

/-! ### Explicit examples: bases $4$ and $5$ -/

/-- The geometric sequence $0, 1, 4, 16, \dots$ generating $A_4$. -/
def lam4 : ℕ → ℕ | 0 => 0 | n + 1 => 4 ^ n

/-- The geometric sequence $0, 1, 5, 25, \dots$ generating $A_5$. -/
def lam5 : ℕ → ℕ | 0 => 0 | n + 1 => 5 ^ n

@[simp] theorem lam4_zero : lam4 0 = 0 := by rfl
@[simp] theorem lam4_succ (n : ℕ) : lam4 (n + 1) = 4 ^ n := by rfl
@[simp] theorem lam5_zero : lam5 0 = 0 := by rfl
@[simp] theorem lam5_succ (n : ℕ) : lam5 (n + 1) = 5 ^ n := by rfl

/-- The base-$4$ sequence $0, 1, 4, 16, \dots$ satisfies `IsLacunaryThree`. -/
theorem isLacunaryThree_lam4 : IsLacunaryThree lam4 := by
  refine isLacunaryThree_iff.mpr ⟨by simp, by simp, fun n hn ↦ ?_⟩; rcases n with _ | r; · omega
  have := Nat.pow_pos (show 0 < 4 by omega) (n := r); simp only [lam4_succ, Nat.pow_succ]; omega

/-- The base-$5$ sequence $0, 1, 5, 25, \dots$ satisfies `IsLacunaryThree`. -/
theorem isLacunaryThree_lam5 : IsLacunaryThree lam5 := by
  refine isLacunaryThree_iff.mpr ⟨by simp, by simp, fun n hn ↦ ?_⟩; rcases n with _ | r; · omega
  have := Nat.pow_pos (show 0 < 5 by omega) (n := r); simp only [lam5_succ, Nat.pow_succ]; omega

private lemma mem_p3Exceptions_pow_mul {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam) {q : ℕ}
    (hq : ∀ n, lam (n + 1) = q ^ n) (hq3 : 3 < q) {c : ℤ} {n : ℕ} (hc1 : 1 < c) (hcq : c < q)
    {T₁ T₂ : Multiset ℤ} (h1 : T₁ ∈ rep3 (lacunarySpec lam) (c * (q : ℤ) ^ n))
    (h2 : T₂ ∈ rep3 (lacunarySpec lam) (c * (q : ℤ) ^ n))
    (hin : (q : ℤ) ^ (n + 1) ∈ T₂) (hnot : (q : ℤ) ^ (n + 1) ∉ T₁) :
    c * (q : ℤ) ^ n ∈ p3Exceptions (lacunarySpec lam) := by
  have hpos : (0 : ℤ) < (q : ℤ) ^ n := by exact_mod_cast Nat.pow_pos (show 0 < q by omega) (n := n)
  have hlo0 : (q : ℤ) ^ n < c * (q : ℤ) ^ n := by simpa using Int.mul_lt_mul_of_pos_right hc1 hpos
  have hhi0 : c * (q : ℤ) ^ n < (q : ℤ) ^ (n + 1) := by
    rw [pow_succ, Int.mul_comm ((q : ℤ) ^ n) (q : ℤ)]; exact Int.mul_lt_mul_of_pos_right hcq hpos
  refine mem_p3Exceptions_of_two_distinct_rep3 h1 h2 (fun heq ↦ hnot (heq ▸ hin))
    (not_mem_lacunarySpec_of_lt_abs_lt hlam (n := n + 1)
      (by rw [abs_of_pos (by omega), hq]; push_cast; exact hlo0)
      (by rw [abs_of_pos (by omega), hq]; push_cast; exact hhi0))

/-- The $P(3)$ exceptions of $A_5 = \{0\} \cup \{\pm 5^n : n \ge 0\}$ are precisely
$\{\pm 3 \cdot 5^n : n \ge 0\}$. -/
theorem p3Exceptions_lam5 :
    p3Exceptions (lacunarySpec lam5) =
      {D : ℤ | ∃ n : ℕ, D = 3 * (5 : ℤ) ^ n ∨ D = -(3 * (5 : ℤ) ^ n)} := by
  have h3mem : ∀ n : ℕ, 3 * (5 : ℤ) ^ n ∈ p3Exceptions (lacunarySpec lam5) := fun n ↦ by
    have hp : (0 : ℤ) < ((5 : ℕ) : ℤ) ^ n := by
      exact_mod_cast Nat.pow_pos (show 0 < 5 by omega) (n := n)
    have hsucc := pow_succ ((5 : ℕ) : ℤ) n
    have hm1 : ((5 : ℕ) : ℤ) ^ n ∈ lacunarySpec lam5 :=
      mem_lacunarySpec_iff.mpr ⟨n + 1, Or.inl (by simp)⟩
    have hm2 := neg_mem_lacunarySpec hm1
    have hm3 : ((5 : ℕ) : ℤ) ^ (n + 1) ∈ lacunarySpec lam5 :=
      mem_lacunarySpec_iff.mpr ⟨n + 2, Or.inl (by simp)⟩
    exact mem_p3Exceptions_pow_mul isLacunaryThree_lam5 lam5_succ (q := 5) (c := 3) (n := n)
      (by omega) (by omega) (by omega) (triple_mem_rep3_iff.mpr ⟨hm1, hm1, hm1, by omega⟩)
      (triple_mem_rep3_iff.mpr ⟨hm3, hm2, hm2, by rw [hsucc]; omega⟩) (by simp) (by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
        rw [hsucc]; omega)
  ext D; simp only [Set.mem_ofPred_eq]; constructor
  · intro hD; rcases mem_p3Exceptions_cases isLacunaryThree_lam5 hD with ⟨n, m, k, s, hn1, hs, h⟩
    rcases n with _ | r; · omega
    have h1 := lam5_succ r
    have h2 : lam5 (r + 1 + 1) = 5 ^ r * 5 := by rw [lam5_succ, Nat.pow_succ]
    rcases h with ⟨hmk, hkn, _, heq1, h4⟩ | ⟨_, hkn, heq2, _⟩
    · have hkm : lam5 m = 5 ^ r ∧ lam5 k = 5 ^ r := by omega
      refine ⟨r, ?_⟩
      rcases h4 with ⟨_, hD2, _⟩ | ⟨_, hD2, _⟩ | ⟨_, hD2, _⟩ | ⟨_, hD2, _⟩ <;>
        rcases hs with rfl | rfl <;> simp [hkm.1, hkm.2] at hD2 ⊢ <;> omega
    · have := Nat.pow_pos (show 0 < 5 by omega) (n := r); omega
  · rintro ⟨n, rfl | rfl⟩; · exact h3mem n
    exact neg_mem_p3Exceptions_iff.mpr (h3mem n)

/-- The $P(3)$ exceptions of $A_4 = \{0\} \cup \{\pm 4^n : n \ge 0\}$ are precisely
$\{\pm 2 \cdot 4^n : n \ge 0\} \cup \{\pm 3 \cdot 4^n : n \ge 0\}$. -/
theorem p3Exceptions_lam4 :
    p3Exceptions (lacunarySpec lam4) =
      {D : ℤ | ∃ n : ℕ, D = 2 * (4 : ℤ) ^ n ∨ D = -(2 * (4 : ℤ) ^ n) ∨
        D = 3 * (4 : ℤ) ^ n ∨ D = -(3 * (4 : ℤ) ^ n)} := by
  have h2mem : ∀ n : ℕ, 2 * (4 : ℤ) ^ n ∈ p3Exceptions (lacunarySpec lam4) := fun n ↦ by
    have hp : (0 : ℤ) < ((4 : ℕ) : ℤ) ^ n := by
      exact_mod_cast Nat.pow_pos (show 0 < 4 by omega) (n := n)
    have hsucc := pow_succ ((4 : ℕ) : ℤ) n; have hm0 := zero_mem_lacunarySpec isLacunaryThree_lam4
    have hm1 : ((4 : ℕ) : ℤ) ^ n ∈ lacunarySpec lam4 :=
      mem_lacunarySpec_iff.mpr ⟨n + 1, Or.inl (by simp)⟩
    have hm3 : ((4 : ℕ) : ℤ) ^ (n + 1) ∈ lacunarySpec lam4 :=
      mem_lacunarySpec_iff.mpr ⟨n + 2, Or.inl (by simp)⟩
    exact mem_p3Exceptions_pow_mul isLacunaryThree_lam4 lam4_succ (q := 4) (c := 2) (n := n)
      (by omega) (by omega) (by omega) (triple_mem_rep3_iff.mpr ⟨hm1, hm1, hm0, by omega⟩)
      (triple_mem_rep3_iff.mpr ⟨hm3, neg_mem_lacunarySpec hm1, neg_mem_lacunarySpec hm1,
        by rw [hsucc]; omega⟩) (by simp) (by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
        rw [hsucc]; omega)
  have h3mem : ∀ n : ℕ, 3 * (4 : ℤ) ^ n ∈ p3Exceptions (lacunarySpec lam4) := fun n ↦ by
    have hp : (0 : ℤ) < ((4 : ℕ) : ℤ) ^ n := by
      exact_mod_cast Nat.pow_pos (show 0 < 4 by omega) (n := n)
    have hsucc := pow_succ ((4 : ℕ) : ℤ) n; have hm0 := zero_mem_lacunarySpec isLacunaryThree_lam4
    have hm1 : ((4 : ℕ) : ℤ) ^ n ∈ lacunarySpec lam4 :=
      mem_lacunarySpec_iff.mpr ⟨n + 1, Or.inl (by simp)⟩
    have hm3 : ((4 : ℕ) : ℤ) ^ (n + 1) ∈ lacunarySpec lam4 :=
      mem_lacunarySpec_iff.mpr ⟨n + 2, Or.inl (by simp)⟩
    exact mem_p3Exceptions_pow_mul isLacunaryThree_lam4 lam4_succ (q := 4) (c := 3) (n := n)
      (by omega) (by omega) (by omega) (triple_mem_rep3_iff.mpr ⟨hm1, hm1, hm1, by omega⟩)
      (triple_mem_rep3_iff.mpr ⟨hm3, neg_mem_lacunarySpec hm1, hm0, by rw [hsucc]; omega⟩)
      (by simp) (by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
        rw [hsucc]; omega)
  ext D; simp only [Set.mem_ofPred_eq]; constructor
  · intro hD; rcases mem_p3Exceptions_cases isLacunaryThree_lam4 hD with ⟨n, m, k, s, hn1, hs, h⟩
    rcases n with _ | r; · omega
    have hmono := strictMono_of_isLacunaryThree isLacunaryThree_lam4
    have h1 := lam4_succ r
    have h2 : lam4 (r + 1 + 1) = 4 ^ r * 4 := by rw [lam4_succ, Nat.pow_succ]
    rcases h with ⟨hmk, hkn, _, heq1, h4⟩ | ⟨_, hkn, heq2, h4⟩
    · have hk_eq : k = r + 1 := by
        have := hmono.le_iff_le.mp hkn; by_contra hne
        have := three_mul_lt_of_lt isLacunaryThree_lam4 (show k < r + 1 by omega); omega
      subst hk_eq; have hm0 : lam4 m = 0 := by omega
      refine ⟨r, ?_⟩
      rcases h4 with ⟨_, hD2, _⟩ | ⟨_, hD2, _⟩ | ⟨_, hD2, _⟩ | ⟨_, hD2, _⟩ <;>
        rcases hs with rfl | rfl <;> simp [hm0] at hD2 ⊢ <;> omega
    · have hkm : lam4 m = 0 ∧ lam4 k = 4 ^ r := by omega
      refine ⟨r, ?_⟩
      rcases h4 with ⟨_, hD2, _⟩ | ⟨_, hD2, _⟩ | ⟨_, hD2, _⟩ | ⟨_, hD2, _⟩ <;>
        rcases hs with rfl | rfl <;> simp [hkm.1, hkm.2] at hD2 ⊢ <;> omega
  · rintro ⟨n, rfl | rfl | rfl | rfl⟩
    · exact h2mem n
    · exact neg_mem_p3Exceptions_iff.mpr (h2mem n)
    · exact h3mem n
    · exact neg_mem_p3Exceptions_iff.mpr (h3mem n)

end Papers.arxiv_2510_20934
