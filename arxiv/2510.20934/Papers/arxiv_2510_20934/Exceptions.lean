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

public import Papers.arxiv_2510_20934.Defs

import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Multiset.Count
import Mathlib.Tactic.Push
import Papers.arxiv_2510_20934.ExceptionCases

/-!
# Classification of $P(3)$ Exceptions for Lacunary Spectra ($q > 3$)

This module establishes the complete eight-case description of $P(3)$ exceptions $D \in A_E^3$ for
symmetric lacunary spectra $A_{\lambda, q}$ with constant $> 3$, the equivalence between
$A_E^3 \neq \emptyset$ and the two exceptional lacunary relations, the exact two-representation
characterization of $A_E^3$, and the repeated-summand property, under standard Lean axioms:

- **Exceptional lacunary relations**: `ExistsExceptionEqOne` and `ExistsExceptionEqTwo`.
- **Eight-case exception classification**: `mem_p3Exceptions_cases` and `p3Exceptions_nonempty_iff`.
- **Two-representation & repetition properties**: `rep3_eq_pair_of_lt_abs_lt`,
  `exists_lt_abs_lt_of_mem_p3Exceptions`, `mem_p3Exceptions_iff_exists_two_rep3`,
  `mem_p3Exceptions_of_two_distinct_rep3`, and `exists_not_nodup_of_mem_p3Exceptions`.

## Main declarations

- `Papers.arxiv_2510_20934.ExistsExceptionEqOne`,
  `Papers.arxiv_2510_20934.ExistsExceptionEqTwo`,
  `Papers.arxiv_2510_20934.existsExceptionEqOne_iff`,
  `Papers.arxiv_2510_20934.existsExceptionEqTwo_iff`.
- `Papers.arxiv_2510_20934.mem_p3Exceptions_cases`,
  `Papers.arxiv_2510_20934.p3Exceptions_nonempty_iff`,
  `Papers.arxiv_2510_20934.mem_p3Exceptions_iff_exists_two_rep3`,
  `Papers.arxiv_2510_20934.exists_lt_abs_lt_of_mem_p3Exceptions`,
  `Papers.arxiv_2510_20934.exists_not_nodup_of_mem_p3Exceptions`.

## Source correspondence

Formalizes `SFE.tex` (`arXiv:2510.20934v1`):
- `\label{P3exceptions}`, `\label{DescriptionOfExceptions}`: `ExistsExceptionEqOne`,
  `ExistsExceptionEqTwo`, `mem_p3Exceptions_cases`, `mem_p3Exceptions_iff_exists_two_rep3`,
  `p3Exceptions_nonempty_iff`.
- `\label{Nodoublerepetition}`: `exists_lt_abs_lt_of_mem_p3Exceptions`,
  `exists_not_nodup_of_mem_p3Exceptions`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_20934

/-- The first exceptional lacunary relation
$\lambda_{n+1} = 3 \lambda_n + \lambda_m + \lambda_k$ with
$0 \le \lambda_m \le \lambda_k \le \lambda_n$ and $\lambda_k > 0$. -/
def ExistsExceptionEqOne (lam : ℕ → ℕ) : Prop :=
  ∃ n m k, 1 ≤ n ∧ lam m ≤ lam k ∧ lam k ≤ lam n ∧ 0 < lam k ∧
    lam (n + 1) = 3 * lam n + lam m + lam k

/-- The second exceptional lacunary relation
$\lambda_{n+1} + \lambda_m = 3 \lambda_n + \lambda_k$ with
$0 \le \lambda_m < \lambda_k \le \lambda_n$. -/
def ExistsExceptionEqTwo (lam : ℕ → ℕ) : Prop :=
  ∃ n m k, 1 ≤ n ∧ lam m < lam k ∧ lam k ≤ lam n ∧ lam (n + 1) + lam m = 3 * lam n + lam k

@[simp] theorem existsExceptionEqOne_iff {lam : ℕ → ℕ} :
    ExistsExceptionEqOne lam ↔ ∃ n m k, 1 ≤ n ∧ lam m ≤ lam k ∧ lam k ≤ lam n ∧ 0 < lam k ∧
      lam (n + 1) = 3 * lam n + lam m + lam k := by rfl

@[simp] theorem existsExceptionEqTwo_iff {lam : ℕ → ℕ} :
    ExistsExceptionEqTwo lam ↔ ∃ n m k, 1 ≤ n ∧ lam m < lam k ∧ lam k ≤ lam n ∧
      lam (n + 1) + lam m = 3 * lam n + lam k := by rfl

private lemma multiset_sum_map_mul (s : ℤ) (T : Multiset ℤ) :
    (T.map (s * ·)).sum = s * T.sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih, Int.mul_add]

private lemma mem_rep3_contains_top_or_prev {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {n : ℕ} {D : ℤ} (hn1 : 1 ≤ n) (hlo : (lam n : ℤ) < D) (hhi : D < (lam (n + 1) : ℤ))
    {m : Multiset ℤ} (hm : m ∈ rep3 (lacunarySpec lam) D) :
    (lam (n + 1) : ℤ) ∈ m ∨ (lam n : ℤ) ∈ m := by
  have hlam3 := (isLacunaryThree_iff.mp hlam).2.2
  rcases mem_rep3.mp hm with ⟨hmcard, hmmem, hmsum⟩
  have hDnot : D ∉ lacunarySpec lam := not_mem_lacunarySpec_of_lt_abs_lt hlam
    (by rw [abs_of_pos (by omega)]; exact hlo) (by rw [abs_of_pos (by omega)]; exact hhi)
  have hne0 : m ≠ 0 := fun h0 ↦ by rw [h0] at hmcard; simp at hmcard
  rcases multiset_exists_max Int.natAbs hne0 with ⟨x₁, hx₁, hx₁max⟩
  rcases Multiset.exists_cons_of_mem hx₁ with ⟨m', hm'⟩
  have hm'2 : m'.card = 2 := by have := hmcard; rw [hm', Multiset.card_cons] at this; omega
  rcases Multiset.card_eq_two.mp hm'2 with ⟨x₂, x₃, rfl⟩
  have h1 : x₁ ∈ lacunarySpec lam := hmmem x₁ (hm' ▸ by simp)
  have h2 : x₂ ∈ lacunarySpec lam := hmmem x₂ (hm' ▸ by simp)
  have h3 : x₃ ∈ lacunarySpec lam := hmmem x₃ (hm' ▸ by simp)
  rcases natAbs_mem_range_of_mem_lacunarySpec h1 with ⟨a₁, ha₁⟩
  rcases natAbs_mem_range_of_mem_lacunarySpec h2 with ⟨a₂, ha₂⟩
  rcases natAbs_mem_range_of_mem_lacunarySpec h3 with ⟨a₃, ha₃⟩
  have hsum : x₁ + x₂ + x₃ = D := by
    have := hmsum; rw [hm'] at this; simp [Multiset.insert_eq_cons] at this; omega
  have hmax2 : x₂.natAbs ≤ x₁.natAbs := hx₁max x₂ (hm' ▸ by simp)
  have hmax3 : x₃.natAbs ≤ x₁.natAbs := hx₁max x₃ (hm' ▸ by simp)
  have hmono := strictMono_of_isLacunaryThree hlam
  have ha21 := hmono.le_iff_le.mp (show lam a₂ ≤ lam a₁ by omega)
  have ha31 := hmono.le_iff_le.mp (show lam a₃ ≤ lam a₁ by omega)
  have ha₁_ge : n ≤ a₁ := by
    by_contra hlt; have := three_mul_lt_of_lt hlam (show a₁ < n by omega); omega
  have ha₁_le : a₁ ≤ n + 1 := by
    by_contra hgt; have := three_mul_lt_of_lt hlam (show n + 1 < a₁ by omega)
    by_cases h2eq : a₂ = a₁
    · rcases Int.natAbs_eq_natAbs_iff.mp (show x₂.natAbs = x₁.natAbs by rw [← ha₁, ← ha₂, h2eq])
        with h21 | h21
      · rcases (lt_or_eq_of_le ha31).imp (three_mul_lt_of_lt hlam) id with h3lt | rfl
        · omega
        · rcases Int.natAbs_eq_natAbs_iff.mp (show x₃.natAbs = x₁.natAbs by omega) with _ | _
          · omega
          · exact hDnot (by rwa [show D = x₁ by omega])
      · exact hDnot (by rwa [show D = x₃ by omega])
    · by_cases h3eq : a₃ = a₁
      · rcases Int.natAbs_eq_natAbs_iff.mp (show x₃.natAbs = x₁.natAbs by rw [← ha₁, ← ha₃, h3eq])
          with _ | _
        · have := three_mul_lt_of_lt hlam (show a₂ < a₁ by omega); omega
        · exact hDnot (by rwa [show D = x₂ by omega])
      · have := three_mul_lt_of_lt hlam (show a₂ < a₁ by omega)
        have := three_mul_lt_of_lt hlam (show a₃ < a₁ by omega); omega
  rcases (show a₁ = n ∨ a₁ = n + 1 by omega) with ha_eq | ha_eq
  · right; subst ha_eq
    rw [hm', show x₁ = lam a₁ by rcases Int.natAbs_eq x₁ with _ | _ <;> omega]; simp
  · left; subst ha_eq
    by_cases hx1 : x₁ = lam (n + 1)
    · rw [hm', hx1]; simp
    · by_cases hx2 : x₂ = lam (n + 1)
      · rw [hm', hx2]; simp [Multiset.insert_eq_cons]
      · by_cases hx3 : x₃ = lam (n + 1)
        · rw [hm', hx3]; simp [Multiset.insert_eq_cons]
        · have hx1neg : x₁ = -(lam (n + 1) : ℤ) := by rcases Int.natAbs_eq x₁ with _ | _ <;> omega
          have hx2le : x₂ ≤ lam n := by
            rcases lt_or_eq_of_le ha21 with hlt | heq
            · have := hmono.monotone (show a₂ ≤ n by omega); omega
            · have : x₂.natAbs = lam (n + 1) := by rw [← ha₂, heq]
              rcases Int.natAbs_eq x₂ with _ | _ <;> omega
          have hx3le : x₃ ≤ lam n := by
            rcases lt_or_eq_of_le ha31 with hlt | heq
            · have := hmono.monotone (show a₃ ≤ n by omega); omega
            · have : x₃.natAbs = lam (n + 1) := by rw [← ha₃, heq]
              rcases Int.natAbs_eq x₃ with _ | _ <;> omega
          have := hlam3 n hn1; omega

private lemma eq_of_common_mem_rep3 {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {D c : ℤ} {m₁ m₂ : Multiset ℤ} (hm₁ : m₁ ∈ rep3 (lacunarySpec lam) D)
    (hm₂ : m₂ ∈ rep3 (lacunarySpec lam) D) (hc₁ : c ∈ m₁) (hc₂ : c ∈ m₂) (hDc : D ≠ c) :
    m₁ = m₂ := by
  rcases Multiset.exists_cons_of_mem hc₁ with ⟨p₁, rfl⟩
  rcases Multiset.exists_cons_of_mem hc₂ with ⟨p₂, rfl⟩
  rcases mem_rep3.mp hm₁ with ⟨hm₁card, hm₁mem, hm₁sum⟩
  rcases mem_rep3.mp hm₂ with ⟨hm₂card, hm₂mem, hm₂sum⟩
  have hp₁ : p₁ ∈ rep2 (lacunarySpec lam) (D - c) := mem_rep2.mpr
    ⟨by simp at hm₁card; omega, fun x hx ↦ hm₁mem x (Multiset.mem_cons_of_mem hx),
     by simp at hm₁sum; omega⟩
  have hp₂ : p₂ ∈ rep2 (lacunarySpec lam) (D - c) := mem_rep2.mpr
    ⟨by simp at hm₂card; omega, fun x hx ↦ hm₂mem x (Multiset.mem_cons_of_mem hx),
     by simp at hm₂sum; omega⟩
  rcases (isP2Point_iff.mp (isP2Set_iff.mp (isP2Set_lacunarySpec hlam) (D - c)
    (rep2_nonempty_iff_mem_sumset2.mp ⟨p₁, hp₁⟩))).2 with huniq | htriv
  · rcases isUniqueP2Point_iff.mp huniq with ⟨_, _, huniq⟩
    rw [(huniq p₁ hp₁).trans (huniq p₂ hp₂).symm]
  · have h0 := (isTrivialP2Point_iff.mp htriv).1; exact absurd (by omega) hDc

/-- Any integer $D$ with $\lambda_n < |D| < \lambda_{n+1}$ ($n \ge 1$) admitting two distinct
threefold representations $m_1 \neq m_2$ in $A_{\lambda, q}$ has `rep3 (lacunarySpec lam) D =
{m₁, m₂}`. -/
theorem rep3_eq_pair_of_lt_abs_lt {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {n : ℕ} {D : ℤ} (hn1 : 1 ≤ n) (hlo : (lam n : ℤ) < |D|) (hhi : |D| < (lam (n + 1) : ℤ))
    {m₁ m₂ : Multiset ℤ} (hm₁ : m₁ ∈ rep3 (lacunarySpec lam) D)
    (hm₂ : m₂ ∈ rep3 (lacunarySpec lam) D) (hne : m₁ ≠ m₂) :
    rep3 (lacunarySpec lam) D = {m₁, m₂} := by
  have hpos : ∀ {E : ℤ} {u₁ u₂ : Multiset ℤ}, (lam n : ℤ) < E → E < (lam (n + 1) : ℤ) →
      u₁ ∈ rep3 (lacunarySpec lam) E → u₂ ∈ rep3 (lacunarySpec lam) E → u₁ ≠ u₂ →
      rep3 (lacunarySpec lam) E = {u₁, u₂} := by
    intro E u₁ u₂ hElo hEhi hu₁ hu₂ hune; ext u
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hu ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> assumption⟩
    rcases mem_rep3_contains_top_or_prev hlam hn1 hElo hEhi hu₁ with h1a | h1b <;>
      rcases mem_rep3_contains_top_or_prev hlam hn1 hElo hEhi hu₂ with h2a | h2b
    · exact absurd (eq_of_common_mem_rep3 hlam hu₁ hu₂ h1a h2a (by omega)) hune
    · exact (mem_rep3_contains_top_or_prev hlam hn1 hElo hEhi hu).imp
        (fun h3a ↦ eq_of_common_mem_rep3 hlam hu hu₁ h3a h1a (by omega))
        (fun h3b ↦ eq_of_common_mem_rep3 hlam hu hu₂ h3b h2b (by omega))
    · exact ((mem_rep3_contains_top_or_prev hlam hn1 hElo hEhi hu).imp
        (fun h3a ↦ eq_of_common_mem_rep3 hlam hu hu₂ h3a h2a (by omega))
        (fun h3b ↦ eq_of_common_mem_rep3 hlam hu hu₁ h3b h1b (by omega))).symm
    · exact absurd (eq_of_common_mem_rep3 hlam hu₁ hu₂ h1b h2b (by omega)) hune
  rcases le_or_gt 0 D with hge | hlt
  · rw [abs_of_nonneg hge] at hlo hhi; exact hpos hlo hhi hm₁ hm₂ hne
  · rw [abs_of_neg hlt] at hlo hhi
    have hinv : ∀ u : Multiset ℤ, (u.map (-·)).map (-·) = u := fun u ↦ by simp [Multiset.map_map]
    have hne' : m₁.map (-·) ≠ m₂.map (-·) := fun heq ↦ hne (by rw [← hinv m₁, ← hinv m₂, heq])
    have heq := hpos hlo hhi (map_neg_mem_rep3_iff.mpr hm₁) (map_neg_mem_rep3_iff.mpr hm₂) hne'
    ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← map_neg_mem_rep3_iff, heq]
    exact ⟨fun h ↦ h.imp (fun h ↦ by rw [← hinv u, ← hinv m₁, h])
      (fun h ↦ by rw [← hinv u, ← hinv m₂, h]), fun h ↦ h.imp (congrArg _) (congrArg _)⟩

private lemma pack_p3Exception_case {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam) {n : ℕ}
    {D s' a₁ a₂ b₁ b₂ b₃ : ℤ} (hn1 : 1 ≤ n) (hs' : s' = 1 ∨ s' = -1)
    (h1 : ({s' * lam (n + 1), s' * a₁, s' * a₂} : Multiset ℤ) ∈ rep3 (lacunarySpec lam) D)
    (h2 : ({s' * b₁, s' * b₂, s' * b₃} : Multiset ℤ) ∈ rep3 (lacunarySpec lam) D)
    (hlo : (lam n : ℤ) < b₁ + b₂ + b₃) (hhi : b₁ + b₂ + b₃ < (lam (n + 1) : ℤ))
    (hb1 : b₁.natAbs ≤ lam n) (hb2 : b₂.natAbs ≤ lam n) (hb3 : b₃.natAbs ≤ lam n) :
    D = s' * ((lam (n + 1) : ℤ) + a₁ + a₂) ∧ D = s' * (b₁ + b₂ + b₃) ∧
      rep3 (lacunarySpec lam) D =
        {{s' * lam (n + 1), s' * a₁, s' * a₂}, {s' * b₁, s' * b₂, s' * b₃}} := by
  have hs1 := (triple_mem_rep3_iff.mp h1).2.2.2; have hs2 := (triple_mem_rep3_iff.mp h2).2.2.2
  have hD1 : D = s' * ((lam (n + 1) : ℤ) + a₁ + a₂) := by
    rcases hs' with h | h <;> simp [h] at hs1 ⊢ <;> omega
  have hD2 : D = s' * (b₁ + b₂ + b₃) := by rcases hs' with h | h <;> simp [h] at hs2 ⊢ <;> omega
  have habsD : |D| = b₁ + b₂ + b₃ := by
    have hpos : 0 < b₁ + b₂ + b₃ := by omega
    rw [hD2]; rcases hs' with h | h <;> rw [h]
    · rw [one_mul, abs_of_pos hpos]
    · rw [neg_one_mul, abs_neg, abs_of_pos hpos]
  have h3n := (isLacunaryThree_iff.mp hlam).2.2 n hn1
  have hn0 := pos_of_isLacunaryThree hlam hn1
  refine ⟨hD1, hD2,
    rep3_eq_pair_of_lt_abs_lt hlam hn1 (habsD ▸ hlo) (habsD ▸ hhi) h1 h2 fun heq ↦ ?_⟩
  have hmem : s' * lam (n + 1) ∈ ({s' * b₁, s' * b₂, s' * b₃} : Multiset ℤ) := heq ▸ by simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  have hsabs : ∀ x : ℤ, (s' * x).natAbs = x.natAbs := fun x ↦ by rcases hs' with h | h <;> simp [h]
  rcases hmem with h | h | h <;>
    have := congrArg Int.natAbs h <;> simp only [hsabs, Int.natAbs_natCast] at this <;> omega

/-- Full eight-case classification of every $P(3)$ exception $D \in A_E^3$, giving both
expressions for $D$ and the exact two-element set `rep3 (lacunarySpec lam) D`. -/
theorem mem_p3Exceptions_cases {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam) {D : ℤ}
    (hD : D ∈ p3Exceptions (lacunarySpec lam)) :
    ∃ n m k : ℕ, ∃ s : ℤ, 1 ≤ n ∧ (s = 1 ∨ s = -1) ∧
      ((lam m ≤ lam k ∧ lam k ≤ lam n ∧ 0 < lam k ∧ lam (n + 1) = 3 * lam n + lam m + lam k ∧
        ((D = s * ((lam (n + 1) : ℤ) - lam n - lam n) ∧ D = s * ((lam n : ℤ) + lam m + lam k) ∧
          rep3 (lacunarySpec lam) D = {{s * lam (n + 1), -(s * lam n), -(s * lam n)},
            {s * lam n, s * lam m, s * lam k}}) ∨
         (D = s * ((lam (n + 1) : ℤ) - lam n - lam m) ∧ D = s * ((lam n : ℤ) + lam n + lam k) ∧
          rep3 (lacunarySpec lam) D = {{s * lam (n + 1), -(s * lam n), -(s * lam m)},
            {s * lam n, s * lam n, s * lam k}}) ∨
         (D = s * ((lam (n + 1) : ℤ) - lam n - lam k) ∧ D = s * ((lam n : ℤ) + lam n + lam m) ∧
          rep3 (lacunarySpec lam) D = {{s * lam (n + 1), -(s * lam n), -(s * lam k)},
            {s * lam n, s * lam n, s * lam m}}) ∨
         (D = s * ((lam (n + 1) : ℤ) - lam m - lam k) ∧ D = s * ((lam n : ℤ) + lam n + lam n) ∧
          rep3 (lacunarySpec lam) D = {{s * lam (n + 1), -(s * lam m), -(s * lam k)},
            {s * lam n, s * lam n, s * lam n}}))) ∨
       (lam m < lam k ∧ lam k ≤ lam n ∧ lam (n + 1) + lam m = 3 * lam n + lam k ∧
        ((D = s * ((lam (n + 1) : ℤ) - lam n - lam n) ∧ D = s * ((lam n : ℤ) - lam m + lam k) ∧
          rep3 (lacunarySpec lam) D = {{s * lam (n + 1), -(s * lam n), -(s * lam n)},
            {s * lam n, -(s * lam m), s * lam k}}) ∨
         (D = s * ((lam (n + 1) : ℤ) - lam n + lam m) ∧ D = s * ((lam n : ℤ) + lam n + lam k) ∧
          rep3 (lacunarySpec lam) D = {{s * lam (n + 1), -(s * lam n), s * lam m},
            {s * lam n, s * lam n, s * lam k}}) ∨
         (D = s * ((lam (n + 1) : ℤ) - lam n - lam k) ∧ D = s * ((lam n : ℤ) + lam n - lam m) ∧
          rep3 (lacunarySpec lam) D = {{s * lam (n + 1), -(s * lam n), -(s * lam k)},
            {s * lam n, s * lam n, -(s * lam m)}}) ∨
         (D = s * ((lam (n + 1) : ℤ) + lam m - lam k) ∧ D = s * ((lam n : ℤ) + lam n + lam n) ∧
          rep3 (lacunarySpec lam) D = {{s * lam (n + 1), s * lam m, -(s * lam k)},
            {s * lam n, s * lam n, s * lam n}})))) := by
  have hDnot : D ∉ lacunarySpec lam := not_mem_lacunarySpec_of_mem_p3Exceptions hlam hD
  rcases mem_p3Exceptions.mp hD with ⟨hDsum, hDnotP3⟩
  rcases rep3_nonempty_iff_mem_sumset3.mpr hDsum with ⟨T₁, hT₁⟩
  have ⟨T₂, hT₂, hne⟩ : ∃ T₂ ∈ rep3 (lacunarySpec lam) D, T₁ ≠ T₂ := by
    by_contra h; push Not at h
    exact hDnotP3 (isP3Point_iff.mpr ⟨hDsum, Or.inl (isUniqueP3Point_iff.mpr
      ⟨T₁, hT₁, fun m hm ↦ (h m hm).symm⟩)⟩)
  rcases mem_rep3.mp hT₁ with ⟨hT₁card, hT₁mem, hT₁sum⟩
  rcases mem_rep3.mp hT₂ with ⟨hT₂card, hT₂mem, hT₂sum⟩
  let S := T₁ + T₂.map (-·)
  have hScard : S.card = 6 := by simp [S, hT₁card, hT₂card]
  have hSmem : ∀ x ∈ S, x ∈ lacunarySpec lam := fun x hx ↦
    (Multiset.mem_add.mp hx).elim (hT₁mem x) fun hx₂ ↦
      let ⟨y, hy, hyx⟩ := Multiset.mem_map.mp hx₂; hyx ▸ neg_mem_lacunarySpec (hT₂mem y hy)
  have hSsum : S.sum = 0 := by
    have h2 : (T₂.map (-·)).sum = -D := by
      rw [show T₂.map (-·) = T₂.map ((-1 : ℤ) * ·) by simp, multiset_sum_map_mul, hT₂sum]; omega
    rw [Multiset.sum_add, hT₁sum, h2]; omega
  rcases six_sum_zero_classify hlam hScard hSmem hSsum
      (no_canceling_pair_of_distinct_rep3 hlam hT₁ hT₂ hne hDnot) with
    ⟨n, m, k, s, hn1, hs, hclass⟩
  have hn0 := pos_of_isLacunaryThree hlam hn1
  have h3n := (isLacunaryThree_iff.mp hlam).2.2 n hn1
  rcases hclass with ⟨hmk, hkn, hkpos, heq1, hSeq⟩ | ⟨hmk, hkn, heq2, hSeq⟩
  · rcases split_rep3_six hs hT₁ hT₂ hSeq with ⟨s', hs', h4⟩
    refine ⟨n, m, k, s', hn1, hs', Or.inl ⟨hmk, hkn, hkpos, heq1, ?_⟩⟩
    rcases h4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hp := pack_p3Exception_case hlam hn1 hs' h1 (b₁ := lam n) (b₂ := lam m) (b₃ := lam k)
        (by simpa [mul_neg] using h2) (by omega) (by omega) (by simp) (by simp; omega)
        (by simp; omega)
      exact Or.inl (by simpa [sub_eq_add_neg, mul_neg] using hp)
    · have hp := pack_p3Exception_case hlam hn1 hs' h1 (b₁ := lam n) (b₂ := lam n) (b₃ := lam k)
        (by simpa [mul_neg] using h2) (by omega) (by omega) (by simp) (by simp) (by simp; omega)
      exact Or.inr (Or.inl (by simpa [sub_eq_add_neg, mul_neg] using hp))
    · have hp := pack_p3Exception_case hlam hn1 hs' h1 (b₁ := lam n) (b₂ := lam n) (b₃ := lam m)
        (by simpa [mul_neg] using h2) (by omega) (by omega) (by simp) (by simp) (by simp; omega)
      exact Or.inr (Or.inr (Or.inl (by simpa [sub_eq_add_neg, mul_neg] using hp)))
    · have hp := pack_p3Exception_case hlam hn1 hs' h1 (b₁ := lam n) (b₂ := lam n) (b₃ := lam n)
        (by simpa [mul_neg] using h2) (by omega) (by omega) (by simp) (by simp) (by simp)
      exact Or.inr (Or.inr (Or.inr (by simpa [sub_eq_add_neg, mul_neg] using hp)))
  · have hSeq' : (T₁ + T₂.map (-·)).map (s * ·) =
        {(lam (n + 1) : ℤ), -(lam n : ℤ), -(lam n : ℤ), -(lam n : ℤ),
          (lam m : ℤ), -(lam k : ℤ)} := by
      rw [hSeq]; ext z
      simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega
    rcases split_rep3_six hs hT₁ hT₂ hSeq' with ⟨s', hs', h4⟩
    refine ⟨n, m, k, s', hn1, hs', Or.inr ⟨hmk, hkn, heq2, ?_⟩⟩
    rcases h4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hp := pack_p3Exception_case hlam hn1 hs' h1 (b₁ := lam n) (b₂ := -(lam m : ℤ))
        (b₃ := lam k) (by simpa [mul_neg] using h2) (by omega) (by omega) (by simp)
        (by simp; omega) (by simp; omega)
      exact Or.inl (by simpa [sub_eq_add_neg, mul_neg] using hp)
    · have hp := pack_p3Exception_case hlam hn1 hs' h1 (b₁ := lam n) (b₂ := lam n) (b₃ := lam k)
        (by simpa [mul_neg] using h2) (by omega) (by omega) (by simp) (by simp) (by simp; omega)
      exact Or.inr (Or.inl (by simpa [sub_eq_add_neg, mul_neg] using hp))
    · have hp := pack_p3Exception_case hlam hn1 hs' h1 (b₁ := lam n) (b₂ := lam n)
        (b₃ := -(lam m : ℤ)) (by simpa [mul_neg] using h2) (by omega) (by omega) (by simp)
        (by simp) (by simp; omega)
      exact Or.inr (Or.inr (Or.inl (by simpa [sub_eq_add_neg, mul_neg] using hp)))
    · have hp := pack_p3Exception_case hlam hn1 hs' h1 (b₁ := lam n) (b₂ := lam n) (b₃ := lam n)
        (by simpa [mul_neg] using h2) (by omega) (by omega) (by simp) (by simp) (by simp)
      exact Or.inr (Or.inr (Or.inr (by simpa [sub_eq_add_neg, mul_neg] using hp)))

/-- Every $P(3)$ exception $D \in A_E^3$ satisfies $\lambda_n < |D| < \lambda_{n+1}$ for some
$n \ge 1$. -/
theorem exists_lt_abs_lt_of_mem_p3Exceptions {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam) {D : ℤ}
    (hD : D ∈ p3Exceptions (lacunarySpec lam)) :
    ∃ n ≥ 1, (lam n : ℤ) < |D| ∧ |D| < (lam (n + 1) : ℤ) := by
  rcases mem_p3Exceptions_cases hlam hD with ⟨n, m, k, s, hn1, hs, hcases⟩
  have hn0 := pos_of_isLacunaryThree hlam hn1
  have h3n := (isLacunaryThree_iff.mp hlam).2.2 n hn1
  refine ⟨n, hn1, ?_⟩
  rcases hcases with ⟨hmk, hkn, hkpos, heq1, h4⟩ | ⟨hmk, hkn, heq2, h4⟩ <;>
    (rcases h4 with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;>
      rcases hs with rfl | rfl <;> rw [h2] <;>
      simp only [one_mul, neg_one_mul, abs_neg] <;> rw [abs_of_pos (by omega)] <;> omega)

/-- An element $D \in \mathbb{Z}$ belongs to $A_E^3$ if and only if $D$ has exactly two
distinct unordered threefold representations in $A_{\lambda, q}$. -/
theorem mem_p3Exceptions_iff_exists_two_rep3 {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam) {D : ℤ} :
    D ∈ p3Exceptions (lacunarySpec lam) ↔
      ∃ m₁ m₂, m₁ ≠ m₂ ∧ rep3 (lacunarySpec lam) D = {m₁, m₂} := by
  constructor
  · intro hD
    rcases exists_lt_abs_lt_of_mem_p3Exceptions hlam hD with ⟨n, hn1, hlo, hhi⟩
    rcases mem_p3Exceptions.mp hD with ⟨hDsum, hDnotP3⟩
    rcases rep3_nonempty_iff_mem_sumset3.mpr hDsum with ⟨m₁, hm₁⟩
    have ⟨m₂, hm₂, hne⟩ : ∃ m₂ ∈ rep3 (lacunarySpec lam) D, m₁ ≠ m₂ := by
      by_contra h; push Not at h
      exact hDnotP3 (isP3Point_iff.mpr ⟨hDsum, Or.inl (isUniqueP3Point_iff.mpr
        ⟨m₁, hm₁, fun m hm ↦ (h m hm).symm⟩)⟩)
    exact ⟨m₁, m₂, hne, rep3_eq_pair_of_lt_abs_lt hlam hn1 hlo hhi hm₁ hm₂ hne⟩
  · rintro ⟨m₁, m₂, hne, hrep⟩
    have hm₁ : m₁ ∈ rep3 (lacunarySpec lam) D := hrep ▸ Set.mem_insert m₁ {m₂}
    have hm₂ : m₂ ∈ rep3 (lacunarySpec lam) D := hrep ▸ Set.mem_insert_of_mem m₁ rfl
    refine mem_p3Exceptions.mpr ⟨rep3_nonempty_iff_mem_sumset3.mp ⟨m₁, hm₁⟩, fun hP3 ↦ ?_⟩
    rcases (isP3Point_iff.mp hP3).2 with huniq | htriv
    · rcases isUniqueP3Point_iff.mp huniq with ⟨_, _, huniq⟩
      exact hne ((huniq m₁ hm₁).trans (huniq m₂ hm₂).symm)
    · have hDA := (isTrivialP3Point_iff.mp htriv).1
      have ht : ∀ i : ℕ,
          ({D, (lam i : ℤ), -(lam i : ℤ)} : Multiset ℤ) ∈ rep3 (lacunarySpec lam) D :=
        fun i ↦ triple_mem_rep3_iff.mpr ⟨hDA, mem_lacunarySpec_iff.mpr ⟨i, Or.inl rfl⟩,
          mem_lacunarySpec_iff.mpr ⟨i, Or.inr rfl⟩, by omega⟩
      have hne_triv : ∀ {a b : ℕ}, a < b →
          ({D, (lam a : ℤ), -(lam a : ℤ)} : Multiset ℤ) ≠ {D, (lam b : ℤ), -(lam b : ℤ)} := by
        intro a b hab heq; simp only [Multiset.insert_eq_cons] at heq
        have hmem : (lam b : ℤ) ∈ ((lam a : ℤ) ::ₘ -(lam a : ℤ) ::ₘ 0 : Multiset ℤ) :=
          (Multiset.cons_inj_right D).mp heq ▸ by simp
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
        have := strictMono_of_isLacunaryThree hlam hab; omega
      have ht0 := ht 0; have ht1 := ht 1; have ht2 := ht 2
      have h01 := hne_triv (show 0 < 1 by omega); have h02 := hne_triv (show 0 < 2 by omega)
      have h12 := hne_triv (show 1 < 2 by omega)
      rw [hrep] at ht0 ht1 ht2; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht0 ht1 ht2
      rcases ht0 with rfl | rfl <;> rcases ht1 with h1 | h1 <;> rcases ht2 with h2 | h2 <;>
        first | exact h01 h1.symm | exact h02 h2.symm | exact h12 (h1.trans h2.symm)

/-- Any integer $D \notin A_{\lambda, q}$ admitting two distinct threefold representations in
$A_{\lambda, q}$ belongs to $A_E^3$. -/
theorem mem_p3Exceptions_of_two_distinct_rep3 {lam : ℕ → ℕ} {D : ℤ} {T₁ T₂ : Multiset ℤ}
    (h1 : T₁ ∈ rep3 (lacunarySpec lam) D) (h2 : T₂ ∈ rep3 (lacunarySpec lam) D) (hne : T₁ ≠ T₂)
    (hnot : D ∉ lacunarySpec lam) : D ∈ p3Exceptions (lacunarySpec lam) := by
  refine mem_p3Exceptions.mpr ⟨rep3_nonempty_iff_mem_sumset3.mp ⟨T₁, h1⟩, fun hP3 ↦ ?_⟩
  rcases (isP3Point_iff.mp hP3).2 with huniq | htriv
  · rcases isUniqueP3Point_iff.mp huniq with ⟨_, _, huniq⟩
    exact hne ((huniq T₁ h1).trans (huniq T₂ h2).symm)
  · exact hnot (isTrivialP3Point_iff.mp htriv).1

/-- $A_E^3$ is nonempty if and only if $\lambda$ satisfies at least one of the two exceptional
lacunary equations. -/
theorem p3Exceptions_nonempty_iff {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam) :
    (p3Exceptions (lacunarySpec lam)).Nonempty ↔
      ExistsExceptionEqOne lam ∨ ExistsExceptionEqTwo lam := by
  constructor
  · rintro ⟨D, hD⟩; rcases mem_p3Exceptions_cases hlam hD with ⟨n, m, k, _, hn1, _, h⟩
    exact h.imp (fun ⟨hmk, hkn, hkpos, heq1, _⟩ ↦
        existsExceptionEqOne_iff.mpr ⟨n, m, k, hn1, hmk, hkn, hkpos, heq1⟩)
      (fun ⟨hmk, hkn, heq2, _⟩ ↦ existsExceptionEqTwo_iff.mpr ⟨n, m, k, hn1, hmk, hkn, heq2⟩)
  · have h3mem : ∀ {n : ℕ} {u v : ℤ}, 1 ≤ n → u ∈ lacunarySpec lam → v ∈ lacunarySpec lam →
        (lam (n + 1) : ℤ) + u + v = 3 * lam n →
        3 * (lam n : ℤ) ∈ p3Exceptions (lacunarySpec lam) := by
      intro n u v hn1 hu hv heq
      have hn0 := pos_of_isLacunaryThree hlam hn1
      have h3n := (isLacunaryThree_iff.mp hlam).2.2 n hn1
      have hmn : (lam n : ℤ) ∈ lacunarySpec lam := mem_lacunarySpec_iff.mpr ⟨n, Or.inl rfl⟩
      have hmn1 : (lam (n + 1) : ℤ) ∈ lacunarySpec lam :=
        mem_lacunarySpec_iff.mpr ⟨n + 1, Or.inl rfl⟩
      refine mem_p3Exceptions_of_two_distinct_rep3
        (T₁ := {(lam n : ℤ), (lam n : ℤ), (lam n : ℤ)}) (T₂ := {(lam (n + 1) : ℤ), u, v})
        (triple_mem_rep3_iff.mpr ⟨hmn, hmn, hmn, by omega⟩)
        (triple_mem_rep3_iff.mpr ⟨hmn1, hu, hv, heq⟩) (fun h ↦ by
          have hmem : (lam (n + 1) : ℤ) ∈ ({(lam n : ℤ), (lam n : ℤ), (lam n : ℤ)} : Multiset ℤ) :=
            h ▸ by simp
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
          omega)
        (not_mem_lacunarySpec_of_lt_abs_lt hlam (n := n)
          (by rw [abs_of_pos (by omega)]; omega) (by rw [abs_of_pos (by omega)]; omega))
    rintro (h1 | h2)
    · rcases existsExceptionEqOne_iff.mp h1 with ⟨n, m, k, hn1, _, _, _, heq1⟩
      exact ⟨3 * lam n, h3mem hn1 (mem_lacunarySpec_iff.mpr ⟨m, Or.inr rfl⟩)
        (mem_lacunarySpec_iff.mpr ⟨k, Or.inr rfl⟩) (by omega)⟩
    · rcases existsExceptionEqTwo_iff.mp h2 with ⟨n, m, k, hn1, _, _, heq2⟩
      exact ⟨3 * lam n, h3mem hn1 (mem_lacunarySpec_iff.mpr ⟨m, Or.inl rfl⟩)
        (mem_lacunarySpec_iff.mpr ⟨k, Or.inr rfl⟩) (by omega)⟩

/-- Every $P(3)$ exception $D \in A_E^3$ admits a representation in `rep3 (lacunarySpec lam) D`
with a repeated element (not `Multiset.Nodup`). -/
theorem exists_not_nodup_of_mem_p3Exceptions {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam) {D : ℤ}
    (hD : D ∈ p3Exceptions (lacunarySpec lam)) :
    ∃ m ∈ rep3 (lacunarySpec lam) D, ¬ m.Nodup := by
  have hrep1 : ∀ a b : ℤ, ¬ ({a, b, b} : Multiset ℤ).Nodup := fun a b h ↦ by simp at h
  have hrep2 : ∀ a b : ℤ, ¬ ({a, a, b} : Multiset ℤ).Nodup := fun a b h ↦ by simp at h
  rcases mem_p3Exceptions_cases hlam hD with ⟨_, _, _, _, _, _, h⟩
  rcases h with ⟨_, _, _, _, h4⟩ | ⟨_, _, _, h4⟩ <;>
    (rcases h4 with ⟨_, _, hr⟩ | ⟨_, _, hr⟩ | ⟨_, _, hr⟩ | ⟨_, _, hr⟩
     · exact ⟨_, hr ▸ Set.mem_insert _ _, hrep1 _ _⟩
     · exact ⟨_, hr ▸ Set.mem_insert_of_mem _ rfl, hrep2 _ _⟩
     · exact ⟨_, hr ▸ Set.mem_insert_of_mem _ rfl, hrep2 _ _⟩
     · exact ⟨_, hr ▸ Set.mem_insert_of_mem _ rfl, hrep2 _ _⟩)

end Papers.arxiv_2510_20934
