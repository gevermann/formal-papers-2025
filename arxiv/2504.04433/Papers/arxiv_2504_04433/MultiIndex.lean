module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Motaz Mokatren, "On composition of
   muiltivariable formal power series", arXiv:2504.04433, https://arxiv.org/abs/2504.04433.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPowerSeries.InverseFunction

import Mathlib.Data.Sym.Card
import Mathlib.Order.WellFounded

/-!
# Multi-Index Degree Blocks and Degree-Lexicographic Orderings

This module formalizes the multi-index degree blocks $\hat{\alpha}_k \subseteq \mathbb{N}_0^n$,
their stars-and-bars cardinality, and the lexicographic and degree-lexicographic well-orderings
from Section 2 of Motaz Mokatren, *On composition of muiltivariable formal power series*
(`arXiv:2504.04433v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_04433.hatAlpha`, `Papers.arxiv_2504_04433.hatAlphaLe`,
  `Papers.arxiv_2504_04433.degree_eq_sum`, `Papers.arxiv_2504_04433.card_hatAlpha`:
  degree-$k$ multi-index blocks $\hat{\alpha}_k \subseteq \mathbb{N}_0^n$, total degree formula,
  and the stars-and-bars cardinality $|\hat{\alpha}_k| = \binom{n + k - 1}{n - 1}$ for $n > 0$.
- `Papers.arxiv_2504_04433.lexLt_iff_first_diff`, `Papers.arxiv_2504_04433.degLexLt`,
  `Papers.arxiv_2504_04433.degLexLe`, `Papers.arxiv_2504_04433.wellFounded_degLexLt`,
  `Papers.arxiv_2504_04433.existsUnique_degLex_min`,
  `Papers.arxiv_2504_04433.coeff_nsmul_pow_of_degLexLe`,
  `Papers.arxiv_2504_04433.coeff_sum_nsmul_prod_pow_of_degLexLe`:
  first-differing-coordinate lexicographic ordering, degree-lexicographic well-ordering on
  $\mathbb{N}_0^n$, and leading-power coefficients at `degLexLe`-minimal exponents.

## Source correspondence

Source file: `main.tex` (`arXiv:2504.04433v1`):

- **Section 2, multi-index blocks $\hat{\alpha}_k$, Remark 1, and Definition 4** (`main.tex`,
  lines 148–156, 170–172):
  `hatAlpha`, `hatAlpha_def`, `degree_eq_sum`, `mem_hatAlpha`, `existsUnique_mem_hatAlpha`,
  `hatAlpha_zero_right`, `hatAlphaLe`, `hatAlphaLe_def`, `mem_hatAlphaLe`, `card_hatAlpha`.
- **Section 2, lexicographic ordering on $\mathbb{N}_0^n$** (`main.tex`, line 157):
  `lexLt_iff_first_diff`, `degLexLt`, `degLexLt_def`, `degLexLt_iff`, `degLexLe`, `degLexLe_def`,
  `degLexLe_iff`, `wellFounded_degLexLt`, `exists_degLex_min`, `existsUnique_degLex_min`,
  `coeff_eq_zero_of_degLexLt_nsmul`, `coeff_nsmul_pow_of_degLexLe`,
  `coeff_eq_zero_of_degLexLt_sum_nsmul`, `coeff_sum_nsmul_prod_pow_of_degLexLe`.

## Formalization Notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2504_04433

open MvPowerSeries

/-! ### 1. Multi-index degree blocks $\hat{\alpha}_k$ -/

section HatAlpha

/-- The finset $\hat{\alpha}_k$ of multi-indices $\alpha \in \mathbb{N}_0^n$ of total degree $k$. -/
noncomputable def hatAlpha (n k : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finset.piAntidiag (Finset.univ : Finset (Fin n)) k).map
    Finsupp.equivFunOnFinite.symm.toEmbedding

/-- Definitional formula for `hatAlpha`. -/
theorem hatAlpha_def (n k : ℕ) :
    hatAlpha n k =
      (Finset.piAntidiag (Finset.univ : Finset (Fin n)) k).map
        Finsupp.equivFunOnFinite.symm.toEmbedding := by
  rfl

/-- Total degree $|\alpha| = \sum_{i=1}^n \alpha_i$ of a multi-index $\alpha \in \mathbb{N}_0^n$. -/
theorem degree_eq_sum {n : ℕ} (α : Fin n →₀ ℕ) :
    α.degree = ∑ i : Fin n, α i := by
  rw [Finsupp.degree_eq_sum]

/-- Membership in `hatAlpha n k` is equivalent to having total degree `k`. -/
@[simp, grind =]
theorem mem_hatAlpha {n k : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ hatAlpha n k ↔ α.degree = k := by
  rw [hatAlpha, Finset.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [Finset.mem_piAntidiag] at hf
    simp [Finsupp.degree_eq_sum, hf.1]
  · intro hdeg
    refine ⟨α, ?_, by ext i; rfl⟩
    rw [Finset.mem_piAntidiag]
    exact ⟨by simpa [Finsupp.degree_eq_sum] using hdeg, fun i _ ↦ Finset.mem_univ i⟩

/-- Every multi-index $\alpha \in \mathbb{N}_0^n$ belongs to `hatAlpha n k` for a unique $k$. -/
theorem existsUnique_mem_hatAlpha {n : ℕ} (α : Fin n →₀ ℕ) :
    ∃! k : ℕ, α ∈ hatAlpha n k :=
  ⟨α.degree, mem_hatAlpha.mpr rfl, fun _ hk ↦ (mem_hatAlpha.mp hk).symm⟩

/-- The degree-`0` multi-index block `hatAlpha n 0` consists solely of `0`. -/
@[simp]
theorem hatAlpha_zero_right (n : ℕ) : hatAlpha n 0 = {0} := by
  ext α
  simp [Finsupp.degree_eq_zero_iff]

/-- The finset of multi-indices $\alpha \in \mathbb{N}_0^n$ of total degree at most $k$. -/
noncomputable def hatAlphaLe (n k : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finset.range (k + 1)).biUnion (hatAlpha n)

/-- Definitional formula for `hatAlphaLe`. -/
theorem hatAlphaLe_def (n k : ℕ) :
    hatAlphaLe n k = (Finset.range (k + 1)).biUnion (hatAlpha n) := by
  rfl

/-- Membership in `hatAlphaLe n k` is equivalent to having total degree at most `k`. -/
@[simp, grind =]
theorem mem_hatAlphaLe {n k : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ hatAlphaLe n k ↔ α.degree ≤ k := by
  simp [hatAlphaLe]

/-- Stars-and-bars cardinality formula $|\hat{\alpha}_k| = \binom{n + k - 1}{n - 1}$ for $n > 0$. -/
theorem card_hatAlpha {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (hatAlpha n k).card = (n + k - 1).choose (n - 1) := by
  rw [hatAlpha, Finset.card_map, ← Finset.map_sym_eq_piAntidiag, Finset.card_map,
    Finset.sym_univ, Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]
  have hnk : n + k - 1 = (n - 1) + k := by omega
  rw [hnk, Nat.choose_symm_add]

end HatAlpha

/-! ### 2. Lexicographic and degree-lexicographic orderings on multi-indices -/

section Orderings

/-- First-differing-coordinate characterization of lexicographic strict inequality on
$\mathbb{N}_0^n$. -/
theorem lexLt_iff_first_diff {n : ℕ} (α β : Fin n →₀ ℕ) :
    (toLex (α : Fin n → ℕ) < toLex (β : Fin n → ℕ)) ↔
      ∃ i : Fin n, (∀ j < i, α j = β j) ∧ α i < β i := by
  rfl

/-- Strict degree-lexicographic order on multi-indices $\alpha, \beta \in \mathbb{N}_0^n$:
either $|\alpha| < |\beta|$, or $|\alpha| = |\beta|$ and $\alpha$ precedes $\beta$
lexicographically. -/
def degLexLt {n : ℕ} (α β : Fin n →₀ ℕ) : Prop :=
  α.degree < β.degree ∨ (α.degree = β.degree ∧ toLex (α : Fin n → ℕ) < toLex (β : Fin n → ℕ))

/-- Definitional expansion of `degLexLt`. -/
theorem degLexLt_def {n : ℕ} (α β : Fin n →₀ ℕ) :
    degLexLt α β =
      (α.degree < β.degree ∨
        (α.degree = β.degree ∧ toLex (α : Fin n → ℕ) < toLex (β : Fin n → ℕ))) := by
  rfl

/-- Characterization of `degLexLt`. -/
@[grind =]
theorem degLexLt_iff {n : ℕ} {α β : Fin n →₀ ℕ} :
    degLexLt α β ↔
      α.degree < β.degree ∨
        (α.degree = β.degree ∧ toLex (α : Fin n → ℕ) < toLex (β : Fin n → ℕ)) := by
  rfl

/-- Reflexive closure of the degree-lexicographic order on $\mathbb{N}_0^n$. -/
def degLexLe {n : ℕ} (α β : Fin n →₀ ℕ) : Prop :=
  α = β ∨ degLexLt α β

/-- Definitional expansion of `degLexLe`. -/
theorem degLexLe_def {n : ℕ} (α β : Fin n →₀ ℕ) :
    degLexLe α β = (α = β ∨ degLexLt α β) := by
  rfl

/-- Characterization of `degLexLe`. -/
@[grind =]
theorem degLexLe_iff {n : ℕ} {α β : Fin n →₀ ℕ} :
    degLexLe α β ↔ α = β ∨ degLexLt α β := by
  rfl

/-- Irreflexivity of `degLexLt`. -/
@[simp]
theorem degLexLt_irrefl {n : ℕ} (α : Fin n →₀ ℕ) : ¬ degLexLt α α := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

/-- Transitivity of `degLexLt`. -/
theorem degLexLt_trans {n : ℕ} {α β γ : Fin n →₀ ℕ}
    (h₁ : degLexLt α β) (h₂ : degLexLt β γ) : degLexLt α γ := by
  rcases h₁ with h₁ | ⟨hd₁, hl₁⟩ <;> rcases h₂ with h₂ | ⟨hd₂, hl₂⟩
  · exact Or.inl (lt_trans h₁ h₂)
  · exact Or.inl (hd₂ ▸ h₁)
  · exact Or.inl (hd₁.symm ▸ h₂)
  · exact Or.inr ⟨hd₁.trans hd₂, lt_trans hl₁ hl₂⟩

/-- Asymmetry of `degLexLt`. -/
theorem degLexLt_asymm {n : ℕ} {α β : Fin n →₀ ℕ} (h : degLexLt α β) : ¬ degLexLt β α :=
  fun h' ↦ degLexLt_irrefl α (degLexLt_trans h h')

/-- Trichotomy of `degLexLt` on $\mathbb{N}_0^n$. -/
theorem degLexLt_trichotomy {n : ℕ} (α β : Fin n →₀ ℕ) :
    degLexLt α β ∨ α = β ∨ degLexLt β α := by
  rcases lt_trichotomy α.degree β.degree with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy (toLex (α : Fin n → ℕ)) (toLex (β : Fin n → ℕ)) with hl | hl | hl
    · exact Or.inl (Or.inr ⟨h, hl⟩)
    · exact Or.inr (Or.inl (DFunLike.coe_injective (ofLex_inj.mp hl)))
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, hl⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- Reflexivity of `degLexLe`. -/
@[simp]
theorem degLexLe_refl {n : ℕ} (α : Fin n →₀ ℕ) : degLexLe α α :=
  Or.inl rfl

/-- Antisymmetry of `degLexLe`. -/
theorem degLexLe_antisymm {n : ℕ} {α β : Fin n →₀ ℕ}
    (h₁ : degLexLe α β) (h₂ : degLexLe β α) : α = β := by
  rcases h₁ with rfl | h₁
  · rfl
  · rcases h₂ with rfl | h₂
    · rfl
    · exact (degLexLt_asymm h₁ h₂).elim

/-- Transitivity of `degLexLe`. -/
theorem degLexLe_trans {n : ℕ} {α β γ : Fin n →₀ ℕ}
    (h₁ : degLexLe α β) (h₂ : degLexLe β γ) : degLexLe α γ := by
  rcases h₁ with rfl | h₁
  · exact h₂
  · rcases h₂ with rfl | h₂
    · exact Or.inr h₁
    · exact Or.inr (degLexLt_trans h₁ h₂)

/-- Totality of `degLexLe`. -/
theorem degLexLe_total {n : ℕ} (α β : Fin n →₀ ℕ) : degLexLe α β ∨ degLexLe β α := by
  rcases degLexLt_trichotomy α β with h | rfl | h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr (Or.inr h)

/-- `degLexLe α β` implies `α.degree ≤ β.degree`. -/
theorem degLexLe_imp_degree_le {n : ℕ} {α β : Fin n →₀ ℕ} (h : degLexLe α β) :
    α.degree ≤ β.degree := by
  rcases h with rfl | h | ⟨h, _⟩
  · exact le_rfl
  · exact h.le
  · exact h.le

/-- Strict translation invariance of `degLexLt` under right addition. -/
theorem degLexLt_add_right {n : ℕ} {α β : Fin n →₀ ℕ} (γ : Fin n →₀ ℕ)
    (h : degLexLt α β) : degLexLt (α + γ) (β + γ) := by
  rcases h with hdeg | ⟨hdeg, i, hprev, hi⟩
  · exact Or.inl (by simpa [map_add] using Nat.add_lt_add_right hdeg γ.degree)
  · refine Or.inr ⟨by simp [map_add, hdeg], i, fun j hj ↦ ?_, ?_⟩
    · have hj' : α j = β j := hprev j hj
      simp [hj']
    · simpa using Nat.add_lt_add_right hi (γ i)

/-- Addition of a strict `degLexLt` inequality and a non-strict `degLexLe` inequality yields a
strict `degLexLt` inequality. -/
theorem degLexLt_add_of_degLexLt_of_degLexLe {n : ℕ} {α₁ β₁ α₂ β₂ : Fin n →₀ ℕ}
    (h₁ : degLexLt α₁ β₁) (h₂ : degLexLe α₂ β₂) : degLexLt (α₁ + α₂) (β₁ + β₂) := by
  rcases h₂ with rfl | h₂
  · exact degLexLt_add_right α₂ h₁
  · refine degLexLt_trans (degLexLt_add_right α₂ h₁) ?_
    simpa [add_comm] using degLexLt_add_right β₁ h₂

/-- Compatibility of `degLexLe` with addition on both arguments. -/
theorem degLexLe_add {n : ℕ} {α₁ β₁ α₂ β₂ : Fin n →₀ ℕ}
    (h₁ : degLexLe α₁ β₁) (h₂ : degLexLe α₂ β₂) : degLexLe (α₁ + α₂) (β₁ + β₂) := by
  rcases h₁ with rfl | h₁
  · rcases h₂ with rfl | h₂
    · exact Or.inl rfl
    · exact Or.inr (by simpa [add_comm] using degLexLt_add_right α₁ h₂)
  · exact Or.inr (degLexLt_add_of_degLexLt_of_degLexLe h₁ h₂)

/-- Every nonempty predicate on $\mathbb{N}_0^n$ admits a `degLexLe`-least element. -/
theorem exists_degLex_min {n : ℕ} {P : (Fin n →₀ ℕ) → Prop} (hP : ∃ α, P α) :
    ∃ μ, P μ ∧ ∀ α, P α → degLexLe μ α := by
  classical
  rcases hP with ⟨α₀, hα₀⟩
  have hex : ∃ k : ℕ, ∃ α : Fin n →₀ ℕ, α.degree = k ∧ P α := ⟨α₀.degree, α₀, rfl, hα₀⟩
  let k₀ := Nat.find hex
  let S : Finset (Lex (Fin n →₀ ℕ)) := ((hatAlpha n k₀).filter P).map toLex.toEmbedding
  have hS : S.Nonempty := by
    rcases Nat.find_spec hex with ⟨α₁, hdeg₁, hP₁⟩
    exact ⟨toLex α₁, Finset.mem_map.mpr
      ⟨α₁, Finset.mem_filter.mpr ⟨mem_hatAlpha.mpr hdeg₁, hP₁⟩, rfl⟩⟩
  let μ : Fin n →₀ ℕ := ofLex (S.min' hS)
  have hμ_mem : μ ∈ (hatAlpha n k₀).filter P := by
    rcases Finset.mem_map.mp (Finset.min'_mem S hS) with ⟨β, hβ, hβeq⟩
    have hμβ : β = μ := by simpa [μ] using congrArg ofLex hβeq
    rwa [← hμβ]
  obtain ⟨hμ_deg, hμ_P⟩ := Finset.mem_filter.mp hμ_mem
  rw [mem_hatAlpha] at hμ_deg
  refine ⟨μ, hμ_P, fun α hα ↦ ?_⟩
  rcases (Nat.find_min' hex ⟨α, rfl, hα⟩).lt_or_eq with hk_lt | hk_eq
  · exact Or.inr (Or.inl (hμ_deg ▸ hk_lt))
  · have hα_mem : toLex α ∈ S :=
      Finset.mem_map.mpr ⟨α, Finset.mem_filter.mpr ⟨mem_hatAlpha.mpr hk_eq.symm, hα⟩, rfl⟩
    rcases (Finset.min'_le S (toLex α) hα_mem).eq_or_lt with heq | hlt
    · exact Or.inl (by simpa [μ] using congrArg ofLex heq)
    · have hlt' : toLex μ < toLex α := hlt
      exact Or.inr (Or.inr ⟨hμ_deg.trans hk_eq, Finsupp.Lex.lt_iff.mp hlt'⟩)

/-- Every nonempty predicate on $\mathbb{N}_0^n$ admits a unique `degLexLe`-least element. -/
theorem existsUnique_degLex_min {n : ℕ} {P : (Fin n →₀ ℕ) → Prop} (hP : ∃ α, P α) :
    ∃! μ, P μ ∧ ∀ α, P α → degLexLe μ α := by
  rcases exists_degLex_min hP with ⟨μ, hμP, hμmin⟩
  exact ⟨μ, ⟨hμP, hμmin⟩, fun ν ⟨hνP, hνmin⟩ ↦ degLexLe_antisymm (hνmin μ hμP) (hμmin ν hνP)⟩

/-- Strict degree-lexicographic order `degLexLt` is well-founded on $\mathbb{N}_0^n$. -/
theorem wellFounded_degLexLt {n : ℕ} : WellFounded (degLexLt (n := n)) := by
  rw [WellFounded.wellFounded_iff_has_min]
  intro S ⟨α₀, hα₀⟩
  rcases exists_degLex_min ⟨α₀, hα₀⟩ with ⟨μ, hμS, hμmin⟩
  refine ⟨μ, hμS, fun α hα hlt ↦ ?_⟩
  rcases hμmin α hα with rfl | hlt'
  · exact degLexLt_irrefl _ hlt
  · exact degLexLt_asymm hlt hlt'

/-- If every nonzero coefficient of $h$ lies at or above $\mu$ under `degLexLe`, then all
coefficients of $h^m$ strictly below $m \cdot \mu$ under `degLexLt` vanish. -/
theorem coeff_eq_zero_of_degLexLt_nsmul {n : ℕ} {R : Type*} [Semiring R]
    {h : MvPowerSeries (Fin n) R} {μ : Fin n →₀ ℕ}
    (hmin : ∀ α, coeff α h ≠ 0 → degLexLe μ α) :
    ∀ (m : ℕ) {β : Fin n →₀ ℕ}, degLexLt β (m • μ) → coeff β (h ^ m) = 0
  | 0, β, hβ => by
    exfalso
    rw [zero_nsmul] at hβ
    rcases hβ with hdeg | ⟨_, _, _, hi⟩
    · exact Nat.not_lt_zero _ hdeg
    · exact Nat.not_lt_zero _ hi
  | m + 1, β, hβ => by
    classical
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp1 : coeff p.1 (h ^ m) = 0
    · simp [hp1]
    by_cases hp2 : coeff p.2 h = 0
    · simp [hp2]
    exfalso
    have hle1 : degLexLe (m • μ) p.1 := by
      rcases degLexLt_trichotomy p.1 (m • μ) with hlt | heq | hgt
      · exact (hp1 (coeff_eq_zero_of_degLexLt_nsmul hmin m hlt)).elim
      · exact heq ▸ degLexLe_refl _
      · exact Or.inr hgt
    have hle : degLexLe ((m + 1) • μ) β := by
      simpa [succ_nsmul, hp] using degLexLe_add hle1 (hmin p.2 hp2)
    rcases hle with rfl | hlt
    · exact degLexLt_irrefl _ hβ
    · exact degLexLt_asymm hβ hlt

/-- If every nonzero coefficient of $h$ lies at or above $\mu$ under `degLexLe`, then the
$(m \cdot \mu)$-th coefficient of $h^m$ equals $(\mathrm{coeff}_\mu(h))^m$. -/
theorem coeff_nsmul_pow_of_degLexLe {n : ℕ} {R : Type*} [Semiring R]
    {h : MvPowerSeries (Fin n) R} {μ : Fin n →₀ ℕ}
    (hmin : ∀ α, coeff α h ≠ 0 → degLexLe μ α) :
    ∀ m : ℕ, coeff (m • μ) (h ^ m) = coeff μ h ^ m
  | 0 => by simp
  | m + 1 => by
    classical
    rw [pow_succ, pow_succ, ← coeff_nsmul_pow_of_degLexLe hmin m, coeff_mul,
      Finset.sum_eq_single (m • μ, μ)]
    · rintro ⟨u, v⟩ huv hne
      rw [Finset.mem_antidiagonal] at huv
      by_cases hu : coeff u (h ^ m) = 0
      · simp [hu]
      by_cases hv : coeff v h = 0
      · simp [hv]
      exfalso
      have hle1 : degLexLe (m • μ) u := by
        rcases degLexLt_trichotomy u (m • μ) with hlt | rfl | hgt
        · exact (hu (coeff_eq_zero_of_degLexLt_nsmul hmin m hlt)).elim
        · exact degLexLe_refl _
        · exact Or.inr hgt
      have hle2 : degLexLe μ v := hmin v hv
      rcases hle1 with rfl | hlt1
      · rcases hle2 with rfl | hlt2
        · exact hne rfl
        · have hlt : degLexLt ((m + 1) • μ) (m • μ + v) := by
            simpa [succ_nsmul, add_comm] using degLexLt_add_right (m • μ) hlt2
          rw [huv] at hlt
          exact degLexLt_irrefl _ hlt
      · have hlt : degLexLt ((m + 1) • μ) (u + v) := by
          simpa [succ_nsmul] using degLexLt_add_of_degLexLt_of_degLexLe hlt1 hle2
        rw [huv] at hlt
        exact degLexLt_irrefl _ hlt
    · intro habs
      exact (habs (Finset.mem_antidiagonal.mpr (succ_nsmul μ m).symm)).elim

/-- Multi-factor vanishing below the `degLexLe`-leading exponent sum: if every nonzero coefficient
of $h_i$ lies at or above $\mu_i$, then all coefficients of $\prod_{i \in u} h_i^{e_i}$ strictly
below $\sum_{i \in u} e_i \cdot \mu_i$ vanish. -/
theorem coeff_eq_zero_of_degLexLt_sum_nsmul {ι : Type*} {n : ℕ} {R : Type*} [CommSemiring R]
    (u : Finset ι) {h : ι → MvPowerSeries (Fin n) R} {μ : ι → Fin n →₀ ℕ}
    (hmin : ∀ i ∈ u, ∀ α, coeff α (h i) ≠ 0 → degLexLe (μ i) α) (e : ι → ℕ)
    {β : Fin n →₀ ℕ} (hβ : degLexLt β (∑ i ∈ u, e i • μ i)) :
    coeff β (∏ i ∈ u, h i ^ e i) = 0 := by
  classical
  induction u using Finset.induction_on generalizing β with
  | empty =>
    exfalso
    rw [Finset.sum_empty] at hβ
    rcases hβ with hdeg | ⟨_, _, _, hi⟩
    · exact Nat.not_lt_zero _ hdeg
    · exact Nat.not_lt_zero _ hi
  | insert a u ha ih =>
    rw [Finset.prod_insert ha, coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp1 : coeff p.1 (h a ^ e a) = 0
    · simp [hp1]
    by_cases hp2 : coeff p.2 (∏ i ∈ u, h i ^ e i) = 0
    · simp [hp2]
    exfalso
    have hmina : ∀ α, coeff α (h a) ≠ 0 → degLexLe (μ a) α :=
      hmin a (Finset.mem_insert_self a u)
    have hminu : ∀ i ∈ u, ∀ α, coeff α (h i) ≠ 0 → degLexLe (μ i) α :=
      fun i hi ↦ hmin i (Finset.mem_insert_of_mem hi)
    have hle1 : degLexLe (e a • μ a) p.1 := by
      rcases degLexLt_trichotomy p.1 (e a • μ a) with hlt | heq | hgt
      · exact (hp1 (coeff_eq_zero_of_degLexLt_nsmul hmina (e a) hlt)).elim
      · exact heq ▸ degLexLe_refl _
      · exact Or.inr hgt
    have hle2 : degLexLe (∑ i ∈ u, e i • μ i) p.2 := by
      rcases degLexLt_trichotomy p.2 (∑ i ∈ u, e i • μ i) with hlt | heq | hgt
      · exact (hp2 (ih hminu hlt)).elim
      · exact heq ▸ degLexLe_refl _
      · exact Or.inr hgt
    have hle : degLexLe (∑ i ∈ insert a u, e i • μ i) β := by
      simpa [Finset.sum_insert ha, hp] using degLexLe_add hle1 hle2
    rcases hle with rfl | hlt
    · exact degLexLt_irrefl _ hβ
    · exact degLexLt_asymm hβ hlt

/-- Multi-factor leading-coefficient formula: if every nonzero coefficient of $h_i$ lies at or
above $\mu_i$, then the $(\sum_{i \in u} e_i \cdot \mu_i)$-th coefficient of
$\prod_{i \in u} h_i^{e_i}$ equals $\prod_{i \in u} (\mathrm{coeff}_{\mu_i}(h_i))^{e_i}$. -/
theorem coeff_sum_nsmul_prod_pow_of_degLexLe {ι : Type*} {n : ℕ} {R : Type*} [CommSemiring R]
    (u : Finset ι) {h : ι → MvPowerSeries (Fin n) R} {μ : ι → Fin n →₀ ℕ}
    (hmin : ∀ i ∈ u, ∀ α, coeff α (h i) ≠ 0 → degLexLe (μ i) α) (e : ι → ℕ) :
    coeff (∑ i ∈ u, e i • μ i) (∏ i ∈ u, h i ^ e i) =
      ∏ i ∈ u, coeff (μ i) (h i) ^ e i := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    have hmina : ∀ α, coeff α (h a) ≠ 0 → degLexLe (μ a) α :=
      hmin a (Finset.mem_insert_self a u)
    have hminu : ∀ i ∈ u, ∀ α, coeff α (h i) ≠ 0 → degLexLe (μ i) α :=
      fun i hi ↦ hmin i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, coeff_mul,
      ← coeff_nsmul_pow_of_degLexLe hmina (e a), ← ih hminu,
      Finset.sum_eq_single (e a • μ a, ∑ i ∈ u, e i • μ i)]
    · rintro ⟨p₁, p₂⟩ hp hne
      rw [Finset.mem_antidiagonal] at hp
      by_cases hp1 : coeff p₁ (h a ^ e a) = 0
      · simp [hp1]
      by_cases hp2 : coeff p₂ (∏ i ∈ u, h i ^ e i) = 0
      · simp [hp2]
      exfalso
      have hle1 : degLexLe (e a • μ a) p₁ := by
        rcases degLexLt_trichotomy p₁ (e a • μ a) with hlt | rfl | hgt
        · exact (hp1 (coeff_eq_zero_of_degLexLt_nsmul hmina (e a) hlt)).elim
        · exact degLexLe_refl _
        · exact Or.inr hgt
      have hle2 : degLexLe (∑ i ∈ u, e i • μ i) p₂ := by
        rcases degLexLt_trichotomy p₂ (∑ i ∈ u, e i • μ i) with hlt | rfl | hgt
        · exact (hp2 (coeff_eq_zero_of_degLexLt_sum_nsmul u hminu e hlt)).elim
        · exact degLexLe_refl _
        · exact Or.inr hgt
      rcases hle1 with rfl | hlt1
      · rcases hle2 with rfl | hlt2
        · exact hne rfl
        · have hlt := degLexLt_add_right (e a • μ a) hlt2
          rw [add_comm p₂, add_comm (∑ i ∈ u, e i • μ i), hp] at hlt
          exact degLexLt_irrefl _ hlt
      · have hlt := degLexLt_add_of_degLexLt_of_degLexLe hlt1 hle2
        rw [hp] at hlt
        exact degLexLt_irrefl _ hlt
    · intro habs
      exact (habs (Finset.mem_antidiagonal.mpr rfl)).elim

end Orderings

end Papers.arxiv_2504_04433
