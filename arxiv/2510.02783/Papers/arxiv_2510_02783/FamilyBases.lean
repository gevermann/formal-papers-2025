module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shiliaev, "On Unconditionality and
   Higher-Order Schreier Unconditionality", arXiv:2510.02783, https://arxiv.org/abs/2510.02783.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02783.ConditionA
public import PaperLib.Analysis.GreedyBasis.Characterizations

/-!
# $\mathcal{F}$-Unconditional and $\mathcal{F}$-Greedy Bases

Formalizes the basis predicates and family-transfer results of Mark Shiliaev,
*On Unconditionality and Higher-Order Schreier Unconditionality* (`arXiv:2510.02783`):

1. **Definitions 1.1 and 1.2** (`main.tex:222-231`): `IsFamilyUnconditionalWith`,
   `IsFamilyUnconditional`, `familyStrictSigmaError`, `IsFamilyGreedyWith`, `IsFamilyGreedy`,
   and `isFamilyGreedyWith_iff_le_sInf`.
2. **Monotonicity, union constancy, and almost-inclusion transfer**:
   - `IsFamilyUnconditionalWith.mono_family`, `IsFamilyGreedyWith.mono_family`
   - `isFamilyUnconditionalWith_iUnion`, `isFamilyGreedyWith_iUnion` (used in Theorem 5.2,
     `main.tex:417`)
   - `isFamilyUnconditional_of_isAlmostSubset`, `isFamilyGreedy_of_isAlmostSubset`
     (transferring $\mathcal{F}_2$-unconditionality/greediness to $\mathcal{F}_1$ whenever
     $\mathcal{F}_1 \cap \mathcal{P}(\mathbb{N}_{\ge N}) \subseteq \mathcal{F}_2$)
3. **Equivalence on $\mathcal{P}_{<\infty}(\mathbb{N})$ and Lemma 5.1 (`premain`)**:
   - `isFamilyUnconditional_univ_iff` and `isGreedy_of_isFamilyGreedy_univ`
   - `isUnconditional_of_isFamilyUnconditional_tail` and `isGreedy_of_isFamilyGreedy_tail`
     (`main.tex:409-411`)

## Main declarations

- `IsFamilyUnconditionalWith`, `IsFamilyUnconditional`, `familyStrictSigmaError`,
  `IsFamilyGreedyWith`, `IsFamilyGreedy`, `isFamilyGreedyWith_iff_le_sInf`
- `IsFamilyUnconditionalWith.mono_family`, `IsFamilyUnconditional.mono_family`,
  `IsFamilyGreedyWith.mono_family`, `IsFamilyGreedy.mono_family`
- `isFamilyUnconditionalWith_iUnion`, `isFamilyGreedyWith_iUnion`
- `isFamilyUnconditional_univ_iff`, `isGreedy_of_isFamilyGreedy_univ`
- `isFamilyUnconditional_of_isAlmostSubset`, `isFamilyGreedy_of_isAlmostSubset`
- `isUnconditional_of_isFamilyUnconditional_tail`, `isGreedy_of_isFamilyGreedy_tail`

## Source correspondence

- `main.tex:222-231`: `IsFamilyUnconditionalWith`, `IsFamilyUnconditional`, `IsFamilyGreedyWith`,
  `IsFamilyGreedy`
- `main.tex:409-411`: `isUnconditional_of_isFamilyUnconditional_tail`,
  `isGreedy_of_isFamilyGreedy_tail`
- `main.tex:417`: `isFamilyUnconditionalWith_iUnion`, `isFamilyGreedyWith_iUnion`

## Formalization Notes

None.
-/

public section

open Filter Finset Function Set
open scoped Topology

namespace Papers.arxiv_2510_02783

section Definitions

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X]
  [UniformSpace X] [Bornology X]

/-- Definition 1.2 (`main.tex:228-231`): a basis `b` is `C`-`ℱ`-unconditional if `0 < C` and
`‖x - b.proj A x‖ ≤ C * ‖x‖` for all `x : X` and all `A ∈ ℱ`. -/
def IsFamilyUnconditionalWith (b : GreedyBasis.MarkushevichBasis 𝕜 X)
    (ℱ : Set (Finset ℕ)) (C : ℝ) : Prop :=
  0 < C ∧ ∀ (x : X) (A : Finset ℕ), A ∈ ℱ → ‖x - b.proj A x‖ ≤ C * ‖x‖

theorem isFamilyUnconditionalWith_def (b : GreedyBasis.MarkushevichBasis 𝕜 X)
    (ℱ : Set (Finset ℕ)) (C : ℝ) :
    IsFamilyUnconditionalWith b ℱ C ↔
      0 < C ∧ ∀ (x : X) (A : Finset ℕ), A ∈ ℱ → ‖x - b.proj A x‖ ≤ C * ‖x‖ := Iff.rfl

@[simp, grind =]
theorem isFamilyUnconditionalWith_iff {b : GreedyBasis.MarkushevichBasis 𝕜 X}
    {ℱ : Set (Finset ℕ)} {C : ℝ} :
    IsFamilyUnconditionalWith b ℱ C ↔
      0 < C ∧ ∀ (x : X) (A : Finset ℕ), A ∈ ℱ → ‖x - b.proj A x‖ ≤ C * ‖x‖ := Iff.rfl

/-- Definition 1.2 (`main.tex:228-231`): a basis `b` is `ℱ`-unconditional if it is
`C`-`ℱ`-unconditional for some `C > 0`. -/
def IsFamilyUnconditional (b : GreedyBasis.MarkushevichBasis 𝕜 X) (ℱ : Set (Finset ℕ)) : Prop :=
  ∃ C : ℝ, IsFamilyUnconditionalWith b ℱ C

theorem isFamilyUnconditional_def (b : GreedyBasis.MarkushevichBasis 𝕜 X) (ℱ : Set (Finset ℕ)) :
    IsFamilyUnconditional b ℱ ↔ ∃ C : ℝ, IsFamilyUnconditionalWith b ℱ C := Iff.rfl

@[simp, grind =]
theorem isFamilyUnconditional_iff {b : GreedyBasis.MarkushevichBasis 𝕜 X} {ℱ : Set (Finset ℕ)} :
    IsFamilyUnconditional b ℱ ↔ ∃ C : ℝ, IsFamilyUnconditionalWith b ℱ C := Iff.rfl

/-- Best approximation error `inf { ‖x - ∑ n ∈ A, a n • b n‖ : A.card < m, A ∈ ℱ }` from
Definition 1.1 (`main.tex:225-226`). -/
noncomputable def familyStrictSigmaError (b : GreedyBasis.MarkushevichBasis 𝕜 X)
    (ℱ : Set (Finset ℕ)) (m : ℕ) (x : X) : ℝ :=
  sInf {r : ℝ | ∃ (A : Finset ℕ) (a : ℕ → 𝕜),
    A.card < m ∧ A ∈ ℱ ∧ r = ‖x - ∑ n ∈ A, a n • b n‖}

/-- Definition 1.1 (`main.tex:223-227`): a basis `b` is `C`-`ℱ`-greedy if `0 < C` and for every
`x : X`, `m : ℕ`, greedy set `Λ` of `x` of cardinality `m`, and `A ∈ ℱ` with `A.card < m` and
scalars `a : ℕ → 𝕜`, `‖x - b.proj Λ x‖ ≤ C * ‖x - ∑ n ∈ A, a n • b n‖`. -/
def IsFamilyGreedyWith (b : GreedyBasis.MarkushevichBasis 𝕜 X)
    (ℱ : Set (Finset ℕ)) (C : ℝ) : Prop :=
  0 < C ∧ ∀ (x : X) (m : ℕ) (Λ : Finset ℕ),
    Λ.card = m → b.IsGreedySet x Λ →
    ∀ (A : Finset ℕ), A.card < m → A ∈ ℱ → ∀ (a : ℕ → 𝕜),
      ‖x - b.proj Λ x‖ ≤ C * ‖x - ∑ n ∈ A, a n • b n‖

theorem isFamilyGreedyWith_def (b : GreedyBasis.MarkushevichBasis 𝕜 X)
    (ℱ : Set (Finset ℕ)) (C : ℝ) :
    IsFamilyGreedyWith b ℱ C ↔
      0 < C ∧ ∀ (x : X) (m : ℕ) (Λ : Finset ℕ),
        Λ.card = m → b.IsGreedySet x Λ →
        ∀ (A : Finset ℕ), A.card < m → A ∈ ℱ → ∀ (a : ℕ → 𝕜),
          ‖x - b.proj Λ x‖ ≤ C * ‖x - ∑ n ∈ A, a n • b n‖ := Iff.rfl

@[simp, grind =]
theorem isFamilyGreedyWith_iff {b : GreedyBasis.MarkushevichBasis 𝕜 X}
    {ℱ : Set (Finset ℕ)} {C : ℝ} :
    IsFamilyGreedyWith b ℱ C ↔
      0 < C ∧ ∀ (x : X) (m : ℕ) (Λ : Finset ℕ),
        Λ.card = m → b.IsGreedySet x Λ →
        ∀ (A : Finset ℕ), A.card < m → A ∈ ℱ → ∀ (a : ℕ → 𝕜),
          ‖x - b.proj Λ x‖ ≤ C * ‖x - ∑ n ∈ A, a n • b n‖ := Iff.rfl

/-- Equivalence between `IsFamilyGreedyWith` and the infimum inequality in Definition 1.1
(`main.tex:225-226`) for `1 ≤ m` whenever `∅ ∈ ℱ`. -/
theorem isFamilyGreedyWith_iff_le_sInf {b : GreedyBasis.MarkushevichBasis 𝕜 X}
    {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    {ℱ : Set (Finset ℕ)} (hempty : (∅ : Finset ℕ) ∈ ℱ) {C : ℝ} :
    IsFamilyGreedyWith b ℱ C ↔
      0 < C ∧ ∀ (x : X) (m : ℕ) (Λ : Finset ℕ),
        1 ≤ m → Λ.card = m → b.IsGreedySet x Λ →
        ‖x - b.proj Λ x‖ ≤ C * familyStrictSigmaError b ℱ m x := by
  constructor
  · rintro ⟨hC, h⟩
    refine ⟨hC, fun x m Λ hm hcard hΛ ↦ ?_⟩
    have hne : {r : ℝ | ∃ (A : Finset ℕ) (a : ℕ → 𝕜),
        A.card < m ∧ A ∈ ℱ ∧ r = ‖x - ∑ n ∈ A, a n • b n‖}.Nonempty :=
      ⟨‖x‖, ∅, fun _ ↦ 0, by simp; omega, hempty, by simp⟩
    have hbdd : BddBelow {r : ℝ | ∃ (A : Finset ℕ) (a : ℕ → 𝕜),
        A.card < m ∧ A ∈ ℱ ∧ r = ‖x - ∑ n ∈ A, a n • b n‖} :=
      ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact hX.norm_nonneg _⟩
    rw [familyStrictSigmaError, ← div_le_iff₀' hC]
    refine le_csInf hne ?_
    rintro _ ⟨A, a, hAm, hAℱ, rfl⟩
    rw [div_le_iff₀' hC]
    exact h x m Λ hcard hΛ A hAm hAℱ a
  · rintro ⟨hC, h⟩
    refine ⟨hC, fun x m Λ hcard hΛ A hAm hAℱ a ↦ ?_⟩
    have hm : 1 ≤ m := by omega
    have hbdd : BddBelow {r : ℝ | ∃ (A : Finset ℕ) (a : ℕ → 𝕜),
        A.card < m ∧ A ∈ ℱ ∧ r = ‖x - ∑ n ∈ A, a n • b n‖} :=
      ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact hX.norm_nonneg _⟩
    exact (h x m Λ hm hcard hΛ).trans
      (mul_le_mul_of_nonneg_left (csInf_le hbdd ⟨A, a, hAm, hAℱ, rfl⟩) hC.le)

/-- Definition 1.1 (`main.tex:223-227`): a basis `b` is `ℱ`-greedy if it is `C`-`ℱ`-greedy for
some `C > 0`. -/
def IsFamilyGreedy (b : GreedyBasis.MarkushevichBasis 𝕜 X) (ℱ : Set (Finset ℕ)) : Prop :=
  ∃ C : ℝ, IsFamilyGreedyWith b ℱ C

theorem isFamilyGreedy_def (b : GreedyBasis.MarkushevichBasis 𝕜 X) (ℱ : Set (Finset ℕ)) :
    IsFamilyGreedy b ℱ ↔ ∃ C : ℝ, IsFamilyGreedyWith b ℱ C := Iff.rfl

@[simp, grind =]
theorem isFamilyGreedy_iff {b : GreedyBasis.MarkushevichBasis 𝕜 X} {ℱ : Set (Finset ℕ)} :
    IsFamilyGreedy b ℱ ↔ ∃ C : ℝ, IsFamilyGreedyWith b ℱ C := Iff.rfl

/-! ### Monotonicity and union constancy -/

theorem IsFamilyUnconditionalWith.mono_family {b : GreedyBasis.MarkushevichBasis 𝕜 X}
    {ℱ₁ ℱ₂ : Set (Finset ℕ)} {C : ℝ} (h : IsFamilyUnconditionalWith b ℱ₂ C) (hsub : ℱ₁ ⊆ ℱ₂) :
    IsFamilyUnconditionalWith b ℱ₁ C :=
  ⟨h.1, fun x A hA ↦ h.2 x A (hsub hA)⟩

theorem IsFamilyUnconditional.mono_family {b : GreedyBasis.MarkushevichBasis 𝕜 X}
    {ℱ₁ ℱ₂ : Set (Finset ℕ)} (h : IsFamilyUnconditional b ℱ₂) (hsub : ℱ₁ ⊆ ℱ₂) :
    IsFamilyUnconditional b ℱ₁ :=
  let ⟨C, hC⟩ := h; ⟨C, hC.mono_family hsub⟩

theorem IsFamilyGreedyWith.mono_family {b : GreedyBasis.MarkushevichBasis 𝕜 X}
    {ℱ₁ ℱ₂ : Set (Finset ℕ)} {C : ℝ} (h : IsFamilyGreedyWith b ℱ₂ C) (hsub : ℱ₁ ⊆ ℱ₂) :
    IsFamilyGreedyWith b ℱ₁ C :=
  ⟨h.1, fun x m Λ hcard hΛ A hAm hA a ↦ h.2 x m Λ hcard hΛ A hAm (hsub hA) a⟩

theorem IsFamilyGreedy.mono_family {b : GreedyBasis.MarkushevichBasis 𝕜 X}
    {ℱ₁ ℱ₂ : Set (Finset ℕ)} (h : IsFamilyGreedy b ℱ₂) (hsub : ℱ₁ ⊆ ℱ₂) :
    IsFamilyGreedy b ℱ₁ :=
  let ⟨C, hC⟩ := h; ⟨C, hC.mono_family hsub⟩

/-- Union constancy for `C`-`ℱ_α`-unconditionality (`main.tex:417`). -/
theorem isFamilyUnconditionalWith_iUnion {ι : Sort*} {b : GreedyBasis.MarkushevichBasis 𝕜 X}
    {ℱ : ι → Set (Finset ℕ)} {C : ℝ} (hC : 0 < C)
    (h : ∀ i : ι, IsFamilyUnconditionalWith b (ℱ i) C) :
    IsFamilyUnconditionalWith b (⋃ i : ι, ℱ i) C := by
  refine ⟨hC, fun x A hA ↦ ?_⟩
  rw [Set.mem_iUnion] at hA
  obtain ⟨i, hi⟩ := hA
  exact (h i).2 x A hi

/-- Union constancy for `C`-`ℱ_α`-greediness (`main.tex:417`). -/
theorem isFamilyGreedyWith_iUnion {ι : Sort*} {b : GreedyBasis.MarkushevichBasis 𝕜 X}
    {ℱ : ι → Set (Finset ℕ)} {C : ℝ} (hC : 0 < C)
    (h : ∀ i : ι, IsFamilyGreedyWith b (ℱ i) C) :
    IsFamilyGreedyWith b (⋃ i : ι, ℱ i) C := by
  refine ⟨hC, fun x m Λ hcard hΛ A hAm hA a ↦ ?_⟩
  rw [Set.mem_iUnion] at hA
  obtain ⟨i, hi⟩ := hA
  exact (h i).2 x m Λ hcard hΛ A hAm hi a

end Definitions

/-! ### Equivalence on `Set.univ`, almost-inclusion transfer, and Lemma 5.1 (`premain`) -/

section NormedTransfer

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma norm_proj_le_of_card_le (b : GreedyBasis.MarkushevichBasis 𝕜 X)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hbn : ∀ n : ℕ, c₁ ≤ ‖b n‖ ∧ ‖b n‖ ≤ c₂)
    (hcn : ∀ (n : ℕ) (x : X), ‖b.coord n x‖ ≤ c₂ * ‖x‖)
    {M : ℕ} {S : Finset ℕ} (hS : S.card ≤ M) (x : X) :
    ‖b.proj S x‖ ≤ ((M : ℝ) * (c₂ * c₂) + 1) * ‖x‖ := by
  have hc₂ : 0 < c₂ := hc₁.trans_le ((hbn 0).1.trans (hbn 0).2)
  rw [GreedyBasis.MarkushevichBasis.proj_def]
  calc ‖∑ n ∈ S, b.coord n x • b n‖
      ≤ ∑ n ∈ S, ‖b.coord n x • b n‖ := norm_sum_le S _
    _ ≤ ∑ _n ∈ S, c₂ * c₂ * ‖x‖ := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [norm_smul]
        calc ‖b.coord n x‖ * ‖b n‖ ≤ (c₂ * ‖x‖) * c₂ :=
              mul_le_mul (hcn n x) (hbn n).2 (norm_nonneg _)
                (mul_nonneg hc₂.le (norm_nonneg x))
          _ = c₂ * c₂ * ‖x‖ := by ring
    _ = (S.card : ℝ) * (c₂ * c₂) * ‖x‖ := by simp [mul_assoc]
    _ ≤ ((M : ℝ) * (c₂ * c₂) + 1) * ‖x‖ := by
        have hSc : (S.card : ℝ) ≤ M := Nat.cast_le.mpr hS
        have hnn : 0 ≤ c₂ * c₂ := mul_nonneg hc₂.le hc₂.le
        have h1 : (S.card : ℝ) * (c₂ * c₂) ≤ (M : ℝ) * (c₂ * c₂) :=
          mul_le_mul_of_nonneg_right hSc hnn
        nlinarith [norm_nonneg x]

private lemma norm_finset_sum_le_of_coord_le (b : GreedyBasis.MarkushevichBasis 𝕜 X)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hbn : ∀ n : ℕ, c₁ ≤ ‖b n‖ ∧ ‖b n‖ ≤ c₂)
    {M : ℕ} {S : Finset ℕ} (hS : S.card ≤ M) (c : ℕ → 𝕜) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ n ∈ S, ‖c n‖ ≤ B) :
    ‖∑ n ∈ S, c n • b n‖ ≤ ((M : ℝ) * c₂ + 1) * B := by
  have hc₂ : 0 < c₂ := hc₁.trans_le ((hbn 0).1.trans (hbn 0).2)
  calc ‖∑ n ∈ S, c n • b n‖
      ≤ ∑ n ∈ S, ‖c n • b n‖ := norm_sum_le S _
    _ ≤ ∑ _n ∈ S, B * c₂ := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        rw [norm_smul]
        exact mul_le_mul (hc n hn) (hbn n).2 (norm_nonneg _) hB
    _ = (S.card : ℝ) * c₂ * B := by simp [mul_comm]; ring
    _ ≤ ((M : ℝ) * c₂ + 1) * B := by
        have hSc : (S.card : ℝ) ≤ M := Nat.cast_le.mpr hS
        have h1 : (S.card : ℝ) * c₂ ≤ (M : ℝ) * c₂ := mul_le_mul_of_nonneg_right hSc hc₂.le
        nlinarith

/-- A basis is `Set.univ`-unconditional if and only if it is unconditional (`b.IsUnconditional`). -/
theorem isFamilyUnconditional_univ_iff (b : GreedyBasis.MarkushevichBasis 𝕜 X) :
    IsFamilyUnconditional b Set.univ ↔ b.IsUnconditional := by
  rw [b.isUnconditional_iff]
  constructor
  · rintro ⟨C, hC0, hC⟩
    refine ⟨1 + C, ?_⟩
    rw [b.isUnconditionalWith_iff]
    refine ⟨by linarith, fun A x ↦ ?_⟩
    have h1 : b.proj A x = x - (x - b.proj A x) := by abel
    rw [h1]
    calc ‖x - (x - b.proj A x)‖ ≤ ‖x‖ + ‖x - b.proj A x‖ := norm_sub_le _ _
      _ ≤ ‖x‖ + C * ‖x‖ := by gcongr; exact hC x A (Set.mem_univ A)
      _ = (1 + C) * ‖x‖ := by ring
  · rintro ⟨K_u, hKu⟩
    rw [b.isUnconditionalWith_iff] at hKu
    refine ⟨1 + K_u, by linarith [hKu.1], fun x A _ ↦ ?_⟩
    calc ‖x - b.proj A x‖ ≤ ‖x‖ + ‖b.proj A x‖ := norm_sub_le _ _
      _ ≤ ‖x‖ + K_u * ‖x‖ := by gcongr; exact hKu.2 A x
      _ = (1 + K_u) * ‖x‖ := by ring

private lemma disjoint_superDemocratic_of_isFamilyGreedyWith
    (b : GreedyBasis.MarkushevichBasis 𝕜 X) {C : ℝ} (hg : IsFamilyGreedyWith b Set.univ C) :
    ∃ C_d : ℝ, 0 < C_d ∧ ∀ (A B : Finset ℕ) (ε δ : ℕ → 𝕜),
      Disjoint A B → A.card ≤ B.card →
      GreedyBasis.IsUnitSignOn ε A → GreedyBasis.IsUnitSignOn δ B →
      ‖b.indicatorSum ε A‖ ≤ C_d * ‖b.indicatorSum δ B‖ := by
  classical
  obtain ⟨c₁, c₂, hc₁, hbn, hcn⟩ := b.seminormalized
  have hc₂ : 0 < c₂ := hc₁.trans_le ((hbn 0).1.trans (hbn 0).2)
  let C_d : ℝ := 2 * C * (1 + c₂ * c₂) + 1
  have hCd0 : 0 < C_d := by dsimp only [C_d]; have := hg.1; positivity
  refine ⟨C_d, hCd0, fun A B ε δ hdisj hcard hε hδ ↦ ?_⟩
  rw [GreedyBasis.isUnitSignOn_iff] at hε hδ
  rcases Finset.eq_empty_or_nonempty A with rfl | hAne
  · simp only [GreedyBasis.MarkushevichBasis.indicatorSum_empty, norm_zero]
    exact mul_nonneg hCd0.le (norm_nonneg _)
  have hBne : B.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr hAne) hcard)
  obtain ⟨k₀, hk₀⟩ := Infinite.exists_notMem_finset (A ∪ B)
  simp only [Finset.mem_union, not_or] at hk₀
  let B' : Finset ℕ := insert k₀ B
  let δ' : ℕ → 𝕜 := fun n ↦ if n = k₀ then 1 else δ n
  have hB'_card : B'.card = B.card + 1 := Finset.card_insert_of_notMem hk₀.2
  have hAB'_disj : Disjoint A B' := by
    rw [Finset.disjoint_left]
    intro j hjA hjB'
    rcases Finset.mem_insert.mp hjB' with rfl | hjB
    · exact hk₀.1 hjA
    · exact Finset.disjoint_left.mp hdisj hjA hjB
  let x : X := b.indicatorSum ε A + (2 : 𝕜) • b.indicatorSum δ' B'
  have hcoord_x : ∀ n : ℕ, b.coord n x =
      if n ∈ B' then (2 : 𝕜) * δ' n else if n ∈ A then ε n else 0 := by
    intro n
    dsimp only [x]
    rw [b.indicatorSum_def, b.indicatorSum_def, map_add, map_smul, b.coord_sum, b.coord_sum]
    by_cases hnB' : n ∈ B'
    · have hnA : n ∉ A := Finset.disjoint_right.mp hAB'_disj hnB'
      simp [hnB', hnA]
    · by_cases hnA : n ∈ A <;> simp [hnB', hnA]
  have hB'_greedy : b.IsGreedySet x B' := by
    rw [b.isGreedySet_iff]
    intro n hn k hk
    rw [hcoord_x n, hcoord_x k]
    simp only [hn, hk, ↓reduceIte]
    have hδ'n : ‖δ' n‖ = 1 := by
      dsimp only [δ']
      rcases Finset.mem_insert.mp hn with rfl | hnB
      · simp
      · have hne : n ≠ k₀ := fun h ↦ hk₀.2 (h ▸ hnB)
        simp [hne, hδ n hnB]
    have hnorm_n : ‖(2 : 𝕜) * δ' n‖ = 2 := by
      rw [norm_mul, hδ'n, mul_one]
      norm_num
    rw [hnorm_n]
    split_ifs with hkA
    · rw [hε k hkA]; norm_num
    · simp
  have hproj_B' : x - b.proj B' x = b.indicatorSum ε A := by
    have hsumB' : ∑ n ∈ B', b.coord n x • b n = (2 : 𝕜) • ∑ n ∈ B', δ' n • b n := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [hcoord_x n]
      simp [hn, mul_smul]
    simp only [x, b.proj_def, b.indicatorSum_def] at hsumB' ⊢
    rw [hsumB', add_sub_cancel_right]
  have hproj_A : x - ∑ n ∈ A, ε n • b n = (2 : 𝕜) • b.indicatorSum δ' B' := by
    dsimp only [x]
    rw [b.indicatorSum_def]
    abel
  have hstep := hg.2 x B'.card B' rfl hB'_greedy A (by omega) (Set.mem_univ A) ε
  rw [hproj_B', hproj_A, norm_smul] at hstep
  have h2norm : ‖(2 : 𝕜)‖ = 2 := by norm_num
  rw [h2norm] at hstep
  have hB'_ind : b.indicatorSum δ' B' = b k₀ + b.indicatorSum δ B := by
    dsimp only [B']
    rw [b.indicatorSum_def, b.indicatorSum_def, Finset.sum_insert hk₀.2]
    have hk₀_val : δ' k₀ • b k₀ = b k₀ := by simp [δ']
    rw [hk₀_val]
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hne : n ≠ k₀ := by rintro rfl; exact hk₀.2 hn
    simp [δ', hne]
  obtain ⟨j₀, hj₀⟩ := hBne
  have hbk₀_simple : ‖b k₀‖ ≤ (c₂ * c₂) * ‖b.indicatorSum δ B‖ := by
    have hcoord_j₀ : b.coord j₀ (b.indicatorSum δ B) = δ j₀ := by
      rw [b.indicatorSum_def, b.coord_sum]
      simp [hj₀]
    have h1 : 1 ≤ c₂ * ‖b.indicatorSum δ B‖ := by
      have h := hcn j₀ (b.indicatorSum δ B)
      rw [hcoord_j₀, hδ j₀ hj₀] at h
      exact h
    calc ‖b k₀‖ ≤ c₂ * 1 := by rw [mul_one]; exact (hbn k₀).2
      _ ≤ c₂ * (c₂ * ‖b.indicatorSum δ B‖) := mul_le_mul_of_nonneg_left h1 hc₂.le
      _ = (c₂ * c₂) * ‖b.indicatorSum δ B‖ := by ring
  have hB'_norm : ‖b.indicatorSum δ' B'‖ ≤ (1 + c₂ * c₂) * ‖b.indicatorSum δ B‖ := by
    rw [hB'_ind]
    calc ‖b k₀ + b.indicatorSum δ B‖ ≤ ‖b k₀‖ + ‖b.indicatorSum δ B‖ := norm_add_le _ _
      _ ≤ (c₂ * c₂) * ‖b.indicatorSum δ B‖ + ‖b.indicatorSum δ B‖ :=
            add_le_add_left hbk₀_simple _
      _ = (1 + c₂ * c₂) * ‖b.indicatorSum δ B‖ := by ring
  calc ‖b.indicatorSum ε A‖ ≤ C * (2 * ‖b.indicatorSum δ' B'‖) := hstep
    _ ≤ C * (2 * ((1 + c₂ * c₂) * ‖b.indicatorSum δ B‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB'_norm (by norm_num)) hg.1.le
    _ ≤ C_d * ‖b.indicatorSum δ B‖ := by
          dsimp only [C_d]
          nlinarith [norm_nonneg (b.indicatorSum δ B)]

/-- A `Set.univ`-greedy basis is greedy (`b.IsGreedy`). -/
theorem isGreedy_of_isFamilyGreedy_univ (b : GreedyBasis.MarkushevichBasis 𝕜 X)
    (hg : IsFamilyGreedy b Set.univ) :
    b.IsGreedy := by
  classical
  obtain ⟨C, hC0, hC⟩ := hg
  obtain ⟨c₁, c₂, hc₁, hbn, hcn⟩ := b.seminormalized
  have hc₂ : 0 < c₂ := hc₁.trans_le ((hbn 0).1.trans (hbn 0).2)
  have hX : NormedSpace.IsQuasiNormedSpace 𝕜 X 1 :=
    NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  obtain ⟨C_d, hCd0, hCd⟩ := disjoint_superDemocratic_of_isFamilyGreedyWith b ⟨hC0, hC⟩
  have hsd : b.IsSuperDemocratic := by
    rw [b.isSuperDemocratic_iff]
    refine ⟨C_d * C_d, ?_⟩
    rw [b.isSuperDemocraticWith_iff]
    refine ⟨mul_pos hCd0 hCd0, fun A B ε δ hcard hε hδ ↦ ?_⟩
    let M := (A ∪ B).sup id + 1
    let D : Finset ℕ := (Finset.Ico M (M + A.card)).image id
    have hD_card : D.card = A.card := by
      rw [Finset.card_image_of_injective _ Function.injective_id, Nat.card_Ico]
      omega
    have hD_disj : ∀ S : Finset ℕ, S ⊆ A ∪ B → Disjoint S D := by
      intro S hS
      rw [Finset.disjoint_left]
      intro j hjS hjD
      simp only [D, Finset.mem_image, Finset.mem_Ico, id_eq] at hjD
      obtain ⟨k, hk, rfl⟩ := hjD
      have hle : k ≤ (A ∪ B).sup id := Finset.le_sup (f := id) (hS hjS)
      omega
    have h1 := hCd A D ε (fun _ ↦ 1) (hD_disj A Finset.subset_union_left)
      (by omega) hε (GreedyBasis.isUnitSign_const_one.isUnitSignOn D)
    have h2 := hCd D B (fun _ ↦ 1) δ (hD_disj B Finset.subset_union_right).symm
      (by omega) (GreedyBasis.isUnitSign_const_one.isUnitSignOn D) hδ
    calc ‖b.indicatorSum ε A‖ ≤ C_d * ‖b.indicatorSum (fun _ ↦ 1) D‖ := h1
      _ ≤ C_d * (C_d * ‖b.indicatorSum δ B‖) := mul_le_mul_of_nonneg_left h2 hCd0.le
      _ = (C_d * C_d) * ‖b.indicatorSum δ B‖ := by ring
  have hu : b.IsUnconditional := by
    rw [b.isUnconditional_iff]
    refine ⟨1 + c₂ + C * (1 + 2 * c₂ * c₂), ?_⟩
    rw [b.isUnconditionalWith_iff]
    refine ⟨by positivity, fun E x ↦ ?_⟩
    rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hxpos
    · have hx_eq : x = 0 := norm_eq_zero.mp hx0.symm
      rw [hx_eq, b.proj_def]
      simp
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (b.tendsto_coord_zero hX x) ‖x‖ hxpos
    let k₀ : ℕ := max N₀ (E.sup id + 1)
    have hk₀_not : k₀ ∉ E := fun h ↦ by
      have hle : k₀ ≤ E.sup id := Finset.le_sup (f := id) h
      have : E.sup id + 1 ≤ k₀ := le_max_right _ _
      omega
    have hk₀_coord : ‖b.coord k₀ x‖ ≤ ‖x‖ := by
      have h := hN₀ k₀ (le_max_left _ _)
      rw [dist_zero_right] at h
      exact h.le
    let r₁ : ℝ := 3 * c₂ * ‖x‖
    let r₂ : ℝ := 2 * c₂ * ‖x‖
    let y : X := x + (r₁ : 𝕜) • b.unsignedIndicatorSum E + (r₂ : 𝕜) • b k₀
    have hcoord_y : ∀ n : ℕ, b.coord n y =
        b.coord n x + (if n ∈ E then (r₁ : 𝕜) else 0) + (if n = k₀ then (r₂ : 𝕜) else 0) := by
      intro n
      dsimp only [y]
      rw [b.unsignedIndicatorSum_def, map_add, map_add, map_smul, map_smul, map_sum,
        b.biorthogonal]
      simp [b.biorthogonal, smul_eq_mul]
    let Λ : Finset ℕ := insert k₀ E
    have hΛ_greedy : b.IsGreedySet y Λ := by
      rw [b.isGreedySet_iff]
      intro n hn k hk
      simp only [Λ, Finset.mem_insert, not_or] at hn hk
      have hkn_le : ‖b.coord k y‖ ≤ c₂ * ‖x‖ := by
        rw [hcoord_y k]
        simp only [hk.1, hk.2, ↓reduceIte, add_zero]
        exact hcn k x
      refine hkn_le.trans ?_
      rcases hn with rfl | hnE
      · rw [hcoord_y k₀]
        simp only [hk₀_not, ↓reduceIte, add_zero]
        have hr₂ : ‖(r₂ : 𝕜)‖ = r₂ := by
          rw [RCLike.norm_ofReal, abs_of_pos (by positivity)]
        have htri : r₂ - ‖b.coord k₀ x‖ ≤ ‖b.coord k₀ x + (r₂ : 𝕜)‖ := by
          have := norm_sub_norm_le (r₂ : 𝕜) (-b.coord k₀ x)
          rw [sub_neg_eq_add, add_comm, norm_neg, hr₂] at this
          exact this
        have hcx : ‖b.coord k₀ x‖ ≤ c₂ * ‖x‖ := hcn k₀ x
        have hr₂_def : r₂ = 2 * (c₂ * ‖x‖) := by dsimp only [r₂]; ring
        linarith
      · have hne_k₀ : n ≠ k₀ := fun h ↦ hk₀_not (h ▸ hnE)
        rw [hcoord_y n]
        simp only [hnE, hne_k₀, ↓reduceIte, add_zero]
        have hr₁ : ‖(r₁ : 𝕜)‖ = r₁ := by
          rw [RCLike.norm_ofReal, abs_of_pos (by positivity)]
        have htri : r₁ - ‖b.coord n x‖ ≤ ‖b.coord n x + (r₁ : 𝕜)‖ := by
          have := norm_sub_norm_le (r₁ : 𝕜) (-b.coord n x)
          rw [sub_neg_eq_add, add_comm, norm_neg, hr₁] at this
          exact this
        have hcx : ‖b.coord n x‖ ≤ c₂ * ‖x‖ := hcn n x
        have hr₁_def : r₁ = 3 * (c₂ * ‖x‖) := by dsimp only [r₁]; ring
        have hsub : 3 * (c₂ * ‖x‖) - c₂ * ‖x‖ ≤ 3 * (c₂ * ‖x‖) - ‖b.coord n x‖ :=
          sub_le_sub_left hcx _
        calc c₂ * ‖x‖ ≤ 3 * (c₂ * ‖x‖) - c₂ * ‖x‖ := by
              have : 0 ≤ c₂ * ‖x‖ := mul_nonneg hc₂.le (norm_nonneg x)
              nlinarith
          _ ≤ 3 * (c₂ * ‖x‖) - ‖b.coord n x‖ := hsub
          _ = r₁ - ‖b.coord n x‖ := by rw [← hr₁_def]
          _ ≤ ‖b.coord n x + (r₁ : 𝕜)‖ := htri
    have hΛ_card : Λ.card = E.card + 1 := Finset.card_insert_of_notMem hk₀_not
    have hstep := hC y Λ.card Λ rfl hΛ_greedy E (by omega) (Set.mem_univ E) (fun _ ↦ (r₁ : 𝕜))
    have hlhs : y - b.proj Λ y = (x - b.proj E x) - b.coord k₀ x • b k₀ := by
      dsimp only [Λ]
      rw [b.proj_def, Finset.sum_insert hk₀_not]
      have hy_proj : ∀ n : ℕ, b.coord n y • b n =
          b.coord n x • b n + (if n ∈ E then (r₁ : 𝕜) • b n else 0) +
            (if n = k₀ then (r₂ : 𝕜) • b n else 0) := by
        intro n
        rw [hcoord_y n, add_smul, add_smul]
        split_ifs <;> simp
      have hk₀_term : b.coord k₀ y • b k₀ = b.coord k₀ x • b k₀ + (r₂ : 𝕜) • b k₀ := by
        rw [hy_proj k₀]
        simp [hk₀_not]
      rw [hk₀_term]
      have hsumE : ∑ n ∈ E, b.coord n y • b n =
          b.proj E x + (r₁ : 𝕜) • b.unsignedIndicatorSum E := by
        rw [b.proj_def, b.unsignedIndicatorSum_def, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hne : n ≠ k₀ := fun h ↦ hk₀_not (h ▸ hn)
        rw [hy_proj n]
        simp [hn, hne]
      rw [hsumE]
      dsimp only [y]
      abel
    have hrhs : y - ∑ n ∈ E, (r₁ : 𝕜) • b n = x + (r₂ : 𝕜) • b k₀ := by
      dsimp only [y]
      rw [b.unsignedIndicatorSum_def, Finset.smul_sum]
      abel
    rw [hlhs, hrhs] at hstep
    have hlow : ‖x - b.proj E x‖ - ‖b.coord k₀ x • b k₀‖ ≤
        ‖(x - b.proj E x) - b.coord k₀ x • b k₀‖ := norm_sub_norm_le _ _
    have hbk₀ : ‖b.coord k₀ x • b k₀‖ ≤ c₂ * ‖x‖ := by
      rw [norm_smul]
      calc ‖b.coord k₀ x‖ * ‖b k₀‖ ≤ ‖x‖ * c₂ :=
            mul_le_mul hk₀_coord (hbn k₀).2 (norm_nonneg _) hxpos.le
        _ = c₂ * ‖x‖ := mul_comm _ _
    have hhigh : ‖x + (r₂ : 𝕜) • b k₀‖ ≤ (1 + 2 * c₂ * c₂) * ‖x‖ := by
      calc ‖x + (r₂ : 𝕜) • b k₀‖ ≤ ‖x‖ + ‖(r₂ : 𝕜) • b k₀‖ := norm_add_le _ _
        _ = ‖x‖ + r₂ * ‖b k₀‖ := by
            rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity)]
        _ ≤ ‖x‖ + r₂ * c₂ := by gcongr; exact (hbn k₀).2
        _ = (1 + 2 * c₂ * c₂) * ‖x‖ := by dsimp only [r₂]; ring
    have hproj_tri : ‖b.proj E x‖ ≤ ‖x‖ + ‖x - b.proj E x‖ := by
      have := norm_sub_le x (x - b.proj E x)
      simpa using this
    calc ‖b.proj E x‖ ≤ ‖x‖ + ‖x - b.proj E x‖ := hproj_tri
      _ ≤ ‖x‖ + (‖(x - b.proj E x) - b.coord k₀ x • b k₀‖ + ‖b.coord k₀ x • b k₀‖) := by
            linarith
      _ ≤ ‖x‖ + (C * ‖x + (r₂ : 𝕜) • b k₀‖ + c₂ * ‖x‖) := by gcongr
      _ ≤ ‖x‖ + (C * ((1 + 2 * c₂ * c₂) * ‖x‖) + c₂ * ‖x‖) := by gcongr
      _ = (1 + c₂ + C * (1 + 2 * c₂ * c₂)) * ‖x‖ := by ring
  exact (b.isGreedy_iff_isUnconditional_and_isSuperDemocratic hX).mpr ⟨hu, hsd⟩

/-- Almost-inclusion transfer for unconditionality (`main.tex:419`): if `ℱ₁` is hereditary,
`IsAlmostSubset ℱ₁ ℱ₂`, and `b` is `ℱ₂`-unconditional, then `b` is `ℱ₁`-unconditional. -/
theorem isFamilyUnconditional_of_isAlmostSubset {b : GreedyBasis.MarkushevichBasis 𝕜 X}
    {ℱ₁ ℱ₂ : Set (Finset ℕ)} (hℱ₁ : IsHereditaryFamily ℱ₁)
    (halm : IsAlmostSubset ℱ₁ ℱ₂) (hu : IsFamilyUnconditional b ℱ₂) :
    IsFamilyUnconditional b ℱ₁ := by
  classical
  rw [isAlmostSubset_iff] at halm
  obtain ⟨N, hN⟩ := halm
  obtain ⟨C, hC0, hC⟩ := hu
  obtain ⟨c₁, c₂, hc₁, hbn, hcn⟩ := b.seminormalized
  have hc₂ : 0 < c₂ := hc₁.trans_le ((hbn 0).1.trans (hbn 0).2)
  let C_low : ℝ := (N : ℝ) * (c₂ * c₂) + 1
  refine ⟨C_low + C, by positivity, fun x E hE ↦ ?_⟩
  let E_low : Finset ℕ := E.filter (· < N)
  let E_high : Finset ℕ := E.filter (N ≤ ·)
  have hE_union : E_low ∪ E_high = E := by
    ext j
    simp only [E_low, E_high, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hlt : j < N
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, by omega⟩
  have hE_disj : Disjoint E_low E_high := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 : j < N := (Finset.mem_filter.mp hj1).2
    have h2 : N ≤ j := (Finset.mem_filter.mp hj2).2
    omega
  have hE_high_mem : E_high ∈ ℱ₂ :=
    hN E_high ((isHereditaryFamily_iff.mp hℱ₁) hE (Finset.filter_subset _ _))
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)
  have hE_low_card : E_low.card ≤ N := by
    have hsub : E_low ⊆ Finset.range N := fun j hj ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range N)
  have hdecomp : x - b.proj E x = (x - b.proj E_high x) - b.proj E_low x := by
    rw [b.proj_def, b.proj_def, b.proj_def, ← hE_union, Finset.sum_union hE_disj]
    abel
  rw [hdecomp]
  calc ‖(x - b.proj E_high x) - b.proj E_low x‖
      ≤ ‖x - b.proj E_high x‖ + ‖b.proj E_low x‖ := norm_sub_le _ _
    _ ≤ C * ‖x‖ + C_low * ‖x‖ :=
        add_le_add (hC x E_high hE_high_mem) (norm_proj_le_of_card_le b hc₁ hbn hcn hE_low_card x)
    _ = (C_low + C) * ‖x‖ := by ring

private lemma isGreedySet_swap {b : GreedyBasis.MarkushevichBasis 𝕜 X} {y : X} {T : Finset ℕ}
    (hT : b.IsGreedySet y T) {k i : ℕ} (hk : k ∈ T) (hi : i ∉ T)
    (hle : ‖b.coord k y‖ ≤ ‖b.coord i y‖) :
    b.IsGreedySet y (insert i (T.erase k)) ∧ (insert i (T.erase k)).card = T.card := by
  classical
  rw [b.isGreedySet_iff] at hT ⊢
  refine ⟨fun u hu v hv ↦ ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_erase, not_or] at hu hv
    have hu_ge : ‖b.coord k y‖ ≤ ‖b.coord u y‖ := by
      rcases hu with rfl | ⟨_, huT⟩
      · exact hle
      · exact (hT u huT i hi).trans' hle
    have hv_le : ‖b.coord v y‖ ≤ ‖b.coord k y‖ := by
      by_cases hvk : v = k
      · subst hvk; exact le_rfl
      · have hvT : v ∉ T := fun hvT ↦ hv.2 ⟨hvk, hvT⟩
        exact hT k hk v hvT
    exact hv_le.trans hu_ge
  · rw [Finset.card_insert_of_notMem (by simp [hi]), Finset.card_erase_of_mem hk]
    have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨k, hk⟩
    omega

private lemma exists_greedySet_near (b : GreedyBasis.MarkushevichBasis 𝕜 X) (y : X) (m : ℕ)
    (S₁ A_low : Finset ℕ)
    (hS₁ : ∀ i ∈ S₁, ∀ k ∉ S₁ ∪ A_low, ‖b.coord k y‖ ≤ ‖b.coord i y‖) :
    ∃ Λ_y : Finset ℕ, Λ_y.card = m ∧ b.IsGreedySet y Λ_y ∧
      (Λ_y \ (S₁ ∪ A_low) = ∅ ∨ S₁ ⊆ Λ_y) := by
  classical
  have hX : NormedSpace.IsQuasiNormedSpace 𝕜 X 1 :=
    NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  obtain ⟨Λ₀, hΛ₀_card, hΛ₀_greedy⟩ := b.exists_isGreedySet_card hX m y
  suffices h : ∀ (d : ℕ) (T : Finset ℕ), T.card = m → b.IsGreedySet y T →
      (T \ (S₁ ∪ A_low)).card ≤ d →
      ∃ Λ_y : Finset ℕ, Λ_y.card = m ∧ b.IsGreedySet y Λ_y ∧
        (Λ_y \ (S₁ ∪ A_low) = ∅ ∨ S₁ ⊆ Λ_y) from
    h (Λ₀ \ (S₁ ∪ A_low)).card Λ₀ hΛ₀_card hΛ₀_greedy le_rfl
  intro d
  induction d with
  | zero =>
    intro T hTcard hTgreedy hd
    refine ⟨T, hTcard, hTgreedy, Or.inl ?_⟩
    exact Finset.card_eq_zero.mp (Nat.le_zero.mp hd)
  | succ d ih =>
    intro T hTcard hTgreedy hd
    by_cases hout : T \ (S₁ ∪ A_low) = ∅
    · exact ⟨T, hTcard, hTgreedy, Or.inl hout⟩
    by_cases hin : S₁ \ T = ∅
    · exact ⟨T, hTcard, hTgreedy, Or.inr (Finset.sdiff_eq_empty_iff_subset.mp hin)⟩
    obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hout
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hin
    rw [Finset.mem_sdiff] at hk hi
    have hle : ‖b.coord k y‖ ≤ ‖b.coord i y‖ := hS₁ i hi.1 k hk.2
    obtain ⟨hT'_greedy, hT'_card⟩ := isGreedySet_swap hTgreedy hk.1 hi.2 hle
    have hsdiff_sub : insert i (T.erase k) \ (S₁ ∪ A_low) ⊆ (T \ (S₁ ∪ A_low)).erase k := by
      intro u hu
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_union,
        not_or] at hu ⊢
      rcases hu.1 with rfl | ⟨huk, huT⟩
      · exact False.elim (hu.2.1 hi.1)
      · exact ⟨huk, huT, hu.2⟩
    have hcard_lt : (insert i (T.erase k) \ (S₁ ∪ A_low)).card ≤ d := by
      have h1 := Finset.card_le_card hsdiff_sub
      rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hk)] at h1
      omega
    exact ih (insert i (T.erase k)) (hT'_card.trans hTcard) hT'_greedy hcard_lt

/-- Almost-inclusion transfer for greediness (`main.tex:419`): if `ℱ₁` is hereditary,
`IsAlmostSubset ℱ₁ ℱ₂`, and `b` is `ℱ₂`-greedy, then `b` is `ℱ₁`-greedy. -/
theorem isFamilyGreedy_of_isAlmostSubset {b : GreedyBasis.MarkushevichBasis 𝕜 X}
    {ℱ₁ ℱ₂ : Set (Finset ℕ)} (hℱ₁ : IsHereditaryFamily ℱ₁)
    (halm : IsAlmostSubset ℱ₁ ℱ₂) (hg : IsFamilyGreedy b ℱ₂) :
    IsFamilyGreedy b ℱ₁ := by
  classical
  rw [isAlmostSubset_iff] at halm
  obtain ⟨N, hN⟩ := halm
  obtain ⟨C, hC0, hC⟩ := hg
  obtain ⟨c₁, c₂, hc₁, hbn, hcn⟩ := b.seminormalized
  have hc₂ : 0 < c₂ := hc₁.trans_le ((hbn 0).1.trans (hbn 0).2)
  let M_b : ℝ := (N : ℝ) * c₂ + 1
  let C_tot : ℝ := C + M_b * (c₂ + c₂ * C + 2 * c₂)
  have hCtot : 0 < C_tot := by dsimp only [C_tot, M_b]; positivity
  refine ⟨C_tot, hCtot, fun x m Λ hcard hΛ A hAm hAℱ₁ a ↦ ?_⟩
  rw [b.isGreedySet_iff] at hΛ
  let z : X := x - ∑ n ∈ A, a n • b n
  let A_low : Finset ℕ := A.filter (· < N)
  let A_high : Finset ℕ := A.filter (N ≤ ·)
  have hA_union : A_low ∪ A_high = A := by
    ext j
    simp only [A_low, A_high, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hlt : j < N
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, by omega⟩
  have hA_disj : Disjoint A_low A_high := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 : j < N := (Finset.mem_filter.mp hj1).2
    have h2 : N ≤ j := (Finset.mem_filter.mp hj2).2
    omega
  have hA_low_card : A_low.card ≤ N := by
    have hsub : A_low ⊆ Finset.range N := fun j hj ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range N)
  have hA_high_mem : A_high ∈ ℱ₂ :=
    hN A_high ((isHereditaryFamily_iff.mp hℱ₁) hAℱ₁ (Finset.filter_subset _ _))
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)
  have hA_high_card : A_high.card < m :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_lt hAm
  let y : X := x - ∑ n ∈ A_low, a n • b n
  have hy_sub_high : y - ∑ n ∈ A_high, a n • b n = z := by
    dsimp only [y, z]
    rw [← hA_union, Finset.sum_union hA_disj]
    abel
  have hcoord_y : ∀ n : ℕ, b.coord n y = b.coord n x - (if n ∈ A_low then a n else 0) := by
    intro n
    dsimp only [y]
    rw [map_sub, b.coord_sum]
  let S₁ : Finset ℕ := Λ \ A_low
  have hS₁_prop : ∀ i ∈ S₁, ∀ k ∉ S₁ ∪ A_low, ‖b.coord k y‖ ≤ ‖b.coord i y‖ := by
    intro i hi k hk
    simp only [S₁, Finset.mem_sdiff, Finset.mem_union, not_or] at hi hk
    have hkΛ : k ∉ Λ := fun hkΛ ↦ hk.1 ⟨hkΛ, hk.2⟩
    rw [hcoord_y k, hcoord_y i]
    simp only [hk.2, hi.2, ↓reduceIte, sub_zero]
    exact hΛ i hi.1 k hkΛ
  obtain ⟨Λ_y, hΛ_y_card, hΛ_y_greedy, hΛ_y_near⟩ :=
    exists_greedySet_near b y m S₁ A_low hS₁_prop
  have hy_greedy_bound : ‖y - b.proj Λ_y y‖ ≤ C * ‖z‖ := by
    rw [← hy_sub_high]
    exact hC y m Λ_y hΛ_y_card hΛ_y_greedy A_high hA_high_card hA_high_mem a
  have h_sdiff_card : (Λ_y \ Λ).card ≤ N ∧ (Λ \ Λ_y).card ≤ N := by
    have heq_card : (Λ \ Λ_y).card = (Λ_y \ Λ).card := by
      have h1 := Finset.card_sdiff_add_card_inter Λ Λ_y
      have h2 := Finset.card_sdiff_add_card_inter Λ_y Λ
      rw [Finset.inter_comm] at h2
      omega
    rcases hΛ_y_near with hout | hin
    · have hsub : Λ_y \ Λ ⊆ A_low := by
        intro j hj
        rw [Finset.mem_sdiff] at hj
        by_contra hjA
        have hj_mem : j ∈ Λ_y \ (S₁ ∪ A_low) := by
          simp [S₁, hj.1, hj.2, hjA]
        rw [hout] at hj_mem
        simp at hj_mem
      have hc1 : (Λ_y \ Λ).card ≤ N := (Finset.card_le_card hsub).trans hA_low_card
      exact ⟨hc1, heq_card ▸ hc1⟩
    · have hsub : Λ \ Λ_y ⊆ A_low := by
        intro j hj
        rw [Finset.mem_sdiff] at hj
        by_contra hjA
        exact hj.2 (hin (Finset.mem_sdiff.mpr ⟨hj.1, hjA⟩))
      have hc2 : (Λ \ Λ_y).card ≤ N := (Finset.card_le_card hsub).trans hA_low_card
      exact ⟨heq_card ▸ hc2, hc2⟩
  have hex_j₀ : (Λ \ A).Nonempty := Finset.card_pos.mp (by
    have h1 := Finset.card_sdiff_add_card_inter Λ A
    have h2 : (Λ ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
    omega)
  obtain ⟨j₀, hj₀⟩ := hex_j₀
  rw [Finset.mem_sdiff] at hj₀
  have hcoord_not_Λ : ∀ n ∉ Λ, ‖b.coord n x‖ ≤ c₂ * ‖z‖ := by
    intro n hn
    have hle := hΛ j₀ hj₀.1 n hn
    have hj₀_z : b.coord j₀ z = b.coord j₀ x := by
      dsimp only [z]
      rw [map_sub, b.coord_sum]
      simp [hj₀.2]
    exact hle.trans (hj₀_z ▸ hcn j₀ z)
  have hcoord_A_low : ∀ n ∈ A_low \ Λ, ‖a n‖ ≤ (2 * c₂) * ‖z‖ := by
    intro n hn
    rw [Finset.mem_sdiff] at hn
    have hnA : n ∈ A := (Finset.mem_filter.mp hn.1).1
    have hnz : b.coord n z = b.coord n x - a n := by
      dsimp only [z]
      rw [map_sub, b.coord_sum]
      simp [hnA]
    have ha_eq : a n = b.coord n x - b.coord n z := by
      rw [hnz]; abel
    rw [ha_eq]
    calc ‖b.coord n x - b.coord n z‖ ≤ ‖b.coord n x‖ + ‖b.coord n z‖ := norm_sub_le _ _
      _ ≤ c₂ * ‖z‖ + c₂ * ‖z‖ := add_le_add (hcoord_not_Λ n hn.2) (hcn n z)
      _ = (2 * c₂) * ‖z‖ := by ring
  have hcoord_Λy_sdiff : ∀ n ∈ Λ_y \ Λ, ‖b.coord n y‖ ≤ c₂ * ‖z‖ := by
    intro n hn
    rw [Finset.mem_sdiff] at hn
    rw [hcoord_y n]
    split_ifs with hnA
    · have hnA' : n ∈ A := (Finset.mem_filter.mp hnA).1
      have hnz : b.coord n z = b.coord n x - a n := by
        dsimp only [z]
        rw [map_sub, b.coord_sum]
        simp [hnA']
      rw [← hnz]
      exact hcn n z
    · rw [sub_zero]
      exact hcoord_not_Λ n hn.2
  have hcoord_Λ_sdiff : ∀ n ∈ Λ \ Λ_y, ‖b.coord n y‖ ≤ (c₂ * C) * ‖z‖ := by
    intro n hn
    rw [Finset.mem_sdiff] at hn
    have hny_eq : b.coord n (y - b.proj Λ_y y) = b.coord n y := by
      rw [b.proj_def, map_sub, b.coord_sum]
      simp [hn.2]
    rw [← hny_eq]
    calc ‖b.coord n (y - b.proj Λ_y y)‖ ≤ c₂ * ‖y - b.proj Λ_y y‖ := hcn n _
      _ ≤ c₂ * (C * ‖z‖) := mul_le_mul_of_nonneg_left hy_greedy_bound hc₂.le
      _ = (c₂ * C) * ‖z‖ := by ring
  have h_decomp : x - b.proj Λ x =
      (y - b.proj Λ_y y) +
      (∑ n ∈ Λ_y \ Λ, b.coord n y • b n - ∑ n ∈ Λ \ Λ_y, b.coord n y • b n) +
      ∑ n ∈ A_low \ Λ, a n • b n := by
    have hproj_y : b.proj Λ y = b.proj Λ x - ∑ n ∈ A_low ∩ Λ, a n • b n := by
      rw [b.proj_def, b.proj_def]
      have hterm : ∀ n ∈ Λ, b.coord n y • b n =
          b.coord n x • b n - (if n ∈ A_low then a n • b n else 0) := by
        intro n _
        rw [hcoord_y n, sub_smul]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_filter]
      have hfilt : Λ.filter (· ∈ A_low) = A_low ∩ Λ := by
        ext j; simp [and_comm]
      rw [hfilt]
    have hproj_x : b.proj Λ x = b.proj Λ y + ∑ n ∈ A_low ∩ Λ, a n • b n := by
      rw [hproj_y]; abel
    have hproj_Λy_split : b.proj Λ_y y =
        ∑ n ∈ Λ_y \ Λ, b.coord n y • b n + ∑ n ∈ Λ_y ∩ Λ, b.coord n y • b n := by
      rw [b.proj_def]
      conv_lhs =>
        rw [← Finset.sdiff_union_inter Λ_y Λ,
          Finset.sum_union (Finset.disjoint_sdiff_inter Λ_y Λ)]
    have hproj_Λ_split : b.proj Λ y =
        ∑ n ∈ Λ \ Λ_y, b.coord n y • b n + ∑ n ∈ Λ_y ∩ Λ, b.coord n y • b n := by
      rw [b.proj_def]
      conv_lhs =>
        rw [← Finset.sdiff_union_inter Λ Λ_y,
          Finset.sum_union (Finset.disjoint_sdiff_inter Λ Λ_y),
          Finset.inter_comm Λ Λ_y]
    have hproj_diff : b.proj Λ_y y - b.proj Λ y =
        ∑ n ∈ Λ_y \ Λ, b.coord n y • b n - ∑ n ∈ Λ \ Λ_y, b.coord n y • b n := by
      rw [hproj_Λy_split, hproj_Λ_split]
      abel
    have hA_low_split : ∑ n ∈ A_low, a n • b n =
        ∑ n ∈ A_low \ Λ, a n • b n + ∑ n ∈ A_low ∩ Λ, a n • b n := by
      conv_lhs =>
        rw [← Finset.sdiff_union_inter A_low Λ,
          Finset.sum_union (Finset.disjoint_sdiff_inter A_low Λ)]
    have hx_eq : x = y + ∑ n ∈ A_low, a n • b n := by dsimp only [y]; abel
    calc x - b.proj Λ x
        = (y + ∑ n ∈ A_low, a n • b n) - b.proj Λ x := by rw [← hx_eq]
      _ = (y - b.proj Λ_y y) +
          (∑ n ∈ Λ_y \ Λ, b.coord n y • b n - ∑ n ∈ Λ \ Λ_y, b.coord n y • b n) +
          ∑ n ∈ A_low \ Λ, a n • b n := by
            rw [hproj_x, hA_low_split, ← hproj_diff]
            abel
  rw [h_decomp]
  have h1 : ‖∑ n ∈ Λ_y \ Λ, b.coord n y • b n‖ ≤ M_b * (c₂ * ‖z‖) :=
    norm_finset_sum_le_of_coord_le b hc₁ hbn h_sdiff_card.1 (fun n ↦ b.coord n y)
      (mul_nonneg hc₂.le (norm_nonneg z)) hcoord_Λy_sdiff
  have h2 : ‖∑ n ∈ Λ \ Λ_y, b.coord n y • b n‖ ≤ M_b * ((c₂ * C) * ‖z‖) :=
    norm_finset_sum_le_of_coord_le b hc₁ hbn h_sdiff_card.2 (fun n ↦ b.coord n y)
      (mul_nonneg (mul_nonneg hc₂.le hC0.le) (norm_nonneg z)) hcoord_Λ_sdiff
  have h3 : ‖∑ n ∈ A_low \ Λ, a n • b n‖ ≤ M_b * ((2 * c₂) * ‖z‖) :=
    norm_finset_sum_le_of_coord_le b hc₁ hbn
      ((Finset.card_le_card Finset.sdiff_subset).trans hA_low_card)
      a (mul_nonneg (by positivity) (norm_nonneg z)) hcoord_A_low
  calc ‖(y - b.proj Λ_y y) +
          (∑ n ∈ Λ_y \ Λ, b.coord n y • b n - ∑ n ∈ Λ \ Λ_y, b.coord n y • b n) +
          ∑ n ∈ A_low \ Λ, a n • b n‖
      ≤ ‖(y - b.proj Λ_y y) +
          (∑ n ∈ Λ_y \ Λ, b.coord n y • b n - ∑ n ∈ Λ \ Λ_y, b.coord n y • b n)‖ +
        ‖∑ n ∈ A_low \ Λ, a n • b n‖ := norm_add_le _ _
    _ ≤ ‖y - b.proj Λ_y y‖ +
        ‖∑ n ∈ Λ_y \ Λ, b.coord n y • b n - ∑ n ∈ Λ \ Λ_y, b.coord n y • b n‖ +
        ‖∑ n ∈ A_low \ Λ, a n • b n‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖y - b.proj Λ_y y‖ +
        (‖∑ n ∈ Λ_y \ Λ, b.coord n y • b n‖ + ‖∑ n ∈ Λ \ Λ_y, b.coord n y • b n‖) +
        ‖∑ n ∈ A_low \ Λ, a n • b n‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ C * ‖z‖ + (M_b * (c₂ * ‖z‖) + M_b * ((c₂ * C) * ‖z‖)) + M_b * ((2 * c₂) * ‖z‖) := by
          gcongr
    _ = C_tot * ‖z‖ := by dsimp only [C_tot]; ring

/-- Lemma 5.1 (`\label{premain}`, `main.tex:409-411`), part 1: if a basis is
`𝒫_{<∞}(ℕ_{≥ n})`-unconditional, then it is unconditional. -/
theorem isUnconditional_of_isFamilyUnconditional_tail (b : GreedyBasis.MarkushevichBasis 𝕜 X)
    (n : ℕ) (hu : IsFamilyUnconditional b {E : Finset ℕ | ∀ x ∈ E, n ≤ x}) :
    b.IsUnconditional := by
  rw [← isFamilyUnconditional_univ_iff]
  refine isFamilyUnconditional_of_isAlmostSubset
    ((isHereditaryFamily_iff).mpr fun _ _ _ _ ↦ Set.mem_univ _) ?_ hu
  rw [isAlmostSubset_iff]
  exact ⟨n, fun E _ hmin ↦ hmin⟩

/-- Lemma 5.1 (`\label{premain}`, `main.tex:409-411`), part 2: if a basis is
`𝒫_{<∞}(ℕ_{≥ n})`-greedy, then it is greedy. -/
theorem isGreedy_of_isFamilyGreedy_tail (b : GreedyBasis.MarkushevichBasis 𝕜 X)
    (n : ℕ) (hg : IsFamilyGreedy b {E : Finset ℕ | ∀ x ∈ E, n ≤ x}) :
    b.IsGreedy := by
  refine isGreedy_of_isFamilyGreedy_univ b ?_
  refine isFamilyGreedy_of_isAlmostSubset
    ((isHereditaryFamily_iff).mpr fun _ _ _ _ ↦ Set.mem_univ _) ?_ hg
  rw [isAlmostSubset_iff]
  exact ⟨n, fun E _ hmin ↦ hmin⟩

end NormedTransfer

end Papers.arxiv_2510_02783
