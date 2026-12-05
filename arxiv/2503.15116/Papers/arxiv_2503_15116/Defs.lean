module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Wang, Tuvi Etzion, Denis S. Krotov,
   Minjia Shi, "Maximum Size $t$-Intersecting Families and Anticodes", arXiv:2503.15116,
   https://arxiv.org/abs/2503.15116, DOI: https://doi.org/10.37236/14074. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ConstantWeightAnticode
public import PaperLib.InformationTheory.Coding.WordIntersection

/-!
# Core Predicates and Monomial Equivalence for Constant-Weight Codes and Anticodes

This module introduces the core constant-weight code, anticode, diameter-perfection, word
$t$-intersection, exact Hamming diameter, and monomial equivalence predicates for Xuan Wang, Tuvi
Etzion, Denis S. Krotov, and Minjia Shi, *Maximum Size $t$-Intersecting Families and Anticodes*
(`arXiv:2503.15116`, `main.tex`), formalized under standard Lean
axioms on `TauCeti.weightShell`, `TauCeti.IsAnticode`, `InformationTheory.IsWordTIntersecting`, and
`TauCeti.hammingIsometry`:

1. **Constant-weight codes, anticodes, diameter perfection, and $(t, k)_q$-intersection**:
   `IsCWCode`, `IsCWAnticode`, `IsMaxSizeCWAnticode`, `IsDiameterPerfectCWCode`,
   `IsKTQIntersecting`, and `HasHammingDiameter`, together with the Delsarte–Etzion equality
   implication (`IsCWCode.isMaxSizeCWAnticode_of_eq`).
2. **Zero-preserving monomial code equivalence**:
   `AreCodesEquiv`, reflexivity, symmetry, transitivity, and invariance of cardinality,
   `weightShell`, `IsAnticode`, `HasHammingDiameter`, `IsWordTIntersecting`, `IsCWAnticode`,
   `IsKTQIntersecting`, and `IsMaxSizeCWAnticode`.
3. **Concrete `[Nontrivial]` witness**: certifies `IsCWCode`, `IsDiameterPerfectCWCode`,
   `IsMaxSizeCWAnticode`, `HasHammingDiameter`, and `AreCodesEquiv` on `Fin 3 → ZMod 3`.

## Main declarations

- `Papers.arxiv_2503_15116.IsCWCode`, `Papers.arxiv_2503_15116.IsCWAnticode`,
  `Papers.arxiv_2503_15116.IsMaxSizeCWAnticode`,
  `Papers.arxiv_2503_15116.IsDiameterPerfectCWCode`,
  `Papers.arxiv_2503_15116.IsKTQIntersecting`,
  `Papers.arxiv_2503_15116.HasHammingDiameter`: constant-weight code, anticode,
  diameter-perfection, $(t, k)_q$-intersection, and exact Hamming diameter predicates.
- `Papers.arxiv_2503_15116.AreCodesEquiv`: zero-preserving monomial equivalence of codes and
  invariant preservation.
- `Papers.arxiv_2503_15116.cwCode_defs_witness_fin_three_zmod_three`: nontrivial concrete witness.

## Source correspondence

- `main.tex`:
  - Section `\label{sec:introduction}`:
    `IsCWCode`, `IsCWAnticode`, `IsMaxSizeCWAnticode`, `IsDiameterPerfectCWCode`,
    `IsKTQIntersecting`, `HasHammingDiameter`.
  - Section `\label{sec:intersect}` (code equivalence before `\label{thm:uniqueInter}`):
    `AreCodesEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_15116

open Finset Function TauCeti InformationTheory

/-! ### 1. Constant-weight codes, anticodes, and diameter perfection -/

section CorePredicates

/-- A finite code `C : Finset (Fin n → ZMod q)` is a constant-weight `(n, d, k)_q` code if every
codeword has Hamming weight `k` and distinct codewords have Hamming distance at least `d`. -/
def IsCWCode {q n : ℕ} [NeZero q] (C : Finset (Fin n → ZMod q)) (d k : ℕ) : Prop :=
  C ⊆ weightShell (Fin n) (ZMod q) k ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y

/-- Definitional expansion of `IsCWCode`. -/
theorem isCWCode_def {q n : ℕ} [NeZero q] (C : Finset (Fin n → ZMod q)) (d k : ℕ) :
    IsCWCode C d k =
      (C ⊆ weightShell (Fin n) (ZMod q) k ∧
        ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) := by rfl

/-- Membership characterization of `IsCWCode`. -/
@[simp, grind =] theorem isCWCode_iff {q n : ℕ} [NeZero q]
    {C : Finset (Fin n → ZMod q)} {d k : ℕ} :
    IsCWCode C d k ↔
      C ⊆ weightShell (Fin n) (ZMod q) k ∧
        ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y := by rfl

/-- Weight-shell inclusion extracted from `IsCWCode`. -/
theorem IsCWCode.subset_weightShell {q n : ℕ} [NeZero q]
    {C : Finset (Fin n → ZMod q)} {d k : ℕ} (h : IsCWCode C d k) :
    C ⊆ weightShell (Fin n) (ZMod q) k := by exact h.1

/-- Minimum pairwise distance extracted from `IsCWCode`. -/
theorem IsCWCode.dist_ge {q n : ℕ} [NeZero q]
    {C : Finset (Fin n → ZMod q)} {d k : ℕ} (h : IsCWCode C d k) :
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y := by exact h.2

/-- A finite code `A : Finset (Fin n → ZMod q)` is a constant-weight `(n, D, k)_q` anticode if
every word in `A` belongs to `weightShell (Fin n) (ZMod q) k` and `A` is a `D`-anticode. -/
def IsCWAnticode {q n : ℕ} [NeZero q] (A : Finset (Fin n → ZMod q)) (D k : ℕ) : Prop :=
  A ⊆ weightShell (Fin n) (ZMod q) k ∧ IsAnticode A D

/-- Definitional expansion of `IsCWAnticode`. -/
theorem isCWAnticode_def {q n : ℕ} [NeZero q] (A : Finset (Fin n → ZMod q)) (D k : ℕ) :
    IsCWAnticode A D k = (A ⊆ weightShell (Fin n) (ZMod q) k ∧ IsAnticode A D) := by rfl

/-- Membership characterization of `IsCWAnticode`. -/
@[simp, grind =] theorem isCWAnticode_iff {q n : ℕ} [NeZero q]
    {A : Finset (Fin n → ZMod q)} {D k : ℕ} :
    IsCWAnticode A D k ↔ A ⊆ weightShell (Fin n) (ZMod q) k ∧ IsAnticode A D := by rfl

/-- The empty code is vacuously a constant-weight `(n, D, k)_q` anticode. -/
theorem isCWAnticode_empty (q n D k : ℕ) [NeZero q] :
    IsCWAnticode (∅ : Finset (Fin n → ZMod q)) D k := by
  exact ⟨empty_subset _, isAnticode_empty D⟩

/-- Extraction of constant-weight membership from `IsCWAnticode`. -/
theorem IsCWAnticode.subset_weightShell {q n : ℕ} [NeZero q]
    {A : Finset (Fin n → ZMod q)} {D k : ℕ} (h : IsCWAnticode A D k) :
    A ⊆ weightShell (Fin n) (ZMod q) k := by exact h.1

/-- Extraction of the anticode property from `IsCWAnticode`. -/
theorem IsCWAnticode.isAnticode {q n : ℕ} [NeZero q]
    {A : Finset (Fin n → ZMod q)} {D k : ℕ} (h : IsCWAnticode A D k) :
    IsAnticode A D := by exact h.2

/-- Hereditary property of `IsCWAnticode` under subsets. -/
theorem IsCWAnticode.subset {q n : ℕ} [NeZero q]
    {A B : Finset (Fin n → ZMod q)} {D k : ℕ} (hB : IsCWAnticode B D k) (hAB : A ⊆ B) :
    IsCWAnticode A D k := by
  exact ⟨hAB.trans hB.1, hB.2.subset hAB⟩

/-- Monotonicity of `IsCWAnticode` upward in the diameter bound `D`. -/
theorem IsCWAnticode.mono {q n : ℕ} [NeZero q]
    {A : Finset (Fin n → ZMod q)} {D₁ D₂ k : ℕ} (hA : IsCWAnticode A D₁ k) (hD : D₁ ≤ D₂) :
    IsCWAnticode A D₂ k := by
  exact ⟨hA.1, hA.2.mono hD⟩

/-- Every word `t`-intersecting code in `weightShell (Fin n) (ZMod q) k` is a constant-weight
`(n, 2 * (k - t), k)_q` anticode. -/
theorem IsCWAnticode.of_isWordTIntersecting {q n : ℕ} [NeZero q]
    {F : Finset (Fin n → ZMod q)} {k t : ℕ}
    (hFk : F ⊆ weightShell (Fin n) (ZMod q) k) (hFt : IsWordTIntersecting F t) :
    IsCWAnticode F (2 * (k - t)) k := by
  exact ⟨hFk, hFt.isAnticode hFk⟩

/-- An `(n, D, k)_q` anticode `A` has maximum size if `#B ≤ #A` for every `(n, D, k)_q` anticode
`B`. -/
def IsMaxSizeCWAnticode {q n : ℕ} [NeZero q] (A : Finset (Fin n → ZMod q)) (D k : ℕ) : Prop :=
  IsCWAnticode A D k ∧ ∀ B : Finset (Fin n → ZMod q), IsCWAnticode B D k → #B ≤ #A

/-- Definitional expansion of `IsMaxSizeCWAnticode`. -/
theorem isMaxSizeCWAnticode_def {q n : ℕ} [NeZero q]
    (A : Finset (Fin n → ZMod q)) (D k : ℕ) :
    IsMaxSizeCWAnticode A D k =
      (IsCWAnticode A D k ∧ ∀ B : Finset (Fin n → ZMod q), IsCWAnticode B D k → #B ≤ #A) := by rfl

/-- Membership characterization of `IsMaxSizeCWAnticode`. -/
@[simp, grind =] theorem isMaxSizeCWAnticode_iff {q n : ℕ} [NeZero q]
    {A : Finset (Fin n → ZMod q)} {D k : ℕ} :
    IsMaxSizeCWAnticode A D k ↔
      IsCWAnticode A D k ∧ ∀ B : Finset (Fin n → ZMod q), IsCWAnticode B D k → #B ≤ #A := by rfl

/-- Extraction of `IsCWAnticode` from `IsMaxSizeCWAnticode`. -/
theorem IsMaxSizeCWAnticode.isCWAnticode {q n : ℕ} [NeZero q]
    {A : Finset (Fin n → ZMod q)} {D k : ℕ} (h : IsMaxSizeCWAnticode A D k) :
    IsCWAnticode A D k := by exact h.1

/-- Cardinality maximality extracted from `IsMaxSizeCWAnticode`. -/
theorem IsMaxSizeCWAnticode.card_le {q n : ℕ} [NeZero q]
    {A B : Finset (Fin n → ZMod q)} {D k : ℕ}
    (h : IsMaxSizeCWAnticode A D k) (hB : IsCWAnticode B D k) : #B ≤ #A := by
  exact h.2 B hB

/-- An `(n, d, k)_q` constant-weight code `C` is *diameter perfect* if there exists an
`(n, d - 1, k)_q` anticode `A` attaining `#C * #A = n.choose k * (q - 1) ^ k` in the code–anticode
bound. -/
def IsDiameterPerfectCWCode {q n : ℕ} [NeZero q] (C : Finset (Fin n → ZMod q)) (d k : ℕ) : Prop :=
  IsCWCode C d k ∧
    ∃ A : Finset (Fin n → ZMod q), IsCWAnticode A (d - 1) k ∧ #C * #A = n.choose k * (q - 1) ^ k

/-- Definitional expansion of `IsDiameterPerfectCWCode`. -/
theorem isDiameterPerfectCWCode_def {q n : ℕ} [NeZero q]
    (C : Finset (Fin n → ZMod q)) (d k : ℕ) :
    IsDiameterPerfectCWCode C d k =
      (IsCWCode C d k ∧ ∃ A : Finset (Fin n → ZMod q),
        IsCWAnticode A (d - 1) k ∧ #C * #A = n.choose k * (q - 1) ^ k) := by rfl

/-- Membership characterization of `IsDiameterPerfectCWCode`. -/
@[simp, grind =] theorem isDiameterPerfectCWCode_iff {q n : ℕ} [NeZero q]
    {C : Finset (Fin n → ZMod q)} {d k : ℕ} :
    IsDiameterPerfectCWCode C d k ↔
      IsCWCode C d k ∧ ∃ A : Finset (Fin n → ZMod q),
        IsCWAnticode A (d - 1) k ∧ #C * #A = n.choose k * (q - 1) ^ k := by rfl

/-- Any `(n, d - 1, k)_q` anticode `A` attaining `#C * #A = n.choose k * (q - 1) ^ k` against a
nonempty `(n, d, k)_q` code `C` has maximum size among all `(n, d - 1, k)_q` anticodes, and `C` is
a diameter-perfect constant-weight code. -/
theorem IsCWCode.isMaxSizeCWAnticode_of_eq {q n d k : ℕ} [NeZero q]
    {C A : Finset (Fin n → ZMod q)} (hC : IsCWCode C d k) (hCne : C.Nonempty)
    (hA : IsCWAnticode A (d - 1) k) (heq : #C * #A = n.choose k * (q - 1) ^ k) :
    IsDiameterPerfectCWCode C d k ∧ IsMaxSizeCWAnticode A (d - 1) k := by
  refine ⟨⟨hC, A, hA, heq⟩, hA, fun B hB ↦ ?_⟩
  have hle : #C * #B ≤ n.choose k * (q - 1) ^ k := by
    simpa [Fintype.card_fin, ZMod.card] using
      PaperLib.InformationTheory.card_mul_card_le_choose_mul_pow hC.1 hB.1 hC.2 hB.2
  rw [← heq] at hle
  exact Nat.le_of_mul_le_mul_left hle hCne.card_pos

/-- A finite code `F : Finset (Fin n → ZMod q)` is a `(t, k)_q`-intersecting family of length `n`
if every word in `F` has weight `k` and every pair of words in `F` agrees on at least `t` nonzero
entries. -/
def IsKTQIntersecting {q n : ℕ} [NeZero q] (F : Finset (Fin n → ZMod q)) (t k : ℕ) : Prop :=
  F ⊆ weightShell (Fin n) (ZMod q) k ∧ IsWordTIntersecting F t

/-- Definitional expansion of `IsKTQIntersecting`. -/
theorem isKTQIntersecting_def {q n : ℕ} [NeZero q] (F : Finset (Fin n → ZMod q)) (t k : ℕ) :
    IsKTQIntersecting F t k = (F ⊆ weightShell (Fin n) (ZMod q) k ∧ IsWordTIntersecting F t) := by
  rfl

/-- Membership characterization of `IsKTQIntersecting`. -/
@[simp, grind =] theorem isKTQIntersecting_iff {q n : ℕ} [NeZero q]
    {F : Finset (Fin n → ZMod q)} {t k : ℕ} :
    IsKTQIntersecting F t k ↔ F ⊆ weightShell (Fin n) (ZMod q) k ∧ IsWordTIntersecting F t := by
  rfl

/-- Extraction of weight-shell membership from `IsKTQIntersecting`. -/
theorem IsKTQIntersecting.subset_weightShell {q n : ℕ} [NeZero q]
    {F : Finset (Fin n → ZMod q)} {t k : ℕ} (h : IsKTQIntersecting F t k) :
    F ⊆ weightShell (Fin n) (ZMod q) k := by exact h.1

/-- Extraction of `IsWordTIntersecting` from `IsKTQIntersecting`. -/
theorem IsKTQIntersecting.isWordTIntersecting {q n : ℕ} [NeZero q]
    {F : Finset (Fin n → ZMod q)} {t k : ℕ} (h : IsKTQIntersecting F t k) :
    IsWordTIntersecting F t := by exact h.2

/-- Every `(t, k)_q`-intersecting family is a constant-weight `(n, 2 * (k - t), k)_q` anticode. -/
theorem IsKTQIntersecting.isCWAnticode {q n : ℕ} [NeZero q]
    {F : Finset (Fin n → ZMod q)} {t k : ℕ} (h : IsKTQIntersecting F t k) :
    IsCWAnticode F (2 * (k - t)) k :=
  IsCWAnticode.of_isWordTIntersecting h.subset_weightShell h.isWordTIntersecting

/-- A finite code `A : Finset (ι → α)` has exact Hamming diameter `D` if `A` is a `D`-anticode
and some pair of codewords in `A` attains Hamming distance `D`. -/
def HasHammingDiameter {ι α : Type*} [Fintype ι] [DecidableEq α]
    (A : Finset (ι → α)) (D : ℕ) : Prop :=
  IsAnticode A D ∧ ∃ x ∈ A, ∃ y ∈ A, hammingDist x y = D

/-- Definitional expansion of `HasHammingDiameter`. -/
theorem hasHammingDiameter_def {ι α : Type*} [Fintype ι] [DecidableEq α]
    (A : Finset (ι → α)) (D : ℕ) :
    HasHammingDiameter A D = (IsAnticode A D ∧ ∃ x ∈ A, ∃ y ∈ A, hammingDist x y = D) := by rfl

/-- Membership characterization of `HasHammingDiameter`. -/
@[simp, grind =] theorem hasHammingDiameter_iff {ι α : Type*} [Fintype ι] [DecidableEq α]
    {A : Finset (ι → α)} {D : ℕ} :
    HasHammingDiameter A D ↔ IsAnticode A D ∧ ∃ x ∈ A, ∃ y ∈ A, hammingDist x y = D := by rfl

/-- Every code with exact Hamming diameter `D` is a `D`-anticode. -/
theorem HasHammingDiameter.isAnticode {ι α : Type*} [Fintype ι] [DecidableEq α]
    {A : Finset (ι → α)} {D : ℕ} (h : HasHammingDiameter A D) :
    IsAnticode A D := by exact h.1

/-- Every code with a Hamming diameter is nonempty. -/
theorem HasHammingDiameter.nonempty {ι α : Type*} [Fintype ι] [DecidableEq α]
    {A : Finset (ι → α)} {D : ℕ} (h : HasHammingDiameter A D) :
    A.Nonempty := by
  obtain ⟨_, x, hx, _⟩ := h; exact ⟨x, hx⟩

/-- Uniqueness of the Hamming diameter of a code. -/
theorem HasHammingDiameter.eq {ι α : Type*} [Fintype ι] [DecidableEq α]
    {A : Finset (ι → α)} {D₁ D₂ : ℕ} (h₁ : HasHammingDiameter A D₁)
    (h₂ : HasHammingDiameter A D₂) : D₁ = D₂ := by
  obtain ⟨hanti₁, x₁, hx₁, y₁, hy₁, hd₁⟩ := h₁
  obtain ⟨hanti₂, x₂, hx₂, y₂, hy₂, hd₂⟩ := h₂
  exact le_antisymm
    (hd₁ ▸ isAnticode_iff.mp hanti₂ x₁ hx₁ y₁ hy₁)
    (hd₂ ▸ isAnticode_iff.mp hanti₁ x₂ hx₂ y₂ hy₂)

/-- The Hamming diameter never exceeds the coordinate length `Fintype.card ι`. -/
theorem HasHammingDiameter.le_card {ι α : Type*} [Fintype ι] [DecidableEq α]
    {A : Finset (ι → α)} {D : ℕ} (h : HasHammingDiameter A D) :
    D ≤ Fintype.card ι := by
  obtain ⟨_, _, _, _, _, rfl⟩ := h
  exact hammingDist_le_card_fintype

/-- The empty code has no Hamming diameter. -/
theorem not_hasHammingDiameter_empty {ι α : Type*} [Fintype ι] [DecidableEq α] (D : ℕ) :
    ¬ HasHammingDiameter (∅ : Finset (ι → α)) D := by
  rintro ⟨_, x, hx, _⟩
  exact notMem_empty x hx

/-- Every singleton code `{x}` has exact Hamming diameter `0`. -/
theorem hasHammingDiameter_singleton {ι α : Type*} [Fintype ι] [DecidableEq α] (x : ι → α) :
    HasHammingDiameter ({x} : Finset (ι → α)) 0 := by
  exact ⟨isAnticode_singleton x 0, x, mem_singleton_self x, x, mem_singleton_self x,
    hammingDist_self x⟩

/-- Hamming diameter is preserved under arbitrary Hamming isometries. -/
theorem HasHammingDiameter.image_hammingIsometry {ι κ α β : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq β]
    {A : Finset (ι → α)} {D : ℕ} (h : HasHammingDiameter A D)
    (e : κ ≃ ι) (σ : κ → α ≃ β) :
    HasHammingDiameter (A.image (hammingIsometry e σ)) D := by
  obtain ⟨hanti, x, hx, y, hy, hdist⟩ := h
  refine ⟨?_, hammingIsometry e σ x, mem_image_of_mem _ hx,
    hammingIsometry e σ y, mem_image_of_mem _ hy, by simp [hdist]⟩
  rw [isAnticode_iff] at hanti ⊢
  intro u hu v hv
  obtain ⟨x', hx', rfl⟩ := mem_image.mp hu
  obtain ⟨y', hy', rfl⟩ := mem_image.mp hv
  simpa using hanti x' hx' y' hy'

end CorePredicates

/-! ### 2. Zero-preserving monomial code equivalence -/

section CodeEquivalence

variable {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq α]

/-- Two finite codes `C₁, C₂ : Finset (ι → α)` are equivalent (`AreCodesEquiv C₁ C₂`) if `C₂`
is the image of `C₁` under a zero-preserving monomial Hamming isometry `(e, σ)` with
`∀ i, σ i 0 = 0`. -/
def AreCodesEquiv (C₁ C₂ : Finset (ι → α)) : Prop :=
  ∃ (e : Equiv.Perm ι) (σ : ι → Equiv.Perm α),
    (∀ i, σ i 0 = 0) ∧ C₂ = C₁.image (hammingIsometry e σ)

/-- Definitional expansion of `AreCodesEquiv`. -/
theorem areCodesEquiv_def (C₁ C₂ : Finset (ι → α)) :
    AreCodesEquiv C₁ C₂ =
      (∃ (e : Equiv.Perm ι) (σ : ι → Equiv.Perm α),
        (∀ i, σ i 0 = 0) ∧ C₂ = C₁.image (hammingIsometry e σ)) := by rfl

/-- Membership characterization of `AreCodesEquiv`. -/
@[simp, grind =] theorem areCodesEquiv_iff {C₁ C₂ : Finset (ι → α)} :
    AreCodesEquiv C₁ C₂ ↔
      ∃ (e : Equiv.Perm ι) (σ : ι → Equiv.Perm α),
        (∀ i, σ i 0 = 0) ∧ C₂ = C₁.image (hammingIsometry e σ) := by rfl

/-- Reflexivity of `AreCodesEquiv`. -/
@[refl] theorem areCodesEquiv_refl (C : Finset (ι → α)) : AreCodesEquiv C C := by
  exact ⟨Equiv.refl ι, fun _ ↦ Equiv.refl α, fun _ ↦ rfl, by simp⟩

/-- Symmetry of `AreCodesEquiv`. -/
@[symm] theorem areCodesEquiv_symm {C₁ C₂ : Finset (ι → α)} (h : AreCodesEquiv C₁ C₂) :
    AreCodesEquiv C₂ C₁ := by
  obtain ⟨e, σ, hσ0, rfl⟩ := h
  refine ⟨e.symm, fun i ↦ (σ (e.symm i)).symm, ?_, ?_⟩
  · intro i
    exact (σ (e.symm i)).symm_apply_eq.mpr (hσ0 (e.symm i)).symm
  · rw [Finset.image_image]
    have hcomp :
        ((hammingIsometry e.symm fun i ↦ (σ (e.symm i)).symm) ∘
          hammingIsometry e σ) = id := by
      ext x i; simp
    rw [hcomp, Finset.image_id]

/-- Transitivity of `AreCodesEquiv`. -/
@[trans] theorem areCodesEquiv_trans {C₁ C₂ C₃ : Finset (ι → α)}
    (h₁₂ : AreCodesEquiv C₁ C₂) (h₂₃ : AreCodesEquiv C₂ C₃) :
    AreCodesEquiv C₁ C₃ := by
  obtain ⟨e₁, σ₁, hσ₁, rfl⟩ := h₁₂
  obtain ⟨e₂, σ₂, hσ₂, rfl⟩ := h₂₃
  refine ⟨e₂.trans e₁, fun i ↦ (σ₁ (e₂ i)).trans (σ₂ i), fun i ↦ ?_, ?_⟩
  · simp [hσ₁ (e₂ i), hσ₂ i]
  · rw [Finset.image_image]; rfl

/-- `AreCodesEquiv` is an equivalence relation on `Finset (ι → α)`. -/
theorem equivalence_areCodesEquiv : Equivalence (AreCodesEquiv (ι := ι) (α := α)) where
  refl := areCodesEquiv_refl
  symm h := areCodesEquiv_symm h
  trans h₁ h₂ := areCodesEquiv_trans h₁ h₂

/-- Equivalent codes have the same cardinality. -/
theorem AreCodesEquiv.card_eq {C₁ C₂ : Finset (ι → α)} (h : AreCodesEquiv C₁ C₂) :
    #C₁ = #C₂ := by
  obtain ⟨e, σ, _, rfl⟩ := h
  exact (card_image_hammingIsometry C₁ e σ).symm

/-- Equivalent codes preserve containment in `weightShell ι α k`. -/
theorem AreCodesEquiv.subset_weightShell [Fintype α] {C₁ C₂ : Finset (ι → α)}
    (h : AreCodesEquiv C₁ C₂) {k : ℕ} (hC : C₁ ⊆ weightShell ι α k) :
    C₂ ⊆ weightShell ι α k := by
  obtain ⟨e, σ, hσ0, rfl⟩ := h
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  rw [mem_weightShell, hammingNorm_hammingIsometry e σ hσ0]
  exact (mem_weightShell _ _).mp (hC hx)

/-- Bidirectional weight-shell preservation for equivalent codes. -/
theorem AreCodesEquiv.subset_weightShell_iff [Fintype α] {C₁ C₂ : Finset (ι → α)}
    (h : AreCodesEquiv C₁ C₂) (k : ℕ) :
    C₁ ⊆ weightShell ι α k ↔ C₂ ⊆ weightShell ι α k :=
  ⟨h.subset_weightShell, (areCodesEquiv_symm h).subset_weightShell⟩

/-- Equivalent codes preserve `IsAnticode`. -/
theorem AreCodesEquiv.isAnticode {C₁ C₂ : Finset (ι → α)} (h : AreCodesEquiv C₁ C₂)
    {D : ℕ} (hC : IsAnticode C₁ D) : IsAnticode C₂ D := by
  obtain ⟨e, σ, _, rfl⟩ := h
  rw [isAnticode_iff] at hC ⊢
  intro u hu v hv
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
  simpa using hC x hx y hy

/-- Bidirectional anticode preservation for equivalent codes. -/
theorem AreCodesEquiv.isAnticode_iff {C₁ C₂ : Finset (ι → α)} (h : AreCodesEquiv C₁ C₂)
    (D : ℕ) : IsAnticode C₁ D ↔ IsAnticode C₂ D :=
  ⟨h.isAnticode, (areCodesEquiv_symm h).isAnticode⟩

/-- Equivalent codes preserve `HasHammingDiameter`. -/
theorem AreCodesEquiv.hasHammingDiameter {C₁ C₂ : Finset (ι → α)} (h : AreCodesEquiv C₁ C₂)
    {D : ℕ} (hC : HasHammingDiameter C₁ D) : HasHammingDiameter C₂ D := by
  obtain ⟨e, σ, _, rfl⟩ := h
  exact hC.image_hammingIsometry e σ

/-- Bidirectional Hamming-diameter preservation for equivalent codes. -/
theorem AreCodesEquiv.hasHammingDiameter_iff {C₁ C₂ : Finset (ι → α)} (h : AreCodesEquiv C₁ C₂)
    (D : ℕ) : HasHammingDiameter C₁ D ↔ HasHammingDiameter C₂ D :=
  ⟨h.hasHammingDiameter, (areCodesEquiv_symm h).hasHammingDiameter⟩

/-- Equivalent codes preserve `IsWordTIntersecting`. -/
theorem AreCodesEquiv.isWordTIntersecting {C₁ C₂ : Finset (ι → α)} (h : AreCodesEquiv C₁ C₂)
    {t : ℕ} (hC : IsWordTIntersecting C₁ t) : IsWordTIntersecting C₂ t := by
  obtain ⟨e, σ, hσ0, rfl⟩ := h
  exact hC.image_hammingIsometry e σ hσ0

/-- Bidirectional word $t$-intersection preservation for equivalent codes. -/
theorem AreCodesEquiv.isWordTIntersecting_iff {C₁ C₂ : Finset (ι → α)} (h : AreCodesEquiv C₁ C₂)
    (t : ℕ) : IsWordTIntersecting C₁ t ↔ IsWordTIntersecting C₂ t :=
  ⟨h.isWordTIntersecting, (areCodesEquiv_symm h).isWordTIntersecting⟩

/-- Equivalent codes over `Fin n → ZMod q` preserve `IsCWAnticode`. -/
theorem AreCodesEquiv.isCWAnticode {q n : ℕ} [NeZero q] {C₁ C₂ : Finset (Fin n → ZMod q)}
    (h : AreCodesEquiv C₁ C₂) {D k : ℕ} (hC : IsCWAnticode C₁ D k) : IsCWAnticode C₂ D k := by
  exact ⟨h.subset_weightShell hC.subset_weightShell, h.isAnticode hC.isAnticode⟩

/-- Bidirectional `IsCWAnticode` preservation for equivalent codes. -/
theorem AreCodesEquiv.isCWAnticode_iff {q n : ℕ} [NeZero q] {C₁ C₂ : Finset (Fin n → ZMod q)}
    (h : AreCodesEquiv C₁ C₂) (D k : ℕ) : IsCWAnticode C₁ D k ↔ IsCWAnticode C₂ D k :=
  ⟨h.isCWAnticode, (areCodesEquiv_symm h).isCWAnticode⟩

/-- Equivalent codes over `Fin n → ZMod q` preserve `IsKTQIntersecting`. -/
theorem AreCodesEquiv.isKTQIntersecting {q n : ℕ} [NeZero q] {C₁ C₂ : Finset (Fin n → ZMod q)}
    (h : AreCodesEquiv C₁ C₂) {t k : ℕ} (hC : IsKTQIntersecting C₁ t k) :
    IsKTQIntersecting C₂ t k := by
  exact ⟨h.subset_weightShell hC.subset_weightShell, h.isWordTIntersecting hC.isWordTIntersecting⟩

/-- Equivalent codes over `Fin n → ZMod q` preserve `IsMaxSizeCWAnticode`. -/
theorem AreCodesEquiv.isMaxSizeCWAnticode {q n : ℕ} [NeZero q] {C₁ C₂ : Finset (Fin n → ZMod q)}
    (h : AreCodesEquiv C₁ C₂) {D k : ℕ} (hC : IsMaxSizeCWAnticode C₁ D k) :
    IsMaxSizeCWAnticode C₂ D k := by
  exact ⟨h.isCWAnticode hC.isCWAnticode, fun B hB ↦ h.card_eq ▸ hC.card_le hB⟩

end CodeEquivalence

/-! ### 3. Concrete `[Nontrivial]` witness on `Fin 3 → ZMod 3` -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `Fin 3 → ZMod 3` certifying `IsDiameterPerfectCWCode`,
`IsMaxSizeCWAnticode`, `HasHammingDiameter`, and non-equivalence against a smaller code. -/
theorem cwCode_defs_witness_fin_three_zmod_three :
    let C₃ : Finset (Fin 3 → ZMod 3) := {![1, 1, 0], ![0, 2, 1], ![2, 0, 2]}
    let A₃ : Finset (Fin 3 → ZMod 3) := {![1, 1, 0], ![1, 2, 0], ![2, 1, 0], ![2, 2, 0]}
    Nontrivial (Fin 3 → ZMod 3) ∧
      IsDiameterPerfectCWCode C₃ 3 2 ∧ IsMaxSizeCWAnticode A₃ 2 2 ∧
      HasHammingDiameter A₃ 2 ∧ ¬ AreCodesEquiv C₃ A₃ := by
  dsimp only
  let C₃ : Finset (Fin 3 → ZMod 3) := {![1, 1, 0], ![0, 2, 1], ![2, 0, 2]}
  let A₃ : Finset (Fin 3 → ZMod 3) := {![1, 1, 0], ![1, 2, 0], ![2, 1, 0], ![2, 2, 0]}
  have hC3 : IsCWCode C₃ 3 2 := isCWCode_iff.mpr
    ⟨fun x hx ↦ by simp only [mem_weightShell, hammingNorm]; revert x hx; decide, by decide⟩
  have hA3 : IsCWAnticode A₃ (3 - 1) 2 := isCWAnticode_iff.mpr
    ⟨fun x hx ↦ by simp only [mem_weightShell, hammingNorm]; revert x hx; decide,
      isAnticode_iff.mpr (by decide)⟩
  have hC3_ne : C₃.Nonempty := ⟨![1, 1, 0], by simp [C₃]⟩
  have hperf := hC3.isMaxSizeCWAnticode_of_eq hC3_ne hA3 (by decide)
  have hdiam : HasHammingDiameter A₃ 2 := hasHammingDiameter_iff.mpr
    ⟨hA3.isAnticode, ![1, 1, 0], by simp [A₃], ![2, 2, 0], by simp [A₃], by decide⟩
  refine ⟨inferInstance, hperf.1, hperf.2, hdiam, fun heq ↦ ?_⟩
  have hcards := heq.card_eq
  revert hcards; decide

end Witnesses

end Papers.arxiv_2503_15116
