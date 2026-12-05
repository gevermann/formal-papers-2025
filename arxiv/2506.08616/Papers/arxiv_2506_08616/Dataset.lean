module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Fageot, Peva Blanchard, Gilles
   Bareilles, Lê-Nguyên Hoang, "Generalizing while preserving monotonicity in comparison-based
   preference learning models", arXiv:2506.08616, https://arxiv.org/abs/2506.08616. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Datasets, Favoring Preorders, Monotonicity, and Neutrality for Comparison Models

This module formalizes comparison datasets, dataset operations, the alternative-favoring dataset
preorder, scoring-algorithm monotonicity, and alternative-relabeling neutrality in Lean with
standard axioms, parameterized over an arbitrary alternative type `Alt : Type*` and an admissible
comparison set `R : Set ℝ`.

## Main declarations

* `Papers.arxiv_2506_08616.IsSymmetricAroundZero`: symmetry `r ∈ R ↔ -r ∈ R` of `R : Set ℝ`.
* `Papers.arxiv_2506_08616.CompSample`, `Papers.arxiv_2506_08616.CompSample.flip`,
  `Papers.arxiv_2506_08616.CompSampleEquiv`, `Papers.arxiv_2506_08616.compSampleSetoid`:
  comparison triples `(a, b, r)` (`a ≠ b`, `r ∈ R`), orientation flip, and equivalence `≃`.
* `Papers.arxiv_2506_08616.Dataset`, `Papers.arxiv_2506_08616.exchangeSample`,
  `Papers.arxiv_2506_08616.literalSignFlip`, `Papers.arxiv_2506_08616.shuffleDataset`,
  `Papers.arxiv_2506_08616.appendDataset`, `Papers.arxiv_2506_08616.updateDataset`,
  `Papers.arxiv_2506_08616.IsMaxInSet`, `Papers.arxiv_2506_08616.AppendInfinitelyFavors`,
  `Papers.arxiv_2506_08616.UpdateFavors`: datasets and the four parameterized operations.
* `Papers.arxiv_2506_08616.BasicDatasetOp`, `Papers.arxiv_2506_08616.DatasetOp`,
  `Papers.arxiv_2506_08616.StepFavors`, `Papers.arxiv_2506_08616.FavorsPreorder`,
  `Papers.arxiv_2506_08616.ScoreLE`, `Papers.arxiv_2506_08616.IsMonotoneModel`:
  compositions of favoring operations, preorder `⪯_a`, score preorder `≤_a`, and monotonicity.
* `Papers.arxiv_2506_08616.CompSample.perm`, `Papers.arxiv_2506_08616.Dataset.perm`,
  `Papers.arxiv_2506_08616.permScore`, `Papers.arxiv_2506_08616.pushScore`,
  `Papers.arxiv_2506_08616.IsNeutralModel`,
  `Papers.arxiv_2506_08616.isMonotoneModel_of_neutral_of_single`,
  `Papers.arxiv_2506_08616.permEmbedding`, `Papers.arxiv_2506_08616.pushEmbedding`,
  `Papers.arxiv_2506_08616.permLaplacian`, `Papers.arxiv_2506_08616.pushLaplacian`:
  alternative relabelings, neutrality, and single-alternative reduction of monotonicity.

## Source correspondence

* `monotonicity.tex`, lines 10–113: comparison sets, samples,
  equivalence `≃`, basic dataset operations, favoring preorder `⪯_a`, monotonicity, and neutrality.
* `app_neutrality.tex`, lines 4–45: permutation actions on datasets,
  score vectors, embeddings, and Laplacians.

## Formalization Notes

* In `monotonicity.tex` (line 30, `arXiv:2506.08616`),
  `\exchange_n(\bD)` is written as `(a_n, b_n, -r_n)`, whereas lines 17–18 and 32–34 specify
  `(a, b, r) \simeq (b, a, -r)` and invariance under replacing a sample by its equivalent
  orientation. Both `exchangeSample` (`(b_n, a_n, -r_n)`) and `literalSignFlip`
  (`(a_n, b_n, -r_n)`) are formalized (`not_compSampleEquiv_getElem_literalSignFlip`).
* In `app_neutrality.tex` (lines 9–20 and 32–35,
  `arXiv:2506.08616`), pairing `\tau \cdot (a, b, r) = (\tau(a), \tau(b), r)` with contravariant
  `(\tau \cdot x)_a = x_{\tau(a)}` and `(\tau \cdot L)_{ab} = L_{\tau(a)\tau(b)}` aligns when
  `\tau^2 = \mathrm{id}`, whereas general permutations use covariant pushforwards
  `x_{\tau^{-1}(a)}` and `L_{\tau^{-1}(a)\tau^{-1}(b)}` (`permEmbedding_ne_on_threeCycleFin3`).
-/

@[expose] public section

namespace Papers.arxiv_2506_08616

/-! ### 1. Admissible comparison sets -/

/-- Symmetry around zero `r ∈ R ↔ -r ∈ R` for an admissible comparison set `R : Set ℝ`. -/
def IsSymmetricAroundZero (R : Set ℝ) : Prop := ∀ r : ℝ, r ∈ R ↔ -r ∈ R
theorem isSymmetricAroundZero_def (R : Set ℝ) :
    IsSymmetricAroundZero R = (∀ r : ℝ, r ∈ R ↔ -r ∈ R) := rfl
@[simp, grind =] theorem isSymmetricAroundZero_iff {R : Set ℝ} :
    IsSymmetricAroundZero R ↔ ∀ r : ℝ, r ∈ R ↔ -r ∈ R := Iff.rfl
/-- Membership in a zero-symmetric set is preserved under negation. -/
theorem neg_mem_of_mem {R : Set ℝ} (hR : IsSymmetricAroundZero R) {r : ℝ} (hr : r ∈ R) :
    -r ∈ R := (hR r).mp hr
alias IsSymmetricAroundZero.neg_mem_of_mem := neg_mem_of_mem
theorem IsSymmetricAroundZero.nonneg_of_isGreatest {R : Set ℝ} (hR : IsSymmetricAroundZero R)
    {m : ℝ} (hm : IsGreatest R m) : 0 ≤ m := by
  have hneg : -m ≤ m := hm.2 (hR.neg_mem_of_mem hm.1); linarith
/-- The binary comparison set `{-1, 1}` is symmetric around zero. -/
theorem isSymmetricAroundZero_pair_neg_one_one : IsSymmetricAroundZero ({-1, 1} : Set ℝ) := by
  intro r; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨by rintro (h | h); · right; linarith
            · left; linarith,
    by rintro (h | h); · right; linarith
       · left; linarith⟩
/-- Every closed symmetric interval `[-c, c]` is symmetric around zero. -/
theorem isSymmetricAroundZero_Icc_neg (c : ℝ) : IsSymmetricAroundZero (Set.Icc (-c) c) := by
  intro r; simp only [Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
/-- The canonical comparison interval `[-1, 1]` is symmetric around zero. -/
theorem isSymmetricAroundZero_Icc_neg_one_one : IsSymmetricAroundZero (Set.Icc (-1 : ℝ) 1) :=
  isSymmetricAroundZero_Icc_neg 1
/-- `Set.univ : Set ℝ` is symmetric around zero. -/
theorem isSymmetricAroundZero_univ : IsSymmetricAroundZero (Set.univ : Set ℝ) := by
  simp [IsSymmetricAroundZero]

/-! ### 2. Comparison samples and sample equivalence -/

/-- Comparison sample `(fst, snd, val)` with distinct alternatives `fst ≠ snd` and `val ∈ R`. -/
@[ext] structure CompSample (Alt : Type*) (R : Set ℝ) where
  /-- First (preferred-side) alternative of the comparison sample. -/
  fst : Alt
  /-- Second (reference-side) alternative of the comparison sample. -/
  snd : Alt
  /-- Real comparison value recorded for `fst` relative to `snd`. -/
  val : ℝ
  /-- The two compared alternatives are distinct. -/
  ne : fst ≠ snd
  /-- The comparison value belongs to the admissible set `R`. -/
  val_mem : val ∈ R
section SampleAPI
variable {Alt : Type*} {R : Set ℝ}
/-- Constructor building a comparison sample from distinct alternatives and `r ∈ R`. -/
def CompSample.ofTriple (a b : Alt) (r : ℝ) (hab : a ≠ b) (hr : r ∈ R) : CompSample Alt R :=
  ⟨a, b, r, by exact hab, by exact hr⟩
@[simp, grind =] theorem CompSample.ofTriple_fst (a b : Alt) (r : ℝ) (hab : a ≠ b) (hr : r ∈ R) :
    (CompSample.ofTriple a b r hab hr).fst = a := rfl
@[simp, grind =] theorem CompSample.ofTriple_snd (a b : Alt) (r : ℝ) (hab : a ≠ b) (hr : r ∈ R) :
    (CompSample.ofTriple a b r hab hr).snd = b := rfl
@[simp, grind =] theorem CompSample.ofTriple_val (a b : Alt) (r : ℝ) (hab : a ≠ b) (hr : r ∈ R) :
    (CompSample.ofTriple a b r hab hr).val = r := rfl
/-- Orientation-reversing flip `(a, b, r) ↦ (b, a, -r)` on comparison samples. -/
def CompSample.flip (hR : IsSymmetricAroundZero R) (s : CompSample Alt R) : CompSample Alt R :=
  ⟨s.snd, s.fst, -s.val, by exact s.ne.symm, by exact hR.neg_mem_of_mem s.val_mem⟩
@[simp, grind =] theorem CompSample.flip_fst (hR : IsSymmetricAroundZero R)
    (s : CompSample Alt R) : (s.flip hR).fst = s.snd := rfl
@[simp, grind =] theorem CompSample.flip_snd (hR : IsSymmetricAroundZero R)
    (s : CompSample Alt R) : (s.flip hR).snd = s.fst := rfl
@[simp, grind =] theorem CompSample.flip_val (hR : IsSymmetricAroundZero R)
    (s : CompSample Alt R) : (s.flip hR).val = -s.val := rfl
@[simp, grind =] theorem CompSample.flip_flip (hR : IsSymmetricAroundZero R)
    (s : CompSample Alt R) : (s.flip hR).flip hR = s := by ext <;> simp
theorem CompSample.flip_involutive (hR : IsSymmetricAroundZero R) :
    Function.Involutive (CompSample.flip (Alt := Alt) hR) := CompSample.flip_flip hR
/-- Sign negation `(a, b, r) ↦ (a, b, -r)` without swapping alternatives. -/
def CompSample.negVal (hR : IsSymmetricAroundZero R) (s : CompSample Alt R) : CompSample Alt R :=
  ⟨s.fst, s.snd, -s.val, by exact s.ne, by exact hR.neg_mem_of_mem s.val_mem⟩
@[simp, grind =] theorem CompSample.negVal_fst (hR : IsSymmetricAroundZero R)
    (s : CompSample Alt R) : (s.negVal hR).fst = s.fst := rfl
@[simp, grind =] theorem CompSample.negVal_snd (hR : IsSymmetricAroundZero R)
    (s : CompSample Alt R) : (s.negVal hR).snd = s.snd := rfl
@[simp, grind =] theorem CompSample.negVal_val (hR : IsSymmetricAroundZero R)
    (s : CompSample Alt R) : (s.negVal hR).val = -s.val := rfl
@[simp, grind =] theorem CompSample.negVal_negVal (hR : IsSymmetricAroundZero R)
    (s : CompSample Alt R) : (s.negVal hR).negVal hR = s := by ext <;> simp
/-- Replacing the comparison value of `s` by `r ∈ R`. -/
def CompSample.withVal (r : ℝ) (hr : r ∈ R) (s : CompSample Alt R) : CompSample Alt R :=
  ⟨s.fst, s.snd, r, by exact s.ne, by exact hr⟩
@[simp, grind =] theorem CompSample.withVal_fst (r : ℝ) (hr : r ∈ R) (s : CompSample Alt R) :
    (s.withVal r hr).fst = s.fst := rfl
@[simp, grind =] theorem CompSample.withVal_snd (r : ℝ) (hr : r ∈ R) (s : CompSample Alt R) :
    (s.withVal r hr).snd = s.snd := rfl
@[simp, grind =] theorem CompSample.withVal_val (r : ℝ) (hr : r ∈ R) (s : CompSample Alt R) :
    (s.withVal r hr).val = r := rfl
@[simp, grind =] theorem CompSample.withVal_self (s : CompSample Alt R) :
    s.withVal s.val s.val_mem = s := by ext <;> rfl
/-- Sample equivalence `s₁ ≃ s₂`: equality or simultaneous swap of alternatives and sign flip. -/
def CompSampleEquiv (s₁ s₂ : CompSample Alt R) : Prop :=
  (s₁.fst = s₂.fst ∧ s₁.snd = s₂.snd ∧ s₁.val = s₂.val) ∨
    (s₁.fst = s₂.snd ∧ s₁.snd = s₂.fst ∧ s₁.val = -s₂.val)
theorem compSampleEquiv_def (s₁ s₂ : CompSample Alt R) : CompSampleEquiv s₁ s₂ =
      ((s₁.fst = s₂.fst ∧ s₁.snd = s₂.snd ∧ s₁.val = s₂.val) ∨
        (s₁.fst = s₂.snd ∧ s₁.snd = s₂.fst ∧ s₁.val = -s₂.val)) := rfl
theorem compSampleEquiv_iff {s₁ s₂ : CompSample Alt R} : CompSampleEquiv s₁ s₂ ↔
      (s₁.fst = s₂.fst ∧ s₁.snd = s₂.snd ∧ s₁.val = s₂.val) ∨
        (s₁.fst = s₂.snd ∧ s₁.snd = s₂.fst ∧ s₁.val = -s₂.val) := Iff.rfl
theorem compSampleEquiv_iff_eq_or_eq_flip (hR : IsSymmetricAroundZero R)
    {s₁ s₂ : CompSample Alt R} : CompSampleEquiv s₁ s₂ ↔ s₁ = s₂ ∨ s₁ = s₂.flip hR := by
  simp [CompSampleEquiv, CompSample.ext_iff]
@[simp] theorem compSampleEquiv_refl (s : CompSample Alt R) : CompSampleEquiv s s :=
  Or.inl ⟨rfl, rfl, rfl⟩
theorem compSampleEquiv_symm {s₁ s₂ : CompSample Alt R} (h : CompSampleEquiv s₁ s₂) :
    CompSampleEquiv s₂ s₁ := by
  rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · exact Or.inl ⟨h₁.symm, h₂.symm, h₃.symm⟩
  · exact Or.inr ⟨h₂.symm, h₁.symm, by linarith⟩
theorem compSampleEquiv_trans {s₁ s₂ s₃ : CompSample Alt R}
    (h₁₂ : CompSampleEquiv s₁ s₂) (h₂₃ : CompSampleEquiv s₂ s₃) : CompSampleEquiv s₁ s₃ := by
  rcases h₁₂ with ⟨ha₁, hb₁, hr₁⟩ | ⟨ha₁, hb₁, hr₁⟩ <;>
    rcases h₂₃ with ⟨ha₂, hb₂, hr₂⟩ | ⟨ha₂, hb₂, hr₂⟩
  · exact Or.inl ⟨ha₁.trans ha₂, hb₁.trans hb₂, hr₁.trans hr₂⟩
  · exact Or.inr ⟨ha₁.trans ha₂, hb₁.trans hb₂, hr₁.trans hr₂⟩
  · exact Or.inr ⟨ha₁.trans hb₂, hb₁.trans ha₂, by linarith⟩
  · exact Or.inl ⟨ha₁.trans hb₂, hb₁.trans ha₂, by linarith⟩
end SampleAPI
/-- `CompSampleEquiv` is an equivalence relation on `CompSample Alt R`. -/
theorem equivalence_compSampleEquiv (Alt : Type*) (R : Set ℝ) :
    Equivalence (@CompSampleEquiv Alt R) :=
  ⟨compSampleEquiv_refl, compSampleEquiv_symm, compSampleEquiv_trans⟩
/-- Setoid on comparison samples induced by `CompSampleEquiv`. -/
def compSampleSetoid (Alt : Type*) (R : Set ℝ) : Setoid (CompSample Alt R) :=
  ⟨CompSampleEquiv, equivalence_compSampleEquiv Alt R⟩
section SampleFlipEquiv
variable {Alt : Type*} {R : Set ℝ}
@[simp] theorem compSampleEquiv_flip_left (hR : IsSymmetricAroundZero R) (s : CompSample Alt R) :
    CompSampleEquiv (s.flip hR) s := Or.inr ⟨rfl, rfl, rfl⟩
@[simp] theorem compSampleEquiv_flip_right (hR : IsSymmetricAroundZero R) (s : CompSample Alt R) :
    CompSampleEquiv s (s.flip hR) := compSampleEquiv_symm (compSampleEquiv_flip_left hR s)
theorem compSampleEquiv_negVal_iff (hR : IsSymmetricAroundZero R) (s : CompSample Alt R) :
    CompSampleEquiv (s.negVal hR) s ↔ s.val = 0 := by
  refine ⟨?_, fun h0 ↦ Or.inl ⟨rfl, rfl, by simp [h0]⟩⟩
  rintro (⟨_, _, hval⟩ | ⟨hfst, _, _⟩)
  · change -s.val = s.val at hval; linarith
  · exact False.elim (s.ne hfst)
end SampleFlipEquiv

/-! ### 3. Datasets and the four parameterized dataset operations -/

/-- A comparison dataset is a finite 0-indexed list of admissible comparison samples. -/
abbrev Dataset (Alt : Type*) (R : Set ℝ) : Type _ := List (CompSample Alt R)
section DatasetOps
variable {Alt : Type*} {R : Set ℝ}
/-- Equivalence-preserving exchange at index `n`: replaces `D[n]` by `D[n].flip hR` when
`n < D.length`. -/
def exchangeSample (hR : IsSymmetricAroundZero R) (n : ℕ) (D : Dataset Alt R) : Dataset Alt R :=
  if h : n < D.length then D.set n (D[n].flip hR) else D
theorem exchangeSample_def (hR : IsSymmetricAroundZero R) (n : ℕ) (D : Dataset Alt R) :
    exchangeSample hR n D = if h : n < D.length then D.set n (D[n].flip hR) else D := rfl
@[simp, grind =] theorem length_exchangeSample (hR : IsSymmetricAroundZero R) (n : ℕ)
    (D : Dataset Alt R) : (exchangeSample hR n D).length = D.length := by
  rw [exchangeSample_def]; split_ifs <;> simp
theorem exchangeSample_of_length_le (hR : IsSymmetricAroundZero R) {n : ℕ} {D : Dataset Alt R}
    (hn : D.length ≤ n) : exchangeSample hR n D = D := dite_eq_right (not_lt.mpr hn)
@[simp, grind =] theorem getElem_exchangeSample_self (hR : IsSymmetricAroundZero R)
    (D : Dataset Alt R) {n : ℕ} (hn : n < D.length) :
    (exchangeSample hR n D)[n]'(by simpa using hn) = D[n].flip hR := by
  simp [exchangeSample_def, hn]
theorem getElem_exchangeSample_ne (hR : IsSymmetricAroundZero R) (D : Dataset Alt R) (n : ℕ)
    {i : ℕ} (hi : i < D.length) (hne : i ≠ n) :
    (exchangeSample hR n D)[i]'(by simpa using hi) = D[i] := by
  by_cases hn : n < D.length
  · simp only [exchangeSample_def, hn, ↓reduceDIte]
    exact List.getElem_set_ne hne.symm (by simpa using hi)
  · simp [exchangeSample_def, hn]
@[simp, grind =] theorem exchangeSample_exchangeSample (hR : IsSymmetricAroundZero R) (n : ℕ)
    (D : Dataset Alt R) : exchangeSample hR n (exchangeSample hR n D) = D := by
  apply List.ext_getElem; · simp
  intro i hi₁ hi₂; have hi : i < D.length := by simpa using hi₂
  by_cases h : i = n
  · subst h; simp [hi]
  · rw [getElem_exchangeSample_ne hR _ n (by simpa using hi) h,
      getElem_exchangeSample_ne hR D n hi h]
theorem exchangeSample_involutive (hR : IsSymmetricAroundZero R) (n : ℕ) :
    Function.Involutive (exchangeSample (Alt := Alt) hR n) := exchangeSample_exchangeSample hR n
theorem compSampleEquiv_getElem_exchangeSample (hR : IsSymmetricAroundZero R) (n : ℕ)
    (D : Dataset Alt R) {i : ℕ} (hi : i < D.length) :
    CompSampleEquiv ((exchangeSample hR n D)[i]'(by simpa using hi)) D[i] := by
  by_cases h : i = n
  · subst h; simp [hi]
  · rw [getElem_exchangeSample_ne hR D n hi h]; exact compSampleEquiv_refl _
theorem sum_map_exchangeSample_eq {M : Type*} [AddCommMonoid M] (hR : IsSymmetricAroundZero R)
    (g : CompSample Alt R → M) (hg : ∀ s : CompSample Alt R, g (s.flip hR) = g s) (n : ℕ)
    (D : Dataset Alt R) : ((exchangeSample hR n D).map g).sum = (D.map g).sum := by
  rw [exchangeSample_def]; split_ifs with hn
  · congr 1; apply List.ext_getElem; · simp
    intro i hi₁ hi₂; by_cases h : i = n
    · subst h; simp [hg]
    · simp only [List.map_set, List.getElem_map]; rw [List.getElem_set_ne (Ne.symm h)]; simp
  · rfl
/-- Literal sign-flip `(a_n, b_n, r_n) ↦ (a_n, b_n, -r_n)` without swapping alternatives. -/
def literalSignFlip (hR : IsSymmetricAroundZero R) (n : ℕ) (D : Dataset Alt R) : Dataset Alt R :=
  if h : n < D.length then D.set n (D[n].negVal hR) else D
theorem literalSignFlip_def (hR : IsSymmetricAroundZero R) (n : ℕ) (D : Dataset Alt R) :
    literalSignFlip hR n D = if h : n < D.length then D.set n (D[n].negVal hR) else D := rfl
@[simp, grind =] theorem length_literalSignFlip (hR : IsSymmetricAroundZero R) (n : ℕ)
    (D : Dataset Alt R) : (literalSignFlip hR n D).length = D.length := by
  rw [literalSignFlip_def]; split_ifs <;> simp
@[simp, grind =] theorem getElem_literalSignFlip_self (hR : IsSymmetricAroundZero R)
    (D : Dataset Alt R) {n : ℕ} (hn : n < D.length) :
    (literalSignFlip hR n D)[n]'(by simpa using hn) = D[n].negVal hR := by
  simp [literalSignFlip_def, hn]
theorem getElem_literalSignFlip_ne (hR : IsSymmetricAroundZero R) (D : Dataset Alt R) (n : ℕ)
    {i : ℕ} (hi : i < D.length) (hne : i ≠ n) :
    (literalSignFlip hR n D)[i]'(by simpa using hi) = D[i] := by
  by_cases hn : n < D.length
  · simp only [literalSignFlip_def, hn, ↓reduceDIte]
    exact List.getElem_set_ne hne.symm (by simpa using hi)
  · simp [literalSignFlip_def, hn]
@[simp, grind =] theorem literalSignFlip_literalSignFlip (hR : IsSymmetricAroundZero R) (n : ℕ)
    (D : Dataset Alt R) : literalSignFlip hR n (literalSignFlip hR n D) = D := by
  apply List.ext_getElem; · simp
  intro i hi₁ hi₂; have hi : i < D.length := by simpa using hi₂
  by_cases h : i = n
  · subst h; simp [hi]
  · rw [getElem_literalSignFlip_ne hR _ n (by simpa using hi) h,
      getElem_literalSignFlip_ne hR D n hi h]
theorem not_compSampleEquiv_getElem_literalSignFlip (hR : IsSymmetricAroundZero R)
    (D : Dataset Alt R) {n : ℕ} (hn : n < D.length) (hval : D[n].val ≠ 0) :
    ¬ CompSampleEquiv ((literalSignFlip hR n D)[n]'(by simpa using hn)) D[n] := by
  rw [getElem_literalSignFlip_self hR D hn, compSampleEquiv_negVal_iff]; exact hval
/-- Shuffling the first `N` entries of `D` by `σ : Equiv.Perm (Fin N)`. -/
def shuffleDataset (N : ℕ) (σ : Equiv.Perm (Fin N)) (D : Dataset Alt R) : Dataset Alt R :=
  if h : N ≤ D.length then
    (List.ofFn fun i : Fin N ↦ D[(σ i).1]'(lt_of_lt_of_le (σ i).2 h)) ++ D.drop N
  else D
theorem shuffleDataset_def (N : ℕ) (σ : Equiv.Perm (Fin N)) (D : Dataset Alt R) :
    shuffleDataset N σ D = if h : N ≤ D.length then
        (List.ofFn fun i : Fin N ↦ D[(σ i).1]'(lt_of_lt_of_le (σ i).2 h)) ++ D.drop N else D := rfl
@[simp, grind =] theorem length_shuffleDataset (N : ℕ) (σ : Equiv.Perm (Fin N))
    (D : Dataset Alt R) : (shuffleDataset N σ D).length = D.length := by
  rw [shuffleDataset_def]; split_ifs with h <;> simp [h]
theorem shuffleDataset_of_lt_length {N : ℕ} (σ : Equiv.Perm (Fin N)) {D : Dataset Alt R}
    (h : D.length < N) : shuffleDataset N σ D = D := dite_eq_right (not_le.mpr h)
theorem getElem_shuffleDataset_lt {N : ℕ} (σ : Equiv.Perm (Fin N)) {D : Dataset Alt R}
    (hN : N ≤ D.length) {i : ℕ} (hi : i < N) :
    (shuffleDataset N σ D)[i]'(by simpa using lt_of_lt_of_le hi hN) =
      D[(σ ⟨i, hi⟩).1]'(lt_of_lt_of_le (σ ⟨i, hi⟩).2 hN) := by
  simp [shuffleDataset_def, hN, List.getElem_append_left, hi]
theorem getElem_shuffleDataset_ge {N : ℕ} (σ : Equiv.Perm (Fin N)) {D : Dataset Alt R} {i : ℕ}
    (hi : i < D.length) (hNi : N ≤ i) : (shuffleDataset N σ D)[i]'(by simpa using hi) = D[i] := by
  have hN : N ≤ D.length := le_trans hNi (le_of_lt hi)
  simp only [shuffleDataset_def, hN, ↓reduceDIte]
  rw [List.getElem_append_right (by simp [hNi])]
  simp only [List.length_ofFn, List.getElem_drop]; congr 1; omega
@[simp, grind =] theorem shuffleDataset_one (N : ℕ) (D : Dataset Alt R) :
    shuffleDataset N (1 : Equiv.Perm (Fin N)) D = D := by
  by_cases hN : N ≤ D.length
  · apply List.ext_getElem; · simp
    intro i hi₁ hi₂; have hi : i < D.length := by simpa using hi₂
    by_cases hlt : i < N
    · simp [getElem_shuffleDataset_lt (1 : Equiv.Perm (Fin N)) hN hlt]
    · exact getElem_shuffleDataset_ge (1 : Equiv.Perm (Fin N)) hi (by omega)
  · exact shuffleDataset_of_lt_length _ (by omega)
@[simp, grind =] theorem shuffleDataset_symm_self (N : ℕ) (σ : Equiv.Perm (Fin N))
    (D : Dataset Alt R) : shuffleDataset N σ.symm (shuffleDataset N σ D) = D := by
  by_cases hN : N ≤ D.length
  · have hN' : N ≤ (shuffleDataset N σ D).length := by simpa using hN
    apply List.ext_getElem; · simp
    intro i hi₁ hi₂; have hi : i < D.length := by simpa using hi₂
    by_cases hlt : i < N
    · rw [getElem_shuffleDataset_lt σ.symm hN' hlt,
        getElem_shuffleDataset_lt σ hN (σ.symm ⟨i, hlt⟩).2]; simp
    · rw [getElem_shuffleDataset_ge σ.symm (by simpa using hi) (by omega),
        getElem_shuffleDataset_ge σ hi (by omega)]
  · rw [shuffleDataset_of_lt_length σ (by omega), shuffleDataset_of_lt_length σ.symm (by omega)]
private theorem perm_finRange_map {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    List.Perm ((List.finRange N).map σ) (List.finRange N) := by
  rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange N).map σ.injective) (List.nodup_finRange N)]
  intro j; simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
  exact ⟨σ.symm j, σ.apply_symm_apply j⟩
/-- `shuffleDataset` always produces a permutation of the input dataset `D`. -/
theorem shuffleDataset_perm (N : ℕ) (σ : Equiv.Perm (Fin N)) (D : Dataset Alt R) :
    List.Perm (shuffleDataset N σ D) D := by
  rw [shuffleDataset_def]; split_ifs with hN
  · have htake : D.take N = List.ofFn (fun i : Fin N ↦ D[i.1]'(lt_of_lt_of_le i.2 hN)) := by
      apply List.ext_getElem <;> simp [hN]
    have hcomp : (fun i : Fin N ↦ D[(σ i).1]'(lt_of_lt_of_le (σ i).2 hN)) =
        (fun i : Fin N ↦ D[i.1]'(lt_of_lt_of_le i.2 hN)) ∘ σ := rfl
    have hperm_prefix :
        List.Perm (List.ofFn fun i : Fin N ↦ D[(σ i).1]'(lt_of_lt_of_le (σ i).2 hN))
          (D.take N) := by
      rw [htake, List.ofFn_eq_map, List.ofFn_eq_map, hcomp, ← List.map_map]
      exact (perm_finRange_map σ).map (fun i : Fin N ↦ D[i.1]'(lt_of_lt_of_le i.2 hN))
    simpa [List.take_append_drop] using hperm_prefix.append_right (D.drop N)
  · exact List.Perm.refl D
theorem sum_map_shuffleDataset_eq {M : Type*} [AddCommMonoid M] (g : CompSample Alt R → M)
    (N : ℕ) (σ : Equiv.Perm (Fin N)) (D : Dataset Alt R) :
    ((shuffleDataset N σ D).map g).sum = (D.map g).sum :=
  ((shuffleDataset_perm N σ D).map g).sum_eq
/-- Appending a comparison sample `s` at the end of dataset `D`. -/
def appendDataset (s : CompSample Alt R) (D : Dataset Alt R) : Dataset Alt R := D ++ [s]
theorem appendDataset_def (s : CompSample Alt R) (D : Dataset Alt R) :
    appendDataset s D = D ++ [s] := rfl
@[simp, grind =] theorem length_appendDataset (s : CompSample Alt R) (D : Dataset Alt R) :
    (appendDataset s D).length = D.length + 1 := by simp [appendDataset]
@[simp, grind =] theorem getElem_appendDataset_last (s : CompSample Alt R) (D : Dataset Alt R) :
    (appendDataset s D)[D.length]'(by simp) = s := by simp [appendDataset]
theorem getElem_appendDataset_lt (s : CompSample Alt R) (D : Dataset Alt R) {i : ℕ}
    (hi : i < D.length) : (appendDataset s D)[i]'(by simp; omega) = D[i] := by
  simp [appendDataset, List.getElem_append_left, hi]
theorem sum_map_appendDataset {M : Type*} [AddCommMonoid M] (g : CompSample Alt R → M)
    (s : CompSample Alt R) (D : Dataset Alt R) :
    ((appendDataset s D).map g).sum = (D.map g).sum + g s := by simp [appendDataset]
end DatasetOps
/-- Predicate asserting that `m` is the maximum (greatest element) of `R : Set ℝ`. -/
def IsMaxInSet (R : Set ℝ) (m : ℝ) : Prop := IsGreatest R m
theorem isMaxInSet_def (R : Set ℝ) (m : ℝ) : IsMaxInSet R m = IsGreatest R m := rfl
@[simp, grind =] theorem isMaxInSet_iff {R : Set ℝ} {m : ℝ} : IsMaxInSet R m ↔ IsGreatest R m :=
  Iff.rfl
theorem IsGreatest.eq_sSup_real {R : Set ℝ} {m : ℝ} (hm : IsGreatest R m) : m = sSup R :=
  hm.csSup_eq.symm
theorem IsMaxInSet.eq_sSup {R : Set ℝ} {m : ℝ} (hm : IsMaxInSet R m) : m = sSup R :=
  hm.csSup_eq.symm
theorem isMaxInSet_Icc {a b : ℝ} (hab : a ≤ b) : IsMaxInSet (Set.Icc a b) b :=
  ⟨⟨hab, le_rfl⟩, fun _ hx ↦ hx.2⟩
theorem isMaxInSet_pair_neg_one_one : IsMaxInSet ({-1, 1} : Set ℝ) 1 := by
  refine ⟨by simp, ?_⟩; rintro x (rfl | rfl) <;> norm_num
theorem not_exists_isGreatest_Ioo (a b : ℝ) : ¬ ∃ m : ℝ, IsGreatest (Set.Ioo a b) m := by
  rintro ⟨m, ⟨_, hmb⟩, hub⟩; have hle := hub ⟨by linarith, (by linarith : (m + b) / 2 < b)⟩
  linarith
theorem not_exists_isGreatest_univ : ¬ ∃ m : ℝ, IsGreatest (Set.univ : Set ℝ) m := by
  rintro ⟨m, _, hub⟩; have hle := hub (Set.mem_univ (m + 1)); linarith
section AppendAndUpdate
variable {Alt : Type*} {R : Set ℝ}
/-- Appending `s` infinitely favors `a'` over `b'` when `a' ≠ b'`, `R` has greatest element `m`,
and `s` is equivalent to `(a', b', m)`. -/
def AppendInfinitelyFavors (s : CompSample Alt R) (a' b' : Alt) : Prop :=
  a' ≠ b' ∧ ∃ m : ℝ, IsGreatest R m ∧
    ((s.fst = a' ∧ s.snd = b' ∧ s.val = m) ∨ (s.fst = b' ∧ s.snd = a' ∧ s.val = -m))
theorem appendInfinitelyFavors_def (s : CompSample Alt R) (a' b' : Alt) :
    AppendInfinitelyFavors s a' b' = (a' ≠ b' ∧ ∃ m : ℝ, IsGreatest R m ∧
        ((s.fst = a' ∧ s.snd = b' ∧ s.val = m) ∨ (s.fst = b' ∧ s.snd = a' ∧ s.val = -m))) := rfl
theorem appendInfinitelyFavors_iff {s : CompSample Alt R} {a' b' : Alt} :
    AppendInfinitelyFavors s a' b' ↔ a' ≠ b' ∧ ∃ m : ℝ, IsGreatest R m ∧
        ((s.fst = a' ∧ s.snd = b' ∧ s.val = m) ∨ (s.fst = b' ∧ s.snd = a' ∧ s.val = -m)) := Iff.rfl
theorem appendInfinitelyFavors_iff_compSampleEquiv {s : CompSample Alt R} {a' b' : Alt} :
    AppendInfinitelyFavors s a' b' ↔ ∃ (hab : a' ≠ b') (m : ℝ) (hm : IsGreatest R m),
        CompSampleEquiv s (CompSample.ofTriple a' b' m hab hm.1) :=
  ⟨fun ⟨hab, m, hm, hb⟩ ↦ ⟨hab, m, hm, hb⟩, fun ⟨hab, m, hm, hb⟩ ↦ ⟨hab, m, hm, hb⟩⟩
theorem appendInfinitelyFavors_of_compSampleEquiv {s₁ s₂ : CompSample Alt R} {a' b' : Alt}
    (heq : CompSampleEquiv s₁ s₂) (h : AppendInfinitelyFavors s₂ a' b') :
    AppendInfinitelyFavors s₁ a' b' :=
  let ⟨hab, m, hm, hs₂⟩ := appendInfinitelyFavors_iff_compSampleEquiv.mp h
  appendInfinitelyFavors_iff_compSampleEquiv.mpr ⟨hab, m, hm, compSampleEquiv_trans heq hs₂⟩
@[simp, grind =] theorem appendInfinitelyFavors_flip_iff (hR : IsSymmetricAroundZero R)
    (s : CompSample Alt R) (a' b' : Alt) :
    AppendInfinitelyFavors (s.flip hR) a' b' ↔ AppendInfinitelyFavors s a' b' :=
  ⟨appendInfinitelyFavors_of_compSampleEquiv (compSampleEquiv_flip_right hR s),
    appendInfinitelyFavors_of_compSampleEquiv (compSampleEquiv_flip_left hR s)⟩
theorem not_appendInfinitelyFavors_of_no_max (hmax : ¬ ∃ m : ℝ, IsGreatest R m)
    (s : CompSample Alt R) (a' b' : Alt) : ¬ AppendInfinitelyFavors s a' b' :=
  fun ⟨_, m, hm, _⟩ ↦ hmax ⟨m, hm⟩
/-- Updating `D` at index `n` with `r ∈ R`: replaces `D[n].val` by `r` if `n < D.length`. -/
def updateDataset (n : ℕ) (r : ℝ) (hr : r ∈ R) (D : Dataset Alt R) : Dataset Alt R :=
  if h : n < D.length then D.set n (D[n].withVal r hr) else D
theorem updateDataset_def (n : ℕ) (r : ℝ) (hr : r ∈ R) (D : Dataset Alt R) :
    updateDataset n r hr D = if h : n < D.length then D.set n (D[n].withVal r hr) else D := rfl
@[simp, grind =] theorem length_updateDataset (n : ℕ) (r : ℝ) (hr : r ∈ R) (D : Dataset Alt R) :
    (updateDataset n r hr D).length = D.length := by rw [updateDataset_def]; split_ifs <;> simp
theorem updateDataset_of_length_le {n : ℕ} (r : ℝ) (hr : r ∈ R) {D : Dataset Alt R}
    (hn : D.length ≤ n) : updateDataset n r hr D = D := dite_eq_right (not_lt.mpr hn)
@[simp, grind =] theorem getElem_updateDataset_self (D : Dataset Alt R) {n : ℕ} (hn : n < D.length)
    (r : ℝ) (hr : r ∈ R) :
    (updateDataset n r hr D)[n]'(by simpa using hn) = D[n].withVal r hr := by
  simp [updateDataset_def, hn]
theorem getElem_updateDataset_ne (D : Dataset Alt R) (n : ℕ) (r : ℝ) (hr : r ∈ R) {i : ℕ}
    (hi : i < D.length) (hne : i ≠ n) :
    (updateDataset n r hr D)[i]'(by simpa using hi) = D[i] := by
  by_cases hn : n < D.length
  · simp only [updateDataset_def, hn, ↓reduceDIte]
    exact List.getElem_set_ne hne.symm (by simpa using hi)
  · simp [updateDataset_def, hn]
/-- Updating index `n` of `D` to `r` favors `a'` over `b'` when `n < D.length` and either
`D[n] = (a', b', r_n)` with `r_n ≤ r` or `D[n] = (b', a', r_n)` with `r ≤ r_n`. -/
def UpdateFavors (D : Dataset Alt R) (n : ℕ) (r : ℝ) (a' b' : Alt) : Prop :=
  ∃ hn : n < D.length, ((D[n].fst = a' ∧ D[n].snd = b' ∧ D[n].val ≤ r) ∨
      (D[n].fst = b' ∧ D[n].snd = a' ∧ r ≤ D[n].val))
theorem updateFavors_def (D : Dataset Alt R) (n : ℕ) (r : ℝ) (a' b' : Alt) :
    UpdateFavors D n r a' b' = (∃ hn : n < D.length,
        ((D[n].fst = a' ∧ D[n].snd = b' ∧ D[n].val ≤ r) ∨
          (D[n].fst = b' ∧ D[n].snd = a' ∧ r ≤ D[n].val))) := rfl
theorem updateFavors_iff {D : Dataset Alt R} {n : ℕ} {r : ℝ} {a' b' : Alt} :
    UpdateFavors D n r a' b' ↔ ∃ hn : n < D.length,
        ((D[n].fst = a' ∧ D[n].snd = b' ∧ D[n].val ≤ r) ∨
          (D[n].fst = b' ∧ D[n].snd = a' ∧ r ≤ D[n].val)) := Iff.rfl
theorem UpdateFavors.ne {D : Dataset Alt R} {n : ℕ} {r : ℝ} {a' b' : Alt}
    (h : UpdateFavors D n r a' b') : a' ≠ b' := by
  rcases h with ⟨hn, ⟨ha, hb, _⟩ | ⟨hb, ha, _⟩⟩
  · exact ha ▸ hb ▸ D[n].ne
  · exact (hb ▸ ha ▸ D[n].ne).symm
theorem updateFavors_iff_compSampleEquiv (hR : IsSymmetricAroundZero R) (D : Dataset Alt R)
    (n : ℕ) (r : ℝ) (hr : r ∈ R) (a' b' : Alt) : UpdateFavors D n r a' b' ↔
      ∃ (hn : n < D.length) (hab : a' ≠ b') (s₀ s₁ : ℝ) (hs₀ : s₀ ∈ R) (hs₁ : s₁ ∈ R),
        s₀ ≤ s₁ ∧ CompSampleEquiv D[n] (CompSample.ofTriple a' b' s₀ hab hs₀) ∧
        CompSampleEquiv ((updateDataset n r hr D)[n]'(by simpa using hn))
          (CompSample.ofTriple a' b' s₁ hab hs₁) := by
  constructor
  · intro h; have hab : a' ≠ b' := h.ne
    rcases h with ⟨hn, ⟨ha, hb, hle⟩ | ⟨hb, ha, hle⟩⟩
    · refine ⟨hn, hab, D[n].val, r, D[n].val_mem, hr, hle, Or.inl ⟨ha, hb, rfl⟩, ?_⟩
      rw [getElem_updateDataset_self D hn r hr]; exact Or.inl ⟨ha, hb, rfl⟩
    · refine ⟨hn, hab, -D[n].val, -r, hR.neg_mem_of_mem D[n].val_mem, hR.neg_mem_of_mem hr,
        by linarith, Or.inr ⟨hb, ha, by simp⟩, ?_⟩
      rw [getElem_updateDataset_self D hn r hr]; exact Or.inr ⟨hb, ha, by simp⟩
  · rintro ⟨hn, hab, s₀, s₁, _, _, hsle, heq₀, heq₁⟩
    rw [getElem_updateDataset_self D hn r hr] at heq₁; refine ⟨hn, ?_⟩
    rcases heq₀ with ⟨ha₀, hb₀, hv₀⟩ | ⟨hb₀, ha₀, hv₀⟩ <;>
      rcases heq₁ with ⟨ha₁, _, hv₁⟩ | ⟨hb₁, _, hv₁⟩
    · simp only [CompSample.ofTriple_val, CompSample.withVal_val] at hv₀ hv₁
      exact Or.inl ⟨ha₀, hb₀, by linarith⟩
    · exact False.elim (hab (ha₀.symm.trans hb₁))
    · exact False.elim (hab (ha₁.symm.trans hb₀))
    · simp only [CompSample.ofTriple_val, CompSample.withVal_val] at hv₀ hv₁
      exact Or.inr ⟨hb₀, ha₀, by linarith⟩
theorem UpdateFavors.exists_nonneg_mul_sub_eq {D : Dataset Alt R} {n : ℕ} {r : ℝ} {a' b' : Alt}
    (h : UpdateFavors D n r a' b') : ∃ hn : n < D.length, ∃ δ : ℝ, 0 ≤ δ ∧ ∀ θ : Alt → ℝ,
      (r - D[n].val) * (θ D[n].fst - θ D[n].snd) = δ * (θ a' - θ b') := by
  rcases h with ⟨hn, ⟨ha, hb, hle⟩ | ⟨hb, ha, hle⟩⟩
  · exact ⟨hn, r - D[n].val, sub_nonneg.mpr hle, fun θ ↦ by rw [ha, hb]⟩
  · exact ⟨hn, D[n].val - r, sub_nonneg.mpr hle, fun θ ↦ by rw [hb, ha]; ring⟩
end AppendAndUpdate

/-! ### 4. Dataset operations algebra, Favoring `a`, and Monotonicity -/

/-- Syntax of the four parameterized basic dataset operations. -/
inductive BasicDatasetOp (Alt : Type*) (R : Set ℝ) : Type _ where
  | exchange (n : ℕ) : BasicDatasetOp Alt R
  | shuffle (N : ℕ) (σ : Equiv.Perm (Fin N)) : BasicDatasetOp Alt R
  | append (s : CompSample Alt R) : BasicDatasetOp Alt R
  | update (n : ℕ) (r : ℝ) (hr : r ∈ R) : BasicDatasetOp Alt R
/-- Sequential composition of basic dataset operations. -/
abbrev DatasetOp (Alt : Type*) (R : Set ℝ) : Type _ := List (BasicDatasetOp Alt R)
section Monotonicity
variable {Alt : Type*} {R : Set ℝ}
/-- Evaluate a basic dataset operation on dataset `D`. -/
def BasicDatasetOp.apply (hR : IsSymmetricAroundZero R) :
    BasicDatasetOp Alt R → Dataset Alt R → Dataset Alt R
  | .exchange n, D => exchangeSample hR n D
  | .shuffle N σ, D => shuffleDataset N σ D
  | .append s, D => appendDataset s D
  | .update n r hr, D => updateDataset n r hr D
@[simp, grind =] theorem BasicDatasetOp.apply_exchange (hR : IsSymmetricAroundZero R) (n : ℕ)
    (D : Dataset Alt R) : (BasicDatasetOp.exchange n).apply hR D = exchangeSample hR n D := rfl
@[simp, grind =] theorem BasicDatasetOp.apply_shuffle (hR : IsSymmetricAroundZero R) (N : ℕ)
    (σ : Equiv.Perm (Fin N)) (D : Dataset Alt R) :
    (BasicDatasetOp.shuffle N σ).apply hR D = shuffleDataset N σ D := rfl
@[simp, grind =] theorem BasicDatasetOp.apply_append (hR : IsSymmetricAroundZero R)
    (s : CompSample Alt R) (D : Dataset Alt R) :
    (BasicDatasetOp.append s).apply hR D = appendDataset s D := rfl
@[simp, grind =] theorem BasicDatasetOp.apply_update (hR : IsSymmetricAroundZero R) (n : ℕ)
    (r : ℝ) (hr : r ∈ R) (D : Dataset Alt R) :
    (BasicDatasetOp.update n r hr).apply hR D = updateDataset n r hr D := rfl
/-- State-aware predicate expressing that basic operation `op` favors `a` at dataset `D`. -/
def BasicDatasetOp.Favors (a : Alt) : BasicDatasetOp Alt R → Dataset Alt R → Prop
  | .exchange _, _ => True
  | .shuffle _ _, _ => True
  | .append s, _ => ∃ b : Alt, AppendInfinitelyFavors s a b
  | .update n r _, D => ∃ b : Alt, UpdateFavors D n r a b
@[simp] theorem BasicDatasetOp.favors_exchange (a : Alt) (n : ℕ) (D : Dataset Alt R) :
    (BasicDatasetOp.exchange n).Favors a D := trivial
@[simp] theorem BasicDatasetOp.favors_shuffle (a : Alt) (N : ℕ) (σ : Equiv.Perm (Fin N))
    (D : Dataset Alt R) : (BasicDatasetOp.shuffle N σ).Favors a D := trivial
@[simp, grind =] theorem BasicDatasetOp.favors_append (a : Alt) (s : CompSample Alt R)
    (D : Dataset Alt R) :
    (BasicDatasetOp.append s).Favors a D ↔ ∃ b : Alt, AppendInfinitelyFavors s a b := Iff.rfl
@[simp, grind =] theorem BasicDatasetOp.favors_update (a : Alt) (n : ℕ) (r : ℝ) (hr : r ∈ R)
    (D : Dataset Alt R) :
    (BasicDatasetOp.update n r hr).Favors a D ↔ ∃ b : Alt, UpdateFavors D n r a b := Iff.rfl
/-- Execute a list of basic dataset operations sequentially starting from `D`. -/
def DatasetOp.apply (hR : IsSymmetricAroundZero R) (ops : DatasetOp Alt R)
    (D : Dataset Alt R) : Dataset Alt R := ops.foldl (fun acc op ↦ op.apply hR acc) D
@[simp, grind =] theorem DatasetOp.apply_nil (hR : IsSymmetricAroundZero R) (D : Dataset Alt R) :
    DatasetOp.apply hR [] D = D := rfl
@[simp, grind =] theorem DatasetOp.apply_cons (hR : IsSymmetricAroundZero R)
    (op : BasicDatasetOp Alt R) (ops : DatasetOp Alt R) (D : Dataset Alt R) :
    DatasetOp.apply hR (op :: ops) D = DatasetOp.apply hR ops (op.apply hR D) := rfl
theorem DatasetOp.apply_append (hR : IsSymmetricAroundZero R) (ops₁ ops₂ : DatasetOp Alt R)
    (D : Dataset Alt R) : DatasetOp.apply hR (ops₁ ++ ops₂) D =
      DatasetOp.apply hR ops₂ (DatasetOp.apply hR ops₁ D) := List.foldl_append
/-- A sequence of basic operations favors `a` starting from `D` when each step favors `a`. -/
def DatasetOp.Favors (hR : IsSymmetricAroundZero R) (a : Alt) :
    DatasetOp Alt R → Dataset Alt R → Prop
  | [], _ => True
  | op :: ops, D => op.Favors a D ∧ DatasetOp.Favors hR a ops (op.apply hR D)
@[simp] theorem DatasetOp.favors_nil (hR : IsSymmetricAroundZero R) (a : Alt)
    (D : Dataset Alt R) : DatasetOp.Favors hR a [] D := trivial
@[simp, grind =] theorem DatasetOp.favors_cons (hR : IsSymmetricAroundZero R) (a : Alt)
    (op : BasicDatasetOp Alt R) (ops : DatasetOp Alt R) (D : Dataset Alt R) :
    DatasetOp.Favors hR a (op :: ops) D ↔
      op.Favors a D ∧ DatasetOp.Favors hR a ops (op.apply hR D) := Iff.rfl
theorem DatasetOp.favors_append (hR : IsSymmetricAroundZero R) (a : Alt)
    (ops₁ ops₂ : DatasetOp Alt R) (D : Dataset Alt R) : DatasetOp.Favors hR a (ops₁ ++ ops₂) D ↔
      DatasetOp.Favors hR a ops₁ D ∧ DatasetOp.Favors hR a ops₂ (DatasetOp.apply hR ops₁ D) := by
  induction ops₁ generalizing D with
  | nil => simp
  | cons op ops₁ ih => simp only [List.cons_append, favors_cons, apply_cons, ih, and_assoc]
/-- One-step dataset transition favoring `a` via exchange, shuffle, append, or update. -/
def StepFavors (hR : IsSymmetricAroundZero R) (a : Alt) (D D' : Dataset Alt R) : Prop :=
  (∃ n : ℕ, D' = exchangeSample hR n D) ∨
    (∃ (N : ℕ) (σ : Equiv.Perm (Fin N)), D' = shuffleDataset N σ D) ∨
    (∃ (s : CompSample Alt R) (b : Alt), AppendInfinitelyFavors s a b ∧ D' = appendDataset s D) ∨
    (∃ (n : ℕ) (r : ℝ) (hr : r ∈ R) (b : Alt), UpdateFavors D n r a b ∧
      D' = updateDataset n r hr D)
theorem stepFavors_def (hR : IsSymmetricAroundZero R) (a : Alt) (D D' : Dataset Alt R) :
    StepFavors hR a D D' = ((∃ n : ℕ, D' = exchangeSample hR n D) ∨
        (∃ (N : ℕ) (σ : Equiv.Perm (Fin N)), D' = shuffleDataset N σ D) ∨
        (∃ (s : CompSample Alt R) (b : Alt), AppendInfinitelyFavors s a b ∧
          D' = appendDataset s D) ∨
        (∃ (n : ℕ) (r : ℝ) (hr : r ∈ R) (b : Alt), UpdateFavors D n r a b ∧
          D' = updateDataset n r hr D)) := rfl
theorem stepFavors_iff_exists_basicDatasetOp (hR : IsSymmetricAroundZero R) (a : Alt)
    (D D' : Dataset Alt R) :
    StepFavors hR a D D' ↔ ∃ op : BasicDatasetOp Alt R, op.Favors a D ∧ op.apply hR D = D' := by
  constructor
  · rintro (⟨n, rfl⟩ | ⟨N, σ, rfl⟩ | ⟨s, b, hs, rfl⟩ | ⟨n, r, hr, b, hu, rfl⟩)
    · exact ⟨.exchange n, trivial, rfl⟩
    · exact ⟨.shuffle N σ, trivial, rfl⟩
    · exact ⟨.append s, ⟨b, hs⟩, rfl⟩
    · exact ⟨.update n r hr, ⟨b, hu⟩, rfl⟩
  · rintro ⟨op, hfav, rfl⟩; cases op with
    | exchange n => exact Or.inl ⟨n, rfl⟩
    | shuffle N σ => exact Or.inr (Or.inl ⟨N, σ, rfl⟩)
    | append s => rcases hfav with ⟨b, hs⟩; exact Or.inr (Or.inr (Or.inl ⟨s, b, hs, rfl⟩))
    | update n r hr =>
      rcases hfav with ⟨b, hu⟩; exact Or.inr (Or.inr (Or.inr ⟨n, r, hr, b, hu, rfl⟩))
/-- Dataset preorder `D ⪯_a D'` generated by compositions of basic operations favoring `a`. -/
def FavorsPreorder (hR : IsSymmetricAroundZero R) (a : Alt) (D D' : Dataset Alt R) : Prop :=
  Relation.ReflTransGen (StepFavors hR a) D D'
theorem favorsPreorder_def (hR : IsSymmetricAroundZero R) (a : Alt) (D D' : Dataset Alt R) :
    FavorsPreorder hR a D D' = Relation.ReflTransGen (StepFavors hR a) D D' := rfl
@[simp] theorem favorsPreorder_refl (hR : IsSymmetricAroundZero R) (a : Alt) (D : Dataset Alt R) :
    FavorsPreorder hR a D D := Relation.ReflTransGen.refl
theorem favorsPreorder_trans {hR : IsSymmetricAroundZero R} {a : Alt}
    {D₁ D₂ D₃ : Dataset Alt R} (h₁₂ : FavorsPreorder hR a D₁ D₂)
    (h₂₃ : FavorsPreorder hR a D₂ D₃) : FavorsPreorder hR a D₁ D₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃
theorem StepFavors.favorsPreorder {hR : IsSymmetricAroundZero R} {a : Alt}
    {D D' : Dataset Alt R} (h : StepFavors hR a D D') : FavorsPreorder hR a D D' :=
  Relation.ReflTransGen.single h
theorem favorsPreorder_iff_exists_datasetOp (hR : IsSymmetricAroundZero R) (a : Alt)
    (D D' : Dataset Alt R) : FavorsPreorder hR a D D' ↔
      ∃ ops : DatasetOp Alt R, DatasetOp.Favors hR a ops D ∧ DatasetOp.apply hR ops D = D' := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], trivial, rfl⟩
    | head hstep _ ih =>
      rcases (stepFavors_iff_exists_basicDatasetOp hR a _ _).mp hstep with ⟨op, hop, rfl⟩
      rcases ih with ⟨ops, hops, happly⟩; exact ⟨op :: ops, ⟨hop, hops⟩, happly⟩
  · rintro ⟨ops, hops, rfl⟩
    induction ops generalizing D with
    | nil => exact favorsPreorder_refl hR a D
    | cons op ops ih =>
      rcases hops with ⟨hop, hops⟩; exact Relation.ReflTransGen.head
        ((stepFavors_iff_exists_basicDatasetOp hR a D (op.apply hR D)).mpr ⟨op, hop, rfl⟩)
        (ih (op.apply hR D) hops)
/-- Coordinatewise score preorder `θ ≤_a θ'` comparing the score of alternative `a`. -/
def ScoreLE (a : Alt) (θ θ' : Alt → ℝ) : Prop := θ a ≤ θ' a
theorem scoreLE_def (a : Alt) (θ θ' : Alt → ℝ) : ScoreLE a θ θ' = (θ a ≤ θ' a) := rfl
@[simp, grind =] theorem scoreLE_iff {a : Alt} {θ θ' : Alt → ℝ} : ScoreLE a θ θ' ↔ θ a ≤ θ' a :=
  Iff.rfl
theorem scoreLE_refl (a : Alt) (θ : Alt → ℝ) : ScoreLE a θ θ := le_rfl
theorem scoreLE_trans {a : Alt} {θ₁ θ₂ θ₃ : Alt → ℝ} (h₁₂ : ScoreLE a θ₁ θ₂)
    (h₂₃ : ScoreLE a θ₂ θ₃) : ScoreLE a θ₁ θ₃ := le_trans h₁₂ h₂₃
/-- Monotonicity of a preference learning model `alg : Dataset Alt R → (Alt → ℝ)`. -/
def IsMonotoneModel (hR : IsSymmetricAroundZero R) (alg : Dataset Alt R → (Alt → ℝ)) : Prop :=
  ∀ (a : Alt) {D D' : Dataset Alt R}, FavorsPreorder hR a D' D → ScoreLE a (alg D') (alg D)
theorem isMonotoneModel_def (hR : IsSymmetricAroundZero R) (alg : Dataset Alt R → (Alt → ℝ)) :
    IsMonotoneModel hR alg = (∀ (a : Alt) {D D' : Dataset Alt R},
        FavorsPreorder hR a D' D → ScoreLE a (alg D') (alg D)) := rfl
theorem isMonotoneModel_iff {hR : IsSymmetricAroundZero R} {alg : Dataset Alt R → (Alt → ℝ)} :
    IsMonotoneModel hR alg ↔ ∀ (a : Alt) {D D' : Dataset Alt R},
        FavorsPreorder hR a D' D → ScoreLE a (alg D') (alg D) := Iff.rfl
/-- Single-step characterization of monotonicity at a fixed alternative `a`. -/
theorem monotoneAt_iff_step (hR : IsSymmetricAroundZero R) (alg : Dataset Alt R → (Alt → ℝ))
    (a : Alt) : (∀ {D D' : Dataset Alt R}, FavorsPreorder hR a D' D → ScoreLE a (alg D') (alg D)) ↔
      (∀ (D : Dataset Alt R) (n : ℕ), alg (exchangeSample hR n D) a = alg D a) ∧
      (∀ (D : Dataset Alt R) (N : ℕ) (σ : Equiv.Perm (Fin N)),
        alg (shuffleDataset N σ D) a = alg D a) ∧ (∀ (D : Dataset Alt R) (s : CompSample Alt R),
        (∃ b : Alt, AppendInfinitelyFavors s a b) → alg D a ≤ alg (appendDataset s D) a) ∧
      (∀ (D : Dataset Alt R) (n : ℕ) (r : ℝ) (hr : r ∈ R),
        (∃ b : Alt, UpdateFavors D n r a b) → alg D a ≤ alg (updateDataset n r hr D) a) := by
  constructor
  · intro hmono
    refine ⟨fun D n ↦ le_antisymm (hmono (StepFavors.favorsPreorder
          (Or.inl ⟨n, (exchangeSample_exchangeSample hR n D).symm⟩)))
        (hmono (StepFavors.favorsPreorder (Or.inl ⟨n, rfl⟩))), fun D N σ ↦ le_antisymm
        (hmono (StepFavors.favorsPreorder
          (Or.inr (Or.inl ⟨N, σ.symm, (shuffleDataset_symm_self N σ D).symm⟩))))
        (hmono (StepFavors.favorsPreorder (Or.inr (Or.inl ⟨N, σ, rfl⟩)))), fun D s ⟨b, hs⟩ ↦
        hmono (StepFavors.favorsPreorder (Or.inr (Or.inr (Or.inl ⟨s, b, hs, rfl⟩)))),
      fun D n r hr ⟨b, hu⟩ ↦
        hmono (StepFavors.favorsPreorder (Or.inr (Or.inr (Or.inr ⟨n, r, hr, b, hu, rfl⟩))))⟩
  · rintro ⟨hexch, hshuf, happ, hupd⟩ D D' hfav
    change alg D' a ≤ alg D a; induction hfav with
    | refl => exact le_rfl
    | @tail D₁ D₂ _ hstep ih =>
      refine le_trans ih ?_
      rcases hstep with ⟨n, rfl⟩ | ⟨N, σ, rfl⟩ | ⟨s, b, hs, rfl⟩ | ⟨n, r, hr, b, hu, rfl⟩
      · rw [hexch]
      · rw [hshuf]
      · exact happ D₁ s ⟨b, hs⟩
      · exact hupd D₁ n r hr ⟨b, hu⟩
/-- Exact single-step characterization of `IsMonotoneModel`. -/
theorem isMonotoneModel_iff_step (hR : IsSymmetricAroundZero R) (alg : Dataset Alt R → (Alt → ℝ)) :
    IsMonotoneModel hR alg ↔ (∀ (D : Dataset Alt R) (n : ℕ), alg (exchangeSample hR n D) = alg D) ∧
      (∀ (D : Dataset Alt R) (N : ℕ) (σ : Equiv.Perm (Fin N)),
        alg (shuffleDataset N σ D) = alg D) ∧
      (∀ (a : Alt) (D : Dataset Alt R) (s : CompSample Alt R),
        (∃ b : Alt, AppendInfinitelyFavors s a b) → alg D a ≤ alg (appendDataset s D) a) ∧
      (∀ (a : Alt) (D : Dataset Alt R) (n : ℕ) (r : ℝ) (hr : r ∈ R),
        (∃ b : Alt, UpdateFavors D n r a b) → alg D a ≤ alg (updateDataset n r hr D) a) := by
  constructor
  · intro h
    refine ⟨fun D n ↦ funext fun a ↦ ((monotoneAt_iff_step hR alg a).mp (h a)).1 D n,
      fun D N σ ↦ funext fun a ↦ ((monotoneAt_iff_step hR alg a).mp (h a)).2.1 D N σ,
      fun a ↦ ((monotoneAt_iff_step hR alg a).mp (h a)).2.2.1,
      fun a ↦ ((monotoneAt_iff_step hR alg a).mp (h a)).2.2.2⟩
  · rintro ⟨hexch, hshuf, happ, hupd⟩ a
    exact (monotoneAt_iff_step hR alg a).mpr
      ⟨fun D n ↦ congrFun (hexch D n) a, fun D N σ ↦ congrFun (hshuf D N σ) a, happ a, hupd a⟩
end Monotonicity

/-! ### 5. Alternative relabeling actions and Neutrality -/

section Neutrality
variable {Emb Alt : Type*} {R : Set ℝ}
/-- Relabel the alternatives of `(a, b, r)` by `τ : Equiv.Perm Alt` to `(τ a, τ b, r)`. -/
def CompSample.perm (τ : Equiv.Perm Alt) (s : CompSample Alt R) : CompSample Alt R :=
  ⟨τ s.fst, τ s.snd, s.val, by exact τ.injective.ne s.ne, by exact s.val_mem⟩
@[simp, grind =] theorem CompSample.perm_fst (τ : Equiv.Perm Alt) (s : CompSample Alt R) :
    (s.perm τ).fst = τ s.fst := rfl
@[simp, grind =] theorem CompSample.perm_snd (τ : Equiv.Perm Alt) (s : CompSample Alt R) :
    (s.perm τ).snd = τ s.snd := rfl
@[simp, grind =] theorem CompSample.perm_val (τ : Equiv.Perm Alt) (s : CompSample Alt R) :
    (s.perm τ).val = s.val := rfl
@[simp, grind =] theorem CompSample.perm_one (s : CompSample Alt R) :
    s.perm (1 : Equiv.Perm Alt) = s := by ext <;> rfl
theorem CompSample.perm_mul (τ σ : Equiv.Perm Alt) (s : CompSample Alt R) :
    s.perm (τ * σ) = (s.perm σ).perm τ := by ext <;> rfl
@[simp, grind =] theorem CompSample.perm_symm_self (τ : Equiv.Perm Alt) (s : CompSample Alt R) :
    (s.perm τ).perm τ.symm = s := by ext <;> simp
@[simp, grind =] theorem CompSample.perm_self_symm (τ : Equiv.Perm Alt) (s : CompSample Alt R) :
    (s.perm τ.symm).perm τ = s := by ext <;> simp
theorem CompSample.perm_flip (hR : IsSymmetricAroundZero R) (τ : Equiv.Perm Alt)
    (s : CompSample Alt R) : (s.flip hR).perm τ = (s.perm τ).flip hR := by ext <;> rfl
theorem CompSample.perm_withVal (τ : Equiv.Perm Alt) (r : ℝ) (hr : r ∈ R)
    (s : CompSample Alt R) : (s.withVal r hr).perm τ = (s.perm τ).withVal r hr := by ext <;> rfl
@[simp, grind =] theorem compSampleEquiv_perm_iff (τ : Equiv.Perm Alt) (s₁ s₂ : CompSample Alt R) :
    CompSampleEquiv (s₁.perm τ) (s₂.perm τ) ↔ CompSampleEquiv s₁ s₂ := by
  simp [CompSampleEquiv, τ.injective.eq_iff]
/-- Relabel all comparison samples of dataset `D` by alternative permutation `τ`. -/
def Dataset.perm (τ : Equiv.Perm Alt) (D : Dataset Alt R) : Dataset Alt R :=
  D.map (CompSample.perm τ)
theorem Dataset.perm_def (τ : Equiv.Perm Alt) (D : Dataset Alt R) :
    Dataset.perm τ D = D.map (CompSample.perm τ) := rfl
@[simp, grind =] theorem Dataset.length_perm (τ : Equiv.Perm Alt) (D : Dataset Alt R) :
    (Dataset.perm τ D).length = D.length := List.length_map _
@[simp, grind =] theorem Dataset.getElem_perm (τ : Equiv.Perm Alt) (D : Dataset Alt R) {i : ℕ}
    (hi : i < D.length) : (Dataset.perm τ D)[i]'(by simpa using hi) = D[i].perm τ :=
  List.getElem_map _
@[simp, grind =] theorem Dataset.perm_nil (τ : Equiv.Perm Alt) :
    Dataset.perm τ ([] : Dataset Alt R) = [] := rfl
@[simp, grind =] theorem Dataset.perm_cons (τ : Equiv.Perm Alt) (s : CompSample Alt R)
    (D : Dataset Alt R) : Dataset.perm τ (s :: D) = s.perm τ :: Dataset.perm τ D := rfl
@[simp, grind =] theorem Dataset.perm_one (D : Dataset Alt R) :
    Dataset.perm (1 : Equiv.Perm Alt) D = D := by
  simp [Dataset.perm, (funext CompSample.perm_one : CompSample.perm (1 : Equiv.Perm Alt) = id)]
theorem Dataset.perm_mul (τ σ : Equiv.Perm Alt) (D : Dataset Alt R) :
    Dataset.perm (τ * σ) D = Dataset.perm τ (Dataset.perm σ D) := by
  simp [Dataset.perm, List.map_map, Function.comp_def, CompSample.perm_mul]
@[simp, grind =] theorem Dataset.perm_symm_self (τ : Equiv.Perm Alt) (D : Dataset Alt R) :
    Dataset.perm τ.symm (Dataset.perm τ D) = D := by
  simp [Dataset.perm, List.map_map, Function.comp_def]
@[simp, grind =] theorem Dataset.perm_self_symm (τ : Equiv.Perm Alt) (D : Dataset Alt R) :
    Dataset.perm τ (Dataset.perm τ.symm D) = D := by
  simp [Dataset.perm, List.map_map, Function.comp_def]
theorem Dataset.perm_exchangeSample (hR : IsSymmetricAroundZero R) (τ : Equiv.Perm Alt) (n : ℕ)
    (D : Dataset Alt R) :
    Dataset.perm τ (exchangeSample hR n D) = exchangeSample hR n (Dataset.perm τ D) := by
  by_cases hn : n < D.length <;>
    simp [exchangeSample_def, Dataset.perm_def, hn, List.map_set, CompSample.perm_flip]
theorem Dataset.perm_shuffleDataset (τ : Equiv.Perm Alt) (N : ℕ) (σ : Equiv.Perm (Fin N))
    (D : Dataset Alt R) :
    Dataset.perm τ (shuffleDataset N σ D) = shuffleDataset N σ (Dataset.perm τ D) := by
  by_cases hN : N ≤ D.length
  · have hN' : N ≤ (Dataset.perm τ D).length := by simpa using hN
    apply List.ext_getElem; · simp
    intro i hi₁ hi₂; have hi : i < D.length := by simpa using hi₂
    by_cases hlt : i < N
    · rw [Dataset.getElem_perm _ _ (by simpa using lt_of_lt_of_le hlt hN),
        getElem_shuffleDataset_lt σ hN hlt, getElem_shuffleDataset_lt σ hN' hlt,
        Dataset.getElem_perm]
    · rw [Dataset.getElem_perm _ _ (by simpa using hi),
        getElem_shuffleDataset_ge σ hi (by omega),
        getElem_shuffleDataset_ge σ (by simpa using hi) (by omega), Dataset.getElem_perm]
  · rw [shuffleDataset_of_lt_length σ (by omega), shuffleDataset_of_lt_length σ (by simp; omega)]
theorem Dataset.perm_appendDataset (τ : Equiv.Perm Alt) (s : CompSample Alt R)
    (D : Dataset Alt R) :
    Dataset.perm τ (appendDataset s D) = appendDataset (s.perm τ) (Dataset.perm τ D) := by
  simp [Dataset.perm, appendDataset]
theorem Dataset.perm_updateDataset (τ : Equiv.Perm Alt) (n : ℕ) (r : ℝ) (hr : r ∈ R)
    (D : Dataset Alt R) :
    Dataset.perm τ (updateDataset n r hr D) = updateDataset n r hr (Dataset.perm τ D) := by
  by_cases hn : n < D.length <;>
    simp [updateDataset_def, Dataset.perm_def, hn, List.map_set, CompSample.perm_withVal]
@[simp, grind =] theorem appendInfinitelyFavors_perm_iff (τ : Equiv.Perm Alt)
    (s : CompSample Alt R) (a b : Alt) :
    AppendInfinitelyFavors (s.perm τ) (τ a) (τ b) ↔ AppendInfinitelyFavors s a b := by
  simp [AppendInfinitelyFavors, τ.injective.eq_iff]
@[simp, grind =] theorem updateFavors_perm_iff (τ : Equiv.Perm Alt) (D : Dataset Alt R) (n : ℕ)
    (r : ℝ) (a b : Alt) :
    UpdateFavors (Dataset.perm τ D) n r (τ a) (τ b) ↔ UpdateFavors D n r a b := by
  constructor
  · rintro ⟨hn, h⟩; have hn' : n < D.length := by simpa using hn
    rw [Dataset.getElem_perm τ D hn'] at h; exact ⟨hn', by simpa [τ.injective.eq_iff] using h⟩
  · rintro ⟨hn, h⟩; refine ⟨by simpa using hn, ?_⟩
    rw [Dataset.getElem_perm τ D hn]; simpa [τ.injective.eq_iff] using h
theorem StepFavors.perm {hR : IsSymmetricAroundZero R} (τ : Equiv.Perm Alt) {a : Alt}
    {D D' : Dataset Alt R} (h : StepFavors hR a D D') :
    StepFavors hR (τ a) (Dataset.perm τ D) (Dataset.perm τ D') := by
  rcases h with ⟨n, rfl⟩ | ⟨N, σ, rfl⟩ | ⟨s, b, hs, rfl⟩ | ⟨n, r, hr, b, hu, rfl⟩
  · exact Or.inl ⟨n, Dataset.perm_exchangeSample hR τ n D⟩
  · exact Or.inr (Or.inl ⟨N, σ, Dataset.perm_shuffleDataset τ N σ D⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨s.perm τ, τ b,
      (appendInfinitelyFavors_perm_iff τ s a b).mpr hs, Dataset.perm_appendDataset τ s D⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨n, r, hr, τ b,
      (updateFavors_perm_iff τ D n r a b).mpr hu, Dataset.perm_updateDataset τ n r hr D⟩))
@[simp, grind =] theorem stepFavors_perm_iff (hR : IsSymmetricAroundZero R) (τ : Equiv.Perm Alt)
    (a : Alt) (D D' : Dataset Alt R) :
    StepFavors hR (τ a) (Dataset.perm τ D) (Dataset.perm τ D') ↔ StepFavors hR a D D' :=
  ⟨fun h ↦ by simpa using h.perm τ.symm, StepFavors.perm τ⟩
theorem FavorsPreorder.perm {hR : IsSymmetricAroundZero R} (τ : Equiv.Perm Alt) {a : Alt}
    {D D' : Dataset Alt R} (h : FavorsPreorder hR a D D') :
    FavorsPreorder hR (τ a) (Dataset.perm τ D) (Dataset.perm τ D') := by
  induction h with
  | refl => exact favorsPreorder_refl hR (τ a) (Dataset.perm τ D)
  | tail _ hstep ih => exact favorsPreorder_trans ih (hstep.perm τ).favorsPreorder
@[simp, grind =] theorem favorsPreorder_perm_iff (hR : IsSymmetricAroundZero R)
    (τ : Equiv.Perm Alt) (a : Alt) (D' D : Dataset Alt R) :
    FavorsPreorder hR (τ a) (Dataset.perm τ D') (Dataset.perm τ D) ↔ FavorsPreorder hR a D' D :=
  ⟨fun h ↦ by simpa using h.perm τ.symm, FavorsPreorder.perm τ⟩
/-- Contravariant `(τ · θ)_a = θ (τ a)` and covariant `(τ • θ)_a = θ (τ⁻¹ a)` score actions. -/
def permScore (τ : Equiv.Perm Alt) (θ : Alt → ℝ) : Alt → ℝ := fun a ↦ θ (τ a)
@[simp, grind =] theorem permScore_apply (τ : Equiv.Perm Alt) (θ : Alt → ℝ) (a : Alt) :
    permScore τ θ a = θ (τ a) := rfl
@[simp, grind =] theorem permScore_one (θ : Alt → ℝ) : permScore (1 : Equiv.Perm Alt) θ = θ := rfl
theorem permScore_mul (τ σ : Equiv.Perm Alt) (θ : Alt → ℝ) :
    permScore (τ * σ) θ = permScore σ (permScore τ θ) := rfl
@[simp, grind =] theorem permScore_symm_self (τ : Equiv.Perm Alt) (θ : Alt → ℝ) :
    permScore τ.symm (permScore τ θ) = θ := by ext a; simp
@[simp, grind =] theorem permScore_self_symm (τ : Equiv.Perm Alt) (θ : Alt → ℝ) :
    permScore τ (permScore τ.symm θ) = θ := by ext a; simp
/-- Covariant left-action pushforward `(τ • θ)_a = θ (τ⁻¹ a)` on score vectors. -/
def pushScore (τ : Equiv.Perm Alt) (θ : Alt → ℝ) : Alt → ℝ := fun a ↦ θ (τ.symm a)
@[simp, grind =] theorem pushScore_apply (τ : Equiv.Perm Alt) (θ : Alt → ℝ) (a : Alt) :
    pushScore τ θ a = θ (τ.symm a) := rfl
@[grind =] theorem pushScore_apply_perm (τ : Equiv.Perm Alt) (θ : Alt → ℝ) (a : Alt) :
    pushScore τ θ (τ a) = θ a := by simp
theorem pushScore_eq_permScore_symm (τ : Equiv.Perm Alt) (θ : Alt → ℝ) :
    pushScore τ θ = permScore τ.symm θ := rfl
@[simp, grind =] theorem pushScore_one (θ : Alt → ℝ) : pushScore (1 : Equiv.Perm Alt) θ = θ := rfl
theorem pushScore_mul (τ σ : Equiv.Perm Alt) (θ : Alt → ℝ) :
    pushScore (τ * σ) θ = pushScore τ (pushScore σ θ) := by ext a; simp [Equiv.Perm.mul_def]
/-- Neutrality of `alg`: `alg (Dataset.perm τ D) (τ a) = alg D a` for every permutation `τ`. -/
def IsNeutralModel (alg : Dataset Alt R → (Alt → ℝ)) : Prop :=
  ∀ (τ : Equiv.Perm Alt) (D : Dataset Alt R) (a : Alt), alg (Dataset.perm τ D) (τ a) = alg D a
theorem isNeutralModel_def (alg : Dataset Alt R → (Alt → ℝ)) : IsNeutralModel alg =
      (∀ (τ : Equiv.Perm Alt) (D : Dataset Alt R) (a : Alt),
        alg (Dataset.perm τ D) (τ a) = alg D a) := rfl
theorem isNeutralModel_iff_pushScore {alg : Dataset Alt R → (Alt → ℝ)} : IsNeutralModel alg ↔
      ∀ (τ : Equiv.Perm Alt) (D : Dataset Alt R), alg (Dataset.perm τ D) = pushScore τ (alg D) :=
  ⟨fun h τ D ↦ funext fun b ↦ by simpa using h τ D (τ.symm b),
    fun h τ D a ↦ by rw [h τ D, pushScore_apply_perm]⟩
theorem isNeutralModel_iff_permScore {alg : Dataset Alt R → (Alt → ℝ)} : IsNeutralModel alg ↔
      ∀ (τ : Equiv.Perm Alt) (D : Dataset Alt R),
        permScore τ (alg (Dataset.perm τ D)) = alg D := by
  simp [IsNeutralModel, funext_iff, permScore]
/-- For a neutral model, monotonicity at a single alternative `a₀` implies `IsMonotoneModel`. -/
theorem isMonotoneModel_of_neutral_of_single (hR : IsSymmetricAroundZero R)
    {alg : Dataset Alt R → (Alt → ℝ)} (hneut : IsNeutralModel alg) (a₀ : Alt)
    (ha₀ : ∀ {D D' : Dataset Alt R}, FavorsPreorder hR a₀ D' D → ScoreLE a₀ (alg D') (alg D)) :
    IsMonotoneModel hR alg := by intro a D D' hfav; classical
  let τ : Equiv.Perm Alt := Equiv.swap a a₀
  have hfav₀ : FavorsPreorder hR a₀ (Dataset.perm τ D') (Dataset.perm τ D) := by
    have hswap : τ a = a₀ := Equiv.swap_apply_left a a₀
    rw [← hswap]; exact (favorsPreorder_perm_iff hR τ a D' D).mpr hfav
  have hle : alg (Dataset.perm τ D') (τ a) ≤ alg (Dataset.perm τ D) (τ a) := by
    simpa [ScoreLE, τ, Equiv.swap_apply_left] using ha₀ hfav₀
  rw [hneut τ D' a, hneut τ D a] at hle; exact hle
/-- Contravariant reindexing `(τ · x)_{d, a} = x_{d, τ a}` on alternative embeddings. -/
def permEmbedding (τ : Equiv.Perm Alt) (x : Matrix Emb Alt ℝ) : Matrix Emb Alt ℝ :=
  x.submatrix id τ
@[simp, grind =] theorem permEmbedding_apply (τ : Equiv.Perm Alt) (x : Matrix Emb Alt ℝ)
    (d : Emb) (a : Alt) : permEmbedding τ x d a = x d (τ a) := rfl
@[simp, grind =] theorem permEmbedding_one (x : Matrix Emb Alt ℝ) :
    permEmbedding (1 : Equiv.Perm Alt) x = x := rfl
theorem permEmbedding_mul (τ σ : Equiv.Perm Alt) (x : Matrix Emb Alt ℝ) :
    permEmbedding (τ * σ) x = permEmbedding σ (permEmbedding τ x) := rfl
/-- Covariant pushforward `(τ • x)_{d, a} = x_{d, τ⁻¹ a}` on alternative embeddings. -/
def pushEmbedding (τ : Equiv.Perm Alt) (x : Matrix Emb Alt ℝ) : Matrix Emb Alt ℝ :=
  x.submatrix id τ.symm
@[simp, grind =] theorem pushEmbedding_apply (τ : Equiv.Perm Alt) (x : Matrix Emb Alt ℝ)
    (d : Emb) (a : Alt) : pushEmbedding τ x d a = x d (τ.symm a) := rfl
@[grind =] theorem pushEmbedding_apply_perm (τ : Equiv.Perm Alt) (x : Matrix Emb Alt ℝ)
    (d : Emb) (a : Alt) : pushEmbedding τ x d (τ a) = x d a := by simp
theorem pushEmbedding_eq_permEmbedding_symm (τ : Equiv.Perm Alt) (x : Matrix Emb Alt ℝ) :
    pushEmbedding τ x = permEmbedding τ.symm x := rfl
@[simp, grind =] theorem pushEmbedding_one (x : Matrix Emb Alt ℝ) :
    pushEmbedding (1 : Equiv.Perm Alt) x = x := rfl
theorem pushEmbedding_mul (τ σ : Equiv.Perm Alt) (x : Matrix Emb Alt ℝ) :
    pushEmbedding (τ * σ) x = pushEmbedding τ (pushEmbedding σ x) := by
  ext d a; simp [Equiv.Perm.mul_def]
@[grind =] theorem pushEmbedding_sub_perm (τ : Equiv.Perm Alt) (x : Matrix Emb Alt ℝ)
    (s : CompSample Alt R) (d : Emb) :
    pushEmbedding τ x d (s.perm τ).fst - pushEmbedding τ x d (s.perm τ).snd =
      x d s.fst - x d s.snd := by simp
/-- Contravariant reindexing `(τ · L)_{a, b} = L_{τ a, τ b}` on `Alt × Alt` matrices. -/
def permLaplacian (τ : Equiv.Perm Alt) (L : Matrix Alt Alt ℝ) : Matrix Alt Alt ℝ := L.submatrix τ τ
@[simp, grind =] theorem permLaplacian_apply (τ : Equiv.Perm Alt) (L : Matrix Alt Alt ℝ)
    (a b : Alt) : permLaplacian τ L a b = L (τ a) (τ b) := rfl
@[simp, grind =] theorem permLaplacian_one (L : Matrix Alt Alt ℝ) :
    permLaplacian (1 : Equiv.Perm Alt) L = L := rfl
theorem permLaplacian_mul (τ σ : Equiv.Perm Alt) (L : Matrix Alt Alt ℝ) :
    permLaplacian (τ * σ) L = permLaplacian σ (permLaplacian τ L) := rfl
/-- Covariant pushforward `(τ • L)_{a, b} = L_{τ⁻¹ a, τ⁻¹ b}` on `Alt × Alt` matrices. -/
def pushLaplacian (τ : Equiv.Perm Alt) (L : Matrix Alt Alt ℝ) : Matrix Alt Alt ℝ :=
  L.submatrix τ.symm τ.symm
@[simp, grind =] theorem pushLaplacian_apply (τ : Equiv.Perm Alt) (L : Matrix Alt Alt ℝ)
    (a b : Alt) : pushLaplacian τ L a b = L (τ.symm a) (τ.symm b) := rfl
@[grind =] theorem pushLaplacian_apply_perm (τ : Equiv.Perm Alt) (L : Matrix Alt Alt ℝ)
    (a b : Alt) : pushLaplacian τ L (τ a) (τ b) = L a b := by simp
theorem pushLaplacian_eq_permLaplacian_symm (τ : Equiv.Perm Alt) (L : Matrix Alt Alt ℝ) :
    pushLaplacian τ L = permLaplacian τ.symm L := rfl
@[simp, grind =] theorem pushLaplacian_one (L : Matrix Alt Alt ℝ) :
    pushLaplacian (1 : Equiv.Perm Alt) L = L := rfl
theorem pushLaplacian_mul (τ σ : Equiv.Perm Alt) (L : Matrix Alt Alt ℝ) :
    pushLaplacian (τ * σ) L = pushLaplacian τ (pushLaplacian σ L) := by
  ext a b; simp [Equiv.Perm.mul_def]
theorem sum_permEmbedding_permLaplacian [Fintype Alt] (τ : Equiv.Perm Alt) (x : Matrix Emb Alt ℝ)
    (L : Matrix Alt Alt ℝ) (F : (Emb → ℝ) → ℝ → (Emb → ℝ) → ℝ) : (∑ a : Alt, ∑ b : Alt,
      F (fun d ↦ permEmbedding τ x d a) (permLaplacian τ L a b) (fun d ↦ permEmbedding τ x d b)) =
      ∑ a : Alt, ∑ b : Alt, F (fun d ↦ x d a) (L a b) (fun d ↦ x d b) :=
  (Finset.sum_congr rfl fun a _ ↦
    Equiv.sum_comp τ (fun b ↦ F (fun d ↦ x d (τ a)) (L (τ a) b) (fun d ↦ x d b))).trans
    (Equiv.sum_comp τ (fun a ↦ ∑ b : Alt, F (fun d ↦ x d a) (L a b) (fun d ↦ x d b)))
theorem sum_pushEmbedding_pushLaplacian [Fintype Alt] (τ : Equiv.Perm Alt) (x : Matrix Emb Alt ℝ)
    (L : Matrix Alt Alt ℝ) (F : (Emb → ℝ) → ℝ → (Emb → ℝ) → ℝ) : (∑ a : Alt, ∑ b : Alt,
      F (fun d ↦ pushEmbedding τ x d a) (pushLaplacian τ L a b) (fun d ↦ pushEmbedding τ x d b)) =
      ∑ a : Alt, ∑ b : Alt, F (fun d ↦ x d a) (L a b) (fun d ↦ x d b) :=
  sum_permEmbedding_permLaplacian τ.symm x L F
end Neutrality

/-! ### 6. Non-vacuity checks on `Fin 3` and `Set.Icc (-1) 1` -/

/-- The 3-cycle `0 ↦ 1 ↦ 2 ↦ 0` on `Fin 3`. -/
def threeCycleFin3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
/-- Sample `(0, 1, 0)` in `CompSample (Fin 3) (Set.Icc (-1) 1)`. -/
def sampleFin3Zero : CompSample (Fin 3) (Set.Icc (-1 : ℝ) 1) := ⟨0, 1, 0, by decide, by norm_num⟩
/-- Maximum-favoring sample `(0, 2, 1)` in `CompSample (Fin 3) (Set.Icc (-1) 1)`. -/
def sampleFin3Max : CompSample (Fin 3) (Set.Icc (-1 : ℝ) 1) := ⟨0, 2, 1, by decide, by norm_num⟩

/-- `sampleFin3Max` infinitely favors `0` over `2` on `Set.Icc (-1) 1`. -/
theorem appendInfinitelyFavors_sampleFin3Max :
    AppendInfinitelyFavors sampleFin3Max (0 : Fin 3) (2 : Fin 3) :=
  ⟨by decide, 1, isMaxInSet_Icc (by norm_num), Or.inl ⟨rfl, rfl, rfl⟩⟩

/-- Updating `sampleFin3Zero` from `0` to `1 / 2` favors `0` over `1`. -/
theorem updateFavors_sampleFin3Zero :
    UpdateFavors [sampleFin3Zero] 0 (1 / 2 : ℝ) (0 : Fin 3) (1 : Fin 3) :=
  ⟨by simp, Or.inl ⟨rfl, rfl, by change (0 : ℝ) ≤ 1 / 2; norm_num⟩⟩

/-- Multi-step `FavorsPreorder` witness on `Fin 3` and `Set.Icc (-1) 1` combining all four basic
operations. -/
theorem favorsPreorder_fin3_witness : let hR := isSymmetricAroundZero_Icc_neg_one_one
    let hr : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    let D₀ : Dataset (Fin 3) (Set.Icc (-1 : ℝ) 1) := [sampleFin3Zero]
    let D₁ := updateDataset 0 (1 / 2) hr D₀; let D₂ := appendDataset sampleFin3Max D₁
    let D₃ := exchangeSample hR 0 D₂
    let D₄ := shuffleDataset 2 (Equiv.swap (0 : Fin 2) (1 : Fin 2)) D₃
    FavorsPreorder hR (0 : Fin 3) D₀ D₄ := by
  intro hR hr D₀ D₁ D₂ D₃ D₄
  exact favorsPreorder_trans (StepFavors.favorsPreorder
      (Or.inr (Or.inr (Or.inr ⟨0, 1 / 2, hr, 1, updateFavors_sampleFin3Zero, rfl⟩))))
    (favorsPreorder_trans (StepFavors.favorsPreorder
        (Or.inr (Or.inr (Or.inl ⟨sampleFin3Max, 2, appendInfinitelyFavors_sampleFin3Max, rfl⟩))))
      (favorsPreorder_trans (StepFavors.favorsPreorder (Or.inl ⟨0, rfl⟩))
        (StepFavors.favorsPreorder (Or.inr (Or.inl ⟨2, Equiv.swap 0 1, rfl⟩)))))

/-- On `threeCycleFin3`, contravariant `permEmbedding` evaluates at `τ (τ 0) = 2 ≠ 0` on the
relabeled sample `sampleFin3Max.perm threeCycleFin3`, while `pushEmbedding` recovers `0`. -/
theorem permEmbedding_ne_on_threeCycleFin3 : let x : Matrix Unit (Fin 3) ℝ := fun _ i ↦ (i.1 : ℝ)
    permEmbedding threeCycleFin3 x () (sampleFin3Max.perm threeCycleFin3).fst ≠
      x () sampleFin3Max.fst ∧
    pushEmbedding threeCycleFin3 x () (sampleFin3Max.perm threeCycleFin3).fst =
      x () sampleFin3Max.fst := by
  intro x; refine ⟨?_, pushEmbedding_apply_perm threeCycleFin3 x () sampleFin3Max.fst⟩
  have hτ0 : threeCycleFin3 0 = 1 := by decide
  have hτ1 : threeCycleFin3 1 = 2 := by decide
  change ((threeCycleFin3 (threeCycleFin3 0)).1 : ℝ) ≠ (0 : Fin 3).1
  rw [hτ0, hτ1]; norm_num

end Papers.arxiv_2506_08616

end
