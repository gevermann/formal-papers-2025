module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Rishikesh Gajjala,
   Kuldeep S. Meel, "CNFs and DNFs with Exactly $k$ Solutions", arXiv:2506.07268,
   https://arxiv.org/abs/2506.07268, DOI: https://doi.org/10.4230/LIPIcs.SAT.2025.9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.SequentialCounter
public import PaperLib.Combinatorics.BooleanFunction.DNFFormula
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log

import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Pairing

/-!
# Core Definitions for CNFs and DNFs with Exactly $k$ Solutions

This module defines the fundamental combinatorial and Boolean-formula quantities studied in
Chandran, Gajjala, and Meel (`arXiv:2506.07268`):

1. **CNF formulas and solution counts**: reusing `BooleanFunction.CNF` and `BooleanFunction.evalCNF`
   from `PaperLib.Combinatorics.BooleanFunction.SequentialCounter` (complementary to
   `BooleanFunction.DNFFormula`), solution counts `satCountDNF` and `satCountCNF`, and the minimum
   formula size functions `betaDNF` and `beta` ($\beta(k)$).
2. **Block binary representation and block count**: `Papers.arxiv_2506_07268.blockCount`
   ($bl(k)$), the run-length block binary representation `BlockRun`, and existence and uniqueness
   of valid block binary representations.
3. **Set-system ideals and minimum generator count**: `Papers.arxiv_2506_07268.idealGen`
   ($\mathbf{ID}(\mathcal{S}) = \bigcup_{S \in \mathcal{S}} 2^S$), the minimum generator count
   `alpha` ($\alpha(k)$), and `BetaPolyLogBlockConjecture`.

## Main declarations

- `Papers.arxiv_2506_07268.satCountDNF`, `Papers.arxiv_2506_07268.satCountCNF`,
  `Papers.arxiv_2506_07268.betaDNF`, `Papers.arxiv_2506_07268.beta`: model counts and
  $\beta(k)$ over `BooleanFunction.DNFFormula` and `BooleanFunction.CNF`.
- `Papers.arxiv_2506_07268.blockCount`, `Papers.arxiv_2506_07268.BlockRun`,
  `Papers.arxiv_2506_07268.IsValidBlockRepr`,
  `Papers.arxiv_2506_07268.validBlockRepr_unique`: block binary representation and $bl(k)$.
- `Papers.arxiv_2506_07268.idealGen`, `Papers.arxiv_2506_07268.alpha`,
  `Papers.arxiv_2506_07268.BetaPolyLogBlockConjecture`: set-system ideals, $\alpha(k)$, and the
  polynomial-in-$\log(bl(k)+1)$ upper-bound conjecture.

## Source correspondence

- Section 1, Definition 1.1: `satCountDNF`, `satCountCNF`, `betaDNF`,
  `beta` (with `BooleanFunction.CNF` and `BooleanFunction.evalCNF`).
- Section 1, Definition 1.2: `blockCount`, `BlockRun`,
  `evalBlockRuns`, `IsValidBlockRepr`, `exists_validBlockRepr`, `validBlockRepr_unique`.
- Section 1, Conjecture 1.4: `BetaPolyLogBlockConjecture`.
- Section 2.2, Definitions 2.2 and 2.3: `idealGen`, `alpha`,
  `alpha_le_self`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_07268

open BooleanFunction

/-! ### CNF Formulas, Solution Counts, and $\beta(k)$ -/

section Formulas

/-- The number of satisfying assignments $|Sol(D)|$ of a DNF formula $D$ over $n$ variables. -/
noncomputable def satCountDNF {n : ℕ} (D : DNFFormula n) : ℕ :=
  (Finset.univ.filter fun z : Fin n → Bool ↦ D.eval z = true).card

/-- Definitional unfolding of `satCountDNF`. -/
lemma satCountDNF_def {n : ℕ} (D : DNFFormula n) :
    satCountDNF D = (Finset.univ.filter fun z : Fin n → Bool ↦ D.eval z = true).card :=
  rfl

/-- The number of satisfying assignments $|Sol(C)|$ of a CNF formula $C$ over $n$ variables. -/
noncomputable def satCountCNF {n : ℕ} (C : CNF n) : ℕ :=
  (Finset.univ.filter fun z : Fin n → Bool ↦ evalCNF C z = true).card

/-- Definitional unfolding of `satCountCNF`. -/
lemma satCountCNF_def {n : ℕ} (C : CNF n) :
    satCountCNF C = (Finset.univ.filter fun z : Fin n → Bool ↦ evalCNF C z = true).card :=
  rfl

/-- The minimum number of terms needed to construct a DNF formula with exactly $k$ satisfying
assignments. -/
noncomputable def betaDNF (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ (n : ℕ) (D : DNFFormula n), satCountDNF D = k ∧ D.size = m}

/-- Definitional unfolding of `betaDNF`. -/
lemma betaDNF_def (k : ℕ) :
    betaDNF k = sInf {m : ℕ | ∃ (n : ℕ) (D : DNFFormula n), satCountDNF D = k ∧ D.size = m} :=
  rfl

/-- The minimum number of terms or clauses needed to generate a DNF or non-empty CNF with
exactly $k$ satisfying assignments, denoted $\beta(k)$. -/
noncomputable def beta (k : ℕ) : ℕ :=
  sInf ({m : ℕ | ∃ (n : ℕ) (D : DNFFormula n), satCountDNF D = k ∧ D.size = m} ∪
    {m : ℕ | ∃ (n : ℕ) (C : CNF n), 1 ≤ C.length ∧ satCountCNF C = k ∧ C.length = m})

/-- Definitional unfolding of `beta`. -/
lemma beta_def (k : ℕ) :
    beta k =
      sInf ({m : ℕ | ∃ (n : ℕ) (D : DNFFormula n), satCountDNF D = k ∧ D.size = m} ∪
        {m : ℕ | ∃ (n : ℕ) (C : CNF n), 1 ≤ C.length ∧ satCountCNF C = k ∧ C.length = m}) :=
  rfl

/-- The empty DNF over $0$ variables has $0$ satisfying assignments and size $0$. -/
@[simp]
lemma betaDNF_zero : betaDNF 0 = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨0, ⟨[]⟩, by simp [satCountDNF], rfl⟩)

/-- At $k = 0$, $\beta(0) = 0$. -/
@[simp]
lemma beta_zero : beta 0 = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (Or.inl ⟨0, ⟨[]⟩, by simp [satCountDNF], rfl⟩))

/-- Any DNF formula with $k$ satisfying assignments yields an upper bound
$\beta(k) \le D.\mathrm{size}$. -/
lemma beta_le_of_dnf {n : ℕ} (D : DNFFormula n) : beta (satCountDNF D) ≤ D.size :=
  Nat.sInf_le (Or.inl ⟨n, D, rfl, rfl⟩)

/-- Any non-empty CNF formula with $k$ satisfying assignments yields
$\beta(k) \le C.\mathrm{length}$. -/
lemma beta_le_of_cnf {n : ℕ} (C : CNF n) (hC : 1 ≤ C.length) :
    beta (satCountCNF C) ≤ C.length :=
  Nat.sInf_le (Or.inr ⟨n, C, hC, rfl, rfl⟩)

/-- Every DNF upper bound dominates $\beta(k)$ whenever a DNF with $k$ solutions exists. -/
lemma beta_le_betaDNF_of_nonempty {k : ℕ}
    (hne : {m : ℕ | ∃ (n : ℕ) (D : DNFFormula n), satCountDNF D = k ∧ D.size = m}.Nonempty) :
    beta k ≤ betaDNF k :=
  csInf_le_csInf (OrderBot.bddBelow _) hne Set.subset_union_left

end Formulas

/-! ### Block Binary Representation and Block Count $bl(k)$ -/

section BlockCount

/-- The block count $bl(k)$ of a natural number $k$, counting the number of maximal contiguous
blocks of `1`s in the binary representation of $k$ (with $bl(0) = 0$). -/
def blockCount : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if (n + 1) % 2 = 0 then
      blockCount ((n + 1) / 2)
    else
      blockCount ((n + 1) / 2) + if ((n + 1) / 2) % 2 = 0 then 1 else 0
termination_by k => k

/-- At $k = 0$, $bl(0) = 0$. -/
@[simp, grind =]
lemma blockCount_zero : blockCount 0 = 0 := by
  simp [blockCount]

/-- Appending a trailing zero bit preserves the block count: $bl(2m) = bl(m)$. -/
@[simp]
lemma blockCount_two_mul (m : ℕ) : blockCount (2 * m) = blockCount m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, blockCount]
    split <;> [congr 1; skip] <;> omega

/-- Shifting by $t$ binary places preserves the block count: $bl(2^t \cdot m) = bl(m)$. -/
@[simp]
lemma blockCount_two_pow_mul (t m : ℕ) : blockCount (2 ^ t * m) = blockCount m := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ', mul_assoc, blockCount_two_mul, ih]

/-- Appending a `1` bit to $2m$ increments $bl(m)$ when $m$ is even and preserves $bl(m)$ when
$m$ is odd. -/
lemma blockCount_two_mul_add_one (m : ℕ) :
    blockCount (2 * m + 1) = blockCount m + if m % 2 = 0 then 1 else 0 := by
  rw [blockCount]
  split <;> [omega; rw [show (2 * m + 1) / 2 = m by omega]]

/-- At $k = 1$, $bl(1) = 1$. -/
@[simp, grind =]
lemma blockCount_one : blockCount 1 = 1 := by
  simpa using blockCount_two_mul_add_one 0

/-- Every power of two has block count $1$: $bl(2^t) = 1$. -/
@[simp]
lemma blockCount_two_pow (t : ℕ) : blockCount (2 ^ t) = 1 := by
  simpa using blockCount_two_pow_mul t 1

/-- Every Mersenne number $2^q - 1$ with $q \ge 1$ has block count $1$. -/
lemma blockCount_two_pow_sub_one {q : ℕ} (hq : 1 ≤ q) : blockCount (2 ^ q - 1) = 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
  clear hq
  induction r with
  | zero => simp
  | succ r ih =>
    have h2 : 2 ^ (1 + (r + 1)) = 2 * 2 ^ (1 + r) := by rw [← add_assoc, pow_succ']
    have h2' : 2 ^ (1 + r) = 2 * 2 ^ r := by rw [add_comm 1 r, pow_succ']
    have hpos : 1 ≤ 2 ^ (1 + r) := Nat.one_le_two_pow
    have hpos' : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    rw [show 2 ^ (1 + (r + 1)) - 1 = 2 * (2 ^ (1 + r) - 1) + 1 by omega,
      blockCount_two_mul_add_one, ih, show (2 ^ (1 + r) - 1) % 2 = 1 by omega]
    simp

/-- Concatenating a block $\mathbf{1}_q \mathbf{0}_l$ ($q \ge 1$) to the right of
$m \cdot 2^{q + l}$ where $m$ is even increments the block count of $m$ by $1$:
$bl(m \cdot 2^{q+l} + (2^q - 1) \cdot 2^l) = bl(m) + 1$. -/
lemma blockCount_append_block (m q l : ℕ) (hq : 1 ≤ q) (hm : m % 2 = 0) :
    blockCount (m * 2 ^ (q + l) + (2 ^ q - 1) * 2 ^ l) = blockCount m + 1 := by
  have hfactor : m * 2 ^ (q + l) + (2 ^ q - 1) * 2 ^ l = 2 ^ l * (m * 2 ^ q + (2 ^ q - 1)) := by
    rw [pow_add]; ring
  rw [hfactor, blockCount_two_pow_mul]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
  clear hq hfactor l
  induction r generalizing m with
  | zero =>
    rw [show m * 2 ^ 1 + (2 ^ 1 - 1) = 2 * m + 1 by omega, blockCount_two_mul_add_one]
    simp [hm]
  | succ r ih =>
    have h2 : 2 ^ (1 + (r + 1)) = 2 * 2 ^ (1 + r) := by rw [← add_assoc, pow_succ']
    have h2' : 2 ^ (1 + r) = 2 * 2 ^ r := by rw [add_comm 1 r, pow_succ']
    have hpos : 1 ≤ 2 ^ (1 + r) := Nat.one_le_two_pow
    have hpos' : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hm1 : m * 2 ^ (1 + (r + 1)) = 2 * (m * 2 ^ (1 + r)) := by rw [h2]; ring
    have hm2 : m * 2 ^ (1 + r) = 2 * (m * 2 ^ r) := by rw [h2']; ring
    rw [show m * 2 ^ (1 + (r + 1)) + (2 ^ (1 + (r + 1)) - 1) =
        2 * (m * 2 ^ (1 + r) + (2 ^ (1 + r) - 1)) + 1 by omega,
      blockCount_two_mul_add_one, ih m hm]
    split_ifs <;> omega

/-- A single block of run-length binary representation $\mathbf{1}_q \mathbf{0}_l$, storing the
run length $q$ of ones and the run length $l$ of trailing zeros. -/
structure BlockRun where
  /-- Length of the contiguous run of `1` bits. -/
  ones : ℕ
  /-- Length of the contiguous run of `0` bits following the `1` bits. -/
  zeros : ℕ
  deriving DecidableEq

/-- Evaluates a list of `(ones, zeros)` blocks from least significant to most significant into a
natural number. -/
def evalBlockRuns : List BlockRun → ℕ
  | [] => 0
  | r :: rs => evalBlockRuns rs * 2 ^ (r.ones + r.zeros) + (2 ^ r.ones - 1) * 2 ^ r.zeros

/-- Validity predicate for a least-significant-first list of `BlockRun`s representing a positive
integer: every block has `ones ≥ 1`, and every block after the lowest has `zeros ≥ 1`. -/
def IsValidBlockRepr : List BlockRun → Prop
  | [] => False
  | [r] => 1 ≤ r.ones
  | r :: r' :: rs => 1 ≤ r.ones ∧ 1 ≤ r'.zeros ∧ IsValidBlockRepr (r' :: rs)

@[simp]
lemma evalBlockRuns_nil : evalBlockRuns [] = 0 := rfl

@[simp]
lemma evalBlockRuns_cons (r : BlockRun) (rs : List BlockRun) :
    evalBlockRuns (r :: rs) =
      evalBlockRuns rs * 2 ^ (r.ones + r.zeros) + (2 ^ r.ones - 1) * 2 ^ r.zeros :=
  rfl

@[simp]
lemma isValidBlockRepr_nil : IsValidBlockRepr [] ↔ False := Iff.rfl

@[simp]
lemma isValidBlockRepr_singleton (r : BlockRun) : IsValidBlockRepr [r] ↔ 1 ≤ r.ones := Iff.rfl

@[simp]
lemma isValidBlockRepr_cons_cons (r r' : BlockRun) (rs : List BlockRun) :
    IsValidBlockRepr (r :: r' :: rs) ↔ 1 ≤ r.ones ∧ 1 ≤ r'.zeros ∧ IsValidBlockRepr (r' :: rs) :=
  Iff.rfl

end BlockCount

/-! ### Ideals of Set Systems, $\alpha(k)$, and Open Conjecture -/

section Ideals

/-- The order ideal $\mathbf{ID}(\mathcal{S}) = \bigcup_{S \in \mathcal{S}} 2^S$ generated by a
finite family $\mathcal{S}$ of finite sets. -/
def idealGen {α : Type*} [DecidableEq α] (𝒮 : Finset (Finset α)) : Finset (Finset α) :=
  𝒮.biUnion Finset.powerset

/-- Definitional unfolding of `idealGen`. -/
lemma idealGen_def {α : Type*} [DecidableEq α] (𝒮 : Finset (Finset α)) :
    idealGen 𝒮 = 𝒮.biUnion Finset.powerset :=
  rfl

/-- A finite set $T$ lies in $\mathbf{ID}(\mathcal{S})$ iff $T \subseteq S$ for some $S \in
\mathcal{S}$. -/
@[simp, grind =]
lemma mem_idealGen_iff {α : Type*} [DecidableEq α] {𝒮 : Finset (Finset α)} {T : Finset α} :
    T ∈ idealGen 𝒮 ↔ ∃ S ∈ 𝒮, T ⊆ S := by
  simp [idealGen_def]

/-- The ideal generated by the empty family is empty. -/
@[simp]
lemma idealGen_empty {α : Type*} [DecidableEq α] :
    idealGen (∅ : Finset (Finset α)) = ∅ := by
  simp [idealGen_def]

/-- The ideal generated by a singleton $\{S\}$ is $2^S$. -/
@[simp]
lemma idealGen_singleton {α : Type*} [DecidableEq α] (S : Finset α) :
    idealGen ({S} : Finset (Finset α)) = S.powerset := by
  simp [idealGen_def]

/-- The ideal generated by $\mathcal{S} \cup \mathcal{T}$ is the union of the generated ideals. -/
lemma idealGen_union {α : Type*} [DecidableEq α] (𝒮 𝒯 : Finset (Finset α)) :
    idealGen (𝒮 ∪ 𝒯) = idealGen 𝒮 ∪ idealGen 𝒯 := by
  ext T; simp only [mem_idealGen_iff, Finset.mem_union]; aesop

/-- The minimum cardinality $|\mathcal{S}|$ of a finite set family $\mathcal{S}$ whose generated
ideal $\mathbf{ID}(\mathcal{S})$ has cardinality $k$, denoted $\alpha(k)$. -/
noncomputable def alpha (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ 𝒮 : Finset (Finset ℕ), (idealGen 𝒮).card = k ∧ 𝒮.card = m}

/-- Definitional unfolding of `alpha`. -/
lemma alpha_def (k : ℕ) :
    alpha k = sInf {m : ℕ | ∃ 𝒮 : Finset (Finset ℕ), (idealGen 𝒮).card = k ∧ 𝒮.card = m} :=
  rfl

/-- Any finite family $\mathcal{S}$ over an arbitrary `DecidableEq` ground type whose generated
ideal has cardinality $k$ witnesses $\alpha(k) \le |\mathcal{S}|$. -/
lemma alpha_le_of_family {α : Type*} [DecidableEq α] (𝒮 : Finset (Finset α)) :
    alpha (idealGen 𝒮).card ≤ 𝒮.card := by
  classical
  let ground : Finset α := 𝒮.biUnion id
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ground
  let toNat : α → ℕ := fun a ↦ if ha : a ∈ ground then (e ⟨a, ha⟩).1 else 0
  have hinj : Set.InjOn toNat (ground : Set α) := by
    intro a ha b hb hab
    simp only [toNat, Finset.mem_coe.mp ha, Finset.mem_coe.mp hb, ↓reduceDIte,
      Fin.val_eq_val] at hab
    exact Subtype.ext_iff.mp (e.injective hab)
  let 𝒮' : Finset (Finset ℕ) := 𝒮.image (fun S ↦ S.image toNat)
  have hsub : ∀ S ∈ 𝒮, (S : Set α) ⊆ (ground : Set α) :=
    fun S hS _ ha ↦ Finset.mem_biUnion.mpr ⟨S, hS, ha⟩
  have hbij : (idealGen 𝒮).card = (idealGen 𝒮').card := by
    refine Finset.card_bij (fun (T : Finset α) _ ↦ T.image toNat) ?_ ?_ ?_
    · intro T hT
      rcases mem_idealGen_iff.mp hT with ⟨S, hS, hTS⟩
      exact mem_idealGen_iff.mpr ⟨S.image toNat, Finset.mem_image_of_mem _ hS,
        Finset.image_subset_image hTS⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      rcases mem_idealGen_iff.mp hT₁ with ⟨S₁, hS₁, hTS₁⟩
      rcases mem_idealGen_iff.mp hT₂ with ⟨S₂, hS₂, hTS₂⟩
      have h1 : (T₁ : Set α) ⊆ (ground : Set α) := Set.Subset.trans hTS₁ (hsub S₁ hS₁)
      have h2 : (T₂ : Set α) ⊆ (ground : Set α) := Set.Subset.trans hTS₂ (hsub S₂ hS₂)
      ext x; constructor
      · intro hx
        rcases Finset.mem_image.mp (heq ▸ Finset.mem_image_of_mem toNat hx) with ⟨y, hy, hyx⟩
        exact hinj (h2 hy) (h1 hx) hyx ▸ hy
      · intro hx
        rcases Finset.mem_image.mp (heq.symm ▸ Finset.mem_image_of_mem toNat hx) with ⟨y, hy, hyx⟩
        exact hinj (h1 hy) (h2 hx) hyx ▸ hy
    · intro U hU
      rcases mem_idealGen_iff.mp hU with ⟨S', hS', hUS'⟩
      rcases Finset.mem_image.mp hS' with ⟨S, hS, rfl⟩
      refine ⟨S.filter (fun a ↦ toNat a ∈ U),
        mem_idealGen_iff.mpr ⟨S, hS, Finset.filter_subset _ _⟩, ?_⟩
      ext y; simp only [Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, ⟨_, h⟩, e⟩ ↦ e ▸ h, fun hy ↦
        let ⟨a, ha, e⟩ := Finset.mem_image.mp (hUS' hy); ⟨a, ⟨ha, e ▸ hy⟩, e⟩⟩
  exact le_trans (Nat.sInf_le ⟨𝒮', hbij.symm, rfl⟩) Finset.card_image_le

/-- At $k = 0$, $\alpha(0) = 0$ (witnessed by the empty family). -/
@[simp]
lemma alpha_zero : alpha 0 = 0 := by
  simpa using alpha_le_of_family (∅ : Finset (Finset ℕ))

/-- For every $k \in \mathbb{N}$, $\alpha(k) \le k$, witnessed by
$\mathcal{S} = \{\emptyset, \{0\}, \{1\}, \dots, \{k - 2\}\}$ for $k \ge 1$. -/
theorem alpha_le_self (k : ℕ) : alpha k ≤ k := by
  cases k with
  | zero => simp
  | succ m =>
    let f : ℕ → Finset ℕ := fun i ↦ {i}
    let 𝒮 : Finset (Finset ℕ) := insert ∅ ((Finset.range m).image f)
    have hideal : idealGen 𝒮 = 𝒮 := by
      ext T; simp only [mem_idealGen_iff, 𝒮, f, Finset.mem_insert, Finset.mem_image,
        Finset.mem_range]
      constructor
      · rintro ⟨S, rfl | ⟨i, hi, rfl⟩, hTS⟩
        · exact Or.inl (Finset.subset_empty.mp hTS)
        · rcases Finset.subset_singleton_iff.mp hTS with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr ⟨i, hi, rfl⟩
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨∅, Or.inl rfl, Finset.Subset.refl _⟩
        · exact ⟨{i}, Or.inr ⟨i, hi, rfl⟩, Finset.Subset.refl _⟩
    have hcard : (idealGen 𝒮).card = m + 1 := by
      rw [hideal, Finset.card_insert_of_notMem (by simp [f]),
        Finset.card_image_of_injective _ (fun _ _ h ↦ Finset.singleton_injective h),
        Finset.card_range]
    calc alpha (m + 1) = alpha (idealGen 𝒮).card := by rw [hcard]
      _ ≤ 𝒮.card := alpha_le_of_family 𝒮
      _ ≤ ((Finset.range m).image f).card + 1 := Finset.card_insert_le _ _
      _ ≤ m + 1 := Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) 1

/-- At $k = 1$, $\alpha(1) = 1$. -/
@[simp]
lemma alpha_one : alpha 1 = 1 := by
  refine le_antisymm (alpha_le_self 1) ?_
  refine le_csInf ⟨1, {∅}, by simp, by simp⟩ ?_
  rintro m ⟨𝒮, hideal, rfl⟩
  by_contra hm
  have h0 : 𝒮 = ∅ := Finset.card_eq_zero.mp (by omega)
  simp [h0] at hideal

/-- Open Conjecture (Section 1): There exists a constant $C > 0$ and a real polynomial $f$ such
that $\beta(k) \le C \cdot f(\log_2(bl(k)))$ for every $k \ge 1$. -/
def BetaPolyLogBlockConjecture : Prop :=
  ∃ (C : ℝ) (f : Polynomial ℝ), 0 < C ∧
    ∀ k : ℕ, 1 ≤ k → (beta k : ℝ) ≤ C * f.eval (Real.logb 2 (blockCount k))

/-- Definitional unfolding of `BetaPolyLogBlockConjecture`. -/
lemma betaPolyLogBlockConjecture_def :
    BetaPolyLogBlockConjecture =
      (∃ (C : ℝ) (f : Polynomial ℝ), 0 < C ∧
        ∀ k : ℕ, 1 ≤ k → (beta k : ℝ) ≤ C * f.eval (Real.logb 2 (blockCount k))) :=
  rfl

/-- Logical characterization of `BetaPolyLogBlockConjecture`. -/
@[simp, grind =]
lemma betaPolyLogBlockConjecture_iff :
    BetaPolyLogBlockConjecture ↔
      ∃ (C : ℝ) (f : Polynomial ℝ), 0 < C ∧
        ∀ k : ℕ, 1 ≤ k → (beta k : ℝ) ≤ C * f.eval (Real.logb 2 (blockCount k)) :=
  Iff.rfl

end Ideals

end Papers.arxiv_2506_07268
