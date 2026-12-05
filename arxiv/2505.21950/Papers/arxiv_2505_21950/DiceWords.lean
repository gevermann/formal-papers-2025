module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Rooney, "Winning Probabilities of
   Balanced and Nontransitive n-tuples of Dice", arXiv:2505.21950,
   https://arxiv.org/abs/2505.21950. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.NontransitiveDice.Defs

/-!
# Dice Words, Steinhaus–Trybula Normalization, and Central Words

Formalizes Section 2 (Preliminaries) of Joshua E. Rooney, *Winning Probabilities of
Balanced and Nontransitive $n$-tuples of Dice* (`arXiv:2505.21950v1`):

1. **Order invariance on `UniformDie`**: `UniformDie.mapFaces`, `strictMono_winProb_mapFaces`,
   and preservation of balance, nontransitivity, and `diceWinProb`.
2. **Steinhaus–Trybula consecutive dice tuples**: `IsSteinhausTrybulaDice`.
3. **Word representation and dominance counts**: `IsMultiWord`, `wordWinCount`, `wordWinProb`,
   `IsBalancedWord`, `IsNontransitiveWord`, `IsBalancedNontransitiveWord`, `wordToDice`,
   and `diceToWord`.
4. **Central words and Observation 2.3**: `IsCentralWord` (`i ≤ j`), the boundary comparison
   with the strict inequality `IsStrictCentralWord` (`i < j`, which excludes `m_n = 1` as
   witnessed by `[0, 2, 1]`), `IsCentralWordOfType`, exact endpoint counts, and
   `splitCentralWord_preserves_winProb`.

## Source correspondence

- `bndice-winnings.tex:168, 222`: `UniformDie.mapFaces`, `strictMono_winProb_mapFaces`,
  `IsSteinhausTrybulaDice`.
- Definition 2.1 and Definition 2.4 (`bndice-winnings.tex:224-226, 326-330`): `IsMultiWord`,
  `wordWinCount`, `wordWinProb`, `IsBalancedWord`, `IsNontransitiveWord`,
  `IsBalancedNontransitiveWord`, `wordToDice`, `diceToWord`.
- Definition 2.2 (`bndice-winnings.tex:315-317`): `IsCentralWord`, `IsStrictCentralWord`,
  `IsCentralWordOfType`, `strictCentral_erratum_example`.
- Observation 2.3 (`bndice-winnings.tex:321-323`):
  `splitCentralWord_isCentralWordOfType`, `splitCentralWord_preserves_winProb`.

## Formalization notes

- Definition 2.2 (`bndice-winnings.tex:316`, `arXiv:2505.21950v1`) defines central words with
  strict `i < j`, excluding `m_n = 1` (witnessed by `[0, 2, 1]`, `strictCentral_erratum_example`).
  Replacing `i < j` with `i ≤ j` (`IsCentralWord`) accommodates `m_n = 1` and agrees with
  `IsStrictCentralWord` for `2 ≤ m_n` (`isStrictCentralWord_iff_isCentralWord_of_two_le`).
-/

public section

namespace Papers.arxiv_2505_21950

open PaperLib.ProbabilityTheory
open scoped BigOperators

/-! ### Order Invariance on `UniformDie` -/

section OrderInvariance

/-- Push a `UniformDie α` forward along an injective map `f : α → β`. -/
def UniformDie.mapFaces {α β : Type*} (f : α → β) (hf : Function.Injective f)
    (d : UniformDie α) : UniformDie β where
  faces := d.faces.map ⟨f, hf⟩
  nonempty := d.nonempty.map

/-- Unfolding formula for `UniformDie.mapFaces`. -/
theorem UniformDie.mapFaces_def {α β : Type*} (f : α → β) (hf : Function.Injective f)
    (d : UniformDie α) :
    UniformDie.mapFaces f hf d = ⟨d.faces.map ⟨f, hf⟩, d.nonempty.map⟩ := by rfl

/-- Face set of `UniformDie.mapFaces f hf d`. -/
@[simp]
theorem faces_mapFaces {α β : Type*} (f : α → β) (hf : Function.Injective f)
    (d : UniformDie α) : (UniformDie.mapFaces f hf d).faces = d.faces.map ⟨f, hf⟩ := by rfl

/-- Mapping face labels by an injective function preserves the number of sides. -/
@[simp]
theorem sides_mapFaces {α β : Type*} (f : α → β) (hf : Function.Injective f)
    (d : UniformDie α) : (UniformDie.mapFaces f hf d).sides = d.sides := by
  rw [UniformDie.sides_def, UniformDie.sides_def, faces_mapFaces, Finset.card_map]

/-- Pushing faces forward along an injective map corresponds to `PMF.map f`. -/
theorem toPMF_mapFaces {α β : Type*} (f : α → β) (hf : Function.Injective f)
    (d : UniformDie α) : (UniformDie.mapFaces f hf d).toPMF = d.toPMF.map f := by
  ext b; rw [PMF.map_apply]
  by_cases hb : b ∈ (UniformDie.mapFaces f hf d).faces
  · rw [UniformDie.toPMF_apply_of_mem _ hb, faces_mapFaces, Finset.card_map]
    rw [faces_mapFaces] at hb; rcases Finset.mem_map.mp hb with ⟨a, ha, rfl⟩
    rw [tsum_eq_single a fun a' ha' ↦ by simp [hf.ne ha'.symm]]
    simp [UniformDie.toPMF_apply_of_mem d ha]
  · rw [UniformDie.toPMF_apply_of_notMem _ hb]; rw [faces_mapFaces] at hb
    symm; rw [tsum_eq_zero_iff]; intro a; by_cases hba : b = f a
    · subst hba; simp [UniformDie.toPMF_apply_of_notMem d fun ha ↦
        hb (Finset.mem_map.mpr ⟨a, ha, rfl⟩)]
    · simp [hba]

/-- Strictly monotone relabeling of faces preserves pairwise winning probabilities. -/
theorem strictMono_winProb_mapFaces {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) (d₁ d₂ : UniformDie α) :
    (UniformDie.mapFaces f hf.injective d₁).winProb
        (UniformDie.mapFaces f hf.injective d₂) = d₁.winProb d₂ := by
  rw [UniformDie.winProb_def, UniformDie.winProb_def,
    toPMF_mapFaces, toPMF_mapFaces, pmfWinProb_map_of_strictMono hf]

/-- Strictly monotone face relabeling preserves balance of a `UniformDie` tuple. -/
theorem strictMono_isBalancedDice_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    {n : ℕ} {f : α → β} (hf : StrictMono f) (D : Fin n → UniformDie α) :
    IsBalancedDice (fun i ↦ UniformDie.mapFaces f hf.injective (D i)) ↔ IsBalancedDice D := by
  simp only [isBalancedDice_iff, strictMono_winProb_mapFaces hf]

/-- Strictly monotone face relabeling preserves nontransitivity of a `UniformDie` tuple. -/
theorem strictMono_isNontransitiveDice_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    {n : ℕ} {f : α → β} (hf : StrictMono f) (D : Fin n → UniformDie α) :
    IsNontransitiveDice (fun i ↦ UniformDie.mapFaces f hf.injective (D i)) ↔
      IsNontransitiveDice D := by
  simp only [isNontransitiveDice_iff, strictMono_winProb_mapFaces hf]

/-- Strictly monotone face relabeling preserves being balanced and nontransitive. -/
theorem strictMono_isBalancedNontransitiveDice_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    {n : ℕ} {f : α → β} (hf : StrictMono f) (D : Fin n → UniformDie α) :
    IsBalancedNontransitiveDice (fun i ↦ UniformDie.mapFaces f hf.injective (D i)) ↔
      IsBalancedNontransitiveDice D := by
  simp only [isBalancedNontransitiveDice_iff, strictMono_isBalancedDice_map hf,
    strictMono_isNontransitiveDice_map hf]

/-- Strictly monotone face relabeling preserves the common cyclic winning probability
`diceWinProb`. -/
theorem strictMono_diceWinProb_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    {n : ℕ} {f : α → β} (hf : StrictMono f) (D : Fin n → UniformDie α) :
    diceWinProb (fun i ↦ UniformDie.mapFaces f hf.injective (D i)) = diceWinProb D := by
  by_cases hn : 0 < n
  · simp only [diceWinProb_def, tupleWinProb_def, hn, ↓reduceDIte]
    simpa [UniformDie.winProb_def] using
      strictMono_winProb_mapFaces hf (D ⟨0, hn⟩) (D (diceCyclicNext ⟨0, hn⟩))
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    simp [diceWinProb_def]

end OrderInvariance

/-! ### Steinhaus–Trybula Consecutive Dice Tuples -/

section SteinhausTrybula

/-- A Steinhaus–Trybula `n`-tuple of dice over `ℕ`: pairwise disjoint face sets whose union is
precisely `Finset.Icc 1 (∑ i, (D i).sides)`. -/
def IsSteinhausTrybulaDice {n : ℕ} (D : Fin n → UniformDie ℕ) : Prop :=
  (Pairwise fun i j ↦ Disjoint (D i).faces (D j).faces) ∧
    Finset.univ.biUnion (fun i ↦ (D i).faces) = Finset.Icc 1 (∑ i : Fin n, (D i).sides)

/-- Unfolding characterization of `IsSteinhausTrybulaDice`. -/
@[simp]
theorem isSteinhausTrybulaDice_iff {n : ℕ} {D : Fin n → UniformDie ℕ} :
    IsSteinhausTrybulaDice D ↔
      (Pairwise fun i j ↦ Disjoint (D i).faces (D j).faces) ∧
        Finset.univ.biUnion (fun i ↦ (D i).faces) = Finset.Icc 1 (∑ i : Fin n, (D i).sides) :=
  Iff.rfl

/-- Every face of a Steinhaus–Trybula tuple lies in `Finset.Icc 1 (∑ j, (D j).sides)`. -/
theorem IsSteinhausTrybulaDice.mem_Icc_of_mem {n : ℕ} {D : Fin n → UniformDie ℕ}
    (hD : IsSteinhausTrybulaDice D) {i : Fin n} {x : ℕ} (hx : x ∈ (D i).faces) :
    x ∈ Finset.Icc 1 (∑ j : Fin n, (D j).sides) := by
  rw [← hD.2]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩

/-- Every die in a Steinhaus–Trybula tuple is supported on strictly positive integers. -/
theorem IsSteinhausTrybulaDice.isPosSupported {n : ℕ} {D : Fin n → UniformDie ℕ}
    (hD : IsSteinhausTrybulaDice D) : ∀ i : Fin n, (D i).IsPosSupported :=
  fun _ _ hx ↦ (Finset.mem_Icc.mp (hD.mem_Icc_of_mem hx)).1

/-- In a Steinhaus–Trybula tuple, each face label belongs to a unique die index. -/
theorem IsSteinhausTrybulaDice.eq_of_mem {n : ℕ} {D : Fin n → UniformDie ℕ}
    (hD : IsSteinhausTrybulaDice D) {i j : Fin n} {x : ℕ}
    (hxi : x ∈ (D i).faces) (hxj : x ∈ (D j).faces) : i = j :=
  by_contra fun hij ↦ Finset.disjoint_left.mp (hD.1 hij) hxi hxj

end SteinhausTrybula

/-! ### Words as `List (Fin n)` and Pairwise Dominance Counts -/

section Words

/-- A word `σ : List (Fin n)` is an `m`-multiword if each letter `α : Fin n` occurs `m α`
times. -/
def IsMultiWord {n : ℕ} (m : Fin n → ℕ) (σ : List (Fin n)) : Prop :=
  ∀ α : Fin n, σ.count α = m α

/-- Unfolding characterization of `IsMultiWord`. -/
@[simp]
theorem isMultiWord_iff {n : ℕ} {m : Fin n → ℕ} {σ : List (Fin n)} :
    IsMultiWord m σ ↔ ∀ α : Fin n, σ.count α = m α := Iff.rfl

/-- The length of any word `σ : List (Fin n)` equals the sum of its letter multiplicities. -/
theorem length_eq_sum_count {n : ℕ} (σ : List (Fin n)) :
    σ.length = ∑ α : Fin n, σ.count α := by
  induction σ with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.count_cons, ih, Finset.sum_add_distrib]
    have h1 : (∑ α : Fin n, if x == α then 1 else 0) = 1 := by simp [beq_iff_eq]
    omega

private lemma count_eq_card_fin_getElem {α : Type*} [DecidableEq α] (σ : List α) (a : α) :
    σ.count a = (Finset.univ.filter fun k : Fin σ.length ↦ σ[k] = a).card := by
  induction σ with
  | nil => simp
  | cons x xs ih =>
    rw [List.count_cons, Finset.card_filter]; simp only [List.length_cons, Fin.sum_univ_succ]
    have h0 : (if (x :: xs)[(0 : Fin (xs.length + 1))] = a then 1 else 0) =
        if (x == a) = true then 1 else 0 := by by_cases hx : x = a <;> simp [hx]
    have h1 : (∑ i : Fin xs.length, if (x :: xs)[i.succ] = a then 1 else 0) =
        (Finset.univ.filter fun k : Fin xs.length ↦ xs[k] = a).card := by
      rw [Finset.card_filter]; exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ]
    rw [h0, h1, ← ih, add_comm]

private lemma count_eq_card_range_filter {α : Type*} [DecidableEq α] (σ : List α) (a : α) :
    σ.count a = ((Finset.range σ.length).filter fun k ↦ σ[k]? = some a).card := by
  rw [count_eq_card_fin_getElem, Finset.card_filter, Finset.card_filter,
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Number of ordered index pairs `i < j` in `σ` where `σ[i] = α` and `σ[j] = β`
(denoted `N_σ(A_α < A_β)` in the paper). -/
def wordWinCount {n : ℕ} (σ : List (Fin n)) (α β : Fin n) : ℕ :=
  match σ with
  | [] => 0
  | x :: xs => wordWinCount xs α β + if x = α then xs.count β else 0

/-- Unfolding formula for `wordWinCount`. -/
theorem wordWinCount_def {n : ℕ} (σ : List (Fin n)) (α β : Fin n) :
    wordWinCount σ α β = match σ with
      | [] => 0
      | x :: xs => wordWinCount xs α β + if x = α then xs.count β else 0 := by
  cases σ <;> rfl

/-- Evaluation of `wordWinCount` on the empty list. -/
@[simp]
theorem wordWinCount_nil {n : ℕ} (α β : Fin n) :
    wordWinCount ([] : List (Fin n)) α β = 0 := by rfl

/-- Recursive evaluation of `wordWinCount` on `x :: xs`. -/
@[simp]
theorem wordWinCount_cons {n : ℕ} (x : Fin n) (xs : List (Fin n)) (α β : Fin n) :
    wordWinCount (x :: xs) α β = wordWinCount xs α β + if x = α then xs.count β else 0 := by rfl

/-- Evaluation of `wordWinCount` on a singleton word. -/
theorem wordWinCount_singleton {n : ℕ} (x α β : Fin n) : wordWinCount [x] α β = 0 := by simp

/-- Repeating any letter `x` with `x ≠ α` or `x ≠ β` produces zero `(α, β)` pairs. -/
theorem wordWinCount_replicate_of_ne {n : ℕ} (k : ℕ) {x α β : Fin n}
    (h : x ≠ α ∨ x ≠ β) : wordWinCount (List.replicate k x) α β = 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, wordWinCount_cons, ih, zero_add]
    rcases h with hxa | hxb <;> simp [List.count_replicate, *]

/-- Repeating the left letter `α ≠ β` produces zero `(α, β)` pairs. -/
theorem wordWinCount_replicate_left {n : ℕ} (k : ℕ) {α β : Fin n} (hαβ : α ≠ β) :
    wordWinCount (List.replicate k α) α β = 0 :=
  wordWinCount_replicate_of_ne k (Or.inr hαβ)

/-- Repeating the right letter `β` (`α ≠ β`) produces zero `(α, β)` pairs. -/
theorem wordWinCount_replicate_right {n : ℕ} (k : ℕ) {α β : Fin n} (hαβ : α ≠ β) :
    wordWinCount (List.replicate k β) α β = 0 :=
  wordWinCount_replicate_of_ne k (Or.inl hαβ.symm)

/-- Additivity of `wordWinCount` under list concatenation. -/
theorem wordWinCount_append {n : ℕ} (σ₁ σ₂ : List (Fin n)) (α β : Fin n) :
    wordWinCount (σ₁ ++ σ₂) α β =
      wordWinCount σ₁ α β + wordWinCount σ₂ α β + σ₁.count α * σ₂.count β := by
  induction σ₁ with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, wordWinCount_cons, ih, wordWinCount_cons,
      List.count_append, List.count_cons]
    by_cases hx : x = α
    · subst hx; simp only [↓reduceIte, beq_self_eq_true]; ring
    · simp only [hx, ↓reduceIte, beq_iff_eq, add_zero]

/-- For distinct letters `α ≠ β`, `N_σ(A_α < A_β) + N_σ(A_β < A_α) = m_α m_β`. -/
theorem wordWinCount_add_swap {n : ℕ} (σ : List (Fin n)) {α β : Fin n} (hαβ : α ≠ β) :
    wordWinCount σ α β + wordWinCount σ β α = σ.count α * σ.count β := by
  induction σ with
  | nil => simp
  | cons x xs ih =>
    rw [wordWinCount_cons, wordWinCount_cons, List.count_cons, List.count_cons]
    by_cases hxα : x = α
    · subst hxα; simp only [↓reduceIte, hαβ, beq_self_eq_true, beq_iff_eq, add_zero]; linarith
    · by_cases hxβ : x = β
      · subst hxβ; simp only [hxα, ↓reduceIte, beq_iff_eq, add_zero, beq_self_eq_true]; linarith
      · simp [hxα, hxβ, ih]

/-- Filtering out letters for which `p` fails preserves `wordWinCount σ α β` whenever
`p α = true` and `p β = true`. -/
theorem wordWinCount_filter_eq_of_mem {n : ℕ} (σ : List (Fin n)) (p : Fin n → Bool)
    {α β : Fin n} (hα : p α = true) (hβ : p β = true) :
    wordWinCount (σ.filter p) α β = wordWinCount σ α β := by
  induction σ with
  | nil => simp
  | cons x xs ih =>
    by_cases hpx : p x = true
    · rw [List.filter_cons_of_pos hpx, wordWinCount_cons, wordWinCount_cons, ih,
        List.count_filter hβ]
    · have hfalse : p x = false := Bool.eq_false_iff.mpr hpx
      have hxα : x ≠ α := fun h ↦ by subst h; simp [hα] at hfalse
      rw [List.filter_cons_of_neg (by simp [hfalse]), wordWinCount_cons, ih]; simp [hxα]

/-- Mapping a word along an injective alphabet map preserves `wordWinCount`. -/
theorem wordWinCount_map_of_injective {n m : ℕ} (f : Fin n → Fin m)
    (hf : Function.Injective f) (σ : List (Fin n)) (α β : Fin n) :
    wordWinCount (σ.map f) (f α) (f β) = wordWinCount σ α β := by
  induction σ with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, wordWinCount_cons, ih, List.count_map_of_injective xs f hf β,
      hf.eq_iff]

/-- Lifting a word along `Fin.castSucc : Fin n → Fin (n + 1)` preserves `wordWinCount`. -/
theorem wordWinCount_map_castSucc {n : ℕ} (σ : List (Fin n)) (i j : Fin n) :
    wordWinCount (σ.map Fin.castSucc) i.castSucc j.castSucc = wordWinCount σ i j :=
  wordWinCount_map_of_injective Fin.castSucc (Fin.castSucc_injective n) σ i j

/-- Combinatorial characterization: `wordWinCount σ α β` equals the cardinality of the set of
index pairs `(p.1, p.2)` with `p.1 < p.2`, `σ[p.1] = α`, and `σ[p.2] = β`. -/
theorem wordWinCount_eq_card_pairs {n : ℕ} (σ : List (Fin n)) (α β : Fin n) :
    wordWinCount σ α β =
      ((Finset.univ : Finset (Fin σ.length × Fin σ.length)).filter
        fun p ↦ p.1 < p.2 ∧ σ[p.1] = α ∧ σ[p.2] = β).card := by
  induction σ with
  | nil => simp
  | cons x xs ih =>
    rw [wordWinCount_cons, ih]
    conv_rhs =>
      simp only [List.length_cons]
      rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_succ]
    have hzero : (∑ j : Fin (xs.length + 1), if (0 : Fin (xs.length + 1)) < j ∧
        (x :: xs)[(0 : Fin (xs.length + 1))] = α ∧ (x :: xs)[j] = β then 1 else 0) =
        if x = α then xs.count β else 0 := by
      rw [Fin.sum_univ_succ, count_eq_card_fin_getElem, Finset.card_filter]
      simp only [lt_self_iff_false, false_and, ↓reduceIte, zero_add, Fin.succ_pos, true_and,
        Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
        List.getElem_cons_succ]
      split_ifs with hx <;> simp [hx]
    have htail : (∑ i : Fin xs.length, ∑ j : Fin (xs.length + 1),
        if i.succ < j ∧ (x :: xs)[i.succ] = α ∧ (x :: xs)[j] = β then 1 else 0) =
        ((Finset.univ : Finset (Fin xs.length × Fin xs.length)).filter
          fun p ↦ p.1 < p.2 ∧ xs[p.1] = α ∧ xs[p.2] = β).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_succ]; simp only [Fin.not_lt_zero, false_and, ↓reduceIte, zero_add,
        Fin.succ_lt_succ_iff, Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ]
    rw [hzero, htail]; omega

/-- Pairwise winning probability `P_σ(A_α < A_β) = N_σ(A_α < A_β) / (m_α m_β)` of a word `σ`. -/
noncomputable def wordWinProb {n : ℕ} (σ : List (Fin n)) (α β : Fin n) : ℝ :=
  (wordWinCount σ α β : ℝ) / ((σ.count α * σ.count β : ℕ) : ℝ)

/-- Unfolding formula for `wordWinProb`. -/
theorem wordWinProb_def {n : ℕ} (σ : List (Fin n)) (α β : Fin n) :
    wordWinProb σ α β = (wordWinCount σ α β : ℝ) / ((σ.count α * σ.count β : ℕ) : ℝ) := by rfl

/-- A word `σ` is *balanced* if all cyclic winning probabilities
`wordWinProb σ i (diceCyclicNext i)` are equal. -/
def IsBalancedWord {n : ℕ} (σ : List (Fin n)) : Prop :=
  ∀ i j : Fin n, wordWinProb σ i (diceCyclicNext i) = wordWinProb σ j (diceCyclicNext j)

/-- Unfolding characterization of `IsBalancedWord`. -/
@[simp]
theorem isBalancedWord_iff {n : ℕ} {σ : List (Fin n)} :
    IsBalancedWord σ ↔
      ∀ i j : Fin n, wordWinProb σ i (diceCyclicNext i) = wordWinProb σ j (diceCyclicNext j) :=
  Iff.rfl

/-- A word `σ` is *nontransitive* if `1 / 2 < wordWinProb σ i (diceCyclicNext i)` for every
`i`. -/
def IsNontransitiveWord {n : ℕ} (σ : List (Fin n)) : Prop :=
  ∀ i : Fin n, (1 / 2 : ℝ) < wordWinProb σ i (diceCyclicNext i)

/-- Unfolding characterization of `IsNontransitiveWord`. -/
@[simp]
theorem isNontransitiveWord_iff {n : ℕ} {σ : List (Fin n)} :
    IsNontransitiveWord σ ↔ ∀ i : Fin n, (1 / 2 : ℝ) < wordWinProb σ i (diceCyclicNext i) :=
  Iff.rfl

/-- A word `σ` is *balanced nontransitive* if it is both balanced and nontransitive. -/
def IsBalancedNontransitiveWord {n : ℕ} (σ : List (Fin n)) : Prop :=
  IsBalancedWord σ ∧ IsNontransitiveWord σ

/-- Unfolding characterization of `IsBalancedNontransitiveWord`. -/
@[simp]
theorem isBalancedNontransitiveWord_iff {n : ℕ} {σ : List (Fin n)} :
    IsBalancedNontransitiveWord σ ↔ IsBalancedWord σ ∧ IsNontransitiveWord σ := Iff.rfl

end Words

/-! ### Equivalence Between Words and Steinhaus–Trybula Dice Tuples -/

section WordDiceBridge

/-- Realize a word `σ : List (Fin n)` with positive letter counts as a Steinhaus–Trybula tuple
of `UniformDie ℕ`, assigning label `k + 1` to die `α` whenever `σ[k]? = some α`. -/
def wordToDice {n : ℕ} (σ : List (Fin n)) (hσ : ∀ α : Fin n, 0 < σ.count α)
    (α : Fin n) : UniformDie ℕ where
  faces :=
    ((Finset.range σ.length).filter fun k ↦ σ[k]? = some α).map ⟨(· + 1), Nat.succ_injective⟩
  nonempty := by
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem (List.count_pos_iff.mp (hσ α))
    exact ⟨k + 1, Finset.mem_map.mpr
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, by simp [hk, hget]⟩, rfl⟩⟩

/-- Face set of `wordToDice σ hσ α`. -/
theorem faces_wordToDice {n : ℕ} (σ : List (Fin n)) (hσ : ∀ α : Fin n, 0 < σ.count α)
    (α : Fin n) :
    (wordToDice σ hσ α).faces =
      ((Finset.range σ.length).filter fun k ↦ σ[k]? = some α).map
        ⟨(· + 1), Nat.succ_injective⟩ := by rfl

/-- Membership characterization for `(wordToDice σ hσ α).faces`. -/
theorem mem_faces_wordToDice_iff {n : ℕ} (σ : List (Fin n))
    (hσ : ∀ α : Fin n, 0 < σ.count α) (α : Fin n) (x : ℕ) :
    x ∈ (wordToDice σ hσ α).faces ↔ ∃ k < σ.length, k + 1 = x ∧ σ[k]? = some α := by
  simp only [faces_wordToDice, Finset.mem_map, Finset.mem_filter, Finset.mem_range,
    Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨k, ⟨hk, hg⟩, h⟩ ↦ ⟨k, hk, h, hg⟩, fun ⟨k, hk, h, hg⟩ ↦ ⟨k, ⟨hk, hg⟩, h⟩⟩

/-- The number of sides of `wordToDice σ hσ α` equals `σ.count α`. -/
@[simp]
theorem sides_wordToDice {n : ℕ} (σ : List (Fin n)) (hσ : ∀ α : Fin n, 0 < σ.count α)
    (α : Fin n) : (wordToDice σ hσ α).sides = σ.count α := by
  rw [UniformDie.sides_def, faces_wordToDice, Finset.card_map, ← count_eq_card_range_filter]

/-- `wordToDice σ hσ` is a Steinhaus–Trybula tuple of dice. -/
theorem wordToDice_isSteinhausTrybulaDice {n : ℕ} (σ : List (Fin n))
    (hσ : ∀ α : Fin n, 0 < σ.count α) : IsSteinhausTrybulaDice (wordToDice σ hσ) := by
  refine ⟨fun i j hij ↦ Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_, ?_⟩
  · obtain ⟨k₁, _, hk₁, hget₁⟩ := (mem_faces_wordToDice_iff σ hσ i x).mp hxi
    obtain ⟨k₂, _, hk₂, hget₂⟩ := (mem_faces_wordToDice_iff σ hσ j x).mp hxj
    obtain rfl : k₁ = k₂ := by omega
    exact hij (Option.some.inj (hget₁.symm.trans hget₂))
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Icc,
      sides_wordToDice, ← length_eq_sum_count]
    constructor
    · rintro ⟨i, hi⟩; obtain ⟨k, hk, hkx, _⟩ := (mem_faces_wordToDice_iff σ hσ i x).mp hi; omega
    · rintro ⟨hx1, hxlen⟩
      have hk : x - 1 < σ.length := by omega
      exact ⟨σ[x - 1], (mem_faces_wordToDice_iff σ hσ σ[x - 1] x).mpr
        ⟨x - 1, hk, by omega, by simp [hk]⟩⟩

/-- Every die in `wordToDice σ hσ` has strictly positive faces. -/
theorem wordToDice_isPosSupported {n : ℕ} (σ : List (Fin n))
    (hσ : ∀ α : Fin n, 0 < σ.count α) : ∀ α : Fin n, (wordToDice σ hσ α).IsPosSupported :=
  (wordToDice_isSteinhausTrybulaDice σ hσ).isPosSupported

/-- Exact pairwise winning probability identity between `wordToDice` and `wordWinProb`. -/
theorem winProb_wordToDice {n : ℕ} (σ : List (Fin n)) (hσ : ∀ α : Fin n, 0 < σ.count α)
    (α β : Fin n) : (wordToDice σ hσ α).winProb (wordToDice σ hσ β) = wordWinProb σ α β := by
  rw [UniformDie.winProb_eq_card_div, wordWinProb_def, sides_wordToDice, sides_wordToDice]
  congr 1; norm_cast; rw [wordWinCount_eq_card_pairs]; symm
  refine Finset.card_bij (fun p _ ↦ (p.1.1 + 1, p.2.1 + 1)) (fun p hp ↦ ?_)
    (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ h ↦ by
      simp only [Prod.mk.injEq, Nat.succ_inj] at h; ext <;> simp [h])
    fun q hq ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.getElem_fin] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(mem_faces_wordToDice_iff σ hσ α _).mpr ⟨p.1.1, p.1.2, rfl, by simp [p.1.2, hp.2.1]⟩,
       (mem_faces_wordToDice_iff σ hσ β _).mpr ⟨p.2.1, p.2.2, rfl, by simp [p.2.2, hp.2.2]⟩⟩,
      Nat.add_lt_add_right hp.1 1⟩
  · simp only [Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨k₁, hk₁, h₁, hg₁⟩ := (mem_faces_wordToDice_iff σ hσ α q.1).mp hq.1.1
    obtain ⟨k₂, hk₂, h₂, hg₂⟩ := (mem_faces_wordToDice_iff σ hσ β q.2).mp hq.1.2
    refine ⟨(⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext h₁ h₂⟩
    simp only [Fin.lt_def, Fin.getElem_fin]
    exact ⟨by omega, by simpa [hk₁] using hg₁, by simpa [hk₂] using hg₂⟩

/-- Balance equivalence between `wordToDice σ hσ` and `σ`. -/
theorem isBalancedDice_wordToDice_iff {n : ℕ} (σ : List (Fin n))
    (hσ : ∀ α : Fin n, 0 < σ.count α) :
    IsBalancedDice (wordToDice σ hσ) ↔ IsBalancedWord σ := by
  simp only [isBalancedDice_iff, isBalancedWord_iff, winProb_wordToDice]

/-- Nontransitivity equivalence between `wordToDice σ hσ` and `σ`. -/
theorem isNontransitiveDice_wordToDice_iff {n : ℕ} (σ : List (Fin n))
    (hσ : ∀ α : Fin n, 0 < σ.count α) :
    IsNontransitiveDice (wordToDice σ hσ) ↔ IsNontransitiveWord σ := by
  simp only [isNontransitiveDice_iff, isNontransitiveWord_iff, winProb_wordToDice]

/-- Combined balanced-nontransitive equivalence between `wordToDice σ hσ` and `σ`. -/
theorem isBalancedNontransitiveDice_wordToDice_iff {n : ℕ} (σ : List (Fin n))
    (hσ : ∀ α : Fin n, 0 < σ.count α) :
    IsBalancedNontransitiveDice (wordToDice σ hσ) ↔ IsBalancedNontransitiveWord σ := by
  simp only [isBalancedNontransitiveDice_iff, isBalancedNontransitiveWord_iff,
    isBalancedDice_wordToDice_iff, isNontransitiveDice_wordToDice_iff]

/-- Evaluation of `diceWinProb (wordToDice σ hσ)` for `0 < n`. -/
theorem diceWinProb_wordToDice {n : ℕ} (hn : 0 < n) (σ : List (Fin n))
    (hσ : ∀ α : Fin n, 0 < σ.count α) :
    diceWinProb (wordToDice σ hσ) = wordWinProb σ ⟨0, hn⟩ (diceCyclicNext ⟨0, hn⟩) := by
  simp only [diceWinProb_def, tupleWinProb_def, hn, ↓reduceDIte]
  rw [← UniformDie.winProb_def, winProb_wordToDice]

private lemma exists_die_of_lt_sum_sides {n : ℕ} {D : Fin n → UniformDie ℕ}
    (hD : IsSteinhausTrybulaDice D) {k : ℕ} (hk : k < ∑ j : Fin n, (D j).sides) :
    ∃ α : Fin n, k + 1 ∈ (D α).faces := by
  have hmem : k + 1 ∈ Finset.Icc 1 (∑ j : Fin n, (D j).sides) :=
    Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩
  rw [← hD.2, Finset.mem_biUnion] at hmem
  exact let ⟨α, _, hα⟩ := hmem; ⟨α, hα⟩

/-- Construct the Steinhaus–Trybula word of length `∑ j, (D j).sides` associated with `D`. -/
noncomputable def diceToWord {n : ℕ} (D : Fin n → UniformDie ℕ)
    (hD : IsSteinhausTrybulaDice D) : List (Fin n) :=
  List.ofFn fun k : Fin (∑ j : Fin n, (D j).sides) ↦
    Classical.choose (exists_die_of_lt_sum_sides hD k.2)

/-- Length of `diceToWord D hD` equals the total number of faces `∑ j, (D j).sides`. -/
@[simp]
theorem length_diceToWord {n : ℕ} (D : Fin n → UniformDie ℕ)
    (hD : IsSteinhausTrybulaDice D) : (diceToWord D hD).length = ∑ j : Fin n, (D j).sides := by
  rw [diceToWord, List.length_ofFn]

/-- Element lookup characterization for `diceToWord D hD`. -/
theorem getElem?_diceToWord {n : ℕ} (D : Fin n → UniformDie ℕ)
    (hD : IsSteinhausTrybulaDice D) (k : ℕ) (α : Fin n) :
    (diceToWord D hD)[k]? = some α ↔ k + 1 ∈ (D α).faces := by
  constructor
  · intro hk
    have hlen : k < (diceToWord D hD).length := (List.getElem?_eq_some_iff.mp hk).1
    have hlt : k < ∑ j : Fin n, (D j).sides := by rwa [length_diceToWord] at hlen
    have hval : (diceToWord D hD)[k]'hlen = α := by
      have h := List.getElem?_eq_getElem hlen; rw [hk] at h; exact Option.some.inj h.symm
    have hchosen : Classical.choose (exists_die_of_lt_sum_sides hD hlt) = α := by
      simpa [diceToWord] using hval
    exact hchosen ▸ Classical.choose_spec (exists_die_of_lt_sum_sides hD hlt)
  · intro hmem
    have hlt : k < ∑ j : Fin n, (D j).sides := (Finset.mem_Icc.mp (hD.mem_Icc_of_mem hmem)).2
    have heq := hD.eq_of_mem (Classical.choose_spec (exists_die_of_lt_sum_sides hD hlt)) hmem
    rw [List.getElem?_eq_getElem (by rwa [length_diceToWord])]
    congr 1; simpa [diceToWord] using heq

/-- Multiplicity of letter `α` in `diceToWord D hD` equals `(D α).sides`. -/
@[simp]
theorem count_diceToWord {n : ℕ} (D : Fin n → UniformDie ℕ)
    (hD : IsSteinhausTrybulaDice D) (α : Fin n) : (diceToWord D hD).count α = (D α).sides := by
  rw [count_eq_card_range_filter, UniformDie.sides_def]
  refine Finset.card_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ (getElem?_diceToWord D hD k α).mp (Finset.mem_filter.mp hk).2)
    (fun _ _ _ _ h ↦ by omega) fun x hx ↦ ?_
  have hIcc := Finset.mem_Icc.mp (hD.mem_Icc_of_mem hx)
  refine ⟨x - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
    (getElem?_diceToWord D hD (x - 1) α).mpr (by simpa [Nat.sub_add_cancel hIcc.1] using hx)⟩,
    by omega⟩
  rw [length_diceToWord]; omega

/-- Every letter has positive count in `diceToWord D hD`. -/
theorem count_pos_diceToWord {n : ℕ} (D : Fin n → UniformDie ℕ)
    (hD : IsSteinhausTrybulaDice D) (α : Fin n) : 0 < (diceToWord D hD).count α := by
  rw [count_diceToWord]; exact (D α).sides_pos

/-- Applying `wordToDice` to `diceToWord D hD` recovers `D` identically. -/
theorem wordToDice_diceToWord {n : ℕ} (D : Fin n → UniformDie ℕ)
    (hD : IsSteinhausTrybulaDice D)
    (hpos : ∀ α : Fin n, 0 < (diceToWord D hD).count α := count_pos_diceToWord D hD) :
    wordToDice (diceToWord D hD) hpos = D := by
  funext α; ext x; rw [mem_faces_wordToDice_iff, length_diceToWord]
  refine ⟨fun ⟨k, _, hkx, hget⟩ ↦ hkx ▸ (getElem?_diceToWord D hD k α).mp hget, fun hx ↦ ?_⟩
  have hIcc := Finset.mem_Icc.mp (hD.mem_Icc_of_mem hx)
  exact ⟨x - 1, by omega, by omega,
    (getElem?_diceToWord D hD (x - 1) α).mpr (by simpa [Nat.sub_add_cancel hIcc.1] using hx)⟩

/-- `diceToWord D hD` preserves pairwise winning probabilities. -/
theorem winProb_diceToWord {n : ℕ} (D : Fin n → UniformDie ℕ)
    (hD : IsSteinhausTrybulaDice D) (α β : Fin n) :
    wordWinProb (diceToWord D hD) α β = (D α).winProb (D β) := by
  rw [← winProb_wordToDice (diceToWord D hD) (count_pos_diceToWord D hD) α β,
    wordToDice_diceToWord D hD]

end WordDiceBridge

/-! ### Central Words, Boundary Repair, and Observation 2.3 -/

section CentralWords

/-- The final die index `n - 1` in `Fin n` when `0 < n`. -/
def lastLetter {n : ℕ} (hn : 0 < n) : Fin n :=
  ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩

/-- Unfolding formula for `lastLetter`. -/
theorem lastLetter_def {n : ℕ} (hn : 0 < n) :
    lastLetter hn = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by rfl

/-- Underlying `ℕ` value of `lastLetter hn`. -/
@[simp]
theorem val_lastLetter {n : ℕ} (hn : 0 < n) : (lastLetter hn).1 = n - 1 := by rfl

/-- Cyclic successor of `lastLetter hn` is `⟨0, hn⟩`. -/
@[simp]
theorem diceCyclicNext_lastLetter {n : ℕ} (hn : 0 < n) :
    diceCyclicNext (lastLetter hn) = ⟨0, hn⟩ := by
  ext; exact val_diceCyclicNext_of_eq (by simp; omega)

/-- A word `σ : List (Fin n)` is *central* (`i ≤ j`) if the occurrences of `lastLetter hn`
form a nonempty contiguous block `i ≤ k ≤ j`. -/
def IsCentralWord {n : ℕ} (hn : 0 < n) (σ : List (Fin n)) : Prop :=
  ∃ i j : ℕ, i ≤ j ∧ j < σ.length ∧
    ∀ k : Fin σ.length, σ[k] = lastLetter hn ↔ i ≤ k.1 ∧ k.1 ≤ j

/-- Unfolding characterization of `IsCentralWord`. -/
@[simp]
theorem isCentralWord_iff {n : ℕ} (hn : 0 < n) (σ : List (Fin n)) :
    IsCentralWord hn σ ↔ ∃ i j : ℕ, i ≤ j ∧ j < σ.length ∧
      ∀ k : Fin σ.length, σ[k] = lastLetter hn ↔ i ≤ k.1 ∧ k.1 ≤ j := Iff.rfl

/-- Strict central-word condition `i < j` from the paper's stated definition. -/
def IsStrictCentralWord {n : ℕ} (hn : 0 < n) (σ : List (Fin n)) : Prop :=
  ∃ i j : ℕ, i < j ∧ j < σ.length ∧
    ∀ k : Fin σ.length, σ[k] = lastLetter hn ↔ i ≤ k.1 ∧ k.1 ≤ j

/-- Unfolding characterization of `IsStrictCentralWord`. -/
@[simp]
theorem isStrictCentralWord_iff {n : ℕ} (hn : 0 < n) (σ : List (Fin n)) :
    IsStrictCentralWord hn σ ↔ ∃ i j : ℕ, i < j ∧ j < σ.length ∧
      ∀ k : Fin σ.length, σ[k] = lastLetter hn ↔ i ≤ k.1 ∧ k.1 ≤ j := Iff.rfl

/-- No word with `σ.count (lastLetter hn) = 1` satisfies `IsStrictCentralWord hn σ`. -/
theorem not_isStrictCentralWord_of_count_eq_one {n : ℕ} (hn : 0 < n) {σ : List (Fin n)}
    (hcount : σ.count (lastLetter hn) = 1) : ¬ IsStrictCentralWord hn σ := by
  rintro ⟨i, j, hij, hj, hspec⟩
  let k₁ : Fin σ.length := ⟨i, by omega⟩; let k₂ : Fin σ.length := ⟨j, hj⟩
  let S := Finset.univ.filter fun k : Fin σ.length ↦ σ[k] = lastLetter hn
  have hk₁ : k₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hspec k₁).mpr ⟨le_rfl, hij.le⟩⟩
  have hk₂ : k₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hspec k₂).mpr ⟨hij.le, le_rfl⟩⟩
  have hne : k₁ ≠ k₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [k₁, k₂] at this; omega
  have hsub : ({k₁, k₂} : Finset (Fin σ.length)) ⊆ S := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have htwo := (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)
  rw [← count_eq_card_fin_getElem, hcount] at htwo; omega

/-- Boundary witness: `[0, 2, 1] : List (Fin 3)` satisfies `IsCentralWord` (`i ≤ j`) but
fails `IsStrictCentralWord` (`i < j`). -/
theorem strictCentral_erratum_example :
    IsCentralWord (by omega : 0 < 3) ([0, 2, 1] : List (Fin 3)) ∧
      ¬ IsStrictCentralWord (by omega : 0 < 3) ([0, 2, 1] : List (Fin 3)) := by
  refine ⟨⟨1, 1, le_rfl, by decide, fun k ↦ ?_⟩,
    not_isStrictCentralWord_of_count_eq_one (by omega) (by decide)⟩
  fin_cases k <;> decide

/-- Whenever the final letter occurs at least twice, `IsStrictCentralWord` and `IsCentralWord`
coincide. -/
theorem isStrictCentralWord_iff_isCentralWord_of_two_le {n : ℕ} (hn : 0 < n)
    {σ : List (Fin n)} (hcount : 2 ≤ σ.count (lastLetter hn)) :
    IsStrictCentralWord hn σ ↔ IsCentralWord hn σ := by
  refine ⟨fun ⟨i, j, hij, hj, hspec⟩ ↦ ⟨i, j, hij.le, hj, hspec⟩, ?_⟩
  rintro ⟨i, j, hij, hj, hspec⟩
  by_cases heq : i = j
  · subst heq
    have hsub : (Finset.univ.filter fun k : Fin σ.length ↦ σ[k] = lastLetter hn) ⊆
        {⟨i, hj⟩} := fun k hk ↦ by
      have h := (hspec k).mp (Finset.mem_filter.mp hk).2
      simp only [Finset.mem_singleton]; ext; dsimp; omega
    have hle : σ.count (lastLetter hn) ≤ 1 := by
      rw [count_eq_card_fin_getElem]
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
    omega
  · exact ⟨i, j, lt_of_le_of_ne hij heq, hj, hspec⟩

/-- Split characterization of central words: `σ` is central iff
`σ = τ₁ ++ replicate mn last ++ τ₂` with `0 < mn` and `last ∉ τ₁, τ₂`. -/
theorem isCentralWord_iff_exists_split {n : ℕ} (hn : 0 < n) (σ : List (Fin n)) :
    IsCentralWord hn σ ↔
      ∃ (τ₁ τ₂ : List (Fin n)) (mn : ℕ), 0 < mn ∧ (∀ x ∈ τ₁, x ≠ lastLetter hn) ∧
        (∀ x ∈ τ₂, x ≠ lastLetter hn) ∧ σ = τ₁ ++ List.replicate mn (lastLetter hn) ++ τ₂ := by
  constructor
  · rintro ⟨i, j, hij, hj, hspec⟩
    refine ⟨σ.take i, σ.drop (j + 1), j - i + 1, by omega, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx; rw [List.length_take] at hk
      rw [List.getElem_take]; intro h; have := (hspec ⟨k, by omega⟩).mp h; dsimp at this; omega
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx; rw [List.length_drop] at hk
      rw [List.getElem_drop]; intro h; have := (hspec ⟨j + 1 + k, by omega⟩).mp h
      dsimp at this; omega
    · refine List.ext_getElem (by simp; omega) fun k hk₁ hk₂ ↦ ?_
      have hlen₁ : (σ.take i).length = i := List.length_take_of_le (by omega)
      have hlen₁₂ : (σ.take i ++ List.replicate (j - i + 1) (lastLetter hn)).length =
          j + 1 := by simp [hlen₁]; omega
      by_cases hkj : k ≤ j
      · rw [List.getElem_append_left (by rw [hlen₁₂]; omega)]
        by_cases hki : k < i
        · rw [List.getElem_append_left (by rw [hlen₁]; exact hki), List.getElem_take]
        · rw [List.getElem_append_right (by rw [hlen₁]; omega), List.getElem_replicate]
          exact (hspec ⟨k, hk₁⟩).mpr ⟨by dsimp; omega, hkj⟩
      · rw [List.getElem_append_right (by rw [hlen₁₂]; omega), List.getElem_drop]
        congr 1; rw [hlen₁₂]; omega
  · rintro ⟨τ₁, τ₂, mn, hmn, hτ₁, hτ₂, rfl⟩
    refine ⟨τ₁.length, τ₁.length + mn - 1, by omega, by simp; omega, fun ⟨k, hk⟩ ↦ ?_⟩
    simp only [List.length_append, List.length_replicate, Fin.getElem_fin] at hk ⊢
    have hlen₁₂ : (τ₁ ++ List.replicate mn (lastLetter hn)).length = τ₁.length + mn := by simp
    by_cases hk₁₂ : k < τ₁.length + mn
    · rw [List.getElem_append_left (by rw [hlen₁₂]; exact hk₁₂)]
      by_cases hk₁ : k < τ₁.length
      · rw [List.getElem_append_left hk₁]
        exact ⟨fun h ↦ absurd h (hτ₁ _ (List.getElem_mem hk₁)), fun h ↦ by omega⟩
      · rw [List.getElem_append_right (by omega), List.getElem_replicate]
        exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
    · rw [List.getElem_append_right (by rw [hlen₁₂]; omega)]
      have hmem : τ₂[k - (τ₁ ++ List.replicate mn (lastLetter hn)).length]'(by
          rw [hlen₁₂]; omega) ∈ τ₂ := List.getElem_mem _
      exact ⟨fun h ↦ absurd h (hτ₂ _ hmem), fun h ↦ by omega⟩

private lemma count_eq_zero_of_forall_ne {α : Type*} [DecidableEq α] {l : List α} {a : α}
    (hl : ∀ x ∈ l, x ≠ a) : l.count a = 0 :=
  List.count_eq_zero.mpr fun ha ↦ hl a ha rfl

private lemma wordWinCount_eq_zero_of_forall_ne_left {n : ℕ} {l : List (Fin n)} {α β : Fin n}
    (hl : ∀ x ∈ l, x ≠ α) : wordWinCount l α β = 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [wordWinCount_cons, ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy)]
    simp [hl x List.mem_cons_self]

private lemma wordWinCount_eq_zero_of_forall_ne_right {n : ℕ} {l : List (Fin n)} {α β : Fin n}
    (hl : ∀ x ∈ l, x ≠ β) : wordWinCount l α β = 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [wordWinCount_cons, ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy),
      count_eq_zero_of_forall_ne fun y hy ↦ hl y (List.mem_cons_of_mem x hy)]; simp

/-- Uniqueness of the split `(τ₁, mn, τ₂)` of a central word. -/
theorem centralWord_split_unique {n : ℕ} (hn : 0 < n)
    {τ₁ τ₂ τ₁' τ₂' : List (Fin n)} {mn mn' : ℕ} (hmn : 0 < mn) (hmn' : 0 < mn')
    (hτ₁ : ∀ x ∈ τ₁, x ≠ lastLetter hn) (hτ₂ : ∀ x ∈ τ₂, x ≠ lastLetter hn)
    (hτ₁' : ∀ x ∈ τ₁', x ≠ lastLetter hn) (hτ₂' : ∀ x ∈ τ₂', x ≠ lastLetter hn)
    (heq : τ₁ ++ List.replicate mn (lastLetter hn) ++ τ₂ =
      τ₁' ++ List.replicate mn' (lastLetter hn) ++ τ₂') :
    τ₁ = τ₁' ∧ mn = mn' ∧ τ₂ = τ₂' := by
  have hmn_eq : mn = mn' := by
    simpa [List.count_append, List.count_replicate, count_eq_zero_of_forall_ne hτ₁,
      count_eq_zero_of_forall_ne hτ₂, count_eq_zero_of_forall_ne hτ₁',
      count_eq_zero_of_forall_ne hτ₂'] using congrArg (List.count (lastLetter hn)) heq
  have haux {a b c d : List (Fin n)} {ma mb : ℕ} (hma : 0 < ma)
      (hc : ∀ x ∈ c, x ≠ lastLetter hn)
      (he : a ++ List.replicate ma (lastLetter hn) ++ b =
        c ++ List.replicate mb (lastLetter hn) ++ d) : ¬ a.length < c.length := by
    intro hlt
    have hl : (a ++ List.replicate ma (lastLetter hn) ++ b)[a.length]? =
        some (lastLetter hn) := by
      rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_append_left (by simp [hma]), List.getElem?_replicate]; simp [hma]
    have hr : (c ++ List.replicate mb (lastLetter hn) ++ d)[a.length]? =
        some (c[a.length]'hlt) := by
      rw [List.append_assoc, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
    rw [he, hr] at hl; exact hc _ (List.getElem_mem hlt) (Option.some.inj hl)
  have hlen_eq : τ₁.length = τ₁'.length := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
    exacts [haux hmn hτ₁' heq hlt, haux hmn' hτ₁ heq.symm hlt]
  rw [List.append_assoc, List.append_assoc] at heq
  obtain ⟨hτ₁_eq, hrest⟩ := List.append_inj heq hlen_eq
  obtain ⟨_, hτ₂_eq⟩ := List.append_inj hrest (by simp [hmn_eq] :
    (List.replicate mn (lastLetter hn)).length = (List.replicate mn' (lastLetter hn)).length)
  exact ⟨hτ₁_eq, hmn_eq, hτ₂_eq⟩

/-- A word `σ` is a central word of type `a` if it splits as `τ₁ ++ replicate mn last ++ τ₂`
with `0 < mn`, `last ∉ τ₁, τ₂`, and `τ₁.count α = a α` for all `α ≠ last`. -/
def IsCentralWordOfType {n : ℕ} (hn : 0 < n) (σ : List (Fin n)) (a : Fin n → ℕ) : Prop :=
  ∃ (τ₁ τ₂ : List (Fin n)) (mn : ℕ),
    0 < mn ∧ (∀ x ∈ τ₁, x ≠ lastLetter hn) ∧ (∀ x ∈ τ₂, x ≠ lastLetter hn) ∧
    σ = τ₁ ++ List.replicate mn (lastLetter hn) ++ τ₂ ∧
    ∀ α : Fin n, α ≠ lastLetter hn → τ₁.count α = a α

/-- Unfolding characterization of `IsCentralWordOfType`. -/
@[simp]
theorem isCentralWordOfType_iff {n : ℕ} (hn : 0 < n) (σ : List (Fin n)) (a : Fin n → ℕ) :
    IsCentralWordOfType hn σ a ↔
      ∃ (τ₁ τ₂ : List (Fin n)) (mn : ℕ),
        0 < mn ∧ (∀ x ∈ τ₁, x ≠ lastLetter hn) ∧ (∀ x ∈ τ₂, x ≠ lastLetter hn) ∧
        σ = τ₁ ++ List.replicate mn (lastLetter hn) ++ τ₂ ∧
        ∀ α : Fin n, α ≠ lastLetter hn → τ₁.count α = a α := Iff.rfl

/-- Every central word of type `a` is a central word. -/
theorem IsCentralWordOfType.isCentralWord {n : ℕ} {hn : 0 < n} {σ : List (Fin n)}
    {a : Fin n → ℕ} (hσ : IsCentralWordOfType hn σ a) : IsCentralWord hn σ :=
  let ⟨τ₁, τ₂, mn, hmn, hτ₁, hτ₂, hsplit, _⟩ := hσ
  (isCentralWord_iff_exists_split hn σ).mpr ⟨τ₁, τ₂, mn, hmn, hτ₁, hτ₂, hsplit⟩

/-- For any `α ≠ lastLetter hn`, `a α ≤ σ.count α` in a central word of type `a`. -/
theorem IsCentralWordOfType.count_le_of_ne {n : ℕ} {hn : 0 < n} {σ : List (Fin n)}
    {a : Fin n → ℕ} (hσ : IsCentralWordOfType hn σ a) {α : Fin n} (hα : α ≠ lastLetter hn) :
    a α ≤ σ.count α := by
  obtain ⟨τ₁, τ₂, mn, _, _, _, rfl, ha⟩ := hσ; simp only [List.count_append, ha α hα]; omega

/-- For any `α ≠ lastLetter hn`,
`wordWinCount σ α (lastLetter hn) = a α * σ.count (lastLetter hn)`. -/
theorem IsCentralWordOfType.wordWinCount_last_right {n : ℕ} {hn : 0 < n} {σ : List (Fin n)}
    {a : Fin n → ℕ} (hσ : IsCentralWordOfType hn σ a) {α : Fin n} (hα : α ≠ lastLetter hn) :
    wordWinCount σ α (lastLetter hn) = a α * σ.count (lastLetter hn) := by
  obtain ⟨τ₁, τ₂, mn, _, hτ₁, hτ₂, rfl, ha⟩ := hσ
  have hcnt : (τ₁ ++ List.replicate mn (lastLetter hn) ++ τ₂).count (lastLetter hn) = mn := by
    simp [List.count_append, count_eq_zero_of_forall_ne hτ₁, count_eq_zero_of_forall_ne hτ₂]
  rw [hcnt, wordWinCount_append, wordWinCount_append,
    wordWinCount_eq_zero_of_forall_ne_right hτ₁, wordWinCount_eq_zero_of_forall_ne_right hτ₂,
    wordWinCount_replicate_right mn hα, count_eq_zero_of_forall_ne hτ₂,
    List.count_append, List.count_replicate, ha α hα]; simp

/-- For `2 ≤ n`, `wordWinCount σ (diceCyclicPrev (lastLetter hn)) (lastLetter hn)` equals
`a (diceCyclicPrev (lastLetter hn)) * σ.count (lastLetter hn)`. -/
theorem IsCentralWordOfType.wordWinCount_prev_last {n : ℕ} {hn : 0 < n} {σ : List (Fin n)}
    {a : Fin n → ℕ} (hσ : IsCentralWordOfType hn σ a) (hn2 : 2 ≤ n) :
    wordWinCount σ (diceCyclicPrev (lastLetter hn)) (lastLetter hn) =
      a (diceCyclicPrev (lastLetter hn)) * σ.count (lastLetter hn) := by
  refine hσ.wordWinCount_last_right fun h ↦ ?_
  have hval := congrArg Fin.val h
  rw [val_diceCyclicPrev_of_pos (by simp; omega), val_lastLetter] at hval; omega

/-- For any `α ≠ lastLetter hn`,
`wordWinCount σ (lastLetter hn) α = σ.count (lastLetter hn) * (σ.count α - a α)`. -/
theorem IsCentralWordOfType.wordWinCount_last_left {n : ℕ} {hn : 0 < n} {σ : List (Fin n)}
    {a : Fin n → ℕ} (hσ : IsCentralWordOfType hn σ a) {α : Fin n} (hα : α ≠ lastLetter hn) :
    wordWinCount σ (lastLetter hn) α = σ.count (lastLetter hn) * (σ.count α - a α) := by
  obtain ⟨τ₁, τ₂, mn, _, hτ₁, hτ₂, rfl, ha⟩ := hσ
  have hcnt : (τ₁ ++ List.replicate mn (lastLetter hn) ++ τ₂).count (lastLetter hn) = mn := by
    simp [List.count_append, count_eq_zero_of_forall_ne hτ₁, count_eq_zero_of_forall_ne hτ₂]
  have hcnt_α : (τ₁ ++ List.replicate mn (lastLetter hn) ++ τ₂).count α - a α = τ₂.count α := by
    simp [List.count_append, List.count_replicate, hα.symm, ha α hα]
  rw [hcnt, hcnt_α, List.append_assoc, wordWinCount_append, wordWinCount_append,
    wordWinCount_eq_zero_of_forall_ne_left hτ₁, wordWinCount_replicate_left mn hα.symm,
    wordWinCount_eq_zero_of_forall_ne_left hτ₂, count_eq_zero_of_forall_ne hτ₁,
    List.count_replicate]; simp

/-- For `2 ≤ n`, `wordWinCount σ (lastLetter hn) ⟨0, hn⟩` equals
`σ.count (lastLetter hn) * (σ.count ⟨0, hn⟩ - a ⟨0, hn⟩)`. -/
theorem IsCentralWordOfType.wordWinCount_last_zero {n : ℕ} {hn : 0 < n} {σ : List (Fin n)}
    {a : Fin n → ℕ} (hσ : IsCentralWordOfType hn σ a) (hn2 : 2 ≤ n) :
    wordWinCount σ (lastLetter hn) ⟨0, hn⟩ =
      σ.count (lastLetter hn) * (σ.count ⟨0, hn⟩ - a ⟨0, hn⟩) := by
  refine hσ.wordWinCount_last_left fun h ↦ ?_
  have hval := congrArg Fin.val h; simp at hval; omega

/-- Replacing `mn` occurrences of `lastLetter hn` by `ℓ` in a central word of type `a` yields
a central word of the same type `a`. -/
theorem splitCentralWord_isCentralWordOfType {n : ℕ} (hn : 0 < n)
    {τ₁ τ₂ : List (Fin n)} {mn ℓ : ℕ} (hmn : 0 < mn) (hℓ : 0 < ℓ)
    (hτ₁ : ∀ x ∈ τ₁, x ≠ lastLetter hn) (hτ₂ : ∀ x ∈ τ₂, x ≠ lastLetter hn) {a : Fin n → ℕ}
    (hσ : IsCentralWordOfType hn (τ₁ ++ List.replicate mn (lastLetter hn) ++ τ₂) a) :
    IsCentralWordOfType hn (τ₁ ++ List.replicate ℓ (lastLetter hn) ++ τ₂) a := by
  obtain ⟨τ₁', τ₂', mn', hmn', hτ₁', hτ₂', heq, ha⟩ := hσ
  obtain ⟨rfl, _, rfl⟩ := centralWord_split_unique hn hmn hmn' hτ₁ hτ₂ hτ₁' hτ₂' heq
  exact ⟨τ₁, τ₂, ℓ, hℓ, hτ₁, hτ₂, rfl, ha⟩

/-- For `2 ≤ n`, changing the positive multiplicity of `lastLetter hn` from `mn` to `ℓ`
preserves every cyclic winning probability `wordWinProb _ i (diceCyclicNext i)`. -/
theorem splitCentralWord_preserves_winProb {n : ℕ} (hn : 2 ≤ n)
    {τ₁ τ₂ : List (Fin n)} {mn ℓ : ℕ} (hmn : 0 < mn) (hℓ : 0 < ℓ)
    (hτ₁ : ∀ x ∈ τ₁, x ≠ lastLetter (by omega)) (hτ₂ : ∀ x ∈ τ₂, x ≠ lastLetter (by omega)) :
    ∀ i : Fin n,
      wordWinProb (τ₁ ++ List.replicate ℓ (lastLetter (by omega)) ++ τ₂) i (diceCyclicNext i) =
        wordWinProb (τ₁ ++ List.replicate mn (lastLetter (by omega)) ++ τ₂) i
          (diceCyclicNext i) := by
  have hn0 : 0 < n := by omega
  let σ := τ₁ ++ List.replicate mn (lastLetter hn0) ++ τ₂
  let σnew := τ₁ ++ List.replicate ℓ (lastLetter hn0) ++ τ₂
  have hσ : IsCentralWordOfType hn0 σ (fun α ↦ τ₁.count α) :=
    ⟨τ₁, τ₂, mn, hmn, hτ₁, hτ₂, rfl, fun _ _ ↦ rfl⟩
  have hσnew : IsCentralWordOfType hn0 σnew (fun α ↦ τ₁.count α) :=
    ⟨τ₁, τ₂, ℓ, hℓ, hτ₁, hτ₂, rfl, fun _ _ ↦ rfl⟩
  have hcnt (k : ℕ) : (τ₁ ++ List.replicate k (lastLetter hn0) ++ τ₂).count (lastLetter hn0) =
      k := by
    simp [List.count_append, count_eq_zero_of_forall_ne hτ₁, count_eq_zero_of_forall_ne hτ₂]
  have hcnt_ne (k : ℕ) (α : Fin n) (hα : α ≠ lastLetter hn0) :
      (τ₁ ++ List.replicate k (lastLetter hn0) ++ τ₂).count α = τ₁.count α + τ₂.count α := by
    simp [List.count_append, List.count_replicate, hα.symm]
  have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  have hmn0 : (mn : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmn.ne'
  intro i; set j : Fin n := diceCyclicNext i
  have hij : j ≠ i := diceCyclicNext_ne_self_of_two_le hn i
  by_cases hi : i = lastLetter hn0
  · subst hi; have hj : j ≠ lastLetter hn0 := hij
    have hsub : (τ₁.count j + τ₂.count j) - τ₁.count j = τ₂.count j := by omega
    rw [wordWinProb_def, wordWinProb_def, hσnew.wordWinCount_last_left hj,
      hσ.wordWinCount_last_left hj, hcnt ℓ, hcnt mn, hcnt_ne ℓ j hj, hcnt_ne mn j hj, hsub]
    push_cast; rw [mul_div_mul_left _ _ hℓ0, mul_div_mul_left _ _ hmn0]
  · by_cases hj : j = lastLetter hn0
    · rw [hj, wordWinProb_def, wordWinProb_def, hσnew.wordWinCount_last_right hi,
        hσ.wordWinCount_last_right hi, hcnt ℓ, hcnt mn, hcnt_ne ℓ i hi, hcnt_ne mn i hi]
      push_cast; rw [mul_div_mul_right _ _ hℓ0, mul_div_mul_right _ _ hmn0]
    · have hww (k : ℕ) : wordWinCount (τ₁ ++ List.replicate k (lastLetter hn0) ++ τ₂) i j =
          wordWinCount τ₁ i j + wordWinCount τ₂ i j + τ₁.count i * τ₂.count j := by
        simp [wordWinCount_append, wordWinCount_replicate_of_ne k (Or.inl (Ne.symm hi)),
          List.count_append, List.count_replicate, Ne.symm hi, Ne.symm hj]
      rw [wordWinProb_def, wordWinProb_def, hww ℓ, hww mn,
        hcnt_ne ℓ i hi, hcnt_ne mn i hi, hcnt_ne ℓ j hj, hcnt_ne mn j hj]

end CentralWords

end Papers.arxiv_2505_21950
