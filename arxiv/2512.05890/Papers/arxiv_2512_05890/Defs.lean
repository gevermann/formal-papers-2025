module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassie Archer, Aaron Geary, Robert P.
   Laudone, "Seaweed algebras with restricted part sizes", arXiv:2512.05890v3,
   https://arxiv.org/abs/2512.05890. Original paper copyright (c) 2026 Kassie Archer, Aaron Geary,
   Robert P. Laudone, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.SpecialLinear.Parabolic
public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Seaweed Algebras, Compositions, and Meander Carriers

This module formalizes the composition operations, general-linear seaweed Lie subalgebras
`\mathfrak{p}_n \frac{\lambda}{\mu}`, meander carriers, computable block-arc involutions, direct
sums, inflations, and partial-sum indecomposability characterization from Section 1 of Kassie
Archer, Aaron Geary, and Robert P. Laudone, *Seaweed algebras with restricted part sizes*
(`arXiv:2512.05890v3`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_05890.partialSums`, `Papers.arxiv_2512_05890.HasPartsIn`,
  `Papers.arxiv_2512_05890.scaleComposition`, `Papers.arxiv_2512_05890.scalePartSet`,
  `Papers.arxiv_2512_05890.firstPart`: partial-sum sets `PS(λ)`, part-size restrictions,
  `c`-scaling, and leading part size on `Composition n`.
- `Papers.arxiv_2512_05890.glSeaweed`, `Papers.arxiv_2512_05890.comap_sl_glSeaweed`:
  general-linear seaweed Lie subalgebra `\mathfrak{p}_n \frac{\lambda}{\mu} \subseteq
  \mathfrak{gl}_n(R)` and its trace-zero restriction to `LieAlgebra.SpecialLinear.seaweed`.
- `Papers.arxiv_2512_05890.Meander`, `Papers.arxiv_2512_05890.listArcVal`,
  `Papers.arxiv_2512_05890.compArcPerm`, `Papers.arxiv_2512_05890.Meander.upperArc`,
  `Papers.arxiv_2512_05890.Meander.lowerArc`: seaweed meanders `\frac{\lambda}{\mu}` on `n`
  nodes and computable nested block-arc involutions.
- `Papers.arxiv_2512_05890.Meander.directSum`, `Papers.arxiv_2512_05890.Meander.inflate`,
  `Papers.arxiv_2512_05890.Meander.IsDecomposable`,
  `Papers.arxiv_2512_05890.Meander.IsIndecomposable`,
  `Papers.arxiv_2512_05890.Meander.isIndecomposable_iff_inter_partialSums`: direct sum,
  inflation, indecomposability, and the `PS(λ) ∩ PS(μ) = {n}` characterization.

## Source correspondence

- Section 1 (`lines 105–224`): `glSeaweed`, `Meander`, `Meander.upperArc`, `Meander.lowerArc`,
  `partialSums`, `HasPartsIn`, `Meander.directSum`, `Meander.IsDecomposable`,
  `Meander.IsIndecomposable`.
- Section 2 (`lines 236, 253`): `Meander.isIndecomposable_iff_inter_partialSums`,
  `scaleComposition`, `scalePartSet`, `Meander.inflate`.
-/

public section

namespace Papers.arxiv_2512_05890

/-! ### Compositions, partial sums `PS(λ)`, part restrictions, and scaling -/

/-- Build a `Composition L.sum` from an explicit list `L : List ℕ` of positive integers. -/
@[expose] def compOfList (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) : Composition L.sum where
  blocks := L
  blocks_pos hx := hpos _ hx
  blocks_sum := rfl

@[simp]
theorem blocks_compOfList (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) :
    (compOfList L hpos).blocks = L :=
  rfl

/-- The set `PS(λ)` of positive partial sums `{λ_1, λ_1 + λ_2, …, n}` of `c : Composition n`. -/
def partialSums {n : ℕ} (c : Composition n) : Finset ℕ :=
  Finset.univ.image (fun i : Fin c.length ↦ c.sizeUpTo (i.val + 1))

theorem partialSums_def {n : ℕ} (c : Composition n) :
    partialSums c = Finset.univ.image (fun i : Fin c.length ↦ c.sizeUpTo (i.val + 1)) := by
  rfl

@[simp]
theorem mem_partialSums_iff {n : ℕ} {c : Composition n} {m : ℕ} :
    m ∈ partialSums c ↔ ∃ i : Fin c.length, c.sizeUpTo (i.val + 1) = m := by
  simp [partialSums]

@[simp]
theorem partialSums_zero (c : Composition 0) : partialSums c = ∅ := by
  ext m
  have hlen : c.length = 0 := (Composition.length_eq_zero (c := c)).mpr rfl
  rw [mem_partialSums_iff]
  simp only [Finset.notMem_empty, iff_false, not_exists]
  intro i
  exact absurd i.isLt (by omega)

/-- Every element of `partialSums c` is strictly positive and at most `n`. -/
theorem bounds_of_mem_partialSums {n : ℕ} {c : Composition n} {m : ℕ} (hm : m ∈ partialSums c) :
    1 ≤ m ∧ m ≤ n := by
  rcases mem_partialSums_iff.mp hm with ⟨i, rfl⟩
  have hpos : 0 < c.sizeUpTo (i.val + 1) := by
    have hlt := c.sizeUpTo_strict_mono i.isLt
    omega
  exact ⟨hpos, c.sizeUpTo_le (i.val + 1)⟩

/-- For `1 ≤ n`, the total sum `n` belongs to `partialSums c`. -/
theorem self_mem_partialSums {n : ℕ} (c : Composition n) (hn : 1 ≤ n) :
    n ∈ partialSums c := by
  have hlen : 0 < c.length := c.length_pos_iff.mpr hn
  rw [mem_partialSums_iff]
  refine ⟨⟨c.length - 1, by omega⟩, ?_⟩
  have heq : c.length - 1 + 1 = c.length := by omega
  rw [heq, c.sizeUpTo_length]

/-- Connection between `partialSums c` and `c.boundaries`: a positive `m ≤ n` belongs to
`partialSums c` iff `⟨m, _⟩ ∈ c.boundaries`. -/
theorem mem_partialSums_iff_mem_boundaries {n : ℕ} {c : Composition n} {m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    m ∈ partialSums c ↔ (⟨m, by omega⟩ : Fin (n + 1)) ∈ c.boundaries := by
  rw [mem_partialSums_iff]
  simp only [Composition.boundaries, Composition.boundary, Finset.mem_map, Finset.mem_univ,
    true_and, Fin.ext_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i.val + 1, by omega⟩, rfl⟩
  · rintro ⟨k, hk⟩
    dsimp at hk
    by_cases hk0 : k.val = 0
    · rw [hk0, c.sizeUpTo_zero] at hk
      omega
    · refine ⟨⟨k.val - 1, by omega⟩, ?_⟩
      have heq : k.val - 1 + 1 = k.val := by omega
      rw [heq, hk]

@[simp]
theorem partialSums_single {n : ℕ} (hn : 0 < n) :
    partialSums (Composition.single n hn) = {n} := by
  ext m
  rw [mem_partialSums_iff, Finset.mem_singleton]
  have hlen : (Composition.single n hn).length = 1 := Composition.single_length hn
  constructor
  · rintro ⟨i, rfl⟩
    have hi : i.val = 0 := by
      have hlt := i.isLt
      omega
    rw [hi, show 0 + 1 = (Composition.single n hn).length by omega, Composition.sizeUpTo_length]
  · intro hm
    subst hm
    refine ⟨⟨0, by omega⟩, ?_⟩
    rw [show (0 : ℕ) + 1 = (Composition.single m hn).length by omega, Composition.sizeUpTo_length]

@[simp]
theorem partialSums_ones (n : ℕ) :
    partialSums (Composition.ones n) = Finset.Icc 1 n := by
  ext m
  rw [mem_partialSums_iff, Finset.mem_Icc]
  have hlen : (Composition.ones n).length = n := Composition.ones_length n
  constructor
  · rintro ⟨i, rfl⟩
    have hi : i.val < n := by
      have hlt := i.isLt
      omega
    rw [Composition.ones_sizeUpTo]
    omega
  · rintro ⟨hm1, hmn⟩
    refine ⟨⟨m - 1, by omega⟩, ?_⟩
    change (Composition.ones n).sizeUpTo (m - 1 + 1) = m
    rw [Composition.ones_sizeUpTo]
    omega

@[simp]
theorem partialSums_cast {m n : ℕ} (c : Composition m) (hmn : m = n) :
    partialSums (c.cast hmn) = partialSums c := by
  subst hmn
  rfl

/-- Predicate that all block sizes of `c : Composition n` lie in `J : Set ℕ`. -/
def HasPartsIn (J : Set ℕ) {n : ℕ} (c : Composition n) : Prop :=
  ∀ b ∈ c.blocks, b ∈ J

theorem hasPartsIn_def (J : Set ℕ) {n : ℕ} (c : Composition n) :
    HasPartsIn J c ↔ ∀ b ∈ c.blocks, b ∈ J := by
  rfl

theorem hasPartsIn_iff {J : Set ℕ} {n : ℕ} {c : Composition n} :
    HasPartsIn J c ↔ ∀ b ∈ c.blocks, b ∈ J := by
  rfl

@[simp]
theorem hasPartsIn_zero (J : Set ℕ) (c : Composition 0) : HasPartsIn J c := by
  rw [hasPartsIn_iff, (Composition.blocks_eq_nil c).mpr rfl]
  simp

@[simp]
theorem hasPartsIn_single_iff {J : Set ℕ} {n : ℕ} (hn : 0 < n) :
    HasPartsIn J (Composition.single n hn) ↔ n ∈ J := by
  simp [HasPartsIn]

@[simp]
theorem hasPartsIn_ones_iff {J : Set ℕ} {n : ℕ} :
    HasPartsIn J (Composition.ones n) ↔ n = 0 ∨ 1 ∈ J := by
  rw [hasPartsIn_iff, Composition.ones_blocks]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp [Nat.ne_of_gt hn]

@[simp]
theorem hasPartsIn_append_iff {J : Set ℕ} {m n : ℕ} {c₁ : Composition m} {c₂ : Composition n} :
    HasPartsIn J (c₁.append c₂) ↔ HasPartsIn J c₁ ∧ HasPartsIn J c₂ := by
  simp only [HasPartsIn, Composition.append, List.mem_append]
  exact ⟨fun h ↦ ⟨fun b hb ↦ h b (Or.inl hb), fun b hb ↦ h b (Or.inr hb)⟩,
    fun ⟨h1, h2⟩ b hb ↦ hb.elim (h1 b) (h2 b)⟩

@[simp]
theorem hasPartsIn_cast_iff {J : Set ℕ} {m n : ℕ} {c : Composition m} (hmn : m = n) :
    HasPartsIn J (c.cast hmn) ↔ HasPartsIn J c := by
  subst hmn
  rfl

/-- Monotonicity of `HasPartsIn` in the allowed part-size set `J`. -/
theorem HasPartsIn.mono {J₁ J₂ : Set ℕ} (hJ : J₁ ⊆ J₂) {n : ℕ} {c : Composition n}
    (hc : HasPartsIn J₁ c) : HasPartsIn J₂ c :=
  fun b hb ↦ hJ (hc b hb)

/-- Scale a part-size set `J : Set ℕ` by `c : ℕ`: `cJ = {c * j | j ∈ J}`. -/
def scalePartSet (c : ℕ) (J : Set ℕ) : Set ℕ :=
  (c * ·) '' J

theorem scalePartSet_def (c : ℕ) (J : Set ℕ) :
    scalePartSet c J = (c * ·) '' J := by
  rfl

@[simp]
theorem mem_scalePartSet_iff {c x : ℕ} {J : Set ℕ} :
    x ∈ scalePartSet c J ↔ ∃ j ∈ J, c * j = x := by
  rfl

@[simp]
theorem scalePartSet_empty (c : ℕ) : scalePartSet c ∅ = ∅ := by
  simp [scalePartSet]

@[simp]
theorem scalePartSet_singleton (c a : ℕ) : scalePartSet c {a} = {c * a} := by
  simp [scalePartSet]

@[simp]
theorem scalePartSet_insert (c a : ℕ) (J : Set ℕ) :
    scalePartSet c (insert a J) = insert (c * a) (scalePartSet c J) := by
  simp [scalePartSet, Set.image_insert_eq]

private lemma sum_map_mul_left (c : ℕ) : ∀ L : List ℕ, (L.map (c * ·)).sum = c * L.sum
  | [] => by simp
  | x :: xs => by
    simp [sum_map_mul_left c xs, Nat.mul_add]

/-- Inflate a composition `lam : Composition n` by a positive factor `c`, multiplying each block
size by `c` to obtain a composition of `c * n`. -/
def scaleComposition (c : ℕ) (hc : 0 < c) {n : ℕ} (lam : Composition n) : Composition (c * n) where
  blocks := lam.blocks.map (c * ·)
  blocks_pos := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
    exact Nat.mul_pos hc (lam.blocks_pos ha)
  blocks_sum := by
    rw [sum_map_mul_left, lam.blocks_sum]

@[simp]
theorem blocks_scaleComposition (c : ℕ) (hc : 0 < c) {n : ℕ} (lam : Composition n) :
    (scaleComposition c hc lam).blocks = lam.blocks.map (c * ·) := by
  rfl

@[simp]
theorem length_scaleComposition (c : ℕ) (hc : 0 < c) {n : ℕ} (lam : Composition n) :
    (scaleComposition c hc lam).length = lam.length := by
  simp [Composition.length, scaleComposition]

@[simp]
theorem blocksFun_scaleComposition (c : ℕ) (hc : 0 < c) {n : ℕ} (lam : Composition n)
    (i : Fin (scaleComposition c hc lam).length) :
    (scaleComposition c hc lam).blocksFun i =
      c * lam.blocksFun ⟨i.val, by simpa using i.isLt⟩ := by
  simp [Composition.blocksFun, blocks_scaleComposition]

@[simp]
theorem sizeUpTo_scaleComposition (c : ℕ) (hc : 0 < c) {n : ℕ} (lam : Composition n) (i : ℕ) :
    (scaleComposition c hc lam).sizeUpTo i = c * lam.sizeUpTo i := by
  simp [Composition.sizeUpTo, scaleComposition, ← List.map_take, sum_map_mul_left]

@[simp]
theorem hasPartsIn_scaleComposition_iff {c : ℕ} (hc : 0 < c) {J : Set ℕ} {n : ℕ}
    {lam : Composition n} :
    HasPartsIn (scalePartSet c J) (scaleComposition c hc lam) ↔ HasPartsIn J lam := by
  simp only [HasPartsIn, blocks_scaleComposition, List.forall_mem_map, mem_scalePartSet_iff]
  constructor
  · intro h b hb
    rcases h b hb with ⟨j, hj, hcj⟩
    have hbj : j = b := Nat.eq_of_mul_eq_mul_left hc hcj
    rwa [← hbj]
  · exact fun h b hb ↦ ⟨b, h b hb, rfl⟩

/-- First block size `\lambda_1` of a composition `c : Composition n` (returning `0` if `n = 0`). -/
@[expose] def firstPart {n : ℕ} (c : Composition n) : ℕ :=
  c.blocks.headD 0

theorem firstPart_def {n : ℕ} (c : Composition n) :
    firstPart c = c.blocks.headD 0 :=
  rfl

@[simp]
theorem firstPart_zero (c : Composition 0) : firstPart c = 0 := by
  rw [firstPart_def, (Composition.blocks_eq_nil c).mpr rfl]
  rfl

@[simp]
theorem firstPart_single {n : ℕ} (hn : 0 < n) :
    firstPart (Composition.single n hn) = n := by
  simp [firstPart]

@[simp]
theorem firstPart_append_of_pos {m n : ℕ} (hm : 0 < m) (c₁ : Composition m)
    (c₂ : Composition n) :
    firstPart (c₁.append c₂) = firstPart c₁ := by
  rcases h : c₁.blocks with _ | ⟨b, bs⟩
  · exfalso
    have hm0 := (Composition.blocks_eq_nil c₁).mp h
    omega
  · simp [firstPart, Composition.append, h]

/-- For `1 ≤ n`, `firstPart c` belongs to `c.blocks`. -/
theorem firstPart_mem_blocks {n : ℕ} (c : Composition n) (hn : 1 ≤ n) :
    firstPart c ∈ c.blocks := by
  rcases h : c.blocks with _ | ⟨b, bs⟩
  · exfalso
    have hn0 := (Composition.blocks_eq_nil c).mp h
    omega
  · simp [firstPart, h]

/-! ### General-linear seaweed Lie subalgebra `\mathfrak{p}_n \frac{\lambda}{\mu}` -/

/-- Monotonicity of `Composition.index`: if `i ≤ j` in `Fin n`, then `c.index i ≤ c.index j`. -/
theorem monotone_composition_index {n : ℕ} (c : Composition n) :
    Monotone c.index := by
  intro i j hij
  by_contra hlt
  push Not at hlt
  have h1 : (j : ℕ) < c.sizeUpTo ((c.index j : ℕ) + 1) := c.lt_sizeUpTo_index_succ j
  have h2 : c.sizeUpTo ((c.index j : ℕ) + 1) ≤ c.sizeUpTo (c.index i) :=
    c.monotone_sizeUpTo (by omega)
  have h3 : c.sizeUpTo (c.index i) ≤ (i : ℕ) := c.sizeUpTo_index_le i
  have hij' : (i : ℕ) ≤ (j : ℕ) := hij
  omega

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The seaweed Lie subalgebra `\mathfrak{p}_n \frac{\lambda}{\mu}` of `\mathfrak{gl}_n(R)`
(`Matrix (Fin n) (Fin n) R`) associated to compositions `lam, mu : Composition n`, consisting of
matrices whose nonzero entries strictly above the diagonal lie in diagonal blocks of `lam` and
whose nonzero entries strictly below the diagonal lie in diagonal blocks of `mu`. -/
def glSeaweed {n : ℕ} (lam mu : Composition n) (R : Type*) [CommRing R] :
    LieSubalgebra R (Matrix (Fin n) (Fin n) R) where
  carrier := {M |
    (∀ i j : Fin n, i < j → lam.index i ≠ lam.index j → M i j = 0) ∧
    (∀ i j : Fin n, j < i → mu.index i ≠ mu.index j → M i j = 0)}
  zero_mem' := ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  add_mem' {X Y} hX hY :=
    ⟨fun i j hij hne ↦ by simp [hX.1 i j hij hne, hY.1 i j hij hne],
     fun i j hji hne ↦ by simp [hX.2 i j hji hne, hY.2 i j hji hne]⟩
  smul_mem' r {X} hX :=
    ⟨fun i j hij hne ↦ by simp [hX.1 i j hij hne],
     fun i j hji hne ↦ by simp [hX.2 i j hji hne]⟩
  lie_mem' {X Y} hX hY := by
    have toPar : ∀ {U : Matrix (Fin n) (Fin n) R},
        ((∀ i j : Fin n, i < j → lam.index i ≠ lam.index j → U i j = 0) ∧
         (∀ i j : Fin n, j < i → mu.index i ≠ mu.index j → U i j = 0)) ↔
        ((∀ i j : Fin n, ¬ lam.index j ≤ lam.index i → U i j = 0) ∧
         (∀ i j : Fin n, ¬ mu.index i ≤ mu.index j → U i j = 0)) := by
      intro U
      constructor
      · intro h
        refine ⟨fun i j hnl ↦ ?_, fun i j hnm ↦ ?_⟩
        · by_cases hij : i < j
          · exact h.1 i j hij fun heq ↦ hnl (le_of_eq heq.symm)
          · exact absurd (monotone_composition_index lam (not_lt.mp hij)) hnl
        · by_cases hji : j < i
          · exact h.2 i j hji fun heq ↦ hnm (le_of_eq heq)
          · exact absurd (monotone_composition_index mu (not_lt.mp hji)) hnm
      · intro h
        refine ⟨fun i j hij hne ↦ h.1 i j fun hle ↦
          hne (le_antisymm (monotone_composition_index lam (le_of_lt hij)) hle),
          fun i j hji hne ↦ h.2 i j fun hle ↦
          hne (le_antisymm hle (monotone_composition_index mu (le_of_lt hji)))⟩
    simp only [Set.mem_ofPred_eq] at hX hY ⊢
    rw [toPar] at hX hY ⊢
    have hmul : ∀ U V : Matrix (Fin n) (Fin n) R,
        (∀ i j, ¬ lam.index j ≤ lam.index i → U i j = 0) →
        (∀ i j, ¬ lam.index j ≤ lam.index i → V i j = 0) →
        ∀ i j, ¬ lam.index j ≤ lam.index i → (U * V) i j = 0 := by
      intro U V hU hV i j hij
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hki : lam.index k ≤ lam.index i
      · simp [hV k j fun hjk ↦ hij (hjk.trans hki)]
      · simp [hU i k hki]
    have hmul' : ∀ U V : Matrix (Fin n) (Fin n) R,
        (∀ i j, ¬ mu.index i ≤ mu.index j → U i j = 0) →
        (∀ i j, ¬ mu.index i ≤ mu.index j → V i j = 0) →
        ∀ i j, ¬ mu.index i ≤ mu.index j → (U * V) i j = 0 := by
      intro U V hU hV i j hij
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hik : mu.index i ≤ mu.index k
      · simp [hV k j fun hkj ↦ hij (hik.trans hkj)]
      · simp [hU i k hik]
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [Ring.lie_def, Matrix.sub_apply, hmul X Y hX.1 hY.1 i j hij,
        hmul Y X hY.1 hX.1 i j hij, sub_self]
    · rw [Ring.lie_def, Matrix.sub_apply, hmul' X Y hX.2 hY.2 i j hij,
        hmul' Y X hY.2 hX.2 i j hij, sub_self]

@[simp]
theorem mem_glSeaweed_iff {n : ℕ} {lam mu : Composition n} {R : Type*} [CommRing R]
    {M : Matrix (Fin n) (Fin n) R} :
    M ∈ glSeaweed lam mu R ↔
      (∀ i j : Fin n, i < j → lam.index i ≠ lam.index j → M i j = 0) ∧
      (∀ i j : Fin n, j < i → mu.index i ≠ mu.index j → M i j = 0) := by
  rfl

/-- Equivalent block-parabolic characterization of `glSeaweed lam mu R`. -/
theorem mem_glSeaweed_iff_parabolic {n : ℕ} {lam mu : Composition n} {R : Type*} [CommRing R]
    {M : Matrix (Fin n) (Fin n) R} :
    M ∈ glSeaweed lam mu R ↔
      (∀ i j : Fin n, ¬ lam.index j ≤ lam.index i → M i j = 0) ∧
      (∀ i j : Fin n, ¬ mu.index i ≤ mu.index j → M i j = 0) := by
  rw [mem_glSeaweed_iff (R := R)]
  constructor
  · intro h
    refine ⟨fun i j hnl ↦ ?_, fun i j hnm ↦ ?_⟩
    · by_cases hij : i < j
      · exact h.1 i j hij fun heq ↦ hnl (le_of_eq heq.symm)
      · exact absurd (monotone_composition_index lam (not_lt.mp hij)) hnl
    · by_cases hji : j < i
      · exact h.2 i j hji fun heq ↦ hnm (le_of_eq heq)
      · exact absurd (monotone_composition_index mu (not_lt.mp hji)) hnm
  · intro h
    refine ⟨fun i j hij hne ↦ h.1 i j fun hle ↦
      hne (le_antisymm (monotone_composition_index lam (le_of_lt hij)) hle),
      fun i j hji hne ↦ h.2 i j fun hle ↦
      hne (le_antisymm hle (monotone_composition_index mu (le_of_lt hji)))⟩

/-- Intersecting `glSeaweed lam mu R` with `\mathfrak{sl}_n(R)` recovers
`LieAlgebra.SpecialLinear.seaweed mu.index lam.index R`. -/
theorem comap_sl_glSeaweed {n : ℕ} (lam mu : Composition n) (R : Type*) [CommRing R] :
    (glSeaweed lam mu R).comap (LieAlgebra.SpecialLinear.sl (Fin n) R).incl =
      LieAlgebra.SpecialLinear.seaweed mu.index lam.index R := by
  ext X
  rw [LieSubalgebra.mem_comap, LieSubalgebra.coe_incl, mem_glSeaweed_iff_parabolic (R := R),
    LieAlgebra.SpecialLinear.mem_seaweed_iff, and_comm]

/-! ### Seaweed meanders and computable nested block-arc involutions -/

/-- A seaweed meander `\frac{\lambda}{\mu}` on `n` nodes (`\mathcal{M}_n`), specified by its upper
composition `upper : Composition n` and lower composition `lower : Composition n`. -/
@[ext]
structure Meander (n : ℕ) where
  /-- Upper composition `\lambda \vdash n` determining the nested arcs above the nodes. -/
  upper : Composition n
  /-- Lower composition `\mu \vdash n` determining the nested arcs below the nodes. -/
  lower : Composition n
  deriving DecidableEq

/-- Equivalence between `Meander n` and `Composition n × Composition n`. -/
def Meander.equivProd (n : ℕ) : Meander n ≃ Composition n × Composition n where
  toFun M := (M.upper, M.lower)
  invFun p := ⟨p.1, p.2⟩
  left_inv M := by cases M; rfl
  right_inv p := by cases p; rfl

@[simp]
theorem Meander.equivProd_apply {n : ℕ} (M : Meander n) :
    Meander.equivProd n M = (M.upper, M.lower) := by
  rfl

@[simp]
theorem Meander.equivProd_symm_apply {n : ℕ} (p : Composition n × Composition n) :
    (Meander.equivProd n).symm p = ⟨p.1, p.2⟩ := by
  rfl

/-- Finite-type instance on `Meander n` via `Composition n × Composition n`. -/
instance instFintypeMeander (n : ℕ) : Fintype (Meander n) :=
  Fintype.ofEquiv (Composition n × Composition n) (Meander.equivProd n).symm

/-- Exact cardinality of `Meander n`: `1` at `n = 0` and `4 ^ (n - 1)` for `n ≥ 1`. -/
theorem card_meander {n : ℕ} :
    Fintype.card (Meander n) = if n = 0 then 1 else 4 ^ (n - 1) := by
  rw [Fintype.card_congr (Meander.equivProd n), Fintype.card_prod, composition_card]
  split_ifs with hn
  · subst hn
    rfl
  · calc 2 ^ (n - 1) * 2 ^ (n - 1)
        = (2 * 2) ^ (n - 1) := (Nat.mul_pow 2 2 (n - 1)).symm
      _ = 4 ^ (n - 1) := rfl

/-- For `n ≥ 1`, `|\mathcal{M}_n| = 4^{n - 1}`. -/
theorem card_meander_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (Meander n) = 4 ^ (n - 1) := by
  rw [card_meander, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)]

@[simp]
theorem card_meander_zero : Fintype.card (Meander 0) = 1 := by
  rw [card_meander]
  rfl

/-- Swap the upper and lower compositions of a meander:
`\frac{\lambda}{\mu} \mapsto \frac{\mu}{\lambda}`. -/
@[expose] def Meander.swap {n : ℕ} (M : Meander n) : Meander n :=
  ⟨M.lower, M.upper⟩

@[simp]
theorem Meander.swap_upper {n : ℕ} (M : Meander n) : M.swap.upper = M.lower :=
  rfl

@[simp]
theorem Meander.swap_lower {n : ℕ} (M : Meander n) : M.swap.lower = M.upper :=
  rfl

@[simp]
theorem Meander.swap_swap {n : ℕ} (M : Meander n) : M.swap.swap = M := by
  cases M
  rfl

/-- Computable nested block-arc index map induced by a block list `L : List ℕ`: within each block
of size `b`, local position `k < b` is paired with `b - 1 - k`. -/
@[expose] def listArcVal : List ℕ → ℕ → ℕ
  | [], k => k
  | b :: bs, k =>
    if k < b then b - 1 - k
    else b + listArcVal bs (k - b)

@[simp]
theorem listArcVal_nil (k : ℕ) : listArcVal [] k = k :=
  rfl

@[simp]
theorem listArcVal_cons (b : ℕ) (bs : List ℕ) (k : ℕ) :
    listArcVal (b :: bs) k =
      if k < b then b - 1 - k else b + listArcVal bs (k - b) :=
  rfl

/-- `listArcVal L` maps `[0, L.sum)` into `[0, L.sum)`. -/
theorem listArcVal_lt : ∀ {L : List ℕ} {k : ℕ}, k < L.sum → listArcVal L k < L.sum
  | [], _, hk => by simp at hk
  | b :: bs, k, hk => by
    simp only [List.sum_cons] at hk ⊢
    by_cases hkb : k < b
    · simp only [listArcVal_cons, hkb, ↓reduceIte]
      omega
    · simp only [listArcVal_cons, hkb, ↓reduceIte]
      have hsub : k - b < bs.sum := by omega
      have ih := listArcVal_lt hsub
      omega

/-- `listArcVal L` is an involution on `[0, L.sum)`. -/
theorem listArcVal_involutive :
    ∀ {L : List ℕ} {k : ℕ}, k < L.sum → listArcVal L (listArcVal L k) = k
  | [], _, hk => by simp at hk
  | b :: bs, k, hk => by
    simp only [List.sum_cons] at hk
    by_cases hkb : k < b
    · have hlt : b - 1 - k < b := by omega
      simp only [listArcVal_cons, hkb, ↓reduceIte, hlt]
      omega
    · have hsub : k - b < bs.sum := by omega
      have hge : ¬ b + listArcVal bs (k - b) < b := by omega
      simp only [listArcVal_cons, hkb, ↓reduceIte, hge]
      have hadd : b + listArcVal bs (k - b) - b = listArcVal bs (k - b) := by omega
      rw [hadd, listArcVal_involutive hsub]
      omega

/-- Concatenation formula for `listArcVal (L₁ ++ L₂)`. -/
theorem listArcVal_append :
    ∀ (L₁ L₂ : List ℕ) (k : ℕ),
      listArcVal (L₁ ++ L₂) k =
        if k < L₁.sum then listArcVal L₁ k else L₁.sum + listArcVal L₂ (k - L₁.sum)
  | [], L₂, k => by simp
  | b :: bs, L₂, k => by
    simp only [List.cons_append, List.sum_cons]
    by_cases hkb : k < b
    · have hlt : k < b + bs.sum := by omega
      simp [hkb, hlt]
    · simp only [listArcVal_cons, hkb, ↓reduceIte]
      rw [listArcVal_append bs L₂ (k - b)]
      by_cases hkbs : k < b + bs.sum
      · have hsub : k - b < bs.sum := by omega
        simp [hkbs, hsub]
      · have hsub : ¬ k - b < bs.sum := by omega
        have harg : k - b - bs.sum = k - (b + bs.sum) := by omega
        simp only [hkbs, hsub, ↓reduceIte, harg]
        omega

/-- Scaling formula for `listArcVal (L.map (c * ·))`: inflating every block by `c > 0` maps
`c * q + r` (`q < L.sum`, `r < c`) to `c * listArcVal L q + (c - 1 - r)`. -/
theorem listArcVal_map_mul {c : ℕ} (hc : 0 < c) :
    ∀ (L : List ℕ) {q r : ℕ}, q < L.sum → r < c →
      listArcVal (L.map (c * ·)) (c * q + r) = c * listArcVal L q + (c - 1 - r)
  | [], _, _, hq, _ => by simp at hq
  | b :: bs, q, r, hq, hr => by
    simp only [List.sum_cons] at hq
    simp only [List.map_cons]
    by_cases hqb : q < b
    · have hlt : c * q + r < c * b := by
        have hle : q + 1 ≤ b := hqb
        have hmul : c * (q + 1) ≤ c * b := Nat.mul_le_mul_left c hle
        linarith
      simp only [listArcVal_cons, hqb, hlt, ↓reduceIte]
      have h2 : c * (b - 1 - q) + c * q + c = c * b := by
        have hb1 : b - 1 - q + q + 1 = b := by omega
        calc c * (b - 1 - q) + c * q + c
            = c * (b - 1 - q + q + 1) := by ring
          _ = c * b := by rw [hb1]
      omega
    · have hnotlt : ¬ c * q + r < c * b := by
        have hle : b ≤ q := Nat.le_of_not_lt hqb
        have hmul : c * b ≤ c * q := Nat.mul_le_mul_left c hle
        omega
      simp only [listArcVal_cons, hqb, hnotlt, ↓reduceIte]
      have hsub : c * q + r - c * b = c * (q - b) + r := by
        have hle : b ≤ q := Nat.le_of_not_lt hqb
        have hmul : c * (q - b) + c * b = c * q := by
          calc c * (q - b) + c * b = c * (q - b + b) := by ring
            _ = c * q := by rw [Nat.sub_add_cancel hle]
        omega
      rw [hsub, listArcVal_map_mul hc bs (by omega) hr]
      ring

private lemma listArcVal_take_sum :
    ∀ (L : List ℕ) (i : ℕ) (hi : i < L.length) (k : ℕ), k < L[i] →
      listArcVal L ((L.take i).sum + k) = (L.take i).sum + (L[i] - 1 - k)
  | [], _, hi, _, _ => by simp at hi
  | b :: bs, 0, _, k, hk => by
    simp only [List.take_zero, List.sum_nil, zero_add, List.getElem_cons_zero] at hk ⊢
    simp [hk]
  | b :: bs, i + 1, hi, k, hk => by
    simp only [List.length_cons] at hi
    simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ] at hk ⊢
    have hnotlt : ¬ b + (bs.take i).sum + k < b := by omega
    have hsub : b + (bs.take i).sum + k - b = (bs.take i).sum + k := by omega
    simp only [listArcVal_cons, hnotlt, ↓reduceIte, hsub]
    rw [listArcVal_take_sum bs i (by omega) k hk]
    omega

/-- The computable nested block-arc involution on `Fin n` induced by `c : Composition n`: within
each block `i : Fin c.length` of size `b = c.blocksFun i`, local node `j` is paired with `j.rev`
(`b - 1 - j`). -/
@[expose] def compArcPerm {n : ℕ} (c : Composition n) : Equiv.Perm (Fin n) where
  toFun v := ⟨listArcVal c.blocks v.val, by
    have hv : v.val < c.blocks.sum := by simp [c.blocks_sum]
    simpa [c.blocks_sum] using listArcVal_lt hv⟩
  invFun v := ⟨listArcVal c.blocks v.val, by
    have hv : v.val < c.blocks.sum := by simp [c.blocks_sum]
    simpa [c.blocks_sum] using listArcVal_lt hv⟩
  left_inv v := by
    apply Fin.ext
    dsimp
    exact listArcVal_involutive (by simp [c.blocks_sum])
  right_inv v := by
    apply Fin.ext
    dsimp
    exact listArcVal_involutive (by simp [c.blocks_sum])

@[simp]
theorem coe_compArcPerm_apply {n : ℕ} (c : Composition n) (v : Fin n) :
    (compArcPerm c v : ℕ) = listArcVal c.blocks v.val :=
  rfl

@[simp]
theorem compArcPerm_embedding {n : ℕ} (c : Composition n) (i : Fin c.length)
    (j : Fin (c.blocksFun i)) :
    compArcPerm c (c.embedding i j) = c.embedding i j.rev := by
  apply Fin.ext
  rw [coe_compArcPerm_apply, Composition.coe_embedding, Composition.coe_embedding, Fin.val_rev]
  have hj : j.val < c.blocks[i.val] := j.isLt
  have htake := listArcVal_take_sum c.blocks i.val i.isLt j.val hj
  change listArcVal c.blocks (c.sizeUpTo i.val + j.val) =
    c.sizeUpTo i.val + (c.blocksFun i - (j.val + 1))
  change listArcVal c.blocks (c.sizeUpTo i.val + j.val) =
    c.sizeUpTo i.val + (c.blocksFun i - 1 - j.val) at htake
  omega

/-- Explicit evaluation of `compArcPerm c` at any node `v : Fin n` via `c.embedding`. -/
theorem compArcPerm_apply {n : ℕ} (c : Composition n) (v : Fin n) :
    compArcPerm c v = c.embedding (c.index v) (c.invEmbedding v).rev := by
  conv_lhs => rw [← c.embedding_comp_inv v]
  rw [compArcPerm_embedding]

/-- Block-coordinate value formula for `compArcPerm c v`. -/
theorem compArcPerm_val {n : ℕ} (c : Composition n) (v : Fin n) :
    (compArcPerm c v : ℕ) =
      c.sizeUpTo (c.index v) +
        (c.blocksFun (c.index v) - 1 - (v.val - c.sizeUpTo (c.index v))) := by
  rw [compArcPerm_apply, Composition.coe_embedding, Fin.val_rev, Composition.coe_invEmbedding]
  omega

@[simp]
theorem compArcPerm_apply_apply {n : ℕ} (c : Composition n) (v : Fin n) :
    compArcPerm c (compArcPerm c v) = v :=
  (compArcPerm c).left_inv v

/-- `compArcPerm c` is an involution on `Fin n`. -/
theorem compArcPerm_involutive {n : ℕ} (c : Composition n) :
    Function.Involutive (compArcPerm c) :=
  compArcPerm_apply_apply c

@[simp]
theorem compArcPerm_symm {n : ℕ} (c : Composition n) :
    (compArcPerm c).symm = compArcPerm c :=
  rfl

private lemma listArcVal_replicate_one :
    ∀ (m k : ℕ), k < m → listArcVal (List.replicate m 1) k = k
  | 0, _, hk => by omega
  | m + 1, 0, _ => by simp [List.replicate_succ]
  | m + 1, k + 1, hk => by
    have hnot : ¬ k + 1 < 1 := by omega
    simp only [List.replicate_succ, listArcVal_cons, hnot, ↓reduceIte, Nat.add_sub_cancel]
    rw [listArcVal_replicate_one m k (by omega)]
    omega

@[simp]
theorem compArcPerm_ones (n : ℕ) :
    compArcPerm (Composition.ones n) = Equiv.refl (Fin n) := by
  ext v
  rw [coe_compArcPerm_apply, Composition.ones_blocks]
  exact listArcVal_replicate_one n v.val v.isLt

@[simp]
theorem compArcPerm_single {n : ℕ} (hn : 0 < n) (v : Fin n) :
    compArcPerm (Composition.single n hn) v = v.rev := by
  apply Fin.ext
  have hv : v.val < n := v.isLt
  rw [coe_compArcPerm_apply, Fin.val_rev]
  change listArcVal [n] v.val = n - (v.val + 1)
  simp only [listArcVal_cons, hv, ↓reduceIte]
  omega

/-- Upper arc involution of `M : Meander n`. -/
@[expose] def Meander.upperArc {n : ℕ} (M : Meander n) : Equiv.Perm (Fin n) :=
  compArcPerm M.upper

/-- Lower arc involution of `M : Meander n`. -/
@[expose] def Meander.lowerArc {n : ℕ} (M : Meander n) : Equiv.Perm (Fin n) :=
  compArcPerm M.lower

theorem Meander.upperArc_def {n : ℕ} (M : Meander n) : M.upperArc = compArcPerm M.upper :=
  rfl

theorem Meander.lowerArc_def {n : ℕ} (M : Meander n) : M.lowerArc = compArcPerm M.lower :=
  rfl

@[simp]
theorem Meander.upperArc_apply_apply {n : ℕ} (M : Meander n) (v : Fin n) :
    M.upperArc (M.upperArc v) = v :=
  compArcPerm_apply_apply M.upper v

@[simp]
theorem Meander.lowerArc_apply_apply {n : ℕ} (M : Meander n) (v : Fin n) :
    M.lowerArc (M.lowerArc v) = v :=
  compArcPerm_apply_apply M.lower v

@[simp]
theorem Meander.swap_upperArc {n : ℕ} (M : Meander n) : M.swap.upperArc = M.lowerArc :=
  rfl

@[simp]
theorem Meander.swap_lowerArc {n : ℕ} (M : Meander n) : M.swap.lowerArc = M.upperArc :=
  rfl

/-! ### Direct sum, inflation, and indecomposability -/

/-- Direct sum `M₁ ⊕ M₂ = \frac{\lambda_1 | \lambda_2}{\mu_1 | \mu_2}` of two meanders. -/
def Meander.directSum {n m : ℕ} (M₁ : Meander n) (M₂ : Meander m) : Meander (n + m) where
  upper := M₁.upper.append M₂.upper
  lower := M₁.lower.append M₂.lower

@[simp]
theorem Meander.directSum_upper {n m : ℕ} (M₁ : Meander n) (M₂ : Meander m) :
    (M₁.directSum M₂).upper = M₁.upper.append M₂.upper := by
  rfl

@[simp]
theorem Meander.directSum_lower {n m : ℕ} (M₁ : Meander n) (M₂ : Meander m) :
    (M₁.directSum M₂).lower = M₁.lower.append M₂.lower := by
  rfl

/-- Cast `Meander m` along `m = n`. -/
def Meander.cast {m n : ℕ} (M : Meander m) (hmn : m = n) : Meander n where
  upper := M.upper.cast hmn
  lower := M.lower.cast hmn

@[simp]
theorem Meander.cast_rfl {n : ℕ} (M : Meander n) : M.cast rfl = M := by
  cases M
  rfl

@[simp]
theorem Meander.cast_upper {m n : ℕ} (M : Meander m) (hmn : m = n) :
    (M.cast hmn).upper = M.upper.cast hmn := by
  rfl

@[simp]
theorem Meander.cast_lower {m n : ℕ} (M : Meander m) (hmn : m = n) :
    (M.cast hmn).lower = M.lower.cast hmn := by
  rfl

/-- Inflation `\frac{c\lambda}{c\mu} \in \mathcal{M}_{cn}` of `M : Meander n` by `c > 0`. -/
def Meander.inflate (c : ℕ) (hc : 0 < c) {n : ℕ} (M : Meander n) : Meander (c * n) where
  upper := scaleComposition c hc M.upper
  lower := scaleComposition c hc M.lower

@[simp]
theorem Meander.inflate_upper (c : ℕ) (hc : 0 < c) {n : ℕ} (M : Meander n) :
    (M.inflate c hc).upper = scaleComposition c hc M.upper := by
  rfl

@[simp]
theorem Meander.inflate_lower (c : ℕ) (hc : 0 < c) {n : ℕ} (M : Meander n) :
    (M.inflate c hc).lower = scaleComposition c hc M.lower := by
  rfl

/-- A meander `M : Meander n` is decomposable if it is the direct sum of two strictly smaller
nonempty meanders. -/
def Meander.IsDecomposable {n : ℕ} (M : Meander n) : Prop :=
  ∃ (a b : ℕ) (hab : a + b = n), 0 < a ∧ 0 < b ∧
    ∃ (M₁ : Meander a) (M₂ : Meander b), (M₁.directSum M₂).cast hab = M

theorem Meander.isDecomposable_def {n : ℕ} (M : Meander n) :
    M.IsDecomposable ↔
      ∃ (a b : ℕ) (hab : a + b = n), 0 < a ∧ 0 < b ∧
        ∃ (M₁ : Meander a) (M₂ : Meander b), (M₁.directSum M₂).cast hab = M := by
  rfl

/-- A nonempty meander `M : Meander n` (`1 ≤ n`) is indecomposable if it is not decomposable. -/
def Meander.IsIndecomposable {n : ℕ} (M : Meander n) : Prop :=
  1 ≤ n ∧ ¬ M.IsDecomposable

theorem Meander.isIndecomposable_def {n : ℕ} (M : Meander n) :
    M.IsIndecomposable ↔ 1 ≤ n ∧ ¬ M.IsDecomposable := by
  rfl

@[simp]
theorem Meander.not_isIndecomposable_zero (M : Meander 0) : ¬ M.IsIndecomposable := by
  rw [Meander.isIndecomposable_def]
  omega

@[simp]
theorem Meander.isDecomposable_swap_iff {n : ℕ} (M : Meander n) :
    M.swap.IsDecomposable ↔ M.IsDecomposable := by
  have hdir : ∀ {n : ℕ} {X : Meander n}, X.IsDecomposable → X.swap.IsDecomposable := by
    rintro n X ⟨a, b, hab, ha, hb, M₁, M₂, hEq⟩
    refine ⟨a, b, hab, ha, hb, M₁.swap, M₂.swap, ?_⟩
    subst hab
    ext : 1
    · simpa using congr_arg Meander.lower hEq
    · simpa using congr_arg Meander.upper hEq
  exact ⟨fun h ↦ by simpa using hdir h, hdir⟩

@[simp]
theorem Meander.isIndecomposable_swap_iff {n : ℕ} (M : Meander n) :
    M.swap.IsIndecomposable ↔ M.IsIndecomposable := by
  simp [Meander.isIndecomposable_def]

/-- Predicate that both compositions of `M : Meander n` have all part sizes in `J : Set ℕ`. -/
def Meander.HasPartsIn (J : Set ℕ) {n : ℕ} (M : Meander n) : Prop :=
  Papers.arxiv_2512_05890.HasPartsIn J M.upper ∧
    Papers.arxiv_2512_05890.HasPartsIn J M.lower

theorem Meander.hasPartsIn_iff {J : Set ℕ} {n : ℕ} {M : Meander n} :
    M.HasPartsIn J ↔
      Papers.arxiv_2512_05890.HasPartsIn J M.upper ∧
        Papers.arxiv_2512_05890.HasPartsIn J M.lower := by
  rfl

@[simp]
theorem Meander.hasPartsIn_swap_iff {J : Set ℕ} {n : ℕ} {M : Meander n} :
    M.swap.HasPartsIn J ↔ M.HasPartsIn J :=
  and_comm

@[simp]
theorem Meander.hasPartsIn_directSum_iff {J : Set ℕ} {n m : ℕ} {M₁ : Meander n}
    {M₂ : Meander m} :
    (M₁.directSum M₂).HasPartsIn J ↔ M₁.HasPartsIn J ∧ M₂.HasPartsIn J := by
  simp only [Meander.hasPartsIn_iff, Meander.directSum_upper, Meander.directSum_lower,
    Papers.arxiv_2512_05890.hasPartsIn_append_iff]
  tauto

@[simp]
theorem Meander.hasPartsIn_cast_iff {J : Set ℕ} {m n : ℕ} {M : Meander m} (hmn : m = n) :
    (M.cast hmn).HasPartsIn J ↔ M.HasPartsIn J := by
  subst hmn
  rw [M.cast_rfl]

@[simp]
theorem Meander.hasPartsIn_inflate_iff {c : ℕ} (hc : 0 < c) {J : Set ℕ} {n : ℕ}
    {M : Meander n} :
    (M.inflate c hc).HasPartsIn (scalePartSet c J) ↔ M.HasPartsIn J := by
  rw [Meander.hasPartsIn_iff, Meander.hasPartsIn_iff, Meander.inflate_upper,
    Meander.inflate_lower, hasPartsIn_scaleComposition_iff hc, hasPartsIn_scaleComposition_iff hc]

/-! ### Partial-sum characterization of indecomposable meanders -/

private lemma split_composition_of_mem_partialSums {n : ℕ} (c : Composition n) {a : ℕ}
    (ha_mem : a ∈ partialSums c) (ha_lt : a < n) :
    ∃ (c₁ : Composition a) (c₂ : Composition (n - a)),
      (c₁.append c₂).cast (Nat.add_sub_of_le (le_of_lt ha_lt)) = c := by
  rcases mem_partialSums_iff.mp ha_mem with ⟨i, hi⟩
  have htake_sum : (c.blocks.take (i.val + 1)).sum = a := by
    simpa [Composition.sizeUpTo] using hi
  have hdrop_sum : (c.blocks.drop (i.val + 1)).sum = n - a := by
    have htot : (c.blocks.take (i.val + 1)).sum + (c.blocks.drop (i.val + 1)).sum = n := by
      rw [List.sum_take_add_sum_drop, c.blocks_sum]
    omega
  let c₁ : Composition a :=
    { blocks := c.blocks.take (i.val + 1)
      blocks_pos := fun hx ↦ c.blocks_pos (List.mem_of_mem_take hx)
      blocks_sum := htake_sum }
  let c₂ : Composition (n - a) :=
    { blocks := c.blocks.drop (i.val + 1)
      blocks_pos := fun hx ↦ c.blocks_pos (List.mem_of_mem_drop hx)
      blocks_sum := hdrop_sum }
  refine ⟨c₁, c₂, ?_⟩
  ext1
  simp [c₁, c₂, Composition.append]

private lemma mem_partialSums_append_left {a b : ℕ} (c₁ : Composition a) (c₂ : Composition b)
    (ha : 0 < a) :
    a ∈ partialSums (c₁.append c₂) := by
  have hlen : 0 < c₁.length := c₁.length_pos_iff.mpr ha
  have hlen_app : (c₁.append c₂).length = c₁.length + c₂.length := by
    simp [Composition.length, Composition.append]
  rw [mem_partialSums_iff]
  refine ⟨⟨c₁.length - 1, by omega⟩, ?_⟩
  change (c₁.append c₂).sizeUpTo (c₁.length - 1 + 1) = a
  have heq : c₁.length - 1 + 1 = c₁.length := by omega
  rw [heq]
  simp [Composition.sizeUpTo, Composition.append]

/-- A meander `M : Meander n` is decomposable iff `partialSums M.upper` and `partialSums M.lower`
share a partial sum strictly smaller than `n`. -/
theorem Meander.isDecomposable_iff_exists_common_lt {n : ℕ} (M : Meander n) :
    M.IsDecomposable ↔
      ∃ a < n, a ∈ partialSums M.upper ∧ a ∈ partialSums M.lower := by
  constructor
  · rintro ⟨a, b, hab, ha, _, M₁, M₂, hEq⟩
    subst hab
    refine ⟨a, by omega, ?_, ?_⟩
    · have hu : M.upper = M₁.upper.append M₂.upper := by
        simpa using (congr_arg Meander.upper hEq).symm
      rw [hu]
      exact mem_partialSums_append_left M₁.upper M₂.upper ha
    · have hl : M.lower = M₁.lower.append M₂.lower := by
        simpa using (congr_arg Meander.lower hEq).symm
      rw [hl]
      exact mem_partialSums_append_left M₁.lower M₂.lower ha
  · rintro ⟨a, ha_lt, hu, hl⟩
    have ha_pos : 1 ≤ a := (bounds_of_mem_partialSums hu).1
    rcases split_composition_of_mem_partialSums M.upper hu ha_lt with ⟨u₁, u₂, hu_eq⟩
    rcases split_composition_of_mem_partialSums M.lower hl ha_lt with ⟨l₁, l₂, hl_eq⟩
    refine ⟨a, n - a, Nat.add_sub_of_le (le_of_lt ha_lt), ha_pos, by omega,
      ⟨u₁, l₁⟩, ⟨u₂, l₂⟩, ?_⟩
    ext : 1
    · simpa using hu_eq
    · simpa using hl_eq

/-- Partial-sum characterization of indecomposability (`line 236`): for `1 ≤ n`, a meander
`M : Meander n` is indecomposable iff `PS(λ) ∩ PS(μ) = {n}`. -/
theorem Meander.isIndecomposable_iff_inter_partialSums {n : ℕ} {M : Meander n} (hn : 1 ≤ n) :
    M.IsIndecomposable ↔ partialSums M.upper ∩ partialSums M.lower = {n} := by
  rw [Meander.isIndecomposable_def, M.isDecomposable_iff_exists_common_lt]
  simp only [hn, true_and]
  push Not
  constructor
  · intro h
    ext a
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hu, hl⟩
      have hle : a ≤ n := (bounds_of_mem_partialSums hu).2
      by_contra hne
      exact h a (lt_of_le_of_ne hle hne) hu hl
    · rintro rfl
      exact ⟨self_mem_partialSums M.upper hn, self_mem_partialSums M.lower hn⟩
  · intro hInter a ha_lt hu hl
    have hmem : a ∈ partialSums M.upper ∩ partialSums M.lower := Finset.mem_inter.mpr ⟨hu, hl⟩
    rw [hInter, Finset.mem_singleton] at hmem
    omega

end Papers.arxiv_2512_05890
end
