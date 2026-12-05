module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Fuchs, Alexandre Kirillov,
   "Representations of the group of two-diagonal triangular matrices", arXiv:2507.03769,
   https://arxiv.org/abs/2507.03769v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03769.OrderedPartitions

import Mathlib.Data.Fintype.Card

/-!
# Even-Type Flocks of Ordered Partitions

Block-subdivision and odd-run-merging infrastructure together with the complete theory of even-type
flocks of ordered partitions (`EvenFlock n`), head/tail involutions (`evenToHead`, `evenToTail`),
dotted-boundary characterizations, refinement-interval partitions of even-type compositions, the
Fibonacci count $F_{n+1}$, and interval size $2^{k-1}$, proved under standard Lean axioms.

## Main declarations

- `IsEvenFlockTail`, `IsEvenFlockHead`, `isEvenFlockHead_iff`: predicates and structural
  decomposition for even-flock tails (`{1, 2}`-compositions) and heads.
- `evenToTail`, `evenToHead`, `evenToHead_boundary_castSucc_mem_iff`: head and tail projections and
  exact dotted-boundary characterization.
- `EvenFlock`, `evenFlockHeadEquiv`: canonical type of even-type flocks of `n` and equivalence with
  even-flock heads.
- `existsUnique_evenFlock_of_isEvenType`, `card_evenFlock`, `EvenFlock.card_carrier`: unique
  even-flock membership for even-type compositions, Fibonacci count `Nat.fib (n + 1)`, and Hasse
  cube cardinality `2 ^ (orbitHalfDim F.tail - 1)`.

## Source correspondence

Source file: `twodiagonal5new.tex` (`arXiv:2507.03769v1`),
Sections 5.3.1–5.3.3 (lines 1185–1358).
-/

public section

namespace Papers.arxiv_2507_03769

/-! ### Subdivision Boundaries and Block Merging Helpers -/

/-- Membership in `P.boundaries` expressed via `P.sizeUpTo`. -/
theorem mem_boundaries_iff_sizeUpTo {n : ℕ} (P : Composition n) (b : Fin (n + 1)) :
    b ∈ P.boundaries ↔ ∃ k ≤ P.length, P.sizeUpTo k = b.1 := by
  simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and, Fin.ext_iff,
    Composition.boundary]
  exact ⟨fun ⟨⟨k, hk⟩, hkb⟩ ↦ ⟨k, Nat.le_of_lt_succ hk, hkb⟩,
    fun ⟨k, hk, hkb⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hk⟩, hkb⟩⟩

private theorem boundary_castSucc_mem_iff_of_subdivision {n : ℕ} {P₁ P₂ : Composition n}
    {L : List (List ℕ)} (hsum : L.map List.sum = P₁.blocks)
    (hflat : L.flatten = P₂.blocks) (r : Fin P₂.length) :
    P₂.boundary r.castSucc ∈ P₁.boundaries ↔
      ∃ k < L.length, r.1 = (L.take k).flatten.length := by
  have hlen : L.length = P₁.length := by
    simpa [Composition.length] using congrArg List.length hsum
  have hpref : ∀ k ≤ L.length, P₂.sizeUpTo (L.take k).flatten.length = P₁.sizeUpTo k := fun k _ ↦ by
    have hsplit : P₂.blocks = (L.take k).flatten ++ (L.drop k).flatten := by
      rw [← hflat, ← List.flatten_append, List.take_append_drop]
    simp only [Composition.sizeUpTo]
    rw [hsplit, List.take_left, List.sum_flatten, List.map_take, hsum]
  rw [mem_boundaries_iff_sizeUpTo]
  constructor
  · rintro ⟨k, hk, hsz⟩
    change P₁.sizeUpTo k = P₂.sizeUpTo r.1 at hsz; rw [← hpref k (hlen ▸ hk)] at hsz
    have hfl_le : (L.take k).flatten.length ≤ P₂.length := by
      have hsp : P₂.blocks = (L.take k).flatten ++ (L.drop k).flatten := by
        rw [← hflat, ← List.flatten_append, List.take_append_drop]
      change (L.take k).flatten.length ≤ P₂.blocks.length; rw [hsp, List.length_append]; omega
    have hr_eq : r.1 = (L.take k).flatten.length := by
      rcases Nat.lt_trichotomy r.1 (L.take k).flatten.length with hlt | heq | hgt
      · have := P₂.monotone_sizeUpTo (show r.1 + 1 ≤ (L.take k).flatten.length by omega)
        have := P₂.sizeUpTo_strict_mono r.2; omega
      · exact heq
      · have := P₂.monotone_sizeUpTo (show (L.take k).flatten.length + 1 ≤ r.1 by omega)
        have := P₂.sizeUpTo_strict_mono (Nat.lt_of_lt_of_le hgt r.2.le); omega
    have hk_lt : k < L.length := by
      by_contra hge; have hkeq : k = L.length := by omega
      subst hkeq; rw [List.take_length, hflat] at hr_eq; exact absurd hr_eq (Nat.ne_of_lt r.2)
    exact ⟨k, hk_lt, hr_eq⟩
  · rintro ⟨k, hk, hr_eq⟩
    refine ⟨k, hlen ▸ Nat.le_of_lt hk, ?_⟩
    change P₁.sizeUpTo k = P₂.sizeUpTo r.1; rw [hr_eq, hpref k (Nat.le_of_lt hk)]

private theorem list_flatten_decomp {α : Type*} (L : List (List α)) {k : ℕ} (hk : k < L.length) :
    L.flatten = (L.take k).flatten ++ L[k] ++ (L.drop (k + 1)).flatten := by
  have htd := (List.take_append_drop k L).symm; rw [List.drop_eq_getElem_cons hk] at htd
  have hf := congrArg List.flatten htd
  simp only [List.flatten_append, List.flatten_cons, List.append_assoc] at hf ⊢; exact hf

/-- Index bound inside a flattened block subdivision. -/
theorem subdivision_index_lt {n : ℕ} {P₂ : Composition n} {L : List (List ℕ)}
    (hflat : L.flatten = P₂.blocks) {k : ℕ} (hk : k < L.length) {j : ℕ} (hj : j < L[k].length) :
    (L.take k).flatten.length + j < P₂.length := by
  change (L.take k).flatten.length + j < P₂.blocks.length
  rw [← hflat, list_flatten_decomp L hk, List.length_append, List.length_append]; omega

/-- Block value and boundary-membership criterion for a flattened subdivision. -/
theorem subdivision_get_and_boundary {n : ℕ} {P₁ P₂ : Composition n}
    {L : List (List ℕ)} (hne : ∀ u ∈ L, u ≠ []) (hsum : L.map List.sum = P₁.blocks)
    (hflat : L.flatten = P₂.blocks) {k : ℕ} (hk : k < L.length) {j : ℕ} (hj : j < L[k].length) :
    let r : Fin P₂.length := ⟨(L.take k).flatten.length + j, subdivision_index_lt hflat hk hj⟩
    P₂.blocksFun r = L[k][j] ∧ (P₂.boundary r.castSucc ∈ P₁.boundaries ↔ j = 0) := by
  intro r
  have hsplit : P₂.blocks = (L.take k).flatten ++ L[k] ++ (L.drop (k + 1)).flatten :=
    hflat.symm.trans (list_flatten_decomp L hk)
  have hget : P₂.blocksFun r = L[k][j] := by
    change P₂.blocks[r.1] = L[k][j]
    have h2 : r.1 < ((L.take k).flatten ++ L[k]).length := by
      rw [List.length_append]; dsimp [r]; omega
    have hg1 : P₂.blocks[r.1] = ((L.take k).flatten ++ L[k])[r.1] := by
      simp only [hsplit]; rw [List.getElem_append_left h2]
    have h1 : (L.take k).flatten.length ≤ r.1 := Nat.le_add_right _ _
    rw [hg1, List.getElem_append_right h1]; congr 1; dsimp [r]; omega
  refine ⟨hget, ?_⟩; rw [boundary_castSucc_mem_iff_of_subdivision hsum hflat]
  refine ⟨fun ⟨m, hm, hm_eq⟩ ↦ ?_, fun h0 ↦ ⟨k, hk, by simp [r, h0]⟩⟩
  change (L.take k).flatten.length + j = (L.take m).flatten.length at hm_eq
  have hmono : ∀ a b, a ≤ b → (L.take a).flatten.length ≤ (L.take b).flatten.length := by
    intro a b hab
    have ht : L.take b = L.take a ++ (L.drop a).take (b - a) := by
      conv_lhs => rw [show b = a + (b - a) by omega]
      rw [List.take_add]
    rw [ht, List.flatten_append, List.length_append]; omega
  rcases Nat.lt_trichotomy m k with hlt | rfl | hgt
  · have hpos : 0 < L[m].length := List.length_pos_iff.mpr (hne L[m] (List.getElem_mem hm))
    have hle := hmono (m + 1) k hlt
    rw [List.take_succ_eq_append_getElem hm, List.flatten_append, List.length_append,
      List.flatten_singleton] at hle; omega
  · omega
  · have hle := hmono (k + 1) m hgt
    rw [List.take_succ_eq_append_getElem hk, List.flatten_append, List.length_append,
      List.flatten_singleton] at hle; omega

/-- Coordinates `(k, j)` in a list of blocks for an index in its flatten. -/
theorem exists_subdivision_coords {L : List (List ℕ)} (r : ℕ)
    (hr : r < L.flatten.length) :
    ∃ k, ∃ hk : k < L.length, ∃ j, ∃ _ : j < L[k].length,
      r = (L.take k).flatten.length + j := by
  induction L generalizing r with
  | nil => simp at hr
  | cons u us ih =>
    simp only [List.flatten_cons, List.length_append] at hr
    by_cases hru : r < u.length
    · exact ⟨0, by simp, r, hru, by simp⟩
    · obtain ⟨k, hk, j, hj, heq⟩ := ih (r - u.length) (by omega)
      refine ⟨k + 1, Nat.succ_lt_succ hk, j, by simpa using hj, ?_⟩
      simp only [List.take_succ_cons, List.flatten_cons, List.length_append]; omega

private theorem getElem_zero_mem_head :
    ∀ {l : List ℕ} (hl : 0 < l.length), l[0] ∈ l.head?
  | [], hl => by simp at hl
  | _ :: _, _ => rfl

/-- Every positive-index element of a list belongs to `l.tail`. -/
theorem getElem_mem_tail :
    ∀ {l : List ℕ} {i : ℕ} (hi : i < l.length), i ≠ 0 → l[i] ∈ l.tail
  | [], _, hi, _ => by simp at hi
  | _ :: _, 0, _, h0 => absurd rfl h0
  | _ :: _, _ + 1, hi, _ => List.getElem_mem (Nat.lt_of_succ_lt_succ hi)

/-- Subdivides `2d` into `d` twos and `2d + 1` into `1` followed by `d` twos. -/
@[expose] def evenTailBlock (b : ℕ) : List ℕ :=
  if Even b then List.replicate (b / 2) 2 else 1 :: List.replicate (b / 2) 2

/-- Unfolding lemma for `evenTailBlock`. -/
theorem evenTailBlock_def (b : ℕ) :
    evenTailBlock b =
      if Even b then List.replicate (b / 2) 2 else 1 :: List.replicate (b / 2) 2 := by rfl

/-- Concatenation of `evenTailBlock` over all blocks in `l`. -/
@[expose] def evenTailBlocks (l : List ℕ) : List ℕ := (l.map evenTailBlock).flatten

/-- Unfolding lemma for `evenTailBlocks`. -/
theorem evenTailBlocks_def (l : List ℕ) :
    evenTailBlocks l = (l.map evenTailBlock).flatten := by rfl

@[simp] private theorem evenTailBlocks_nil : evenTailBlocks [] = [] := rfl
/-- Cons unfolding lemma for `evenTailBlocks`. -/
@[simp] theorem evenTailBlocks_cons (b : ℕ) (bs : List ℕ) :
    evenTailBlocks (b :: bs) = evenTailBlock b ++ evenTailBlocks bs := rfl
@[simp] private theorem evenTailBlocks_append (l₁ l₂ : List ℕ) :
    evenTailBlocks (l₁ ++ l₂) = evenTailBlocks l₁ ++ evenTailBlocks l₂ := by simp [evenTailBlocks]

/-- Every element of `evenTailBlock b` equals `1` or `2`. -/
theorem evenTailBlock_mem_ones_twos (b : ℕ) : ∀ x ∈ evenTailBlock b, x = 1 ∨ x = 2 := by
  intro x hx; rw [evenTailBlock] at hx; split_ifs at hx
  · exact Or.inr (List.eq_of_mem_replicate hx)
  · exact (List.mem_cons.mp hx).elim Or.inl (fun hm ↦ Or.inr (List.eq_of_mem_replicate hm))

/-- The sum of `evenTailBlock b` equals `b`. -/
theorem evenTailBlock_sum (b : ℕ) : (evenTailBlock b).sum = b := by
  rw [evenTailBlock]; split_ifs with he
  · have := Nat.even_iff.mp he; simp; omega
  · have := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp he); simp; omega

/-- Mapping `List.sum` over `l.map evenTailBlock` recovers `l`. -/
theorem map_sum_map_evenTailBlock : ∀ l : List ℕ, (l.map evenTailBlock).map List.sum = l
  | [] => rfl
  | b :: bs => by simp [evenTailBlock_sum, map_sum_map_evenTailBlock bs]

/-- The sum of `evenTailBlocks l` equals `l.sum`. -/
theorem evenTailBlocks_sum (l : List ℕ) : (evenTailBlocks l).sum = l.sum := by
  rw [evenTailBlocks, List.sum_flatten, map_sum_map_evenTailBlock]

/-- Every element of `evenTailBlocks l` equals `1` or `2`. -/
theorem evenTailBlocks_mem_ones_twos (l : List ℕ) :
    ∀ x ∈ evenTailBlocks l, x = 1 ∨ x = 2 := by
  intro x hx; rw [evenTailBlocks, List.mem_flatten] at hx
  rcases hx with ⟨_, hu, hxu⟩; rcases List.mem_map.mp hu with ⟨b, _, rfl⟩
  exact evenTailBlock_mem_ones_twos b x hxu

/-- `evenTailBlocks` fixes lists whose entries lie in `{1, 2}`. -/
theorem evenTailBlocks_eq_self_of_ones_twos :
    ∀ {l : List ℕ}, (∀ x ∈ l, x = 1 ∨ x = 2) → evenTailBlocks l = l
  | [], _ => rfl
  | b :: bs, h => by
    have hb : evenTailBlock b = [b] := by rcases h b List.mem_cons_self with rfl | rfl <;> decide
    rw [evenTailBlocks_cons, hb, List.singleton_append,
      evenTailBlocks_eq_self_of_ones_twos (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))]

/-- `evenTailBlocks` preserves the number of odd entries. -/
theorem evenTailBlocks_countP_odd :
    ∀ l : List ℕ,
      (evenTailBlocks l).countP (fun x ↦ decide (Odd x)) = l.countP (fun x ↦ decide (Odd x))
  | [] => rfl
  | b :: bs => by
    have hrep : ∀ d : ℕ, (List.replicate d 2).countP (fun x ↦ decide (Odd x)) = 0 := fun d ↦
      List.countP_eq_zero.mpr fun x hx ↦ by rw [List.eq_of_mem_replicate hx]; decide
    have hb_cnt : (evenTailBlock b).countP (fun x ↦ decide (Odd x)) = if Odd b then 1 else 0 := by
      rw [evenTailBlock]; by_cases hb : Even b
      · simp [hb, Nat.not_odd_iff_even.mpr hb, hrep]
      · simp [hb, Nat.not_even_iff_odd.mp hb, hrep]
    rw [evenTailBlocks_cons, List.countP_append, hb_cnt, evenTailBlocks_countP_odd bs,
      List.countP_cons]; by_cases ho : Odd b <;> simp [ho]; omega

/-- Merges `acc` with immediately following even entries and recurses at each odd entry. -/
@[expose] def mergeOddRun (acc : ℕ) : List ℕ → List ℕ
  | [] => [acc]
  | x :: xs => if Even x then mergeOddRun (acc + x) xs else acc :: mergeOddRun x xs

/-- Base equation for `mergeOddRun`. -/
@[simp] theorem mergeOddRun_nil (acc : ℕ) : mergeOddRun acc [] = [acc] := by rfl

/-- Step equation for `mergeOddRun`. -/
theorem mergeOddRun_cons (acc x : ℕ) (xs : List ℕ) :
    mergeOddRun acc (x :: xs) =
      if Even x then mergeOddRun (acc + x) xs else acc :: mergeOddRun x xs := by rfl

/-- Groups entries merged by `mergeOddRun` into explicit sublists. -/
def mergeOddRunGroups (cur : List ℕ) : List ℕ → List (List ℕ)
  | [] => [cur]
  | x :: xs =>
    if Even x then mergeOddRunGroups (cur ++ [x]) xs else cur :: mergeOddRunGroups [x] xs

/-- Head-parity, tail-oddness, and lower-bound specification for `mergeOddRun`. -/
theorem mergeOddRun_spec (acc : ℕ) :
    ∀ xs : List ℕ, ∃ y ys,
      mergeOddRun acc xs = y :: ys ∧ (Even y ↔ Even acc) ∧ (∀ z ∈ ys, Odd z) ∧ acc ≤ y
  | [] => ⟨acc, [], rfl, Iff.rfl, fun _ h ↦ by simp at h, Nat.le_refl acc⟩
  | x :: xs => by
    by_cases hx : Even x
    · obtain ⟨y, ys, heq, hpar, hodd, hle⟩ := mergeOddRun_spec (acc + x) xs
      have hpar' : Even (acc + x) ↔ Even acc := by
        rcases hx with ⟨d, rfl⟩; rw [Nat.even_iff, Nat.even_iff]; omega
      exact ⟨y, ys, by simpa [mergeOddRun, hx] using heq, hpar.trans hpar', hodd, by omega⟩
    · have hox : Odd x := Nat.not_even_iff_odd.mp hx
      obtain ⟨y', ys', heq', hpar', hodd', _⟩ := mergeOddRun_spec x xs
      have hoy' : Odd y' := by
        rw [← Nat.not_even_iff_odd] at hox ⊢; exact fun hy' ↦ hox (hpar'.mp hy')
      exact ⟨acc, y' :: ys', by simp [mergeOddRun, hx, heq'], Iff.rfl,
        fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hoy') (hodd' z), Nat.le_refl acc⟩

/-- Positivity preservation for `mergeOddRun`. -/
theorem mergeOddRun_pos :
    ∀ {acc : ℕ} {xs : List ℕ}, 0 < acc → (∀ x ∈ xs, 0 < x) → ∀ y ∈ mergeOddRun acc xs, 0 < y
  | _, [], hacc, _, y, hy => by simp only [mergeOddRun, List.mem_singleton] at hy; omega
  | acc, x :: xs, hacc, hxs, y, hy => by
    have hx0 : 0 < x := hxs x List.mem_cons_self
    have hxs' : ∀ z ∈ xs, 0 < z := fun z hz ↦ hxs z (List.mem_cons_of_mem _ hz)
    simp only [mergeOddRun] at hy; split_ifs at hy
    · exact mergeOddRun_pos (by omega) hxs' y hy
    · exact (List.mem_cons.mp hy).elim (fun h ↦ h ▸ hacc) (mergeOddRun_pos hx0 hxs' y)

/-- Sum preservation `(mergeOddRun acc xs).sum = acc + xs.sum`. -/
theorem mergeOddRun_sum :
    ∀ (acc : ℕ) (xs : List ℕ), (mergeOddRun acc xs).sum = acc + xs.sum
  | acc, [] => by simp [mergeOddRun]
  | acc, x :: xs => by simp only [mergeOddRun]; split_ifs <;> simp [mergeOddRun_sum, Nat.add_assoc]

/-- Nonemptiness, `map List.sum`, and `flatten` properties of `mergeOddRunGroups`. -/
theorem mergeOddRunGroups_props :
    ∀ (cur : List ℕ) (xs : List ℕ), cur ≠ [] → (∀ z ∈ cur.tail, Even z) →
      (∀ u ∈ mergeOddRunGroups cur xs, u ≠ [] ∧ ∀ z ∈ u.tail, Even z) ∧
      (mergeOddRunGroups cur xs).map List.sum = mergeOddRun cur.sum xs ∧
      (mergeOddRunGroups cur xs).flatten = cur ++ xs
  | cur, [], hcur, htail =>
    ⟨fun u hu ↦ by
      simp only [mergeOddRunGroups, List.mem_singleton] at hu; exact hu ▸ ⟨hcur, htail⟩,
     by simp [mergeOddRunGroups, mergeOddRun], by simp [mergeOddRunGroups]⟩
  | cur, x :: xs, hcur, htail => by
    simp only [mergeOddRunGroups, mergeOddRun]; split_ifs with hx
    · have htail' : ∀ z ∈ (cur ++ [x]).tail, Even z := by
        rcases cur with _ | ⟨c, cs⟩; · exact absurd rfl hcur
        intro z hz; rcases List.mem_append.mp hz with hcs | hzx
        · exact htail z hcs
        · simp only [List.mem_singleton] at hzx; exact hzx ▸ hx
      obtain ⟨hne, hsum, hflat⟩ := mergeOddRunGroups_props (cur ++ [x]) xs (by simp) htail'
      exact ⟨hne, by simpa [List.sum_append] using hsum, by simpa [List.append_assoc] using hflat⟩
    · obtain ⟨hne, hsum, hflat⟩ := mergeOddRunGroups_props [x] xs (by simp) (by simp)
      exact ⟨fun u hu ↦ (List.mem_cons.mp hu).elim (fun h ↦ h ▸ ⟨hcur, htail⟩) (hne u),
        by simp [hsum], by simp [hflat]⟩

private theorem mergeOddRunGroups_head_bind :
    ∀ (cur : List ℕ) (xs : List ℕ), cur ≠ [] →
      ((mergeOddRunGroups cur xs).head?).bind List.head? = cur.head?
  | cur, [], _ => by simp [mergeOddRunGroups]
  | cur, x :: xs, hcur => by
    simp only [mergeOddRunGroups]; split_ifs
    · rw [mergeOddRunGroups_head_bind (cur ++ [x]) xs (by simp)]
      rcases cur with _ | ⟨_, _⟩; · exact absurd rfl hcur
      rfl
    · simp

private theorem mergeOddRunGroups_odd_head_of_pos :
    ∀ (cur : List ℕ) (xs : List ℕ) {m : ℕ} (hm : m < (mergeOddRunGroups cur xs).length),
      1 ≤ m → ∀ z ∈ (mergeOddRunGroups cur xs)[m].head?, Odd z
  | cur, [], m, hm, _ => by simp [mergeOddRunGroups] at hm; omega
  | cur, x :: xs, m, hm, hm1 => by
    simp only [mergeOddRunGroups] at hm ⊢; split_ifs with hx
    · simp only [hx, ↓reduceIte] at hm
      exact mergeOddRunGroups_odd_head_of_pos (cur ++ [x]) xs hm hm1
    · simp only [hx, ↓reduceIte, List.length_cons] at hm
      rcases m with _ | _ | m'
      · omega
      · simp only [List.getElem_cons_succ]
        have hox : Odd x := Nat.not_even_iff_odd.mp hx
        have h0 : ∀ (L : List (List ℕ)) (hL : 0 < L.length), L[0].head? = L.head?.bind List.head?
          | [], hL => by simp at hL
          | _ :: _, _ => rfl
        rw [h0 _ (by omega), mergeOddRunGroups_head_bind [x] xs (by simp)]
        rintro z hz; simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
        exact hz ▸ hox
      · simp only [List.getElem_cons_succ]
        exact mergeOddRunGroups_odd_head_of_pos [x] xs (by omega) (by omega)

private theorem evenTailBlock_add_even (a : ℕ) {x : ℕ} (hx : Even x) :
    evenTailBlock (a + x) = evenTailBlock a ++ evenTailBlock x := by
  rcases hx with ⟨m, rfl⟩
  have hm : (m + m) / 2 = m := by omega
  have he2m : Even (m + m) := ⟨m, rfl⟩
  by_cases ha : Even a
  · rcases ha with ⟨d, rfl⟩
    have ha_ev : Even (d + d) := ⟨d, rfl⟩
    have hesum : Even (d + d + (m + m)) := ⟨d + m, by omega⟩
    simp only [evenTailBlock, hesum, he2m, ha_ev, ↓reduceIte, hm,
      show (d + d) / 2 = d by omega, show (d + d + (m + m)) / 2 = d + m by omega]
    rw [List.replicate_add]
  · rcases Nat.not_even_iff_odd.mp ha with ⟨d, rfl⟩
    have ha_nev : ¬ Even (2 * d + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨d, rfl⟩
    have hnesum : ¬ Even (2 * d + 1 + (m + m)) := by
      rw [Nat.not_even_iff_odd]; exact ⟨d + m, by omega⟩
    simp only [evenTailBlock, hnesum, he2m, ha_nev, ↓reduceIte, hm, List.cons_append,
      show (2 * d + 1) / 2 = d by omega, show (2 * d + 1 + (m + m)) / 2 = d + m by omega]
    rw [List.replicate_add]

/-- `evenTailBlocks` is invariant under `mergeOddRun`. -/
theorem evenTailBlocks_mergeOddRun :
    ∀ (acc : ℕ) (xs : List ℕ),
      evenTailBlocks (mergeOddRun acc xs) = evenTailBlocks (acc :: xs)
  | acc, [] => rfl
  | acc, x :: xs => by
    simp only [mergeOddRun]; split_ifs with hx
    · rw [evenTailBlocks_mergeOddRun (acc + x) xs, evenTailBlocks_cons, evenTailBlocks_cons,
        evenTailBlocks_cons, evenTailBlock_add_even acc hx, List.append_assoc]
    · rw [evenTailBlocks_cons, evenTailBlocks_cons, evenTailBlocks_mergeOddRun x xs]

/-- `mergeOddRun` is `acc :: xs` when all entries of `xs` are odd. -/
theorem mergeOddRun_eq_cons_of_forall_odd (acc : ℕ) :
    ∀ {xs : List ℕ}, (∀ z ∈ xs, Odd z) → mergeOddRun acc xs = acc :: xs
  | [], _ => rfl
  | x :: xs, h => by
    simp [mergeOddRun, Nat.not_even_iff_odd.mpr (h x List.mem_cons_self),
      mergeOddRun_eq_cons_of_forall_odd x (fun z hz ↦ h z (List.mem_cons_of_mem _ hz))]

/-- `mergeOddRun` absorbs `List.replicate k 2` into the accumulator. -/
theorem mergeOddRun_replicate_two_append (acc : ℕ) :
    ∀ (k : ℕ) (ys : List ℕ),
      mergeOddRun acc (List.replicate k 2 ++ ys) = mergeOddRun (acc + 2 * k) ys
  | 0, ys => by simp
  | k + 1, ys => by
    rw [List.replicate_succ, List.cons_append]; simp only [mergeOddRun, even_two, ↓reduceIte]
    rw [mergeOddRun_replicate_two_append (acc + 2) k ys]; congr 1; omega

/-- `mergeOddRun` inverts `evenTailBlocks` on all-odd lists. -/
theorem mergeOddRun_evenTailBlocks_of_forall_odd (acc : ℕ) :
    ∀ {odds : List ℕ}, (∀ z ∈ odds, Odd z) →
      mergeOddRun acc (evenTailBlocks odds) = acc :: odds
  | [], _ => rfl
  | z :: zs, h => by
    have hoz : Odd z := h z List.mem_cons_self
    have hne1 : ¬ Even 1 := by decide
    rw [evenTailBlocks_cons]
    simp only [evenTailBlock, Nat.not_even_iff_odd.mpr hoz, ↓reduceIte, List.cons_append,
      mergeOddRun, hne1]
    rw [mergeOddRun_replicate_two_append 1 (z / 2) (evenTailBlocks zs),
      show 1 + 2 * (z / 2) = z by rcases hoz with ⟨d, rfl⟩; omega,
      mergeOddRun_evenTailBlocks_of_forall_odd z (fun w hw ↦ h w (List.mem_cons_of_mem _ hw))]

/-- Mapping `List.sum` over singleton lists `[x]` recovers `l`. -/
theorem map_singleton_sum : ∀ l : List ℕ, (l.map fun x ↦ [x]).map List.sum = l
  | [] => rfl
  | _ :: xs => by rw [List.map_cons, List.map_cons, List.sum_singleton, map_singleton_sum xs]

/-- Flattening singleton lists `[x]` recovers `l`. -/
theorem map_singleton_flatten : ∀ l : List ℕ, (l.map fun x ↦ [x]).flatten = l
  | [] => rfl
  | _ :: xs => by
    rw [List.map_cons, List.flatten_cons, List.singleton_append, map_singleton_flatten xs]

/-- `l.dropWhile (· == 1) = []` holds iff all entries of `l` equal `1`. -/
theorem dropWhile_beq_one_eq_nil :
    ∀ {l : List ℕ}, l.dropWhile (· == 1) = [] ↔ ∀ x ∈ l, x = 1
  | [] => by simp
  | x :: xs => by
    simp only [List.dropWhile_cons, List.mem_cons]
    by_cases hx : x = 1
    · subst hx; simp [dropWhile_beq_one_eq_nil]
    · simp [beq_false_of_ne hx, hx]

/-- `dropWhile (· == 1)` skips a leading `List.replicate a 1`. -/
theorem dropWhile_replicate_one_append (a : ℕ) (l : List ℕ) :
    (List.replicate a 1 ++ l).dropWhile (· == 1) = l.dropWhile (· == 1) := by
  induction a with | zero => rfl | succ a ih => simp [List.replicate_succ, ih]

/-- `takeWhile (· == 1)` extracts a leading `List.replicate a 1`. -/
theorem takeWhile_replicate_one_append (a : ℕ) (l : List ℕ) :
    (List.replicate a 1 ++ l).takeWhile (· == 1) =
      List.replicate a 1 ++ l.takeWhile (· == 1) := by
  induction a with | zero => rfl | succ a ih => simp [List.replicate_succ, ih]

/-- `l.takeWhile (· == 1)` equals `List.replicate _ 1`. -/
theorem list_takeWhile_beq_one :
    ∀ l : List ℕ, l.takeWhile (· == 1) = List.replicate (l.takeWhile (· == 1)).length 1
  | [] => rfl
  | x :: xs => by
    by_cases hx : x = 1
    · subst hx; rw [List.takeWhile_cons]
      simp only [beq_self_eq_true, ↓reduceIte, List.length_cons, List.replicate_succ]
      exact congrArg (1 :: ·) (list_takeWhile_beq_one xs)
    · simp [beq_false_of_ne hx]

/-- `l.find? (· != 1)` agrees with `(l.dropWhile (· == 1)).head?`. -/
theorem list_find_bne_one_eq_dropWhile :
    ∀ l : List ℕ, l.find? (· != 1) = (l.dropWhile (· == 1)).head?
  | [] => rfl
  | x :: xs => by
    by_cases hx : x = 1
    · subst hx; simpa using list_find_bne_one_eq_dropWhile xs
    · simp [bne_iff_ne.mpr hx, beq_false_of_ne hx]

/-- The head of a nonempty `dropWhile (· == 1)` suffix is not `1`. -/
theorem head_ne_one_of_dropWhile_eq_cons :
    ∀ {l : List ℕ} {e : ℕ} {rest : List ℕ}, l.dropWhile (· == 1) = e :: rest → e ≠ 1
  | [], _, _, h => by simp at h
  | x :: xs, e, rest, h => by
    by_cases hx : x = 1
    · subst hx; simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte] at h
      exact head_ne_one_of_dropWhile_eq_cons h
    · simp only [List.dropWhile_cons, beq_false_of_ne hx] at h
      injection h with hxe _; exact hxe ▸ hx

/-- A list whose entries all equal `2` is `List.replicate l.length 2`. -/
theorem eq_replicate_two_of_forall_eq_two :
    ∀ {l : List ℕ}, (∀ z ∈ l, z = 2) → l = List.replicate l.length 2
  | [], _ => rfl
  | x :: xs, h => by
    rw [h x List.mem_cons_self, List.length_cons, List.replicate_succ]
    exact congrArg (2 :: ·)
      (eq_replicate_two_of_forall_eq_two fun z hz ↦ h z (List.mem_cons_of_mem _ hz))

/-- `evenTailBlock u.sum = u` when `u.head? ⊆ {1, 2}` and `u.tail ⊆ {2}`. -/
theorem evenTailBlock_sum_of_head_ones_twos {u : List ℕ} (hu : u ≠ [])
    (hhd : ∀ c ∈ u.head?, c = 1 ∨ c = 2) (htl : ∀ z ∈ u.tail, z = 2) :
    evenTailBlock u.sum = u := by
  rcases u with _ | ⟨c, cs⟩; · exact absurd rfl hu
  obtain ⟨d, hcs⟩ : ∃ d, cs = List.replicate d 2 :=
    ⟨cs.length, eq_replicate_two_of_forall_eq_two htl⟩
  rw [hcs]; rcases hhd c rfl with rfl | rfl
  · have hs : (1 :: List.replicate d 2).sum = 2 * d + 1 := by simp; omega
    have hne : ¬ Even (2 * d + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨d, rfl⟩
    rw [hs, evenTailBlock]; simp [hne, show (2 * d + 1) / 2 = d by omega]
  · have hs : (2 :: List.replicate d 2).sum = (d + 1) + (d + 1) := by simp; omega
    have hev : Even ((d + 1) + (d + 1)) := ⟨d + 1, rfl⟩
    rw [hs, evenTailBlock]
    simp [hev, show ((d + 1) + (d + 1)) / 2 = d + 1 by omega, List.replicate_succ]

/-- Dropping `a` sublists of positive integers summing to `1` strips `replicate a 1`. -/
theorem drop_sublists_of_replicate_one :
    ∀ (a : ℕ) (L : List (List ℕ)) (tl : List ℕ),
      (∀ u ∈ L, ∀ x ∈ u, 0 < x) → L.map List.sum = List.replicate a 1 ++ tl →
      (L.drop a).map List.sum = tl ∧ L.flatten = List.replicate a 1 ++ (L.drop a).flatten
  | 0, L, _, _, hsum => ⟨by simpa using hsum, by simp⟩
  | a + 1, [], _, _, hsum => by simp [List.replicate_succ] at hsum
  | a + 1, u :: us, tl, hp, hs => by
    rw [List.replicate_succ, List.cons_append, List.map_cons] at hs; injection hs with hu hus
    have hueq : u = [1] := by
      rcases u with _ | ⟨x, _ | ⟨y, ys⟩⟩; · simp at hu
      · simp only [List.sum_singleton] at hu; rw [hu]
      · have := hp _ List.mem_cons_self x List.mem_cons_self
        have := hp _ List.mem_cons_self y (List.mem_cons_of_mem _ List.mem_cons_self)
        simp only [List.sum_cons] at hu; omega
    obtain ⟨s1, s2⟩ := drop_sublists_of_replicate_one a us tl
      (fun v hv ↦ hp v (List.mem_cons_of_mem _ hv)) hus
    exact ⟨s1, by simp [List.replicate_succ, hueq, s2]⟩

/-- Every non-initial entry of a subdivision group in `[H, T]` equals `2`. -/
theorem subdivision_tail_eq_two {n : ℕ} {H P T : Composition n} {U : List (List ℕ)}
    (hHP : H.boundaries ⊆ P.boundaries) (hU_ne : ∀ u ∈ U, u ≠ [])
    (hU_sum : U.map List.sum = P.blocks) (hU_flat : U.flatten = T.blocks)
    (hbd : ∀ r : Fin T.length, T.boundary r.castSucc ∉ H.boundaries → T.blocksFun r = 2)
    {k : ℕ} (hk : k < U.length) : ∀ z ∈ U[k].tail, z = 2 := by
  intro z hz; rcases hg : U[k] with _ | ⟨c, cs⟩; · exact absurd hg (hU_ne _ (List.getElem_mem hk))
  rw [hg, List.tail_cons] at hz; obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hz
  have hj_lt : j' + 1 < U[k].length := by simp [hg, hj']
  obtain ⟨hget, hbd_iff⟩ := subdivision_get_and_boundary hU_ne hU_sum hU_flat hk hj_lt
  let r : Fin T.length :=
    ⟨(U.take k).flatten.length + (j' + 1), subdivision_index_lt hU_flat hk hj_lt⟩
  have h2 := hbd r fun hm ↦ by have := hHP hm; rw [hbd_iff] at this; omega
  have hge : U[k][j' + 1] = cs[j'] := by simp [hg]
  exact hge.symm.trans (hget.symm.trans h2)

/-! ### Even-Type Flocks -/

/-- A composition `T : Composition n` is an even-flock tail if every block of `T` equals `1` or
`2`. -/
@[expose] def IsEvenFlockTail {n : ℕ} (T : Composition n) : Prop := ∀ x ∈ T.blocks, x = 1 ∨ x = 2

/-- Unfolding lemma for `IsEvenFlockTail`. -/
theorem isEvenFlockTail_def {n : ℕ} (T : Composition n) :
    IsEvenFlockTail T = (∀ x ∈ T.blocks, x = 1 ∨ x = 2) := by rfl

/-- Decidability of `IsEvenFlockTail`. -/
instance instDecidablePredIsEvenFlockTail (n : ℕ) : DecidablePred (@IsEvenFlockTail n) :=
  fun T ↦ decidable_of_iff (∀ x ∈ T.blocks, x = 1 ∨ x = 2) (by rw [isEvenFlockTail_def])

/-- `Composition.ones n` is an even-flock tail. -/
@[simp] theorem isEvenFlockTail_ones (n : ℕ) : IsEvenFlockTail (Composition.ones n) :=
  fun _ hx ↦ Or.inl (List.eq_of_mem_replicate hx)

/-- Every even-flock tail has even type. -/
theorem IsEvenFlockTail.isEvenType {n : ℕ} {T : Composition n} (hT : IsEvenFlockTail T) :
    IsEvenType T := isEvenType_of_mem_ones_twos hT

/-- A composition `H : Composition n` is an even-flock head if after its leading `1`s, either no
blocks remain, or the next block is even (`≥ 2`) and all subsequent blocks are odd. -/
@[expose] def IsEvenFlockHead {n : ℕ} (H : Composition n) : Prop :=
  match H.blocks.dropWhile (· == 1) with | [] => True | e :: rest => Even e ∧ ∀ x ∈ rest, Odd x

/-- Unfolding lemma for `IsEvenFlockHead`. -/
theorem isEvenFlockHead_def {n : ℕ} (H : Composition n) :
    IsEvenFlockHead H =
      match H.blocks.dropWhile (· == 1) with
      | [] => True | e :: rest => Even e ∧ ∀ x ∈ rest, Odd x := by rfl

/-- Decidability of `IsEvenFlockHead`. -/
instance instDecidablePredIsEvenFlockHead (n : ℕ) : DecidablePred (@IsEvenFlockHead n) :=
  fun H ↦ by
    rw [isEvenFlockHead_def]
    cases H.blocks.dropWhile (· == 1) with
    | nil => exact instDecidableTrue
    | cons _ _ => exact instDecidableAnd

/-- `Composition.ones n` is an even-flock head. -/
@[simp] theorem isEvenFlockHead_ones (n : ℕ) : IsEvenFlockHead (Composition.ones n) := by
  have hd : (Composition.ones n).blocks.dropWhile (· == 1) = [] :=
    dropWhile_beq_one_eq_nil.mpr fun _ hx ↦ List.eq_of_mem_replicate hx
  rw [isEvenFlockHead_def, hd]; trivial

/-- Every even-flock head has even type. -/
theorem IsEvenFlockHead.isEvenType {n : ℕ} {H : Composition n} (hH : IsEvenFlockHead H) :
    IsEvenType H := by
  rw [isEvenType_def, list_find_bne_one_eq_dropWhile]; rw [isEvenFlockHead_def] at hH
  cases hd : H.blocks.dropWhile (· == 1) with
  | nil => simp
  | cons e rest => rw [hd] at hH; exact hH.1

/-- Structural decomposition of `IsEvenFlockHead`: `H` has even type and is either
`Composition.ones n` or consists of zero or more `1`s, one even block `≥ 2`, and odd blocks. -/
theorem isEvenFlockHead_iff {n : ℕ} (H : Composition n) :
    IsEvenFlockHead H ↔
      IsEvenType H ∧
        (H = Composition.ones n ∨
          ∃ (a e : ℕ) (rest : List ℕ),
            H.blocks = List.replicate a 1 ++ e :: rest ∧ Even e ∧ 2 ≤ e ∧ ∀ x ∈ rest, Odd x) := by
  constructor
  · intro hH; refine ⟨hH.isEvenType, ?_⟩; rw [isEvenFlockHead_def] at hH
    cases hd : H.blocks.dropWhile (· == 1) with
    | nil => exact Or.inl (Composition.eq_ones_iff.mpr (dropWhile_beq_one_eq_nil.mp hd))
    | cons e rest =>
      rw [hd] at hH
      have he_ne1 : e ≠ 1 := head_ne_one_of_dropWhile_eq_cons hd
      have he_pos : 0 < e := H.blocks_pos (by
        rw [← List.takeWhile_append_dropWhile (p := (· == 1)) (l := H.blocks), hd]; simp)
      refine Or.inr ⟨(H.blocks.takeWhile (· == 1)).length, e, rest, ?_, hH.1, by omega, hH.2⟩
      have htw := list_takeWhile_beq_one H.blocks
      conv_lhs => rw [← List.takeWhile_append_dropWhile (p := (· == 1)) (l := H.blocks)]
      rw [hd, ← htw]
  · rintro ⟨_, rfl | ⟨a, e, rest, hblk, he, he2, hodd⟩⟩
    · exact isEvenFlockHead_ones n
    · rw [isEvenFlockHead_def, hblk, dropWhile_replicate_one_append]
      simp only [List.dropWhile_cons, beq_false_of_ne (show e ≠ 1 by omega)]; exact ⟨he, hodd⟩

/-- Maps any `P : Composition n` to its `{1, 2}`-subdivision tail by replacing each even block `2d`
with `List.replicate d 2` and each odd block `2d + 1` with `1 :: List.replicate d 2`. -/
@[expose] def evenToTail {n : ℕ} (P : Composition n) : Composition n where
  blocks := evenTailBlocks P.blocks
  blocks_pos {x} hx := by rcases evenTailBlocks_mem_ones_twos P.blocks x hx with rfl | rfl <;> omega
  blocks_sum := by exact (evenTailBlocks_sum P.blocks).trans P.blocks_sum

/-- Unfolding lemma for `(evenToTail P).blocks`. -/
theorem evenToTail_blocks {n : ℕ} (P : Composition n) :
    (evenToTail P).blocks =
      (P.blocks.map (fun b ↦
        if Even b then List.replicate (b / 2) 2 else 1 :: List.replicate (b / 2) 2)).flatten := by
  rfl

/-- Block list of `evenToHead`, keeping leading `1`s and applying `mergeOddRun` to the suffix. -/
@[expose] def evenHeadBlocks (l : List ℕ) : List ℕ :=
  l.takeWhile (· == 1) ++ match l.dropWhile (· == 1) with | [] => [] | b :: bs => mergeOddRun b bs

/-- Maps a composition `P : Composition n` to its even-flock head by keeping leading `1`s,
combining consecutive even blocks after the leading `1`s, and combining each odd block thereafter
with all immediately following even blocks. -/
@[expose] def evenToHead {n : ℕ} (P : Composition n) : Composition n where
  blocks := evenHeadBlocks P.blocks
  blocks_pos {x} hx := by
    simp only [evenHeadBlocks, List.mem_append] at hx; rcases hx with h1 | h2
    · rw [list_takeWhile_beq_one] at h1; have := List.eq_of_mem_replicate h1; omega
    · cases hd : P.blocks.dropWhile (· == 1) with
      | nil => simp [hd] at h2
      | cons b bs =>
        rw [hd] at h2
        have hsub : ∀ z ∈ b :: bs, 0 < z := fun z hz ↦ P.blocks_pos (by
          rw [← List.takeWhile_append_dropWhile (p := (· == 1)) (l := P.blocks), hd]
          exact List.mem_append_right _ hz)
        exact mergeOddRun_pos (hsub b List.mem_cons_self)
          (fun z hz ↦ hsub z (List.mem_cons_of_mem _ hz)) x h2
  blocks_sum := by
    have hsplit := congrArg List.sum
      (List.takeWhile_append_dropWhile (p := (· == 1)) (l := P.blocks))
    rw [List.sum_append, P.blocks_sum] at hsplit; simp only [evenHeadBlocks, List.sum_append]
    cases hd : P.blocks.dropWhile (· == 1) with
    | nil => rw [hd] at hsplit; simpa using hsplit
    | cons b bs => rw [hd, List.sum_cons] at hsplit; rw [mergeOddRun_sum]; omega

/-- `evenToTail P` is always an even-flock tail. -/
@[simp] theorem isEvenFlockTail_evenToTail {n : ℕ} (P : Composition n) :
    IsEvenFlockTail (evenToTail P) := evenTailBlocks_mem_ones_twos P.blocks

/-- `evenToTail` is the identity on even-flock tails. -/
@[simp] theorem evenToTail_eq_self_of_isEvenFlockTail {n : ℕ} {T : Composition n}
    (hT : IsEvenFlockTail T) : evenToTail T = T :=
  Composition.ext (evenTailBlocks_eq_self_of_ones_twos hT)

/-- `evenToTail` preserves `oddPartCount`. -/
@[simp] theorem oddPartCount_evenToTail {n : ℕ} (P : Composition n) :
    oddPartCount (evenToTail P) = oddPartCount P := by
  rw [oddPartCount_def, oddPartCount_def]; exact evenTailBlocks_countP_odd P.blocks

/-- `evenToTail` preserves `orbitHalfDim`. -/
@[simp] theorem orbitHalfDim_evenToTail {n : ℕ} (P : Composition n) :
    orbitHalfDim (evenToTail P) = orbitHalfDim P := by
  rw [orbitHalfDim_def, orbitHalfDim_def, oddPartCount_evenToTail]

/-- Every composition `P` precedes `evenToTail P`. -/
theorem compositionRefines_evenToTail {n : ℕ} (P : Composition n) :
    CompositionRefines P (evenToTail P) :=
  compositionRefines_iff_exists_blocks_subdivision.mpr
    ⟨P.blocks.map evenTailBlock, map_sum_map_evenTailBlock P.blocks, rfl⟩

private def evenHeadSubdivision (l : List ℕ) : List (List ℕ) :=
  (l.takeWhile (· == 1)).map (fun x ↦ [x]) ++
    match l.dropWhile (· == 1) with | [] => [] | b :: bs => mergeOddRunGroups [b] bs

private theorem evenHeadSubdivision_props {n : ℕ} (P : Composition n) :
    (∀ u ∈ evenHeadSubdivision P.blocks, u ≠ [] ∧ ∀ z ∈ u.tail, Even z) ∧
    (evenHeadSubdivision P.blocks).map List.sum = (evenToHead P).blocks ∧
    (evenHeadSubdivision P.blocks).flatten = P.blocks := by
  have hG₁ : ∀ u ∈ (P.blocks.takeWhile (· == 1)).map (fun x ↦ [x]),
      u ≠ [] ∧ ∀ z ∈ u.tail, Even z := by
    intro u hu; rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; simp
  cases hd : P.blocks.dropWhile (· == 1) with
  | nil =>
    refine ⟨by simp [evenHeadSubdivision, hd], ?_, ?_⟩
    · simp only [evenHeadSubdivision, evenToHead, evenHeadBlocks, hd, List.append_nil]
      exact map_singleton_sum _
    · conv_rhs => rw [← List.takeWhile_append_dropWhile (p := (· == 1)) (l := P.blocks)]
      simp [evenHeadSubdivision, hd, map_singleton_flatten]
  | cons b bs =>
    obtain ⟨hG₂, hsum, hflat⟩ := mergeOddRunGroups_props [b] bs (by simp) (by simp)
    refine ⟨fun u hu ↦ ?_, ?_, ?_⟩
    · simp only [evenHeadSubdivision, hd, List.mem_append] at hu; exact hu.elim (hG₁ u) (hG₂ u)
    · simp only [evenHeadSubdivision, evenToHead, evenHeadBlocks, hd, List.map_append]
      rw [map_singleton_sum]; simpa using hsum
    · conv_rhs => rw [← List.takeWhile_append_dropWhile (p := (· == 1)) (l := P.blocks)]
      simp [evenHeadSubdivision, hd, map_singleton_flatten, hflat]

/-- `evenToHead P` always precedes `P`. -/
theorem evenToHead_compositionRefines {n : ℕ} (P : Composition n) :
    CompositionRefines (evenToHead P) P := by
  obtain ⟨_, hsum, hflat⟩ := evenHeadSubdivision_props P
  exact compositionRefines_iff_exists_blocks_subdivision.mpr ⟨_, hsum, hflat⟩

/-- `evenToTail (evenToHead P) = evenToTail P` holds for every composition `P`. -/
@[simp] theorem evenToTail_evenToHead {n : ℕ} (P : Composition n) :
    evenToTail (evenToHead P) = evenToTail P := by
  ext1; change evenTailBlocks (evenHeadBlocks P.blocks) = evenTailBlocks P.blocks
  conv_rhs => rw [← List.takeWhile_append_dropWhile (p := (· == 1)) (l := P.blocks)]
  simp only [evenHeadBlocks, evenTailBlocks_append]; congr 1
  cases P.blocks.dropWhile (· == 1) with
  | nil => rfl
  | cons b bs => exact evenTailBlocks_mergeOddRun b bs

/-- `evenToHead` preserves `oddPartCount`. -/
@[simp] theorem oddPartCount_evenToHead {n : ℕ} (P : Composition n) :
    oddPartCount (evenToHead P) = oddPartCount P := by
  rw [← oddPartCount_evenToTail (evenToHead P), evenToTail_evenToHead, oddPartCount_evenToTail]

/-- `evenToHead` preserves `orbitHalfDim`. -/
@[simp] theorem orbitHalfDim_evenToHead {n : ℕ} (P : Composition n) :
    orbitHalfDim (evenToHead P) = orbitHalfDim P := by
  rw [orbitHalfDim_def, orbitHalfDim_def, oddPartCount_evenToHead]

/-- Whenever `P` has even type, `evenToHead P` is an even-flock head. -/
theorem isEvenFlockHead_evenToHead {n : ℕ} {P : Composition n} (hP : IsEvenType P) :
    IsEvenFlockHead (evenToHead P) := by
  rw [isEvenFlockHead_def]
  change match (evenHeadBlocks P.blocks).dropWhile (· == 1) with
    | [] => True | e :: rest => Even e ∧ ∀ x ∈ rest, Odd x
  cases hd : P.blocks.dropWhile (· == 1) with
  | nil =>
    have hnone : (P.blocks.takeWhile (· == 1)).dropWhile (· == 1) = [] := by
      rw [list_takeWhile_beq_one]
      exact dropWhile_beq_one_eq_nil.mpr fun _ hx ↦ List.eq_of_mem_replicate hx
    simp [evenHeadBlocks, hd, hnone]
  | cons b bs =>
    have hb_even : Even b := by
      rw [isEvenType_def, list_find_bne_one_eq_dropWhile, hd] at hP; exact hP
    have hb_ne1 : b ≠ 1 := head_ne_one_of_dropWhile_eq_cons hd
    have hb_pos : 0 < b := P.blocks_pos (by
      rw [← List.takeWhile_append_dropWhile (p := (· == 1)) (l := P.blocks), hd]; simp)
    obtain ⟨y, ys, hrun, hpar, hodd, hby⟩ := mergeOddRun_spec b bs
    have hdrop : (P.blocks.takeWhile (· == 1) ++ (y :: ys)).dropWhile (· == 1) = y :: ys := by
      rw [list_takeWhile_beq_one, dropWhile_replicate_one_append, List.dropWhile_cons]
      simp [beq_false_of_ne (show y ≠ 1 by omega)]
    simp only [evenHeadBlocks, hd, hrun, hdrop]; exact ⟨hpar.mpr hb_even, hodd⟩

/-- `evenToHead` is the identity on even-flock heads. -/
@[simp] theorem evenToHead_eq_self_of_isEvenFlockHead {n : ℕ} {H : Composition n}
    (hH : IsEvenFlockHead H) : evenToHead H = H := by
  ext1; change evenHeadBlocks H.blocks = H.blocks; rw [isEvenFlockHead_def] at hH
  conv_rhs => rw [← List.takeWhile_append_dropWhile (p := (· == 1)) (l := H.blocks)]
  simp only [evenHeadBlocks]; congr 1
  cases hd : H.blocks.dropWhile (· == 1) with
  | nil => rfl
  | cons e rest => rw [hd] at hH; exact mergeOddRun_eq_cons_of_forall_odd e hH.2

/-- If `H` is an even-flock head, `evenToHead (evenToTail H) = H`. -/
@[simp] theorem evenToHead_evenToTail_of_isEvenFlockHead {n : ℕ} {H : Composition n}
    (hH : IsEvenFlockHead H) : evenToHead (evenToTail H) = H := by
  obtain ⟨_, rfl | ⟨a, e, rest, hblk, he, he2, hodd⟩⟩ := (isEvenFlockHead_iff H).mp hH
  · rw [evenToTail_eq_self_of_isEvenFlockTail (isEvenFlockTail_ones n),
      evenToHead_eq_self_of_isEvenFlockHead (isEvenFlockHead_ones n)]
  · ext1; change evenHeadBlocks (evenTailBlocks H.blocks) = H.blocks
    rcases he with ⟨d, rfl⟩
    have hrep_ones : evenTailBlocks (List.replicate a 1) = List.replicate a 1 :=
      evenTailBlocks_eq_self_of_ones_twos fun _ hx ↦ Or.inl (List.eq_of_mem_replicate hx)
    have he_tail : evenTailBlock (d + d) = 2 :: List.replicate (d - 1) 2 := by
      have hev : Even (d + d) := ⟨d, rfl⟩
      simp only [evenTailBlock, hev, ↓reduceIte, show (d + d) / 2 = d by omega]
      rw [← List.replicate_succ, show d - 1 + 1 = d by omega]
    have htail_blk : evenTailBlocks H.blocks =
        List.replicate a 1 ++ (2 :: (List.replicate (d - 1) 2 ++ evenTailBlocks rest)) := by
      rw [hblk, evenTailBlocks_append, evenTailBlocks_cons, hrep_ones, he_tail, List.cons_append]
    have htw : (List.replicate a 1 ++
        (2 :: (List.replicate (d - 1) 2 ++ evenTailBlocks rest))).takeWhile (· == 1) =
        List.replicate a 1 := by rw [takeWhile_replicate_one_append]; simp
    have hdw : (List.replicate a 1 ++
        (2 :: (List.replicate (d - 1) 2 ++ evenTailBlocks rest))).dropWhile (· == 1) =
        2 :: (List.replicate (d - 1) 2 ++ evenTailBlocks rest) := by
      rw [dropWhile_replicate_one_append]; rfl
    rw [htail_blk, evenHeadBlocks, htw, hdw]; dsimp only
    rw [mergeOddRun_replicate_two_append 2 (d - 1) (evenTailBlocks rest),
      show 2 + 2 * (d - 1) = d + d by omega,
      mergeOddRun_evenTailBlocks_of_forall_odd (d + d) hodd, ← hblk]

/-- Dotted boundaries removed when passing from an even-flock tail `T` to `evenToHead T`:
`T.boundary r.castSucc` belongs to `(evenToHead T).boundaries` iff `T.blocksFun r = 1` or `r` is
the very first `2`-block of `T`. -/
theorem evenToHead_boundary_castSucc_mem_iff {n : ℕ} {T : Composition n}
    (hT : IsEvenFlockTail T) (r : Fin T.length) :
    T.boundary r.castSucc ∈ (evenToHead T).boundaries ↔
      T.blocksFun r = 1 ∨ ∀ q : Fin T.length, q < r → T.blocksFun q = 1 := by
  obtain ⟨hG, hsum, hflat⟩ := evenHeadSubdivision_props T
  have hne : ∀ u ∈ evenHeadSubdivision T.blocks, u ≠ [] := fun u hu ↦ (hG u hu).1
  obtain ⟨k, hk, j, hj, hr_eq⟩ := exists_subdivision_coords r.1 (by rw [hflat]; exact r.2)
  have hr_fin : r = ⟨(evenHeadSubdivision T.blocks |>.take k).flatten.length + j,
      subdivision_index_lt hflat hk hj⟩ := Fin.ext hr_eq
  obtain ⟨hget, hbd_iff⟩ := subdivision_get_and_boundary hne hsum hflat hk hj
  rw [← hr_fin] at hget hbd_iff; rw [hbd_iff]
  let a := (T.blocks.takeWhile (· == 1)).length
  cases hd : T.blocks.dropWhile (· == 1) with
  | nil =>
    have hr1 : T.blocksFun r = 1 := dropWhile_beq_one_eq_nil.mp hd _ (T.blocksFun_mem_blocks r)
    have hG_eq : evenHeadSubdivision T.blocks =
        (T.blocks.takeWhile (· == 1)).map fun x ↦ [x] := by simp [evenHeadSubdivision, hd]
    have hmem : (evenHeadSubdivision T.blocks)[k] ∈
        (T.blocks.takeWhile (· == 1)).map fun x ↦ [x] := hG_eq ▸ List.getElem_mem hk
    have hlen1 : (evenHeadSubdivision T.blocks)[k].length = 1 := by
      rcases List.mem_map.mp hmem with ⟨_, _, heq⟩; simp [← heq]
    exact ⟨fun _ ↦ Or.inl hr1, fun _ ↦ by omega⟩
  | cons b bs =>
    have hb_mem : b ∈ T.blocks := by
      rw [← List.takeWhile_append_dropWhile (p := (· == 1)) (l := T.blocks), hd]; simp
    have hb2 : b = 2 := (hT b hb_mem).resolve_left (head_ne_one_of_dropWhile_eq_cons hd)
    subst hb2
    have hT_blk : T.blocks = List.replicate a 1 ++ 2 :: bs := by
      conv_lhs => rw [← List.takeWhile_append_dropWhile (p := (· == 1)) (l := T.blocks)]
      rw [hd, ← list_takeWhile_beq_one T.blocks]
    have hG_split : evenHeadSubdivision T.blocks =
        (List.replicate a 1).map (fun x ↦ [x]) ++ mergeOddRunGroups [2] bs := by
      simp [evenHeadSubdivision, hd, ← list_takeWhile_beq_one T.blocks, a]
    constructor
    · intro hj0; subst hj0
      by_cases hka : k ≤ a
      · right; intro q hqr
        have htake_a : ((evenHeadSubdivision T.blocks).take k).flatten.length = k := by
          rw [hG_split, List.take_append_of_le_length (by simp; omega), ← List.map_take,
            List.take_replicate, Nat.min_eq_left hka, map_singleton_flatten, List.length_replicate]
        have hq_lt_a : q.1 < a := by have : q.1 < r.1 := hqr; omega
        change T.blocks[q.1] = 1
        have hq_valid : q.1 < (List.replicate a 1 ++ 2 :: bs).length := hT_blk ▸ q.2
        have hg : T.blocks[q.1] = (List.replicate a 1 ++ 2 :: bs)[q.1]'hq_valid := by simp [hT_blk]
        rw [hg, List.getElem_append_left (by simp [hq_lt_a]), List.getElem_replicate]
      · left
        have hka_lt : k - a < (mergeOddRunGroups [2] bs).length := by
          rw [hG_split, List.length_append] at hk; simp at hk; omega
        have hgk : (evenHeadSubdivision T.blocks)[k] =
            (mergeOddRunGroups [2] bs)[k - a]'hka_lt := by
          simp only [hG_split]; rw [List.getElem_append_right (by simp; omega)]; congr 1; simp
        have hrz_mem : T.blocksFun r ∈ ((mergeOddRunGroups [2] bs)[k - a]'hka_lt).head? := by
          rw [hget, ← hgk]; exact getElem_zero_mem_head hj
        have hoz := mergeOddRunGroups_odd_head_of_pos [2] bs hka_lt (by omega) _ hrz_mem
        rcases hT (T.blocksFun r) (T.blocksFun_mem_blocks r) with h1 | h2
        · exact h1
        · rw [h2] at hoz; exact absurd hoz (by decide)
    · intro hcond; by_contra hj_ne
      have hev_r : Even (T.blocksFun r) := by
        rw [hget]; exact (hG _ (List.getElem_mem hk)).2 _ (getElem_mem_tail hj hj_ne)
      have hr2 : T.blocksFun r = 2 := by
        rcases hT _ (T.blocksFun_mem_blocks r) with h1 | h2
        · rw [h1] at hev_r; exact absurd hev_r (by decide)
        · exact h2
      rcases hcond with h1 | hfirst; · omega
      have ha_lt : a < T.length := by change a < T.blocks.length; rw [hT_blk]; simp
      have hTa : T.blocksFun ⟨a, ha_lt⟩ = 2 := by
        change T.blocks[a] = 2
        have hg : T.blocks[a] = (List.replicate a 1 ++ 2 :: bs)[a]'(hT_blk ▸ ha_lt) := by
          simp [hT_blk]
        rw [hg, List.getElem_append_right (by simp)]; simp
      have hka : a ≤ k := by
        by_contra hlt
        have hg : (evenHeadSubdivision T.blocks)[k] =
            ((List.replicate a 1).map (fun x ↦ [x]))[k]'(by simp; omega) := by
          simp only [hG_split]; rw [List.getElem_append_left (by simp; omega)]
        have hgk1 : (evenHeadSubdivision T.blocks)[k].length = 1 := by rw [hg]; simp
        omega
      have ht : (List.replicate a 1).map (fun x ↦ [x]) = (evenHeadSubdivision T.blocks).take a := by
        rw [hG_split, List.take_left' (by simp)]
      have htk : (evenHeadSubdivision T.blocks).take k =
          (evenHeadSubdivision T.blocks).take a ++
            ((evenHeadSubdivision T.blocks).drop a).take (k - a) := by
        conv_lhs => rw [show k = a + (k - a) by omega]
        rw [List.take_add]
      have hle : a ≤ ((evenHeadSubdivision T.blocks).take k).flatten.length := by
        have ha_fl : ((evenHeadSubdivision T.blocks).take a).flatten.length = a := by
          rw [← ht, map_singleton_flatten, List.length_replicate]
        rw [htk, List.flatten_append, List.length_append]; omega
      have := hfirst ⟨a, ha_lt⟩ (show (⟨a, ha_lt⟩ : Fin T.length) < r by change a < r.1; omega)
      omega

/-- An even-type flock of `n`, represented canonically by its `{1, 2}`-tail composition. -/
@[expose] def EvenFlock (n : ℕ) : Type := {T : Composition n // IsEvenFlockTail T}

/-- Extensionality for `EvenFlock n`. -/
@[ext] theorem EvenFlock.ext {n : ℕ} {F₁ F₂ : EvenFlock n} (h : F₁.1 = F₂.1) : F₁ = F₂ :=
  Subtype.ext h

/-- Decidable equality on `EvenFlock n`. -/
instance instDecidableEqEvenFlock (n : ℕ) : DecidableEq (EvenFlock n) :=
  inferInstanceAs (DecidableEq {T : Composition n // IsEvenFlockTail T})

/-- Finite-type instance on `EvenFlock n`. -/
instance instFintypeEvenFlock (n : ℕ) : Fintype (EvenFlock n) :=
  inferInstanceAs (Fintype {T : Composition n // IsEvenFlockTail T})

/-- The `{1, 2}`-tail composition of an even flock `F : EvenFlock n`. -/
@[expose] def EvenFlock.tail {n : ℕ} (F : EvenFlock n) : Composition n := F.1

/-- The head composition of an even flock `F : EvenFlock n`. -/
@[expose] def EvenFlock.head {n : ℕ} (F : EvenFlock n) : Composition n := evenToHead F.tail

/-- The refinement interval `[F.head, F.tail]` of compositions belonging to `F : EvenFlock n`. -/
def EvenFlock.carrier {n : ℕ} (F : EvenFlock n) : Finset (Composition n) :=
  compositionInterval F.head F.tail

/-- Unfolding lemma for `EvenFlock.tail`. -/
@[simp, grind =] theorem EvenFlock.tail_def {n : ℕ} (F : EvenFlock n) : F.tail = F.1 := by rfl

/-- Unfolding lemma for `EvenFlock.head`. -/
theorem EvenFlock.head_def {n : ℕ} (F : EvenFlock n) : F.head = evenToHead F.tail := by rfl

/-- Unfolding lemma for `EvenFlock.carrier`. -/
theorem EvenFlock.carrier_def {n : ℕ} (F : EvenFlock n) :
    F.carrier = compositionInterval F.head F.tail := by rfl

/-- Membership in `F.carrier` holds iff `F.head ≼ P` and `P ≼ F.tail`. -/
@[simp, grind =] theorem EvenFlock.mem_carrier_iff {n : ℕ} {F : EvenFlock n} {P : Composition n} :
    P ∈ F.carrier ↔ CompositionRefines F.head P ∧ CompositionRefines P F.tail :=
  mem_compositionInterval_iff

/-- `F.tail` satisfies `IsEvenFlockTail`. -/
theorem EvenFlock.isEvenFlockTail {n : ℕ} (F : EvenFlock n) : IsEvenFlockTail F.tail := F.2

/-- `F.head` satisfies `IsEvenFlockHead`. -/
theorem EvenFlock.isEvenFlockHead {n : ℕ} (F : EvenFlock n) : IsEvenFlockHead F.head :=
  isEvenFlockHead_evenToHead F.isEvenFlockTail.isEvenType

/-- `evenToTail F.head = F.tail` for every `F : EvenFlock n`. -/
@[simp] theorem EvenFlock.evenToTail_head {n : ℕ} (F : EvenFlock n) :
    evenToTail F.head = F.tail := by
  rw [EvenFlock.head_def, evenToTail_evenToHead,
    evenToTail_eq_self_of_isEvenFlockTail F.isEvenFlockTail]

/-- `F.head` precedes `F.tail`. -/
theorem EvenFlock.head_refines_tail {n : ℕ} (F : EvenFlock n) :
    CompositionRefines F.head F.tail := evenToHead_compositionRefines F.tail

/-- `F.head` belongs to `F.carrier`. -/
theorem EvenFlock.head_mem_carrier {n : ℕ} (F : EvenFlock n) : F.head ∈ F.carrier :=
  EvenFlock.mem_carrier_iff.mpr ⟨compositionRefines_refl _, F.head_refines_tail⟩

/-- `F.tail` belongs to `F.carrier`. -/
theorem EvenFlock.tail_mem_carrier {n : ℕ} (F : EvenFlock n) : F.tail ∈ F.carrier :=
  EvenFlock.mem_carrier_iff.mpr ⟨F.head_refines_tail, compositionRefines_refl _⟩

/-- `oddPartCount F.head = oddPartCount F.tail`. -/
@[simp] theorem EvenFlock.oddPartCount_head {n : ℕ} (F : EvenFlock n) :
    oddPartCount F.head = oddPartCount F.tail := oddPartCount_evenToHead F.tail

/-- `orbitHalfDim F.head = orbitHalfDim F.tail`. -/
@[simp] theorem EvenFlock.orbitHalfDim_head {n : ℕ} (F : EvenFlock n) :
    orbitHalfDim F.head = orbitHalfDim F.tail := orbitHalfDim_evenToHead F.tail

/-- Equivalence between `EvenFlock n` and even-flock heads `{H // IsEvenFlockHead H}`. -/
def evenFlockHeadEquiv (n : ℕ) : EvenFlock n ≃ {H : Composition n // IsEvenFlockHead H} where
  toFun F := ⟨F.head, F.isEvenFlockHead⟩
  invFun H := ⟨evenToTail H.1, isEvenFlockTail_evenToTail H.1⟩
  left_inv F := EvenFlock.ext F.evenToTail_head
  right_inv H := Subtype.ext (evenToHead_evenToTail_of_isEvenFlockHead H.2)

/-- Applying `evenFlockHeadEquiv` returns `F.head`. -/
@[simp, grind =] theorem evenFlockHeadEquiv_apply_coe {n : ℕ} (F : EvenFlock n) :
    ((evenFlockHeadEquiv n F) : Composition n) = F.head := by rfl

/-- Every composition `P ∈ F.carrier` has `oddPartCount P = oddPartCount F.tail`. -/
theorem EvenFlock.oddPartCount_eq_of_mem_carrier {n : ℕ} {F : EvenFlock n} {P : Composition n}
    (hP : P ∈ F.carrier) : oddPartCount P = oddPartCount F.tail :=
  (oddPartCount_eq_on_interval F.oddPartCount_head hP).trans F.oddPartCount_head

/-- Every composition `P ∈ F.carrier` has `orbitHalfDim P = orbitHalfDim F.tail`. -/
theorem EvenFlock.orbitHalfDim_eq_of_mem_carrier {n : ℕ} {F : EvenFlock n} {P : Composition n}
    (hP : P ∈ F.carrier) : orbitHalfDim P = orbitHalfDim F.tail :=
  (orbitHalfDim_eq_on_interval F.oddPartCount_head hP).trans F.orbitHalfDim_head

/-- Every composition `P ∈ F.carrier` satisfies `evenToTail P = F.tail` and `IsEvenType P`. -/
theorem EvenFlock.evenToTail_eq_and_isEvenType_of_mem_carrier {n : ℕ} {F : EvenFlock n}
    {P : Composition n} (hP : P ∈ F.carrier) :
    evenToTail P = F.tail ∧ IsEvenType P := by
  obtain ⟨hHP, hPT⟩ := EvenFlock.mem_carrier_iff.mp hP
  have hHP_bd := compositionRefines_iff_boundaries_subset.mp hHP
  obtain ⟨U, hU_sum, hU_flat⟩ := compositionRefines_iff_exists_blocks_subdivision.mp hPT
  have hU_ne : ∀ u ∈ U, u ≠ [] := fun u hu hnil ↦ by
    have h0 : (0 : ℕ) ∈ P.blocks := hU_sum ▸ List.mem_map.mpr ⟨u, hu, by simp [hnil]⟩
    exact absurd (P.blocks_pos h0) (by omega)
  have hU_tail_two : ∀ k (hk : k < U.length), ∀ z ∈ U[k].tail, z = 2 := fun k hk ↦
    subdivision_tail_eq_two hHP_bd hU_ne hU_sum hU_flat (fun r hnot_H ↦ by
      rw [EvenFlock.head_def, evenToHead_boundary_castSucc_mem_iff F.isEvenFlockTail] at hnot_H
      push Not at hnot_H
      exact (F.isEvenFlockTail _ (F.tail.blocksFun_mem_blocks r)).resolve_left hnot_H.1) hk
  have htail_eq : evenToTail P = F.tail := by
    ext1; change (P.blocks.map evenTailBlock).flatten = F.tail.blocks
    rw [← hU_sum, ← hU_flat, List.map_map]; congr 1
    refine List.ext_getElem (by simp) fun k _ hk₂ ↦ ?_
    simp only [List.getElem_map, Function.comp_apply]
    have hhd : ∀ c ∈ U[k].head?, c = 1 ∨ c = 2 := by
      intro c hc; rcases hgk : U[k] with _ | ⟨c0, cs⟩
      · exact absurd hgk (hU_ne _ (List.getElem_mem hk₂))
      · rw [hgk, List.head?_cons, Option.mem_def, Option.some.injEq] at hc; rw [← hc]
        exact F.isEvenFlockTail c0
          (hU_flat ▸ List.mem_flatten.mpr ⟨U[k], List.getElem_mem hk₂, hgk ▸ List.mem_cons_self⟩)
    exact evenTailBlock_sum_of_head_ones_twos (hU_ne _ (List.getElem_mem hk₂)) hhd
      (hU_tail_two k hk₂)
  refine ⟨htail_eq, ?_⟩
  obtain ⟨_, hH_ones | ⟨a, e, rest, hH_blk, he, he2, _⟩⟩ :=
    (isEvenFlockHead_iff F.head).mp F.isEvenFlockHead
  · rw [hH_ones] at hHP
    exact (compositionRefines_antisymm (compositionRefines_ones P) hHP).symm ▸ isEvenType_ones n
  · obtain ⟨L, hL_sum, hL_flat⟩ := compositionRefines_iff_exists_blocks_subdivision.mp hHP
    have hL_pos : ∀ v ∈ L, ∀ x ∈ v, 0 < x := fun v hv x hx ↦
      P.blocks_pos (hL_flat ▸ List.mem_flatten.mpr ⟨v, hv, hx⟩)
    obtain ⟨hL₂_sum, hL₂_flat⟩ :=
      drop_sublists_of_replicate_one a L (e :: rest) hL_pos (hL_sum.trans hH_blk)
    rcases hL₂_flat_head : (L.drop a).flatten with _ | ⟨c, cs⟩
    · have hs := congrArg List.sum hL₂_sum; rw [← List.sum_flatten, hL₂_flat_head] at hs
      simp at hs; omega
    · have hP_blk : P.blocks = List.replicate a 1 ++ c :: cs := by
        rw [← hL_flat, hL₂_flat, hL₂_flat_head]
      have hones_id :=
        evenTailBlocks_eq_self_of_ones_twos (l := List.replicate a 1)
          fun _ hx ↦ Or.inl (List.eq_of_mem_replicate hx)
      have hT_blk : F.tail.blocks =
          List.replicate a 1 ++ (evenTailBlock c ++ evenTailBlocks cs) := by
        rw [← htail_eq]; change evenTailBlocks P.blocks = _
        rw [hP_blk, evenTailBlocks_append, evenTailBlocks_cons, hones_id]
      have hT_blk_H : F.tail.blocks =
          List.replicate a 1 ++ (evenTailBlock e ++ evenTailBlocks rest) := by
        rw [← F.evenToTail_head]; change evenTailBlocks F.head.blocks = _
        rw [hH_blk, evenTailBlocks_append, evenTailBlocks_cons, hones_id]
      have hce_eq := List.append_cancel_left (hT_blk.symm.trans hT_blk_H)
      have hc_even : Even c := by
        by_contra hc_odd
        have h1 : (evenTailBlock c ++ evenTailBlocks cs).head? = some 1 := by
          simp [evenTailBlock, hc_odd]
        rcases he with ⟨d, rfl⟩
        have hev : Even (d + d) := ⟨d, rfl⟩
        have h2 : (evenTailBlock (d + d) ++ evenTailBlocks rest).head? = some 2 := by
          simp only [evenTailBlock, hev, ↓reduceIte, show (d + d) / 2 = d by omega]
          rw [show d = (d - 1) + 1 by omega, List.replicate_succ]; rfl
        rw [hce_eq, h2] at h1; simp at h1
      have hc_pos : 0 < c := P.blocks_pos (by rw [hP_blk]; simp)
      have hc_ne1 : c ≠ 1 := by rcases hc_even with ⟨d, rfl⟩; omega
      rw [isEvenType_def, list_find_bne_one_eq_dropWhile, hP_blk,
        dropWhile_replicate_one_append, List.dropWhile_cons, beq_false_of_ne hc_ne1]
      exact hc_even

/-- Every composition `P ∈ F.carrier` has even type. -/
theorem EvenFlock.isEvenType_of_mem_carrier {n : ℕ} {F : EvenFlock n} {P : Composition n}
    (hP : P ∈ F.carrier) : IsEvenType P :=
  (EvenFlock.evenToTail_eq_and_isEvenType_of_mem_carrier hP).2

/-- Every composition `P ∈ F.carrier` has `evenToTail P = F.tail`. -/
theorem EvenFlock.evenToTail_eq_of_mem_carrier {n : ℕ} {F : EvenFlock n} {P : Composition n}
    (hP : P ∈ F.carrier) : evenToTail P = F.tail :=
  (EvenFlock.evenToTail_eq_and_isEvenType_of_mem_carrier hP).1

/-- Every composition `P ∈ F.carrier` has `evenToHead P = F.head`. -/
theorem EvenFlock.evenToHead_eq_of_mem_carrier {n : ℕ} {F : EvenFlock n} {P : Composition n}
    (hP : P ∈ F.carrier) : evenToHead P = F.head := by
  have h1 := EvenFlock.evenToTail_eq_of_mem_carrier hP
  have hH := isEvenFlockHead_evenToHead (EvenFlock.isEvenType_of_mem_carrier hP)
  rw [← evenToHead_evenToTail_of_isEvenFlockHead hH, evenToTail_evenToHead, h1, EvenFlock.head_def]

/-- Partition of even-type compositions into even flocks: `P` has even type if and only if `P`
belongs to `F.carrier` for a unique `F : EvenFlock n`. -/
theorem existsUnique_evenFlock_of_isEvenType {n : ℕ} (P : Composition n) :
    IsEvenType P ↔ ∃! F : EvenFlock n, P ∈ F.carrier := by
  constructor
  · intro hP
    let F : EvenFlock n := ⟨evenToTail P, isEvenFlockTail_evenToTail P⟩
    have hF_head : F.head = evenToHead P := by
      change evenToHead (evenToTail P) = evenToHead P
      rw [← evenToTail_evenToHead P,
        evenToHead_evenToTail_of_isEvenFlockHead (isEvenFlockHead_evenToHead hP)]
    refine ⟨F, EvenFlock.mem_carrier_iff.mpr
      ⟨hF_head ▸ evenToHead_compositionRefines P, compositionRefines_evenToTail P⟩,
      fun _ hF' ↦ EvenFlock.ext (EvenFlock.evenToTail_eq_of_mem_carrier hF').symm⟩
  · rintro ⟨_, hF, _⟩; exact EvenFlock.isEvenType_of_mem_carrier hF

/-- For `1 ≤ n`, the number of even-type flocks of `n` equals `Nat.fib (n + 1)`. -/
theorem card_evenFlock {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (EvenFlock n) = Nat.fib (n + 1) := by
  rcases n with _ | m; · omega
  change Fintype.card {T : Composition (m + 1) // IsEvenFlockTail T} = Nat.fib (m + 2)
  rw [Fintype.card_subtype]; exact card_composition_ones_twos (m + 1)

/-- Sum identity `2 * #even + #odd = l.sum` for `{1, 2}`-lists. -/
theorem list_two_mul_even_add_odd_of_ones_twos :
    ∀ {l : List ℕ}, (∀ x ∈ l, x = 1 ∨ x = 2) →
      2 * l.countP (fun x ↦ decide (Even x)) + l.countP (fun x ↦ decide (Odd x)) = l.sum
  | [], _ => rfl
  | x :: xs, h => by
    have ih := list_two_mul_even_add_odd_of_ones_twos fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    rcases h x List.mem_cons_self with rfl | rfl
    · have hne : ¬ Even 1 := by decide
      simp only [List.countP_cons, hne, decide_false, Bool.false_eq_true, ↓reduceIte, odd_one,
        decide_true, List.sum_cons]; omega
    · have hno : ¬ Odd 2 := by decide
      simp only [List.countP_cons, even_two, decide_true, ↓reduceIte, hno, decide_false,
        Bool.false_eq_true, Nat.add_zero, List.sum_cons]; omega

/-- For an even-flock tail `T`, `evenPartCount T = orbitHalfDim T`. -/
theorem evenPartCount_eq_orbitHalfDim_of_isEvenFlockTail {n : ℕ} {T : Composition n}
    (hT : IsEvenFlockTail T) : evenPartCount T = orbitHalfDim T := by
  have hsum : 2 * evenPartCount T + oddPartCount T = n := by
    rw [evenPartCount_def, oddPartCount_def, list_two_mul_even_add_odd_of_ones_twos hT,
      T.blocks_sum]
  have := two_mul_orbitHalfDim T; have := oddPartCount_le T; omega

/-- For an even flock `F : EvenFlock n`, `F.tail.length = n - orbitHalfDim F.tail`. -/
theorem EvenFlock.tail_length {n : ℕ} (F : EvenFlock n) :
    F.tail.length = n - orbitHalfDim F.tail := by
  have := evenPartCount_add_oddPartCount F.tail
  have := evenPartCount_eq_orbitHalfDim_of_isEvenFlockTail F.isEvenFlockTail
  have := two_mul_orbitHalfDim F.tail; have := oddPartCount_le F.tail; omega

/-- If `orbitHalfDim F.tail = 0`, then `F.head = Composition.ones n`, `F.tail = Composition.ones
n`, and `F.carrier = {Composition.ones n}`. -/
theorem EvenFlock.eq_ones_of_orbitHalfDim_eq_zero {n : ℕ} (F : EvenFlock n)
    (hk : orbitHalfDim F.tail = 0) :
    F.head = Composition.ones n ∧ F.tail = Composition.ones n ∧
      F.carrier = {Composition.ones n} := by
  have hT : F.tail = Composition.ones n :=
    Composition.eq_ones_iff_length.mpr (by rw [F.tail_length, hk, Nat.sub_zero])
  have hH : F.head = Composition.ones n := by
    rw [EvenFlock.head_def, hT, evenToHead_eq_self_of_isEvenFlockHead (isEvenFlockHead_ones n)]
  refine ⟨hH, hT, ?_⟩; ext P; rw [EvenFlock.mem_carrier_iff, hH, hT, Finset.mem_singleton]
  exact ⟨fun h ↦ compositionRefines_antisymm h.2 h.1,
    fun h ↦ h ▸ ⟨compositionRefines_refl _, compositionRefines_refl _⟩⟩

/-- For `1 ≤ orbitHalfDim F.tail`, `F.tail.length - F.head.length = orbitHalfDim F.tail - 1`. -/
theorem EvenFlock.tail_length_sub_head_length {n : ℕ} (F : EvenFlock n)
    (hk : 1 ≤ orbitHalfDim F.tail) : F.tail.length - F.head.length = orbitHalfDim F.tail - 1 := by
  have hne : F.head ≠ Composition.ones n := fun hH ↦ by
    have : orbitHalfDim F.head = 0 := by rw [hH, orbitHalfDim_ones]
    rw [F.orbitHalfDim_head] at this; omega
  obtain ⟨_, h1 | ⟨a, e, rest, hblk, he, _, hodd⟩⟩ :=
    (isEvenFlockHead_iff F.head).mp F.isEvenFlockHead
  · exact absurd h1 hne
  · have ha0 : (List.replicate a 1).countP (fun x ↦ decide (Even x)) = 0 :=
      List.countP_eq_zero.mpr fun x hx ↦ by rw [List.eq_of_mem_replicate hx]; decide
    have hr0 : rest.countP (fun x ↦ decide (Even x)) = 0 :=
      List.countP_eq_zero.mpr fun x hx ↦ by simp [Nat.not_even_iff_odd.mpr (hodd x hx)]
    have hev_H : evenPartCount F.head = 1 := by
      rw [evenPartCount_def, hblk, List.countP_append, List.countP_cons]; simp [he, ha0, hr0]
    have hH_len : F.head.length = 1 + oddPartCount F.tail := by
      rw [← evenPartCount_add_oddPartCount F.head, hev_H, F.oddPartCount_head]
    have := F.tail_length; have := two_mul_orbitHalfDim F.tail
    have := oddPartCount_le F.tail; omega

/-- Cardinality `F.carrier.card = 2 ^ (orbitHalfDim F.tail - 1)` for every `F : EvenFlock n`. -/
@[simp] theorem EvenFlock.card_carrier {n : ℕ} (F : EvenFlock n) :
    F.carrier.card = 2 ^ (orbitHalfDim F.tail - 1) := by
  by_cases hk : orbitHalfDim F.tail = 0
  · rw [(F.eq_ones_of_orbitHalfDim_eq_zero hk).2.2, Finset.card_singleton, hk]; rfl
  · rw [EvenFlock.carrier_def, card_compositionInterval F.head_refines_tail,
      F.tail_length_sub_head_length (by omega)]

end Papers.arxiv_2507_03769
