module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassie Archer, Aaron Geary, Robert P.
   Laudone, "Seaweed algebras with restricted part sizes", arXiv:2512.05890v3,
   https://arxiv.org/abs/2512.05890. Original paper copyright (c) 2026 Kassie Archer, Aaron Geary,
   Robert P. Laudone, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2512_05890.PrefixReplacement
public import Papers.arxiv_2512_05890.Structure
import Papers.arxiv_2512_05890.RestrictedEnum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Acyclic Part-Size Triples `{1, 2, 3}` and `{1, 3, 4}` (Theorems 4.4 and 4.5)

Formalization of Theorems 4.4 (`\label{thm: 123}`, lines 1108–1144) and 4.5 (`\label{thm: 134}`,
lines 1146–1208) from Kassie Archer, Aaron Geary, and Robert P. Laudone, *Seaweed algebras with
restricted part sizes* (`arXiv:2512.05890v3`), under standard Lean axioms.
- Proof-exposition note (`line 1163`): the proof text writes `\frac{4|1}{3|1|1}` when swapping
  `\frac{3}{1|4}` top and bottom, whereas swapping yields `\frac{1|4}{3|1|1}` (used below; both
  prefixes share `2`-connectivity word `21` and index `2`).
-/

public section

namespace Papers.arxiv_2512_05890

/-! ### Shared prefix, partial-sum, count, and GF helpers -/

private def listPrefixSums (L : List ℕ) : List ℕ :=
  (List.range L.length).map fun i ↦ (L.take (i + 1)).sum
private def goodPrefix (L M : List ℕ) : Bool :=
  (listPrefixSums L).all fun z ↦ !(listPrefixSums M).elem z && (z ≤ M.sum || z == L.sum)
private lemma partialSums_compOfList {L : List ℕ} (h : ∀ x ∈ L, 0 < x) :
    partialSums (compOfList L h) = (listPrefixSums L).toFinset := by
  ext m; simp only [listPrefixSums, List.mem_toFinset, List.mem_map, List.mem_range,
    mem_partialSums_iff]
  have hl : (compOfList L h).length = L.length := by simp [Composition.length]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, hl ▸ i.2, by simpa [Composition.sizeUpTo] using hi⟩,
    fun ⟨i, hi, hm⟩ ↦ ⟨⟨i, hl ▸ hi⟩, by simpa [Composition.sizeUpTo] using hm⟩⟩
private lemma mem_partialSums_of_goodPrefix {L M : List ℕ} (hL : ∀ x ∈ L, 0 < x)
    (hM : ∀ x ∈ M, 0 < x) (hg : goodPrefix L M = true) {z : ℕ}
    (hz : z ∈ partialSums (compOfList L hL)) :
    z ∉ partialSums (compOfList M hM) ∧ (z ≤ M.sum ∨ z = L.sum) := by
  rw [partialSums_compOfList] at hz ⊢
  have h := List.all_eq_true.mp hg z (List.mem_toFinset.mp hz)
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.elem_eq_mem, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h; exact ⟨by simpa using h.1, h.2⟩
private lemma mem_partialSums_append {a b x : ℕ} (c₁ : Composition a) (c₂ : Composition b) :
    x ∈ partialSums (c₁.append c₂) ↔ x ∈ partialSums c₁ ∨ ∃ y ∈ partialSums c₂, x = a + y := by
  have hsz (k) : (c₁.append c₂).sizeUpTo k =
      if k ≤ c₁.length then c₁.sizeUpTo k else a + c₂.sizeUpTo (k - c₁.length) := by
    rw [Composition.sizeUpTo, Composition.append_blocks]; split_ifs with hk
    · rw [List.take_append_of_le_length hk]; rfl
    · rw [List.take_append, List.take_of_length_le (by dsimp [Composition.length] at hk; omega),
        List.sum_append, c₁.blocks_sum]; rfl
  simp only [mem_partialSums_iff]; refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [hsz] at hi; split_ifs at hi with hle
    · exact .inl ⟨⟨i.1, by dsimp [Composition.length] at *; omega⟩, hi⟩
    · exact .inr ⟨c₂.sizeUpTo (i.1 + 1 - c₁.length), ⟨⟨i.1 - c₁.length, by
        have := i.2; simp [Composition.length, Composition.append_blocks] at *; omega⟩,
        by congr 2; dsimp; omega⟩, hi.symm⟩
  · rcases h with ⟨i, rfl⟩ | ⟨y, ⟨j, rfl⟩, rfl⟩
    · exact ⟨⟨i.1, by simp [Composition.length, Composition.append_blocks]; omega⟩,
        by rw [hsz, ite_eq_left_iff.mpr (by dsimp; omega)]⟩
    · exact ⟨⟨c₁.length + j.1, by simp [Composition.length, Composition.append_blocks]⟩,
        by rw [hsz, ite_eq_right_iff.mpr (by dsimp; omega)]; congr 2; dsimp; omega⟩
private lemma prefix_sum_mem_partialSums {n : ℕ} {P : List ℕ} {c : Composition n}
    (hpos : 0 < P.sum) (hP : P <+: c.blocks) : P.sum ∈ partialSums c := by
  rcases hP with ⟨r, hr⟩
  have hlenP : 0 < P.length := List.length_pos_of_ne_nil fun h ↦ by simp [h] at hpos
  have hlen : c.length = P.length + r.length := by simp [Composition.length, ← hr]
  exact mem_partialSums_iff.mpr ⟨⟨P.length - 1, by omega⟩, by
    simp [Composition.sizeUpTo, show P.length - 1 + 1 = P.length by omega, ← hr]⟩
private lemma prefix_singleton_iff_firstPart {n a : ℕ} (ha : 0 < a) (c : Composition n) :
    [a] <+: c.blocks ↔ firstPart c = a := by
  rcases h : c.blocks with _ | ⟨b, bs⟩
  · simp [firstPart_def, h, ha.ne]
  · simp only [firstPart_def, h, List.headD_cons]
    exact ⟨fun ⟨_, hl⟩ ↦ by cases hl; rfl, fun heq ↦ ⟨bs, by simp [heq]⟩⟩
private noncomputable def preCard (J : Set ℕ) (n k : ℕ) (U L : List ℕ) : ℕ := by
  classical exact ((restrictedIndecompMeanders J n).filter fun M ↦
    U <+: M.upper.blocks ∧ L <+: M.lower.blocks ∧ M.meanderIndex = k).card
private lemma preCard_def (J : Set ℕ) (n k : ℕ) (U L : List ℕ) [DecidablePred fun M : Meander n ↦
    U <+: M.upper.blocks ∧ L <+: M.lower.blocks ∧ M.meanderIndex = k] : preCard J n k U L =
    ((restrictedIndecompMeanders J n).filter fun M ↦ U <+: M.upper.blocks ∧ L <+: M.lower.blocks ∧
      M.meanderIndex = k).card := by classical unfold preCard; convert rfl
private lemma preCard_zero_r (J : Set ℕ) (U L : List ℕ) (n : ℕ) : preCard J n 0 U L = 0 := by
  classical rw [preCard_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun M hM _ ↦ by have := M.one_le_meanderIndex ((Meander.isIndecomposable_def M).mp
    (mem_restrictedIndecompMeanders_iff.mp hM).1).1; omega
private lemma preCard_lt {J : Set ℕ} {n k : ℕ} (U L : List ℕ) (hnk : n < k) :
    preCard J n k U L = 0 := by
  classical rw [preCard_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun M _ _ ↦ by have := M.meanderIndex_le; omega
private lemma preCard_lt_part {J : Set ℕ} {n k : ℕ} (U L : List ℕ) (hnU : n < U.sum) :
    preCard J n k U L = 0 := by
  classical rw [preCard_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro M _ ⟨⟨r, hr⟩, _, _⟩
  have := congr_arg List.sum hr; simp only [List.sum_append, M.upper.blocks_sum] at this; omega
private lemma preCard_firstPart_def (J : Set ℕ) (u l n k : ℕ) (hu : 0 < u) (hl : 0 < l)
    [DecidablePred fun M : Meander n ↦ firstPart M.upper = u ∧ firstPart M.lower = l ∧
      M.meanderIndex = k] : preCard J n k [u] [l] = ((restrictedIndecompMeanders J n).filter
      fun M ↦ firstPart M.upper = u ∧ firstPart M.lower = l ∧ M.meanderIndex = k).card := by
  classical rw [preCard_def]; congr 1; ext M
  simp [prefix_singleton_iff_firstPart hu, prefix_singleton_iff_firstPart hl]
private abbrev prefixMeander (L M : List ℕ) (m : ℕ) (hL : ∀ x ∈ L, 0 < x) (hM : ∀ x ∈ M, 0 < x)
    (hkm : M.sum + m = L.sum) : Meander L.sum :=
  ⟨compOfList L hL, ((compOfList M hM).append (.ones m)).cast hkm⟩
private lemma shiftTriple (a b c m n n' k k' i₁ i₂ : ℕ) (L₁ M₁ L₂ M₂ : List ℕ)
    (hkn : L₁.sum ≤ n := by simp; omega) (hn' : n - L₁.sum + L₂.sum = n' := by simp; omega)
    (hk' : ∀ i : ℕ, 1 ≤ i → (i = k + i₂ - i₁ ↔ i = k') := by intro _ _; omega)
    (hm : 0 < m := by decide) (hkm₁ : M₁.sum + m = L₁.sum := by decide)
    (hkm₂ : M₂.sum + m = L₂.sum := by decide) (hL₁ : ∀ x ∈ L₁, 0 < x := by decide)
    (hM₁ : ∀ x ∈ M₁, 0 < x := by decide) (hL₂ : ∀ x ∈ L₂, 0 < x := by decide)
    (hM₂ : ∀ x ∈ M₂, 0 < x := by decide)
    (hp : [L₁, M₁, L₂, M₂].all (·.all fun x ↦ (x == a) || (x == b) || (x == c)) = true := by
      decide) (hg₁ : goodPrefix L₁ M₁ = true := by decide)
    (hg₂ : goodPrefix L₂ M₂ = true := by decide)
    (hword : connectivityWord (prefixMeander L₁ M₁ m hL₁ hM₁ hkm₁) m
        (hkm₁ ▸ Nat.le_add_left m M₁.sum) = connectivityWord (prefixMeander L₂ M₂ m hL₂ hM₂ hkm₂)
        m (hkm₂ ▸ Nat.le_add_left m M₂.sum) := by decide)
    (hi₁ : (prefixMeander L₁ M₁ m hL₁ hM₁ hkm₁).compIndex = i₁ := by decide)
    (hi₂ : (prefixMeander L₂ M₂ m hL₂ hM₂ hkm₂).compIndex = i₂ := by decide) :
    preCard {a, b, c} n k L₁ M₁ = preCard {a, b, c} n' k' L₂ M₂ := by
  classical
  subst hn'
  have mkP {L} (h : ∀ x ∈ L, 0 < x) (hm : L ∈ [L₁, M₁, L₂, M₂]) :
      HasPartsIn {a, b, c} (compOfList L h) := by
    rw [hasPartsIn_iff, blocks_compOfList]; exact fun x hx ↦ by
      simpa [or_assoc] using List.all_eq_true.mp (List.all_eq_true.mp hp _ hm) x hx
  have himp {k₁ ℓ₁ k₂ ℓ₂} {c₁ : Composition k₁} {d₁ : Composition ℓ₁} {c₂ : Composition k₂}
      {d₂ : Composition ℓ₂} {α : Composition (n - L₁.sum)} {β : Composition (n - M₁.sum)}
      (h1 : ℓ₁ + (n - M₁.sum) = k₁ + (n - L₁.sum))
      (h2 : ℓ₂ + (n - M₁.sum) = k₂ + (n - L₁.sum)) (hk₂ : 0 < k₂)
      (hg : ∀ z ∈ partialSums c₁, z ∉ partialSums d₁ ∧ (z ≤ ℓ₁ ∨ z = k₁))
      (h : ∃ z < k₁ + (n - L₁.sum), z ∈ partialSums (c₁.append α) ∧
        z ∈ partialSums ((d₁.append β).cast h1)) : ∃ z < k₂ + (n - L₁.sum),
        z ∈ partialSums (c₂.append α) ∧ z ∈ partialSums ((d₂.append β).cast h2) := by
    rcases h with ⟨z, hz, hU, hL⟩
    simp only [mem_partialSums_append, partialSums_cast] at hU hL ⊢
    rcases hU with hc₁ | ⟨x, hx, rfl⟩ <;> rcases hL with hd₁ | ⟨y, hy, _⟩
    · exact absurd hd₁ (hg z hc₁).1
    · have := (bounds_of_mem_partialSums hy).1; exact (hg z hc₁).2.elim (fun _ ↦ by omega)
        fun hzk ↦ ⟨k₂, by omega, .inl (self_mem_partialSums _ hk₂), .inr ⟨y, hy, by omega⟩⟩
    · have := (bounds_of_mem_partialSums hx).1; have := (bounds_of_mem_partialSums hd₁).2; omega
    · exact ⟨k₂ + x, by omega, .inr ⟨x, hx, rfl⟩, .inr ⟨y, hy, by omega⟩⟩
  have hss := shiftStart_card_filter_sub_eq (J := {a, b, c}) (k₁ := L₁.sum) (ℓ₁ := M₁.sum)
    (k₂ := L₂.sum) (ℓ₂ := M₂.sum) (m := m) (n := n) (k := k) (lam₁ := compOfList L₁ hL₁)
    (mu₁ := compOfList M₁ hM₁) (lam₂ := compOfList L₂ hL₂) (mu₂ := compOfList M₂ hM₂)
    hkm₁ hkm₂ hkn hword (mkP hL₁ (by simp)) (mkP hM₁ (by simp)) (mkP hL₂ (by simp))
    (mkP hM₂ (by simp)) fun α β _ _ ↦ by
    simp only [Meander.isIndecomposable_def, Meander.isDecomposable_iff_exists_common_lt]
    simp only [show 1 ≤ L₁.sum + (n - L₁.sum) by omega, show 1 ≤ L₂.sum + (n - L₁.sum) by omega,
      true_and]
    exact not_iff_not.mpr
      ⟨himp _ _ (by omega) (fun z ↦ mem_partialSums_of_goodPrefix hL₁ hM₁ hg₁),
       himp _ _ (by omega) (fun z ↦ mem_partialSums_of_goodPrefix hL₂ hM₂ hg₂)⟩
  rw [preCard_def, preCard_def, show ((restrictedIndecompMeanders {a, b, c} n).filter fun M ↦
      L₁ <+: M.upper.blocks ∧ M₁ <+: M.lower.blocks ∧ M.meanderIndex = k) =
      ((restrictedIndecompMeanders {a, b, c} n).filter fun M ↦ CompStartsWith M.upper
        (compOfList L₁ hL₁) ∧ CompStartsWith M.lower (compOfList M₁ hM₁) ∧
        M.meanderIndex = k) from by ext M; simp [compStartsWith_iff], hss]
  congr 1; ext M'; simp only [Finset.mem_filter, mem_restrictedIndecompMeanders_iff,
    compStartsWith_iff, (Meander.meanderIndex_eq_compIndex _).trans hi₁,
    (Meander.meanderIndex_eq_compIndex _).trans hi₂]
  exact and_congr_right fun hM ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    hk' _ (M'.one_le_meanderIndex ((Meander.isIndecomposable_def M').mp hM.1).1)
private lemma swap_card_filter {J : Set ℕ} {n : ℕ} (P Q : Meander n → Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ M : Meander n, P M ↔ Q M.swap) :
    ((restrictedIndecompMeanders J n).filter P).card =
      ((restrictedIndecompMeanders J n).filter Q).card := by
  have hm {M : Meander n} : M ∈ restrictedIndecompMeanders J n ↔
      M.swap ∈ restrictedIndecompMeanders J n := by
    simp [Meander.isIndecomposable_swap_iff, Meander.hasPartsIn_swap_iff]
  exact Finset.card_bij (fun M _ ↦ M.swap) (fun M hM ↦ by
      simp only [Finset.mem_filter] at hM ⊢; exact ⟨hm.mp hM.1, (hPQ M).mp hM.2⟩)
    (fun _ _ _ _ h ↦ by simpa using congr_arg Meander.swap h) fun M hM ↦ ⟨M.swap, by
      simp only [Finset.mem_filter] at hM ⊢
      exact ⟨hm.mp hM.1, (hPQ M.swap).mpr (by simpa using hM.2)⟩, by simp⟩
private lemma swapPre (J : Set ℕ) (n k : ℕ) (U L : List ℕ) :
    preCard J n k U L = preCard J n k L U := by
  classical rw [preCard_def, preCard_def]
  exact swap_card_filter _ _ fun _ ↦ by simp [and_left_comm]
private lemma splitLower (a b c n k : ℕ) (U P : List ℕ) (hPn : P.sum < n := by simp; omega)
    (hab : a ≠ b := by decide) (hac : a ≠ c := by decide) (hbc : b ≠ c := by decide) :
    preCard {a, b, c} n k U P = preCard {a, b, c} n k U (P ++ [a]) +
      preCard {a, b, c} n k U (P ++ [b]) + preCard {a, b, c} n k U (P ++ [c]) := by
  classical
  let T (x : ℕ) := (restrictedIndecompMeanders {a, b, c} n).filter fun M ↦
    U <+: M.upper.blocks ∧ (P ++ [x]) <+: M.lower.blocks ∧ M.meanderIndex = k
  have hd {x y} (hxy : x ≠ y) : Disjoint (T x) (T y) := Finset.disjoint_filter.mpr
    fun M _ ⟨_, ⟨_, h1⟩, _⟩ ⟨_, ⟨_, h2⟩, _⟩ ↦ by
      have h := h1.trans h2.symm; simp only [List.append_assoc, List.cons_append, List.nil_append]
        at h; exact hxy (List.cons.inj (List.append_cancel_left h)).1
  have hsp : ((restrictedIndecompMeanders {a, b, c} n).filter fun M ↦
      U <+: M.upper.blocks ∧ P <+: M.lower.blocks ∧ M.meanderIndex = k) = T a ∪ T b ∪ T c := by
    ext M; simp only [T, Finset.mem_union, Finset.mem_filter, mem_restrictedIndecompMeanders_iff]
    refine ⟨fun ⟨⟨hInd, hparts⟩, hu, ⟨rest, hrest⟩, hi⟩ ↦ ?_, fun h ↦ by
      rcases h with (⟨hM, hu, hl, hi⟩ | ⟨hM, hu, hl, hi⟩) | ⟨hM, hu, hl, hi⟩ <;>
        exact ⟨hM, hu, (List.prefix_append _ _).trans hl, hi⟩⟩
    rcases rest with _ | ⟨x, rest'⟩
    · have := congr_arg List.sum hrest; simp [M.lower.blocks_sum] at this; omega
    have hpx : (P ++ [x]) <+: M.lower.blocks := ⟨rest', by simpa [List.append_assoc] using hrest⟩
    have hx : x = a ∨ x = b ∨ x = c := by
      simpa using (hasPartsIn_iff.mp (Meander.hasPartsIn_iff.mp hparts).2) x (hrest ▸ by simp)
    rcases hx with rfl | rfl | rfl <;> simp [hInd, hparts, hu, hpx, hi]
  rw [preCard_def, preCard_def, preCard_def, preCard_def, hsp,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd hac, hd hbc⟩),
    Finset.card_union_of_disjoint (hd hab)]
private lemma splitUpper (a b c n k : ℕ) (P L : List ℕ) (hPn : P.sum < n := by simp; omega)
    (hab : a ≠ b := by decide) (hac : a ≠ c := by decide) (hbc : b ≠ c := by decide) :
    preCard {a, b, c} n k P L = preCard {a, b, c} n k (P ++ [a]) L +
      preCard {a, b, c} n k (P ++ [b]) L + preCard {a, b, c} n k (P ++ [c]) L := by
  rw [swapPre _ n k P L, swapPre _ n k (P ++ [a]) L, swapPre _ n k (P ++ [b]) L,
    swapPre _ n k (P ++ [c]) L]; exact splitLower a b c n k L P hPn hab hac hbc
private lemma preCard_sum_eq_zero {J : Set ℕ} {n k : ℕ} (P₁ P₂ : List ℕ)
    (hsum : P₁.sum = P₂.sum) (hpos : 0 < P₁.sum) (hlt : P₁.sum < n) :
    preCard J n k P₁ P₂ = 0 := by
  classical rw [preCard_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro M hM ⟨hu, hl, _⟩
  have hm := Finset.mem_inter.mpr ⟨prefix_sum_mem_partialSums hpos hu,
    hsum ▸ prefix_sum_mem_partialSums (by omega) hl⟩
  rw [(M.isIndecomposable_iff_inter_partialSums (by omega)).mp
    (mem_restrictedIndecompMeanders_iff.mp hM).1, Finset.mem_singleton] at hm; omega
private lemma triple_indecompCount_eq {a b c n : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hcn : c < n) (k : ℕ) : indecompCount {a, b, c} n k = 2 * (preCard {a, b, c} n k [b] [a] +
      preCard {a, b, c} n k [c] [a] + preCard {a, b, c} n k [c] [b]) := by
  classical
  let F (p : ℕ × ℕ) := (restrictedIndecompMeanders {a, b, c} n).filter fun M ↦
    firstPart M.upper = p.1 ∧ firstPart M.lower = p.2 ∧ M.meanderIndex = k
  let S : Finset (ℕ × ℕ) := {(b, a), (c, a), (c, b), (a, b), (a, c), (b, c)}
  have hpart : (restrictedIndecompMeanders {a, b, c} n).filter (·.meanderIndex = k) =
      S.biUnion F := by
    ext M; simp only [F, S, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter, mem_restrictedIndecompMeanders_iff, Prod.exists]
    refine ⟨fun ⟨⟨hInd, hparts⟩, hi⟩ ↦ ?_, fun ⟨_, _, _, hM, _, _, hi⟩ ↦ ⟨hM, hi⟩⟩
    have hm (d : Composition n) (hd : HasPartsIn {a, b, c} d) :
        firstPart d = a ∨ firstPart d = b ∨ firstPart d = c := by
      simpa using (hasPartsIn_iff.mp hd) _ (firstPart_mem_blocks d (by omega))
    have hu := hm M.upper (Meander.hasPartsIn_iff.mp hparts).1
    have hl := hm M.lower (Meander.hasPartsIn_iff.mp hparts).2
    have hne : firstPart M.upper ≠ firstPart M.lower := fun hEq ↦ by
      have hp0 : 0 < firstPart M.upper := by rcases hu with h | h | h <;> omega
      have hP (c : Composition n) (hc : firstPart c = firstPart M.upper) :=
        prefix_sum_mem_partialSums (by simpa) ((prefix_singleton_iff_firstPart hp0 c).mpr hc)
      have hm := Finset.mem_inter.mpr ⟨hP M.upper rfl, hP M.lower hEq.symm⟩
      rw [(M.isIndecomposable_iff_inter_partialSums (by omega)).mp hInd,
        Finset.mem_singleton] at hm; simp at hm; omega
    refine ⟨firstPart M.upper, firstPart M.lower, ?_, ⟨hInd, hparts⟩, rfl, rfl, hi⟩
    rcases hu with hu | hu | hu <;> rcases hl with hl | hl | hl <;> simp_all
  have hd : (S : Set (ℕ × ℕ)).PairwiseDisjoint F := fun _ _ _ _ hpq ↦ Finset.disjoint_filter.mpr
    fun _ _ ⟨h1, h2, _⟩ ⟨h3, h4, _⟩ ↦ hpq (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))
  have hsw (u l) : (F (u, l)).card = (F (l, u)).card :=
    swap_card_filter _ _ fun _ ↦ by simp [and_left_comm]
  rw [indecompCount_def, hpart, Finset.card_biUnion hd]
  repeat' rw [Finset.sum_insert (by simp; omega)]
  rw [Finset.sum_singleton, ← hsw b a, ← hsw c a, ← hsw c b, ← preCard_firstPart_def _ b a n k
    (by omega) ha, ← preCard_firstPart_def _ c a n k (by omega) ha, ← preCard_firstPart_def _ c b
    n k (by omega) (by omega)]; ring
private lemma triple_indecompCount_eq_enum {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n k : ℕ) :
    indecompCount {a, b, c} n k = enumIndecompCount [a, b, c] n k := by
  rw [show ({a, b, c} : Set ℕ) = {x | x ∈ [a, b, c]} from by ext; simp]
  refine indecompCount_eq_enumIndecompCount (by simp [List.nodup_cons, hab, hac, hbc]) ?_ n k
  exact fun _ hx ↦ by rcases (by simpa using hx : _ = a ∨ _ = b ∨ _ = c) with rfl | rfl | rfl <;>
    assumption
private lemma range2_eq {α : Type*} [BEq α] [LawfulBEq α] {N K : ℕ} {f g : ℕ → ℕ → α}
    (h : (List.range N).all (fun n ↦ (List.range K).all fun k ↦ f n k == g n k) = true)
    {n k : ℕ} (hn : n < N) (hk : k < K) : f n k = g n k := beq_iff_eq.mp (List.all_eq_true.mp
  (List.all_eq_true.mp h n (List.mem_range.mpr hn)) k (List.mem_range.mpr hk))
private lemma range2_eq_rat {N K : ℕ} {f g : ℕ → ℕ → ℤ}
    (h : (List.range N).all (fun n ↦ (List.range K).all fun k ↦ f n k == g n k) = true)
    {n k : ℕ} (hn : n < N) (hk : k < K) : ((f n k : ℤ) : ℚ) = ((g n k : ℤ) : ℚ) :=
  congr_arg Int.cast (range2_eq h hn hk)
private lemma eq_add_mul_inv_of_mul_eq {A B C D : MvPowerSeries (Fin 2) ℚ}
    (hc : MvPowerSeries.constantCoeff D ≠ 0) (h : A * D = B * D + C) : A = B + C * D⁻¹ := by
  rw [(MvPowerSeries.eq_mul_inv_iff_mul_eq hc).mpr h, add_mul, mul_assoc B,
    MvPowerSeries.mul_inv_cancel _ hc, mul_one]
private lemma triple_scale_eq (b d : ℕ) {c : ℕ} (hc : 1 ≤ c) :
    meanderGF {c, b * c, d * c} = MvPowerSeries.subst (fun s : Fin 2 ↦ (MvPowerSeries.X s :
      MvPowerSeries (Fin 2) ℚ) ^ c) (meanderGF {1, b, d}) := by
  rw [show ({c, b * c, d * c} : Set ℕ) = scalePartSet c {1, b, d} from by
    ext x; simp [Nat.mul_comm, eq_comm], meanderGF_scalePartSet (by omega)]
private lemma triple_scale_subst_rw {c : ℕ} (hc : 1 ≤ c) {P Q : MvPowerSeries (Fin 2) ℚ} {b d : ℕ}
    (h : meanderGF {1, b, d} * Q = P) (hQ : MvPowerSeries.constantCoeff Q ≠ 0) :
    meanderGF {c, b * c, d * c} =
      MvPowerSeries.substAlgHom (MvPowerSeries.HasSubst.X_pow (by omega : c ≠ 0)) P *
      (MvPowerSeries.substAlgHom (MvPowerSeries.HasSubst.X_pow (by omega : c ≠ 0)) Q)⁻¹ := by
  rw [triple_scale_eq b d hc, substPow_inv_eq (by omega) h hQ]; simp

/-! ### Theorem 4.4: Enumeration for `{1, 2, 3}` and `{c, 2c, 3c}` -/

/-- Count `r_{n,k}` of indecomposable `{1, 2, 3}` meanders starting with `\frac{2}{1}`. -/
noncomputable def r123Count (n k : ℕ) : ℕ := preCard {1, 2, 3} n k [2] [1]
/-- Count `s_{n,k}` of indecomposable `{1, 2, 3}` meanders starting with `\frac{3}{1}`. -/
noncomputable def s123Count (n k : ℕ) : ℕ := preCard {1, 2, 3} n k [3] [1]
/-- Count `t_{n,k}` of indecomposable `{1, 2, 3}` meanders starting with `\frac{3}{2}`. -/
noncomputable def t123Count (n k : ℕ) : ℕ := preCard {1, 2, 3} n k [3] [2]

theorem r123Count_def (n k : ℕ) [DecidablePred fun M : Meander n ↦ firstPart M.upper = 2 ∧
    firstPart M.lower = 1 ∧ M.meanderIndex = k] : r123Count n k = ((restrictedIndecompMeanders
    {1, 2, 3} n).filter fun M ↦ firstPart M.upper = 2 ∧ firstPart M.lower = 1 ∧
    M.meanderIndex = k).card := preCard_firstPart_def {1, 2, 3} 2 1 n k (by decide) (by decide)
theorem s123Count_def (n k : ℕ) [DecidablePred fun M : Meander n ↦ firstPart M.upper = 3 ∧
    firstPart M.lower = 1 ∧ M.meanderIndex = k] : s123Count n k = ((restrictedIndecompMeanders
    {1, 2, 3} n).filter fun M ↦ firstPart M.upper = 3 ∧ firstPart M.lower = 1 ∧
    M.meanderIndex = k).card := preCard_firstPart_def {1, 2, 3} 3 1 n k (by decide) (by decide)
theorem t123Count_def (n k : ℕ) [DecidablePred fun M : Meander n ↦ firstPart M.upper = 3 ∧
    firstPart M.lower = 2 ∧ M.meanderIndex = k] : t123Count n k = ((restrictedIndecompMeanders
    {1, 2, 3} n).filter fun M ↦ firstPart M.upper = 3 ∧ firstPart M.lower = 2 ∧
    M.meanderIndex = k).card := preCard_firstPart_def {1, 2, 3} 3 2 n k (by decide) (by decide)
@[simp] theorem r123Count_zero_left (k : ℕ) : r123Count 0 k = 0 := preCard_lt_part _ _ (by decide)
@[simp] theorem r123Count_zero_right (n : ℕ) : r123Count n 0 = 0 := preCard_zero_r _ [2] [1] n
@[simp] theorem s123Count_zero_left (k : ℕ) : s123Count 0 k = 0 := preCard_lt_part _ _ (by decide)
@[simp] theorem s123Count_zero_right (n : ℕ) : s123Count n 0 = 0 := preCard_zero_r _ [3] [1] n
@[simp] theorem t123Count_zero_left (k : ℕ) : t123Count 0 k = 0 := preCard_lt_part _ _ (by decide)
@[simp] theorem t123Count_zero_right (n : ℕ) : t123Count n 0 = 0 := preCard_zero_r _ [3] [2] n
/-- For `n ≥ 4`, `i_{n,k}^{\{1,2,3\}} = 2 (r_{n,k} + s_{n,k} + t_{n,k})`. -/
theorem indecompCount_one_two_three_eq {n : ℕ} (hn : 4 ≤ n) (k : ℕ) :
    indecompCount {1, 2, 3} n k = 2 * (r123Count n k + s123Count n k + t123Count n k) :=
  triple_indecompCount_eq (by decide) (by decide) (by decide) (by omega) k
/-- Recurrence `r_{n,k} = r_{n-1,k} + s_{n-1,k}` for `n ≥ 4` (`line 1120`). -/
theorem r123Count_rec {n : ℕ} (hn : 4 ≤ n) (k : ℕ) :
    r123Count n k = r123Count (n - 1) k + s123Count (n - 1) k := by
  have hsp := splitUpper 1 2 3 (n - 1) k [] [1]
  simp only [List.nil_append] at hsp
  rw [r123Count, shiftTriple 1 2 3 1 n (n - 1) k k 1 1 [2] [1] [1] [],
    swapPre _ (n - 1) k [1] [], hsp,
    preCard_sum_eq_zero [1] [1] rfl (by decide) (by simp; omega), zero_add]; rfl
/-- Recurrence `s_{n,k} = r_{n-1,k-1} + t_{n-1,k-1}` for `n ≥ 5` (`lines 1122–1124`). -/
theorem s123Count_rec {n : ℕ} (hn : 5 ≤ n) (k : ℕ) :
    s123Count n k = r123Count (n - 1) (k - 1) + t123Count (n - 1) (k - 1) := by
  have hsp := splitLower 1 2 3 n k [3] [1]
  simp only [List.cons_append, List.nil_append] at hsp
  rw [s123Count, hsp, preCard_sum_eq_zero [3] [1, 2] rfl (by decide) (by simp; omega), add_zero,
    shiftTriple 1 2 3 1 n (n - 1) k (k - 1) 2 1 [3] [1, 1] [2] [1],
    (swapPre _ n k [3] [1, 3]).trans (shiftTriple 1 2 3 1 n (n - 1) k (k - 1) 2 1 [1, 3] [3]
      [3] [2])]; rfl
/-- Recurrence `t_{n,k} = r_{n-1,k}` for `n ≥ 4` (`line 1126`). -/
theorem t123Count_rec {n : ℕ} (hn : 4 ≤ n) (k : ℕ) : t123Count n k = r123Count (n - 1) k :=
  shiftTriple 1 2 3 1 n (n - 1) k k 1 1 [3] [2] [2] [1]
/-- Recurrence `i_{n,k}^{\{1,2,3\}} = i_{n-1,k}^{\{1,2,3\}} + i_{n-2,k-1}^{\{1,2,3\}} +
i_{n-3,k-1}^{\{1,2,3\}}` for `n ≥ 7` (`lines 1129–1138`). -/
theorem indecompCount_one_two_three_rec {n : ℕ} (hn : 7 ≤ n) (k : ℕ) :
    indecompCount {1, 2, 3} n k = indecompCount {1, 2, 3} (n - 1) k +
      indecompCount {1, 2, 3} (n - 2) (k - 1) + indecompCount {1, 2, 3} (n - 3) (k - 1) := by
  have h (m j : ℕ) (hm : 5 ≤ m) := And.intro (r123Count_rec (by omega : 4 ≤ m) j)
    (And.intro (s123Count_rec hm j) (t123Count_rec (by omega : 4 ≤ m) j))
  have hn0 := h n k (by omega); have hn1 := h (n - 1) k (by omega)
  have hn2 := h (n - 2) k (by omega); have hk1 := h (n - 1) (k - 1) (by omega)
  have hk2 := h (n - 2) (k - 1) (by omega)
  simp only [show n - 1 - 1 = n - 2 by omega, show n - 2 - 1 = n - 3 by omega]
    at hn1 hn2 hk1 hk2
  repeat rw [indecompCount_one_two_three_eq (by omega)]
  linarith [hn0.1, hn0.2.1, hn0.2.2, hn1.1, hn1.2.2, hn2.2.1, hk1.1, hk1.2.2, hk2.1, hk2.2.2]
private def i123Formula (n k : ℕ) : ℕ :=
  if n = 1 ∧ k = 1 then 1 else if n = 2 ∧ k = 1 then 2 else if n = 2 ∧ k = 2 then 1
  else if n = 3 ∧ k = 1 then 6 else if n = 3 ∧ k = 2 then 2 else if n = 3 ∧ k = 3 then 1
  else if n = 4 ∧ k = 1 then 6 else if n = 4 ∧ k = 2 then 6 else if n = 5 ∧ k = 1 then 8
  else if n = 5 ∧ k = 2 then 14 else if n = 5 ∧ k = 3 then 2 else if n = 6 ∧ k = 1 then 8
  else if n = 6 ∧ k = 2 then 26 else if n = 6 ∧ k = 3 then 10 else 0
private lemma i123_enum_check : (List.range 7).all (fun n ↦ (List.range 7).all fun k ↦
    enumIndecompCount [1, 2, 3] n k == i123Formula n k) = true := by decide
/-- Base values of `i_{n,k}^{\{1,2,3\}}` for `n ≤ 6` (`line 1140`). -/
theorem indecompCount_one_two_three_le_six {n : ℕ} (hn : n ≤ 6) (k : ℕ) :
    indecompCount {1, 2, 3} n k =
      if n = 1 ∧ k = 1 then 1 else if n = 2 ∧ k = 1 then 2 else if n = 2 ∧ k = 2 then 1
      else if n = 3 ∧ k = 1 then 6 else if n = 3 ∧ k = 2 then 2 else if n = 3 ∧ k = 3 then 1
      else if n = 4 ∧ k = 1 then 6 else if n = 4 ∧ k = 2 then 6 else if n = 5 ∧ k = 1 then 8
      else if n = 5 ∧ k = 2 then 14 else if n = 5 ∧ k = 3 then 2 else if n = 6 ∧ k = 1 then 8
      else if n = 6 ∧ k = 2 then 26 else if n = 6 ∧ k = 3 then 10 else 0 := by
  by_cases hk : k ≤ 6
  · rw [triple_indecompCount_eq_enum (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), range2_eq i123_enum_check (by omega) (by omega)]; rfl
  · rw [indecompCount_eq_zero_of_lt (by omega)]; symm
    simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega]
private lemma gf123_coeff_check : (List.range 7).all (fun n ↦ (List.range 5).all fun k ↦
    ((i123Formula n k : ℤ) - (if 1 ≤ n then i123Formula (n - 1) k else 0) - (if 2 ≤ n ∧ 1 ≤ k then
      i123Formula (n - 2) (k - 1) else 0) - (if 3 ≤ n ∧ 1 ≤ k then i123Formula (n - 3) (k - 1)
      else 0)) == ((if n = 1 ∧ k = 1 then (1 : ℤ) else 0) + (if n = 2 ∧ k = 1 then 1 else 0) +
      (if n = 2 ∧ k = 2 then 1 else 0) + 4 * (if n = 3 ∧ k = 1 then 1 else 0) + (if n = 3 ∧ k = 3
      then 1 else 0) + (if n = 4 ∧ k = 2 then 1 else 0) - 2 * (if n = 4 ∧ k = 3 then 1 else 0) +
      2 * (if n = 5 ∧ k = 1 then 1 else 0) - (if n = 5 ∧ k = 3 then 1 else 0) -
      (if n = 5 ∧ k = 4 then 1 else 0) - (if n = 6 ∧ k = 4 then 1 else 0))) = true := by decide
/-- Polynomial identity `(1 - x - x^2 y - x^3 y) I_{\{1,2,3\}}(x, y) = (x y + x^2 y^2 +
x^3 y^3)(1 - x - x^2 y - x^3 y) + 2 x^2 y + 4 x^3 y + 2 x^3 y^2 + 2 x^4 y^2 + 2 x^5 y`
(`line 1140`). -/
theorem indecompMeanderGF_one_two_three_mul :
    indecompMeanderGF {1, 2, 3} * (1 - gfX - gfX ^ 2 * gfY - gfX ^ 3 * gfY) =
      (gfX * gfY + gfX ^ 2 * gfY ^ 2 + gfX ^ 3 * gfY ^ 3) *
          (1 - gfX - gfX ^ 2 * gfY - gfX ^ 3 * gfY) + (2 * gfX ^ 2 * gfY + 4 * gfX ^ 3 * gfY +
          2 * gfX ^ 3 * gfY ^ 2 + 2 * gfX ^ 4 * gfY ^ 2 + 2 * gfX ^ 5 * gfY) := by
  rw [show indecompMeanderGF {1, 2, 3} * (1 - gfX - gfX ^ 2 * gfY - gfX ^ 3 * gfY) =
      indecompMeanderGF {1, 2, 3} - (gfX ^ 1 * gfY ^ 0) * indecompMeanderGF {1, 2, 3} -
      (gfX ^ 2 * gfY ^ 1) * indecompMeanderGF {1, 2, 3} -
      (gfX ^ 3 * gfY ^ 1) * indecompMeanderGF {1, 2, 3} by ring,
    show (gfX * gfY + gfX ^ 2 * gfY ^ 2 + gfX ^ 3 * gfY ^ 3) * (1 - gfX - gfX ^ 2 * gfY -
      gfX ^ 3 * gfY) + (2 * gfX ^ 2 * gfY + 4 * gfX ^ 3 * gfY + 2 * gfX ^ 3 * gfY ^ 2 + 2 *
      gfX ^ 4 * gfY ^ 2 + 2 * gfX ^ 5 * gfY) = gfX ^ 1 * gfY ^ 1 + gfX ^ 2 * gfY ^ 1 + gfX ^ 2 *
      gfY ^ 2 + 4 * (gfX ^ 3 * gfY ^ 1) + gfX ^ 3 * gfY ^ 3 + gfX ^ 4 * gfY ^ 2 - 2 * (gfX ^ 4 *
      gfY ^ 3) + 2 * (gfX ^ 5 * gfY ^ 1) - gfX ^ 5 * gfY ^ 3 - gfX ^ 5 * gfY ^ 4 -
      gfX ^ 6 * gfY ^ 4 by ring]
  apply ext_bivDeg; intro n k
  simp only [map_sub, map_add, ← map_ofNat MvPowerSeries.C, MvPowerSeries.coeff_C_mul,
    coeff_indecompMeanderGF, bivDeg_zero_apply, bivDeg_one_apply, Nat.zero_le, and_true,
    Nat.sub_zero, coeff_bivDeg_gfX_pow_mul_gfY_pow_mul, coeff_bivDeg_gfX_pow_mul_gfY_pow]
  by_cases hn : n ≤ 6
  · have hi {m j} (hm : m ≤ 6) : indecompCount {1, 2, 3} m j = i123Formula m j :=
      indecompCount_one_two_three_le_six hm j
    rw [hi hn, hi (by omega), hi (by omega), hi (by omega)]
    by_cases hk : k ≤ 4
    · have hq := range2_eq_rat gf123_coeff_check (n := n) (k := k) (by omega) (by omega)
      push_cast at hq; exact hq
    · simp [i123Formula, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
        show k ≠ 4 by omega, show k - 1 ≠ 1 by omega, show k - 1 ≠ 2 by omega,
        show k - 1 ≠ 3 by omega]
  · have := indecompCount_one_two_three_rec (by omega : 7 ≤ n) k
    have hn' : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 5 ∧ n ≠ 6 := by omega
    simp only [hn'.1, hn'.2.1, hn'.2.2.1, hn'.2.2.2.1, hn'.2.2.2.2.1, hn'.2.2.2.2.2, false_and,
      ↓reduceIte, mul_zero, add_zero, sub_zero, show 1 ≤ n by omega, show 2 ≤ n by omega,
      show 3 ≤ n by omega]
    rcases Nat.eq_zero_or_pos k with rfl | hk; · simp
    simp only [show 1 ≤ k by omega]
    exact_mod_cast (by omega : (indecompCount {1, 2, 3} n k : ℤ) -
      indecompCount {1, 2, 3} (n - 1) k - indecompCount {1, 2, 3} (n - 2) (k - 1) -
      indecompCount {1, 2, 3} (n - 3) (k - 1) = 0)
/-- Explicit bivariate GF for indecomposable `{1, 2, 3}` meanders (`line 1140`). -/
theorem indecompMeanderGF_one_two_three_eq :
    indecompMeanderGF {1, 2, 3} = gfX * gfY + gfX ^ 2 * gfY ^ 2 + gfX ^ 3 * gfY ^ 3 +
      (2 * gfX ^ 2 * gfY + 4 * gfX ^ 3 * gfY + 2 * gfX ^ 3 * gfY ^ 2 +
        2 * gfX ^ 4 * gfY ^ 2 + 2 * gfX ^ 5 * gfY) *
        (1 - gfX - gfX ^ 2 * gfY - gfX ^ 3 * gfY)⁻¹ :=
  eq_add_mul_inv_of_mul_eq (by simp) indecompMeanderGF_one_two_three_mul
/-- Polynomial equation for Theorem 4.4. -/
theorem meanderGF_one_two_three_mul :
    meanderGF {1, 2, 3} * ((1 - gfX - gfX ^ 2 * gfY - gfX ^ 3 * gfY) *
        (1 - gfX * gfY - gfX ^ 2 * gfY ^ 2 - gfX ^ 3 * gfY ^ 3) -
        (2 * gfX ^ 2 * gfY + 4 * gfX ^ 3 * gfY + 2 * gfX ^ 3 * gfY ^ 2 +
          2 * gfX ^ 4 * gfY ^ 2 + 2 * gfX ^ 5 * gfY)) =
      1 - gfX - gfX ^ 2 * gfY - gfX ^ 3 * gfY :=
  (Eq.trans (by congr 1; ring) (meanderGF_mul_eq_of_indecomp indecompMeanderGF_one_two_three_mul))
/-- Theorem 4.4 (`\label{thm: 123}`, lines 1109–1113): rational GF for `A_{\{1,2,3\}}(x, y)`. -/
theorem meanderGF_one_two_three_eq :
    meanderGF {1, 2, 3} = (1 - gfX - gfX ^ 2 * gfY - gfX ^ 3 * gfY) *
      ((1 - gfX - gfX ^ 2 * gfY - gfX ^ 3 * gfY) *
          (1 - gfX * gfY - gfX ^ 2 * gfY ^ 2 - gfX ^ 3 * gfY ^ 3) -
        (2 * gfX ^ 2 * gfY + 4 * gfX ^ 3 * gfY + 2 * gfX ^ 3 * gfY ^ 2 +
          2 * gfX ^ 4 * gfY ^ 2 + 2 * gfX ^ 5 * gfY))⁻¹ :=
  (MvPowerSeries.eq_mul_inv_iff_mul_eq (by simp)).mpr meanderGF_one_two_three_mul
/-- Theorem 4.4 (`\label{thm: 123}`, line 1114): `A_{\{c, 2c, 3c\}}` scaling (`c ≥ 1`). -/
theorem meanderGF_one_two_three_scale {c : ℕ} (hc : 1 ≤ c) :
    meanderGF {c, 2 * c, 3 * c} = MvPowerSeries.subst
      (fun s : Fin 2 ↦ (MvPowerSeries.X s : MvPowerSeries (Fin 2) ℚ) ^ c)
      (meanderGF {1, 2, 3}) := triple_scale_eq 2 3 hc
/-- Explicit scaled rational form for `A_{\{c, 2c, 3c\}}(x, y)` (`c ≥ 1`). -/
theorem meanderGF_one_two_three_scale_eq {c : ℕ} (hc : 1 ≤ c) :
    meanderGF {c, 2 * c, 3 * c} = (1 - gfX ^ c - gfX ^ (2 * c) * gfY ^ c -
        gfX ^ (3 * c) * gfY ^ c) *
      ((1 - gfX ^ c - gfX ^ (2 * c) * gfY ^ c - gfX ^ (3 * c) * gfY ^ c) *
          (1 - gfX ^ c * gfY ^ c - gfX ^ (2 * c) * gfY ^ (2 * c) -
            gfX ^ (3 * c) * gfY ^ (3 * c)) - (2 * gfX ^ (2 * c) * gfY ^ c +
          4 * gfX ^ (3 * c) * gfY ^ c + 2 * gfX ^ (3 * c) * gfY ^ (2 * c) +
          2 * gfX ^ (4 * c) * gfY ^ (2 * c) + 2 * gfX ^ (5 * c) * gfY ^ c))⁻¹ := by
  rw [triple_scale_subst_rw hc meanderGF_one_two_three_mul (by simp)]
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, MvPowerSeries.substAlgHom_X,
    ← pow_mul, Nat.mul_comm c 2, Nat.mul_comm c 3, Nat.mul_comm c 4, Nat.mul_comm c 5]

/-! ### Theorem 4.5: Enumeration for `{1, 3, 4}` and `{c, 3c, 4c}` -/

/-- Count `r_{n,k}` of indecomposable `{1, 3, 4}` meanders starting with `\frac{3}{1}`. -/
noncomputable def r134Count (n k : ℕ) : ℕ := preCard {1, 3, 4} n k [3] [1]
/-- Count `s_{n,k}` of indecomposable `{1, 3, 4}` meanders starting with `\frac{4}{1}`. -/
noncomputable def s134Count (n k : ℕ) : ℕ := preCard {1, 3, 4} n k [4] [1]
/-- Count `t_{n,k}` of indecomposable `{1, 3, 4}` meanders starting with `\frac{4}{3}`. -/
noncomputable def t134Count (n k : ℕ) : ℕ := preCard {1, 3, 4} n k [4] [3]

theorem r134Count_def (n k : ℕ) [DecidablePred fun M : Meander n ↦ firstPart M.upper = 3 ∧
    firstPart M.lower = 1 ∧ M.meanderIndex = k] : r134Count n k = ((restrictedIndecompMeanders
    {1, 3, 4} n).filter fun M ↦ firstPart M.upper = 3 ∧ firstPart M.lower = 1 ∧
    M.meanderIndex = k).card := preCard_firstPart_def {1, 3, 4} 3 1 n k (by decide) (by decide)
theorem s134Count_def (n k : ℕ) [DecidablePred fun M : Meander n ↦ firstPart M.upper = 4 ∧
    firstPart M.lower = 1 ∧ M.meanderIndex = k] : s134Count n k = ((restrictedIndecompMeanders
    {1, 3, 4} n).filter fun M ↦ firstPart M.upper = 4 ∧ firstPart M.lower = 1 ∧
    M.meanderIndex = k).card := preCard_firstPart_def {1, 3, 4} 4 1 n k (by decide) (by decide)
theorem t134Count_def (n k : ℕ) [DecidablePred fun M : Meander n ↦ firstPart M.upper = 4 ∧
    firstPart M.lower = 3 ∧ M.meanderIndex = k] : t134Count n k = ((restrictedIndecompMeanders
    {1, 3, 4} n).filter fun M ↦ firstPart M.upper = 4 ∧ firstPart M.lower = 3 ∧
    M.meanderIndex = k).card := preCard_firstPart_def {1, 3, 4} 4 3 n k (by decide) (by decide)
@[simp] theorem r134Count_zero_left (k : ℕ) : r134Count 0 k = 0 := preCard_lt_part _ _ (by decide)
@[simp] theorem r134Count_zero_right (n : ℕ) : r134Count n 0 = 0 := preCard_zero_r _ [3] [1] n
@[simp] theorem s134Count_zero_left (k : ℕ) : s134Count 0 k = 0 := preCard_lt_part _ _ (by decide)
@[simp] theorem s134Count_zero_right (n : ℕ) : s134Count n 0 = 0 := preCard_zero_r _ [4] [1] n
@[simp] theorem t134Count_zero_left (k : ℕ) : t134Count 0 k = 0 := preCard_lt_part _ _ (by decide)
@[simp] theorem t134Count_zero_right (n : ℕ) : t134Count n 0 = 0 := preCard_zero_r _ [4] [3] n
/-- For `n ≥ 5`, `i_{n,k}^{\{1,3,4\}} = 2 (r_{n,k} + s_{n,k} + t_{n,k})`. -/
theorem indecompCount_one_three_four_eq {n : ℕ} (hn : 5 ≤ n) (k : ℕ) :
    indecompCount {1, 3, 4} n k = 2 * (r134Count n k + s134Count n k + t134Count n k) :=
  triple_indecompCount_eq (by decide) (by decide) (by decide) (by omega) k
/-- Coupled recurrence `r_{n,k} = t_{n,k-1} + r_{n-2,k} + r_{n-2,k-1} + s_{n-2,k-1}` for `n ≥ 6`
(`line 1167`). -/
theorem r134Count_rec {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    r134Count n k = t134Count n (k - 1) + r134Count (n - 2) k + r134Count (n - 2) (k - 1) +
      s134Count (n - 2) (k - 1) := by
  have hsp1 := splitLower 1 3 4 n k [3] [1]
  have hsp2 := splitLower 1 3 4 n k [3] [1, 1]
  simp only [List.cons_append, List.nil_append] at hsp1 hsp2
  rw [r134Count, hsp1, hsp2, preCard_sum_eq_zero [3] [1, 1, 1] rfl (by decide)
      (by simp; omega), zero_add, (swapPre _ n k [3] [1, 3]).trans (shiftTriple 1 3 4 1 n n k
      (k - 1) 2 1 [1, 3] [3] [4] [3]), (swapPre _ n k [3] [1, 4]).trans (shiftTriple 1 3 4 2 n
      (n - 2) k k 2 2 [1, 4] [3] [3] [1]), (swapPre _ n k [3] [1, 1, 3]).trans (shiftTriple 1 3 4
      2 n (n - 2) k (k - 1) 3 2 [1, 1, 3] [3] [3] [1]), (swapPre _ n k [3] [1, 1, 4]).trans
      (shiftTriple 1 3 4 3 n (n - 2) k (k - 1) 3 2 [1, 1, 4] [3] [4] [1])]
  simp only [r134Count, s134Count, t134Count]; ring
/-- Coupled recurrence `s_{n,k} = r_{n-1,k} + t_{n-1,k}` for `n ≥ 6` (`line 1169`). -/
theorem s134Count_rec {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    s134Count n k = r134Count (n - 1) k + t134Count (n - 1) k := by
  have hsp := splitLower 1 3 4 n k [4] [1]
  simp only [List.cons_append, List.nil_append] at hsp
  rw [s134Count, hsp, preCard_sum_eq_zero [4] [1, 3] rfl (by decide) (by simp; omega),
    shiftTriple 1 3 4 2 n (n - 1) k k 2 2 [4] [1, 1] [3] [1], (swapPre _ n k [4] [1, 4]).trans
      (shiftTriple 1 3 4 1 n (n - 1) k k 1 1 [1, 4] [4] [4] [3])]
  simp only [r134Count, t134Count]; ring
/-- Coupled recurrence `t_{n,k} = r_{n-3,k} + s_{n-3,k}` for `n ≥ 6` (`line 1171`). -/
theorem t134Count_rec {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    t134Count n k = r134Count (n - 3) k + s134Count (n - 3) k := by
  have hsp := splitLower 1 3 4 n k [4] [3]
  have h2 : preCard {1, 3, 4} n k [4] [3, 4] = s134Count (n - 3) k := by
    by_cases hn7 : 7 ≤ n
    · exact (swapPre _ n k [4] [3, 4]).trans
        (shiftTriple 1 3 4 3 n (n - 3) k k 2 2 [3, 4] [4] [4] [1])
    · rw [swapPre _ n k [4] [3, 4], preCard_lt_part [3, 4] [4] (by simp; omega), s134Count,
        preCard_lt_part [4] [1] (by simp; omega)]
  simp only [List.cons_append, List.nil_append] at hsp
  rw [t134Count, hsp, preCard_sum_eq_zero [4] [3, 1] rfl (by decide) (by simp; omega), zero_add,
    (swapPre _ n k [4] [3, 3]).trans (shiftTriple 1 3 4 2 n (n - 3) k k 2 2 [3, 3] [4] [3] [1]),
    h2]; rfl
private def e134 (u l n k : ℕ) : ℕ :=
  enumIndecompFilterCount [1, 3, 4] (fun L₁ L₂ ↦ (L₁.headD 0 == u) && (L₂.headD 0 == l)) n k
private lemma pre134_eq_e134 (u l n k : ℕ) (hu : 0 < u := by decide) (hl : 0 < l := by decide) :
    preCard {1, 3, 4} n k [u] [l] = e134 u l n k := by
  classical rw [preCard_firstPart_def _ u l n k hu hl, show ({1, 3, 4} : Set ℕ) =
    {x | x ∈ [1, 3, 4]} from by ext; simp]; simp_rw [← and_assoc]
  exact card_filter_restrictedIndecompMeanders_index_eq (parts := [1, 3, 4]) (by decide)
    (fun _ hx ↦ by rcases (by simpa using hx : _ = 1 ∨ _ = 3 ∨ _ = 4) with rfl | rfl | rfl <;>
      decide) (fun L₁ L₂ ↦ (L₁.headD 0 == u) && (L₂.headD 0 == l))
    (fun M ↦ firstPart M.upper = u ∧ firstPart M.lower = l) fun M ↦ by simp [firstPart_def]

/-- Auxiliary bivariate GF `R(x, y) = \sum r_{n,k} x^n y^k` for `{1, 3, 4}` (`line 1173`). -/
noncomputable def R134 : MvPowerSeries (Fin 2) ℚ := fun d ↦ (r134Count (d 0) (d 1) : ℚ)
/-- Auxiliary bivariate GF `S(x, y) = \sum s_{n,k} x^n y^k` for `{1, 3, 4}` (`line 1173`). -/
noncomputable def S134 : MvPowerSeries (Fin 2) ℚ := fun d ↦ (s134Count (d 0) (d 1) : ℚ)
/-- Auxiliary bivariate GF `T(x, y) = \sum t_{n,k} x^n y^k` for `{1, 3, 4}` (`line 1173`). -/
noncomputable def T134 : MvPowerSeries (Fin 2) ℚ := fun d ↦ (t134Count (d 0) (d 1) : ℚ)
@[simp] theorem coeff_R134 (d) :
    MvPowerSeries.coeff d R134 = (r134Count (d 0) (d 1) : ℚ) := by rfl
@[simp] theorem coeff_S134 (d) :
    MvPowerSeries.coeff d S134 = (s134Count (d 0) (d 1) : ℚ) := by rfl
@[simp] theorem coeff_T134 (d) :
    MvPowerSeries.coeff d T134 = (t134Count (d 0) (d 1) : ℚ) := by rfl
private def ok134 (n k : ℕ) : Bool :=
  (((e134 3 1 n k : ℤ) - (if 1 ≤ k then e134 4 3 n (k - 1) else 0) - (if 2 ≤ n then e134 3 1
    (n - 2) k else 0) - (if 2 ≤ n ∧ 1 ≤ k then e134 3 1 (n - 2) (k - 1) else 0) - (if 2 ≤ n ∧
    1 ≤ k then e134 4 1 (n - 2) (k - 1) else 0)) == (if n = 3 ∧ k = 2 then (1 : ℤ) else 0)) &&
  ((((e134 4 1 n k : ℤ) - (if 1 ≤ n then e134 3 1 (n - 1) k else 0) - (if 1 ≤ n then e134 4 3
    (n - 1) k else 0)) == (if n = 4 ∧ k = 1 then (1 : ℤ) else 0)) && (((e134 4 3 n k : ℤ) -
    (if 3 ≤ n then e134 3 1 (n - 3) k else 0) - (if 3 ≤ n then e134 4 1 (n - 3) k else 0)) ==
    (if n = 4 ∧ k = 1 then (1 : ℤ) else 0)))
private lemma ok134_all : (List.range 7).all (fun n ↦ (List.range 8).all (ok134 n)) = true := by
  decide
private lemma rst134_le_six {n : ℕ} (hn : n ≤ 6) (k : ℕ) :
    (((r134Count n k : ℚ) - (if 1 ≤ k then (t134Count n (k - 1) : ℚ) else 0) -
      (if 2 ≤ n then (r134Count (n - 2) k : ℚ) else 0) - (if 2 ≤ n ∧ 1 ≤ k then
      (r134Count (n - 2) (k - 1) : ℚ) else 0) - (if 2 ≤ n ∧ 1 ≤ k then
      (s134Count (n - 2) (k - 1) : ℚ) else 0)) = if n = 3 ∧ k = 2 then 1 else 0) ∧
    (((s134Count n k : ℚ) - (if 1 ≤ n then (r134Count (n - 1) k : ℚ) else 0) -
      (if 1 ≤ n then (t134Count (n - 1) k : ℚ) else 0)) = if n = 4 ∧ k = 1 then 1 else 0) ∧
    (((t134Count n k : ℚ) - (if 3 ≤ n then (r134Count (n - 3) k : ℚ) else 0) -
      (if 3 ≤ n then (s134Count (n - 3) k : ℚ) else 0)) = if n = 4 ∧ k = 1 then 1 else 0) := by
  by_cases hk : k ≤ 7
  · have h := List.all_eq_true.mp (List.all_eq_true.mp ok134_all n
      (List.mem_range.mpr (by omega))) k (List.mem_range.mpr (by omega))
    simp only [ok134, Bool.and_eq_true, beq_iff_eq] at h; simp only [r134Count, s134Count,
      t134Count, pre134_eq_e134 3 1, pre134_eq_e134 4 1, pre134_eq_e134 4 3]
    refine ⟨by exact_mod_cast h.1, by exact_mod_cast h.2.1, by exact_mod_cast h.2.2⟩
  · have hlt {a b u l} (hab : a < b) : preCard {1, 3, 4} a b u l = 0 := preCard_lt _ _ hab
    simp only [r134Count, s134Count, t134Count, hlt (by omega : n < k),
      hlt (by omega : n < k - 1), hlt (by omega : n - 1 < k), hlt (by omega : n - 2 < k),
      hlt (by omega : n - 2 < k - 1), hlt (by omega : n - 3 < k), show k ≠ 1 by omega,
      show k ≠ 2 by omega, and_false, ↓reduceIte, Nat.cast_zero, ite_self, sub_zero, and_self]
/-- Functional equation for `T134` (`line 1177`). -/
theorem T134_eq : T134 = gfX ^ 3 * (R134 + S134) + gfX ^ 4 * gfY := by
  suffices h : T134 - gfX ^ 3 * gfY ^ 0 * R134 - gfX ^ 3 * gfY ^ 0 * S134 = gfX ^ 4 * gfY ^ 1 from
    sub_eq_zero.mp (Eq.trans (by ring) (sub_eq_zero.mpr h))
  apply ext_bivDeg; intro n k
  simp only [map_sub, coeff_T134, coeff_R134, coeff_S134, bivDeg_zero_apply, bivDeg_one_apply,
    coeff_bivDeg_gfX_pow_mul_gfY_pow_mul, coeff_bivDeg_gfX_pow_mul_gfY_pow, Nat.zero_le, and_true,
    Nat.sub_zero]
  by_cases hn : n ≤ 6
  · exact (rst134_le_six hn k).2.2
  · have := t134Count_rec (by omega : 6 ≤ n) k
    simp only [show n ≠ 4 by omega, false_and, ↓reduceIte, show 3 ≤ n by omega]
    exact_mod_cast (by omega :
      (t134Count n k : ℤ) - r134Count (n - 3) k - s134Count (n - 3) k = 0)
/-- Functional equation for `R134` (`line 1175`). -/
theorem R134_eq :
    R134 = (gfX ^ 2 + gfX ^ 2 * gfY + gfX ^ 3 * gfY) * R134 +
      (gfX ^ 2 * gfY + gfX ^ 3 * gfY) * S134 + gfX ^ 3 * gfY ^ 2 + gfX ^ 4 * gfY ^ 2 := by
  suffices h : R134 - gfX ^ 0 * gfY ^ 1 * T134 - gfX ^ 2 * gfY ^ 0 * R134 -
      gfX ^ 2 * gfY ^ 1 * R134 - gfX ^ 2 * gfY ^ 1 * S134 = gfX ^ 3 * gfY ^ 2 by
    rw [T134_eq] at h; exact sub_eq_zero.mp (Eq.trans (by ring) (sub_eq_zero.mpr h))
  apply ext_bivDeg; intro n k
  simp only [map_sub, coeff_R134, coeff_T134, coeff_S134, bivDeg_zero_apply, bivDeg_one_apply,
    coeff_bivDeg_gfX_pow_mul_gfY_pow_mul, coeff_bivDeg_gfX_pow_mul_gfY_pow, Nat.zero_le, true_and,
    and_true, Nat.sub_zero]
  by_cases hn : n ≤ 6
  · exact (rst134_le_six hn k).1
  · have := r134Count_rec (by omega : 6 ≤ n) k
    simp only [show n ≠ 3 by omega, false_and, ↓reduceIte, show 2 ≤ n by omega]
    rcases Nat.eq_zero_or_pos k with rfl | hk; · simp
    simp only [show 1 ≤ k by omega, and_self, ↓reduceIte]; exact_mod_cast (by omega :
      (r134Count n k : ℤ) - t134Count n (k - 1) - r134Count (n - 2) k -
      r134Count (n - 2) (k - 1) - s134Count (n - 2) (k - 1) = 0)
/-- Functional equation for `S134` (`line 1176`). -/
theorem S134_eq :
    S134 = (gfX + gfX ^ 4) * R134 + gfX ^ 4 * S134 + gfX ^ 4 * gfY + gfX ^ 5 * gfY := by
  suffices h : S134 - gfX ^ 1 * gfY ^ 0 * R134 - gfX ^ 1 * gfY ^ 0 * T134 = gfX ^ 4 * gfY ^ 1 by
    rw [T134_eq] at h; exact sub_eq_zero.mp (Eq.trans (by ring) (sub_eq_zero.mpr h))
  apply ext_bivDeg; intro n k
  simp only [map_sub, coeff_S134, coeff_R134, coeff_T134, bivDeg_zero_apply, bivDeg_one_apply,
    coeff_bivDeg_gfX_pow_mul_gfY_pow_mul, coeff_bivDeg_gfX_pow_mul_gfY_pow, Nat.zero_le, and_true,
    Nat.sub_zero]
  by_cases hn : n ≤ 6
  · exact (rst134_le_six hn k).2.1
  · have := s134Count_rec (by omega : 6 ≤ n) k
    simp only [show n ≠ 4 by omega, false_and, ↓reduceIte, show 1 ≤ n by omega]
    exact_mod_cast (by omega :
      (s134Count n k : ℤ) - r134Count (n - 1) k - t134Count (n - 1) k = 0)
private lemma i134_base_check : (List.range 5).all (fun n ↦ (List.range 5).all fun k ↦
    (enumIndecompCount [1, 3, 4] n k : ℤ) == 2 * (e134 3 1 n k + e134 4 1 n k + e134 4 3 n k) +
      (if n = 1 ∧ k = 1 then 1 else 0) + (if n = 3 ∧ k = 3 then 1 else 0) +
      (if n = 4 ∧ k = 4 then (1 : ℤ) else 0)) = true := by decide
/-- Decomposition `I_{\{1,3,4\}}(x, y) = 2(R + S + T) + xy + x^3 y^3 + x^4 y^4` (`line 1195`). -/
theorem indecompMeanderGF_one_three_four_eq_two_mul :
    indecompMeanderGF {1, 3, 4} =
      2 * (R134 + S134 + T134) + gfX * gfY + gfX ^ 3 * gfY ^ 3 + gfX ^ 4 * gfY ^ 4 := by
  apply ext_bivDeg; intro n k
  simp only [map_add, ← map_ofNat MvPowerSeries.C, MvPowerSeries.coeff_C_mul,
    coeff_indecompMeanderGF, coeff_R134, coeff_S134, coeff_T134, bivDeg_zero_apply,
    bivDeg_one_apply, show gfX * gfY = gfX ^ 1 * gfY ^ 1 by ring,
    coeff_bivDeg_gfX_pow_mul_gfY_pow]
  by_cases hn : n ≤ 4
  · by_cases hk : k ≤ 4
    · rw [triple_indecompCount_eq_enum (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), r134Count, s134Count, t134Count, pre134_eq_e134 3 1, pre134_eq_e134 4 1,
        pre134_eq_e134 4 3]
      have hq := range2_eq_rat i134_base_check (n := n) (k := k) (by omega) (by omega)
      push_cast at hq; exact hq
    · rw [indecompCount_eq_zero_of_lt (by omega), r134Count, s134Count, t134Count, preCard_lt _ _
        (by omega), preCard_lt _ _ (by omega), preCard_lt _ _ (by omega)]
      simp [show k ≠ 1 by omega, show k ≠ 3 by omega, show k ≠ 4 by omega]
  · rw [indecompCount_one_three_four_eq (by omega) k]
    simp only [show n ≠ 1 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, false_and,
      ↓reduceIte]; push_cast; ring
/-- Polynomial identity for `I_{\{1,3,4\}}(x, y)` obtained by polynomial elimination on `R134`,
`S134`, `T134` (`line 1197`). -/
theorem indecompMeanderGF_one_three_four_mul :
    indecompMeanderGF {1, 3, 4} *
        (1 - 2 * gfX + 2 * gfX ^ 2 - gfX ^ 2 * gfY - 2 * gfX ^ 3 + gfX ^ 4) =
      (gfX * gfY + gfX ^ 3 * gfY ^ 3 + gfX ^ 4 * gfY ^ 4) *
          (1 - 2 * gfX + 2 * gfX ^ 2 - gfX ^ 2 * gfY - 2 * gfX ^ 3 + gfX ^ 4) +
        2 * gfX ^ 3 * gfY ^ 2 + 4 * gfX ^ 4 * gfY - 6 * gfX ^ 5 * gfY + 4 * gfX ^ 6 * gfY -
        2 * gfX ^ 7 * gfY := by
  rw [indecompMeanderGF_one_three_four_eq_two_mul]; refine sub_eq_zero.mp ?_
  calc _ = 2 * ((1 - gfX + gfX ^ 2) * (R134 - ((gfX ^ 2 + gfX ^ 2 * gfY + gfX ^ 3 * gfY) *
      R134 + (gfX ^ 2 * gfY + gfX ^ 3 * gfY) * S134 + gfX ^ 3 * gfY ^ 2 + gfX ^ 4 * gfY ^ 2)) +
      (1 - 2 * gfX + 2 * gfX ^ 2 - gfX ^ 3) * (S134 - ((gfX + gfX ^ 4) * R134 + gfX ^ 4 * S134 +
      gfX ^ 4 * gfY + gfX ^ 5 * gfY)) + (1 - 2 * gfX + 2 * gfX ^ 2 - gfX ^ 2 * gfY - 2 *
      gfX ^ 3 + gfX ^ 4) * (T134 - (gfX ^ 3 * (R134 + S134) + gfX ^ 4 * gfY))) := by ring
    _ = 0 := by
      rw [sub_eq_zero.mpr R134_eq, sub_eq_zero.mpr S134_eq, sub_eq_zero.mpr T134_eq]; ring
/-- Explicit GF for indecomposable `{1, 3, 4}` meanders (`line 1197`). -/
theorem indecompMeanderGF_one_three_four_eq :
    indecompMeanderGF {1, 3, 4} = gfX * gfY + gfX ^ 3 * gfY ^ 3 + gfX ^ 4 * gfY ^ 4 +
      (2 * gfX ^ 3 * gfY ^ 2 + 4 * gfX ^ 4 * gfY - 6 * gfX ^ 5 * gfY + 4 * gfX ^ 6 * gfY -
        2 * gfX ^ 7 * gfY) * (1 - 2 * gfX + gfX ^ 2 * (2 - gfY) - 2 * gfX ^ 3 + gfX ^ 4)⁻¹ :=
  eq_add_mul_inv_of_mul_eq (by simp)
    (Eq.trans (by congr 1; ring) (indecompMeanderGF_one_three_four_mul.trans (by ring)))
/-- Recurrence `i_{n,k}^{\{1,3,4\}} + 2 i_{n-2,k}^{\{1,3,4\}} + i_{n-4,k}^{\{1,3,4\}} =
2 i_{n-1,k}^{\{1,3,4\}} + i_{n-2,k-1}^{\{1,3,4\}} + 2 i_{n-3,k}^{\{1,3,4\}}` for `n ≥ 9`
(`line 1205`). -/
theorem indecompCount_one_three_four_rec {n : ℕ} (hn : 9 ≤ n) (k : ℕ) :
    indecompCount {1, 3, 4} n k + 2 * indecompCount {1, 3, 4} (n - 2) k +
        indecompCount {1, 3, 4} (n - 4) k =
      2 * indecompCount {1, 3, 4} (n - 1) k + indecompCount {1, 3, 4} (n - 2) (k - 1) +
        2 * indecompCount {1, 3, 4} (n - 3) k := by
  have hm := congr_arg (MvPowerSeries.coeff (bivDeg n k)) indecompMeanderGF_one_three_four_mul
  rw [show indecompMeanderGF {1, 3, 4} * (1 - 2 * gfX + 2 * gfX ^ 2 - gfX ^ 2 * gfY - 2 *
      gfX ^ 3 + gfX ^ 4) = indecompMeanderGF {1, 3, 4} - 2 * (gfX ^ 1 * gfY ^ 0 *
      indecompMeanderGF {1, 3, 4}) + 2 * (gfX ^ 2 * gfY ^ 0 * indecompMeanderGF {1, 3, 4}) -
      gfX ^ 2 * gfY ^ 1 * indecompMeanderGF {1, 3, 4} - 2 * (gfX ^ 3 * gfY ^ 0 *
      indecompMeanderGF {1, 3, 4}) + gfX ^ 4 * gfY ^ 0 * indecompMeanderGF {1, 3, 4} by ring,
    show (gfX * gfY + gfX ^ 3 * gfY ^ 3 + gfX ^ 4 * gfY ^ 4) * (1 - 2 * gfX + 2 * gfX ^ 2 -
      gfX ^ 2 * gfY - 2 * gfX ^ 3 + gfX ^ 4) + 2 * gfX ^ 3 * gfY ^ 2 + 4 * gfX ^ 4 * gfY -
      6 * gfX ^ 5 * gfY + 4 * gfX ^ 6 * gfY - 2 * gfX ^ 7 * gfY = gfX ^ 1 * gfY ^ 1 - 2 *
      (gfX ^ 2 * gfY ^ 1) + 2 * (gfX ^ 3 * gfY ^ 1) + gfX ^ 3 * gfY ^ 2 + gfX ^ 3 * gfY ^ 3 +
      2 * (gfX ^ 4 * gfY ^ 1) - 2 * (gfX ^ 4 * gfY ^ 3) + gfX ^ 4 * gfY ^ 4 - 5 * (gfX ^ 5 *
      gfY ^ 1) + 2 * (gfX ^ 5 * gfY ^ 3) - 3 * (gfX ^ 5 * gfY ^ 4) + 4 * (gfX ^ 6 * gfY ^ 1) -
      2 * (gfX ^ 6 * gfY ^ 3) + 2 * (gfX ^ 6 * gfY ^ 4) - gfX ^ 6 * gfY ^ 5 - 2 * (gfX ^ 7 *
      gfY ^ 1) + gfX ^ 7 * gfY ^ 3 - 2 * (gfX ^ 7 * gfY ^ 4) + gfX ^ 8 * gfY ^ 4 by ring] at hm
  simp only [map_sub, map_add, ← map_ofNat MvPowerSeries.C, MvPowerSeries.coeff_C_mul,
    coeff_indecompMeanderGF, bivDeg_zero_apply, bivDeg_one_apply, Nat.zero_le, and_true,
    Nat.sub_zero, coeff_bivDeg_gfX_pow_mul_gfY_pow_mul, coeff_bivDeg_gfX_pow_mul_gfY_pow,
    show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega,
    ↓reduceIte, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega,
    show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega,
    show n ≠ 8 by omega, false_and, mul_zero, add_zero, sub_zero] at hm
  rcases Nat.eq_zero_or_pos k with rfl | hk; · simp
  simp only [show 1 ≤ k by omega, true_and, ↓reduceIte] at hm; exact_mod_cast (by linarith :
    (indecompCount {1, 3, 4} n k : ℚ) + 2 * indecompCount {1, 3, 4} (n - 2) k +
      indecompCount {1, 3, 4} (n - 4) k = 2 * indecompCount {1, 3, 4} (n - 1) k +
      indecompCount {1, 3, 4} (n - 2) (k - 1) + 2 * indecompCount {1, 3, 4} (n - 3) k)
/-- Integer-valued recurrence for `i_{n,k}^{\{1,3,4\}}` (`n ≥ 9`, `line 1205`). -/
theorem indecompCount_one_three_four_rec_int {n : ℕ} (hn : 9 ≤ n) (k : ℕ) :
    (indecompCount {1, 3, 4} n k : ℤ) = 2 * indecompCount {1, 3, 4} (n - 1) k -
      2 * indecompCount {1, 3, 4} (n - 2) k + indecompCount {1, 3, 4} (n - 2) (k - 1) +
      2 * indecompCount {1, 3, 4} (n - 3) k - indecompCount {1, 3, 4} (n - 4) k := by
  have h := indecompCount_one_three_four_rec hn k; omega
/-- Polynomial equation for Theorem 4.5. -/
theorem meanderGF_one_three_four_mul :
    meanderGF {1, 3, 4} *
        (1 - gfX * (2 + gfY) + gfX ^ 2 * (2 + gfY) - gfX ^ 3 * (2 + 2 * gfY + gfY ^ 2 + gfY ^ 3) +
          gfX ^ 4 * (1 - 2 * gfY + 2 * gfY ^ 3 - gfY ^ 4) +
          gfX ^ 5 * (5 * gfY - 2 * gfY ^ 3 + 3 * gfY ^ 4) +
          gfX ^ 6 * (-4 * gfY + 2 * gfY ^ 3 - 2 * gfY ^ 4 + gfY ^ 5) +
          gfX ^ 7 * (2 * gfY - gfY ^ 3 + 2 * gfY ^ 4) - gfX ^ 8 * gfY ^ 4) =
      1 - 2 * gfX + 2 * gfX ^ 2 - 2 * gfX ^ 3 + gfX ^ 4 - gfX ^ 2 * gfY :=
  (Eq.trans (by congr 1; ring)
    (meanderGF_mul_eq_of_indecomp indecompMeanderGF_one_three_four_mul)).trans (by ring)
/-- Theorem 4.5 (`\label{thm: 134}`, lines 1147–1152): rational GF `A_{\{1,3,4\}}(x, y)`. -/
theorem meanderGF_one_three_four_eq :
    meanderGF {1, 3, 4} = (1 - 2 * gfX + 2 * gfX ^ 2 - 2 * gfX ^ 3 + gfX ^ 4 - gfX ^ 2 * gfY) *
      (1 - gfX * (2 + gfY) + gfX ^ 2 * (2 + gfY) - gfX ^ 3 * (2 + 2 * gfY + gfY ^ 2 + gfY ^ 3) +
        gfX ^ 4 * (1 - 2 * gfY + 2 * gfY ^ 3 - gfY ^ 4) +
        gfX ^ 5 * (5 * gfY - 2 * gfY ^ 3 + 3 * gfY ^ 4) +
        gfX ^ 6 * (-4 * gfY + 2 * gfY ^ 3 - 2 * gfY ^ 4 + gfY ^ 5) +
        gfX ^ 7 * (2 * gfY - gfY ^ 3 + 2 * gfY ^ 4) - gfX ^ 8 * gfY ^ 4)⁻¹ :=
  (MvPowerSeries.eq_mul_inv_iff_mul_eq (by simp)).mpr meanderGF_one_three_four_mul
/-- Theorem 4.5 (`\label{thm: 134}`, line 1153): `A_{\{c, 3c, 4c\}}` scaling (`c ≥ 1`). -/
theorem meanderGF_one_three_four_scale {c : ℕ} (hc : 1 ≤ c) :
    meanderGF {c, 3 * c, 4 * c} = MvPowerSeries.subst
      (fun s : Fin 2 ↦ (MvPowerSeries.X s : MvPowerSeries (Fin 2) ℚ) ^ c)
      (meanderGF {1, 3, 4}) := triple_scale_eq 3 4 hc
/-- Explicit scaled rational form for `A_{\{c, 3c, 4c\}}(x, y)` (`c ≥ 1`). -/
theorem meanderGF_one_three_four_scale_eq {c : ℕ} (hc : 1 ≤ c) :
    meanderGF {c, 3 * c, 4 * c} =
      (1 - 2 * gfX ^ c + 2 * gfX ^ (2 * c) - 2 * gfX ^ (3 * c) + gfX ^ (4 * c) -
        gfX ^ (2 * c) * gfY ^ c) *
      (1 - gfX ^ c * (2 + gfY ^ c) + gfX ^ (2 * c) * (2 + gfY ^ c) -
        gfX ^ (3 * c) * (2 + 2 * gfY ^ c + gfY ^ (2 * c) + gfY ^ (3 * c)) +
        gfX ^ (4 * c) * (1 - 2 * gfY ^ c + 2 * gfY ^ (3 * c) - gfY ^ (4 * c)) +
        gfX ^ (5 * c) * (5 * gfY ^ c - 2 * gfY ^ (3 * c) + 3 * gfY ^ (4 * c)) +
        gfX ^ (6 * c) * (-4 * gfY ^ c + 2 * gfY ^ (3 * c) - 2 * gfY ^ (4 * c) + gfY ^ (5 * c)) +
        gfX ^ (7 * c) * (2 * gfY ^ c - gfY ^ (3 * c) + 2 * gfY ^ (4 * c)) -
        gfX ^ (8 * c) * gfY ^ (4 * c))⁻¹ := by
  rw [triple_scale_subst_rw hc meanderGF_one_three_four_mul (by simp)]
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, map_neg,
    MvPowerSeries.substAlgHom_X, ← pow_mul, Nat.mul_comm c 2, Nat.mul_comm c 3, Nat.mul_comm c 4,
    Nat.mul_comm c 5, Nat.mul_comm c 6, Nat.mul_comm c 7, Nat.mul_comm c 8]

end Papers.arxiv_2512_05890
end
