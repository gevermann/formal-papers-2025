module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassie Archer, Aaron Geary, Robert P.
   Laudone, "Seaweed algebras with restricted part sizes", arXiv:2512.05890v3,
   https://arxiv.org/abs/2512.05890. Original paper copyright (c) 2026 Kassie Archer, Aaron
   Geary, Robert P. Laudone, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2512_05890/README.md.
-/

public import Papers.arxiv_2512_05890.GeneratingFunctions
public import Papers.arxiv_2512_05890.Structure
public import Papers.arxiv_2512_05890.PermDisplacement
import Mathlib.Tactic.FinCases

/-!
# Bijection Between Restricted Indecomposable Meanders and Displacement Permutations

Formalizes Section 6 (`lines 1371`, `1404–1549`, `1564`) of Kassie Archer, Aaron Geary, and
Robert P. Laudone, *Seaweed algebras with restricted part sizes* (`arXiv:2512.05890v3`) under
standard Lean axioms: the `|\bar{\mathcal{I}}_n| = (|\mathcal{I}_n| - 1) / 2` cardinality remark
(`card_upperIndecompMeanders_univ_mul_two_add_one`, `card_upperIndecompMeanders_univ`),
`permToMeander` (`f`), Lemma 6.6, `meanderToPerm` (`g`), Lemma 6.9, Examples 6.5/6.8, Theorems
6.10/6.3, and multiplicity identities for Theorem 6.11.
-/

public section
namespace Papers.arxiv_2512_05890

/-! ### Partial-sum helpers on `List ℕ` and `Composition n` -/
private def listPS : List ℕ → Finset ℕ
  | [] => ∅ | b :: bs => insert b ((listPS bs).image (b + ·))
@[simp] private lemma mem_listPS_cons {b t : ℕ} {bs : List ℕ} :
    t ∈ listPS (b :: bs) ↔ t = b ∨ ∃ s ∈ listPS bs, b + s = t := by simp [listPS]
private lemma mem_listPS_iff : ∀ {L : List ℕ} {m : ℕ},
    m ∈ listPS L ↔ ∃ i < L.length, (L.take (i + 1)).sum = m
  | [], _ => by simp [listPS]
  | b :: bs, _ => by
    rw [mem_listPS_cons]; simp only [mem_listPS_iff]
    constructor
    · rintro (rfl | ⟨_, ⟨i, hi, rfl⟩, rfl⟩)
      · exact ⟨0, by simp, by simp⟩
      · exact ⟨i + 1, by simp; omega, by simp⟩
    · rintro ⟨_ | i, hi, rfl⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨_, ⟨i, by simp at hi; omega, rfl⟩, by simp⟩
private lemma partialSums_eq_listPS {n : ℕ} (c : Composition n) :
    partialSums c = listPS c.blocks := by
  ext m; rw [mem_partialSums_iff, mem_listPS_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, i.isLt, hi⟩, fun ⟨i, hi, h⟩ ↦ ⟨⟨i, hi⟩, h⟩⟩
private lemma mem_listPS_append : ∀ {L₁ L₂ : List ℕ} {t : ℕ},
    t ∈ listPS (L₁ ++ L₂) ↔ t ∈ listPS L₁ ∨ ∃ s ∈ listPS L₂, L₁.sum + s = t
  | [], _, _ => by simp [listPS]
  | b :: bs, _, _ => by
    simp only [List.cons_append, mem_listPS_cons, mem_listPS_append (L₁ := bs), List.sum_cons]
    constructor
    · rintro (rfl | ⟨_, hs | ⟨u, hu, rfl⟩, rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨_, hs, rfl⟩)
      · exact Or.inr ⟨u, hu, by omega⟩
    · rintro ((rfl | ⟨s, hs, rfl⟩) | ⟨u, hu, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨s, Or.inl hs, rfl⟩
      · exact Or.inr ⟨_, Or.inr ⟨u, hu, rfl⟩, by omega⟩
private lemma mem_listPS_rep_one : ∀ {k t : ℕ}, t ∈ listPS (List.replicate k 1) ↔ 1 ≤ t ∧ t ≤ k
  | 0, _ => by simp [listPS]; omega
  | k + 1, t => by
    rw [List.replicate_succ, mem_listPS_cons]; simp only [mem_listPS_rep_one]
    exact ⟨fun h ↦ h.elim (fun _ ↦ by omega) fun ⟨_, _, _⟩ ↦ by omega,
      fun ⟨_, _⟩ ↦ if h : t = 1 then Or.inl h else Or.inr ⟨t - 1, by omega, by omega⟩⟩
private lemma bounds_of_mem_listPS : ∀ {L : List ℕ}, (∀ x ∈ L, 0 < x) → ∀ {m : ℕ},
    m ∈ listPS L → 1 ≤ m ∧ m ≤ L.sum
  | [], _, _, hm => by simp [listPS] at hm
  | b :: _, hp, _, hm => by
    have hb := hp b (by simp)
    rcases mem_listPS_cons.mp hm with rfl | ⟨_, ht, rfl⟩ <;> simp only [List.sum_cons]
    exacts [⟨hb, by omega⟩,
      by have := bounds_of_mem_listPS (fun x hx ↦ hp x (by simp [hx])) ht; omega]
private lemma listPS_append_cons_gap {p us : List ℕ} (hpos : ∀ x ∈ p, 0 < x) {b t : ℕ}
    (ht : t ∈ listPS (p ++ b :: us)) : t ≤ p.sum ∨ p.sum + b ≤ t := by
  rcases mem_listPS_append.mp ht with ht | ⟨_, hu, rfl⟩
  · exact Or.inl (bounds_of_mem_listPS hpos ht).2
  · rcases mem_listPS_cons.mp hu with rfl | ⟨_, _, rfl⟩ <;> omega
private lemma prefix_sum_mem_listPS {p s : List ℕ} (hne : p ≠ []) : p.sum ∈ listPS (p ++ s) :=
  mem_listPS_append.mpr (Or.inl (mem_listPS_iff.mpr ⟨p.length - 1,
    by have := List.length_pos_iff.mpr hne; omega,
    by simp [Nat.sub_add_cancel (List.length_pos_iff.mpr hne)]⟩))
private lemma no_partialSum_in_block {n : ℕ} {c : Composition n} (i : Fin c.length) :
    c.sizeUpTo i.val + c.blocksFun i ∈ partialSums c ∧
      ∀ t, c.sizeUpTo i.val < t → t < c.sizeUpTo i.val + c.blocksFun i →
        t ∉ partialSums c := by
  have hs : c.sizeUpTo i.val + c.blocksFun i = c.sizeUpTo (i.val + 1) :=
    (Composition.sizeUpTo_succ c i.isLt).symm
  refine ⟨mem_partialSums_iff.mpr ⟨i, hs.symm⟩, fun t _ _ ht ↦ ?_⟩
  rcases mem_partialSums_iff.mp ht with ⟨k, _⟩; rcases Nat.lt_or_ge k.val i.val with _ | _
  · have := c.monotone_sizeUpTo (by omega : k.val + 1 ≤ i.val); omega
  · have := c.monotone_sizeUpTo (by omega : i.val + 1 ≤ k.val + 1); omega
private lemma start_block_iff {n j m : ℕ} (_hj : 2 ≤ j) {c : Composition n}
    (hc : HasPartsIn {1, j} c) (hm0 : 0 < m) (hmn : m < n) :
    ((∃ i : Fin c.length, c.sizeUpTo i.val = m ∧ c.blocksFun i = 1) ↔
      m ∈ partialSums c ∧ m + 1 ∈ partialSums c) ∧
    ((∃ i : Fin c.length, c.sizeUpTo i.val = m ∧ c.blocksFun i = j) ↔
      m ∈ partialSums c ∧ m + 1 ∉ partialSums c) := by
  have hnext : m ∈ partialSums c → ∃ i : Fin c.length,
      c.sizeUpTo i.val = m ∧ (c.blocksFun i = 1 ∨ c.blocksFun i = j) := fun hm ↦ by
    rcases mem_partialSums_iff.mp hm with ⟨i, hi⟩
    have hlt : i.val + 1 < c.length := Nat.lt_of_le_of_ne i.isLt fun h ↦ by
      rw [h, c.sizeUpTo_length] at hi; omega
    exact ⟨⟨i.val + 1, hlt⟩, hi, (hasPartsIn_iff.mp hc) _ (List.getElem_mem hlt)⟩
  have hfwd : ∀ i : Fin c.length, c.sizeUpTo i.val = m → m ∈ partialSums c := fun i hs ↦
    have h0 : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hs; omega
    mem_partialSums_iff.mpr ⟨⟨i.val - 1, by omega⟩, by simpa [Nat.sub_add_cancel h0] using hs⟩
  refine ⟨⟨fun ⟨i, hs, hb⟩ ↦ ⟨hfwd i hs, by simpa [hs, hb] using (no_partialSum_in_block i).1⟩,
      fun ⟨hm, h1⟩ ↦ ?_⟩, ⟨fun ⟨i, hs, hb⟩ ↦ ⟨hfwd i hs, fun h1 ↦
        (no_partialSum_in_block i).2 (m + 1) (by omega) (by omega) h1⟩, fun ⟨hm, h1⟩ ↦ ?_⟩⟩ <;>
    rcases hnext hm with ⟨i, hs, hb | hb⟩
  exacts [⟨i, hs, hb⟩, absurd h1 ((no_partialSum_in_block i).2 (m + 1) (by omega) (by omega)),
    absurd (by simpa [hs, hb] using (no_partialSum_in_block i).1) h1, ⟨i, hs, hb⟩]
private lemma indecomp_disjoint_ps {n : ℕ} {M : Meander n} (hn : 1 ≤ n)
    (hind : M.IsIndecomposable) {m : ℕ} (hm : m < n) :
    ¬ (m ∈ partialSums M.upper ∧ m ∈ partialSums M.lower) := fun ⟨hu, hl⟩ ↦ by
  have h := (Meander.isIndecomposable_iff_inter_partialSums hn).mp hind ▸
    Finset.mem_inter.mpr ⟨hu, hl⟩; simp only [Finset.mem_singleton] at h; omega

/-! ### Cardinality of `\bar{\mathcal{I}}_n` (Section 6 remark) -/

private lemma firstPart_mem_partialSums {n : ℕ} (hn : 1 ≤ n) (c : Composition n) :
    firstPart c ∈ partialSums c := by
  rw [partialSums_eq_listPS, firstPart_def]
  cases h : c.blocks with
  | nil =>
    have hsum := congr_arg List.sum h
    rw [c.blocks_sum] at hsum
    simp at hsum
    omega
  | cons b bs =>
    simp

private lemma eq_single_of_firstPart_eq {n : ℕ} (hn : 1 ≤ n) {c : Composition n}
    (hfp : firstPart c = n) : c = Composition.single n (by omega) := by
  apply Composition.ext
  cases h : c.blocks with
  | nil =>
    have hsum := congr_arg List.sum h
    rw [c.blocks_sum] at hsum
    simp at hsum
    omega
  | cons b bs =>
    have hb : b = n := by simpa [firstPart_def, h] using hfp
    have hsum : b + bs.sum = n := by simpa [h] using c.blocks_sum
    have hbs : bs = [] := by
      cases hbs' : bs with
      | nil => rfl
      | cons x xs =>
        have hx : 0 < x := c.blocks_pos (by rw [h, hbs']; simp)
        simp [hbs'] at hsum
        omega
    simp [Composition.single, hb, hbs]

/-- Section 6 remark (`line 1371`): partitioning `\mathcal{I}_n` into `\bar{\mathcal{I}}_n`, its
swap image, and the single meander `\frac{(n)}{(n)}` gives
`2 * |\bar{\mathcal{I}}_n| + 1 = |\mathcal{I}_n|`. -/
theorem card_upperIndecompMeanders_univ_mul_two_add_one {n : ℕ} (hn : 1 ≤ n) :
    2 * (upperIndecompMeanders Set.univ n).card + 1 = (indecomposableMeanders n).card := by
  classical
  let S : Finset (Meander n) := upperIndecompMeanders Set.univ n
  let T : Finset (Meander n) := S.image Meander.swap
  let M₀ : Meander n := ⟨Composition.single n (by omega), Composition.single n (by omega)⟩
  have hM₀_ind : M₀.IsIndecomposable := by
    rw [Meander.isIndecomposable_iff_inter_partialSums hn]
    simp [M₀, partialSums_single (by omega : 0 < n)]
  have hmemS : ∀ M : Meander n,
      M ∈ S ↔ M.IsIndecomposable ∧ firstPart M.lower < firstPart M.upper := fun M ↦ by
    simp only [S, mem_upperIndecompMeanders_iff, Meander.hasPartsIn_iff, hasPartsIn_iff,
      Set.mem_univ, implies_true, and_self, true_and]
  have hmemT : ∀ M : Meander n,
      M ∈ T ↔ M.IsIndecomposable ∧ firstPart M.upper < firstPart M.lower := fun M ↦ by
    simp only [T, Finset.mem_image, hmemS]
    constructor
    · rintro ⟨N, ⟨hNind, hNlt⟩, rfl⟩
      exact ⟨(Meander.isIndecomposable_swap_iff N).mpr hNind, by simpa using hNlt⟩
    · rintro ⟨hMind, hMlt⟩
      exact ⟨M.swap, ⟨(Meander.isIndecomposable_swap_iff M).mpr hMind, by simpa using hMlt⟩,
        Meander.swap_swap M⟩
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro M hMS hMT
    have h1 := ((hmemS M).mp hMS).2
    have h2 := ((hmemT M).mp hMT).2
    omega
  have hM₀_notMem : M₀ ∉ S ∪ T := by
    simp only [Finset.mem_union, hmemS, hmemT]
    rintro (⟨_, hlt⟩ | ⟨_, hlt⟩) <;> simp [M₀] at hlt
  have hpart : indecomposableMeanders n = insert M₀ (S ∪ T) := by
    ext M
    simp only [mem_indecomposableMeanders_iff, Finset.mem_insert, Finset.mem_union, hmemS, hmemT]
    constructor
    · intro hMind
      rcases lt_trichotomy (firstPart M.lower) (firstPart M.upper) with hlt | heq | hgt
      · exact Or.inr (Or.inl ⟨hMind, hlt⟩)
      · left
        have hmem_inter : firstPart M.upper ∈ partialSums M.upper ∩ partialSums M.lower :=
          Finset.mem_inter.mpr
            ⟨firstPart_mem_partialSums hn M.upper, heq ▸ firstPart_mem_partialSums hn M.lower⟩
        rw [(Meander.isIndecomposable_iff_inter_partialSums hn).mp hMind,
          Finset.mem_singleton] at hmem_inter
        apply Meander.ext
        · exact eq_single_of_firstPart_eq hn hmem_inter
        · exact eq_single_of_firstPart_eq hn (heq.trans hmem_inter)
      · exact Or.inr (Or.inr ⟨hMind, hgt⟩)
    · rintro (rfl | ⟨hMind, _⟩ | ⟨hMind, _⟩)
      · exact hM₀_ind
      · exact hMind
      · exact hMind
  have hswap_inj : Function.Injective (Meander.swap (n := n)) := fun A B h ↦ by
    have := congr_arg Meander.swap h
    simpa [Meander.swap_swap] using this
  have hcardT : T.card = S.card := Finset.card_image_of_injective S hswap_inj
  have hcard := congr_arg Finset.card hpart
  rw [Finset.card_insert_of_notMem hM₀_notMem, Finset.card_union_of_disjoint hdisj, hcardT] at hcard
  dsimp only [S] at hcard
  omega

/-- Section 6 remark (`line 1371`): for `n ≥ 1`, `|\bar{\mathcal{I}}_n| = (3^{n - 1} - 1) / 2`. -/
theorem card_upperIndecompMeanders_univ {n : ℕ} (hn : 1 ≤ n) :
    (upperIndecompMeanders Set.univ n).card = (3 ^ (n - 1) - 1) / 2 := by
  have h1 := card_upperIndecompMeanders_univ_mul_two_add_one hn
  have h2 := card_indecomposableMeanders_of_one_le hn
  omega

/-! ### Forward algorithm `f`, Lemma 6.6, and Example 6.5 -/
/-- Single step of `f` processing displacement `d` on `(lam, mu, lastUpper)`. -/
@[expose] def fStep (j : ℕ) (st : List ℕ × List ℕ × Bool) (d : ℤ) : List ℕ × List ℕ × Bool :=
  if d = (j : ℤ) - 2 then
    if st.2.2 then (st.1, st.2.1 ++ [j], false) else (st.1 ++ [j], st.2.1, true)
  else if d = -1 then
    if st.2.2 then (st.1, st.2.1 ++ [1], true) else (st.1 ++ [1], st.2.1, false)
  else st
/-- Final step of `f`: appends `1` to the composition opposite `last_j`. -/
@[expose] def fFinalize (st : List ℕ × List ℕ × Bool) : List ℕ × List ℕ × Bool :=
  if st.2.2 then (st.1, st.2.1 ++ [1], true) else (st.1 ++ [1], st.2.1, false)
/-- List-building algorithm for `f`: folds `fStep j` over `ds` from
`([j], [1], true)` and appends `1` opposite `last_j`. -/
@[expose] def fAux (j : ℕ) (ds : List ℤ) : List ℕ × List ℕ × Bool :=
  fFinalize (ds.foldl (fStep j) ([j], [1], true))
theorem fStep_def (j : ℕ) (st : List ℕ × List ℕ × Bool) (d : ℤ) : fStep j st d =
    if d = (j : ℤ) - 2 then
      if st.2.2 then (st.1, st.2.1 ++ [j], false) else (st.1 ++ [j], st.2.1, true)
    else if d = -1 then
      if st.2.2 then (st.1, st.2.1 ++ [1], true) else (st.1 ++ [1], st.2.1, false)
    else st := rfl
theorem fFinalize_def (st : List ℕ × List ℕ × Bool) : fFinalize st =
    if st.2.2 then (st.1, st.2.1 ++ [1], true) else (st.1 ++ [1], st.2.1, false) := rfl
theorem fAux_def (j : ℕ) (ds : List ℤ) :
    fAux j ds = fFinalize (ds.foldl (fStep j) ([j], [1], true)) := rfl
private lemma foldl_fStep_props {j : ℕ} (hj : 2 ≤ j) :
    (∀ (ds : List ℤ) (A B C D : List ℕ) (b : Bool), ds.foldl (fStep j) (A ++ C, B ++ D, b) =
      let r := ds.foldl (fStep j) (C, D, b); (A ++ r.1, B ++ r.2.1, r.2.2)) ∧
    (∀ (ds : List ℤ) (A B : List ℕ) (b : Bool), ds.foldl (fStep j) (B, A, !b) =
      let r := ds.foldl (fStep j) (A, B, b); (r.2.1, r.1, !r.2.2)) :=
  ⟨fun ds ↦ by induction ds with | nil => intros; rfl | cons d ds ih =>
    intro A B C D b; rw [List.foldl_cons, show fStep j (A ++ C, B ++ D, b) d =
      let r := fStep j (C, D, b) d; (A ++ r.1, B ++ r.2.1, r.2.2) by
      cases b <;> simp only [fStep] <;> split_ifs <;> simp [List.append_assoc], List.foldl_cons]
    exact ih A B _ _ _,
   fun ds ↦ by induction ds with | nil => intros; rfl | cons d ds ih =>
    intro A B b; have hne : (-1 : ℤ) ≠ (j : ℤ) - 2 := by omega
    rw [List.foldl_cons, show fStep j (B, A, !b) d = let r := fStep j (A, B, b) d
      (r.2.1, r.1, !r.2.2) by cases b <;> simp only [fStep] <;> split_ifs <;> simp_all,
      List.foldl_cons]; exact ih _ _ _⟩
private lemma foldl_fStep_rep {j : ℕ} (hj : 2 ≤ j) (k : ℕ) (A B : List ℕ) :
    (List.replicate k (-1)).foldl (fStep j) (A, B, true) = (A, B ++ List.replicate k 1, true) ∧
    ∀ st : List ℕ × List ℕ × Bool, (List.replicate k (-2)).foldl (fStep j) st = st := by
  induction k generalizing B with | zero => exact ⟨by simp, fun _ ↦ rfl⟩ | succ k ih =>
    have h1 : (-1 : ℤ) ≠ (j : ℤ) - 2 := by omega
    have h2 : (-2 : ℤ) ≠ (j : ℤ) - 2 := by omega
    exact ⟨by simp [List.replicate_succ, fStep, h1, (ih _).1, List.append_assoc],
      fun _ ↦ by simp [List.replicate_succ, fStep, h2, (ih B).2]⟩
/-- Inductive step for `fAux` under `shrinkDispPerm`. -/
theorem fAux_shrink_step {m j : ℕ} (hj : 2 ≤ j)
    {π : Equiv.Perm (Fin m)} (hπ : π ∈ restrictedDispPerms {-2, -1, (j : ℤ) - 2} m)
    (hex : ∃ k : Fin m, 0 < k.val ∧ permDisplacement π k = (j : ℤ) - 2) :
    let r₀ := nextJumpIdx π j hex
    let π' := shrinkDispPerm hπ (nextJumpIdx_pos π j hex) (nextJumpIdx_lt π j hex)
      (permDisplacement_nextJumpIdx π j hex)
      (fun _ hir hi0 ↦ permDisplacement_ne_of_lt_nextJumpIdx π j hex hi0 hir)
    ∃ α' β' : List ℕ, ∃ b' : Bool,
      fAux j (displacementList π').tail = (j :: α', List.replicate (j - r₀) 1 ++ β', b') ∧
      fAux j (displacementList π).tail = (j :: β', List.replicate r₀ 1 ++ j :: α', !b') := by
  intro r₀ π'; have hp := nextJumpIdx_pos π j hex; have hl := nextJumpIdx_lt π j hex
  have hd := permDisplacement_nextJumpIdx π j hex
  have hlem := (displacement_lemma (by omega : 1 ≤ m) hπ).2 hp hl hd
    (fun _ hir hi0 ↦ permDisplacement_ne_of_lt_nextJumpIdx π j hex hi0 hir)
  set rest := (displacementList π).drop j
  have hpi : (displacementList π).tail = List.replicate (r₀ - 1) (-1) ++
      ((j : ℤ) - 2) :: (List.replicate (j - r₀ - 1) (-2) ++ rest) := by
    refine List.ext_getElem (by simp [rest]; omega) fun i hi _ ↦ ?_
    simp only [List.length_tail, length_displacementList] at hi
    rw [List.getElem_tail, getElem_displacementList]
    rcases lt_trichotomy i (r₀ - 1) with hi1 | hi2 | hi1
    · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      exact hlem.2.2.1 (i + 1) (by omega) (by dsimp [r₀] at hi1; omega)
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_replicate, show i - (r₀ - 1) = 0 by omega, List.getElem_cons_zero]
      exact (congr_arg (permDisplacement π) (Fin.ext (by dsimp; omega))).trans hd
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_replicate, show i - (r₀ - 1) = (i - r₀) + 1 by omega,
        List.getElem_cons_succ]
      by_cases hlt : i - r₀ < j - r₀ - 1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        exact hlem.2.2.2.1 (i + 1) (by omega) (by omega)
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [rest, List.length_replicate, List.getElem_drop, getElem_displacementList]
        exact congr_arg (permDisplacement π) (Fin.ext (by dsimp; omega))
  have hpi' : (displacementList π').tail = List.replicate (j - r₀ - 1) (-1) ++ rest := by
    refine List.ext_getElem (by simp [rest]; omega) fun i hi _ ↦ ?_
    simp only [List.length_tail, length_displacementList] at hi
    rw [List.getElem_tail, getElem_displacementList, permDisplacement_shrinkDispPerm]
    by_cases hi1 : i < j - r₀ - 1
    · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      exact shrunkDisplacementVec_eq_neg_one π j r₀ hl (by dsimp; omega) (by dsimp; omega)
    · rw [List.getElem_append_right (by simp; omega),
        shrunkDisplacementVec_eq_shift _ _ _ _ (by dsimp; omega) (by dsimp; omega)]
      simp only [rest, List.length_replicate, List.getElem_drop, getElem_displacementList]
      exact congr_arg (permDisplacement π) (Fin.ext (by dsimp; omega))
  set fin := fFinalize (rest.foldl (fStep j) ([], [], true))
  have hrep : ∀ k, 1 ≤ k → [1] ++ List.replicate (k - 1) 1 = List.replicate k 1 := fun k hk ↦ by
    rw [← List.replicate_one, ← List.replicate_add]; congr 1; omega
  have hfa : ∀ A B C D b, fFinalize (A ++ C, B ++ D, b) =
      let r := fFinalize (C, D, b); (A ++ r.1, B ++ r.2.1, r.2.2) :=
    fun _ _ _ _ b ↦ by cases b <;> simp [fFinalize, List.append_assoc]
  have hfs : ∀ A B b, fFinalize (B, A, !b) = let r := fFinalize (A, B, b); (r.2.1, r.1, !r.2.2) :=
    fun _ _ b ↦ by cases b <;> simp [fFinalize]
  refine ⟨fin.1, fin.2.1, fin.2.2, ?_, ?_⟩
  · rw [fAux, hpi', List.foldl_append, (foldl_fStep_rep hj _ [j] [1]).1, hrep _ (by omega)]
    have h := (foldl_fStep_props hj).1 rest [j] (List.replicate (j - r₀) 1) [] [] true
    simp only [List.append_nil] at h; rw [h, hfa]; rfl
  · rw [fAux, hpi, List.foldl_append, (foldl_fStep_rep hj _ [j] [1]).1, hrep _ hp,
      List.foldl_cons, show fStep j ([j], List.replicate r₀ 1, true) ((j : ℤ) - 2) =
        ([j], List.replicate r₀ 1 ++ [j], false) by simp [fStep],
      List.foldl_append, (foldl_fStep_rep hj _ [] []).2]
    have h := (foldl_fStep_props hj).1 rest [j] (List.replicate r₀ 1 ++ [j]) [] [] false
    simp only [List.append_nil] at h
    have hs := (foldl_fStep_props hj).2 rest [] [] true; simp only [Bool.not_true] at hs
    rw [h, hs, hfa, hfs]; simp [fin, List.append_assoc]
private def psDisp (U L : List ℕ) (j t : ℕ) : ℤ :=
  if t = 0 then (j : ℤ) - 2
  else if t ∈ listPS U then if t + 1 ∈ listPS U then -1 else (j : ℤ) - 2
  else if t ∈ listPS L then if t + 1 ∈ listPS L then -1 else (j : ℤ) - 2 else -2
private lemma psDisp_swap {U L : List ℕ} {j t : ℕ} (hdisj : ¬ (t ∈ listPS U ∧ t ∈ listPS L)) :
    psDisp L U j t = psDisp U L j t := by
  by_cases ht : t = 0 <;> simp [psDisp, ht]; split_ifs <;> simp_all
private lemma permToMeander_strong_ind :
    ∀ (m j : ℕ), 1 ≤ m → 2 ≤ j →
      ∀ (π : Equiv.Perm (Fin m)), π ∈ restrictedDispPerms {-2, -1, (j : ℤ) - 2} m →
        let r := fAux j (displacementList π).tail
        r.1.headD 0 = j ∧ r.2.1.headD 0 = 1 ∧ (∀ x ∈ r.1, x = 1 ∨ x = j) ∧
        (∀ x ∈ r.2.1, x = 1 ∨ x = j) ∧ r.1.sum = m + 1 ∧ r.2.1.sum = m + 1 ∧
        (∀ t ∈ listPS r.1, t ∈ listPS r.2.1 → t = m + 1) ∧
        (∀ i : Fin m, psDisp r.1 r.2.1 j i.val = permDisplacement π i) := by
  intro m; induction m using Nat.strong_induction_on with | ind m ih =>
    intro j hm hj π hπ
    by_cases hex : ∃ k : Fin m, 0 < k.val ∧ permDisplacement π k = (j : ℤ) - 2
    · let r₀ := nextJumpIdx π j hex
      have hp := nextJumpIdx_pos π j hex; have hl := nextJumpIdx_lt π j hex
      have hd := permDisplacement_nextJumpIdx π j hex
      have hmin : ∀ x (hx : x < r₀), 0 < x → permDisplacement π ⟨x, lt_trans hx hl⟩ ≠ (j : ℤ) - 2 :=
        fun _ hx h0 ↦ permDisplacement_ne_of_lt_nextJumpIdx π j hex h0 hx
      have hlem := (displacement_lemma hm hπ).2 hp hl hd hmin
      let π' := shrinkDispPerm hπ hp hl hd hmin
      rcases fAux_shrink_step hj hπ hex with ⟨α', β', b', haux', haux⟩
      change fAux j (displacementList π').tail =
        (j :: α', List.replicate (j - r₀) 1 ++ β', b') at haux'
      change fAux j (displacementList π).tail =
        (j :: β', List.replicate r₀ 1 ++ j :: α', !b') at haux
      have ih' := ih (m - r₀) (by omega) j (by omega) hj π'
        (shrinkDispPerm_mem_restrictedDispPerms hπ hp hl hd hmin)
      dsimp only at ih'; rw [haux'] at ih'
      rcases ih' with ⟨_, _, hu', hl', hsumu', hsuml', hinter', hps'⟩
      have hgapL : ∀ t, r₀ < t → t < r₀ + j → t ∉ listPS (List.replicate r₀ 1 ++ j :: α') :=
        fun t _ _ ht ↦ by
          rcases listPS_append_cons_gap (fun _ hx ↦ by simp at hx; omega) ht with h1 | h1 <;>
            simp only [List.sum_replicate, smul_eq_mul, mul_one] at h1 <;> omega
      have hUL : ∀ x, j ≤ x →
          (x ∈ listPS (j :: β') ↔ x - r₀ ∈ listPS (List.replicate (j - r₀) 1 ++ β')) ∧
          (x ∈ listPS (List.replicate r₀ 1 ++ j :: α') ↔ x - r₀ ∈ listPS (j :: α')) := by
        intro x hx; simp only [mem_listPS_append, mem_listPS_rep_one, List.sum_replicate,
          smul_eq_mul, mul_one]; refine ⟨?_, ?_⟩
        · rw [mem_listPS_cons]; exact ⟨fun h ↦ h.elim (fun _ ↦ Or.inl ⟨by omega, by omega⟩)
              (fun ⟨u, hu, _⟩ ↦ Or.inr ⟨u, hu, by omega⟩),
            fun h ↦ h.elim (fun _ ↦ Or.inl (by omega)) (fun ⟨u, hu, _⟩ ↦ Or.inr ⟨u, hu, by omega⟩)⟩
        · exact ⟨fun h ↦ h.elim (fun _ ↦ by omega) (fun ⟨u, hu, he⟩ ↦ by simpa [← he] using hu),
            fun h ↦ Or.inr ⟨x - r₀, h, by omega⟩⟩
      dsimp only; rw [haux]
      refine ⟨rfl, by rw [show List.replicate r₀ 1 = 1 :: List.replicate (r₀ - 1) 1 by
          rw [← List.replicate_succ, show r₀ - 1 + 1 = r₀ by omega]]; rfl,
        fun x hx ↦ (List.mem_cons.mp hx).elim (by rintro rfl; exact Or.inr rfl)
          (fun hx ↦ hl' x (by simp [hx])),
        fun x hx ↦ by
          simp only [List.mem_append, List.mem_replicate, List.mem_cons] at hx
          rcases hx with ⟨_, rfl⟩ | rfl | hx; exacts [Or.inl rfl, Or.inr rfl, hu' x (by simp [hx])],
        by simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one,
          List.sum_cons] at hsuml' ⊢; omega,
        by simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one,
          List.sum_cons] at hsumu' ⊢; omega, fun t htu htl ↦ ?_, fun i ↦ ?_⟩
      · have htj : j ≤ t := by rcases mem_listPS_cons.mp htu with rfl | ⟨_, _, rfl⟩ <;> omega
        have := hinter' (t - r₀) ((hUL t htj).2.mp htl) ((hUL t htj).1.mp htu); omega
      · have hnu : ∀ t, t < j → t ∉ listPS (j :: β') := fun t ht h ↦ by
          rw [mem_listPS_cons] at h; rcases h with rfl | ⟨_, _, rfl⟩ <;> omega
        by_cases hi0 : i.val = 0
        · rw [show i = ⟨0, hm⟩ from Fin.ext hi0,
            permDisplacement_zero_eq_of_mem_threeDispSet hm hπ]; simp [psDisp]
        · rcases lt_trichotomy i.val r₀ with hir | hieq | hir
          · rw [show i = ⟨i.val, lt_trans hir hl⟩ from rfl, hlem.2.2.1 i.val (by omega) hir]
            simp [psDisp, hi0, hnu i.val (by omega), mem_listPS_append, mem_listPS_rep_one,
              show 1 ≤ i.val by omega, show i.val ≤ r₀ by omega, show i.val + 1 ≤ r₀ by omega]
          · rw [show i = ⟨r₀, hl⟩ from Fin.ext hieq]; dsimp only; rw [hd]
            simp [psDisp, show r₀ ≠ 0 by omega, hnu r₀ (by omega), mem_listPS_append,
              mem_listPS_rep_one, hgapL (r₀ + 1) (by omega) (by omega), show 1 ≤ r₀ by omega]
          · by_cases hij : i.val < j
            · rw [show i = ⟨i.val, lt_of_lt_of_le hij hlem.2.1⟩ from rfl,
                hlem.2.2.2.1 i.val (by omega) hij]
              simp [psDisp, hi0, hnu i.val hij, hgapL i.val (by omega) (by omega)]
            · have hps_s := hps' ⟨i.val - r₀, by omega⟩
              rw [permDisplacement_shrinkDispPerm,
                shrunkDisplacementVec_eq_shift _ _ _ _ (by dsimp; omega) (by dsimp; omega),
                show (⟨i.val - r₀ + r₀, _⟩ : Fin m) = i from Fin.ext (by dsimp; omega)] at hps_s
              rw [← hps_s]; dsimp only; obtain ⟨hU1, hL1⟩ := hUL i.val (by omega)
              obtain ⟨hU2, hL2⟩ := hUL (i.val + 1) (by omega)
              rw [show i.val + 1 - r₀ = i.val - r₀ + 1 by omega] at hU2 hL2
              rw [show psDisp (j :: β') (List.replicate r₀ 1 ++ j :: α') j i.val =
                  psDisp (List.replicate (j - r₀) 1 ++ β') (j :: α') j (i.val - r₀) by
                simp [psDisp, hi0, hU1, hU2, hL1, hL2, show i.val - r₀ ≠ 0 by omega]]
              exact psDisp_swap fun ⟨ha, hb⟩ ↦ by have := hinter' (i.val - r₀) ha hb; omega
    · push Not at hex; have hno := eq_pred_and_neg_one_of_no_pos_jump hm hπ hex
      have htail : (displacementList π).tail = List.replicate (j - 2) (-1) :=
        List.ext_getElem (by simp [hno.1]; omega) fun i hi _ ↦ by
          simp only [List.length_tail, length_displacementList] at hi
          simpa [getElem_displacementList] using hno.2 ⟨i + 1, by omega⟩ (Nat.succ_pos i)
      have haux_eq : fAux j (displacementList π).tail = ([j], List.replicate j 1, true) := by
        rw [fAux, htail, (foldl_fStep_rep hj (j - 2) [j] [1]).1]; simp only [fFinalize, ↓reduceIte]
        rw [show [1] ++ List.replicate (j - 2) 1 ++ [1] = List.replicate j 1 by
          rw [← List.replicate_one, ← List.replicate_add, ← List.replicate_add]; congr 1; omega]
      dsimp only; rw [haux_eq]; refine ⟨rfl, ?_, fun _ hx ↦ Or.inr (List.mem_singleton.mp hx),
        fun _ hx ↦ Or.inl (List.mem_replicate.mp hx).2, by simp; omega, by simp; omega,
        fun t htu _ ↦ by simp [listPS] at htu; omega, fun i ↦ ?_⟩
      · rw [show List.replicate j 1 = 1 :: List.replicate (j - 1) 1 by
          rw [← List.replicate_succ, show j - 1 + 1 = j by omega]]; rfl
      · by_cases hi0 : i.val = 0
        · rw [show i = ⟨0, hm⟩ from Fin.ext hi0,
            permDisplacement_zero_eq_of_mem_threeDispSet hm hπ]; simp [psDisp]
        · have hij : i.val + 1 ≤ j := by have := i.isLt; omega
          rw [hno.2 i (Nat.pos_of_ne_zero hi0)]
          simp [psDisp, hi0, show i.val ∉ listPS [j] by simp [listPS]; omega, mem_listPS_rep_one,
            show 1 ≤ i.val by omega, show i.val ≤ j by omega, hij]
/-- Forward map `f : \Pi_{n - 1}^{\{-2, -1, j - 2\}} → \bar{\mathcal{I}}_n^{\{1, j\}}` for `j ≥
2` and `n ≥ j`. -/
def permToMeander {n j : ℕ} (hj : 2 ≤ j) (hn : j ≤ n) (π : Equiv.Perm (Fin (n - 1)))
    (hπ : π ∈ restrictedDispPerms {-2, -1, (j : ℤ) - 2} (n - 1)) : Meander n :=
  let r := fAux j (displacementList π).tail
  have hs := permToMeander_strong_ind (n - 1) j (by omega) hj π hπ
  ⟨(compOfList r.1 (fun x hx ↦ by rcases hs.2.2.1 x hx with rfl | rfl <;> omega)).cast
      (by have := hs.2.2.2.2.1; dsimp [r] at this ⊢; omega),
   (compOfList r.2.1 (fun x hx ↦ by rcases hs.2.2.2.1 x hx with rfl | rfl <;> omega)).cast
      (by have := hs.2.2.2.2.2.1; dsimp [r] at this ⊢; omega)⟩
@[simp] theorem permToMeander_upper_blocks {n j : ℕ} (hj : 2 ≤ j) (hn : j ≤ n)
    (π : Equiv.Perm (Fin (n - 1)))
    (hπ : π ∈ restrictedDispPerms {-2, -1, (j : ℤ) - 2} (n - 1)) :
    (permToMeander hj hn π hπ).upper.blocks = (fAux j (displacementList π).tail).1 := by
  unfold permToMeander; rfl
@[simp] theorem permToMeander_lower_blocks {n j : ℕ} (hj : 2 ≤ j) (hn : j ≤ n)
    (π : Equiv.Perm (Fin (n - 1)))
    (hπ : π ∈ restrictedDispPerms {-2, -1, (j : ℤ) - 2} (n - 1)) :
    (permToMeander hj hn π hπ).lower.blocks = (fAux j (displacementList π).tail).2.1 := by
  unfold permToMeander; rfl
/-- Lemma 6.6: for `2 ≤ j ≤ n`, `permToMeander` maps
`\Pi_{n - 1}^{\{-2, -1, j - 2\}}` into `\bar{\mathcal{I}}_n^{\{1, j\}}`. -/
theorem permToMeander_mem_upperIndecompMeanders {n j : ℕ} (hj : 2 ≤ j) (hn : j ≤ n)
    {π : Equiv.Perm (Fin (n - 1))}
    (hπ : π ∈ restrictedDispPerms {-2, -1, (j : ℤ) - 2} (n - 1)) :
    permToMeander hj hn π hπ ∈ upperIndecompMeanders {1, j} n := by
  have hs := permToMeander_strong_ind (n - 1) j (by omega) hj π hπ
  dsimp only at hs; rw [mem_upperIndecompMeanders_iff]; refine ⟨?_, ?_, ?_⟩
  · rw [Meander.isIndecomposable_iff_inter_partialSums (by omega)]; ext t
    rw [Finset.mem_inter, Finset.mem_singleton]
    refine ⟨fun ⟨htu, htl⟩ ↦ ?_, fun ht ↦ ht ▸ ⟨self_mem_partialSums _ (by omega),
      self_mem_partialSums _ (by omega)⟩⟩
    simp only [partialSums_eq_listPS, permToMeander_upper_blocks,
      permToMeander_lower_blocks] at htu htl
    have := hs.2.2.2.2.2.2.1 t htu htl; omega
  · rw [Meander.hasPartsIn_iff, hasPartsIn_iff, hasPartsIn_iff,
      permToMeander_upper_blocks, permToMeander_lower_blocks]
    exact ⟨fun b hb ↦ by rcases hs.2.2.1 b hb with rfl | rfl <;> simp,
      fun b hb ↦ by rcases hs.2.2.2.1 b hb with rfl | rfl <;> simp⟩
  · rw [firstPart_def, firstPart_def, permToMeander_upper_blocks, permToMeander_lower_blocks,
      hs.1, hs.2.1]; omega
/-- Permutation `π = 3 1 2 6 4 8 5 7` in `S_8` (`[2, 0, 1, 5, 3, 7, 4, 6]`), Examples 6.5/6.8. -/
def example65Perm : Equiv.Perm (Fin 8) where
  toFun := ![2, 0, 1, 5, 3, 7, 4, 6]; invFun := ![1, 2, 0, 4, 6, 3, 7, 5]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
/-- Meander `\frac{4|1|4}{1|1|1|4|1|1}` in `\bar{\mathcal{I}}_9^{\{1, 4\}}`, Examples 6.5/6.8. -/
def example65Meander : Meander 9 where
  upper := compOfList [4, 1, 4] (by decide); lower := compOfList [1, 1, 1, 4, 1, 1] (by decide)
/-- Verification of Example 6.5 (`lines 1429–1435`). -/
theorem example_6_5_verification :
    example65Perm ∈ restrictedDispPerms ({-2, -1, (4 : ℤ) - 2} : Set ℤ) 8 ∧
      displacementList example65Perm = [2, -1, -1, 2, -1, 2, -2, -1] ∧
      ∀ (hmem : example65Perm ∈ restrictedDispPerms ({-2, -1, (4 : ℤ) - 2} : Set ℤ) 8),
        permToMeander (by decide : 2 ≤ 4) (by decide : 4 ≤ 9) example65Perm hmem =
          example65Meander :=
  ⟨by rw [mem_restrictedDispPerms_iff]; intro i; fin_cases i <;> decide, by decide, fun _ ↦ by
    ext1 <;> ext1 <;> simp only [permToMeander_upper_blocks, permToMeander_lower_blocks,
      example65Meander, blocks_compOfList] <;> decide⟩

/-! ### Inverse algorithm `g` and Lemma 6.9 -/
/-- Direct partial-sum vector `gVec M j` (`m ∈ Fin (n - 1)`) characterizing `g`. -/
@[expose] def gVec {n : ℕ} (M : Meander n) (j : ℕ) (i : Fin (n - 1)) : ℤ :=
  if i.val = 0 then (j : ℤ) - 2
  else if i.val ∈ partialSums M.upper then
    if i.val + 1 ∈ partialSums M.upper then -1 else (j : ℤ) - 2
  else if i.val ∈ partialSums M.lower then
    if i.val + 1 ∈ partialSums M.lower then -1 else (j : ℤ) - 2 else -2
theorem gVec_def {n : ℕ} (M : Meander n) (j : ℕ) (i : Fin (n - 1)) : gVec M j i =
    if i.val = 0 then (j : ℤ) - 2
    else if i.val ∈ partialSums M.upper then
      if i.val + 1 ∈ partialSums M.upper then -1 else (j : ℤ) - 2
    else if i.val ∈ partialSums M.lower then
      if i.val + 1 ∈ partialSums M.lower then -1 else (j : ℤ) - 2 else -2 := rfl
/-- Initial partially filled displacement list for Definition 6.7. -/
@[expose] def gInit {n : ℕ} (M : Meander n) (j : ℕ) : List (Option ℤ) :=
  List.ofFn fun i : Fin (n - 1) ↦
    if i.val = 0 then some ((j : ℤ) - 2)
    else if i.val ∈ partialSums M.upper ∨ i.val ∈ partialSums M.lower then none else some (-2)
/-- Assign the earliest unassigned (`none`) slot in `d` to `v`. -/
@[expose] def setFirstNone (v : ℤ) : List (Option ℤ) → List (Option ℤ)
  | [] => [] | none :: xs => some v :: xs | some a :: xs => some a :: setFirstNone v xs
/-- Sequential loop for `g`, testing whether the next unread part equals `j`. -/
@[expose] def gLoop (j : ℕ) : List ℕ → List ℕ → Bool → List (Option ℤ) → List (Option ℤ)
  | us, b :: ls', true, d => if b = j then gLoop j us ls' false (setFirstNone ((j : ℤ) - 2) d)
    else gLoop j us ls' true (setFirstNone (-1) d)
  | b :: us', ls, false, d => if b = j then gLoop j us' ls true (setFirstNone ((j : ℤ) - 2) d)
    else gLoop j us' ls false (setFirstNone (-1) d)
  | _, _, _, d => d
/-- Output displacement list of the sequential algorithm `g`. -/
@[expose] def gAux {n : ℕ} (M : Meander n) (j : ℕ) : List ℤ :=
  (gLoop j M.upper.blocks.tail M.lower.blocks.tail true (gInit M j)).map (·.getD (-2))
private lemma upperIndecomp_firstParts {n j : ℕ} {M : Meander n}
    (hM : M ∈ upperIndecompMeanders {1, j} n) :
    1 ≤ n ∧ j ≤ n ∧ 2 ≤ j ∧ M.upper.blocks = j :: M.upper.blocks.tail ∧
      M.lower.blocks = 1 :: M.lower.blocks.tail := by
  rw [mem_upperIndecompMeanders_iff, Meander.isIndecomposable_def, Meander.hasPartsIn_iff] at hM
  rcases hM with ⟨⟨hn, _⟩, ⟨hpu, hpl⟩, _⟩
  have := M.lower.blocks_pos (firstPart_mem_blocks M.lower hn)
  have hu : firstPart M.upper = 1 ∨ firstPart M.upper = j := by
    simpa using (hasPartsIn_iff.mp hpu) _ (firstPart_mem_blocks M.upper hn)
  have hl : firstPart M.lower = 1 ∨ firstPart M.lower = j := by
    simpa using (hasPartsIn_iff.mp hpl) _ (firstPart_mem_blocks M.lower hn)
  have hcons : ∀ (c : Composition n) (a : ℕ), firstPart c = a → c.blocks = a :: c.blocks.tail :=
    fun c a ha ↦ by cases h : c.blocks with
      | nil => have := congr_arg List.sum h; rw [c.blocks_sum] at this; simp at this; omega
      | cons x _ => rw [show x = a by simpa [firstPart_def, h] using ha, List.tail_cons]
  have hU := hcons M.upper j (by rcases hu with _ | _ <;> rcases hl with _ | _ <;> omega)
  have := congr_arg List.sum hU; rw [M.upper.blocks_sum, List.sum_cons] at this
  exact ⟨hn, by omega, by omega, hU,
    hcons M.lower 1 (by rcases hu with _ | _ <;> rcases hl with _ | _ <;> omega)⟩
private lemma gVec_pos_cases {n j : ℕ} (hj : 2 ≤ j) {M : Meander n} (hn : 1 ≤ n)
    (hind : M.IsIndecomposable) {m : Fin (n - 1)} (hm0 : m.val ≠ 0) :
    (gVec M j m = -1 ↔ (m.val ∈ partialSums M.upper ∧ m.val + 1 ∈ partialSums M.upper) ∨
      (m.val ∈ partialSums M.lower ∧ m.val + 1 ∈ partialSums M.lower)) ∧
    (gVec M j m = (j : ℤ) - 2 ↔
      (m.val ∈ partialSums M.upper ∧ m.val + 1 ∉ partialSums M.upper) ∨
      (m.val ∈ partialSums M.lower ∧ m.val + 1 ∉ partialSums M.lower)) := by
  have hdisj := indecomp_disjoint_ps hn hind (by have := m.isLt; omega : m.val < n)
  by_cases hu : m.val ∈ partialSums M.upper <;> by_cases hl : m.val ∈ partialSums M.lower
  · exact absurd ⟨hu, hl⟩ hdisj
  · by_cases hu1 : m.val + 1 ∈ partialSums M.upper <;>
      simp [gVec, hm0, hu, hl, hu1, show (j : ℤ) - 2 ≠ -1 by omega,
        show (-1 : ℤ) ≠ (j : ℤ) - 2 by omega]
  · by_cases hl1 : m.val + 1 ∈ partialSums M.lower <;>
      simp [gVec, hm0, hu, hl, hl1, show (j : ℤ) - 2 ≠ -1 by omega,
        show (-1 : ℤ) ≠ (j : ℤ) - 2 by omega]
  · simp [gVec, hm0, hu, hl]; omega
/-- Partial-sum characterization of `-2` entries in `gVec M j`. -/
theorem gVec_eq_neg_two_iff {n j : ℕ} (_hj : 2 ≤ j) {M : Meander n} (m : Fin (n - 1)) :
    gVec M j m = -2 ↔ 0 < m.val ∧ m.val ∉ partialSums M.upper ∧ m.val ∉ partialSums M.lower := by
  simp only [gVec]; split_ifs <;> simp_all <;> omega
/-- Partial-sum characterization of `-1` entries in `gVec M j`. -/
theorem gVec_eq_neg_one_iff {n j : ℕ} (hj : 2 ≤ j) {M : Meander n}
    (hM : M ∈ upperIndecompMeanders {1, j} n) (m : Fin (n - 1)) :
    gVec M j m = -1 ↔ 0 < m.val ∧
      ((∃ i : Fin M.upper.length, M.upper.sizeUpTo i.val = m.val ∧ M.upper.blocksFun i = 1) ∨
       (∃ i : Fin M.lower.length, M.lower.sizeUpTo i.val = m.val ∧ M.lower.blocksFun i = 1)) := by
  have hfp := upperIndecomp_firstParts hM; have hM' := mem_upperIndecompMeanders_iff.mp hM
  have hp := Meander.hasPartsIn_iff.mp hM'.2.1
  have hlt : m.val < n := by have := m.isLt; have := hfp.1; omega
  by_cases hm0 : m.val = 0
  · simp [gVec, hm0]; omega
  · rw [(gVec_pos_cases hj hfp.1 hM'.1 hm0).1,
      (start_block_iff hj hp.1 (Nat.pos_of_ne_zero hm0) hlt).1,
      (start_block_iff hj hp.2 (Nat.pos_of_ne_zero hm0) hlt).1]
    exact (and_iff_right (Nat.pos_of_ne_zero hm0)).symm
/-- Partial-sum characterization of `j - 2` entries in `gVec M j`. -/
theorem gVec_eq_jump_iff {n j : ℕ} (hj : 2 ≤ j) {M : Meander n}
    (hM : M ∈ upperIndecompMeanders {1, j} n) (m : Fin (n - 1)) :
    gVec M j m = (j : ℤ) - 2 ↔ m.val = 0 ∨
      ((∃ i : Fin M.upper.length, M.upper.sizeUpTo i.val = m.val ∧ M.upper.blocksFun i = j) ∨
       (∃ i : Fin M.lower.length, M.lower.sizeUpTo i.val = m.val ∧ M.lower.blocksFun i = j)) := by
  have hfp := upperIndecomp_firstParts hM; have hM' := mem_upperIndecompMeanders_iff.mp hM
  have hp := Meander.hasPartsIn_iff.mp hM'.2.1
  have hlt : m.val < n := by have := m.isLt; have := hfp.1; omega
  by_cases hm0 : m.val = 0
  · simp [gVec, hm0]
  · rw [(gVec_pos_cases hj hfp.1 hM'.1 hm0).2,
      (start_block_iff hj hp.1 (Nat.pos_of_ne_zero hm0) hlt).2,
      (start_block_iff hj hp.2 (Nat.pos_of_ne_zero hm0) hlt).2]; simp [hm0]
private lemma gVec_mem_threeDispSet {n j : ℕ} (M : Meander n) (i : Fin (n - 1)) :
    gVec M j i ∈ ({-2, -1, (j : ℤ) - 2} : Set ℤ) := by
  simp only [gVec, Set.mem_insert_iff, Set.mem_singleton_iff]; split_ifs <;> simp
private lemma gVec_jump_gap {n j : ℕ} (hj : 2 ≤ j) {M : Meander n}
    (hM : M ∈ upperIndecompMeanders {1, j} n) {r : Fin (n - 1)} (hr : gVec M j r = (j : ℤ) - 2) :
    (r.val + j ∈ partialSums M.upper ∧
      ∀ t, r.val < t → t < r.val + j → t ∉ partialSums M.upper) ∨
    (r.val + j ∈ partialSums M.lower ∧
      ∀ t, r.val < t → t < r.val + j → t ∉ partialSums M.lower) := by
  have hfp := upperIndecomp_firstParts hM
  rcases (gVec_eq_jump_iff hj hM r).mp hr with hr0 | ⟨i, hs, hb⟩ | ⟨i, hs, hb⟩
  · have hlen := M.upper.length_pos_iff.mpr hfp.1
    have hbf0 : M.upper.blocksFun ⟨0, hlen⟩ = j := Option.some.inj
      ((List.getElem?_eq_getElem hlen).symm.trans (by rw [hfp.2.2.2.1]; rfl))
    have hnb := no_partialSum_in_block (⟨0, hlen⟩ : Fin M.upper.length)
    rw [Composition.sizeUpTo_zero, hbf0, ← hr0] at hnb; exact Or.inl hnb
  · exact Or.inl (hs ▸ hb ▸ no_partialSum_in_block i)
  · exact Or.inr (hs ▸ hb ▸ no_partialSum_in_block i)
private lemma gVec_bounds {n j : ℕ} (hj : 2 ≤ j) {M : Meander n}
    (hM : M ∈ upperIndecompMeanders {1, j} n) (i : Fin (n - 1)) :
    0 ≤ (i : ℤ) + gVec M j i ∧ (i : ℤ) + gVec M j i < ((n - 1 : ℕ) : ℤ) := by
  have hfp := upperIndecomp_firstParts hM; have hin := i.isLt
  have hmem := gVec_mem_threeDispSet M (j := j) i
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h <;> rw [h]
  · have : i.val ≠ 0 ∧ i.val ≠ 1 := ⟨fun h0 ↦ by simp [gVec, h0] at h; omega, fun h1 ↦
      ((gVec_eq_neg_two_iff hj i).mp h).2.2
        (by rw [h1, partialSums_eq_listPS, hfp.2.2.2.2, mem_listPS_cons]; exact Or.inl rfl)⟩
    omega
  · have : i.val ≠ 0 := fun h0 ↦ by simp [gVec, h0] at h; omega
    omega
  · rcases gVec_jump_gap hj hM h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      have := (bounds_of_mem_partialSums h1).2 <;> omega
private lemma gVec_injective {n j : ℕ} (hj : 2 ≤ j) {M : Meander n}
    (hM : M ∈ upperIndecompMeanders {1, j} n) :
    Function.Injective (fun i : Fin (n - 1) ↦ (i : ℤ) + gVec M j i) := by
  have hfp := upperIndecomp_firstParts hM; have hM' := mem_upperIndecompMeanders_iff.mp hM
  suffices hlt : ∀ r s : Fin (n - 1), r.val < s.val →
      (r : ℤ) + gVec M j r ≠ (s : ℤ) + gVec M j s from fun a b hab ↦ by
    rcases lt_trichotomy a.val b.val with h | h | h
    exacts [absurd hab (hlt a b h), Fin.ext h, absurd hab.symm (hlt b a h)]
  intro r s hrs heq
  have hrm := gVec_mem_threeDispSet M (j := j) r; have hsm := gVec_mem_threeDispSet M (j := j) s
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hrm hsm
  rcases hrm with hr2 | hr1 | hrj <;> rcases hsm with hs2 | hs1 | hsj <;> try omega
  · have h2 := (gVec_eq_neg_two_iff hj s).mp hs2; rw [show s.val = r.val + 1 by omega] at h2
    have hr0 : r.val ≠ 0 := fun h ↦ by simp [gVec, h] at hr1; omega
    rcases (gVec_pos_cases hj hfp.1 hM'.1 hr0).1.mp hr1 with ⟨_, h1⟩ | ⟨_, h1⟩
    exacts [h2.2.1 h1, h2.2.2 h1]
  · have h2 := (gVec_eq_neg_two_iff hj s).mp hs2; rw [show s.val = r.val + j by omega] at h2
    rcases gVec_jump_gap hj hM hrj with ⟨h1, _⟩ | ⟨h1, _⟩; exacts [h2.2.1 h1, h2.2.2 h1]
  · have hs_eq : s.val + 1 = r.val + j := by omega
    have hdisj := indecomp_disjoint_ps hfp.1 hM'.1 (by have := s.isLt; omega : s.val + 1 < n)
    rcases gVec_jump_gap hj hM hrj with ⟨hj_m, hno⟩ | ⟨hj_m, hno⟩ <;>
      rcases (gVec_pos_cases hj hfp.1 hM'.1 (by omega)).1.mp hs1 with ⟨hu, hu1⟩ | ⟨hl, hl1⟩
    exacts [hno s.val (by omega) (by omega) hu, hdisj ⟨hs_eq ▸ hj_m, hl1⟩,
      hdisj ⟨hu1, hs_eq ▸ hj_m⟩, hno s.val (by omega) (by omega) hl]
/-- Inverse map `g : \bar{\mathcal{I}}_n^{\{1, j\}} → \Pi_{n - 1}^{\{-2, -1, j - 2\}}` for `2 ≤
j ≤ n`. -/
noncomputable def meanderToPerm {n j : ℕ} (hj : 2 ≤ j) (_hn : j ≤ n)
    (M : Meander n) (hM : M ∈ upperIndecompMeanders {1, j} n) : Equiv.Perm (Fin (n - 1)) :=
  permOfDisplacementVec (gVec M j) (gVec_bounds hj hM) (gVec_injective hj hM)
@[simp] theorem permDisplacement_meanderToPerm {n j : ℕ} (hj : 2 ≤ j) (hn : j ≤ n)
    (M : Meander n) (hM : M ∈ upperIndecompMeanders {1, j} n) :
    permDisplacement (meanderToPerm hj hn M hM) = gVec M j :=
  permDisplacement_permOfDisplacementVec _ _ _
/-- Lemma 6.9: for `2 ≤ j ≤ n`, `meanderToPerm` maps
`\bar{\mathcal{I}}_n^{\{1, j\}}` into `\Pi_{n - 1}^{\{-2, -1, j - 2\}}`. -/
theorem meanderToPerm_mem_restrictedDispPerms {n j : ℕ} (hj : 2 ≤ j) (hn : j ≤ n)
    {M : Meander n} (hM : M ∈ upperIndecompMeanders {1, j} n) :
    meanderToPerm hj hn M hM ∈ restrictedDispPerms {-2, -1, (j : ℤ) - 2} (n - 1) := by
  rw [mem_restrictedDispPerms_iff]; intro i; rw [permDisplacement_meanderToPerm]
  exact gVec_mem_threeDispSet M i

/-! ### Inverse proofs (Theorem 6.10), Example 6.8, Theorem 6.3, and displacement counts -/
private lemma gVec_swap {n j : ℕ} {M : Meander n} (hind : M.IsIndecomposable) (hn : 1 ≤ n)
    (i : Fin (n - 1)) : gVec M.swap j i = gVec M j i := by
  by_cases hi0 : i.val = 0
  · simp [gVec, hi0]
  · have := indecomp_disjoint_ps hn hind (by have := i.isLt; omega : i.val < n)
    simp only [gVec, Meander.swap_upper, Meander.swap_lower, hi0, ↓reduceIte]
    split_ifs <;> simp_all
private def gInitAt {n : ℕ} (M : Meander n) (j k : ℕ) : List (Option ℤ) :=
  List.ofFn fun i : Fin (n - 1) ↦ if i.val < k then some (gVec M j i)
    else if i.val ∈ partialSums M.upper ∨ i.val ∈ partialSums M.lower then none else some (-2)
private lemma setFirstNone_ofFn : ∀ {m : ℕ} (f : Fin m → Option ℤ) (v : ℤ) (k : Fin m),
    f k = none → (∀ i : Fin m, i.val < k.val → f i ≠ none) →
    setFirstNone v (List.ofFn f) = List.ofFn fun i : Fin m ↦ if i = k then some v else f i
  | 0, _, _, k, _, _ => k.elim0
  | _ + 1, f, v, ⟨0, _⟩, hk, _ => by
    rw [List.ofFn_succ, show f 0 = none from hk, setFirstNone, List.ofFn_succ]
    simp [Fin.succ_ne_zero]
  | _ + 1, f, v, ⟨k + 1, _⟩, hk, hprev => by
    cases h0 : f 0 with | none => exact absurd h0 (hprev 0 (Nat.succ_pos k)) | some _ =>
      rw [List.ofFn_succ, h0, setFirstNone, setFirstNone_ofFn (fun i ↦ f i.succ) v ⟨k, by omega⟩
        hk (fun i hi ↦ hprev i.succ (Nat.succ_lt_succ hi)), List.ofFn_succ, h0]
      congr 1; congr 1; funext i; simp [Fin.ext_iff]
private lemma gLoop_swap (j : ℕ) : ∀ m L₁ L₂ d, L₁.length + L₂.length = m →
    gLoop j L₁ L₂ false d = gLoop j L₂ L₁ true d := by
  intro m; induction m using Nat.strong_induction_on with | ind m ih =>
    intro L₁ L₂ d hm; cases L₁ with | nil => cases L₂ <;> simp [gLoop] | cons x xs =>
      by_cases hxj : x = j <;> simp only [gLoop, hxj, ↓reduceIte]
      · exact (ih (L₂.length + xs.length) (by simp at hm; omega) L₂ xs _ rfl).symm
      · exact ih (xs.length + L₂.length) (by simp at hm; omega) xs L₂ _ rfl
private lemma walk_gLoop : ∀ (m : ℕ) {n j : ℕ} (_hn : 1 ≤ n) (_hj : 2 ≤ j) (M : Meander n),
    M.IsIndecomposable → M.HasPartsIn {1, j} → ∀ (u_pref l_pref us ls : List ℕ),
      us.length + ls.length = m → M.upper.blocks = u_pref ++ us →
      M.lower.blocks = l_pref ++ ls → u_pref ≠ [] → l_pref ≠ [] →
      l_pref.sum < u_pref.sum → u_pref.sum < l_pref.sum + j →
      (∀ t, l_pref.sum < t → t < u_pref.sum → t ∉ partialSums M.upper) →
      gLoop j us ls true (gInitAt M j l_pref.sum) =
        List.ofFn (fun i : Fin (n - 1) ↦ some (gVec M j i)) := by
  intro m; induction m using Nat.strong_induction_on with | ind m ih =>
    intro n j hn hj M hind hparts_raw u_pref l_pref us ls hlen hu_eq hl_eq hu_ne hl_ne
      hlt hbound hgapU
    have hparts := (Meander.hasPartsIn_iff.mp hparts_raw).2
    have hposL : ∀ x ∈ l_pref, 0 < x := fun x hx ↦ M.lower.blocks_pos (hl_eq ▸ by simp [hx])
    have hsumU : u_pref.sum + us.sum = n := by
      simpa [M.upper.blocks_sum] using (congr_arg List.sum hu_eq).symm
    have hsumL : l_pref.sum + ls.sum = n := by
      simpa [M.lower.blocks_sum] using (congr_arg List.sum hl_eq).symm
    have hnil : ∀ L : List ℕ, (∀ x ∈ L, 0 < x) → L.sum = 0 → L = [] := fun L hL hs ↦ by
      cases L with | nil => rfl | cons x _ => have := hL x (by simp); simp at hs; omega
    have set_step : ∀ {a b' : ℕ} (hlt : a < n - 1) (hab : a < b')
        (ha_ps : a ∈ partialSums M.upper ∨ a ∈ partialSums M.lower) (v : ℤ)
        (hg : gVec M j ⟨a, hlt⟩ = v) (hgap : ∀ i : Fin (n - 1), a < i.val → i.val < b' →
          i.val ∉ partialSums M.upper ∧ i.val ∉ partialSums M.lower ∧ gVec M j i = -2),
        setFirstNone v (gInitAt M j a) = gInitAt M j b' := by
      intro a b' hlt hab ha_ps v hg hgap
      rw [gInitAt, setFirstNone_ofFn _ v ⟨a, hlt⟩ (by rcases ha_ps with h | h <;> simp [h])
        (fun i h ↦ by have : i.val < a := h; simp [this])]
      simp only [gInitAt]; congr 1; funext i
      rcases lt_trichotomy i.val a with hi1 | hi2 | hi1
      · simp [Fin.ext_iff, hi1, show i.val ≠ a by omega, show i.val < b' by omega]
      · rw [show i = ⟨a, hlt⟩ from Fin.ext hi2]; simp [hg, hab]
      · by_cases hi3 : i.val < b'
        · obtain ⟨hnu, hnl, hg2⟩ := hgap i hi1 hi3
          simp [Fin.ext_iff, show ¬ i.val < a by omega, show i.val ≠ a by omega,
            hi3, hnu, hnl, hg2]
        · simp [Fin.ext_iff, show ¬ i.val < a by omega, show i.val ≠ a by omega, hi3]
    cases hls_cons : ls with | nil => simp [hls_cons] at hsumL; omega | cons b ls' =>
      have hb_mem : b = 1 ∨ b = j := by
        simpa using (hasPartsIn_iff.mp hparts) b (by rw [hl_eq, hls_cons]; simp)
      by_cases hlast : l_pref.sum = n - 1
      · have hus_nil := hnil us (fun x hx ↦ M.upper.blocks_pos (hu_eq ▸ by simp [hx])) (by omega)
        have hb1 : b = 1 := by simp [hls_cons] at hsumL; rcases hb_mem with rfl | rfl <;> omega
        have hls'_nil := hnil ls'
          (fun x hx ↦ M.lower.blocks_pos (hl_eq ▸ hls_cons ▸ by simp [hx]))
          (by simp [hls_cons, hb1] at hsumL; omega)
        have hset : ∀ (v : ℤ) (L : List ℤ), setFirstNone v (L.map some) = L.map some :=
          fun v L ↦ by induction L with | nil => rfl | cons _ _ h => simp [setFirstNone, h]
        subst hus_nil hls'_nil
        have hfin : gInitAt M j l_pref.sum = (List.ofFn (gVec M j)).map some := by
          simp only [gInitAt, List.map_ofFn, hlast]; congr 1; funext i; simp [i.isLt]
        simp only [gLoop, show b ≠ j by omega, ↓reduceIte, hfin, hset]; simp [List.map_ofFn]; rfl
      · have hL_lt : l_pref.sum < n - 1 := by omega
        have hl_pos : 1 ≤ l_pref.sum := List.sum_pos l_pref hposL hl_ne
        have hL_in : l_pref.sum ∈ partialSums M.lower :=
          partialSums_eq_listPS M.lower ▸ hl_eq ▸ prefix_sum_mem_listPS hl_ne
        have hL_not_U : l_pref.sum ∉ partialSums M.upper :=
          fun hu' ↦ indecomp_disjoint_ps hn hind (by omega) ⟨hu', hL_in⟩
        rcases hb_mem with rfl | hbj
        · have hL1_in : l_pref.sum + 1 ∈ partialSums M.lower := by
            have h : (l_pref ++ [1]).sum ∈ listPS ((l_pref ++ [1]) ++ ls') :=
              prefix_sum_mem_listPS (by simp)
            rw [List.append_assoc, List.singleton_append, ← hls_cons, ← hl_eq,
              ← partialSums_eq_listPS] at h; simpa using h
          have hlt1 : l_pref.sum + 1 < u_pref.sum := by_contra fun hge ↦
            indecomp_disjoint_ps hn hind (by omega)
              ⟨partialSums_eq_listPS M.upper ▸ hu_eq ▸ prefix_sum_mem_listPS hu_ne,
               (show l_pref.sum + 1 = u_pref.sum by omega) ▸ hL1_in⟩
          have hgp := set_step hL_lt (Nat.lt_succ_self _) (Or.inr hL_in) (-1)
            (by simp [gVec, show l_pref.sum ≠ 0 by omega, hL_not_U, hL_in, hL1_in])
            (fun _ _ _ ↦ by omega)
          have hih := ih (us.length + ls'.length) (by rw [← hlen, hls_cons]; simp) hn hj M hind
            hparts_raw u_pref (l_pref ++ [1]) us ls' rfl hu_eq
            (by simpa [hls_cons, List.append_assoc] using hl_eq) hu_ne (by simp)
            (by simpa using hlt1) (by simp; omega)
            (fun t ht1 ht2 ↦ hgapU t (by simp at ht1; omega) ht2)
          simp only [gLoop, show (1 : ℕ) ≠ j by omega, ↓reduceIte, hgp]
          simpa [List.sum_append] using hih
        · have hls_j : ls = j :: ls' := by simpa [hbj] using hls_cons
          have hL_gap : ∀ t, l_pref.sum < t → t < l_pref.sum + j → t ∉ partialSums M.lower :=
            fun t _ _ ht ↦ by
              rw [partialSums_eq_listPS, hl_eq, hls_j] at ht
              rcases listPS_append_cons_gap hposL ht with _ | _ <;> omega
          have hgp := set_step hL_lt hlt (Or.inr hL_in) ((j : ℤ) - 2)
            (by simp [gVec, show l_pref.sum ≠ 0 by omega, hL_not_U, hL_in,
              hL_gap (l_pref.sum + 1) (by omega) (by omega)])
            (fun i hi1 hi2 ↦ ⟨hgapU i.val hi1 hi2, hL_gap i.val hi1 (by omega),
              (gVec_eq_neg_two_iff hj i).mpr
                ⟨by omega, hgapU i.val hi1 hi2, hL_gap i.val hi1 (by omega)⟩⟩)
          have hih := ih (ls'.length + us.length) (by rw [← hlen, hls_j]; simp; omega)
            hn hj M.swap ((Meander.isIndecomposable_swap_iff M).mpr hind)
            (Meander.hasPartsIn_swap_iff.mpr hparts_raw) (l_pref ++ [j]) u_pref ls' us rfl
            (by simpa [hls_j, List.append_assoc] using hl_eq) hu_eq (by simp) hu_ne
            (by simp; omega) (by simp; omega) (fun t ht1 ht2 ↦ by
              simp only [Meander.swap_upper]; exact hL_gap t (by omega) (by simp at ht2; omega))
          have hsw : gInitAt M.swap j u_pref.sum = gInitAt M j u_pref.sum := by
            simp only [gInitAt]; congr 1; funext i
            rw [gVec_swap hind hn]; simp only [Meander.swap_upper, Meander.swap_lower, or_comm]
          simp only [gLoop, hbj, ↓reduceIte]; rw [gLoop_swap j _ us ls' _ rfl, hgp, ← hsw]
          rw [show (fun i ↦ some (gVec M.swap j i)) = fun i ↦ some (gVec M j i) from
            funext fun i ↦ congr_arg some (gVec_swap hind hn i)] at hih; exact hih
/-- Equivalence between `gAux` and `List.ofFn (gVec M j)` on
`\bar{\mathcal{I}}_n^{\{1, j\}}`. -/
theorem gAux_eq_ofFn_gVec {n j : ℕ} (hj : 2 ≤ j) (hn : j ≤ n) {M : Meander n}
    (hM : M ∈ upperIndecompMeanders {1, j} n) : gAux M j = List.ofFn (gVec M j) := by
  have hM' := mem_upperIndecompMeanders_iff.mp hM; have hfp := upperIndecomp_firstParts hM
  have hw := walk_gLoop (M.upper.blocks.tail.length + M.lower.blocks.tail.length)
    (Nat.le_trans (by omega) hn) hj M hM'.1 hM'.2.1 [j] [1] M.upper.blocks.tail
    M.lower.blocks.tail rfl hfp.2.2.2.1 hfp.2.2.2.2 (by simp) (by simp) (by simp; omega)
    (by simp) fun t ht1 ht2 ht ↦ by
      simp only [List.sum_singleton] at ht1 ht2
      rw [partialSums_eq_listPS, hfp.2.2.2.1, mem_listPS_cons] at ht
      rcases ht with rfl | ⟨_, hs, rfl⟩
      · omega
      · have := (bounds_of_mem_listPS
          (fun _ hx ↦ M.upper.blocks_pos (hfp.2.2.2.1 ▸ by simp [hx])) hs).1; omega
  rw [show gInitAt M j ([1] : List ℕ).sum = gInit M j by
    simp only [gInitAt, gInit, List.sum_singleton]; congr 1; funext i
    by_cases hi : i.val = 0 <;> [simp [gVec, hi]; simp [hi, show ¬ i.val < 1 by omega]]] at hw
  simp only [gAux, hw, List.map_ofFn]; rfl
/-- `gAux M j` equals `displacementList (meanderToPerm hj hn M hM)`. -/
theorem gAux_eq_displacementList_meanderToPerm {n j : ℕ} (hj : 2 ≤ j) (hn : j ≤ n)
    {M : Meander n} (hM : M ∈ upperIndecompMeanders {1, j} n) :
    gAux M j = displacementList (meanderToPerm hj hn M hM) := by
  rw [gAux_eq_ofFn_gVec hj hn hM, displacementList_def, permDisplacement_meanderToPerm]
private lemma list_tail_eq_of_gVec {n j : ℕ} (hj : 2 ≤ j) (U₁ U₂ : List ℕ)
    (hp₁ : ∀ x ∈ U₁, x = 1 ∨ x = j) (hp₂ : ∀ x ∈ U₂, x = 1 ∨ x = j)
    (hs₁ : U₁.sum = n) (hs₂ : U₂.sum = n)
    (h1_iff : ∀ m, 0 < m → m < n - 1 → m ∈ listPS U₁ → m ∈ listPS U₂ →
      (m + 1 ∈ listPS U₁ ↔ m + 1 ∈ listPS U₂)) :
    ∀ us₁ us₂ pref, U₁ = pref ++ us₁ → U₂ = pref ++ us₂ → pref ≠ [] → us₁ = us₂
  | [], [], _, _, _, _ => rfl
  | a :: as, [], pref, he₁, he₂, _ => by
    have := hp₁ a (he₁ ▸ by simp)
    have : (pref ++ a :: as).sum = (pref ++ []).sum := by rw [← he₁, ← he₂, hs₁, hs₂]
    simp at this; rcases ‹a = 1 ∨ a = j› with rfl | rfl <;> omega
  | [], b :: bs, pref, he₁, he₂, _ => by
    have := hp₂ b (he₂ ▸ by simp)
    have : (pref ++ []).sum = (pref ++ b :: bs).sum := by rw [← he₁, ← he₂, hs₁, hs₂]
    simp at this; rcases ‹b = 1 ∨ b = j› with rfl | rfl <;> omega
  | a :: as, b :: bs, pref, he₁, he₂, hne => by
    have hpos : ∀ x ∈ pref, 0 < x := fun x hx ↦ by
      rcases hp₁ x (he₁ ▸ by simp [hx]) with rfl | rfl <;> omega
    have ha := hp₁ a (he₁ ▸ by simp); have hb := hp₂ b (he₂ ▸ by simp)
    have : pref.sum + (a + as.sum) = n := by simpa [he₁, List.sum_append] using hs₁
    have : pref.sum + (b + bs.sum) = n := by simpa [he₂, List.sum_append] using hs₂
    have hab : a = b := by
      by_cases hp_last : pref.sum = n - 1
      · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
      · have hstep := h1_iff pref.sum (List.sum_pos pref hpos hne) (by omega)
          (he₁ ▸ prefix_sum_mem_listPS hne) (he₂ ▸ prefix_sum_mem_listPS hne)
        have hiff : ∀ {U xs : List ℕ} {t : ℕ}, U = pref ++ t :: xs → t = 1 ∨ t = j →
            (pref.sum + 1 ∈ listPS U ↔ t = 1) := fun {U xs t} hU ht ↦ ⟨fun h1 ↦ by
          rcases ht with rfl | rfl
          · rfl
          · exfalso; rw [hU] at h1; rcases listPS_append_cons_gap hpos h1 with _ | _ <;> omega,
          fun ht1 ↦ by
            subst ht1; have h : (pref ++ [1]).sum ∈ listPS ((pref ++ [1]) ++ xs) :=
              prefix_sum_mem_listPS (by simp)
            simpa [hU, List.append_assoc] using h⟩
        have ha1 : a = 1 ↔ b = 1 := (hiff he₁ ha).symm.trans (hstep.trans (hiff he₂ hb))
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
    subst hab; congr 1
    exact list_tail_eq_of_gVec hj U₁ U₂ hp₁ hp₂ hs₁ hs₂ h1_iff as bs (pref ++ [a])
      (by simpa [List.append_assoc] using he₁) (by simpa [List.append_assoc] using he₂) (by simp)
private lemma gVec_meander_inj {n j : ℕ} (hj : 2 ≤ j) (hn : j ≤ n)
    {M₁ M₂ : Meander n} (h₁ : M₁ ∈ upperIndecompMeanders {1, j} n)
    (h₂ : M₂ ∈ upperIndecompMeanders {1, j} n) (heq : gVec M₁ j = gVec M₂ j) : M₁ = M₂ := by
  have hfp₁ := upperIndecomp_firstParts h₁; have hfp₂ := upperIndecomp_firstParts h₂
  have hm₁ := mem_upperIndecompMeanders_iff.mp h₁; have hm₂ := mem_upperIndecompMeanders_iff.mp h₂
  have hp₁ := Meander.hasPartsIn_iff.mp hm₁.2.1; have hp₂ := Meander.hasPartsIn_iff.mp hm₂.2.1
  have hn1 : 1 ≤ n := Nat.le_trans (by omega) hn; have hgv := congr_fun heq
  have hcomp_eq : ∀ (A B : Meander n) (a : ℕ), HasPartsIn {1, j} A.upper →
      HasPartsIn {1, j} B.upper → A.upper.blocks = a :: A.upper.blocks.tail →
      B.upper.blocks = a :: B.upper.blocks.tail →
      (∀ i : Fin (n - 1), gVec A j i = gVec B j i) → A.upper = B.upper :=
    fun A B a hpA hpB hA hB hg ↦ Composition.ext (by
      have htl := list_tail_eq_of_gVec hj A.upper.blocks B.upper.blocks
        (fun x hx ↦ by simpa using (hasPartsIn_iff.mp hpA) x hx)
        (fun x hx ↦ by simpa using (hasPartsIn_iff.mp hpB) x hx)
        A.upper.blocks_sum B.upper.blocks_sum (fun m hm0 hmn hm1 hm2 ↦ by
          have hgm := hg ⟨m, hmn⟩; rw [← partialSums_eq_listPS] at hm1 hm2
          simp only [gVec, show m ≠ 0 by omega, ↓reduceIte, hm1, hm2] at hgm
          rw [← partialSums_eq_listPS, ← partialSums_eq_listPS]
          by_cases h1 : m + 1 ∈ partialSums A.upper <;>
            by_cases h2 : m + 1 ∈ partialSums B.upper
          exacts [iff_of_true h1 h2, by simp [h1, h2] at hgm; omega,
            by simp [h1, h2] at hgm; omega, iff_of_false h1 h2])
        A.upper.blocks.tail B.upper.blocks.tail [a]
        (by simpa [List.singleton_append] using hA)
        (by simpa [List.singleton_append] using hB) (by simp)
      rw [hA, hB, htl])
  ext1
  · exact hcomp_eq M₁ M₂ j hp₁.1 hp₂.1 hfp₁.2.2.2.1 hfp₂.2.2.2.1 hgv
  · exact hcomp_eq M₁.swap M₂.swap 1 hp₁.2 hp₂.2 hfp₁.2.2.2.2 hfp₂.2.2.2.2 fun i ↦ by
      rw [gVec_swap hm₁.1 hn1, gVec_swap hm₂.1 hn1]; exact hgv i
/-- Theorem 6.10 (left inverse): `g(f(π)) = π` for `2 ≤ j ≤ n`. -/
theorem meanderToPerm_permToMeander {n j : ℕ} (hj : 2 ≤ j) (hn : j ≤ n)
    {π : Equiv.Perm (Fin (n - 1))}
    (hπ : π ∈ restrictedDispPerms {-2, -1, (j : ℤ) - 2} (n - 1))
    (hM : permToMeander hj hn π hπ ∈ upperIndecompMeanders {1, j} n) :
    meanderToPerm hj hn (permToMeander hj hn π hπ) hM = π := by
  rw [← displacementList_inj, displacementList_def, displacementList_def, List.ofFn_inj]
  funext i; rw [permDisplacement_meanderToPerm]
  simpa only [gVec, psDisp, partialSums_eq_listPS, permToMeander_upper_blocks,
    permToMeander_lower_blocks] using
    (permToMeander_strong_ind (n - 1) j (by omega) hj π hπ).2.2.2.2.2.2.2 i
/-- Theorem 6.10 (right inverse): `f(g(M)) = M` for `2 ≤ j ≤ n`. -/
theorem permToMeander_meanderToPerm {n j : ℕ} (hj : 2 ≤ j) (hn : j ≤ n)
    {M : Meander n} (hM : M ∈ upperIndecompMeanders {1, j} n)
    (hπ : meanderToPerm hj hn M hM ∈ restrictedDispPerms {-2, -1, (j : ℤ) - 2} (n - 1)) :
    permToMeander hj hn (meanderToPerm hj hn M hM) hπ = M := by
  refine gVec_meander_inj hj hn (permToMeander_mem_upperIndecompMeanders hj hn hπ) hM ?_; ext i
  simpa only [gVec, psDisp, partialSums_eq_listPS, permToMeander_upper_blocks,
    permToMeander_lower_blocks, permDisplacement_meanderToPerm] using
    (permToMeander_strong_ind (n - 1) j (by omega) hj _ hπ).2.2.2.2.2.2.2 i
/-- Injectivity of `permToMeander` (`f`) on `\Pi_{n - 1}^{\{-2, -1, j - 2\}}` for
`2 ≤ j ≤ n`. -/
theorem permToMeander_injective {n j : ℕ} (hj : 2 ≤ j) (hn : j ≤ n)
    {π₁ π₂ : Equiv.Perm (Fin (n - 1))}
    (h₁ : π₁ ∈ restrictedDispPerms {-2, -1, (j : ℤ) - 2} (n - 1))
    (h₂ : π₂ ∈ restrictedDispPerms {-2, -1, (j : ℤ) - 2} (n - 1))
    (heq : permToMeander hj hn π₁ h₁ = permToMeander hj hn π₂ h₂) : π₁ = π₂ := by
  have h1 := meanderToPerm_permToMeander hj hn h₁
    (permToMeander_mem_upperIndecompMeanders hj hn h₁)
  have h2 := meanderToPerm_permToMeander hj hn h₂
    (permToMeander_mem_upperIndecompMeanders hj hn h₂)
  simp only [heq] at h1; exact h1.symm.trans h2
/-- Verification of Example 6.8 (`lines 1479–1520`). -/
theorem example_6_8_verification :
    example65Meander ∈ upperIndecompMeanders {1, 4} 9 ∧
      gAux example65Meander 4 = [2, -1, -1, 2, -1, 2, -2, -1] ∧
      ∀ (hmem : example65Meander ∈ upperIndecompMeanders {1, 4} 9),
        meanderToPerm (by decide : 2 ≤ 4) (by decide : 4 ≤ 9) example65Meander hmem =
          example65Perm := by
  have hm := example_6_5_verification.1; have hf := example_6_5_verification.2.2 hm
  have hM : example65Meander ∈ upperIndecompMeanders {1, 4} 9 :=
    hf ▸ permToMeander_mem_upperIndecompMeanders (by decide) (by decide) hm
  have hinv : ∀ hmem : example65Meander ∈ upperIndecompMeanders {1, 4} 9,
      meanderToPerm (by decide : 2 ≤ 4) (by decide : 4 ≤ 9) example65Meander hmem =
        example65Perm := fun hmem ↦ by
    simpa [hf] using meanderToPerm_permToMeander (by decide : 2 ≤ 4) (by decide : 4 ≤ 9) hm
      (hf.symm ▸ hmem)
  exact ⟨hM, by rw [gAux_eq_displacementList_meanderToPerm (by decide) (by decide) hM, hinv hM,
    example_6_5_verification.2.1], hinv⟩
/-- Explicit equivalence (`Theorem 6.3`) between
`\bar{\mathcal{I}}_n^{\{1, j\}}` and `\Pi_{n - 1}^{\{-2, -1, j - 2\}}` for `2 ≤ j ≤ n`. -/
noncomputable def upperIndecompOneJEquivPerm {j n : ℕ} (hj : 2 ≤ j) (hn : j ≤ n) :
    {M : Meander n // M ∈ upperIndecompMeanders {1, j} n} ≃
      {π : Equiv.Perm (Fin (n - 1)) //
        π ∈ restrictedDispPerms {-2, -1, (j : ℤ) - 2} (n - 1)} where
  toFun M := ⟨meanderToPerm hj hn M.1 M.2, meanderToPerm_mem_restrictedDispPerms hj hn M.2⟩
  invFun π := ⟨permToMeander hj hn π.1 π.2, permToMeander_mem_upperIndecompMeanders hj hn π.2⟩
  left_inv M := Subtype.ext (permToMeander_meanderToPerm hj hn M.2
    (meanderToPerm_mem_restrictedDispPerms hj hn M.2))
  right_inv π := Subtype.ext (meanderToPerm_permToMeander hj hn π.2
    (permToMeander_mem_upperIndecompMeanders hj hn π.2))
/-- Cardinality equality from Theorem 6.3 for `2 ≤ j ≤ n`. -/
theorem card_upperIndecompMeanders_one_j {j n : ℕ} (hj : 2 ≤ j) (hn : j ≤ n) :
    (upperIndecompMeanders {1, j} n).card =
      (restrictedDispPerms {-2, -1, (j : ℤ) - 2} (n - 1)).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (upperIndecompOneJEquivPerm hj hn)
/-- Theorem 6.3: for `j ≥ 2` and `n > j`,
`\bar{\mathcal{I}}_n^{\{1, j\}}` is in explicit bijection with
`\Pi_{n - 1}^{\{-2, -1, j - 2\}}`. -/
theorem bijection_one_j_threeDisp {j n : ℕ} (hj : 2 ≤ j) (hn : j < n) :
    Nonempty ({M : Meander n // M ∈ upperIndecompMeanders {1, j} n} ≃
      {π : Equiv.Perm (Fin (n - 1)) //
        π ∈ restrictedDispPerms {-2, -1, (j : ℤ) - 2} (n - 1)}) ∧
      (upperIndecompMeanders {1, j} n).card =
        (restrictedDispPerms {-2, -1, (j : ℤ) - 2} (n - 1)).card :=
  ⟨⟨upperIndecompOneJEquivPerm hj hn.le⟩, card_upperIndecompMeanders_one_j hj hn.le⟩

/-! ### Displacement multiplicities and odd-displacement count (`Theorem 6.11` support) -/
private lemma foldl_fStep_counts {j : ℕ} (hj : 2 ≤ j) :
    ∀ (ds : List ℤ) (A B : List ℕ) (b : Bool), let r := ds.foldl (fStep j) (A, B, b)
      r.1.count 1 + r.2.1.count 1 = A.count 1 + B.count 1 + ds.count (-1) ∧
      r.1.count j + r.2.1.count j = A.count j + B.count j + ds.count ((j : ℤ) - 2)
  | [], _, _, _ => by simp
  | d :: ds, A, B, b => by
    have h1j : (1 : ℕ) ≠ j := by omega
    simp only [List.foldl_cons, fStep]
    by_cases hdj : d = (j : ℤ) - 2
    · cases b <;> simp [hdj, show (j : ℤ) - 2 ≠ -1 by omega, foldl_fStep_counts hj ds,
        List.count_append, h1j.symm] <;> omega
    · by_cases hd1 : d = -1
      · cases b <;> simp [hd1, show (-1 : ℤ) ≠ (j : ℤ) - 2 by omega, foldl_fStep_counts hj ds,
          List.count_append, h1j] <;> omega
      · simp [hdj, hd1, foldl_fStep_counts hj ds]
private lemma meanderToPerm_fAux_counts {n j : ℕ} (hj : 2 ≤ j) (hn : j ≤ n)
    {M : Meander n} (hM : M ∈ upperIndecompMeanders {1, j} n) :
    (displacementList (meanderToPerm hj hn M hM)).count (-1) + 2 =
      M.upper.blocks.count 1 + M.lower.blocks.count 1 ∧
    (displacementList (meanderToPerm hj hn M hM)).count ((j : ℤ) - 2) =
      M.upper.blocks.count j + M.lower.blocks.count j := by
  let π := meanderToPerm hj hn M hM; have hπ := meanderToPerm_mem_restrictedDispPerms hj hn hM
  have hf := permToMeander_meanderToPerm hj hn hM hπ
  have hu : M.upper.blocks = (fAux j (displacementList π).tail).1 := by
    rw [← permToMeander_upper_blocks hj hn π hπ, hf]
  have hl : M.lower.blocks = (fAux j (displacementList π).tail).2.1 := by
    rw [← permToMeander_lower_blocks hj hn π hπ, hf]
  have h1j : (1 : ℕ) ≠ j := by omega
  have hcnt := foldl_fStep_counts hj (displacementList π).tail [j] [1] true
  have h0 : (displacementList π)[0]'(by simp; omega) = (j : ℤ) - 2 := by
    simpa [getElem_displacementList] using
      permDisplacement_zero_eq_of_mem_threeDispSet (by omega : 1 ≤ n - 1) hπ
  have hcons : displacementList π = ((j : ℤ) - 2) :: (displacementList π).tail := by
    cases hl' : displacementList π with
    | nil => have := congr_arg List.length hl'; simp at this; omega
    | cons _ _ => simp only [hl', List.getElem_cons_zero] at h0; rw [h0]; rfl
  have hfin : ∀ st : List ℕ × List ℕ × Bool,
      (fFinalize st).1.count 1 + (fFinalize st).2.1.count 1 = st.1.count 1 + st.2.1.count 1 + 1 ∧
      (fFinalize st).1.count j + (fFinalize st).2.1.count j = st.1.count j + st.2.1.count j :=
    fun ⟨_, _, b⟩ ↦ by cases b <;> simp [fFinalize, List.count_append, h1j] <;> omega
  rw [show displacementList (meanderToPerm hj hn M hM) = _ from hcons, hu, hl, fAux,
    (hfin _).1, (hfin _).2, hcnt.1, hcnt.2, List.count_cons, List.count_cons]
  simp [show (((j : ℤ) - 2) == (-1 : ℤ)) = false by
    simp only [beq_eq_false_iff_ne, ne_eq]; omega, h1j, h1j.symm]
  constructor <;> omega
/-- Every block in `M.upper` and `M.lower` for `M ∈ upperIndecompMeanders {1, j} n` equals `1` or
`j`. -/
theorem upperIndecompOneJ_blocks_mem {n j : ℕ} {M : Meander n}
    (hM : M ∈ upperIndecompMeanders {1, j} n) :
    (∀ b ∈ M.upper.blocks, b = 1 ∨ b = j) ∧ (∀ b ∈ M.lower.blocks, b = 1 ∨ b = j) := by
  rw [mem_upperIndecompMeanders_iff, Meander.hasPartsIn_iff, hasPartsIn_iff, hasPartsIn_iff] at hM
  exact ⟨fun b hb ↦ by simpa using hM.2.1.1 b hb, fun b hb ↦ by simpa using hM.2.1.2 b hb⟩
/-- For `M ∈ \bar{\mathcal{I}}_n^{\{1, j\}}`, `#(-1)` in `d(g(M))` equals `count 1 - 2`. -/
theorem count_neg_one_displacementList_meanderToPerm {n j : ℕ} (hj : 2 ≤ j) (hn : j ≤ n)
    {M : Meander n} (hM : M ∈ upperIndecompMeanders {1, j} n) :
    (displacementList (meanderToPerm hj hn M hM)).count (-1) + 2 =
      M.upper.blocks.count 1 + M.lower.blocks.count 1 := (meanderToPerm_fAux_counts hj hn hM).1
/-- For `M ∈ \bar{\mathcal{I}}_n^{\{1, j\}}`, `#(j - 2)` in `d(g(M))` equals `count j`. -/
theorem count_jump_displacementList_meanderToPerm {n j : ℕ} (hj : 2 ≤ j) (hn : j ≤ n)
    {M : Meander n} (hM : M ∈ upperIndecompMeanders {1, j} n) :
    (displacementList (meanderToPerm hj hn M hM)).count ((j : ℤ) - 2) =
      M.upper.blocks.count j + M.lower.blocks.count j := (meanderToPerm_fAux_counts hj hn hM).2
private lemma countP_eq_of_mem_three {α : Type*} [BEq α] [LawfulBEq α]
    (p : α → Bool) {c a b : α} (hac : a ≠ c) (hbc : b ≠ c) (hab : a ≠ b)
    (hc : p c = false) (ha : p a = true) : ∀ L : List α, (∀ x ∈ L, x = c ∨ x = a ∨ x = b) →
    L.countP p = L.count a + if p b then L.count b else 0
  | [], _ => by simp
  | x :: xs, hL => by
    have ih := countP_eq_of_mem_three p hac hbc hab hc ha xs fun y hy ↦ hL y (by simp [hy])
    rcases hL x (by simp) with rfl | rfl | rfl <;>
      rw [List.countP_cons, List.count_cons, List.count_cons]
    · simp [hc, hac.symm, hbc.symm, ih]
    · simp [ha, hab, ih]; omega
    · simp only [ih, hab.symm, beq_self_eq_true, beq_iff_eq, ↓reduceIte]; split_ifs <;> omega
/-- Exact multiplicity identity for `oddDisplacementCount (meanderToPerm hj hn M hM)`
(`Theorem 6.11` helper). -/
theorem oddDisplacementCount_meanderToPerm_add_two {n j : ℕ} (hj : 2 ≤ j) (hn : j ≤ n)
    {M : Meander n} (hM : M ∈ upperIndecompMeanders {1, j} n) :
    oddDisplacementCount (meanderToPerm hj hn M hM) + 2 =
      M.upper.blocks.countP (fun b ↦ decide (Odd b)) +
        M.lower.blocks.countP (fun b ↦ decide (Odd b)) := by
  let π := meanderToPerm hj hn M hM
  have hmem_d : ∀ d ∈ displacementList π, d = -2 ∨ d = -1 ∨ d = (j : ℤ) - 2 := fun d hd ↦ by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using
      (mem_restrictedDispPerms_iff_displacementList.mp
        (meanderToPerm_mem_restrictedDispPerms hj hn hM)) d hd
  have hblocks := upperIndecompOneJ_blocks_mem hM
  have hdec_d := countP_eq_of_mem_three (fun d : ℤ ↦ decide (Odd d)) (c := -2) (a := -1)
    (b := (j : ℤ) - 2) (by omega) (by omega) (by omega) (by decide) (by decide)
    (displacementList π) hmem_d
  have hdec_comp : ∀ L : List ℕ, (∀ b ∈ L, b = 1 ∨ b = j) →
      L.countP (fun b ↦ decide (Odd b)) = L.count 1 + if decide (Odd j) then L.count j else 0 :=
    fun L hL ↦ countP_eq_of_mem_three (fun b : ℕ ↦ decide (Odd b)) (c := 0) (a := 1) (b := j)
      (by omega) (by omega) (by omega) (by decide) (by decide) L fun b hb ↦ Or.inr (hL b hb)
  have hodd_eq : decide (Odd ((j : ℤ) - 2)) = decide (Odd j) := by
    rw [decide_eq_decide]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.toNat + 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨(k : ℤ) - 1, by omega⟩⟩
  rw [show meanderToPerm hj hn M hM = π from rfl, show oddDisplacementCount π = _ from hdec_d,
    hdec_comp M.upper.blocks hblocks.1, hdec_comp M.lower.blocks hblocks.2, hodd_eq]
  have h1 := count_neg_one_displacementList_meanderToPerm hj hn hM
  have hjc := count_jump_displacementList_meanderToPerm hj hn hM
  change (displacementList π).count (-1) + 2 = _ at h1
  change (displacementList π).count ((j : ℤ) - 2) = _ at hjc
  by_cases hodd : decide (Odd j) = true <;> simp [hodd] <;> omega

end Papers.arxiv_2512_05890
end
