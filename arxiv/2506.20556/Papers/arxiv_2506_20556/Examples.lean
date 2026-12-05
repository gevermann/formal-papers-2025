module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Philipp Heering,
"On the Erdős-Ko-Rado problem of flags with type {1, n-3} of finite sets",
arXiv:2506.20556 (v1), https://arxiv.org/abs/2506.20556v1.
Original paper copyright (c) 2025 Philipp Heering, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2506_20556.Defs

/-!
# Extremal Independent Flag Families and Exact Cardinalities

Explicit families of pairwise non-opposite 2-flags on `Fin n` (modeling `[n] = {1, ..., n}` with
0-indexed elements `{0, ..., n - 1}`), their upper and lower candidate weights, and exact binomial
cardinality evaluations for Philipp Heering, arXiv:2506.20556v1:

1. **Metsch's extremal flag families** (`TwoFlag.metschExample`): for `n, a, b, i : ℕ`,
   the family `ℱ_i(n, a, b)` of 2-flags `(A, B)` satisfying either `[0, i) ⊆ B ⊆ [0, n - 1)` or
   `min(A) < i ∧ [0, min(A)] ⊆ B`, together with its `i = 0` star characterization and independence
   in `twoFlagGraph (Fin n) a b` when `a + b < n` and `n < 2 * b`.
2. **Upper and lower weight behavior**: every active `b`-subset in `ℱ_0(n, a, b)` has full upper
   weight `b.choose a`, whereas for `1 ≤ i ≤ 2 * b - n` some active `b`-subset in `ℱ_i(n, a, b)`
   has upper weight strictly below `b.choose a`; every `a`-subset has lower weight strictly below
   `(n - a).choose (b - a)` in `ℱ_0(n, a, b)`, whereas `{0}` attains full lower weight
   `(n - 1).choose (b - 1)` in `ℱ_i(n, 1, b)` for `1 ≤ i`.
3. **Exact cardinalities and independence lower bounds**: exact fiber-sum cardinality formula for
   `ℱ_i(n, 1, b)`, hockey-stick evaluations yielding `#ℱ_{n-9}(n, 1, n - 3) = n.choose 4 + 42` for
   `9 ≤ n`, `#ℱ_{n-10}(n, 1, n - 3) = n.choose 4 + 42` and `ℱ_{n-9} ≠ ℱ_{n-10}` for `10 ≤ n`,
   `#ℱ_0(n, 1, n - 3) = (n - 1).choose 2 * (n - 3)` (`< n.choose 4 + 42` for `11 ≤ n`), and
   `#ℱ_{n-5}(n, 1, n - 2) = n.choose 3 + 2` for `5 ≤ n`, together with the resulting lower bounds
   on `SimpleGraph.indepNum`.

## Main declarations

- **Construction & independence**: `TwoFlag.metschExample`,
  `TwoFlag.metschExample_def`, `TwoFlag.mem_metschExample`,
  `TwoFlag.mem_metschExample_iff_min'`, `TwoFlag.metschExample_zero`,
  `TwoFlag.metschExample_zero_of_one_le`, `TwoFlag.isIndepSet_metschExample`.
- **Candidate weights**: `TwoFlag.upperWeight_metschExample_zero_eq`,
  `TwoFlag.exists_mem_metschExample_upperWeight_lt`,
  `TwoFlag.lowerWeight_metschExample_zero_lt`,
  `TwoFlag.lowerWeight_metschExample_singleton_zero_eq`,
  `TwoFlag.lowerWeight_metschExample_sub_three_singleton_zero_eq`.
- **Cardinalities & `indepNum` bounds**: `TwoFlag.card_metschExample_one`,
  `TwoFlag.card_metschExample_one_sub_three_zero`,
  `TwoFlag.card_metschExample_one_sub_three_zero_lt`,
  `TwoFlag.card_metschExample_sub_nine`,
  `TwoFlag.le_indepNum_twoFlagGraph_one_sub_three`,
  `TwoFlag.card_metschExample_sub_ten`,
  `TwoFlag.metschExample_sub_nine_ne_sub_ten`,
  `TwoFlag.card_metschExample_one_sub_two_sub_five`,
  `TwoFlag.le_indepNum_twoFlagGraph_one_sub_two`.

## Source correspondence

Corresponds to `EKR_flags_1,n-3_Heering.tex` (arXiv:2506.20556v1):
- Section 3, Example 3.1 (lines 393–400): `TwoFlag.metschExample`,
  `TwoFlag.mem_metschExample_iff_min'`, `TwoFlag.metschExample_zero`,
  `TwoFlag.metschExample_zero_of_one_le`, and `TwoFlag.isIndepSet_metschExample`.
- Section 3, `\label{R: weight of examples}` (Remark 3.2, lines 403–407):
  `TwoFlag.upperWeight_metschExample_zero_eq`,
  `TwoFlag.exists_mem_metschExample_upperWeight_lt`,
  `TwoFlag.lowerWeight_metschExample_zero_lt`,
  `TwoFlag.lowerWeight_metschExample_singleton_zero_eq`, and
  `TwoFlag.lowerWeight_metschExample_sub_three_singleton_zero_eq` (left-shiftedness of
  `metschExample n a b 0` is proved once the shifting operator is introduced).
- Section 3, `\label{E: example s=3}` (Remark 3.3, lines 413–417) and Section 1,
  `\label{T: metsch 1,n-2}` (Theorem 1.2, lines 145–147, extremal witness):
  `TwoFlag.card_metschExample_one`, `TwoFlag.card_metschExample_sub_nine`,
  `TwoFlag.le_indepNum_twoFlagGraph_one_sub_three`,
  `TwoFlag.card_metschExample_sub_ten`, `TwoFlag.metschExample_sub_nine_ne_sub_ten`,
  `TwoFlag.card_metschExample_one_sub_two_sub_five`, and
  `TwoFlag.le_indepNum_twoFlagGraph_one_sub_two`.
- Section 4, line 455: `TwoFlag.card_metschExample_one_sub_three_zero` and
  `TwoFlag.card_metschExample_one_sub_three_zero_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_20556

open Finset Function SimpleGraph

open Finset Function SimpleGraph

namespace TwoFlag

/-! ### 1. Metsch's Independent Flag Family -/

section MetschExample

/-- Metsch's family `ℱ_i(n, a, b)` of 2-flags `(A, B)` on `Fin n` satisfying either
`{x | x.val < i} ⊆ B ⊆ {x | x.val + 1 < n}` or `min(A) < i` with `{y | y ≤ min(A)} ⊆ B`. -/
def metschExample (n a b i : ℕ) : Finset (TwoFlag (Fin n) a b) :=
  Finset.univ.filter fun f ↦
    ((∀ x : Fin n, x.val < i → x ∈ f.upper) ∧ (∀ x ∈ f.upper, x.val + 1 < n)) ∨
      (∃ m ∈ f.lower, (∀ x ∈ f.lower, m ≤ x) ∧ m.val < i ∧
        ∀ y : Fin n, y ≤ m → y ∈ f.upper)

/-- Definitional unfolding of `TwoFlag.metschExample`. -/
theorem metschExample_def (n a b i : ℕ) :
    metschExample n a b i =
      Finset.univ.filter fun f ↦
        ((∀ x : Fin n, x.val < i → x ∈ f.upper) ∧ (∀ x ∈ f.upper, x.val + 1 < n)) ∨
          (∃ m ∈ f.lower, (∀ x ∈ f.lower, m ≤ x) ∧ m.val < i ∧
            ∀ y : Fin n, y ≤ m → y ∈ f.upper) := rfl

@[simp, grind =] theorem mem_metschExample {n a b i : ℕ} (f : TwoFlag (Fin n) a b) :
    f ∈ metschExample n a b i ↔
      ((∀ x : Fin n, x.val < i → x ∈ f.upper) ∧ (∀ x ∈ f.upper, x.val + 1 < n)) ∨
        (∃ m ∈ f.lower, (∀ x ∈ f.lower, m ≤ x) ∧ m.val < i ∧
          ∀ y : Fin n, y ≤ m → y ∈ f.upper) := by
  simp [metschExample_def]

/-- Membership criterion for `metschExample` when `f.lower` is nonempty, expressing the second
clause directly in terms of `f.lower.min' hA`. -/
theorem mem_metschExample_iff_min' {n a b i : ℕ} {f : TwoFlag (Fin n) a b}
    (hA : f.lower.Nonempty) :
    f ∈ metschExample n a b i ↔
      ((∀ x : Fin n, x.val < i → x ∈ f.upper) ∧ (∀ x ∈ f.upper, x.val + 1 < n)) ∨
        ((f.lower.min' hA).val < i ∧ ∀ y : Fin n, y ≤ f.lower.min' hA → y ∈ f.upper) := by
  rw [mem_metschExample]
  refine or_congr Iff.rfl ⟨?_, fun ⟨hlt, hsub⟩ ↦
    ⟨f.lower.min' hA, Finset.min'_mem _ hA, fun x hx ↦ Finset.min'_le _ x hx, hlt, hsub⟩⟩
  rintro ⟨m, hm, hle, hlt, hsub⟩
  have hm_eq : m = f.lower.min' hA :=
    le_antisymm (hle _ (Finset.min'_mem _ hA)) (Finset.min'_le _ m hm)
  exact hm_eq ▸ ⟨hlt, hsub⟩

/-- At `i = 0`, `metschExample n a b 0` consists of all 2-flags whose upper set avoids the top
coordinate `n - 1` (formulated uniformly via `x.val + 1 < n`). -/
theorem metschExample_zero (n a b : ℕ) :
    metschExample n a b 0 = Finset.univ.filter fun f ↦ ∀ x ∈ f.upper, x.val + 1 < n := by
  ext f
  simp [metschExample_def]

/-- When `1 ≤ n`, `metschExample n a b 0` is the family of all 2-flags `(A, B)` on `Fin n` with
`⟨n - 1, _⟩ ∉ B`. -/
theorem metschExample_zero_of_one_le {n : ℕ} (hn : 1 ≤ n) (a b : ℕ) :
    metschExample n a b 0 =
      Finset.univ.filter fun f ↦ (⟨n - 1, by omega⟩ : Fin n) ∉ f.upper := by
  rw [metschExample_zero]
  refine Finset.filter_congr fun f _ ↦ ⟨fun h hmem ↦ ?_, fun h x hx ↦ ?_⟩
  · have hlt := h ⟨n - 1, by omega⟩ hmem
    dsimp only at hlt; omega
  · by_contra hge
    have heq : x = ⟨n - 1, by omega⟩ := by ext; dsimp; omega
    exact h (heq ▸ hx)

/-- Under `a + b < n` and `n < 2 * b`, `metschExample n a b i` is an independent set in the 2-flag
opposition graph `twoFlagGraph (Fin n) a b` for every `i : ℕ`. -/
theorem isIndepSet_metschExample {n a b : ℕ} (habn : a + b < n) (hb : n < 2 * b) (i : ℕ) :
    (twoFlagGraph (Fin n) a b).IsIndepSet (metschExample n a b i : Set (TwoFlag (Fin n) a b)) := by
  intro f₁ hf₁ f₂ hf₂ _ hadj
  have habn' : a + b < Fintype.card (Fin n) := by simpa using habn
  have hb' : Fintype.card (Fin n) < 2 * b := by simpa using hb
  obtain ⟨hu, hd₁, hd₂⟩ := (twoFlagGraph_adj_iff_of_standing habn' hb' f₁ f₂).mp hadj
  rcases (mem_metschExample f₁).mp hf₁ with ⟨h₁lo, h₁hi⟩ | ⟨m₁, hm₁, _, hm₁lt, hm₁sub⟩ <;>
    rcases (mem_metschExample f₂).mp hf₂ with ⟨h₂lo, h₂hi⟩ | ⟨m₂, hm₂, _, hm₂lt, hm₂sub⟩
  · have hz : (⟨n - 1, by omega⟩ : Fin n) ∈ f₁.upper ∪ f₂.upper := hu ▸ Finset.mem_univ _
    rcases Finset.mem_union.mp hz with hz₁ | hz₂
    · have hlt := h₁hi _ hz₁; dsimp only at hlt; omega
    · have hlt := h₂hi _ hz₂; dsimp only at hlt; omega
  · exact Finset.disjoint_left.mp hd₂ hm₂ (h₁lo m₂ hm₂lt)
  · exact Finset.disjoint_left.mp hd₁ hm₁ (h₂lo m₁ hm₁lt)
  · rcases le_total m₁ m₂ with hle | hle
    · exact Finset.disjoint_left.mp hd₁ hm₁ (hm₂sub m₁ hle)
    · exact Finset.disjoint_left.mp hd₂ hm₂ (hm₁sub m₂ hle)

end MetschExample

/-! ### 2. Candidate Weights of `metschExample` -/

section MetschWeights

private lemma card_filter_val_Ico {n l r : ℕ} (hr : r ≤ n) :
    #(Finset.univ.filter fun y : Fin n ↦ l ≤ y.val ∧ y.val < r) = r - l := by
  let emb : Fin (r - l) ↪ Fin n :=
    ⟨fun j ↦ ⟨l + j.val, by omega⟩, fun j₁ j₂ h ↦ Fin.ext <| by
      have hv := congrArg Fin.val h; change l + j₁.val = l + j₂.val at hv; omega⟩
  have heq : (Finset.univ.filter fun y : Fin n ↦ l ≤ y.val ∧ y.val < r) =
      (Finset.univ : Finset (Fin (r - l))).map emb := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    exact ⟨fun ⟨hl, hlt⟩ ↦
        ⟨⟨y.val - l, by omega⟩, Fin.ext (by change l + (y.val - l) = y.val; omega)⟩,
      by rintro ⟨j, rfl⟩; change l ≤ l + j.val ∧ l + j.val < r; omega⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Every upper set `f.upper` occurring in `metschExample n a b 0` attains the maximum possible
upper weight `b.choose a`. -/
theorem upperWeight_metschExample_zero_eq {n a b : ℕ} {f : TwoFlag (Fin n) a b}
    (hf : f ∈ metschExample n a b 0) :
    upperWeight (metschExample n a b 0) f.upper = b.choose a := by
  rw [metschExample_zero, Finset.mem_filter] at hf
  rw [upperWeight_eq_choose_iff (metschExample n a b 0) f.card_upper]
  intro g hg
  rw [metschExample_zero, Finset.mem_filter]
  exact ⟨Finset.mem_univ g, hg ▸ hf.2⟩

/-- When `1 ≤ a`, `a + b < n`, `n < 2 * b`, and `1 ≤ i ≤ 2 * b - n`, there exists a 2-flag
`f ∈ metschExample n a b i` whose upper set has upper weight strictly smaller than `b.choose a`. -/
theorem exists_mem_metschExample_upperWeight_lt {n a b i : ℕ} (ha : 1 ≤ a) (habn : a + b < n)
    (hb : n < 2 * b) (hi0 : 1 ≤ i) (hi : i ≤ 2 * b - n) :
    ∃ f ∈ metschExample n a b i,
      upperWeight (metschExample n a b i) f.upper < b.choose a := by
  have hiab : i + a + 1 ≤ b := by omega
  let B₀ : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ 0 ≤ x.val ∧ x.val < b - 1
  let last : Fin n := ⟨n - 1, by omega⟩
  have hlast_notMem : last ∉ B₀ := by
    simp only [B₀, last, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  let B : Finset (Fin n) := insert last B₀
  have hB_card : B.card = b := by
    rw [Finset.card_insert_of_notMem hlast_notMem, card_filter_val_Ico (by omega)]; omega
  let A₁ : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ 0 ≤ x.val ∧ x.val < a
  have hA₁_card : A₁.card = a := by rw [card_filter_val_Ico (by omega)]; omega
  have hA₁_sub : A₁ ⊆ B := fun x hx ↦ by
    simp only [A₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩)
  let f : TwoFlag (Fin n) a b := ⟨A₁, B, hA₁_card, hB_card, hA₁_sub⟩
  have hf_mem : f ∈ metschExample n a b i := by
    rw [mem_metschExample]
    refine Or.inr ⟨⟨0, by omega⟩, ?_, fun x _ ↦ Nat.zero_le x.val, hi0, fun y hy ↦ ?_⟩
    · simp only [f, A₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · have hy0 : y.val = 0 := Nat.eq_zero_of_le_zero hy
      exact hA₁_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega⟩)
  let A₂ : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ i ≤ x.val ∧ x.val < i + a
  have hA₂_card : A₂.card = a := by rw [card_filter_val_Ico (by omega)]; omega
  have hA₂_sub : A₂ ⊆ B := fun x hx ↦ by
    simp only [A₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩)
  let g : TwoFlag (Fin n) a b := ⟨A₂, B, hA₂_card, hB_card, hA₂_sub⟩
  have hg_notMem : g ∉ metschExample n a b i := by
    rw [mem_metschExample]
    rintro (⟨_, hhi⟩ | ⟨m, hm, _, hmlt, _⟩)
    · have hlt := hhi last (Finset.mem_insert_self last B₀)
      simp only [last] at hlt; omega
    · simp only [g, A₂, Finset.mem_filter, Finset.mem_univ, true_and] at hm; omega
  refine ⟨f, hf_mem, lt_of_le_of_ne (upperWeight_le_choose _ _) fun heq ↦ hg_notMem ?_⟩
  exact (upperWeight_eq_choose_iff (metschExample n a b i) hB_card).mp heq g rfl

/-- When `a < b` and `a + b < n`, every `a`-element subset `A` of `Fin n` has lower weight strictly
smaller than `(n - a).choose (b - a)` in `metschExample n a b 0`. -/
theorem lowerWeight_metschExample_zero_lt {n a b : ℕ} (hab : a < b) (habn : a + b < n)
    {A : Finset (Fin n)} (hA : A.card = a) :
    lowerWeight (metschExample n a b 0) A < (n - a).choose (b - a) := by
  have hle : lowerWeight (metschExample n a b 0) A ≤ (n - a).choose (b - a) := by
    simpa using lowerWeight_le_choose hab.le (metschExample n a b 0) A
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hall : ∀ f : TwoFlag (Fin n) a b, f.lower = A → f ∈ metschExample n a b 0 := by
    rw [← lowerWeight_eq_choose_iff (metschExample n a b 0) hA hab.le]
    simpa using heq
  let last : Fin n := ⟨n - 1, by omega⟩
  have hcard_ins : (insert last A).card ≤ b := by
    have := Finset.card_insert_le last A; omega
  obtain ⟨B, hsubB, hB_card⟩ :=
    Finset.exists_superset_card_eq hcard_ins (by simp; omega)
  let f : TwoFlag (Fin n) a b :=
    ⟨A, B, hA, hB_card, (Finset.subset_insert last A).trans hsubB⟩
  have hf := hall f rfl
  rw [metschExample_zero_of_one_le (by omega), Finset.mem_filter] at hf
  exact hf.2 (hsubB (Finset.mem_insert_self last A))

/-- When `1 ≤ b ≤ n` and `1 ≤ i`, the singleton `{0}` attains the maximum lower weight
`(n - 1).choose (b - 1)` in `metschExample n 1 b i`. -/
theorem lowerWeight_metschExample_singleton_zero_eq {n b i : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n)
    (hi : 1 ≤ i) :
    lowerWeight (metschExample n 1 b i) {⟨0, by omega⟩} = (n - 1).choose (b - 1) := by
  let z : Fin n := ⟨0, by omega⟩
  have hiff := lowerWeight_eq_choose_iff (metschExample n 1 b i) (Finset.card_singleton z) hb1
  rw [Fintype.card_fin] at hiff
  refine hiff.mpr fun f hf ↦ (mem_metschExample f).mpr <| Or.inr ⟨z, ?_, ?_, hi, ?_⟩
  · rw [hf]; exact Finset.mem_singleton_self z
  · intro x _; exact Nat.zero_le x.val
  · intro y hy
    have hyz : y = z := by ext; exact Nat.eq_zero_of_le_zero hy
    exact hyz ▸ f.lower_subset_upper (hf ▸ Finset.mem_singleton_self z)

/-- Specialization of `lowerWeight_metschExample_singleton_zero_eq` to `(a, b) = (1, n - 3)`: when
`4 ≤ n` and `1 ≤ i`, the singleton `{0}` has lower weight `(n - 1).choose 3` in
`metschExample n 1 (n - 3) i`. -/
theorem lowerWeight_metschExample_sub_three_singleton_zero_eq {n i : ℕ} (hn : 4 ≤ n)
    (hi : 1 ≤ i) :
    lowerWeight (metschExample n 1 (n - 3) i) {⟨0, by omega⟩} = (n - 1).choose 3 := by
  rw [lowerWeight_metschExample_singleton_zero_eq (by omega) (by omega) hi]
  have hsymm := Nat.choose_symm (by omega : 3 ≤ n - 1)
  have heq : n - 3 - 1 = n - 1 - 3 := by omega
  rw [heq, hsymm]

end MetschWeights

/-! ### 3. Exact Cardinality Formulas and Independence Lower Bounds -/

section MetschCardinalities

private lemma card_powersetCard_filter_subset {α : Type*} [DecidableEq α] {S L R : Finset α}
    {k : ℕ} (hdisj : Disjoint L R) (hLR : L ∪ R ⊆ S) (hLk : L.card ≤ k) :
    #((S.powersetCard k).filter fun C ↦ L ⊆ C ∧ C ⊆ L ∪ R) = R.card.choose (k - L.card) := by
  let e : {C // C ∈ (S.powersetCard k).filter fun C ↦ L ⊆ C ∧ C ⊆ L ∪ R} ≃
      R.powersetCard (k - L.card) :=
    { toFun := fun C ↦ ⟨C.1 \ L, by
        obtain ⟨hCpow, hLC, hCLR⟩ := Finset.mem_filter.mp C.2
        obtain ⟨_, hcardC⟩ := Finset.mem_powersetCard.mp hCpow
        refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩
        · obtain ⟨hxC, hxL⟩ := Finset.mem_sdiff.mp hx
          exact (Finset.mem_union.mp (hCLR hxC)).resolve_left hxL
        · rw [Finset.card_sdiff_of_subset hLC, hcardC]⟩
      invFun := fun D ↦
        have hDR : D.1 ⊆ R := (Finset.mem_powersetCard.mp D.2).1
        have hdLD : Disjoint L D.1 := hdisj.mono_right hDR
        ⟨L ∪ D.1, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr
            ⟨(Finset.union_subset_union Subset.rfl hDR).trans hLR, by
              rw [Finset.card_union_of_disjoint hdLD, (Finset.mem_powersetCard.mp D.2).2]; omega⟩,
            Finset.subset_union_left, Finset.union_subset_union Subset.rfl hDR⟩⟩
      left_inv := fun C ↦ Subtype.ext <| Finset.union_sdiff_of_subset (Finset.mem_filter.mp C.2).2.1
      right_inv := fun D ↦ Subtype.ext <| Finset.union_sdiff_cancel_left
        (hdisj.mono_right (Finset.mem_powersetCard.mp D.2).1) }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard]

private lemma lowerWeight_eq_choose_of_fiber_iff {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ}
    (hb1 : 1 ≤ b) (ℱ : Finset (TwoFlag V 1 b)) (x : V) {L R : Finset V}
    (hdisj : Disjoint L R) (hLR : L ∪ R ⊆ Finset.univ \ {x}) (hLk : L.card ≤ b - 1)
    (hiff : ∀ C : (Finset.univ \ {x}).powersetCard (b - 1),
      ((lowerFiberEquiv (Finset.card_singleton x) hb1).symm C).1 ∈ ℱ ↔
        L ⊆ C.1 ∧ C.1 ⊆ L ∪ R) :
    lowerWeight ℱ {x} = R.card.choose (b - 1 - L.card) := by
  let e₀ := lowerFiberEquiv (V := V) (A := {x}) (b := b) (Finset.card_singleton x) hb1
  let hbij : {f : TwoFlag V 1 b // f ∈ ℱ.filter (·.lower = {x})} ≃
      {C // C ∈ ((Finset.univ \ {x}).powersetCard (b - 1)).filter fun C ↦ L ⊆ C ∧ C ⊆ L ∪ R} :=
    { toFun := fun f ↦
        let hf := Finset.mem_filter.mp f.2
        let C := e₀ ⟨f.1, hf.2⟩
        ⟨C.1, Finset.mem_filter.mpr ⟨C.2, (hiff C).mp (by simpa [C, e₀] using hf.1)⟩⟩
      invFun := fun C ↦
        let hC := Finset.mem_filter.mp C.2
        let f := e₀.symm ⟨C.1, hC.1⟩
        ⟨f.1, Finset.mem_filter.mpr ⟨(hiff ⟨C.1, hC.1⟩).mpr hC.2, f.2⟩⟩
      left_inv := fun f ↦ Subtype.ext <| by simp
      right_inv := fun C ↦ Subtype.ext <| by simp }
  rw [lowerWeight_def, ← Fintype.card_coe, Fintype.card_congr hbij, Fintype.card_coe,
    card_powersetCard_filter_subset hdisj hLR hLk]

private lemma sum_lowerWeight_singleton {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ}
    (ℱ : Finset (TwoFlag V 1 b)) :
    ∑ x : V, lowerWeight ℱ {x} = #ℱ := by
  simp_rw [lowerWeight_def]
  rw [← Finset.card_biUnion]
  · congr 1
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨by rintro ⟨_, hf, _⟩; exact hf, fun hf ↦ ?_⟩
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp f.card_lower
    exact ⟨x, hf, hx⟩
  · intro x _ y _ hxy
    refine Finset.disjoint_left.mpr fun f hfx hfy ↦ hxy <| Finset.singleton_injective ?_
    exact (Finset.mem_filter.mp hfx).2.symm.trans (Finset.mem_filter.mp hfy).2

private lemma lowerWeight_metschExample_of_lt {n b i : ℕ} (hb1 : 1 ≤ b)
    (hi : i ≤ b) {x : Fin n} (hx : x.val < i) :
    lowerWeight (metschExample n 1 b i) {x} = (n - 1 - x.val).choose (b - 1 - x.val) := by
  let L : Finset (Fin n) := Finset.univ.filter fun y : Fin n ↦ 0 ≤ y.val ∧ y.val < x.val
  let R : Finset (Fin n) := Finset.univ.filter fun y : Fin n ↦ x.val + 1 ≤ y.val ∧ y.val < n
  have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun y hyL hyR ↦ by
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hyL hyR; omega
  have hLRS : L ∪ R = Finset.univ \ {x} := by
    ext y
    simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  have hL_card : L.card = x.val := by rw [card_filter_val_Ico (by omega)]; omega
  have hR_card : R.card = n - 1 - x.val := by rw [card_filter_val_Ico le_rfl]; omega
  rw [lowerWeight_eq_choose_of_fiber_iff hb1 (metschExample n 1 b i) x hdisj (hLRS ▸ Subset.rfl)
    (by omega), hL_card, hR_card]
  intro C
  have hlow : ((lowerFiberEquiv (Finset.card_singleton x) hb1).symm C).1.lower = {x} :=
    ((lowerFiberEquiv (Finset.card_singleton x) hb1).symm C).2
  have hupp : ((lowerFiberEquiv (Finset.card_singleton x) hb1).symm C).1.upper = {x} ∪ C.1 :=
    lowerFiberEquiv_symm_apply_upper _ _ C
  have hCS : C.1 ⊆ Finset.univ \ {x} := (Finset.mem_powersetCard.mp C.2).1
  rw [mem_metschExample, hlow, hupp, hLRS]
  refine ⟨?_, fun ⟨hLC, _⟩ ↦ Or.inr ⟨x, Finset.mem_singleton_self x,
    fun z hz ↦ (Finset.mem_singleton.mp hz).symm.le, hx, fun y hy ↦ ?_⟩⟩
  · rintro (⟨hlo, _⟩ | ⟨m, hm, _, _, hsub⟩)
    · refine ⟨fun y hyL ↦ ?_, hCS⟩
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hyL
      exact (Finset.mem_union.mp (hlo y (by omega))).resolve_left fun hyx ↦ by
        rw [Finset.mem_singleton] at hyx; subst hyx; omega
    · rw [Finset.mem_singleton.mp hm] at hsub
      refine ⟨fun y hyL ↦ ?_, hCS⟩
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hyL
      exact (Finset.mem_union.mp (hsub y (Fin.le_def.mpr hyL.2.le))).resolve_left fun hyx ↦ by
        rw [Finset.mem_singleton] at hyx; subst hyx; omega
  · rcases eq_or_lt_of_le (Fin.le_def.mp hy) with heq | hlt
    · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr (Fin.ext heq))
    · exact Finset.mem_union_right _ (hLC (Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega⟩))

private lemma lowerWeight_metschExample_of_ge {n b i : ℕ} (hb1 : 1 ≤ b) (hbn : b < n)
    (hib : i < b) {x : Fin n} (hxi : i ≤ x.val) (hxn : x.val + 1 < n) :
    lowerWeight (metschExample n 1 b i) {x} = (n - 2 - i).choose (b - 1 - i) := by
  let L : Finset (Fin n) := Finset.univ.filter fun y : Fin n ↦ 0 ≤ y.val ∧ y.val < i
  let M : Finset (Fin n) := Finset.univ.filter fun y : Fin n ↦ i ≤ y.val ∧ y.val < n - 1
  let R : Finset (Fin n) := M.erase x
  have hxM : x ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩
  have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun y hyL hyR ↦ by
    have hyM := Finset.mem_of_mem_erase hyR
    simp only [L, M, Finset.mem_filter, Finset.mem_univ, true_and] at hyL hyM; omega
  have hLRS : L ∪ R ⊆ Finset.univ \ {x} := by
    intro y hy
    rw [Finset.mem_sdiff, Finset.mem_singleton]
    refine ⟨Finset.mem_univ y, fun hyx ↦ ?_⟩
    subst hyx
    rcases Finset.mem_union.mp hy with hxL | hxR
    · simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hxL; omega
    · exact Finset.notMem_erase y M hxR
  have hL_card : L.card = i := by rw [card_filter_val_Ico (by omega)]; omega
  have hR_card : R.card = n - 2 - i := by
    rw [Finset.card_erase_of_mem hxM, card_filter_val_Ico (by omega)]; omega
  rw [lowerWeight_eq_choose_of_fiber_iff hb1 (metschExample n 1 b i) x hdisj hLRS (by omega),
    hL_card, hR_card]
  intro C
  have hlow : ((lowerFiberEquiv (Finset.card_singleton x) hb1).symm C).1.lower = {x} :=
    ((lowerFiberEquiv (Finset.card_singleton x) hb1).symm C).2
  have hupp : ((lowerFiberEquiv (Finset.card_singleton x) hb1).symm C).1.upper = {x} ∪ C.1 :=
    lowerFiberEquiv_symm_apply_upper _ _ C
  have hxC : x ∉ C.1 := fun hxC ↦
    (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp C.2).1 hxC)).2 (Finset.mem_singleton_self x)
  rw [mem_metschExample, hlow, hupp]
  constructor
  · rintro (⟨hlo, hhi⟩ | ⟨m, hm, _, hmlt, _⟩)
    · refine ⟨fun y hyL ↦ ?_, fun y hyC ↦ ?_⟩
      · simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hyL
        exact (Finset.mem_union.mp (hlo y hyL.2)).resolve_left fun hyx ↦ by
          rw [Finset.mem_singleton] at hyx; subst hyx; omega
      · have hylt := hhi y (Finset.mem_union_right _ hyC)
        by_cases hyi : y.val < i
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega⟩)
        · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun hyx ↦ hxC (hyx ▸ hyC), ?_⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega⟩
    · rw [Finset.mem_singleton.mp hm] at hmlt; omega
  · rintro ⟨hLC, hCLR⟩
    refine Or.inl ⟨fun y hyi ↦ Finset.mem_union_right _
      (hLC (Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega⟩)), fun y hyU ↦ ?_⟩
    rcases Finset.mem_union.mp hyU with hyx | hyC
    · rw [Finset.mem_singleton.mp hyx]; exact hxn
    · rcases Finset.mem_union.mp (hCLR hyC) with hyL | hyR
      · simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hyL; omega
      · have hyM := Finset.mem_of_mem_erase hyR
        simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hyM; omega

private lemma lowerWeight_metschExample_eq_zero_of_ge {n b i : ℕ} {x : Fin n}
    (hxi : i ≤ x.val) (hhyp : b ≤ i ∨ ¬ x.val + 1 < n) :
    lowerWeight (metschExample n 1 b i) {x} = 0 := by
  rw [lowerWeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f hf hlow
  rcases (mem_metschExample f).mp hf with ⟨hlo, hhi⟩ | ⟨m, hm, _, hmlt, _⟩
  · rcases hhyp with hbi | hlast
    · have hsub : (Finset.univ.filter fun y : Fin n ↦ 0 ≤ y.val ∧ y.val < i) ⊆ f.upper :=
        fun y hy ↦ hlo y (Finset.mem_filter.mp hy).2.2
      have hxnot : x ∉ (Finset.univ.filter fun y : Fin n ↦ 0 ≤ y.val ∧ y.val < i) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hins : insert x (Finset.univ.filter fun y : Fin n ↦ 0 ≤ y.val ∧ y.val < i) ⊆ f.upper :=
        Finset.insert_subset (f.lower_subset_upper (hlow ▸ Finset.mem_singleton_self x)) hsub
      have hle := Finset.card_le_card hins
      rw [Finset.card_insert_of_notMem hxnot, card_filter_val_Ico (by omega), f.card_upper] at hle
      omega
    · exact hlast (hhi x (f.lower_subset_upper (hlow ▸ Finset.mem_singleton_self x)))
  · rw [hlow] at hm; rw [Finset.mem_singleton.mp hm] at hmlt; omega

/-- Exact cardinality of `metschExample n 1 b i` for `1 ≤ b`, `b < n`, and `i ≤ b`. -/
theorem card_metschExample_one {n b i : ℕ} (hb1 : 1 ≤ b) (hbn : b < n) (hi : i ≤ b) :
    #(metschExample n 1 b i) =
      (b - i) * (n - 1 - i).choose (b - i) +
        ∑ m ∈ Finset.range i, (n - 1 - m).choose (b - 1 - m) := by
  rw [← sum_lowerWeight_singleton (metschExample n 1 b i)]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n ↦ x.val < i), add_comm]
  congr 1
  · rcases eq_or_lt_of_le hi with rfl | hib
    · simp only [Nat.sub_self, zero_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
      exact lowerWeight_metschExample_eq_zero_of_ge hx (Or.inl le_rfl)
    · rw [← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter fun x : Fin n ↦ ¬ x.val < i) (fun x : Fin n ↦ x.val + 1 < n)]
      have hzero : ∑ x ∈ (Finset.univ.filter fun x : Fin n ↦ ¬ x.val < i).filter
          (fun x : Fin n ↦ ¬ x.val + 1 < n),
          lowerWeight (metschExample n 1 b i) {x} = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact lowerWeight_metschExample_eq_zero_of_ge (by omega) (Or.inr hx.2)
      rw [hzero, add_zero]
      have heq_set : ((Finset.univ.filter fun x : Fin n ↦ ¬ x.val < i).filter
          fun x : Fin n ↦ x.val + 1 < n) =
          Finset.univ.filter fun x : Fin n ↦ i ≤ x.val ∧ x.val < n - 1 := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [heq_set]
      have hconst : ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ i ≤ x.val ∧ x.val < n - 1),
          lowerWeight (metschExample n 1 b i) {x} =
          #(Finset.univ.filter fun x : Fin n ↦ i ≤ x.val ∧ x.val < n - 1) *
            (n - 2 - i).choose (b - 1 - i) := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact lowerWeight_metschExample_of_ge hb1 hbn hib hx.1 (by omega)
      rw [hconst, card_filter_val_Ico (by omega)]
      have hmul := Nat.add_one_mul_choose_eq (n - 2 - i) (b - 1 - i)
      have hn1 : n - 2 - i + 1 = n - 1 - i := by omega
      have hb1' : b - 1 - i + 1 = b - i := by omega
      rw [hn1, hb1'] at hmul
      rw [hmul, mul_comm]
  · refine Finset.sum_bij (fun x _ ↦ x.val) (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, by rw [Finset.mem_range] at hm; omega⟩, ?_, rfl⟩) (fun x hx ↦ ?_)
    · exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩
    · exact lowerWeight_metschExample_of_lt hb1 hi (Finset.mem_filter.mp hx).2

private lemma sum_range_sub_choose (N k : ℕ) {i : ℕ} (hi : i ≤ N + 1) :
    ∑ m ∈ Finset.range i, (N - m).choose k + (N + 1 - i).choose (k + 1) =
      (N + 1).choose (k + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hstep : (N - i).choose k + (N + 1 - (i + 1)).choose (k + 1) =
        (N + 1 - i).choose (k + 1) := by
      have hsub1 : N + 1 - (i + 1) = N - i := by omega
      have hsub2 : N + 1 - i = N - i + 1 := by omega
      rw [hsub1, hsub2, Nat.choose_succ_succ, add_comm]
    rw [hstep]
    exact ih (by omega)

private lemma card_metschExample_one_sub_add {n s i : ℕ} (hs1 : 1 ≤ s) (hsn : s + 1 ≤ n)
    (hi : i ≤ n - s) :
    #(metschExample n 1 (n - s) i) + (n - i).choose (s + 1) =
      (n - s - i) * (n - 1 - i).choose (n - s - i) + n.choose (s + 1) := by
  rw [card_metschExample_one (by omega) (by omega) hi]
  have hsum : ∑ m ∈ Finset.range i, (n - 1 - m).choose (n - s - 1 - m) =
      ∑ m ∈ Finset.range i, (n - 1 - m).choose s := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hsymm := Nat.choose_symm (by omega : s ≤ n - 1 - m)
    have heq : n - s - 1 - m = n - 1 - m - s := by omega
    rw [heq, hsymm]
  rw [hsum, add_assoc]
  have htel := sum_range_sub_choose (n - 1) s (i := i) (by omega)
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1] at htel
  rw [htel]

/-- For `3 ≤ n`, `#(metschExample n 1 (n - 3) 0) = (n - 1).choose 2 * (n - 3)`. -/
theorem card_metschExample_one_sub_three_zero {n : ℕ} (hn : 3 ≤ n) :
    #(metschExample n 1 (n - 3) 0) = (n - 1).choose 2 * (n - 3) := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · simp only [Nat.sub_self, mul_zero, Finset.card_eq_zero]
    refine Finset.eq_empty_of_forall_notMem fun f _ ↦ ?_
    have hle := f.card_lower_le_card_upper; omega
  · rw [card_metschExample_one (by omega) (by omega) (Nat.zero_le _)]
    simp only [Nat.sub_zero, Finset.range_zero, Finset.sum_empty, add_zero]
    have hsymm := Nat.choose_symm (by omega : 2 ≤ n - 1)
    have hsub : n - 1 - 2 = n - 3 := by omega
    rw [hsub] at hsymm
    rw [hsymm, mul_comm]

/-- For `11 ≤ n`, `#(metschExample n 1 (n - 3) 0) < n.choose 4 + 42`. -/
theorem card_metschExample_one_sub_three_zero_lt {n : ℕ} (hn : 11 ≤ n) :
    #(metschExample n 1 (n - 3) 0) < n.choose 4 + 42 := by
  rw [card_metschExample_one_sub_three_zero (by omega)]
  set k := n - 11
  have hnk : n = k + 11 := by omega
  rw [hnk]
  have hsub1 : k + 11 - 1 = k + 10 := by omega
  have hsub3 : k + 11 - 3 = k + 8 := by omega
  rw [hsub1, hsub3]
  have h1 : 2 * (k + 10).choose 2 = (k + 10) * (k + 9) := by
    have hd := Nat.descFactorial_eq_factorial_mul_choose (k + 10) 2
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] at hd
    grind
  have h2 : 24 * (k + 11).choose 4 = (k + 11) * (k + 10) * (k + 9) * (k + 8) := by
    have hd := Nat.descFactorial_eq_factorial_mul_choose (k + 11) 4
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] at hd
    grind
  suffices hlt : 24 * ((k + 10).choose 2 * (k + 8)) < 24 * ((k + 11).choose 4 + 42) by omega
  have hL : 24 * ((k + 10).choose 2 * (k + 8)) = 12 * ((k + 10) * (k + 9)) * (k + 8) := by grind
  have hR : 24 * ((k + 11).choose 4 + 42) =
      (k + 11) * ((k + 10) * (k + 9)) * (k + 8) + 1008 := by grind
  rw [hL, hR]
  rcases eq_or_ne k 0 with hk0 | hk
  · rw [hk0]; decide
  · have hk12 : 12 ≤ k + 11 := by omega
    have hle := Nat.mul_le_mul_right (k + 8)
      (Nat.mul_le_mul_right ((k + 10) * (k + 9)) hk12)
    omega

/-- For `9 ≤ n`, `#(metschExample n 1 (n - 3) (n - 9)) = n.choose 4 + 42`. -/
theorem card_metschExample_sub_nine {n : ℕ} (hn : 9 ≤ n) :
    #(metschExample n 1 (n - 3) (n - 9)) = n.choose 4 + 42 := by
  have h := card_metschExample_one_sub_add (n := n) (s := 3) (i := n - 9)
    (by omega) (by omega) (by omega)
  have hs1 : n - (n - 9) = 9 := by omega
  have hs2 : n - 3 - (n - 9) = 6 := by omega
  have hs3 : n - 1 - (n - 9) = 8 := by omega
  rw [hs1, hs2, hs3, show (3 : ℕ) + 1 = 4 from rfl] at h
  have hc8 : 6 * (8 : ℕ).choose 6 = 168 := by decide
  have hc9 : (9 : ℕ).choose 4 = 126 := by decide
  omega

/-- Lower bound on the independence number of `twoFlagGraph (Fin n) 1 (n - 3)` for `9 ≤ n`
witnessed by `metschExample n 1 (n - 3) (n - 9)`. -/
theorem le_indepNum_twoFlagGraph_one_sub_three {n : ℕ} (hn : 9 ≤ n) :
    n.choose 4 + 42 ≤ (twoFlagGraph (Fin n) 1 (n - 3)).indepNum := by
  rw [← card_metschExample_sub_nine hn]
  exact (isIndepSet_metschExample (by omega) (by omega) (n - 9)).card_le_indepNum

/-- For `10 ≤ n`, `#(metschExample n 1 (n - 3) (n - 10)) = n.choose 4 + 42`. -/
theorem card_metschExample_sub_ten {n : ℕ} (hn : 10 ≤ n) :
    #(metschExample n 1 (n - 3) (n - 10)) = n.choose 4 + 42 := by
  have h := card_metschExample_one_sub_add (n := n) (s := 3) (i := n - 10)
    (by omega) (by omega) (by omega)
  have hs1 : n - (n - 10) = 10 := by omega
  have hs2 : n - 3 - (n - 10) = 7 := by omega
  have hs3 : n - 1 - (n - 10) = 9 := by omega
  rw [hs1, hs2, hs3, show (3 : ℕ) + 1 = 4 from rfl] at h
  have hc9 : 7 * (9 : ℕ).choose 7 = 252 := by decide
  have hc10 : (10 : ℕ).choose 4 = 210 := by decide
  omega

/-- For `10 ≤ n`, the two maximum-size families `metschExample n 1 (n - 3) (n - 9)` and
`metschExample n 1 (n - 3) (n - 10)` are distinct. -/
theorem metschExample_sub_nine_ne_sub_ten {n : ℕ} (hn : 10 ≤ n) :
    metschExample n 1 (n - 3) (n - 9) ≠ metschExample n 1 (n - 3) (n - 10) := by
  intro heq
  let B₁ : Finset (Fin n) := Finset.univ.filter fun y : Fin n ↦ 0 ≤ y.val ∧ y.val < n - 9
  let B₂ : Finset (Fin n) := Finset.univ.filter fun y : Fin n ↦ n - 6 ≤ y.val ∧ y.val < n
  have hdisj : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
    simp only [B₁, B₂, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂; omega
  let B : Finset (Fin n) := B₁ ∪ B₂
  have hB_card : B.card = n - 3 := by
    rw [Finset.card_union_of_disjoint hdisj, card_filter_val_Ico (by omega),
      card_filter_val_Ico le_rfl]
    omega
  let x : Fin n := ⟨n - 10, by omega⟩
  have hxB : x ∈ B := Finset.mem_union_left _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by dsimp [x]; omega⟩)
  let f : TwoFlag (Fin n) 1 (n - 3) :=
    ⟨{x}, B, Finset.card_singleton x, hB_card, Finset.singleton_subset_iff.mpr hxB⟩
  have hf9 : f ∈ metschExample n 1 (n - 3) (n - 9) := by
    rw [mem_metschExample]
    refine Or.inr ⟨x, Finset.mem_singleton_self x,
      fun z hz ↦ (Finset.mem_singleton.mp hz).symm.le, by dsimp [x]; omega, fun y hy ↦ ?_⟩
    have hyx : y.val ≤ n - 10 := Fin.le_def.mp hy
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega⟩)
  have hf10 : f ∉ metschExample n 1 (n - 3) (n - 10) := by
    rw [mem_metschExample]
    rintro (⟨_, hhi⟩ | ⟨m, hm, _, hmlt, _⟩)
    · let last : Fin n := ⟨n - 1, by omega⟩
      have hlastB : last ∈ B := Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ last, by dsimp [last]; omega⟩)
      have hlt := hhi last hlastB
      dsimp [last] at hlt; omega
    · have hmx : m = x := Finset.mem_singleton.mp hm
      subst hmx; dsimp [x] at hmlt; omega
  exact hf10 (heq ▸ hf9)

/-- For `5 ≤ n`, `#(metschExample n 1 (n - 2) (n - 5)) = n.choose 3 + 2`. -/
theorem card_metschExample_one_sub_two_sub_five {n : ℕ} (hn : 5 ≤ n) :
    #(metschExample n 1 (n - 2) (n - 5)) = n.choose 3 + 2 := by
  have h := card_metschExample_one_sub_add (n := n) (s := 2) (i := n - 5)
    (by omega) (by omega) (by omega)
  have hs1 : n - (n - 5) = 5 := by omega
  have hs2 : n - 2 - (n - 5) = 3 := by omega
  have hs3 : n - 1 - (n - 5) = 4 := by omega
  rw [hs1, hs2, hs3, show (2 : ℕ) + 1 = 3 from rfl] at h
  have hc4 : 3 * (4 : ℕ).choose 3 = 12 := by decide
  have hc5 : (5 : ℕ).choose 3 = 10 := by decide
  omega

/-- Lower bound on the independence number of `twoFlagGraph (Fin n) 1 (n - 2)` for `5 ≤ n`
witnessed by `metschExample n 1 (n - 2) (n - 5)`. -/
theorem le_indepNum_twoFlagGraph_one_sub_two {n : ℕ} (hn : 5 ≤ n) :
    n.choose 3 + 2 ≤ (twoFlagGraph (Fin n) 1 (n - 2)).indepNum := by
  rw [← card_metschExample_one_sub_two_sub_five hn]
  exact (isIndepSet_metschExample (by omega) (by omega) (n - 5)).card_le_indepNum

end MetschCardinalities

end TwoFlag

end Papers.arxiv_2506_20556
