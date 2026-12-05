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

public import Papers.arxiv_2512_05890.AcyclicRecursive
public import Papers.arxiv_2512_05890.Structure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Acyclic Enumeration for `{1, 6}` and `{c, 6c}` (Theorem 5.1)

Formalization of Section 5, Theorem 5.1 (`\label{thm: 16Indec}`, `lines 1214–1270`) of Kassie
Archer, Aaron Geary, and Robert P. Laudone, *Seaweed algebras with restricted part sizes*
(`arXiv:2512.05890v3`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_05890.bLengthGF`, `Papers.arxiv_2512_05890.cLengthGF`: univariate
  generating functions `B_j^\ell(x) = \sum_{n \ge 0} b_n^\ell(\{1, j\}) x^n` and
  `C_j^\ell(x) = \sum_{n \ge 0} c_n^\ell(\{1, j\}) x^n`.
- `Papers.arxiv_2512_05890.indecompLengthGF_one_j_eq_add_bLengthGF`,
  `Papers.arxiv_2512_05890.bLengthGF_self`,
  `Papers.arxiv_2512_05890.bLengthGF_eq_succ_add`,
  `Papers.arxiv_2512_05890.cLengthGF_ge_half`,
  `Papers.arxiv_2512_05890.cLengthGF_lt_half`: univariate generating-function identities from
  Lemma 3.3 for general `j \ge 2`.
- `Papers.arxiv_2512_05890.indecompLengthGF_one_six_mul`,
  `Papers.arxiv_2512_05890.indecompLengthGF_one_six_eq`,
  `Papers.arxiv_2512_05890.indecompLengthGF_one_six_scale`,
  `Papers.arxiv_2512_05890.indecompLengthGF_one_six_scale_eq`,
  `Papers.arxiv_2512_05890.indecompTotalCount_one_six_rec`,
  `Papers.arxiv_2512_05890.meanderLengthGF_one_six_mul`,
  `Papers.arxiv_2512_05890.meanderLengthGF_one_six_eq`: Theorem 5.1 rational generating
  functions `I_{\{1,6\}}(x)`, `I_{\{c,6c\}}(x)`, `A_{\{1,6\}}(x)`, and linear recurrence for
  `n > 21`.
- `Papers.arxiv_2512_05890.cLengthGF_six_three_eq`,
  `Papers.arxiv_2512_05890.cTotalCount_six_three_eq`: exact generating-function identity for
  `C_6^3(x)` and exact formula for `c_n^3` (`n \ge 22`, matching `line 1228`).
-/

public section

namespace Papers.arxiv_2512_05890

/-! ### Univariate generating functions `B_j^\ell(x)` and `C_j^\ell(x)` -/

/-- Univariate length generating function `B_j^\ell(x) = \sum_{n \ge 0} b_n^\ell(\{1, j\}) x^n`. -/
noncomputable def bLengthGF (j ℓ : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (bTotalCount j ℓ n : ℚ)

/-- Univariate length generating function `C_j^\ell(x) = \sum_{n \ge 0} c_n^\ell(\{1, j\}) x^n`. -/
noncomputable def cLengthGF (j ℓ : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (cTotalCount j ℓ n : ℚ)

theorem bLengthGF_def (j ℓ : ℕ) :
    bLengthGF j ℓ = PowerSeries.mk fun n ↦ (bTotalCount j ℓ n : ℚ) := by
  rfl

theorem cLengthGF_def (j ℓ : ℕ) :
    cLengthGF j ℓ = PowerSeries.mk fun n ↦ (cTotalCount j ℓ n : ℚ) := by
  rfl

@[simp]
theorem coeff_bLengthGF (j ℓ n : ℕ) :
    PowerSeries.coeff n (bLengthGF j ℓ) = (bTotalCount j ℓ n : ℚ) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem coeff_cLengthGF (j ℓ n : ℕ) :
    PowerSeries.coeff n (cLengthGF j ℓ) = (cTotalCount j ℓ n : ℚ) :=
  PowerSeries.coeff_mk n _

/-! ### General `j ≥ 2` univariate identities -/

private lemma mem_partialSums_append_aux {a b x : ℕ} (c₁ : Composition a) (c₂ : Composition b) :
    x ∈ partialSums (c₁.append c₂) ↔
      x ∈ partialSums c₁ ∨ ∃ y ∈ partialSums c₂, x = a + y := by
  have hsz (k : ℕ) : (c₁.append c₂).sizeUpTo k =
      if k ≤ c₁.length then c₁.sizeUpTo k else a + c₂.sizeUpTo (k - c₁.length) := by
    rw [Composition.sizeUpTo, Composition.append_blocks]
    split_ifs with hk
    · rw [List.take_append_of_le_length hk]; rfl
    · rw [List.take_append, List.take_of_length_le (by dsimp [Composition.length] at hk; omega),
        List.sum_append, c₁.blocks_sum]; rfl
  simp only [mem_partialSums_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [hsz] at hi; split_ifs at hi with hle
    · exact .inl ⟨⟨i.val, by dsimp [Composition.length] at *; omega⟩, hi⟩
    · exact .inr ⟨c₂.sizeUpTo (i.val + 1 - c₁.length), ⟨⟨i.val - c₁.length, by
        have := i.isLt; simp [Composition.length, Composition.append_blocks] at *; omega⟩,
        by congr 2; dsimp; omega⟩, hi.symm⟩
  · rcases h with ⟨i, rfl⟩ | ⟨y, ⟨j, rfl⟩, rfl⟩
    · exact ⟨⟨i.val, by simp [Composition.length, Composition.append_blocks]; omega⟩,
        by rw [hsz, ite_eq_left_iff.mpr (by dsimp; omega)]⟩
    · exact ⟨⟨c₁.length + j.val, by simp [Composition.length, Composition.append_blocks]⟩,
        by rw [hsz, ite_eq_right_iff.mpr (by dsimp; omega)]; congr 2; dsimp; omega⟩

private lemma partialSums_subset_of_prefix_aux {n a : ℕ} {c : Composition n}
    {p : Composition a} (hp : CompStartsWith c p) : partialSums p ⊆ partialSums c := fun _ hx ↦ by
  rcases exists_of_compStartsWith hp with ⟨_, _, hq⟩
  rw [← hq, partialSums_cast, mem_partialSums_append_aux]; exact Or.inl hx

private lemma eq_nil_of_sum_eq_zero {L : List ℕ} (hpos : ∀ b ∈ L, 0 < b) (hsum : L.sum = 0) :
    L = [] := by
  cases L with
  | nil => rfl
  | cons a as =>
    have ha := hpos a (by simp)
    simp only [List.sum_cons] at hsum; omega

private lemma list_all_eq_one_of_sum_lt {j : ℕ} {L : List ℕ} (hpos : ∀ b ∈ L, 0 < b)
    (hmem : ∀ b ∈ L, b ∈ ({1, j} : Set ℕ)) (hsum : L.sum < j) :
    L = List.replicate L.sum 1 := by
  have h1 : ∀ b ∈ L, b = 1 := fun b hb ↦ by
    have hle : b ≤ L.sum := List.le_sum_of_mem hb
    rcases Set.mem_insert_iff.mp (hmem b hb) with rfl | hb'
    · rfl
    · rw [Set.mem_singleton_iff.mp hb'] at hle; omega
  have hlen : L.sum = L.length := by
    induction L with
    | nil => rfl
    | cons a as ih =>
      have ha : a = 1 := h1 a (by simp)
      rw [List.sum_cons, List.length_cons, ha,
        ih (fun b hb ↦ hpos b (by simp [hb])) (fun b hb ↦ hmem b (by simp [hb]))
          (by simp only [List.sum_cons] at hsum; omega) (fun b hb ↦ h1 b (by simp [hb]))]
      omega
  exact List.eq_replicate_iff.mpr ⟨hlen.symm, h1⟩

private lemma comp_eq_single_one_of_one (c : Composition 1) :
    c = Composition.single 1 (by decide) := by
  ext1
  rcases h : c.blocks with _ | ⟨b, bs⟩
  · have := (Composition.blocks_eq_nil c).mp h; omega
  · have hb : 0 < b := c.blocks_pos (by rw [h]; simp)
    have hsum : b + bs.sum = 1 := by simpa [h] using c.blocks_sum
    have hbs : bs = [] := eq_nil_of_sum_eq_zero
      (fun x hx ↦ c.blocks_pos (by rw [h]; simp [hx])) (by omega)
    rw [hbs] at hsum; simp only [List.sum_nil, add_zero] at hsum; simp [hbs, hsum]

private lemma indecompTotalCount_one_j_one (j : ℕ) :
    indecompTotalCount {1, j} 1 = 1 := by
  let M₀ : Meander 1 := ⟨Composition.single 1 (by decide), Composition.single 1 (by decide)⟩
  have hset : restrictedIndecompMeanders {1, j} 1 = {M₀} := by
    ext M; simp only [mem_restrictedIndecompMeanders_iff, Finset.mem_singleton]
    refine ⟨fun _ ↦ Meander.ext (comp_eq_single_one_of_one M.upper)
        (comp_eq_single_one_of_one M.lower), fun h ↦ ?_⟩
    subst h
    refine ⟨(Meander.isIndecomposable_iff_inter_partialSums (by decide)).mpr (by simp [M₀]),
      Meander.hasPartsIn_iff.mpr ⟨by simp [M₀], by simp [M₀]⟩⟩
  rw [indecompTotalCount_def, hset, Finset.card_singleton]

private lemma indecompTotalCount_one_j_of_two_le_lt {j n : ℕ} (hn2 : 2 ≤ n) (hnj : n < j) :
    indecompTotalCount {1, j} n = 0 := by
  rw [indecompTotalCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro M hM
  rw [mem_restrictedIndecompMeanders_iff, Meander.hasPartsIn_iff] at hM
  have hU : HasPartsIn {1} M.upper := by
    rw [hasPartsIn_iff]; intro b hb
    have hle : b ≤ n := M.upper.blocks_sum ▸ List.le_sum_of_mem hb
    rcases (hasPartsIn_iff.mp hM.2.1) b hb with rfl | rfl <;> [simp; omega]
  have hL : HasPartsIn {1} M.lower := by
    rw [hasPartsIn_iff]; intro b hb
    have hle : b ≤ n := M.lower.blocks_sum ▸ List.le_sum_of_mem hb
    rcases (hasPartsIn_iff.mp hM.2.2) b hb with rfl | rfl <;> [simp; omega]
  have hmem : M ∈ restrictedIndecompMeanders {1} n :=
    mem_restrictedIndecompMeanders_iff.mpr ⟨hM.1, Meander.hasPartsIn_iff.mpr ⟨hU, hL⟩⟩
  rw [restrictedIndecompMeanders_singleton_one hn2] at hmem
  exact Finset.notMem_empty M hmem

private lemma comp_one_j_of_sum_eq {j : ℕ} (hj : 2 ≤ j) {c : Composition j}
    (hc : HasPartsIn {1, j} c) :
    c = Composition.single j (by omega) ∨ c = Composition.ones j := by
  by_cases hjmem : j ∈ c.blocks
  · left; ext1
    rcases h : c.blocks with _ | ⟨b, bs⟩
    · simp [h] at hjmem
    · have hsum : b + bs.sum = j := by simpa [h] using c.blocks_sum
      have hb_pos : 0 < b := c.blocks_pos (by rw [h]; simp)
      rcases (hasPartsIn_iff.mp hc) b (by rw [h]; simp) with rfl | rfl
      · exfalso
        have hmem_bs : j ∈ bs := by
          rw [h, List.mem_cons] at hjmem; exact hjmem.resolve_left (by omega)
        have hle := List.le_sum_of_mem hmem_bs; omega
      · have hbs : bs = [] := eq_nil_of_sum_eq_zero
          (fun x hx ↦ c.blocks_pos (by rw [h]; simp [hx])) (by omega)
        simp [hbs]
  · right; ext1
    have h1 : ∀ b ∈ c.blocks, b = 1 := fun b hb ↦ by
      rcases (hasPartsIn_iff.mp hc) b hb with rfl | rfl
      · rfl
      · exact absurd hb hjmem
    have hlen_sum : ∀ L : List ℕ, (∀ b ∈ L, b = 1) → L.length = L.sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons a as ih =>
        rw [List.length_cons, List.sum_cons, hL a (by simp),
          ih (fun b hb ↦ hL b (by simp [hb]))]
        omega
    have hlen : c.blocks.length = j := (hlen_sum c.blocks h1).trans c.blocks_sum
    simp [List.eq_replicate_iff.mpr ⟨hlen, h1⟩]

private lemma single_ones_indecomp {j : ℕ} (hj : 2 ≤ j) :
    (⟨Composition.single j (by omega), Composition.ones j⟩ : Meander j).IsIndecomposable := by
  rw [Meander.isIndecomposable_iff_inter_partialSums (by omega)]
  ext x
  simp only [partialSums_single, partialSums_ones, Finset.mem_inter, Finset.mem_singleton,
    Finset.mem_Icc]
  omega

private lemma single_ne_ones {j : ℕ} (hj : 2 ≤ j) :
    Composition.single j (by omega) ≠ Composition.ones j := by
  intro h
  have hl := congr_arg Composition.length h
  simp [Composition.single_length, Composition.ones_length] at hl
  omega

private lemma bMeanders_self {j : ℕ} (hj : 2 ≤ j) :
    bMeanders j j j =
      {⟨Composition.single j (by omega), Composition.ones j⟩,
       ⟨Composition.ones j, Composition.single j (by omega)⟩} := by
  let M₁ : Meander j := ⟨Composition.single j (by omega), Composition.ones j⟩
  ext M
  simp only [mem_bMeanders_iff_blocks, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨_, hP, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [Meander.hasPartsIn_iff] at hP
    have hU := comp_one_j_of_sum_eq hj hP.1
    have hL := comp_one_j_of_sum_eq hj hP.2
    rcases h with ⟨hu, hl⟩ | ⟨hl, hu⟩
    · have hu_eq : M.upper = Composition.single j (by omega) := by
        rcases hU with hU | hU
        · exact hU
        · exfalso; rcases hu with ⟨_, ht⟩
          rw [hU, Composition.ones_blocks, show j = (j - 1) + 1 by omega, List.replicate_succ]
            at ht
          simp only [List.cons_append, List.cons.injEq] at ht; omega
      have hl_eq : M.lower = Composition.ones j := by
        rcases hL with hL | hL
        · exfalso; rcases hl with ⟨_, ht⟩
          rw [hL, Composition.single_blocks, show j = (j - 1) + 1 by omega, List.replicate_succ]
            at ht
          simp only [List.cons_append, List.cons.injEq] at ht; omega
        · exact hL
      exact Or.inl (Meander.ext hu_eq hl_eq)
    · have hl_eq : M.lower = Composition.single j (by omega) := by
        rcases hL with hL | hL
        · exact hL
        · exfalso; rcases hl with ⟨_, ht⟩
          rw [hL, Composition.ones_blocks, show j = (j - 1) + 1 by omega, List.replicate_succ]
            at ht
          simp only [List.cons_append, List.cons.injEq] at ht; omega
      have hu_eq : M.upper = Composition.ones j := by
        rcases hU with hU | hU
        · exfalso; rcases hu with ⟨_, ht⟩
          rw [hU, Composition.single_blocks, show j = (j - 1) + 1 by omega, List.replicate_succ]
            at ht
          simp only [List.cons_append, List.cons.injEq] at ht; omega
        · exact hU
      exact Or.inr (Meander.ext hu_eq hl_eq)
  · rcases h with rfl | rfl
    · refine ⟨single_ones_indecomp hj, Meander.hasPartsIn_iff.mpr ⟨by simp, by simp⟩,
        Or.inl ⟨by simp, by simp⟩⟩
    · refine ⟨(Meander.isIndecomposable_swap_iff M₁).mpr (single_ones_indecomp hj),
        Meander.hasPartsIn_iff.mpr ⟨by simp, by simp⟩, Or.inr ⟨by simp, by simp⟩⟩

private lemma bMeanders_one_self {j : ℕ} (hj : 2 ≤ j) :
    bMeanders j 1 j =
      {⟨Composition.single j (by omega), Composition.ones j⟩,
       ⟨Composition.ones j, Composition.single j (by omega)⟩} := by
  ext M
  simp only [mem_bMeanders_iff_blocks, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hInd, hP, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hmem : M ∈ bMeanders j j j := by
      rw [mem_bMeanders_iff_blocks]
      refine ⟨hInd, hP, ?_⟩
      rw [Meander.hasPartsIn_iff] at hP
      rcases h with ⟨hu, hl⟩ | ⟨hl, hu⟩
      · left; refine ⟨hu, ?_⟩
        rcases comp_one_j_of_sum_eq hj hP.2 with hL | hL
        · exfalso; rcases hl with ⟨_, ht⟩
          rw [hL, Composition.single_blocks, List.replicate_one] at ht
          simp only [List.singleton_append, List.cons.injEq] at ht; omega
        · simp [hL]
      · right; refine ⟨hl, ?_⟩
        rcases comp_one_j_of_sum_eq hj hP.1 with hU | hU
        · exfalso; rcases hu with ⟨_, ht⟩
          rw [hU, Composition.single_blocks, List.replicate_one] at ht
          simp only [List.singleton_append, List.cons.injEq] at ht; omega
        · simp [hU]
    rwa [bMeanders_self hj, Finset.mem_insert, Finset.mem_singleton] at hmem
  · have hsub : List.replicate 1 1 <+: List.replicate j 1 := by
      rw [show j = 1 + (j - 1) by omega, List.replicate_add]; exact List.prefix_append _ _
    have hmem : M ∈ bMeanders j j j := by
      rw [bMeanders_self hj]; simpa using h
    rcases mem_bMeanders_iff_blocks.mp hmem with ⟨hInd, hP, ⟨hu, hl⟩ | ⟨hl, hu⟩⟩
    · exact ⟨hInd, hP, Or.inl ⟨hu, hsub.trans hl⟩⟩
    · exact ⟨hInd, hP, Or.inr ⟨hl, hsub.trans hu⟩⟩

private lemma bTotalCount_one_self {j : ℕ} (hj : 2 ≤ j) : bTotalCount j 1 j = 2 := by
  rw [bTotalCount_def, bMeanders_one_self hj, Finset.card_pair]
  intro h; exact single_ne_ones hj (congr_arg Meander.upper h)

private lemma indecompTotalCount_one_j_self {j : ℕ} (hj : 2 ≤ j) :
    indecompTotalCount {1, j} j = 3 := by
  let M₀ : Meander j := ⟨Composition.single j (by omega), Composition.single j (by omega)⟩
  let M₁ : Meander j := ⟨Composition.single j (by omega), Composition.ones j⟩
  let M₂ : Meander j := ⟨Composition.ones j, Composition.single j (by omega)⟩
  have hset : restrictedIndecompMeanders {1, j} j = {M₀, M₁, M₂} := by
    ext M; simp only [mem_restrictedIndecompMeanders_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hInd, hP⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [Meander.hasPartsIn_iff] at hP
      rcases comp_one_j_of_sum_eq hj hP.1 with hU | hU <;>
        rcases comp_one_j_of_sum_eq hj hP.2 with hL | hL
      · exact Or.inl (Meander.ext hU hL)
      · exact Or.inr (Or.inl (Meander.ext hU hL))
      · exact Or.inr (Or.inr (Meander.ext hU hL))
      · exfalso
        have hm : 1 ∈ partialSums M.upper ∩ partialSums M.lower := by
          rw [hU, hL, partialSums_ones]; simp [show 1 ≤ j by omega]
        rw [(M.isIndecomposable_iff_inter_partialSums (by omega)).mp hInd,
          Finset.mem_singleton] at hm
        omega
    · rcases h with rfl | rfl | rfl
      · exact ⟨(Meander.isIndecomposable_iff_inter_partialSums (by omega)).mpr (by simp [M₀]),
          Meander.hasPartsIn_iff.mpr ⟨by simp [M₀], by simp [M₀]⟩⟩
      · exact ⟨single_ones_indecomp hj, Meander.hasPartsIn_iff.mpr ⟨by simp [M₁], by simp [M₁]⟩⟩
      · exact ⟨(Meander.isIndecomposable_swap_iff M₁).mpr (single_ones_indecomp hj),
          Meander.hasPartsIn_iff.mpr ⟨by simp [M₂], by simp [M₂]⟩⟩
  have h01 : M₀ ≠ M₁ := fun h ↦ single_ne_ones hj (congr_arg Meander.lower h)
  have h02 : M₀ ≠ M₂ := fun h ↦ single_ne_ones hj (congr_arg Meander.upper h)
  have h12 : M₁ ≠ M₂ := fun h ↦ single_ne_ones hj (congr_arg Meander.upper h)
  rw [indecompTotalCount_def, hset, Finset.card_insert_of_notMem (by simp [h01, h02]),
    Finset.card_pair h12]

private lemma bTotalCount_self_of_gt {j n : ℕ} (hj : 2 ≤ j) (hjn : j < n) :
    bTotalCount j j n = 0 := by
  rw [bTotalCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro M hM
  rcases mem_bMeanders_iff_blocks.mp hM with ⟨hInd, _, h⟩
  have hinter (c₁ c₂ : Composition n) (h1 : [j] <+: c₁.blocks)
      (h2 : List.replicate j 1 <+: c₂.blocks) : j ∈ partialSums c₁ ∩ partialSums c₂ :=
    Finset.mem_inter.mpr ⟨partialSums_subset_of_prefix_aux (p := .single j (by omega))
        (by simpa [compStartsWith_iff] using h1) (by simp),
      partialSums_subset_of_prefix_aux (p := .ones j)
        (by simpa [compStartsWith_iff] using h2) (by simp; omega)⟩
  have hm := h.elim (fun ⟨u, l⟩ ↦ hinter M.upper M.lower u l)
    (fun ⟨l, u⟩ ↦ by rw [Finset.inter_comm]; exact hinter M.lower M.upper l u)
  rw [(M.isIndecomposable_iff_inter_partialSums (by omega)).mp hInd, Finset.mem_singleton] at hm
  omega

private lemma cTotalCount_eq_zero_of_lt {j ℓ n : ℕ} (hn : n < j + ℓ) :
    cTotalCount j ℓ n = 0 := by
  rw [cTotalCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro M hM
  rcases (mem_cMeanders_iff_blocks.mp hM).2.2 with ⟨_, ⟨t, ht⟩⟩ | ⟨_, ⟨t, ht⟩⟩
  · have := congr_arg List.sum ht; simp [M.lower.blocks_sum] at this; omega
  · have := congr_arg List.sum ht; simp [M.upper.blocks_sum] at this; omega

private lemma cTotalCount_lt_half_base {j ℓ : ℕ} (hj : 2 ≤ j) (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ < j / 2) :
    cTotalCount j ℓ (j + ℓ) = 2 := by
  let u₀ : Composition (j + ℓ) := ((Composition.single j (by omega)).append (.ones ℓ))
  let l₀ : Composition (j + ℓ) := ((Composition.ones ℓ).append (.single j (by omega))).cast
    (Nat.add_comm ℓ j)
  let M₀ : Meander (j + ℓ) := ⟨u₀, l₀⟩
  have hInd₀ : M₀.IsIndecomposable := by
    rw [Meander.isIndecomposable_iff_inter_partialSums (by omega)]
    ext x
    simp only [M₀, u₀, l₀, partialSums_cast, mem_partialSums_append_aux, partialSums_single,
      partialSums_ones, Finset.mem_inter, Finset.mem_singleton, Finset.mem_Icc]
    refine ⟨fun ⟨hxU, hxL⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rcases hxU with hx | ⟨y, ⟨hy1, hyℓ⟩, rfl⟩ <;>
        rcases hxL with ⟨_, _⟩ | ⟨z, hz, hzx⟩ <;> omega
    · subst hx; exact ⟨Or.inr ⟨ℓ, ⟨hℓ1, le_rfl⟩, rfl⟩, Or.inr ⟨j, rfl, Nat.add_comm j ℓ⟩⟩
  have hP₀ : M₀.HasPartsIn {1, j} := by
    simp [M₀, u₀, l₀, Meander.hasPartsIn_iff, hasPartsIn_append_iff]
  have hset : cMeanders j ℓ (j + ℓ) = {M₀, M₀.swap} := by
    have hsplit : ∀ {c₁ c₂ : Composition (j + ℓ)}, HasPartsIn {1, j} c₁ →
        [j] <+: c₁.blocks → List.replicate ℓ 1 ++ [j] <+: c₂.blocks →
        c₁ = u₀ ∧ c₂ = l₀ := by
      intro c₁ c₂ hc₁ h1 h2
      rcases h1 with ⟨r₁, hr₁⟩
      rcases h2 with ⟨r₂, hr₂⟩
      have hs₂ : r₂.sum = 0 := by
        have hs := congr_arg List.sum hr₂
        simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one, List.sum_singleton,
          c₂.blocks_sum] at hs
        omega
      have hr₂_nil : r₂ = [] := eq_nil_of_sum_eq_zero
        (fun x hx ↦ c₂.blocks_pos (hr₂ ▸ by simp [hx])) hs₂
      have hc₂_eq : c₂ = l₀ := by
        ext1; simpa [l₀, Composition.append_blocks, hr₂_nil] using hr₂.symm
      have hs₁ : r₁.sum = ℓ := by
        have hs := congr_arg List.sum hr₁
        simp only [List.singleton_append, List.sum_cons, c₁.blocks_sum] at hs
        omega
      have hr₁_eq : r₁ = List.replicate ℓ 1 := by
        have hpos : ∀ b ∈ r₁, 0 < b := fun b hb ↦ c₁.blocks_pos (hr₁ ▸ by simp [hb])
        have hmem : ∀ b ∈ r₁, b ∈ ({1, j} : Set ℕ) :=
          fun b hb ↦ (hasPartsIn_iff.mp hc₁) b (hr₁ ▸ by simp [hb])
        simpa [hs₁] using list_all_eq_one_of_sum_lt hpos hmem (by omega)
      have hc₁_eq : c₁ = u₀ := by
        ext1; simpa [u₀, Composition.append_blocks, hr₁_eq] using hr₁.symm
      exact ⟨hc₁_eq, hc₂_eq⟩
    ext M; simp only [mem_cMeanders_iff_blocks, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨_, hP, h⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [Meander.hasPartsIn_iff] at hP
      rcases h with ⟨hu, hl⟩ | ⟨hl, hu⟩
      · rcases hsplit hP.1 hu hl with ⟨h1, h2⟩
        exact Or.inl (Meander.ext h1 h2)
      · rcases hsplit hP.2 hl hu with ⟨h1, h2⟩
        exact Or.inr (Meander.ext h2 h1)
    · rcases h with rfl | rfl
      · exact ⟨hInd₀, hP₀, Or.inl ⟨by simp [M₀, u₀, Composition.append_blocks],
          by simp [M₀, l₀, Composition.append_blocks]⟩⟩
      · exact ⟨(Meander.isIndecomposable_swap_iff M₀).mpr hInd₀,
          Meander.hasPartsIn_swap_iff.mpr hP₀, Or.inr ⟨by simp [M₀, u₀, Composition.append_blocks],
          by simp [M₀, l₀, Composition.append_blocks]⟩⟩
  have hne : M₀ ≠ M₀.swap := by
    intro h
    have hb := congr_arg (fun X : Meander (j + ℓ) ↦ firstPart X.upper) h
    have hf1 : firstPart M₀.upper = j := by
      simp only [M₀, u₀]
      rw [firstPart_append_of_pos (by omega), firstPart_single]
    have hf2 : firstPart M₀.swap.upper = 1 := by
      rw [Meander.swap_upper]
      simp only [M₀, l₀, firstPart_def, Composition.cast_blocks, Composition.append_blocks,
        Composition.ones_blocks]
      rw [show ℓ = 1 + (ℓ - 1) by omega, List.replicate_add]
      simp
    rw [hf1, hf2] at hb
    omega
  rw [cTotalCount_def, hset, Finset.card_pair hne]

/-- Univariate generating-function relation `I_{\{1,j\}}(x) = x + x^j + B_j^1(x)` for `j ≥ 2`. -/
theorem indecompLengthGF_one_j_eq_add_bLengthGF {j : ℕ} (hj : 2 ≤ j) :
    indecompLengthGF {1, j} = PowerSeries.X + PowerSeries.X ^ j + bLengthGF j 1 := by
  ext n
  rw [map_add, map_add, coeff_indecompLengthGF, coeff_bLengthGF, PowerSeries.coeff_X,
    PowerSeries.coeff_X_pow]
  rcases lt_trichotomy n j with hlt | hnj | hgt
  · rw [bTotalCount_eq_zero_of_lt hlt, Nat.cast_zero, add_zero]
    rcases (by omega : n = 0 ∨ n = 1 ∨ (2 ≤ n ∧ n < j)) with rfl | rfl | ⟨hn2, hnj⟩
    · simp [show (0 : ℕ) ≠ j by omega]
    · simp [indecompTotalCount_one_j_one j, show (1 : ℕ) ≠ j by omega]
    · simp [indecompTotalCount_one_j_of_two_le_lt hn2 hnj, show n ≠ 1 by omega,
        show n ≠ j by omega]
  · subst hnj
    simp [indecompTotalCount_one_j_self hj, bTotalCount_one_self hj, show n ≠ 1 by omega]
    norm_num
  · simp [indecompTotalCount_one_j_eq_bTotalCount_one hj hgt, show n ≠ 1 by omega,
      show n ≠ j by omega]

/-- Univariate base identity `B_j^j(x) = 2 x^j` for `j ≥ 2`. -/
theorem bLengthGF_self {j : ℕ} (hj : 2 ≤ j) :
    bLengthGF j j = 2 * PowerSeries.X ^ j := by
  ext n
  rw [coeff_bLengthGF, show (2 : PowerSeries ℚ) = PowerSeries.C 2 from rfl,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  rcases lt_trichotomy n j with hlt | hnj | hgt
  · simp [bTotalCount_eq_zero_of_lt hlt, show n ≠ j by omega]
  · subst hnj
    have hb : bTotalCount n n n = 2 := by
      rw [bTotalCount_def, bMeanders_self hj, Finset.card_pair]
      intro h; exact single_ne_ones hj (congr_arg Meander.upper h)
    simp [hb]
  · simp [bTotalCount_self_of_gt hj hgt, show n ≠ j by omega]

/-- Univariate Recursion 2: `B_j^\ell(x) = B_j^{\ell+1}(x) + C_j^\ell(x)` (`2 ≤ j`,
`1 ≤ \ell < j`). -/
theorem bLengthGF_eq_succ_add {j ℓ : ℕ} (hj : 2 ≤ j) (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ < j) :
    bLengthGF j ℓ = bLengthGF j (ℓ + 1) + cLengthGF j ℓ := by
  ext n
  simp only [map_add, coeff_bLengthGF, coeff_cLengthGF, bTotalCount_eq_succ_add hj hℓ1 hℓj n]
  push_cast; rfl

/-- Univariate Recursion 3: `C_j^\ell(x) = x^\ell B_j^{j-\ell}(x)` (`2 ≤ j`,
`j / 2 ≤ \ell < j`). -/
theorem cLengthGF_ge_half {j ℓ : ℕ} (hj : 2 ≤ j) (hℓhalf : j / 2 ≤ ℓ) (hℓj : ℓ < j) :
    cLengthGF j ℓ = PowerSeries.X ^ ℓ * bLengthGF j (j - ℓ) := by
  ext n
  rw [coeff_cLengthGF, PowerSeries.coeff_X_pow_mul', coeff_bLengthGF]
  split_ifs with hℓn
  · by_cases hjn : j + ℓ ≤ n
    · rw [cTotalCount_ge_half_eq hj hℓhalf hℓj hjn]
    · rw [cTotalCount_eq_zero_of_lt (by omega), bTotalCount_eq_zero_of_lt (by omega)]
  · rw [cTotalCount_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- Univariate Recursion 4: `C_j^\ell(x) = 2 x^{j+\ell} + \sum_{i=1}^\ell x^{j+\ell-i} B_j^i(x)`
(`2 ≤ j`, `1 ≤ \ell < j / 2`). -/
theorem cLengthGF_lt_half {j ℓ : ℕ} (hj : 2 ≤ j) (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ < j / 2) :
    cLengthGF j ℓ = 2 * PowerSeries.X ^ (j + ℓ) +
      ∑ i ∈ Finset.Icc 1 ℓ, PowerSeries.X ^ (j + ℓ - i) * bLengthGF j i := by
  ext n
  rw [map_add, map_sum, coeff_cLengthGF, show (2 : PowerSeries ℚ) = PowerSeries.C 2 from rfl,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  simp_rw [PowerSeries.coeff_X_pow_mul', coeff_bLengthGF]
  rcases lt_trichotomy n (j + ℓ) with hlt | rfl | hgt
  · rw [cTotalCount_eq_zero_of_lt hlt, ite_eq_right_iff.mpr (by omega), mul_zero, zero_add]
    symm; apply Finset.sum_eq_zero; intro i hi
    rw [Finset.mem_Icc] at hi
    split_ifs with hle
    · rw [bTotalCount_eq_zero_of_lt (by omega), Nat.cast_zero]
    · rfl
  · rw [cTotalCount_lt_half_base hj hℓ1 hℓj, ite_eq_left_iff.mpr (by omega), mul_one]
    have hsum0 : ∑ i ∈ Finset.Icc 1 ℓ,
        (if j + ℓ - i ≤ j + ℓ then (bTotalCount j i (j + ℓ - (j + ℓ - i)) : ℚ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      rw [Finset.mem_Icc] at hi
      rw [ite_eq_left_iff.mpr (by omega), show j + ℓ - (j + ℓ - i) = i by omega,
        bTotalCount_eq_zero_of_lt (by omega), Nat.cast_zero]
    rw [hsum0, add_zero]; norm_num
  · rw [cTotalCount_lt_half_eq_sum hℓ1 hℓj hgt, ite_eq_right_iff.mpr (by omega), mul_zero, zero_add]
    push_cast; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [ite_eq_left_iff.mpr (by omega), show n - (j + ℓ - i) = n - j - ℓ + i by omega]

/-! ### Theorem 5.1: Generating functions and recurrence for `{1, 6}` and `{c, 6c}` -/

private noncomputable def b16Num : PowerSeries ℚ :=
  2 * PowerSeries.X ^ 6 + 2 * PowerSeries.X ^ 7 + 2 * PowerSeries.X ^ 8 -
    2 * PowerSeries.X ^ 10 - 4 * PowerSeries.X ^ 11 - 2 * PowerSeries.X ^ 13 +
    2 * PowerSeries.X ^ 16

private noncomputable def i16Den : PowerSeries ℚ :=
  1 - PowerSeries.X ^ 3 - PowerSeries.X ^ 4 - PowerSeries.X ^ 5 - 2 * PowerSeries.X ^ 6 -
    PowerSeries.X ^ 7 + 2 * PowerSeries.X ^ 9 + 2 * PowerSeries.X ^ 10 + PowerSeries.X ^ 12 -
    PowerSeries.X ^ 15

private lemma bLengthGF_six_one_mul : bLengthGF 6 1 * i16Den = b16Num := by
  have hB6 : bLengthGF 6 6 = 2 * PowerSeries.X ^ 6 := bLengthGF_self (by decide)
  have hB1 : bLengthGF 6 1 = bLengthGF 6 2 + cLengthGF 6 1 :=
    bLengthGF_eq_succ_add (by decide) (by decide) (by decide)
  have hB2 : bLengthGF 6 2 = bLengthGF 6 3 + cLengthGF 6 2 :=
    bLengthGF_eq_succ_add (by decide) (by decide) (by decide)
  have hB3 : bLengthGF 6 3 = bLengthGF 6 4 + cLengthGF 6 3 :=
    bLengthGF_eq_succ_add (by decide) (by decide) (by decide)
  have hB4 : bLengthGF 6 4 = bLengthGF 6 5 + cLengthGF 6 4 :=
    bLengthGF_eq_succ_add (by decide) (by decide) (by decide)
  have hB5 : bLengthGF 6 5 = bLengthGF 6 6 + cLengthGF 6 5 :=
    bLengthGF_eq_succ_add (by decide) (by decide) (by decide)
  have hC1 : cLengthGF 6 1 = 2 * PowerSeries.X ^ 7 + PowerSeries.X ^ 6 * bLengthGF 6 1 := by
    simpa using cLengthGF_lt_half (j := 6) (ℓ := 1) (by decide) (by decide) (by decide)
  have hC2 : cLengthGF 6 2 = 2 * PowerSeries.X ^ 8 +
      (PowerSeries.X ^ 7 * bLengthGF 6 1 + PowerSeries.X ^ 6 * bLengthGF 6 2) := by
    have h := cLengthGF_lt_half (j := 6) (ℓ := 2) (by decide) (by decide) (by decide)
    rwa [show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide)] at h
  have hC3 : cLengthGF 6 3 = PowerSeries.X ^ 3 * bLengthGF 6 3 := by
    simpa using cLengthGF_ge_half (j := 6) (ℓ := 3) (by decide) (by decide) (by decide)
  have hC4 : cLengthGF 6 4 = PowerSeries.X ^ 4 * bLengthGF 6 2 := by
    simpa using cLengthGF_ge_half (j := 6) (ℓ := 4) (by decide) (by decide) (by decide)
  have hC5 : cLengthGF 6 5 = PowerSeries.X ^ 5 * bLengthGF 6 1 := by
    simpa using cLengthGF_ge_half (j := 6) (ℓ := 5) (by decide) (by decide) (by decide)
  have h2 : bLengthGF 6 2 = (1 - PowerSeries.X ^ 6) * bLengthGF 6 1 - 2 * PowerSeries.X ^ 7 := by
    calc bLengthGF 6 2 = bLengthGF 6 1 - cLengthGF 6 1 := by rw [hB1]; ring
      _ = (1 - PowerSeries.X ^ 6) * bLengthGF 6 1 - 2 * PowerSeries.X ^ 7 := by rw [hC1]; ring
  have h3 : bLengthGF 6 3 =
      (1 - PowerSeries.X ^ 6) * bLengthGF 6 2 - PowerSeries.X ^ 7 * bLengthGF 6 1 -
        2 * PowerSeries.X ^ 8 := by
    calc bLengthGF 6 3 = bLengthGF 6 2 - cLengthGF 6 2 := by rw [hB2]; ring
      _ = (1 - PowerSeries.X ^ 6) * bLengthGF 6 2 - PowerSeries.X ^ 7 * bLengthGF 6 1 -
          2 * PowerSeries.X ^ 8 := by rw [hC2]; ring
  have h34 : (1 - PowerSeries.X ^ 3) * bLengthGF 6 3 =
      2 * PowerSeries.X ^ 6 + PowerSeries.X ^ 5 * bLengthGF 6 1 +
        PowerSeries.X ^ 4 * bLengthGF 6 2 := by
    calc (1 - PowerSeries.X ^ 3) * bLengthGF 6 3
        = bLengthGF 6 3 - PowerSeries.X ^ 3 * bLengthGF 6 3 := by ring
      _ = bLengthGF 6 3 - cLengthGF 6 3 := by rw [hC3]
      _ = bLengthGF 6 4 := by rw [hB3]; ring
      _ = 2 * PowerSeries.X ^ 6 + PowerSeries.X ^ 5 * bLengthGF 6 1 +
          PowerSeries.X ^ 4 * bLengthGF 6 2 := by rw [hB4, hB5, hB6, hC4, hC5]
  have h12 : ((1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 6) - PowerSeries.X ^ 4) *
      bLengthGF 6 2 = 2 * PowerSeries.X ^ 6 + 2 * PowerSeries.X ^ 8 - 2 * PowerSeries.X ^ 11 +
        (PowerSeries.X ^ 5 + PowerSeries.X ^ 7 - PowerSeries.X ^ 10) * bLengthGF 6 1 := by
    calc ((1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 6) - PowerSeries.X ^ 4) * bLengthGF 6 2
        = (1 - PowerSeries.X ^ 3) * ((1 - PowerSeries.X ^ 6) * bLengthGF 6 2) -
            PowerSeries.X ^ 4 * bLengthGF 6 2 := by ring
      _ = (1 - PowerSeries.X ^ 3) * (bLengthGF 6 3 + PowerSeries.X ^ 7 * bLengthGF 6 1 +
            2 * PowerSeries.X ^ 8) - PowerSeries.X ^ 4 * bLengthGF 6 2 := by rw [h3]; ring
      _ = (1 - PowerSeries.X ^ 3) * bLengthGF 6 3 +
            (1 - PowerSeries.X ^ 3) * (PowerSeries.X ^ 7 * bLengthGF 6 1 + 2 * PowerSeries.X ^ 8) -
            PowerSeries.X ^ 4 * bLengthGF 6 2 := by ring
      _ = 2 * PowerSeries.X ^ 6 + 2 * PowerSeries.X ^ 8 - 2 * PowerSeries.X ^ 11 +
            (PowerSeries.X ^ 5 + PowerSeries.X ^ 7 - PowerSeries.X ^ 10) * bLengthGF 6 1 := by
          rw [h34]; ring
  calc bLengthGF 6 1 * i16Den
      = ((1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 6) - PowerSeries.X ^ 4) *
            ((1 - PowerSeries.X ^ 6) * bLengthGF 6 1) -
          (PowerSeries.X ^ 5 + PowerSeries.X ^ 7 - PowerSeries.X ^ 10) * bLengthGF 6 1 := by
          dsimp [i16Den]; ring
    _ = ((1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 6) - PowerSeries.X ^ 4) *
            (bLengthGF 6 2 + 2 * PowerSeries.X ^ 7) -
          (PowerSeries.X ^ 5 + PowerSeries.X ^ 7 - PowerSeries.X ^ 10) * bLengthGF 6 1 := by
          rw [h2]; ring
    _ = ((1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 6) - PowerSeries.X ^ 4) * bLengthGF 6 2 -
          (PowerSeries.X ^ 5 + PowerSeries.X ^ 7 - PowerSeries.X ^ 10) * bLengthGF 6 1 +
          ((1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 6) - PowerSeries.X ^ 4) *
            (2 * PowerSeries.X ^ 7) := by ring
    _ = b16Num := by rw [h12]; dsimp [b16Num]; ring

/-- Polynomial identity for `I_{\{1,6\}}(x)` (`\label{thm: 16Indec}`, line 1217):
`I_{\{1,6\}}(x) D_{1,6}(x) = (x + x^6) D_{1,6}(x) + N_{1,6}(x)`. -/
theorem indecompLengthGF_one_six_mul :
    indecompLengthGF {1, 6} *
        (1 - PowerSeries.X ^ 3 - PowerSeries.X ^ 4 - PowerSeries.X ^ 5 - 2 * PowerSeries.X ^ 6 -
          PowerSeries.X ^ 7 + 2 * PowerSeries.X ^ 9 + 2 * PowerSeries.X ^ 10 +
          PowerSeries.X ^ 12 - PowerSeries.X ^ 15) =
      (PowerSeries.X + PowerSeries.X ^ 6) *
          (1 - PowerSeries.X ^ 3 - PowerSeries.X ^ 4 - PowerSeries.X ^ 5 - 2 * PowerSeries.X ^ 6 -
            PowerSeries.X ^ 7 + 2 * PowerSeries.X ^ 9 + 2 * PowerSeries.X ^ 10 +
            PowerSeries.X ^ 12 - PowerSeries.X ^ 15) +
        (2 * PowerSeries.X ^ 6 + 2 * PowerSeries.X ^ 7 + 2 * PowerSeries.X ^ 8 -
          2 * PowerSeries.X ^ 10 - 4 * PowerSeries.X ^ 11 - 2 * PowerSeries.X ^ 13 +
          2 * PowerSeries.X ^ 16) := by
  rw [indecompLengthGF_one_j_eq_add_bLengthGF (by decide), add_mul]
  change (PowerSeries.X + PowerSeries.X ^ 6) * i16Den + bLengthGF 6 1 * i16Den =
    (PowerSeries.X + PowerSeries.X ^ 6) * i16Den + b16Num
  rw [bLengthGF_six_one_mul]

/-- Theorem 5.1 (`\label{thm: 16Indec}`, line 1217):
`I_{\{1,6\}}(x) = x + x^6 + \frac{2x^6 + 2x^7 + 2x^8 - 2x^{10} - 4x^{11} - 2x^{13} + 2x^{16}}
{1 - x^3 - x^4 - x^5 - 2x^6 - x^7 + 2x^9 + 2x^{10} + x^{12} - x^{15}}`. -/
theorem indecompLengthGF_one_six_eq :
    indecompLengthGF {1, 6} = PowerSeries.X + PowerSeries.X ^ 6 +
      (2 * PowerSeries.X ^ 6 + 2 * PowerSeries.X ^ 7 + 2 * PowerSeries.X ^ 8 -
        2 * PowerSeries.X ^ 10 - 4 * PowerSeries.X ^ 11 - 2 * PowerSeries.X ^ 13 +
        2 * PowerSeries.X ^ 16) *
        (1 - PowerSeries.X ^ 3 - PowerSeries.X ^ 4 - PowerSeries.X ^ 5 - 2 * PowerSeries.X ^ 6 -
          PowerSeries.X ^ 7 + 2 * PowerSeries.X ^ 9 + 2 * PowerSeries.X ^ 10 +
          PowerSeries.X ^ 12 - PowerSeries.X ^ 15)⁻¹ := by
  have hc : PowerSeries.constantCoeff i16Den ≠ 0 := by simp [i16Den]
  have hmul : indecompLengthGF {1, 6} * i16Den =
      (PowerSeries.X + PowerSeries.X ^ 6) * i16Den + b16Num := indecompLengthGF_one_six_mul
  change indecompLengthGF {1, 6} = PowerSeries.X + PowerSeries.X ^ 6 + b16Num * i16Den⁻¹
  rw [(PowerSeries.eq_mul_inv_iff_mul_eq hc).mpr hmul, add_mul,
    mul_assoc (PowerSeries.X + PowerSeries.X ^ 6), PowerSeries.mul_inv_cancel _ hc, mul_one]

/-- Theorem 5.1 (`\label{thm: 16Indec}`, line 1220): for any `c ≥ 1`,
`I_{\{c,6c\}}(x) = I_{\{1,6\}}(x^c)`. -/
theorem indecompLengthGF_one_six_scale {c : ℕ} (hc : 1 ≤ c) :
    indecompLengthGF {c, 6 * c} =
      PowerSeries.subst (PowerSeries.X ^ c : PowerSeries ℚ) (indecompLengthGF {1, 6}) := by
  have hset : ({c, 6 * c} : Set ℕ) = scalePartSet c {1, 6} := by ext x; simp [Nat.mul_comm]
  rw [hset, indecompLengthGF_scalePartSet (by omega)]

/-- Explicit scaled rational generating function for `I_{\{c,6c\}}(x)` (`c ≥ 1`). -/
theorem indecompLengthGF_one_six_scale_eq {c : ℕ} (hc : 1 ≤ c) :
    indecompLengthGF {c, 6 * c} = PowerSeries.X ^ c + PowerSeries.X ^ (6 * c) +
      (2 * PowerSeries.X ^ (6 * c) + 2 * PowerSeries.X ^ (7 * c) + 2 * PowerSeries.X ^ (8 * c) -
        2 * PowerSeries.X ^ (10 * c) - 4 * PowerSeries.X ^ (11 * c) -
        2 * PowerSeries.X ^ (13 * c) + 2 * PowerSeries.X ^ (16 * c)) *
        (1 - PowerSeries.X ^ (3 * c) - PowerSeries.X ^ (4 * c) - PowerSeries.X ^ (5 * c) -
          2 * PowerSeries.X ^ (6 * c) - PowerSeries.X ^ (7 * c) + 2 * PowerSeries.X ^ (9 * c) +
          2 * PowerSeries.X ^ (10 * c) + PowerSeries.X ^ (12 * c) -
          PowerSeries.X ^ (15 * c))⁻¹ := by
  have ha : PowerSeries.HasSubst (PowerSeries.X ^ c : PowerSeries ℚ) :=
    PowerSeries.HasSubst.X_pow (by omega)
  have hmul : indecompLengthGF {1, 6} * i16Den = (PowerSeries.X + PowerSeries.X ^ 6) * i16Den +
      b16Num := indecompLengthGF_one_six_mul
  rw [indecompLengthGF_one_six_scale hc, substPow₁_inv_eq (by omega) hmul (by simp [i16Den]),
    ← PowerSeries.coe_substAlgHom ha]
  have hD : PowerSeries.constantCoeff
      (PowerSeries.substAlgHom ha i16Den : PowerSeries ℚ) ≠ 0 := by
    rw [PowerSeries.coe_substAlgHom]
    simpa [PowerSeries.constantCoeff_subst_X_pow (by omega : c ≠ 0)] using
      (by simp [i16Den] : PowerSeries.constantCoeff i16Den ≠ 0)
  rw [map_add, map_mul, add_mul, mul_assoc (PowerSeries.substAlgHom ha _),
    PowerSeries.mul_inv_cancel _ hD, mul_one]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
    PowerSeries.coe_substAlgHom, PowerSeries.subst_X ha, ← pow_mul, b16Num, i16Den]
  simp only [Nat.mul_comm c 3, Nat.mul_comm c 4, Nat.mul_comm c 5, Nat.mul_comm c 6,
    Nat.mul_comm c 7, Nat.mul_comm c 8, Nat.mul_comm c 9, Nat.mul_comm c 10, Nat.mul_comm c 11,
    Nat.mul_comm c 12, Nat.mul_comm c 13, Nat.mul_comm c 15, Nat.mul_comm c 16]

/-- Recurrence for `i_n^{\{1,6\}}` (`n > 21`, `line 1256`), natural-number addition form:
`i_n + 2 i_{n-9} + 2 i_{n-10} + i_{n-12} = i_{n-3} + i_{n-4} + i_{n-5} + 2 i_{n-6} + i_{n-7} +
i_{n-15}`. -/
theorem indecompTotalCount_one_six_rec {n : ℕ} (hn : 22 ≤ n) :
    indecompTotalCount {1, 6} n + 2 * indecompTotalCount {1, 6} (n - 9) +
        2 * indecompTotalCount {1, 6} (n - 10) + indecompTotalCount {1, 6} (n - 12) =
      indecompTotalCount {1, 6} (n - 3) + indecompTotalCount {1, 6} (n - 4) +
        indecompTotalCount {1, 6} (n - 5) + 2 * indecompTotalCount {1, 6} (n - 6) +
        indecompTotalCount {1, 6} (n - 7) + indecompTotalCount {1, 6} (n - 15) := by
  have hm := congr_arg (PowerSeries.coeff n) indecompLengthGF_one_six_mul
  have hl : indecompLengthGF {1, 6} * i16Den =
      indecompLengthGF {1, 6} - PowerSeries.X ^ 3 * indecompLengthGF {1, 6} -
        PowerSeries.X ^ 4 * indecompLengthGF {1, 6} - PowerSeries.X ^ 5 * indecompLengthGF {1, 6} -
        PowerSeries.C 2 * (PowerSeries.X ^ 6 * indecompLengthGF {1, 6}) -
        PowerSeries.X ^ 7 * indecompLengthGF {1, 6} +
        PowerSeries.C 2 * (PowerSeries.X ^ 9 * indecompLengthGF {1, 6}) +
        PowerSeries.C 2 * (PowerSeries.X ^ 10 * indecompLengthGF {1, 6}) +
        PowerSeries.X ^ 12 * indecompLengthGF {1, 6} -
        PowerSeries.X ^ 15 * indecompLengthGF {1, 6} := by
    calc indecompLengthGF {1, 6} * i16Den
        = indecompLengthGF {1, 6} - PowerSeries.X ^ 3 * indecompLengthGF {1, 6} -
            PowerSeries.X ^ 4 * indecompLengthGF {1, 6} -
            PowerSeries.X ^ 5 * indecompLengthGF {1, 6} -
            2 * (PowerSeries.X ^ 6 * indecompLengthGF {1, 6}) -
            PowerSeries.X ^ 7 * indecompLengthGF {1, 6} +
            2 * (PowerSeries.X ^ 9 * indecompLengthGF {1, 6}) +
            2 * (PowerSeries.X ^ 10 * indecompLengthGF {1, 6}) +
            PowerSeries.X ^ 12 * indecompLengthGF {1, 6} -
            PowerSeries.X ^ 15 * indecompLengthGF {1, 6} := by dsimp [i16Den]; ring
      _ = _ := by simp only [← map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ)]
  have hr : (PowerSeries.X + PowerSeries.X ^ 6) * i16Den + b16Num =
      PowerSeries.X ^ 1 - PowerSeries.X ^ 4 - PowerSeries.X ^ 5 +
        PowerSeries.C 2 * PowerSeries.X ^ 6 + PowerSeries.X ^ 8 - PowerSeries.X ^ 9 -
        PowerSeries.X ^ 10 - PowerSeries.C 3 * PowerSeries.X ^ 11 -
        PowerSeries.C 2 * PowerSeries.X ^ 12 - PowerSeries.C 2 * PowerSeries.X ^ 13 +
        PowerSeries.C 2 * PowerSeries.X ^ 15 + PowerSeries.C 3 * PowerSeries.X ^ 16 +
        PowerSeries.X ^ 18 - PowerSeries.X ^ 21 := by
    calc (PowerSeries.X + PowerSeries.X ^ 6) * i16Den + b16Num
        = PowerSeries.X ^ 1 - PowerSeries.X ^ 4 - PowerSeries.X ^ 5 + 2 * PowerSeries.X ^ 6 +
            PowerSeries.X ^ 8 - PowerSeries.X ^ 9 - PowerSeries.X ^ 10 - 3 * PowerSeries.X ^ 11 -
            2 * PowerSeries.X ^ 12 - 2 * PowerSeries.X ^ 13 + 2 * PowerSeries.X ^ 15 +
            3 * PowerSeries.X ^ 16 + PowerSeries.X ^ 18 - PowerSeries.X ^ 21 := by
          dsimp [i16Den, b16Num]; ring
      _ = _ := by simp only [← map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ)]
  change PowerSeries.coeff n (indecompLengthGF {1, 6} * i16Den) =
    PowerSeries.coeff n ((PowerSeries.X + PowerSeries.X ^ 6) * i16Den + b16Num) at hm
  rw [hl, hr] at hm
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow, coeff_indecompLengthGF, show 3 ≤ n by omega, show 4 ≤ n by omega,
    show 5 ≤ n by omega, show 6 ≤ n by omega, show 7 ≤ n by omega, show 9 ≤ n by omega,
    show 10 ≤ n by omega, show 12 ≤ n by omega, show 15 ≤ n by omega, ↓reduceIte,
    show n ≠ 1 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 6 by omega,
    show n ≠ 8 by omega, show n ≠ 9 by omega, show n ≠ 10 by omega, show n ≠ 11 by omega,
    show n ≠ 12 by omega, show n ≠ 13 by omega, show n ≠ 15 by omega, show n ≠ 16 by omega,
    show n ≠ 18 by omega, show n ≠ 21 by omega, mul_zero, sub_zero, add_zero] at hm
  exact_mod_cast (by linarith :
    (indecompTotalCount {1, 6} n : ℚ) + 2 * indecompTotalCount {1, 6} (n - 9) +
        2 * indecompTotalCount {1, 6} (n - 10) + indecompTotalCount {1, 6} (n - 12) =
      indecompTotalCount {1, 6} (n - 3) + indecompTotalCount {1, 6} (n - 4) +
        indecompTotalCount {1, 6} (n - 5) + 2 * indecompTotalCount {1, 6} (n - 6) +
        indecompTotalCount {1, 6} (n - 7) + indecompTotalCount {1, 6} (n - 15))

/-- Integer-valued recurrence for `i_n^{\{1,6\}}` (`n > 21`, `line 1256`). -/
theorem indecompTotalCount_one_six_rec_int {n : ℕ} (hn : 22 ≤ n) :
    (indecompTotalCount {1, 6} n : ℤ) = indecompTotalCount {1, 6} (n - 3) +
      indecompTotalCount {1, 6} (n - 4) + indecompTotalCount {1, 6} (n - 5) +
      2 * indecompTotalCount {1, 6} (n - 6) + indecompTotalCount {1, 6} (n - 7) -
      2 * indecompTotalCount {1, 6} (n - 9) - 2 * indecompTotalCount {1, 6} (n - 10) -
      indecompTotalCount {1, 6} (n - 12) + indecompTotalCount {1, 6} (n - 15) := by
  have h := indecompTotalCount_one_six_rec hn; omega

/-- Polynomial identity for `A_{\{1,6\}}(x)` (`line 1266`):
`A_{\{1,6\}}(x) ((1 - x - 2x^3 + x^6) (1 + x^3 + x^4 + x^5 - 2x^6 - x^7 - 2x^9 - 2x^{10} +
x^{12} + x^{15})) = D_{1,6}(x)`. -/
theorem meanderLengthGF_one_six_mul :
    meanderLengthGF {1, 6} *
        ((1 - PowerSeries.X - 2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 6) *
          (1 + PowerSeries.X ^ 3 + PowerSeries.X ^ 4 + PowerSeries.X ^ 5 - 2 * PowerSeries.X ^ 6 -
            PowerSeries.X ^ 7 - 2 * PowerSeries.X ^ 9 - 2 * PowerSeries.X ^ 10 +
            PowerSeries.X ^ 12 + PowerSeries.X ^ 15)) =
      1 - PowerSeries.X ^ 3 - PowerSeries.X ^ 4 - PowerSeries.X ^ 5 - 2 * PowerSeries.X ^ 6 -
        PowerSeries.X ^ 7 + 2 * PowerSeries.X ^ 9 + 2 * PowerSeries.X ^ 10 + PowerSeries.X ^ 12 -
        PowerSeries.X ^ 15 := by
  have hmul : indecompLengthGF {1, 6} * i16Den =
      (PowerSeries.X + PowerSeries.X ^ 6) * i16Den + b16Num := indecompLengthGF_one_six_mul
  have hid : (1 - indecompLengthGF {1, 6}) * i16Den =
      (1 - PowerSeries.X - 2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 6) *
        (1 + PowerSeries.X ^ 3 + PowerSeries.X ^ 4 + PowerSeries.X ^ 5 - 2 * PowerSeries.X ^ 6 -
          PowerSeries.X ^ 7 - 2 * PowerSeries.X ^ 9 - 2 * PowerSeries.X ^ 10 +
          PowerSeries.X ^ 12 + PowerSeries.X ^ 15) := by
    calc (1 - indecompLengthGF {1, 6}) * i16Den
        = i16Den - indecompLengthGF {1, 6} * i16Den := by ring
      _ = i16Den - ((PowerSeries.X + PowerSeries.X ^ 6) * i16Den + b16Num) := by rw [hmul]
      _ = _ := by dsimp [i16Den, b16Num]; ring
  change meanderLengthGF {1, 6} * _ = i16Den
  calc meanderLengthGF {1, 6} * _
      = (meanderLengthGF {1, 6} * (1 - indecompLengthGF {1, 6})) * i16Den := by
          rw [← hid]; ring
    _ = i16Den := by rw [meanderLengthGF_mul_one_sub_indecompLengthGF, one_mul]

/-- Explicit rational generating function for `A_{\{1,6\}}(x)` (`line 1266`):
`A_{\{1,6\}}(x) = \frac{1 - x^3 - x^4 - x^5 - 2x^6 - x^7 + 2x^9 + 2x^{10} + x^{12} - x^{15}}
{(1 - x - 2x^3 + x^6)(1 + x^3 + x^4 + x^5 - 2x^6 - x^7 - 2x^9 - 2x^{10} + x^{12} + x^{15})}`. -/
theorem meanderLengthGF_one_six_eq :
    meanderLengthGF {1, 6} =
      (1 - PowerSeries.X ^ 3 - PowerSeries.X ^ 4 - PowerSeries.X ^ 5 - 2 * PowerSeries.X ^ 6 -
          PowerSeries.X ^ 7 + 2 * PowerSeries.X ^ 9 + 2 * PowerSeries.X ^ 10 +
          PowerSeries.X ^ 12 - PowerSeries.X ^ 15) *
        ((1 - PowerSeries.X - 2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 6) *
          (1 + PowerSeries.X ^ 3 + PowerSeries.X ^ 4 + PowerSeries.X ^ 5 - 2 * PowerSeries.X ^ 6 -
            PowerSeries.X ^ 7 - 2 * PowerSeries.X ^ 9 - 2 * PowerSeries.X ^ 10 +
            PowerSeries.X ^ 12 + PowerSeries.X ^ 15))⁻¹ := by
  have hc : PowerSeries.constantCoeff
      ((1 - PowerSeries.X - 2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 6) *
        (1 + PowerSeries.X ^ 3 + PowerSeries.X ^ 4 + PowerSeries.X ^ 5 - 2 * PowerSeries.X ^ 6 -
          PowerSeries.X ^ 7 - 2 * PowerSeries.X ^ 9 - 2 * PowerSeries.X ^ 10 +
          PowerSeries.X ^ 12 + PowerSeries.X ^ 15) : PowerSeries ℚ) ≠ 0 := by simp
  exact (PowerSeries.eq_mul_inv_iff_mul_eq hc).mpr meanderLengthGF_one_six_mul

/-! ### Exact `c_n^3` formula (`line 1228`) -/

/-- Exact univariate generating-function identity for `C_6^3(x)`:
`C_6^3(x) = (x^3 - 2x^9 - x^{10} + x^{15}) I_{\{1,6\}}(x) - x^4 - x^9 - x^{11} + 2x^{15} +
2x^{16} - x^{21}`. -/
theorem cLengthGF_six_three_eq :
    cLengthGF 6 3 =
      (PowerSeries.X ^ 3 - 2 * PowerSeries.X ^ 9 - PowerSeries.X ^ 10 + PowerSeries.X ^ 15) *
          indecompLengthGF {1, 6} -
        PowerSeries.X ^ 4 - PowerSeries.X ^ 9 - PowerSeries.X ^ 11 + 2 * PowerSeries.X ^ 15 +
        2 * PowerSeries.X ^ 16 - PowerSeries.X ^ 21 := by
  have hI : bLengthGF 6 1 = indecompLengthGF {1, 6} - PowerSeries.X - PowerSeries.X ^ 6 := by
    rw [indecompLengthGF_one_j_eq_add_bLengthGF (by decide)]; ring
  have hB1 : bLengthGF 6 1 = bLengthGF 6 2 + cLengthGF 6 1 :=
    bLengthGF_eq_succ_add (by decide) (by decide) (by decide)
  have hB2 : bLengthGF 6 2 = bLengthGF 6 3 + cLengthGF 6 2 :=
    bLengthGF_eq_succ_add (by decide) (by decide) (by decide)
  have hC1 : cLengthGF 6 1 = 2 * PowerSeries.X ^ 7 + PowerSeries.X ^ 6 * bLengthGF 6 1 := by
    simpa using cLengthGF_lt_half (j := 6) (ℓ := 1) (by decide) (by decide) (by decide)
  have hC2 : cLengthGF 6 2 = 2 * PowerSeries.X ^ 8 +
      (PowerSeries.X ^ 7 * bLengthGF 6 1 + PowerSeries.X ^ 6 * bLengthGF 6 2) := by
    have h := cLengthGF_lt_half (j := 6) (ℓ := 2) (by decide) (by decide) (by decide)
    rwa [show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide)] at h
  have hC3 : cLengthGF 6 3 = PowerSeries.X ^ 3 * bLengthGF 6 3 := by
    simpa using cLengthGF_ge_half (j := 6) (ℓ := 3) (by decide) (by decide) (by decide)
  have h2 : bLengthGF 6 2 = (1 - PowerSeries.X ^ 6) * bLengthGF 6 1 - 2 * PowerSeries.X ^ 7 := by
    calc bLengthGF 6 2 = bLengthGF 6 1 - cLengthGF 6 1 := by rw [hB1]; ring
      _ = (1 - PowerSeries.X ^ 6) * bLengthGF 6 1 - 2 * PowerSeries.X ^ 7 := by rw [hC1]; ring
  have h3 : bLengthGF 6 3 =
      (1 - PowerSeries.X ^ 6) * bLengthGF 6 2 - PowerSeries.X ^ 7 * bLengthGF 6 1 -
        2 * PowerSeries.X ^ 8 := by
    calc bLengthGF 6 3 = bLengthGF 6 2 - cLengthGF 6 2 := by rw [hB2]; ring
      _ = (1 - PowerSeries.X ^ 6) * bLengthGF 6 2 - PowerSeries.X ^ 7 * bLengthGF 6 1 -
          2 * PowerSeries.X ^ 8 := by rw [hC2]; ring
  rw [hC3, h3, h2, hI]; ring

/-- Proof formula for `c_n^3(\{1, 6\})` (`n > 21`, `line 1228`, matching the commented derivation
in `lines 1239–1244`): `c_n^3 + 2 i_{n-9} + i_{n-10} = i_{n-3} + i_{n-15}`. -/
theorem cTotalCount_six_three_eq {n : ℕ} (hn : 22 ≤ n) :
    cTotalCount 6 3 n + 2 * indecompTotalCount {1, 6} (n - 9) +
        indecompTotalCount {1, 6} (n - 10) =
      indecompTotalCount {1, 6} (n - 3) + indecompTotalCount {1, 6} (n - 15) := by
  have hm := congr_arg (PowerSeries.coeff n) cLengthGF_six_three_eq
  have hr : (PowerSeries.X ^ 3 - 2 * PowerSeries.X ^ 9 - PowerSeries.X ^ 10 + PowerSeries.X ^ 15) *
        indecompLengthGF {1, 6} - PowerSeries.X ^ 4 - PowerSeries.X ^ 9 - PowerSeries.X ^ 11 +
        2 * PowerSeries.X ^ 15 + 2 * PowerSeries.X ^ 16 - PowerSeries.X ^ 21 =
      PowerSeries.X ^ 3 * indecompLengthGF {1, 6} -
        PowerSeries.C 2 * (PowerSeries.X ^ 9 * indecompLengthGF {1, 6}) -
        PowerSeries.X ^ 10 * indecompLengthGF {1, 6} +
        PowerSeries.X ^ 15 * indecompLengthGF {1, 6} - PowerSeries.X ^ 4 - PowerSeries.X ^ 9 -
        PowerSeries.X ^ 11 + PowerSeries.C 2 * PowerSeries.X ^ 15 +
        PowerSeries.C 2 * PowerSeries.X ^ 16 - PowerSeries.X ^ 21 := by
    simp only [← map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ)]; ring
  rw [hr] at hm
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow, coeff_cLengthGF, coeff_indecompLengthGF, show 3 ≤ n by omega,
    show 9 ≤ n by omega, show 10 ≤ n by omega, show 15 ≤ n by omega, ↓reduceIte,
    show n ≠ 4 by omega, show n ≠ 9 by omega, show n ≠ 11 by omega, show n ≠ 15 by omega,
    show n ≠ 16 by omega, show n ≠ 21 by omega, mul_zero, sub_zero, add_zero] at hm
  exact_mod_cast (by linarith :
    (cTotalCount 6 3 n : ℚ) + 2 * indecompTotalCount {1, 6} (n - 9) +
        indecompTotalCount {1, 6} (n - 10) =
      indecompTotalCount {1, 6} (n - 3) + indecompTotalCount {1, 6} (n - 15))

end Papers.arxiv_2512_05890
end
