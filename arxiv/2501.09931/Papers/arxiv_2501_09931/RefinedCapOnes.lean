module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck, "Further Results for the
   Capacity Statistic Distribution on Compositions of 1's and 2's", arXiv:2501.09931 (v1),
   https://arxiv.org/abs/2501.09931. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.ModEq
public import Papers.arxiv_2501_09931.JointSeries
public import Papers.arxiv_2501_09931.BinaryBlocks

import Mathlib.Tactic.Ring

/-!
# Refined Capacity and Ones-Count Enumeration on Binary Compositions

Combinatorial and algebraic generating-function proofs for Theorem 8 (`\mathcal{B}_{n,k,j}`,
`{1, 2}`-compositions of `n` with capacity `k` and `j` parts equal to `1`) and the Section 3
Remark deriving Theorem 1 for $w(n, k)$ from Section 3 of Mark Shattuck, *Further Results for
the Capacity Statistic Distribution on Compositions of 1's and 2's* (`arXiv:2501.09931v1`),
formalized under standard Lean axioms.

## Main declarations

* `card_binCompositionsCapOnes_zero_self`, `card_binCompositionsCapOnes_zero`,
  `card_binCompositionsCapOnes_pos`: combinatorial bijections for Theorem 8.
* `jointGenSeries_one_decomp`, `coeff_coeff_jointGenSeries_one`,
  `coeff_coeff_jointGenSeries_one_eq`, `card_binCompositionsCapOnes_zero_self_of_gf`,
  `card_binCompositionsCapOnes_zero_of_gf`, `card_binCompositionsCapOnes_pos_of_gf`:
  three-term decomposition of $F(x, y; p, 1)$ and GF coefficient proofs of Theorem 8.
* `w_eq_sum_choose_of_refinedCapOnes`: binomial sum for $w(n, k)$ (`5 ≤ n`, `1 ≤ k ≤ n - 4`).

## Source correspondence

* Section 3, Theorem 8, `(25)` (`main.tex`, lines 442–462): `card_binCompositionsCapOnes_*`,
  `jointGenSeries_one_decomp`, `coeff_coeff_jointGenSeries_one*`.
* Section 3, Remark deriving `(7)` (`main.tex`, line 486): `w_eq_sum_choose_of_refinedCapOnes`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_09931

/-! ### Combinatorial enumeration of $\mathcal{B}_{n,k,j}$ -/

private lemma isBin_rep (m c : ℕ) (hc : c = 1 ∨ c = 2) :
    ∀ b ∈ List.replicate m c, b = 1 ∨ b = 2 := fun _ h ↦ (List.eq_of_mem_replicate h).symm ▸ hc

private lemma isBin_app {l₁ l₂ : List ℕ} (h₁ : ∀ b ∈ l₁, b = 1 ∨ b = 2)
    (h₂ : ∀ b ∈ l₂, b = 1 ∨ b = 2) : ∀ b ∈ l₁ ++ l₂, b = 1 ∨ b = 2 :=
  fun b h ↦ (List.mem_append.mp h).elim (h₁ b) (h₂ b)

private lemma listCap_rep_one_two_one (a r b : ℕ) :
    listCap (List.replicate a 1 ++ List.replicate r 2 ++ List.replicate b 1) = 0 := by
  have hr := isBin_rep r 2 (Or.inr rfl)
  rw [List.append_assoc, listCap_replicate_one_append (isBin_app hr (isBin_rep b 1 (Or.inl rfl))),
    listCap_append_replicate_one hr]
  rcases r with _ | _ | r'
  · rfl
  · exact listCap_eq_zero_of_count_two_le_one hr (by simp)
  · have hrep : List.replicate (r' + 1 + 1) 2 = [2] ++ List.replicate r' 2 ++ [2] := by
      rw [List.replicate_succ, List.replicate_succ', List.singleton_append]; rfl
    rw [hrep, listCap_two_append_two (isBin_rep r' 2 (Or.inr rfl))]
    exact List.count_eq_zero.mpr fun h ↦ by have := List.eq_of_mem_replicate h; omega

private lemma rep_one_two_one_inj {a₁ a₂ r₁ r₂ b₁ b₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (h : List.replicate a₁ 1 ++ List.replicate r₁ 2 ++ List.replicate b₁ 1 =
      List.replicate a₂ 1 ++ List.replicate r₂ 2 ++ List.replicate b₂ 1) : a₁ = a₂ := by
  obtain ⟨r₁', rfl⟩ := Nat.exists_eq_add_of_le' hr₁
  obtain ⟨r₂', rfl⟩ := Nat.exists_eq_add_of_le' hr₂
  have htw : ∀ a t, (List.replicate a 1 ++ 2 :: t).takeWhile (· == 1) = List.replicate a 1 := by
    intro a t
    rw [List.takeWhile_append_of_pos (fun _ hx ↦ by rw [List.eq_of_mem_replicate hx]; rfl)]
    simp
  simpa [List.append_assoc, List.replicate_succ, htw] using
    congrArg (fun l ↦ (l.takeWhile (· == 1)).length) h

private lemma card_binCompositions_dropLast {n k u : ℕ} (hu : u = 1 ∨ u = 2)
    (hku : (if u = 1 then 1 else 0) ≤ k) (hn : u ≤ n) :
    ((binCompositions n).filter (fun α ↦ tau α = k ∧ α.blocks.getLast? = some u)).card =
      ((binCompositions (n - u)).filter
        (fun β ↦ tau β = k - (if u = 1 then 1 else 0))).card := by
  refine Finset.card_bij (fun α hα ↦ mkComposition α.blocks.dropLast
      (fun _ hb ↦ α.blocks_pos (List.dropLast_subset _ hb)) (by
        obtain ⟨l', hl'⟩ := List.getLast?_eq_some_iff.mp (Finset.mem_filter.mp hα).2.2
        have hs := hl' ▸ α.blocks_sum
        rw [hl', List.dropLast_concat]; simp at hs; omega)) ?_ ?_ ?_
  · intro α hα; obtain ⟨hbin, htau, hlast⟩ := Finset.mem_filter.mp hα
    obtain ⟨l', hl'⟩ := List.getLast?_eq_some_iff.mp hlast
    rw [Finset.mem_filter, mem_binCompositions_iff, tau_def (mkComposition _ _ _),
      blocks_mkComposition, hl', List.dropLast_concat]
    rw [tau_def, hl', List.count_append] at htau
    refine ⟨fun b hb ↦ (mem_binCompositions_iff α).mp hbin b (hl' ▸ List.mem_append_left _ hb), ?_⟩
    rcases hu with rfl | rfl
    · rw [show ([1] : List ℕ).count 1 = 1 by decide] at htau; simp only [↓reduceIte]; omega
    · rw [show ([2] : List ℕ).count 1 = 0 by decide] at htau
      simp only [OfNat.ofNat_ne_one, ↓reduceIte, Nat.sub_zero]; omega
  · intro α₁ hα₁ α₂ hα₂ heq
    obtain ⟨l₁, hl₁⟩ := List.getLast?_eq_some_iff.mp (Finset.mem_filter.mp hα₁).2.2
    obtain ⟨l₂, hl₂⟩ := List.getLast?_eq_some_iff.mp (Finset.mem_filter.mp hα₂).2.2
    have hbl := congrArg Composition.blocks heq
    simp only [blocks_mkComposition, hl₁, hl₂, List.dropLast_concat] at hbl
    exact Composition.ext (by rw [hl₁, hl₂, hbl])
  · intro β hβ; obtain ⟨hbin, htau⟩ := Finset.mem_filter.mp hβ
    refine ⟨mkComposition (β.blocks ++ [u])
      (fun b hb ↦ (List.mem_append.mp hb).elim (fun h ↦ β.blocks_pos h)
        (fun h ↦ by rw [List.mem_singleton.mp h]; rcases hu with rfl | rfl <;> omega))
      (by simp [β.blocks_sum, Nat.sub_add_cancel hn]), ?_, Composition.ext (by simp)⟩
    rw [Finset.mem_filter, mem_binCompositions_iff, tau_def (mkComposition _ _ _),
      blocks_mkComposition, List.getLast?_eq_some_iff]
    refine ⟨fun b hb ↦ (List.mem_append.mp hb).elim ((mem_binCompositions_iff β).mp hbin b)
      (fun h ↦ by rw [List.mem_singleton.mp h]; exact hu), ⟨?_, ⟨β.blocks, rfl⟩⟩⟩
    rw [List.count_append, ← tau_def, htau]
    rcases hu with rfl | rfl
    · simp only [List.count_singleton_self, ↓reduceIte] at hku ⊢; omega
    · simp

private lemma card_binCompositions_tau_aux (r k : ℕ) :
    ((binCompositions (k + 2 * r)).filter (fun α ↦ tau α = k)).card = (r + k).choose k := by
  induction r generalizing k with
  | zero =>
    have heq : (binCompositions k).filter (fun α ↦ tau α = k) = {onesComp k} := by
      ext α; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hbin, htau⟩ ↦ eq_onesComp_of_two_notMem hbin (List.count_eq_zero.mp
        (by have := tau_add_two_mul_count_two hbin; omega)), fun h ↦ h ▸
        ⟨onesComp_mem_binCompositions k, by simp [tau_def, blocks_onesComp]⟩⟩
    simp [heq]
  | succ r ih =>
    induction k with
    | zero =>
      have heq : (binCompositions (2 * (r + 1))).filter (fun α ↦ tau α = 0) =
          {mkComposition (List.replicate (r + 1) 2)
            (fun _ hb ↦ by rw [List.eq_of_mem_replicate hb]; omega)
            (by simp [List.sum_replicate]; omega)} := by
        ext α; simp only [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨hbin, htau⟩ ↦ ?_, fun h ↦ h ▸ ⟨(mem_binCompositions_iff _).mpr
          (isBin_rep _ 2 (Or.inr rfl)), List.count_eq_zero.mpr fun h1 ↦ by
            have := List.eq_of_mem_replicate h1; omega⟩⟩
        have hc2 : α.blocks.count 2 = r + 1 := by have := tau_add_two_mul_count_two hbin; omega
        have hrep : α.blocks = List.replicate α.blocks.length 2 := List.eq_replicate_iff.mpr
          ⟨rfl, fun x hx ↦ ((mem_binCompositions_iff α).mp hbin x hx).resolve_left
            fun hx1 ↦ (List.count_eq_zero.mp htau) (hx1 ▸ hx)⟩
        have hlen : α.blocks.length = r + 1 := by rwa [hrep, List.count_replicate_self] at hc2
        exact Composition.ext (hrep.trans (by rw [hlen, blocks_mkComposition]))
      rw [Nat.zero_add, heq, Finset.card_singleton]; simp
    | succ k ihk =>
      let n := k + 1 + 2 * (r + 1)
      let S1 := (binCompositions n).filter (fun α ↦ tau α = k + 1 ∧ α.blocks.getLast? = some 1)
      let S2 := (binCompositions n).filter (fun α ↦ tau α = k + 1 ∧ α.blocks.getLast? = some 2)
      have hunion : (binCompositions n).filter (fun α ↦ tau α = k + 1) = S1 ∪ S2 := by
        ext α; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun ⟨hbin, htau⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ ⟨h.1, h.2.1⟩) (fun h ↦ ⟨h.1, h.2.1⟩)⟩
        have hne : α.blocks ≠ [] := fun hnil ↦ by
          have hs := α.blocks_sum; rw [hnil, List.sum_nil] at hs; omega
        rcases (mem_binCompositions_iff α).mp hbin _ (List.getLast_mem hne) with h1 | h2
        · exact Or.inl ⟨hbin, htau, (List.getLast?_eq_some_getLast hne).trans (by rw [h1])⟩
        · exact Or.inr ⟨hbin, htau, (List.getLast?_eq_some_getLast hne).trans (by rw [h2])⟩
      have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2; simp at this
      have hc1 : S1.card = ((r + 1) + k).choose k := by
        dsimp only [S1]; rw [card_binCompositions_dropLast (Or.inl rfl) (by simp) (by omega)]
        simp only [↓reduceIte, Nat.add_sub_cancel]; rw [show n - 1 = k + 2 * (r + 1) by omega, ihk]
      have hc2 : S2.card = (r + (k + 1)).choose (k + 1) := by
        dsimp only [S2]; rw [card_binCompositions_dropLast (Or.inr rfl) (by simp) (by omega)]
        simp only [OfNat.ofNat_ne_one, ↓reduceIte, Nat.sub_zero]
        rw [show n - 2 = k + 1 + 2 * r by omega, ih (k + 1)]
      change ((binCompositions n).filter (fun α ↦ tau α = k + 1)).card = _
      rw [hunion, Finset.card_union_of_disjoint hdisj, hc1, hc2,
        show (r + 1) + (k + 1) = (r + k + 1) + 1 by omega,
        show (r + 1) + k = r + k + 1 by omega, show r + (k + 1) = r + k + 1 by omega,
        Nat.choose_succ_succ (r + k + 1) k]

/-- For every `n`, the unique `{1, 2}`-composition of `n` with `n` parts equal to `1` has water
capacity `0`, so `(binCompositionsCapOnes n 0 n).card = 1`. -/
@[simp]
theorem card_binCompositionsCapOnes_zero_self (n : ℕ) :
    (binCompositionsCapOnes n 0 n).card = 1 := by
  have heq : binCompositionsCapOnes n 0 n = {onesComp n} := by
    ext π
    simp only [mem_binCompositionsCapOnes_iff, mem_binCompositionsCap_iff, Finset.mem_singleton]
    exact ⟨fun ⟨⟨hbin, _⟩, htau⟩ ↦ eq_onesComp_of_two_notMem hbin (List.count_eq_zero.mp
      (by have := tau_add_two_mul_count_two hbin; omega)), fun h ↦ h ▸
      ⟨⟨onesComp_mem_binCompositions n, cap_onesComp n⟩, by simp [tau_def, blocks_onesComp]⟩⟩
  rw [heq, Finset.card_singleton]

/-- For `j + 2 ≤ n` and `n ≡ j [MOD 2]`, the number of `{1, 2}`-compositions of `n` with capacity
`0` and `j` parts equal to `1` is `j + 1`. -/
theorem card_binCompositionsCapOnes_zero {n j : ℕ} (hn : j + 2 ≤ n) (hmod : n ≡ j [MOD 2]) :
    (binCompositionsCapOnes n 0 j).card = j + 1 := by
  let r := (n - j) / 2
  have hr_pos : 1 ≤ r := by rw [Nat.ModEq] at hmod; omega
  have hr_eq : j + 2 * r = n := by rw [Nat.ModEq] at hmod; omega
  rw [← Finset.card_range (j + 1)]
  refine (Finset.card_bij
    (fun a ha ↦ mkComposition (List.replicate a 1 ++ List.replicate r 2 ++ List.replicate (j - a) 1)
      (fun _ hb ↦ by
        rcases isBin_app (isBin_app (isBin_rep a 1 (Or.inl rfl)) (isBin_rep r 2 (Or.inr rfl)))
          (isBin_rep (j - a) 1 (Or.inl rfl)) _ hb with rfl | rfl <;> omega)
      (by rw [Finset.mem_range] at ha; simp [List.sum_replicate]; omega)) ?_ ?_ ?_).symm
  · intro a ha; rw [Finset.mem_range] at ha
    rw [mem_binCompositionsCapOnes_iff, mem_binCompositionsCap_iff, mem_binCompositions_iff,
      cap_eq_listCap, tau_def, blocks_mkComposition]
    refine ⟨⟨isBin_app (isBin_app (isBin_rep a 1 (Or.inl rfl)) (isBin_rep r 2 (Or.inr rfl)))
      (isBin_rep (j - a) 1 (Or.inl rfl)), listCap_rep_one_two_one a r (j - a)⟩, ?_⟩
    have hc2 : (List.replicate r 2).count 1 = 0 :=
      List.count_eq_zero.mpr fun h ↦ by have := List.eq_of_mem_replicate h; omega
    simp [List.count_append, hc2]; omega
  · intro _ _ _ _ heq; exact rep_one_two_one_inj hr_pos hr_pos
      (by simpa [blocks_mkComposition] using congrArg Composition.blocks heq)
  · intro π hπ; rw [mem_binCompositionsCapOnes_iff, mem_binCompositionsCap_iff] at hπ
    obtain ⟨⟨hbin, hcap⟩, htau⟩ := hπ
    have hcnt2 : π.blocks.count 2 = r := by have := tau_add_two_mul_count_two hbin; omega
    rcases Nat.eq_or_lt_of_le hr_pos with hr1 | hr2
    · rcases binCompositions_trailing_ones hbin with rfl | ⟨l', b, hblk, hl', hc1⟩
      · rw [blocks_onesComp, List.count_replicate] at hcnt2; simp at hcnt2; omega
      · rcases binList_trailing_ones l' hl' with ⟨hl'_eq, _⟩ | ⟨_, _, _, _, hc'⟩
        · have hs := π.blocks_sum; rw [hblk, hl'_eq] at hs; simp [List.sum_replicate] at hs
          refine ⟨l'.length, Finset.mem_range.mpr (by omega), Composition.ext ?_⟩
          rw [blocks_mkComposition, hblk, ← hr1, List.replicate_one,
            show j - l'.length = b by omega, ← hl'_eq]
        · omega
    · obtain ⟨a, b, α, hbl_eq, hα⟩ := binCompositions_outer_ones_two_mid_two hbin (by omega)
      have hα1 : α.count 1 = 0 := by rw [← cap_outer_ones_two_mid_two hα hbl_eq]; exact hcap
      have hα_rep : α = List.replicate α.length 2 := List.eq_replicate_iff.mpr
        ⟨rfl, fun x hx ↦ (hα x hx).resolve_left fun hx1 ↦ (List.count_eq_zero.mp hα1) (hx1 ▸ hx)⟩
      have hlen : α.length + 2 = r := by
        rw [hbl_eq, hα_rep] at hcnt2; simp [List.count_append, List.count_replicate] at hcnt2; omega
      have hab : a + b = j := by
        rw [tau_def, hbl_eq, hα_rep] at htau
        simp [List.count_append, List.count_replicate] at htau; omega
      refine ⟨a, Finset.mem_range.mpr (by omega), Composition.ext ?_⟩
      rw [blocks_mkComposition, hbl_eq, show j - a = b by omega, ← hlen,
        show List.replicate (α.length + 2) 2 = [2] ++ List.replicate α.length 2 ++ [2] by
          rw [List.replicate_succ, List.replicate_succ', List.singleton_append]; rfl]
      conv_rhs => rw [hα_rep]
      simp [List.append_assoc]

/-- For `1 ≤ k ≤ j`, `j + 4 ≤ n`, and `n ≡ j [MOD 2]`, the number of `{1, 2}`-compositions of `n`
with water capacity `k` and `j` parts equal to `1` is
$(j - k + 1) \binom{(n - j - 4)/2 + k}{k}$. -/
theorem card_binCompositionsCapOnes_pos {n j k : ℕ} (hk : 1 ≤ k) (hjk : k ≤ j) (hn : j + 4 ≤ n)
    (hmod : n ≡ j [MOD 2]) :
    (binCompositionsCapOnes n k j).card = (j - k + 1) * ((n - j - 4) / 2 + k).choose k := by
  have hm : k + 2 * ((n - j - 4) / 2) = n - j - 4 + k := by rw [Nat.ModEq] at hmod; omega
  have haux : ((binCompositions (n - j - 4 + k)).filter (fun α ↦ tau α = k)).card =
      ((n - j - 4) / 2 + k).choose k := by
    conv_lhs => rw [← hm]
    exact card_binCompositions_tau_aux ((n - j - 4) / 2) k
  rw [← haux, ← Finset.card_range (j - k + 1), ← Finset.card_product]
  refine (Finset.card_bij
    (fun (p : ℕ × Composition (n - j - 4 + k)) hp ↦ mkComposition
      (List.replicate p.1 1 ++ [2] ++ p.2.blocks ++ [2] ++ List.replicate (j - k - p.1) 1)
      (fun _ hb ↦ by
        simp only [List.mem_append, List.mem_singleton] at hb
        rcases hb with (((hb1 | rfl) | hbα) | rfl) | hb2 <;>
          [exact (List.eq_of_mem_replicate hb1).symm ▸ Nat.one_pos; omega; exact p.2.blocks_pos hbα;
           omega; exact (List.eq_of_mem_replicate hb2).symm ▸ Nat.one_pos])
      (by rw [Finset.mem_product, Finset.mem_range] at hp
          simp [List.sum_replicate, p.2.blocks_sum]; omega)) ?_ ?_ ?_).symm
  · rintro ⟨a, α⟩ hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, mem_binCompositions_iff] at hp
    obtain ⟨ha, hα_bin, hα_tau⟩ := hp
    rw [mem_binCompositionsCapOnes_iff, mem_binCompositionsCap_iff, mem_binCompositions_iff,
      cap_eq_listCap, tau_def, blocks_mkComposition]
    refine ⟨⟨isBin_app (isBin_app (isBin_app (isBin_app (isBin_rep a 1 (Or.inl rfl))
      (isBin_rep 1 2 (Or.inr rfl))) hα_bin) (isBin_rep 1 2 (Or.inr rfl)))
      (isBin_rep (j - k - a) 1 (Or.inl rfl)),
      by rw [listCap_two_mid_two hα_bin, ← tau_def, hα_tau]⟩,
      by simp [List.count_append, ← tau_def, hα_tau]; omega⟩
  · rintro ⟨a₁, α₁⟩ _ ⟨a₂, α₂⟩ _ heq
    obtain ⟨ha, _, hα⟩ := outer_ones_two_mid_two_inj
      (by simpa [blocks_mkComposition] using congrArg Composition.blocks heq)
    exact Prod.ext ha (Composition.ext hα)
  · intro π hπ; rw [mem_binCompositionsCapOnes_iff, mem_binCompositionsCap_iff] at hπ
    obtain ⟨⟨hbin, hcap⟩, htau⟩ := hπ
    have hc2 : 2 ≤ π.blocks.count 2 := by
      by_contra! hc
      have h0 := listCap_eq_zero_of_count_two_le_one
        ((mem_binCompositions_iff π).mp hbin) (by omega)
      rw [cap_eq_listCap, h0] at hcap; omega
    obtain ⟨a, b, α, hbl_eq, hα⟩ := binCompositions_outer_ones_two_mid_two hbin hc2
    have hα1 : α.count 1 = k := by rw [← cap_outer_ones_two_mid_two hα hbl_eq]; exact hcap
    have hab : a + b = j - k := by
      rw [tau_def, hbl_eq] at htau; simp [List.count_append, hα1] at htau; omega
    have hα_sum : α.sum = n - j - 4 + k := by
      have hs := π.blocks_sum; rw [hbl_eq] at hs; simp [List.sum_replicate] at hs; omega
    refine ⟨(a, mkComposition α (fun x hx ↦ by rcases hα x hx with rfl | rfl <;> omega) hα_sum),
      ?_, Composition.ext ?_⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, mem_binCompositions_iff]
      exact ⟨by omega, hα, hα1⟩
    · simp [blocks_mkComposition, hbl_eq, show j - k - a = b by omega]

/-! ### Algebraic generating-function proof of the refined formula -/

private lemma eq_of_mul_eq {A : Type*} [CommRing A] {a b u : PowerSeries A}
    (hu : PowerSeries.constantCoeff u = 1) (h : a * u = b * u) : a = b := by
  calc a = a * (u * PowerSeries.invOfUnit u 1) := by rw [PowerSeries.mul_invOfUnit u 1 hu, mul_one]
    _ = b * (u * PowerSeries.invOfUnit u 1) := by rw [← mul_assoc, h, mul_assoc]
    _ = b := by rw [PowerSeries.mul_invOfUnit u 1 hu, mul_one]

private lemma eq_mul_invOfUnit_of_mul_eq {A : Type*} [CommRing A] {a b u : PowerSeries A}
    (hu : PowerSeries.constantCoeff u = 1) (h : a * u = b) : a = b * PowerSeries.invOfUnit u 1 :=
  eq_of_mul_eq hu (by rw [h, mul_assoc, PowerSeries.invOfUnit_mul u 1 hu, mul_one])

private lemma invOfUnit_mul_eq {A : Type*} [CommRing A] {u v : PowerSeries A}
    (hu : PowerSeries.constantCoeff u = 1) (hv : PowerSeries.constantCoeff v = 1) :
    PowerSeries.invOfUnit (u * v) 1 = PowerSeries.invOfUnit u 1 * PowerSeries.invOfUnit v 1 := by
  symm; refine (eq_mul_invOfUnit_of_mul_eq (by simp [hu, hv]) ?_).trans (one_mul _)
  rw [show PowerSeries.invOfUnit u 1 * PowerSeries.invOfUnit v 1 * (u * v) =
    (PowerSeries.invOfUnit u 1 * u) * (PowerSeries.invOfUnit v 1 * v) by ring,
    PowerSeries.invOfUnit_mul u 1 hu, PowerSeries.invOfUnit_mul v 1 hv, one_mul]

private lemma invOfUnit_pow_eq {A : Type*} [CommRing A] {u : PowerSeries A}
    (hu : PowerSeries.constantCoeff u = 1) :
    ∀ m : ℕ, PowerSeries.invOfUnit (u ^ m) 1 = PowerSeries.invOfUnit u 1 ^ m
  | 0 => by rw [pow_zero, pow_zero]; exact
      ((eq_mul_invOfUnit_of_mul_eq (by simp) (one_mul 1)).trans (one_mul _)).symm
  | m + 1 => by
    rw [pow_succ, pow_succ, invOfUnit_mul_eq (by simp [hu]) hu, invOfUnit_pow_eq hu m]

private lemma map_invOfUnit {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {u : PowerSeries A} (hu : PowerSeries.constantCoeff u = 1) :
    PowerSeries.map f (PowerSeries.invOfUnit u 1) =
      PowerSeries.invOfUnit (PowerSeries.map f u) 1 := by
  have hu' : PowerSeries.constantCoeff (PowerSeries.map f u) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hu, map_one]
  refine (eq_mul_invOfUnit_of_mul_eq hu' ?_).trans (one_mul _)
  rw [← map_mul, PowerSeries.invOfUnit_mul u 1 hu, map_one]

private lemma coeff_invOfUnit_one_sub_C_mul_X {A : Type*} [CommRing A] (a : A) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X) 1) =
      a ^ n := by
  have heq : PowerSeries.mk (fun m ↦ a ^ m) =
      PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X) 1 := by
    refine (eq_mul_invOfUnit_of_mul_eq (by simp) ?_).trans (one_mul _)
    ext m; cases m with
    | zero => simp
    | succ m =>
      rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk,
        show PowerSeries.mk (fun k ↦ a ^ k) * (PowerSeries.C a * PowerSeries.X) =
          PowerSeries.C a * (PowerSeries.X * PowerSeries.mk (fun k ↦ a ^ k)) by ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, pow_succ',
        sub_self, PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)]
  rw [← heq, PowerSeries.coeff_mk]

private lemma coeff_invOfUnit_one_sub_C_mul_X_sq {A : Type*} [CommRing A] (a : A) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.invOfUnit ((1 - PowerSeries.C a * PowerSeries.X) ^ 2) 1) =
      ((n + 1 : ℕ) : A) * a ^ n := by
  rw [invOfUnit_pow_eq (by simp) 2, sq, PowerSeries.coeff_mul]
  have hterm : ∀ ab ∈ Finset.antidiagonal n,
      PowerSeries.coeff ab.1 (PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X) 1) *
        PowerSeries.coeff ab.2 (PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X) 1) =
      a ^ n := fun ab hab ↦ by
    rw [coeff_invOfUnit_one_sub_C_mul_X, coeff_invOfUnit_one_sub_C_mul_X, ← pow_add,
      Finset.mem_antidiagonal.mp hab]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]

private lemma coeff_invOfUnit_one_sub_X_sq_pow {A : Type*} [CommRing A] (k m : ℕ) :
    PowerSeries.coeff m
        (PowerSeries.invOfUnit ((1 - PowerSeries.X ^ 2 : PowerSeries A) ^ (k + 1)) 1) =
      if Even m then (((m / 2 + k).choose k : ℕ) : A) else 0 := by
  let g : ℕ → PowerSeries A := fun d ↦
    PowerSeries.mk fun m ↦ if Even m then (((m / 2 + d).choose d : ℕ) : A) else 0
  have hmul : ∀ d : ℕ, g d * (1 - PowerSeries.X ^ 2) = if d = 0 then 1 else g (d - 1) := by
    intro d; ext j
    rw [mul_sub, mul_one, map_sub, show g d * PowerSeries.X ^ 2 = PowerSeries.X ^ 2 * g d by ring,
      PowerSeries.coeff_X_pow_mul']
    rcases j with _ | _ | j
    · rcases d with _ | d <;> simp [g]
    · rcases d with _ | d <;> simp [g]
    · simp only [show 2 ≤ j + 1 + 1 by omega, ↓reduceIte,
        show j + 1 + 1 - 2 = j by omega, g, PowerSeries.coeff_mk]
      have hev : Even (j + 1 + 1) ↔ Even j := by rw [Nat.even_iff, Nat.even_iff]; omega
      rcases d with _ | d <;> by_cases hj : Even j
      · simp [hj, hev.mpr hj, PowerSeries.coeff_one]
      · simp [hj, mt hev.mp hj, PowerSeries.coeff_one]
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          PowerSeries.coeff_mk, hj, hev.mpr hj]
        have hnat : ((j + 1 + 1) / 2 + (d + 1)).choose (d + 1) =
            ((j + 1 + 1) / 2 + d).choose d + (j / 2 + (d + 1)).choose (d + 1) := by
          rw [show (j + 1 + 1) / 2 + (d + 1) = (j / 2 + d + 1) + 1 by omega,
            show (j + 1 + 1) / 2 + d = j / 2 + d + 1 by omega,
            show j / 2 + (d + 1) = j / 2 + d + 1 by omega]
          exact Nat.choose_succ_succ (j / 2 + d + 1) d
        have hcast : (((j + 1 + 1) / 2 + (d + 1)).choose (d + 1) : A) =
            (((j + 1 + 1) / 2 + d).choose d : A) + ((j / 2 + (d + 1)).choose (d + 1) : A) := by
          rw [← Nat.cast_add]; exact congrArg Nat.cast hnat
        rw [hcast, add_sub_cancel_right]
      · simp [hj, mt hev.mp hj]
  have hstep : ∀ d : ℕ, g d * (1 - PowerSeries.X ^ 2) ^ (d + 1) = 1 := fun d ↦ by
    induction d with
    | zero => simpa using hmul 0
    | succ d ih =>
      rw [pow_succ' _ (d + 1), ← mul_assoc, hmul (d + 1)]; simpa using ih
  exact (congrArg (PowerSeries.coeff m)
    ((eq_mul_invOfUnit_of_mul_eq (by simp) (hstep k)).trans (one_mul _)).symm).trans
    (PowerSeries.coeff_mk m _)

/-- Three-term rational decomposition of $F(x, y; p, 1)$ over any commutative ring `R`:
$F(x, y; p, 1) = (1 - p x)^{-1} + x^2 (1 - p x)^{-2} (1 - x^2)^{-1}
+ p x^5 y (1 - p x)^{-2} (1 - x^2)^{-1} (1 - p x y - x^2)^{-1}$. -/
theorem jointGenSeries_one_decomp {R : Type*} [CommRing R] (y p : R) :
    jointGenSeries y p 1 =
      PowerSeries.invOfUnit (1 - PowerSeries.C p * PowerSeries.X) 1 +
        PowerSeries.X ^ 2 * PowerSeries.invOfUnit
          ((1 - PowerSeries.C p * PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2)) 1 +
        PowerSeries.C (p * y) * PowerSeries.X ^ 5 * PowerSeries.invOfUnit
          ((1 - PowerSeries.C p * PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2) *
            (1 - PowerSeries.C (p * y) * PowerSeries.X - PowerSeries.X ^ 2)) 1 := by
  set u₁ : PowerSeries R := 1 - PowerSeries.C p * PowerSeries.X
  set u₃ : PowerSeries R := 1 - PowerSeries.X ^ 2
  set u₂ : PowerSeries R := 1 - PowerSeries.C (p * y) * PowerSeries.X - PowerSeries.X ^ 2
  let num : PowerSeries R := 1 - PowerSeries.C (p * (1 + y)) * PowerSeries.X +
    PowerSeries.C (p ^ 2 * y) * PowerSeries.X ^ 2 + PowerSeries.C (p * (1 - y)) * PowerSeries.X ^ 3
  have hu₁ : PowerSeries.constantCoeff u₁ = 1 := by simp [u₁]
  have hu₂ : PowerSeries.constantCoeff u₂ = 1 := by simp [u₂]
  have hu₃ : PowerSeries.constantCoeff u₃ = 1 := by simp [u₃]
  have hu₁₃₂ : PowerSeries.constantCoeff (u₁ ^ 2 * u₃ * u₂) = 1 := by simp [hu₁, hu₂, hu₃]
  refine eq_of_mul_eq hu₁₃₂ ?_
  have hlhs : jointGenSeries y p 1 * (u₁ ^ 2 * u₃ * u₂) = num * u₃ := by
    rw [jointGenSeries_one_eq y p, show num * PowerSeries.invOfUnit (u₁ ^ 2 * u₂) 1 *
        (u₁ ^ 2 * u₃ * u₂) = num * (PowerSeries.invOfUnit (u₁ ^ 2 * u₂) 1 *
        (u₁ ^ 2 * u₂)) * u₃ by ring, PowerSeries.invOfUnit_mul _ 1 (by simp [hu₁, hu₂]), mul_one]
  rw [hlhs]
  conv_rhs => rw [add_mul, add_mul,
    show PowerSeries.invOfUnit u₁ 1 * (u₁ ^ 2 * u₃ * u₂) =
      (PowerSeries.invOfUnit u₁ 1 * u₁) * (u₁ * u₃ * u₂) by ring,
    PowerSeries.invOfUnit_mul u₁ 1 hu₁, one_mul,
    show PowerSeries.X ^ 2 * PowerSeries.invOfUnit (u₁ ^ 2 * u₃) 1 * (u₁ ^ 2 * u₃ * u₂) =
      PowerSeries.X ^ 2 * (PowerSeries.invOfUnit (u₁ ^ 2 * u₃) 1 * (u₁ ^ 2 * u₃)) * u₂ by ring,
    PowerSeries.invOfUnit_mul _ 1 (by simp [hu₁, hu₃]), mul_one,
    mul_assoc (PowerSeries.C (p * y) * PowerSeries.X ^ 5),
    PowerSeries.invOfUnit_mul _ 1 hu₁₃₂, mul_one]
  simp only [num, u₁, u₂, u₃, map_add, map_sub, map_mul, map_pow, map_one]; ring

private noncomputable def gfBlockTerm (R : Type*) [CommRing R] (c s k : ℕ) :
    PowerSeries (Polynomial R) :=
  PowerSeries.C ((Polynomial.X : Polynomial R) ^ c) * (PowerSeries.X ^ (c + s) *
    PowerSeries.invOfUnit
      ((1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X) ^ 2) 1 *
    PowerSeries.invOfUnit ((1 - PowerSeries.X ^ 2 : PowerSeries (Polynomial R)) ^ (k + 1)) 1)

private lemma coeff_coeff_gfBlockTerm {R : Type*} [CommRing R] (c s k n j : ℕ) :
    (PowerSeries.coeff n (gfBlockTerm R c s k)).coeff j =
      if c ≤ j ∧ j + s ≤ n ∧ Even (n - (j + s)) then
        ((j - c + 1 : ℕ) : R) * (((n - (j + s)) / 2 + k).choose k : R)
      else 0 := by
  rw [gfBlockTerm, PowerSeries.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  by_cases hc : c ≤ j
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h), PowerSeries.coeff_mul,
      Polynomial.finsetSum_coeff]
    have hterm : ∀ ab ∈ Finset.antidiagonal n,
        (PowerSeries.coeff ab.1 (PowerSeries.X ^ (c + s) * PowerSeries.invOfUnit
            ((1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X) ^ 2) 1) *
          PowerSeries.coeff ab.2 (PowerSeries.invOfUnit
            ((1 - PowerSeries.X ^ 2 : PowerSeries (Polynomial R)) ^ (k + 1)) 1)).coeff (j - c) =
        if ab.1 = j + s ∧ Even ab.2 then
          ((j - c + 1 : ℕ) : R) * (((ab.2 / 2 + k).choose k : ℕ) : R)
        else 0 := fun ⟨a, b⟩ _ ↦ by
      rw [PowerSeries.coeff_X_pow_mul', coeff_invOfUnit_one_sub_C_mul_X_sq,
        coeff_invOfUnit_one_sub_X_sq_pow]
      by_cases ha : c + s ≤ a
      · by_cases hbe : Even b
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h), ite_eq_left_iff.mpr (fun h ↦ absurd hbe h),
            show (((a - (c + s) + 1 : ℕ) : Polynomial R) * Polynomial.X ^ (a - (c + s))) *
              (((b / 2 + k).choose k : ℕ) : Polynomial R) =
              Polynomial.C (((a - (c + s) + 1 : ℕ) : R) * ((b / 2 + k).choose k : R)) *
                Polynomial.X ^ (a - (c + s)) by
              rw [← Polynomial.C_eq_natCast, ← Polynomial.C_eq_natCast, map_mul]; ring,
            Polynomial.coeff_C_mul_X_pow]
          by_cases haeq : a = j + s
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
              ite_eq_left_iff.mpr (fun h ↦ absurd ⟨haeq, hbe⟩ h), show a - (c + s) = j - c by omega]
          · rw [ite_eq_right_iff.mpr (by omega),
              ite_eq_right_iff.mpr (fun h ↦ absurd h.1 haeq)]
        · simp [ha, hbe]
      · simp only [ha, ↓reduceIte, zero_mul, Polynomial.coeff_zero]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd (by omega : c + s ≤ a) ha).symm
    rw [Finset.sum_congr rfl hterm]
    by_cases hcond : j + s ≤ n ∧ Even (n - (j + s))
    · simp only [hc, hcond, true_and, ↓reduceIte]
      refine (Finset.sum_eq_single (j + s, n - (j + s)) ?_ ?_).trans ?_
      · intro ⟨a, b⟩ hab hne; rw [Finset.mem_antidiagonal] at hab
        exact ite_eq_right_iff.mpr fun hp ↦ False.elim (hne (Prod.ext hp.1 (by omega)))
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
      · simp [hcond.2]
    · have hneg : ¬ (c ≤ j ∧ j + s ≤ n ∧ Even (n - (j + s))) := fun h ↦ hcond h.2
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hneg)]
      refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ite_eq_right_iff.mpr fun hp ↦ False.elim ?_
      rw [Finset.mem_antidiagonal] at hab
      exact hcond ⟨by omega, by simpa [show n - (j + s) = b by omega] using hp.2⟩
  · simp [hc]

private lemma gfThirdTerm_trunc_coeff {R : Type*} [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C (Polynomial.C (Polynomial.X : Polynomial R) *
        (Polynomial.X : Polynomial (Polynomial R))) * PowerSeries.X ^ 5 *
      PowerSeries.invOfUnit
        ((1 - PowerSeries.C (Polynomial.C (Polynomial.X : Polynomial R)) * PowerSeries.X) ^ 2 *
          (1 - PowerSeries.X ^ 2) *
          (1 - PowerSeries.C (Polynomial.C (Polynomial.X : Polynomial R) * Polynomial.X) *
            PowerSeries.X - PowerSeries.X ^ 2)) 1) =
      ∑ m ∈ Finset.range (n + 1), (Polynomial.X : Polynomial (Polynomial R)) ^ (m + 1) *
        Polynomial.C (PowerSeries.coeff n (gfBlockTerm R (m + 1) 4 (m + 1))) := by
  let ι : Polynomial R →+* Polynomial (Polynomial R) := Polynomial.C
  let P : Polynomial (Polynomial R) := ι Polynomial.X
  let Y : Polynomial (Polynomial R) := Polynomial.X
  let u₁ : PowerSeries (Polynomial (Polynomial R)) := 1 - PowerSeries.C P * PowerSeries.X
  let u₃ : PowerSeries (Polynomial (Polynomial R)) := 1 - PowerSeries.X ^ 2
  let u₂ : PowerSeries (Polynomial (Polynomial R)) :=
    1 - PowerSeries.C (P * Y) * PowerSeries.X - PowerSeries.X ^ 2
  let V : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.C (P * Y) * PowerSeries.X * PowerSeries.invOfUnit u₃ 1
  have hu₁ : PowerSeries.constantCoeff u₁ = 1 := by simp [u₁]
  have hu₃ : PowerSeries.constantCoeff u₃ = 1 := by simp [u₃]
  have hu₂_eq : u₂ = u₃ * (1 - V) := by
    rw [mul_sub, mul_one, show u₃ * V = PowerSeries.C (P * Y) * PowerSeries.X *
        (u₃ * PowerSeries.invOfUnit u₃ 1) by simp only [V]; ring,
      PowerSeries.mul_invOfUnit u₃ 1 hu₃, mul_one]
    simp only [u₂, u₃]; ring
  have h1V : PowerSeries.constantCoeff (1 - V) = 1 := by simp [V]
  have hgeom : PowerSeries.invOfUnit (1 - V) 1 =
      (∑ m ∈ Finset.range (n + 1), V ^ m) + V ^ (n + 1) * PowerSeries.invOfUnit (1 - V) 1 := by
    have hg : (1 - V) * (∑ m ∈ Finset.range (n + 1), V ^ m) = 1 - V ^ (n + 1) := by
      have hm := mul_geom_sum V (n + 1); linear_combination -hm
    have hmul := congrArg (fun s ↦ PowerSeries.invOfUnit (1 - V) 1 * s) hg
    rw [← mul_assoc, PowerSeries.invOfUnit_mul (1 - V) 1 h1V, one_mul, mul_sub, mul_one] at hmul
    linear_combination -hmul
  let base := PowerSeries.X ^ 4 * PowerSeries.invOfUnit (u₁ ^ 2) 1 * PowerSeries.invOfUnit u₃ 1
  have hfact : PowerSeries.C (P * Y) * PowerSeries.X ^ 5 *
        PowerSeries.invOfUnit (u₁ ^ 2 * u₃ * u₂) 1 =
      base * V * PowerSeries.invOfUnit (1 - V) 1 := by
    rw [hu₂_eq, invOfUnit_mul_eq (by simp [hu₁, hu₃]) (by simp [hu₃, h1V]),
      invOfUnit_mul_eq (by simp [hu₁]) hu₃, invOfUnit_mul_eq hu₃ h1V]
    simp only [base, V]; ring
  have hmap1 : PowerSeries.map ι
      (PowerSeries.invOfUnit ((1 - PowerSeries.C Polynomial.X * PowerSeries.X) ^ 2) 1) =
      PowerSeries.invOfUnit (u₁ ^ 2) 1 := by rw [map_invOfUnit ι (by simp)]; simp [u₁, P, ι]
  have hterm : ∀ m : ℕ, base * V ^ (m + 1) = PowerSeries.C (Y ^ (m + 1)) *
      PowerSeries.map ι (gfBlockTerm R (m + 1) 4 (m + 1)) := fun m ↦ by
    have hmap2 : PowerSeries.map ι (PowerSeries.invOfUnit
        ((1 - PowerSeries.X ^ 2 : PowerSeries (Polynomial R)) ^ (m + 1 + 1)) 1) =
        PowerSeries.invOfUnit (u₃ ^ (m + 1 + 1)) 1 := by rw [map_invOfUnit ι (by simp)]; simp [u₃]
    have hmap : PowerSeries.map ι (gfBlockTerm R (m + 1) 4 (m + 1)) =
        PowerSeries.C (P ^ (m + 1)) * (PowerSeries.X ^ (m + 1 + 4) *
          PowerSeries.invOfUnit (u₁ ^ 2) 1 * PowerSeries.invOfUnit (u₃ ^ (m + 1 + 1)) 1) := by
      simp only [gfBlockTerm, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X, hmap1, hmap2]
      rfl
    rw [show V ^ (m + 1) = PowerSeries.C (P ^ (m + 1) * Y ^ (m + 1)) * PowerSeries.X ^ (m + 1) *
        PowerSeries.invOfUnit (u₃ ^ (m + 1)) 1 by
      simp only [V, mul_pow, ← map_pow, invOfUnit_pow_eq hu₃],
      hmap, pow_succ u₃ (m + 1), invOfUnit_mul_eq (by simp [hu₃]) hu₃]
    simp only [base, map_mul, map_pow, show m + 1 + 4 = 4 + (m + 1) by omega, pow_add]; ring
  have hsplit : PowerSeries.C (P * Y) * PowerSeries.X ^ 5 *
        PowerSeries.invOfUnit (u₁ ^ 2 * u₃ * u₂) 1 =
      (∑ m ∈ Finset.range (n + 1),
        PowerSeries.C (Y ^ (m + 1)) * PowerSeries.map ι (gfBlockTerm R (m + 1) 4 (m + 1))) +
        base * V ^ (n + 2) * PowerSeries.invOfUnit (1 - V) 1 := by
    conv_lhs => rw [hfact, hgeom, mul_add, Finset.mul_sum]
    have hs : (∑ m ∈ Finset.range (n + 1), base * V * V ^ m) = ∑ m ∈ Finset.range (n + 1),
        PowerSeries.C (Y ^ (m + 1)) * PowerSeries.map ι (gfBlockTerm R (m + 1) 4 (m + 1)) :=
      Finset.sum_congr rfl fun m _ ↦ by rw [mul_assoc, ← pow_succ', hterm m]
    rw [hs, show base * V * (V ^ (n + 1) * PowerSeries.invOfUnit (1 - V) 1) =
        base * V ^ (n + 2) * PowerSeries.invOfUnit (1 - V) 1 by
      rw [show n + 2 = 1 + (n + 1) by omega, pow_add, pow_one]; ring]
  have hrem_dvd : PowerSeries.X ^ (n + 1) ∣
      base * V ^ (n + 2) * PowerSeries.invOfUnit (1 - V) 1 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow PowerSeries.X (by omega))
      (pow_dvd_pow_of_dvd ⟨PowerSeries.C (P * Y) * PowerSeries.invOfUnit u₃ 1,
        by simp only [V]; ring⟩ (n + 2))) base) _
  change PowerSeries.coeff n
    (PowerSeries.C (P * Y) * PowerSeries.X ^ 5 * PowerSeries.invOfUnit (u₁ ^ 2 * u₃ * u₂) 1) = _
  rw [hsplit, map_add, map_sum, (PowerSeries.X_pow_dvd_iff.mp hrem_dvd) n (by omega), add_zero]
  exact Finset.sum_congr rfl
    fun m _ ↦ by rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, mul_comm]

private lemma even_sub_add_iff {n j s : ℕ} (hle : j + s ≤ n) (hs : Even s) :
    Even (n - (j + s)) ↔ n ≡ j [MOD 2] := by
  rw [Nat.even_iff, Nat.ModEq]; obtain ⟨m, rfl⟩ := hs; omega

/-- Extracting `[x^n][y^k][p^j]` from `jointGenSeries y p 1` at `y = Polynomial.X` and
`p = Polynomial.C Polynomial.X` yields `(binCompositionsCapOnes n k j).card` over any commutative
semiring `R`. -/
theorem coeff_coeff_jointGenSeries_one {R : Type*} [CommSemiring R] (n k j : ℕ) :
    ((PowerSeries.coeff n
        (jointGenSeries (Polynomial.X : Polynomial (Polynomial R))
          (Polynomial.C Polynomial.X) 1)).coeff k).coeff j =
      ((binCompositionsCapOnes n k j).card : R) := by
  rw [coeff_jointGenSeries, jointDist_def, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  have hterm : ∀ π ∈ binCompositions n,
      ((((Polynomial.C (Polynomial.X : Polynomial R)) ^ tau π *
          (1 : Polynomial (Polynomial R)) ^ sigma π *
          (Polynomial.X : Polynomial (Polynomial R)) ^ cap π).coeff k).coeff j) =
      if cap π = k ∧ tau π = j then (1 : R) else 0 := fun π _ ↦ by
    rw [one_pow, mul_one, ← map_pow, Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k = cap π
    · subst hk; simp [Polynomial.coeff_X_pow, eq_comm]
    · have hk' : cap π ≠ k := fun h ↦ hk h.symm
      simp [hk, hk']
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_one]
  congr 2; ext π
  simp only [Finset.mem_filter, mem_binCompositionsCapOnes_iff, mem_binCompositionsCap_iff,
    and_assoc]

/-- Algebraic coefficient formula for `[x^n][y^k][p^j] jointGenSeries y p 1` at
`y = Polynomial.X` and `p = Polynomial.C Polynomial.X` over any commutative ring `R`, derived from
`jointGenSeries_one_decomp`. -/
theorem coeff_coeff_jointGenSeries_one_eq {R : Type*} [CommRing R] (n k j : ℕ) :
    ((PowerSeries.coeff n
        (jointGenSeries (Polynomial.X : Polynomial (Polynomial R))
          (Polynomial.C Polynomial.X) 1)).coeff k).coeff j =
      if k = 0 then
        (if j = n then (1 : R) else 0) +
          (if j + 2 ≤ n ∧ n ≡ j [MOD 2] then ((j + 1 : ℕ) : R) else 0)
      else
        if k ≤ j ∧ j + 4 ≤ n ∧ n ≡ j [MOD 2] then
          ((j - k + 1 : ℕ) : R) * (((n - j - 4) / 2 + k).choose k : R)
        else 0 := by
  let ι : Polynomial R →+* Polynomial (Polynomial R) := Polynomial.C
  rw [jointGenSeries_one_decomp, map_add, map_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add]
  have ht1 : ((PowerSeries.coeff n (PowerSeries.invOfUnit
      (1 - PowerSeries.C (ι Polynomial.X) * PowerSeries.X) 1)).coeff k).coeff j =
      if k = 0 ∧ j = n then (1 : R) else 0 := by
    have h1 : PowerSeries.invOfUnit (1 - PowerSeries.C (ι Polynomial.X) * PowerSeries.X) 1 =
        PowerSeries.map ι (PowerSeries.invOfUnit
          (1 - PowerSeries.C Polynomial.X * PowerSeries.X) 1) := by
      rw [map_invOfUnit ι (by simp)]; simp [ι]
    rw [h1, PowerSeries.coeff_map, coeff_invOfUnit_one_sub_C_mul_X]
    change ((Polynomial.C ((Polynomial.X : Polynomial R) ^ n)).coeff k).coeff j = _
    rw [Polynomial.coeff_C]
    rcases eq_or_ne k 0 with rfl | hk0 <;> simp [Polynomial.coeff_X_pow, eq_comm, *]
  have ht2 : ((PowerSeries.coeff n (PowerSeries.X ^ 2 * PowerSeries.invOfUnit
      ((1 - PowerSeries.C (ι Polynomial.X) * PowerSeries.X) ^ 2 *
        (1 - PowerSeries.X ^ 2)) 1)).coeff k).coeff j =
      if k = 0 ∧ j + 2 ≤ n ∧ n ≡ j [MOD 2] then ((j + 1 : ℕ) : R) else 0 := by
    have h2a : PowerSeries.map ι
        (PowerSeries.invOfUnit ((1 - PowerSeries.C Polynomial.X * PowerSeries.X) ^ 2) 1) =
        PowerSeries.invOfUnit ((1 - PowerSeries.C (ι Polynomial.X) * PowerSeries.X) ^ 2) 1 := by
      rw [map_invOfUnit ι (by simp)]; simp [ι]
    have h2b : PowerSeries.map ι (PowerSeries.invOfUnit (1 - PowerSeries.X ^ 2) 1) =
        PowerSeries.invOfUnit (1 - PowerSeries.X ^ 2) 1 := by
      rw [map_invOfUnit ι (by simp)]; simp
    have h2 : PowerSeries.X ^ 2 * PowerSeries.invOfUnit
          ((1 - PowerSeries.C (ι Polynomial.X) * PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2)) 1 =
        PowerSeries.map ι (gfBlockTerm R 0 2 0) := by
      rw [invOfUnit_mul_eq (u := (1 - PowerSeries.C (ι Polynomial.X) * PowerSeries.X) ^ 2)
        (v := 1 - PowerSeries.X ^ 2) (by simp) (by simp), ← h2a, ← h2b, gfBlockTerm]
      simp only [pow_zero, map_one, one_mul, zero_add, pow_one, map_mul, map_pow,
        PowerSeries.map_X, mul_assoc]
    rw [h2, PowerSeries.coeff_map]
    change ((Polynomial.C (PowerSeries.coeff n (gfBlockTerm R 0 2 0))).coeff k).coeff j = _
    rw [Polynomial.coeff_C]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [↓reduceIte, true_and, coeff_coeff_gfBlockTerm, zero_le, Nat.sub_zero,
        Nat.choose_zero_right, Nat.cast_one, mul_one]
      by_cases h : j + 2 ≤ n ∧ n ≡ j [MOD 2]
      · simp [h, (even_sub_add_iff h.1 even_two).mpr h.2]
      · have hneg : ¬ (j + 2 ≤ n ∧ Even (n - (j + 2))) :=
          fun ⟨hle, hev⟩ ↦ h ⟨hle, (even_sub_add_iff hle even_two).mp hev⟩
        simp [h, hneg]
    · simp [hk0]
  have ht3 : ((PowerSeries.coeff n (PowerSeries.C (ι Polynomial.X * Polynomial.X) *
        PowerSeries.X ^ 5 * PowerSeries.invOfUnit
          ((1 - PowerSeries.C (ι Polynomial.X) * PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2) *
            (1 - PowerSeries.C (ι Polynomial.X * Polynomial.X) * PowerSeries.X -
              PowerSeries.X ^ 2)) 1)).coeff k).coeff j =
      if k ≠ 0 ∧ k ≤ j ∧ j + 4 ≤ n ∧ n ≡ j [MOD 2] then
        ((j - k + 1 : ℕ) : R) * (((n - j - 4) / 2 + k).choose k : R)
      else 0 := by
    rw [gfThirdTerm_trunc_coeff (R := R) n, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    have hterm : ∀ m ∈ Finset.range (n + 1),
        (((Polynomial.X : Polynomial (Polynomial R)) ^ (m + 1) *
            Polynomial.C (PowerSeries.coeff n (gfBlockTerm R (m + 1) 4 (m + 1)))).coeff k).coeff j =
          if k = m + 1 then (PowerSeries.coeff n (gfBlockTerm R (m + 1) 4 (m + 1))).coeff j
          else 0 := fun m _ ↦ by rw [mul_comm, Polynomial.coeff_C_mul_X_pow]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · by_cases hkn : k ≤ n + 1
      · have hsum : (∑ m ∈ Finset.range (n + 1),
            if k = m + 1 then (PowerSeries.coeff n (gfBlockTerm R (m + 1) 4 (m + 1))).coeff j
            else 0) = (PowerSeries.coeff n (gfBlockTerm R k 4 k)).coeff j := by
          refine (Finset.sum_eq_single (k - 1) ?_ ?_).trans ?_
          · intro m _ hm; exact ite_eq_right_iff.mpr fun h ↦ by exfalso; omega
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · simp [show k - 1 + 1 = k by omega]
        rw [hsum, coeff_coeff_gfBlockTerm]
        by_cases h : k ≤ j ∧ j + 4 ≤ n ∧ n ≡ j [MOD 2]
        · have hev := (even_sub_add_iff h.2.1 (by decide : Even 4)).mpr h.2.2
          simp only [hk0, ne_eq, not_false_eq_true, h.1, h.2.1, hev, h.2.2, and_self, ↓reduceIte]
          rw [show n - (j + 4) = n - j - 4 by omega]
        · have hneg : ¬ (k ≤ j ∧ j + 4 ≤ n ∧ Even (n - (j + 4))) :=
            fun ⟨h1, h2, hev⟩ ↦ h ⟨h1, h2, (even_sub_add_iff h2 (by decide)).mp hev⟩
          simp [hk0, h, hneg]
      · have hzero : (∑ m ∈ Finset.range (n + 1),
            if k = m + 1 then (PowerSeries.coeff n (gfBlockTerm R (m + 1) 4 (m + 1))).coeff j
            else 0) = 0 := Finset.sum_eq_zero fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ by
          rw [Finset.mem_range] at hm; omega
        rw [hzero]; exact (ite_eq_right_iff.mpr fun h ↦ by exfalso; omega).symm
  rw [ht1, ht2, ht3]
  rcases eq_or_ne k 0 with rfl | hk0 <;> simp [*]

/-- Generating-function proof that `(binCompositionsCapOnes n 0 n).card = 1` for all `n`. -/
theorem card_binCompositionsCapOnes_zero_self_of_gf (n : ℕ) :
    (binCompositionsCapOnes n 0 n).card = 1 := by
  have h1 := coeff_coeff_jointGenSeries_one (R := ℤ) n 0 n
  have h2 := coeff_coeff_jointGenSeries_one_eq (R := ℤ) n 0 n
  have hgt : ¬ (n + 2 ≤ n ∧ n ≡ n [MOD 2]) := fun h ↦ by omega
  rw [h1] at h2; simp only [↓reduceIte, hgt, add_zero] at h2; exact_mod_cast h2

/-- Generating-function proof that `(binCompositionsCapOnes n 0 j).card = j + 1` for `j + 2 ≤ n`
and `n ≡ j [MOD 2]`. -/
theorem card_binCompositionsCapOnes_zero_of_gf {n j : ℕ} (hn : j + 2 ≤ n)
    (hmod : n ≡ j [MOD 2]) : (binCompositionsCapOnes n 0 j).card = j + 1 := by
  have h1 := coeff_coeff_jointGenSeries_one (R := ℤ) n 0 j
  have h2 := coeff_coeff_jointGenSeries_one_eq (R := ℤ) n 0 j
  have hne : j ≠ n := by omega
  rw [h1] at h2; simp only [↓reduceIte, hne, hn, hmod, and_self, zero_add] at h2
  exact_mod_cast h2

/-- Generating-function proof that `(binCompositionsCapOnes n k j).card = (j - k + 1) *
((n - j - 4) / 2 + k).choose k` for `1 ≤ k ≤ j`, `j + 4 ≤ n`, and `n ≡ j [MOD 2]`. -/
theorem card_binCompositionsCapOnes_pos_of_gf {n j k : ℕ} (hk : 1 ≤ k) (hjk : k ≤ j)
    (hn : j + 4 ≤ n) (hmod : n ≡ j [MOD 2]) :
    (binCompositionsCapOnes n k j).card = (j - k + 1) * ((n - j - 4) / 2 + k).choose k := by
  have h1 := coeff_coeff_jointGenSeries_one (R := ℤ) n k j
  have h2 := coeff_coeff_jointGenSeries_one_eq (R := ℤ) n k j
  have hk0 : k ≠ 0 := by omega
  rw [h1] at h2; simp only [hk0, ↓reduceIte, hjk, hn, hmod, and_self] at h2; exact_mod_cast h2

/-! ### Summing the refined formula over $j$ to recover $w(n, k)$ -/

/-- Summing `card_binCompositionsCapOnes_pos` over `j = n - 2 - 2 * r` for
`1 ≤ r ≤ (n - k - 2) / 2` yields the explicit formula
$w(n, k) = \sum_{r=1}^{\lfloor (n-k-2)/2 \rfloor} (n - k - 2r - 1) \binom{k + r - 1}{k}$ for
`5 ≤ n` and `1 ≤ k ≤ n - 4`. -/
theorem w_eq_sum_choose_of_refinedCapOnes {n k : ℕ} (hn : 5 ≤ n) (hk : 1 ≤ k)
    (hkn : k ≤ n - 4) :
    w n k = ∑ r ∈ Finset.Icc 1 ((n - k - 2) / 2),
      (n - k - 2 * r - 1) * (k + r - 1).choose k := by
  have hnk4 : k + 4 ≤ n := by omega
  let f : Composition n → ℕ := fun π ↦ (n - tau π - 2) / 2
  have hinfo : ∀ π ∈ binCompositionsCap n k,
      2 ≤ π.blocks.count 2 ∧ tau π + 2 * π.blocks.count 2 = n ∧ k ≤ tau π := by
    intro π hπ; rw [mem_binCompositionsCap_iff] at hπ; obtain ⟨hbin, hcap⟩ := hπ
    have hc2 : 2 ≤ π.blocks.count 2 := by
      by_contra! hc
      have h0 := listCap_eq_zero_of_count_two_le_one
        ((mem_binCompositions_iff π).mp hbin) (by omega)
      rw [cap_eq_listCap, h0] at hcap; omega
    obtain ⟨a, b, α, hbl_eq, hα⟩ := binCompositions_outer_ones_two_mid_two hbin hc2
    have hα1 : α.count 1 = k := by rw [← cap_outer_ones_two_mid_two hα hbl_eq]; exact hcap
    have htau : a + α.count 1 + b = tau π := by
      rw [tau_def, hbl_eq]; simp [List.count_append]; omega
    exact ⟨hc2, tau_add_two_mul_count_two hbin, by omega⟩
  have hmaps : ∀ π ∈ binCompositionsCap n k, f π ∈ Finset.Icc 1 ((n - k - 2) / 2) := by
    intro π hπ; obtain ⟨_, _, _⟩ := hinfo π hπ; rw [Finset.mem_Icc]; dsimp only [f]; omega
  rw [w_def, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_Icc] at hr
  have hfib : (binCompositionsCap n k).filter (fun π ↦ f π = r) =
      binCompositionsCapOnes n k (n - 2 - 2 * r) := by
    ext π; simp only [Finset.mem_filter, mem_binCompositionsCapOnes_iff]
    refine ⟨fun ⟨hπ, hf⟩ ↦ ⟨hπ, ?_⟩, fun ⟨hπ, htau⟩ ↦ ⟨hπ, ?_⟩⟩
    · obtain ⟨_, _, _⟩ := hinfo π hπ; dsimp only [f] at hf; omega
    · dsimp only [f]; rw [htau]; omega
  rw [hfib, card_binCompositionsCapOnes_pos hk (by omega) (by omega)
    (show n ≡ n - 2 - 2 * r [MOD 2] by rw [Nat.ModEq]; omega)]
  congr 1; · omega
  · congr 1; omega

end Papers.arxiv_2501_09931
