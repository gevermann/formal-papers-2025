module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manju S Nair, Aparna Lakshmanan S, S
   Arumugam, "The k-Sudoku Number of Graphs", arXiv:2505.04920,
   https://arxiv.org/abs/2505.04920v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04920.PathCliqueCaseFourLe

import Papers.arxiv_2505_04920.Forcing

/-!
# Edge-Clique Attachments on Paths: `m = 3` Exact Evaluation

Formalization under standard Lean axioms of Case II (`m = 3`) of Theorem `\label{th2}` of
Manju S Nair, Aparna Lakshmanan S., and S Arumugam, *The $k$-Sudoku Number of Graphs*
(`arXiv:2505.04920v1`, `k-sudoku_number.tex`, Section 3, lines
326, 342--348): for every `2 ≤ n` and every edge `huv : (pathGraph n).Adj u v`, attaching a
triangle `K_3` along `{u, v}` produces a graph whose chromatic Sudoku number equals
`(n + 2) / 2 = (pathGraph n).kSudokuNumber 3`.

## Main declarations

- `chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_three_val`:
  `(attachCliqueOnEdge (pathGraph n) u v 3).chromaticSudokuNumber = (n + 2) / 2` for `2 ≤ n`.
- `chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_three_eq`:
  `(attachCliqueOnEdge (pathGraph n) u v 3).chromaticSudokuNumber = (pathGraph n).kSudokuNumber 3`
  for `2 ≤ n`.

## Source correspondence

Corresponds to `k-sudoku_number.tex` (`arXiv:2505.04920v1`,
Section 3, lines 326, 342--348).

## Formalization Notes

See `Papers/arxiv_2505_04920/PathCliqueCaseFourLe.lean` and `README.md#formalization-notes`
for the scope note on `"Also, sn(H) = sn(P_n, 3)"`.
-/

public section

namespace Papers.arxiv_2505_04920

open SimpleGraph

section CaseThree

private lemma ncard_fin_pred_ge {L : ℕ} {p : ℕ → Prop}
    (h0 : 0 < L → p 0) (hadj : ∀ k, k + 1 < L → p k ∨ p (k + 1)) :
    (L + 1) / 2 ≤ ({i : Fin L | p i.val} : Set (Fin L)).ncard ∧
      (L % 2 = 0 → 2 ≤ L → p (L - 1) →
        L / 2 + 1 ≤ ({i : Fin L | p i.val} : Set (Fin L)).ncard) := by
  classical
  let g : Fin ((L + 1) / 2) → Fin L := fun t ↦
    if ht : t.val = 0 then ⟨0, by have := t.isLt; omega⟩
    else if p (2 * t.val - 1) then ⟨2 * t.val - 1, by have := t.isLt; omega⟩
    else ⟨2 * t.val, by have := t.isLt; omega⟩
  have hg_div : ∀ t : Fin ((L + 1) / 2), ((g t).val + 1) / 2 = t.val := fun t ↦ by
    dsimp [g]; split_ifs <;> dsimp <;> omega
  have hg_inj : Function.Injective g := fun t₁ t₂ h ↦
    Fin.ext ((hg_div t₁).symm.trans ((congrArg (fun z : Fin L ↦ (z.val + 1) / 2) h).trans
      (hg_div t₂)))
  have hg_mem : ∀ t : Fin ((L + 1) / 2), g t ∈ ({i : Fin L | p i.val} : Set (Fin L)) := fun t ↦ by
    change p (g t).val
    by_cases ht : t.val = 0
    · simp only [g, ht, ↓reduceDIte]
      exact h0 (by have := t.isLt; omega)
    · simp only [g, ht, ↓reduceDIte]
      by_cases hp1 : p (2 * t.val - 1)
      · simp [hp1]
      · simp only [hp1, ↓reduceIte]
        have hor := hadj (2 * t.val - 1) (by have := t.isLt; omega)
        have heq : 2 * t.val - 1 + 1 = 2 * t.val := by omega
        rw [heq] at hor
        exact hor.resolve_left hp1
  have hsub : Set.range g ⊆ {i : Fin L | p i.val} := by rintro _ ⟨t, rfl⟩; exact hg_mem t
  refine ⟨?_, fun hpar hL2 hp_last ↦ ?_⟩
  · have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_range_of_injective hg_inj, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  · let last : Fin L := ⟨L - 1, by omega⟩
    have hnotMem : last ∉ Set.range g := by
      rintro ⟨t, ht⟩
      have hdiv := hg_div t
      rw [ht] at hdiv
      have := t.isLt
      dsimp [last] at hdiv
      omega
    have hins_sub : insert last (Set.range g) ⊆ {i : Fin L | p i.val} :=
      Set.insert_subset hp_last hsub
    have hle := Set.ncard_le_ncard hins_sub (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem hnotMem (Set.toFinite _),
      Set.ncard_range_of_injective hg_inj, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
    omega

private lemma not_isKSudokuColoring_of_uncolored_endpoint {n : ℕ} {u v x₀ y₀ : Fin n}
    (huv_ne : u ≠ v) (hpair : (x₀ = u ∧ y₀ = v) ∨ (x₀ = v ∧ y₀ = u))
    (a₀ : Fin (3 - 2)) {S : Set (Fin n ⊕ Fin (3 - 2))}
    {c₀ : ((attachCliqueOnEdge (pathGraph n) u v 3).induce S).Coloring (Fin 3)}
    (hS : (attachCliqueOnEdge (pathGraph n) u v 3).IsKSudokuColoring 3 c₀)
    (hx₀S : .inl x₀ ∉ S) (ha₀S : .inr a₀ ∉ S)
    (hnb_x₀ : (∀ y : Fin n, (pathGraph n).Adj x₀ y → y = y₀) ∨
      ∃ w : Fin n, w ≠ u ∧ w ≠ v ∧ .inl w ∉ S ∧ (pathGraph n).Adj x₀ w ∧
        ∀ y : Fin n, (pathGraph n).Adj x₀ y → y = y₀ ∨ y = w) : False := by
  have hx₀_uv : x₀ = u ∨ x₀ = v := hpair.imp And.left And.left
  have ha₀_uniq : ∀ b : Fin (3 - 2), b = a₀ := fun b ↦
    Fin.ext (by have := b.isLt; have := a₀.isLt; omega)
  rcases hnb_x₀ with honly_y₀ | ⟨w, hwu, hwv, hwS, hadj_xw, honly_yw⟩
  · have hdx : (attachCliqueOnEdge (pathGraph n) u v 3).degree (.inl x₀) ≤ 2 := by
      rw [← card_neighborFinset_eq_degree]
      have hsub : (attachCliqueOnEdge (pathGraph n) u v 3).neighborFinset (.inl x₀) ⊆
          {.inl y₀, .inr a₀} := by
        intro q hq
        rw [mem_neighborFinset] at hq
        rcases q with y | b
        · simp [honly_y₀ y (attachCliqueOnEdge_adj_inl_inl.mp hq)]
        · simp [ha₀_uniq b]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    exact not_isKSudokuColoring_of_adj_degree_le (by omega) hS.isExtendablePartialColoring
      (attachCliqueOnEdge_adj_inl_inr.mpr hx₀_uv) hx₀S ha₀S hdx
      (degree_attachCliqueOnEdge_inr_three huv_ne a₀).le hS
  · have hwx₀ : w ≠ x₀ := ((pathGraph n).ne_of_adj hadj_xw).symm
    let fFun : Fin 3 → Fin n ⊕ Fin (3 - 2)
      | 0 => .inr a₀
      | 1 => .inl x₀
      | 2 => .inl w
    have hf_inj : Function.Injective fFun := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact False.elim (Sum.inr_ne_inl hij)
      · exact False.elim (Sum.inr_ne_inl hij)
      · exact False.elim (Sum.inl_ne_inr hij)
      · rfl
      · exact False.elim (hwx₀ (Sum.inl.inj hij).symm)
      · exact False.elim (Sum.inl_ne_inr hij)
      · exact False.elim (hwx₀ (Sum.inl.inj hij))
      · rfl
    let f : pathGraph 3 ↪g attachCliqueOnEdge (pathGraph n) u v 3 :=
      { toFun := fFun
        inj' := hf_inj
        map_rel_iff' := @fun i j ↦ by
          fin_cases i <;> fin_cases j
          · exact iff_of_false (attachCliqueOnEdge (pathGraph n) u v 3).irrefl (by decide)
          · exact iff_of_true (attachCliqueOnEdge_adj_inr_inl.mpr hx₀_uv) (by decide)
          · exact iff_of_false (fun h ↦ (not_or.mpr ⟨hwu, hwv⟩)
              (attachCliqueOnEdge_adj_inr_inl.mp h)) (by decide)
          · exact iff_of_true (attachCliqueOnEdge_adj_inl_inr.mpr hx₀_uv) (by decide)
          · exact iff_of_false (attachCliqueOnEdge (pathGraph n) u v 3).irrefl (by decide)
          · exact iff_of_true (attachCliqueOnEdge_adj_inl_inl.mpr hadj_xw) (by decide)
          · exact iff_of_false (fun h ↦ (not_or.mpr ⟨hwu, hwv⟩)
              (attachCliqueOnEdge_adj_inl_inr.mp h)) (by decide)
          · exact iff_of_true (attachCliqueOnEdge_adj_inl_inl.mpr hadj_xw.symm) (by decide)
          · exact iff_of_false (attachCliqueOnEdge (pathGraph n) u v 3).irrefl (by decide) }
    refine not_isKSudokuColoring_three_of_pathGraph_emb hS.isExtendablePartialColoring
      (by omega : 1 ≤ 3) f (fun i ↦ by fin_cases i <;> [exact ha₀S; exact hx₀S; exact hwS])
      (fun i y₁ y₂ hy₁ hy₂ hadj₁ hadj₂ ↦ ?_) hS
    have hmem0 : (.inr a₀ : Fin n ⊕ Fin (3 - 2)) ∈ Set.range f := ⟨0, rfl⟩
    have hmem1 : (.inl x₀ : Fin n ⊕ Fin (3 - 2)) ∈ Set.range f := ⟨1, rfl⟩
    have hmem2 : (.inl w : Fin n ⊕ Fin (3 - 2)) ∈ Set.range f := ⟨2, rfl⟩
    fin_cases i
    · have honly : ∀ q : Fin n ⊕ Fin (3 - 2), q ∉ Set.range f →
          (attachCliqueOnEdge (pathGraph n) u v 3).Adj (.inr a₀) q → q = .inl y₀ := by
        rintro (y | b) hq hadj
        · rcases attachCliqueOnEdge_adj_inr_inl.mp hadj with rfl | rfl <;>
            rcases hpair with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · exact False.elim (hq (h₁ ▸ hmem1))
          · exact congrArg Sum.inl h₂.symm
          · exact congrArg Sum.inl h₂.symm
          · exact False.elim (hq (h₁ ▸ hmem1))
        · exact False.elim (hq (ha₀_uniq b ▸ hmem0))
      exact (honly y₁ hy₁ hadj₁).trans (honly y₂ hy₂ hadj₂).symm
    · have honly : ∀ q : Fin n ⊕ Fin (3 - 2), q ∉ Set.range f →
          (attachCliqueOnEdge (pathGraph n) u v 3).Adj (.inl x₀) q → q = .inl y₀ := by
        rintro (y | b) hq hadj
        · rcases honly_yw y (attachCliqueOnEdge_adj_inl_inl.mp hadj) with rfl | rfl
          · rfl
          · exact False.elim (hq hmem2)
        · exact False.elim (hq (ha₀_uniq b ▸ hmem0))
      exact (honly y₁ hy₁ hadj₁).trans (honly y₂ hy₂ hadj₂).symm
    · have hdeg_w : (attachCliqueOnEdge (pathGraph n) u v 3).degree (.inl w) ≤ 2 := by
        rw [degree_attachCliqueOnEdge_inl_of_ne hwu hwv]; exact degree_pathGraph_le_two n w
      exact eq_of_degree_le_two_of_adj hdeg_w
        (attachCliqueOnEdge_adj_inl_inl.mpr hadj_xw.symm)
        (fun h ↦ hy₁ (h ▸ hmem1)) (fun h ↦ hy₂ (h ▸ hmem1)) hadj₁ hadj₂

private lemma not_isKSudokuColoring_of_singleton_triangle {n : ℕ}
    {u v : Fin n} (hstep : u.val + 1 = v.val) (a₀ : Fin (3 - 2))
    {S : Set (Fin n ⊕ Fin (3 - 2))}
    {c₀ : ((attachCliqueOnEdge (pathGraph n) u v 3).induce S).Coloring (Fin 3)}
    (hS : (attachCliqueOnEdge (pathGraph n) u v 3).IsKSudokuColoring 3 c₀)
    (hST_one : (S ∩ ({.inl u, .inl v, .inr a₀} : Set (Fin n ⊕ Fin (3 - 2)))).ncard = 1)
    (hL_not : u.val = 0 ∨
      (0 < u.val ∧ ∀ hk : u.val - 1 < n, (.inl ⟨u.val - 1, hk⟩ : Fin n ⊕ Fin (3 - 2)) ∉ S))
    (hR_not : n - 1 - v.val = 0 ∨
      (v.val + 1 < n ∧ ∀ hk : v.val + 1 < n,
        (.inl ⟨v.val + 1, hk⟩ : Fin n ⊕ Fin (3 - 2)) ∉ S)) : False := by
  have huv : (pathGraph n).Adj u v := pathGraph_adj.mpr (Or.inl hstep)
  have huv_ne : u ≠ v := (pathGraph n).ne_of_adj huv
  have ha₀_uniq : ∀ b : Fin (3 - 2), b = a₀ := fun b ↦
    Fin.ext (by have := b.isLt; have := a₀.isLt; omega)
  let T : Set (Fin n ⊕ Fin (3 - 2)) := {.inl u, .inl v, .inr a₀}
  obtain ⟨z, hz_eq⟩ := Set.ncard_eq_one.mp hST_one
  have hz_mem : z ∈ S ∩ T := hz_eq ▸ Set.mem_singleton z
  have hT_iff : ∀ w ∈ T, w ∈ S ↔ w = z := fun w hwT ↦
    ⟨fun hwS ↦ Set.mem_singleton_iff.mp (hz_eq ▸ ⟨hwS, hwT⟩), fun hwz ↦ hwz ▸ hz_mem.1⟩
  rcases hz_mem.2 with rfl | rfl | rfl
  · have hv_notS : (.inl v : Fin n ⊕ Fin (3 - 2)) ∉ S := fun hvS ↦
      Sum.inl_injective.ne huv_ne.symm ((hT_iff (.inl v) (Or.inr (Or.inl rfl))).mp hvS)
    have ha₀_notS : (.inr a₀ : Fin n ⊕ Fin (3 - 2)) ∉ S := fun h0S ↦
      Sum.inr_ne_inl ((hT_iff (.inr a₀) (Or.inr (Or.inr rfl))).mp h0S)
    refine not_isKSudokuColoring_of_uncolored_endpoint huv_ne (Or.inr ⟨rfl, rfl⟩) a₀ hS
      hv_notS ha₀_notS ?_
    rcases hR_not with hR0 | ⟨hv1_lt, hR_uncol⟩
    · refine Or.inl fun y hy ↦ ?_
      rcases pathGraph_adj.mp hy with h | h
      · exfalso; have := y.isLt; omega
      · exact Fin.ext (by omega)
    · refine Or.inr ⟨⟨v.val + 1, hv1_lt⟩,
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
        hR_uncol hv1_lt, pathGraph_adj.mpr (Or.inl rfl), fun y hy ↦ ?_⟩
      rcases pathGraph_adj.mp hy with h | h
      · exact Or.inr (Fin.ext (by dsimp; omega))
      · exact Or.inl (Fin.ext (by omega))
  · have hu_notS : (.inl u : Fin n ⊕ Fin (3 - 2)) ∉ S := fun huS ↦
      Sum.inl_injective.ne huv_ne ((hT_iff (.inl u) (Or.inl rfl)).mp huS)
    have ha₀_notS : (.inr a₀ : Fin n ⊕ Fin (3 - 2)) ∉ S := fun h0S ↦
      Sum.inr_ne_inl ((hT_iff (.inr a₀) (Or.inr (Or.inr rfl))).mp h0S)
    refine not_isKSudokuColoring_of_uncolored_endpoint huv_ne (Or.inl ⟨rfl, rfl⟩) a₀ hS
      hu_notS ha₀_notS ?_
    rcases hL_not with hL0 | ⟨hu_pos, hL_uncol⟩
    · refine Or.inl fun y hy ↦ ?_
      rcases pathGraph_adj.mp hy with h | h
      · exact Fin.ext (by omega)
      · exfalso; omega
    · have hu1_lt : u.val - 1 < n := by have := u.isLt; omega
      refine Or.inr ⟨⟨u.val - 1, hu1_lt⟩,
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
        hL_uncol hu1_lt, pathGraph_adj.mpr (Or.inr (by dsimp; omega)), fun y hy ↦ ?_⟩
      rcases pathGraph_adj.mp hy with h | h
      · exact Or.inl (Fin.ext (by omega))
      · exact Or.inr (Fin.ext (by dsimp; omega))
  · have hu_notS : (.inl u : Fin n ⊕ Fin (3 - 2)) ∉ S := fun huS ↦
      Sum.inl_ne_inr ((hT_iff (.inl u) (Or.inl rfl)).mp huS)
    have hv_notS : (.inl v : Fin n ⊕ Fin (3 - 2)) ∉ S := fun hvS ↦
      Sum.inl_ne_inr ((hT_iff (.inl v) (Or.inr (Or.inl rfl))).mp hvS)
    let a := u.val - 1
    let b := min (v.val + 1) (n - 1)
    let k := b - a + 1
    have hab : a + 1 ≤ b := by have := v.isLt; dsimp [a, b]; omega
    let fFun : Fin k → Fin n ⊕ Fin (3 - 2) := fun i ↦
      .inl ⟨a + i.val, by have := i.isLt; dsimp [a, b, k] at *; omega⟩
    have hf_inj : Function.Injective fFun := fun i j hij ↦
      Fin.ext (by have := Fin.mk.inj (Sum.inl.inj hij); omega)
    let f : pathGraph k ↪g attachCliqueOnEdge (pathGraph n) u v 3 :=
      { toFun := fFun
        inj' := hf_inj
        map_rel_iff' := @fun i j ↦ by
          dsimp [fFun]
          rw [attachCliqueOnEdge_adj_inl_inl, pathGraph_adj, pathGraph_adj]
          dsimp
          omega }
    have hmem_range : ∀ x : Fin n, a ≤ x.val → x.val ≤ b →
        (.inl x : Fin n ⊕ Fin (3 - 2)) ∈ Set.range f := fun x hax hxb ↦
      ⟨⟨x.val - a, by dsimp [k]; omega⟩, congrArg Sum.inl (Fin.ext (by dsimp; omega))⟩
    refine not_isKSudokuColoring_three_of_pathGraph_emb hS.isExtendablePartialColoring
      (by dsimp [k]; omega : 1 ≤ k) f (fun i ↦ ?_) (fun i y₁ y₂ hy₁ hy₂ hadj₁ hadj₂ ↦ ?_) hS
    · have hi_lt : i.val < b - a + 1 := i.isLt
      let xi : Fin n := ⟨a + i.val, by dsimp [a, b] at *; omega⟩
      change (.inl xi : Fin n ⊕ Fin (3 - 2)) ∉ S
      by_cases hm_u : a + i.val = u.val
      · have hxi : xi = u := Fin.ext hm_u
        exact hxi ▸ hu_notS
      · by_cases hm_v : a + i.val = v.val
        · have hxi : xi = v := Fin.ext hm_v
          exact hxi ▸ hv_notS
        · by_cases hm_lt : a + i.val < u.val
          · rcases hL_not with hL0 | ⟨_, hL_uncol⟩
            · exfalso; dsimp [a] at hm_lt; omega
            · have hm_eq : a + i.val = u.val - 1 := by dsimp [a] at *; omega
              have hxi : xi = ⟨u.val - 1, by have := u.isLt; omega⟩ := Fin.ext hm_eq
              exact hxi ▸ hL_uncol (by have := u.isLt; omega)
          · rcases hR_not with hR0 | ⟨hv1_lt, hR_uncol⟩
            · exfalso; dsimp [b] at hi_lt; omega
            · have hm_eq : a + i.val = v.val + 1 := by dsimp [b] at hi_lt; omega
              have hxi : xi = ⟨v.val + 1, hv1_lt⟩ := Fin.ext hm_eq
              exact hxi ▸ hR_uncol hv1_lt
    · have hi_lt : i.val < b - a + 1 := i.isLt
      let xi : Fin n := ⟨a + i.val, by dsimp [a, b] at *; omega⟩
      have hfi : f i = .inl xi := rfl
      rw [hfi] at hadj₁ hadj₂
      by_cases hm_uv : a + i.val = u.val ∨ a + i.val = v.val
      · have honly_inr : ∀ y : Fin n ⊕ Fin (3 - 2), y ∉ Set.range f →
            (attachCliqueOnEdge (pathGraph n) u v 3).Adj (.inl xi) y → y = .inr a₀ := by
          rintro (x | c_idx) hy hadj_y
          · exfalso; apply hy; apply hmem_range x
            · rcases pathGraph_adj.mp (attachCliqueOnEdge_adj_inl_inl.mp hadj_y) with h | h <;>
                dsimp [xi, a] at h ⊢ <;> omega
            · have hx_lt := x.isLt
              rcases pathGraph_adj.mp (attachCliqueOnEdge_adj_inl_inl.mp hadj_y) with h | h <;>
                dsimp [xi, b] at h ⊢ <;> omega
          · exact congrArg Sum.inr (ha₀_uniq c_idx)
        exact (honly_inr y₁ hy₁ hadj₁).trans (honly_inr y₂ hy₂ hadj₂).symm
      · rw [not_or] at hm_uv
        have hxi_u : xi ≠ u := fun h ↦ hm_uv.1 (congrArg Fin.val h)
        have hxi_v : xi ≠ v := fun h ↦ hm_uv.2 (congrArg Fin.val h)
        have hdeg_xi : (attachCliqueOnEdge (pathGraph n) u v 3).degree (.inl xi) ≤ 2 := by
          rw [degree_attachCliqueOnEdge_inl_of_ne hxi_u hxi_v]
          exact degree_pathGraph_le_two n xi
        by_cases hm_lt : a + i.val < u.val
        · have hadj_xi_u : (attachCliqueOnEdge (pathGraph n) u v 3).Adj (.inl xi) (.inl u) :=
            attachCliqueOnEdge_adj_inl_inl.mpr
              (pathGraph_adj.mpr (Or.inl (by dsimp [xi, a] at *; omega)))
          have hu_range : (.inl u : Fin n ⊕ Fin (3 - 2)) ∈ Set.range f :=
            hmem_range u (by dsimp [a]; omega) (by have := v.isLt; dsimp [b]; omega)
          exact eq_of_degree_le_two_of_adj hdeg_xi hadj_xi_u
            (fun h ↦ hy₁ (h ▸ hu_range)) (fun h ↦ hy₂ (h ▸ hu_range)) hadj₁ hadj₂
        · have hadj_xi_v : (attachCliqueOnEdge (pathGraph n) u v 3).Adj (.inl xi) (.inl v) :=
            attachCliqueOnEdge_adj_inl_inl.mpr
              (pathGraph_adj.mpr (Or.inr (by dsimp [xi, b] at *; omega)))
          have hv_range : (.inl v : Fin n ⊕ Fin (3 - 2)) ∈ Set.range f :=
            hmem_range v (by dsimp [a]; omega) (by have := v.isLt; dsimp [b]; omega)
          exact eq_of_degree_le_two_of_adj hdeg_xi hadj_xi_v
            (fun h ↦ hy₁ (h ▸ hv_range)) (fun h ↦ hy₂ (h ▸ hv_range)) hadj₁ hadj₂

private lemma le_kSudokuNumber_attachCliqueOnEdge_pathGraph_three_of_step {n : ℕ} (hn : 3 ≤ n)
    {u v : Fin n} (hstep : u.val + 1 = v.val) :
    (n + 2) / 2 ≤ (attachCliqueOnEdge (pathGraph n) u v 3).kSudokuNumber 3 := by
  classical
  let H := attachCliqueOnEdge (pathGraph n) u v 3
  let a₀ : Fin (3 - 2) := ⟨0, by omega⟩
  have huv : (pathGraph n).Adj u v := pathGraph_adj.mpr (Or.inl hstep)
  have hcol : H.Colorable 3 := by
    rw [← chromaticNumber_le_iff_colorable,
      chromaticNumber_attachCliqueOnEdge_of_isBipartite (isBipartite_pathGraph n) huv (by omega)]
  rw [le_kSudokuNumber_iff hcol]
  intro S c₀ hS
  obtain ⟨c, hc⟩ := isExtendablePartialColoring_iff.mp hS.isExtendablePartialColoring
  have hleaves := subset_of_isKSudokuColoring_of_three_le (by omega) hS
  have hadj_outside : ∀ (k : ℕ) (hk : k + 1 < n),
      k ≠ u.val → k ≠ v.val → k + 1 ≠ u.val → k + 1 ≠ v.val →
        (.inl ⟨k, by omega⟩ : Fin n ⊕ Fin (3 - 2)) ∈ S ∨
          (.inl ⟨k + 1, hk⟩ : Fin n ⊕ Fin (3 - 2)) ∈ S := by
    intro k hk hku hkv hk1u hk1v
    by_contra hboth
    rw [not_or] at hboth
    let x : Fin n := ⟨k, by omega⟩
    let y : Fin n := ⟨k + 1, hk⟩
    have hxu : x ≠ u := fun h ↦ hku (congrArg Fin.val h)
    have hxv : x ≠ v := fun h ↦ hkv (congrArg Fin.val h)
    have hyu : y ≠ u := fun h ↦ hk1u (congrArg Fin.val h)
    have hyv : y ≠ v := fun h ↦ hk1v (congrArg Fin.val h)
    have hdx : H.degree (.inl x) ≤ 2 := by
      rw [degree_attachCliqueOnEdge_inl_of_ne hxu hxv]; exact degree_pathGraph_le_two n x
    have hdy : H.degree (.inl y) ≤ 2 := by
      rw [degree_attachCliqueOnEdge_inl_of_ne hyu hyv]; exact degree_pathGraph_le_two n y
    exact not_isKSudokuColoring_of_adj_degree_le (by omega) hS.isExtendablePartialColoring
      (attachCliqueOnEdge_adj_inl_inl.mpr (pathGraph_adj.mpr (Or.inl rfl)))
      hboth.1 hboth.2 hdx hdy hS
  let L := u.val
  let R := n - 1 - v.val
  have hn_eq : L + R + 2 = n := by have := v.isLt; dsimp [L, R]; omega
  let T : Set (Fin n ⊕ Fin (3 - 2)) := {.inl u, .inl v, .inr a₀}
  let φ : Fin L → Fin n ⊕ Fin (3 - 2) := fun i ↦
    .inl ⟨i.val, by have := i.isLt; dsimp [L] at *; omega⟩
  let ψ : Fin R → Fin n ⊕ Fin (3 - 2) := fun i ↦ .inl ⟨n - 1 - i.val, by omega⟩
  let A_L : Set (Fin L) :=
    {i : Fin L | ∃ hk : i.val < n, (.inl ⟨i.val, hk⟩ : Fin n ⊕ Fin (3 - 2)) ∈ S}
  let A_R : Set (Fin R) :=
    {i : Fin R | ∃ hk : n - 1 - i.val < n, (.inl ⟨n - 1 - i.val, hk⟩ : Fin n ⊕ Fin (3 - 2)) ∈ S}
  have hP_bounds := ncard_fin_pred_ge (L := L)
    (p := fun k ↦ ∃ hk : k < n, (.inl ⟨k, hk⟩ : Fin n ⊕ Fin (3 - 2)) ∈ S)
    (fun h0L ↦ ⟨by omega, hleaves (isLeaf_attachCliqueOnEdge_inl_of_ne
      (isLeaf_pathGraph_zero (by omega))
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; dsimp [L] at h0L; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; dsimp [L] at h0L; omega) 3)⟩)
    (fun k hkL ↦ (hadj_outside k (by dsimp [L] at hkL; omega)
      (by dsimp [L] at hkL; omega) (by dsimp [L] at hkL; omega)
      (by dsimp [L] at hkL; omega) (by dsimp [L] at hkL; omega)).imp
      (fun h ↦ ⟨by dsimp [L] at hkL; omega, h⟩) (fun h ↦ ⟨by dsimp [L] at hkL; omega, h⟩))
  have hQ_bounds := ncard_fin_pred_ge (L := R)
    (p := fun k ↦ ∃ hk : n - 1 - k < n, (.inl ⟨n - 1 - k, hk⟩ : Fin n ⊕ Fin (3 - 2)) ∈ S)
    (fun h0R ↦ ⟨by omega, hleaves (isLeaf_attachCliqueOnEdge_inl_of_ne
      (isLeaf_pathGraph_last (by omega))
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; dsimp [R] at h0R; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; dsimp [R] at h0R; omega) 3)⟩)
    (fun k hkR ↦ by
      have hor := hadj_outside (n - 1 - (k + 1)) (by dsimp [R] at hkR; omega)
        (by dsimp [R] at hkR; omega) (by dsimp [R] at hkR; omega)
        (by dsimp [R] at hkR; omega) (by dsimp [R] at hkR; omega)
      have heq_idx : (⟨n - 1 - (k + 1) + 1, by dsimp [R] at hkR; omega⟩ : Fin n) =
          ⟨n - 1 - k, by omega⟩ := Fin.ext (by dsimp; dsimp [R] at hkR; omega)
      rw [heq_idx] at hor
      exact hor.symm.imp (fun h ↦ ⟨by omega, h⟩) (fun h ↦ ⟨by dsimp [R] at hkR; omega, h⟩))
  have hSP_eq : (φ '' A_L).ncard = A_L.ncard :=
    Set.ncard_image_of_injective A_L fun _ _ h ↦ Fin.ext (Fin.mk.inj (Sum.inl.inj h))
  have hSQ_eq : (ψ '' A_R).ncard = A_R.ncard :=
    Set.ncard_image_of_injective A_R fun i j h ↦ by
      have hv := Fin.mk.inj (Sum.inl.inj h)
      exact Fin.ext (by have := i.isLt; have := j.isLt; dsimp [R] at *; omega)
  have hST_pos : 1 ≤ (S ∩ T).ncard := by
    by_contra h0
    have hempty : S ∩ T = ∅ := (Set.ncard_eq_zero (s := S ∩ T)).mp (by omega)
    obtain ⟨c₂, hc₂_ne, hc₂_eq⟩ := exists_ne_coloring_compl_triangle hstep a₀ c
    have hc₂ : ∀ z : S, c₂ z.1 = c₀ z := fun z ↦ by
      have hzT : z.1 ∉ T := fun hzT ↦ Set.notMem_empty z.1 (hempty ▸ ⟨z.2, hzT⟩)
      exact (hc₂_eq z.1 hzT).trans (hc z)
    exact hc₂_ne (hS.eq_of_extends hc₂ hc)
  have hdisj_PT : Disjoint (φ '' A_L) (S ∩ T) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, _, rfl⟩ ⟨_, hT⟩
    rcases hT with h | h | h
    · have := congrArg Fin.val (Sum.inl.inj h); have := i.isLt; dsimp [φ, L] at *; omega
    · have := congrArg Fin.val (Sum.inl.inj h); have := i.isLt; dsimp [φ, L] at *; omega
    · exact Sum.inl_ne_inr h
  have hdisj_PT_Q : Disjoint ((φ '' A_L) ∪ (S ∩ T)) (ψ '' A_R) := by
    rw [Set.disjoint_left]
    rintro _ (⟨i, _, rfl⟩ | ⟨_, hT⟩) ⟨j, _, h_eq⟩
    · have := congrArg Fin.val (Sum.inl.inj h_eq)
      have := i.isLt; have := j.isLt; dsimp [φ, ψ, L, R] at *; omega
    · subst h_eq
      rcases hT with h | h | h
      · have := congrArg Fin.val (Sum.inl.inj h); have := j.isLt; dsimp [ψ, R] at *; omega
      · have := congrArg Fin.val (Sum.inl.inj h); have := j.isLt; dsimp [ψ, R] at *; omega
      · exact Sum.inr_ne_inl h.symm
  have hsum_le : A_L.ncard + (S ∩ T).ncard + A_R.ncard ≤ S.ncard := by
    have hsub : ((φ '' A_L) ∪ (S ∩ T)) ∪ (ψ '' A_R) ⊆ S := by
      refine Set.union_subset (Set.union_subset ?_ Set.inter_subset_left) ?_
      · rintro _ ⟨i, ⟨_, hiS⟩, rfl⟩; exact hiS
      · rintro _ ⟨i, ⟨_, hiS⟩, rfl⟩; exact hiS
    have hle := Set.ncard_le_ncard hsub (Set.toFinite S)
    rwa [Set.ncard_union_eq hdisj_PT_Q (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hdisj_PT (Set.toFinite _) (Set.toFinite _), hSP_eq, hSQ_eq] at hle
  have hP_ge : (L + 1) / 2 ≤ A_L.ncard := hP_bounds.1
  have hQ_ge : (R + 1) / 2 ≤ A_R.ncard := hQ_bounds.1
  by_cases hpar : ¬ (L % 2 = 0 ∧ R % 2 = 0)
  · omega
  · push Not at hpar
    obtain ⟨hL_even, hR_even⟩ := hpar
    by_cases hST2 : 2 ≤ (S ∩ T).ncard
    · omega
    · by_cases hL_adj : 2 ≤ L ∧ ∃ hk : L - 1 < n,
          (.inl ⟨L - 1, hk⟩ : Fin n ⊕ Fin (3 - 2)) ∈ S
      · have hP_plus : L / 2 + 1 ≤ A_L.ncard := hP_bounds.2 hL_even hL_adj.1 hL_adj.2
        omega
      · by_cases hR_adj : 2 ≤ R ∧ ∃ hk : v.val + 1 < n,
            (.inl ⟨v.val + 1, hk⟩ : Fin n ⊕ Fin (3 - 2)) ∈ S
        · obtain ⟨hR2, hkv1, hmem_v1⟩ := hR_adj
          have hidx : (⟨n - 1 - (R - 1), by omega⟩ : Fin n) = ⟨v.val + 1, hkv1⟩ :=
            Fin.ext (by dsimp [R] at *; omega)
          have hQ_plus : R / 2 + 1 ≤ A_R.ncard :=
            hQ_bounds.2 hR_even hR2 ⟨by omega, hidx.symm ▸ hmem_v1⟩
          omega
        · exfalso
          have hST_one : (S ∩ T).ncard = 1 := by omega
          exact not_isKSudokuColoring_of_singleton_triangle hstep a₀ hS hST_one
            (by
              by_cases hL0 : L = 0
              · exact Or.inl hL0
              · exact Or.inr ⟨by omega, fun hk hmem ↦ hL_adj ⟨by omega, hk, hmem⟩⟩)
            (by
              by_cases hR0 : R = 0
              · exact Or.inl hR0
              · exact Or.inr ⟨by dsimp [R] at *; omega,
                  fun hk hmem ↦ hR_adj ⟨by omega, hk, hmem⟩⟩)

/-- For every `2 ≤ n` and every edge `huv : (pathGraph n).Adj u v`, attaching `K_3` along `{u, v}`
yields a graph of chromatic Sudoku number `(n + 2) / 2`. -/
theorem chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_three_val {n : ℕ} (hn : 2 ≤ n)
    {u v : Fin n} (huv : (pathGraph n).Adj u v) :
    (attachCliqueOnEdge (pathGraph n) u v 3).chromaticSudokuNumber = (n + 2) / 2 := by
  apply le_antisymm
  · have hle := chromaticSudokuNumber_attachCliqueOnEdge_le (m := 3) (isBipartite_pathGraph n) huv
      (by omega)
    rw [kSudokuNumber_pathGraph_three (by omega)] at hle
    omega
  · rcases eq_or_lt_of_le hn with rfl | hn3
    · rw [chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_two (by omega) huv]
    · rw [chromaticSudokuNumber_eq_kSudokuNumber_of_chromaticNumber_eq
        (chromaticNumber_attachCliqueOnEdge_of_isBipartite (isBipartite_pathGraph n) huv
          (by omega))]
      rcases pathGraph_adj.mp huv with hstep | hstep
      · exact le_kSudokuNumber_attachCliqueOnEdge_pathGraph_three_of_step hn3 hstep
      · rw [attachCliqueOnEdge_comm]
        exact le_kSudokuNumber_attachCliqueOnEdge_pathGraph_three_of_step hn3 hstep

/-- For every `2 ≤ n` and every edge `huv : (pathGraph n).Adj u v`, the chromatic Sudoku number of
`attachCliqueOnEdge (pathGraph n) u v 3` equals `(pathGraph n).kSudokuNumber 3`. -/
theorem chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_three_eq {n : ℕ} (hn : 2 ≤ n)
    {u v : Fin n} (huv : (pathGraph n).Adj u v) :
    (attachCliqueOnEdge (pathGraph n) u v 3).chromaticSudokuNumber =
      (pathGraph n).kSudokuNumber 3 := by
  rw [chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_three_val hn huv,
    kSudokuNumber_pathGraph_three (by omega)]

end CaseThree

end Papers.arxiv_2505_04920
