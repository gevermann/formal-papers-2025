module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Kauers, Isaac Wood, "Exploring the
   Meta Flip Graph for Matrix Multiplication", arXiv:2510.19787,
   https://arxiv.org/abs/2510.19787. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19787.FlipGraph

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Connectivity of the Fixed-Format Flip Graph

This module proves that the fixed-format flip graph over any commutative ring `R` is symmetric and
connected, establishing Kauers–Moosbauer Theorem 9 (cited at `main.tex:108-109`): starting from
any valid matrix multiplication scheme of format `(n, m, p)`, a scheme of minimal tensor rank
`tensorRank R n m p` is always reachable via flip, reduction, and plus edges.

## Main results

* `Papers.arxiv_2510_19787.flipReachable_reindex`: permuting the rank-1 terms of a scheme is
  reachable in the flip graph.
* `Papers.arxiv_2510_19787.FlipReachable.symm`: flip-graph reachability is symmetric.
* `Papers.arxiv_2510_19787.flipGraph_connected`: any two exact schemes of format `(n, m, p)` are
  connected in the flip graph over every commutative ring `R`.
* `Papers.arxiv_2510_19787.exists_flipReachable_tensorRank`: an algorithm of minimal rank
  `tensorRank R n m p` can always be reached in the flip graph (`main.tex:108-109`).
-/

public section

namespace Papers.arxiv_2510_19787

section Connectivity

variable {R : Type*} [CommRing R] {n m p : ℕ}

private def moveToEndEquiv {r : ℕ} (pos : Fin r) : Fin r ≃ Fin r where
  toFun j :=
    if h1 : j.val < pos.val then
      j
    else if h2 : j.val + 1 < r then
      ⟨j.val + 1, h2⟩
    else
      pos
  invFun k :=
    if h1 : k.val < pos.val then
      k
    else if h2 : pos.val < k.val then
      ⟨k.val - 1, by omega⟩
    else
      ⟨r - 1, by omega⟩
  left_inv j := by
    have hj := j.isLt
    have hpos := pos.isLt
    ext
    dsimp only
    by_cases h1 : j.val < pos.val
    · simp [h1]
    · by_cases h2 : j.val + 1 < r
      · have hlt : ¬ j.val + 1 < pos.val := by omega
        have hgt : pos.val < j.val + 1 := by omega
        simp [h1, h2, hlt, hgt]
      · have hlt : ¬ pos.val < pos.val := lt_irrefl _
        simp only [h1, h2, ↓reduceDIte, hlt]
        omega
  right_inv k := by
    have hk := k.isLt
    have hpos := pos.isLt
    ext
    dsimp only
    by_cases h1 : k.val < pos.val
    · simp [h1]
    · by_cases h2 : pos.val < k.val
      · have hlt : ¬ k.val - 1 < pos.val := by omega
        have hlt2 : k.val - 1 + 1 < r := by omega
        simp only [h1, h2, ↓reduceDIte, hlt, hlt2]
        omega
      · have heq : k.val = pos.val := by omega
        have hlt : ¬ r - 1 < pos.val := by omega
        have hlt2 : ¬ r - 1 + 1 < r := by omega
        simp only [h1, h2, ↓reduceDIte, hlt, hlt2]
        omega

private lemma moveToEndEquiv_symm_self {r : ℕ} (j : Fin (r + 1)) :
    (moveToEndEquiv j).symm j = Fin.last r := by
  ext
  simp [moveToEndEquiv]

private lemma moveToEndEquiv_symm_succAbove {r : ℕ} (j : Fin (r + 1)) (l' : Fin r) :
    (moveToEndEquiv j).symm (j.succAbove l') = l'.castSucc := by
  ext
  simp only [moveToEndEquiv, Equiv.coe_fn_symm_mk, Fin.succAbove, Fin.lt_def]
  by_cases h : l'.val < j.val
  · simp [h]
  · have hlt : ¬ l'.val + 1 < j.val := by omega
    have hgt : j.val < l'.val + 1 := by omega
    simp [h, hlt, hgt]

private lemma succAbove_castSucc_moveToEndEquiv_symm {r : ℕ} (i l : Fin r) (hli : l ≠ i) :
    i.castSucc.succAbove ((moveToEndEquiv i).symm l) = l.castSucc := by
  have hi := i.isLt
  have hl := l.isLt
  have hval : l.val ≠ i.val := fun h ↦ hli (Fin.ext h)
  ext
  simp only [moveToEndEquiv, Equiv.coe_fn_symm_mk, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp_all <;> omega

private lemma succAbove_castSucc_moveToEndEquiv_symm_self {r : ℕ} (i : Fin r) :
    i.castSucc.succAbove ((moveToEndEquiv i).symm i) = Fin.last r := by
  have hi := i.isLt
  ext
  simp only [moveToEndEquiv, Equiv.coe_fn_symm_mk, lt_irrefl, ↓reduceDIte, Fin.succAbove,
    Fin.lt_def, Fin.val_castSucc, Fin.val_last]
  split_ifs <;> simp_all <;> omega

private lemma exactScheme_eq_of_scheme_eq {r : ℕ} {S₁ S₂ : Scheme R n m p r}
    {h₁ : S₁.IsValid} {h₂ : S₂.IsValid} (h : S₁ = S₂) :
    (⟨r, S₁, h₁⟩ : ExactScheme R n m p) = ⟨r, S₂, h₂⟩ := by
  subst h
  rfl

private lemma exactScheme_eq_finCongr {a b : ℕ} (hab : a = b) (T : Scheme R n m p a)
    (hT : T.IsValid) :
    (⟨a, T, hT⟩ : ExactScheme R n m p) =
      ⟨b, T.reindex (finCongr hab.symm), T.isValid_reindex (finCongr hab.symm) hT⟩ := by
  subst hab
  rfl

private lemma flipReachable_moveToEnd {r : ℕ} (S : Scheme R n m p r) (hS : S.IsValid)
    (pos : Fin r) :
    FlipReachable ⟨r, S, hS⟩
      ⟨r, S.reindex (moveToEndEquiv pos), S.isValid_reindex (moveToEndEquiv pos) hS⟩ := by
  let S₁ := S.splitLeft pos (S.left pos)
  have hS₁ : S₁.IsValid := Scheme.isValid_of_tensor_eq (S.tensor_splitLeft pos (S.left pos)) hS
  have hstep1 : FlipEdge ⟨r, S, hS⟩ ⟨r + 1, S₁, hS₁⟩ :=
    FlipEdge.plus (PlusStep.splitLeft S hS pos (S.left pos))
  have hz : S₁.left pos.castSucc = 0 := by
    simp [S₁]
  let S₂ := S₁.deleteTerm pos.castSucc
  have hS₂ : S₂.IsValid :=
    Scheme.isValid_of_tensor_eq (S₁.tensor_deleteTerm_of_zero pos.castSucc (Or.inl hz)) hS₁
  have hstep2 : FlipEdge ⟨r + 1, S₁, hS₁⟩ ⟨r, S₂, hS₂⟩ :=
    FlipEdge.reduction (ReductionStep.zero S₁ hS₁ pos.castSucc (Or.inl hz))
  have hcast : ∀ (l : Fin r) (hl : l.val + 1 < r),
      pos.castSucc.succAbove l = (moveToEndEquiv pos l).castSucc := by
    intro l hl
    ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, moveToEndEquiv, Equiv.coe_fn_mk]
    split_ifs <;> simp_all
  have hlast : ∀ (l : Fin r), ¬ l.val + 1 < r → pos.castSucc.succAbove l = Fin.last r := by
    intro l hl
    ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
    split_ifs <;> simp_all <;> omega
  have hnotlast_ne : ∀ (l : Fin r) (hl : l.val + 1 < r), moveToEndEquiv pos l ≠ pos := by
    intro l hl hEq
    have hv := congrArg Fin.val hEq
    simp only [moveToEndEquiv, Equiv.coe_fn_mk] at hv
    split_ifs at hv <;> simp_all; omega
  have hlast_eq : ∀ (l : Fin r), ¬ l.val + 1 < r → moveToEndEquiv pos l = pos := by
    intro l hl
    ext
    simp only [moveToEndEquiv, Equiv.coe_fn_mk]
    split_ifs <;> omega
  have hEq : S₂ = S.reindex (moveToEndEquiv pos) := by
    ext l a b
    · simp only [S₂, S₁, Scheme.deleteTerm_left, Scheme.splitLeft_eq, Scheme.appendTerm_left,
        Scheme.reindex_left]
      by_cases hl : l.val + 1 < r
      · rw [hcast l hl, Fin.snoc_castSucc, Scheme.setLeft_left]
        simp [hnotlast_ne l hl]
      · rw [hlast l hl, Fin.snoc_last, hlast_eq l hl]
    · simp only [S₂, S₁, Scheme.deleteTerm_right, Scheme.splitLeft_eq, Scheme.appendTerm_right,
        Scheme.reindex_right]
      by_cases hl : l.val + 1 < r
      · rw [hcast l hl, Fin.snoc_castSucc, Scheme.setLeft_right]
      · rw [hlast l hl, Fin.snoc_last, hlast_eq l hl]
    · simp only [S₂, S₁, Scheme.deleteTerm_out, Scheme.splitLeft_eq, Scheme.appendTerm_out,
        Scheme.reindex_out]
      by_cases hl : l.val + 1 < r
      · rw [hcast l hl, Fin.snoc_castSucc, Scheme.setLeft_out]
      · rw [hlast l hl, Fin.snoc_last, hlast_eq l hl]
  have hE : (⟨r, S₂, hS₂⟩ : ExactScheme R n m p) =
      ⟨r, S.reindex (moveToEndEquiv pos), S.isValid_reindex (moveToEndEquiv pos) hS⟩ :=
    exactScheme_eq_of_scheme_eq hEq
  rw [← hE]
  exact FlipReachable.head hstep1 (FlipReachable.single hstep2)

/-- Reindexing the rank-1 terms of any exact scheme by any permutation `σ : Fin r ≃ Fin r`
is reachable in the flip graph. -/
theorem flipReachable_reindex {r : ℕ} (S : Scheme R n m p r) (hS : S.IsValid)
    (σ : Fin r ≃ Fin r) :
    FlipReachable ⟨r, S, hS⟩ ⟨r, S.reindex σ, S.isValid_reindex σ hS⟩ := by
  have haux : ∀ k (hk : k ≤ r),
      ∃ τ : Fin r ≃ Fin r,
        FlipReachable ⟨r, S, hS⟩ ⟨r, S.reindex τ, S.isValid_reindex τ hS⟩ ∧
        ∀ (j : ℕ) (hj : j < k), τ ⟨r - k + j, by omega⟩ = σ ⟨j, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Equiv.refl (Fin r), ?_, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
      have hEq : S.reindex (Equiv.refl (Fin r)) = S := by ext <;> rfl
      have hE : (⟨r, S.reindex (Equiv.refl (Fin r)),
          S.isValid_reindex (Equiv.refl (Fin r)) hS⟩ : ExactScheme R n m p) = ⟨r, S, hS⟩ := by
        cases hEq; rfl
      rw [hE]
      exact FlipReachable.refl _
    | succ k ih =>
      intro hk
      obtain ⟨τ, hreach, hinv⟩ := ih (by omega)
      let pos : Fin r := τ.symm (σ ⟨k, by omega⟩)
      have hpos_lt : pos.val < r - k := by
        by_contra hge
        push Not at hge
        let j := pos.val - (r - k)
        have hj : j < k := by omega
        have hpos_eq : pos = ⟨r - k + j, by omega⟩ := by ext; dsimp [j]; omega
        have h1 : τ pos = σ ⟨j, by omega⟩ := by rw [hpos_eq]; exact hinv j hj
        have h2 : τ pos = σ ⟨k, by omega⟩ := τ.apply_symm_apply _
        have hjk : (⟨j, by omega⟩ : Fin r) = ⟨k, by omega⟩ := σ.injective (h1.symm.trans h2)
        have : j = k := congrArg Fin.val hjk
        omega
      let τ' : Fin r ≃ Fin r := (moveToEndEquiv pos).trans τ
      have hstep := flipReachable_moveToEnd (S.reindex τ) (S.isValid_reindex τ hS) pos
      have hre : (S.reindex τ).reindex (moveToEndEquiv pos) = S.reindex τ' := by
        ext <;> rfl
      have hE : (⟨r, (S.reindex τ).reindex (moveToEndEquiv pos),
          (S.reindex τ).isValid_reindex (moveToEndEquiv pos) (S.isValid_reindex τ hS)⟩ :
            ExactScheme R n m p) = ⟨r, S.reindex τ', S.isValid_reindex τ' hS⟩ := by
        cases hre; rfl
      rw [hE] at hstep
      refine ⟨τ', hreach.trans hstep, fun j hj ↦ ?_⟩
      change τ (moveToEndEquiv pos ⟨r - (k + 1) + j, by omega⟩) = σ ⟨j, by omega⟩
      by_cases hjk : j = k
      · subst hjk
        have hmove : moveToEndEquiv pos ⟨r - (j + 1) + j, by omega⟩ = pos := by
          ext; simp only [moveToEndEquiv, Equiv.coe_fn_mk]; split_ifs <;> omega
        rw [hmove]
        exact τ.apply_symm_apply _
      · have hmove : moveToEndEquiv pos ⟨r - (k + 1) + j, by omega⟩ = ⟨r - k + j, by omega⟩ := by
          have hpos_val := hpos_lt
          ext; simp only [moveToEndEquiv, Equiv.coe_fn_mk]; split_ifs <;> simp_all <;> omega
        rw [hmove]
        exact hinv j (by omega)
  obtain ⟨τ, hreach, hinv⟩ := haux r (le_refl r)
  have hτσ : τ = σ := Equiv.ext fun j ↦ by
    have := hinv j.val j.isLt
    simpa only [Nat.sub_self, zero_add, Fin.eta] using this
  subst hτσ
  exact hreach

private lemma flipReachable_of_eq_rank_reindex {E₁ E₂ : ExactScheme R n m p}
    (hr : E₁.rank = E₂.rank) (σ : Fin E₂.rank ≃ Fin E₁.rank)
    (h : E₂.scheme = E₁.scheme.reindex σ) : FlipReachable E₁ E₂ := by
  rcases E₁ with ⟨r₁, S₁, hS₁⟩
  rcases E₂ with ⟨r₂, S₂, hS₂⟩
  dsimp only at hr σ h
  subst hr
  subst h
  exact flipReachable_reindex S₁ hS₁ σ

private lemma flipReachable_symm_edge {E₁ E₂ : ExactScheme R n m p} (h : FlipEdge E₁ E₂) :
    FlipReachable E₂ E₁ := by
  cases h with
  | flip hf => exact FlipReachable.single (FlipEdge.flip hf.symm)
  | reduction hred =>
    cases hred with
    | zero S hS k hz =>
      rename_i r
      let S' := S.deleteTerm k
      have hS' : S'.IsValid :=
        Scheme.isValid_of_tensor_eq (S.tensor_deleteTerm_of_zero k hz) hS
      let S'' := S'.appendTerm (S.left k) (S.right k) (S.out k)
      have hS'' : S''.IsValid :=
        Scheme.isValid_of_tensor_eq (S'.tensor_appendTerm_of_zero _ _ _ hz) hS'
      have hplus : FlipEdge ⟨r, S', hS'⟩ ⟨r + 1, S'', hS''⟩ :=
        FlipEdge.plus (PlusStep.zero S' hS' (S.left k) (S.right k) (S.out k) hz)
      have hperm : S = S''.reindex (moveToEndEquiv k).symm := by
        ext l a b
        · simp only [S'', S', Scheme.reindex_left, Scheme.appendTerm_left]
          by_cases hlk : l = k
          · subst hlk; rw [moveToEndEquiv_symm_self, Fin.snoc_last]
          · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hlk
            rw [moveToEndEquiv_symm_succAbove, Fin.snoc_castSucc, Scheme.deleteTerm_left]
        · simp only [S'', S', Scheme.reindex_right, Scheme.appendTerm_right]
          by_cases hlk : l = k
          · subst hlk; rw [moveToEndEquiv_symm_self, Fin.snoc_last]
          · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hlk
            rw [moveToEndEquiv_symm_succAbove, Fin.snoc_castSucc, Scheme.deleteTerm_right]
        · simp only [S'', S', Scheme.reindex_out, Scheme.appendTerm_out]
          by_cases hlk : l = k
          · subst hlk; rw [moveToEndEquiv_symm_self, Fin.snoc_last]
          · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hlk
            rw [moveToEndEquiv_symm_succAbove, Fin.snoc_castSucc, Scheme.deleteTerm_out]
      exact FlipReachable.head hplus
        (flipReachable_of_eq_rank_reindex rfl (moveToEndEquiv k).symm hperm)
    | mergeOut S hS hij hU hV =>
      rename_i r i j
      let S' := S.mergeOut i j
      have hS' : S'.IsValid :=
        Scheme.isValid_of_tensor_eq (S.tensor_mergeOut hij hU hV) hS
      obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hij
      let S'' := S'.splitOut i' (S.out j)
      have hS'' : S''.IsValid :=
        Scheme.isValid_of_tensor_eq (S'.tensor_splitOut i' (S.out j)) hS'
      have hplus : FlipEdge ⟨r, S', hS'⟩ ⟨r + 1, S'', hS''⟩ :=
        FlipEdge.plus (PlusStep.splitOut S' hS' i' (S.out j))
      have hperm : S = S''.reindex (moveToEndEquiv j).symm := by
        ext l a b
        · simp only [S'', S', Scheme.reindex_left, Scheme.splitOut_eq, Scheme.appendTerm_left]
          by_cases hlj : l = j
          · subst hlj; rw [moveToEndEquiv_symm_self, Fin.snoc_last, Scheme.mergeOut_eq,
              Scheme.deleteTerm_left, Scheme.setOut_left, hi', hU]
          · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hlj
            rw [moveToEndEquiv_symm_succAbove, Fin.snoc_castSucc, Scheme.setOut_left,
              Scheme.mergeOut_eq, Scheme.deleteTerm_left, Scheme.setOut_left]
        · simp only [S'', S', Scheme.reindex_right, Scheme.splitOut_eq, Scheme.appendTerm_right]
          by_cases hlj : l = j
          · subst hlj; rw [moveToEndEquiv_symm_self, Fin.snoc_last, Scheme.mergeOut_eq,
              Scheme.deleteTerm_right, Scheme.setOut_right, hi', hV]
          · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hlj
            rw [moveToEndEquiv_symm_succAbove, Fin.snoc_castSucc, Scheme.setOut_right,
              Scheme.mergeOut_eq, Scheme.deleteTerm_right, Scheme.setOut_right]
        · simp only [S'', S', Scheme.reindex_out, Scheme.splitOut_eq, Scheme.appendTerm_out]
          by_cases hlj : l = j
          · subst hlj; rw [moveToEndEquiv_symm_self, Fin.snoc_last]
          · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hlj
            rw [moveToEndEquiv_symm_succAbove, Fin.snoc_castSucc, Scheme.setOut_out,
              Scheme.mergeOut_eq, Scheme.deleteTerm_out, Scheme.setOut_out]
            by_cases hli : l' = i'
            · subst hli; simp [hi']
            · have hne : j.succAbove l' ≠ i := by
                rw [← hi']; exact Fin.succAbove_right_injective.ne hli
              simp [hli, hne]
      exact FlipReachable.head hplus
        (flipReachable_of_eq_rank_reindex rfl (moveToEndEquiv j).symm hperm)
    | mergeRight S hS hij hU hW =>
      rename_i r i j
      let S' := S.mergeRight i j
      have hS' : S'.IsValid :=
        Scheme.isValid_of_tensor_eq (S.tensor_mergeRight hij hU hW) hS
      obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hij
      let S'' := S'.splitRight i' (S.right j)
      have hS'' : S''.IsValid :=
        Scheme.isValid_of_tensor_eq (S'.tensor_splitRight i' (S.right j)) hS'
      have hplus : FlipEdge ⟨r, S', hS'⟩ ⟨r + 1, S'', hS''⟩ :=
        FlipEdge.plus (PlusStep.splitRight S' hS' i' (S.right j))
      have hperm : S = S''.reindex (moveToEndEquiv j).symm := by
        ext l a b
        · simp only [S'', S', Scheme.reindex_left, Scheme.splitRight_eq, Scheme.appendTerm_left]
          by_cases hlj : l = j
          · subst hlj; rw [moveToEndEquiv_symm_self, Fin.snoc_last, Scheme.mergeRight_eq,
              Scheme.deleteTerm_left, Scheme.setRight_left, hi', hU]
          · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hlj
            rw [moveToEndEquiv_symm_succAbove, Fin.snoc_castSucc, Scheme.setRight_left,
              Scheme.mergeRight_eq, Scheme.deleteTerm_left, Scheme.setRight_left]
        · simp only [S'', S', Scheme.reindex_right, Scheme.splitRight_eq, Scheme.appendTerm_right]
          by_cases hlj : l = j
          · subst hlj; rw [moveToEndEquiv_symm_self, Fin.snoc_last]
          · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hlj
            rw [moveToEndEquiv_symm_succAbove, Fin.snoc_castSucc, Scheme.setRight_right,
              Scheme.mergeRight_eq, Scheme.deleteTerm_right, Scheme.setRight_right]
            by_cases hli : l' = i'
            · subst hli; simp [hi']
            · have hne : j.succAbove l' ≠ i := by
                rw [← hi']; exact Fin.succAbove_right_injective.ne hli
              simp [hli, hne]
        · simp only [S'', S', Scheme.reindex_out, Scheme.splitRight_eq, Scheme.appendTerm_out]
          by_cases hlj : l = j
          · subst hlj; rw [moveToEndEquiv_symm_self, Fin.snoc_last, Scheme.mergeRight_eq,
              Scheme.deleteTerm_out, Scheme.setRight_out, hi', hW]
          · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hlj
            rw [moveToEndEquiv_symm_succAbove, Fin.snoc_castSucc, Scheme.setRight_out,
              Scheme.mergeRight_eq, Scheme.deleteTerm_out, Scheme.setRight_out]
      exact FlipReachable.head hplus
        (flipReachable_of_eq_rank_reindex rfl (moveToEndEquiv j).symm hperm)
    | mergeLeft S hS hij hV hW =>
      rename_i r i j
      let S' := S.mergeLeft i j
      have hS' : S'.IsValid :=
        Scheme.isValid_of_tensor_eq (S.tensor_mergeLeft hij hV hW) hS
      obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hij
      let S'' := S'.splitLeft i' (S.left j)
      have hS'' : S''.IsValid :=
        Scheme.isValid_of_tensor_eq (S'.tensor_splitLeft i' (S.left j)) hS'
      have hplus : FlipEdge ⟨r, S', hS'⟩ ⟨r + 1, S'', hS''⟩ :=
        FlipEdge.plus (PlusStep.splitLeft S' hS' i' (S.left j))
      have hperm : S = S''.reindex (moveToEndEquiv j).symm := by
        ext l a b
        · simp only [S'', S', Scheme.reindex_left, Scheme.splitLeft_eq, Scheme.appendTerm_left]
          by_cases hlj : l = j
          · subst hlj; rw [moveToEndEquiv_symm_self, Fin.snoc_last]
          · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hlj
            rw [moveToEndEquiv_symm_succAbove, Fin.snoc_castSucc, Scheme.setLeft_left,
              Scheme.mergeLeft_eq, Scheme.deleteTerm_left, Scheme.setLeft_left]
            by_cases hli : l' = i'
            · subst hli; simp [hi']
            · have hne : j.succAbove l' ≠ i := by
                rw [← hi']; exact Fin.succAbove_right_injective.ne hli
              simp [hli, hne]
        · simp only [S'', S', Scheme.reindex_right, Scheme.splitLeft_eq, Scheme.appendTerm_right]
          by_cases hlj : l = j
          · subst hlj; rw [moveToEndEquiv_symm_self, Fin.snoc_last, Scheme.mergeLeft_eq,
              Scheme.deleteTerm_right, Scheme.setLeft_right, hi', hV]
          · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hlj
            rw [moveToEndEquiv_symm_succAbove, Fin.snoc_castSucc, Scheme.setLeft_right,
              Scheme.mergeLeft_eq, Scheme.deleteTerm_right, Scheme.setLeft_right]
        · simp only [S'', S', Scheme.reindex_out, Scheme.splitLeft_eq, Scheme.appendTerm_out]
          by_cases hlj : l = j
          · subst hlj; rw [moveToEndEquiv_symm_self, Fin.snoc_last, Scheme.mergeLeft_eq,
              Scheme.deleteTerm_out, Scheme.setLeft_out, hi', hW]
          · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hlj
            rw [moveToEndEquiv_symm_succAbove, Fin.snoc_castSucc, Scheme.setLeft_out,
              Scheme.mergeLeft_eq, Scheme.deleteTerm_out, Scheme.setLeft_out]
      exact FlipReachable.head hplus
        (flipReachable_of_eq_rank_reindex rfl (moveToEndEquiv j).symm hperm)
  | plus hp =>
    cases hp with
    | zero S hS U V W hz =>
      rename_i r
      let S₁ := S.appendTerm U V W
      have hS₁ : S₁.IsValid :=
        Scheme.isValid_of_tensor_eq (S.tensor_appendTerm_of_zero U V W hz) hS
      have hz' :
          S₁.left (Fin.last r) = 0 ∨ S₁.right (Fin.last r) = 0 ∨ S₁.out (Fin.last r) = 0 := by
        simpa [S₁] using hz
      have hred : FlipEdge ⟨r + 1, S₁, hS₁⟩
          ⟨r, S₁.deleteTerm (Fin.last r),
            Scheme.isValid_of_tensor_eq (S₁.tensor_deleteTerm_of_zero (Fin.last r) hz') hS₁⟩ :=
        FlipEdge.reduction (ReductionStep.zero S₁ hS₁ (Fin.last r) hz')
      have hEq : S₁.deleteTerm (Fin.last r) = S := by
        ext l a b <;> simp [S₁]
      have hE : (⟨r, S₁.deleteTerm (Fin.last r),
          Scheme.isValid_of_tensor_eq (S₁.tensor_deleteTerm_of_zero (Fin.last r) hz') hS₁⟩ :
            ExactScheme R n m p) = ⟨r, S, hS⟩ := exactScheme_eq_of_scheme_eq hEq
      rw [hE] at hred
      exact FlipReachable.single hred
    | splitLeft S hS i X =>
      rename_i r
      let S₁ := S.splitLeft i X
      have hS₁ : S₁.IsValid := Scheme.isValid_of_tensor_eq (S.tensor_splitLeft i X) hS
      have hne : i.castSucc ≠ Fin.last r := Fin.castSucc_ne_last i
      have hV : S₁.right i.castSucc = S₁.right (Fin.last r) := by
        simp [S₁]
      have hW : S₁.out i.castSucc = S₁.out (Fin.last r) := by
        simp [S₁]
      have hred : FlipEdge ⟨r + 1, S₁, hS₁⟩
          ⟨r, S₁.mergeLeft i.castSucc (Fin.last r),
            Scheme.isValid_of_tensor_eq (S₁.tensor_mergeLeft hne hV hW) hS₁⟩ :=
        FlipEdge.reduction (ReductionStep.mergeLeft S₁ hS₁ hne hV hW)
      have hEq : S₁.mergeLeft i.castSucc (Fin.last r) = S := by
        ext l a b
        · simp only [S₁, Scheme.mergeLeft_eq, Scheme.deleteTerm_left, Scheme.setLeft_left,
            Scheme.splitLeft_eq, Scheme.appendTerm_left, Fin.succAbove_last, Fin.snoc_castSucc,
            Fin.snoc_last]
          by_cases hli : l = i
          · subst hli; simp
          · have hne' : l.castSucc ≠ i.castSucc := fun h ↦ hli (Fin.castSucc_injective r h)
            simp [hne', hli]
        · simp [S₁]
        · simp [S₁]
      have hE : (⟨r, S₁.mergeLeft i.castSucc (Fin.last r),
          Scheme.isValid_of_tensor_eq (S₁.tensor_mergeLeft hne hV hW) hS₁⟩ :
            ExactScheme R n m p) = ⟨r, S, hS⟩ := exactScheme_eq_of_scheme_eq hEq
      rw [hE] at hred
      exact FlipReachable.single hred
    | splitRight S hS i X =>
      rename_i r
      let S₁ := S.splitRight i X
      have hS₁ : S₁.IsValid := Scheme.isValid_of_tensor_eq (S.tensor_splitRight i X) hS
      have hne : i.castSucc ≠ Fin.last r := Fin.castSucc_ne_last i
      have hU : S₁.left i.castSucc = S₁.left (Fin.last r) := by
        simp [S₁]
      have hW : S₁.out i.castSucc = S₁.out (Fin.last r) := by
        simp [S₁]
      have hred : FlipEdge ⟨r + 1, S₁, hS₁⟩
          ⟨r, S₁.mergeRight i.castSucc (Fin.last r),
            Scheme.isValid_of_tensor_eq (S₁.tensor_mergeRight hne hU hW) hS₁⟩ :=
        FlipEdge.reduction (ReductionStep.mergeRight S₁ hS₁ hne hU hW)
      have hEq : S₁.mergeRight i.castSucc (Fin.last r) = S := by
        ext l a b
        · simp [S₁]
        · simp only [S₁, Scheme.mergeRight_eq, Scheme.deleteTerm_right, Scheme.setRight_right,
            Scheme.splitRight_eq, Scheme.appendTerm_right, Fin.succAbove_last, Fin.snoc_castSucc,
            Fin.snoc_last]
          by_cases hli : l = i
          · subst hli; simp
          · have hne' : l.castSucc ≠ i.castSucc := fun h ↦ hli (Fin.castSucc_injective r h)
            simp [hne', hli]
        · simp [S₁]
      have hE : (⟨r, S₁.mergeRight i.castSucc (Fin.last r),
          Scheme.isValid_of_tensor_eq (S₁.tensor_mergeRight hne hU hW) hS₁⟩ :
            ExactScheme R n m p) = ⟨r, S, hS⟩ := exactScheme_eq_of_scheme_eq hEq
      rw [hE] at hred
      exact FlipReachable.single hred
    | splitOut S hS i X =>
      rename_i r
      let S₁ := S.splitOut i X
      have hS₁ : S₁.IsValid := Scheme.isValid_of_tensor_eq (S.tensor_splitOut i X) hS
      have hne : i.castSucc ≠ Fin.last r := Fin.castSucc_ne_last i
      have hU : S₁.left i.castSucc = S₁.left (Fin.last r) := by
        simp [S₁]
      have hV : S₁.right i.castSucc = S₁.right (Fin.last r) := by
        simp [S₁]
      have hred : FlipEdge ⟨r + 1, S₁, hS₁⟩
          ⟨r, S₁.mergeOut i.castSucc (Fin.last r),
            Scheme.isValid_of_tensor_eq (S₁.tensor_mergeOut hne hU hV) hS₁⟩ :=
        FlipEdge.reduction (ReductionStep.mergeOut S₁ hS₁ hne hU hV)
      have hEq : S₁.mergeOut i.castSucc (Fin.last r) = S := by
        ext l a b
        · simp [S₁]
        · simp [S₁]
        · simp only [S₁, Scheme.mergeOut_eq, Scheme.deleteTerm_out, Scheme.setOut_out,
            Scheme.splitOut_eq, Scheme.appendTerm_out, Fin.succAbove_last, Fin.snoc_castSucc,
            Fin.snoc_last]
          by_cases hli : l = i
          · subst hli; simp
          · have hne' : l.castSucc ≠ i.castSucc := fun h ↦ hli (Fin.castSucc_injective r h)
            simp [hne', hli]
      have hE : (⟨r, S₁.mergeOut i.castSucc (Fin.last r),
          Scheme.isValid_of_tensor_eq (S₁.tensor_mergeOut hne hU hV) hS₁⟩ :
            ExactScheme R n m p) = ⟨r, S, hS⟩ := exactScheme_eq_of_scheme_eq hEq
      rw [hE] at hred
      exact FlipReachable.single hred
    | arai S hS hij =>
      rename_i r i j
      let S₀ := S.splitOut i (S.out j)
      have hS₀ : S₀.IsValid := Scheme.isValid_of_tensor_eq (S.tensor_splitOut i (S.out j)) hS
      have hne : j.castSucc ≠ Fin.last r := Fin.castSucc_ne_last j
      have heq : S₀.out j.castSucc = S₀.out (Fin.last r) := by
        simp only [S₀, Scheme.splitOut_eq, Scheme.appendTerm_out, Fin.snoc_castSucc, Fin.snoc_last,
          Scheme.setOut_out]
        simp [hij.symm]
      have hflip : FlipStep ⟨r + 1, S₀, hS₀⟩
          ⟨r + 1, S.plusArai i j, Scheme.isValid_of_tensor_eq (S.tensor_plusArai hij) hS⟩ :=
        FlipStep.out S₀ hS₀ hne heq 1
      have hback1 : FlipReachable
          ⟨r + 1, S.plusArai i j, Scheme.isValid_of_tensor_eq (S.tensor_plusArai hij) hS⟩
          ⟨r + 1, S₀, hS₀⟩ :=
        FlipReachable.single (FlipEdge.flip hflip.symm)
      have hback2 : FlipReachable ⟨r + 1, S₀, hS₀⟩ ⟨r, S, hS⟩ := by
        have hne' : i.castSucc ≠ Fin.last r := Fin.castSucc_ne_last i
        have hU : S₀.left i.castSucc = S₀.left (Fin.last r) := by
          simp [S₀]
        have hV : S₀.right i.castSucc = S₀.right (Fin.last r) := by
          simp [S₀]
        have hred : FlipEdge ⟨r + 1, S₀, hS₀⟩
            ⟨r, S₀.mergeOut i.castSucc (Fin.last r),
              Scheme.isValid_of_tensor_eq (S₀.tensor_mergeOut hne' hU hV) hS₀⟩ :=
          FlipEdge.reduction (ReductionStep.mergeOut S₀ hS₀ hne' hU hV)
        have hEq : S₀.mergeOut i.castSucc (Fin.last r) = S := by
          ext l a b
          · simp [S₀]
          · simp [S₀]
          · simp only [S₀, Scheme.mergeOut_eq, Scheme.deleteTerm_out, Scheme.setOut_out,
              Scheme.splitOut_eq, Scheme.appendTerm_out, Fin.succAbove_last, Fin.snoc_castSucc,
              Fin.snoc_last]
            by_cases hli : l = i
            · subst hli; simp
            · have hne'' : l.castSucc ≠ i.castSucc := fun h ↦ hli (Fin.castSucc_injective r h)
              simp [hne'', hli]
        have hE : (⟨r, S₀.mergeOut i.castSucc (Fin.last r),
            Scheme.isValid_of_tensor_eq (S₀.tensor_mergeOut hne' hU hV) hS₀⟩ :
              ExactScheme R n m p) = ⟨r, S, hS⟩ := exactScheme_eq_of_scheme_eq hEq
        rw [hE] at hred
        exact FlipReachable.single hred
      exact hback1.trans hback2

/-- Reachability in the fixed-format flip graph is symmetric. -/
theorem FlipReachable.symm {E₁ E₂ : ExactScheme R n m p} (h : FlipReachable E₁ E₂) :
    FlipReachable E₂ E₁ :=
  FlipReachable.symm_of_edge (fun _ _ he ↦ flipReachable_symm_edge he) h

private lemma flipReachable_rescaleLeftToOut {r : ℕ} (S : Scheme R n m p r) (hS : S.IsValid)
    (i : Fin r) (c : R) (U : Matrix (Fin n) (Fin m) R) (hU : S.left i = c • U) :
    FlipReachable ⟨r, S, hS⟩
      ⟨r, (S.setLeft i U).setOut i (c • S.out i), by
        refine Scheme.isValid_of_tensor_eq ?_ hS
        funext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
        simp only [Scheme.tensor_apply, Scheme.setOut_left, Scheme.setOut_right,
          Scheme.setOut_out, Scheme.setLeft_left, Scheme.setLeft_right, Scheme.setLeft_out]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hli : l = i
        · subst hli
          have hU' : S.left l a₁ a₂ = c * U a₁ a₂ := by
            simpa [Matrix.smul_apply] using congrFun (congrFun hU a₁) a₂
          simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul, hU']
          ring
        · simp [hli]⟩ := by
  let S₁ := S.appendTerm U (S.right i) 0
  have hS₁ : S₁.IsValid :=
    Scheme.isValid_of_tensor_eq (S.tensor_appendTerm_of_zero _ _ _ (Or.inr (Or.inr rfl))) hS
  have h1 : FlipEdge ⟨r, S, hS⟩ ⟨r + 1, S₁, hS₁⟩ :=
    FlipEdge.plus (PlusStep.zero S hS U (S.right i) 0 (Or.inr (Or.inr rfl)))
  have hne : i.castSucc ≠ Fin.last r := Fin.castSucc_ne_last i
  have hV : S₁.right i.castSucc = S₁.right (Fin.last r) := by
    simp [S₁]
  let S₂ := S₁.flipRight i.castSucc (Fin.last r) (-c)
  have hS₂ : S₂.IsValid := S₁.isValid_flipRight hS₁ hne hV (-c)
  have h2 : FlipEdge ⟨r + 1, S₁, hS₁⟩ ⟨r + 1, S₂, hS₂⟩ :=
    FlipEdge.flip (FlipStep.right S₁ hS₁ hne hV (-c))
  have hz : S₂.left i.castSucc = 0 := by
    simp only [S₂, S₁, Scheme.flipRight_left, Scheme.appendTerm_left, ↓reduceIte,
      Fin.snoc_castSucc, Fin.snoc_last, hU, neg_smul, add_neg_cancel]
  let S₃ := S₂.deleteTerm i.castSucc
  have hS₃ : S₃.IsValid :=
    Scheme.isValid_of_tensor_eq (S₂.tensor_deleteTerm_of_zero i.castSucc (Or.inl hz)) hS₂
  have h3 : FlipEdge ⟨r + 1, S₂, hS₂⟩ ⟨r, S₃, hS₃⟩ :=
    FlipEdge.reduction (ReductionStep.zero S₂ hS₂ i.castSucc (Or.inl hz))
  have hperm : ((S.setLeft i U).setOut i (c • S.out i)) = S₃.reindex (moveToEndEquiv i).symm := by
    ext l a b
    · simp only [S₃, S₂, S₁, Scheme.reindex_left, Scheme.deleteTerm_left, Scheme.flipRight_left,
        Scheme.appendTerm_left, Scheme.setOut_left, Scheme.setLeft_left]
      by_cases hli : l = i
      · subst hli
        rw [succAbove_castSucc_moveToEndEquiv_symm_self]
        simp [hne.symm]
      · rw [succAbove_castSucc_moveToEndEquiv_symm i l hli]
        have hne' : l.castSucc ≠ i.castSucc := fun h ↦ hli (Fin.castSucc_injective r h)
        simp [hne', hli]
    · simp only [S₃, S₂, S₁, Scheme.reindex_right, Scheme.deleteTerm_right, Scheme.flipRight_right,
        Scheme.appendTerm_right, Scheme.setOut_right, Scheme.setLeft_right]
      by_cases hli : l = i
      · subst hli; rw [succAbove_castSucc_moveToEndEquiv_symm_self, Fin.snoc_last]
      · rw [succAbove_castSucc_moveToEndEquiv_symm i l hli, Fin.snoc_castSucc]
    · simp only [S₃, S₂, S₁, Scheme.reindex_out, Scheme.deleteTerm_out, Scheme.flipRight_out,
        Scheme.appendTerm_out, Scheme.setOut_out, Scheme.setLeft_out]
      by_cases hli : l = i
      · subst hli
        rw [succAbove_castSucc_moveToEndEquiv_symm_self]
        simp [neg_smul]
      · rw [succAbove_castSucc_moveToEndEquiv_symm i l hli]
        simp [Fin.castSucc_ne_last, hli]
  exact FlipReachable.head h1
    (FlipReachable.head h2
      (FlipReachable.head h3
        (flipReachable_of_eq_rank_reindex rfl (moveToEndEquiv i).symm hperm)))

private lemma flipReachable_rescaleRightToOut {r : ℕ} (S : Scheme R n m p r) (hS : S.IsValid)
    (i : Fin r) (c : R) (V : Matrix (Fin m) (Fin p) R) (hV : S.right i = c • V) :
    FlipReachable ⟨r, S, hS⟩
      ⟨r, (S.setRight i V).setOut i (c • S.out i), by
        refine Scheme.isValid_of_tensor_eq ?_ hS
        funext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
        simp only [Scheme.tensor_apply, Scheme.setOut_left, Scheme.setOut_right,
          Scheme.setOut_out, Scheme.setRight_left, Scheme.setRight_right, Scheme.setRight_out]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hli : l = i
        · subst hli
          have hV' : S.right l b₁ b₂ = c * V b₁ b₂ := by
            simpa [Matrix.smul_apply] using congrFun (congrFun hV b₁) b₂
          simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul, hV']
          ring
        · simp [hli]⟩ := by
  let S₁ := S.appendTerm (S.left i) V 0
  have hS₁ : S₁.IsValid :=
    Scheme.isValid_of_tensor_eq (S.tensor_appendTerm_of_zero _ _ _ (Or.inr (Or.inr rfl))) hS
  have h1 : FlipEdge ⟨r, S, hS⟩ ⟨r + 1, S₁, hS₁⟩ :=
    FlipEdge.plus (PlusStep.zero S hS (S.left i) V 0 (Or.inr (Or.inr rfl)))
  have hne : i.castSucc ≠ Fin.last r := Fin.castSucc_ne_last i
  have hU : S₁.left i.castSucc = S₁.left (Fin.last r) := by
    simp [S₁]
  let S₂ := S₁.flipLeft i.castSucc (Fin.last r) (-c)
  have hS₂ : S₂.IsValid := S₁.isValid_flipLeft hS₁ hne hU (-c)
  have h2 : FlipEdge ⟨r + 1, S₁, hS₁⟩ ⟨r + 1, S₂, hS₂⟩ :=
    FlipEdge.flip (FlipStep.left S₁ hS₁ hne hU (-c))
  have hz : S₂.right i.castSucc = 0 := by
    simp only [S₂, S₁, Scheme.flipLeft_right, Scheme.appendTerm_right, ↓reduceIte,
      Fin.snoc_castSucc, Fin.snoc_last, hV, neg_smul, add_neg_cancel]
  let S₃ := S₂.deleteTerm i.castSucc
  have hS₃ : S₃.IsValid :=
    Scheme.isValid_of_tensor_eq (S₂.tensor_deleteTerm_of_zero i.castSucc (Or.inr (Or.inl hz))) hS₂
  have h3 : FlipEdge ⟨r + 1, S₂, hS₂⟩ ⟨r, S₃, hS₃⟩ :=
    FlipEdge.reduction (ReductionStep.zero S₂ hS₂ i.castSucc (Or.inr (Or.inl hz)))
  have hperm : ((S.setRight i V).setOut i (c • S.out i)) = S₃.reindex (moveToEndEquiv i).symm := by
    ext l a b
    · simp only [S₃, S₂, S₁, Scheme.reindex_left, Scheme.deleteTerm_left, Scheme.flipLeft_left,
        Scheme.appendTerm_left, Scheme.setOut_left, Scheme.setRight_left]
      by_cases hli : l = i
      · subst hli; rw [succAbove_castSucc_moveToEndEquiv_symm_self, Fin.snoc_last]
      · rw [succAbove_castSucc_moveToEndEquiv_symm i l hli, Fin.snoc_castSucc]
    · simp only [S₃, S₂, S₁, Scheme.reindex_right, Scheme.deleteTerm_right, Scheme.flipLeft_right,
        Scheme.appendTerm_right, Scheme.setOut_right, Scheme.setRight_right]
      by_cases hli : l = i
      · subst hli
        rw [succAbove_castSucc_moveToEndEquiv_symm_self]
        simp [hne.symm]
      · rw [succAbove_castSucc_moveToEndEquiv_symm i l hli]
        have hne' : l.castSucc ≠ i.castSucc := fun h ↦ hli (Fin.castSucc_injective r h)
        simp [hne', hli]
    · simp only [S₃, S₂, S₁, Scheme.reindex_out, Scheme.deleteTerm_out, Scheme.flipLeft_out,
        Scheme.appendTerm_out, Scheme.setOut_out, Scheme.setRight_out]
      by_cases hli : l = i
      · subst hli
        rw [succAbove_castSucc_moveToEndEquiv_symm_self]
        simp [neg_smul]
      · rw [succAbove_castSucc_moveToEndEquiv_symm i l hli]
        simp [Fin.castSucc_ne_last, hli]
  exact FlipReachable.head h1
    (FlipReachable.head h2
      (FlipReachable.head h3
        (flipReachable_of_eq_rank_reindex rfl (moveToEndEquiv i).symm hperm)))

private def IsLeftElem {r : ℕ} (S : Scheme R n m p r) (l : Fin r) : Prop :=
  ∃ a b, S.left l = Scheme.elemMat a b

private def IsRightElem {r : ℕ} (S : Scheme R n m p r) (l : Fin r) : Prop :=
  ∃ c d, S.right l = Scheme.elemMat c d

private lemma decompose_one_left {r : ℕ} (S : Scheme R n m p (r + 1)) (hS : S.IsValid)
    (i : Fin (r + 1)) :
    ∃ (d : ℕ) (S' : Scheme R n m p (r + d)) (hS' : S'.IsValid),
      FlipReachable ⟨r + 1, S, hS⟩ ⟨r + d, S', hS'⟩ ∧
      (∀ (l : Fin (r + d)) (hl : l.val < r),
        S'.left l = S.left (i.succAbove ⟨l.val, hl⟩) ∧
        S'.right l = S.right (i.succAbove ⟨l.val, hl⟩)) ∧
      (∀ (l : Fin (r + d)), r ≤ l.val → IsLeftElem S' l) := by
  have hpeel : ∀ (s : Finset (Fin n × Fin m)),
      ∃ (d : ℕ) (S' : Scheme R n m p ((r + 1) + d)) (hS' : S'.IsValid),
        FlipReachable ⟨r + 1, S, hS⟩ ⟨(r + 1) + d, S', hS'⟩ ∧
        S'.left ⟨i.val, by omega⟩ =
          (Matrix.of fun a b ↦ if (a, b) ∈ s then 0 else S.left i a b) ∧
        (∀ (l : Fin ((r + 1) + d)) (hl : l.val < r + 1), l.val ≠ i.val →
          S'.left l = S.left ⟨l.val, hl⟩ ∧ S'.right l = S.right ⟨l.val, hl⟩) ∧
        (∀ (l : Fin ((r + 1) + d)), r + 1 ≤ l.val → IsLeftElem S' l) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, S, hS, FlipReachable.refl _, ?_, ?_, ?_⟩
      · ext a b; simp
      · intro l hl _; exact ⟨rfl, rfl⟩
      · intro l hl; omega
    | @insert ab s hab ih =>
      obtain ⟨d, S', hS', hreach, hleft, hpref, hsuff⟩ := ih
      let idx : Fin ((r + 1) + d) := ⟨i.val, by omega⟩
      let X : Matrix (Fin n) (Fin m) R := S.left i ab.1 ab.2 • Scheme.elemMat ab.1 ab.2
      let S₁ := S'.splitLeft idx X
      have hS₁ : S₁.IsValid := Scheme.isValid_of_tensor_eq (S'.tensor_splitLeft idx X) hS'
      have hstep1 : FlipEdge ⟨(r + 1) + d, S', hS'⟩ ⟨(r + 1) + d + 1, S₁, hS₁⟩ :=
        FlipEdge.plus (PlusStep.splitLeft S' hS' idx X)
      have hlastU :
          S₁.left (Fin.last ((r + 1) + d)) = S.left i ab.1 ab.2 • Scheme.elemMat ab.1 ab.2 := by
        simp [S₁, X]
      have hstep2 := flipReachable_rescaleLeftToOut S₁ hS₁ (Fin.last ((r + 1) + d))
        (S.left i ab.1 ab.2) (Scheme.elemMat ab.1 ab.2) hlastU
      let S₂ := (S₁.setLeft (Fin.last ((r + 1) + d)) (Scheme.elemMat ab.1 ab.2)).setOut
        (Fin.last ((r + 1) + d)) (S.left i ab.1 ab.2 • S₁.out (Fin.last ((r + 1) + d)))
      have hS₂ : S₂.IsValid := by
        refine Scheme.isValid_of_tensor_eq ?_ hS₁
        funext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
        simp only [S₂, Scheme.tensor_apply, Scheme.setOut_left, Scheme.setOut_right,
          Scheme.setOut_out, Scheme.setLeft_left, Scheme.setLeft_right, Scheme.setLeft_out]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hll : l = Fin.last ((r + 1) + d)
        · subst hll
          have hU' := congrFun (congrFun hlastU a₁) a₂
          simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul] at hU' ⊢
          rw [hU']; ring
        · simp [hll]
      refine ⟨d + 1, S₂, hS₂, hreach.trans (FlipReachable.head hstep1 hstep2), ?_, ?_, ?_⟩
      · ext a b
        have hcs : (⟨i.val, by omega⟩ : Fin ((r + 1) + (d + 1))) = idx.castSucc := rfl
        have hne : idx.castSucc ≠ Fin.last ((r + 1) + d) := Fin.castSucc_ne_last idx
        have hleft' : S'.left idx a b = if (a, b) ∈ s then 0 else S.left i a b := by
          simpa [idx] using congrFun (congrFun hleft a) b
        rw [hcs]
        simp only [S₂, S₁, Scheme.setOut_left, Scheme.setLeft_left, hne, ↓reduceIte,
          Scheme.splitLeft_eq, Scheme.appendTerm_left, Fin.snoc_castSucc, Matrix.sub_apply,
          Matrix.of_apply, X, Matrix.smul_apply, Scheme.elemMat_apply, smul_eq_mul,
          Finset.mem_insert, hleft']
        by_cases h1 : a = ab.1 ∧ b = ab.2
        · simp [h1.1, h1.2, hab]
        · have hne_ab : (a, b) ≠ ab := fun h ↦ h1 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
          by_cases hs : (a, b) ∈ s <;> simp [h1, hne_ab, hs]
      · intro l hl hli
        let l' : Fin ((r + 1) + d) := ⟨l.val, by omega⟩
        have hl'ne : l' ≠ idx := by intro h; exact hli (congrArg Fin.val h)
        have hEqL : S₂.left l'.castSucc = S'.left l' := by
          simp [S₂, S₁, Fin.castSucc_ne_last, hl'ne]
        have hEqR : S₂.right l'.castSucc = S'.right l' := by
          simp [S₂, S₁]
        exact ⟨hEqL.trans (hpref l' hl hli).1, hEqR.trans (hpref l' hl hli).2⟩
      · intro l hl
        by_cases hll : l = Fin.last ((r + 1) + d)
        · subst hll
          refine ⟨ab.1, ab.2, ?_⟩
          simp [S₂]
        · obtain ⟨l', rfl⟩ := Fin.eq_castSucc_of_ne_last hll
          have hl'ne : l' ≠ idx := by
            intro h
            have hv := congrArg Fin.val h
            have hi := i.isLt
            simp [idx] at hv
            simp only [Fin.val_castSucc] at hl
            omega
          have hEq : S₂.left l'.castSucc = S'.left l' := by
            simp [S₂, S₁, hll, hl'ne]
          obtain ⟨a, b, hlb⟩ := hsuff l' (by simpa using hl)
          exact ⟨a, b, hEq.trans hlb⟩
  obtain ⟨d, S', hS', hreach, hleft, hpref, hsuff⟩ := hpeel Finset.univ
  have hcast_eq : (r + 1) + d = (r + d) + 1 := by omega
  let e : Fin ((r + d) + 1) ≃ Fin ((r + 1) + d) := finCongr hcast_eq.symm
  let S'c : Scheme R n m p ((r + d) + 1) := S'.reindex e
  have hS'c : S'c.IsValid := S'.isValid_reindex e hS'
  have hre : (⟨(r + 1) + d, S', hS'⟩ : ExactScheme R n m p) = ⟨(r + d) + 1, S'c, hS'c⟩ :=
    exactScheme_eq_finCongr hcast_eq S' hS'
  let idx' : Fin ((r + d) + 1) := ⟨i.val, by omega⟩
  have hz : S'c.left idx' = 0 := by
    change S'.left ⟨i.val, by omega⟩ = 0
    rw [hleft]; ext a b; simp
  let S'' := S'c.deleteTerm idx'
  have hS'' : S''.IsValid :=
    Scheme.isValid_of_tensor_eq (S'c.tensor_deleteTerm_of_zero idx' (Or.inl hz)) hS'c
  have hdel : FlipEdge ⟨(r + d) + 1, S'c, hS'c⟩ ⟨r + d, S'', hS''⟩ :=
    FlipEdge.reduction (ReductionStep.zero S'c hS'c idx' (Or.inl hz))
  refine ⟨d, S'', hS'', FlipReachable.tail (hre ▸ hreach) hdel, ?_, ?_⟩
  · intro l hl
    have hsucc : (e (idx'.succAbove l)).val = (i.succAbove ⟨l.val, hl⟩).val := by
      simp only [e, finCongr_apply, Fin.val_cast, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, idx']
      split_ifs <;> simp_all
    have hlt : (e (idx'.succAbove l)).val < r + 1 := by rw [hsucc]; exact (i.succAbove _).isLt
    have hne : (e (idx'.succAbove l)).val ≠ i.val := by
      rw [hsucc]; exact fun h ↦ Fin.succAbove_ne i ⟨l.val, hl⟩ (Fin.ext h)
    have hp := hpref (e (idx'.succAbove l)) hlt hne
    have hfin : (⟨(e (idx'.succAbove l)).val, hlt⟩ : Fin (r + 1)) = i.succAbove ⟨l.val, hl⟩ :=
      Fin.ext hsucc
    rw [hfin] at hp
    exact hp
  · intro l hl
    have hge : r + 1 ≤ (e (idx'.succAbove l)).val := by
      simp only [e, finCongr_apply, Fin.val_cast, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, idx']
      split_ifs with h1
      · have := i.isLt; omega
      · simp; omega
    exact hsuff (e (idx'.succAbove l)) hge

private lemma decompose_all_left (E : ExactScheme R n m p) :
    ∃ E' : ExactScheme R n m p,
      FlipReachable E E' ∧ ∀ l : Fin E'.rank, IsLeftElem E'.scheme l := by
  have hind : ∀ (k : ℕ) (E : ExactScheme R n m p),
      (∀ l : Fin E.rank, k ≤ l.val → IsLeftElem E.scheme l) →
      ∃ E' : ExactScheme R n m p,
        FlipReachable E E' ∧ ∀ l : Fin E'.rank, IsLeftElem E'.scheme l := by
    intro k
    induction k with
    | zero =>
      intro E hk
      exact ⟨E, FlipReachable.refl _, fun l ↦ hk l (Nat.zero_le _)⟩
    | succ k ih =>
      intro E hk
      by_cases hlt : k < E.rank
      · rcases E with ⟨r, S, hS⟩
        rcases r with _ | r
        · exact absurd hlt (Nat.not_lt_zero k)
        · dsimp only at hlt hk
          obtain ⟨d, S', hS', hreach, hpref, hsuff⟩ := decompose_one_left S hS ⟨k, hlt⟩
          have hk' : ∀ l : Fin (r + d), k ≤ l.val → IsLeftElem S' l := by
            intro l hl
            by_cases hlr : l.val < r
            · have hgt : k + 1 ≤ ((⟨k, hlt⟩ : Fin (r + 1)).succAbove ⟨l.val, hlr⟩).val := by
                simp only [Fin.succAbove, Fin.lt_def]
                split_ifs <;> (simp at *; omega)
              obtain ⟨a, b, hab⟩ := hk _ hgt
              exact ⟨a, b, (hpref l hlr).1.trans hab⟩
            · exact hsuff l (by omega)
          obtain ⟨E₂, hreach2, hall⟩ := ih ⟨r + d, S', hS'⟩ hk'
          exact ⟨E₂, hreach.trans hreach2, hall⟩
      · exact ih E (fun l hl ↦ by have := l.isLt; omega)
  exact hind E.rank E (fun l hl ↦ by have := l.isLt; omega)

private lemma decompose_one_right {r : ℕ} (S : Scheme R n m p (r + 1)) (hS : S.IsValid)
    (hL : ∀ l, IsLeftElem S l) (i : Fin (r + 1)) :
    ∃ (d : ℕ) (S' : Scheme R n m p (r + d)) (hS' : S'.IsValid),
      FlipReachable ⟨r + 1, S, hS⟩ ⟨r + d, S', hS'⟩ ∧
      (∀ l, IsLeftElem S' l) ∧
      (∀ (l : Fin (r + d)) (hl : l.val < r),
        S'.right l = S.right (i.succAbove ⟨l.val, hl⟩)) ∧
      (∀ (l : Fin (r + d)), r ≤ l.val → IsRightElem S' l) := by
  have hpeel : ∀ (s : Finset (Fin m × Fin p)),
      ∃ (d : ℕ) (S' : Scheme R n m p ((r + 1) + d)) (hS' : S'.IsValid),
        FlipReachable ⟨r + 1, S, hS⟩ ⟨(r + 1) + d, S', hS'⟩ ∧
        (∀ l, IsLeftElem S' l) ∧
        S'.right ⟨i.val, by omega⟩ =
          (Matrix.of fun c d' ↦ if (c, d') ∈ s then 0 else S.right i c d') ∧
        (∀ (l : Fin ((r + 1) + d)) (hl : l.val < r + 1), l.val ≠ i.val →
          S'.right l = S.right ⟨l.val, hl⟩) ∧
        (∀ (l : Fin ((r + 1) + d)), r + 1 ≤ l.val → IsRightElem S' l) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, S, hS, FlipReachable.refl _, hL, ?_, ?_, ?_⟩
      · ext c d'; simp
      · intro l hl _; rfl
      · intro l hl; omega
    | @insert cd s hcd ih =>
      obtain ⟨d, S', hS', hreach, hL', hright, hpref, hsuff⟩ := ih
      let idx : Fin ((r + 1) + d) := ⟨i.val, by omega⟩
      let X : Matrix (Fin m) (Fin p) R := S.right i cd.1 cd.2 • Scheme.elemMat cd.1 cd.2
      let S₁ := S'.splitRight idx X
      have hS₁ : S₁.IsValid := Scheme.isValid_of_tensor_eq (S'.tensor_splitRight idx X) hS'
      have hstep1 : FlipEdge ⟨(r + 1) + d, S', hS'⟩ ⟨(r + 1) + d + 1, S₁, hS₁⟩ :=
        FlipEdge.plus (PlusStep.splitRight S' hS' idx X)
      have hlastV : S₁.right (Fin.last ((r + 1) + d)) =
          S.right i cd.1 cd.2 • Scheme.elemMat cd.1 cd.2 := by
        simp [S₁, X]
      have hstep2 := flipReachable_rescaleRightToOut S₁ hS₁ (Fin.last ((r + 1) + d))
        (S.right i cd.1 cd.2) (Scheme.elemMat cd.1 cd.2) hlastV
      let S₂ := (S₁.setRight (Fin.last ((r + 1) + d)) (Scheme.elemMat cd.1 cd.2)).setOut
        (Fin.last ((r + 1) + d)) (S.right i cd.1 cd.2 • S₁.out (Fin.last ((r + 1) + d)))
      have hS₂ : S₂.IsValid := by
        refine Scheme.isValid_of_tensor_eq ?_ hS₁
        funext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
        simp only [S₂, Scheme.tensor_apply, Scheme.setOut_left, Scheme.setOut_right,
          Scheme.setOut_out, Scheme.setRight_left, Scheme.setRight_right, Scheme.setRight_out]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hll : l = Fin.last ((r + 1) + d)
        · subst hll
          have hV' := congrFun (congrFun hlastV b₁) b₂
          simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul] at hV' ⊢
          rw [hV']; ring
        · simp [hll]
      refine ⟨d + 1, S₂, hS₂, hreach.trans (FlipReachable.head hstep1 hstep2), ?_, ?_, ?_, ?_⟩
      · intro l
        by_cases hll : l = Fin.last ((r + 1) + d)
        · subst hll
          obtain ⟨a, b, hab⟩ := hL' idx
          exact ⟨a, b, by simpa [S₂, S₁] using hab⟩
        · obtain ⟨l', rfl⟩ := Fin.eq_castSucc_of_ne_last hll
          obtain ⟨a, b, hab⟩ := hL' l'
          exact ⟨a, b, by simpa [S₂, S₁] using hab⟩
      · ext c d'
        have hcs : (⟨i.val, by omega⟩ : Fin ((r + 1) + (d + 1))) = idx.castSucc := rfl
        have hne : idx.castSucc ≠ Fin.last ((r + 1) + d) := Fin.castSucc_ne_last idx
        have hright' : S'.right idx c d' = if (c, d') ∈ s then 0 else S.right i c d' := by
          simpa [idx] using congrFun (congrFun hright c) d'
        rw [hcs]
        simp only [S₂, S₁, Scheme.setOut_right, Scheme.setRight_right, hne, ↓reduceIte,
          Scheme.splitRight_eq, Scheme.appendTerm_right, Fin.snoc_castSucc, Matrix.sub_apply,
          Matrix.of_apply, X, Matrix.smul_apply, Scheme.elemMat_apply, smul_eq_mul,
          Finset.mem_insert, hright']
        by_cases h1 : c = cd.1 ∧ d' = cd.2
        · simp [h1.1, h1.2, hcd]
        · have hne_cd : (c, d') ≠ cd := fun h ↦ h1 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
          by_cases hs : (c, d') ∈ s <;> simp [h1, hne_cd, hs]
      · intro l hl hli
        let l' : Fin ((r + 1) + d) := ⟨l.val, by omega⟩
        have hl'ne : l' ≠ idx := by intro h; exact hli (congrArg Fin.val h)
        have hEq : S₂.right l'.castSucc = S'.right l' := by
          simp [S₂, S₁, Fin.castSucc_ne_last, hl'ne]
        exact hEq.trans (hpref l' hl hli)
      · intro l hl
        by_cases hll : l = Fin.last ((r + 1) + d)
        · subst hll
          refine ⟨cd.1, cd.2, ?_⟩
          simp [S₂]
        · obtain ⟨l', rfl⟩ := Fin.eq_castSucc_of_ne_last hll
          have hl'ne : l' ≠ idx := by
            intro h
            have hv := congrArg Fin.val h
            have hi := i.isLt
            simp [idx] at hv
            simp only [Fin.val_castSucc] at hl
            omega
          have hEq : S₂.right l'.castSucc = S'.right l' := by
            simp [S₂, S₁, hll, hl'ne]
          obtain ⟨c, d', hrb⟩ := hsuff l' (by simpa using hl)
          exact ⟨c, d', hEq.trans hrb⟩
  obtain ⟨d, S', hS', hreach, hL', hright, hpref, hsuff⟩ := hpeel Finset.univ
  have hcast_eq : (r + 1) + d = (r + d) + 1 := by omega
  let e : Fin ((r + d) + 1) ≃ Fin ((r + 1) + d) := finCongr hcast_eq.symm
  let S'c : Scheme R n m p ((r + d) + 1) := S'.reindex e
  have hS'c : S'c.IsValid := S'.isValid_reindex e hS'
  have hre : (⟨(r + 1) + d, S', hS'⟩ : ExactScheme R n m p) = ⟨(r + d) + 1, S'c, hS'c⟩ :=
    exactScheme_eq_finCongr hcast_eq S' hS'
  let idx' : Fin ((r + d) + 1) := ⟨i.val, by omega⟩
  have hz : S'c.right idx' = 0 := by
    change S'.right ⟨i.val, by omega⟩ = 0
    rw [hright]; ext c d'; simp
  let S'' := S'c.deleteTerm idx'
  have hS'' : S''.IsValid :=
    Scheme.isValid_of_tensor_eq (S'c.tensor_deleteTerm_of_zero idx' (Or.inr (Or.inl hz))) hS'c
  have hdel : FlipEdge ⟨(r + d) + 1, S'c, hS'c⟩ ⟨r + d, S'', hS''⟩ :=
    FlipEdge.reduction (ReductionStep.zero S'c hS'c idx' (Or.inr (Or.inl hz)))
  refine ⟨d, S'', hS'', FlipReachable.tail (hre ▸ hreach) hdel, ?_, ?_, ?_⟩
  · intro l; exact hL' (e (idx'.succAbove l))
  · intro l hl
    have hsucc : (e (idx'.succAbove l)).val = (i.succAbove ⟨l.val, hl⟩).val := by
      simp only [e, finCongr_apply, Fin.val_cast, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, idx']
      split_ifs <;> simp_all
    have hlt : (e (idx'.succAbove l)).val < r + 1 := by rw [hsucc]; exact (i.succAbove _).isLt
    have hne : (e (idx'.succAbove l)).val ≠ i.val := by
      rw [hsucc]; exact fun h ↦ Fin.succAbove_ne i ⟨l.val, hl⟩ (Fin.ext h)
    have hp := hpref (e (idx'.succAbove l)) hlt hne
    have hfin : (⟨(e (idx'.succAbove l)).val, hlt⟩ : Fin (r + 1)) = i.succAbove ⟨l.val, hl⟩ :=
      Fin.ext hsucc
    rw [hfin] at hp
    exact hp
  · intro l hl
    have hge : r + 1 ≤ (e (idx'.succAbove l)).val := by
      simp only [e, finCongr_apply, Fin.val_cast, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, idx']
      split_ifs with h1
      · have := i.isLt; omega
      · simp; omega
    exact hsuff (e (idx'.succAbove l)) hge

private lemma decompose_all_left_right (E : ExactScheme R n m p) :
    ∃ E' : ExactScheme R n m p,
      FlipReachable E E' ∧
      (∀ l : Fin E'.rank, IsLeftElem E'.scheme l) ∧
      (∀ l : Fin E'.rank, IsRightElem E'.scheme l) := by
  obtain ⟨E₁, h1, hL1⟩ := decompose_all_left E
  have hind : ∀ (k : ℕ) (E : ExactScheme R n m p),
      (∀ l : Fin E.rank, IsLeftElem E.scheme l) →
      (∀ l : Fin E.rank, k ≤ l.val → IsRightElem E.scheme l) →
      ∃ E' : ExactScheme R n m p,
        FlipReachable E E' ∧
        (∀ l : Fin E'.rank, IsLeftElem E'.scheme l) ∧
        (∀ l : Fin E'.rank, IsRightElem E'.scheme l) := by
    intro k
    induction k with
    | zero =>
      intro E hL hk
      exact ⟨E, FlipReachable.refl _, hL, fun l ↦ hk l (Nat.zero_le _)⟩
    | succ k ih =>
      intro E hL hk
      by_cases hlt : k < E.rank
      · rcases E with ⟨r, S, hS⟩
        rcases r with _ | r
        · exact absurd hlt (Nat.not_lt_zero k)
        · dsimp only at hlt hL hk
          obtain ⟨d, S', hS', hreach, hL', hpref, hsuff⟩ := decompose_one_right S hS hL ⟨k, hlt⟩
          have hk' : ∀ l : Fin (r + d), k ≤ l.val → IsRightElem S' l := by
            intro l hl
            by_cases hlr : l.val < r
            · have hgt : k + 1 ≤ ((⟨k, hlt⟩ : Fin (r + 1)).succAbove ⟨l.val, hlr⟩).val := by
                simp only [Fin.succAbove, Fin.lt_def]
                split_ifs <;> (simp at *; omega)
              obtain ⟨c, d', hcd⟩ := hk _ hgt
              exact ⟨c, d', (hpref l hlr).trans hcd⟩
            · exact hsuff l (by omega)
          obtain ⟨E₂, hreach2, hL2, hR2⟩ := ih ⟨r + d, S', hS'⟩ hL' hk'
          exact ⟨E₂, hreach.trans hreach2, hL2, hR2⟩
      · exact ih E hL (fun l hl ↦ by have := l.isLt; omega)
  obtain ⟨E₂, h2, hL2, hR2⟩ := hind E₁.rank E₁ hL1 (fun l hl ↦ by have := l.isLt; omega)
  exact ⟨E₂, h1.trans h2, hL2, hR2⟩

private def gridEquiv (n m p : ℕ) :
    Fin ((n * m) * (m * p)) ≃ (Fin n × Fin m) × (Fin m × Fin p) :=
  (finProdFinEquiv (m := n * m) (n := m * p)).symm.trans
    (Equiv.prodCongr (finProdFinEquiv (m := n) (n := m)).symm
      (finProdFinEquiv (m := m) (n := p)).symm)

private lemma flipReachable_to_grid (E : ExactScheme R n m p) :
    ∃ (S : Scheme R n m p ((n * m) * (m * p))) (hS : S.IsValid),
      FlipReachable E ⟨(n * m) * (m * p), S, hS⟩ ∧
      (∀ g : Fin ((n * m) * (m * p)),
        S.left g = Scheme.elemMat (gridEquiv n m p g).1.1 (gridEquiv n m p g).1.2 ∧
        S.right g = Scheme.elemMat (gridEquiv n m p g).2.1 (gridEquiv n m p g).2.2) := by
  obtain ⟨⟨r₀, S₀, hS₀⟩, hreach0, hL0, hR0⟩ := decompose_all_left_right E
  set G := (n * m) * (m * p)
  have happ : ∀ (t : ℕ) (ht : t ≤ G),
      ∃ (S : Scheme R n m p (r₀ + t)) (hS : S.IsValid),
        FlipReachable ⟨r₀, S₀, hS₀⟩ ⟨r₀ + t, S, hS⟩ ∧
        (∀ l : Fin (r₀ + t), l.val < r₀ → IsLeftElem S l ∧ IsRightElem S l) ∧
        (∀ (g : ℕ) (hg : g < t),
          let idx := gridEquiv n m p ⟨g, by omega⟩
          S.left ⟨r₀ + g, by omega⟩ = Scheme.elemMat idx.1.1 idx.1.2 ∧
          S.right ⟨r₀ + g, by omega⟩ = Scheme.elemMat idx.2.1 idx.2.2) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨S₀, hS₀, FlipReachable.refl _,
        fun l _ ↦ ⟨hL0 l, hR0 l⟩, fun g hg ↦ absurd hg (Nat.not_lt_zero g)⟩
    | succ t ih =>
      intro ht
      obtain ⟨S, hS, hreach, hpref, hsuff⟩ := ih (by omega)
      let idx := gridEquiv n m p ⟨t, ht⟩
      let S₁ := S.appendTerm (Scheme.elemMat idx.1.1 idx.1.2)
        (Scheme.elemMat idx.2.1 idx.2.2) 0
      have hS₁ : S₁.IsValid :=
        Scheme.isValid_of_tensor_eq (S.tensor_appendTerm_of_zero _ _ _ (Or.inr (Or.inr rfl))) hS
      have hplus : FlipEdge ⟨r₀ + t, S, hS⟩ ⟨r₀ + t + 1, S₁, hS₁⟩ :=
        FlipEdge.plus (PlusStep.zero S hS _ _ 0 (Or.inr (Or.inr rfl)))
      refine ⟨S₁, hS₁, FlipReachable.tail hreach hplus, ?_, ?_⟩
      · intro l hl
        let l' : Fin (r₀ + t) := ⟨l.val, by omega⟩
        have hcs : l = l'.castSucc := rfl
        rw [hcs]
        obtain ⟨⟨a, b, ha⟩, ⟨c, d, hc⟩⟩ := hpref l' hl
        exact ⟨⟨a, b, by simpa [S₁] using ha⟩,
          ⟨c, d, by simpa [S₁] using hc⟩⟩
      · intro g hg
        by_cases hgt : g = t
        · subst hgt
          have hlast : (⟨r₀ + g, by omega⟩ : Fin (r₀ + g + 1)) = Fin.last (r₀ + g) := rfl
          rw [hlast]
          simp [S₁, idx]
        · have hlt : g < t := by omega
          obtain ⟨h1, h2⟩ := hsuff g hlt
          exact ⟨by
            change (S.appendTerm (Scheme.elemMat idx.1.1 idx.1.2)
              (Scheme.elemMat idx.2.1 idx.2.2) 0).left (Fin.castSucc ⟨r₀ + g, by omega⟩) = _
            rw [Scheme.appendTerm_left, Fin.snoc_castSucc]
            exact h1,
            by
            change (S.appendTerm (Scheme.elemMat idx.1.1 idx.1.2)
              (Scheme.elemMat idx.2.1 idx.2.2) 0).right (Fin.castSucc ⟨r₀ + g, by omega⟩) = _
            rw [Scheme.appendTerm_right, Fin.snoc_castSucc]
            exact h2⟩
  obtain ⟨S₁, hS₁, hreach1, hpref1, hsuff1⟩ := happ G (le_refl G)
  have hmerge : ∀ (k : ℕ) (S : Scheme R n m p (k + G)) (hS : S.IsValid),
      (∀ l : Fin (k + G), l.val < k → IsLeftElem S l ∧ IsRightElem S l) →
      (∀ g : Fin G,
        S.left ⟨k + g.val, by omega⟩ =
          Scheme.elemMat (gridEquiv n m p g).1.1 (gridEquiv n m p g).1.2 ∧
        S.right ⟨k + g.val, by omega⟩ =
          Scheme.elemMat (gridEquiv n m p g).2.1 (gridEquiv n m p g).2.2) →
      ∃ (Sf : Scheme R n m p G) (hSf : Sf.IsValid),
        FlipReachable ⟨k + G, S, hS⟩ ⟨G, Sf, hSf⟩ ∧
        (∀ g : Fin G,
          Sf.left g = Scheme.elemMat (gridEquiv n m p g).1.1 (gridEquiv n m p g).1.2 ∧
          Sf.right g = Scheme.elemMat (gridEquiv n m p g).2.1 (gridEquiv n m p g).2.2) := by
    intro k
    induction k with
    | zero =>
      intro S hS _ hsuff
      let e : Fin G ≃ Fin (0 + G) := finCongr (Nat.zero_add G).symm
      refine ⟨S.reindex e, S.isValid_reindex e hS, ?_, fun g ↦ ?_⟩
      · exact flipReachable_of_eq_rank_reindex (Nat.zero_add G) e rfl
      · have heg : e g = ⟨0 + g.val, by omega⟩ := by ext; simp [e]
        simpa [heg] using hsuff g
    | succ k ih =>
      intro S hS hpref hsuff
      have hcast_eq : (k + 1) + G = (k + G) + 1 := by omega
      let e : Fin ((k + G) + 1) ≃ Fin ((k + 1) + G) := finCongr hcast_eq.symm
      let Sc : Scheme R n m p ((k + G) + 1) := S.reindex e
      have hSc : Sc.IsValid := S.isValid_reindex e hS
      have hre : (⟨(k + 1) + G, S, hS⟩ : ExactScheme R n m p) = ⟨(k + G) + 1, Sc, hSc⟩ :=
        exactScheme_eq_finCongr hcast_eq S hS
      obtain ⟨⟨a, b, hU0⟩, ⟨c, d, hV0⟩⟩ := hpref ⟨0, by omega⟩ (Nat.zero_lt_succ k)
      let g₀ : Fin G := (gridEquiv n m p).symm ((a, b), (c, d))
      let i_tgt : Fin ((k + G) + 1) := ⟨k + 1 + g₀.val, by omega⟩
      let j_src : Fin ((k + G) + 1) := ⟨0, by omega⟩
      have hij : i_tgt ≠ j_src := by
        intro h; have := congrArg Fin.val h; simp [i_tgt, j_src] at this
      have hgrid₀ : gridEquiv n m p g₀ = ((a, b), (c, d)) := Equiv.apply_symm_apply _ _
      have hUeq : Sc.left i_tgt = Sc.left j_src := by
        have h1 := (hsuff g₀).1
        rw [hgrid₀] at h1
        change S.left ⟨k + 1 + g₀.val, by omega⟩ = S.left ⟨0, by omega⟩
        rw [h1, hU0]
      have hVeq : Sc.right i_tgt = Sc.right j_src := by
        have h1 := (hsuff g₀).2
        rw [hgrid₀] at h1
        change S.right ⟨k + 1 + g₀.val, by omega⟩ = S.right ⟨0, by omega⟩
        rw [h1, hV0]
      let Snext := Sc.mergeOut i_tgt j_src
      have hSnext : Snext.IsValid :=
        Scheme.isValid_of_tensor_eq (Sc.tensor_mergeOut hij hUeq hVeq) hSc
      have hred : FlipEdge ⟨(k + G) + 1, Sc, hSc⟩ ⟨k + G, Snext, hSnext⟩ :=
        FlipEdge.reduction (ReductionStep.mergeOut Sc hSc hij hUeq hVeq)
      have hpref' : ∀ l : Fin (k + G), l.val < k → IsLeftElem Snext l ∧ IsRightElem Snext l := by
        intro l hl
        have hsucc : (e (j_src.succAbove l)).val = l.val + 1 := by
          simp [e, j_src, Fin.succAbove]
        have hlt : (e (j_src.succAbove l)).val < k + 1 := by omega
        exact hpref (e (j_src.succAbove l)) hlt
      have hsuff' : ∀ g : Fin G,
          Snext.left ⟨k + g.val, by omega⟩ =
            Scheme.elemMat (gridEquiv n m p g).1.1 (gridEquiv n m p g).1.2 ∧
          Snext.right ⟨k + g.val, by omega⟩ =
            Scheme.elemMat (gridEquiv n m p g).2.1 (gridEquiv n m p g).2.2 := by
        intro g
        have hsucc : (e (j_src.succAbove ⟨k + g.val, by omega⟩)) = ⟨k + 1 + g.val, by omega⟩ := by
          ext; simp [e, j_src, Fin.succAbove]; omega
        simpa [Snext, Sc, hsucc] using hsuff g
      obtain ⟨Sf, hSf, hreachf, hgridf⟩ := ih Snext hSnext hpref' hsuff'
      exact ⟨Sf, hSf, FlipReachable.head (hre ▸ hred) hreachf, hgridf⟩
  obtain ⟨Sf, hSf, hreach2, hgridf⟩ := hmerge r₀ S₁ hS₁ hpref1 (fun g ↦ hsuff1 g.val g.isLt)
  exact ⟨Sf, hSf, hreach0.trans (hreach1.trans hreach2), hgridf⟩

private lemma flipReachable_to_standard (E : ExactScheme R n m p) :
    FlipReachable E (ExactScheme.standard R n m p) := by
  obtain ⟨Sg, hSg, hreachG, hgrid⟩ := flipReachable_to_grid E
  have hout : ∀ g : Fin ((n * m) * (m * p)),
      let idx := gridEquiv n m p g
      Sg.out g = if idx.1.2 = idx.2.1 then Scheme.elemMat idx.1.1 idx.2.2 else 0 := by
    intro g
    set idx := gridEquiv n m p g
    ext i j
    have hb := (Scheme.isValid_iff_brent Sg).mp hSg i idx.1.1 idx.1.2 idx.2.1 j idx.2.2
    have hsum :
        (∑ l : Fin ((n * m) * (m * p)),
          Sg.left l idx.1.1 idx.1.2 * Sg.right l idx.2.1 idx.2.2 * Sg.out l i j) =
        Sg.out g i j := by
      rw [Finset.sum_eq_single g]
      · rw [(hgrid g).1, (hgrid g).2]
        simp [idx]
      · intro l _ hlg
        rw [(hgrid l).1, (hgrid l).2]
        simp only [Scheme.elemMat_apply]
        have hne : gridEquiv n m p l ≠ idx := fun h ↦ hlg ((gridEquiv n m p).injective h)
        by_cases h1 : idx.1.1 = (gridEquiv n m p l).1.1 ∧ idx.1.2 = (gridEquiv n m p l).1.2
        · have h2 :
              ¬ (idx.2.1 = (gridEquiv n m p l).2.1 ∧ idx.2.2 = (gridEquiv n m p l).2.2) := by
            intro h2
            apply hne
            exact Prod.ext (Prod.ext h1.1.symm h1.2.symm) (Prod.ext h2.1.symm h2.2.symm)
          simp [h2]
        · simp [h1]
      · intro hg; exact absurd (Finset.mem_univ g) hg
    rw [hsum] at hb
    rw [hb]
    split_ifs with h1 h2 h3
    · simp only [Scheme.elemMat_apply, h1.1.symm, h1.2.2.symm, and_self, ↓reduceIte]
    · exact absurd h1.2.1 h2
    · simp only [Scheme.elemMat_apply]
      have h4 : ¬ (i = idx.1.1 ∧ j = idx.2.2) := fun h ↦ h1 ⟨h.1.symm, h3, h.2.symm⟩
      simp [h4]
    · rfl
  have hprune : ∀ (r : ℕ) (S : Scheme R n m p r) (hS : S.IsValid)
      (f : Fin r → (Fin n × Fin m) × (Fin m × Fin p)),
      Function.Injective f →
      (∀ l : Fin r,
        S.left l = Scheme.elemMat (f l).1.1 (f l).1.2 ∧
        S.right l = Scheme.elemMat (f l).2.1 (f l).2.2 ∧
        S.out l = if (f l).1.2 = (f l).2.1 then Scheme.elemMat (f l).1.1 (f l).2.2 else 0) →
      (∀ t : (Fin n × Fin m) × Fin p, ∃ l : Fin r, f l = ((t.1.1, t.1.2), (t.1.2, t.2))) →
      FlipReachable ⟨r, S, hS⟩ (ExactScheme.standard R n m p) := by
    intro r
    induction r with
    | zero =>
      intro S hS f _ _ hcov
      have hr0 : n * m * p = 0 := by
        by_contra hne
        have hpos : 0 < n * m * p := Nat.pos_of_ne_zero hne
        have t0 := Matrix.BilinearMulScheme.finProdEquiv n m p ⟨0, hpos⟩
        obtain ⟨l, _⟩ := hcov t0
        exact Fin.elim0 l
      exact flipReachable_of_eq_rank_reindex hr0.symm (finCongr hr0)
        (by ext l <;> exact Fin.elim0 ((finCongr hr0) l))
    | succ r ih =>
      intro S hS f hf hform hcov
      classical
      by_cases hbad : ∃ k : Fin (r + 1), (f k).1.2 ≠ (f k).2.1
      · obtain ⟨k, hk⟩ := hbad
        have hz : S.out k = 0 := by
          simpa [hk] using (hform k).2.2
        let S' := S.deleteTerm k
        have hS' : S'.IsValid :=
          Scheme.isValid_of_tensor_eq (S.tensor_deleteTerm_of_zero k (Or.inr (Or.inr hz))) hS
        have hdel : FlipEdge ⟨r + 1, S, hS⟩ ⟨r, S', hS'⟩ :=
          FlipEdge.reduction (ReductionStep.zero S hS k (Or.inr (Or.inr hz)))
        have hrec := ih S' hS' (fun l ↦ f (k.succAbove l))
          (hf.comp Fin.succAbove_right_injective)
          (fun l ↦ hform (k.succAbove l))
          (fun t ↦ by
            obtain ⟨l, hl⟩ := hcov t
            have hlk : l ≠ k := by
              intro hEq
              subst hEq
              apply hk
              rw [hl]
            obtain ⟨l', hl'⟩ := Fin.exists_succAbove_eq hlk
            exact ⟨l', hl'.symm ▸ hl⟩)
        exact FlipReachable.head hdel hrec
      · push Not at hbad
        let g : Fin (r + 1) → (Fin n × Fin m) × Fin p :=
          fun l ↦ (((f l).1.1, (f l).1.2), (f l).2.2)
        have hginj : Function.Injective g := by
          intro l₁ l₂ hEq
          apply hf
          have h1 : (f l₁).1.1 = (f l₂).1.1 := congrArg (fun x ↦ x.1.1) hEq
          have h2 : (f l₁).1.2 = (f l₂).1.2 := congrArg (fun x ↦ x.1.2) hEq
          have h3 : (f l₁).2.2 = (f l₂).2.2 := congrArg (fun x ↦ x.2) hEq
          have h4 : (f l₁).2.1 = (f l₂).2.1 := by rw [← hbad l₁, ← hbad l₂, h2]
          exact Prod.ext (Prod.ext h1 h2) (Prod.ext h4 h3)
        have hgsurj : Function.Surjective g := by
          intro t
          obtain ⟨l, hl⟩ := hcov t
          refine ⟨l, ?_⟩
          simp [g, hl]
        let e1 : Fin (r + 1) ≃ (Fin n × Fin m) × Fin p := Equiv.ofBijective g ⟨hginj, hgsurj⟩
        let e2 : Fin (n * m * p) ≃ Fin (r + 1) :=
          (Matrix.BilinearMulScheme.finProdEquiv n m p).trans e1.symm
        have hcard : r + 1 = n * m * p := by
          have := Fintype.card_congr e2
          simpa using this.symm
        refine flipReachable_of_eq_rank_reindex hcard e2 ?_
        change Scheme.standard R n m p = S.reindex e2
        ext l a b
        · have hidx : g (e2 l) = Matrix.BilinearMulScheme.finProdEquiv n m p l :=
            e1.apply_symm_apply _
          have h1 := (hform (e2 l)).1
          have ha : (f (e2 l)).1.1 = (Matrix.BilinearMulScheme.finProdEquiv n m p l).1.1 :=
            congrArg (fun x ↦ x.1.1) hidx
          have hb : (f (e2 l)).1.2 = (Matrix.BilinearMulScheme.finProdEquiv n m p l).1.2 :=
            congrArg (fun x ↦ x.1.2) hidx
          simp only [Scheme.standard_left, Scheme.reindex_left, h1, Scheme.elemMat_apply,
            Matrix.of_apply, ha, hb]
        · have hidx : g (e2 l) = Matrix.BilinearMulScheme.finProdEquiv n m p l :=
            e1.apply_symm_apply _
          have h1 := (hform (e2 l)).2.1
          have hb : (f (e2 l)).2.1 = (Matrix.BilinearMulScheme.finProdEquiv n m p l).1.2 := by
            rw [← hbad (e2 l)]
            exact congrArg (fun x ↦ x.1.2) hidx
          have hc : (f (e2 l)).2.2 = (Matrix.BilinearMulScheme.finProdEquiv n m p l).2 :=
            congrArg (fun x ↦ x.2) hidx
          simp only [Scheme.standard_right, Scheme.reindex_right, h1, Scheme.elemMat_apply,
            Matrix.of_apply, hb, hc]
        · have hidx : g (e2 l) = Matrix.BilinearMulScheme.finProdEquiv n m p l :=
            e1.apply_symm_apply _
          have h1 : S.out (e2 l) = Scheme.elemMat (f (e2 l)).1.1 (f (e2 l)).2.2 := by
            simpa [hbad (e2 l)] using (hform (e2 l)).2.2
          have ha : (f (e2 l)).1.1 = (Matrix.BilinearMulScheme.finProdEquiv n m p l).1.1 :=
            congrArg (fun x ↦ x.1.1) hidx
          have hc : (f (e2 l)).2.2 = (Matrix.BilinearMulScheme.finProdEquiv n m p l).2 :=
            congrArg (fun x ↦ x.2) hidx
          simp only [Scheme.standard_out, Scheme.reindex_out, h1, Scheme.elemMat_apply,
            Matrix.of_apply, ha, hc]
  have hlast := hprune ((n * m) * (m * p)) Sg hSg (gridEquiv n m p)
    (gridEquiv n m p).injective
    (fun l ↦ ⟨(hgrid l).1, (hgrid l).2, hout l⟩)
    (fun t ↦ ⟨(gridEquiv n m p).symm ((t.1.1, t.1.2), (t.1.2, t.2)),
      Equiv.apply_symm_apply _ _⟩)
  exact hreachG.trans hlast

/-- **Flip Graph Connectivity**: over any commutative ring `R`, any two exact schemes of the same
format `(n, m, p)` are connected by a finite path of flip, reduction, and plus edges. -/
theorem flipGraph_connected (E₁ E₂ : ExactScheme R n m p) : FlipReachable E₁ E₂ :=
  (flipReachable_to_standard E₁).trans (flipReachable_to_standard E₂).symm

/-- **Reachability of Minimal Rank (Kauers–Moosbauer Theorem 9, cited at `main.tex:108-109`)**:
starting from any exact scheme `E` of format `(n, m, p)`, there always exists a flip-graph path
reaching an exact scheme of minimal rank `tensorRank R n m p`. -/
theorem exists_flipReachable_tensorRank (E : ExactScheme R n m p) :
    ∃ Eopt : ExactScheme R n m p, Eopt.rank = tensorRank R n m p ∧ FlipReachable E Eopt := by
  obtain ⟨Eopt, hopt⟩ := exists_exactScheme_tensorRank R n m p
  exact ⟨Eopt, hopt, flipGraph_connected E Eopt⟩

end Connectivity

end Papers.arxiv_2510_19787
