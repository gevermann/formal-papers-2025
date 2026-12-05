module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepu Benson, Balagopal Komarath, Nikhil
   Mande, Sai Soumya Nalli, Jayalal Sarma, and Karteek Sreenivasaiah, "Sensitivity and Query
   Complexity Under Uncertainty", lipics-mfcs-2025-17, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2025.17. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2025_17.Mux

/-!
# Decision Tree Size of `AND_n` and `MUX_n` (Theorems 8 and 9)

Formalization of the concrete ternary decision tree size results in Section 5 of the paper:
- **Theorem 9** (`theorem_9_treeSizeU_andFun`): `size_u(AND_n) = 2^(n + 1) - 1`, contrasting with
  Boolean `size(AND_n) = n + 1`.
- **Theorem 8** (`theorem_8_treeSizeU_muxFun`):
  `2 · 4^n ≤ size_u(MUX_n) ≤ 4^(n + 1) - 3^n`.

General tree-size bounds (Theorem 10) and limited-uncertainty results (Line-160 witness and
Theorem 12) are formalized in `Papers.lipics_mfcs_2025_17.LimitedUncertainty`.
-/

namespace Papers.lipics_mfcs_2025_17

open Cslib Cslib.Logic.Kleene

public section

/-! ### Variable-Renaming and Path/Query Helpers -/

/-- Rename variable labels in a Boolean decision tree along `f : ι → ι'`. -/
@[expose] def mapVarDT {ι ι' β : Type*} (f : ι → ι') :
    DecisionTree ι β → DecisionTree ι' β
  | .leaf b => .leaf b
  | .node i t₀ t₁ => .node (f i) (mapVarDT f t₀) (mapVarDT f t₁)

theorem eval_mapVarDT {ι ι' β : Type*} (f : ι → ι') (t : DecisionTree ι β) (x : ι' → Bool) :
    (mapVarDT f t).eval x = t.eval (x ∘ f) := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    cases hx : x (f i) <;> simp [mapVarDT, DecisionTree.eval, hx, ih₀, ih₁]

theorem leafCount_mapVarDT {ι ι' β : Type*} (f : ι → ι') (t : DecisionTree ι β) :
    (mapVarDT f t).leafCount = t.leafCount := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp [mapVarDT, DecisionTree.leafCount, ih₀, ih₁]

/-- Rename variable labels in a ternary decision tree along `f : ι → ι'`. -/
@[expose] def mapVarTT {ι ι' β : Type*} (f : ι → ι') :
    TernaryTree ι β → TernaryTree ι' β
  | .leaf b => .leaf b
  | .node i t₀ t₁ tᵤ => .node (f i) (mapVarTT f t₀) (mapVarTT f t₁) (mapVarTT f tᵤ)

theorem eval_mapVarTT {ι ι' β : Type*} (f : ι → ι') (t : TernaryTree ι β) (x : ι' → Value) :
    (mapVarTT f t).eval x = t.eval (x ∘ f) := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ tᵤ ih₀ ih₁ ihᵤ =>
    cases hx : x (f i) <;> simp [mapVarTT, TernaryTree.eval_node, hx, ih₀, ih₁, ihᵤ]

theorem leafCount_mapVarTT {ι ι' β : Type*} (f : ι → ι') (t : TernaryTree ι β) :
    (mapVarTT f t).leafCount = t.leafCount := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ tᵤ ih₀ ih₁ ihᵤ =>
    simp [mapVarTT, TernaryTree.leafCount_node, ih₀, ih₁, ihᵤ]

theorem eq_of_mem_queries_of_path_eq {ι β : Type*} [DecidableEq ι]
    (t : TernaryTree ι β) {x y : ι → Value} (hp : t.path x = t.path y)
    {q : ι} (hq : q ∈ t.queries x) : x q = y q := by
  induction t with
  | leaf _ => simp [TernaryTree.queries_leaf] at hq
  | node i t₀ t₁ tᵤ ih₀ ih₁ ihᵤ =>
    simp only [TernaryTree.path_node, List.cons.injEq] at hp
    rcases hp with ⟨hxi, htail⟩
    simp only [TernaryTree.queries_node, Finset.mem_insert] at hq
    rcases hq with rfl | hmem
    · exact hxi
    · cases hx : x i with
      | «false» =>
        have hy : y i = .false := hxi.symm.trans hx
        rw [hx] at hmem
        exact ih₀ (by simpa [hx, hy] using htail) hmem
      | «true» =>
        have hy : y i = .true := hxi.symm.trans hx
        rw [hx] at hmem
        exact ih₁ (by simpa [hx, hy] using htail) hmem
      | unknown =>
        have hy : y i = .unknown := hxi.symm.trans hx
        rw [hx] at hmem
        exact ihᵤ (by simpa [hx, hy] using htail) hmem

theorem mem_queries_of_eval_update_ne {ι β : Type*} [DecidableEq ι]
    (t : TernaryTree ι β) (x : ι → Value) (q : ι) (v : Value)
    (hne : t.eval (Function.update x q v) ≠ t.eval x) :
    q ∈ t.queries x := by
  induction t with
  | leaf _ => exact absurd rfl hne
  | node i t₀ t₁ tᵤ ih₀ ih₁ ihᵤ =>
    by_cases hqi : q = i
    · subst hqi; simp [TernaryTree.queries_node]
    · have hupd : Function.update x q v i = x i := Function.update_of_ne (Ne.symm hqi) _ _
      cases hx : x i with
      | «false» =>
        simp only [TernaryTree.eval_node, hupd, hx] at hne
        simp [TernaryTree.queries_node, hx, ih₀ hne]
      | «true» =>
        simp only [TernaryTree.eval_node, hupd, hx] at hne
        simp [TernaryTree.queries_node, hx, ih₁ hne]
      | unknown =>
        simp only [TernaryTree.eval_node, hupd, hx] at hne
        simp [TernaryTree.queries_node, hx, ihᵤ hne]

/-! ### Theorem 9: Exact Ternary Decision Tree Size of `AND_n` -/

/-- The `n`-bit conjunction `AND_n`. -/
@[expose] def andFun (n : ℕ) (x : BitString n) : Bool :=
  decide (∀ i : Fin n, x i = true)

theorem andFun_apply (n : ℕ) (x : BitString n) :
    andFun n x = decide (∀ i : Fin n, x i = true) :=
  rfl

/-- Exact characterization of `hfExt (andFun n) x`. -/
theorem hfExt_andFun (n : ℕ) (x : Fin n → Value) :
    (hfExt (andFun n) x = .false ↔ ∃ i, x i = .false) ∧
      (hfExt (andFun n) x = .true ↔ ∀ i, x i = .true) := by
  constructor
  · rw [hfExt_eq_false_iff]
    constructor
    · intro hall
      by_contra hno
      push Not at hno
      have h1 : resolveWith true x ∈ resolutions x := resolveWith_mem_resolutions true x
      have htr : andFun n (resolveWith true x) = true := by
        simp only [andFun, decide_eq_true_eq]
        intro i
        cases hx : x i with
        | «false» => exact absurd hx (hno i)
        | «true» => exact resolveWith_apply_true true x hx
        | unknown => exact resolveWith_apply_unknown true x hx
      have := hall (resolveWith true x) h1
      rw [htr] at this
      exact absurd this (by decide)
    · rintro ⟨i, hi⟩ y hy
      rw [mem_resolutions_iff] at hy
      have hyi : y i = false := hy i false hi
      simp only [andFun, decide_eq_false_iff_not]
      intro hall
      have := hall i
      rw [hyi] at this
      exact absurd this (by decide)
  · rw [hfExt_eq_true_iff]
    constructor
    · intro hall i
      have h0 : resolveWith false x ∈ resolutions x := resolveWith_mem_resolutions false x
      have htr := hall (resolveWith false x) h0
      simp only [andFun, decide_eq_true_eq] at htr
      have hi := htr i
      cases hx : x i with
      | «false» => rw [resolveWith_apply_false false x hx] at hi; exact absurd hi (by decide)
      | «true» => rfl
      | unknown => rw [resolveWith_apply_unknown false x hx] at hi; exact absurd hi (by decide)
    · intro hall y hy
      rw [mem_resolutions_iff] at hy
      simp only [andFun, decide_eq_true_eq]
      intro i
      exact hy i true (hall i)

private def andBoolTree : (n : ℕ) → DecisionTree (Fin n) Bool
  | 0 => .leaf true
  | n + 1 =>
    .node ⟨0, Nat.succ_pos n⟩ (.leaf false) (mapVarDT Fin.succ (andBoolTree n))

private theorem eval_andBoolTree (n : ℕ) (x : BitString n) :
    (andBoolTree n).eval x = andFun n x := by
  induction n with
  | zero => simp [andBoolTree, andFun]
  | succ n ih =>
    simp only [andBoolTree, DecisionTree.eval]
    cases hx0 : x 0 with
    | «false» =>
      have h0 : x ⟨0, Nat.succ_pos n⟩ = false := hx0
      simp only [h0, Bool.cond_false, andFun]
      symm
      rw [decide_eq_false_iff_not]
      intro h; have := h 0; rw [hx0] at this; exact absurd this (by decide)
    | «true» =>
      have h0 : x ⟨0, Nat.succ_pos n⟩ = true := hx0
      simp only [h0, Bool.cond_true]
      rw [eval_mapVarDT, ih]
      simp only [andFun]
      congr 1
      refine propext ⟨fun h i => ?_, fun h i => h i.succ⟩
      refine Fin.cases ?_ (fun j => h j) i
      exact hx0

private theorem leafCount_andBoolTree (n : ℕ) : (andBoolTree n).leafCount = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [andBoolTree, DecisionTree.leafCount, leafCount_mapVarDT, ih]
    omega

private def restrictDT {n : ℕ} (i : Fin (n + 1)) (v : Bool) :
    DecisionTree (Fin (n + 1)) Bool → DecisionTree (Fin n) Bool
  | .leaf b => .leaf b
  | .node j l r =>
    if h : j = i then
      if v then restrictDT i v r else restrictDT i v l
    else
      .node
        (if hj : j.1 < i.1 then ⟨j.1, by omega⟩ else ⟨j.1 - 1, by
          have hjlt := j.isLt
          have hne : j.1 ≠ i.1 := fun he => h (Fin.ext he)
          omega⟩)
        (restrictDT i v l) (restrictDT i v r)

private theorem leafCount_restrictDT_le {n : ℕ} (i : Fin (n + 1)) (v : Bool)
    (t : DecisionTree (Fin (n + 1)) Bool) : (restrictDT i v t).leafCount ≤ t.leafCount := by
  induction t with
  | leaf _ => exact le_rfl
  | node j l r ihl ihr =>
    dsimp only [restrictDT]
    by_cases hji : j = i
    · simp only [hji, dite_true]
      cases v <;> simp only [Bool.false_eq_true, ite_false, ite_true, DecisionTree.leafCount] <;>
        omega
    · simp only [hji, dite_false, DecisionTree.leafCount]
      omega

private theorem eval_restrictDT {n : ℕ} (i : Fin (n + 1)) (v : Bool)
    (t : DecisionTree (Fin (n + 1)) Bool) (z : BitString n) :
    (restrictDT i v t).eval z = t.eval (i.insertNth (α := fun _ => Bool) v z) := by
  induction t with
  | leaf _ => rfl
  | node j l r ihl ihr =>
    dsimp only [restrictDT]
    by_cases hji : j = i
    · subst hji
      cases v <;> simp [DecisionTree.eval, Fin.insertNth_apply_same, ihl, ihr]
    · simp only [hji, dite_false, DecisionTree.eval]
      have hval : i.insertNth (α := fun _ => Bool) v z j =
          z (if hj : j.1 < i.1 then ⟨j.1, by omega⟩ else ⟨j.1 - 1, by
            have hjlt := j.isLt
            have hne : j.1 ≠ i.1 := fun he => hji (Fin.ext he)
            omega⟩) := by
        have hne : j.1 ≠ i.1 := fun he => hji (Fin.ext he)
        by_cases hj : j.1 < i.1
        · have hsucc : i.succAbove ⟨j.1, by omega⟩ = j := by
            apply Fin.ext
            simp [Fin.succAbove, show j < i from hj]
          conv_lhs => rw [← hsucc]
          rw [Fin.insertNth_apply_succAbove]
          simp [hj]
        · have hgt : i.1 < j.1 := by omega
          have hsucc : i.succAbove ⟨j.1 - 1, by have := j.isLt; omega⟩ = j := by
            apply Fin.ext
            have hnotlt : ¬(⟨j.1 - 1, by have := j.isLt; omega⟩ : Fin n).castSucc < i := by
              simp [Fin.lt_def]; omega
            simp only [Fin.succAbove, hnotlt, ite_false, Fin.val_succ]
            omega
          conv_lhs => rw [← hsucc]
          rw [Fin.insertNth_apply_succAbove]
          simp [hj]
      rw [hval]
      cases z _ <;> simp [ihl, ihr]

/-- Classical Boolean decision tree size `size(AND_n) = n + 1`. -/
theorem treeSize_andFun (n : ℕ) : treeSize (andFun n) = n + 1 := by
  apply le_antisymm
  · exact (treeSize_le_leafCount (eval_andBoolTree n)).trans (leafCount_andBoolTree n).le
  · rw [le_treeSize_iff]
    intro t ht
    induction n with
    | zero => exact t.leafCount_pos
    | succ n ih =>
      cases t with
      | leaf b =>
        exfalso
        have h0 := ht (fun _ => false)
        have h1 := ht (fun _ => true)
        have hf : andFun (n + 1) (fun _ => false) = false := by
          simp only [andFun, decide_eq_false_iff_not]
          intro h; exact absurd (h 0) (by decide)
        have htr : andFun (n + 1) (fun _ => true) = true := by
          simp [andFun]
        simp only [DecisionTree.eval] at h0 h1
        rw [hf] at h0; rw [htr] at h1
        exact absurd (h0.symm.trans h1) (by decide)
      | node i t₀ t₁ =>
        have ht1_comp : (restrictDT i true t₁).Computes (andFun n) := fun z => by
          rw [eval_restrictDT]
          have h := ht (i.insertNth (α := fun _ => Bool) true z)
          simp only [DecisionTree.eval, Fin.insertNth_apply_same, Bool.cond_true] at h
          rw [h]
          simp only [andFun]
          congr 1
          refine propext ⟨fun hall j => ?_, fun hall k => ?_⟩
          · have := hall (i.succAbove j)
            rwa [Fin.insertNth_apply_succAbove] at this
          · by_cases hki : k = i
            · subst hki; simp [Fin.insertNth_apply_same]
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
              rw [Fin.insertNth_apply_succAbove]; exact hall j
        have h1 : n + 1 ≤ t₁.leafCount :=
          (ih (restrictDT i true t₁) ht1_comp).trans (leafCount_restrictDT_le i true t₁)
        have h0 : 1 ≤ t₀.leafCount := t₀.leafCount_pos
        simp only [DecisionTree.leafCount]
        omega

private def restrictTT {n : ℕ} (i : Fin (n + 1)) (v : Value) :
    TernaryTree (Fin (n + 1)) Value → TernaryTree (Fin n) Value
  | .leaf b => .leaf b
  | .node j t₀ t₁ tᵤ =>
    if h : j = i then
      match v with
      | .false => restrictTT i v t₀
      | .true => restrictTT i v t₁
      | .unknown => restrictTT i v tᵤ
    else
      .node
        (if hj : j.1 < i.1 then ⟨j.1, by omega⟩ else ⟨j.1 - 1, by
          have hjlt := j.isLt
          have hne : j.1 ≠ i.1 := fun he => h (Fin.ext he)
          omega⟩)
        (restrictTT i v t₀) (restrictTT i v t₁) (restrictTT i v tᵤ)

private theorem leafCount_restrictTT_le {n : ℕ} (i : Fin (n + 1)) (v : Value)
    (t : TernaryTree (Fin (n + 1)) Value) : (restrictTT i v t).leafCount ≤ t.leafCount := by
  induction t with
  | leaf _ => exact le_rfl
  | node j t₀ t₁ tᵤ ih₀ ih₁ ihᵤ =>
    dsimp only [restrictTT]
    by_cases hji : j = i
    · simp only [hji, dite_true]
      cases v <;> simp only [TernaryTree.leafCount_node] <;> omega
    · simp only [hji, dite_false, TernaryTree.leafCount_node]
      omega

private theorem eval_restrictTT {n : ℕ} (i : Fin (n + 1)) (v : Value)
    (t : TernaryTree (Fin (n + 1)) Value) (z : Fin n → Value) :
    (restrictTT i v t).eval z = t.eval (i.insertNth (α := fun _ => Value) v z) := by
  induction t with
  | leaf _ => rfl
  | node j t₀ t₁ tᵤ ih₀ ih₁ ihᵤ =>
    dsimp only [restrictTT]
    by_cases hji : j = i
    · subst hji
      cases v <;> simp [TernaryTree.eval_node, Fin.insertNth_apply_same, ih₀, ih₁, ihᵤ]
    · simp only [hji, dite_false, TernaryTree.eval_node]
      have hval : i.insertNth (α := fun _ => Value) v z j =
          z (if hj : j.1 < i.1 then ⟨j.1, by omega⟩ else ⟨j.1 - 1, by
            have hjlt := j.isLt
            have hne : j.1 ≠ i.1 := fun he => hji (Fin.ext he)
            omega⟩) := by
        have hne : j.1 ≠ i.1 := fun he => hji (Fin.ext he)
        by_cases hj : j.1 < i.1
        · have hsucc : i.succAbove ⟨j.1, by omega⟩ = j := by
            apply Fin.ext
            simp [Fin.succAbove, show j < i from hj]
          conv_lhs => rw [← hsucc]
          rw [Fin.insertNth_apply_succAbove]
          simp [hj]
        · have hgt : i.1 < j.1 := by omega
          have hsucc : i.succAbove ⟨j.1 - 1, by have := j.isLt; omega⟩ = j := by
            apply Fin.ext
            have hnotlt : ¬(⟨j.1 - 1, by have := j.isLt; omega⟩ : Fin n).castSucc < i := by
              simp [Fin.lt_def]; omega
            simp only [Fin.succAbove, hnotlt, ite_false, Fin.val_succ]
            omega
          conv_lhs => rw [← hsucc]
          rw [Fin.insertNth_apply_succAbove]
          simp [hj]
      rw [hval]
      cases z _ <;> simp [ih₀, ih₁, ihᵤ]

private def andTreeU : (n : ℕ) → Bool → TernaryTree (Fin n) Value
  | 0, seenU => .leaf (if seenU then .unknown else .true)
  | n + 1, seenU =>
    .node 0 (.leaf .false) (mapVarTT Fin.succ (andTreeU n seenU))
      (mapVarTT Fin.succ (andTreeU n true))

private theorem leafCount_andTreeU (n : ℕ) (seenU : Bool) :
    (andTreeU n seenU).leafCount = 2 ^ (n + 1) - 1 := by
  induction n generalizing seenU with
  | zero => simp [andTreeU]
  | succ n ih =>
    simp only [andTreeU, TernaryTree.leafCount_node, TernaryTree.leafCount_leaf,
      leafCount_mapVarTT, ih]
    have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    rw [Nat.pow_succ]
    omega

private theorem eval_andTreeU (n : ℕ) (seenU : Bool) (x : Fin n → Value) :
    (andTreeU n seenU).eval x =
      if ∃ i, x i = .false then .false
      else if seenU ∨ ∃ i, x i = .unknown then .unknown
      else .true := by
  induction n generalizing seenU with
  | zero =>
    cases seenU <;> simp [andTreeU]
  | succ n ih =>
    simp only [andTreeU, TernaryTree.eval_node]
    cases hx0 : x 0 with
    | «false» =>
      have hex : ∃ i : Fin (n + 1), x i = .false := ⟨0, hx0⟩
      simp [hex]
    | «true» =>
      rw [eval_mapVarTT, ih]
      have hf_iff : (∃ i : Fin n, x i.succ = .false) ↔ (∃ i : Fin (n + 1), x i = .false) := by
        constructor
        · rintro ⟨i, hi⟩; exact ⟨i.succ, hi⟩
        · rintro ⟨i, hi⟩
          refine Fin.cases ?_ (fun j hj => ⟨j, hj⟩) i hi
          rw [hx0]; intro h; exact absurd h (by decide)
      have hu_iff : (∃ i : Fin n, x i.succ = .unknown) ↔ (∃ i : Fin (n + 1), x i = .unknown) := by
        constructor
        · rintro ⟨i, hi⟩; exact ⟨i.succ, hi⟩
        · rintro ⟨i, hi⟩
          refine Fin.cases ?_ (fun j hj => ⟨j, hj⟩) i hi
          rw [hx0]; intro h; exact absurd h (by decide)
      simp [hf_iff, hu_iff]
    | unknown =>
      dsimp only
      rw [eval_mapVarTT, ih]
      have hf_iff : (∃ i : Fin n, x i.succ = .false) ↔ (∃ i : Fin (n + 1), x i = .false) := by
        constructor
        · rintro ⟨i, hi⟩; exact ⟨i.succ, hi⟩
        · rintro ⟨i, hi⟩
          refine Fin.cases ?_ (fun j hj => ⟨j, hj⟩) i hi
          rw [hx0]; intro h; exact absurd h (by decide)
      have hu : ∃ i : Fin (n + 1), x i = .unknown := ⟨0, hx0⟩
      simp [hf_iff, hu]

private theorem leafCount_anyFalse_ge (n : ℕ) (t : TernaryTree (Fin n) Value)
    (ht : ∀ x : Fin n → Value, t.eval x = if ∃ i, x i = .false then .false else .unknown) :
    2 ^ (n + 1) - 1 ≤ t.leafCount := by
  induction n with
  | zero => exact t.leafCount_pos
  | succ n ih =>
    cases t with
    | leaf v =>
      exfalso
      have h0 : v = Value.false := by simpa using ht (fun _ => Value.false)
      have h1 : v = Value.unknown := by simpa using ht (fun _ => Value.true)
      exact Value.noConfusion (h0.symm.trans h1)
    | node i t₀ t₁ tᵤ =>
      have hsub : ∀ (v : Value), v ≠ Value.false →
          ∀ (s : TernaryTree (Fin (n + 1)) Value),
          (∀ z : Fin n → Value,
            s.eval (i.insertNth (α := fun _ => Value) v z) =
              if ∃ k, i.insertNth (α := fun _ => Value) v z k = Value.false then Value.false
              else Value.unknown) →
          2 ^ (n + 1) - 1 ≤ s.leafCount := by
        intro v hv s hs
        refine (ih (restrictTT i v s) fun z => ?_).trans (leafCount_restrictTT_le i v s)
        rw [eval_restrictTT, hs z]
        have hiff : (∃ k : Fin (n + 1), i.insertNth (α := fun _ => Value) v z k = Value.false) ↔
            (∃ k : Fin n, z k = Value.false) := by
          constructor
          · rintro ⟨k, hk⟩
            by_cases hki : k = i
            · subst hki; rw [Fin.insertNth_apply_same] at hk; exact absurd hk hv
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
              exact ⟨j, by simpa [Fin.insertNth_apply_succAbove] using hk⟩
          · rintro ⟨j, hj⟩
            exact ⟨i.succAbove j, by simpa [Fin.insertNth_apply_succAbove] using hj⟩
        simp [hiff]
      have h1 : 2 ^ (n + 1) - 1 ≤ t₁.leafCount :=
        hsub Value.true (by decide) t₁ fun z => by
          have := ht (i.insertNth (α := fun _ => Value) Value.true z)
          simpa [TernaryTree.eval_node, Fin.insertNth_apply_same] using this
      have hu : 2 ^ (n + 1) - 1 ≤ tᵤ.leafCount :=
        hsub Value.unknown (by decide) tᵤ fun z => by
          have := ht (i.insertNth (α := fun _ => Value) Value.unknown z)
          simpa [TernaryTree.eval_node, Fin.insertNth_apply_same] using this
      have h0 : 1 ≤ t₀.leafCount := t₀.leafCount_pos
      have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
      simp only [TernaryTree.leafCount_node]
      rw [Nat.pow_succ]
      omega

/-- **Theorem 9**: The ternary decision tree size of `AND_n` under uncertainty is exactly
`2^(n + 1) - 1`, exponentially larger than its Boolean decision tree size `n + 1`. -/
theorem theorem_9_treeSizeU_andFun (n : ℕ) :
    treeSize (andFun n) = n + 1 ∧ treeSizeU (andFun n) = 2 ^ (n + 1) - 1 := by
  refine ⟨treeSize_andFun n, le_antisymm ?_ ?_⟩
  · have hcomp : (andTreeU n false).Computes (hfExt (andFun n)) := fun x => by
      rw [eval_andTreeU]
      have hchar := hfExt_andFun n x
      by_cases hf : ∃ i, x i = .false
      · simp only [hf, ite_true]
        exact (hchar.1.mpr hf).symm
      · by_cases hu : ∃ i, x i = .unknown
        · have hne_f : hfExt (andFun n) x ≠ .false := fun h => hf (hchar.1.mp h)
          have hne_t : hfExt (andFun n) x ≠ .true := fun h => by
            obtain ⟨i, hi⟩ := hu
            have := hchar.2.mp h i
            rw [hi] at this
            exact absurd this (by decide)
          cases hx : hfExt (andFun n) x with
          | «false» => exact absurd hx hne_f
          | «true» => exact absurd hx hne_t
          | unknown => simp [hf, hu]
        · have hall : ∀ i, x i = .true := fun i => by
            cases hxi : x i with
            | «false» => exact absurd ⟨i, hxi⟩ hf
            | «true» => rfl
            | unknown => exact absurd ⟨i, hxi⟩ hu
          simp only [hf, hu, Bool.false_eq_true, or_self, ite_false]
          exact (hchar.2.mpr hall).symm
    exact (treeSizeU_le_leafCount hcomp).trans (leafCount_andTreeU n false).le
  · rw [le_treeSizeU_iff]
    intro t ht
    induction n with
    | zero => exact t.leafCount_pos
    | succ n ih =>
      cases t with
      | leaf v =>
        exfalso
        have h0 := ht (fun _ => .false)
        have h1 := ht (fun _ => .true)
        have hf0 : hfExt (andFun (n + 1)) (fun _ => .false) = .false :=
          (hfExt_andFun (n + 1) _).1.mpr ⟨0, rfl⟩
        have ht1 : hfExt (andFun (n + 1)) (fun _ => .true) = .true :=
          (hfExt_andFun (n + 1) _).2.mpr (fun _ => rfl)
        simp only [TernaryTree.eval_leaf] at h0 h1
        rw [hf0] at h0; rw [ht1] at h1
        exact absurd (h0.symm.trans h1) (by decide)
      | node i t₀ t₁ tᵤ =>
        have h1 : 2 ^ (n + 1) - 1 ≤ t₁.leafCount := by
          refine (ih (restrictTT i Value.true t₁) fun z => ?_).trans
            (leafCount_restrictTT_le i Value.true t₁)
          rw [eval_restrictTT]
          let xz : Fin (n + 1) → Value := i.insertNth (α := fun _ => Value) Value.true z
          have h := ht xz
          simp only [TernaryTree.eval_node, xz, Fin.insertNth_apply_same] at h
          rw [h]
          have hchar1 := hfExt_andFun (n + 1) xz
          have hchar0 := hfExt_andFun n z
          have hf_iff : (∃ k, xz k = Value.false) ↔ (∃ k, z k = Value.false) := by
            constructor
            · rintro ⟨k, hk⟩
              by_cases hki : k = i
              · subst hki; simp [xz, Fin.insertNth_apply_same] at hk
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
                exact ⟨j, by simpa [xz, Fin.insertNth_apply_succAbove] using hk⟩
            · rintro ⟨j, hj⟩
              exact ⟨i.succAbove j, by simpa [xz, Fin.insertNth_apply_succAbove] using hj⟩
          have ht_iff : (∀ k, xz k = Value.true) ↔ (∀ k, z k = Value.true) := by
            constructor
            · intro hall j
              have := hall (i.succAbove j)
              dsimp only [xz] at this
              rwa [Fin.insertNth_apply_succAbove] at this
            · intro hall k
              by_cases hki : k = i
              · subst hki; simp [xz, Fin.insertNth_apply_same]
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
                simpa [xz, Fin.insertNth_apply_succAbove] using hall j
          cases hv : hfExt (andFun n) z with
          | «false» => exact hchar1.1.mpr (hf_iff.mpr (hchar0.1.mp hv))
          | «true» => exact hchar1.2.mpr (ht_iff.mpr (hchar0.2.mp hv))
          | unknown =>
            have hnf : hfExt (andFun (n + 1)) xz ≠ Value.false := fun h => by
              have := hchar0.1.mpr (hf_iff.mp (hchar1.1.mp h))
              rw [hv] at this; exact absurd this (by decide)
            have hnt : hfExt (andFun (n + 1)) xz ≠ Value.true := fun h => by
              have := hchar0.2.mpr (ht_iff.mp (hchar1.2.mp h))
              rw [hv] at this; exact absurd this (by decide)
            cases h' : hfExt (andFun (n + 1)) xz with
            | «false» => exact absurd h' hnf
            | «true» => exact absurd h' hnt
            | unknown => rfl
        have hu : 2 ^ (n + 1) - 1 ≤ tᵤ.leafCount := by
          refine (leafCount_anyFalse_ge n (restrictTT i Value.unknown tᵤ) fun z => ?_).trans
            (leafCount_restrictTT_le i Value.unknown tᵤ)
          rw [eval_restrictTT]
          let xz : Fin (n + 1) → Value := i.insertNth (α := fun _ => Value) Value.unknown z
          have h := ht xz
          simp only [TernaryTree.eval_node, xz, Fin.insertNth_apply_same] at h
          rw [h]
          have hchar := hfExt_andFun (n + 1) xz
          by_cases hf : ∃ j, z j = Value.false
          · obtain ⟨j, hj⟩ := hf
            have hex : ∃ k, xz k = Value.false :=
              ⟨i.succAbove j, by simpa [xz, Fin.insertNth_apply_succAbove] using hj⟩
            have hex' : ∃ j, z j = Value.false := ⟨j, hj⟩
            simp only [hex', ite_true]
            exact hchar.1.mpr hex
          · have hnf : hfExt (andFun (n + 1)) xz ≠ Value.false := by
              intro h
              obtain ⟨k, hk⟩ := hchar.1.mp h
              by_cases hki : k = i
              · subst hki; simp [xz, Fin.insertNth_apply_same] at hk
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
                exact hf ⟨j, by simpa [xz, Fin.insertNth_apply_succAbove] using hk⟩
            have hnt : hfExt (andFun (n + 1)) xz ≠ Value.true := by
              intro h
              have := hchar.2.mp h i
              simp [xz, Fin.insertNth_apply_same] at this
            cases h' : hfExt (andFun (n + 1)) xz with
            | «false» => exact absurd h' hnf
            | «true» => exact absurd h' hnt
            | unknown => simp [hf]
        have h0 : 1 ≤ t₀.leafCount := t₀.leafCount_pos
        have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
        simp only [TernaryTree.leafCount_node]
        rw [Nat.pow_succ]
        omega

/-! ### Theorem 8: Ternary Decision Tree Size of `MUX_n` -/

/-- The sum `∑ r : Fin n → Value, 2 ^ numUnknown r` equals `4 ^ n`. -/
theorem sum_two_pow_numUnknown (n : ℕ) :
    ∑ r : Fin n → Value, 2 ^ numUnknown r = 4 ^ n := by
  induction n with
  | zero =>
    have huniq : ∀ r : Fin 0 → Value, r = Fin.elim0 := fun r => funext fun i => i.elim0
    rw [Finset.sum_eq_single Fin.elim0]
    · simp [numUnknown_eq_card]
    · intro r _ hr; exact absurd (huniq r) hr
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ n ih =>
    let e : (Fin (n + 1) → Value) ≃ Value × (Fin n → Value) :=
      { toFun := fun r => (r 0, fun j => r j.succ)
        invFun := fun (v, r') => Fin.cons v r'
        left_inv := fun r => funext fun i => Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Fintype.sum_equiv e _
        (fun p : Value × (Fin n → Value) =>
          (if p.1 = .unknown then 2 else 1) * 2 ^ numUnknown p.2)
        (fun r => by
          dsimp only [e, Equiv.coe_fn_mk]
          have hunk : numUnknown r =
              (if r 0 = .unknown then 1 else 0) + numUnknown (fun j : Fin n => r j.succ) := by
            simp only [numUnknown_eq_card]
            have hpart : (Finset.univ.filter fun i : Fin (n + 1) => r i = .unknown).card =
                (if r 0 = .unknown then 1 else 0) +
                  ((Finset.univ.filter fun j : Fin n => r j.succ = .unknown).image
                    Fin.succ).card := by
              by_cases h0 : r 0 = .unknown
              · have heq : (Finset.univ.filter fun i : Fin (n + 1) => r i = .unknown) =
                    insert 0 ((Finset.univ.filter fun j : Fin n => r j.succ = .unknown).image
                      Fin.succ) := by
                  ext i
                  refine Fin.cases ?_ (fun j => ?_) i
                  · simp [h0]
                  · simp [Fin.succ_ne_zero]
                rw [heq, Finset.card_insert_of_notMem (by simp)]
                simp only [h0, ite_true]
                omega
              · have heq : (Finset.univ.filter fun i : Fin (n + 1) => r i = .unknown) =
                    (Finset.univ.filter fun j : Fin n => r j.succ = .unknown).image Fin.succ := by
                  ext i
                  refine Fin.cases ?_ (fun j => ?_) i
                  · simp [h0]
                  · simp
                rw [heq]
                simp only [h0, ite_false, zero_add]
            rw [hpart, Finset.card_image_of_injective _ (Fin.succ_injective n)]
          rw [hunk, Nat.pow_add]
          by_cases h0 : r 0 = .unknown <;> simp [h0]),
      Fintype.sum_prod_type]
    have hval : ∑ v : Value, (if v = .unknown then 2 else 1) *
        ∑ r' : Fin n → Value, 2 ^ numUnknown r' = 4 * 4 ^ n := by
      rw [ih]
      have : (Finset.univ : Finset Value) = {.false, .true, .unknown} := by
        ext v; cases v <;> simp
      rw [this]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
        or_self, not_false_eq_true, Finset.sum_singleton, ite_false, ite_true, one_mul]
      ring
    have hpull : ∀ v : Value,
        ∑ r' : Fin n → Value, (if v = .unknown then 2 else 1) * 2 ^ numUnknown r' =
          (if v = .unknown then 2 else 1) * ∑ r' : Fin n → Value, 2 ^ numUnknown r' := fun v =>
      (Finset.mul_sum ..).symm
    change ∑ v : Value,
        ∑ r' : Fin n → Value, (if v = .unknown then 2 else 1) * 2 ^ numUnknown r' = _
    simp_rw [hpull]
    rw [hval, Nat.pow_succ']

private def scanMuxData {n : ℕ} : List (BitString n) → Option Bool → TernaryTree (MuxIdx n) Value
  | [], none => .leaf .unknown
  | [], some b => .leaf (Value.ofBool b)
  | w :: ws, none =>
    .node (Sum.inr w) (scanMuxData ws (some false)) (scanMuxData ws (some true)) (.leaf .unknown)
  | w :: ws, some false =>
    .node (Sum.inr w) (scanMuxData ws (some false)) (.leaf .unknown) (.leaf .unknown)
  | w :: ws, some true =>
    .node (Sum.inr w) (.leaf .unknown) (scanMuxData ws (some true)) (.leaf .unknown)

private theorem leafCount_scanMuxData_some {n : ℕ} (ws : List (BitString n)) (b : Bool) :
    (scanMuxData ws (some b)).leafCount = 2 * ws.length + 1 := by
  induction ws with
  | nil => cases b <;> rfl
  | cons w ws ih =>
    cases b <;> simp only [scanMuxData, TernaryTree.leafCount_node, TernaryTree.leafCount_leaf,
      List.length_cons, ih] <;> omega

private theorem leafCount_scanMuxData_none {n : ℕ} {ws : List (BitString n)} (hne : ws ≠ []) :
    (scanMuxData ws none).leafCount = 4 * ws.length - 1 := by
  cases ws with
  | nil => exact absurd rfl hne
  | cons w ws =>
    simp only [scanMuxData, TernaryTree.leafCount_node, TernaryTree.leafCount_leaf,
      leafCount_scanMuxData_some, List.length_cons]
    omega

private theorem eval_scanMuxData_some {n : ℕ} (ws : List (BitString n)) (b : Bool)
    (x : MuxIdx n → Value) :
    (scanMuxData ws (some b)).eval x =
      if ∀ w ∈ ws, x (Sum.inr w) = Value.ofBool b then Value.ofBool b else .unknown := by
  induction ws with
  | nil => simp [scanMuxData]
  | cons w ws ih =>
    cases b with
    | «false» =>
      simp only [scanMuxData, TernaryTree.eval_node]
      cases hxw : x (Sum.inr w) with
      | «false» =>
        dsimp only
        rw [ih]
        by_cases h : ∀ u ∈ ws, x (Sum.inr u) = Value.ofBool false
        · have h' : ∀ u ∈ w :: ws, x (Sum.inr u) = Value.ofBool false := fun u hu => by
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact hxw
            · exact h u hu'
          rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h')]
        · have h' : ¬∀ u ∈ w :: ws, x (Sum.inr u) = Value.ofBool false := fun hall =>
            h fun u hu => hall u (List.mem_cons_of_mem w hu)
          rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h')]
      | «true» => simp [hxw]
      | unknown => simp [hxw]
    | «true» =>
      simp only [scanMuxData, TernaryTree.eval_node]
      cases hxw : x (Sum.inr w) with
      | «false» => simp [hxw]
      | «true» =>
        dsimp only
        rw [ih]
        by_cases h : ∀ u ∈ ws, x (Sum.inr u) = Value.ofBool true
        · have h' : ∀ u ∈ w :: ws, x (Sum.inr u) = Value.ofBool true := fun u hu => by
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact hxw
            · exact h u hu'
          rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h')]
        · have h' : ¬∀ u ∈ w :: ws, x (Sum.inr u) = Value.ofBool true := fun hall =>
            h fun u hu => hall u (List.mem_cons_of_mem w hu)
          rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h')]
      | unknown => simp [hxw]

private theorem eval_scanMuxData_none {n : ℕ} {ws : List (BitString n)} (hne : ws ≠ [])
    (x : MuxIdx n → Value) :
    (scanMuxData ws none).eval x =
      if ∀ w ∈ ws, x (Sum.inr w) = .false then .false
      else if ∀ w ∈ ws, x (Sum.inr w) = .true then .true
      else .unknown := by
  cases ws with
  | nil => exact absurd rfl hne
  | cons w ws =>
    simp only [scanMuxData, TernaryTree.eval_node]
    cases hxw : x (Sum.inr w) with
    | «false» =>
      dsimp only
      rw [eval_scanMuxData_some]
      have hnt : ¬∀ u ∈ w :: ws, x (Sum.inr u) = .true := fun hall => by
        have := hall w (List.mem_cons_self ..); rw [hxw] at this; exact Value.noConfusion this
      by_cases h : ∀ u ∈ ws, x (Sum.inr u) = Value.ofBool false
      · have h' : ∀ u ∈ w :: ws, x (Sum.inr u) = .false := fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hxw
          · exact h u hu'
        rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h')]
        rfl
      · have h' : ¬∀ u ∈ w :: ws, x (Sum.inr u) = .false := fun hall =>
          h fun u hu => hall u (List.mem_cons_of_mem w hu)
        rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h'),
          ite_eq_right_of_eq_false _ _ (eq_false hnt)]
    | «true» =>
      dsimp only
      rw [eval_scanMuxData_some]
      have hnf : ¬∀ u ∈ w :: ws, x (Sum.inr u) = .false := fun hall => by
        have := hall w (List.mem_cons_self ..); rw [hxw] at this; exact Value.noConfusion this
      by_cases h : ∀ u ∈ ws, x (Sum.inr u) = Value.ofBool true
      · have h' : ∀ u ∈ w :: ws, x (Sum.inr u) = .true := fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hxw
          · exact h u hu'
        rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_right_of_eq_false _ _ (eq_false hnf),
          ite_eq_left_of_eq_true _ _ (eq_true h')]
        rfl
      · have h' : ¬∀ u ∈ w :: ws, x (Sum.inr u) = .true := fun hall =>
          h fun u hu => hall u (List.mem_cons_of_mem w hu)
        rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false hnf),
          ite_eq_right_of_eq_false _ _ (eq_false h')]
    | unknown => simp [hxw]

private def graftSel {n : ℕ} :
    (k : ℕ) → (k ≤ n) → ((Fin n → Value) → TernaryTree (MuxIdx n) Value) →
      (Fin n → Value) → TernaryTree (MuxIdx n) Value
  | 0, _, f, r => f r
  | k + 1, hk, f, r =>
    .node (Sum.inl ⟨k, hk⟩)
      (graftSel k (Nat.le_of_succ_le hk) f (Function.update r ⟨k, hk⟩ .false))
      (graftSel k (Nat.le_of_succ_le hk) f (Function.update r ⟨k, hk⟩ .true))
      (graftSel k (Nat.le_of_succ_le hk) f (Function.update r ⟨k, hk⟩ .unknown))

private theorem eval_graftSel {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (f : (Fin n → Value) → TernaryTree (MuxIdx n) Value)
    (r : Fin n → Value) (x : MuxIdx n → Value) :
    (graftSel k hk f r).eval x =
      (f fun i => if i.1 < k then x (Sum.inl i) else r i).eval x := by
  induction k generalizing r with
  | zero => simp [graftSel]
  | succ k ih =>
    have hstep : (graftSel (k + 1) hk f r).eval x =
        (graftSel k (Nat.le_of_succ_le hk) f
          (Function.update r ⟨k, hk⟩ (x (Sum.inl ⟨k, hk⟩)))).eval x := by
      cases hx : x (Sum.inl ⟨k, hk⟩) <;> simp [graftSel, TernaryTree.eval_node, hx]
    rw [hstep, ih]
    congr 2
    funext i
    by_cases hilt : i.1 < k
    · have hilt' : i.1 < k + 1 := by omega
      simp [hilt, hilt']
    · by_cases hieq : i = ⟨k, hk⟩
      · subst hieq; simp
      · have hine : i.1 ≠ k := fun h => hieq (Fin.ext h)
        have hnot : ¬(i.1 < k + 1) := by omega
        simp [hilt, hnot, Function.update_of_ne hieq]

private theorem leafCount_graftSel {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (f : (Fin n → Value) → TernaryTree (MuxIdx n) Value) (r : Fin n → Value) :
    (graftSel k hk f r).leafCount =
      ∑ p : Fin k → Value,
        (f fun i => if h : i.1 < k then p ⟨i.1, h⟩ else r i).leafCount := by
  induction k generalizing r with
  | zero =>
    have huniq : ∀ p : Fin 0 → Value, p = Fin.elim0 := fun p => funext fun i => i.elim0
    rw [Finset.sum_eq_single Fin.elim0]
    · simp [graftSel]
    · intro p _ hp; exact absurd (huniq p) hp
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ k ih =>
    simp only [graftSel, TernaryTree.leafCount_node, ih]
    let e : (Fin (k + 1) → Value) ≃ Value × (Fin k → Value) :=
      { toFun := fun p => (p ⟨k, Nat.lt_succ_self k⟩, fun j => p ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩)
        invFun := fun (v, q) i => if h : i.1 < k then q ⟨i.1, h⟩ else v
        left_inv := fun p => funext fun i => by
          by_cases h : i.1 < k
          · simp [h]
          · have hi : i = ⟨k, Nat.lt_succ_self k⟩ := by
              apply Fin.ext; dsimp only; have := i.isLt; omega
            subst hi; simp
        right_inv := fun ⟨v, q⟩ => by
          refine Prod.ext (by simp) (funext fun j => by simp [j.isLt]) }
    symm
    rw [Fintype.sum_equiv e _
        (fun vp : Value × (Fin k → Value) =>
          (f fun i => if h : i.1 < k then vp.2 ⟨i.1, h⟩
            else Function.update r ⟨k, hk⟩ vp.1 i).leafCount)
        (fun p => by
          dsimp only [e, Equiv.coe_fn_mk]
          congr 2
          funext i
          by_cases h1 : i.1 < k
          · have h2 : i.1 < k + 1 := Nat.lt_succ_of_lt h1
            simp [h1, h2]
          · by_cases h2 : i.1 < k + 1
            · have hi : i = ⟨k, hk⟩ := by
                apply Fin.ext; dsimp only; omega
              subst hi; simp
            · have hne : i ≠ ⟨k, hk⟩ := fun h => h2 (by rw [h]; exact Nat.lt_succ_self k)
              simp [h1, h2, Function.update_of_ne hne]),
      Fintype.sum_prod_type]
    have huniv : (Finset.univ : Finset Value) = {.false, .true, .unknown} := by
      ext v; cases v <;> simp
    rw [huniv]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
      not_false_eq_true, Finset.sum_singleton]
    omega

/-- **Theorem 8**: The ternary decision tree size of `MUX_n` satisfies
`2 · 4^n ≤ size_u(MUX_n) ≤ 4^(n + 1) - 3^n`. -/
theorem theorem_8_treeSizeU_muxFun (n : ℕ) :
    2 * 4 ^ n ≤ treeSizeU (muxFun n) ∧ treeSizeU (muxFun n) ≤ 4 ^ (n + 1) - 3 ^ n := by
  classical
  constructor
  · -- Lower bound `2 * 4^n ≤ treeSizeU (muxFun n)` via the unified `2 * 4^n` fooling set
    -- `{(r, s, b) | s ∈ resolutions r}` mapped to `foolMux r s b`.
    rw [le_treeSizeU_iff]
    intro t ht
    let foolMux : (Fin n → Value) → BitString n → Bool → (MuxIdx n → Value) := fun r s b q =>
      match q with
      | Sum.inl i => r i
      | Sum.inr w => if w = s then (if b then .true else .unknown) else .false
    let P : Finset ((Fin n → Value) × BitString n × Bool) :=
      Finset.univ.filter fun p => p.2.1 ∈ resolutions p.1
    have hPcard : P.card = 2 * 4 ^ n := by
      have hsum : P.card = ∑ r : Fin n → Value,
          (Finset.univ.filter fun sb : BitString n × Bool => sb.1 ∈ resolutions r).card := by
        simp only [P, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
      rw [hsum]
      have hinner : ∀ r : Fin n → Value,
          (Finset.univ.filter fun sb : BitString n × Bool => sb.1 ∈ resolutions r).card =
            2 * 2 ^ numUnknown r := fun r => by
        rw [← card_resolutions_eq_two_pow n r]
        have hprod : (Finset.univ.filter fun sb : BitString n × Bool => sb.1 ∈ resolutions r) =
            (Finset.univ.filter fun s : BitString n => s ∈ resolutions r) ×ˢ
              (Finset.univ : Finset Bool) := by
          ext ⟨s, b⟩; simp
        rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.mul_comm]
      simp_rw [hinner, ← Finset.mul_sum, sum_two_pow_numUnknown]
    let S : Finset (MuxIdx n → Value) := P.image fun p => foolMux p.1 p.2.1 p.2.2
    have hfool_ne_false : ∀ r s b, s ∈ resolutions r →
        hfExt (muxFun n) (foolMux r s b) ≠ .false := by
      intro r s b hs hbad
      rw [hfExt_eq_false_iff] at hbad
      have hT : ∃ u ∈ resolutions (fun i => foolMux r s b (Sum.inl i)),
          foolMux r s b (Sum.inr u) ≠ .false := by
        refine ⟨s, hs, ?_⟩
        dsimp only [foolMux]
        cases b <;> simp
      obtain ⟨y, hy, hfy⟩ := (exists_resolutions_muxFun_eq n (foolMux r s b) true).mpr hT
      have := hbad y hy
      rw [hfy] at this
      exact absurd this (by decide)
    have hsel_mem : ∀ r s b, s ∈ resolutions r → ∀ i : Fin n,
        Sum.inl i ∈ t.queries (foolMux r s b) := by
      intro r s b hs i
      apply mem_queries_of_eval_update_ne t (foolMux r s b) (Sum.inl i) (Value.ofBool (!(s i)))
      rw [ht, ht]
      have hupd_f : hfExt (muxFun n)
          (Function.update (foolMux r s b) (Sum.inl i) (Value.ofBool (!(s i)))) = .false := by
        rw [hfExt_eq_false_iff]
        intro y hy
        rw [mem_resolutions_iff] at hy
        have hyi : y (Sum.inl i) = !(s i) := hy (Sum.inl i) (!(s i)) (Function.update_self _ _ _)
        have hne : (fun j : Fin n => y (Sum.inl j)) ≠ s := by
          intro h
          have hi := congrFun h i
          rw [hyi] at hi
          cases hsi : s i <;> simp [hsi] at hi
        have hdata : Function.update (foolMux r s b) (Sum.inl i) (Value.ofBool (!(s i)))
            (Sum.inr fun j => y (Sum.inl j)) = .false := by
          rw [Function.update_of_ne (by simp)]
          simp [foolMux, hne]
        exact hy (Sum.inr fun j => y (Sum.inl j)) false hdata
      rw [hupd_f]
      exact (hfool_ne_false r s b hs).symm
    have hdata_mem : ∀ r s b, s ∈ resolutions r →
        Sum.inr s ∈ t.queries (foolMux r s b) := by
      intro r s b hs
      apply mem_queries_of_eval_update_ne t (foolMux r s b) (Sum.inr s) .false
      rw [ht, ht]
      have hupd_f : hfExt (muxFun n) (Function.update (foolMux r s b) (Sum.inr s) .false) =
          .false := by
        rw [hfExt_eq_false_iff]
        intro y hy
        rw [mem_resolutions_iff] at hy
        have hdata : Function.update (foolMux r s b) (Sum.inr s) .false
            (Sum.inr fun j => y (Sum.inl j)) = .false := by
          by_cases hws : (fun j => y (Sum.inl j)) = s
          · rw [hws, Function.update_self]
          · rw [Function.update_of_ne (by intro h; exact hws (Sum.inr.inj h))]
            simp [foolMux, hws]
        exact hy (Sum.inr fun j => y (Sum.inl j)) false hdata
      rw [hupd_f]
      exact (hfool_ne_false r s b hs).symm
    have hinj_fool : Set.InjOn (fun p : (Fin n → Value) × BitString n × Bool =>
        t.path (foolMux p.1 p.2.1 p.2.2)) P := by
      intro ⟨r₁, s₁, b₁⟩ h₁ ⟨r₂, s₂, b₂⟩ h₂ hpath
      have hs₁ : s₁ ∈ resolutions r₁ := (Finset.mem_filter.mp h₁).2
      have hr : r₁ = r₂ := funext fun i =>
        eq_of_mem_queries_of_path_eq t hpath (hsel_mem r₁ s₁ b₁ hs₁ i)
      have hval := eq_of_mem_queries_of_path_eq t hpath (hdata_mem r₁ s₁ b₁ hs₁)
      dsimp only [foolMux] at hval
      simp only [ite_true] at hval
      have hs : s₁ = s₂ := by
        by_contra hne
        simp only [hne, ite_false] at hval
        cases b₁ <;> simp at hval
      subst hs
      simp only [ite_true] at hval
      have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> first | rfl | exact absurd hval (by decide)
      exact Prod.ext hr (Prod.ext rfl hb)
    have hScard : S.card = P.card := by
      refine Finset.card_image_of_injOn fun p₁ h₁ p₂ h₂ hfeq =>
        hinj_fool h₁ h₂ (congrArg t.path hfeq)
    have hinjS : Set.InjOn t.path S := by
      intro x₁ hx₁ x₂ hx₂ hpath
      obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hx₂
      rw [hinj_fool hp₁ hp₂ hpath]
    calc
      2 * 4 ^ n = P.card := hPcard.symm
      _ = S.card := hScard.symm
      _ ≤ t.leafCount := t.card_le_leafCount_of_injOn_path hinjS
  · -- Upper bound `treeSizeU (muxFun n) ≤ 4^(n + 1) - 3^n`:
    -- query all `n` selectors via `graftSel`, then scan `R(r).toList` via `scanMuxData`.
    let dataScan : (Fin n → Value) → TernaryTree (MuxIdx n) Value := fun r =>
      scanMuxData (Finset.univ.filter fun s : BitString n => s ∈ resolutions r).toList none
    let T := graftSel n le_rfl dataScan (fun _ => .false)
    have hcomp : T.Computes (hfExt (muxFun n)) := fun x => by
      dsimp only [T]
      rw [eval_graftSel]
      have hreq : (fun i : Fin n => if i.1 < n then x (Sum.inl i) else .false) =
          fun i => x (Sum.inl i) := funext fun i => by simp [i.isLt]
      rw [hreq]
      dsimp only [dataScan]
      set R : Finset (BitString n) :=
        Finset.univ.filter fun s => s ∈ resolutions (fun i => x (Sum.inl i))
      have hRne : R.toList ≠ [] := by
        intro h
        have hemp : R = ∅ := Finset.toList_eq_nil.mp h
        have hmem : resolveWith false (fun i => x (Sum.inl i)) ∈ R :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, resolveWith_mem_resolutions false _⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty _ hmem
      rw [eval_scanMuxData_none hRne]
      rw [hfExt_muxFun_eq_combineU]
      simp only [Finset.mem_toList]
      have hall_f : (∀ w ∈ R, x (Sum.inr w) = .false) ↔
          ¬∃ s ∈ resolutions (fun i => x (Sum.inl i)), x (Sum.inr s) ≠ .false := by
        simp [R]
      have hall_t : (∀ w ∈ R, x (Sum.inr w) = .true) ↔
          ¬∃ s ∈ resolutions (fun i => x (Sum.inl i)), x (Sum.inr s) ≠ .true := by
        simp [R]
      by_cases hT : ∃ s ∈ resolutions (fun i => x (Sum.inl i)), x (Sum.inr s) ≠ .false <;>
        by_cases hF : ∃ s ∈ resolutions (fun i => x (Sum.inl i)), x (Sum.inr s) ≠ .true
      · have hnf : ¬∀ w ∈ R, x (Sum.inr w) = .false := fun h => hall_f.mp h hT
        have hnt : ¬∀ w ∈ R, x (Sum.inr w) = .true := fun h => hall_t.mp h hF
        simp [hT, hF, hnf, hnt]
      · have hnf : ¬∀ w ∈ R, x (Sum.inr w) = .false := fun h => hall_f.mp h hT
        have ht' : ∀ w ∈ R, x (Sum.inr w) = .true := hall_t.mpr hF
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnf), ite_eq_left_of_eq_true _ _ (eq_true ht')]
        simp [hT, hF]
      · have hf' : ∀ w ∈ R, x (Sum.inr w) = .false := hall_f.mpr hT
        rw [ite_eq_left_of_eq_true _ _ (eq_true hf')]
        simp [hT, hF]
      · exfalso
        let s := resolveWith false (fun i => x (Sum.inl i))
        have hs : s ∈ resolutions (fun i => x (Sum.inl i)) := resolveWith_mem_resolutions false _
        have h1 : x (Sum.inr s) = .false := by
          by_contra hne; exact hT ⟨s, hs, hne⟩
        have h2 : x (Sum.inr s) = .true := by
          by_contra hne; exact hF ⟨s, hs, hne⟩
        rw [h1] at h2; exact absurd h2 (by decide)
    have hleaf : T.leafCount = 4 ^ (n + 1) - 3 ^ n := by
      dsimp only [T]
      rw [leafCount_graftSel]
      have hterm : ∀ r : Fin n → Value,
          (dataScan fun i => if h : i.1 < n then r ⟨i.1, h⟩ else .false).leafCount =
            4 * 2 ^ numUnknown r - 1 := fun r => by
        have hreq : (fun i : Fin n => if h : i.1 < n then r ⟨i.1, h⟩ else .false) = r :=
          funext fun i => by simp [i.isLt]
        rw [hreq]
        dsimp only [dataScan]
        have hne : (Finset.univ.filter fun s : BitString n => s ∈ resolutions r).toList ≠ [] := by
          intro h
          have hemp := Finset.toList_eq_nil.mp h
          have hmem : resolveWith false r ∈
              Finset.univ.filter fun s : BitString n => s ∈ resolutions r :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, resolveWith_mem_resolutions false r⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty _ hmem
        rw [leafCount_scanMuxData_none hne, Finset.length_toList, card_resolutions_eq_two_pow]
      simp_rw [hterm]
      have hle : ∀ r : Fin n → Value, 1 ≤ 4 * 2 ^ numUnknown r := fun r => by
        have := Nat.one_le_two_pow (n := numUnknown r); omega
      have hadd : (∑ r : Fin n → Value, (4 * 2 ^ numUnknown r - 1)) +
          ∑ _ : Fin n → Value, 1 = ∑ r : Fin n → Value, 4 * 2 ^ numUnknown r := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => Nat.sub_add_cancel (hle r)
      have hcard3 : ∑ _ : Fin n → Value, 1 = 3 ^ n := by
        have h3 : Fintype.card Value = 3 := by decide
        simp [h3]
      rw [hcard3, ← Finset.mul_sum, sum_two_pow_numUnknown, ← Nat.pow_succ'] at hadd
      omega
    exact (treeSizeU_le_leafCount hcomp).trans hleaf.le

end

end Papers.lipics_mfcs_2025_17
