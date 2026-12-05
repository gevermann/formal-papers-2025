module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Stefan Szeider, Tianwei
   Zhang, "Compilation and Fast Model Counting beyond CNF", arXiv:2502.00434,
   https://arxiv.org/abs/2502.00434, DOI: https://doi.org/10.24963/ijcai.2024/367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00434.VtreeExtractCore

/-!
# Vtree Extraction and Width-2 Tree Decompositions (`\label{lemma:stepOne}`)

Formalization of Lemma `\label{lemma:stepOne}` from Section 4.2 of
Alexis de Colnet, Stefan Szeider, and Tianwei Zhang,
*Compilation and Fast Model Counting beyond CNF*
(`arXiv:2502.00434`, `main.tex`):

Given a finite constraint system `F : ConstraintSystem V I` whose constraints all have nonempty
scopes and a finite width-`≤ k` tree decomposition of `F.incidenceGraph`, we construct a finite
tree `T` on `Fin N`, a width-`≤ k` tree decomposition `(T, b)` of `F.incidenceGraph`, and for each
constraint `c : I`, a valid vtree `τ c` over `(F.scope c : Set V)` together with a width-`≤ 1`
(bag size `≤ 2`, sharpening the paper's bound of `3`) tree decomposition `(T, bc c)` of
`(τ c).toGraph` such that:
1. If `.inr c ∉ b t`, then `bc c t = ∅`;
2. Every leaf position `q ∈ bc c t` labeled by `v` satisfies `.inl v ∈ b t`.

## Main declarations

- `Papers.«arxiv-2502.00434».exists_vtrees_and_td_of_td`

## Source correspondence

Corresponds to `main.tex` §4.2 (`\label{lemma:stepOne}`).

## Formalization notes

- In `\label{lemma:stepOne}` (lines 699–724), keeping leaf variables out of bypassed internal bags
  ensures that every leaf variable appearing in `b_c(t)` also belongs to `b(t)`, with bag size at
  most `2` (treewidth at most `1`, sharpening the paper's bound of `3`).
-/

public section

namespace Papers.arxiv_2502_00434

section StepOne

/-- Node type obtained from a nice tree decomposition on `Fin n` by replacing each node `t`
carrying `len t` attached `(c, v)` witness leaves with a binary comb of `len t + 1` spine nodes
`spine t 0, ..., spine t (len t)` and `len t` leaves `leaf t 0, ..., leaf t (len t - 1)`. -/
private inductive CombNode {n : ℕ} (len : Fin n → ℕ) where
  | spine (t : Fin n) (j : Fin (len t + 1))
  | leaf (t : Fin n) (j : Fin (len t))
deriving DecidableEq

private def combNodeEquiv {n : ℕ} (len : Fin n → ℕ) :
    CombNode len ≃ (Σ t : Fin n, Fin (len t + 1)) ⊕ (Σ t : Fin n, Fin (len t)) where
  toFun
    | .spine t j => .inl ⟨t, j⟩
    | .leaf t j => .inr ⟨t, j⟩
  invFun
    | .inl ⟨t, j⟩ => .spine t j
    | .inr ⟨t, j⟩ => .leaf t j
  left_inv u := by cases u <;> rfl
  right_inv u := by rcases u with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

private instance instFintypeCombNode {n : ℕ} (len : Fin n → ℕ) : Fintype (CombNode len) :=
  Fintype.ofEquiv _ (combNodeEquiv len).symm

private def combNodeBase {n : ℕ} {len : Fin n → ℕ} : CombNode len → Fin n
  | .spine t _ => t
  | .leaf t _ => t

private lemma combNode_spine_inj {n : ℕ} {len : Fin n → ℕ} {t₁ t₂ : Fin n}
    {j₁ : Fin (len t₁ + 1)} {j₂ : Fin (len t₂ + 1)}
    (h : CombNode.spine (len := len) t₁ j₁ = CombNode.spine t₂ j₂) :
    t₁ = t₂ ∧ j₁.val = j₂.val := by
  injection h with ht hj
  subst ht
  exact ⟨rfl, congrArg Fin.val (eq_of_heq hj)⟩

private noncomputable def buildCombSetup {V I : Type*} {n : ℕ} {F : ConstraintSystem V I}
    {T₁ : SimpleGraph (Fin n)} {X₁ : Fin n → Set (V ⊕ I)} {r₁ : Fin n}
    (hnice : IsNiceTreeDecomposition F.incidenceGraph T₁ X₁ r₁)
    (len : Fin n → ℕ) : BinRootedSetup (CombNode len) := by
  classical
  let hT₁ : T₁.IsTree := hnice.isTree
  let maxLen : ℕ := Finset.univ.sup len
  let stride : ℕ := maxLen + 2
  have hlen_le : ∀ t, len t ≤ maxLen := fun t ↦ Finset.le_sup (Finset.mem_univ t)
  let cList₁ : Fin n → List (Fin n) := fun t ↦ (hT₁.childrenFinset r₁ t).toList
  have hcList₁_len : ∀ t, (cList₁ t).length ≤ 2 := by
    intro t; rw [Finset.length_toList]
    rcases hnice.node_cases t with hb | ⟨c, hc, _⟩ | ⟨c, hc, _⟩ | ⟨c₁, c₂, _, hc, _⟩
    · have : hT₁.childrenFinset r₁ t = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
          hb.2.1 x ((hT₁.mem_childrenFinset_iff).mp hx)
      simp [this]
    · have : hT₁.childrenFinset r₁ t = {c} := by ext x; simp [hT₁.mem_childrenFinset_iff, hc]
      simp [this]
    · have : hT₁.childrenFinset r₁ t = {c} := by ext x; simp [hT₁.mem_childrenFinset_iff, hc]
      simp [this]
    · have : hT₁.childrenFinset r₁ t = {c₁, c₂} := by ext x; simp [hT₁.mem_childrenFinset_iff, hc]
      rw [this]; exact (Finset.card_insert_le _ _).trans (by simp)
  let rootB : CombNode len := .spine r₁ ⟨0, Nat.zero_lt_succ _⟩
  let parB : CombNode len → CombNode len
    | .spine t ⟨0, _⟩ =>
      if t = r₁ then rootB
      else let p := hT₁.treeParent r₁ t; .spine p ⟨len p, Nat.lt_succ_self _⟩
    | .spine t ⟨j + 1, _⟩ => .spine t ⟨j, by omega⟩
    | .leaf t ⟨j, _⟩ => .spine t ⟨j, by omega⟩
  let rankB : CombNode len → ℕ
    | .spine t j => stride * T₁.vertexLength r₁ t + j.1
    | .leaf t j => stride * T₁.vertexLength r₁ t + j.1 + 1
  let maxDepth : ℕ := Finset.univ.sup fun t ↦ T₁.vertexLength r₁ t
  have hrank_le : ∀ u : CombNode len, rankB u ≤ stride * maxDepth + stride := by
    rintro (⟨t, j⟩ | ⟨t, j⟩)
    · have hd : stride * T₁.vertexLength r₁ t ≤ stride * maxDepth :=
        Nat.mul_le_mul_left stride (Finset.le_sup (Finset.mem_univ t))
      have hj : j.1 ≤ len t := Nat.lt_succ_iff.mp j.isLt
      have hl : len t ≤ maxLen := hlen_le t
      have hst : maxLen + 2 = stride := by rfl
      dsimp only [rankB]; omega
    · have hd : stride * T₁.vertexLength r₁ t ≤ stride * maxDepth :=
        Nat.mul_le_mul_left stride (Finset.le_sup (Finset.mem_univ t))
      have hj : j.1 < len t := j.isLt
      have hl : len t ≤ maxLen := hlen_le t
      have hst : maxLen + 2 = stride := by rfl
      dsimp only [rankB]; omega
  have hrank_par : ∀ u : CombNode len, u ≠ rootB → rankB (parB u) < rankB u := by
    rintro (⟨t, ⟨j, hj⟩⟩ | ⟨t, ⟨j, hj⟩⟩) hne
    · cases j with
      | zero =>
        have htr : t ≠ r₁ := fun h ↦ hne (by subst h; rfl)
        dsimp only [parB]; simp only [htr, ↓reduceIte, rankB]
        have hdp := hT₁.vertexLength_treeParent_add_one htr
        have hl := hlen_le (hT₁.treeParent r₁ t)
        have hmul : stride * (T₁.vertexLength r₁ (hT₁.treeParent r₁ t) + 1) =
            stride * T₁.vertexLength r₁ (hT₁.treeParent r₁ t) + stride := Nat.mul_succ _ _
        have hst : maxLen + 2 = stride := by rfl
        rw [← hdp, hmul]; omega
      | succ j => dsimp [parB, rankB]; omega
    · dsimp [parB, rankB]; omega
  let childListB : CombNode len → List (CombNode len)
    | .leaf _ _ => []
    | .spine t ⟨j, hj⟩ =>
      if h : j < len t then [.spine t ⟨j + 1, by omega⟩, .leaf t ⟨j, h⟩]
      else (cList₁ t).map fun c ↦ .spine c ⟨0, Nat.zero_lt_succ _⟩
  exact
    { root := rootB
      par := parB
      rank := rankB
      maxRank := stride * maxDepth + stride
      rank_le := hrank_le
      rank_par_lt := hrank_par
      childList := childListB
      childList_nodup := by
        rintro (⟨t, ⟨j, hj⟩⟩ | ⟨t, j⟩)
        · dsimp only [childListB]
          split_ifs with h
          · simp
          · exact (Finset.nodup_toList _).map fun a b hab ↦ (combNode_spine_inj hab).1
        · simp [childListB]
      childList_len_le := by
        rintro (⟨t, ⟨j, hj⟩⟩ | ⟨t, j⟩)
        · dsimp only [childListB]
          split_ifs with h
          · simp
          · rw [List.length_map]; exact hcList₁_len t
        · simp [childListB]
      mem_childList_iff := by
        rintro (⟨t, ⟨j, hj⟩⟩ | ⟨t, j⟩) v
        · dsimp only [childListB]
          split_ifs with h
          · simp only [List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro (rfl | rfl)
              · exact ⟨fun h0 ↦ by have := (combNode_spine_inj h0).2; dsimp at this; omega, rfl⟩
              · exact ⟨fun h0 ↦ (by dsimp [rootB] at h0; cases h0), rfl⟩
            · rcases v with ⟨tv, ⟨jv, hjv⟩⟩ | ⟨tv, ⟨jv, hjv⟩⟩
              · cases jv with
                | zero =>
                  rintro ⟨hvr, hpar⟩
                  have htvr : tv ≠ r₁ := fun h0 ↦ hvr (by subst h0; rfl)
                  dsimp only [parB] at hpar; simp only [htvr, ↓reduceIte] at hpar
                  obtain ⟨et, ej⟩ := combNode_spine_inj hpar; subst et; dsimp at ej; omega
                | succ jv =>
                  rintro ⟨_, hpar⟩; dsimp [parB] at hpar
                  obtain ⟨et, ej⟩ := combNode_spine_inj hpar; subst et; dsimp at ej; subst ej
                  exact .inl rfl
              · rintro ⟨_, hpar⟩; dsimp [parB] at hpar
                obtain ⟨et, ej⟩ := combNode_spine_inj hpar; subst et; dsimp at ej; subst ej
                exact .inr rfl
          · have hjeq : j = len t := by omega
            subst hjeq
            simp only [List.mem_map, cList₁, Finset.mem_toList, hT₁.mem_childrenFinset_iff]
            constructor
            · rintro ⟨c, hch, rfl⟩
              have hcr : c ≠ r₁ := hch.ne_root
              refine ⟨fun h0 ↦ hcr (combNode_spine_inj h0).1, ?_⟩
              dsimp only [parB]; simp only [hcr, ↓reduceIte]
              have hp : hT₁.treeParent r₁ c = t := (hT₁.treeParent_eq_iff hcr).mpr hch
              subst hp; rfl
            · rcases v with ⟨tv, ⟨jv, hjv⟩⟩ | ⟨tv, ⟨jv, hjv⟩⟩
              · cases jv with
                | zero =>
                  rintro ⟨hvr, hpar⟩
                  have htvr : tv ≠ r₁ := fun h0 ↦ hvr (by subst h0; rfl)
                  dsimp only [parB] at hpar; simp only [htvr, ↓reduceIte] at hpar
                  obtain ⟨et, _⟩ := combNode_spine_inj hpar
                  exact ⟨tv, (hT₁.treeParent_eq_iff htvr).mp et, rfl⟩
                | succ jv =>
                  rintro ⟨_, hpar⟩; dsimp [parB] at hpar
                  obtain ⟨et, ej⟩ := combNode_spine_inj hpar; subst et; dsimp at ej; omega
              · rintro ⟨_, hpar⟩; dsimp [parB] at hpar
                obtain ⟨et, ej⟩ := combNode_spine_inj hpar; subst et; dsimp at ej; omega
        · simp only [childListB, List.not_mem_nil, false_iff, not_and]
          intro hvr hpar
          rcases v with ⟨tv, ⟨jv, hjv⟩⟩ | ⟨tv, ⟨jv, hjv⟩⟩
          · cases jv with
            | zero =>
              have htvr : tv ≠ r₁ := fun h0 ↦ hvr (by subst h0; rfl)
              dsimp only [parB] at hpar; simp only [htvr, ↓reduceIte] at hpar; cases hpar
            | succ jv => dsimp [parB] at hpar; cases hpar
          · dsimp [parB] at hpar; cases hpar }

private lemma buildCombSetup_TD {V I : Type*} {n : ℕ} {F : ConstraintSystem V I}
    {T₁ : SimpleGraph (Fin n)} {X₁ : Fin n → Set (V ⊕ I)} {r₁ : Fin n} {k : ℕ}
    (hnice : IsNiceTreeDecomposition F.incidenceGraph T₁ X₁ r₁)
    (hTD₁ : F.incidenceGraph.IsTreeDecompositionOfWidthLe T₁ X₁ k)
    (len : Fin n → ℕ) :
    F.incidenceGraph.IsTreeDecompositionOfWidthLe
      (buildCombSetup hnice len).tree (fun u ↦ X₁ (combNodeBase u)) k := by
  let B := buildCombSetup hnice len
  let hT₁ : T₁.IsTree := hnice.isTree
  let XB : CombNode len → Set (V ⊕ I) := fun u ↦ X₁ (combNodeBase u)
  refine ⟨⟨B.isTree, ?_, ?_, ?_⟩, fun u ↦ hTD₁.2 (combNodeBase u)⟩
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨t, ht⟩ := hTD₁.1.exists_mem_of_vertex x
    exact ⟨.spine t ⟨0, Nat.zero_lt_succ _⟩, ht⟩
  · intro x y hadj
    obtain ⟨t, hx, hy⟩ := hTD₁.1.exists_bag_of_adj hadj
    exact ⟨.spine t ⟨0, Nat.zero_lt_succ _⟩, hx, hy⟩
  · intro x
    let Fx := {u : CombNode len | x ∈ XB u}
    have to_zero : ∀ (u : CombNode len) (hu : x ∈ XB u),
        (B.tree.induce Fx).Reachable ⟨.spine (combNodeBase u) ⟨0, Nat.zero_lt_succ _⟩, hu⟩
          ⟨u, hu⟩ := by
      have spine_reach : ∀ (t : Fin n) (ht : x ∈ X₁ t) (j : ℕ) (hj : j < len t + 1),
          (B.tree.induce Fx).Reachable ⟨.spine t ⟨0, Nat.zero_lt_succ _⟩, ht⟩
            ⟨.spine t ⟨j, hj⟩, ht⟩ := by
        intro t ht j
        induction j with
        | zero => intro _; exact .refl _
        | succ j ih =>
          intro hj
          have hpar : B.par (.spine t ⟨j + 1, hj⟩) = .spine t ⟨j, by omega⟩ := by rfl
          have hne : (.spine t ⟨j + 1, hj⟩ : CombNode len) ≠ B.root := fun h ↦ by
            have := (combNode_spine_inj h).2; dsimp at this; omega
          have hadj : (B.tree.induce Fx).Adj ⟨.spine t ⟨j, by omega⟩, ht⟩
              ⟨.spine t ⟨j + 1, hj⟩, ht⟩ := Or.inr ⟨hne, hpar⟩
          exact (ih (by omega)).trans hadj.reachable
      rintro (⟨t, ⟨j, hj⟩⟩ | ⟨t, ⟨j, hj⟩⟩) hu
      · exact spine_reach t hu j hj
      · have hadj : (B.tree.induce Fx).Adj ⟨.spine t ⟨j, by omega⟩, hu⟩
            ⟨.leaf t ⟨j, hj⟩, hu⟩ := Or.inr ⟨fun h ↦ (by cases h), rfl⟩
        exact (spine_reach t hu j (by omega)).trans hadj.reachable
    have step_T₁ : ∀ {t₁ t₂ : Fin n} (h₁ : x ∈ X₁ t₁) (h₂ : x ∈ X₁ t₂), T₁.Adj t₁ t₂ →
        (B.tree.induce Fx).Reachable ⟨.spine t₁ ⟨0, Nat.zero_lt_succ _⟩, h₁⟩
          ⟨.spine t₂ ⟨0, Nat.zero_lt_succ _⟩, h₂⟩ := by
      intro t₁ t₂ h₁ h₂ hadj
      rcases (hT₁.adj_iff_isChild_or_isChild (o := r₁)).mp hadj with hch | hch
      · have ht₂r : t₂ ≠ r₁ := hch.ne_root
        have hpar : B.par (.spine t₂ ⟨0, Nat.zero_lt_succ _⟩) =
            .spine t₁ ⟨len t₁, Nat.lt_succ_self _⟩ := by
          dsimp only [B, buildCombSetup]; simp only [ht₂r, ↓reduceIte]
          have hp : hT₁.treeParent r₁ t₂ = t₁ := (hT₁.treeParent_eq_iff ht₂r).mpr hch
          subst hp; rfl
        have hedge : (B.tree.induce Fx).Adj ⟨.spine t₁ ⟨len t₁, Nat.lt_succ_self _⟩, h₁⟩
            ⟨.spine t₂ ⟨0, Nat.zero_lt_succ _⟩, h₂⟩ :=
          Or.inr ⟨fun h ↦ ht₂r (combNode_spine_inj h).1, hpar⟩
        exact (to_zero (.spine t₁ ⟨len t₁, Nat.lt_succ_self _⟩) h₁).trans hedge.reachable
      · have ht₁r : t₁ ≠ r₁ := hch.ne_root
        have hpar : B.par (.spine t₁ ⟨0, Nat.zero_lt_succ _⟩) =
            .spine t₂ ⟨len t₂, Nat.lt_succ_self _⟩ := by
          dsimp only [B, buildCombSetup]; simp only [ht₁r, ↓reduceIte]
          have hp : hT₁.treeParent r₁ t₁ = t₂ := (hT₁.treeParent_eq_iff ht₁r).mpr hch
          subst hp; rfl
        have hedge : (B.tree.induce Fx).Adj ⟨.spine t₁ ⟨0, Nat.zero_lt_succ _⟩, h₁⟩
            ⟨.spine t₂ ⟨len t₂, Nat.lt_succ_self _⟩, h₂⟩ :=
          Or.inl ⟨fun h ↦ ht₁r (combNode_spine_inj h).1, hpar⟩
        exact hedge.reachable.trans (to_zero (.spine t₂ ⟨len t₂, Nat.lt_succ_self _⟩) h₂).symm
    have lift_walk : ∀ {a b : {t : Fin n | x ∈ X₁ t}}
        (p : (T₁.induce {t : Fin n | x ∈ X₁ t}).Walk a b),
        (B.tree.induce Fx).Reachable ⟨.spine a.1 ⟨0, Nat.zero_lt_succ _⟩, a.2⟩
          ⟨.spine b.1 ⟨0, Nat.zero_lt_succ _⟩, b.2⟩ := by
      intro a b p
      induction p with
      | nil => exact .refl _
      | @cons a₁ b₁ _ hadj _ ih => exact (step_T₁ a₁.2 b₁.2 hadj).trans ih
    rintro ⟨u, hu⟩ ⟨w, hw⟩
    obtain ⟨p⟩ := hTD₁.1.preconnected_fiber x ⟨combNodeBase u, hu⟩ ⟨combNodeBase w, hw⟩
    exact (to_zero u hu).symm.trans ((lift_walk p).trans (to_zero w hw))

private lemma reindexTD {α β U : Type*} {G : SimpleGraph U} {T : SimpleGraph α}
    {Y : α → Set U} {w : ℕ} (e : α ≃ β)
    (hY : G.IsTreeDecompositionOfWidthLe T Y w) :
    G.IsTreeDecompositionOfWidthLe (T.map e.toEmbedding) (fun i ↦ Y (e.symm i)) w := by
  have hT_iso : T ≃g T.map e.toEmbedding := SimpleGraph.Iso.map e T
  refine ⟨⟨hT_iso.isTree_iff.mp hY.1.isTree, ?_, ?_, ?_⟩, fun i ↦ hY.2 (e.symm i)⟩
  · ext u; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨z, hz⟩ := hY.1.exists_mem_of_vertex u; exact ⟨e z, by simpa using hz⟩
  · intro u v hadj
    obtain ⟨z, hu, hv⟩ := hY.1.exists_bag_of_adj hadj
    exact ⟨e z, by simpa using hu, by simpa using hv⟩
  · intro u ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩
    obtain ⟨p⟩ := hY.1.preconnected_fiber u ⟨e.symm i₁, hi₁⟩ ⟨e.symm i₂, hi₂⟩
    let φ : T.induce {z | u ∈ Y z} →g (T.map e.toEmbedding).induce {i | u ∈ Y (e.symm i)} :=
      { toFun := fun z ↦ ⟨e z.1, by simp only [Set.mem_ofPred_eq, e.symm_apply_apply]; exact z.2⟩
        map_rel' := fun {a b} hadj ↦ ⟨e.injective.ne (Subtype.coe_ne_coe.mpr hadj.ne),
          a.1, b.1, hadj, rfl, rfl⟩ }
    have h1 : φ ⟨e.symm i₁, hi₁⟩ = ⟨i₁, hi₁⟩ := Subtype.ext (e.apply_symm_apply i₁)
    have h2 : φ ⟨e.symm i₂, hi₂⟩ = ⟨i₂, hi₂⟩ := Subtype.ext (e.apply_symm_apply i₂)
    rw [← h1, ← h2]; exact ⟨p.map φ⟩

/-- **Lemma `\label{lemma:stepOne}`**: Given a finite constraint system `F : ConstraintSystem V I`
whose constraints all have nonempty scopes and a finite width-`≤ k` tree decomposition of
`F.incidenceGraph`, there exist a finite tree `T` on `Fin N`, a width-`≤ k` tree decomposition
`(T, b)` of `F.incidenceGraph`, and for each `c : I`:
- a valid vtree `τ c` over `(F.scope c : Set V)` (`(τ c).IsOver (F.scope c : Set V)`),
- a width-`≤ 1` (bag size `≤ 2`, hence width `≤ 2` / bag size `≤ 3`) tree decomposition `(T, bc c)`
  of `(τ c).toGraph`
such that for all `t : Fin N`:
1. if `.inr c ∉ b t`, then `bc c t = ∅`;
2. for every position `q ∈ bc c t` addressing a leaf variable `v`, we have `.inl v ∈ b t`. -/
theorem exists_vtrees_and_td_of_td {V I I₀ : Type*} [Finite V] [Finite I] [Finite I₀]
    (F : ConstraintSystem V I) (hne : ∀ c : I, (F.scope c).Nonempty)
    {T₀ : SimpleGraph I₀} {b₀ : I₀ → Set (V ⊕ I)} {k : ℕ}
    (hTD₀ : F.incidenceGraph.IsTreeDecompositionOfWidthLe T₀ b₀ k) :
    ∃ (N : ℕ) (T : SimpleGraph (Fin N)) (b : Fin N → Set (V ⊕ I))
      (τ : I → Vtree V)
      (bc : (c : I) → Fin N → Set {p : List Bool // p ∈ (τ c).ValidPos}),
      F.incidenceGraph.IsTreeDecompositionOfWidthLe T b k ∧
      (∀ c : I, (τ c).IsOver (F.scope c : Set V)) ∧
      (∀ c : I, (τ c).toGraph.IsTreeDecompositionOfWidthLe T (bc c) 1) ∧
      (∀ (c : I) (t : Fin N), Sum.inr c ∉ b t → bc c t = ∅) ∧
      (∀ (c : I) (t : Fin N) (q : {p : List Bool // p ∈ (τ c).ValidPos}) (v : V),
        q ∈ bc c t → (τ c).subtreeAt q.1 = some (.leaf v) → Sum.inl v ∈ b t) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨n, T₁, X₁, r₁, hnice, hTD₁⟩ := exists_isNice_of_isTreeDecompositionOfWidthLe hTD₀
  have hex_wit : ∀ (c : I) (v : V), v ∈ F.scope c →
      ∃ t : Fin n, Sum.inl v ∈ X₁ t ∧ Sum.inr c ∈ X₁ t := fun c v hv ↦
    hTD₁.1.exists_bag_of_adj ((F.incidenceGraph_adj_inl_inr v c).mpr hv)
  let witOf : (c : I) → (v : V) → v ∈ F.scope c → Fin n :=
    fun c v hv ↦ Classical.choose (hex_wit c v hv)
  have hwit_v : ∀ c v hv, Sum.inl v ∈ X₁ (witOf c v hv) :=
    fun c v hv ↦ (Classical.choose_spec (hex_wit c v hv)).1
  have hwit_c : ∀ c v hv, Sum.inr c ∈ X₁ (witOf c v hv) :=
    fun c v hv ↦ (Classical.choose_spec (hex_wit c v hv)).2
  let allPairs : Finset (I × V) := Finset.univ.filter fun p ↦ p.2 ∈ F.scope p.1
  let attachList : Fin n → List (I × V) := fun t ↦
    (allPairs.filter fun p ↦
      if hv : p.2 ∈ F.scope p.1 then witOf p.1 p.2 hv = t else False).toList
  have hattach_nodup : ∀ t, (attachList t).Nodup := fun t ↦ Finset.nodup_toList _
  have hmem_attach : ∀ t c v, (c, v) ∈ attachList t ↔
      ∃ hv : v ∈ F.scope c, witOf c v hv = t := by
    intro t c v
    simp only [attachList, allPairs, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨hv, h⟩ ↦ ⟨hv, by simp only [hv, ↓reduceDIte] at h; exact h⟩,
      fun ⟨hv, h⟩ ↦ ⟨hv, by simp only [hv, ↓reduceDIte, h]⟩⟩
  let len : Fin n → ℕ := fun t ↦ (attachList t).length
  let B : BinRootedSetup (CombNode len) := buildCombSetup hnice len
  let XB : CombNode len → Set (V ⊕ I) := fun u ↦ X₁ (combNodeBase u)
  have hXB_TD : F.incidenceGraph.IsTreeDecompositionOfWidthLe B.tree XB k :=
    buildCombSetup_TD hnice hTD₁ len
  let leafLabel : I → CombNode len → Option V := fun c u ↦
    match u with
    | .spine _ _ => none
    | .leaf t j =>
      let p := (attachList t)[j]
      if p.1 = c then some p.2 else none
  have hleaf_only : ∀ c u v, leafLabel c u = some v → B.childList u = [] := by
    intro c u v h; cases u with | spine _ _ => cases h | leaf _ _ => rfl
  have hleaf_inj : ∀ c u₁ u₂ v, leafLabel c u₁ = some v → leafLabel c u₂ = some v → u₁ = u₂ := by
    intro c u₁ u₂ v h₁ h₂
    cases u₁ with
    | spine _ _ => cases h₁
    | leaf t₁ j₁ =>
      cases u₂ with
      | spine _ _ => cases h₂
      | leaf t₂ j₂ =>
        dsimp only [leafLabel] at h₁ h₂
        split_ifs at h₁ with hc₁
        split_ifs at h₂ with hc₂
        injection h₁ with hv₁; injection h₂ with hv₂
        have hp₁ : (attachList t₁)[j₁] = (c, v) := Prod.ext hc₁ hv₁
        have hp₂ : (attachList t₂)[j₂] = (c, v) := Prod.ext hc₂ hv₂
        obtain ⟨_, ht₁⟩ := (hmem_attach t₁ c v).mp (hp₁ ▸ List.getElem_mem j₁.isLt)
        obtain ⟨_, ht₂⟩ := (hmem_attach t₂ c v).mp (hp₂ ▸ List.getElem_mem j₂.isLt)
        have ht_eq : t₁ = t₂ := ht₁.symm.trans ht₂
        subst ht_eq
        have hj_eq : j₁ = j₂ := Fin.ext ((List.Nodup.getElem_inj_iff (hattach_nodup t₁)).mp
          (hp₁.trans hp₂.symm))
        subst hj_eq; rfl
  have hleaf_mem_iff : ∀ c u v, leafLabel c u = some v →
      v ∈ F.scope c ∧ Sum.inl v ∈ XB u ∧ Sum.inr c ∈ XB u := by
    intro c u v h
    cases u with
    | spine _ _ => cases h
    | leaf t j =>
      dsimp only [leafLabel] at h; split_ifs at h with hc; injection h with hv
      have hp : (attachList t)[j] = (c, v) := Prod.ext hc hv
      obtain ⟨hscope, rfl⟩ := (hmem_attach t c v).mp (hp ▸ List.getElem_mem j.isLt)
      exact ⟨hscope, hwit_v c v hscope, hwit_c c v hscope⟩
  have hroot_some : ∀ c : I, ∃ σ, B.extractVtree (leafLabel c) B.root = some σ := by
    intro c; obtain ⟨v, hv⟩ := hne c
    let t := witOf c v hv
    have hm : (c, v) ∈ attachList t := (hmem_attach t c v).mpr ⟨hv, rfl⟩
    let j : Fin (len t) := ⟨(attachList t).idxOf (c, v), List.idxOf_lt_length_of_mem hm⟩
    have hlab : leafLabel c (.leaf t j) = some v := by
      have hget : (attachList t)[j] = (c, v) := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm)
      dsimp only [leafLabel]; rw [hget]; simp
    have hspec := B.extractVtree_spec (leafLabel c) (hleaf_only c) (hleaf_inj c) B.root
    cases h : B.extractVtree (leafLabel c) B.root with
    | none => rw [h] at hspec; have := hspec (.leaf t j) (by simp); rw [hlab] at this; cases this
    | some σ => exact ⟨σ, rfl⟩
  let τ : I → Vtree V := fun c ↦ Classical.choose (hroot_some c)
  have hτ_root : ∀ c : I, B.extractVtree (leafLabel c) B.root = some (τ c) :=
    fun c ↦ Classical.choose_spec (hroot_some c)
  have hclean : ∀ c : I,
      ∃ bc : CombNode len → Set {p : List Bool // p ∈ (τ c).ValidPos},
        (τ c).toGraph.IsTreeDecompositionOfWidthLe B.tree bc 1 ∧
        (∀ u, Sum.inr c ∉ XB u → bc u = ∅) ∧
        (∀ u q v, q ∈ bc u → (τ c).subtreeAt q.1 = some (.leaf v) → Sum.inl v ∈ XB u) := by
    intro c
    obtain ⟨bc, hbc_td, hbc_empty, hbc_leaf⟩ :=
      B.cleanExtractTD (leafLabel c) (hτ_root c) (hleaf_only c) (hleaf_inj c)
        {u | Sum.inr c ∈ XB u} (hXB_TD.1.preconnected_fiber (.inr c))
        (fun u v h ↦ (hleaf_mem_iff c u v h).2.2)
    exact ⟨bc, hbc_td, hbc_empty,
      fun u q v hq hsub ↦ (hleaf_mem_iff c u v (hbc_leaf u q v hq hsub)).2.1⟩
  let bcComb : (c : I) → CombNode len → Set {p : List Bool // p ∈ (τ c).ValidPos} :=
    fun c ↦ Classical.choose (hclean c)
  have hbcComb_spec : ∀ c : I,
      (τ c).toGraph.IsTreeDecompositionOfWidthLe B.tree (bcComb c) 1 ∧
      (∀ u, Sum.inr c ∉ XB u → bcComb c u = ∅) ∧
      (∀ u q v, q ∈ bcComb c u → (τ c).subtreeAt q.1 = some (.leaf v) → Sum.inl v ∈ XB u) :=
    fun c ↦ Classical.choose_spec (hclean c)
  have hτ_over : ∀ c : I, (τ c).IsOver (F.scope c : Set V) := by
    intro c
    have hsp := B.extractVtree_spec (leafLabel c) (hleaf_only c) (hleaf_inj c) B.root
    rw [hτ_root c] at hsp
    refine ⟨hsp.1, ?_⟩
    ext v; rw [Vtree.mem_varSet_iff, hsp.2 v, Finset.mem_coe]
    constructor
    · rintro ⟨w, _, hwl⟩; exact (hleaf_mem_iff c w v hwl).1
    · intro hv
      let t := witOf c v hv
      have hm : (c, v) ∈ attachList t := (hmem_attach t c v).mpr ⟨hv, rfl⟩
      let j : Fin (len t) := ⟨(attachList t).idxOf (c, v), List.idxOf_lt_length_of_mem hm⟩
      refine ⟨.leaf t j, by simp, ?_⟩
      have hget : (attachList t)[j] = (c, v) := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm)
      dsimp only [leafLabel]; rw [hget]; simp
  let e : CombNode len ≃ Fin (Fintype.card (CombNode len)) := Fintype.equivFin (CombNode len)
  let N := Fintype.card (CombNode len)
  let T : SimpleGraph (Fin N) := B.tree.map e.toEmbedding
  let b : Fin N → Set (V ⊕ I) := fun i ↦ XB (e.symm i)
  let bc : (c : I) → Fin N → Set {p : List Bool // p ∈ (τ c).ValidPos} :=
    fun c i ↦ bcComb c (e.symm i)
  exact ⟨N, T, b, τ, bc, reindexTD e hXB_TD, hτ_over,
    fun c ↦ reindexTD e (hbcComb_spec c).1,
    fun c i hnc ↦ (hbcComb_spec c).2.1 (e.symm i) hnc,
    fun c i q v hq hsub ↦ (hbcComb_spec c).2.2 (e.symm i) q v hq hsub⟩

end StepOne

end Papers.arxiv_2502_00434
