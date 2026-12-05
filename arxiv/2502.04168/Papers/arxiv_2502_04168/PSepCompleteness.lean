module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carla Ferradini, Victor Gitton, V.
   Vilasini, "Cyclic quantum causal modelling with a graph separation theorem", arXiv:2502.04168
   (v1), https://arxiv.org/abs/2502.04168. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2502_04168.PSeparation
/-!
# Theorem 16 Completeness and the Quantum $p$-Separation Theorem

Formalizes the Completeness direction of Theorem 16 (`\label{theorem: psep_theorem}`,
`gencyclic.tex:1227-1240`) and combines it with Soundness (`PSeparation.lean`) into
`pSeparationTheorem`, together with a cyclic non-vacuity check on `xorCycleDigraph`, under
standard Lean axioms. Source discrepancies: Lemma 30's converse fails when $V_3 \neq \emptyset$ (see
`ClassicalPSeparation.lean` and `README.md#formalization-notes`), so Completeness is proved directly
by constructing a
functional causal model from a $p$-connected simple path in the teleportation graph of all
cycle-closing arcs.
-/
public section
namespace Papers.arxiv_2502_04168
open scoped BigOperators
open ProbabilityTheory Relation

section Helpers

private lemma not_walkIsBlockedBy_cons {W : Type*} {G : Digraph W} {Z : Set W} {a b c : W}
    {h : G.toSimpleGraphInclusive.Adj a b} {rest : G.toSimpleGraphInclusive.Walk b c}
    (hp : ¬ WalkIsBlockedBy G Z (.cons h rest)) : ¬ WalkIsBlockedBy G Z rest := by
  rintro ⟨k, hk, hblk⟩
  refine hp ⟨k + 1, by simpa using Nat.succ_lt_succ hk, ?_⟩
  simpa [SimpleGraph.Walk.getVert_cons_succ] using hblk

private lemma not_walkIsBlockedBy_head {W : Type*} {G : Digraph W} {Z : Set W} {a b c d : W}
    {h₁ : G.toSimpleGraphInclusive.Adj a b} {h₂ : G.toSimpleGraphInclusive.Adj b c}
    {rest : G.toSimpleGraphInclusive.Walk c d}
    (hp : ¬ WalkIsBlockedBy G Z (.cons h₁ (.cons h₂ rest))) :
    (G.Adj a b ∧ G.Adj c b → b ∈ G.ancestorSet Z) ∧ (¬ (G.Adj a b ∧ G.Adj c b) → b ∉ Z) := by
  have hk : 0 + 1 < (SimpleGraph.Walk.cons h₁ (.cons h₂ rest)).length := by simp
  have hv0 : (SimpleGraph.Walk.cons h₁ (.cons h₂ rest)).getVert 0 = a := rfl
  have hv1 : (SimpleGraph.Walk.cons h₁ (.cons h₂ rest)).getVert 1 = b := rfl
  have hv2 : (SimpleGraph.Walk.cons h₁ (.cons h₂ rest)).getVert 2 = c := by
    simp [SimpleGraph.Walk.getVert_cons_succ]
  refine ⟨fun ⟨hab, hcb⟩ ↦ by_contra fun hanc ↦ hp ⟨0, hk, .inl ?_⟩,
    fun hnon hbZ ↦ hp ⟨0, hk, .inr ?_⟩⟩
  · rw [hv0, hv1, hv2]; refine ⟨hab, hcb, ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨⟨w, hw, hwz⟩, hzZ⟩
    rw [Set.mem_singleton_iff] at hw; subst hw
    exact hanc ⟨z, hzZ, hwz⟩
  · rw [hv0, hv1, hv2]; exact ⟨hnon, hbZ⟩

private def cycleArcs {V : Type*} (D : Digraph V) : Set D.arcSet :=
  {e : D.arcSet | ReflTransGen D.Adj e.1.2 e.1.1}

private lemma isValidSplitSet_cycleArcs {V : Type*} (D : Digraph V) :
    IsValidSplitSet D (cycleArcs D) := by
  intro v hv
  cases hv with
  | single h => exact h.2 .refl
  | tail hvw hwv =>
    have htr : ∀ {x y : V}, TransGen (retainedDigraph D (cycleArcs D)).Adj x y →
        ReflTransGen D.Adj x y := by
      intro x y hxy; induction hxy with
      | single h => exact .single h.1
      | tail _ h ih => exact .tail ih h.1
    exact hwv.2 (htr hvw)

private def swGetVert {V : Type*} {D : Digraph V} :
    ∀ {u v : V}, Digraph.SignedWalk D u v → ℕ → V
  | u, _, .nil, _ => u
  | u, _, .consFwd _ _, 0 => u
  | _, _, .consFwd _ r, k + 1 => swGetVert r k
  | u, _, .consBwd _ _, 0 => u
  | _, _, .consBwd _ r, k + 1 => swGetVert r k

private def swIsFwd {V : Type*} {D : Digraph V} :
    ∀ {u v : V}, Digraph.SignedWalk D u v → ℕ → Bool
  | _, _, .nil, _ => false
  | _, _, .consFwd _ _, 0 => true
  | _, _, .consBwd _ _, 0 => false
  | _, _, .consFwd _ r, k + 1 => swIsFwd r k
  | _, _, .consBwd _ r, k + 1 => swIsFwd r k

private lemma swGetVert_zero {V : Type*} {D : Digraph V} {u v : V}
    (w : Digraph.SignedWalk D u v) : swGetVert w 0 = u := by
  cases w <;> rfl

private lemma swGetVert_length {V : Type*} {D : Digraph V} :
    ∀ {u v : V} (w : Digraph.SignedWalk D u v), swGetVert w w.length = v
  | _, _, .nil => rfl
  | _, _, .consFwd _ r => swGetVert_length r
  | _, _, .consBwd _ r => swGetVert_length r

private lemma swGetVert_mem_support {V : Type*} {D : Digraph V} :
    ∀ {u v : V} (w : Digraph.SignedWalk D u v) {k : ℕ}, k ≤ w.length →
      swGetVert w k ∈ w.support
  | _, _, .nil, _, _ => by simp [swGetVert]
  | _, _, .consFwd _ _, 0, _ => by simp [swGetVert]
  | _, _, .consFwd _ r, k + 1, hk => by
    rw [Digraph.SignedWalk.length_consFwd] at hk
    exact List.mem_cons_of_mem _ (swGetVert_mem_support r (Nat.le_of_succ_le_succ hk))
  | _, _, .consBwd _ _, 0, _ => by simp [swGetVert]
  | _, _, .consBwd _ r, k + 1, hk => by
    rw [Digraph.SignedWalk.length_consBwd] at hk
    exact List.mem_cons_of_mem _ (swGetVert_mem_support r (Nat.le_of_succ_le_succ hk))

private lemma swGetVert_injOn {V : Type*} {D : Digraph V} :
    ∀ {u v : V} (w : Digraph.SignedWalk D u v), w.support.Nodup →
      ∀ i ≤ w.length, ∀ j ≤ w.length, swGetVert w i = swGetVert w j → i = j
  | _, _, .nil, _, i, hi, j, hj, _ => by simp at hi hj; omega
  | _, _, .consFwd _ r, hnd, i, hi, j, hj, heq => by
    rw [Digraph.SignedWalk.support_consFwd, List.nodup_cons] at hnd
    rw [Digraph.SignedWalk.length_consFwd] at hi hj
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        dsimp only [swGetVert] at heq
        exfalso; exact hnd.1 (heq ▸ swGetVert_mem_support r (Nat.le_of_succ_le_succ hj))
    | succ i' =>
      cases j with
      | zero =>
        dsimp only [swGetVert] at heq
        exfalso; exact hnd.1 (heq.symm ▸ swGetVert_mem_support r (Nat.le_of_succ_le_succ hi))
      | succ j' =>
        exact congrArg Nat.succ (swGetVert_injOn r hnd.2 i' (Nat.le_of_succ_le_succ hi)
          j' (Nat.le_of_succ_le_succ hj) heq)
  | _, _, .consBwd _ r, hnd, i, hi, j, hj, heq => by
    rw [Digraph.SignedWalk.support_consBwd, List.nodup_cons] at hnd
    rw [Digraph.SignedWalk.length_consBwd] at hi hj
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        dsimp only [swGetVert] at heq
        exfalso; exact hnd.1 (heq ▸ swGetVert_mem_support r (Nat.le_of_succ_le_succ hj))
    | succ i' =>
      cases j with
      | zero =>
        dsimp only [swGetVert] at heq
        exfalso; exact hnd.1 (heq.symm ▸ swGetVert_mem_support r (Nat.le_of_succ_le_succ hi))
      | succ j' =>
        exact congrArg Nat.succ (swGetVert_injOn r hnd.2 i' (Nat.le_of_succ_le_succ hi)
          j' (Nat.le_of_succ_le_succ hj) heq)

private lemma swGetVert_adj_of_swIsFwd_true {V : Type*} {D : Digraph V} :
    ∀ {u v : V} (w : Digraph.SignedWalk D u v) {i : ℕ}, i < w.length → swIsFwd w i = true →
      D.Adj (swGetVert w i) (swGetVert w (i + 1))
  | _, _, .nil, _, hi, _ => (Nat.not_lt_zero _ hi).elim
  | _, _, .consFwd h r, 0, _, _ => by rwa [swGetVert, swGetVert, swGetVert_zero]
  | _, _, .consFwd _ r, i + 1, hi, hf =>
    swGetVert_adj_of_swIsFwd_true r (Nat.lt_of_succ_lt_succ hi) hf
  | _, _, .consBwd _ _, 0, _, hf => Bool.noConfusion hf
  | _, _, .consBwd _ r, i + 1, hi, hf =>
    swGetVert_adj_of_swIsFwd_true r (Nat.lt_of_succ_lt_succ hi) hf

private lemma swGetVert_adj_of_swIsFwd_false {V : Type*} {D : Digraph V} :
    ∀ {u v : V} (w : Digraph.SignedWalk D u v) {i : ℕ}, i < w.length → swIsFwd w i = false →
      D.Adj (swGetVert w (i + 1)) (swGetVert w i)
  | _, _, .nil, _, hi, _ => (Nat.not_lt_zero _ hi).elim
  | _, _, .consFwd _ _, 0, _, hf => Bool.noConfusion hf
  | _, _, .consFwd _ r, i + 1, hi, hf =>
    swGetVert_adj_of_swIsFwd_false r (Nat.lt_of_succ_lt_succ hi) hf
  | _, _, .consBwd h r, 0, _, _ => by rwa [swGetVert, swGetVert, swGetVert_zero]
  | _, _, .consBwd _ r, i + 1, hi, hf =>
    swGetVert_adj_of_swIsFwd_false r (Nat.lt_of_succ_lt_succ hi) hf

private def WalkStartsBwd {V : Type*} {D : Digraph V} :
    ∀ {u v : V}, Digraph.SignedWalk D u v → Prop
  | _, _, .consBwd _ _ => True
  | _, _, _ => False

private def IsTpActive {V : Type*} {D : Digraph V} {E_split : Set D.arcSet}
    (V₃ : Set V) (Z_tp : Set (TeleVertex E_split)) :
    ∀ {u v : V}, Digraph.SignedWalk D u v → Prop
  | u, _, .nil => u ∉ V₃
  | u, v, .consFwd _ .nil => u ∉ V₃ ∧ v ∉ V₃
  | u, _, .consFwd _ (.consFwd h₂ r) => u ∉ V₃ ∧ IsTpActive V₃ Z_tp (.consFwd h₂ r)
  | u, _, @Digraph.SignedWalk.consFwd _ _ _ m _ _ (.consBwd _ r) =>
      u ∉ V₃ ∧ TeleVertex.orig m ∈ (teleDigraph D E_split).ancestorSet Z_tp ∧ IsTpActive V₃ Z_tp r
  | u, _, .consBwd _ r => u ∉ V₃ ∧ IsTpActive V₃ Z_tp r

private def IsTpActiveDropStart {V : Type*} {D : Digraph V} {E_split : Set D.arcSet}
    (V₃ : Set V) (Z_tp : Set (TeleVertex E_split)) :
    ∀ {u v : V}, Digraph.SignedWalk D u v → Prop
  | _, _, .nil => True
  | _, v, .consFwd _ .nil => v ∉ V₃
  | _, _, .consFwd _ (.consFwd h₂ r) => IsTpActive V₃ Z_tp (.consFwd h₂ r)
  | _, _, @Digraph.SignedWalk.consFwd _ _ _ m _ _ (.consBwd _ r) =>
      TeleVertex.orig m ∈ (teleDigraph D E_split).ancestorSet Z_tp ∧ IsTpActive V₃ Z_tp r
  | _, _, .consBwd _ r => IsTpActive V₃ Z_tp r

private lemma isTpActive_iff_notMem_and_dropStart {V : Type*} {D : Digraph V}
    {E_split : Set D.arcSet} {V₃ : Set V} {Z_tp : Set (TeleVertex E_split)} :
    ∀ {u v : V} (w : Digraph.SignedWalk D u v),
      IsTpActive V₃ Z_tp w ↔ u ∉ V₃ ∧ IsTpActiveDropStart V₃ Z_tp w
  | _, _, .nil => by simp [IsTpActive, IsTpActiveDropStart]
  | _, _, .consFwd _ .nil => by simp [IsTpActive, IsTpActiveDropStart]
  | _, _, .consFwd _ (.consFwd _ _) => by simp [IsTpActive, IsTpActiveDropStart]
  | _, _, .consFwd _ (.consBwd _ _) => by simp [IsTpActive, IsTpActiveDropStart]
  | _, _, .consBwd _ _ => by simp [IsTpActive, IsTpActiveDropStart]

private lemma isTpActive_col_ancestor {V : Type*} {D : Digraph V} {E_split : Set D.arcSet}
    {V₃ : Set V} {Z_tp : Set (TeleVertex E_split)} :
    ∀ {u v : V} (w : Digraph.SignedWalk D u v), IsTpActive V₃ Z_tp w →
      ∀ i : ℕ, i + 1 < w.length → swIsFwd w i = true → swIsFwd w (i + 1) = false →
        TeleVertex.orig (swGetVert w (i + 1)) ∈ (teleDigraph D E_split).ancestorSet Z_tp
  | _, _, .nil, _, _, hi, _, _ => (Nat.not_lt_zero _ hi).elim
  | _, _, .consFwd _ .nil, _, _, hi, _, _ => by simp at hi
  | _, _, .consFwd _ (.consFwd h₂ r), hact, 0, _, _, hf2 => by simp [swIsFwd] at hf2
  | _, _, .consFwd _ (.consFwd h₂ r), hact, i + 1, hi, hf1, hf2 =>
    isTpActive_col_ancestor (.consFwd h₂ r) hact.2 i (Nat.lt_of_succ_lt_succ hi) hf1 hf2
  | _, _, .consFwd _ (.consBwd _ _), hact, 0, _, _, _ => by simpa [swGetVert] using hact.2.1
  | _, _, .consFwd _ (.consBwd _ r), hact, 1, _, hf1, _ => by simp [swIsFwd] at hf1
  | _, _, .consFwd _ (.consBwd _ r), hact, i + 2, hi, hf1, hf2 =>
    isTpActive_col_ancestor r hact.2.2 i (by simp at hi; omega) hf1 hf2
  | _, _, .consBwd _ _, _, 0, _, hf1, _ => by simp [swIsFwd] at hf1
  | _, _, .consBwd _ r, hact, i + 1, hi, hf1, hf2 =>
    isTpActive_col_ancestor r hact.2 i (Nat.lt_of_succ_lt_succ hi) hf1 hf2

private lemma isTpActive_nonCollider_notMem {V : Type*} {D : Digraph V} {E_split : Set D.arcSet}
    {V₃ : Set V} {Z_tp : Set (TeleVertex E_split)} :
    ∀ {u v : V} (w : Digraph.SignedWalk D u v), IsTpActive V₃ Z_tp w →
      ∀ k : ℕ, k ≤ w.length →
        ¬ ((0 < k ∧ swIsFwd w (k - 1) = true) ∧ (k < w.length ∧ swIsFwd w k = false)) →
        swGetVert w k ∉ V₃
  | _, _, .nil, hact, 0, _, _ => hact
  | _, _, .nil, _, _ + 1, hk, _ => (Nat.not_succ_le_zero _ hk).elim
  | _, _, .consFwd _ .nil, hact, 0, _, _ => hact.1
  | _, _, .consFwd _ .nil, hact, k + 1, hk, _ => by
    rw [Digraph.SignedWalk.length_consFwd, Digraph.SignedWalk.length_nil] at hk
    have hk0 : k = 0 := by omega
    subst hk0; exact hact.2
  | _, _, .consFwd _ (.consFwd h₂ r), hact, 0, _, _ => hact.1
  | _, _, .consFwd _ (.consFwd h₂ r), hact, k + 1, hk, hnc => by
    rw [Digraph.SignedWalk.length_consFwd] at hk
    refine isTpActive_nonCollider_notMem (.consFwd h₂ r) hact.2 k (Nat.le_of_succ_le_succ hk)
      fun hc ↦ hnc ⟨⟨Nat.succ_pos k, by
        cases k with
        | zero => rfl
        | succ m => exact hc.1.2⟩,
      ⟨by rw [Digraph.SignedWalk.length_consFwd]; exact Nat.succ_lt_succ hc.2.1, hc.2.2⟩⟩
  | _, _, .consFwd _ (.consBwd h₂ r), hact, 0, _, _ => hact.1
  | _, _, .consFwd _ (.consBwd h₂ r), hact, 1, _, hnc =>
    (hnc ⟨⟨Nat.one_pos, rfl⟩, ⟨by
      rw [Digraph.SignedWalk.length_consFwd, Digraph.SignedWalk.length_consBwd]
      omega, rfl⟩⟩).elim
  | _, _, .consFwd _ (.consBwd h₂ r), hact, k + 2, hk, hnc => by
    rw [Digraph.SignedWalk.length_consFwd, Digraph.SignedWalk.length_consBwd] at hk
    refine isTpActive_nonCollider_notMem r hact.2.2 k
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hk)) fun hc ↦ hnc
        ⟨⟨Nat.succ_pos (k + 1), by
          cases k with
          | zero => exact (Nat.not_lt_zero _ hc.1.1).elim
          | succ m => exact hc.1.2⟩,
         ⟨by
           rw [Digraph.SignedWalk.length_consFwd, Digraph.SignedWalk.length_consBwd]
           exact Nat.succ_lt_succ (Nat.succ_lt_succ hc.2.1), hc.2.2⟩⟩
  | _, _, .consBwd _ r, hact, 0, _, _ => hact.1
  | _, _, .consBwd _ r, hact, k + 1, hk, hnc => by
    rw [Digraph.SignedWalk.length_consBwd] at hk
    refine isTpActive_nonCollider_notMem r hact.2 k (Nat.le_of_succ_le_succ hk) fun hc ↦
      hnc ⟨⟨Nat.succ_pos k, by
        cases k with
        | zero => exact (Nat.not_lt_zero _ hc.1.1).elim
        | succ m => exact hc.1.2⟩,
      ⟨by rw [Digraph.SignedWalk.length_consBwd]; exact Nat.succ_lt_succ hc.2.1, hc.2.2⟩⟩

private lemma collapse_walk_to_signedWalk {V : Type*} {D : Digraph V} {V₃ : Set V}
    {E_split : Set D.arcSet} (hvalid : IsValidSplitSet D E_split) {b : V}
    (hb_notZ : TeleVertex.orig (E_split := E_split) b ∉ TeleVertex.orig '' V₃ ∪ postSet E_split) :
    ∀ (n : ℕ) (u : V) {x₀ z₀ : TeleVertex E_split}
      (p : (teleDigraph D E_split).toSimpleGraphInclusive.Walk x₀ z₀),
      p.length = n → x₀ = .orig u → z₀ = .orig b → p.IsPath →
      ¬ WalkIsBlockedBy (teleDigraph D E_split) (TeleVertex.orig '' V₃ ∪ postSet E_split) p →
      ∃ cw : Digraph.SignedWalk D u b, cw.support.Nodup ∧
        (∀ w ∈ cw.support, TeleVertex.orig w ∈ p.support) ∧
        IsTpActiveDropStart V₃ (TeleVertex.orig '' V₃ ∪ postSet E_split) cw ∧
        (p.length = 0 → cw.length = 0) ∧
        (∀ {y₀} (h : (teleDigraph D E_split).toSimpleGraphInclusive.Adj x₀ y₀)
          (r : (teleDigraph D E_split).toSimpleGraphInclusive.Walk y₀ z₀), p = .cons h r →
          ((teleDigraph D E_split).Adj x₀ y₀ → ¬ WalkStartsBwd cw) ∧
          ((teleDigraph D E_split).Adj y₀ x₀ → WalkStartsBwd cw)) := by
  let G_tp := teleDigraph D E_split
  let Z_tp : Set (TeleVertex E_split) := TeleVertex.orig '' V₃ ∪ postSet E_split
  have hG_tp : G_tp.IsAcyclic := teleDigraph_isAcyclic hvalid
  have hb_notV3 : b ∉ V₃ := fun h ↦ hb_notZ (.inl ⟨b, h, rfl⟩)
  have hnotV3_of_notZ : ∀ {v : V}, TeleVertex.orig (E_split := E_split) v ∉ Z_tp → v ∉ V₃ :=
    fun {v} hv h3 ↦ hv (.inl ⟨v, h3, rfl⟩)
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u x₀ z₀ p hlen hx₀ hz₀ hpath hblk
    cases p with
    | nil =>
      obtain rfl : u = b := TeleVertex.orig.inj (hx₀.symm.trans hz₀)
      exact ⟨.nil, by simp, fun _ hw ↦ by
        rw [Digraph.SignedWalk.support_nil, List.mem_singleton] at hw
        rw [SimpleGraph.Walk.support_nil, List.mem_singleton]
        exact (congrArg TeleVertex.orig hw).trans hx₀.symm,
        trivial, fun _ ↦ rfl, by rintro _ _ _ ⟨⟩⟩
    | @cons _ y₀ _ h₁ rest₁ =>
      subst hx₀ hz₀
      have hstep_fwd {u₁ w₁ : V} (hadj : D.Adj u₁ w₁)
          {r₁ : G_tp.toSimpleGraphInclusive.Walk (.orig w₁) (.orig b)}
          (hr₁_len : r₁.length < n) (hr₁_path : r₁.IsPath)
          (hr₁_blk : ¬ WalkIsBlockedBy G_tp Z_tp r₁)
          (hu_notMem : TeleVertex.orig u₁ ∉ r₁.support)
          (hjunc_non : ∀ {y'} (h' : G_tp.toSimpleGraphInclusive.Adj (.orig w₁) y')
            (r' : G_tp.toSimpleGraphInclusive.Walk y' (.orig b)),
            r₁ = .cons h' r' → ¬ G_tp.Adj y' (.orig w₁) → TeleVertex.orig w₁ ∉ Z_tp)
          (hjunc_col : ∀ {y'} (h' : G_tp.toSimpleGraphInclusive.Adj (.orig w₁) y')
            (r' : G_tp.toSimpleGraphInclusive.Walk y' (.orig b)),
            r₁ = .cons h' r' → G_tp.Adj y' (.orig w₁) →
            TeleVertex.orig w₁ ∈ G_tp.ancestorSet Z_tp) :
          ∃ cw : Digraph.SignedWalk D u₁ b, cw.support.Nodup ∧
            (∀ w ∈ cw.support, TeleVertex.orig w ∈ (.orig u₁ :: r₁.support)) ∧
            IsTpActiveDropStart V₃ Z_tp cw ∧ ¬ WalkStartsBwd cw := by
        obtain ⟨cw', hcw'_nd, hcw'_sub, hcw'_drop, hcw'_nil, hcw'_dir⟩ :=
          ih r₁.length hr₁_len w₁ r₁ rfl rfl rfl hr₁_path hr₁_blk
        refine ⟨.consFwd hadj cw', ?_, ?_, ?_, by simp [WalkStartsBwd]⟩
        · rw [Digraph.SignedWalk.support_consFwd, List.nodup_cons]
          exact ⟨fun hu ↦ hu_notMem (hcw'_sub u₁ hu), hcw'_nd⟩
        · intro w hw; rw [Digraph.SignedWalk.support_consFwd, List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hcw'_sub w hw)
        · cases cw' with
          | nil => exact hb_notV3
          | consFwd h₂ r₂ =>
            dsimp only [IsTpActiveDropStart]; rw [isTpActive_iff_notMem_and_dropStart]
            refine ⟨?_, hcw'_drop⟩
            cases r₁ with
            | nil =>
              exact absurd (hcw'_nil rfl)
                (by rw [Digraph.SignedWalk.length_consFwd]; exact Nat.succ_ne_zero _)
            | @cons _ y' _ h' r' =>
              exact hnotV3_of_notZ (hjunc_non h' r' rfl fun hyw ↦
                (hcw'_dir h' r' rfl).2 hyw)
          | consBwd h₂ r₂ =>
            refine ⟨?_, hcw'_drop⟩
            cases r₁ with
            | nil =>
              exact absurd (hcw'_nil rfl)
                (by rw [Digraph.SignedWalk.length_consBwd]; exact Nat.succ_ne_zero _)
            | @cons _ y' _ h' r' =>
              have hyw : G_tp.Adj y' (.orig w₁) := h'.2.resolve_left fun hwy ↦
                (hcw'_dir h' r' rfl).1 hwy trivial
              exact hjunc_col h' r' rfl hyw
      have hstep_bwd {u₁ w₁ : V} (hadj : D.Adj w₁ u₁)
          {r₁ : G_tp.toSimpleGraphInclusive.Walk (.orig w₁) (.orig b)}
          (hr₁_len : r₁.length < n) (hr₁_path : r₁.IsPath)
          (hr₁_blk : ¬ WalkIsBlockedBy G_tp Z_tp r₁)
          (hu_notMem : TeleVertex.orig u₁ ∉ r₁.support)
          (hjunc : ∀ {y'} (h' : G_tp.toSimpleGraphInclusive.Adj (.orig w₁) y')
            (r' : G_tp.toSimpleGraphInclusive.Walk y' (.orig b)),
            r₁ = .cons h' r' → TeleVertex.orig w₁ ∉ Z_tp) :
          ∃ cw : Digraph.SignedWalk D u₁ b, cw.support.Nodup ∧
            (∀ w ∈ cw.support, TeleVertex.orig w ∈ (.orig u₁ :: r₁.support)) ∧
            IsTpActiveDropStart V₃ Z_tp cw ∧ WalkStartsBwd cw := by
        obtain ⟨cw', hcw'_nd, hcw'_sub, hcw'_drop, _, _⟩ :=
          ih r₁.length hr₁_len w₁ r₁ rfl rfl rfl hr₁_path hr₁_blk
        refine ⟨.consBwd hadj cw', ?_, ?_, ?_, trivial⟩
        · rw [Digraph.SignedWalk.support_consBwd, List.nodup_cons]
          exact ⟨fun hu ↦ hu_notMem (hcw'_sub u₁ hu), hcw'_nd⟩
        · intro w hw; rw [Digraph.SignedWalk.support_consBwd, List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hcw'_sub w hw)
        · dsimp only [IsTpActiveDropStart]; rw [isTpActive_iff_notMem_and_dropStart]
          refine ⟨?_, hcw'_drop⟩
          cases r₁ with
          | nil => exact hb_notV3
          | @cons _ y' _ h' r' => exact hnotV3_of_notZ (hjunc h' r' rfl)
      cases y₀ with
      | orig w =>
        have hr_len : rest₁.length < n := by simp at hlen; omega
        have hr_path : rest₁.IsPath := hpath.of_cons
        have hr_blk : ¬ WalkIsBlockedBy G_tp Z_tp rest₁ := not_walkIsBlockedBy_cons hblk
        have hu_nm : TeleVertex.orig (E_split := E_split) u ∉ rest₁.support :=
          (List.nodup_cons.mp hpath.support_nodup).1
        rcases h₁.2 with hfwd | hbwd
        · obtain ⟨cw, hnd, hsub, hdrop, hnsb⟩ := hstep_fwd hfwd.1 hr_len hr_path hr_blk hu_nm
            (fun h' r' hr' hnb ↦ (not_walkIsBlockedBy_head (hr' ▸ hblk)).2 fun hc ↦ hnb hc.2)
            (fun h' r' hr' hbd ↦ (not_walkIsBlockedBy_head (hr' ▸ hblk)).1 ⟨hfwd, hbd⟩)
          refine ⟨cw, hnd, fun z hz ↦ by simpa using hsub z hz, hdrop,
            fun h0 ↦ by simp at h0, ?_⟩
          intro y'' h'' r'' heq; cases heq
          exact ⟨fun _ ↦ hnsb, fun hba ↦ (hG_tp.isOriented.not_adj_symm hfwd hba).elim⟩
        · obtain ⟨cw, hnd, hsub, hdrop, hsb⟩ := hstep_bwd hbwd.1 hr_len hr_path hr_blk hu_nm
            (fun h' r' hr' ↦ (not_walkIsBlockedBy_head (hr' ▸ hblk)).2
              fun hc ↦ hG_tp.isOriented.not_adj_symm hbwd hc.1)
          refine ⟨cw, hnd, fun z hz ↦ by simpa using hsub z hz, hdrop,
            fun h0 ↦ by simp at h0, ?_⟩
          intro y'' h'' r'' heq; cases heq
          exact ⟨fun hab ↦ (hG_tp.isOriented.not_adj_symm hbwd hab).elim, fun _ ↦ hsb⟩
      | post e =>
        have h1_dir : G_tp.Adj (.orig u) (.post e) :=
          h₁.2.resolve_right (isSink_post e (.orig u))
        have heu : e.1.1.1 = u := h1_dir
        cases rest₁ with
        | @cons _ z₀ _ h₂ rest₂ =>
          have h2_dir : G_tp.Adj z₀ (.post e) := h₂.2.resolve_left (isSink_post e z₀)
          cases z₀ with
          | orig w =>
            have hew : e.1.1.1 = w := h2_dir
            have hdup : (TeleVertex.orig u :: (.post e :: rest₂.support)).Nodup :=
              hpath.support_nodup
            have heq : (TeleVertex.orig u : TeleVertex E_split) = .orig w :=
              congrArg _ (heu.symm.trans hew)
            exact ((List.nodup_cons.mp hdup).1 (List.mem_cons_of_mem _
              ((congrArg (· ∈ rest₂.support) heq).mpr rest₂.start_mem_support))).elim
          | post e' => exact (isSink_post e' (.post e) h2_dir).elim
          | pre e' =>
            have hee' : e' = e := h2_dir
            subst hee'
            cases rest₂ with
            | @cons _ q₀ _ h₃ rest₃ =>
              have h3_dir : G_tp.Adj (.pre e') q₀ := h₃.2.resolve_right (isSource_pre e' q₀)
              cases q₀ with
              | pre e'' => exact (isSource_pre e'' (.pre e') h3_dir).elim
              | post e'' =>
                have hee'' : e' = e'' := h3_dir
                have hdup : (TeleVertex.post e' :: (.pre e' :: rest₃.support)).Nodup :=
                  hpath.of_cons.support_nodup
                have heq : (TeleVertex.post e' : TeleVertex E_split) = .post e'' :=
                  congrArg _ hee''
                exact ((List.nodup_cons.mp hdup).1 (List.mem_cons_of_mem _
                  ((congrArg (· ∈ rest₃.support) heq).mpr rest₃.start_mem_support))).elim
              | orig w =>
                have hew : e'.1.1.2 = w := h3_dir
                have hadj_uw : D.Adj u w := heu ▸ (hew ▸ e'.1.2)
                have hr_len : rest₃.length < n := by simp at hlen; omega
                have hr_path : rest₃.IsPath := hpath.of_cons.of_cons.of_cons
                have hr_blk : ¬ WalkIsBlockedBy G_tp Z_tp rest₃ :=
                  not_walkIsBlockedBy_cons (not_walkIsBlockedBy_cons
                    (not_walkIsBlockedBy_cons hblk))
                have hblk2 := not_walkIsBlockedBy_cons (not_walkIsBlockedBy_cons hblk)
                have hu_nm : TeleVertex.orig (E_split := E_split) u ∉ rest₃.support := by
                  have hdup := (List.nodup_cons.mp hpath.support_nodup).1
                  exact fun hu ↦ hdup (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))
                obtain ⟨cw, hnd, hsub, hdrop, hnsb⟩ := hstep_fwd hadj_uw hr_len hr_path hr_blk hu_nm
                  (fun h' r' hr' hnb ↦
                    (not_walkIsBlockedBy_head (hr' ▸ hblk2)).2 fun hc ↦ hnb hc.2)
                  (fun h' r' hr' hbd ↦
                    (not_walkIsBlockedBy_head (hr' ▸ hblk2)).1 ⟨h3_dir, hbd⟩)
                refine ⟨cw, hnd, fun z hz ↦ ?_, hdrop, fun h0 ↦ by simp at h0, ?_⟩
                · rcases List.mem_cons.mp (hsub z hz) with h0 | h0
                  · rw [h0]; exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ h0))
                · intro y'' h'' r'' heq; cases heq
                  exact ⟨fun _ ↦ hnsb, fun hba ↦ (isSink_post e' (.orig u) hba).elim⟩
      | pre e =>
        have h1_dir : G_tp.Adj (.pre e) (.orig u) :=
          h₁.2.resolve_left (isSource_pre e (.orig u))
        have heu : e.1.1.2 = u := h1_dir
        cases rest₁ with
        | @cons _ z₀ _ h₂ rest₂ =>
          have h2_dir : G_tp.Adj (.pre e) z₀ := h₂.2.resolve_right (isSource_pre e z₀)
          cases z₀ with
          | pre e' => exact (isSource_pre e' (.pre e) h2_dir).elim
          | orig w =>
            have hew : e.1.1.2 = w := h2_dir
            have hdup : (TeleVertex.orig u :: (.pre e :: rest₂.support)).Nodup :=
              hpath.support_nodup
            have heq : (TeleVertex.orig u : TeleVertex E_split) = .orig w :=
              congrArg _ (heu.symm.trans hew)
            exact ((List.nodup_cons.mp hdup).1 (List.mem_cons_of_mem _
              ((congrArg (· ∈ rest₂.support) heq).mpr rest₂.start_mem_support))).elim
          | post e' =>
            have hee' : e = e' := h2_dir
            subst hee'
            cases rest₂ with
            | @cons _ q₀ _ h₃ rest₃ =>
              have h3_dir : G_tp.Adj q₀ (.post e) := h₃.2.resolve_left (isSink_post e q₀)
              cases q₀ with
              | post e'' => exact (isSink_post e'' (.post e) h3_dir).elim
              | pre e'' =>
                have hee'' : e'' = e := h3_dir
                have hdup : (TeleVertex.pre e :: (.post e :: rest₃.support)).Nodup :=
                  hpath.of_cons.support_nodup
                have heq : (TeleVertex.pre e : TeleVertex E_split) = .pre e'' :=
                  congrArg _ hee''.symm
                exact ((List.nodup_cons.mp hdup).1 (List.mem_cons_of_mem _
                  ((congrArg (· ∈ rest₃.support) heq).mpr rest₃.start_mem_support))).elim
              | orig w =>
                have hew : e.1.1.1 = w := h3_dir
                have hadj_wu : D.Adj w u := heu ▸ (hew ▸ e.1.2)
                have hr_len : rest₃.length < n := by simp at hlen; omega
                have hr_path : rest₃.IsPath := hpath.of_cons.of_cons.of_cons
                have hr_blk : ¬ WalkIsBlockedBy G_tp Z_tp rest₃ :=
                  not_walkIsBlockedBy_cons (not_walkIsBlockedBy_cons
                    (not_walkIsBlockedBy_cons hblk))
                have hblk2 := not_walkIsBlockedBy_cons (not_walkIsBlockedBy_cons hblk)
                have hu_nm : TeleVertex.orig (E_split := E_split) u ∉ rest₃.support := by
                  have hdup := (List.nodup_cons.mp hpath.support_nodup).1
                  exact fun hu ↦ hdup (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))
                obtain ⟨cw, hnd, hsub, hdrop, hsb⟩ := hstep_bwd hadj_wu hr_len hr_path hr_blk hu_nm
                  (fun h' r' hr' ↦ (not_walkIsBlockedBy_head (hr' ▸ hblk2)).2
                    fun hc ↦ isSink_post e (.orig w) hc.1)
                refine ⟨cw, hnd, fun z hz ↦ ?_, hdrop, fun h0 ↦ by simp at h0, ?_⟩
                · rcases List.mem_cons.mp (hsub z hz) with h0 | h0
                  · rw [h0]; exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ h0))
                · intro y'' h'' r'' heq; cases heq
                  exact ⟨fun hab ↦ (isSource_pre e (.orig u) hab).elim, fun _ ↦ hsb⟩

private lemma orig_mem_teleAncestorSet_cycleArcs_dichotomy {V : Type*} {D : Digraph V}
    {V₃ : Set V} {u : V}
    (hu : TeleVertex.orig (E_split := cycleArcs D) u ∈
      (teleDigraph D (cycleArcs D)).ancestorSet
        (TeleVertex.orig '' V₃ ∪ postSet (cycleArcs D))) :
    (∃ v₃ ∈ V₃, ReflTransGen D.Adj u v₃) ∨
      (∃ c₀ : V, ReflTransGen D.Adj u c₀ ∧ TransGen D.Adj c₀ c₀) := by
  let G_tp := teleDigraph D (cycleArcs D)
  let Z_tp : Set (TeleVertex (cycleArcs D)) := TeleVertex.orig '' V₃ ∪ postSet (cycleArcs D)
  have haux : ∀ {x z : TeleVertex (cycleArcs D)}, ReflTransGen G_tp.Adj x z → z ∈ Z_tp →
      ∀ u₀, x = .orig u₀ →
        (∃ v₃ ∈ V₃, ReflTransGen D.Adj u₀ v₃) ∨
          (∃ c₀ : V, ReflTransGen D.Adj u₀ c₀ ∧ TransGen D.Adj c₀ c₀) := by
    intro x z hxz hz
    induction hxz using ReflTransGen.head_induction_on with
    | refl =>
      intro u₀ hu₀; subst hu₀
      rcases hz with ⟨v, hv, heq⟩ | ⟨e, heq⟩
      · cases heq; exact .inl ⟨u₀, hv, .refl⟩
      · cases heq
    | @head a c hac _ ih =>
      intro u₀ ha; subst ha
      cases c with
      | orig w =>
        rcases ih w rfl with ⟨v₃, hv₃, hwv⟩ | ⟨c₀, hwc, hcc⟩
        · exact .inl ⟨v₃, hv₃, .head hac.1 hwv⟩
        · exact .inr ⟨c₀, .head hac.1 hwc, hcc⟩
      | pre e => exact (isSource_pre e (.orig u₀) hac).elim
      | post e =>
        have hu₀ : e.1.1.1 = u₀ := hac
        have hself : TransGen D.Adj u₀ u₀ := by
          have haux2 : ∀ {x y : V}, D.Adj u₀ x → ReflTransGen D.Adj x y → TransGen D.Adj u₀ y := by
            intro x y hux hxy; induction hxy with
            | refl => exact .single hux
            | tail _ h ih => exact ih.tail h
          have he1 : D.Adj u₀ e.1.1.2 := hu₀ ▸ (e.1.2 : D.Adj e.1.1.1 e.1.1.2)
          have he2 : ReflTransGen D.Adj e.1.1.2 u₀ :=
            hu₀ ▸ (e.2 : ReflTransGen D.Adj e.1.1.2 e.1.1.1)
          exact haux2 he1 he2
        exact .inr ⟨u₀, .refl, hself⟩
  obtain ⟨z, hz, huz⟩ := hu
  exact haux huz hz u rfl

private lemma transGen_of_nat_steps {V : Type*} {D : Digraph V} {n : ℕ} {f : ℕ → V}
    (hf : ∀ j < n, D.Adj (f j) (f (j + 1))) {a b : ℕ} (hab : a < b) (hb : b ≤ n) :
    TransGen D.Adj (f a) (f b) := by
  obtain ⟨k, hk⟩ : ∃ k, b = a + k + 1 := ⟨b - a - 1, by omega⟩
  subst hk
  induction k with
  | zero => exact .single (hf a (by omega))
  | succ k ih => exact (ih (by omega) (by omega)).tail (hf (a + k + 1) (by omega))

private inductive AncestorGadget {V : Type*} (D : Digraph V) (V₃ : Set V) (u : V) : Type _
  | chain (t : ℕ) (verts : Fin (t + 1) → V)
      (hinj : Function.Injective verts) (h0 : verts 0 = u)
      (hV3 : verts ⟨t, Nat.lt_succ_self t⟩ ∈ V₃)
      (hadj : ∀ j : Fin t, D.Adj (verts j.castSucc) (verts j.succ))
  | lasso (t m : ℕ) (hm : 1 ≤ m) (verts : Fin (t + m) → V)
      (hinj : Function.Injective verts) (h0 : verts ⟨0, by omega⟩ = u)
      (hstem : ∀ j (hj : j < t), D.Adj (verts ⟨j, by omega⟩) (verts ⟨j + 1, by omega⟩))
      (hcyc : ∀ q (hq : q < m - 1),
        D.Adj (verts ⟨t + q, by omega⟩) (verts ⟨t + q + 1, by omega⟩))
      (hclose : D.Adj (verts ⟨t + (m - 1), by omega⟩) (verts ⟨t, by omega⟩))

private lemma exists_ancestorGadget_of_chain {V : Type*} (D : Digraph V) (V₃ : Set V) {u v₃ : V}
    (hv₃ : v₃ ∈ V₃) (huv : ReflTransGen D.Adj u v₃) :
    Nonempty (AncestorGadget D V₃ u) := by
  classical
  have hex : ∃ t : ℕ, ∃ d : ℕ → V, d 0 = u ∧ d t ∈ V₃ ∧ ∀ j < t, D.Adj (d j) (d (j + 1)) := by
    induction huv using ReflTransGen.head_induction_on with
    | refl => exact ⟨0, fun _ ↦ v₃, rfl, hv₃, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
    | @head x _ hxy _ ih =>
      obtain ⟨t, d, hd0, hdt, hdstep⟩ := ih
      exact ⟨t + 1, fun | 0 => x | k + 1 => d k, rfl, hdt, fun j hj ↦ by
        cases j with
        | zero => change D.Adj x (d 0); rwa [hd0]
        | succ k => exact hdstep k (Nat.lt_of_succ_lt_succ hj)⟩
  let t := Nat.find hex
  obtain ⟨d, hd0, hdt, hdstep⟩ := Nat.find_spec hex
  have hinj : Function.Injective (fun i : Fin (t + 1) ↦ d i.1) := by
    have hlt_ne : ∀ i j : ℕ, i < j → j ≤ t → d i ≠ d j := fun i j hij hjt heq ↦ by
      let d' (s : ℕ) : V := if s ≤ i then d s else d (s + (j - i))
      have hsub : t - (j - i) < t := by omega
      refine Nat.find_min hex hsub ⟨d', ?_, ?_, ?_⟩
      · exact (ite_eq_left (Nat.zero_le i)).trans hd0
      · by_cases hi : t - (j - i) ≤ i
        · have hj_eq : j = t := by omega
          have hi_eq : t - (j - i) = i := by omega
          dsimp only [d']; rw [ite_eq_left hi, hi_eq, heq, hj_eq]; exact hdt
        · dsimp only [d']; rw [ite_eq_right hi, Nat.sub_add_cancel (by omega)]; exact hdt
      · intro s hs; dsimp only [d']
        rcases lt_trichotomy s i with hsi | rfl | hsi
        · rw [ite_eq_left hsi.le, ite_eq_left (by omega : s + 1 ≤ i)]; exact hdstep s (by omega)
        · rw [ite_eq_left le_rfl, ite_eq_right (Nat.not_succ_le_self _), heq,
            show _ + 1 + (j - _) = j + 1 by omega]
          exact hdstep j (by omega)
        · rw [ite_eq_right hsi.not_ge, ite_eq_right (by omega),
            show s + 1 + (j - i) = s + (j - i) + 1 by omega]
          exact hdstep (s + (j - i)) (by omega)
    intro i₁ i₂ heq; rcases lt_trichotomy i₁.1 i₂.1 with hlt | he | hgt
    · exact (hlt_ne i₁.1 i₂.1 hlt (Nat.le_of_lt_succ i₂.2) heq).elim
    · exact Fin.ext he
    · exact (hlt_ne i₂.1 i₁.1 hgt (Nat.le_of_lt_succ i₁.2) heq.symm).elim
  exact ⟨.chain t (fun i ↦ d i.1) hinj hd0 hdt fun j ↦ hdstep j.1 j.2⟩

private lemma exists_ancestorGadget_of_lasso {V : Type*} (D : Digraph V) (V₃ : Set V) {u c₀ : V}
    (huc : ReflTransGen D.Adj u c₀) (hcc : TransGen D.Adj c₀ c₀) :
    Nonempty (AncestorGadget D V₃ u) := by
  classical
  have hstem_ex : ∃ t : ℕ, ∃ w : ℕ → V,
      w 0 = u ∧ (∀ j < t, D.Adj (w j) (w (j + 1))) ∧ TransGen D.Adj (w t) (w t) := by
    induction huc using ReflTransGen.head_induction_on with
    | refl => exact ⟨0, fun _ ↦ c₀, rfl, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, hcc⟩
    | @head x _ hxy _ ih =>
      obtain ⟨t, w, hw0, hwstep, hwcyc⟩ := ih
      exact ⟨t + 1, fun | 0 => x | k + 1 => w k, rfl, fun j hj ↦ by
        cases j with
        | zero => change D.Adj x (w 0); rwa [hw0]
        | succ k => exact hwstep k (Nat.lt_of_succ_lt_succ hj), hwcyc⟩
  let t := Nat.find hstem_ex
  obtain ⟨w, hw0, hwstep, hwcyc⟩ := Nat.find_spec hstem_ex
  have hmin_stem : ∀ j < t, ¬ TransGen D.Adj (w j) (w j) := fun j hj htr ↦
    Nat.find_min hstem_ex hj ⟨w, hw0, fun i hi ↦ hwstep i (hi.trans hj), htr⟩
  have hcyc_ex : ∃ k : ℕ, ∃ c : ℕ → V,
      c 0 = w t ∧ c (k + 1) = w t ∧ ∀ j < k + 1, D.Adj (c j) (c (j + 1)) := by
    suffices h : ∀ a b : V, TransGen D.Adj a b → ∃ k : ℕ, ∃ c : ℕ → V,
        c 0 = a ∧ c (k + 1) = b ∧ ∀ j < k + 1, D.Adj (c j) (c (j + 1)) from h (w t) (w t) hwcyc
    intro a b hab; induction hab with
    | @single b h => exact ⟨0, fun | 0 => a | _ => b, rfl, rfl, fun j hj ↦ by
        have : j = 0 := by omega
        subst this; exact h⟩
    | @tail b c_end _ hbc ih =>
      obtain ⟨k, c, hc0, hcb, hcstep⟩ := ih
      refine ⟨k + 1, fun s ↦ if s ≤ k + 1 then c s else c_end, ?_, ?_, ?_⟩
      · exact (ite_eq_left (Nat.zero_le _)).trans hc0
      · exact ite_eq_right (by omega)
      · intro j hj; dsimp only; by_cases hj1 : j < k + 1
        · rw [ite_eq_left hj1.le, ite_eq_left (by omega : j + 1 ≤ k + 1)]; exact hcstep j hj1
        · have hj_eq : j = k + 1 := by omega
          subst hj_eq; rw [ite_eq_left le_rfl, ite_eq_right (by omega), hcb]; exact hbc
  let k := Nat.find hcyc_ex
  let m := k + 1
  obtain ⟨c, hc0, hcm, hcstep⟩ := Nat.find_spec hcyc_ex
  have htrans_c : ∀ q < m, TransGen D.Adj (c q) (c q) := fun q hq ↦ by
    rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hqp
    · rw [hc0]; exact hwcyc
    · exact (transGen_of_nat_steps hcstep hq (le_refl m)).trans
        (by rw [hcm, ← hc0]; exact transGen_of_nat_steps hcstep hqp hq.le)
  let verts (i : Fin (t + m)) : V := if i.1 < t then w i.1 else c (i.1 - t)
  have hinj : Function.Injective verts := by
    have hlt_ne : ∀ i j : ℕ, i < j → j < t + m →
        (if i < t then w i else c (i - t)) ≠ (if j < t then w j else c (j - t)) := by
      intro i j hij hjm heq
      by_cases hit : i < t <;> by_cases hjt : j < t
      · rw [ite_eq_left hit, ite_eq_left hjt] at heq
        have htr := transGen_of_nat_steps hwstep hij hjt.le
        rw [← heq] at htr; exact hmin_stem i hit htr
      · rw [ite_eq_left hit, ite_eq_right hjt] at heq
        have htr := htrans_c (j - t) (by omega)
        rw [← heq] at htr; exact hmin_stem i hit htr
      · omega
      · rw [ite_eq_right hit, ite_eq_right hjt] at heq
        let a := i - t; let b := j - t
        have ha : a < b := by omega
        have hbm : b < m := by omega
        let c' (s : ℕ) : V := if s ≤ a then c s else c (s + (b - a))
        have hk' : k - (b - a) < k := by omega
        refine Nat.find_min hcyc_ex hk' ⟨c', ?_, ?_, ?_⟩
        · exact (ite_eq_left (Nat.zero_le a)).trans hc0
        · have hne : ¬ k - (b - a) + 1 ≤ a := by omega
          dsimp only [c']; rw [ite_eq_right hne, show k - (b - a) + 1 + (b - a) = m by omega]
          exact hcm
        · intro s hs; dsimp only [c']
          rcases lt_trichotomy s a with hsa | rfl | hsa
          · rw [ite_eq_left hsa.le, ite_eq_left (by omega : s + 1 ≤ a)]; exact hcstep s (by omega)
          · rw [ite_eq_left le_rfl, ite_eq_right (Nat.not_succ_le_self a), heq,
              show a + 1 + (b - a) = b + 1 by omega]
            exact hcstep b hbm
          · rw [ite_eq_right hsa.not_ge, ite_eq_right (by omega),
              show s + 1 + (b - a) = s + (b - a) + 1 by omega]
            exact hcstep (s + (b - a)) (by omega)
    intro i₁ i₂ heq; rcases lt_trichotomy i₁.1 i₂.1 with hlt | he | hgt
    · exact (hlt_ne i₁.1 i₂.1 hlt i₂.2 heq).elim
    · exact Fin.ext he
    · exact (hlt_ne i₂.1 i₁.1 hgt i₁.2 heq.symm).elim
  refine ⟨.lasso t m (Nat.succ_pos k) verts hinj ?_ ?_ ?_ ?_⟩
  · dsimp only [verts]; split_ifs with ht0
    · exact hw0
    · have ht_eq : t = 0 := by omega
      rw [ht_eq, Nat.sub_zero]; exact hc0.trans (ht_eq ▸ hw0)
  · intro j hj; dsimp only [verts]; rw [ite_eq_left hj]
    by_cases hj1 : j + 1 < t
    · rw [ite_eq_left hj1]; exact hwstep j hj
    · have hj_eq : j + 1 = t := by omega
      rw [ite_eq_right hj1, hj_eq, Nat.sub_self, hc0, ← hj_eq]; exact hwstep j hj
  · intro q hq; dsimp only [verts]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show t + q - t = q by omega,
      show t + q + 1 - t = q + 1 by omega]
    exact hcstep q (by omega)
  · dsimp only [verts]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show t + (m - 1) - t = m - 1 by omega,
      Nat.sub_self, hc0, ← hcm, show k + 1 = m - 1 + 1 by omega]
    exact hcstep (m - 1) (by omega)

private lemma exists_ancestorGadget {V : Type*} {D : Digraph V} {V₃ : Set V} {u : V}
    (hu : TeleVertex.orig (E_split := cycleArcs D) u ∈
      (teleDigraph D (cycleArcs D)).ancestorSet
        (TeleVertex.orig '' V₃ ∪ postSet (cycleArcs D))) :
    Nonempty (AncestorGadget D V₃ u) := by
  rcases orig_mem_teleAncestorSet_cycleArcs_dichotomy hu with ⟨v₃, hv₃, huv⟩ | ⟨c₀, huc, hcc⟩
  · exact exists_ancestorGadget_of_chain D V₃ hv₃ huv
  · exact exists_ancestorGadget_of_lasso D V₃ huc hcc

end Helpers

section Completeness

private def swLeftIn {V : Type*} {D : Digraph V} {u b : V}
    (cw : Digraph.SignedWalk D u b) (k : Fin (cw.length + 1)) : Prop :=
  0 < k.1 ∧ swIsFwd cw (k.1 - 1) = true

private instance instDecidableSwLeftIn {V : Type*} {D : Digraph V} {u b : V}
    (cw : Digraph.SignedWalk D u b) (k : Fin (cw.length + 1)) : Decidable (swLeftIn cw k) :=
  inferInstanceAs (Decidable (0 < k.1 ∧ swIsFwd cw (k.1 - 1) = true))

private def swRightIn {V : Type*} {D : Digraph V} {u b : V}
    (cw : Digraph.SignedWalk D u b) (k : Fin (cw.length + 1)) : Prop :=
  k.1 < cw.length ∧ swIsFwd cw k.1 = false

private instance instDecidableSwRightIn {V : Type*} {D : Digraph V} {u b : V}
    (cw : Digraph.SignedWalk D u b) (k : Fin (cw.length + 1)) : Decidable (swRightIn cw k) :=
  inferInstanceAs (Decidable (k.1 < cw.length ∧ swIsFwd cw k.1 = false))

private def swIsCol {V : Type*} {D : Digraph V} {u b : V}
    (cw : Digraph.SignedWalk D u b) (k : Fin (cw.length + 1)) : Prop :=
  swLeftIn cw k ∧ swRightIn cw k

private instance instDecidableSwIsCol {V : Type*} {D : Digraph V} {u b : V}
    (cw : Digraph.SignedWalk D u b) (k : Fin (cw.length + 1)) : Decidable (swIsCol cw k) :=
  inferInstanceAs (Decidable (swLeftIn cw k ∧ swRightIn cw k))

private def swIsApex {V : Type*} {D : Digraph V} {u b : V}
    (cw : Digraph.SignedWalk D u b) (v : V) : Prop :=
  ∃ k : Fin (cw.length + 1), swGetVert cw k.1 = v ∧ ¬ swLeftIn cw k ∧ ¬ swRightIn cw k

private instance instDecidableSwIsApex {V : Type*} [DecidableEq V] {D : Digraph V} {u b : V}
    (cw : Digraph.SignedWalk D u b) (v : V) : Decidable (swIsApex cw v) :=
  inferInstanceAs (Decidable
    (∃ k : Fin (cw.length + 1), swGetVert cw k.1 = v ∧ ¬ swLeftIn cw k ∧ ¬ swRightIn cw k))

private lemma sw_not_isCol_prev {V : Type*} {D : Digraph V} {u b : V}
    (cw : Digraph.SignedWalk D u b) (k : Fin (cw.length + 1)) (hl : swLeftIn cw k) :
    ¬ swIsCol cw ⟨k.1 - 1, by have := hl.1; omega⟩ := fun hc ↦
  Bool.noConfusion (hl.2.symm.trans hc.2.2)

private lemma sw_not_isCol_next {V : Type*} {D : Digraph V} {u b : V}
    (cw : Digraph.SignedWalk D u b) (k : Fin (cw.length + 1)) (hr : swRightIn cw k) :
    ¬ swIsCol cw ⟨k.1 + 1, Nat.succ_lt_succ hr.1⟩ := fun hc ↦
  Bool.noConfusion (hr.2.symm.trans (by simpa [Nat.add_sub_cancel] using hc.1.2))

private lemma swLeftIn_adj {V : Type*} {D : Digraph V} {u b : V}
    (cw : Digraph.SignedWalk D u b) {k : Fin (cw.length + 1)} (hl : swLeftIn cw k) :
    D.Adj (swGetVert cw (k.1 - 1)) (swGetVert cw k.1) := by
  have h := swGetVert_adj_of_swIsFwd_true cw (by have := hl.1; omega : k.1 - 1 < cw.length) hl.2
  rwa [show k.1 - 1 + 1 = k.1 by have := hl.1; omega] at h

private lemma swRightIn_adj {V : Type*} {D : Digraph V} {u b : V}
    (cw : Digraph.SignedWalk D u b) {k : Fin (cw.length + 1)} (hr : swRightIn cw k) :
    D.Adj (swGetVert cw (k.1 + 1)) (swGetVert cw k.1) :=
  swGetVert_adj_of_swIsFwd_false cw hr.1 hr.2

private def swBitRule {V : Type*} {D : Digraph V} {u b : V}
    (cw : Digraph.SignedWalk D u b) (v : V)
    (inp : inEdges D v → Bool × (Fin (cw.length + 1) → Bool))
    (k : Fin (cw.length + 1)) (hk : swGetVert cw k.1 = v) : Bool :=
  if hl : swLeftIn cw k then
    if swRightIn cw k then false
    else (inp ⟨⟨(swGetVert cw (k.1 - 1), v), hk ▸ swLeftIn_adj cw hl⟩, rfl⟩).1
  else if hr : swRightIn cw k then
    (inp ⟨⟨(swGetVert cw (k.1 + 1), v), hk ▸ swRightIn_adj cw hr⟩, rfl⟩).1
  else false

private noncomputable def swDetBit {V : Type*} {D : Digraph V} {u b : V}
    (cw : Digraph.SignedWalk D u b) (v : V)
    (inp : inEdges D v → Bool × (Fin (cw.length + 1) → Bool)) : Bool :=
  @dite _ (∃ k : Fin (cw.length + 1), swGetVert cw k.1 = v) (Classical.propDecidable _)
    (fun hv ↦ swBitRule cw v inp hv.choose hv.choose_spec)
    (fun _ ↦ false)

private lemma swDetBit_at {V : Type*} {D : Digraph V} {u b : V}
    (cw : Digraph.SignedWalk D u b)
    (hinj : Function.Injective (fun k : Fin (cw.length + 1) ↦ swGetVert cw k.1))
    (k : Fin (cw.length + 1))
    (inp : inEdges D (swGetVert cw k.1) → Bool × (Fin (cw.length + 1) → Bool)) :
    swDetBit cw (swGetVert cw k.1) inp = swBitRule cw (swGetVert cw k.1) inp k rfl := by
  classical
  have hex : ∃ q : Fin (cw.length + 1), swGetVert cw q.1 = swGetVert cw k.1 := ⟨k, rfl⟩
  dsimp only [swDetBit]; rw [dite_eq_left hex]
  have haux (q : Fin (cw.length + 1)) (hq : swGetVert cw q.1 = swGetVert cw k.1) :
      swBitRule cw _ inp q hq = swBitRule cw _ inp k rfl := by
    obtain rfl : q = k := hinj hq; cases Subsingleton.elim hq rfl; rfl
  exact haux hex.choose hex.choose_spec

private noncomputable def swGadgetBit {V : Type*} {D : Digraph V} {V₃ : Set V} {u b : V}
    (cw : Digraph.SignedWalk D u b) (r : Fin (cw.length + 1)) (hr : swIsCol cw r)
    (v : V) (inp : inEdges D v → Bool × (Fin (cw.length + 1) → Bool))
    (g : AncestorGadget D V₃ (swGetVert cw r.1)) : Bool :=
  match g with
  | .chain t verts _ h0 _ hadj =>
    @dite _ (∃ idx : Fin (t + 1), verts idx = v) (Classical.propDecidable _)
      (fun hm ↦
        if hidx0 : hm.choose.1 = 0 then
          have hvr : swGetVert cw r.1 = v := h0.symm.trans
            ((congrArg verts (Fin.ext hidx0 : hm.choose = 0)).symm.trans hm.choose_spec)
          xor (inp ⟨⟨(swGetVert cw (r.1 - 1), v), hvr ▸ swLeftIn_adj cw hr.1⟩, rfl⟩).1
              (inp ⟨⟨(swGetVert cw (r.1 + 1), v), hvr ▸ swRightIn_adj cw hr.2⟩, rfl⟩).1
        else
          have hs := hadj ⟨hm.choose.1 - 1, by omega⟩
          ((inp ⟨⟨(verts ⟨hm.choose.1 - 1, by omega⟩, v), by
            simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hidx0), hm.choose_spec] using hs⟩,
            rfl⟩).2 r))
      (fun _ ↦ false)
  | .lasso t m hm_pos verts _ h0 hstem hcyc hclose =>
    @dite _ (∃ idx : Fin (t + m), verts idx = v) (Classical.propDecidable _)
      (fun hm ↦
        if hidx0 : hm.choose.1 = 0 then
          have hvr : swGetVert cw r.1 = v := h0.symm.trans
            ((congrArg verts (Fin.ext hidx0 : hm.choose = ⟨0, by omega⟩)).symm.trans
              hm.choose_spec)
          if ht0 : t = 0 then
            have hcl : D.Adj (verts ⟨t + (m - 1), by omega⟩) v := by
              have he0 : verts ⟨0, by omega⟩ = v :=
                (congrArg verts (Fin.ext hidx0 : hm.choose = ⟨0, by omega⟩)).symm.trans
                  hm.choose_spec
              have htv : verts ⟨t, by omega⟩ = v :=
                (congrArg verts (Fin.ext (by dsimp only; exact ht0))).trans he0
              exact (congrArg (D.Adj (verts ⟨t + (m - 1), by omega⟩)) htv).mp hclose
            xor (xor (inp ⟨⟨(swGetVert cw (r.1 - 1), v), hvr ▸ swLeftIn_adj cw hr.1⟩, rfl⟩).1
                (inp ⟨⟨(swGetVert cw (r.1 + 1), v), hvr ▸ swRightIn_adj cw hr.2⟩, rfl⟩).1)
              ((inp ⟨⟨(verts ⟨t + (m - 1), by omega⟩, v), hcl⟩, rfl⟩).2 r)
          else
            xor (inp ⟨⟨(swGetVert cw (r.1 - 1), v), hvr ▸ swLeftIn_adj cw hr.1⟩, rfl⟩).1
                (inp ⟨⟨(swGetVert cw (r.1 + 1), v), hvr ▸ swRightIn_adj cw hr.2⟩, rfl⟩).1
        else if hidxt : hm.choose.1 = t then
          have hst : D.Adj (verts ⟨t - 1, by omega⟩) v := by
            have h1 := hstem (t - 1) (by omega)
            have htv : verts ⟨t - 1 + 1, by omega⟩ = v :=
              (congrArg verts (Fin.ext (by dsimp only; omega))).trans hm.choose_spec
            exact (congrArg (D.Adj (verts ⟨t - 1, by omega⟩)) htv).mp h1
          have hcl : D.Adj (verts ⟨t + (m - 1), by omega⟩) v := by
            have htv : verts ⟨t, by omega⟩ = v :=
              (congrArg verts (Fin.ext (by dsimp only; exact hidxt.symm))).trans hm.choose_spec
            exact (congrArg (D.Adj (verts ⟨t + (m - 1), by omega⟩)) htv).mp hclose
          xor ((inp ⟨⟨(verts ⟨t - 1, by omega⟩, v), hst⟩, rfl⟩).2 r)
              ((inp ⟨⟨(verts ⟨t + (m - 1), by omega⟩, v), hcl⟩, rfl⟩).2 r)
        else
          have hpr : D.Adj (verts ⟨hm.choose.1 - 1, by omega⟩) v := by
            by_cases hlt : hm.choose.1 < t
            · have h1 := hstem (hm.choose.1 - 1) (by omega)
              have htv : verts ⟨hm.choose.1 - 1 + 1, by omega⟩ = v :=
                (congrArg verts (Fin.ext (by dsimp only; omega))).trans hm.choose_spec
              exact (congrArg (D.Adj (verts ⟨hm.choose.1 - 1, by omega⟩)) htv).mp h1
            · have h1 := hcyc (hm.choose.1 - 1 - t) (by omega)
              have hL : verts ⟨t + (hm.choose.1 - 1 - t), by omega⟩ =
                  verts ⟨hm.choose.1 - 1, by omega⟩ :=
                congrArg verts (Fin.ext (by dsimp only; omega))
              have hR : verts ⟨t + (hm.choose.1 - 1 - t) + 1, by omega⟩ = v :=
                (congrArg verts (Fin.ext (by dsimp only; omega))).trans hm.choose_spec
              exact (congrArg (fun x ↦ D.Adj x v) hL).mp
                ((congrArg (D.Adj (verts ⟨t + (hm.choose.1 - 1 - t), by omega⟩)) hR).mp h1)
          ((inp ⟨⟨(verts ⟨hm.choose.1 - 1, by omega⟩, v), hpr⟩, rfl⟩).2 r))
      (fun _ ↦ false)

private noncomputable def swDetVec {V : Type*} {D : Digraph V} {V₃ : Set V} {u b : V}
    (cw : Digraph.SignedWalk D u b)
    (gadget : (r : Fin (cw.length + 1)) → swIsCol cw r → AncestorGadget D V₃ (swGetVert cw r.1))
    (v : V) (inp : inEdges D v → Bool × (Fin (cw.length + 1) → Bool))
    (r : Fin (cw.length + 1)) : Bool :=
  if hr : swIsCol cw r then swGadgetBit cw r hr v inp (gadget r hr) else false

private noncomputable abbrev counterexampleFCM {V : Type*} [DecidableEq V]
    {D : Digraph V} {V₃ : Set V} {u b : V} (cw : Digraph.SignedWalk D u b)
    (gadget : (r : Fin (cw.length + 1)) → swIsCol cw r → AncestorGadget D V₃ (swGetVert cw r.1)) :
    FunctionalCausalModel D where
  Outcome := fun _ ↦ Bool × (Fin (cw.length + 1) → Bool)
  Error := fun _ ↦ Bool
  errorProb := fun _ _ ↦ 1 / 2
  errorProb_isProbDist := fun _ ↦ isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp⟩
  mech := fun v inp uv ↦
    (if swIsApex cw v then uv else swDetBit cw v inp, swDetVec cw gadget v inp)

private lemma counterexampleFCM_vertexKernel {V : Type*} [DecidableEq V]
    {D : Digraph V} {V₃ : Set V} {u b : V} (cw : Digraph.SignedWalk D u b)
    (gadget : (r : Fin (cw.length + 1)) → swIsCol cw r → AncestorGadget D V₃ (swGetVert cw r.1))
    (v : V) (inp : inEdges D v → Bool × (Fin (cw.length + 1) → Bool))
    (out : Bool × (Fin (cw.length + 1) → Bool)) :
    (counterexampleFCM cw gadget).vertexKernel v inp out =
      if swIsApex cw v then if out.2 = swDetVec cw gadget v inp then 1 / 2 else 0
      else if out = (swDetBit cw v inp, swDetVec cw gadget v inp) then 1 else 0 := by
  classical
  rw [FunctionalCausalModel.vertexKernel_def, Fintype.sum_bool]
  dsimp only [counterexampleFCM]
  by_cases hap : swIsApex cw v
  · by_cases hv : out.2 = swDetVec cw gadget v inp
    · cases hb : out.1 <;> simp [hap, hv, hb, Prod.ext_iff]
    · simp [hap, hv, Prod.ext_iff]
  · by_cases ho : out = (swDetBit cw v inp, swDetVec cw gadget v inp)
    · simp [hap, ho]; norm_num
    · simp [hap, ho]

private lemma counterexampleFCM_x0_pos {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {V₃ : Set V} {u b : V} (cw : Digraph.SignedWalk D u b)
    (gadget : (r : Fin (cw.length + 1)) → swIsCol cw r → AncestorGadget D V₃ (swGetVert cw r.1)) :
    0 < (counterexampleFCM cw gadget).funcWeight
      (fun _ ↦ (false, fun _ ↦ false)) := by
  classical
  let zeroΩ : Bool × (Fin (cw.length + 1) → Bool) := (false, fun _ ↦ false)
  rw [(counterexampleFCM cw gadget).funcWeight_eq_prod_vertexKernel]
  refine Finset.prod_pos fun v _ ↦ ?_
  have hv : swDetVec cw gadget v (fun _ ↦ zeroΩ) = fun _ ↦ false := by
    funext r; dsimp only [swDetVec]; split_ifs with hr
    · cases gadget r hr <;> dsimp only [swGadgetBit] <;> split_ifs <;> rfl
    · rfl
  have hb : swDetBit cw v (fun _ ↦ zeroΩ) = false := by
    dsimp only [swDetBit, swBitRule, zeroΩ]; split_ifs <;> rfl
  rw [counterexampleFCM_vertexKernel]
  change (if swIsApex cw v then
      if (fun _ ↦ false) = swDetVec cw gadget v (fun _ ↦ zeroΩ) then 1 / 2 else 0
    else if zeroΩ = (swDetBit cw v (fun _ ↦ zeroΩ), swDetVec cw gadget v (fun _ ↦ zeroΩ))
      then 1 else 0) > 0
  rw [hv, hb]; by_cases hap : swIsApex cw v <;> simp [hap, zeroΩ]

private lemma counterexampleFCM_x1_pos {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {V₃ : Set V} {u b : V} (cw : Digraph.SignedWalk D u b)
    (hinj : Function.Injective (fun k : Fin (cw.length + 1) ↦ swGetVert cw k.1))
    (gadget : (r : Fin (cw.length + 1)) → swIsCol cw r → AncestorGadget D V₃ (swGetVert cw r.1)) :
    0 < (counterexampleFCM cw gadget).funcWeight (fun v ↦
      (decide (∃ k : Fin (cw.length + 1), swGetVert cw k.1 = v ∧ ¬ swIsCol cw k),
        fun _ ↦ false)) := by
  classical
  let x₁' : (counterexampleFCM cw gadget).JointOutcome := fun v ↦
    (decide (∃ k : Fin (cw.length + 1), swGetVert cw k.1 = v ∧ ¬ swIsCol cw k), fun _ ↦ false)
  have hx1_p (k : Fin (cw.length + 1)) : (x₁' (swGetVert cw k.1)).1 = decide (¬ swIsCol cw k) := by
    dsimp only [x₁']; simp only [decide_eq_decide]
    exact ⟨fun ⟨q, hq, hnc⟩ ↦ hinj hq ▸ hnc, fun hnc ↦ ⟨k, rfl, hnc⟩⟩
  rw [(counterexampleFCM cw gadget).funcWeight_eq_prod_vertexKernel]
  refine Finset.prod_pos fun v _ ↦ ?_
  have hv : swDetVec cw gadget v (fun e ↦ x₁' e.1.1.1) = fun _ ↦ false := by
    funext r; by_cases hr : swIsCol cw r; swap; · exact dite_eq_right hr
    dsimp only [swDetVec]; rw [dite_eq_left hr]
    cases gadget r hr with
    | chain t verts _ _ _ _ =>
      dsimp only [swGadgetBit]; split_ifs with hm hidx0
      · rw [hx1_p ⟨r.1 - 1, by have := hr.1.1; omega⟩,
          hx1_p ⟨r.1 + 1, Nat.succ_lt_succ hr.2.1⟩,
          decide_eq_true (sw_not_isCol_prev cw r hr.1),
          decide_eq_true (sw_not_isCol_next cw r hr.2)]; rfl
      · rfl
      · rfl
    | lasso t m _ verts _ _ _ _ _ =>
      dsimp only [swGadgetBit]; split_ifs with hm hidx0 ht0 hidxt
      · rw [hx1_p ⟨r.1 - 1, by have := hr.1.1; omega⟩,
          hx1_p ⟨r.1 + 1, Nat.succ_lt_succ hr.2.1⟩,
          decide_eq_true (sw_not_isCol_prev cw r hr.1),
          decide_eq_true (sw_not_isCol_next cw r hr.2)]; rfl
      · rw [hx1_p ⟨r.1 - 1, by have := hr.1.1; omega⟩,
          hx1_p ⟨r.1 + 1, Nat.succ_lt_succ hr.2.1⟩,
          decide_eq_true (sw_not_isCol_prev cw r hr.1),
          decide_eq_true (sw_not_isCol_next cw r hr.2)]; rfl
      · rfl
      · rfl
      · rfl
  rw [counterexampleFCM_vertexKernel]; by_cases hap : swIsApex cw v
  · have hv2 : (x₁' v).2 = swDetVec cw gadget v (fun e ↦ x₁' e.1.1.1) := hv.symm
    change 0 < if swIsApex cw v then if (x₁' v).2 = _ then 1 / 2 else 0 else _
    rw [ite_eq_left hap, ite_eq_left hv2]; norm_num
  · have hb : (x₁' v).1 = swDetBit cw v (fun e ↦ x₁' e.1.1.1) := by
      by_cases hex : ∃ k : Fin (cw.length + 1), swGetVert cw k.1 = v; swap
      · dsimp only [swDetBit, x₁']; rw [dite_eq_right hex]
        exact decide_eq_false fun ⟨k, hk, _⟩ ↦ hex ⟨k, hk⟩
      obtain ⟨k, rfl⟩ := hex; rw [hx1_p k]; symm
      refine (swDetBit_at cw hinj k (fun e ↦ x₁' e.1.1.1)).trans ?_
      dsimp only [swBitRule]; split_ifs with hl hcol hr
      · exact (decide_eq_false fun (hnc : ¬ swIsCol cw k) ↦ hnc ⟨hl, hcol⟩).symm
      · rw [hx1_p ⟨k.1 - 1, by have := hl.1; omega⟩]
        exact (decide_eq_true (sw_not_isCol_prev cw k hl)).trans
          (decide_eq_true (show ¬ swIsCol cw k from fun hc ↦ hcol hc.2)).symm
      · rw [hx1_p ⟨k.1 + 1, Nat.succ_lt_succ hr.1⟩]
        exact (decide_eq_true (sw_not_isCol_next cw k hr)).trans
          (decide_eq_true (show ¬ swIsCol cw k from fun hc ↦ hl hc.1)).symm
      · exact (hap ⟨k, rfl, hl, hr⟩).elim
    have ho : x₁' v = (swDetBit cw v (fun e ↦ x₁' e.1.1.1),
        swDetVec cw gadget v (fun e ↦ x₁' e.1.1.1)) := Prod.ext hb hv.symm
    change 0 < if swIsApex cw v then _ else if x₁' v = _ then 1 else 0
    rw [ite_eq_right hap, ite_eq_left ho]; norm_num

private lemma counterexampleFCM_col_xor {V : Type*} [DecidableEq V]
    {D : Digraph V} {V₃ : Set V} {u b : V} (cw : Digraph.SignedWalk D u b)
    (gadget : (r : Fin (cw.length + 1)) → swIsCol cw r → AncestorGadget D V₃ (swGetVert cw r.1))
    (y' : (counterexampleFCM cw gadget).JointOutcome)
    (hvec_eq : ∀ v : V, (y' v).2 = swDetVec cw gadget v (fun e ↦ y' e.1.1.1))
    (hy3 : ∀ v ∈ V₃, (y' v).2 = fun _ ↦ false)
    (r : Fin (cw.length + 1)) (hr : swIsCol cw r) :
    (y' (swGetVert cw (r.1 - 1))).1 = (y' (swGetVert cw (r.1 + 1))).1 := by
  classical
  have hgadget_at (v : V) (g : AncestorGadget D V₃ (swGetVert cw r.1)) (hg : gadget r hr = g) :
      (y' v).2 r = swGadgetBit cw r hr v (fun e ↦ y' e.1.1.1) g := by
    have hv := congrFun (hvec_eq v) r
    dsimp only [swDetVec] at hv; rwa [dite_eq_left hr, hg] at hv
  have h_xor_eq :
      xor (y' (swGetVert cw (r.1 - 1))).1 (y' (swGetVert cw (r.1 + 1))).1 = false := by
    cases hgg : gadget r hr with
    | chain t verts hinj h0 hV3 hadj =>
      have hchoose (idx : Fin (t + 1)) :
          swGadgetBit cw r hr (verts idx) (fun e ↦ y' e.1.1.1)
            (.chain t verts hinj h0 hV3 hadj) =
          if idx.1 = 0 then
            xor (y' (swGetVert cw (r.1 - 1))).1 (y' (swGetVert cw (r.1 + 1))).1
          else (y' (verts ⟨idx.1 - 1, by omega⟩)).2 r := by
        have hex : ∃ q : Fin (t + 1), verts q = verts idx := ⟨idx, rfl⟩
        dsimp only [swGadgetBit]; rw [dite_eq_left hex]
        have hch : hex.choose = idx := hinj hex.choose_spec
        by_cases h0' : idx.1 = 0
        · rw [dite_eq_left (by rw [hch]; exact h0'), ite_eq_left h0']
        · rw [dite_eq_right (by rw [hch]; exact h0'), ite_eq_right h0']
          exact congrArg (fun q ↦ (y' (verts q)).2 r) (Fin.ext (by dsimp only; rw [hch]))
      have hback (d : ℕ) (hd : d ≤ t) : (y' (verts ⟨t - d, by omega⟩)).2 r = false := by
        induction d with
        | zero => exact congrFun (hy3 _ hV3) r
        | succ d ih =>
          have hstep := (hgadget_at (verts ⟨t - d, by omega⟩) _ hgg).trans
            (hchoose ⟨t - d, by omega⟩)
          rw [ite_eq_right (by dsimp only; omega :
            (⟨t - d, by omega⟩ : Fin (t + 1)).1 ≠ 0)] at hstep
          change _ = (y' (verts ⟨t - d - 1, by omega⟩)).2 r at hstep
          have hfin : (⟨t - (d + 1), by omega⟩ : Fin (t + 1)) =
              ⟨t - d - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          exact (congrArg (fun idx ↦ (y' (verts idx)).2 r) hfin).trans
            (hstep.symm.trans (ih (by omega)))
      have h0f := hback t le_rfl
      have h0g := (hgadget_at (verts 0) _ hgg).trans (hchoose 0)
      rw [ite_eq_left (Fin.val_zero _)] at h0g
      have h0eq : (⟨t - t, by omega⟩ : Fin (t + 1)) = 0 := Fin.ext (Nat.sub_self t)
      exact h0g.symm.trans ((congrArg (fun idx ↦ (y' (verts idx)).2 r) h0eq.symm).trans h0f)
    | lasso t m hm_pos verts hinj h0 hstem hcyc hclose =>
      have hchoose (idx : Fin (t + m)) :
          swGadgetBit cw r hr (verts idx) (fun e ↦ y' e.1.1.1)
            (AncestorGadget.lasso (V₃ := V₃) t m hm_pos verts hinj h0 hstem hcyc hclose) =
          if idx.1 = 0 then
            if t = 0 then
              xor (xor (y' (swGetVert cw (r.1 - 1))).1 (y' (swGetVert cw (r.1 + 1))).1)
                  ((y' (verts ⟨t + (m - 1), by omega⟩)).2 r)
            else xor (y' (swGetVert cw (r.1 - 1))).1 (y' (swGetVert cw (r.1 + 1))).1
          else if idx.1 = t then
            xor ((y' (verts ⟨t - 1, by omega⟩)).2 r) ((y' (verts ⟨t + (m - 1), by omega⟩)).2 r)
          else (y' (verts ⟨idx.1 - 1, by omega⟩)).2 r := by
        have hex : ∃ q : Fin (t + m), verts q = verts idx := ⟨idx, rfl⟩
        dsimp only [swGadgetBit]; rw [dite_eq_left hex]
        have hch : hex.choose = idx := hinj hex.choose_spec
        by_cases h0' : idx.1 = 0
        · rw [dite_eq_left (by rw [hch]; exact h0'), ite_eq_left h0']
          by_cases ht : t = 0
          · rw [dite_eq_left ht, ite_eq_left ht]
          · rw [dite_eq_right ht, ite_eq_right ht]
        · rw [dite_eq_right (by rw [hch]; exact h0'), ite_eq_right h0']
          by_cases ht : idx.1 = t
          · rw [dite_eq_left (by rw [hch]; exact ht), ite_eq_left ht]
          · rw [dite_eq_right (by rw [hch]; exact ht), ite_eq_right ht]
            exact congrArg (fun q ↦ (y' (verts q)).2 r) (Fin.ext (by dsimp only; rw [hch]))
      let b_c : Bool := (y' (verts ⟨t, by omega⟩)).2 r
      have hcyc_prop (q : ℕ) (hq : q ≤ m - 1) : (y' (verts ⟨t + q, by omega⟩)).2 r = b_c := by
        induction q with
        | zero => rfl
        | succ q ih =>
          have hstep := (hgadget_at (verts ⟨t + (q + 1), by omega⟩) _ hgg).trans
            (hchoose ⟨t + (q + 1), by omega⟩)
          rw [ite_eq_right (by dsimp only; omega : (⟨t + (q + 1), by omega⟩ : Fin (t + m)).1 ≠ 0),
            ite_eq_right (by dsimp only; omega : (⟨t + (q + 1), by omega⟩ : Fin (t + m)).1 ≠ t)]
            at hstep
          change _ = (y' (verts ⟨t + (q + 1) - 1, by omega⟩)).2 r at hstep
          have hfin : (⟨t + (q + 1) - 1, by omega⟩ : Fin (t + m)) = ⟨t + q, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          exact hstep.trans ((congrArg (fun idx ↦ (y' (verts idx)).2 r) hfin).trans (ih (by omega)))
      have hclose_val : (y' (verts ⟨t + (m - 1), by omega⟩)).2 r = b_c := hcyc_prop (m - 1) le_rfl
      let b_L := (y' (swGetVert cw (r.1 - 1))).1
      let b_R := (y' (swGetVert cw (r.1 + 1))).1
      have hbc_eq : b_c = xor (xor b_L b_R) b_c := by
        by_cases ht0 : t = 0
        · have h0g := (hgadget_at (verts ⟨0, by omega⟩) _ hgg).trans (hchoose ⟨0, by omega⟩)
          rw [ite_eq_left rfl, ite_eq_left ht0] at h0g
          have hb0 : (y' (verts ⟨0, by omega⟩)).2 r = b_c :=
            congrArg (fun idx ↦ (y' (verts idx)).2 r) (Fin.ext (by dsimp only; exact ht0.symm))
          exact hb0.symm.trans (h0g.trans (congrArg (xor (xor b_L b_R)) hclose_val))
        · have hstem_prop (j : ℕ) (hj : j < t) : (y' (verts ⟨j, by omega⟩)).2 r = xor b_L b_R := by
            induction j with
            | zero =>
              have h0g := (hgadget_at (verts ⟨0, by omega⟩) _ hgg).trans (hchoose ⟨0, by omega⟩)
              rw [ite_eq_left rfl, ite_eq_right ht0] at h0g; exact h0g
            | succ j ih =>
              have hjg := (hgadget_at (verts ⟨j + 1, by omega⟩) _ hgg).trans
                (hchoose ⟨j + 1, by omega⟩)
              rw [ite_eq_right (by dsimp only; omega : (⟨j + 1, by omega⟩ : Fin (t + m)).1 ≠ 0),
                ite_eq_right (by dsimp only; omega : (⟨j + 1, by omega⟩ : Fin (t + m)).1 ≠ t)]
                at hjg
              change _ = (y' (verts ⟨j + 1 - 1, by omega⟩)).2 r at hjg
              have hfin : (⟨j + 1 - 1, by omega⟩ : Fin (t + m)) = ⟨j, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              exact hjg.trans
                ((congrArg (fun idx ↦ (y' (verts idx)).2 r) hfin).trans (ih (by omega)))
          have htg := (hgadget_at (verts ⟨t, by omega⟩) _ hgg).trans (hchoose ⟨t, by omega⟩)
          rw [ite_eq_right ht0, ite_eq_left rfl] at htg
          exact htg.trans (congrArg₂ xor (hstem_prop (t - 1) (by omega)) hclose_val)
      cases hLb : b_L <;> cases hRb : b_R <;> cases hCb : b_c <;>
        (simp only [b_L, b_R, b_c] at hLb hRb hCb hbc_eq
         rw [hLb, hRb] at hbc_eq ⊢; rw [hCb] at hbc_eq
         first | decide | exact absurd hbc_eq (by decide))
  cases hL : (y' (swGetVert cw (r.1 - 1))).1 <;>
    cases hR : (y' (swGetVert cw (r.1 + 1))).1 <;>
    simp [hL, hR] at h_xor_eq ⊢

/-- **Theorem 16 (Completeness)** (`\label{theorem: psep_theorem}`, `gencyclic.tex:1237-1238`):
on any finite digraph `D`, whenever pairwise disjoint vertex sets `V₁, V₂, V₃` are $p$-connected
(`¬ IsPSeparated D V₁ V₂ V₃`), there exists a consistent causal model `CM` on
`CausalGraph.allClassicalObserved D` in which `(X₁ ⊥⊥ X₂ | X₃)` fails under `CM.cyclicProb`. -/
theorem exists_causalModel_not_configCondIndep_of_not_isPSeparated
    {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {V₁ V₂ V₃ : Set V} (h12 : Disjoint V₁ V₂) (h13 : Disjoint V₁ V₃) (h23 : Disjoint V₂ V₃)
    (hconn : ¬ IsPSeparated D V₁ V₂ V₃) :
    ∃ (CM : CausalModel.{_, 0, 0, 0} (CausalGraph.allClassicalObserved D))
      (hcons : CM.IsConsistent),
      ¬ configCondIndep (CM.isProbDist_cyclicProb hcons)
        (obsSubset (CausalGraph.allClassicalObserved D) V₁)
        (obsSubset (CausalGraph.allClassicalObserved D) V₂)
        (obsSubset (CausalGraph.allClassicalObserved D) V₃) := by
  classical
  let E_split : Set D.arcSet := cycleArcs D
  have hvalid : IsValidSplitSet D E_split := isValidSplitSet_cycleArcs D
  let G_tp := teleDigraph D E_split
  have hG_tp : G_tp.IsAcyclic := teleDigraph_isAcyclic hvalid
  let Z_tp : Set (TeleVertex E_split) := TeleVertex.orig '' V₃ ∪ postSet E_split
  have hdsep : ¬ G_tp.IsDSeparated (TeleVertex.orig '' V₁) (TeleVertex.orig '' V₂) Z_tp :=
    fun hs ↦ hconn ⟨E_split, hvalid, hs⟩
  have h13_tp : Disjoint (TeleVertex.orig '' V₁) Z_tp := Set.disjoint_union_right.mpr
    ⟨(Set.disjoint_image_iff orig_injective).mpr h13,
     (disjoint_origSet_postSet E_split).mono_left fun _ ⟨v, _, hv⟩ ↦ hv ▸ orig_mem_origSet v⟩
  have h23_tp : Disjoint (TeleVertex.orig '' V₂) Z_tp := Set.disjoint_union_right.mpr
    ⟨(Set.disjoint_image_iff orig_injective).mpr h23,
     (disjoint_origSet_postSet E_split).mono_left fun _ ⟨v, _, hv⟩ ↦ hv ▸ orig_mem_origSet v⟩
  rw [isDSeparated_iff_forall_isPath_walkIsBlockedBy hG_tp h13_tp h23_tp] at hdsep
  push Not at hdsep
  obtain ⟨_, ⟨a, ha1, rfl⟩, _, ⟨b, hb2, rfl⟩, p, hp_path, hp_nblk⟩ := hdsep
  have hb_notZ : TeleVertex.orig (E_split := E_split) b ∉ Z_tp :=
    Set.disjoint_left.mp h23_tp ⟨b, hb2, rfl⟩
  obtain ⟨cw, hcw_nd, _, hcw_drop, _, _⟩ :=
    collapse_walk_to_signedWalk hvalid hb_notZ p.length a p rfl rfl rfl hp_path hp_nblk
  have hcw_act : IsTpActive V₃ Z_tp cw :=
    (isTpActive_iff_notMem_and_dropStart cw).mpr ⟨Set.disjoint_left.mp h13 ha1, hcw_drop⟩
  let L := cw.length
  let pathV (k : Fin (L + 1)) : V := swGetVert cw k.1
  have hpathV_inj : Function.Injective pathV := fun k₁ k₂ heq ↦
    Fin.ext (swGetVert_injOn cw hcw_nd k₁.1 (Nat.le_of_lt_succ k₁.2)
      k₂.1 (Nat.le_of_lt_succ k₂.2) heq)
  have hnoncol_notV3 (k : Fin (L + 1)) (hnc : ¬ swIsCol cw k) : pathV k ∉ V₃ :=
    isTpActive_nonCollider_notMem cw hcw_act k.1 (Nat.le_of_lt_succ k.2) hnc
  have hcol_anc (r : Fin (L + 1)) (hr : swIsCol cw r) :
      TeleVertex.orig (pathV r) ∈ G_tp.ancestorSet Z_tp := by
    have hk : (r.1 - 1) + 1 < L := by have := hr.1.1; have := hr.2.1; omega
    have hanc := isTpActive_col_ancestor cw hcw_act (r.1 - 1) hk hr.1.2
      (by rw [show r.1 - 1 + 1 = r.1 by have := hr.1.1; omega]; exact hr.2.2)
    rwa [show r.1 - 1 + 1 = r.1 by have := hr.1.1; omega] at hanc
  let gadget (r : Fin (L + 1)) (hr : swIsCol cw r) : AncestorGadget D V₃ (pathV r) :=
    Classical.choice (exists_ancestorGadget (hcol_anc r hr))
  let FCM : FunctionalCausalModel D := counterexampleFCM cw gadget
  let CG := CausalGraph.allClassicalObserved D
  let CM : CausalModel.{_, 0, 0, 0} CG := FCM.toCausalModel
  let zeroΩ : Bool × (Fin (L + 1) → Bool) := (false, fun _ ↦ false)
  let x₀' : FCM.JointOutcome := fun _ ↦ zeroΩ
  let x₁' : FCM.JointOutcome := fun v ↦
    (decide (∃ k : Fin (L + 1), pathV k = v ∧ ¬ swIsCol cw k), fun _ ↦ false)
  have hx0_pos : 0 < FCM.funcWeight x₀' := counterexampleFCM_x0_pos cw gadget
  have hx1_pos : 0 < FCM.funcWeight x₁' := counterexampleFCM_x1_pos cw hpathV_inj gadget
  have hsum_pos : 0 < ∑ x : FCM.JointOutcome, FCM.funcWeight x :=
    hx0_pos.trans_le
      (Finset.single_le_sum (fun x _ ↦ FCM.funcWeight_nonneg x) (Finset.mem_univ x₀'))
  have hcons : CM.IsConsistent :=
    FCM.isConsistent_toCausalModel_iff.mpr (FCM.isConsistent_iff_sum_funcWeight_pos.mpr hsum_pos)
  refine ⟨CM, hcons, ?_⟩
  rw [configCondIndep_iff_cylinderMarginal_of_disjoint (CM.isProbDist_cyclicProb hcons)
    (disjoint_obsSubset h12)]; push Not
  let x₀ : CM.JointOutcome := FCM.toCausalModelJointOutcomeEquiv.symm x₀'
  let x₁ : CM.JointOutcome := FCM.toCausalModelJointOutcomeEquiv.symm x₁'
  let xMix : CM.JointOutcome := patchConfig (obsSubset CG V₂) x₁ x₀
  refine ⟨xMix, ?_⟩
  have hx1_V3 : ∀ v : CG.observed, v.1 ∈ V₃ → x₁ v = zeroΩ := fun v hv3 ↦
    Prod.ext (decide_eq_false fun ⟨k, hk, hnc⟩ ↦ hnoncol_notV3 k hnc (hk ▸ hv3)) rfl
  have hprob_of_fw {z : CM.JointOutcome}
      (hz : 0 < FCM.funcWeight (FCM.toCausalModelJointOutcomeEquiv z)) : 0 < CM.cyclicProb z := by
    rw [CausalModel.cyclicProb_def]
    have hsum_eq : (∑ y : CM.JointOutcome, CM.cycleWeight y) =
        ∑ w : FCM.JointOutcome, FCM.funcWeight w :=
      (Fintype.sum_equiv FCM.toCausalModelJointOutcomeEquiv _
        (fun w ↦ CM.cycleWeight fun v ↦ w v.1) fun _ ↦ rfl).trans
        (Finset.sum_congr rfl fun w _ ↦ FCM.cycleWeight_toCausalModel_eq_funcWeight w)
    have hcw : CM.cycleWeight z = FCM.funcWeight (FCM.toCausalModelJointOutcomeEquiv z) :=
      FCM.cycleWeight_toCausalModel_eq_funcWeight (FCM.toCausalModelJointOutcomeEquiv z)
    rw [hcw, hsum_eq]; exact div_pos hz hsum_pos
  have hcyl_pos {S : Set V} (z : CM.JointOutcome)
      (hz : 0 < FCM.funcWeight (FCM.toCausalModelJointOutcomeEquiv z))
      (hm : ∀ v ∈ obsSubset CG S, z v = xMix v) :
      0 < cylinderMarginal CM.cyclicProb (obsSubset CG S) xMix := by
    rw [cylinderMarginal_eq_sum]
    exact (hprob_of_fw hz).trans_le ((ite_eq_left hm).symm.trans_le (Finset.single_le_sum
      (f := fun y ↦ if ∀ v ∈ obsSubset CG S, y v = xMix v then CM.cyclicProb y else 0)
      (fun y _ ↦ by split_ifs; exacts [CM.cyclicProb_nonneg y, le_rfl]) (Finset.mem_univ z)))
  have hz0 : 0 < FCM.funcWeight (FCM.toCausalModelJointOutcomeEquiv x₀) := by
    change 0 < FCM.funcWeight (FCM.toCausalModelJointOutcomeEquiv
      (FCM.toCausalModelJointOutcomeEquiv.symm x₀'))
    rw [Equiv.apply_symm_apply]; exact hx0_pos
  have hz1 : 0 < FCM.funcWeight (FCM.toCausalModelJointOutcomeEquiv x₁) := by
    change 0 < FCM.funcWeight (FCM.toCausalModelJointOutcomeEquiv
      (FCM.toCausalModelJointOutcomeEquiv.symm x₁'))
    rw [Equiv.apply_symm_apply]; exact hx1_pos
  have h13_pos : 0 < cylinderMarginal CM.cyclicProb (obsSubset CG V₁ ∪ obsSubset CG V₃) xMix := by
    rw [← obsSubset_union]
    exact hcyl_pos x₀ hz0 fun v hv ↦ (patchConfig_of_notMem x₁ x₀ fun hv2 ↦ hv.elim
      (fun h1 ↦ Set.disjoint_left.mp h12 h1 hv2) (fun h3 ↦ Set.disjoint_right.mp h23 h3 hv2)).symm
  have h23_pos : 0 < cylinderMarginal CM.cyclicProb (obsSubset CG V₂ ∪ obsSubset CG V₃) xMix := by
    rw [← obsSubset_union]
    refine hcyl_pos x₁ hz1 fun v hv ↦ hv.elim (fun hv2 ↦ (patchConfig_of_mem x₁ x₀ hv2).symm)
      fun hv3 ↦ ?_
    dsimp only [xMix]; rw [patchConfig_of_notMem x₁ x₀ (fun h2 ↦ Set.disjoint_right.mp h23 hv3 h2),
      hx1_V3 v hv3]; rfl
  have h123_zero : cylinderMarginal CM.cyclicProb
      (obsSubset CG V₁ ∪ obsSubset CG V₂ ∪ obsSubset CG V₃) xMix = 0 := by
    rw [← obsSubset_union, ← obsSubset_union, cylinderMarginal_eq_sum]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    split_ifs with hy; swap; · rfl
    by_contra hy_ne
    let y' : FCM.JointOutcome := FCM.toCausalModelJointOutcomeEquiv y
    have hy'_ne : FCM.funcWeight y' ≠ 0 := fun hfw ↦ by
      apply hy_ne; rw [CausalModel.cyclicProb_def,
        show CM.cycleWeight y = FCM.funcWeight y' from
          FCM.cycleWeight_toCausalModel_eq_funcWeight y',
        hfw, zero_div]
    rw [FCM.funcWeight_eq_prod_vertexKernel] at hy'_ne
    have hfac (v : V) : FCM.vertexKernel v (fun e ↦ y' e.1.1.1) (y' v) ≠ 0 :=
      fun hv0 ↦ hy'_ne (Finset.prod_eq_zero (Finset.mem_univ v) hv0)
    have hvec_eq (v : V) : (y' v).2 = swDetVec cw gadget v (fun e ↦ y' e.1.1.1) := by
      have h := hfac v; change (counterexampleFCM cw gadget).vertexKernel v _ _ ≠ 0 at h
      rw [counterexampleFCM_vertexKernel] at h; split_ifs at h with _ h1 h2
      exacts [h1, (h rfl).elim, congrArg Prod.snd h2, (h rfl).elim]
    have hbit_eq (v : V) (hnap : ¬ swIsApex cw v) :
        (y' v).1 = swDetBit cw v (fun e ↦ y' e.1.1.1) := by
      have h := hfac v; change (counterexampleFCM cw gadget).vertexKernel v _ _ ≠ 0 at h
      rw [counterexampleFCM_vertexKernel, ite_eq_right hnap] at h
      split_ifs at h with h2; exacts [congrArg Prod.fst h2, (h rfl).elim]
    have hy3 (v : V) (hv3 : v ∈ V₃) : (y' v).2 = fun _ ↦ false := by
      have hyz := (hy ⟨v, Set.mem_univ _⟩ (.inr hv3)).trans
        (patchConfig_of_notMem x₁ x₀ fun h2 ↦ Set.disjoint_right.mp h23 hv3 h2)
      exact congrArg Prod.snd hyz
    have hcol_xor (r : Fin (L + 1)) (hr : swIsCol cw r) :
        (y' (pathV ⟨r.1 - 1, by have := hr.1.1; omega⟩)).1 =
          (y' (pathV ⟨r.1 + 1, Nat.succ_lt_succ hr.2.1⟩)).1 :=
      counterexampleFCM_col_xor cw gadget y' hvec_eq hy3 r hr
    have hprop : ∀ k : ℕ, (hk : k ≤ L) → ¬ swIsCol cw ⟨k, Nat.lt_succ_of_le hk⟩ →
        (y' (pathV ⟨k, Nat.lt_succ_of_le hk⟩)).1 = false := by
      intro k; induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk hnc; rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
        · have hy0 := (hy ⟨a, Set.mem_univ _⟩ (.inl (.inl ha1))).trans
            (patchConfig_of_notMem x₁ x₀ fun h2 ↦ Set.disjoint_left.mp h12 ha1 h2)
          have h0eq : pathV ⟨0, Nat.lt_succ_of_le hk⟩ = a := swGetVert_zero cw
          rw [h0eq]; exact congrArg Prod.fst hy0
        · let k1Fin : Fin (L + 1) := ⟨k - 1, by omega⟩
          by_cases hcp : swIsCol cw k1Fin
          · have hk2 : 2 ≤ k := by have h1 : 0 < k - 1 := hcp.1.1; omega
            have hx := hcol_xor k1Fin hcp
            have hpv := sw_not_isCol_prev cw k1Fin hcp.1
            have h1 : (⟨k1Fin.1 - 1, by have := hcp.1.1; omega⟩ : Fin (L + 1)) =
                ⟨k - 2, by omega⟩ := Fin.ext (by dsimp only [k1Fin]; omega)
            have h2 : (⟨k1Fin.1 + 1, Nat.succ_lt_succ hcp.2.1⟩ : Fin (L + 1)) =
                ⟨k, Nat.lt_succ_of_le hk⟩ := Fin.ext (by dsimp only [k1Fin]; omega)
            rw [h1, h2] at hx; rw [h1] at hpv
            exact hx.symm.trans (ih (k - 2) (by omega) (by omega) hpv)
          · by_cases hfwd : swIsFwd cw (k - 1) = true
            · let kFin : Fin (L + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
              have hlk : swLeftIn cw kFin := ⟨hkpos, hfwd⟩
              have hnr : ¬ swRightIn cw kFin := fun hr ↦ hnc ⟨hlk, hr⟩
              have hst : (y' (pathV kFin)).1 = (y' (pathV k1Fin)).1 := by
                have h1 := (hbit_eq _ fun ⟨q, hq, hnl, _⟩ ↦ hnl (hpathV_inj hq ▸ hlk)).trans
                  (swDetBit_at cw hpathV_inj kFin (fun e ↦ y' e.1.1.1))
                dsimp only [swBitRule] at h1
                rwa [dite_eq_left hlk, ite_eq_right hnr] at h1
              exact hst.trans (ih (k - 1) (by omega) (by omega) hcp)
            · have hbf := Bool.eq_false_iff.mpr hfwd
              have hr1 : swRightIn cw k1Fin := ⟨by dsimp only [k1Fin]; omega, hbf⟩
              have hnl1 : ¬ swLeftIn cw k1Fin := fun hl ↦ hcp ⟨hl, hr1⟩
              have hb : (y' (pathV k1Fin)).1 =
                  (y' (pathV ⟨k, Nat.lt_succ_of_le hk⟩)).1 := by
                have h1 := (hbit_eq _ fun ⟨q, hq, _, hnr⟩ ↦ hnr (hpathV_inj hq ▸ hr1)).trans
                  (swDetBit_at cw hpathV_inj k1Fin (fun e ↦ y' e.1.1.1))
                dsimp only [swBitRule] at h1
                rw [dite_eq_right hnl1, dite_eq_left hr1] at h1
                have h2eq : k1Fin.1 + 1 = k := by dsimp only [k1Fin]; omega
                rwa [h2eq] at h1
              exact hb.symm.trans (ih (k - 1) (by omega) (by omega) hcp)
    have hL_nc : ¬ swIsCol cw ⟨L, Nat.lt_succ_self L⟩ := fun hc ↦ Nat.lt_irrefl L hc.2.1
    have hLf := hprop L le_rfl hL_nc
    have hyb := (hy ⟨b, Set.mem_univ _⟩ (.inl (.inr hb2))).trans
      (patchConfig_of_mem x₁ x₀ hb2)
    have hLeq : pathV ⟨L, Nat.lt_succ_self L⟩ = b := swGetVert_length cw
    have hyb1 : (y' b).1 = (x₁' b).1 := congrArg Prod.fst hyb
    rw [hLeq, hyb1] at hLf
    exact Bool.noConfusion (hLf.symm.trans
      (decide_eq_true ⟨⟨L, Nat.lt_succ_self L⟩, hLeq, hL_nc⟩))
  rw [h123_zero, zero_mul]; exact (mul_pos h13_pos h23_pos).ne

end Completeness

section Theorem16

/-- **Theorem 16 ($p$-separation theorem)** (`\label{theorem: psep_theorem}`,
`gencyclic.tex:1227-1240`): on any finite directed graph `D`, quantum $p$-separation is both
sound (for every consistent causal model on `D` with `V₁, V₂, V₃` observed) and complete (for any
$p$-connected triple, some consistent causal model on `CausalGraph.allClassicalObserved D`
violates conditional independence). -/
theorem pSeparationTheorem {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    {V₁ V₂ V₃ : Set V} (h12 : Disjoint V₁ V₂) (h13 : Disjoint V₁ V₃) (h23 : Disjoint V₂ V₃) :
    (∀ (CG : CausalGraph V) [Fintype CG.observed] [DecidableEq CG.observed]
      (CM : CausalModel CG), CG.graph = D →
      V₁ ⊆ CG.observed → V₂ ⊆ CG.observed → V₃ ⊆ CG.observed →
      (hcons : CM.IsConsistent) → IsPSeparated D V₁ V₂ V₃ →
      configCondIndep (CM.isProbDist_cyclicProb hcons)
        (obsSubset CG V₁) (obsSubset CG V₂) (obsSubset CG V₃)) ∧
    (¬ IsPSeparated D V₁ V₂ V₃ →
      ∃ (CM : CausalModel.{_, 0, 0, 0} (CausalGraph.allClassicalObserved D))
        (hcons : CM.IsConsistent),
        ¬ configCondIndep (CM.isProbDist_cyclicProb hcons)
          (obsSubset (CausalGraph.allClassicalObserved D) V₁)
          (obsSubset (CausalGraph.allClassicalObserved D) V₂)
          (obsSubset (CausalGraph.allClassicalObserved D) V₃)) :=
  ⟨fun _ _ _ CM hG hV₁ hV₂ hV₃ hcons hsep ↦
      cyclicProb_configCondIndep_of_isPSeparated CM h12 h13 h23 hV₁ hV₂ hV₃ hcons (hG ▸ hsep),
   exists_causalModel_not_configCondIndep_of_not_isPSeparated h12 h13 h23⟩

/-- Non-vacuity witness for `pSeparationTheorem` on the cyclic `xorCycleDigraph`: conditioning
on `{0, 1}` yields `{2} ⊥^p {3} | {0, 1}` and conditional independence in `xorCycleCausalModel`,
whereas conditioning on `∅` yields `{2} ¬⊥^p {3} | ∅` and produces an inconsistent-independence
counterexample causal model. -/
theorem pSeparationTheorem_xorCycle_nonvacuous :
    (IsPSeparated xorCycleDigraph {2} {3} {0, 1} ∧
      configCondIndep
        ((xorCycleCausalModel (1 / 2) (1 / 2) (by norm_num) (by norm_num)).isProbDist_cyclicProb
          (isConsistent_xorCycleCausalModel (1 / 2) (1 / 2) (by norm_num) (by norm_num)))
        (obsSubset (CausalGraph.allClassicalObserved xorCycleDigraph) {2})
        (obsSubset (CausalGraph.allClassicalObserved xorCycleDigraph) {3})
        (obsSubset (CausalGraph.allClassicalObserved xorCycleDigraph) {0, 1})) ∧
    (¬ IsPSeparated xorCycleDigraph {2} {3} ∅ ∧
      ∃ (CM : CausalModel.{0, 0, 0, 0} (CausalGraph.allClassicalObserved xorCycleDigraph))
        (hcons : CM.IsConsistent),
        ¬ configCondIndep (CM.isProbDist_cyclicProb hcons)
          (obsSubset (CausalGraph.allClassicalObserved xorCycleDigraph) {2})
          (obsSubset (CausalGraph.allClassicalObserved xorCycleDigraph) {3})
          (obsSubset (CausalGraph.allClassicalObserved xorCycleDigraph) ∅)) :=
  ⟨⟨isPSeparated_xorCycleDigraph_zero_one,
    (pSeparationTheorem.{0, 0, 0, 0} xorCycleDigraph (by simp) (by simp) (by simp)).1
      (CausalGraph.allClassicalObserved xorCycleDigraph)
      (xorCycleCausalModel (1 / 2) (1 / 2) (by norm_num) (by norm_num)) rfl
      (Set.subset_univ _) (Set.subset_univ _) (Set.subset_univ _)
      (isConsistent_xorCycleCausalModel (1 / 2) (1 / 2) (by norm_num) (by norm_num))
      isPSeparated_xorCycleDigraph_zero_one⟩,
   ⟨not_isPSeparated_xorCycleDigraph_empty,
    (pSeparationTheorem.{0, 0, 0, 0} xorCycleDigraph (by simp) (by simp) (by simp)).2
      not_isPSeparated_xorCycleDigraph_empty⟩⟩

end Theorem16
end Papers.arxiv_2502_04168
