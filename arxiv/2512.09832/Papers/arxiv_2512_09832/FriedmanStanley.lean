module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Cipriani, Ekaterina Fokina,
   Matthew Harrison-Trainor, Liling Ko, Dino Rossegger, "Dichotomy results for classes of
   countable graphs", arXiv:2512.09832 (v2), https://arxiv.org/abs/2512.09832. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09832.CotreeBiInterpretation
public import Papers.arxiv_2512_09832.GraphCoding

/-!
# Friedman–Stanley Reduction to Cotrees and Theorem 4.3 (`theorem:cographborelcomplete`)

This module establishes that the class `CotreeClass` of countable cotrees (and hence the class
`FreeClass (pathGraph 4)` of countable cographs, via Theorem 4.10) is on top for Borel reducibility:

- **`borelReducibleClass_allGraphs_cotreeClass`**: a direct fixed-carrier Friedman–Stanley Borel
  reduction from `AllGraphs` to `CotreeClass`.
- **Theorem 4.3 (`onTopBorel_free_pathGraph_four`)**: `FreeClass (pathGraph 4)` is on top for Borel
  reducibility (`OnTopBorel`).
-/

public section

open FirstOrder FirstOrder.Language MeasureTheory SimpleGraph TauCeti
open TauCeti.RelationalConfiguration
open scoped Pointwise

namespace Papers.arxiv_2512_09832

section FriedmanStanley

/-! ### 1. Fixed countable tree carrier and atomic-type codes -/

/-- Nodes of the fixed-carrier Friedman–Stanley tree: tuple nodes `tup s` (`s : List ℕ`) and
tag nodes `tag s n r` (`n : ℕ`, `r : Fin (n + 1)`). -/
inductive FSNode where
  | tup : List ℕ → FSNode
  | tag : List ℕ → (n : ℕ) → Fin (n + 1) → FSNode
  deriving DecidableEq

/-- Cotree vertex type: internal nodes `FSNode` plus countably many leaves attached to each node. -/
abbrev FSVert : Type := FSNode ⊕ (FSNode × ℕ)

instance instCountableFSNode : Countable FSNode := by
  let f : FSNode → List ℕ ⊕ (List ℕ × (n : ℕ) × Fin (n + 1)) := fun x =>
    match x with
    | .tup s => .inl s
    | .tag s n r => .inr (s, ⟨n, r⟩)
  refine Function.Injective.countable (f := f) ?_
  intro x y h
  cases x <;> cases y <;> simp only [f, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
    Sigma.mk.inj_iff, reduceCtorEq] at h
  · rw [h]
  · obtain ⟨rfl, rfl, hr⟩ := h; cases hr; rfl

instance instInfiniteFSVert : Infinite FSVert :=
  Infinite.of_injective (fun n : ℕ => Sum.inl (.tup [n])) fun a b h => by
    injection h with h1; injection h1 with h2; injection h2

/-- Fixed bijection between `FSVert` and `ℕ`. -/
noncomputable def fsVertEquiv : FSVert ≃ ℕ :=
  let _ : Encodable FSVert := Encodable.ofCountable FSVert
  let _ : Denumerable FSVert := Denumerable.ofEncodableOfInfinite FSVert
  Denumerable.eqv FSVert

/-- Quantifier-free atomic signature of tuple `s` inside graph configuration `c`. -/
@[expose] def tupleSig (c : RelationalConfiguration Language.graph ℕ) (s : List ℕ) : List Bool :=
  s.flatMap fun u => s.flatMap fun v => [decide (u = v), c.eval (adjAtom u v)]

/-- Positive natural number code (`≥ 1`) for the quantifier-free atomic type of `s` in `c`. -/
@[expose] def tupleCode (c : RelationalConfiguration Language.graph ℕ) (s : List ℕ) : ℕ :=
  1 + Encodable.encode (tupleSig c s)

theorem tupleCode_pos (c : RelationalConfiguration Language.graph ℕ) (s : List ℕ) :
    1 ≤ tupleCode c s := Nat.le_add_right 1 _

theorem tupleSig_perm_smul (f : Equiv.Perm ℕ)
    (c : RelationalConfiguration Language.graph ℕ) (s : List ℕ) :
    tupleSig (f • c) (s.map f) = tupleSig c s := by
  have haux : ∀ (l₁ l₂ : List ℕ),
      (l₁.map f).flatMap (fun u => (l₂.map f).flatMap fun v =>
        [decide (u = v), (f • c).eval (adjAtom u v)]) =
      l₁.flatMap (fun u => l₂.flatMap fun v => [decide (u = v), c.eval (adjAtom u v)]) := by
    intro l₁ l₂
    induction l₁ with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, List.flatMap_cons, ih]
      congr 1
      clear ih
      induction l₂ with
      | nil => rfl
      | cons b t' ih' =>
        rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, ih']
        simp [f.injective.eq_iff]
  exact haux s s

theorem tupleCode_perm_smul (f : Equiv.Perm ℕ)
    (c : RelationalConfiguration Language.graph ℕ) (s : List ℕ) :
    tupleCode (f • c) (s.map f) = tupleCode c s := by
  simp only [tupleCode, tupleSig_perm_smul]

theorem tupleSig_eq_iff_getElem {c₁ c₂ : RelationalConfiguration Language.graph ℕ}
    {s₁ s₂ : List ℕ} (hlen : s₁.length = s₂.length)
    (hsig : tupleSig c₁ s₁ = tupleSig c₂ s₂) :
    ∀ (i j : ℕ) (hi : i < s₁.length) (hj : j < s₁.length),
      (s₁[i] = s₁[j] ↔ s₂[i]'(by omega) = s₂[j]'(by omega)) ∧
      c₁.eval (adjAtom s₁[i] s₁[j]) = c₂.eval (adjAtom (s₂[i]'(by omega)) (s₂[j]'(by omega))) := by
  have hrow : ∀ (a₁ a₂ : ℕ) (l₁ l₂ : List ℕ) (hl : l₁.length = l₂.length),
      (l₁.flatMap fun v => [decide (a₁ = v), c₁.eval (adjAtom a₁ v)]) =
      (l₂.flatMap fun v => [decide (a₂ = v), c₂.eval (adjAtom a₂ v)]) →
      ∀ (j : ℕ) (hj : j < l₁.length),
        (a₁ = l₁[j] ↔ a₂ = l₂[j]'(by omega)) ∧
        c₁.eval (adjAtom a₁ l₁[j]) = c₂.eval (adjAtom a₂ (l₂[j]'(by omega))) := by
    intro a₁ a₂ l₁
    induction l₁ with
    | nil => intro _ _ _ j hj; simp at hj
    | cons b₁ t₁ ih =>
      intro l₂ hl heq j hj
      cases l₂ with
      | nil => simp at hl
      | cons b₂ t₂ =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at heq
        obtain ⟨hdec, hadj, hrest⟩ := heq
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero]
          refine ⟨?_, hadj⟩
          have := congrArg (· = true) hdec; simpa using this
        | succ j' =>
          simp only [List.getElem_cons_succ]
          exact ih t₂ (by simpa using hl) hrest j' (by simpa using hj)
  have hmat : ∀ (r₁ r₂ l₁ l₂ : List ℕ) (hr : r₁.length = r₂.length) (hl : l₁.length = l₂.length),
      (r₁.flatMap fun u => l₁.flatMap fun v => [decide (u = v), c₁.eval (adjAtom u v)]) =
      (r₂.flatMap fun u => l₂.flatMap fun v => [decide (u = v), c₂.eval (adjAtom u v)]) →
      ∀ (i j : ℕ) (hi : i < r₁.length) (hj : j < l₁.length),
        (r₁[i] = l₁[j] ↔ r₂[i]'(by omega) = l₂[j]'(by omega)) ∧
        c₁.eval (adjAtom r₁[i] l₁[j]) =
          c₂.eval (adjAtom (r₂[i]'(by omega)) (l₂[j]'(by omega))) := by
    intro r₁
    induction r₁ with
    | nil => intro _ _ _ _ _ _ i _ hi _; simp at hi
    | cons a₁ t₁ ih =>
      intro r₂ l₁ l₂ hr hl heq i j hi hj
      cases r₂ with
      | nil => simp at hr
      | cons a₂ t₂ =>
        simp only [List.flatMap_cons] at heq
        have hlen_row : (l₁.flatMap fun v => [decide (a₁ = v), c₁.eval (adjAtom a₁ v)]).length =
            (l₂.flatMap fun v => [decide (a₂ = v), c₂.eval (adjAtom a₂ v)]).length := by
          simp [List.length_flatMap, hl]
        obtain ⟨hhead, htail⟩ := List.append_inj heq hlen_row
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero]
          exact hrow a₁ a₂ l₁ l₂ hl hhead j hj
        | succ i' =>
          simp only [List.getElem_cons_succ]
          exact ih t₂ l₁ l₂ (by simpa using hr) hl htail i' j (by simpa using hi) hj
  exact hmat s₁ s₂ s₁ s₂ hlen hlen hsig

theorem measurable_tupleCode (s : List ℕ) :
    Measurable (fun c : RelationalConfiguration Language.graph ℕ => tupleCode c s) := by
  let _ : MeasurableSpace (List Bool) := ⊤
  have _ : MeasurableSingletonClass (List Bool) := ⟨fun _ => trivial⟩
  have hrow : ∀ (u : ℕ) (l : List ℕ),
      Measurable (fun c : RelationalConfiguration Language.graph ℕ =>
        l.flatMap fun v => [decide (u = v), c.eval (adjAtom u v)]) := by
    intro u l; induction l with
    | nil => exact measurable_const
    | cons v t ih =>
      have h1 : Measurable (fun c : RelationalConfiguration Language.graph ℕ =>
          c.eval (adjAtom u v)) := RelationalConfiguration.measurable_eval _
      have h2 : Measurable (fun p : Bool × List Bool => [decide (u = v), p.1] ++ p.2) :=
        measurable_of_countable _
      exact h2.comp (h1.prodMk ih)
  have hmat : ∀ (r l : List ℕ),
      Measurable (fun c : RelationalConfiguration Language.graph ℕ =>
        r.flatMap fun u => l.flatMap fun v => [decide (u = v), c.eval (adjAtom u v)]) := by
    intro r l; induction r with
    | nil => exact measurable_const
    | cons u t ih =>
      have h1 := hrow u l
      have h2 : Measurable (fun p : List Bool × List Bool => p.1 ++ p.2) :=
        measurable_of_countable _
      exact h2.comp (h1.prodMk ih)
  exact (measurable_of_countable (fun l : List Bool => 1 + Encodable.encode l)).comp (hmat s s)

/-! ### 2. Longest common prefix and tree semilattice on `FSNode` -/

/-- Longest common prefix of two lists of natural numbers. -/
@[expose] def listLcp : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | _, [] => []
  | a :: s, b :: t => if a = b then a :: listLcp s t else []

theorem listLcp_isPrefix_left (s t : List ℕ) : listLcp s t <+: s := by
  induction s generalizing t with
  | nil => exact List.nil_prefix
  | cons a s ih =>
    cases t with
    | nil => exact List.nil_prefix
    | cons b t =>
      dsimp only [listLcp]; split_ifs with h
      · exact List.cons_prefix_cons.mpr ⟨rfl, ih t⟩
      · exact List.nil_prefix

theorem listLcp_isPrefix_right (s t : List ℕ) : listLcp s t <+: t := by
  induction s generalizing t with
  | nil => exact List.nil_prefix
  | cons a s ih =>
    cases t with
    | nil => exact List.nil_prefix
    | cons b t =>
      dsimp only [listLcp]; split_ifs with h
      · subst h; exact List.cons_prefix_cons.mpr ⟨rfl, ih t⟩
      · exact List.nil_prefix

theorem isPrefix_listLcp {u s t : List ℕ} (hs : u <+: s) (ht : u <+: t) :
    u <+: listLcp s t := by
  induction u generalizing s t with
  | nil => exact List.nil_prefix
  | cons x u ih =>
    cases s with
    | nil => cases hs; contradiction
    | cons a s =>
      cases t with
      | nil => cases ht; contradiction
      | cons b t =>
        obtain ⟨rfl, hs'⟩ := List.cons_prefix_cons.mp hs
        obtain ⟨hxb, ht'⟩ := List.cons_prefix_cons.mp ht
        subst hxb
        simp only [listLcp, ↓reduceIte, List.cons_prefix_cons, true_and]
        exact ih hs' ht'

theorem listPrefix_total {u v s : List ℕ} (hu : u <+: s) (hv : v <+: s) :
    u <+: v ∨ v <+: u := by
  induction u generalizing v s with
  | nil => exact .inl List.nil_prefix
  | cons a u ih =>
    cases v with
    | nil => exact .inr List.nil_prefix
    | cons b v =>
      cases s with
      | nil => cases hu; contradiction
      | cons c s =>
        obtain ⟨rfl, hu'⟩ := List.cons_prefix_cons.mp hu
        obtain ⟨hbc, hv'⟩ := List.cons_prefix_cons.mp hv
        subst hbc
        rcases ih hu' hv' with h | h
        · exact .inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        · exact .inr (List.cons_prefix_cons.mpr ⟨rfl, h⟩)

/-- Tree partial order on `FSNode` induced by `c`. -/
@[expose] def fsNodeLe (c : RelationalConfiguration Language.graph ℕ) : FSNode → FSNode → Prop
  | .tup s, .tup t => s <+: t
  | .tup s, .tag t _ _ => s <+: t
  | .tag _ _ _, .tup _ => False
  | .tag s n r, .tag s' n' r' => s = s' ∧ n = n' ∧ (r.1 = r'.1 ∨ (n = tupleCode c s ∧ r.1 ≤ r'.1))

/-- Meet operation on `FSNode` induced by `c`. -/
@[expose] def fsNodeInf (c : RelationalConfiguration Language.graph ℕ) :
    FSNode → FSNode → FSNode
  | .tup s, .tup t => .tup (listLcp s t)
  | .tup s, .tag t _ _ => .tup (listLcp s t)
  | .tag s _ _, .tup t => .tup (listLcp s t)
  | .tag s n r, .tag s' n' r' =>
      if h : s = s' ∧ n = n' ∧ (r.1 = r'.1 ∨ n = tupleCode c s) then
        .tag s n ⟨min r.1 r'.1, by omega⟩
      else .tup (listLcp s s')

/-- Depth of an internal node in the Friedman–Stanley tree for `c`. -/
@[expose] def fsNodeDepth (c : RelationalConfiguration Language.graph ℕ) : FSNode → ℕ
  | .tup s => s.length
  | .tag s n r => s.length + 1 + if n = tupleCode c s then r.1 else 0

theorem fsNodeLe_refl (c : RelationalConfiguration Language.graph ℕ) (x : FSNode) :
    fsNodeLe c x x := by
  cases x with
  | tup s => exact List.prefix_refl s
  | tag s n r => exact ⟨rfl, rfl, .inl rfl⟩

theorem fsNodeLe_trans (c : RelationalConfiguration Language.graph ℕ) {x y z : FSNode}
    (h1 : fsNodeLe c x y) (h2 : fsNodeLe c y z) : fsNodeLe c x z := by
  cases x <;> cases y <;> cases z
  · exact h1.trans h2
  · exact h1.trans h2
  · cases h2
  · obtain ⟨rfl, _, _⟩ := h2; exact h1
  · cases h1
  · cases h1
  · cases h2
  · obtain ⟨rfl, rfl, hr1⟩ := h1; obtain ⟨rfl, rfl, hr2⟩ := h2
    refine ⟨rfl, rfl, ?_⟩
    rcases hr1 with heq1 | ⟨hn, hle1⟩
    · rcases hr2 with heq2 | ⟨hn, hle2⟩
      · exact .inl (heq1.trans heq2)
      · exact .inr ⟨hn, by omega⟩
    · rcases hr2 with heq2 | ⟨_, hle2⟩
      · exact .inr ⟨hn, by omega⟩
      · exact .inr ⟨hn, le_trans hle1 hle2⟩

theorem fsNodeLe_antisymm (c : RelationalConfiguration Language.graph ℕ) {x y : FSNode}
    (h1 : fsNodeLe c x y) (h2 : fsNodeLe c y x) : x = y := by
  cases x <;> cases y
  · exact congrArg FSNode.tup (List.IsPrefix.eq_of_length h1
      (le_antisymm h1.length_le h2.length_le))
  · cases h2
  · cases h1
  · obtain ⟨rfl, rfl, hr1⟩ := h1; obtain ⟨_, _, hr2⟩ := h2
    congr 1
    rcases hr1 with heq1 | ⟨_, hle1⟩
    · exact Fin.ext heq1
    · rcases hr2 with heq2 | ⟨_, hle2⟩
      · exact Fin.ext heq2.symm
      · exact Fin.ext (le_antisymm hle1 hle2)

theorem fsNodeInf_le_left (c : RelationalConfiguration Language.graph ℕ) (x y : FSNode) :
    fsNodeLe c (fsNodeInf c x y) x := by
  cases x <;> cases y
  · exact listLcp_isPrefix_left _ _
  · exact listLcp_isPrefix_left _ _
  · exact listLcp_isPrefix_left _ _
  · dsimp only [fsNodeInf]
    split_ifs with h
    · obtain ⟨rfl, rfl, hr | hn⟩ := h
      · exact ⟨rfl, rfl, .inl (by dsimp; omega)⟩
      · exact ⟨rfl, rfl, .inr ⟨hn, Nat.min_le_left _ _⟩⟩
    · exact listLcp_isPrefix_left _ _

theorem fsNodeInf_le_right (c : RelationalConfiguration Language.graph ℕ) (x y : FSNode) :
    fsNodeLe c (fsNodeInf c x y) y := by
  cases x <;> cases y
  · exact listLcp_isPrefix_right _ _
  · exact listLcp_isPrefix_right _ _
  · exact listLcp_isPrefix_right _ _
  · dsimp only [fsNodeInf]
    split_ifs with h
    · obtain ⟨rfl, rfl, hr | hn⟩ := h
      · exact ⟨rfl, rfl, .inl (by dsimp; omega)⟩
      · exact ⟨rfl, rfl, .inr ⟨hn, Nat.min_le_right _ _⟩⟩
    · exact listLcp_isPrefix_right _ _

theorem le_fsNodeInf (c : RelationalConfiguration Language.graph ℕ) {x y z : FSNode}
    (hx : fsNodeLe c z x) (hy : fsNodeLe c z y) : fsNodeLe c z (fsNodeInf c x y) := by
  cases x <;> cases y <;> cases z
  · exact isPrefix_listLcp hx hy
  · cases hx
  · exact isPrefix_listLcp hx hy
  · cases hx
  · exact isPrefix_listLcp hx hy
  · cases hy
  · dsimp only [fsNodeInf]; split_ifs with h
    · exact hx
    · exact isPrefix_listLcp hx hy
  · rename_i sx nx rx sy ny ry sz nz rz
    obtain ⟨rfl, rfl, hrx⟩ := hx; obtain ⟨rfl, rfl, hry⟩ := hy
    have hcond : sz = sz ∧ nz = nz ∧ (rx.1 = ry.1 ∨ nz = tupleCode c sz) := by
      refine ⟨rfl, rfl, ?_⟩
      rcases hrx with heq1 | ⟨hn, _⟩
      · rcases hry with heq2 | ⟨hn, _⟩
        · exact .inl (by omega)
        · exact .inr hn
      · exact .inr hn
    dsimp only [fsNodeInf]; simp only [hcond]
    refine ⟨rfl, rfl, ?_⟩
    rcases hrx with heq1 | ⟨hn, hle1⟩
    · rcases hry with heq2 | ⟨hn, hle2⟩
      · exact .inl (by dsimp; omega)
      · exact .inr ⟨hn, by dsimp; omega⟩
    · rcases hry with heq2 | ⟨_, hle2⟩
      · exact .inr ⟨hn, by dsimp; omega⟩
      · exact .inr ⟨hn, le_min hle1 hle2⟩

theorem fsNode_tree_order (c : RelationalConfiguration Language.graph ℕ) {x y z : FSNode}
    (hy : fsNodeLe c y x) (hz : fsNodeLe c z x) : fsNodeLe c y z ∨ fsNodeLe c z y := by
  cases x <;> cases y <;> cases z
  · exact listPrefix_total hy hz
  · cases hz
  · cases hy
  · cases hy
  · exact listPrefix_total hy hz
  · obtain ⟨rfl, _, _⟩ := hz; exact .inl hy
  · obtain ⟨rfl, _, _⟩ := hy; exact .inr hz
  · rename_i sx nx rx sy ny ry sz nz rz
    obtain ⟨rfl, rfl, hry⟩ := hy; obtain ⟨rfl, rfl, hrz⟩ := hz
    rcases hry with heqy | ⟨hn, hley⟩
    · rcases hrz with heqz | ⟨hn, hlez⟩
      · exact .inl ⟨rfl, rfl, .inl (by omega)⟩
      · exact .inr ⟨rfl, rfl, .inr ⟨hn, by omega⟩⟩
    · rcases hrz with heqz | ⟨_, hlez⟩
      · exact .inl ⟨rfl, rfl, .inr ⟨hn, by omega⟩⟩
      · rcases le_total ry.1 rz.1 with h | h
        · exact .inl ⟨rfl, rfl, .inr ⟨hn, h⟩⟩
        · exact .inr ⟨rfl, rfl, .inr ⟨hn, h⟩⟩

theorem fsNodeDepth_lt_of_lt (c : RelationalConfiguration Language.graph ℕ) {x y : FSNode}
    (hle : fsNodeLe c x y) (hne : x ≠ y) : fsNodeDepth c x < fsNodeDepth c y := by
  cases x <;> cases y
  · dsimp only [fsNodeDepth]
    have hlt := hle.length_le
    by_contra hge
    exact hne (congrArg FSNode.tup (hle.eq_of_length (by omega)))
  · dsimp only [fsNodeDepth]; have := hle.length_le; omega
  · cases hle
  · obtain ⟨rfl, rfl, hr⟩ := hle
    rcases hr with heq | ⟨hn, hle'⟩
    · exact absurd (by congr 1; exact Fin.ext heq) hne
    · have hlt : _ < _ := lt_of_le_of_ne hle' fun h => hne (by congr 1; exact Fin.ext h)
      simp only [fsNodeDepth, hn, ↓reduceIte]; omega

theorem fsNode_exists_between (c : RelationalConfiguration Language.graph ℕ) {x y : FSNode}
    (hle : fsNodeLe c x y) (hgap : fsNodeDepth c x + 2 ≤ fsNodeDepth c y) :
    ∃ z : FSNode, fsNodeLe c x z ∧ x ≠ z ∧ fsNodeLe c z y ∧ z ≠ y ∧
      fsNodeDepth c z = fsNodeDepth c x + 1 := by
  cases x with
  | tup s =>
    cases y with
    | tup t =>
      dsimp only [fsNodeDepth] at hgap
      let z := FSNode.tup (t.take (s.length + 1))
      have hsz : s <+: t.take (s.length + 1) := by
        obtain ⟨u, rfl⟩ := hle
        cases u with
        | nil => simp at hgap
        | cons a u =>
          refine ⟨[a], ?_⟩
          rw [List.take_append, List.take_of_length_le (by omega)]
          have hsub : s.length + 1 - s.length = 1 := by omega
          rw [hsub]; rfl
      have hzt : t.take (s.length + 1) <+: t := List.take_prefix _ t
      have hlen : (t.take (s.length + 1)).length = s.length + 1 :=
        List.length_take_of_le (by omega)
      refine ⟨z, hsz, (fun h => by injection h with h'; have := congrArg List.length h'; omega),
        hzt, (fun h => by injection h with h'; have := congrArg List.length h'; omega), hlen⟩
    | tag t n r =>
      dsimp only [fsNodeDepth] at hgap
      by_cases hst : s.length < t.length
      · have hsz : s <+: t.take (s.length + 1) := by
          obtain ⟨u, rfl⟩ := hle
          cases u with
          | nil => simp at hst
          | cons a u =>
            refine ⟨[a], ?_⟩
            rw [List.take_append, List.take_of_length_le (by omega)]
            have hsub : s.length + 1 - s.length = 1 := by omega
            rw [hsub]; rfl
        have hlen : (t.take (s.length + 1)).length = s.length + 1 :=
          List.length_take_of_le (by omega)
        refine ⟨.tup (t.take (s.length + 1)), hsz,
          (fun h => by injection h with h'; have := congrArg List.length h'; omega),
          List.take_prefix _ t, (fun h => by cases h), hlen⟩
      · have hseq : s = t := hle.eq_of_length (le_antisymm hle.length_le (by omega))
        subst hseq
        have hn : n = tupleCode c s ∧ 1 ≤ r.1 := by split_ifs at hgap with h <;> omega
        refine ⟨.tag s n ⟨0, Nat.succ_pos n⟩, List.prefix_refl s, (fun h => by cases h),
          ⟨rfl, rfl, .inr ⟨hn.1, Nat.zero_le _⟩⟩,
          (fun h => by
            injection h with _ _ hfin; have := congrArg Fin.val hfin; dsimp at this; omega),
          by simp [fsNodeDepth, hn.1]⟩
  | tag s n r =>
    cases y with
    | tup _ => cases hle
    | tag s' n' r' =>
      obtain ⟨rfl, rfl, hr⟩ := hle
      rcases hr with heq | ⟨hn, hle'⟩
      · have : r = r' := Fin.ext heq; subst this; omega
      · simp only [fsNodeDepth, hn, ↓reduceIte] at hgap
        have hr1 : r.1 + 1 < n + 1 := by have := r'.2; omega
        refine ⟨.tag s n ⟨r.1 + 1, hr1⟩, ⟨rfl, rfl, .inr ⟨hn, by dsimp; omega⟩⟩,
          (fun h => by
            injection h with _ _ hfin; have := congrArg Fin.val hfin; dsimp at this; omega),
          ⟨rfl, rfl, .inr ⟨hn, by dsimp; omega⟩⟩,
          (fun h => by
            injection h with _ _ hfin; have := congrArg Fin.val hfin; dsimp at this; omega),
          by simp [fsNodeDepth, hn]; omega⟩

/-! ### 3. Cotree `fsCotree c` on `FSVert` and `ℕ` -/

/-- Partial order on `FSVert = FSNode ⊕ (FSNode × ℕ)`. -/
@[expose] def fsVertLe (c : RelationalConfiguration Language.graph ℕ) : FSVert → FSVert → Prop
  | .inl x, .inl y => fsNodeLe c x y
  | .inl x, .inr (y, _) => fsNodeLe c x y
  | .inr _, .inl _ => False
  | .inr p, .inr q => p = q

/-- Meet on `FSVert`. -/
@[expose] def fsVertInf (c : RelationalConfiguration Language.graph ℕ) : FSVert → FSVert → FSVert
  | .inl x, .inl y => .inl (fsNodeInf c x y)
  | .inl x, .inr (y, _) => .inl (fsNodeInf c x y)
  | .inr (x, _), .inl y => .inl (fsNodeInf c x y)
  | .inr p, .inr q => if p = q then .inr p else .inl (fsNodeInf c p.1 q.1)

/-- Label on `FSVert`: `2` on leaves, `1` on even-depth nodes, `0` on odd-depth nodes. -/
@[expose] def fsVertLabel (c : RelationalConfiguration Language.graph ℕ) : FSVert → Fin 3
  | .inr _ => 2
  | .inl x => if fsNodeDepth c x % 2 = 0 then 1 else 0

/-- The Friedman–Stanley densely labeled ramified meet-tree on `FSVert`. -/
@[expose] def fsCotreeVert (c : RelationalConfiguration Language.graph ℕ) : Cotree FSVert where
  order :=
    { le := fsVertLe c
      le_refl := fun a => by cases a with
        | inl x => exact fsNodeLe_refl c x
        | inr _ => exact rfl
      le_trans := fun a b d h1 h2 => by
        cases a with
        | inl x =>
          cases b with
          | inl y =>
            cases d with
            | inl z => exact fsNodeLe_trans c h1 h2
            | inr r => exact fsNodeLe_trans c h1 h2
          | inr q =>
            cases d with
            | inl z => exact False.elim h2
            | inr r =>
              have hqr : q = r := h2
              subst hqr; exact h1
        | inr p =>
          cases b with
          | inl y => exact False.elim h1
          | inr q =>
            cases d with
            | inl z => exact False.elim h2
            | inr r => exact Eq.trans h1 h2
      le_antisymm := fun a b h1 h2 => by
        cases a with
        | inl x =>
          cases b with
          | inl y => exact congrArg Sum.inl (fsNodeLe_antisymm c h1 h2)
          | inr q => exact False.elim h2
        | inr p =>
          cases b with
          | inl y => exact False.elim h1
          | inr q => exact congrArg Sum.inr h1
      inf := fsVertInf c
      inf_le_left := fun a b => by
        cases a <;> cases b
        · exact fsNodeInf_le_left c _ _
        · exact fsNodeInf_le_left c _ _
        · exact fsNodeInf_le_left c _ _
        · dsimp only [fsVertInf]; split_ifs with h
          · exact rfl
          · exact fsNodeInf_le_left c _ _
      inf_le_right := fun a b => by
        cases a <;> cases b
        · exact fsNodeInf_le_right c _ _
        · exact fsNodeInf_le_right c _ _
        · exact fsNodeInf_le_right c _ _
        · dsimp only [fsVertInf]; split_ifs with h
          · exact h
          · exact fsNodeInf_le_right c _ _
      le_inf := fun a b d h1 h2 => by
        cases a with
        | inl x =>
          cases b with
          | inl y =>
            cases d with
            | inl z => exact le_fsNodeInf c h1 h2
            | inr r => exact le_fsNodeInf c h1 h2
          | inr q =>
            cases d with
            | inl z => exact le_fsNodeInf c h1 h2
            | inr r =>
              dsimp only [fsVertInf]; split_ifs with h
              · exact h1
              · exact le_fsNodeInf c h1 h2
        | inr p =>
          cases b with
          | inl y => exact False.elim h1
          | inr q =>
            cases d with
            | inl z => exact False.elim h2
            | inr r =>
              have hpq : p = q := h1
              have hpr : p = r := h2
              subst hpq; subst hpr; simp [fsVertInf, fsVertLe] }
  label := fsVertLabel c
  tree_order := fun a b d hb hd => by
    cases a with
    | inl x =>
      cases b with
      | inl y =>
        cases d with
        | inl z => exact fsNode_tree_order c hb hd
        | inr r => exact False.elim hd
      | inr q => exact False.elim hb
    | inr p =>
      cases b with
      | inl y =>
        cases d with
        | inl z => exact fsNode_tree_order c hb hd
        | inr r =>
          have hrp : r = p := hd
          subst hrp; exact .inl hb
      | inr q =>
        have hqp : q = p := hb
        subst hqp
        cases d with
        | inl z => exact .inr hd
        | inr r =>
          have hrp : r = q := hd
          subst hrp; exact .inl rfl
  leaf_iff := fun a => by
    cases a with
    | inl x =>
      constructor
      · intro h; dsimp only [fsVertLabel] at h; split_ifs at h <;> cases h
      · intro h; have := h (.inr (x, 0)) (fsNodeLe_refl c x); cases this
    | inr p =>
      constructor
      · intro _ b hb; cases b with
        | inl _ => cases hb
        | inr q => subst hb; rfl
      · intro _; rfl
  ramified := fun a ha => by
    cases a with
    | inr _ => exact absurd rfl ha
    | inl x =>
      refine ⟨.inr (x, 0), .inr (x, 1), rfl, rfl, ?_⟩
      change fsVertInf c (.inr (x, 0)) (.inr (x, 1)) = .inl x
      have hne : (x, (0 : ℕ)) ≠ (x, 1) := by intro h; injection h with _ h0; omega
      simp only [fsVertInf, hne, ↓reduceIte]
      congr 1
      exact fsNodeLe_antisymm c (fsNodeInf_le_left c x x) (le_fsNodeInf c (fsNodeLe_refl c x)
        (fsNodeLe_refl c x))
  dense := fun a b hlt ha hb hlab => by
    cases a with
    | inr _ => exact absurd rfl ha
    | inl x =>
      cases b with
      | inr _ => exact absurd rfl hb
      | inl y =>
        have hle : fsNodeLe c x y := hlt.1
        have hne : x ≠ y := fun h => hlt.2 (h ▸ fsNodeLe_refl c x)
        have hdlt := fsNodeDepth_lt_of_lt c hle hne
        have hpar : fsNodeDepth c x % 2 = fsNodeDepth c y % 2 := by
          dsimp only [fsVertLabel] at hlab
          split_ifs at hlab with h1 h2 <;> omega
        have hgap : fsNodeDepth c x + 2 ≤ fsNodeDepth c y := by omega
        obtain ⟨z, hxz, hne1, hzy, hne2, hdz⟩ := fsNode_exists_between c hle hgap
        refine ⟨.inl z, ⟨hxz, fun h => hne1 (fsNodeLe_antisymm c hxz h)⟩,
          ⟨hzy, fun h => hne2 (fsNodeLe_antisymm c hzy h)⟩, ?_, ?_⟩
        · dsimp only [fsVertLabel]; split_ifs <;> decide
        · dsimp only [fsVertLabel]; rw [hdz]
          split_ifs with h1 h2 <;> omega

/-- Transported cotree on `ℕ`. -/
noncomputable def fsCotree (c : RelationalConfiguration Language.graph ℕ) : Cotree ℕ :=
  (fsCotreeVert c).mapEquiv fsVertEquiv

/-- Friedman–Stanley map `AllGraphs → CotreeClass`. -/
noncomputable def fsConfig (c : RelationalConfiguration Language.graph ℕ) :
    RelationalConfiguration Language.cotree ℕ :=
  (fsCotree c).toConfig

theorem fsConfig_mem_cotreeClass (c : RelationalConfiguration Language.graph ℕ) :
    fsConfig c ∈ CotreeClass :=
  ⟨fsCotree c, rfl⟩

theorem measurable_fsConfig : Measurable fsConfig := by
  classical
  rw [RelationalConfiguration.measurable_iff]
  intro a
  induction a using Atom.induction_atom with
  | h R x =>
    refine measurable_bool_of_true ?_
    cases R with
    | le =>
      have hEq : (fun c => (fsConfig c).eval (atom CotreeRel.le x)) ⁻¹' {true} =
          {c | fsVertLe c (fsVertEquiv.symm (x 0)) (fsVertEquiv.symm (x 1))} := by
        ext c
        simp only [Set.mem_preimage, Set.mem_singleton_iff, fsConfig, eval_cotree_toConfig_le,
          Set.mem_ofPred_eq]
        rfl
      rw [hEq]
      cases h0 : fsVertEquiv.symm (x 0) with
      | inl u =>
        cases h1 : fsVertEquiv.symm (x 1) with
        | inl v =>
          cases u <;> cases v <;> simp only [fsVertLe, fsNodeLe]
          · exact MeasurableSet.const _
          · exact MeasurableSet.const _
          · exact MeasurableSet.const _
          · rename_i s n r s' n' r'
            have hmeas : Measurable (fun c => tupleCode c s) := measurable_tupleCode s
            have : {c : RelationalConfiguration Language.graph ℕ |
                s = s' ∧ n = n' ∧ (r.1 = r'.1 ∨ n = tupleCode c s ∧ r.1 ≤ r'.1)} =
                (fun c => tupleCode c s) ⁻¹'
                  {k | s = s' ∧ n = n' ∧ (r.1 = r'.1 ∨ n = k ∧ r.1 ≤ r'.1)} := rfl
            rw [this]; exact hmeas MeasurableSet.of_discrete
        | inr p =>
          rcases p with ⟨v, k⟩
          cases u <;> cases v <;> simp only [fsVertLe, fsNodeLe]
          · exact MeasurableSet.const _
          · exact MeasurableSet.const _
          · exact MeasurableSet.const _
          · rename_i s n r s' n' r'
            have hmeas : Measurable (fun c => tupleCode c s) := measurable_tupleCode s
            have : {c : RelationalConfiguration Language.graph ℕ |
                s = s' ∧ n = n' ∧ (r.1 = r'.1 ∨ n = tupleCode c s ∧ r.1 ≤ r'.1)} =
                (fun c => tupleCode c s) ⁻¹'
                  {k | s = s' ∧ n = n' ∧ (r.1 = r'.1 ∨ n = k ∧ r.1 ≤ r'.1)} := rfl
            rw [this]; exact hmeas MeasurableSet.of_discrete
      | inr p =>
        cases h1 : fsVertEquiv.symm (x 1) with
        | inl _ => simp only [fsVertLe]; exact MeasurableSet.const _
        | inr q => simp only [fsVertLe]; exact MeasurableSet.const _
    | lab0 =>
      have hEq : (fun c => (fsConfig c).eval (atom CotreeRel.lab0 x)) ⁻¹' {true} =
          {c | fsVertLabel c (fsVertEquiv.symm (x 0)) = 0} := by
        ext c
        simp only [Set.mem_preimage, Set.mem_singleton_iff, fsConfig, eval_cotree_toConfig_lab0,
          Set.mem_ofPred_eq]
        rfl
      rw [hEq]
      cases fsVertEquiv.symm (x 0) with
      | inr _ => simp only [fsVertLabel]; exact MeasurableSet.const _
      | inl u =>
        cases u with
        | tup s =>
          simp only [fsVertLabel, fsNodeDepth]
          by_cases h : s.length % 2 = 0 <;> simp [h]
        | tag s n r =>
          have hmeas : Measurable (fun c => tupleCode c s) := measurable_tupleCode s
          have : {c : RelationalConfiguration Language.graph ℕ |
              fsVertLabel c (.inl (.tag s n r)) = 0} =
              (fun c => tupleCode c s) ⁻¹' {k | (if (s.length + 1 + if n = k then r.1 else 0) % 2
                = 0 then (1 : Fin 3) else 0) = 0} := rfl
          rw [this]; exact hmeas MeasurableSet.of_discrete
    | lab1 =>
      have hEq : (fun c => (fsConfig c).eval (atom CotreeRel.lab1 x)) ⁻¹' {true} =
          {c | fsVertLabel c (fsVertEquiv.symm (x 0)) = 1} := by
        ext c
        simp only [Set.mem_preimage, Set.mem_singleton_iff, fsConfig, eval_cotree_toConfig_lab1,
          Set.mem_ofPred_eq]
        rfl
      rw [hEq]
      cases fsVertEquiv.symm (x 0) with
      | inr _ => simp only [fsVertLabel]; exact MeasurableSet.const _
      | inl u =>
        cases u with
        | tup s =>
          simp only [fsVertLabel, fsNodeDepth]
          by_cases h : s.length % 2 = 0 <;> simp [h]
        | tag s n r =>
          have hmeas : Measurable (fun c => tupleCode c s) := measurable_tupleCode s
          have : {c : RelationalConfiguration Language.graph ℕ |
              fsVertLabel c (.inl (.tag s n r)) = 1} =
              (fun c => tupleCode c s) ⁻¹' {k | (if (s.length + 1 + if n = k then r.1 else 0) % 2
                = 0 then (1 : Fin 3) else 0) = 1} := rfl
          rw [this]; exact hmeas MeasurableSet.of_discrete
    | lab2 =>
      have hEq : (fun c => (fsConfig c).eval (atom CotreeRel.lab2 x)) ⁻¹' {true} =
          {c | fsVertLabel c (fsVertEquiv.symm (x 0)) = 2} := by
        ext c
        simp only [Set.mem_preimage, Set.mem_singleton_iff, fsConfig, eval_cotree_toConfig_lab2,
          Set.mem_ofPred_eq]
        rfl
      rw [hEq]
      cases fsVertEquiv.symm (x 0) with
      | inr _ => simp only [fsVertLabel]; exact MeasurableSet.const _
      | inl u =>
        have hempty : {c : RelationalConfiguration Language.graph ℕ |
            fsVertLabel c (.inl u) = 2} = ∅ := by
          ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, fsVertLabel]
          split_ifs <;> decide
        rw [hempty]; exact MeasurableSet.empty

/-! ### 4. Isomorphism equivalence via tuple-node recovery and back-and-forth -/

private theorem cotree_toConfig_iso_iff {T₁ T₂ : Cotree ℕ} :
    isoSetoid Language.cotree ℕ T₁.toConfig T₂.toConfig ↔ Nonempty (CotreeIso T₁ T₂) := by
  constructor
  · intro h
    obtain ⟨π, hπ⟩ := isoSetoid_iff_exists_perm_smul_eq.mp h
    refine ⟨{
      toEquiv := π
      map_le_iff' := fun {x y} => by
        let R : Language.cotree.Relations 2 := CotreeRel.le
        have h1 := congrArg (fun c => c.eval (atom R ![π x, π y])) hπ
        rw [eval_perm_smul, Atom.map_atom] at h1
        have hcomp : (⇑π.symm ∘ ![π x, π y]) = ![x, y] := by
          ext i; fin_cases i <;> simp
        rw [hcomp] at h1
        simpa [R, eval_cotree_toConfig_le] using (congrArg (· = true) h1).symm
      map_label' := fun v => by
        have hlab : ∀ (R : Language.cotree.Relations 1),
            T₂.toConfig.eval (atom R ![π v]) = T₁.toConfig.eval (atom R ![v]) := fun R => by
          have h1 := congrArg (fun c => c.eval (atom R ![π v])) hπ
          rw [eval_perm_smul, Atom.map_atom] at h1
          have hcomp : (⇑π.symm ∘ ![π v]) = ![v] := by
            ext i; fin_cases i; simp
          rw [hcomp] at h1; exact h1.symm
        have h0 := congrArg (· = true) (hlab CotreeRel.lab0)
        have h1 := congrArg (· = true) (hlab CotreeRel.lab1)
        have h2 := congrArg (· = true) (hlab CotreeRel.lab2)
        simp only [eval_cotree_toConfig_lab0, eval_cotree_toConfig_lab1,
          eval_cotree_toConfig_lab2, Matrix.cons_val_zero] at h0 h1 h2
        match h : T₁.label v with
        | ⟨0, _⟩ => exact h0.mpr h
        | ⟨1, _⟩ => exact h1.mpr h
        | ⟨2, _⟩ => exact h2.mpr h }⟩
  · rintro ⟨e⟩
    rw [isoSetoid_iff_exists_perm_smul_eq]
    refine ⟨e.toEquiv, ?_⟩
    ext a
    induction a using Atom.induction_atom with
    | h R x =>
      rw [eval_perm_smul, Atom.map_atom]
      cases R with
      | le =>
        rw [Bool.eq_iff_iff, eval_cotree_toConfig_le, eval_cotree_toConfig_le]
        simpa using (e.map_le_iff' (x := e.toEquiv.symm (x 0)) (y := e.toEquiv.symm (x 1))).symm
      | lab0 =>
        rw [Bool.eq_iff_iff, eval_cotree_toConfig_lab0, eval_cotree_toConfig_lab0]
        simpa using congrArg (· = 0) (e.map_label' (e.toEquiv.symm (x 0))).symm
      | lab1 =>
        rw [Bool.eq_iff_iff, eval_cotree_toConfig_lab1, eval_cotree_toConfig_lab1]
        simpa using congrArg (· = 1) (e.map_label' (e.toEquiv.symm (x 0))).symm
      | lab2 =>
        rw [Bool.eq_iff_iff, eval_cotree_toConfig_lab2, eval_cotree_toConfig_lab2]
        simpa using congrArg (· = 2) (e.map_label' (e.toEquiv.symm (x 0))).symm

/-- Node `x` is a tuple node (`∃ s, x = .tup s`) iff it has two incomparable non-leaf successors. -/
private theorem isTup_iff_exists_incomp (c : RelationalConfiguration Language.graph ℕ)
    (x : FSNode) :
    (∃ s, x = .tup s) ↔
      ∃ y₁ y₂ : FSNode, fsNodeLe c x y₁ ∧ fsNodeLe c x y₂ ∧
        ¬ fsNodeLe c y₁ y₂ ∧ ¬ fsNodeLe c y₂ y₁ := by
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨.tup (s ++ [0]), .tup (s ++ [1]), List.prefix_append s [0], List.prefix_append s [1],
      ?_, ?_⟩
    · intro h; obtain ⟨u, hu⟩ := h
      have hlen : (s ++ [0] ++ u).length = (s ++ [1]).length := congrArg List.length hu
      simp only [List.length_append, List.length_singleton] at hlen
      have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hu0; simp at hu
    · intro h; obtain ⟨u, hu⟩ := h
      have hlen : (s ++ [1] ++ u).length = (s ++ [0]).length := congrArg List.length hu
      simp only [List.length_append, List.length_singleton] at hlen
      have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hu0; simp at hu
  · rintro ⟨y₁, y₂, h1, h2, hn12, hn21⟩
    cases x with
    | tup s => exact ⟨s, rfl⟩
    | tag s n r =>
      cases y₁ with
      | tup _ => cases h1
      | tag s₁ n₁ r₁ =>
        cases y₂ with
        | tup _ => cases h2
        | tag s₂ n₂ r₂ =>
          obtain ⟨rfl, rfl, hr1⟩ := h1; obtain ⟨rfl, rfl, hr2⟩ := h2
          rcases hr1 with heq1 | ⟨hn, hle1⟩
          · rcases hr2 with heq2 | ⟨hn, hle2⟩
            · exact absurd ⟨rfl, rfl, .inl (by omega)⟩ hn12
            · exact absurd ⟨rfl, rfl, .inr ⟨hn, by omega⟩⟩ hn12
          · rcases hr2 with heq2 | ⟨_, hle2⟩
            · exact absurd ⟨rfl, rfl, .inr ⟨hn, by omega⟩⟩ hn21
            · rcases le_total r₁.1 r₂.1 with hle | hle
              · exact absurd ⟨rfl, rfl, .inr ⟨hn, hle⟩⟩ hn12
              · exact absurd ⟨rfl, rfl, .inr ⟨hn, hle⟩⟩ hn21

/-- Characterization of the immediate tuple-child relation `t = s ++ [v]`. -/
private theorem tup_covers_iff (c : RelationalConfiguration Language.graph ℕ) (s t : List ℕ) :
    (∃ v, t = s ++ [v]) ↔
      fsNodeLe c (.tup s) (.tup t) ∧ s ≠ t ∧
        ∀ u : List ℕ, fsNodeLe c (.tup s) (.tup u) → fsNodeLe c (.tup u) (.tup t) →
          u = s ∨ u = t := by
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨List.prefix_append s [v], fun h => by have := congrArg List.length h; simp at this,
      fun u hsu hut => ?_⟩
    have h1 := hsu.length_le; have h2 := hut.length_le
    have hsv : (s ++ [v]).length = s.length + 1 := by simp
    by_cases hl : u.length = s.length
    · exact .inl (hsu.eq_of_length hl.symm).symm
    · exact .inr (hut.eq_of_length (by omega))
  · rintro ⟨hst, hne, hcov⟩
    obtain ⟨w, rfl⟩ := hst
    cases w with
    | nil => exact absurd (List.append_nil s).symm hne
    | cons v w' =>
      have hmid := hcov (s ++ [v]) (List.prefix_append s [v]) ⟨w', by simp [List.append_assoc]⟩
      rcases hmid with h | h
      · have := congrArg List.length h; simp at this
      · exact ⟨v, h.symm⟩

/-- Length of a strict chain above `tag s (tupleCode c s) 0` recovers `tupleCode c s`. -/
private theorem tagChain_char (c : RelationalConfiguration Language.graph ℕ) (s : List ℕ)
    (y : FSNode) :
    (¬ (∃ u, y = .tup u) ∧ fsNodeLe c (.tup s) y ∧
      (∀ z : FSNode, fsNodeLe c (.tup s) z → fsNodeLe c z y → z = .tup s ∨ z = y) ∧
      ∃ z : FSNode, fsNodeLe c y z ∧ z ≠ y) ↔
    y = .tag s (tupleCode c s) ⟨0, Nat.succ_pos _⟩ := by
  constructor
  · rintro ⟨hntup, hsy, hcov, z, hyz, hne⟩
    cases y with
    | tup u => exact absurd ⟨u, rfl⟩ hntup
    | tag t n r =>
      have hst : s = t := by
        rcases hcov (.tup t) hsy (List.prefix_refl t) with h | h
        · exact congrArg (fun x => match x with | .tup u => u | .tag u _ _ => u) h.symm
        · cases h
      subst hst
      cases z with
      | tup _ => cases hyz
      | tag s' n' r' =>
        obtain ⟨rfl, rfl, hr⟩ := hyz
        have hn : n = tupleCode c s := by
          rcases hr with heq | ⟨hn, _⟩
          · exact absurd (by congr 1; exact Fin.ext heq.symm) hne
          · exact hn
        have hr0 : r.1 = 0 := by
          by_contra hpos
          have hmid := hcov (.tag s n ⟨0, Nat.succ_pos n⟩) (List.prefix_refl s)
            ⟨rfl, rfl, .inr ⟨hn, Nat.zero_le _⟩⟩
          rcases hmid with h | h
          · cases h
          · injection h with _ _ hfin; have := congrArg Fin.val hfin; dsimp at this; omega
        subst hn; congr 1; exact Fin.ext hr0
  · rintro rfl
    have hpos := tupleCode_pos c s
    refine ⟨(by rintro ⟨_, h⟩; cases h), List.prefix_refl s, fun z hsz hzy => ?_,
      .tag s (tupleCode c s) ⟨1, by omega⟩, ⟨rfl, rfl, .inr ⟨rfl, Nat.zero_le 1⟩⟩,
      (fun h => by injection h with _ _ hfin; have := congrArg Fin.val hfin; dsimp at this; omega)⟩
    cases z with
    | tup u =>
      have hlen := le_antisymm hsz.length_le hzy.length_le
      exact .inl (congrArg FSNode.tup (hsz.eq_of_length hlen).symm)
    | tag t n r =>
      obtain ⟨rfl, rfl, hr⟩ := hzy
      rcases hr with heq | ⟨_, hle⟩
      · exact .inr (by congr 1; exact Fin.ext heq)
      · exact .inr (by congr 1; exact Fin.ext (by dsimp at hle ⊢; omega))

private noncomputable def fsChain (φ : FSNode ≃ FSNode)
    (hφ_nil : φ (.tup []) = .tup [])
    (hfwd : ∀ s t : List ℕ, φ (.tup s) = .tup t → ∀ a : ℕ,
      ∃ b, φ (.tup (s ++ [a])) = .tup (t ++ [b]))
    (hbwd : ∀ s t : List ℕ, φ (.tup s) = .tup t → ∀ b : ℕ,
      ∃ a, φ (.tup (s ++ [a])) = .tup (t ++ [b])) :
    ℕ → {p : List ℕ × List ℕ // p.1.length = p.2.length ∧ φ (.tup p.1) = .tup p.2}
  | 0 => ⟨([], []), rfl, hφ_nil⟩
  | m + 1 =>
    let prev := fsChain φ hφ_nil hfwd hbwd m
    if m % 2 = 0 then
      let a := m / 2
      let b := Classical.choose (hfwd prev.1.1 prev.1.2 prev.2.2 a)
      ⟨(prev.1.1 ++ [a], prev.1.2 ++ [b]), by simp [prev.2.1],
        Classical.choose_spec (hfwd prev.1.1 prev.1.2 prev.2.2 a)⟩
    else
      let b := m / 2
      let a := Classical.choose (hbwd prev.1.1 prev.1.2 prev.2.2 b)
      ⟨(prev.1.1 ++ [a], prev.1.2 ++ [b]), by simp [prev.2.1],
        Classical.choose_spec (hbwd prev.1.1 prev.1.2 prev.2.2 b)⟩

theorem iso_fsConfig_iff (c₁ c₂ : RelationalConfiguration Language.graph ℕ) :
    isoSetoid Language.graph ℕ c₁ c₂ ↔ isoSetoid Language.cotree ℕ (fsConfig c₁) (fsConfig c₂) := by
  rw [fsConfig, fsConfig, cotree_toConfig_iso_iff]
  constructor
  · intro h
    obtain ⟨f, rfl⟩ := isoSetoid_iff_exists_perm_smul_eq.mp h
    let mapNode : FSNode ≃ FSNode :=
      { toFun := fun x => match x with
          | .tup s => .tup (s.map f)
          | .tag s n r => .tag (s.map f) n r
        invFun := fun x => match x with
          | .tup s => .tup (s.map (⇑f⁻¹))
          | .tag s n r => .tag (s.map (⇑f⁻¹)) n r
        left_inv := fun x => by cases x <;> simp [List.map_map]
        right_inv := fun x => by cases x <;> simp [List.map_map] }
    let mapVert : FSVert ≃ FSVert :=
      { toFun := fun a => match a with
          | .inl x => .inl (mapNode x)
          | .inr (x, k) => .inr (mapNode x, k)
        invFun := fun a => match a with
          | .inl x => .inl (mapNode.symm x)
          | .inr (x, k) => .inr (mapNode.symm x, k)
        left_inv := fun a => by cases a <;> simp
        right_inv := fun a => by cases a <;> simp }
    have hmap_pref : ∀ s t : List ℕ, s.map f <+: t.map f ↔ s <+: t := fun s t => by
      constructor
      · intro h
        have h' := h.map (⇑f⁻¹)
        simpa [List.map_map] using h'
      · exact fun h => h.map f
    have hmap_eq : ∀ s t : List ℕ, s.map f = t.map f ↔ s = t := fun s t =>
      (List.map_injective_iff.mpr f.injective).eq_iff
    have hmap_le : ∀ x y : FSNode, fsNodeLe (f • c₁) (mapNode x) (mapNode y) ↔ fsNodeLe c₁ x y := by
      intro x y
      cases x <;> cases y <;> simp only [mapNode, Equiv.coe_fn_mk, fsNodeLe, hmap_pref,
        hmap_eq, tupleCode_perm_smul]
    have hmap_depth : ∀ x : FSNode, fsNodeDepth (f • c₁) (mapNode x) = fsNodeDepth c₁ x := by
      intro x; cases x <;> simp [mapNode, fsNodeDepth, tupleCode_perm_smul]
    refine ⟨{
      toEquiv := (fsVertEquiv.symm.trans mapVert).trans fsVertEquiv
      map_le_iff' := fun {u v} => by
        change fsVertLe (f • c₁) (fsVertEquiv.symm (fsVertEquiv (mapVert (fsVertEquiv.symm u))))
            (fsVertEquiv.symm (fsVertEquiv (mapVert (fsVertEquiv.symm v)))) ↔
          fsVertLe c₁ (fsVertEquiv.symm u) (fsVertEquiv.symm v)
        simp only [Equiv.symm_apply_apply]
        cases fsVertEquiv.symm u <;> cases fsVertEquiv.symm v <;>
          simp [mapVert, fsVertLe, hmap_le, Prod.ext_iff]
      map_label' := fun u => by
        change fsVertLabel (f • c₁)
            (fsVertEquiv.symm (fsVertEquiv (mapVert (fsVertEquiv.symm u)))) =
          fsVertLabel c₁ (fsVertEquiv.symm u)
        simp only [Equiv.symm_apply_apply]
        cases fsVertEquiv.symm u <;> simp [mapVert, fsVertLabel, hmap_depth] }⟩
  · rintro ⟨eNat⟩
    -- Conjugate `eNat` back to an order-isomorphism on `FSVert`, then restrict to `FSNode`.
    let eV : FSVert ≃ FSVert := (fsVertEquiv.trans eNat.toEquiv).trans fsVertEquiv.symm
    have heV_le : ∀ a b : FSVert, fsVertLe c₂ (eV a) (eV b) ↔ fsVertLe c₁ a b := fun a b => by
      have h := eNat.map_le_iff' (x := fsVertEquiv a) (y := fsVertEquiv b)
      change fsVertLe c₂ (fsVertEquiv.symm (eNat.toEquiv (fsVertEquiv a)))
          (fsVertEquiv.symm (eNat.toEquiv (fsVertEquiv b))) ↔
        fsVertLe c₁ (fsVertEquiv.symm (fsVertEquiv a)) (fsVertEquiv.symm (fsVertEquiv b)) at h
      simpa [eV] using h
    have heV_lab : ∀ a : FSVert, fsVertLabel c₂ (eV a) = fsVertLabel c₁ a := fun a => by
      have h := eNat.map_label' (fsVertEquiv a)
      change fsVertLabel c₂ (fsVertEquiv.symm (eNat.toEquiv (fsVertEquiv a))) =
        fsVertLabel c₁ (fsVertEquiv.symm (fsVertEquiv a)) at h
      simpa [eV] using h
    have heV_inl : ∀ x : FSNode, ∃ y : FSNode, eV (.inl x) = .inl y := fun x => by
      cases h : eV (.inl x) with
      | inl y => exact ⟨y, rfl⟩
      | inr p =>
        have hlab := heV_lab (.inl x); rw [h] at hlab
        dsimp only [fsVertLabel] at hlab; split_ifs at hlab <;> cases hlab
    have heV_symm_inl : ∀ y : FSNode, ∃ x : FSNode, eV.symm (.inl y) = .inl x := fun y => by
      cases h : eV.symm (.inl y) with
      | inl x => exact ⟨x, rfl⟩
      | inr p =>
        have hlab := heV_lab (.inr p)
        have hp : eV (.inr p) = .inl y := by rw [← h, eV.apply_symm_apply]
        rw [hp] at hlab
        dsimp only [fsVertLabel] at hlab; split_ifs at hlab <;> cases hlab
    let φ : FSNode ≃ FSNode :=
      { toFun := fun x => Classical.choose (heV_inl x)
        invFun := fun y => Classical.choose (heV_symm_inl y)
        left_inv := fun x => by
          have h1 := Classical.choose_spec (heV_inl x)
          have h2 := Classical.choose_spec (heV_symm_inl (Classical.choose (heV_inl x)))
          have h3 : eV.symm (.inl (Classical.choose (heV_inl x))) = .inl x := by
            rw [← h1, eV.symm_apply_apply]
          have h4 := h2.symm.trans h3
          injection h4
        right_inv := fun y => by
          have h1 := Classical.choose_spec (heV_symm_inl y)
          have h2 := Classical.choose_spec (heV_inl (Classical.choose (heV_symm_inl y)))
          have h3 : eV (.inl (Classical.choose (heV_symm_inl y))) = .inl y := by
            rw [← h1, eV.apply_symm_apply]
          have h4 := h2.symm.trans h3
          injection h4 }
    have hφ_le : ∀ x y : FSNode, fsNodeLe c₂ (φ x) (φ y) ↔ fsNodeLe c₁ x y := fun x y => by
      have hx := Classical.choose_spec (heV_inl x)
      have hy := Classical.choose_spec (heV_inl y)
      have := heV_le (.inl x) (.inl y)
      rw [hx, hy] at this; exact this
    -- `φ` preserves tuple nodes!
    have hφ_tup : ∀ s : List ℕ, ∃ t : List ℕ, φ (.tup s) = .tup t := fun s => by
      rw [isTup_iff_exists_incomp c₂]
      obtain ⟨y₁, y₂, h1, h2, hn12, hn21⟩ := (isTup_iff_exists_incomp c₁ (.tup s)).mp ⟨s, rfl⟩
      exact ⟨φ y₁, φ y₂, (hφ_le _ _).mpr h1, (hφ_le _ _).mpr h2,
        fun h => hn12 ((hφ_le _ _).mp h), fun h => hn21 ((hφ_le _ _).mp h)⟩
    have hφ_symm_tup : ∀ t : List ℕ, ∃ s : List ℕ, φ.symm (.tup t) = .tup s := fun t => by
      rw [isTup_iff_exists_incomp c₁]
      obtain ⟨y₁, y₂, h1, h2, hn12, hn21⟩ := (isTup_iff_exists_incomp c₂ (.tup t)).mp ⟨t, rfl⟩
      have hsym_le : ∀ a b, fsNodeLe c₁ (φ.symm a) (φ.symm b) ↔ fsNodeLe c₂ a b := fun a b => by
        have := hφ_le (φ.symm a) (φ.symm b); simpa using this.symm
      exact ⟨φ.symm y₁, φ.symm y₂, (hsym_le _ _).mpr h1, (hsym_le _ _).mpr h2,
        fun h => hn12 ((hsym_le _ _).mp h), fun h => hn21 ((hsym_le _ _).mp h)⟩
    -- `φ` fixes the root `tup []`.
    have hφ_nil : φ (.tup []) = .tup [] := by
      obtain ⟨t, ht⟩ := hφ_tup []
      have hle : fsNodeLe c₂ (.tup t) (.tup []) := by
        obtain ⟨s, hs⟩ := hφ_symm_tup []
        have hφs : φ (.tup s) = .tup [] := by rw [← hs, φ.apply_symm_apply]
        have h1 : fsNodeLe c₁ (.tup []) (.tup s) := List.nil_prefix
        have h2 := (hφ_le _ _).mpr h1
        rwa [ht, hφs] at h2
      have ht0 : t = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle.length_le)
      rw [ht, ht0]
    -- `φ` preserves `tupleCode`!
    have hφ_code : ∀ s t : List ℕ, φ (.tup s) = .tup t → tupleCode c₁ s = tupleCode c₂ t := by
      intro s t hst
      let y₁ := FSNode.tag s (tupleCode c₁ s) ⟨0, Nat.succ_pos _⟩
      let y₂ := FSNode.tag t (tupleCode c₂ t) ⟨0, Nat.succ_pos _⟩
      have hy1 : φ y₁ = y₂ := by
        rw [← tagChain_char c₂ t (φ y₁)]
        obtain ⟨hntup, hsy, hcov, z, hyz, hne⟩ := (tagChain_char c₁ s y₁).mpr rfl
        refine ⟨fun ⟨u, hu⟩ => ?_, ?_, fun w htw hwy => ?_, φ z, (hφ_le _ _).mpr hyz,
          φ.injective.ne hne⟩
        · obtain ⟨v, hv⟩ := hφ_symm_tup u
          have : y₁ = .tup v := by rw [← hv, ← hu, φ.symm_apply_apply]
          exact hntup ⟨v, this⟩
        · rw [← hst, hφ_le]; exact hsy
        · have h1 : fsNodeLe c₁ (.tup s) (φ.symm w) := by
            rw [← hφ_le, hst, φ.apply_symm_apply]; exact htw
          have h2 : fsNodeLe c₁ (φ.symm w) y₁ := by
            rw [← hφ_le, φ.apply_symm_apply]; exact hwy
          rcases hcov (φ.symm w) h1 h2 with h | h
          · left; have := congrArg φ h; simpa [hst] using this
          · right; have := congrArg φ h; simpa using this
      -- Count elements `≥ y₁` (= `tupleCode c₁ s + 1`) vs `≥ y₂` (= `tupleCode c₂ t + 1`).
      let S₁ : Finset FSNode := Finset.univ.image fun r : Fin (tupleCode c₁ s + 1) =>
        FSNode.tag s (tupleCode c₁ s) r
      let S₂ : Finset FSNode := Finset.univ.image fun r : Fin (tupleCode c₂ t + 1) =>
        FSNode.tag t (tupleCode c₂ t) r
      have hS1_mem : ∀ x, x ∈ S₁ ↔ fsNodeLe c₁ y₁ x := fun x => by
        simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, rfl⟩; exact ⟨rfl, rfl, .inr ⟨rfl, Nat.zero_le _⟩⟩
        · intro hx; cases x with
          | tup _ => cases hx
          | tag s' n' r' => obtain ⟨rfl, rfl, _⟩ := hx; exact ⟨r', rfl⟩
      have hS2_mem : ∀ x, x ∈ S₂ ↔ fsNodeLe c₂ y₂ x := fun x => by
        simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, rfl⟩; exact ⟨rfl, rfl, .inr ⟨rfl, Nat.zero_le _⟩⟩
        · intro hx; cases x with
          | tup _ => cases hx
          | tag t' n' r' => obtain ⟨rfl, rfl, _⟩ := hx; exact ⟨r', rfl⟩
      have himg : S₁.image φ = S₂ := by
        ext w; simp only [Finset.mem_image, hS1_mem, hS2_mem]
        constructor
        · rintro ⟨x, hx, rfl⟩; rw [← hy1, hφ_le]; exact hx
        · intro hw; refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
          rw [← hφ_le, hy1, φ.apply_symm_apply]; exact hw
      have hc1 : S₁.card = tupleCode c₁ s + 1 := by
        rw [Finset.card_image_of_injective _ (fun a b h => by injection h), Finset.card_univ,
          Fintype.card_fin]
      have hc2 : S₂.card = tupleCode c₂ t + 1 := by
        rw [Finset.card_image_of_injective _ (fun a b h => by injection h), Finset.card_univ,
          Fintype.card_fin]
      have hceq : S₁.card = S₂.card := by
        rw [← himg, Finset.card_image_of_injective _ φ.injective]
      omega
    -- Step-forward and step-backward extension lemmas along `φ`!
    have hfwd : ∀ s t : List ℕ, φ (.tup s) = .tup t → ∀ a : ℕ,
        ∃ b : ℕ, φ (.tup (s ++ [a])) = .tup (t ++ [b]) := by
      intro s t hst a
      obtain ⟨t', ht'⟩ := hφ_tup (s ++ [a])
      have hcov : ∃ b, t' = t ++ [b] := by
        rw [tup_covers_iff c₂]
        obtain ⟨h1, h2, h3⟩ := (tup_covers_iff c₁ s (s ++ [a])).mp ⟨a, rfl⟩
        refine ⟨by rw [← hst, ← ht', hφ_le]; exact h1,
          fun h => h2 (by have := φ.injective (hst.trans (h ▸ ht'.symm)); injection this),
          fun u htu hut' => ?_⟩
        obtain ⟨v, hv⟩ := hφ_symm_tup u
        have hvu : φ (.tup v) = .tup u := by rw [← hv, φ.apply_symm_apply]
        rcases h3 v (by rw [← hφ_le, hst, hvu]; exact htu)
            (by rw [← hφ_le, hvu, ht']; exact hut') with rfl | rfl
        · left; have := hvu.symm.trans hst; injection this
        · right; have := hvu.symm.trans ht'; injection this
      obtain ⟨b, rfl⟩ := hcov; exact ⟨b, ht'⟩
    have hbwd : ∀ s t : List ℕ, φ (.tup s) = .tup t → ∀ b : ℕ,
        ∃ a : ℕ, φ (.tup (s ++ [a])) = .tup (t ++ [b]) := by
      intro s t hst b
      obtain ⟨s', hs'⟩ := hφ_symm_tup (t ++ [b])
      have hs'_eq : φ (.tup s') = .tup (t ++ [b]) := by rw [← hs', φ.apply_symm_apply]
      have hcov : ∃ a, s' = s ++ [a] := by
        rw [tup_covers_iff c₁]
        obtain ⟨h1, h2, h3⟩ := (tup_covers_iff c₂ t (t ++ [b])).mp ⟨b, rfl⟩
        refine ⟨by rw [← hφ_le, hst, hs'_eq]; exact h1,
          fun h => h2 (by
            have := congrArg φ (congrArg FSNode.tup h)
            rw [hst, hs'_eq] at this; injection this),
          fun v hsv hvs' => ?_⟩
        obtain ⟨u, hu⟩ := hφ_tup v
        rcases h3 u (by rw [← hst, ← hu, hφ_le]; exact hsv)
            (by rw [← hu, ← hs'_eq, hφ_le]; exact hvs') with rfl | rfl
        · left; have := φ.injective (hu.trans hst.symm); injection this
        · right; have := φ.injective (hu.trans hs'_eq.symm); injection this
      obtain ⟨a, rfl⟩ := hcov; exact ⟨a, hs'_eq⟩
    -- Back-and-forth construction of nested pairs `(s_m, t_m)` of length `m`.
    let chain := fsChain φ hφ_nil hfwd hbwd
    have hlen1 : ∀ m, (chain m).1.1.length = m := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        change (fsChain φ hφ_nil hfwd hbwd (m + 1)).1.1.length = m + 1
        rw [fsChain]; dsimp only
        split_ifs <;> simp [ih, chain]
    have hlen2 : ∀ m, (chain m).1.2.length = m := fun m => (chain m).2.1.symm.trans (hlen1 m)
    have hpref1 : ∀ {m k}, m ≤ k → (chain m).1.1 <+: (chain k).1.1 := by
      intro m k hmk
      induction hmk with
      | refl => exact List.prefix_refl _
      | step _ ih =>
        refine ih.trans ?_
        change (chain _).1.1 <+: (fsChain φ hφ_nil hfwd hbwd (_ + 1)).1.1
        rw [fsChain]; dsimp only
        split_ifs <;> exact List.prefix_append _ _
    have hpref2 : ∀ {m k}, m ≤ k → (chain m).1.2 <+: (chain k).1.2 := by
      intro m k hmk
      induction hmk with
      | refl => exact List.prefix_refl _
      | step _ ih =>
        refine ih.trans ?_
        change (chain _).1.2 <+: (fsChain φ hφ_nil hfwd hbwd (_ + 1)).1.2
        rw [fsChain]; dsimp only
        split_ifs <;> exact List.prefix_append _ _
    have hget1_mono : ∀ {m k i} (hmk : m ≤ k) (hi : i < m),
        (chain m).1.1[i]'(by rw [hlen1]; exact hi) =
        (chain k).1.1[i]'(by rw [hlen1]; omega) := fun hmk hi =>
      List.IsPrefix.getElem (hpref1 hmk) (by rw [hlen1]; exact hi)
    have hget2_mono : ∀ {m k i} (hmk : m ≤ k) (hi : i < m),
        (chain m).1.2[i]'(by rw [hlen2]; exact hi) =
        (chain k).1.2[i]'(by rw [hlen2]; omega) := fun hmk hi =>
      List.IsPrefix.getElem (hpref2 hmk) (by rw [hlen2]; exact hi)
    have heven_val : ∀ a, (chain (2 * a + 1)).1.1[2 * a]'(by rw [hlen1]; omega) = a := fun a => by
      have hm0 : (2 * a) % 2 = 0 := by omega
      have hd : (2 * a) / 2 = a := by omega
      have h1 : (chain (2 * a + 1)).1.1 = (chain (2 * a)).1.1 ++ [a] := by
        change (fsChain φ hφ_nil hfwd hbwd (2 * a + 1)).1.1 = _
        rw [fsChain]; simp only [hm0, ↓reduceIte, hd]; rfl
      have hlen_a : (chain (2 * a)).1.1.length = 2 * a := hlen1 (2 * a)
      simp only [h1]
      rw [List.getElem_append_right (by omega)]
      simp [hlen_a]
    have hodd_val : ∀ b,
        (chain (2 * b + 2)).1.2[2 * b + 1]'(by rw [hlen2]; omega) = b := fun b => by
      have hm1 : ¬ (2 * b + 1) % 2 = 0 := by omega
      have hd : (2 * b + 1) / 2 = b := by omega
      have h1 : (chain (2 * b + 2)).1.2 = (chain (2 * b + 1)).1.2 ++ [b] := by
        change (fsChain φ hφ_nil hfwd hbwd (2 * b + 1 + 1)).1.2 = _
        rw [fsChain]; simp only [hm1, ↓reduceIte, hd]; rfl
      have hlen_b : (chain (2 * b + 1)).1.2.length = 2 * b + 1 := hlen2 (2 * b + 1)
      simp only [h1]
      rw [List.getElem_append_right (by omega)]
      simp [hlen_b]
    have hsig_eq : ∀ m, tupleSig c₁ (chain m).1.1 = tupleSig c₂ (chain m).1.2 := fun m => by
      have hcode := hφ_code (chain m).1.1 (chain m).1.2 (chain m).2.2
      simp only [tupleCode, Nat.add_left_cancel_iff] at hcode
      exact Encodable.encode_injective hcode
    let g : ℕ → ℕ := fun a => (chain (2 * a + 1)).1.2[2 * a]'(by rw [hlen2 (2 * a + 1)]; omega)
    let gInv : ℕ → ℕ := fun b =>
      (chain (2 * b + 2)).1.1[2 * b + 1]'(by rw [hlen1 (2 * b + 2)]; omega)
    have hleft : Function.LeftInverse gInv g := by
      intro a
      let M := max (2 * a + 1) (2 * g a + 2)
      have h1 := (tupleSig_eq_iff_getElem (chain M).2.1 (hsig_eq M) (2 * a) (2 * g a + 1)
        (by rw [hlen1]; omega) (by rw [hlen1]; omega)).1
      have h2a : (chain M).1.2[2 * a]'(by rw [hlen2]; omega) = g a :=
        (hget2_mono (le_max_left _ _) (by omega)).symm
      have h2b : (chain M).1.2[2 * g a + 1]'(by rw [hlen2]; omega) = g a := by
        rw [← hget2_mono (le_max_right _ _) (by omega)]; exact hodd_val (g a)
      have h1a : (chain M).1.1[2 * a]'(by rw [hlen1]; omega) = a := by
        rw [← hget1_mono (le_max_left _ _) (by omega)]; exact heven_val a
      have h1b : (chain M).1.1[2 * g a + 1]'(by rw [hlen1]; omega) = gInv (g a) :=
        (hget1_mono (le_max_right _ _) (by omega)).symm
      rw [h1a, h1b, h2a, h2b] at h1
      exact (h1.mpr rfl).symm
    have hright : Function.RightInverse gInv g := by
      intro b
      let M := max (2 * gInv b + 1) (2 * b + 2)
      have h1 := (tupleSig_eq_iff_getElem (chain M).2.1 (hsig_eq M) (2 * gInv b) (2 * b + 1)
        (by rw [hlen1]; omega) (by rw [hlen1]; omega)).1
      have h1a : (chain M).1.1[2 * gInv b]'(by rw [hlen1]; omega) = gInv b := by
        rw [← hget1_mono (le_max_left _ _) (by omega)]; exact heven_val (gInv b)
      have h1b : (chain M).1.1[2 * b + 1]'(by rw [hlen1]; omega) = gInv b :=
        (hget1_mono (le_max_right _ _) (by omega)).symm
      have h2a : (chain M).1.2[2 * gInv b]'(by rw [hlen2]; omega) = g (gInv b) :=
        (hget2_mono (le_max_left _ _) (by omega)).symm
      have h2b : (chain M).1.2[2 * b + 1]'(by rw [hlen2]; omega) = b := by
        rw [← hget2_mono (le_max_right _ _) (by omega)]; exact hodd_val b
      rw [h1a, h1b, h2a, h2b] at h1
      exact h1.mp rfl
    let π : Equiv.Perm ℕ := ⟨g, gInv, hleft, hright⟩
    rw [isoSetoid_iff_exists_perm_smul_eq]
    refine ⟨π, ?_⟩
    ext a
    induction a using Atom.induction_adjAtom with
    | h u v =>
      have hu : u = π (π⁻¹ u) := (π.apply_symm_apply u).symm
      have hv : v = π (π⁻¹ v) := (π.apply_symm_apply v).symm
      rw [hu, hv, eval_perm_smul_adjAtom]
      simp only [Equiv.symm_apply_apply]
      let a₁ := π⁻¹ u; let a₂ := π⁻¹ v
      let M := max (2 * a₁ + 1) (2 * a₂ + 1)
      have hadj := (tupleSig_eq_iff_getElem (chain M).2.1 (hsig_eq M) (2 * a₁) (2 * a₂)
        (by rw [hlen1]; omega) (by rw [hlen1]; omega)).2
      have h1a : (chain M).1.1[2 * a₁]'(by rw [hlen1]; omega) = a₁ := by
        rw [← hget1_mono (le_max_left _ _) (by omega)]; exact heven_val a₁
      have h1b : (chain M).1.1[2 * a₂]'(by rw [hlen1]; omega) = a₂ := by
        rw [← hget1_mono (le_max_right _ _) (by omega)]; exact heven_val a₂
      have h2a : (chain M).1.2[2 * a₁]'(by rw [hlen2]; omega) = π a₁ :=
        (hget2_mono (le_max_left _ _) (by omega)).symm
      have h2b : (chain M).1.2[2 * a₂]'(by rw [hlen2]; omega) = π a₂ :=
        (hget2_mono (le_max_right _ _) (by omega)).symm
      rw [h1a, h1b, h2a, h2b] at hadj
      exact hadj

/-- **Friedman–Stanley Borel reduction**: `AllGraphs` Borel reduces to `CotreeClass`. -/
theorem borelReducibleClass_allGraphs_cotreeClass :
    BorelReducibleClass AllGraphs CotreeClass :=
  BorelReducibleClass.of_ambient fsConfig measurable_fsConfig
    (fun c _ => fsConfig_mem_cotreeClass c)
    (fun c₁ _ c₂ _ => iso_fsConfig_iff c₁ c₂)

/-- **Theorem 4.3 (`theorem:cographborelcomplete`)**: The class of countable cographs
`FreeClass (pathGraph 4)` is on top for Borel reducibility (`OnTopBorel`). -/
theorem onTopBorel_free_pathGraph_four : OnTopBorel (FreeClass (pathGraph 4)) :=
  allGraphs_onTopBorel.of_borelReducible
    (borelReducibleClass_allGraphs_cotreeClass.trans
      bbfReducible_cotreeClass_free_pathGraph_four.toBorelReducibleClass)

end FriedmanStanley

end Papers.arxiv_2512_09832
