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

public import Papers.arxiv_2512_09832.ComputableFunctors

/-!
# Rigid Graph Coding Base: Slots, Fixed Vertex Encoding, and Local Gadget Adjacency

This module provides the fixed-vertex-set coding substrate for `GraphCodingGeometry.lean` and
`GraphCoding.lean`:

- `AllGraphs`: the isomorphism-invariant class of all countable simple graphs on `ℕ`.
- `CodeSlot`, `slotEncode`/`slotDecode`, `cumSize`, `gadFindSlot`, `CodeVertex`,
  `codeVertexEquiv : CodeVertex ≃ ℕ` placing domain vertices `dom v` at `2 * v` and rigid
  triangle-chain gadgets at odd numbers.
- `localAdjDir`, `localAdj`, zone neighbor lemmas, `codeSimpleGraph O`, `codeGraphConfig O`, and
  the `S_∞`-equivariant permutation map `mapCodePerm`.
-/

public section

open FirstOrder FirstOrder.Language MeasureTheory SimpleGraph TauCeti
open TauCeti.RelationalConfiguration
open scoped Pointwise

namespace Papers.arxiv_2512_09832

/-! ### 1. The class of all countable simple graphs -/

/-- The class of all countable simple graphs on `ℕ`. -/
@[expose] def AllGraphs : Set (RelationalConfiguration Language.graph ℕ) :=
  {c | IsSimpleGraph c}

theorem eval_perm_smul_adjAtom (f : Equiv.Perm ℕ)
    (c : RelationalConfiguration Language.graph ℕ) (u v : ℕ) :
    (f • c).eval (adjAtom u v) = c.eval (adjAtom (f.symm u) (f.symm v)) := by
  rw [eval_perm_smul, adjAtom_map]

theorem isomorphismInvariant_allGraphs : IsomorphismInvariant AllGraphs := by
  rw [isomorphismInvariant_iff]
  intro c d hcd hc
  obtain ⟨f, rfl⟩ := isoSetoid_iff_exists_perm_smul_eq.mp hcd
  rw [AllGraphs, Set.mem_ofPred_eq, isSimpleGraph_iff]
  have ⟨hsym, hloop⟩ := isSimpleGraph_iff.mp hc
  exact ⟨fun u v => by simpa [eval_perm_smul_adjAtom] using hsym (f.symm u) (f.symm v),
    fun v => by simpa [eval_perm_smul_adjAtom] using hloop (f.symm v)⟩

/-! ### 2. Slots, fixed vertex type `CodeVertex`, and primitive-recursive bijection -/

section CodingBase

/-- A coding slot: `.inl (r, v)` represents arity-0 code `(r, [])` anchored at `dom v`;
`.inr (r, v, rest)` represents nonempty tuple `(r, v :: rest)`. -/
abbrev CodeSlot : Type := Sum (ℕ × ℕ) (ℕ × ℕ × List ℕ)

/-- The nonempty domain-vertex tuple attached to a slot `σ`. -/
@[expose] def slotTup : CodeSlot → List ℕ
  | .inl (_, v) => [v]
  | .inr (_, v, rest) => v :: rest

/-- Length `m ≥ 1` of `slotTup σ`. -/
@[expose] def slotM (σ : CodeSlot) : ℕ := (slotTup σ).length

theorem slotM_pos (σ : CodeSlot) : 0 < slotM σ := by
  cases σ with
  | inl _ => simp [slotM, slotTup]
  | inr _ => simp [slotM, slotTup]

/-- Chain length `k ≥ 2` uniquely encoding `(r, tag, m)` of a slot `σ`. -/
@[expose] def slotK : CodeSlot → ℕ
  | .inl (r, _) => 2 * Nat.pair r 0 + 2
  | .inr (r, _, rest) => 2 * Nat.pair r (rest.length + 1) + 2

theorem slotK_ge_two (σ : CodeSlot) : 2 ≤ slotK σ := by
  cases σ <;> simp [slotK]

/-- The oracle index in `atomicDiag c` encoded by slot `σ`. -/
@[expose] def slotQuery : CodeSlot → ℕ
  | .inl (r, _) => Nat.pair r (Encodable.encode ([] : List ℕ))
  | .inr (r, v, rest) => Nat.pair r (Encodable.encode (v :: rest))

/-- Total number of gadget vertices in slot `σ`: `2m + 2k + 7`. -/
@[expose] def slotSize (σ : CodeSlot) : ℕ := 2 * slotM σ + 2 * slotK σ + 7

theorem slotSize_pos (σ : CodeSlot) : 0 < slotSize σ := by
  dsimp only [slotSize]; omega

theorem slot_eq_of_slotK_of_slotTup {σ₁ σ₂ : CodeSlot}
    (hk : slotK σ₁ = slotK σ₂) (ht : slotTup σ₁ = slotTup σ₂) : σ₁ = σ₂ := by
  rcases σ₁ with ⟨r₁, v₁⟩ | ⟨r₁, v₁, rest₁⟩ <;> rcases σ₂ with ⟨r₂, v₂⟩ | ⟨r₂, v₂, rest₂⟩
  · simp only [slotK, slotTup, List.cons.injEq, and_true] at hk ht
    have hr := congrArg (fun p => p.unpair.1) (show Nat.pair r₁ 0 = Nat.pair r₂ 0 by omega)
    simp only [Nat.unpair_pair] at hr
    rw [hr, ht]
  · simp only [slotK] at hk
    have h2 := congrArg (fun p => p.unpair.2)
      (show Nat.pair r₁ 0 = Nat.pair r₂ (rest₂.length + 1) by omega)
    simp only [Nat.unpair_pair] at h2; omega
  · simp only [slotK] at hk
    have h2 := congrArg (fun p => p.unpair.2)
      (show Nat.pair r₁ (rest₁.length + 1) = Nat.pair r₂ 0 by omega)
    simp only [Nat.unpair_pair] at h2; omega
  · simp only [slotK, slotTup, List.cons.injEq] at hk ht
    have hr := congrArg (fun p => p.unpair.1)
      (show Nat.pair r₁ (rest₁.length + 1) = Nat.pair r₂ (rest₂.length + 1) by omega)
    simp only [Nat.unpair_pair] at hr
    rw [hr, ht.1, ht.2]

theorem slotM_eq_of_slotK_eq {σ₁ σ₂ : CodeSlot} (hk : slotK σ₁ = slotK σ₂) :
    slotM σ₁ = slotM σ₂ := by
  rcases σ₁ with ⟨r₁, v₁⟩ | ⟨r₁, v₁, rest₁⟩ <;> rcases σ₂ with ⟨r₂, v₂⟩ | ⟨r₂, v₂, rest₂⟩
  · rfl
  · simp only [slotK] at hk
    have h2 := congrArg (fun p => p.unpair.2)
      (show Nat.pair r₁ 0 = Nat.pair r₂ (rest₂.length + 1) by omega)
    simp only [Nat.unpair_pair] at h2; omega
  · simp only [slotK] at hk
    have h2 := congrArg (fun p => p.unpair.2)
      (show Nat.pair r₁ (rest₁.length + 1) = Nat.pair r₂ 0 by omega)
    simp only [Nat.unpair_pair] at h2; omega
  · simp only [slotK] at hk
    have h2 := congrArg (fun p => p.unpair.2)
      (show Nat.pair r₁ (rest₁.length + 1) = Nat.pair r₂ (rest₂.length + 1) by omega)
    simp only [Nat.unpair_pair] at h2
    simp only [slotM, slotTup, List.length_cons]
    exact h2

/-- Action of a permutation `f : Equiv.Perm ℕ` on slots. -/
@[expose] def mapSlot (f : Equiv.Perm ℕ) : CodeSlot → CodeSlot
  | .inl (r, v) => .inl (r, f v)
  | .inr (r, v, rest) => .inr (r, f v, rest.map f)

@[simp] theorem mapSlot_one (σ : CodeSlot) : mapSlot 1 σ = σ := by
  cases σ with
  | inl _ => rfl
  | inr _ => simp [mapSlot]

@[simp] theorem mapSlot_mul (g f : Equiv.Perm ℕ) (σ : CodeSlot) :
    mapSlot (g * f) σ = mapSlot g (mapSlot f σ) := by
  cases σ with
  | inl _ => rfl
  | inr _ => simp [mapSlot, List.map_map]

@[simp] theorem slotTup_mapSlot (f : Equiv.Perm ℕ) (σ : CodeSlot) :
    slotTup (mapSlot f σ) = (slotTup σ).map f := by
  cases σ <;> simp [mapSlot, slotTup]

@[simp] theorem slotM_mapSlot (f : Equiv.Perm ℕ) (σ : CodeSlot) :
    slotM (mapSlot f σ) = slotM σ := by simp [slotM]

@[simp] theorem slotK_mapSlot (f : Equiv.Perm ℕ) (σ : CodeSlot) :
    slotK (mapSlot f σ) = slotK σ := by cases σ <;> simp [mapSlot, slotK]

@[simp] theorem slotSize_mapSlot (f : Equiv.Perm ℕ) (σ : CodeSlot) :
    slotSize (mapSlot f σ) = slotSize σ := by simp [slotSize]

theorem atomicDiag_slotQuery_mapSlot {L : Language.{0, 0}} [Encodable (Σ n, L.Relations n)]
    {c d : RelationalConfiguration L ℕ} {f : Equiv.Perm ℕ} (hf : f • c = d) (σ : CodeSlot) :
    atomicDiag d (slotQuery (mapSlot f σ)) = atomicDiag c (slotQuery σ) := by
  cases σ with
  | inl p =>
    rcases p with ⟨r, v⟩
    simpa [mapSlot, slotQuery] using (atomicDiag_smul_eq hf r []).symm
  | inr p =>
    rcases p with ⟨r, v, rest⟩
    simpa [mapSlot, slotQuery] using (atomicDiag_smul_eq hf r (v :: rest)).symm

/-- Primitive-recursive encoding of `CodeSlot` into `ℕ`. -/
@[expose] def slotEncode : CodeSlot → ℕ
  | .inl (r, v) => 2 * Nat.pair r v
  | .inr (r, v, rest) => 2 * Nat.pair r (Nat.pair v (Encodable.encode rest)) + 1

/-- Primitive-recursive decoding of `ℕ` to `CodeSlot`. -/
@[expose] def slotDecode (n : ℕ) : CodeSlot :=
  if n % 2 = 0 then
    .inl (n / 2).unpair
  else
    let p := (n / 2).unpair
    let q := p.2.unpair
    .inr (p.1, q.1, Denumerable.ofNat (List ℕ) q.2)

@[simp] theorem slotDecode_slotEncode (σ : CodeSlot) : slotDecode (slotEncode σ) = σ := by
  cases σ with
  | inl p => rcases p with ⟨r, v⟩; simp [slotEncode, slotDecode]
  | inr p =>
    rcases p with ⟨r, v, rest⟩
    have hmod : (2 * Nat.pair r (Nat.pair v (Encodable.encode rest)) + 1) % 2 = 1 := by omega
    have hdiv : (2 * Nat.pair r (Nat.pair v (Encodable.encode rest)) + 1) / 2 =
        Nat.pair r (Nat.pair v (Encodable.encode rest)) := by omega
    simp [slotEncode, slotDecode, hmod, hdiv]

@[simp] theorem slotEncode_slotDecode (n : ℕ) : slotEncode (slotDecode n) = n := by
  dsimp only [slotDecode]
  split_ifs with h
  · dsimp only [slotEncode]; rw [Nat.pair_unpair]; omega
  · dsimp only [slotEncode]; rw [Denumerable.encode_ofNat, Nat.pair_unpair, Nat.pair_unpair]; omega

/-- Cumulative vertex count of slots `0, ..., s - 1`. -/
@[expose] def cumSize : ℕ → ℕ
  | 0 => 0
  | s + 1 => cumSize s + slotSize (slotDecode s)

theorem cumSize_strictMono : StrictMono cumSize :=
  strictMono_nat_of_lt_succ fun s => by
    have := slotSize_pos (slotDecode s); dsimp only [cumSize]; omega

theorem le_cumSize (s : ℕ) : s ≤ cumSize s := by
  induction s with
  | zero => exact le_rfl
  | succ s ih => have := slotSize_pos (slotDecode s); dsimp only [cumSize]; omega

/-- Bounded-search helper finding the unique `s ≤ k` with `cumSize s ≤ q < cumSize (s + 1)`. -/
@[expose] def gadFindSlotAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, q => if q < cumSize (k + 1) then gadFindSlotAux k q else k + 1

/-- Find the unique slot code `s` containing gadget offset `q`. -/
@[expose] def gadFindSlot (q : ℕ) : ℕ := gadFindSlotAux q q

private theorem gadFindSlotAux_spec (k q : ℕ) (hq : q < cumSize (k + 1)) :
    cumSize (gadFindSlotAux k q) ≤ q ∧ q < cumSize (gadFindSlotAux k q + 1) := by
  induction k with
  | zero => exact ⟨Nat.zero_le _, hq⟩
  | succ k ih =>
    dsimp only [gadFindSlotAux]
    split_ifs with h
    · exact ih h
    · exact ⟨Nat.le_of_not_lt h, hq⟩

theorem gadFindSlot_spec (q : ℕ) :
    cumSize (gadFindSlot q) ≤ q ∧ q < cumSize (gadFindSlot q + 1) :=
  gadFindSlotAux_spec q q (by have := le_cumSize (q + 1); omega)

theorem gadFindSlot_eq_of_bounds {q s : ℕ} (h1 : cumSize s ≤ q) (h2 : q < cumSize (s + 1)) :
    gadFindSlot q = s := by
  obtain ⟨ha, hb⟩ := gadFindSlot_spec q
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := cumSize_strictMono.monotone (show gadFindSlot q + 1 ≤ s from hlt); omega
  · have := cumSize_strictMono.monotone (show s + 1 ≤ gadFindSlot q from hgt); omega

/-- Fixed vertex type of the coded graph: domain vertices `dom v` and gadget vertices `gad σ i`. -/
inductive CodeVertex : Type where
  | dom (v : ℕ)
  | gad (σ : CodeSlot) (idx : Fin (slotSize σ))
  deriving DecidableEq

private theorem codeVertex_gad_ext {σ₁ σ₂ : CodeSlot} (hσ : σ₁ = σ₂)
    {i₁ : Fin (slotSize σ₁)} {i₂ : Fin (slotSize σ₂)} (hi : i₁.1 = i₂.1) :
    CodeVertex.gad σ₁ i₁ = CodeVertex.gad σ₂ i₂ := by
  subst hσ; congr 1; exact Fin.ext hi

/-- Explicit bijection `CodeVertex ≃ ℕ` placing `dom v` at `2 * v` and `gad σ idx` at odd
numbers. -/
@[expose] def codeVertexEquiv : CodeVertex ≃ ℕ where
  toFun
    | .dom v => 2 * v
    | .gad σ idx => 2 * (cumSize (slotEncode σ) + idx.1) + 1
  invFun n :=
    if n % 2 = 0 then
      .dom (n / 2)
    else
      .gad (slotDecode (gadFindSlot (n / 2))) ⟨n / 2 - cumSize (gadFindSlot (n / 2)), by
        have ⟨h1, h2⟩ := gadFindSlot_spec (n / 2)
        dsimp only [cumSize] at h1 h2 ⊢; omega⟩
  left_inv u := by
    cases u with
    | dom v => simp
    | gad σ idx =>
      have hmod : (2 * (cumSize (slotEncode σ) + idx.1) + 1) % 2 = 1 := by omega
      have hdiv : (2 * (cumSize (slotEncode σ) + idx.1) + 1) / 2 =
          cumSize (slotEncode σ) + idx.1 := by omega
      have hfind : gadFindSlot (cumSize (slotEncode σ) + idx.1) = slotEncode σ := by
        apply gadFindSlot_eq_of_bounds (Nat.le_add_right _ _)
        dsimp only [cumSize]; rw [slotDecode_slotEncode]; omega
      dsimp only
      simp only [hmod, one_ne_zero, ↓reduceIte, hdiv, hfind]
      apply codeVertex_gad_ext (by rw [hdiv, hfind, slotDecode_slotEncode])
      exact Nat.add_sub_cancel_left _ _
  right_inv n := by
    by_cases h : n % 2 = 0
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte, slotEncode_slotDecode]
      have hle := (gadFindSlot_spec (n / 2)).1
      omega

@[simp] theorem codeVertexEquiv_dom (v : ℕ) : codeVertexEquiv (.dom v) = 2 * v := rfl

@[simp] theorem codeVertexEquiv_symm_even (v : ℕ) : codeVertexEquiv.symm (2 * v) = .dom v := by
  rw [← codeVertexEquiv_dom v, Equiv.symm_apply_apply]

/-! ### 3. Local gadget adjacency and fast zone-neighbor lemmas -/

/-- Directed (`i < j`) internal edges of a slot gadget with parameters `(m, k, b)`. -/
@[expose] def localAdjDir (m k : ℕ) (b : Bool) (i j : ℕ) : Prop :=
  (i < m ∧ j = m + i) ∨
  (m ≤ i ∧ i + 1 < 2 * m ∧ j = i + 1) ∨
  (i = m ∧ j = 2 * m) ∨
  (∃ r < k, i = 2 * m + r ∧ j = 2 * m + r + 1) ∨
  (∃ r < k, (i = 2 * m + r ∨ i = 2 * m + r + 1) ∧ j = 2 * m + k + 1 + r) ∨
  (i = 2 * m + k ∧ (j = 2 * m + 2 * k + 1 ∨ j = 2 * m + 2 * k + 2)) ∨
  (i = 2 * m + 2 * k + 1 ∧
    (j = 2 * m + 2 * k + 2 ∨ j = 2 * m + 2 * k + 3 ∨ j = 2 * m + 2 * k + 4)) ∨
  (i = 2 * m + 2 * k + 2 ∧ j = 2 * m + 2 * k + 3) ∨
  (i = 2 * m + 2 * k + 3 ∧ (j = 2 * m + 2 * k + 4 ∨ j = 2 * m + 2 * k + 5)) ∨
  (i = 2 * m + 2 * k + 4 ∧ (j = 2 * m + 2 * k + 5 ∨ j = 2 * m + 2 * k + 6)) ∨
  (i = 2 * m + 2 * k + 5 ∧ j = 2 * m + 2 * k + 6) ∨
  (b = true ∧ i = 2 * m + 2 * k + 2 ∧ j = 2 * m + 2 * k + 6)

instance (m k : ℕ) (b : Bool) (i j : ℕ) : Decidable (localAdjDir m k b i j) := by
  unfold localAdjDir; infer_instance

/-- Symmetrized internal gadget adjacency. -/
@[expose] def localAdj (m k : ℕ) (b : Bool) (i j : ℕ) : Prop :=
  localAdjDir m k b i j ∨ localAdjDir m k b j i

instance (m k : ℕ) (b : Bool) (i j : ℕ) : Decidable (localAdj m k b i j) := by
  unfold localAdj; infer_instance

theorem localAdjDir_lt {m k : ℕ} (hm : 0 < m) {b : Bool} {i j : ℕ}
    (h : localAdjDir m k b i j) : i < j := by
  rcases h with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨r, hr, _, _⟩ |
    ⟨r, hr, _ | _, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _ | _⟩ |
    ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega

theorem localAdj_symm {m k : ℕ} {b : Bool} {i j : ℕ} (h : localAdj m k b i j) :
    localAdj m k b j i := h.symm

theorem localAdj_irrefl {m k : ℕ} (hm : 0 < m) {b : Bool} (i : ℕ) : ¬ localAdj m k b i i := by
  rintro (h | h) <;> exact absurd (localAdjDir_lt hm h) (lt_irrefl _)

theorem localAdj_mono_bool {m k : ℕ} {b : Bool} {i j : ℕ} (h : localAdj m k false i j) :
    localAdj m k b i j := by
  have hdir : ∀ x y, localAdjDir m k false x y → localAdjDir m k b x y := by
    intro x y hxy
    rcases hxy with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | ⟨hb, _⟩
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (.inl h1))
    · exact .inr (.inr (.inr (.inl h1)))
    · exact .inr (.inr (.inr (.inr (.inl h1))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h1)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h1))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h1)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h1))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h1)))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h1))))))))))
    · cases hb
  rcases h with h | h
  · exact .inl (hdir _ _ h)
  · exact .inr (hdir _ _ h)

-- Fast individual zone-neighbor lemmas (each splits only once instead of 264 times!).
theorem localAdj_bridge {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) {b : Bool} {i j : ℕ}
    (h : localAdj m k b i j) (hi : i < m) : j = m + i := by
  rcases h with hd | hd <;>
    (rcases hd with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨r, hr, _, _⟩ |
      ⟨r, hr, _ | _, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _ | _⟩ |
      ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)

theorem localAdj_spine {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) {b : Bool} {i j : ℕ}
    (h : localAdj m k b i j) (hi1 : m ≤ i) (hi2 : i < 2 * m) :
    j = i - m ∨ (m < i ∧ j = i - 1) ∨ (i + 1 < 2 * m ∧ j = i + 1) ∨ (i = m ∧ j = 2 * m) := by
  rcases h with hd | hd <;>
    (rcases hd with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨r, hr, _, _⟩ |
      ⟨r, hr, _ | _, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _ | _⟩ |
      ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)

theorem localAdj_tBase {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) {b : Bool} {i j : ℕ}
    (h : localAdj m k b i j) (hi1 : 2 * m ≤ i) (hi2 : i < 2 * m + k) :
    (i = 2 * m ∧ j = m) ∨ (2 * m < i ∧ j = i - 1) ∨ j = i + 1 ∨
    (2 * m < i ∧ j = i + k) ∨ j = i + k + 1 := by
  rcases h with hd | hd <;>
    (rcases hd with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨r, hr, _, _⟩ |
      ⟨r, hr, _ | _, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _ | _⟩ |
      ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)

theorem localAdj_tEnd {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) {b : Bool} {i j : ℕ}
    (h : localAdj m k b i j) (hi : i = 2 * m + k) :
    j = 2 * m + k - 1 ∨ j = 2 * m + 2 * k ∨ j = 2 * m + 2 * k + 1 ∨ j = 2 * m + 2 * k + 2 := by
  rcases h with hd | hd <;>
    (rcases hd with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨r, hr, _, _⟩ |
      ⟨r, hr, _ | _, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _ | _⟩ |
      ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)

theorem localAdj_pApex {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) {b : Bool} {i j : ℕ}
    (h : localAdj m k b i j) (hi1 : 2 * m + k + 1 ≤ i) (hi2 : i < 2 * m + 2 * k + 1) :
    j = i - k - 1 ∨ j = i - k := by
  rcases h with hd | hd <;>
    (rcases hd with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨r, hr, _, _⟩ |
      ⟨r, hr, _ | _, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _ | _⟩ |
      ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)

theorem localAdj_cap0 {m k : ℕ} (_hm : 0 < m) (hk : 2 ≤ k) {b : Bool} {i j : ℕ}
    (h : localAdj m k b i j) (hi : i = 2 * m + 2 * k + 1) :
    j = 2 * m + k ∨ j = 2 * m + 2 * k + 2 ∨ j = 2 * m + 2 * k + 3 ∨ j = 2 * m + 2 * k + 4 := by
  rcases h with hd | hd <;>
    (rcases hd with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨r, hr, _, _⟩ |
      ⟨r, hr, _ | _, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _ | _⟩ |
      ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)

theorem localAdj_cap1 {m k : ℕ} (_hm : 0 < m) (hk : 2 ≤ k) {b : Bool} {i j : ℕ}
    (h : localAdj m k b i j) (hi : i = 2 * m + 2 * k + 2) :
    j = 2 * m + k ∨ j = 2 * m + 2 * k + 1 ∨ j = 2 * m + 2 * k + 3 ∨
    (b = true ∧ j = 2 * m + 2 * k + 6) := by
  rcases h with hd | hd <;>
    (rcases hd with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨r, hr, _, _⟩ |
      ⟨r, hr, _ | _, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _ | _⟩ |
      ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _⟩ | ⟨hb, h1, h2⟩ <;>
      first | omega | exact Or.inr (Or.inr (Or.inr ⟨hb, by omega⟩)))

theorem localAdj_cap2 {m k : ℕ} (_hm : 0 < m) (hk : 2 ≤ k) {b : Bool} {i j : ℕ}
    (h : localAdj m k b i j) (hi : i = 2 * m + 2 * k + 3) :
    j = 2 * m + 2 * k + 1 ∨ j = 2 * m + 2 * k + 2 ∨ j = 2 * m + 2 * k + 4 ∨
    j = 2 * m + 2 * k + 5 := by
  rcases h with hd | hd <;>
    (rcases hd with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨r, hr, _, _⟩ |
      ⟨r, hr, _ | _, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _ | _⟩ |
      ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)

theorem localAdj_cap3 {m k : ℕ} (_hm : 0 < m) (hk : 2 ≤ k) {b : Bool} {i j : ℕ}
    (h : localAdj m k b i j) (hi : i = 2 * m + 2 * k + 4) :
    j = 2 * m + 2 * k + 1 ∨ j = 2 * m + 2 * k + 3 ∨ j = 2 * m + 2 * k + 5 ∨
    j = 2 * m + 2 * k + 6 := by
  rcases h with hd | hd <;>
    (rcases hd with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨r, hr, _, _⟩ |
      ⟨r, hr, _ | _, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _ | _⟩ |
      ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)

theorem localAdj_cap4 {m k : ℕ} (_hm : 0 < m) (hk : 2 ≤ k) {b : Bool} {i j : ℕ}
    (h : localAdj m k b i j) (hi : i = 2 * m + 2 * k + 5) :
    j = 2 * m + 2 * k + 3 ∨ j = 2 * m + 2 * k + 4 ∨ j = 2 * m + 2 * k + 6 := by
  rcases h with hd | hd <;>
    (rcases hd with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨r, hr, _, _⟩ |
      ⟨r, hr, _ | _, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _ | _⟩ |
      ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)

theorem localAdj_cap5 {m k : ℕ} (_hm : 0 < m) (hk : 2 ≤ k) {b : Bool} {i j : ℕ}
    (h : localAdj m k b i j) (hi : i = 2 * m + 2 * k + 6) :
    (b = true ∧ j = 2 * m + 2 * k + 2) ∨ j = 2 * m + 2 * k + 4 ∨ j = 2 * m + 2 * k + 5 := by
  rcases h with hd | hd <;>
    (rcases hd with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨r, hr, _, _⟩ |
      ⟨r, hr, _ | _, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _ | _⟩ |
      ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _⟩ | ⟨hb, h1, h2⟩ <;>
      first | omega | exact Or.inl ⟨hb, by omega⟩)

/-! ### 4. Coded simple graph configuration and permutation equivariance -/

/-- Full adjacency relation on `CodeVertex` parameterized by an arbitrary oracle `O : ℕ → ℕ`. -/
@[expose] def codeAdj (O : ℕ → ℕ) : CodeVertex → CodeVertex → Prop
  | .dom _, .dom _ => False
  | .dom v, .gad σ idx => idx.1 < slotM σ ∧ (slotTup σ)[idx.1]? = some v
  | .gad σ idx, .dom v => idx.1 < slotM σ ∧ (slotTup σ)[idx.1]? = some v
  | .gad σ₁ idx₁, .gad σ₂ idx₂ =>
    σ₁ = σ₂ ∧ localAdj (slotM σ₁) (slotK σ₁) (decide (O (slotQuery σ₁) ≠ 0)) idx₁.1 idx₂.1

/-- The coded simple graph on `CodeVertex` associated to oracle `O : ℕ → ℕ`. -/
@[expose] def codeSimpleGraph (O : ℕ → ℕ) : SimpleGraph CodeVertex where
  Adj := codeAdj O
  symm := ⟨fun u v h => by
    cases u <;> cases v
    · exact h
    · exact h
    · exact h
    · rcases h with ⟨rfl, hadj⟩; exact ⟨rfl, localAdj_symm hadj⟩⟩
  loopless := ⟨fun u h => by
    cases u with
    | dom _ => exact h
    | gad σ idx => exact localAdj_irrefl (slotM_pos σ) idx.1 h.2⟩

/-- The coded simple graph configuration on `ℕ` for oracle `O : ℕ → ℕ`. -/
noncomputable def codeGraphConfig (O : ℕ → ℕ) : RelationalConfiguration Language.graph ℕ :=
  ((codeSimpleGraph O).comap codeVertexEquiv.symm).toRelationalConfiguration

theorem codeGraphConfig_mem_allGraphs (O : ℕ → ℕ) : codeGraphConfig O ∈ AllGraphs :=
  SimpleGraph.isSimpleGraph_toRelationalConfiguration _

theorem codeGraphConfig_adj_iff (O : ℕ → ℕ) (u v : ℕ) :
    (codeGraphConfig O).eval (adjAtom u v) = true ↔
      codeAdj O (codeVertexEquiv.symm u) (codeVertexEquiv.symm v) := by
  simp [codeGraphConfig, SimpleGraph.eval_toRelationalConfiguration_adjAtom, codeSimpleGraph]

/-- Permutation induced on `CodeVertex` by `f : Equiv.Perm ℕ`. -/
@[expose] def mapCodeVertex (f : Equiv.Perm ℕ) : CodeVertex ≃ CodeVertex where
  toFun
    | .dom v => .dom (f v)
    | .gad σ idx => .gad (mapSlot f σ) ⟨idx.1, by rw [slotSize_mapSlot]; exact idx.2⟩
  invFun
    | .dom v => .dom (f.symm v)
    | .gad σ idx => .gad (mapSlot f.symm σ) ⟨idx.1, by rw [slotSize_mapSlot]; exact idx.2⟩
  left_inv u := by
    cases u with
    | dom v => simp
    | gad σ idx =>
      refine codeVertex_gad_ext ?_ rfl
      rw [← mapSlot_mul, show f.symm * f = 1 from inv_mul_cancel f, mapSlot_one]
  right_inv u := by
    cases u with
    | dom v => simp
    | gad σ idx =>
      refine codeVertex_gad_ext ?_ rfl
      rw [← mapSlot_mul, show f * f.symm = 1 from mul_inv_cancel f, mapSlot_one]

/-- Induced permutation on `ℕ` transporting `codeGraphConfig (atomicDiag c)` to
`codeGraphConfig (atomicDiag d)` (depends ONLY on `f`, independent of `c` and `d`). -/
@[expose] def mapCodePerm (f : Equiv.Perm ℕ) : Equiv.Perm ℕ :=
  (codeVertexEquiv.symm.trans (mapCodeVertex f)).trans codeVertexEquiv

@[simp] theorem mapCodePerm_one : mapCodePerm 1 = 1 := by
  ext n
  dsimp only [mapCodePerm, Equiv.trans_apply]
  suffices h : mapCodeVertex 1 (codeVertexEquiv.symm n) = codeVertexEquiv.symm n by
    rw [h, Equiv.apply_symm_apply]; rfl
  cases codeVertexEquiv.symm n with
  | dom _ => rfl
  | gad σ idx => exact codeVertex_gad_ext (mapSlot_one σ) rfl

@[simp] theorem mapCodePerm_mul (g f : Equiv.Perm ℕ) :
    mapCodePerm (g * f) = mapCodePerm g * mapCodePerm f := by
  ext n
  dsimp only [mapCodePerm, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]; congr 1
  cases codeVertexEquiv.symm n with
  | dom _ => rfl
  | gad σ idx => exact codeVertex_gad_ext (mapSlot_mul g f σ) rfl

theorem mapCodePerm_smul_codeGraphConfig {L : Language.{0, 0}} [Encodable (Σ n, L.Relations n)]
    {c d : RelationalConfiguration L ℕ} {f : Equiv.Perm ℕ} (hf : f • c = d) :
    mapCodePerm f • codeGraphConfig (atomicDiag c) = codeGraphConfig (atomicDiag d) := by
  have hsg1 := codeGraphConfig_mem_allGraphs (atomicDiag c)
  have hsg2 := codeGraphConfig_mem_allGraphs (atomicDiag d)
  ext a
  induction a using Atom.induction_atom with
  | h R x =>
    cases R
    have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    have harg : (⇑(Equiv.symm (mapCodePerm f)) ∘ ![x 0, x 1]) =
        ![(mapCodePerm f).symm (x 0), (mapCodePerm f).symm (x 1)] := by
      ext i; fin_cases i <;> rfl
    have hmap : Atom.map (⇑(Equiv.symm (mapCodePerm f)))
          (atom (L := Language.graph) (R := Language.adj) ![x 0, x 1]) =
        atom (L := Language.graph) (R := Language.adj)
          ![(mapCodePerm f).symm (x 0), (mapCodePerm f).symm (x 1)] :=
      (Atom.map_atom (L := Language.graph) (⇑(Equiv.symm (mapCodePerm f))) Language.adj
        ![x 0, x 1]).trans (congrArg (atom (L := Language.graph) (R := Language.adj)) harg)
    rw [hx, eval_perm_smul]
    change (codeGraphConfig (atomicDiag c)).eval
        (Atom.map (⇑(Equiv.symm (mapCodePerm f)))
          (atom (L := Language.graph) (R := Language.adj) ![x 0, x 1])) =
      (codeGraphConfig (atomicDiag d)).eval
        (atom (L := Language.graph) (R := Language.adj) ![x 0, x 1])
    rw [hmap, eval_atom_adj_eq_adjAtom_of_isSimpleGraph hsg1,
      eval_atom_adj_eq_adjAtom_of_isSimpleGraph hsg2, Bool.eq_iff_iff,
      codeGraphConfig_adj_iff, codeGraphConfig_adj_iff]
    have hsym : ∀ u : ℕ, codeVertexEquiv.symm ((mapCodePerm f).symm u) =
        (mapCodeVertex f).symm (codeVertexEquiv.symm u) := fun u => by simp [mapCodePerm]
    rw [hsym, hsym]
    have hfinv : f.symm • d = c := by rw [← hf]; exact inv_smul_smul f c
    cases hu : codeVertexEquiv.symm (x 0) with
    | dom v =>
      cases hv : codeVertexEquiv.symm (x 1) with
      | dom _ => simp [mapCodeVertex, codeAdj]
      | gad σ idx =>
        simp only [mapCodeVertex, Equiv.coe_fn_symm_mk, codeAdj, slotM_mapSlot,
          slotTup_mapSlot, List.getElem?_map]
        constructor
        · rintro ⟨hlt, hget⟩
          refine ⟨hlt, ?_⟩
          cases hopt : (slotTup σ)[idx.1]? with
          | none => simp [hopt] at hget
          | some w =>
            simp only [hopt, Option.map_some, Option.some.injEq] at hget
            rw [f.symm.injective hget]
        · rintro ⟨hlt, hget⟩; exact ⟨hlt, by simp [hget]⟩
    | gad σ idx =>
      cases hv : codeVertexEquiv.symm (x 1) with
      | dom w =>
        simp only [mapCodeVertex, Equiv.coe_fn_symm_mk, codeAdj, slotM_mapSlot,
          slotTup_mapSlot, List.getElem?_map]
        constructor
        · rintro ⟨hlt, hget⟩
          refine ⟨hlt, ?_⟩
          cases hopt : (slotTup σ)[idx.1]? with
          | none => simp [hopt] at hget
          | some v =>
            simp only [hopt, Option.map_some, Option.some.injEq] at hget
            rw [f.symm.injective hget]
        · rintro ⟨hlt, hget⟩; exact ⟨hlt, by simp [hget]⟩
      | gad σ₂ idx₂ =>
        simp only [mapCodeVertex, Equiv.coe_fn_symm_mk, codeAdj, slotM_mapSlot, slotK_mapSlot]
        rw [atomicDiag_slotQuery_mapSlot hfinv σ]
        constructor
        · rintro ⟨hσ, hadj⟩
          have hσ' : σ = σ₂ := by
            have := congrArg (mapSlot f) hσ
            rw [← mapSlot_mul, ← mapSlot_mul, show f * f.symm = 1 from mul_inv_cancel f,
              mapSlot_one, mapSlot_one] at this
            exact this
          exact ⟨hσ', hadj⟩
        · rintro ⟨rfl, hadj⟩; exact ⟨rfl, hadj⟩

theorem slotTup_inl (r v : ℕ) : slotTup (.inl (r, v)) = [v] := rfl
theorem slotTup_inr (r v : ℕ) (rest : List ℕ) : slotTup (.inr (r, v, rest)) = v :: rest := rfl
theorem slotM_eq (σ : CodeSlot) : slotM σ = (slotTup σ).length := rfl
theorem slotQuery_inl (r v : ℕ) :
    slotQuery (.inl (r, v)) = Nat.pair r (Encodable.encode ([] : List ℕ)) := rfl
theorem slotQuery_inr (r v : ℕ) (rest : List ℕ) :
    slotQuery (.inr (r, v, rest)) = Nat.pair r (Encodable.encode (v :: rest)) := rfl
theorem slotSize_eq (σ : CodeSlot) : slotSize σ = 2 * slotM σ + 2 * slotK σ + 7 := rfl
theorem mapSlot_inl (f : Equiv.Perm ℕ) (r v : ℕ) :
    mapSlot f (.inl (r, v)) = .inl (r, f v) := rfl
theorem mapSlot_inr (f : Equiv.Perm ℕ) (r v : ℕ) (rest : List ℕ) :
    mapSlot f (.inr (r, v, rest)) = .inr (r, f v, rest.map f) := rfl
theorem slotEncode_inl (r v : ℕ) : slotEncode (.inl (r, v)) = 2 * Nat.pair r v := rfl
theorem slotEncode_inr (r v : ℕ) (rest : List ℕ) :
    slotEncode (.inr (r, v, rest)) =
      2 * Nat.pair r (Nat.pair v (Encodable.encode rest)) + 1 := rfl
theorem slotDecode_eq (n : ℕ) :
    slotDecode n =
      if n % 2 = 0 then .inl (n / 2).unpair
      else
        let p := (n / 2).unpair
        let q := p.2.unpair
        .inr (p.1, q.1, Denumerable.ofNat (List ℕ) q.2) := rfl
theorem cumSize_zero : cumSize 0 = 0 := rfl
theorem cumSize_succ (s : ℕ) : cumSize (s + 1) = cumSize s + slotSize (slotDecode s) := rfl
theorem gadFindSlotAux_zero (q : ℕ) : gadFindSlotAux 0 q = 0 := rfl
theorem gadFindSlotAux_succ (k q : ℕ) :
    gadFindSlotAux (k + 1) q = if q < cumSize (k + 1) then gadFindSlotAux k q else k + 1 := rfl
theorem codeVertexEquiv_gad (σ : CodeSlot) (idx : Fin (slotSize σ)) :
    codeVertexEquiv (.gad σ idx) = 2 * (cumSize (slotEncode σ) + idx.1) + 1 := rfl
theorem localAdj_iff (m k : ℕ) (b : Bool) (i j : ℕ) :
    localAdj m k b i j ↔ localAdjDir m k b i j ∨ localAdjDir m k b j i := Iff.rfl
theorem localAdjDir_iff (m k : ℕ) (b : Bool) (i j : ℕ) :
    localAdjDir m k b i j ↔
      (i < m ∧ j = m + i) ∨
      (m ≤ i ∧ i + 1 < 2 * m ∧ j = i + 1) ∨
      (i = m ∧ j = 2 * m) ∨
      (∃ r < k, i = 2 * m + r ∧ j = 2 * m + r + 1) ∨
      (∃ r < k, (i = 2 * m + r ∨ i = 2 * m + r + 1) ∧ j = 2 * m + k + 1 + r) ∨
      (i = 2 * m + k ∧ (j = 2 * m + 2 * k + 1 ∨ j = 2 * m + 2 * k + 2)) ∨
      (i = 2 * m + 2 * k + 1 ∧
        (j = 2 * m + 2 * k + 2 ∨ j = 2 * m + 2 * k + 3 ∨ j = 2 * m + 2 * k + 4)) ∨
      (i = 2 * m + 2 * k + 2 ∧ j = 2 * m + 2 * k + 3) ∨
      (i = 2 * m + 2 * k + 3 ∧ (j = 2 * m + 2 * k + 4 ∨ j = 2 * m + 2 * k + 5)) ∨
      (i = 2 * m + 2 * k + 4 ∧ (j = 2 * m + 2 * k + 5 ∨ j = 2 * m + 2 * k + 6)) ∨
      (i = 2 * m + 2 * k + 5 ∧ j = 2 * m + 2 * k + 6) ∨
      (b = true ∧ i = 2 * m + 2 * k + 2 ∧ j = 2 * m + 2 * k + 6) := Iff.rfl
theorem codeAdj_dom_dom (O : ℕ → ℕ) (u v : ℕ) : codeAdj O (.dom u) (.dom v) ↔ False := Iff.rfl
theorem codeAdj_dom_gad (O : ℕ → ℕ) (v : ℕ) (σ : CodeSlot) (idx : Fin (slotSize σ)) :
    codeAdj O (.dom v) (.gad σ idx) ↔ idx.1 < slotM σ ∧ (slotTup σ)[idx.1]? = some v := Iff.rfl
theorem codeAdj_gad_dom (O : ℕ → ℕ) (σ : CodeSlot) (idx : Fin (slotSize σ)) (v : ℕ) :
    codeAdj O (.gad σ idx) (.dom v) ↔ idx.1 < slotM σ ∧ (slotTup σ)[idx.1]? = some v := Iff.rfl
theorem codeAdj_gad_gad (O : ℕ → ℕ) (σ₁ : CodeSlot) (idx₁ : Fin (slotSize σ₁))
    (σ₂ : CodeSlot) (idx₂ : Fin (slotSize σ₂)) :
    codeAdj O (.gad σ₁ idx₁) (.gad σ₂ idx₂) ↔
      σ₁ = σ₂ ∧ localAdj (slotM σ₁) (slotK σ₁) (decide (O (slotQuery σ₁) ≠ 0)) idx₁.1 idx₂.1 :=
  Iff.rfl
theorem mapCodeVertex_dom (f : Equiv.Perm ℕ) (v : ℕ) :
    mapCodeVertex f (.dom v) = .dom (f v) := rfl
theorem mapCodeVertex_gad (f : Equiv.Perm ℕ) (σ : CodeSlot) (idx : Fin (slotSize σ)) :
    mapCodeVertex f (.gad σ idx) =
      .gad (mapSlot f σ) ⟨idx.1, by rw [slotSize_mapSlot]; exact idx.2⟩ := rfl
theorem mapCodePerm_apply (f : Equiv.Perm ℕ) (n : ℕ) :
    mapCodePerm f n = codeVertexEquiv (mapCodeVertex f (codeVertexEquiv.symm n)) := rfl
theorem mapCodePerm_codeVertexEquiv (f : Equiv.Perm ℕ) (u : CodeVertex) :
    mapCodePerm f (codeVertexEquiv u) = codeVertexEquiv (mapCodeVertex f u) := by
  simp [mapCodePerm]

end CodingBase

end Papers.arxiv_2512_09832
