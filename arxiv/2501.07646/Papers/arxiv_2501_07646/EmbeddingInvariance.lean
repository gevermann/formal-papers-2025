module

/- Source paper attribution (adapted work):
   Adapted from: Manisha Garg and Igor Mineyev,
   "On zero-divisors and units in group rings of torsion-free CAT(0) groups",
   arXiv:2501.07646 (v2, 2025-09-08), https://arxiv.org/abs/2501.07646v2.
   Copyright (c) 2025 Manisha Garg and Igor Mineyev, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0, Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original authors is implied.
-/

public import Papers.arxiv_2501_07646.SubpartitionModels

/-!
# Embedding and `castLE` Invariance for Product Substructures

Invariance of subpartition isomorphism, extended girth (`egirth`) under isolated graph embeddings,
oriented middle-link `halfGirth`, horizontal girth `ugirth`, fold-freeness (`HasNoFold`), and
validity (`IsValid`) under coordinate inclusion `ProductSubstructure.castLE`, supporting the
dimension-independent classification of valid small subpartitions in Section 4.1 of Manisha Garg and
Igor Mineyev, *"On zero-divisors and units in group rings of torsion-free CAT(0) groups"*,
`arXiv:2501.07646v2` under standard Lean axioms.

## Main declarations

- **Coordinate inclusion and isomorphism invariance**: `castLE_self`, `subpartitionIso_castLE`,
  `orientationCastLE`.
- **Isolated graph embedding girth invariance**: `egirth_eq_of_isolated_emb`.
- **Middle-link and validity invariance**: `halfGirth_middleLink_castLE_eq`, `isValid_castLE_iff`.
-/

public section

open scoped ENNReal Sym2

namespace Papers.arxiv_2501_07646

open SimpleGraph

section EmbeddingInvariance

private def castLEProdEmb {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') :
    (Fin m × Fin n) ↪ (Fin m' × Fin n') where
  toFun p := (Fin.castLE hm p.1, Fin.castLE hn p.2)
  inj' _ _ h := Prod.ext (Fin.castLE_injective hm (congrArg Prod.fst h))
    (Fin.castLE_injective hn (congrArg Prod.snd h))

private lemma mem_castLE_cells {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    {P : ProductSubstructure (Fin m) (Fin n)} {C' : Finset (Fin m' × Fin n')} :
    C' ∈ (P.castLE hm hn).cells ↔
      ∃ C ∈ P.cells, C.map (castLEProdEmb hm hn) = C' := by
  rw [cells_castLE, Finset.mem_map]
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ Eq.to_iff ?_
  congr 1

private def extendPerm {d d' : ℕ} (hd : d ≤ d') (σ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin d') where
  toFun i := if h : i.val < d then Fin.castLE hd (σ ⟨i.val, h⟩) else i
  invFun i := if h : i.val < d then Fin.castLE hd (σ.symm ⟨i.val, h⟩) else i
  left_inv i := by
    by_cases h : i.val < d
    · have h' : (Fin.castLE hd (σ ⟨i.val, h⟩)).val < d := (σ ⟨i.val, h⟩).isLt
      simp only [h, h', ↓reduceDIte]
      have heq : (⟨(Fin.castLE hd (σ ⟨i.val, h⟩)).val, h'⟩ : Fin d) = σ ⟨i.val, h⟩ :=
        Fin.ext rfl
      rw [heq, Equiv.symm_apply_apply]; exact Fin.ext rfl
    · simp only [h, ↓reduceDIte]
  right_inv i := by
    by_cases h : i.val < d
    · have h' : (Fin.castLE hd (σ.symm ⟨i.val, h⟩)).val < d := (σ.symm ⟨i.val, h⟩).isLt
      simp only [h, h', ↓reduceDIte]
      have heq : (⟨(Fin.castLE hd (σ.symm ⟨i.val, h⟩)).val, h'⟩ : Fin d) = σ.symm ⟨i.val, h⟩ :=
        Fin.ext rfl
      rw [heq, Equiv.apply_symm_apply]; exact Fin.ext rfl
    · simp only [h, ↓reduceDIte]

private lemma extendPerm_castLE {d d' : ℕ} (hd : d ≤ d') (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    extendPerm hd σ (Fin.castLE hd i) = Fin.castLE hd (σ i) := by
  have h : (Fin.castLE hd i).val < d := i.isLt
  simp only [extendPerm, Equiv.coe_fn_mk, h, ↓reduceDIte]
  exact congrArg (Fin.castLE hd) (congrArg σ (Fin.ext rfl))

private lemma extendPerm_prodCongr_castLE {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (C : Finset (Fin m × Fin n)) :
    ((extendPerm hm σ).prodCongr (extendPerm hn τ)).finsetCongr.toEmbedding
        (C.map (castLEProdEmb hm hn)) =
      ((σ.prodCongr τ).finsetCongr.toEmbedding C).map (castLEProdEmb hm hn) := by
  change ((extendPerm hm σ).prodCongr (extendPerm hn τ)).finsetCongr
      (C.map (castLEProdEmb hm hn)) =
    ((σ.prodCongr τ).finsetCongr C).map (castLEProdEmb hm hn)
  rw [Equiv.finsetCongr_apply, Equiv.finsetCongr_apply, Finset.map_map, Finset.map_map]
  congr 1
  refine Function.Embedding.ext fun p ↦ Prod.ext ?_ ?_
  · change extendPerm hm σ (Fin.castLE hm p.1) = Fin.castLE hm (σ p.1)
    exact extendPerm_castLE hm σ p.1
  · change extendPerm hn τ (Fin.castLE hn p.2) = Fin.castLE hn (τ p.2)
    exact extendPerm_castLE hn τ p.2

private lemma mapEquiv_castLE {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (P : ProductSubstructure (Fin m) (Fin n)) :
    (P.mapEquiv σ τ).castLE hm hn =
      (P.castLE hm hn).mapEquiv (extendPerm hm σ) (extendPerm hn τ) := by
  refine ProductSubstructure.ext (Finset.ext fun C' ↦ ?_)
  simp only [mem_castLE_cells, ProductSubstructure.cells_mapEquiv, Equiv.finsetCongr_apply,
    Finset.mem_map]
  constructor
  · rintro ⟨D, ⟨C, hC, rfl⟩, rfl⟩
    exact ⟨C.map (castLEProdEmb hm hn), ⟨C, hC, rfl⟩,
      extendPerm_prodCongr_castLE hm hn σ τ C⟩
  · rintro ⟨D, ⟨C, hC, rfl⟩, rfl⟩
    exact ⟨(σ.prodCongr τ).finsetCongr.toEmbedding C, ⟨C, hC, rfl⟩,
      (extendPerm_prodCongr_castLE hm hn σ τ C).symm⟩

private lemma map_castLEProdEmb_self {m n : ℕ} (D : Finset (Fin m × Fin n)) :
    D.map (castLEProdEmb le_rfl le_rfl) = D := by
  refine Finset.ext fun p ↦ ?_
  rw [Finset.mem_map]
  constructor
  · rintro ⟨q, hq, hqp⟩
    have : q = p := Prod.ext (Fin.ext (congrArg (fun x : Fin m × Fin n ↦ x.1.val) hqp))
      (Fin.ext (congrArg (fun x : Fin m × Fin n ↦ x.2.val) hqp))
    rwa [← this]
  · intro hp
    exact ⟨p, hp, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩

/-- Casting a `ProductSubstructure` along `le_rfl` returns the original structure. -/
theorem castLE_self {m n : ℕ} (P : ProductSubstructure (Fin m) (Fin n)) :
    P.castLE le_rfl le_rfl = P := by
  refine ProductSubstructure.ext (Finset.ext fun C ↦ ?_)
  rw [mem_castLE_cells]
  exact ⟨fun ⟨D, hD, hDC⟩ ↦ by rw [map_castLEProdEmb_self] at hDC; subst hDC; exact hD,
    fun hC ↦ ⟨C, hC, map_castLEProdEmb_self C⟩⟩

/-- Subpartition isomorphism is preserved by `ProductSubstructure.castLE`. -/
theorem subpartitionIso_castLE {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    {P₁ P₂ : ProductSubstructure (Fin m) (Fin n)} (h : P₁.SubpartitionIso P₂) :
    (P₁.castLE hm hn).SubpartitionIso (P₂.castLE hm hn) := by
  rw [ProductSubstructure.subpartitionIso_iff] at h ⊢
  rcases h with ⟨σ, τ, hmap⟩
  subst hmap
  exact ⟨extendPerm hm σ, extendPerm hn τ, mapEquiv_castLE hm hn σ τ P₁⟩

private lemma pullWalk_isolated {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (emb : G ↪g H) (hiso : ∀ w₁ w₂ : W, H.Adj w₁ w₂ → w₁ ∈ Set.range emb ∧ w₂ ∈ Set.range emb) :
    ∀ (k : ℕ) {v₁ : V} {w₂ : W} (p : H.Walk (emb v₁) w₂), p.length = k →
      ∃ (v₂ : V) (_ : emb v₂ = w₂) (q : G.Walk v₁ v₂),
        q.length = p.length ∧ q.support.map emb = p.support
  | 0, v₁, _, .nil, _ => ⟨v₁, rfl, .nil, rfl, rfl⟩
  | 0, _, _, .cons _ _, h => by simp at h
  | _ + 1, _, _, .nil, h => by simp at h
  | k + 1, v₁, w₂, .cons (v := w') hadj rest, hlen => by
    obtain ⟨v', hv'⟩ := (hiso _ _ hadj).2
    have hadjG : G.Adj v₁ v' := emb.map_rel_iff.mp (hv'.symm ▸ hadj)
    let rest' : H.Walk (emb v') w₂ := hv'.symm ▸ rest
    have hlen' : rest'.length = k := by
      have hk : rest.length + 1 = k + 1 := by simpa [Walk.length_cons] using hlen
      have hr : rest'.length = rest.length := by subst hv'; rfl
      omega
    obtain ⟨v₂, hv₂, q', hlenq, hsup⟩ := pullWalk_isolated emb hiso k rest' hlen'
    have hsup' : q'.support.map emb = rest.support := by
      have : rest'.support = rest.support := by subst hv'; rfl
      exact hsup.trans this
    have hlen'' : q'.length = rest.length := by
      have : rest'.length = rest.length := by subst hv'; rfl
      exact hlenq.trans this
    exact ⟨v₂, hv₂, .cons hadjG q', by simp [hlen''], by simp [hsup']⟩

/-- An isolated graph embedding preserves extended girth `egirth`. -/
theorem egirth_eq_of_isolated_emb {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (emb : G ↪g H)
    (hiso : ∀ w₁ w₂ : W, H.Adj w₁ w₂ → w₁ ∈ Set.range emb ∧ w₂ ∈ Set.range emb) :
    G.egirth = H.egirth := by
  refine le_antisymm ?_ ?_
  · refine le_egirth.mpr fun w c hc ↦ ?_
    rcases c with _ | @⟨_, w₁, _, hadj, rest⟩
    · exact absurd hc.three_le_length (by simp)
    · obtain ⟨v₀, hv₀⟩ := (hiso _ _ hadj).1
      obtain ⟨v₁, hv₁⟩ := (hiso _ _ hadj).2
      have hadjG : G.Adj v₀ v₁ := emb.map_rel_iff.mp (hv₀.symm ▸ hv₁.symm ▸ hadj)
      let rest' : H.Walk (emb v₁) w := hv₁.symm ▸ rest
      obtain ⟨v₂, hv₂, q', hlen, hsup⟩ := pullWalk_isolated emb hiso rest'.length rest' rfl
      have hv20 : v₂ = v₀ := emb.injective (hv₂.trans hv₀.symm)
      let q : G.Walk v₀ v₀ := .cons hadjG (hv20 ▸ q')
      have hc_tail := Walk.isCycle_iff_isPath_tail_and_le_length.mp hc
      have hrest_nd : rest.support.Nodup := by simpa using hc_tail.1.support_nodup
      have hrest'_nd : rest'.support.Nodup := by subst hv₁; exact hrest_nd
      have hq'_nd : q'.support.Nodup := List.Nodup.of_map emb (hsup ▸ hrest'_nd)
      have hlen' : rest'.length = rest.length := by subst hv₁; rfl
      have hq_nd : (hv20 ▸ q').support.Nodup := by subst hv20; exact hq'_nd
      have hq_len : (hv20 ▸ q').length = q'.length := by subst hv20; rfl
      have hq_cyc : q.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
        ⟨(Walk.isPath_def _).mpr (by simpa [q] using hq_nd),
          by simpa [q, hq_len, hlen, hlen'] using hc_tail.2⟩
      exact hq_cyc.egirth_le_length.trans
        (WithTop.coe_le_coe.mpr (by simp [q, hq_len, hlen, hlen']))
  · refine le_egirth.mpr fun v c hc ↦ ?_
    exact (hc.map (f := emb.toHom) emb.injective).egirth_le_length.trans
      (WithTop.coe_le_coe.mpr (by simp))

private lemma undirHorizGraphA_castLE_adj {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (P : ProductSubstructure (Fin m) (Fin n)) (x y : Fin m') :
    (P.castLE hm hn).undirHorizGraphA.Adj x y ↔
      ∃ a₁ a₂ : Fin m, Fin.castLE hm a₁ = x ∧ Fin.castLE hm a₂ = y ∧
        P.undirHorizGraphA.Adj a₁ a₂ := by
  simp only [ProductSubstructure.undirHorizGraphA_adj, mem_castLE_cells]
  constructor
  · rintro ⟨b₁, b₂, C', ⟨C, hC, rfl⟩, hc, h1, h2, hne⟩
    rcases Finset.mem_map.mp h1 with ⟨⟨a₁, c₁⟩, ha₁, hp1⟩
    rcases Finset.mem_map.mp h2 with ⟨⟨a₂, c₂⟩, ha₂, hp2⟩
    have hcC : C.card = 2 := by simpa [Finset.card_map] using hc
    exact ⟨a₁, a₂, (Prod.mk.inj hp1).1, (Prod.mk.inj hp2).1, c₁, c₂, C, hC, hcC, ha₁, ha₂,
      fun h ↦ hne (by rw [← hp1, ← hp2, h])⟩
  · rintro ⟨a₁, a₂, rfl, rfl, b₁, b₂, C, hC, hc, ha₁, ha₂, hne⟩
    exact ⟨Fin.castLE hn b₁, Fin.castLE hn b₂, C.map (castLEProdEmb hm hn), ⟨C, hC, rfl⟩,
      by simpa using hc, Finset.mem_map.mpr ⟨(a₁, b₁), ha₁, rfl⟩,
      Finset.mem_map.mpr ⟨(a₂, b₂), ha₂, rfl⟩,
      fun h ↦ hne (Prod.ext (Fin.castLE_injective hm (Prod.mk.inj h).1)
        (Fin.castLE_injective hn (Prod.mk.inj h).2))⟩

private lemma undirHorizGraphA_castLE_apply_adj {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (P : ProductSubstructure (Fin m) (Fin n)) (a₁ a₂ : Fin m) :
    (P.castLE hm hn).undirHorizGraphA.Adj (Fin.castLE hm a₁) (Fin.castLE hm a₂) ↔
      P.undirHorizGraphA.Adj a₁ a₂ := by
  rw [undirHorizGraphA_castLE_adj hm hn]
  exact ⟨fun ⟨_, _, h1, h2, h⟩ ↦ Fin.castLE_injective hm h1 ▸ Fin.castLE_injective hm h2 ▸ h,
    fun h ↦ ⟨a₁, a₂, rfl, rfl, h⟩⟩

private lemma undirHorizGraphB_castLE_adj {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (P : ProductSubstructure (Fin m) (Fin n)) (x y : Fin n') :
    (P.castLE hm hn).undirHorizGraphB.Adj x y ↔
      ∃ b₁ b₂ : Fin n, Fin.castLE hn b₁ = x ∧ Fin.castLE hn b₂ = y ∧
        P.undirHorizGraphB.Adj b₁ b₂ := by
  simp only [ProductSubstructure.undirHorizGraphB_adj, mem_castLE_cells]
  constructor
  · rintro ⟨a₁, a₂, C', ⟨C, hC, rfl⟩, hc, h1, h2, hne⟩
    rcases Finset.mem_map.mp h1 with ⟨⟨c₁, b₁⟩, hb₁, hp1⟩
    rcases Finset.mem_map.mp h2 with ⟨⟨c₂, b₂⟩, hb₂, hp2⟩
    have hcC : C.card = 2 := by simpa [Finset.card_map] using hc
    exact ⟨b₁, b₂, (Prod.mk.inj hp1).2, (Prod.mk.inj hp2).2, c₁, c₂, C, hC, hcC, hb₁, hb₂,
      fun h ↦ hne (by rw [← hp1, ← hp2, h])⟩
  · rintro ⟨b₁, b₂, rfl, rfl, a₁, a₂, C, hC, hc, hb₁, hb₂, hne⟩
    exact ⟨Fin.castLE hm a₁, Fin.castLE hm a₂, C.map (castLEProdEmb hm hn), ⟨C, hC, rfl⟩,
      by simpa using hc, Finset.mem_map.mpr ⟨(a₁, b₁), hb₁, rfl⟩,
      Finset.mem_map.mpr ⟨(a₂, b₂), hb₂, rfl⟩,
      fun h ↦ hne (Prod.ext (Fin.castLE_injective hm (Prod.mk.inj h).1)
        (Fin.castLE_injective hn (Prod.mk.inj h).2))⟩

private lemma undirHorizGraphB_castLE_apply_adj {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (P : ProductSubstructure (Fin m) (Fin n)) (b₁ b₂ : Fin n) :
    (P.castLE hm hn).undirHorizGraphB.Adj (Fin.castLE hn b₁) (Fin.castLE hn b₂) ↔
      P.undirHorizGraphB.Adj b₁ b₂ := by
  rw [undirHorizGraphB_castLE_adj hm hn]
  exact ⟨fun ⟨_, _, h1, h2, h⟩ ↦ Fin.castLE_injective hn h1 ▸ Fin.castLE_injective hn h2 ▸ h,
    fun h ↦ ⟨b₁, b₂, rfl, rfl, h⟩⟩

/-- Transport an orientation `O` on `P : ProductSubstructure (Fin m) (Fin n)` along
`ProductSubstructure.castLE hm hn`. -/
def orientationCastLE {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    {P : ProductSubstructure (Fin m) (Fin n)} (O : P.Orientation) :
    (P.castLE hm hn).Orientation where
  horizA := ⟨fun x y ↦
    ∃ a₁ a₂ : Fin m, Fin.castLE hm a₁ = x ∧ Fin.castLE hm a₂ = y ∧ O.horizA.Adj a₁ a₂⟩
  horizB := ⟨fun x y ↦
    ∃ b₁ b₂ : Fin n, Fin.castLE hn b₁ = x ∧ Fin.castLE hn b₂ = y ∧ O.horizB.Adj b₁ b₂⟩
  isOrientationA := isOrientationOf_of_pairs
    (fun _ _ ⟨⟨a₁, a₂, h1, h2, ha⟩, ⟨a₃, a₄, h3, h4, ha'⟩⟩ ↦ by
      obtain rfl : a₃ = a₂ := Fin.castLE_injective hm (h3.trans h2.symm)
      obtain rfl : a₄ = a₁ := Fin.castLE_injective hm (h4.trans h1.symm)
      exact O.isOrientationA.isOriented.not_adj_symm ha ha')
    fun x y ↦ by
      rw [undirHorizGraphA_castLE_adj hm hn]
      refine ⟨?_, fun ⟨a₁, a₂, h1, h2, hadj⟩ ↦ ?_⟩
      · rintro (⟨a₁, a₂, h1, h2, ha⟩ | ⟨a₂, a₁, h2, h1, ha⟩)
        · exact ⟨a₁, a₂, h1, h2, O.isOrientationA.adj_of_adj ha⟩
        · exact ⟨a₁, a₂, h1, h2, (O.isOrientationA.adj_of_adj ha).symm⟩
      · rcases O.isOrientationA.adj_or_adj_of_adj hadj with ha | ha
        · exact .inl ⟨a₁, a₂, h1, h2, ha⟩
        · exact .inr ⟨a₂, a₁, h2, h1, ha⟩
  isOrientationB := isOrientationOf_of_pairs
    (fun _ _ ⟨⟨b₁, b₂, h1, h2, hb⟩, ⟨b₃, b₄, h3, h4, hb'⟩⟩ ↦ by
      obtain rfl : b₃ = b₂ := Fin.castLE_injective hn (h3.trans h2.symm)
      obtain rfl : b₄ = b₁ := Fin.castLE_injective hn (h4.trans h1.symm)
      exact O.isOrientationB.isOriented.not_adj_symm hb hb')
    fun x y ↦ by
      rw [undirHorizGraphB_castLE_adj hm hn]
      refine ⟨?_, fun ⟨b₁, b₂, h1, h2, hadj⟩ ↦ ?_⟩
      · rintro (⟨b₁, b₂, h1, h2, hb⟩ | ⟨b₂, b₁, h2, h1, hb⟩)
        · exact ⟨b₁, b₂, h1, h2, O.isOrientationB.adj_of_adj hb⟩
        · exact ⟨b₁, b₂, h1, h2, (O.isOrientationB.adj_of_adj hb).symm⟩
      · rcases O.isOrientationB.adj_or_adj_of_adj hadj with hb | hb
        · exact .inl ⟨b₁, b₂, h1, h2, hb⟩
        · exact .inr ⟨b₂, b₁, h2, h1, hb⟩
  compat C' hC' hc' a a' b b' h1 h2 hne := by
    rw [mem_castLE_cells] at hC'
    rcases hC' with ⟨C, hC, rfl⟩
    rcases Finset.mem_map.mp h1 with ⟨⟨a₁, b₁⟩, h1', hp1⟩
    rcases Finset.mem_map.mp h2 with ⟨⟨a₂, b₂⟩, h2', hp2⟩
    have hcC : C.card = 2 := by simpa [Finset.card_map] using hc'
    rcases O.compat hC hcC h1' h2' (fun h ↦ hne (by rw [← hp1, ← hp2, h])) with
      ⟨haO, hbO⟩ | ⟨haO, hbO⟩
    · exact .inl ⟨⟨a₁, a₂, (Prod.mk.inj hp1).1, (Prod.mk.inj hp2).1, haO⟩,
        ⟨b₁, b₂, (Prod.mk.inj hp1).2, (Prod.mk.inj hp2).2, hbO⟩⟩
    · exact .inr ⟨⟨a₂, a₁, (Prod.mk.inj hp2).1, (Prod.mk.inj hp1).1, haO⟩,
        ⟨b₂, b₁, (Prod.mk.inj hp2).2, (Prod.mk.inj hp1).2, hbO⟩⟩

private lemma orientationCastLE_horizA_apply_adj {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    {P : ProductSubstructure (Fin m) (Fin n)} (O : P.Orientation) (a₁ a₂ : Fin m) :
    (orientationCastLE hm hn O).horizA.Adj (Fin.castLE hm a₁) (Fin.castLE hm a₂) ↔
      O.horizA.Adj a₁ a₂ :=
  ⟨fun ⟨_, _, h1, h2, h⟩ ↦ Fin.castLE_injective hm h1 ▸ Fin.castLE_injective hm h2 ▸ h,
    fun h ↦ ⟨a₁, a₂, rfl, rfl, h⟩⟩

private lemma orientationCastLE_horizB_apply_adj {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    {P : ProductSubstructure (Fin m) (Fin n)} (O : P.Orientation) (b₁ b₂ : Fin n) :
    (orientationCastLE hm hn O).horizB.Adj (Fin.castLE hn b₁) (Fin.castLE hn b₂) ↔
      O.horizB.Adj b₁ b₂ :=
  ⟨fun ⟨_, _, h1, h2, h⟩ ↦ Fin.castLE_injective hn h1 ▸ Fin.castLE_injective hn h2 ▸ h,
    fun h ↦ ⟨b₁, b₂, rfl, rfl, h⟩⟩

private noncomputable def uncastOrientation {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    {P : ProductSubstructure (Fin m) (Fin n)} (O' : (P.castLE hm hn).Orientation) :
    P.Orientation where
  horizA := ⟨fun a₁ a₂ ↦ O'.horizA.Adj (Fin.castLE hm a₁) (Fin.castLE hm a₂)⟩
  horizB := ⟨fun b₁ b₂ ↦ O'.horizB.Adj (Fin.castLE hn b₁) (Fin.castLE hn b₂)⟩
  isOrientationA := isOrientationOf_of_pairs
    (fun _ _ ⟨h1, h2⟩ ↦ O'.isOrientationA.isOriented.not_adj_symm h1 h2)
    fun a₁ a₂ ↦ by
      rw [← undirHorizGraphA_castLE_apply_adj hm hn P]
      exact ⟨fun h ↦ h.elim O'.isOrientationA.adj_of_adj fun h' ↦
          (O'.isOrientationA.adj_of_adj h').symm, O'.isOrientationA.adj_or_adj_of_adj⟩
  isOrientationB := isOrientationOf_of_pairs
    (fun _ _ ⟨h1, h2⟩ ↦ O'.isOrientationB.isOriented.not_adj_symm h1 h2)
    fun b₁ b₂ ↦ by
      rw [← undirHorizGraphB_castLE_apply_adj hm hn P]
      exact ⟨fun h ↦ h.elim O'.isOrientationB.adj_of_adj fun h' ↦
          (O'.isOrientationB.adj_of_adj h').symm, O'.isOrientationB.adj_or_adj_of_adj⟩
  compat C hC hc a₁ a₂ b₁ b₂ h1 h2 hne :=
    O'.compat ((mem_castLE_cells hm hn).mpr ⟨C, hC, rfl⟩)
      (by simpa [Finset.card_map] using hc)
      (Finset.mem_map.mpr ⟨(a₁, b₁), h1, rfl⟩)
      (Finset.mem_map.mpr ⟨(a₂, b₂), h2, rfl⟩)
      (fun h ↦ hne (Prod.ext (Fin.castLE_injective hm (Prod.mk.inj h).1)
        (Fin.castLE_injective hn (Prod.mk.inj h).2)))

private noncomputable def orientationCastLEEquiv {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (P : ProductSubstructure (Fin m) (Fin n)) :
    P.Orientation ≃ (P.castLE hm hn).Orientation where
  toFun := orientationCastLE hm hn
  invFun := uncastOrientation hm hn
  left_inv O := by
    ext a₁ a₂
    · exact orientationCastLE_horizA_apply_adj hm hn O a₁ a₂
    · exact orientationCastLE_horizB_apply_adj hm hn O a₁ a₂
  right_inv O' := by
    ext x y
    · refine ⟨fun ⟨a₁, a₂, h1, h2, h⟩ ↦ ?_, fun h ↦ ?_⟩
      · change O'.horizA.Adj (Fin.castLE hm a₁) (Fin.castLE hm a₂) at h
        rwa [h1, h2] at h
      · obtain ⟨a₁, a₂, h1, h2, _⟩ :=
          (undirHorizGraphA_castLE_adj hm hn P x y).mp (O'.isOrientationA.adj_of_adj h)
        refine ⟨a₁, a₂, h1, h2, ?_⟩
        change O'.horizA.Adj (Fin.castLE hm a₁) (Fin.castLE hm a₂)
        rwa [h1, h2]
    · refine ⟨fun ⟨b₁, b₂, h1, h2, h⟩ ↦ ?_, fun h ↦ ?_⟩
      · change O'.horizB.Adj (Fin.castLE hn b₁) (Fin.castLE hn b₂) at h
        rwa [h1, h2] at h
      · obtain ⟨b₁, b₂, h1, h2, _⟩ :=
          (undirHorizGraphB_castLE_adj hm hn P x y).mp (O'.isOrientationB.adj_of_adj h)
        refine ⟨b₁, b₂, h1, h2, ?_⟩
        change O'.horizB.Adj (Fin.castLE hn b₁) (Fin.castLE hn b₂)
        rwa [h1, h2]

private lemma mem_edgeSet_castLE_A {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    {P : ProductSubstructure (Fin m) (Fin n)} {e : Sym2 (Fin m)}
    (he : e ∈ P.undirHorizGraphA.edgeSet) :
    Sym2.map (Fin.castLE hm) e ∈ (P.castLE hm hn).undirHorizGraphA.edgeSet := by
  induction e using Sym2.ind with | h a₁ a₂ =>
  rw [Sym2.map_mk, SimpleGraph.mem_edgeSet, undirHorizGraphA_castLE_apply_adj hm hn]
  exact he

private lemma mem_edgeSet_castLE_B {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    {P : ProductSubstructure (Fin m) (Fin n)} {e : Sym2 (Fin n)}
    (he : e ∈ P.undirHorizGraphB.edgeSet) :
    Sym2.map (Fin.castLE hn) e ∈ (P.castLE hm hn).undirHorizGraphB.edgeSet := by
  induction e using Sym2.ind with | h b₁ b₂ =>
  rw [Sym2.map_mk, SimpleGraph.mem_edgeSet, undirHorizGraphB_castLE_apply_adj hm hn]
  exact he

private def horizEdgeCastLEFun {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (P : ProductSubstructure (Fin m) (Fin n)) :
    P.HorizEdge → (P.castLE hm hn).HorizEdge
  | Sum.inl ⟨e, he⟩ => Sum.inl ⟨Sym2.map (Fin.castLE hm) e, mem_edgeSet_castLE_A hm hn he⟩
  | Sum.inr ⟨e, he⟩ => Sum.inr ⟨Sym2.map (Fin.castLE hn) e, mem_edgeSet_castLE_B hm hn he⟩

private lemma horizEdgeCastLE_bijective {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (P : ProductSubstructure (Fin m) (Fin n)) :
    Function.Bijective (horizEdgeCastLEFun hm hn P) := by
  refine ⟨fun e₁ e₂ h ↦ ?_, fun e' ↦ ?_⟩
  · rcases e₁ with ⟨x₁, hx₁⟩ | ⟨y₁, hy₁⟩ <;> rcases e₂ with ⟨x₂, hx₂⟩ | ⟨y₂, hy₂⟩
    · exact congrArg Sum.inl (Subtype.ext (Sym2.map.injective (Fin.castLE_injective hm)
        (congrArg Subtype.val (Sum.inl.inj h))))
    · exact absurd h (by nofun)
    · exact absurd h (by nofun)
    · exact congrArg Sum.inr (Subtype.ext (Sym2.map.injective (Fin.castLE_injective hn)
        (congrArg Subtype.val (Sum.inr.inj h))))
  · rcases e' with ⟨e', he'⟩ | ⟨e', he'⟩
    · induction e' using Sym2.ind with | h x y =>
      rw [SimpleGraph.mem_edgeSet, undirHorizGraphA_castLE_adj hm hn] at he'
      obtain ⟨a₁, a₂, rfl, rfl, hadj⟩ := he'
      exact ⟨Sum.inl ⟨s(a₁, a₂), hadj⟩,
        congrArg Sum.inl (Subtype.ext (Sym2.map_mk _ _ _))⟩
    · induction e' using Sym2.ind with | h x y =>
      rw [SimpleGraph.mem_edgeSet, undirHorizGraphB_castLE_adj hm hn] at he'
      obtain ⟨b₁, b₂, rfl, rfl, hadj⟩ := he'
      exact ⟨Sum.inr ⟨s(b₁, b₂), hadj⟩,
        congrArg Sum.inr (Subtype.ext (Sym2.map_mk _ _ _))⟩

private noncomputable def horizEdgeCastLE {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (P : ProductSubstructure (Fin m) (Fin n)) :
    P.HorizEdge ≃ (P.castLE hm hn).HorizEdge :=
  Equiv.ofBijective (horizEdgeCastLEFun hm hn P) (horizEdgeCastLE_bijective hm hn P)

private lemma horizEdgeCastLE_inl {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (P : ProductSubstructure (Fin m) (Fin n)) (e : Sym2 (Fin m))
    (he : e ∈ P.undirHorizGraphA.edgeSet) :
    horizEdgeCastLE hm hn P (Sum.inl ⟨e, he⟩) =
      Sum.inl ⟨Sym2.map (Fin.castLE hm) e, mem_edgeSet_castLE_A hm hn he⟩ := rfl

private lemma horizEdgeCastLE_inr {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (P : ProductSubstructure (Fin m) (Fin n)) (e : Sym2 (Fin n))
    (he : e ∈ P.undirHorizGraphB.edgeSet) :
    horizEdgeCastLE hm hn P (Sum.inr ⟨e, he⟩) =
      Sum.inr ⟨Sym2.map (Fin.castLE hn) e, mem_edgeSet_castLE_B hm hn he⟩ := rfl

private lemma cellLinked_horizEdgeCastLE_iff {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (P : ProductSubstructure (Fin m) (Fin n)) (e₁ e₂ : P.HorizEdge) :
    (P.castLE hm hn).CellLinked (horizEdgeCastLE hm hn P e₁) (horizEdgeCastLE hm hn P e₂) ↔
      P.CellLinked e₁ e₂ := by
  have step : ∀ {x₁ x₂ : P.HorizEdge},
      (∃ (a a' : Fin m') (b b' : Fin n') (C' : Finset (Fin m' × Fin n'))
        (_ : C' ∈ (P.castLE hm hn).cells) (hc' : C'.card = 2)
        (h1' : (a, b) ∈ C') (h2' : (a', b') ∈ C') (hne' : (a, b) ≠ (a', b')),
        horizEdgeCastLE hm hn P x₁ =
          Sum.inl ⟨s(a, a'), ⟨b, b', C', ‹_›, hc', h1', h2', hne'⟩⟩ ∧
        horizEdgeCastLE hm hn P x₂ =
          Sum.inr ⟨s(b, b'), ⟨a, a', C', ‹_›, hc', h1', h2', hne'⟩⟩) ↔
      (∃ (a a' : Fin m) (b b' : Fin n) (C : Finset (Fin m × Fin n))
        (_ : C ∈ P.cells) (hc : C.card = 2)
        (h1 : (a, b) ∈ C) (h2 : (a', b') ∈ C) (hne : (a, b) ≠ (a', b')),
        x₁ = Sum.inl ⟨s(a, a'), ⟨b, b', C, ‹_›, hc, h1, h2, hne⟩⟩ ∧
        x₂ = Sum.inr ⟨s(b, b'), ⟨a, a', C, ‹_›, hc, h1, h2, hne⟩⟩) := by
    intro x₁ x₂
    constructor
    · rintro ⟨a, a', b, b', C', hC', hc', h1, h2, hne, hx1, hx2⟩
      rw [mem_castLE_cells] at hC'
      rcases hC' with ⟨C, hC, rfl⟩
      rcases Finset.mem_map.mp h1 with ⟨⟨a₁, b₁⟩, h1', hp1⟩
      rcases Finset.mem_map.mp h2 with ⟨⟨a₂, b₂⟩, h2', hp2⟩
      have ha : Fin.castLE hm a₁ = a := (Prod.mk.inj hp1).1
      have hb : Fin.castLE hn b₁ = b := (Prod.mk.inj hp1).2
      have ha' : Fin.castLE hm a₂ = a' := (Prod.mk.inj hp2).1
      have hb' : Fin.castLE hn b₂ = b' := (Prod.mk.inj hp2).2
      have hne₀ : (a₁, b₁) ≠ (a₂, b₂) := fun h ↦ hne (by rw [← hp1, ← hp2, h])
      have hcC : C.card = 2 := by simpa [Finset.card_map] using hc'
      refine ⟨a₁, a₂, b₁, b₂, C, hC, hcC, h1', h2', hne₀, ?_, ?_⟩
      · rcases x₁ with ⟨u, hu⟩ | ⟨u, hu⟩
        · have hs := congrArg Subtype.val (Sum.inl.inj hx1)
          change Sym2.map (Fin.castLE hm) u = s(a, a') at hs
          rw [← ha, ← ha', ← Sym2.map_mk] at hs
          exact congrArg Sum.inl (Subtype.ext (Sym2.map.injective (Fin.castLE_injective hm) hs))
        · exact absurd hx1 (by nofun)
      · rcases x₂ with ⟨u, hu⟩ | ⟨u, hu⟩
        · exact absurd hx2 (by nofun)
        · have hs := congrArg Subtype.val (Sum.inr.inj hx2)
          change Sym2.map (Fin.castLE hn) u = s(b, b') at hs
          rw [← hb, ← hb', ← Sym2.map_mk] at hs
          exact congrArg Sum.inr (Subtype.ext (Sym2.map.injective (Fin.castLE_injective hn) hs))
    · rintro ⟨a₁, a₂, b₁, b₂, C, hC, hc, h1, h2, hne, rfl, rfl⟩
      refine ⟨Fin.castLE hm a₁, Fin.castLE hm a₂, Fin.castLE hn b₁, Fin.castLE hn b₂,
        C.map (castLEProdEmb hm hn), (mem_castLE_cells hm hn).mpr ⟨C, hC, rfl⟩,
        by simpa using hc, Finset.mem_map.mpr ⟨(a₁, b₁), h1, rfl⟩,
        Finset.mem_map.mpr ⟨(a₂, b₂), h2, rfl⟩,
        fun h ↦ hne (Prod.ext (Fin.castLE_injective hm (Prod.mk.inj h).1)
          (Fin.castLE_injective hn (Prod.mk.inj h).2)),
        congrArg Sum.inl (Subtype.ext (Sym2.map_mk _ _ _)),
        congrArg Sum.inr (Subtype.ext (Sym2.map_mk _ _ _))⟩
  rw [ProductSubstructure.cellLinked_def, ProductSubstructure.cellLinked_def]
  exact or_congr (step (x₁ := e₁) (x₂ := e₂)) (step (x₁ := e₂) (x₂ := e₁))

private lemma eqvGen_horizEdgeCastLE {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    {P : ProductSubstructure (Fin m) (Fin n)} {e₁ e₂ : P.HorizEdge}
    (h : Relation.EqvGen P.CellLinked e₁ e₂) :
    Relation.EqvGen (P.castLE hm hn).CellLinked
      (horizEdgeCastLE hm hn P e₁) (horizEdgeCastLE hm hn P e₂) := by
  induction h with
  | rel _ _ hr => exact .rel _ _ ((cellLinked_horizEdgeCastLE_iff hm hn P _ _).mpr hr)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

private lemma eqvGen_horizEdgeCastLE_symm {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    {P : ProductSubstructure (Fin m) (Fin n)} {e₁' e₂' : (P.castLE hm hn).HorizEdge}
    (h : Relation.EqvGen (P.castLE hm hn).CellLinked e₁' e₂') :
    Relation.EqvGen P.CellLinked
      ((horizEdgeCastLE hm hn P).symm e₁') ((horizEdgeCastLE hm hn P).symm e₂') := by
  induction h with
  | rel _ _ hr =>
    refine .rel _ _ ((cellLinked_horizEdgeCastLE_iff hm hn P _ _).mp ?_)
    simpa using hr
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

private noncomputable def castLEColorEquiv {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (P : ProductSubstructure (Fin m) (Fin n)) :
    P.Color ≃ (P.castLE hm hn).Color where
  toFun := Quotient.lift (fun e ↦ (P.castLE hm hn).colorMap (horizEdgeCastLE hm hn P e))
    fun _ _ h ↦ Quotient.sound (eqvGen_horizEdgeCastLE hm hn h)
  invFun := Quotient.lift (fun e' ↦ P.colorMap ((horizEdgeCastLE hm hn P).symm e'))
    fun _ _ h ↦ Quotient.sound (eqvGen_horizEdgeCastLE_symm hm hn h)
  left_inv c := by induction c using Quotient.ind with | _ e => exact congrArg P.colorMap (by simp)
  right_inv c' := by
    induction c' using Quotient.ind with | _ e' =>
    exact congrArg (P.castLE hm hn).colorMap (by simp)

private lemma castLEColorEquiv_inl {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (P : ProductSubstructure (Fin m) (Fin n)) {a₁ a₂ : Fin m}
    (h : P.undirHorizGraphA.Adj a₁ a₂) :
    castLEColorEquiv hm hn P (P.colorMap (Sum.inl ⟨s(a₁, a₂), h⟩)) =
      (P.castLE hm hn).colorMap (Sum.inl ⟨s(Fin.castLE hm a₁, Fin.castLE hm a₂),
        (undirHorizGraphA_castLE_apply_adj hm hn P a₁ a₂).mpr h⟩) := by
  have he : s(a₁, a₂) ∈ P.undirHorizGraphA.edgeSet := h
  change (P.castLE hm hn).colorMap (horizEdgeCastLE hm hn P (Sum.inl ⟨s(a₁, a₂), he⟩)) = _
  rw [horizEdgeCastLE_inl]
  exact congrArg ((P.castLE hm hn).colorMap ∘ Sum.inl) (Subtype.ext (Sym2.map_mk _ _ _))

private lemma castLEColorEquiv_inr {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (P : ProductSubstructure (Fin m) (Fin n)) {b₁ b₂ : Fin n}
    (h : P.undirHorizGraphB.Adj b₁ b₂) :
    castLEColorEquiv hm hn P (P.colorMap (Sum.inr ⟨s(b₁, b₂), h⟩)) =
      (P.castLE hm hn).colorMap (Sum.inr ⟨s(Fin.castLE hn b₁, Fin.castLE hn b₂),
        (undirHorizGraphB_castLE_apply_adj hm hn P b₁ b₂).mpr h⟩) := by
  have he : s(b₁, b₂) ∈ P.undirHorizGraphB.edgeSet := h
  change (P.castLE hm hn).colorMap (horizEdgeCastLE hm hn P (Sum.inr ⟨s(b₁, b₂), he⟩)) = _
  rw [horizEdgeCastLE_inr]
  exact congrArg ((P.castLE hm hn).colorMap ∘ Sum.inr) (Subtype.ext (Sym2.map_mk _ _ _))

private lemma hasIncidentArcTag_orientationCastLE_iff {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    {P : ProductSubstructure (Fin m) (Fin n)} (O : P.Orientation) (v w : Fin m ⊕ Fin n)
    (mv : P.MiddleVert) :
    (orientationCastLE hm hn O).HasIncidentArcTag
        (Sum.map (Fin.castLE hm) (Fin.castLE hn) v)
        (Sum.map (Fin.castLE hm) (Fin.castLE hn) w)
        (castLEColorEquiv hm hn P mv.1, mv.2) ↔
      O.HasIncidentArcTag v w mv := by
  rcases v with a₁ | b₁ <;> rcases w with a₂ | b₂ <;> rcases mv with ⟨c, _ | _⟩
  · simp only [Sum.map_inl, ProductSubstructure.Orientation.hasIncidentArcTag_inl_inl_inDir,
      orientationCastLE_horizA_apply_adj]
    refine ⟨fun ⟨h', ha, hc⟩ ↦ ⟨(undirHorizGraphA_castLE_apply_adj hm hn P a₂ a₁).mp h', ha,
        (castLEColorEquiv hm hn P).injective (by rw [castLEColorEquiv_inl]; exact hc)⟩,
      fun ⟨h, ha, hc⟩ ↦ ⟨(undirHorizGraphA_castLE_apply_adj hm hn P a₂ a₁).mpr h, ha,
        by rw [← hc, castLEColorEquiv_inl]⟩⟩
  · simp only [Sum.map_inl, ProductSubstructure.Orientation.hasIncidentArcTag_inl_inl_outDir,
      orientationCastLE_horizA_apply_adj]
    refine ⟨fun ⟨h', ha, hc⟩ ↦ ⟨(undirHorizGraphA_castLE_apply_adj hm hn P a₁ a₂).mp h', ha,
        (castLEColorEquiv hm hn P).injective (by rw [castLEColorEquiv_inl]; exact hc)⟩,
      fun ⟨h, ha, hc⟩ ↦ ⟨(undirHorizGraphA_castLE_apply_adj hm hn P a₁ a₂).mpr h, ha,
        by rw [← hc, castLEColorEquiv_inl]⟩⟩
  · simp
  · simp
  · simp
  · simp
  · simp only [Sum.map_inr, ProductSubstructure.Orientation.hasIncidentArcTag_inr_inr_inDir,
      orientationCastLE_horizB_apply_adj]
    refine ⟨fun ⟨h', hb, hc⟩ ↦ ⟨(undirHorizGraphB_castLE_apply_adj hm hn P b₂ b₁).mp h', hb,
        (castLEColorEquiv hm hn P).injective (by rw [castLEColorEquiv_inr]; exact hc)⟩,
      fun ⟨h, hb, hc⟩ ↦ ⟨(undirHorizGraphB_castLE_apply_adj hm hn P b₂ b₁).mpr h, hb,
        by rw [← hc, castLEColorEquiv_inr]⟩⟩
  · simp only [Sum.map_inr, ProductSubstructure.Orientation.hasIncidentArcTag_inr_inr_outDir,
      orientationCastLE_horizB_apply_adj]
    refine ⟨fun ⟨h', hb, hc⟩ ↦ ⟨(undirHorizGraphB_castLE_apply_adj hm hn P b₁ b₂).mp h', hb,
        (castLEColorEquiv hm hn P).injective (by rw [castLEColorEquiv_inr]; exact hc)⟩,
      fun ⟨h, hb, hc⟩ ↦ ⟨(undirHorizGraphB_castLE_apply_adj hm hn P b₁ b₂).mpr h, hb,
        by rw [← hc, castLEColorEquiv_inr]⟩⟩

private lemma hasIncidentArcTag_orientationCastLE_dest {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    {P : ProductSubstructure (Fin m) (Fin n)} (O : P.Orientation)
    {v' w' : Fin m' ⊕ Fin n'} {mv' : (P.castLE hm hn).MiddleVert}
    (ht : (orientationCastLE hm hn O).HasIncidentArcTag v' w' mv') :
    ∃ v w : Fin m ⊕ Fin n,
      v' = Sum.map (Fin.castLE hm) (Fin.castLE hn) v ∧
      w' = Sum.map (Fin.castLE hm) (Fin.castLE hn) w := by
  rcases v' with x₁ | y₁ <;> rcases w' with x₂ | y₂ <;> rcases mv' with ⟨c, _ | _⟩
  · simp only [ProductSubstructure.Orientation.hasIncidentArcTag_inl_inl_inDir,
      orientationCastLE] at ht
    obtain ⟨_, ⟨a₂, a₁, h2, h1, _⟩, _⟩ := ht
    exact ⟨Sum.inl a₁, Sum.inl a₂, by simp [h1], by simp [h2]⟩
  · simp only [ProductSubstructure.Orientation.hasIncidentArcTag_inl_inl_outDir,
      orientationCastLE] at ht
    obtain ⟨_, ⟨a₁, a₂, h1, h2, _⟩, _⟩ := ht
    exact ⟨Sum.inl a₁, Sum.inl a₂, by simp [h1], by simp [h2]⟩
  · simp at ht
  · simp at ht
  · simp at ht
  · simp at ht
  · simp only [ProductSubstructure.Orientation.hasIncidentArcTag_inr_inr_inDir,
      orientationCastLE] at ht
    obtain ⟨_, ⟨b₂, b₁, h2, h1, _⟩, _⟩ := ht
    exact ⟨Sum.inr b₁, Sum.inr b₂, by simp [h1], by simp [h2]⟩
  · simp only [ProductSubstructure.Orientation.hasIncidentArcTag_inr_inr_outDir,
      orientationCastLE] at ht
    obtain ⟨_, ⟨b₁, b₂, h1, h2, _⟩, _⟩ := ht
    exact ⟨Sum.inr b₁, Sum.inr b₂, by simp [h1], by simp [h2]⟩

private noncomputable def middleLinkEmbCastLE {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    {P : ProductSubstructure (Fin m) (Fin n)} (O : P.Orientation) :
    O.middleLink ↪g (orientationCastLE hm hn O).middleLink where
  toFun := Sum.map (Sum.map (Fin.castLE hm) (Fin.castLE hn))
    (Prod.map (castLEColorEquiv hm hn P) id)
  inj' := Function.Injective.sumMap
    (Function.Injective.sumMap (Fin.castLE_injective hm) (Fin.castLE_injective hn))
    (Function.Injective.prodMap (castLEColorEquiv hm hn P).injective Function.injective_id)
  map_rel_iff' {x y} := by
    have hadj : ∀ (v : Fin m ⊕ Fin n) (mv : P.MiddleVert),
        (orientationCastLE hm hn O).MiddleAdj (Sum.map (Fin.castLE hm) (Fin.castLE hn) v)
          (castLEColorEquiv hm hn P mv.1, mv.2) ↔ O.MiddleAdj v mv := by
      intro v mv
      rw [(orientationCastLE hm hn O).middleAdj_iff_exists_arcTag, O.middleAdj_iff_exists_arcTag]
      refine ⟨?_, ?_⟩
      · rintro ⟨w', ht'⟩
        obtain ⟨v₀, w₀, hv₀, hw₀⟩ := hasIncidentArcTag_orientationCastLE_dest hm hn O ht'
        have hinj : Function.Injective (Sum.map (Fin.castLE hm) (Fin.castLE hn)) :=
          Function.Injective.sumMap (Fin.castLE_injective hm) (Fin.castLE_injective hn)
        have hveq : v₀ = v := hinj hv₀.symm
        rw [hv₀, hveq, hw₀, hasIncidentArcTag_orientationCastLE_iff hm hn O v w₀ mv] at ht'
        exact ⟨w₀, ht'⟩
      · rintro ⟨w, ht⟩
        exact ⟨_, (hasIncidentArcTag_orientationCastLE_iff hm hn O v w mv).mpr ht⟩
    rcases x with v₁ | ⟨c₁, d₁⟩ <;> rcases y with v₂ | ⟨c₂, d₂⟩
    · simp
    · change (orientationCastLE hm hn O).middleLink.Adj
          (Sum.inl (Sum.map (Fin.castLE hm) (Fin.castLE hn) v₁))
          (Sum.inr (castLEColorEquiv hm hn P c₂, d₂)) ↔
        O.middleLink.Adj (Sum.inl v₁) (Sum.inr (c₂, d₂))
      rw [ProductSubstructure.Orientation.middleLink_adj_inl_inr,
        ProductSubstructure.Orientation.middleLink_adj_inl_inr]
      exact hadj v₁ (c₂, d₂)
    · change (orientationCastLE hm hn O).middleLink.Adj
          (Sum.inr (castLEColorEquiv hm hn P c₁, d₁))
          (Sum.inl (Sum.map (Fin.castLE hm) (Fin.castLE hn) v₂)) ↔
        O.middleLink.Adj (Sum.inr (c₁, d₁)) (Sum.inl v₂)
      rw [ProductSubstructure.Orientation.middleLink_adj_inr_inl,
        ProductSubstructure.Orientation.middleLink_adj_inr_inl]
      exact hadj v₂ (c₁, d₁)
    · simp

private lemma middleLinkEmbCastLE_isolated {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    {P : ProductSubstructure (Fin m) (Fin n)} (O : P.Orientation) :
    ∀ w₁ w₂, (orientationCastLE hm hn O).middleLink.Adj w₁ w₂ →
      w₁ ∈ Set.range (middleLinkEmbCastLE hm hn O) ∧
        w₂ ∈ Set.range (middleLinkEmbCastLE hm hn O) := by
  have half : ∀ (v' : Fin m' ⊕ Fin n') (mv' : (P.castLE hm hn).MiddleVert),
      (orientationCastLE hm hn O).MiddleAdj v' mv' →
        Sum.inl v' ∈ Set.range (middleLinkEmbCastLE hm hn O) ∧
          Sum.inr mv' ∈ Set.range (middleLinkEmbCastLE hm hn O) := by
    intro v' ⟨col, d⟩ h
    obtain ⟨c, hc⟩ := (castLEColorEquiv hm hn P).surjective col
    rw [(orientationCastLE hm hn O).middleAdj_iff_exists_arcTag] at h
    obtain ⟨w', ht⟩ := h
    obtain ⟨v, _, rfl, _⟩ := hasIncidentArcTag_orientationCastLE_dest hm hn O ht
    exact ⟨⟨Sum.inl v, rfl⟩, ⟨Sum.inr (c, d), by simp [middleLinkEmbCastLE, hc]⟩⟩
  rintro (v₁ | m₁) (v₂ | m₂) h
  · exact h.elim
  · exact half v₁ m₂ h
  · exact (half v₂ m₁ h).symm
  · exact h.elim

/-- `ProductSubstructure.castLE` preserves middle-link `halfGirth` across any orientations. -/
theorem halfGirth_middleLink_castLE_eq {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    {P : ProductSubstructure (Fin m) (Fin n)}
    (O : P.Orientation) (O' : (P.castLE hm hn).Orientation) :
    halfGirth O.middleLink = halfGirth O'.middleLink := by
  have heg : O.middleLink.egirth = (orientationCastLE hm hn O).middleLink.egirth :=
    egirth_eq_of_isolated_emb (middleLinkEmbCastLE hm hn O) (middleLinkEmbCastLE_isolated hm hn O)
  rw [O'.halfGirth_middleLink_eq (orientationCastLE hm hn O), halfGirth_def, halfGirth_def, heg]

private lemma hasNoFold_orientationCastLE_iff {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    {P : ProductSubstructure (Fin m) (Fin n)} (O : P.Orientation) :
    (orientationCastLE hm hn O).HasNoFold ↔ O.HasNoFold := by
  rw [(orientationCastLE hm hn O).hasNoFold_iff_arcTag_inj, O.hasNoFold_iff_arcTag_inj]
  let f : Fin m ⊕ Fin n → Fin m' ⊕ Fin n' := Sum.map (Fin.castLE hm) (Fin.castLE hn)
  have hf_inj : Function.Injective f :=
    Function.Injective.sumMap (Fin.castLE_injective hm) (Fin.castLE_injective hn)
  refine ⟨fun hinj v w₁ w₂ mv h₁ h₂ ↦ hf_inj (hinj
      ((hasIncidentArcTag_orientationCastLE_iff hm hn O v w₁ mv).mpr h₁)
      ((hasIncidentArcTag_orientationCastLE_iff hm hn O v w₂ mv).mpr h₂)),
    fun hinj v' w₁' w₂' mv' h₁' h₂' ↦ ?_⟩
  obtain ⟨v₁, w₁, hv₁, hw₁⟩ := hasIncidentArcTag_orientationCastLE_dest hm hn O h₁'
  obtain ⟨v₂, w₂, hv₂, hw₂⟩ := hasIncidentArcTag_orientationCastLE_dest hm hn O h₂'
  have hveq : v₂ = v₁ := hf_inj (hv₂.symm.trans hv₁)
  obtain ⟨c, hc⟩ := (castLEColorEquiv hm hn P).surjective mv'.1
  have hmv : mv' = (castLEColorEquiv hm hn P c, mv'.2) := Prod.ext hc.symm rfl
  rw [hv₁, hw₁, hmv] at h₁'
  rw [hv₂, hveq, hw₂, hmv] at h₂'
  have h₁ := (hasIncidentArcTag_orientationCastLE_iff hm hn O v₁ w₁ (c, mv'.2)).mp h₁'
  have h₂ := (hasIncidentArcTag_orientationCastLE_iff hm hn O v₁ w₂ (c, mv'.2)).mp h₂'
  rw [hw₁, hw₂, hinj h₁ h₂]

private lemma ugirth_horizAB_orientationCastLE {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    {P : ProductSubstructure (Fin m) (Fin n)} (O : P.Orientation) :
    ugirth (orientationCastLE hm hn O).horizAB = ugirth O.horizAB := by
  let embA : P.undirHorizGraphA ↪g (P.castLE hm hn).undirHorizGraphA :=
    ⟨⟨Fin.castLE hm, Fin.castLE_injective hm⟩,
      fun {_ _} ↦ undirHorizGraphA_castLE_apply_adj hm hn P _ _⟩
  let embB : P.undirHorizGraphB ↪g (P.castLE hm hn).undirHorizGraphB :=
    ⟨⟨Fin.castLE hn, Fin.castLE_injective hn⟩,
      fun {_ _} ↦ undirHorizGraphB_castLE_apply_adj hm hn P _ _⟩
  have hegA : P.undirHorizGraphA.egirth = (P.castLE hm hn).undirHorizGraphA.egirth :=
    egirth_eq_of_isolated_emb embA fun x y hadj ↦ by
      obtain ⟨a₁, a₂, h1, h2, _⟩ := (undirHorizGraphA_castLE_adj hm hn P x y).mp hadj
      exact ⟨⟨a₁, h1⟩, ⟨a₂, h2⟩⟩
  have hegB : P.undirHorizGraphB.egirth = (P.castLE hm hn).undirHorizGraphB.egirth :=
    egirth_eq_of_isolated_emb embB fun x y hadj ↦ by
      obtain ⟨b₁, b₂, h1, h2, _⟩ := (undirHorizGraphB_castLE_adj hm hn P x y).mp hadj
      exact ⟨⟨b₁, h1⟩, ⟨b₂, h2⟩⟩
  rw [(orientationCastLE hm hn O).ugirth_horizAB, O.ugirth_horizAB, hegA, hegB]

private lemma hasTripleGirth_orientationCastLE_iff {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    {P : ProductSubstructure (Fin m) (Fin n)} (O : P.Orientation) :
    (orientationCastLE hm hn O).HasTripleGirth ↔ O.HasTripleGirth := by
  have hgp (p q : ℕ) : (orientationCastLE hm hn O).HasGirthPair p q ↔ O.HasGirthPair p q := by
    rw [ProductSubstructure.Orientation.hasGirthPair_def,
      ProductSubstructure.Orientation.hasGirthPair_def,
      ugirth_horizAB_orientationCastLE hm hn O,
      ← halfGirth_middleLink_castLE_eq hm hn O (orientationCastLE hm hn O)]
  rw [ProductSubstructure.Orientation.hasTripleGirth_def,
    ProductSubstructure.Orientation.hasTripleGirth_def]
  simp only [hgp]

/-- `ProductSubstructure.castLE` preserves validity (`IsValid`). -/
theorem isValid_castLE_iff {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    {P : ProductSubstructure (Fin m) (Fin n)} :
    (P.castLE hm hn).IsValid ↔ P.IsValid := by
  rw [ProductSubstructure.isValid_iff_exists_hasNoFold_and_hasTripleGirth,
    ProductSubstructure.isValid_iff_exists_hasNoFold_and_hasTripleGirth]
  refine (orientationCastLEEquiv hm hn P).symm.exists_congr_left.trans (exists_congr fun O ↦ ?_)
  change (orientationCastLE hm hn O).HasNoFold ∧ (orientationCastLE hm hn O).HasTripleGirth ↔
    O.HasNoFold ∧ O.HasTripleGirth
  rw [hasNoFold_orientationCastLE_iff hm hn O, hasTripleGirth_orientationCastLE_iff hm hn O]

end EmbeddingInvariance

end Papers.arxiv_2501_07646
