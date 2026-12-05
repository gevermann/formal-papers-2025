module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser, Radu Curticapean, Julian
   Dörfler, and Christian Ikenmeyer, "Which Graph Motif Parameters Count？", lipics-mfcs-2025-23,
   DOI: https://doi.org/10.4230/LIPIcs.MFCS.2025.23. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2025_23.OrderedGraph
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.PiLex
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.Sigma
import Mathlib.Order.Sum.Order

/-!
# Induced Ramsey theorems for ordered graphs

Proves the Nešetřil–Rödl induced Ramsey theorem for finite ordered simple graphs (Lemma 20, in
both its repaired form for arbitrary `F, G` and its exact `|Φ(...)| = 1` form when `F` embeds into
`G`, together with the counterexample showing `F ⋢ G` fails `|Φ(...)| = 1`), and the full induced
subgraph poset Ramsey theorem (Proposition 21).
-/

public section

namespace Papers.lipics_mfcs_2025_23

/-! ### Finite Hypergraph Ramsey Theorem -/

private lemma hypergraphRamsey_step {k : ℕ}
    (ihk : ∀ (c : ℕ) [NeZero c] (m : Fin c → ℕ), ∃ N : ℕ,
      ∀ Φ : {s : Finset (Fin N) // s.card = k} → Fin c,
        ∃ (i : Fin c) (S : Finset (Fin N)),
          S.card = m i ∧ ∀ t (ht : t.card = k), t ⊆ S → Φ ⟨t, ht⟩ = i) :
    ∀ (total : ℕ) (c : ℕ) [NeZero c] (m : Fin c → ℕ), (∑ i, m i) ≤ total → ∃ N : ℕ,
      ∀ Φ : {s : Finset (Fin N) // s.card = k + 1} → Fin c,
        ∃ (i : Fin c) (S : Finset (Fin N)),
          S.card = m i ∧ ∀ t (ht : t.card = k + 1), t ⊆ S → Φ ⟨t, ht⟩ = i := by
  classical
  intro total
  induction total using Nat.strong_induction_on with
  | ind total ih_tot =>
    intro c hc m hm
    by_cases hsmall : ∃ i : Fin c, m i ≤ k
    · obtain ⟨i, hi⟩ := hsmall
      refine ⟨m i, fun Φ => ⟨i, Finset.univ, Finset.card_fin (m i), fun t ht _ => ?_⟩⟩
      have hle : t.card ≤ (Finset.univ : Finset (Fin (m i))).card :=
        Finset.card_le_card (Finset.subset_univ t)
      rw [Finset.card_fin] at hle
      omega
    · push Not at hsmall
      have hm_lt : ∀ i : Fin c,
          (∑ j : Fin c, Function.update m i (m i - 1) j) < total := by
        intro i
        have hpos : 0 < m i := lt_of_le_of_lt (Nat.zero_le k) (hsmall i)
        have hsum : (∑ j, Function.update m i (m i - 1) j) + 1 = ∑ j, m j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ m (Finset.mem_univ i)]
          have herase : (∑ j ∈ Finset.univ.erase i, Function.update m i (m i - 1) j) =
              ∑ j ∈ Finset.univ.erase i, m j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
          rw [herase, Function.update_self]
          omega
        omega
      have hN : ∀ i : Fin c, ∃ Ni : ℕ,
          ∀ Φ : {s : Finset (Fin Ni) // s.card = k + 1} → Fin c,
            ∃ (j : Fin c) (S : Finset (Fin Ni)),
              S.card = Function.update m i (m i - 1) j ∧
                ∀ t (ht : t.card = k + 1), t ⊆ S → Φ ⟨t, ht⟩ = j :=
        fun i => ih_tot _ (hm_lt i) c (Function.update m i (m i - 1)) le_rfl
      choose N_vec hN_vec using hN
      obtain ⟨N', hN'⟩ := ihk c N_vec
      refine ⟨N' + 1, fun Φ => ?_⟩
      let v₀ : Fin (N' + 1) := Fin.last N'
      let emb : Fin N' ↪ Fin (N' + 1) := Fin.castSuccEmb
      let Ψ : {u : Finset (Fin N') // u.card = k} → Fin c := fun ⟨u, hu⟩ =>
        Φ ⟨insert v₀ (u.map emb), by
          have hv₀ : v₀ ∉ u.map emb := by
            simp only [Finset.mem_map, emb, Fin.castSuccEmb_apply, not_exists, not_and]
            intro x _ hxeq
            have := congrArg Fin.val hxeq
            simp [v₀] at this
            omega
          rw [Finset.card_insert_of_notMem hv₀, Finset.card_map, hu]⟩
      obtain ⟨i, S', hS'_card, hS'_mono⟩ := hN' Ψ
      let eS' : Fin (N_vec i) ≃ S' := (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_coe, hS'_card])).symm
      let embS : Fin (N_vec i) ↪ Fin (N' + 1) :=
        ⟨fun x => emb (eS' x).1, fun x y hxy => by
          apply eS'.injective
          apply Subtype.ext
          exact emb.injective hxy⟩
      let Φ' : {s : Finset (Fin (N_vec i)) // s.card = k + 1} → Fin c := fun ⟨s, hs⟩ =>
        Φ ⟨s.map embS, by rw [Finset.card_map, hs]⟩
      obtain ⟨j, T, hT_card, hT_mono⟩ := hN_vec i Φ'
      by_cases hji : j = i
      · rw [hji, Function.update_self] at hT_card
        let T_N : Finset (Fin (N' + 1)) := T.map embS
        have hv₀_not : v₀ ∉ T_N := by
          simp only [T_N, Finset.mem_map, not_exists, not_and]
          intro x _ hxeq
          have := congrArg Fin.val hxeq
          simp [v₀, embS, emb] at this
          omega
        refine ⟨i, insert v₀ T_N, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hv₀_not, Finset.card_map, hT_card]
          have hki := hsmall i
          omega
        · intro t ht ht_sub
          by_cases hv₀_mem : v₀ ∈ t
          · let u_N : Finset (Fin (N' + 1)) := t.erase v₀
            have hu_N_sub : u_N ⊆ S'.map emb := by
              intro x hx
              have hx_mem := ht_sub (Finset.mem_of_mem_erase hx)
              rcases Finset.mem_insert.mp hx_mem with rfl | hxT
              · exact absurd hx (Finset.notMem_erase _ _)
              · obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hxT
                exact Finset.mem_map.mpr ⟨(eS' y).1, (eS' y).2, rfl⟩
            let u : Finset (Fin N') := S'.filter fun x => emb x ∈ u_N
            have huS' : u ⊆ S' := Finset.filter_subset _ _
            have hu_eq : u.map emb = u_N := by
              ext z
              simp only [u, Finset.mem_map, Finset.mem_filter]
              constructor
              · rintro ⟨x, ⟨_, hxu⟩, rfl⟩; exact hxu
              · intro hz
                obtain ⟨x, hxS', rfl⟩ := Finset.mem_map.mp (hu_N_sub hz)
                exact ⟨x, ⟨hxS', hz⟩, rfl⟩
            have hu_card : u.card = k := by
              have h1 : u_N.card = k := by
                rw [Finset.card_erase_of_mem hv₀_mem, ht]; omega
              rw [← hu_eq, Finset.card_map] at h1
              exact h1
            have ht_eq : t = insert v₀ (u.map emb) := by
              rw [hu_eq, Finset.insert_erase hv₀_mem]
            have hspec := hS'_mono u hu_card huS'
            have hΦeq : Φ ⟨t, ht⟩ = Ψ ⟨u, hu_card⟩ := by
              dsimp only [Ψ]
              congr 1
              exact Subtype.ext ht_eq
            rw [hΦeq]
            exact hspec
          · have ht_sub_T : t ⊆ T_N := by
              intro x hx
              rcases Finset.mem_insert.mp (ht_sub hx) with rfl | hxT
              · exact absurd hx hv₀_mem
              · exact hxT
            let t' : Finset (Fin (N_vec i)) := Finset.univ.filter fun x => embS x ∈ t
            have ht'_sub : t' ⊆ T := by
              intro x hx
              have hxt := (Finset.mem_filter.mp hx).2
              obtain ⟨y, hyT, hyx⟩ := Finset.mem_map.mp (ht_sub_T hxt)
              rwa [← embS.injective hyx]
            have ht'_map : t'.map embS = t := by
              ext z
              simp only [t', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨x, hx, rfl⟩; exact hx
              · intro hz
                obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp (ht_sub_T hz)
                exact ⟨x, hz, rfl⟩
            have ht'_card : t'.card = k + 1 := by
              have h1 := congrArg Finset.card ht'_map
              rw [Finset.card_map, ht] at h1
              exact h1
            have hspec := hT_mono t' ht'_card ht'_sub
            have hΦeq : Φ ⟨t, ht⟩ = Φ' ⟨t', ht'_card⟩ := by
              dsimp only [Φ']
              congr 1
              exact Subtype.ext ht'_map.symm
            rw [hΦeq]
            exact hspec.trans hji
      · rw [Function.update_of_ne hji] at hT_card
        refine ⟨j, T.map embS, by rw [Finset.card_map, hT_card], fun t ht ht_sub => ?_⟩
        let t' : Finset (Fin (N_vec i)) := Finset.univ.filter fun x => embS x ∈ t
        have ht'_sub : t' ⊆ T := by
          intro x hx
          have hxt := (Finset.mem_filter.mp hx).2
          obtain ⟨y, hyT, hyx⟩ := Finset.mem_map.mp (ht_sub hxt)
          rwa [← embS.injective hyx]
        have ht'_map : t'.map embS = t := by
          ext z
          simp only [t', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hz
            obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp (ht_sub hz)
            exact ⟨x, hz, rfl⟩
        have ht'_card : t'.card = k + 1 := by
          have h1 := congrArg Finset.card ht'_map
          rw [Finset.card_map, ht] at h1
          exact h1
        have hspec := hT_mono t' ht'_card ht'_sub
        have hΦeq : Φ ⟨t, ht⟩ = Φ' ⟨t', ht'_card⟩ := by
          dsimp only [Φ']
          congr 1
          exact Subtype.ext ht'_map.symm
        rw [hΦeq]
        exact hspec

private lemma exists_hypergraphRamsey_aux (k : ℕ) :
    ∀ (c : ℕ) [NeZero c] (m : Fin c → ℕ), ∃ N : ℕ,
      ∀ Φ : {s : Finset (Fin N) // s.card = k} → Fin c,
        ∃ (i : Fin c) (S : Finset (Fin N)),
          S.card = m i ∧ ∀ t (ht : t.card = k), t ⊆ S → Φ ⟨t, ht⟩ = i := by
  induction k with
  | zero =>
    intro c hc m
    let M := Finset.univ.sup m
    refine ⟨M, fun Φ => ?_⟩
    let col : Fin c := Φ ⟨∅, Finset.card_empty⟩
    have hle : m col ≤ M := Finset.le_sup (Finset.mem_univ col)
    let S : Finset (Fin M) := (Finset.univ : Finset (Fin (m col))).map (Fin.castLEEmb hle)
    refine ⟨col, S, ?_, ?_⟩
    · rw [Finset.card_map, Finset.card_fin]
    · intro t ht _
      have ht0 : t = ∅ := Finset.card_eq_zero.mp ht
      subst ht0
      rfl
  | succ k ih =>
    intro c hc m
    exact hypergraphRamsey_step ih (∑ i, m i) c m le_rfl

/-- **Finite hypergraph Ramsey theorem**: for every `k, n, c` with `0 < c`, there exists `N ≥ n`
such that every `c`-coloring of the `k`-element subsets of `Fin N` admits a monochromatic
`n`-element subset. -/
theorem exists_hypergraphRamsey (k n c : ℕ) (hc : 0 < c) :
    ∃ N : ℕ, n ≤ N ∧ ∀ Φ : {s : Finset (Fin N) // s.card = k} → Fin c,
      ∃ (col : Fin c) (S : Finset (Fin N)),
        S.card = n ∧ ∀ t (ht : t.card = k), t ⊆ S → Φ ⟨t, ht⟩ = col := by
  have : NeZero c := ⟨Nat.ne_of_gt hc⟩
  obtain ⟨N, hN⟩ := exists_hypergraphRamsey_aux k c (fun _ => n)
  refine ⟨N, ?_, fun Φ => hN Φ⟩
  obtain ⟨col, S, hS, _⟩ := hN (fun _ => 0)
  calc n = S.card := hS.symm
    _ ≤ Fintype.card (Fin N) := Finset.card_le_univ S
    _ = N := Fintype.card_fin N

/-! ### Partite Ordered Graphs and the Partite Lemma -/

private structure PartiteGraph (n : ℕ) where
  V : Fin n → Type
  fintype : ∀ i, Fintype (V i)
  linearOrder : ∀ i, LinearOrder (V i)
  edgeSet : (i j : Fin n) → Set (V i × V j)
  symm : ∀ {i j x y}, (x, y) ∈ edgeSet i j → (y, x) ∈ edgeSet j i
  no_intra : ∀ {i x y}, (x, y) ∉ edgeSet i i

private abbrev PartiteGraph.adj {n : ℕ} (P : PartiteGraph n) (i j : Fin n)
    (x : P.V i) (y : P.V j) : Prop :=
  (x, y) ∈ P.edgeSet i j

private structure PartiteEmb {n : ℕ} (P Q : PartiteGraph n) where
  emb : ∀ i : Fin n, @OrderEmbedding (P.V i) (Q.V i)
    (@Preorder.toLE _ (P.linearOrder i).toPreorder)
    (@Preorder.toLE _ (Q.linearOrder i).toPreorder)
  map_adj_iff : ∀ {i j : Fin n} {x : P.V i} {y : P.V j},
    Q.adj i j (emb i x) (emb j y) ↔ P.adj i j x y

namespace PartiteEmb

private def refl {n : ℕ} (P : PartiteGraph n) : PartiteEmb P P where
  emb := fun i =>
    @RelEmbedding.refl (P.V i) (@LE.le _ (@Preorder.toLE _ (P.linearOrder i).toPreorder))
  map_adj_iff := fun {_ _ _ _} => Iff.rfl

private def trans {n : ℕ} {P Q R : PartiteGraph n}
    (f : PartiteEmb P Q) (g : PartiteEmb Q R) : PartiteEmb P R where
  emb := fun i => (f.emb i).trans (g.emb i)
  map_adj_iff := fun {_ _ _ _} => (g.map_adj_iff).trans (f.map_adj_iff)

end PartiteEmb

private def PartiteGraph.toSimpleGraph {n : ℕ} (P : PartiteGraph n) :
    SimpleGraph (Σₗ i : Fin n, P.V i) where
  Adj a b := P.adj (ofLex a).1 (ofLex b).1 (ofLex a).2 (ofLex b).2
  symm := ⟨fun _ _ h => P.symm h⟩
  loopless := ⟨fun _ h => P.no_intra h⟩

@[instance_reducible] private def PartiteGraph.linearOrderSigma {n : ℕ} (P : PartiteGraph n) :
    LinearOrder (Σₗ i : Fin n, P.V i) :=
  @Sigma.Lex.linearOrder (Fin n) P.V _ P.linearOrder

@[instance_reducible] private def PartiteGraph.fintypeSigma {n : ℕ} (P : PartiteGraph n) :
    Fintype (Σₗ i : Fin n, P.V i) := by
  let := P.fintype
  exact inferInstance

private def PartiteEmb.toOrderedGraphEmb {n : ℕ} {P Q : PartiteGraph n}
    (f : PartiteEmb P Q) :
    @OrderedGraphEmb (Σₗ i : Fin n, P.V i) (Σₗ i : Fin n, Q.V i)
      P.linearOrderSigma Q.linearOrderSigma P.toSimpleGraph Q.toSimpleGraph := by
  let := P.linearOrder
  let := Q.linearOrder
  let : LinearOrder (Σₗ i : Fin n, P.V i) := P.linearOrderSigma
  let : LinearOrder (Σₗ i : Fin n, Q.V i) := Q.linearOrderSigma
  refine
    { toFun := fun a => toLex ⟨(ofLex a).1, f.emb (ofLex a).1 (ofLex a).2⟩
      inj' := fun ⟨i, x⟩ ⟨j, y⟩ hab => by
        have hab' := Sigma.ext_iff.mp (toLex.injective hab)
        dsimp only at hab'
        obtain ⟨rfl, h2⟩ := hab'
        have hxy : x = y := (f.emb i).injective (eq_of_heq h2)
        subst hxy
        rfl
      map_rel_iff' := fun {a b} => by
        rcases a with ⟨i, x⟩
        rcases b with ⟨j, y⟩
        change (toLex ⟨i, f.emb i x⟩ : Σₗ k, Q.V k) ≤ (toLex ⟨j, f.emb j y⟩ : Σₗ k, Q.V k) ↔
          (toLex ⟨i, x⟩ : Σₗ k, P.V k) ≤ (toLex ⟨j, y⟩ : Σₗ k, P.V k)
        simp only [Sigma.Lex.le_def]
        constructor
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inl h
          · cases h1
            exact Or.inr ⟨rfl, (f.emb i).map_rel_iff.mp h2⟩
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inl h
          · cases h1
            exact Or.inr ⟨rfl, (f.emb i).map_rel_iff.mpr h2⟩
      map_adj_iff' := fun {a b} => f.map_adj_iff }

private lemma partite_lemma {k : ℕ} (F : SimpleGraph (Fin k))
    (Q : PartiteGraph k) (c : ℕ) (hc : 0 < c) :
    ∃ R : PartiteGraph k,
      ∀ Φ : { σ : ∀ i : Fin k, R.V i // ∀ i j, F.Adj i j ↔ R.adj i j (σ i) (σ j) } → Fin c,
        ∃ (e : PartiteEmb Q R) (col : Fin c),
          ∀ (σ : ∀ i : Fin k, Q.V i) (hσ : ∀ i j, F.Adj i j ↔ Q.adj i j (σ i) (σ j)),
            Φ ⟨fun i => e.emb i (σ i), fun i j => (hσ i j).trans (e.map_adj_iff).symm⟩ = col := by
  classical
  let Alpha := { σ : ∀ i : Fin k, Q.V i // ∀ i j, F.Adj i j ↔ Q.adj i j (σ i) (σ j) }
  let := Q.fintype
  let := Q.linearOrder
  by_cases hA : IsEmpty Alpha
  · refine ⟨Q, fun _ => ⟨PartiteEmb.refl Q, ⟨0, hc⟩, fun σ hσ => ?_⟩⟩
    exact False.elim (hA.false ⟨σ, hσ⟩)
  · have hAne : Nonempty Alpha := not_isEmpty_iff.mp hA
    obtain ⟨ι, hι_fin, hHJ⟩ :=
      Combinatorics.Line.exists_mono_in_high_dimension Alpha (Fin c)
    let N_HJ := Fintype.card ι
    let eι : ι ≃ Fin N_HJ := Fintype.equivFin ι
    let R : PartiteGraph k :=
      { V := fun i => Lex (Fin N_HJ → Q.V i)
        fintype := fun i => inferInstance
        linearOrder := fun i => inferInstance
        edgeSet := fun i j => { p |
          if i = j then False
          else if F.Adj i j then ∀ r : Fin N_HJ, Q.adj i j (ofLex p.1 r) (ofLex p.2 r)
          else ∃ r : Fin N_HJ, Q.adj i j (ofLex p.1 r) (ofLex p.2 r) }
        symm := fun {i j x y} h => by
          simp only [Set.mem_ofPred_eq] at h ⊢
          by_cases hij : i = j
          · simp [hij] at h
          · have hji : j ≠ i := fun h' => hij h'.symm
            simp only [hij, hji, ↓reduceIte] at h ⊢
            by_cases hF : F.Adj i j
            · have hF' : F.Adj j i := hF.symm
              simp only [hF, hF', ↓reduceIte] at h ⊢
              exact fun r => Q.symm (h r)
            · have hF' : ¬ F.Adj j i := fun h' => hF h'.symm
              simp only [hF, hF', ↓reduceIte] at h ⊢
              obtain ⟨r, hr⟩ := h
              exact ⟨r, Q.symm hr⟩
        no_intra := fun {i x y} h => by
          simp only [Set.mem_ofPred_eq, ↓reduceIte] at h }
    refine ⟨R, fun Φ => ?_⟩
    let τ (w : Fin N_HJ → Alpha) :
        { σ : ∀ i : Fin k, R.V i // ∀ i j, F.Adj i j ↔ R.adj i j (σ i) (σ j) } :=
      ⟨fun i => toLex (fun r => (w r).1 i), fun i j => by
        by_cases hij : i = j
        · subst hij
          simp [PartiteGraph.adj, R]
        · by_cases hF : F.Adj i j
          · simp only [PartiteGraph.adj, R, hij, ↓reduceIte, hF, Set.mem_ofPred_eq, true_iff]
            intro r
            exact ((w r).2 i j).mp hF
          · simp only [PartiteGraph.adj, R, hij, ↓reduceIte, hF, Set.mem_ofPred_eq,
              false_iff, not_exists]
            intro r hadj
            exact hF (((w r).2 i j).mpr hadj)⟩
    let C : (ι → Alpha) → Fin c := fun w => Φ (τ (w ∘ eι.symm))
    obtain ⟨l, col, hl⟩ := hHJ C
    let l' : Combinatorics.Line Alpha (Fin N_HJ) :=
      { idxFun := fun r => l.idxFun (eι.symm r)
        proper := by
          obtain ⟨u, hu⟩ := l.proper
          exact ⟨eι u, by simpa using hu⟩ }
    let embFun (i : Fin k) (a : Q.V i) : R.V i :=
      toLex fun r => (l'.idxFun r).elim a (fun σ => σ.1 i)
    have hval (j : Fin k) (x : Q.V j) (r : Fin N_HJ) :
        embFun j x r = (l'.idxFun r).elim x (fun σ => σ.1 j) := rfl
    have hemb_strict (i : Fin k) : StrictMono (embFun i) := by
      intro a b hab
      obtain ⟨r₀, hr₀⟩ := l'.proper
      let S : Finset (Fin N_HJ) := Finset.univ.filter fun r => l'.idxFun r = none
      have hS : S.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀⟩⟩
      let rmin := S.min' hS
      have hrmin_mem : rmin ∈ S := Finset.min'_mem S hS
      have hrmin_none : l'.idxFun rmin = none := (Finset.mem_filter.mp hrmin_mem).2
      change Pi.Lex (· < ·) (· < ·) (ofLex (embFun i a)) (ofLex (embFun i b))
      refine ⟨rmin, fun r hr => ?_, ?_⟩
      · have hr_not : l'.idxFun r ≠ none := by
          intro hnone
          have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hnone⟩
          exact absurd (Finset.min'_le S r hrS) (not_le_of_gt hr)
        cases hopt : l'.idxFun r with
        | none => exact absurd hopt hr_not
        | some σ =>
          change embFun i a r = embFun i b r
          simp [hval, hopt]
      · change embFun i a rmin < embFun i b rmin
        simp [hval, hrmin_none, hab]
    have hemb_adj : ∀ {i j : Fin k} {a : Q.V i} {b : Q.V j},
        R.adj i j (embFun i a) (embFun j b) ↔ Q.adj i j a b := by
      intro i j a b
      by_cases hij : i = j
      · subst hij
        simp [PartiteGraph.adj, R, Q.no_intra]
      · obtain ⟨r₀, hr₀⟩ := l'.proper
        by_cases hF : F.Adj i j
        · simp only [PartiteGraph.adj, R, hij, ↓reduceIte, hF, Set.mem_ofPred_eq]
          constructor
          · intro hall
            have := hall r₀
            simpa [hval, hr₀] using this
          · intro hab r
            cases hopt : l'.idxFun r with
            | none => simpa [hval, hopt] using hab
            | some σ => simpa [hval, hopt] using (σ.2 i j).mp hF
        · simp only [PartiteGraph.adj, R, hij, ↓reduceIte, hF, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨r, hr⟩
            cases hopt : l'.idxFun r with
            | none => simpa [hval, hopt] using hr
            | some σ =>
              exfalso
              exact hF (((σ.2 i j).mpr (by simpa [hval, hopt] using hr)))
          · intro hab
            exact ⟨r₀, by simpa [hval, hr₀] using hab⟩
    refine ⟨⟨fun i => ⟨⟨embFun i, (hemb_strict i).injective⟩,
      fun {a b} => (hemb_strict i).le_iff_le⟩, hemb_adj⟩, col, fun σ hσ => ?_⟩
    have hline : (fun i => embFun i (σ i)) = (τ (l' ⟨σ, hσ⟩)).1 := by
      funext i
      exact congrArg toLex (by
        funext r
        simp only [Combinatorics.Line.coe_apply]
        cases l'.idxFun r <;> rfl)
    have heq_l : (l ⟨σ, hσ⟩ ∘ eι.symm) = l' ⟨σ, hσ⟩ := by
      ext r
      simp [l', Combinatorics.Line.coe_apply]
    have hC := hl ⟨σ, hσ⟩
    dsimp only [C] at hC
    rw [heq_l] at hC
    convert hC using 2
    exact Subtype.ext hline

/-! ### Partite Step and Full Partite Construction -/

private def subPartite {N k : ℕ} (I : Fin k ↪o Fin N) (P : PartiteGraph N) : PartiteGraph k where
  V m := P.V (I m)
  fintype m := P.fintype (I m)
  linearOrder m := P.linearOrder (I m)
  edgeSet m₁ m₂ := P.edgeSet (I m₁) (I m₂)
  symm h := P.symm h
  no_intra h := P.no_intra h

private abbrev stepV {N k : ℕ} (I : Fin k ↪o Fin N) (P : PartiteGraph N)
    (R : PartiteGraph k) (E : Type) (i : Fin N) : Type :=
  { x : (Σₗ m : Fin k, R.V m) ⊕ₗ (E ×ₗ P.V i) //
    match ofLex x with
    | .inl s => I (ofLex s).1 = i
    | .inr _ => i ∉ Set.range I }

private def embInl {N k : ℕ} {I : Fin k ↪o Fin N} {P : PartiteGraph N} {R : PartiteGraph k}
    (e₀ : PartiteEmb (subPartite I P) R) {i : Fin N} (m : Fin k) (hm : I m = i) (v : P.V i) :
    stepV I P R (PartiteEmb (subPartite I P) R) i :=
  let v' : P.V (I m) := cast (congrArg P.V hm.symm) v
  ⟨Sum.inlₗ (toLex ⟨m, e₀.emb m v'⟩), hm⟩

private def embInr {N k : ℕ} {I : Fin k ↪o Fin N} {P : PartiteGraph N} {R : PartiteGraph k}
    {E : Type} (e₀ : E) {i : Fin N} (hi : i ∉ Set.range I) (v : P.V i) :
    stepV I P R E i :=
  ⟨Sum.inrₗ (toLex (e₀, v)), hi⟩

private lemma embInl_eq_of_eq {N k : ℕ} {I : Fin k ↪o Fin N} {P : PartiteGraph N}
    {R : PartiteGraph k} (e₀ : PartiteEmb (subPartite I P) R)
    {i : Fin N} {m₁ m₂ : Fin k} (hm₁ : I m₁ = i) (hm₂ : I m₂ = i) (v : P.V i) :
    embInl e₀ m₁ hm₁ v = embInl e₀ m₂ hm₂ v := by
  have hm : m₁ = m₂ := I.injective (hm₁.trans hm₂.symm)
  subst hm
  rfl

private lemma embInl_strict {N k : ℕ} {I : Fin k ↪o Fin N} {P : PartiteGraph N}
    {R : PartiteGraph k} [LinearOrder (PartiteEmb (subPartite I P) R)]
    (e₀ : PartiteEmb (subPartite I P) R)
    {i : Fin N} (m : Fin k) (hm : I m = i) (a b : P.V i)
    (hab : (P.linearOrder i).lt a b) :
    @LT.lt (stepV I P R (PartiteEmb (subPartite I P) R) i)
      (@Preorder.toLT _ (@PartialOrder.toPreorder _ (@LinearOrder.toPartialOrder _
        (@Subtype.instLinearOrder _
          (@Sum.Lex.linearOrder _ _
            (@Sigma.Lex.linearOrder _ _ _ R.linearOrder)
            (@Prod.Lex.instLinearOrder _ _ _ (P.linearOrder i))) _))))
      (embInl e₀ m hm a) (embInl e₀ m hm b) := by
  subst hm
  let := P.linearOrder
  let := R.linearOrder
  let := (subPartite I P).linearOrder
  rw [← Subtype.coe_lt_coe]
  dsimp only [embInl]
  rw [cast_eq, cast_eq, Sum.Lex.inl_lt_inl_iff]
  refine Sigma.Lex.right _ _ ?_
  exact (e₀.emb m).lt_iff_lt.mpr hab

private lemma embInr_strict {N k : ℕ} {I : Fin k ↪o Fin N} {P : PartiteGraph N}
    {R : PartiteGraph k} {E : Type} [LinearOrder E]
    (e₀ : E) {i : Fin N} (hi : i ∉ Set.range I) (a b : P.V i)
    (hab : (P.linearOrder i).lt a b) :
    @LT.lt (stepV I P R E i)
      (@Preorder.toLT _ (@PartialOrder.toPreorder _ (@LinearOrder.toPartialOrder _
        (@Subtype.instLinearOrder _
          (@Sum.Lex.linearOrder _ _
            (@Sigma.Lex.linearOrder _ _ _ R.linearOrder)
            (@Prod.Lex.instLinearOrder _ _ _ (P.linearOrder i))) _))))
      (embInr e₀ hi a) (embInr e₀ hi b) := by
  let := P.linearOrder i
  let := R.linearOrder
  rw [← Subtype.coe_lt_coe]
  dsimp only [embInr]
  rw [Sum.Lex.inr_lt_inr_iff]
  exact Prod.Lex.right e₀ hab

private def adjStep {N k : ℕ} {I : Fin k ↪o Fin N} {P : PartiteGraph N} {R : PartiteGraph k}
    (i j : Fin N) (x : stepV I P R (PartiteEmb (subPartite I P) R) i)
    (y : stepV I P R (PartiteEmb (subPartite I P) R) j) : Prop :=
  match ofLex x.1, ofLex y.1 with
  | .inl s₁, .inl s₂ => R.adj (ofLex s₁).1 (ofLex s₂).1 (ofLex s₁).2 (ofLex s₂).2
  | .inr p₁, .inr p₂ => (ofLex p₁).1 = (ofLex p₂).1 ∧ P.adj i j (ofLex p₁).2 (ofLex p₂).2
  | .inl s₁, .inr p₂ =>
    ∃ w₁ : P.V (I (ofLex s₁).1),
      (ofLex p₂).1.emb (ofLex s₁).1 w₁ = (ofLex s₁).2 ∧ P.adj (I (ofLex s₁).1) j w₁ (ofLex p₂).2
  | .inr p₁, .inl s₂ =>
    ∃ w₂ : P.V (I (ofLex s₂).1),
      (ofLex p₁).1.emb (ofLex s₂).1 w₂ = (ofLex s₂).2 ∧ P.adj i (I (ofLex s₂).1) (ofLex p₁).2 w₂

private lemma adjStep_inl_inl {N k : ℕ} {I : Fin k ↪o Fin N} {P : PartiteGraph N}
    {R : PartiteGraph k} (e₀ : PartiteEmb (subPartite I P) R)
    {i j : Fin N} (m₁ : Fin k) (hm₁ : I m₁ = i) (m₂ : Fin k) (hm₂ : I m₂ = j)
    (a : P.V i) (b : P.V j) :
    adjStep i j (embInl e₀ m₁ hm₁ a) (embInl e₀ m₂ hm₂ b) ↔ P.adj i j a b := by
  subst hm₁; subst hm₂
  dsimp only [adjStep, embInl, ofLex_toLex, Sum.inlₗ]
  rw [cast_eq, cast_eq]
  exact e₀.map_adj_iff (i := m₁) (j := m₂) (x := a) (y := b)

private lemma adjStep_inl_inr {N k : ℕ} {I : Fin k ↪o Fin N} {P : PartiteGraph N}
    {R : PartiteGraph k} (e₀ : PartiteEmb (subPartite I P) R)
    {i j : Fin N} (m₁ : Fin k) (hm₁ : I m₁ = i) (hj : j ∉ Set.range I)
    (a : P.V i) (b : P.V j) :
    adjStep i j (embInl e₀ m₁ hm₁ a) (embInr e₀ hj b) ↔ P.adj i j a b := by
  subst hm₁
  dsimp only [adjStep, embInl, embInr, ofLex_toLex, Sum.inlₗ, Sum.inrₗ]
  constructor
  · rintro ⟨w₁, hw₁, hadj⟩
    have hwa := (e₀.emb m₁).injective hw₁
    subst hwa
    exact hadj
  · intro hadj
    exact ⟨a, rfl, hadj⟩

private lemma adjStep_inr_inl {N k : ℕ} {I : Fin k ↪o Fin N} {P : PartiteGraph N}
    {R : PartiteGraph k} (e₀ : PartiteEmb (subPartite I P) R)
    {i j : Fin N} (hi : i ∉ Set.range I) (m₂ : Fin k) (hm₂ : I m₂ = j)
    (a : P.V i) (b : P.V j) :
    adjStep i j (embInr e₀ hi a) (embInl e₀ m₂ hm₂ b) ↔ P.adj i j a b := by
  subst hm₂
  dsimp only [adjStep, embInl, embInr, ofLex_toLex, Sum.inlₗ, Sum.inrₗ]
  constructor
  · rintro ⟨w₂, hw₂, hadj⟩
    have hwb := (e₀.emb m₂).injective hw₂
    subst hwb
    exact hadj
  · intro hadj
    exact ⟨b, rfl, hadj⟩

private lemma adjStep_inr_inr {N k : ℕ} {I : Fin k ↪o Fin N} {P : PartiteGraph N}
    {R : PartiteGraph k} (e₀ : PartiteEmb (subPartite I P) R)
    {i j : Fin N} (hi : i ∉ Set.range I) (hj : j ∉ Set.range I)
    (a : P.V i) (b : P.V j) :
    adjStep i j (embInr e₀ hi a) (embInr e₀ hj b) ↔ P.adj i j a b := by
  dsimp only [adjStep, embInr, ofLex_toLex, Sum.inrₗ]
  simp

private lemma partite_step {N k : ℕ} (I : Fin k ↪o Fin N) (F : SimpleGraph (Fin k))
    (P : PartiteGraph N) (c : ℕ) (hc : 0 < c) :
    ∃ P' : PartiteGraph N,
      ∀ Φ : { σ : ∀ m : Fin k, P'.V (I m) //
          ∀ m₁ m₂, F.Adj m₁ m₂ ↔ P'.adj (I m₁) (I m₂) (σ m₁) (σ m₂) } → Fin c,
        ∃ (e : PartiteEmb P P') (col : Fin c),
          ∀ (σ : ∀ m : Fin k, P.V (I m))
            (hσ : ∀ m₁ m₂, F.Adj m₁ m₂ ↔ P.adj (I m₁) (I m₂) (σ m₁) (σ m₂)),
            Φ ⟨fun m => e.emb (I m) (σ m),
              fun m₁ m₂ => (hσ m₁ m₂).trans (e.map_adj_iff).symm⟩ = col := by
  classical
  let Q := subPartite I P
  obtain ⟨R, hR⟩ := partite_lemma F Q c hc
  let E := PartiteEmb Q R
  let := R.fintype
  let := R.linearOrder
  let := P.fintype
  let := P.linearOrder
  let := Q.fintype
  let := Q.linearOrder
  have : Finite E := Finite.of_injective
    (fun e : E => fun m => (e.emb m : Q.V m → R.V m))
    (fun e₁ e₂ h => by
      cases e₁; cases e₂; congr 1
      ext m x; exact congrFun (congrFun h m) x)
  let : Fintype E := Fintype.ofFinite E
  have hE_lin : Nonempty (LinearOrder E) :=
    ⟨LinearOrder.lift' (Fintype.equivFin E) (Fintype.equivFin E).injective⟩
  let : LinearOrder E := Classical.choice hE_lin
  let (i : Fin N) : LinearOrder (stepV I P R E i) := Subtype.instLinearOrder _
  let (i : Fin N) : Fintype (stepV I P R E i) := Subtype.fintype _
  let P' : PartiteGraph N :=
    { V := stepV I P R E
      fintype := fun i => inferInstance
      linearOrder := fun i => inferInstance
      edgeSet := fun i j => { p | adjStep i j p.1 p.2 }
      symm := fun {i j x y} h => by
        change adjStep i j x y at h
        change adjStep j i y x
        rcases x with ⟨x, hx⟩
        rcases y with ⟨y, hy⟩
        rcases x with ⟨⟨m₁, v₁⟩⟩ | ⟨⟨e₁, v₁⟩⟩ <;> rcases y with ⟨⟨m₂, v₂⟩⟩ | ⟨⟨e₂, v₂⟩⟩
        · exact R.symm h
        · obtain ⟨w₁, hw₁, hadj⟩ := h
          exact ⟨w₁, hw₁, P.symm hadj⟩
        · obtain ⟨w₂, hw₂, hadj⟩ := h
          exact ⟨w₂, hw₂, P.symm hadj⟩
        · exact ⟨h.1.symm, P.symm h.2⟩
      no_intra := fun {i x y} h => by
        change adjStep i i x y at h
        rcases x with ⟨x, hx⟩
        rcases y with ⟨y, hy⟩
        rcases x with ⟨⟨m₁, v₁⟩⟩ | ⟨⟨e₁, v₁⟩⟩ <;> rcases y with ⟨⟨m₂, v₂⟩⟩ | ⟨⟨e₂, v₂⟩⟩
        · have hm : m₁ = m₂ := I.injective (hx.trans hy.symm)
          subst hm
          exact R.no_intra h
        · exact hy ⟨m₁, hx⟩
        · exact hx ⟨m₂, hy⟩
        · exact P.no_intra h.2 }
  refine ⟨P', fun Φ => ?_⟩
  let Φ_R : { σ : ∀ m : Fin k, R.V m // ∀ m₁ m₂, F.Adj m₁ m₂ ↔ R.adj m₁ m₂ (σ m₁) (σ m₂) } →
      Fin c := fun ⟨σ, hσ⟩ =>
    Φ ⟨fun m => ⟨Sum.inlₗ (toLex ⟨m, σ m⟩), rfl⟩, fun m₁ m₂ => hσ m₁ m₂⟩
  obtain ⟨e₀, col, he₀⟩ := hR Φ_R
  let embFun (i : Fin N) (v : P.V i) : P'.V i :=
    if h : i ∈ Set.range I then
      embInl e₀ (Classical.choose h) (Classical.choose_spec h) v
    else
      embInr e₀ h v
  have hemb_strict (i : Fin N) : StrictMono (embFun i) := by
    intro a b hab
    by_cases h : i ∈ Set.range I
    · simp only [embFun, h, ↓reduceDIte]
      exact embInl_strict e₀ (Classical.choose h) (Classical.choose_spec h) a b hab
    · simp only [embFun, h, ↓reduceDIte]
      exact embInr_strict e₀ h a b hab
  have hemb_adj : ∀ {i j : Fin N} {a : P.V i} {b : P.V j},
      P'.adj i j (embFun i a) (embFun j b) ↔ P.adj i j a b := by
    intro i j a b
    by_cases hi : i ∈ Set.range I <;> by_cases hj : j ∈ Set.range I
    · simp only [embFun, hi, hj, ↓reduceDIte]
      exact adjStep_inl_inl e₀ _ (Classical.choose_spec hi) _ (Classical.choose_spec hj) a b
    · simp only [embFun, hi, hj, ↓reduceDIte]
      exact adjStep_inl_inr e₀ _ (Classical.choose_spec hi) hj a b
    · simp only [embFun, hi, hj, ↓reduceDIte]
      exact adjStep_inr_inl e₀ hi _ (Classical.choose_spec hj) a b
    · simp only [embFun, hi, hj, ↓reduceDIte]
      exact adjStep_inr_inr e₀ hi hj a b
  refine ⟨⟨fun i => ⟨⟨embFun i, (hemb_strict i).injective⟩,
    fun {a b} => (hemb_strict i).le_iff_le⟩, hemb_adj⟩, col, fun σ hσ => ?_⟩
  have hspec := he₀ σ hσ
  dsimp only [Φ_R] at hspec
  convert hspec using 2
  apply Subtype.ext
  funext m
  have hex : I m ∈ Set.range I := ⟨m, rfl⟩
  change embFun (I m) (σ m) = ⟨Sum.inlₗ (toLex ⟨m, e₀.emb m (σ m)⟩), rfl⟩
  simp only [embFun, hex, ↓reduceDIte]
  exact embInl_eq_of_eq e₀ (Classical.choose_spec hex) rfl (σ m)

private def oTrans {U W V : Type*} {instU : LinearOrder U} {instW : LinearOrder W}
    {instV : LinearOrder V} {K : SimpleGraph U} {H : SimpleGraph W} {G : SimpleGraph V}
    (f : @OrderedGraphEmb U W instU instW K H)
    (g : @OrderedGraphEmb W V instW instV H G) :
    @OrderedGraphEmb U V instU instV K G :=
  @OrderedGraphEmb.trans U W V instU instW instV K H G f g

private def embOfTuple {N k : ℕ} (F : SimpleGraph (Fin k)) (P : PartiteGraph N)
    (I : Fin k ↪o Fin N) (σ : ∀ m : Fin k, P.V (I m))
    (hσ : ∀ m₁ m₂, F.Adj m₁ m₂ ↔ P.adj (I m₁) (I m₂) (σ m₁) (σ m₂)) :
    @OrderedGraphEmb (Fin k) (Σₗ i : Fin N, P.V i)
      inferInstance P.linearOrderSigma F P.toSimpleGraph := by
  let := P.linearOrder
  let : LinearOrder (Σₗ i : Fin N, P.V i) := P.linearOrderSigma
  refine
    { toFun := fun m => toLex ⟨I m, σ m⟩
      inj' := fun m₁ m₂ h => I.injective (congrArg (fun z => (ofLex z).1) h)
      map_rel_iff' := fun {m₁ m₂} => by
        change (toLex ⟨I m₁, σ m₁⟩ : Σₗ i : Fin N, P.V i) ≤
          (toLex ⟨I m₂, σ m₂⟩ : Σₗ i : Fin N, P.V i) ↔ m₁ ≤ m₂
        rw [Sigma.Lex.le_def]
        constructor
        · rintro (h | ⟨h1, _⟩)
          · exact le_of_lt (I.lt_iff_lt.mp h)
          · exact le_of_eq (I.injective h1)
        · intro h
          rcases lt_or_eq_of_le h with hlt | heq
          · exact Or.inl (I.lt_iff_lt.mpr hlt)
          · subst heq
            exact Or.inr ⟨rfl, le_rfl⟩
      map_adj_iff' := fun {m₁ m₂} => (hσ m₁ m₂).symm }

private lemma partite_tower {N k : ℕ} (L : List (Fin k ↪o Fin N)) (F : SimpleGraph (Fin k))
    (P₀ : PartiteGraph N) (c : ℕ) (hc : 0 < c) :
    ∃ P : PartiteGraph N,
      ∀ Φ : (@OrderedGraphEmb (Fin k) (Σₗ i : Fin N, P.V i)
          inferInstance P.linearOrderSigma F P.toSimpleGraph) → Fin c,
        ∃ (e : PartiteEmb P₀ P) (col : Fin k ↪o Fin N → Fin c),
          ∀ I ∈ L, ∀ (σ : ∀ m : Fin k, P₀.V (I m))
            (hσ : ∀ m₁ m₂, F.Adj m₁ m₂ ↔ P₀.adj (I m₁) (I m₂) (σ m₁) (σ m₂)),
            Φ (oTrans (embOfTuple F P₀ I σ hσ) e.toOrderedGraphEmb) = col I := by
  classical
  induction L with
  | nil =>
    exact ⟨P₀, fun _ => ⟨PartiteEmb.refl P₀, fun _ => ⟨0, hc⟩, fun _ h => by simp at h⟩⟩
  | cons I rest ih =>
    obtain ⟨P₁, hP₁⟩ := ih
    obtain ⟨P₂, hstep⟩ := partite_step I F P₁ c hc
    refine ⟨P₂, fun Φ => ?_⟩
    let Φ_I : { σ : ∀ m : Fin k, P₂.V (I m) //
        ∀ m₁ m₂, F.Adj m₁ m₂ ↔ P₂.adj (I m₁) (I m₂) (σ m₁) (σ m₂) } → Fin c :=
      fun ⟨σ, hσ⟩ => Φ (embOfTuple F P₂ I σ hσ)
    obtain ⟨e₂, col_I, he₂⟩ := hstep Φ_I
    let Φ₁ : (@OrderedGraphEmb (Fin k) (Σₗ i : Fin N, P₁.V i)
        inferInstance P₁.linearOrderSigma F P₁.toSimpleGraph) → Fin c :=
      fun f => Φ (oTrans f e₂.toOrderedGraphEmb)
    obtain ⟨e₁, col_rest, he₁⟩ := hP₁ Φ₁
    refine ⟨e₁.trans e₂, fun J => if J = I then col_I else col_rest J, fun J hJ σ hσ => ?_⟩
    simp only [List.mem_cons] at hJ
    by_cases hJI : J = I
    · subst hJI
      simp only [↓reduceIte]
      have hspec := he₂ (fun m => e₁.emb (J m) (σ m))
        (fun m₁ m₂ => (hσ m₁ m₂).trans (e₁.map_adj_iff).symm)
      dsimp only [Φ_I] at hspec
      convert hspec using 2
      let : LinearOrder (Σₗ i : Fin N, P₂.V i) := P₂.linearOrderSigma
      ext m
      rfl
    · simp only [hJI, ↓reduceIte]
      have hJrest : J ∈ rest := by tauto
      have hspec := he₁ J hJrest σ hσ
      exact hspec

/-! ### Lemma 20 (Nešetřil–Rödl) and Proposition 21 (All Induced Subgraphs Ramsey) -/

/-- **Nešetřil–Rödl induced Ramsey theorem for ordered graphs (Lemma 20, repaired for
arbitrary `F, G`)**: for any finite ordered graphs `F, G` and `t : ℕ`, there exists a finite
ordered graph `H` on `Fin N'` such that for every coloring `Φ` of the induced copies of `F` in
`H` with `{0, ..., t}`, there is an induced copy `G_Φ ⊑ H` isomorphic to `G` on which `Φ` is
constant (assigns at most one color). -/
theorem lemma_20 (k n : ℕ) (F : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n)) (t : ℕ) :
    ∃ (N' : ℕ) (H : SimpleGraph (Fin N')),
      ∀ Φ : { S : Set (Fin N') // Nonempty (F ≃og H.induce S) } → Fin (t + 1),
        ∃ (G_Φ : G ↪og H) (col : Fin (t + 1)),
          ∀ S (hS : Nonempty (F ≃og H.induce S)), S ⊆ Set.range G_Φ → Φ ⟨S, hS⟩ = col := by
  classical
  by_cases hFE : IsEmpty (F ↪og G)
  · refine ⟨n, G, fun _ => ⟨OrderedGraphEmb.refl G, 0, fun S ⟨e⟩ _ => ?_⟩⟩
    exact False.elim (hFE.false ((e.toOrderedGraphEmb).trans (OrderedGraphEmb.induce G S)))
  by_cases hk : k = 0
  · subst hk
    refine ⟨n, G, fun Φ => ?_⟩
    by_cases hS : Nonempty { S : Set (Fin n) // Nonempty (F ≃og G.induce S) }
    · obtain ⟨S₀, hS₀⟩ := hS
      refine ⟨OrderedGraphEmb.refl G, Φ ⟨S₀, hS₀⟩, fun S ⟨e⟩ _ => ?_⟩
      obtain ⟨e₀⟩ := hS₀
      have hSS₀ : S = S₀ := by
        ext x
        constructor
        · intro hx
          exact isEmptyElim (e.toRelIso.symm ⟨x, hx⟩)
        · intro hx
          exact isEmptyElim (e₀.toRelIso.symm ⟨x, hx⟩)
      subst hSS₀
      rfl
    · refine ⟨OrderedGraphEmb.refl G, 0, fun S hS' _ => False.elim (hS ⟨S, hS'⟩)⟩
  · have hc : 0 < t + 1 := Nat.succ_pos t
    obtain ⟨N, hnN, hHR⟩ := exists_hypergraphRamsey k n (t + 1) hc
    let E_S := (Fin n ↪o Fin N)
    have : Finite E_S := Finite.of_injective
      (fun S : E_S => (S : Fin n → Fin N)) DFunLike.coe_injective
    let : Fintype E_S := Fintype.ofFinite E_S
    let : LinearOrder E_S :=
      LinearOrder.lift' (Fintype.equivFin E_S) (Fintype.equivFin E_S).injective
    let V₀ (i : Fin N) : Type := { p : E_S ×ₗ Fin n // (ofLex p).1 (ofLex p).2 = i }
    let (i : Fin N) : Fintype (V₀ i) := Subtype.fintype _
    let (i : Fin N) : LinearOrder (V₀ i) := Subtype.instLinearOrder _
    let P₀ : PartiteGraph N :=
      { V := V₀
        fintype := fun i => inferInstance
        linearOrder := fun i => inferInstance
        edgeSet := fun _ _ =>
          { p | (ofLex p.1.1).1 = (ofLex p.2.1).1 ∧ G.Adj (ofLex p.1.1).2 (ofLex p.2.1).2 }
        symm := fun {i j x y} h => ⟨h.1.symm, h.2.symm⟩
        no_intra := fun {i x y} h => by
          change (ofLex x.1).1 = (ofLex y.1).1 ∧ G.Adj (ofLex x.1).2 (ofLex y.1).2 at h
          have h1 : (ofLex x.1).1 = (ofLex y.1).1 := h.1
          have h2 : (ofLex x.1).1 (ofLex x.1).2 = (ofLex y.1).1 (ofLex y.1).2 :=
            x.2.trans y.2.symm
          rw [h1] at h2
          have hxy : (ofLex x.1).2 = (ofLex y.1).2 := (ofLex y.1).1.injective h2
          rw [hxy] at h
          exact G.loopless.irrefl _ h.2 }
    let L : List (Fin k ↪o Fin N) := Finset.univ.toList
    obtain ⟨P, hP⟩ := partite_tower L F P₀ (t + 1) hc
    let := P.fintypeSigma
    let := P.linearOrderSigma
    let N' := Fintype.card (Σₗ i : Fin N, P.V i)
    let ordIsoFin := (Finset.univ : Finset (Σₗ i : Fin N, P.V i)).orderIsoOfFin rfl
    let ordIso : Fin N' ≃o (Σₗ i : Fin N, P.V i) :=
      { toEquiv := ordIsoFin.toEquiv.trans (Equiv.subtypeUnivEquiv Finset.mem_univ)
        map_rel_iff' := fun {a b} => ordIsoFin.le_iff_le }
    let H : SimpleGraph (Fin N') := P.toSimpleGraph.comap ordIso
    have ordIso_og : @OrderedGraphIso (Fin N') (Σₗ i : Fin N, P.V i)
        inferInstance P.linearOrderSigma H P.toSimpleGraph :=
      { toRelIso := ordIso
        map_adj_iff' := fun {_ _} => Iff.rfl }
    refine ⟨N', H, fun Φ => ?_⟩
    let Φ_P : (@OrderedGraphEmb (Fin k) (Σₗ i : Fin N, P.V i)
        inferInstance P.linearOrderSigma F P.toSimpleGraph) → Fin (t + 1) :=
      fun f =>
        let f' : F ↪og H := oTrans f ordIso_og.symm.toOrderedGraphEmb
        Φ ⟨Set.range f', ⟨f'.isoInduceRange⟩⟩
    obtain ⟨e, col, he⟩ := hP Φ_P
    let Ψ : { s : Finset (Fin N) // s.card = k } → Fin (t + 1) := fun ⟨s, hs⟩ =>
      col ((s.orderIsoOfFin hs).toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ s)))
    obtain ⟨col₀, S_set, hS_card, hS_mono⟩ := hHR Ψ
    let S_emb : E_S :=
      (S_set.orderIsoOfFin hS_card).toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ S_set))
    let g_S : @OrderedGraphEmb (Fin n) (Σₗ i : Fin N, P₀.V i)
        inferInstance P₀.linearOrderSigma G P₀.toSimpleGraph :=
      { toFun := fun u => toLex ⟨S_emb u, ⟨toLex (S_emb, u), rfl⟩⟩
        inj' := fun u v h => S_emb.injective (congrArg (fun z => (ofLex z).1) h)
        map_rel_iff' := fun {u v} => by
          change (toLex ⟨S_emb u, ⟨toLex (S_emb, u), rfl⟩⟩ : Σₗ i : Fin N, P₀.V i) ≤
            (toLex ⟨S_emb v, ⟨toLex (S_emb, v), rfl⟩⟩ : Σₗ i : Fin N, P₀.V i) ↔ u ≤ v
          let := P₀.linearOrderSigma
          rw [Sigma.Lex.le_def]
          constructor
          · rintro (h | ⟨h1, _⟩)
            · exact le_of_lt (S_emb.lt_iff_lt.mp h)
            · exact le_of_eq (S_emb.injective h1)
          · intro h
            rcases lt_or_eq_of_le h with hlt | heq
            · exact Or.inl (S_emb.lt_iff_lt.mpr hlt)
            · subst heq
              exact Or.inr ⟨rfl, le_rfl⟩
        map_adj_iff' := fun {u v} => by
          change (S_emb = S_emb ∧ G.Adj u v) ↔ G.Adj u v
          simp }
    let G_Φ : G ↪og H := oTrans (oTrans g_S e.toOrderedGraphEmb) ordIso_og.symm.toOrderedGraphEmb
    refine ⟨G_Φ, col₀, fun S hS hsub => ?_⟩
    have ⟨eF⟩ := hS
    let fH : F ↪og H := eF.toOrderedGraphEmb.trans (OrderedGraphEmb.induce H S)
    have hfH_range : Set.range fH = S := by
      ext v
      simp only [fH, Set.mem_range, OrderedGraphEmb.trans_apply, OrderedGraphEmb.induce_apply]
      constructor
      · rintro ⟨w, rfl⟩; exact (eF w).2
      · intro hv
        refine ⟨eF.toRelIso.symm ⟨v, hv⟩, ?_⟩
        exact congrArg Subtype.val (eF.apply_symm_apply ⟨v, hv⟩)
    have hfH_sub : ∀ m : Fin k, fH m ∈ Set.range G_Φ := fun m =>
      hsub (hfH_range ▸ Set.mem_range_self m)
    choose fG hfG using hfH_sub
    let hfG_emb : F ↪og G :=
      { toFun := fG
        inj' := fun a b hab => fH.injective (by rw [← hfG a, ← hfG b, hab])
        map_rel_iff' := fun {a b} => by
          change fG a ≤ fG b ↔ a ≤ b
          rw [← G_Φ.strictMono.le_iff_le, hfG a, hfG b]
          exact fH.strictMono.le_iff_le
        map_adj_iff' := fun {a b} => by
          change G.Adj (fG a) (fG b) ↔ F.Adj a b
          rw [← G_Φ.map_adj_iff, hfG a, hfG b]
          exact fH.map_adj_iff }
    let I : Fin k ↪o Fin N := hfG_emb.toRelEmbedding.trans S_emb
    let σ₀ : ∀ m : Fin k, P₀.V (I m) := fun m => ⟨toLex (S_emb, hfG_emb m), rfl⟩
    have hσ₀ : ∀ m₁ m₂, F.Adj m₁ m₂ ↔ P₀.adj (I m₁) (I m₂) (σ₀ m₁) (σ₀ m₂) := by
      intro m₁ m₂
      change F.Adj m₁ m₂ ↔ (S_emb = S_emb ∧ G.Adj (hfG_emb m₁) (hfG_emb m₂))
      simp [hfG_emb.map_adj_iff]
    have hI_mem : I ∈ L := Finset.mem_toList.mpr (Finset.mem_univ I)
    have hspec := he I hI_mem σ₀ hσ₀
    have hΦ_eq : Φ ⟨S, hS⟩ =
        Φ_P (oTrans (embOfTuple F P₀ I σ₀ hσ₀) e.toOrderedGraphEmb) := by
      dsimp only [Φ_P]
      have hf_eq : oTrans (oTrans (embOfTuple F P₀ I σ₀ hσ₀) e.toOrderedGraphEmb)
          ordIso_og.symm.toOrderedGraphEmb = fH := by
        apply OrderedGraphEmb.ext
        intro m
        have hstep1 : oTrans (oTrans (embOfTuple F P₀ I σ₀ hσ₀) e.toOrderedGraphEmb)
            ordIso_og.symm.toOrderedGraphEmb m = G_Φ (fG m) := rfl
        rw [hstep1]
        exact hfG m
      rw [hf_eq]
      congr 1
      exact Subtype.ext hfH_range.symm
    rw [hΦ_eq, hspec]
    let t_set : Finset (Fin N) := Finset.univ.image I
    have ht_card : t_set.card = k := by
      rw [Finset.card_image_of_injective _ I.injective, Finset.card_fin]
    have ht_sub : t_set ⊆ S_set := by
      intro x hx
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx
      exact (S_set.orderIsoOfFin hS_card (hfG_emb m)).2
    have hmono := hS_mono t_set ht_card ht_sub
    have hI_eq : (t_set.orderIsoOfFin ht_card).toOrderEmbedding.trans
        (OrderEmbedding.subtype (· ∈ t_set)) = I := by
      let J : Fin k ↪o Fin N :=
        (t_set.orderIsoOfFin ht_card).toOrderEmbedding.trans
          (OrderEmbedding.subtype (· ∈ t_set))
      have hrange : Set.range J = Set.range I := by
        ext x
        constructor
        · rintro ⟨m, rfl⟩
          have hmem : J m ∈ t_set := (t_set.orderIsoOfFin ht_card m).2
          obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem
          exact ⟨y, hy⟩
        · rintro ⟨m, rfl⟩
          have hm : I m ∈ t_set := Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩
          refine ⟨(t_set.orderIsoOfFin ht_card).symm ⟨I m, hm⟩, ?_⟩
          exact congrArg Subtype.val
            ((t_set.orderIsoOfFin ht_card).apply_symm_apply ⟨I m, hm⟩)
      let e_fin : Fin k ≃o Fin k :=
        { toEquiv := Equiv.ofBijective
            (fun m => (Equiv.ofInjective I I.injective).symm
              ⟨J m, hrange ▸ Set.mem_range_self m⟩)
            (by
              rw [Fintype.bijective_iff_injective_and_card]
              refine ⟨fun a b hab => ?_, rfl⟩
              have h1 := congrArg (fun z => (Equiv.ofInjective I I.injective z).1) hab
              simp only [Equiv.apply_symm_apply] at h1
              exact J.injective h1)
          map_rel_iff' := fun {a b} => by
            change (Equiv.ofInjective I I.injective).symm _ ≤
              (Equiv.ofInjective I I.injective).symm _ ↔ a ≤ b
            rw [← I.le_iff_le]
            have ha : I ((Equiv.ofInjective I I.injective).symm
                ⟨J a, hrange ▸ Set.mem_range_self a⟩) = J a := by
              exact congrArg Subtype.val ((Equiv.ofInjective I I.injective).apply_symm_apply
                ⟨J a, hrange ▸ Set.mem_range_self a⟩)
            have hb : I ((Equiv.ofInjective I I.injective).symm
                ⟨J b, hrange ▸ Set.mem_range_self b⟩) = J b := by
              exact congrArg Subtype.val ((Equiv.ofInjective I I.injective).apply_symm_apply
                ⟨J b, hrange ▸ Set.mem_range_self b⟩)
            rw [ha, hb, J.le_iff_le] }
      have he_id := OrderedGraphIso.orderIso_self_eq_refl e_fin
      apply RelEmbedding.ext
      intro m
      have hpt : e_fin m = m := congrFun (congrArg DFunLike.coe he_id) m
      have h2 := congrArg I hpt
      have ha : I (e_fin m) = J m := by
        exact congrArg Subtype.val ((Equiv.ofInjective I I.injective).apply_symm_apply
          ⟨J m, hrange ▸ Set.mem_range_self m⟩)
      rw [ha] at h2
      change J m = I m
      exact h2
    dsimp only [Ψ] at hmono
    rw [hI_eq] at hmono
    exact hmono

/-- **Lemma 20 (exact `|Φ(...)| = 1` form under `F ⊑ G`)**: when `F` embeds into `G` as an
ordered induced subgraph, the image of `Φ` on the `F`-copies inside `G_Φ` has cardinality `1`. -/
theorem lemma_20_of_embed (k n : ℕ) (F : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n))
    (hFG : Nonempty (F ↪og G)) (t : ℕ) :
    ∃ (N' : ℕ) (H : SimpleGraph (Fin N')),
      ∀ Φ : { S : Set (Fin N') // Nonempty (F ≃og H.induce S) } → Fin (t + 1),
        ∃ (G_Φ : G ↪og H),
          Set.ncard { c : Fin (t + 1) |
            ∃ S, ∃ hS : Nonempty (F ≃og H.induce S),
              S ⊆ Set.range G_Φ ∧ Φ ⟨S, hS⟩ = c } = 1 := by
  classical
  obtain ⟨N', H, hH⟩ := lemma_20 k n F G t
  refine ⟨N', H, fun Φ => ?_⟩
  obtain ⟨G_Φ, col, hcol⟩ := hH Φ
  obtain ⟨f⟩ := hFG
  let fH : F ↪og H := f.trans G_Φ
  have hS_mem : Nonempty (F ≃og H.induce (Set.range fH)) := ⟨fH.isoInduceRange⟩
  have hS_sub : Set.range fH ⊆ Set.range G_Φ := by
    rintro _ ⟨w, rfl⟩
    exact ⟨f w, rfl⟩
  refine ⟨G_Φ, ?_⟩
  have hset : { c : Fin (t + 1) |
      ∃ S, ∃ hS : Nonempty (F ≃og H.induce S), S ⊆ Set.range G_Φ ∧ Φ ⟨S, hS⟩ = c } =
      {col} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨S, hS, hsub, rfl⟩
      exact hcol S hS hsub
    · rintro rfl
      exact ⟨Set.range fH, hS_mem, hS_sub, hcol _ hS_mem hS_sub⟩
  rw [hset, Set.ncard_singleton]

/-- **Counterexample to the literal `|Φ(...)| = 1` conclusion of Lemma 20 without `F ⊑ G`**:
taking `F = K₃`, `G = K₁`, and `t = 0`, every `G_Φ ≅ K₁` contains zero copies of `K₃`, so the
image of `Φ` on `(G_Φ choose F)` has cardinality `0 ≠ 1`. -/
theorem lemma_20_literal_counterexample :
    let F : SimpleGraph (Fin 3) := ⊤
    let G : SimpleGraph (Fin 1) := ⊤
    ∀ (N' : ℕ) (H : SimpleGraph (Fin N'))
      (Φ : { S : Set (Fin N') // Nonempty (F ≃og H.induce S) } → Fin 1)
      (G_Φ : G ↪og H),
      Set.ncard { c : Fin 1 |
        ∃ S, ∃ hS : Nonempty (F ≃og H.induce S),
          S ⊆ Set.range G_Φ ∧ Φ ⟨S, hS⟩ = c } ≠ 1 := by
  classical
  intro F G N' H Φ G_Φ hcard
  rw [Set.ncard_eq_one] at hcard
  obtain ⟨c, hc⟩ := hcard
  have hc_mem : c ∈ { c : Fin 1 |
      ∃ S, ∃ hS : Nonempty (F ≃og H.induce S),
        S ⊆ Set.range G_Φ ∧ Φ ⟨S, hS⟩ = c } := by
    rw [hc]; exact Set.mem_singleton c
  obtain ⟨S, ⟨e⟩, hsub, _⟩ := hc_mem
  have hle : Fintype.card (Fin 3) ≤ Fintype.card (Fin 1) := by
    have hinj : Function.Injective (fun x : Fin 3 =>
        Classical.choose (hsub (e x).2)) := by
      intro x y hxy
      have hx : G_Φ (Classical.choose (hsub (e x).2)) = (e x).1 :=
        Classical.choose_spec (hsub (e x).2)
      have hy : G_Φ (Classical.choose (hsub (e y).2)) = (e y).1 :=
        Classical.choose_spec (hsub (e y).2)
      have h1 : (e x).1 = (e y).1 := hx.symm.trans ((congrArg G_Φ hxy).trans hy)
      exact e.injective (Subtype.ext h1)
    exact Fintype.card_le_of_injective _ hinj
  simp at hle

/-- **Proposition 21 (Ramsey Theorem for the induced subgraph poset)**: for any finite ordered
graph `G : SimpleGraph (Fin n)` and `t : ℕ`, there exists a finite ordered graph `H : SimpleGraph
(Fin N')` such that for every coloring `Φ` of the induced subgraphs of `H` with `{0, ..., t}`,
there is an induced copy `G_Φ ⊑ H` isomorphic to `G` such that isomorphic induced subgraphs of
`G_Φ` receive the same color under `Φ`. -/
theorem proposition_21 (n : ℕ) (G : SimpleGraph (Fin n)) (t : ℕ) :
    ∃ (N' : ℕ) (H : SimpleGraph (Fin N')),
      ∀ Φ : Set (Fin N') → Fin (t + 1),
        ∃ G_Φ : G ↪og H,
          ∀ A B : Set (Fin N'), A ⊆ Set.range G_Φ → B ⊆ Set.range G_Φ →
            Nonempty (H.induce A ≃og H.induce B) → Φ A = Φ B := by
  classical
  let patterns : List (Σ k : ℕ, SimpleGraph (Fin k)) :=
    (Finset.univ : Finset (Finset (Fin n))).toList.map fun (S : Finset (Fin n)) =>
      let k := S.card
      let eS : Fin k ≃o (S : Set (Fin n)) :=
        { toEquiv :=
            { toFun := fun i => ⟨(S.orderIsoOfFin rfl i).1, (S.orderIsoOfFin rfl i).2⟩
              invFun := fun x => (S.orderIsoOfFin rfl).symm ⟨x.1, x.2⟩
              left_inv := fun i => (S.orderIsoOfFin rfl).symm_apply_apply i
              right_inv := fun x => Subtype.ext
                (congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨x.1, x.2⟩)) }
          map_rel_iff' := fun {a b} => (S.orderIsoOfFin rfl).le_iff_le }
      ⟨k, (G.induce (S : Set (Fin n))).comap eS⟩
  have haux : ∀ (L : List (Σ k : ℕ, SimpleGraph (Fin k)))
      (n' : ℕ) (G' : SimpleGraph (Fin n')),
      ∃ (N' : ℕ) (H : SimpleGraph (Fin N')),
        ∀ Φ : Set (Fin N') → Fin (t + 1),
          ∃ G_Φ : G' ↪og H,
            ∀ (p : Σ k : ℕ, SimpleGraph (Fin k)), p ∈ L →
              ∀ A B : Set (Fin N'), A ⊆ Set.range G_Φ → B ⊆ Set.range G_Φ →
                Nonempty (p.2 ≃og H.induce A) → Nonempty (p.2 ≃og H.induce B) → Φ A = Φ B := by
    intro L
    induction L with
    | nil =>
      intro n' G'
      exact ⟨n', G', fun _ => ⟨OrderedGraphEmb.refl G', fun _ hp => by simp at hp⟩⟩
    | cons p rest ih =>
      intro n' G'
      obtain ⟨N₁, H₁, hH₁⟩ := ih n' G'
      obtain ⟨N', H, hH⟩ := lemma_20 p.1 N₁ p.2 H₁ t
      refine ⟨N', H, fun Φ => ?_⟩
      let Φ_p : { S : Set (Fin N') // Nonempty (p.2 ≃og H.induce S) } → Fin (t + 1) :=
        fun ⟨S, _⟩ => Φ S
      obtain ⟨H₁_emb, col_p, hcol_p⟩ := hH Φ_p
      let Φ₁ : Set (Fin N₁) → Fin (t + 1) := fun T => Φ (H₁_emb '' T)
      obtain ⟨G_Φ₁, hrest⟩ := hH₁ Φ₁
      let G_Φ : G' ↪og H := G_Φ₁.trans H₁_emb
      refine ⟨G_Φ, fun q hq A B hA hB hqA hqB => ?_⟩
      have hA_H₁ : A ⊆ Set.range H₁_emb := hA.trans (by
        rintro _ ⟨x, rfl⟩
        exact ⟨G_Φ₁ x, rfl⟩)
      have hB_H₁ : B ⊆ Set.range H₁_emb := hB.trans (by
        rintro _ ⟨x, rfl⟩
        exact ⟨G_Φ₁ x, rfl⟩)
      rcases List.mem_cons.mp hq with rfl | hq_rest
      · have h1 := hcol_p A hqA hA_H₁
        have h2 := hcol_p B hqB hB_H₁
        exact h1.trans h2.symm
      · let A₁ : Set (Fin N₁) := H₁_emb ⁻¹' A
        let B₁ : Set (Fin N₁) := H₁_emb ⁻¹' B
        have hA₁_img : H₁_emb '' A₁ = A := Set.image_preimage_eq_iff.mpr hA_H₁
        have hB₁_img : H₁_emb '' B₁ = B := Set.image_preimage_eq_iff.mpr hB_H₁
        have hA₁_sub : A₁ ⊆ Set.range G_Φ₁ := by
          intro x hx
          obtain ⟨y, hy⟩ := hA hx
          exact ⟨y, H₁_emb.injective hy⟩
        have hB₁_sub : B₁ ⊆ Set.range G_Φ₁ := by
          intro x hx
          obtain ⟨y, hy⟩ := hB hx
          exact ⟨y, H₁_emb.injective hy⟩
        have hqA₁ : Nonempty (q.2 ≃og H₁.induce A₁) := by
          obtain ⟨eA⟩ := hqA
          let imgA : H₁.induce A₁ ≃og H.induce (H₁_emb '' A₁) :=
            { toEquiv := Equiv.Set.image H₁_emb A₁ H₁_emb.injective
              map_rel_iff' := fun {a b} => by
                change H₁_emb a.1 ≤ H₁_emb b.1 ↔ a.1 ≤ b.1
                exact H₁_emb.strictMono.le_iff_le
              map_adj_iff' := fun {a b} => H₁_emb.map_adj_iff }
          have imgA' : H₁.induce A₁ ≃og H.induce A := hA₁_img ▸ imgA
          exact ⟨eA.trans imgA'.symm⟩
        have hqB₁ : Nonempty (q.2 ≃og H₁.induce B₁) := by
          obtain ⟨eB⟩ := hqB
          let imgB : H₁.induce B₁ ≃og H.induce (H₁_emb '' B₁) :=
            { toEquiv := Equiv.Set.image H₁_emb B₁ H₁_emb.injective
              map_rel_iff' := fun {a b} => by
                change H₁_emb a.1 ≤ H₁_emb b.1 ↔ a.1 ≤ b.1
                exact H₁_emb.strictMono.le_iff_le
              map_adj_iff' := fun {a b} => H₁_emb.map_adj_iff }
          have imgB' : H₁.induce B₁ ≃og H.induce B := hB₁_img ▸ imgB
          exact ⟨eB.trans imgB'.symm⟩
        have hspec := hrest q hq_rest A₁ B₁ hA₁_sub hB₁_sub hqA₁ hqB₁
        simpa [Φ₁, hA₁_img, hB₁_img] using hspec
  obtain ⟨N', H, hmain⟩ := haux patterns n G
  refine ⟨N', H, fun Φ => ?_⟩
  obtain ⟨G_Φ, hG_Φ⟩ := hmain Φ
  refine ⟨G_Φ, fun A B hA hB ⟨eAB⟩ => ?_⟩
  let SA : Finset (Fin n) := Finset.univ.filter fun u => G_Φ u ∈ A
  have hSA_img : (fun u => G_Φ u) '' (SA : Set (Fin n)) = A := by
    ext v
    simp only [SA, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hv
      obtain ⟨u, rfl⟩ := hA hv
      exact ⟨u, hv, rfl⟩
  let k := SA.card
  let eSA : Fin k ≃o (SA : Set (Fin n)) :=
    { toEquiv :=
        { toFun := fun i => ⟨(SA.orderIsoOfFin rfl i).1, (SA.orderIsoOfFin rfl i).2⟩
          invFun := fun x => (SA.orderIsoOfFin rfl).symm ⟨x.1, x.2⟩
          left_inv := fun i => (SA.orderIsoOfFin rfl).symm_apply_apply i
          right_inv := fun x => Subtype.ext
            (congrArg Subtype.val ((SA.orderIsoOfFin rfl).apply_symm_apply ⟨x.1, x.2⟩)) }
      map_rel_iff' := fun {a b} => (SA.orderIsoOfFin rfl).le_iff_le }
  let pat : Σ k : ℕ, SimpleGraph (Fin k) :=
    ⟨k, (G.induce (SA : Set (Fin n))).comap eSA⟩
  have hpat_mem : pat ∈ patterns := by
    simp only [patterns, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
    exact ⟨SA, rfl⟩
  let isoA : pat.2 ≃og H.induce A :=
    let iso1 : pat.2 ≃og G.induce (SA : Set (Fin n)) :=
      { toRelIso := eSA
        map_adj_iff' := fun {_ _} => Iff.rfl }
    let iso2 : G.induce (SA : Set (Fin n)) ≃og
        H.induce ((fun u => G_Φ u) '' (SA : Set (Fin n))) :=
      { toEquiv := Equiv.Set.image G_Φ (SA : Set (Fin n)) G_Φ.injective
        map_rel_iff' := fun {a b} => by
          change G_Φ a.1 ≤ G_Φ b.1 ↔ a.1 ≤ b.1
          exact G_Φ.strictMono.le_iff_le
        map_adj_iff' := fun {a b} => G_Φ.map_adj_iff }
    iso1.trans (hSA_img ▸ iso2)
  have hpatA : Nonempty (pat.2 ≃og H.induce A) := ⟨isoA⟩
  have hpatB : Nonempty (pat.2 ≃og H.induce B) := ⟨isoA.trans eAB⟩
  exact hG_Φ pat hpat_mem A B hA hB hpatA hpatB

end Papers.lipics_mfcs_2025_23
