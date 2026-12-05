module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junru Zhou, Yicheng Wang, Pan Li,
   "Branching Strategies Based on Subgraph GNNs: A Study on Theoretical Promise versus Practical
   Reality", arXiv:2512.09355 (v1), https://arxiv.org/abs/2512.09355. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09355.WLRealization

/-!
# Anchored Bipartite 1-WL Realization and Forward WL Invariance

This module proves:

1. **Anchored Subgraph GNN realization**: `exists_relu_subgraphGNN_realizing_anchoredWL` shows
   that any target function invariant under `(anchoredConsMultiset, anchoredVarMultiset)` on a
   finite MILP dataset `D` is realized identically by a 1D-hidden-dimension ReLU
   `BipartiteSubgraphGNN`.
2. **Forward 1-WL invariance**: `bipartiteMPNN_eval_eq_of_bipartiteWL_eq` and
   `modifiedSubgraphGNN_eval_eq_of_anchoredWL_eq` show that every `BipartiteMPNN` and
   `ModifiedSubgraphGNN` is invariant under unanchored and anchored bipartite 1-WL equivalence.

## Source correspondence

Supports finite-dataset `lemma:bridging` (`main.tex:331-353`) and `thm:main` (`main.tex:321-327`).
-/

public section

namespace Papers.arxiv_2512_09355

/-! ### ReLU-Subgraph-GNN Realization of Anchored Bipartite 1-WL Functions -/

/-- Any target map on a finite dataset `D` of MILPs that depends only on the variable-anchored
bipartite 1-WL multisets `(anchoredConsMultiset, anchoredVarMultiset)` at round `L` is realized
identically by a 1D-hidden-dimension ReLU `BipartiteSubgraphGNN`. -/
theorem exists_relu_subgraphGNN_realizing_anchoredWL
    (D : Finset (Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2)) (L dOut : ℕ)
    (target : {m n : ℕ} → StandardMILP m n → Fin n → (Fin dOut → ℝ))
    (htarg : ∀ x₁ ∈ D, ∀ x₂ ∈ D, ∀ j₁ : Fin x₁.1.2, ∀ j₂ : Fin x₂.1.2,
      anchoredConsMultiset x₁.2 j₁ L = anchoredConsMultiset x₂.2 j₂ L →
      anchoredVarMultiset x₁.2 j₁ L = anchoredVarMultiset x₂.2 j₂ L →
      target x₁.2 j₁ = target x₂.2 j₂) :
    ∃ net : BipartiteSubgraphGNN L (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) dOut,
      net.IsMLP ∧ ∀ x ∈ D, ∀ jAnchor : Fin x.1.2, net.eval x.2 jAnchor = target x.2 jAnchor := by
  classical
  let B : ℕ := 2 + D.sup fun x ↦ max x.1.1 x.1.2
  have hB : 2 ≤ B := by omega
  have hmB : ∀ x ∈ D, x.1.1 < B := fun x hx ↦ by
    have hle : max x.1.1 x.1.2 ≤ D.sup fun y ↦ max y.1.1 y.1.2 :=
      Finset.le_sup (f := fun y ↦ max y.1.1 y.1.2) hx
    have h1 := le_max_left x.1.1 x.1.2
    omega
  have hnB : ∀ x ∈ D, x.1.2 < B := fun x hx ↦ by
    have hle : max x.1.1 x.1.2 ≤ D.sup fun y ↦ max y.1.1 y.1.2 :=
      Finset.le_sup (f := fun y ↦ max y.1.1 y.1.2) hx
    have h2 := le_max_right x.1.1 x.1.2
    omega
  let consSet : (l : ℕ) → Finset (AnchoredBipartiteColor l) := fun l ↦
    D.biUnion fun x ↦ Finset.univ.biUnion fun jA : Fin x.1.2 ↦
      Finset.univ.image (anchoredConsColor x.2 jA l)
  let varSet : (l : ℕ) → Finset (AnchoredBipartiteColor l) := fun l ↦
    D.biUnion fun x ↦ Finset.univ.biUnion fun jA : Fin x.1.2 ↦
      Finset.univ.image (anchoredVarColor x.2 jA l)
  let vcSet : (l : ℕ) → Finset (AnchoredBipartiteColor l × ℝ) := fun l ↦
    D.biUnion fun x ↦ Finset.univ.biUnion fun jA : Fin x.1.2 ↦
      Finset.univ.biUnion fun i : Fin x.1.1 ↦
        (x.2.varNeighbors i).image fun j ↦ (anchoredVarColor x.2 jA l j, x.2.A i j)
  let cvSet : (l : ℕ) → Finset (AnchoredBipartiteColor l × ℝ) := fun l ↦
    D.biUnion fun x ↦ Finset.univ.biUnion fun jA : Fin x.1.2 ↦
      Finset.univ.biUnion fun j : Fin x.1.2 ↦
        (x.2.consNeighbors j).image fun i ↦ (anchoredConsColor x.2 jA l i, x.2.A i j)
  have hcons_mem : ∀ l {x} (hx : x ∈ D) (jA : Fin x.1.2) (i : Fin x.1.1),
      anchoredConsColor x.2 jA l i ∈ consSet l := fun l x hx jA i ↦
    Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_biUnion.mpr
      ⟨jA, Finset.mem_univ jA, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩
  have hvar_mem : ∀ l {x} (hx : x ∈ D) (jA j : Fin x.1.2),
      anchoredVarColor x.2 jA l j ∈ varSet l := fun l x hx jA j ↦
    Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_biUnion.mpr
      ⟨jA, Finset.mem_univ jA, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩⟩
  have hvc_mem : ∀ l {x} (hx : x ∈ D) (jA : Fin x.1.2) (i : Fin x.1.1) {j : Fin x.1.2},
      j ∈ x.2.varNeighbors i → (anchoredVarColor x.2 jA l j, x.2.A i j) ∈ vcSet l :=
    fun l x hx jA i j hj ↦
      Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_biUnion.mpr
        ⟨jA, Finset.mem_univ jA, Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hj⟩⟩⟩
  have hcv_mem : ∀ l {x} (hx : x ∈ D) (jA j : Fin x.1.2) {i : Fin x.1.1},
      i ∈ x.2.consNeighbors j → (anchoredConsColor x.2 jA l i, x.2.A i j) ∈ cvSet l :=
    fun l x hx jA j i hi ↦
      Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_biUnion.mpr
        ⟨jA, Finset.mem_univ jA, Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hi⟩⟩⟩
  have cons_mem_rep : ∀ {l c}, c ∈ consSet l →
      ∃ x ∈ D, ∃ (jA : Fin x.1.2) (i : Fin x.1.1), anchoredConsColor x.2 jA l i = c := by
    intro l c hc
    obtain ⟨x, hx, h1⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨jA, _, h2⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
    exact ⟨x, hx, jA, i, hi⟩
  have var_mem_rep : ∀ {l c}, c ∈ varSet l →
      ∃ x ∈ D, ∃ (jA j : Fin x.1.2), anchoredVarColor x.2 jA l j = c := by
    intro l c hc
    obtain ⟨x, hx, h1⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨jA, _, h2⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
    exact ⟨x, hx, jA, j, hj⟩
  let extractCons0₁ : AnchoredBipartiteColor 0 → Fin 1 → ℝ
    | .inl p => p.1
    | .inr _ => 0
  let extractCons0₂ : AnchoredBipartiteColor 0 → Fin 6 → ℝ
    | .inl p => p.2
    | .inr _ => 0
  have hinj_cons0 : Set.InjOn (fun c ↦ (extractCons0₁ c, extractCons0₂ c)) (consSet 0) := by
    intro c₁ hc₁ c₂ hc₂ heq
    obtain ⟨x₁, _, jA₁, i₁, rfl⟩ := cons_mem_rep (Finset.mem_coe.mp hc₁)
    obtain ⟨x₂, _, jA₂, i₂, rfl⟩ := cons_mem_rep (Finset.mem_coe.mp hc₂)
    rw [anchoredConsColor_zero, anchoredConsColor_zero] at heq ⊢
    exact congrArg Sum.inl (Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq))
  obtain ⟨p0, hp0_mlp, hp0_eq⟩ := exists_relu_mlp_two_on_finset (consSet 0)
    extractCons0₁ extractCons0₂ hinj_cons0 (powCode (consSet 0) B)
  let extractVar0₁ : AnchoredBipartiteColor 0 → Fin 6 → ℝ
    | .inr p => p.1
    | .inl _ => 0
  let extractVar0₂ : AnchoredBipartiteColor 0 → Fin 6 → ℝ
    | .inr p => p.2.1
    | .inl _ => 0
  let extractVar0₃ : AnchoredBipartiteColor 0 → Fin 1 → ℝ
    | .inr p => boolToVec p.2.2
    | .inl _ => 0
  have hinj_var0 :
      Set.InjOn (fun c ↦ (extractVar0₁ c, extractVar0₂ c, extractVar0₃ c)) (varSet 0) := by
    intro c₁ hc₁ c₂ hc₂ heq
    obtain ⟨x₁, _, jA₁, j₁, rfl⟩ := var_mem_rep (Finset.mem_coe.mp hc₁)
    obtain ⟨x₂, _, jA₂, j₂, rfl⟩ := var_mem_rep (Finset.mem_coe.mp hc₂)
    rw [anchoredVarColor_zero, anchoredVarColor_zero] at heq ⊢
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg (fun q ↦ q.2.1) heq
    have h3 := boolToVec_injective (congrArg (fun q ↦ q.2.2) heq)
    exact congrArg Sum.inr (Prod.ext h1 (Prod.ext h2 h3))
  obtain ⟨q0, hq0_mlp, hq0_eq⟩ := exists_relu_mlp_three_on_finset (varSet 0)
    extractVar0₁ extractVar0₂ extractVar0₃ hinj_var0 (powCode (varSet 0) B)
  have hf_step : ∀ l : ℕ, ∃ fn : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ),
      IsReluMLPTwo (fun t (e : Fin 1 → ℝ) ↦ fn t (e 0)) ∧
      ∀ e ∈ vcSet l, fn (powCode (varSet l) B e.1) e.2 = powCode (vcSet l) B e := by
    intro l
    refine exists_relu_mlp_edge_on_finset (vcSet l)
      (fun e ↦ powCode (varSet l) B e.1) (fun e ↦ e.2) ?_ (powCode (vcSet l) B)
    intro e₁ he₁ e₂ he₂ heq
    obtain ⟨x₁, hx₁, h1⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he₁)
    obtain ⟨jA₁, _, h2⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨i₁, _, h3⟩ := Finset.mem_biUnion.mp h2
    obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.mp h3
    subst hj₁
    obtain ⟨x₂, hx₂, h1'⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he₂)
    obtain ⟨jA₂, _, h2'⟩ := Finset.mem_biUnion.mp h1'
    obtain ⟨i₂, _, h3'⟩ := Finset.mem_biUnion.mp h2'
    obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp h3'
    subst hj₂
    have hfst : powCode (varSet l) B (anchoredVarColor x₁.2 jA₁ l j₁) =
        powCode (varSet l) B (anchoredVarColor x₂.2 jA₂ l j₂) := congrArg Prod.fst heq
    have hsnd : x₁.2.A i₁ j₁ = x₂.2.A i₂ j₂ := congrArg Prod.snd heq
    have hc := powCode_injOn (varSet l) hB (hvar_mem l hx₁ jA₁ j₁) (hvar_mem l hx₂ jA₂ j₂) hfst
    exact Prod.ext hc hsnd
  have hg_step : ∀ l : ℕ, ∃ fn : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ),
      IsReluMLPTwo (fun s (e : Fin 1 → ℝ) ↦ fn s (e 0)) ∧
      ∀ e ∈ cvSet l, fn (powCode (consSet l) B e.1) e.2 = powCode (cvSet l) B e := by
    intro l
    refine exists_relu_mlp_edge_on_finset (cvSet l)
      (fun e ↦ powCode (consSet l) B e.1) (fun e ↦ e.2) ?_ (powCode (cvSet l) B)
    intro e₁ he₁ e₂ he₂ heq
    obtain ⟨x₁, hx₁, h1⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he₁)
    obtain ⟨jA₁, _, h2⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨j₁, _, h3⟩ := Finset.mem_biUnion.mp h2
    obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp h3
    subst hi₁
    obtain ⟨x₂, hx₂, h1'⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he₂)
    obtain ⟨jA₂, _, h2'⟩ := Finset.mem_biUnion.mp h1'
    obtain ⟨j₂, _, h3'⟩ := Finset.mem_biUnion.mp h2'
    obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp h3'
    subst hi₂
    have hfst : powCode (consSet l) B (anchoredConsColor x₁.2 jA₁ l i₁) =
        powCode (consSet l) B (anchoredConsColor x₂.2 jA₂ l i₂) := congrArg Prod.fst heq
    have hsnd : x₁.2.A i₁ j₁ = x₂.2.A i₂ j₂ := congrArg Prod.snd heq
    have hc := powCode_injOn (consSet l) hB
      (hcons_mem l hx₁ jA₁ i₁) (hcons_mem l hx₂ jA₂ i₂) hfst
    exact Prod.ext hc hsnd
  have hp_step : ∀ l : ℕ, ∃ fn : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ),
      IsReluMLPTwo fn ∧
      ∀ c ∈ consSet (l + 1),
        fn (powCode (consSet l) B c.1) (c.2.map (powCode (vcSet l) B)).sum =
          powCode (consSet (l + 1)) B c := by
    intro l
    let nbrMs : Finset (Multiset (AnchoredBipartiteColor l × ℝ)) :=
      (consSet (l + 1)).image fun c : AnchoredBipartiteColor (l + 1) ↦ c.2
    have hms_prop : ∀ s ∈ nbrMs, (∀ e ∈ s, e ∈ vcSet l) ∧ s.card < B := by
      intro s hs
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨x, hx, jA, i, rfl⟩ := cons_mem_rep hc
      rw [anchoredConsColor_succ]
      constructor
      · intro e he
        obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp he
        exact hvc_mem l hx jA i (Finset.mem_coe.mp hj)
      · rw [Multiset.card_map, ← Finset.card_def]
        exact lt_of_le_of_lt (Finset.card_le_univ _) (by simpa using hnB x hx)
    refine exists_relu_mlp_two_on_finset (consSet (l + 1))
      (fun c ↦ powCode (consSet l) B c.1)
      (fun c ↦ (c.2.map (powCode (vcSet l) B)).sum) ?_ (powCode (consSet (l + 1)) B)
    intro c₁ hc₁ c₂ hc₂ heq
    obtain ⟨x₁, hx₁, jA₁, i₁, hceq₁⟩ := cons_mem_rep (Finset.mem_coe.mp hc₁)
    obtain ⟨x₂, hx₂, jA₂, i₂, hceq₂⟩ := cons_mem_rep (Finset.mem_coe.mp hc₂)
    have h1 : powCode (consSet l) B c₁.1 = powCode (consSet l) B c₂.1 := congrArg Prod.fst heq
    have h1' := powCode_injOn (consSet l) hB
      (by rw [← hceq₁, anchoredConsColor_succ]; exact hcons_mem l hx₁ jA₁ i₁)
      (by rw [← hceq₂, anchoredConsColor_succ]; exact hcons_mem l hx₂ jA₂ i₂) h1
    have h2 : (c₁.2.map (powCode (vcSet l) B)).sum = (c₂.2.map (powCode (vcSet l) B)).sum :=
      congrArg Prod.snd heq
    have h2' := sum_powCode_injOn (vcSet l) nbrMs hms_prop
      (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hc₁))
      (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hc₂)) h2
    exact Prod.ext h1' h2'
  have hq_step : ∀ l : ℕ, ∃ fn : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ),
      IsReluMLPTwo fn ∧
      ∀ c ∈ varSet (l + 1),
        fn (powCode (varSet l) B c.1) (c.2.map (powCode (cvSet l) B)).sum =
          powCode (varSet (l + 1)) B c := by
    intro l
    let nbrMs : Finset (Multiset (AnchoredBipartiteColor l × ℝ)) :=
      (varSet (l + 1)).image fun c : AnchoredBipartiteColor (l + 1) ↦ c.2
    have hms_prop : ∀ s ∈ nbrMs, (∀ e ∈ s, e ∈ cvSet l) ∧ s.card < B := by
      intro s hs
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨x, hx, jA, j, rfl⟩ := var_mem_rep hc
      rw [anchoredVarColor_succ]
      constructor
      · intro e he
        obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp he
        exact hcv_mem l hx jA j (Finset.mem_coe.mp hi)
      · rw [Multiset.card_map, ← Finset.card_def]
        exact lt_of_le_of_lt (Finset.card_le_univ _) (by simpa using hmB x hx)
    refine exists_relu_mlp_two_on_finset (varSet (l + 1))
      (fun c ↦ powCode (varSet l) B c.1)
      (fun c ↦ (c.2.map (powCode (cvSet l) B)).sum) ?_ (powCode (varSet (l + 1)) B)
    intro c₁ hc₁ c₂ hc₂ heq
    obtain ⟨x₁, hx₁, jA₁, j₁, hceq₁⟩ := var_mem_rep (Finset.mem_coe.mp hc₁)
    obtain ⟨x₂, hx₂, jA₂, j₂, hceq₂⟩ := var_mem_rep (Finset.mem_coe.mp hc₂)
    have h1 : powCode (varSet l) B c₁.1 = powCode (varSet l) B c₂.1 := congrArg Prod.fst heq
    have h1' := powCode_injOn (varSet l) hB
      (by rw [← hceq₁, anchoredVarColor_succ]; exact hvar_mem l hx₁ jA₁ j₁)
      (by rw [← hceq₂, anchoredVarColor_succ]; exact hvar_mem l hx₂ jA₂ j₂) h1
    have h2 : (c₁.2.map (powCode (cvSet l) B)).sum = (c₂.2.map (powCode (cvSet l) B)).sum :=
      congrArg Prod.snd heq
    have h2' := sum_powCode_injOn (cvSet l) nbrMs hms_prop
      (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hc₁))
      (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hc₂)) h2
    exact Prod.ext h1' h2'
  let Key := Multiset (AnchoredBipartiteColor L) × Multiset (AnchoredBipartiteColor L)
  let keySet : Finset Key :=
    D.biUnion fun x ↦ Finset.univ.image fun jA : Fin x.1.2 ↦
      (anchoredConsMultiset x.2 jA L, anchoredVarMultiset x.2 jA L)
  let keyConsMs : Finset (Multiset (AnchoredBipartiteColor L)) := keySet.image Prod.fst
  let keyVarMs : Finset (Multiset (AnchoredBipartiteColor L)) := keySet.image Prod.snd
  have hkeyCons_prop : ∀ s ∈ keyConsMs, (∀ c ∈ s, c ∈ consSet L) ∧ s.card < B := by
    intro s hs
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨x, hx, hk1⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨jA, _, rfl⟩ := Finset.mem_image.mp hk1
    constructor
    · intro c hc
      dsimp only at hc
      rw [anchoredConsMultiset_def] at hc
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hc
      exact hcons_mem L hx jA i
    · dsimp only
      rw [anchoredConsMultiset_def, Multiset.card_map, ← Finset.card_def, Finset.card_fin]
      exact hmB x hx
  have hkeyVar_prop : ∀ s ∈ keyVarMs, (∀ c ∈ s, c ∈ varSet L) ∧ s.card < B := by
    intro s hs
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨x, hx, hk1⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨jA, _, rfl⟩ := Finset.mem_image.mp hk1
    constructor
    · intro c hc
      dsimp only at hc
      rw [anchoredVarMultiset_def] at hc
      obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hc
      exact hvar_mem L hx jA j
    · dsimp only
      rw [anchoredVarMultiset_def, Multiset.card_map, ← Finset.card_def, Finset.card_fin]
      exact hnB x hx
  let fRead : Key → Fin dOut → ℝ := fun k ↦
    if hk : k ∈ keySet then
      let x := Classical.choose (Finset.mem_biUnion.mp hk)
      let hx := Classical.choose_spec (Finset.mem_biUnion.mp hk)
      let jA := Classical.choose (Finset.mem_image.mp hx.2)
      target x.2 jA
    else 0
  have hfRead_eq : ∀ {x} (hx : x ∈ D) (jA : Fin x.1.2),
      fRead (anchoredConsMultiset x.2 jA L, anchoredVarMultiset x.2 jA L) = target x.2 jA := by
    intro x hx jA
    have hmem : (anchoredConsMultiset x.2 jA L, anchoredVarMultiset x.2 jA L) ∈ keySet :=
      Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ (Finset.mem_univ jA)⟩
    simp only [fRead, dite_eq_left hmem]
    let hxspec := Classical.choose_spec (Finset.mem_biUnion.mp hmem)
    let hjspec := Classical.choose_spec (Finset.mem_image.mp hxspec.2)
    have hkey := hjspec.2
    exact htarg _ hxspec.1 x hx _ jA (congrArg Prod.fst hkey) (congrArg Prod.snd hkey)
  have hinj_read :
      Set.InjOn (fun k : Key ↦
        ((k.1.map (powCode (consSet L) B)).sum,
         (k.2.map (powCode (varSet L) B)).sum)) keySet := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hk₁' : k₁ ∈ keySet := Finset.mem_coe.mp hk₁
    have hk₂' : k₂ ∈ keySet := Finset.mem_coe.mp hk₂
    have h1 := sum_powCode_injOn (consSet L) keyConsMs hkeyCons_prop
      (Finset.mem_image_of_mem _ hk₁') (Finset.mem_image_of_mem _ hk₂')
      (congrArg Prod.fst heq)
    have h2 := sum_powCode_injOn (varSet L) keyVarMs hkeyVar_prop
      (Finset.mem_image_of_mem _ hk₁') (Finset.mem_image_of_mem _ hk₂')
      (congrArg Prod.snd heq)
    exact Prod.ext h1 h2
  obtain ⟨rRead, hr_mlp, hr_eq⟩ := exists_relu_mlp_two_on_finset keySet
    (fun k ↦ (k.1.map (powCode (consSet L) B)).sum)
    (fun k ↦ (k.2.map (powCode (varSet L) B)).sum) hinj_read fRead
  choose fFn hf_mlp hf_eq using hf_step
  choose gFn hg_mlp hg_eq using hg_step
  choose pFn hp_mlp hp_eq using hp_step
  choose qFn hq_mlp hq_eq using hq_step
  let net : BipartiteSubgraphGNN L (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) dOut :=
    { p0 := p0
      q0 := q0
      p := pFn
      q := qFn
      f := fFn
      g := gFn
      r := rRead }
  have hstates : ∀ (l : ℕ) {x} (_hx : x ∈ D) (jA : Fin x.1.2),
      (net.layerStates x.2 jA l).1 =
        (fun i ↦ powCode (consSet l) B (anchoredConsColor x.2 jA l i)) ∧
      (net.layerStates x.2 jA l).2 =
        (fun j ↦ powCode (varSet l) B (anchoredVarColor x.2 jA l j)) := by
    intro l
    induction l with
    | zero =>
      intro x hx jA
      constructor
      · ext i k
        have h0 := hp0_eq (anchoredConsColor x.2 jA 0 i) (hcons_mem 0 hx jA i)
        simpa [net, extractCons0₁, extractCons0₂] using congrFun h0 k
      · ext j k
        have h0 := hq0_eq (anchoredVarColor x.2 jA 0 j) (hvar_mem 0 hx jA j)
        simpa [net, extractVar0₁, extractVar0₂, extractVar0₃] using congrFun h0 k
    | succ l ih =>
      intro x hx jA
      obtain ⟨ihV, ihW⟩ := ih hx jA
      constructor
      · ext i k
        have hagg :
            ∑ j ∈ x.2.varNeighbors i,
                fFn l (net.layerStates x.2 jA l |>.2 j) (x.2.A i j) =
              ((anchoredConsColor x.2 jA (l + 1) i).2.map (powCode (vcSet l) B)).sum := by
          rw [ihW, Finset.sum_eq_multiset_sum, anchoredConsColor_succ, Multiset.map_map]
          congr 1
          refine Multiset.map_congr rfl fun j hj ↦ ?_
          exact hf_eq l _ (hvc_mem l hx jA i (Finset.mem_coe.mp hj))
        have hp := hp_eq l (anchoredConsColor x.2 jA (l + 1) i) (hcons_mem (l + 1) hx jA i)
        simp only [anchoredConsColor_succ] at hp
        simpa [net, BipartiteSubgraphGNN.layerStates_succ, ihV, hagg,
          anchoredConsColor_succ] using congrFun hp k
      · ext j k
        have hagg :
            ∑ i ∈ x.2.consNeighbors j,
                gFn l (net.layerStates x.2 jA l |>.1 i) (x.2.A i j) =
              ((anchoredVarColor x.2 jA (l + 1) j).2.map (powCode (cvSet l) B)).sum := by
          rw [ihV, Finset.sum_eq_multiset_sum, anchoredVarColor_succ, Multiset.map_map]
          congr 1
          refine Multiset.map_congr rfl fun i hi ↦ ?_
          exact hg_eq l _ (hcv_mem l hx jA j (Finset.mem_coe.mp hi))
        have hq := hq_eq l (anchoredVarColor x.2 jA (l + 1) j) (hvar_mem (l + 1) hx jA j)
        simp only [anchoredVarColor_succ] at hq
        simpa [net, BipartiteSubgraphGNN.layerStates_succ, ihW, hagg,
          anchoredVarColor_succ] using congrFun hq k
  refine ⟨net, ?_, fun x hx jA ↦ ?_⟩
  · rw [BipartiteSubgraphGNN.isMLP_def]
    exact ⟨hp0_mlp, hq0_mlp, fun l _ ↦ hp_mlp l, fun l _ ↦ hq_mlp l,
      fun l _ ↦ hf_mlp l, fun l _ ↦ hg_mlp l, hr_mlp⟩
  · obtain ⟨hV, hW⟩ := hstates L hx jA
    have hsumV : ∑ i : Fin x.1.1, (net.layerStates x.2 jA L).1 i =
        ((anchoredConsMultiset x.2 jA L).map (powCode (consSet L) B)).sum := by
      rw [hV, anchoredConsMultiset_def, Finset.sum_eq_multiset_sum, Multiset.map_map]
      rfl
    have hsumW : ∑ j : Fin x.1.2, (net.layerStates x.2 jA L).2 j =
        ((anchoredVarMultiset x.2 jA L).map (powCode (varSet L) B)).sum := by
      rw [hW, anchoredVarMultiset_def, Finset.sum_eq_multiset_sum, Multiset.map_map]
      rfl
    have hrk := hr_eq (anchoredConsMultiset x.2 jA L, anchoredVarMultiset x.2 jA L)
      (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ (Finset.mem_univ jA)⟩)
    rw [hfRead_eq hx jA] at hrk
    rw [BipartiteSubgraphGNN.eval_def]
    dsimp only
    rw [hsumV, hsumW]
    exact hrk

/-! ### Forward Bipartite 1-WL Invariance of `BipartiteMPNN` and `ModifiedSubgraphGNN` -/

private lemma exists_factor_of_eq {α β γ : Type*} [Inhabited γ]
    (f : α → β) (g : α → γ) (hinv : ∀ a₁ a₂, f a₁ = f a₂ → g a₁ = g a₂) :
    ∃ h : β → γ, ∀ a, h (f a) = g a := by
  classical
  refine ⟨fun b ↦ if hb : ∃ a, f a = b then g (Classical.choose hb) else default, fun a ↦ ?_⟩
  have hex : ∃ a', f a' = f a := ⟨a, rfl⟩
  dsimp only
  rw [dite_eq_left hex]
  exact hinv _ a (Classical.choose_spec hex)

private lemma sum_eq_of_map_eq {α₁ α₂ β γ : Type*} [AddCommMonoid γ]
    {s₁ : Finset α₁} {s₂ : Finset α₂} {c₁ : α₁ → β} {c₂ : α₂ → β}
    {v₁ : α₁ → γ} {v₂ : α₂ → γ} (emb : β → γ)
    (h₁ : ∀ x ∈ s₁, emb (c₁ x) = v₁ x) (h₂ : ∀ y ∈ s₂, emb (c₂ y) = v₂ y)
    (hms : s₁.val.map c₁ = s₂.val.map c₂) :
    ∑ x ∈ s₁, v₁ x = ∑ y ∈ s₂, v₂ y := by
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  have hm₁ : s₁.val.map v₁ = (s₁.val.map c₁).map emb := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun x hx ↦ (h₁ x (Finset.mem_coe.mp hx)).symm
  have hm₂ : s₂.val.map v₂ = (s₂.val.map c₂).map emb := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun y hy ↦ (h₂ y (Finset.mem_coe.mp hy)).symm
  rw [hm₁, hm₂, hms]

private lemma bipartiteMPNN_states_eq_of_color_eq {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net : BipartiteMPNN L dV dW mV mW dOut) (l : ℕ) :
    (∀ {m₁ n₁ m₂ n₂ : ℕ} {P₁ : StandardMILP m₁ n₁} {P₂ : StandardMILP m₂ n₂}
        {i₁ : Fin m₁} {i₂ : Fin m₂},
      bipartiteConsColor P₁ l i₁ = bipartiteConsColor P₂ l i₂ →
      (net.layerStates P₁ l).1 i₁ = (net.layerStates P₂ l).1 i₂) ∧
    (∀ {m₁ n₁ m₂ n₂ : ℕ} {P₁ : StandardMILP m₁ n₁} {P₂ : StandardMILP m₂ n₂}
        {j₁ : Fin n₁} {j₂ : Fin n₂},
      bipartiteVarColor P₁ l j₁ = bipartiteVarColor P₂ l j₂ →
      (net.layerStates P₁ l).2 j₁ = (net.layerStates P₂ l).2 j₂) := by
  induction l with
  | zero =>
    constructor
    · intro m₁ n₁ m₂ n₂ P₁ P₂ i₁ i₂ h
      rw [bipartiteConsColor_zero, bipartiteConsColor_zero] at h
      injection h with hf
      simp only [BipartiteMPNN.layerStates_zero, hf]
    · intro m₁ n₁ m₂ n₂ P₁ P₂ j₁ j₂ h
      rw [bipartiteVarColor_zero, bipartiteVarColor_zero] at h
      injection h with hf
      simp only [BipartiteMPNN.layerStates_zero, hf]
  | succ l ih =>
    obtain ⟨ihV, ihW⟩ := ih
    obtain ⟨embW, hembW⟩ := exists_factor_of_eq
      (fun a : Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2 × Fin mn.2 ↦
        bipartiteVarColor a.2.1 l a.2.2)
      (fun a : Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2 × Fin mn.2 ↦
        (net.layerStates a.2.1 l).2 a.2.2)
      (fun _ _ h ↦ ihW h)
    obtain ⟨embV, hembV⟩ := exists_factor_of_eq
      (fun a : Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2 × Fin mn.1 ↦
        bipartiteConsColor a.2.1 l a.2.2)
      (fun a : Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2 × Fin mn.1 ↦
        (net.layerStates a.2.1 l).1 a.2.2)
      (fun _ _ h ↦ ihV h)
    constructor
    · intro m₁ n₁ m₂ n₂ P₁ P₂ i₁ i₂ h
      rw [bipartiteConsColor_succ, bipartiteConsColor_succ] at h
      obtain ⟨hprev, hnbr⟩ := Prod.mk.inj h
      have hs1 := ihV hprev
      have hs2 :
          (∑ j₁ ∈ P₁.varNeighbors i₁, net.f l ((net.layerStates P₁ l).2 j₁) (P₁.A i₁ j₁)) =
            ∑ j₂ ∈ P₂.varNeighbors i₂, net.f l ((net.layerStates P₂ l).2 j₂) (P₂.A i₂ j₂) :=
        sum_eq_of_map_eq
          (s₁ := P₁.varNeighbors i₁) (s₂ := P₂.varNeighbors i₂)
          (c₁ := fun j ↦ (bipartiteVarColor P₁ l j, P₁.A i₁ j))
          (c₂ := fun j ↦ (bipartiteVarColor P₂ l j, P₂.A i₂ j))
          (fun e ↦ net.f l (embW e.1) e.2)
          (fun j _ ↦ by dsimp only; rw [hembW ⟨(_, _), P₁, j⟩])
          (fun j _ ↦ by dsimp only; rw [hembW ⟨(_, _), P₂, j⟩])
          hnbr
      simp only [BipartiteMPNN.layerStates_succ, hs1, hs2]
    · intro m₁ n₁ m₂ n₂ P₁ P₂ j₁ j₂ h
      rw [bipartiteVarColor_succ, bipartiteVarColor_succ] at h
      obtain ⟨hprev, hnbr⟩ := Prod.mk.inj h
      have ht1 := ihW hprev
      have ht2 :
          (∑ i₁ ∈ P₁.consNeighbors j₁, net.g l ((net.layerStates P₁ l).1 i₁) (P₁.A i₁ j₁)) =
            ∑ i₂ ∈ P₂.consNeighbors j₂, net.g l ((net.layerStates P₂ l).1 i₂) (P₂.A i₂ j₂) :=
        sum_eq_of_map_eq
          (s₁ := P₁.consNeighbors j₁) (s₂ := P₂.consNeighbors j₂)
          (c₁ := fun i ↦ (bipartiteConsColor P₁ l i, P₁.A i j₁))
          (c₂ := fun i ↦ (bipartiteConsColor P₂ l i, P₂.A i j₂))
          (fun e ↦ net.g l (embV e.1) e.2)
          (fun i _ ↦ by dsimp only; rw [hembV ⟨(_, _), P₁, i⟩])
          (fun i _ ↦ by dsimp only; rw [hembV ⟨(_, _), P₂, i⟩])
          hnbr
      simp only [BipartiteMPNN.layerStates_succ, ht1, ht2]

/-- Every `BipartiteMPNN` assigns identical outputs to variable nodes sharing unanchored
bipartite 1-WL summaries. -/
theorem bipartiteMPNN_eval_eq_of_bipartiteWL_eq {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net : BipartiteMPNN L dV dW mV mW dOut)
    {m₁ n₁ m₂ n₂ : ℕ} {P₁ : StandardMILP m₁ n₁} {P₂ : StandardMILP m₂ n₂}
    {j₁ : Fin n₁} {j₂ : Fin n₂}
    (hc : bipartiteConsMultiset P₁ L = bipartiteConsMultiset P₂ L)
    (hv : bipartiteVarMultiset P₁ L = bipartiteVarMultiset P₂ L)
    (hcol : bipartiteVarColor P₁ L j₁ = bipartiteVarColor P₂ L j₂) :
    net.eval P₁ j₁ = net.eval P₂ j₂ := by
  have ⟨hV, hW⟩ := bipartiteMPNN_states_eq_of_color_eq net L
  obtain ⟨embV, hembV⟩ := exists_factor_of_eq
    (fun a : Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2 × Fin mn.1 ↦
      bipartiteConsColor a.2.1 L a.2.2)
    (fun a : Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2 × Fin mn.1 ↦
      (net.layerStates a.2.1 L).1 a.2.2)
    (fun _ _ h ↦ hV h)
  obtain ⟨embW, hembW⟩ := exists_factor_of_eq
    (fun a : Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2 × Fin mn.2 ↦
      bipartiteVarColor a.2.1 L a.2.2)
    (fun a : Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2 × Fin mn.2 ↦
      (net.layerStates a.2.1 L).2 a.2.2)
    (fun _ _ h ↦ hW h)
  have hc' := hc
  rw [bipartiteConsMultiset_def, bipartiteConsMultiset_def] at hc'
  have hv' := hv
  rw [bipartiteVarMultiset_def, bipartiteVarMultiset_def] at hv'
  have hsumV : ∑ i₁ : Fin m₁, (net.layerStates P₁ L).1 i₁ =
      ∑ i₂ : Fin m₂, (net.layerStates P₂ L).1 i₂ :=
    sum_eq_of_map_eq embV
      (fun i _ ↦ hembV ⟨(_, _), P₁, i⟩) (fun i _ ↦ hembV ⟨(_, _), P₂, i⟩) hc'
  have hsumW : ∑ j₁' : Fin n₁, (net.layerStates P₁ L).2 j₁' =
      ∑ j₂' : Fin n₂, (net.layerStates P₂ L).2 j₂' :=
    sum_eq_of_map_eq embW
      (fun j _ ↦ hembW ⟨(_, _), P₁, j⟩) (fun j _ ↦ hembW ⟨(_, _), P₂, j⟩) hv'
  rw [BipartiteMPNN.eval_def, BipartiteMPNN.eval_def]
  dsimp only
  rw [hsumV, hsumW, hW hcol]

/-- Every `ModifiedSubgraphGNN` assigns identical outputs to `(MILP, anchor)` pairs sharing
anchored bipartite 1-WL multisets at round `max L₁ L₂`. -/
theorem modifiedSubgraphGNN_eval_eq_of_anchoredWL_eq {L₁ L₂ : ℕ}
    {dV₁ dW₁ mV₁ mW₁ : ℕ → ℕ} {dMid : ℕ} {dV₂ dW₂ mV₂ mW₂ : ℕ → ℕ} {dOut : ℕ}
    (net : ModifiedSubgraphGNN L₁ L₂ dV₁ dW₁ mV₁ mW₁ dMid dV₂ dW₂ mV₂ mW₂ dOut)
    {m₁ n₁ m₂ n₂ : ℕ} {P₁ : StandardMILP m₁ n₁} {P₂ : StandardMILP m₂ n₂}
    {j₁ : Fin n₁} {j₂ : Fin n₂}
    (hc : anchoredConsMultiset P₁ j₁ (max L₁ L₂) = anchoredConsMultiset P₂ j₂ (max L₁ L₂))
    (hv : anchoredVarMultiset P₁ j₁ (max L₁ L₂) = anchoredVarMultiset P₂ j₂ (max L₁ L₂)) :
    net.eval P₁ j₁ = net.eval P₂ j₂ := by
  have hc₁ : anchoredConsMultiset P₁ j₁ L₁ = anchoredConsMultiset P₂ j₂ L₁ := by
    rw [← anchoredConsMultiset_trunc (le_max_left L₁ L₂) P₁ j₁,
      ← anchoredConsMultiset_trunc (le_max_left L₁ L₂) P₂ j₂, hc]
  have hv₁ : anchoredVarMultiset P₁ j₁ L₁ = anchoredVarMultiset P₂ j₂ L₁ := by
    rw [← anchoredVarMultiset_trunc (le_max_left L₁ L₂) P₁ j₁,
      ← anchoredVarMultiset_trunc (le_max_left L₁ L₂) P₂ j₂, hv]
  have hmp_eq : net.mp.eval P₁ j₁ = net.mp.eval P₂ j₂ := by
    refine bipartiteMPNN_eval_eq_of_bipartiteWL_eq net.mp ?_ ?_ ?_
    · rw [← anchoredConsMultiset_forget P₁ j₁ L₁, ← anchoredConsMultiset_forget P₂ j₂ L₁, hc₁]
    · rw [← anchoredVarMultiset_forget P₁ j₁ L₁, ← anchoredVarMultiset_forget P₂ j₂ L₁, hv₁]
    · rw [← forgetAnchorColor_var P₁ j₁ L₁ j₁, ← forgetAnchorColor_var P₂ j₂ L₁ j₂]
      exact congrArg (forgetAnchorColor L₁) (anchoredVarColor_anchor_eq_of_multiset_eq hv₁)
  have hc₂ : anchoredConsMultiset P₁ j₁ L₂ = anchoredConsMultiset P₂ j₂ L₂ := by
    rw [← anchoredConsMultiset_trunc (le_max_right L₁ L₂) P₁ j₁,
      ← anchoredConsMultiset_trunc (le_max_right L₁ L₂) P₂ j₂, hc]
  have hv₂ : anchoredVarMultiset P₁ j₁ L₂ = anchoredVarMultiset P₂ j₂ L₂ := by
    rw [← anchoredVarMultiset_trunc (le_max_right L₁ L₂) P₁ j₁,
      ← anchoredVarMultiset_trunc (le_max_right L₁ L₂) P₂ j₂, hv]
  have hstates : ∀ l : ℕ,
      (∀ {a₁ b₁ a₂ b₂ : ℕ} {Q₁ : StandardMILP a₁ b₁} {Q₂ : StandardMILP a₂ b₂}
          {u₁ : Fin b₁} {u₂ : Fin b₂} {i₁ : Fin a₁} {i₂ : Fin a₂},
        net.mp.eval Q₁ u₁ = net.mp.eval Q₂ u₂ →
        anchoredConsColor Q₁ u₁ l i₁ = anchoredConsColor Q₂ u₂ l i₂ →
        (net.layerStates Q₁ u₁ l).1 i₁ = (net.layerStates Q₂ u₂ l).1 i₂) ∧
      (∀ {a₁ b₁ a₂ b₂ : ℕ} {Q₁ : StandardMILP a₁ b₁} {Q₂ : StandardMILP a₂ b₂}
          {u₁ : Fin b₁} {u₂ : Fin b₂} {k₁ : Fin b₁} {k₂ : Fin b₂},
        net.mp.eval Q₁ u₁ = net.mp.eval Q₂ u₂ →
        anchoredVarColor Q₁ u₁ l k₁ = anchoredVarColor Q₂ u₂ l k₂ →
        (net.layerStates Q₁ u₁ l).2 k₁ = (net.layerStates Q₂ u₂ l).2 k₂) := by
    intro l
    induction l with
    | zero =>
      constructor
      · intro a₁ b₁ a₂ b₂ Q₁ Q₂ u₁ u₂ i₁ i₂ _ h
        rw [anchoredConsColor_zero, anchoredConsColor_zero] at h
        injection h with hf
        obtain ⟨h1, h2⟩ := Prod.mk.inj hf
        simp only [ModifiedSubgraphGNN.layerStates_zero]
        rw [h1, h2]
      · intro a₁ b₁ a₂ b₂ Q₁ Q₂ u₁ u₂ k₁ k₂ hmp h
        rw [anchoredVarColor_zero, anchoredVarColor_zero] at h
        injection h with hf
        obtain ⟨h1, h23⟩ := Prod.mk.inj hf
        obtain ⟨_, h3⟩ := Prod.mk.inj h23
        simp only [ModifiedSubgraphGNN.layerStates_zero]
        rw [h1, hmp, h3]
    | succ l ih =>
      obtain ⟨ihV, ihW⟩ := ih
      obtain ⟨embW, hembW⟩ := exists_factor_of_eq
        (fun a : Σ ab : ℕ × ℕ, StandardMILP ab.1 ab.2 × Fin ab.2 × Fin ab.2 ↦
          (net.mp.eval a.2.1 a.2.2.1, anchoredVarColor a.2.1 a.2.2.1 l a.2.2.2))
        (fun a : Σ ab : ℕ × ℕ, StandardMILP ab.1 ab.2 × Fin ab.2 × Fin ab.2 ↦
          (net.layerStates a.2.1 a.2.2.1 l).2 a.2.2.2)
        (fun _ _ h ↦ ihW (congrArg Prod.fst h) (congrArg Prod.snd h))
      obtain ⟨embV, hembV⟩ := exists_factor_of_eq
        (fun a : Σ ab : ℕ × ℕ, StandardMILP ab.1 ab.2 × Fin ab.2 × Fin ab.1 ↦
          (net.mp.eval a.2.1 a.2.2.1, anchoredConsColor a.2.1 a.2.2.1 l a.2.2.2))
        (fun a : Σ ab : ℕ × ℕ, StandardMILP ab.1 ab.2 × Fin ab.2 × Fin ab.1 ↦
          (net.layerStates a.2.1 a.2.2.1 l).1 a.2.2.2)
        (fun _ _ h ↦ ihV (congrArg Prod.fst h) (congrArg Prod.snd h))
      constructor
      · intro a₁ b₁ a₂ b₂ Q₁ Q₂ u₁ u₂ i₁ i₂ hmp h
        rw [anchoredConsColor_succ, anchoredConsColor_succ] at h
        obtain ⟨hprev, hnbr⟩ := Prod.mk.inj h
        have hs1 := ihV hmp hprev
        have hs2 :
            (∑ k₁ ∈ Q₁.varNeighbors i₁, net.f l ((net.layerStates Q₁ u₁ l).2 k₁) (Q₁.A i₁ k₁)) =
              ∑ k₂ ∈ Q₂.varNeighbors i₂,
                net.f l ((net.layerStates Q₂ u₂ l).2 k₂) (Q₂.A i₂ k₂) :=
          sum_eq_of_map_eq
            (s₁ := Q₁.varNeighbors i₁) (s₂ := Q₂.varNeighbors i₂)
            (c₁ := fun k ↦ (anchoredVarColor Q₁ u₁ l k, Q₁.A i₁ k))
            (c₂ := fun k ↦ (anchoredVarColor Q₂ u₂ l k, Q₂.A i₂ k))
            (fun e ↦ net.f l (embW (net.mp.eval Q₁ u₁, e.1)) e.2)
            (fun k _ ↦ by dsimp only; rw [hembW ⟨(_, _), Q₁, u₁, k⟩])
            (fun k _ ↦ by dsimp only; rw [hmp, hembW ⟨(_, _), Q₂, u₂, k⟩])
            hnbr
        simp only [ModifiedSubgraphGNN.layerStates_succ, hs1, hs2]
      · intro a₁ b₁ a₂ b₂ Q₁ Q₂ u₁ u₂ k₁ k₂ hmp h
        rw [anchoredVarColor_succ, anchoredVarColor_succ] at h
        obtain ⟨hprev, hnbr⟩ := Prod.mk.inj h
        have ht1 := ihW hmp hprev
        have ht2 :
            (∑ i₁ ∈ Q₁.consNeighbors k₁, net.g l ((net.layerStates Q₁ u₁ l).1 i₁) (Q₁.A i₁ k₁)) =
              ∑ i₂ ∈ Q₂.consNeighbors k₂,
                net.g l ((net.layerStates Q₂ u₂ l).1 i₂) (Q₂.A i₂ k₂) :=
          sum_eq_of_map_eq
            (s₁ := Q₁.consNeighbors k₁) (s₂ := Q₂.consNeighbors k₂)
            (c₁ := fun i ↦ (anchoredConsColor Q₁ u₁ l i, Q₁.A i k₁))
            (c₂ := fun i ↦ (anchoredConsColor Q₂ u₂ l i, Q₂.A i k₂))
            (fun e ↦ net.g l (embV (net.mp.eval Q₁ u₁, e.1)) e.2)
            (fun i _ ↦ by dsimp only; rw [hembV ⟨(_, _), Q₁, u₁, i⟩])
            (fun i _ ↦ by dsimp only; rw [hmp, hembV ⟨(_, _), Q₂, u₂, i⟩])
            hnbr
        simp only [ModifiedSubgraphGNN.layerStates_succ, ht1, ht2]
  obtain ⟨hV, hW⟩ := hstates L₂
  obtain ⟨embV, hembV⟩ := exists_factor_of_eq
    (fun a : Σ ab : ℕ × ℕ, StandardMILP ab.1 ab.2 × Fin ab.2 × Fin ab.1 ↦
      (net.mp.eval a.2.1 a.2.2.1, anchoredConsColor a.2.1 a.2.2.1 L₂ a.2.2.2))
    (fun a : Σ ab : ℕ × ℕ, StandardMILP ab.1 ab.2 × Fin ab.2 × Fin ab.1 ↦
      (net.layerStates a.2.1 a.2.2.1 L₂).1 a.2.2.2)
    (fun _ _ h ↦ hV (congrArg Prod.fst h) (congrArg Prod.snd h))
  obtain ⟨embW, hembW⟩ := exists_factor_of_eq
    (fun a : Σ ab : ℕ × ℕ, StandardMILP ab.1 ab.2 × Fin ab.2 × Fin ab.2 ↦
      (net.mp.eval a.2.1 a.2.2.1, anchoredVarColor a.2.1 a.2.2.1 L₂ a.2.2.2))
    (fun a : Σ ab : ℕ × ℕ, StandardMILP ab.1 ab.2 × Fin ab.2 × Fin ab.2 ↦
      (net.layerStates a.2.1 a.2.2.1 L₂).2 a.2.2.2)
    (fun _ _ h ↦ hW (congrArg Prod.fst h) (congrArg Prod.snd h))
  rw [anchoredConsMultiset_def, anchoredConsMultiset_def] at hc₂
  rw [anchoredVarMultiset_def, anchoredVarMultiset_def] at hv₂
  have hsumV : ∑ i₁ : Fin m₁, (net.layerStates P₁ j₁ L₂).1 i₁ =
      ∑ i₂ : Fin m₂, (net.layerStates P₂ j₂ L₂).1 i₂ :=
    sum_eq_of_map_eq (fun c ↦ embV (net.mp.eval P₁ j₁, c))
      (fun i _ ↦ hembV ⟨(_, _), P₁, j₁, i⟩)
      (fun i _ ↦ by rw [hmp_eq, hembV ⟨(_, _), P₂, j₂, i⟩])
      hc₂
  have hsumW : ∑ k₁ : Fin n₁, (net.layerStates P₁ j₁ L₂).2 k₁ =
      ∑ k₂ : Fin n₂, (net.layerStates P₂ j₂ L₂).2 k₂ :=
    sum_eq_of_map_eq (fun c ↦ embW (net.mp.eval P₁ j₁, c))
      (fun k _ ↦ hembW ⟨(_, _), P₁, j₁, k⟩)
      (fun k _ ↦ by rw [hmp_eq, hembW ⟨(_, _), P₂, j₂, k⟩])
      hv₂
  rw [ModifiedSubgraphGNN.eval_def, ModifiedSubgraphGNN.eval_def]
  dsimp only
  rw [hsumV, hsumW]

end Papers.arxiv_2512_09355
