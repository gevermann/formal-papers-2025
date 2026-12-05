module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17314.Template

import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Time Word-RAM Hypergraph Regularization and Equivalence Theorems (Section 3)

Formalizes the algorithmic core and main theorems of Section 1.1 and Section 3 of
`arXiv:2505.17314` under standard Lean axioms:

- `finLookupCode`, `exec_finLookupCode`: compiles any finite-domain function `f : ℕ → ℕ` on
  `[0, M)` to deterministic `Cslib.WordRAM.Code .standard` with zero memory traffic.
- `templateSize`, `finTemplateHypergraph`, `regularizeHypergraph`: transports the Section 3
  signed product `G ⊗_± T(h, k)` onto `PartiteHypergraph h k (Fin (N * h ^ (k.choose h)))`, with
  exact vertex count, exact edge count `k.choose h * (h ^ (k.choose h)) ^ (h - 1) * N ^ h`,
  `(s, λ)`-regularity for all `1 ≤ s < h`, `k`-clique equivalence, and exact `k`-clique count
  scaling `k! * h ^ (k.choose h) * C_k(G)`.
- `regularizeCode`, `regularize_hypergraph_main` (**Theorem 3.1**, `article.tex:248–256`):
  deterministic `O(|V(G')| + |E(G')|)` Word-RAM algorithm computing `encodePartiteHypergraph` of
  `regularizeHypergraph`.
- `not_regularPartiteHypercliqueAtRate_two_of_lt_two`: unconditional `Ω(n^2)` Word-RAM lower bound
  for regular `k`-partite `k`-clique detection via parity-interleaved `C_4`-switches.
- `partiteHypercliqueAtRate_iff_regular`, `generalHypercliqueAtRate_iff_regular` (**Theorem 3.2** &
  **Theorem 1.1**, `article.tex:124–126, 258–260`), and `partiteHypercliqueConjecture_iff_regular`,
  `generalHypercliqueConjecture_iff_partite`.
- `generalHypercliqueCountAtRate_iff_regular` (**Theorem 3.15**, `article.tex:424–426`):
  rate-preserving fine-grained equivalence for counting `k`-hypercliques.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib

/-! ### 1. Equivariant Transport and Combinatorial Properties of `regularizeHypergraph` -/

/-- Per-part fiber cardinality `|G| = h ^ \binom{k}{h}` of the Cayley template `T(h, k)`. -/
@[expose] def templateSize (h k : ℕ) : ℕ :=
  h ^ (k.choose h)

/-- Formula `templateSize h k = h ^ (k.choose h)`. -/
theorem templateSize_eq (h k : ℕ) : templateSize h k = h ^ (k.choose h) := rfl

/-- `templateSize h k` is positive whenever `1 ≤ h`. -/
theorem templateSize_pos {h : ℕ} (hh : 1 ≤ h) (k : ℕ) : 0 < templateSize h k :=
  Nat.pow_pos (by omega)

/-- Row-major equivalence `(u, b) ↦ u * B + b` between `Fin N × Fin B` and `Fin (N * B)`. -/
@[expose] def prodFinEquiv (N B : ℕ) : Fin N × Fin B ≃ Fin (N * B) where
  toFun p := ⟨p.1.val * B + p.2.val, by
    calc p.1.val * B + p.2.val < p.1.val * B + B := Nat.add_lt_add_left p.2.isLt _
      _ = (p.1.val + 1) * B := by ring
      _ ≤ N * B := Nat.mul_le_mul_right B (Nat.succ_le_of_lt p.1.isLt)⟩
  invFun w :=
    have hB : 0 < B := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, Nat.mul_zero] at w; exact Fin.elim0 w
    (⟨w.val / B, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq w.isLt (Nat.mul_comm N B))⟩,
     ⟨w.val % B, Nat.mod_lt w.val hB⟩)
  left_inv p := by
    have hB : 0 < B := Nat.pos_of_ne_zero fun h0 ↦ by
      rcases p with ⟨_, b⟩; rw [h0] at b; exact Fin.elim0 b
    ext <;> dsimp only
    · rw [Nat.mul_comm p.1.val B, Nat.mul_add_div hB, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · rw [Nat.mul_comm p.1.val B, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv w := by
    ext; dsimp only; rw [Nat.mul_comm _ B]; exact Nat.div_add_mod w.val B

/-- Push a `PartiteHypergraph h k α` forward along a fiber equivalence `ev : α ≃ β`. -/
@[expose] def partiteMapEquiv {h k : ℕ} {α β : Type*} [DecidableEq β] (ev : α ≃ β)
    (G : PartiteHypergraph h k α) : PartiteHypergraph h k β where
  edges := G.edges.image fun e ↦ e.map ((Equiv.refl (Fin k)).prodCongr ev).toEmbedding
  edge_card _ he := by
    obtain ⟨e, heG, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.card_map]; exact G.edge_card e heG
  partite _ he u hu v hv h1 := by
    obtain ⟨e, heG, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_map.mp hv
    exact congrArg ((Equiv.refl (Fin k)).prodCongr ev) (G.partite e heG u₀ hu₀ v₀ hv₀ h1)

/-- `partiteMapEquiv` preserves hyperedge count. -/
@[simp] theorem card_edges_partiteMapEquiv {h k : ℕ} {α β : Type*}
    [DecidableEq β] (ev : α ≃ β) (G : PartiteHypergraph h k α) :
    (partiteMapEquiv ev G).edges.card = G.edges.card := by
  classical
  let emb := ((Equiv.refl (Fin k)).prodCongr ev).toEmbedding
  refine Finset.card_image_of_injective _ fun e₁ e₂ hEq ↦ ?_
  ext ⟨i, x⟩
  simpa [emb] using congrArg (emb (i, x) ∈ ·) hEq

/-- `partiteMapEquiv` preserves `(s, lam)`-partite regularity. -/
theorem isPartiteRegular_partiteMapEquiv {h k s lam : ℕ} {α β : Type*} [DecidableEq α]
    [DecidableEq β] (ev : α ≃ β) {G : PartiteHypergraph h k α}
    (hG : G.IsPartiteRegular s lam) : (partiteMapEquiv ev G).IsPartiteRegular s lam := by
  let emb := ((Equiv.refl (Fin k)).prodCongr ev).toEmbedding
  let symEmb := ((Equiv.refl (Fin k)).prodCongr ev.symm).toEmbedding
  intro S hScard hSpart
  have hS₀_card : (S.map symEmb).card = s := by rw [Finset.card_map]; exact hScard
  have hS₀_part : IsPartiteSubset (S.map symEmb) := fun u hu v hv h1 ↦ by
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
    exact congrArg symEmb (hSpart u' hu' v' hv' h1)
  rw [TauCeti.UniformHypergraph.codegree_def, ← hG (S.map symEmb) hS₀_card hS₀_part,
    TauCeti.UniformHypergraph.codegree_def]
  symm
  refine Finset.card_bij (fun e _ ↦ e.map emb) ?_ ?_ ?_
  · intro e he
    obtain ⟨heG, hsub⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ heG, fun q hq ↦ ?_⟩
    have hm : symEmb q ∈ e := hsub (Finset.mem_map_of_mem symEmb hq)
    have hEq : emb (symEmb q) = q := by rcases q with ⟨j, b⟩; simp [emb, symEmb]
    exact hEq ▸ Finset.mem_map_of_mem emb hm
  · intro e₁ _ e₂ _ hEq
    ext ⟨i, x⟩; simpa [emb] using congrArg (emb (i, x) ∈ ·) hEq
  · intro e' he'
    obtain ⟨he'G, hsub'⟩ := Finset.mem_filter.mp he'
    obtain ⟨e, heG, rfl⟩ := Finset.mem_image.mp he'G
    refine ⟨e, Finset.mem_filter.mpr ⟨heG, fun p hp ↦ ?_⟩, rfl⟩
    obtain ⟨q, hq, hEq⟩ := Finset.mem_map.mp hp
    have hq_mem := hsub' hq
    obtain ⟨r, hr, hrEq⟩ := Finset.mem_map.mp hq_mem
    have : p = r := by
      rcases p with ⟨i, a⟩; rcases q with ⟨j, b⟩; rcases r with ⟨i', a'⟩
      dsimp only [emb, symEmb, Equiv.coe_toEmbedding, Equiv.prodCongr_apply, Equiv.refl_apply]
        at hEq hrEq
      have h1 : i = i' := (congrArg Prod.fst hEq).symm.trans (congrArg Prod.fst hrEq).symm
      have h2 : a = a' := by
        have hb1 : ev.symm b = a := congrArg Prod.snd hEq
        have hb2 : ev a' = b := congrArg Prod.snd hrEq
        rw [← hb1, ← hb2, Equiv.symm_apply_apply]
      cases h1; cases h2; rfl
    exact this ▸ hr

/-- `partiteMapEquiv` preserves `cliqueCount`. -/
theorem cliqueCount_partiteMapEquiv {h k : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (ev : α ≃ β) (G : PartiteHypergraph h k α) (m : ℕ) :
    UniformHypergraph.cliqueCount (partiteMapEquiv ev G).toUniformHypergraph m =
      UniformHypergraph.cliqueCount G.toUniformHypergraph m := by
  classical
  rw [UniformHypergraph.cliqueCount_eq_card_filter, UniformHypergraph.cliqueCount_eq_card_filter]
  let emb := ((Equiv.refl (Fin k)).prodCongr ev).toEmbedding
  let symEmb := ((Equiv.refl (Fin k)).prodCongr ev.symm).toEmbedding
  have hleft : ∀ p, symEmb (emb p) = p := fun ⟨i, a⟩ ↦ by simp [emb, symEmb]
  have hright : ∀ q, emb (symEmb q) = q := fun ⟨i, b⟩ ↦ by simp [emb, symEmb]
  symm
  refine Finset.card_bij (fun S _ ↦ S.map emb) ?_ ?_ ?_
  · intro S hS
    have hclq := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hS).2
    refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_univ _, ⟨by rw [Finset.card_map]; exact hclq.1, fun e' he'S he'h ↦ ?_⟩⟩
    have hsub : e'.map symEmb ⊆ S := fun p hp ↦ by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨p', hp', hEq⟩ := Finset.mem_map.mp (he'S hq)
      rw [← hEq, hleft]; exact hp'
    refine Finset.mem_image.mpr ⟨e'.map symEmb,
      hclq.2 _ hsub (by rw [Finset.card_map]; exact he'h), ?_⟩
    ext q; simp only [Finset.mem_map]
    exact ⟨fun ⟨p, ⟨q', hq', hEq⟩, hpEq⟩ ↦ by rw [← hpEq, ← hEq, hright]; exact hq',
      fun hq ↦ ⟨symEmb q, ⟨q, hq, rfl⟩, hright q⟩⟩
  · intro S₁ _ S₂ _ hEq
    ext ⟨i, x⟩; simpa [emb] using congrArg (emb (i, x) ∈ ·) hEq
  · intro S' hS'
    have hclq' := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hS').2
    refine ⟨S'.map symEmb, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_univ _, ⟨by rw [Finset.card_map]; exact hclq'.1, fun e heS heh ↦ ?_⟩⟩, ?_⟩
    · have hsub : e.map emb ⊆ S' := fun q hq ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
        obtain ⟨q', hq', hEq⟩ := Finset.mem_map.mp (heS hp)
        rw [← hEq, hright]; exact hq'
      obtain ⟨e₀, he₀, hEq⟩ := Finset.mem_image.mp
        (hclq'.2 _ hsub (by rw [Finset.card_map]; exact heh))
      have : e₀ = e := by ext ⟨i, x⟩; simpa [emb] using congrArg (emb (i, x) ∈ ·) hEq
      exact this ▸ he₀
    · ext q; simp only [Finset.mem_map]
      exact ⟨fun ⟨p, ⟨q', hq', hEq⟩, hpEq⟩ ↦ by rw [← hpEq, ← hEq, hright]; exact hq',
        fun hq ↦ ⟨symEmb q, ⟨q, hq, rfl⟩, hright q⟩⟩

/-- Push a `SignedPartiteHypergraph h k α` forward along `ev : α ≃ β`. -/
@[expose] def SignedPartiteHypergraph.mapEquiv {h k : ℕ} {α β : Type*} [DecidableEq β] (ev : α ≃ β)
    (T : SignedPartiteHypergraph h k α) : SignedPartiteHypergraph h k β where
  posEdges := (partiteMapEquiv ev T.posHypergraph).edges
  negEdges := (partiteMapEquiv ev T.negHypergraph).edges
  disjoint_edges := by
    let emb := ((Equiv.refl (Fin k)).prodCongr ev).toEmbedding
    refine Finset.disjoint_left.mpr fun e' hpos hneg ↦ ?_
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hpos
    obtain ⟨e₂, he₂, hEq⟩ := Finset.mem_image.mp hneg
    have : e₁ = e₂ := by ext ⟨i, x⟩; simpa [emb] using congrArg (emb (i, x) ∈ ·) hEq.symm
    exact Finset.disjoint_left.mp T.disjoint_edges he₁ (this ▸ he₂)
  pos_card := (partiteMapEquiv ev T.posHypergraph).edge_card
  neg_card := (partiteMapEquiv ev T.negHypergraph).edge_card
  pos_partite := (partiteMapEquiv ev T.posHypergraph).partite
  neg_partite := (partiteMapEquiv ev T.negHypergraph).partite

/-- `SignedPartiteHypergraph.mapEquiv` preserves `IsTemplate`. -/
theorem SignedPartiteHypergraph.isTemplate_mapEquiv {h k : ℕ} {α β : Type*}
    [DecidableEq α] [DecidableEq β] (ev : α ≃ β)
    {T : SignedPartiteHypergraph h k α} (hT : T.IsTemplate) : (T.mapEquiv ev).IsTemplate := by
  obtain ⟨⟨lam, hlam, hpos, hneg⟩, hclq, hno_neg⟩ := hT
  have hpos' : (T.mapEquiv ev).posHypergraph.IsRegular lam :=
    isPartiteRegular_partiteMapEquiv ev hpos
  have hneg' : (T.mapEquiv ev).negHypergraph.IsRegular lam :=
    isPartiteRegular_partiteMapEquiv ev hneg
  let emb := ((Equiv.refl (Fin k)).prodCongr ev).toEmbedding
  let symEmb := ((Equiv.refl (Fin k)).prodCongr ev.symm).toEmbedding
  have hleft : ∀ p, symEmb (emb p) = p := fun ⟨i, a⟩ ↦ by simp [emb, symEmb]
  have hright : ∀ q, emb (symEmb q) = q := fun ⟨i, b⟩ ↦ by simp [emb, symEmb]
  have hclq' : UniformHypergraph.HasClique (T.mapEquiv ev).posHypergraph.toUniformHypergraph k := by
    obtain ⟨S, hS⟩ := hclq
    refine ⟨S.map emb, ⟨by rw [Finset.card_map]; exact hS.1, fun e' he'S he'h ↦ ?_⟩⟩
    have hsub : e'.map symEmb ⊆ S := fun p hp ↦ by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨p', hp', hEq⟩ := Finset.mem_map.mp (he'S hq)
      rw [← hEq, hleft]; exact hp'
    refine Finset.mem_image.mpr ⟨e'.map symEmb,
      hS.2 _ hsub (by rw [Finset.card_map]; exact he'h), ?_⟩
    ext q; simp only [Finset.mem_map]
    exact ⟨fun ⟨p, ⟨q', hq', hEq⟩, hpEq⟩ ↦ by rw [← hpEq, ← hEq, hright]; exact hq',
      fun hq ↦ ⟨symEmb q, ⟨q, hq, rfl⟩, hright q⟩⟩
  refine ⟨⟨lam, hlam, hpos', hneg'⟩, hclq', fun S' hS' e' he'S he'neg ↦ ?_⟩
  have hS_clq : UniformHypergraph.IsNClique T.unionHypergraph.toUniformHypergraph (h + 1)
      (S'.map symEmb) := by
    refine ⟨by rw [Finset.card_map]; exact hS'.1, fun e heS heh ↦ ?_⟩
    have hsub : e.map emb ⊆ S' := fun q hq ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
      obtain ⟨q', hq', hEq⟩ := Finset.mem_map.mp (heS hp)
      rw [← hEq, hright]; exact hq'
    have hm := hS'.2 (e.map emb) hsub (by rw [Finset.card_map]; exact heh)
    rcases Finset.mem_union.mp hm with hp | hn
    · obtain ⟨e₀, he₀, hEq⟩ := Finset.mem_image.mp hp
      have : e₀ = e := by ext ⟨i, x⟩; simpa [emb] using congrArg (emb (i, x) ∈ ·) hEq
      exact Finset.mem_union_left _ (this ▸ he₀)
    · obtain ⟨e₀, he₀, hEq⟩ := Finset.mem_image.mp hn
      have : e₀ = e := by ext ⟨i, x⟩; simpa [emb] using congrArg (emb (i, x) ∈ ·) hEq
      exact Finset.mem_union_right _ (this ▸ he₀)
  obtain ⟨e₀, he₀_neg, rfl⟩ := Finset.mem_image.mp he'neg
  have he₀_sub : e₀ ⊆ S'.map symEmb := fun p hp ↦ by
    have hq := he'S (Finset.mem_map_of_mem emb hp)
    rw [← hleft p]
    exact Finset.mem_map_of_mem symEmb hq
  exact hno_neg (S'.map symEmb) hS_clq e₀ he₀_sub he₀_neg

/-- Equivalence between `templateGroup h k` and `Fin (templateSize h k)` (`2 ≤ h`). -/
noncomputable def templateGroupEquivFin (h k : ℕ) (hh : 2 ≤ h) :
    templateGroup h k ≃ Fin (templateSize h k) :=
  have : NeZero h := ⟨by omega⟩
  (Fintype.equivFin (templateGroup h k)).trans (Equiv.cast (congrArg Fin (card_templateGroup h k)))

/-- Cayley `(h, k)`-template hypergraph transported onto `Fin (templateSize h k)`. -/
@[expose] noncomputable def finTemplateHypergraph (h k : ℕ) (hh : 2 ≤ h) :
    SignedPartiteHypergraph h k (Fin (templateSize h k)) :=
  (templateHypergraph h k hh).mapEquiv (templateGroupEquivFin h k hh)

/-- `finTemplateHypergraph h k hh` is an `(h, k)`-template with `(k - h + 1)`-regular positive and
negative parts and `k`-clique count `templateSize h k`. -/
theorem isTemplate_and_cliqueCount_finTemplateHypergraph {h k : ℕ} (hh : 2 ≤ h) (hhk : h < k) :
    (finTemplateHypergraph h k hh).IsTemplate ∧
    (finTemplateHypergraph h k hh).posHypergraph.IsRegular (k - h + 1) ∧
    (finTemplateHypergraph h k hh).negHypergraph.IsRegular (k - h + 1) ∧
    UniformHypergraph.cliqueCount
      (finTemplateHypergraph h k hh).unionHypergraph.toUniformHypergraph k = templateSize h k := by
  have : NeZero h := ⟨by omega⟩
  let ev := templateGroupEquivFin h k hh
  have hT := SignedPartiteHypergraph.isTemplate_mapEquiv ev (isTemplate_templateHypergraph hh hhk)
  obtain ⟨hpos, hneg⟩ := isRegular_templateHypergraph (k := k) hh hhk.le
  have hpos' : (finTemplateHypergraph h k hh).posHypergraph.IsRegular (k - h + 1) :=
    isPartiteRegular_partiteMapEquiv ev hpos
  have hneg' : (finTemplateHypergraph h k hh).negHypergraph.IsRegular (k - h + 1) :=
    isPartiteRegular_partiteMapEquiv ev hneg
  have hunion_eq : (finTemplateHypergraph h k hh).unionHypergraph =
      partiteMapEquiv ev (templateHypergraph h k hh).unionHypergraph := by
    ext e'
    dsimp only [finTemplateHypergraph, SignedPartiteHypergraph.mapEquiv, partiteMapEquiv, ev]
    simp only [SignedPartiteHypergraph.unionHypergraph_edges,
      SignedPartiteHypergraph.posHypergraph_edges, SignedPartiteHypergraph.negHypergraph_edges]
    rw [Finset.image_union]
  refine ⟨hT, hpos', hneg', ?_⟩
  rw [hunion_eq, cliqueCount_partiteMapEquiv, cliqueCount_templateHypergraph hh hhk]
  rfl

/-- Regularized `k`-partite `h`-uniform hypergraph `G' = G ⊗_± T(h, k)` on
`Fin k × Fin (N * templateSize h k)` (`Section 3`, `article.tex:248–256, 297–299`). -/
@[expose] noncomputable def regularizeHypergraph {h k N : ℕ} (hh : 2 ≤ h)
    (G : TauCeti.UniformHypergraph h (Fin N)) :
    PartiteHypergraph h k (Fin (N * templateSize h k)) :=
  partiteMapEquiv (prodFinEquiv N (templateSize h k))
    (signedProduct G (finTemplateHypergraph h k hh))

private lemma choose_sub_one_mul_sub (k h : ℕ) (hh : 1 ≤ h) (hhk : h ≤ k) :
    k.choose (h - 1) * (k - h + 1) = h * k.choose h := by
  rcases h with _ | h'
  · omega
  · simp only [Nat.add_sub_cancel]
    have hEq := Nat.choose_succ_right_eq k h'
    have hsub : k - h' = k - (h' + 1) + 1 := by omega
    rw [hsub] at hEq
    linarith

/-- Combinatorial properties of `regularizeHypergraph`:
1. `((k - h + 1) * N)`-regularity (and `(s, lam)`-regularity for all `s < h`);
2. `HasPartiteClique` iff `UniformHypergraph.HasClique G k`;
3. exact `k`-clique count `k! * templateSize h k * C_k(G)`;
4. exact edge count `k.choose h * (templateSize h k) ^ (h - 1) * N ^ h`. -/
theorem regularizeHypergraph_properties {h k N : ℕ} (hh : 2 ≤ h) (hhk : h < k)
    (G : TauCeti.UniformHypergraph h (Fin N)) :
    let G' := regularizeHypergraph (k := k) hh G
    G'.IsRegular ((k - h + 1) * N) ∧
    (∀ s < h, ∃ lam : ℕ, G'.IsPartiteRegular s lam) ∧
    (G'.HasPartiteClique ↔ UniformHypergraph.HasClique G k) ∧
    UniformHypergraph.cliqueCount G'.toUniformHypergraph k =
      Nat.factorial k * templateSize h k * UniformHypergraph.cliqueCount G k ∧
    G'.edges.card = k.choose h * (templateSize h k) ^ (h - 1) * N ^ h := by
  intro G'
  obtain ⟨hT, hpos, hneg, hT_cnt⟩ := isTemplate_and_cliqueCount_finTemplateHypergraph hh hhk
  have hReg_prod : (signedProduct G (finTemplateHypergraph h k hh)).IsRegular
      ((k - h + 1) * N) := by
    simpa [Fintype.card_fin] using isRegular_signedProduct (by omega) G
      (finTemplateHypergraph h k hh) hpos hneg
  have hReg : G'.IsRegular ((k - h + 1) * N) :=
    isPartiteRegular_partiteMapEquiv (prodFinEquiv N (templateSize h k)) hReg_prod
  have hAllReg : ∀ s < h, ∃ lam : ℕ, G'.IsPartiteRegular s lam := fun s hs ↦
    ⟨_, (hReg.mono_le (by omega : s ≤ h - 1) (by omega) hhk.le).2⟩
  have hCnt : UniformHypergraph.cliqueCount G'.toUniformHypergraph k =
      Nat.factorial k * templateSize h k * UniformHypergraph.cliqueCount G k := by
    dsimp only [G', regularizeHypergraph]
    rw [cliqueCount_partiteMapEquiv,
      cliqueCount_signedProduct hh hhk G (finTemplateHypergraph h k hh) hT, hT_cnt]
    ring
  have hClq : G'.HasPartiteClique ↔ UniformHypergraph.HasClique G k := by
    rw [← G'.hasClique_iff_hasPartiteClique hh hhk.le,
      ← UniformHypergraph.cliqueCount_pos_iff_hasClique,
      ← UniformHypergraph.cliqueCount_pos_iff_hasClique, hCnt]
    have hpos_c : 0 < Nat.factorial k * templateSize h k :=
      Nat.mul_pos (Nat.factorial_pos k) (templateSize_pos (by omega) k)
    exact ⟨fun hp ↦ Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hp; omega,
      fun hp ↦ Nat.mul_pos hpos_c hp⟩
  refine ⟨hReg, hAllReg, hClq, hCnt, ?_⟩
  have h0 := (hReg.mono_le_fintype (Nat.zero_le (h - 1)) (by omega) hhk.le).2 ∅
    Finset.card_empty (fun _ hu ↦ absurd hu (Finset.notMem_empty _))
  have hcod0 : G'.toUniformHypergraph.codegree ∅ = G'.edges.card := by
    rw [TauCeti.UniformHypergraph.codegree_def]
    simp
  rw [hcod0, Fintype.card_fin] at h0
  simp only [Nat.sub_zero] at h0
  have hch_h : h.choose (h - 1) = h := by
    rcases h with _ | _ | h''
    · omega
    · omega
    · simp [Nat.choose_succ_self_right]
  rw [hch_h] at h0
  have hnum : (k - h + 1) * N * k.choose (h - 1) * (N * templateSize h k) ^ (h - 1) =
      h * (k.choose h * (templateSize h k) ^ (h - 1) * N ^ h) := by
    have hmul_pow : (N * templateSize h k) ^ (h - 1) = N ^ (h - 1) * (templateSize h k) ^ (h - 1) :=
      Nat.mul_pow N (templateSize h k) (h - 1)
    have hN_pow : N * N ^ (h - 1) = N ^ h := by
      rcases h with _ | h'
      · omega
      · simp [pow_succ']
    have hch := choose_sub_one_mul_sub k h (by omega) hhk.le
    calc (k - h + 1) * N * k.choose (h - 1) * (N * templateSize h k) ^ (h - 1)
        = (k.choose (h - 1) * (k - h + 1)) * (templateSize h k) ^ (h - 1) * (N * N ^ (h - 1)) := by
            rw [hmul_pow]; ring
      _ = h * (k.choose h * (templateSize h k) ^ (h - 1) * N ^ h) := by
            rw [hch, hN_pow]; ring
  rw [hnum, Nat.mul_div_cancel_left _ (by omega : 0 < h)] at h0
  exact h0

/-- For `2 ≤ h < k`, `N ^ h ≤ (regularizeHypergraph hh G).edges.card`. -/
theorem pow_le_card_edges_regularizeHypergraph {h k N : ℕ} (hh : 2 ≤ h) (hhk : h < k)
    (G : TauCeti.UniformHypergraph h (Fin N)) :
    N ^ h ≤ (regularizeHypergraph (k := k) hh G).edges.card := by
  rw [(regularizeHypergraph_properties hh hhk G).2.2.2.2]
  have h1 : 1 ≤ k.choose h := Nat.choose_pos hhk.le
  have h2 : 1 ≤ (templateSize h k) ^ (h - 1) :=
    Nat.one_le_pow (h - 1) _ (templateSize_pos (by omega) k)
  calc N ^ h = 1 * 1 * N ^ h := by ring
    _ ≤ k.choose h * (templateSize h k) ^ (h - 1) * N ^ h :=
        Nat.mul_le_mul_right (N ^ h) (Nat.mul_le_mul h1 h2)

/-! ### 2. `finLookupCode` and Register-Tuple Combinators on `Cslib.WordRAM` -/

/-- Compile a finite-domain function `f : ℕ → ℕ` on `[0, M)` into a register-only decision cascade
in `Code .standard R`. -/
@[expose] def finLookupCode {R : ℕ} (inReg outReg tmpReg : Fin R) (f : ℕ → ℕ) :
    ℕ → Code .standard R
  | 0 => .op (.const outReg 0)
  | m + 1 =>
    .seq (.op (.const tmpReg m)) <|
    .branch (.eq inReg tmpReg) (.op (.const outReg (f m)))
      (finLookupCode inReg outReg tmpReg f m)

/-- Correctness and `4 * M + 1` instruction bound for `finLookupCode`. -/
theorem exec_finLookupCode {R w : ℕ} (inReg outReg tmpReg : Fin R) (f : ℕ → ℕ) (M : ℕ)
    (x : Data R) (_h_io : inReg ≠ outReg) (h_it : inReg ≠ tmpReg) (_h_ot : outReg ≠ tmpReg)
    (hlt : x.regs inReg < M) (hfitM : Fits w M) (hfitF : ∀ j < M, Fits w (f j)) :
    ∃ y : Data R, ExecWithin w (finLookupCode inReg outReg tmpReg f M) x y (4 * M + 1) ∧
      y.mem = x.mem ∧
      y.regs outReg = f (x.regs inReg) ∧
      ∀ r : Fin R, r ≠ outReg → r ≠ tmpReg → y.regs r = x.regs r := by
  induction M generalizing x with
  | zero => exact absurd hlt (Nat.not_lt_zero _)
  | succ m ih =>
    have hfm : Fits w m := hfitM.of_le (Nat.le_succ m)
    let x1 := x.set tmpReg m
    have e1 : Exec (B := .standard) w (.op (.const tmpReg m)) x x1 1 := Exec.const hfm
    have hx1_in : x1.regs inReg = x.regs inReg := by simp [x1, Function.update_of_ne h_it]
    by_cases hEq : x.regs inReg = m
    · have hc : Cond.Holds (.eq inReg tmpReg) x1 := by simp [Cond.holds_eq, x1, hx1_in, hEq]
      let y := x1.set outReg (f m)
      have e2 : Exec (B := .standard) w (.op (.const outReg (f m))) x1 y 1 :=
        Exec.const (hfitF m (Nat.lt_succ_self m))
      refine ⟨y, (e1.seq (.branch_pos hc e2)).within.mono (by omega), rfl, ?_, fun r hro hrt ↦ ?_⟩
      · simp [y, hEq]
      · simp [y, x1, Function.update_of_ne hro, Function.update_of_ne hrt]
    · have hc : ¬Cond.Holds (.eq inReg tmpReg) x1 := by simp [Cond.holds_eq, x1, hx1_in, hEq]
      have hlt' : x1.regs inReg < m := by rw [hx1_in]; omega
      obtain ⟨y, ⟨n, hn, ey⟩, hymem, hyout, hyf⟩ :=
        ih x1 hlt' hfm (fun j hj ↦ hfitF j (Nat.lt_succ_of_lt hj))
      refine ⟨y, ⟨1 + (n + 2), by omega, e1.seq (.branch_neg hc ey)⟩, hymem, ?_, fun r hro hrt ↦ ?_⟩
      · rwa [hx1_in] at hyout
      · rw [hyf r hro hrt]; simp [x1, Function.update_of_ne hrt]

/-- Helper loop multiplying `dst` by `base` `m` times. -/
@[expose] def powRegLoop {R : ℕ} (dst base : Fin R) : ℕ → Code .standard R
  | 0 => .op (.copy dst dst)
  | m + 1 => .seq (powRegLoop dst base m) (.op (.bin .mul dst dst base))

/-- Compute `base ^ m` into `dst` (`dst ≠ base`) in `m + 2` instructions. -/
@[expose] def powRegCode {R : ℕ} (dst base : Fin R) (m : ℕ) : Code .standard R :=
  .seq (.op (.const dst 1)) (powRegLoop dst base m)

/-- Execution certificate for `powRegCode`. -/
theorem exec_powRegCode {R w : ℕ} (dst base : Fin R) (m : ℕ) (x : Data R)
    (hdb : dst ≠ base) (hfit1 : Fits w 1) (hfitP : Fits w ((x.regs base) ^ m)) :
    ∃ y : Data R, ExecWithin w (powRegCode dst base m) x y (m + 2) ∧
      y.mem = x.mem ∧
      y.regs dst = (x.regs base) ^ m ∧
      ∀ r : Fin R, r ≠ dst → y.regs r = x.regs r := by
  have hloop : ∀ (k : ℕ) (hk : k ≤ m) (s : Data R),
      s.regs dst = 1 → s.regs base = x.regs base →
      ∃ y : Data R, ExecWithin w (powRegLoop dst base k) s y (k + 1) ∧
        y.mem = s.mem ∧ y.regs dst = (x.regs base) ^ k ∧
        ∀ r : Fin R, r ≠ dst → y.regs r = s.regs r := by
    intro k
    induction k with
    | zero =>
      intro _ s hs1 _
      exact ⟨s.set dst (s.regs dst), ExecWithin.copy, rfl, by simp [hs1],
        fun r hr ↦ by simp [Function.update_of_ne hr]⟩
    | succ k ih =>
      intro hk s hs1 hsb
      obtain ⟨z, hz, hzmem, hzdst, hzf⟩ := ih (Nat.le_of_succ_le hk) s hs1 hsb
      have hzb : z.regs base = x.regs base := (hzf base hdb.symm).trans hsb
      have hval_le : (x.regs base) ^ (k + 1) ≤ (x.regs base) ^ m := by
        by_cases hb0 : x.regs base = 0
        · rw [hb0, zero_pow (by omega)]
          exact Nat.zero_le _
        · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hb0) hk
      have hfmul : Fits w (BinOp.mul.eval (z.regs dst) (z.regs base)) := by
        simpa [BinOp.eval, hzdst, hzb, pow_succ] using hfitP.of_le hval_le
      refine ⟨z.set dst (BinOp.mul.eval (z.regs dst) (z.regs base)),
        (hz.seq (ExecWithin.bin hfmul)).mono (by omega), hzmem, ?_, fun r hr ↦ ?_⟩
      · simp [BinOp.eval, hzdst, hzb, pow_succ]
      · simp [Function.update_of_ne hr, hzf r hr]
  let s0 := x.set dst 1
  obtain ⟨y, hy, hymem, hydst, hyf⟩ := hloop m le_rfl s0 (by simp [s0])
    (by simp [s0, Function.update_of_ne hdb.symm])
  refine ⟨y, ((ExecWithin.const hfit1).seq hy).mono (by omega), hymem, hydst, fun r hr ↦ ?_⟩
  rw [hyf r hr]; simp [s0, Function.update_of_ne hr]

/-- Load `m` consecutive memory cells `mem[ptr + 0 .. ptr + m - 1]` into `dst 0 .. dst (m - 1)`. -/
@[expose] def loadPrefixCode {R : ℕ} (ptr tmp : Fin R) (dst : ℕ → Fin R) : ℕ → Code .standard R
  | 0 => .op (.copy ptr ptr)
  | m + 1 =>
    .seq (loadPrefixCode ptr tmp dst m) <|
    .seq (.op (.const tmp m)) <|
    .seq (.op (.bin .add tmp ptr tmp)) <|
    .op (.load (dst m) tmp)

/-- Execution certificate for `loadPrefixCode`. -/
theorem exec_loadPrefixCode {R w : ℕ} (ptr tmp : Fin R) (dst : ℕ → Fin R) (m : ℕ)
    (x : Data R) (hpt : ptr ≠ tmp) (hpd : ∀ i < m, ptr ≠ dst i) (htd : ∀ i < m, tmp ≠ dst i)
    (hdst_inj : ∀ i < m, ∀ j < m, dst i = dst j → i = j)
    (hfit : Fits w (x.regs ptr + m)) :
    ∃ y : Data R, ExecWithin w (loadPrefixCode ptr tmp dst m) x y (3 * m + 1) ∧
      y.mem = x.mem ∧
      (∀ i < m, y.regs (dst i) = x.mem (x.regs ptr + i)) ∧
      ∀ r : Fin R, r ≠ tmp → (∀ i < m, r ≠ dst i) → y.regs r = x.regs r := by
  induction m with
  | zero =>
    refine ⟨x.set ptr (x.regs ptr), ExecWithin.copy, rfl, fun _ hi ↦ absurd hi (by omega),
      fun r _ _ ↦ by by_cases hp : r = ptr <;> simp [hp]⟩
  | succ m ih =>
    obtain ⟨z, hz, hzmem, hzdst, hzf⟩ := ih (fun i hi ↦ hpd i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ htd i (Nat.lt_succ_of_lt hi))
      (fun i hi j hj ↦ hdst_inj i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj))
      (hfit.of_le (by omega))
    have hzptr : z.regs ptr = x.regs ptr :=
      hzf ptr hpt fun i hi ↦ hpd i (Nat.lt_succ_of_lt hi)
    have hfm : Fits w m := hfit.of_le (by omega)
    let z1 := z.set tmp m
    have hz1_add : Fits w (BinOp.add.eval (z1.regs ptr) (z1.regs tmp)) := by
      simp only [z1, Data.set_regs, Function.update_of_ne hpt, Function.update_self, BinOp.eval,
        hzptr]
      exact hfit.of_le (by omega)
    let z2 := z1.set tmp (BinOp.add.eval (z1.regs ptr) (z1.regs tmp))
    let y := z2.set (dst m) (z2.mem (z2.regs tmp))
    have eStep : ExecWithin w
        (.seq (.op (.const tmp m)) (.seq (.op (.bin .add tmp ptr tmp)) (.op (.load (dst m) tmp))))
        z y 3 :=
      (ExecWithin.const hfm).seq ((ExecWithin.bin hz1_add).seq ExecWithin.load)
    refine ⟨y, (hz.seq eStep).mono (by omega), hzmem, fun i hi ↦ ?_, fun r hrt hrd ↦ ?_⟩
    · by_cases him : i = m
      · subst him
        simp [y, z2, z1, BinOp.eval, Function.update_of_ne hpt, hzptr, hzmem]
      · have hlt : i < m := by omega
        have hne_dm : dst i ≠ dst m := fun hEq ↦ him (hdst_inj i hi m (Nat.lt_succ_self m) hEq)
        have hne_dt : dst i ≠ tmp := (htd i hi).symm
        simp [y, z2, z1, Function.update_of_ne hne_dm, Function.update_of_ne hne_dt, hzdst i hlt]
    · simp [y, z2, z1, Function.update_of_ne (hrd m (Nat.lt_succ_self m)),
        Function.update_of_ne hrt, hzf r hrt fun i hi ↦ hrd i (Nat.lt_succ_of_lt hi)]

/-- Horner-encode `[regs (src 0), ..., regs (src (m - 1))]` in base `regs base` into `acc`. -/
private def regHornerCode {R : ℕ} (acc base : Fin R) (src : ℕ → Fin R) : ℕ → Code .standard R
  | 0 => .op (.const acc 0)
  | m + 1 =>
    .seq (.op (.bin .mul acc acc base))
      (.op (.bin .add acc acc (src m)))

/-- Execution certificate for `hornerTupleCode`. -/
theorem exec_hornerTupleCode {R w : ℕ} (acc base : Fin R) (src : ℕ → Fin R) :
    ∀ (m : ℕ) (x : Data R),
      acc ≠ base → (∀ i < m, acc ≠ src i) →
      0 < x.regs base → (∀ i < m, x.regs (src i) < x.regs base) →
      Fits w ((x.regs base) ^ m) →
      ∃ y : Data R, ExecWithin w
          (Nat.rec (.op (.const acc 0))
            (fun j prev ↦ Code.seq prev
              (Code.seq (.op (.bin .mul acc acc base))
                (.op (.bin .add acc acc (src (m - 1 - j)))))) m) x y (2 * m + 1) ∧
        y.mem = x.mem ∧
        y.regs acc = listBaseCode (x.regs base) (List.ofFn fun i : Fin m ↦ x.regs (src i.val)) ∧
        ∀ r : Fin R, r ≠ acc → y.regs r = x.regs r := by
  intro m x hab has hB hdig hfit
  let codeStep (j : ℕ) (prev : Code .standard R) : Code .standard R :=
    Code.seq prev (Code.seq (.op (.bin .mul acc acc base))
      (.op (.bin .add acc acc (src (m - 1 - j)))))
  have hrec : ∀ k ≤ m,
      ∃ y : Data R, ExecWithin w (Nat.rec (.op (.const acc 0)) codeStep k) x y (2 * k + 1) ∧
        y.mem = x.mem ∧
        y.regs acc = listBaseCode (x.regs base)
          (List.ofFn fun i : Fin k ↦ x.regs (src (m - k + i.val))) ∧
        ∀ r : Fin R, r ≠ acc → y.regs r = x.regs r := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨x.set acc 0, ExecWithin.const (fits_zero w), rfl, by simp,
        fun r hr ↦ by simp [Function.update_of_ne hr]⟩
    | succ k ih =>
      intro hk
      obtain ⟨z, hz, hzmem, hzacc, hzf⟩ := ih (Nat.le_of_succ_le hk)
      have hzb : z.regs base = x.regs base := hzf base hab.symm
      have hzs : z.regs (src (m - 1 - k)) = x.regs (src (m - 1 - k)) :=
        hzf _ (has (m - 1 - k) (by omega)).symm
      have hne_s : src (m - 1 - k) ≠ acc := (has (m - 1 - k) (by omega)).symm
      have hacc_lt : z.regs acc < (x.regs base) ^ k := by
        rw [hzacc]
        refine (listBaseCode_lt_pow hB fun v hv ↦ ?_).trans_eq (by rw [List.length_ofFn])
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
        exact hdig _ (by omega)
      have hpow_le : (x.regs base) ^ (k + 1) ≤ (x.regs base) ^ m :=
        Nat.pow_le_pow_right hB hk
      have hmul_lt : z.regs acc * x.regs base + x.regs (src (m - 1 - k)) <
          (x.regs base) ^ (k + 1) := by
        have hd_lt := hdig (m - 1 - k) (by omega)
        rw [pow_succ]
        calc z.regs acc * x.regs base + x.regs (src (m - 1 - k))
            < z.regs acc * x.regs base + x.regs base := Nat.add_lt_add_left hd_lt _
          _ = (z.regs acc + 1) * x.regs base := by ring
          _ ≤ (x.regs base) ^ k * x.regs base :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hacc_lt)
      have hfmul : Fits w (BinOp.mul.eval (z.regs acc) (z.regs base)) := by
        simp only [BinOp.eval, hzb]
        exact hfit.of_le (by omega)
      let z1 := z.set acc (BinOp.mul.eval (z.regs acc) (z.regs base))
      have hfadd : Fits w (BinOp.add.eval (z1.regs acc) (z1.regs (src (m - 1 - k)))) := by
        simp only [z1, Data.set_regs, Function.update_self, Function.update_of_ne hne_s,
          BinOp.eval, hzb, hzs]
        exact hfit.of_le (by omega)
      let y := z1.set acc (BinOp.add.eval (z1.regs acc) (z1.regs (src (m - 1 - k))))
      refine ⟨y, (hz.seq ((ExecWithin.bin hfmul).seq (ExecWithin.bin hfadd))).mono (by omega),
        hzmem, ?_, fun r hr ↦ ?_⟩
      · simp only [y, z1, Data.set_regs, Function.update_self, Function.update_of_ne hne_s,
          BinOp.eval, hzb, hzs, hzacc]
        have hlist : (List.ofFn fun i : Fin (k + 1) ↦ x.regs (src (m - (k + 1) + i.val))) =
            x.regs (src (m - 1 - k)) ::
              (List.ofFn fun i : Fin k ↦ x.regs (src (m - k + i.val))) := by
          rw [List.ofFn_succ]
          congr 1
          · exact congrArg (fun idx ↦ x.regs (src idx)) (by dsimp; omega)
          · refine List.ofFn_inj.mpr (funext fun i ↦ ?_)
            exact congrArg (fun idx ↦ x.regs (src idx)) (by dsimp; omega)
        rw [hlist, listBaseCode_cons]; ring
      · simp [y, z1, Function.update_of_ne hr, hzf r hr]
  obtain ⟨y, hy, hymem, hyacc, hyf⟩ := hrec m le_rfl
  refine ⟨y, hy, hymem, ?_, hyf⟩
  simpa [Nat.sub_self] using hyacc

/-- Structured Horner code computing
`listBaseCode (regs base) [regs (src 0), ..., regs (src (m-1))]` into `acc`. -/
@[expose] def hornerTupleCode {R : ℕ} (acc base : Fin R) (src : ℕ → Fin R) (m : ℕ) :
    Code .standard R :=
  Nat.rec (.op (.const acc 0))
    (fun j prev ↦ Code.seq prev
      (Code.seq (.op (.bin .mul acc acc base)) (.op (.bin .add acc acc (src (m - 1 - j)))))) m

/-- Decode `regs rem` in base `regs base` into `dst 0 .. dst (m - 1)`. -/
@[expose] def decodePrefixCode {R : ℕ} (rem base : Fin R) (dst : ℕ → Fin R) :
    ℕ → Code .standard R
  | 0 => .op (.copy rem rem)
  | m + 1 =>
    .seq (decodePrefixCode rem base dst m) <|
    .seq (.op (.bin .mod (dst m) rem base)) <|
    .op (.bin .div rem rem base)

/-- Execution certificate for `decodePrefixCode`. -/
theorem exec_decodePrefixCode {R w : ℕ} (rem base : Fin R) (dst : ℕ → Fin R) (m : ℕ)
    (x : Data R) (hrb : rem ≠ base) (hrd : ∀ i < m, rem ≠ dst i) (hbd : ∀ i < m, base ≠ dst i)
    (hdst_inj : ∀ i < m, ∀ j < m, dst i = dst j → i = j)
    (hB : 0 < x.regs base) (hfitR : Fits w (x.regs rem)) (hfitB : Fits w (x.regs base)) :
    ∃ y : Data R, ExecWithin w (decodePrefixCode rem base dst m) x y (2 * m + 1) ∧
      y.mem = x.mem ∧
      y.regs rem = x.regs rem / (x.regs base) ^ m ∧
      (∀ i : Fin m, y.regs (dst i.val) =
        (decodeBaseList (x.regs base) m (x.regs rem))[i.val]'(by simp)) ∧
      ∀ r : Fin R, r ≠ rem → (∀ i < m, r ≠ dst i) → y.regs r = x.regs r := by
  induction m with
  | zero =>
    refine ⟨x.set rem (x.regs rem), ExecWithin.copy, rfl, by simp, fun i ↦ Fin.elim0 i,
      fun r _ _ ↦ by by_cases hr : r = rem <;> simp [hr]⟩
  | succ m ih =>
    obtain ⟨z, hz, hzmem, hzrem, hzdst, hzf⟩ := ih (fun i hi ↦ hrd i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hbd i (Nat.lt_succ_of_lt hi))
      (fun i hi j hj ↦ hdst_inj i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj))
    have hzb : z.regs base = x.regs base :=
      hzf base hrb.symm fun i hi ↦ hbd i (Nat.lt_succ_of_lt hi)
    have hfmod : Fits w (BinOp.mod.eval (z.regs rem) (z.regs base)) := by
      simp only [BinOp.eval, hzb]
      exact hfitB.of_le (Nat.le_of_lt (Nat.mod_lt _ hB))
    let z1 := z.set (dst m) (BinOp.mod.eval (z.regs rem) (z.regs base))
    have hfdiv : Fits w (BinOp.div.eval (z1.regs rem) (z1.regs base)) := by
      simp only [z1, Data.set_regs, Function.update_of_ne (hrd m (Nat.lt_succ_self m)),
        Function.update_of_ne (hbd m (Nat.lt_succ_self m)), BinOp.eval, hzrem, hzb]
      exact hfitR.of_le ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _))
    let y := z1.set rem (BinOp.div.eval (z1.regs rem) (z1.regs base))
    have hdec_get : ∀ (k c : ℕ) (i : Fin k),
        (decodeBaseList (x.regs base) k c)[i.val]'(by simp) =
          (c / (x.regs base) ^ i.val) % x.regs base := by
      intro k
      induction k with
      | zero => intro _ i; exact Fin.elim0 i
      | succ k ihk =>
        intro c i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · simp
        · simp only [decodeBaseList_succ, Fin.val_succ, List.getElem_cons_succ,
            ihk (c / x.regs base) j, Nat.div_div_eq_div_mul, pow_succ']
    refine ⟨y, (hz.seq ((ExecWithin.bin hfmod).seq (ExecWithin.bin hfdiv))).mono (by omega),
      hzmem, ?_, fun i ↦ ?_, fun r hrr hr_dst ↦ ?_⟩
    · simp [y, z1, Function.update_of_ne (hrd m (Nat.lt_succ_self m)),
        Function.update_of_ne (hbd m (Nat.lt_succ_self m)), BinOp.eval, hzrem, hzb,
        Nat.div_div_eq_div_mul, pow_succ]
    · rw [hdec_get (m + 1) (x.regs rem) i]
      by_cases him : i.val = m
      · have hne_r : dst m ≠ rem := (hrd m (Nat.lt_succ_self m)).symm
        simp [him, y, z1, Function.update_of_ne hne_r, BinOp.eval, hzrem, hzb]
      · have hlt : i.val < m := by have := i.isLt; omega
        have hne_r : dst i.val ≠ rem := (hrd i.val i.isLt).symm
        have hne_dm : dst i.val ≠ dst m := fun hEq ↦
          him (hdst_inj i.val i.isLt m (Nat.lt_succ_self m) hEq)
        simp only [y, z1, Data.set_regs, Function.update_of_ne hne_r, Function.update_of_ne hne_dm]
        rw [hzdst ⟨i.val, hlt⟩, hdec_get m (x.regs rem) ⟨i.val, hlt⟩]
    · simp [y, z1, Function.update_of_ne hrr,
        Function.update_of_ne (hr_dst m (Nat.lt_succ_self m)),
        hzf r hrr fun i hi ↦ hr_dst i (Nat.lt_succ_of_lt hi)]

/-- Test strict monotonicity `regs (src 0) < regs (src 1) < ... < regs (src (m - 1))`, storing `1`
or `0` in `flag`. -/
@[expose] def checkStrictCode {R : ℕ} (flag : Fin R) (src : ℕ → Fin R) : ℕ → Code .standard R
  | 0 => .op (.const flag 1)
  | 1 => .op (.const flag 1)
  | m + 2 =>
    .seq (checkStrictCode flag src (m + 1)) <|
    .branch (.lt (src m) (src (m + 1))) (.op (.copy flag flag)) (.op (.const flag 0))

private lemma pairwise_lt_snoc_iff :
    ∀ (xs : List ℕ) (a b : ℕ),
      (xs ++ [a, b]).Pairwise (· < ·) ↔ (xs ++ [a]).Pairwise (· < ·) ∧ a < b := by
  intro xs a b
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.pairwise_cons, ih, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false]
    refine ⟨fun ⟨hx, hp, hab⟩ ↦ ⟨⟨fun y hy ↦ hx y (hy.elim Or.inl (Or.inr ∘ Or.inl)), hp⟩, hab⟩,
      fun ⟨⟨hx, hp⟩, hab⟩ ↦ ⟨fun y hy ↦ ?_, hp, hab⟩⟩
    rcases hy with hy | hEq | hEq
    · exact hx y (Or.inl hy)
    · rw [hEq]; exact hx a (Or.inr rfl)
    · rw [hEq]; exact lt_trans (hx a (Or.inr rfl)) hab

/-- Execution certificate for `checkStrictCode`. -/
theorem exec_checkStrictCode {R w : ℕ} (flag : Fin R) (src : ℕ → Fin R) :
    ∀ (m : ℕ) (x : Data R),
      (∀ i < m, flag ≠ src i) → Fits w 1 →
      ∃ y : Data R, ExecWithin w (checkStrictCode flag src m) x y (3 * m + 1) ∧
        y.mem = x.mem ∧
        y.regs flag =
          (if (List.ofFn fun i : Fin m ↦ x.regs (src i.val)).Pairwise (· < ·) then 1 else 0) ∧
        ∀ r : Fin R, r ≠ flag → y.regs r = x.regs r
  | 0, x, _, hf1 =>
    ⟨x.set flag 1, ExecWithin.const hf1, rfl, by simp,
      fun r hr ↦ by simp [Function.update_of_ne hr]⟩
  | 1, x, _, hf1 =>
    ⟨x.set flag 1, (ExecWithin.const hf1).mono (by decide), rfl, by simp,
      fun r hr ↦ by simp [Function.update_of_ne hr]⟩
  | m + 2, x, hfs, hf1 => by
    obtain ⟨z, ⟨nz, hnz, ez⟩, hzmem, hzflag, hzf⟩ :=
      exec_checkStrictCode flag src (m + 1) x (fun i hi ↦ hfs i (by omega)) hf1
    have hzm : z.regs (src m) = x.regs (src m) := hzf _ (hfs m (by omega)).symm
    have hzm1 : z.regs (src (m + 1)) = x.regs (src (m + 1)) := hzf _ (hfs (m + 1) (by omega)).symm
    have hpair_iff : (List.ofFn fun i : Fin (m + 2) ↦ x.regs (src i.val)).Pairwise (· < ·) ↔
        (List.ofFn fun i : Fin (m + 1) ↦ x.regs (src i.val)).Pairwise (· < ·) ∧
          x.regs (src m) < x.regs (src (m + 1)) := by
      have hsplit2 : (List.ofFn fun i : Fin (m + 2) ↦ x.regs (src i.val)) =
          (List.ofFn fun i : Fin m ↦ x.regs (src i.val)) ++
            [x.regs (src m), x.regs (src (m + 1))] := by
        rw [List.ofFn_succ', List.ofFn_succ', List.concat_eq_append, List.concat_eq_append,
          List.append_assoc]; rfl
      have hsplit1 : (List.ofFn fun i : Fin (m + 1) ↦ x.regs (src i.val)) =
          (List.ofFn fun i : Fin m ↦ x.regs (src i.val)) ++ [x.regs (src m)] := by
        rw [List.ofFn_succ', List.concat_eq_append]; rfl
      rw [hsplit2, hsplit1]
      exact pairwise_lt_snoc_iff _ _ _
    by_cases hlt : x.regs (src m) < x.regs (src (m + 1))
    · have hc : Cond.Holds (.lt (src m) (src (m + 1))) z := by simp [Cond.holds_lt, hzm, hzm1, hlt]
      let y := z.set flag (z.regs flag)
      refine ⟨y, ⟨nz + (1 + 1), by omega, ez.seq (.branch_pos hc Exec.copy)⟩, hzmem, ?_,
        fun r hr ↦ by simp [y, Function.update_of_ne hr, hzf r hr]⟩
      simp only [y, Data.set_regs, Function.update_self, hzflag]
      by_cases hp : (List.ofFn fun i : Fin (m + 1) ↦ x.regs (src i.val)).Pairwise (· < ·)
      · rw [ite_eq_left hp, ite_eq_left (hpair_iff.mpr ⟨hp, hlt⟩)]
      · rw [ite_eq_right hp, ite_eq_right (fun h ↦ hp (hpair_iff.mp h).1)]
    · have hc : ¬Cond.Holds (.lt (src m) (src (m + 1))) z := by
        simp [Cond.holds_lt, hzm, hzm1, hlt]
      let y := z.set flag 0
      refine ⟨y, ⟨nz + (1 + 2), by omega, ez.seq (.branch_neg hc (Exec.const (fits_zero w)))⟩,
        hzmem, ?_, fun r hr ↦ by simp [y, Function.update_of_ne hr, hzf r hr]⟩
      simp only [y, Data.set_regs, Function.update_self]
      rw [ite_eq_right (fun h ↦ hlt (hpair_iff.mp h).2)]

/-- Store `regs (src 0) .. regs (src (m - 1))` to `mem[outPtr .. outPtr + m - 1]`, advancing
`outPtr` by `m`. -/
@[expose] def storeTupleCode {R : ℕ} (outPtr one : Fin R) (src : ℕ → Fin R) :
    ℕ → Code .standard R
  | 0 => .op (.copy outPtr outPtr)
  | m + 1 =>
    .seq (storeTupleCode outPtr one src m) <|
    .seq (.op (.store outPtr (src m))) <|
    .op (.bin .add outPtr outPtr one)

/-- Execution certificate for `storeTupleCode`. -/
theorem exec_storeTupleCode {R w : ℕ} (outPtr one : Fin R) (src : ℕ → Fin R) (m : ℕ)
    (x : Data R) (hpo : outPtr ≠ one) (hps : ∀ i < m, outPtr ≠ src i)
    (hone : x.regs one = 1) (hfit : Fits w (x.regs outPtr + m)) :
    ∃ y : Data R, ExecWithin w (storeTupleCode outPtr one src m) x y (2 * m + 1) ∧
      y.regs outPtr = x.regs outPtr + m ∧
      (∀ i < m, y.mem (x.regs outPtr + i) = x.regs (src i)) ∧
      (∀ a, ¬(x.regs outPtr ≤ a ∧ a < x.regs outPtr + m) → y.mem a = x.mem a) ∧
      ∀ r : Fin R, r ≠ outPtr → y.regs r = x.regs r := by
  induction m with
  | zero =>
    refine ⟨x.set outPtr (x.regs outPtr), ExecWithin.copy, by simp,
      fun _ hi ↦ absurd hi (by omega), fun _ _ ↦ rfl,
      fun r _ ↦ by by_cases hp : r = outPtr <;> simp [hp]⟩
  | succ m ih =>
    obtain ⟨z, hz, hzptr, hzmem_in, hzmem_out, hzf⟩ :=
      ih (fun i hi ↦ hps i (Nat.lt_succ_of_lt hi)) (hfit.of_le (by omega))
    have hzone : z.regs one = 1 := (hzf one hpo.symm).trans hone
    have hzs : z.regs (src m) = x.regs (src m) := hzf _ (hps m (Nat.lt_succ_self m)).symm
    let z1 := z.write (z.regs outPtr) (z.regs (src m))
    have hfadd : Fits w (BinOp.add.eval (z1.regs outPtr) (z1.regs one)) := by
      simp only [z1, Data.write_regs, BinOp.eval, hzptr, hzone]
      exact hfit.of_le (by omega)
    let y := z1.set outPtr (BinOp.add.eval (z1.regs outPtr) (z1.regs one))
    have hstep_mem := prefix_write_step (d := x.regs outPtr) (j := m)
      (e := fun i ↦ x.regs (src i)) hzmem_in hzmem_out
      (show z1.mem = Function.update z.mem (x.regs outPtr + m) (x.regs (src m)) by
        simp [z1, Data.write_mem, hzptr, hzs])
    refine ⟨y, (hz.seq (ExecWithin.store.seq (ExecWithin.bin hfadd))).mono (by omega), ?_,
      hstep_mem.1, hstep_mem.2, fun r hr ↦ ?_⟩
    · simp [y, z1, BinOp.eval, hzptr, hzone]; omega
    · simp [y, z1, Function.update_of_ne hr, hzf r hr]


end Papers.arxiv_2505_17314

end
