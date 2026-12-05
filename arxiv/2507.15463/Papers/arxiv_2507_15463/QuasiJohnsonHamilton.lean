module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinhao Liu, Huazhong Lü, "Paired
   many-to-many 2-disjoint path cover of Johnson graphs", arXiv:2507.15463v1,
   https://arxiv.org/abs/2507.15463v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15463.Johnson
public import Papers.arxiv_2507_15463.QuasiJohnsonNeighbors

/-!
# Functoriality, Hamilton-Connectedness, and EP2C Extensions for Quasi-Johnson Graphs

This module formalizes functorial graph isomorphisms, Hamilton-connectedness, and the
local-to-global paired 2-disjoint path cover extension method (`EP2C`) for quasi-Johnson graphs
`quasiJohnsonGraph V A` in `arXiv:2507.15463v1` under standard Lean axioms:

1. **Functorial isomorphism of quasi-Johnson graphs**: any bijection `e : V ≃ W` induces a graph
   isomorphism `quasiJohnsonGraphIso e A : quasiJohnsonGraph V A ≃g quasiJohnsonGraph W A`
   respecting identity, symmetry, and composition.
2. **Hamiltonian walks with boundary-level edges**: for `3 ≤ Fintype.card V` and any nonempty
   `A ⊆ [1, Fintype.card V - 1]`, any two distinct vertices of `quasiJohnsonGraph V A` are joined by
   a Hamiltonian walk traversing at least one intra-level edge at `A.min'` and at least one
   intra-level edge at `A.max'` (`exists_isHamiltonian_hasStepIn_min_max_quasiJohnsonGraph`).
3. **Alspach's Hamilton-connectedness theorem for quasi-Johnson graphs**: `quasiJohnsonGraph V A` is
   Hamilton-connected for every nonempty `A ⊆ [1, Fintype.card V]` when `3 ≤ Fintype.card V`
   (`isHamiltonConnected_quasiJohnsonGraph_of_three_le`) and unconditionally across all finite
   ground types `V` (`isHamiltonConnected_quasiJohnsonGraph`), with `Fin n` specializations.
4. **Local-to-global `EP2C` extension combinators**: extending local paired 2-disjoint path covers
   downward below `lo` (`exists_isP2CPaths_extend_below_quasiJohnsonGraph`), upward above `hi`
   (`exists_isP2CPaths_extend_above_quasiJohnsonGraph`), and simultaneously across order intervals
   `A ∩ Finset.Icc lo hi` (`exists_isP2CPaths_ep2c_quasiJohnsonGraph`, together with strict-interval
   and single-level specializations) while preserving a boundary step at `A.max'`.

## Main declarations

- `Papers.arxiv_2507_15463.quasiJohnsonGraphIso`,
  `Papers.arxiv_2507_15463.quasiJohnsonGraphIso_apply_val`,
  `Papers.arxiv_2507_15463.quasiJohnsonGraphIso_symm_apply_val`,
  `Papers.arxiv_2507_15463.quasiJohnsonGraphIso_refl`,
  `Papers.arxiv_2507_15463.quasiJohnsonGraphIso_trans`
- `Papers.arxiv_2507_15463.exists_isHamiltonian_hasStepIn_min_max_quasiJohnsonGraph`
- `Papers.arxiv_2507_15463.isHamiltonConnected_quasiJohnsonGraph_of_three_le`,
  `Papers.arxiv_2507_15463.isHamiltonConnected_quasiJohnsonGraph`,
  `Papers.arxiv_2507_15463.isHamiltonConnected_quasiJohnsonGraph_fin_of_three_le`,
  `Papers.arxiv_2507_15463.isHamiltonConnected_quasiJohnsonGraph_fin`
- `Papers.arxiv_2507_15463.exists_isP2CPaths_extend_below_quasiJohnsonGraph`,
  `Papers.arxiv_2507_15463.exists_isP2CPaths_extend_above_quasiJohnsonGraph`,
  `Papers.arxiv_2507_15463.exists_isP2CPaths_ep2c_quasiJohnsonGraph`,
  `Papers.arxiv_2507_15463.exists_isP2CPaths_ep2c_lt_quasiJohnsonGraph`,
  `Papers.arxiv_2507_15463.exists_isP2CPaths_ep2c_level_quasiJohnsonGraph`

## Source correspondence

- Section 2, Lemma 2 (`arXiv:2507.15463v1`, citing Alspach 2013):
  `exists_isHamiltonian_hasStepIn_min_max_quasiJohnsonGraph`,
  `isHamiltonConnected_quasiJohnsonGraph_of_three_le`,
  `isHamiltonConnected_quasiJohnsonGraph`,
  `isHamiltonConnected_quasiJohnsonGraph_fin_of_three_le`,
  `isHamiltonConnected_quasiJohnsonGraph_fin`.
- Section 2, proof of Lemma 8 (`EP2C` expansion of local `P2C` paths, `arXiv:2507.15463v1`):
  `exists_isP2CPaths_extend_below_quasiJohnsonGraph`,
  `exists_isP2CPaths_extend_above_quasiJohnsonGraph`,
  `exists_isP2CPaths_ep2c_quasiJohnsonGraph`,
  `exists_isP2CPaths_ep2c_lt_quasiJohnsonGraph`,
  `exists_isP2CPaths_ep2c_level_quasiJohnsonGraph`.

## Formalization Notes

None in Lemma 2 or the `EP2C` extension procedure formalized in this module.
-/

@[expose] public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2507_15463

/-! ### 1. Functorial Graph Isomorphisms for Quasi-Johnson Graphs -/

section FunctorialIso

/-- Graph isomorphism `quasiJohnsonGraph V A ≃g quasiJohnsonGraph W A` induced by an equivalence of
ground types `e : V ≃ W`. -/
def quasiJohnsonGraphIso {V W : Type*} [DecidableEq V] [DecidableEq W] (e : V ≃ W)
    (A : Finset ℕ) : quasiJohnsonGraph V A ≃g quasiJohnsonGraph W A where
  toFun u := ⟨u.1.map e.toEmbedding, by simpa using u.2⟩
  invFun w := ⟨w.1.map e.symm.toEmbedding, by simpa using w.2⟩
  left_inv u := Subtype.ext (by ext x; simp)
  right_inv w := Subtype.ext (by ext y; simp)
  map_rel_iff' {u v} := by
    change (quasiJohnsonGraph W A).Adj ⟨u.1.map e.toEmbedding, _⟩ ⟨v.1.map e.toEmbedding, _⟩ ↔
      (quasiJohnsonGraph V A).Adj u v
    simp only [quasiJohnsonGraph_adj, ← Finset.map_inter, Finset.card_map, Finset.map_subset_map]

/-- Definitional unfolding of `quasiJohnsonGraphIso` on vertices. -/
theorem quasiJohnsonGraphIso_def {V W : Type*} [DecidableEq V] [DecidableEq W] (e : V ≃ W)
    (A : Finset ℕ) (u : QuasiJohnsonVertex V A) :
    quasiJohnsonGraphIso e A u =
      ⟨u.1.map e.toEmbedding, (quasiJohnsonGraphIso e A u).2⟩ :=
  rfl

/-- Underlying `Finset` of `quasiJohnsonGraphIso e A u`. -/
@[simp, grind =]
theorem quasiJohnsonGraphIso_apply_val {V W : Type*} [DecidableEq V] [DecidableEq W] (e : V ≃ W)
    (A : Finset ℕ) (u : QuasiJohnsonVertex V A) :
    (quasiJohnsonGraphIso e A u).1 = u.1.map e.toEmbedding :=
  rfl

/-- Underlying `Finset` of `(quasiJohnsonGraphIso e A).symm w`. -/
@[simp, grind =]
theorem quasiJohnsonGraphIso_symm_apply_val {V W : Type*} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (A : Finset ℕ) (w : QuasiJohnsonVertex W A) :
    ((quasiJohnsonGraphIso e A).symm w).1 = w.1.map e.symm.toEmbedding :=
  rfl

/-- Symmetry of `quasiJohnsonGraphIso` agrees with `e.symm`. -/
@[simp]
theorem quasiJohnsonGraphIso_symm {V W : Type*} [DecidableEq V] [DecidableEq W] (e : V ≃ W)
    (A : Finset ℕ) :
    (quasiJohnsonGraphIso e A).symm = quasiJohnsonGraphIso e.symm A :=
  rfl

/-- `quasiJohnsonGraphIso` maps `Equiv.refl V` to the identity graph isomorphism. -/
@[simp]
theorem quasiJohnsonGraphIso_refl (V : Type*) [DecidableEq V] (A : Finset ℕ) :
    quasiJohnsonGraphIso (Equiv.refl V) A = SimpleGraph.Iso.refl := by
  ext u x
  simp

/-- `quasiJohnsonGraphIso` respects composition of equivalences. -/
theorem quasiJohnsonGraphIso_trans {U V W : Type*} [DecidableEq U] [DecidableEq V] [DecidableEq W]
    (e₁ : U ≃ V) (e₂ : V ≃ W) (A : Finset ℕ) :
    quasiJohnsonGraphIso (e₁.trans e₂) A =
      (quasiJohnsonGraphIso e₁ A).trans (quasiJohnsonGraphIso e₂ A) := by
  ext u w
  simp only [quasiJohnsonGraphIso_apply_val, RelIso.trans_apply, Finset.mem_map,
    Equiv.coe_toEmbedding, Equiv.coe_trans, Function.comp_apply]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨e₁ a, ⟨a, ha, rfl⟩, h⟩, fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h⟩⟩

end FunctorialIso

/-! ### 2. Structural, Cardinality, and Splice-Step Helpers -/

section InternalHelpers

private def quasiJohnsonGraphCongrIso {V : Type*} [DecidableEq V] {A B : Finset ℕ} (h : A = B) :
    quasiJohnsonGraph V A ≃g quasiJohnsonGraph V B where
  toFun u := ⟨u.1, h ▸ u.2⟩
  invFun w := ⟨w.1, h.symm ▸ w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    subst h
    intro _ _
    rfl

private def quasiJohnsonGraphIsoJohnsonOfEqSingleton {V : Type*} [DecidableEq V] {A : Finset ℕ}
    {b : ℕ} (hA : A = {b}) :
    quasiJohnsonGraph V A ≃g SimpleGraph.johnsonGraph V b :=
  (quasiJohnsonGraphCongrIso hA).trans (quasiJohnsonGraphSingletonIso V b)

private lemma le_choose_of_pos_of_lt :
    ∀ {m r : ℕ}, 1 ≤ r → r < m → m ≤ m.choose r
  | _, 0, hr, _ => absurd hr (by omega)
  | m, 1, _, _ => by simp
  | 0, _ + 2, _, hrm => absurd hrm (by omega)
  | m + 1, r + 2, _, hrm => by
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hrm) with rfl | hlt
    · rw [Nat.choose_succ_self_right]
    · rw [Nat.choose_succ_succ]
      have h1 : 1 ≤ m.choose (r + 1) := Nat.choose_pos (by omega)
      have h2 : m ≤ m.choose ((r + 1).succ) := le_choose_of_pos_of_lt (by omega) hlt
      omega

private lemma card_quasiJohnsonVertex_ge_of_mem {V : Type*} [Fintype V] {A : Finset ℕ} {b : ℕ}
    (hb : b ∈ A) (hb_pos : 1 ≤ b) (hb_lt : b < Fintype.card V) :
    Fintype.card V ≤ Fintype.card (QuasiJohnsonVertex V A) := by
  rw [card_quasiJohnsonVertex]
  have h1 : Fintype.card V ≤ (Fintype.card V).choose b := le_choose_of_pos_of_lt hb_pos hb_lt
  have h2 : (Fintype.card V).choose b ≤ ∑ a ∈ A, (Fintype.card V).choose a :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hb
  exact le_trans h1 h2

private lemma two_le_length_of_isHamiltonian {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {x y : W} {p : H.Walk x y}
    (hp : p.IsHamiltonian) (hcard : 3 ≤ Fintype.card W) : 2 ≤ p.length := by
  have hsub : (Finset.univ : Finset W) ⊆ p.support.toFinset :=
    fun z _ ↦ List.mem_toFinset.mpr (hp.mem_support z)
  have h1 : Fintype.card W ≤ p.support.toFinset.card := Finset.card_le_card hsub
  have h2 : p.support.toFinset.card ≤ p.support.length := List.toFinset_card_le p.support
  rw [SimpleGraph.Walk.length_support] at h2
  omega

private lemma isHamiltonian_reverse {W : Type*} [DecidableEq W] {H : SimpleGraph W} {u v : W}
    {p : H.Walk u v} (hp : p.IsHamiltonian) : p.reverse.IsHamiltonian := by
  rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_forall_mem_support] at hp ⊢
  exact ⟨hp.1.reverse, fun w ↦ by simpa using hp.2 w⟩

private lemma hasStepIn_splice_middle {W : Type*} {H : SimpleGraph W} {S : Set W}
    {u a a' b' b v : W} (p₁ : H.Walk u a) (ha : H.Adj a a') (r : H.Walk a' b')
    (hb : H.Adj b' b) (p₂ : H.Walk b v) (hr : HasStepIn S r) :
    HasStepIn S (p₁.append (SimpleGraph.Walk.cons ha (r.append (SimpleGraph.Walk.cons hb p₂)))) :=
  ((hr.append_left (SimpleGraph.Walk.cons hb p₂)).cons_right ha).append_right p₁

private lemma hasStepIn_splice_outer {W : Type*} {H : SimpleGraph W} {S : Set W}
    {u a a' b' b v : W} (p₁ : H.Walk u a) (ha : H.Adj a a') (r : H.Walk a' b')
    (hb : H.Adj b' b) (p₂ : H.Walk b v) (hp : HasStepIn S p₁ ∨ HasStepIn S p₂) :
    HasStepIn S (p₁.append (SimpleGraph.Walk.cons ha (r.append (SimpleGraph.Walk.cons hb p₂)))) :=
  hp.elim (fun h ↦ h.append_left _)
    (fun h ↦ (((h.cons_right hb).append_right r).cons_right ha).append_right p₁)

private lemma exists_ne_of_three_le_card {W : Type*} [Fintype W]
    (hcard : 3 ≤ Fintype.card W) (u : W) : ∃ a : W, u ≠ a := by
  classical
  have hpos : 0 < ((Finset.univ : Finset W).erase u).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  exact ⟨a, (Finset.mem_erase.mp ha).1.symm⟩

private lemma nonempty_quasiJohnsonVertex {V : Type*} [Fintype V] {A : Finset ℕ}
    (hA_ne : A.Nonempty) (hA : ∀ a ∈ A, a ≤ Fintype.card V) :
    Nonempty (QuasiJohnsonVertex V A) := by
  obtain ⟨a, ha⟩ := hA_ne
  obtain ⟨s, -, hs⟩ := (Finset.univ : Finset V).exists_subset_card_eq (hA a ha)
  exact ⟨⟨s, hs.symm ▸ ha⟩⟩

end InternalHelpers

/-! ### 3. Strengthened Hamiltonian Paths with Boundary Steps in `min` and `max` Levels -/

section BoundaryStepHamiltonian

private lemma exists_isHamiltonian_hasStepIn_min_max_aux
    {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ) :
    ∀ (A : Finset ℕ),
      A.card = m → 3 ≤ Fintype.card V → (hA_ne : A.Nonempty) →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V - 1) →
      ∀ {u v : QuasiJohnsonVertex V A}, u ≠ v →
        ∃ p : (quasiJohnsonGraph V A).Walk u v,
          p.IsHamiltonian ∧
          HasStepIn {w | w.1.card = A.min' hA_ne} p ∧
          HasStepIn {w | w.1.card = A.max' hA_ne} p := by
  refine Nat.strongRecOn m fun m ih A hm hn hA_ne hA {u v} huv ↦ ?_
  by_cases hm1 : A.card ≤ 1
  · let b := A.min' hA_ne
    have hb_mem : b ∈ A := A.min'_mem hA_ne
    have hA_eq : A = {b} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hb_mem,
        fun a ha ↦ Finset.card_le_one.mp hm1 a ha b hb_mem⟩
    have hb_le : b ≤ Fintype.card V :=
      le_trans (hA b hb_mem).2 (Nat.sub_le (Fintype.card V) 1)
    let iso := quasiJohnsonGraphIsoJohnsonOfEqSingleton (V := V) hA_eq
    have hham : IsHamiltonConnected (quasiJohnsonGraph V A) :=
      (isHamiltonConnected_iff_of_iso iso.symm).mp (isHamiltonConnected_johnsonGraph hb_le)
    obtain ⟨p, hp⟩ := hham.exists_isHamiltonian huv
    have huniv : HasStepIn Set.univ p := hasStepIn_univ_of_ne huv p
    have hmax_eq : A.max' hA_ne = b :=
      Finset.card_le_one.mp hm1 (A.max' hA_ne) (A.max'_mem hA_ne) b hb_mem
    refine ⟨p, hp, huniv.mono_set fun w _ ↦ ?_, huniv.mono_set fun w _ ↦ ?_⟩
    · exact Finset.card_le_one.mp hm1 w.1.card w.2 b hb_mem
    · rw [Set.mem_ofPred_eq, hmax_eq]
      exact Finset.card_le_one.mp hm1 w.1.card w.2 b hb_mem
  · have hm2 : 2 ≤ A.card := by omega
    let b₁ := A.min' hA_ne
    have hb₁_mem : b₁ ∈ A := A.min'_mem hA_ne
    have hb₁_bounds : 1 ≤ b₁ ∧ b₁ ≤ Fintype.card V - 1 := hA b₁ hb₁_mem
    let A₁ := A.filter (· ≤ b₁)
    let A₂ := A.filter (b₁ < ·)
    have hA₁_eq : A₁ = {b₁} := by
      ext c
      simp only [A₁, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hc, hle⟩ ↦ le_antisymm hle (A.min'_le c hc), fun hc ↦ ⟨hc ▸ hb₁_mem, le_of_eq hc⟩⟩
    have hA₂_erase : A₂ = A.erase b₁ := by
      ext c
      simp only [A₂, Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun ⟨hc, hlt⟩ ↦ ⟨ne_of_gt hlt, hc⟩, fun ⟨hne, hc⟩ ↦ ⟨hc, ?_⟩⟩
      exact lt_of_le_of_ne (A.min'_le c hc) hne.symm
    have hA₂_card : A₂.card = A.card - 1 := by
      rw [hA₂_erase, Finset.card_erase_of_mem hb₁_mem]
    have hA₂_lt : A₂.card < m := by omega
    have hA₂_ne : A₂.Nonempty := Finset.card_pos.mp (by omega)
    have hA₂_bounds : ∀ a ∈ A₂, 1 ≤ a ∧ a ≤ Fintype.card V - 1 :=
      fun a ha ↦ hA a (Finset.filter_subset _ A ha)
    let b₂ := A₂.min' hA₂_ne
    let bₘ := A₂.max' hA₂_ne
    have hb₂_mem_A₂ : b₂ ∈ A₂ := A₂.min'_mem hA₂_ne
    have hb₁_lt_b₂ : b₁ < b₂ := (Finset.mem_filter.mp hb₂_mem_A₂).2
    have hcons : ConsecutiveIn A b₁ b₂ := by
      rw [consecutiveIn_iff]
      refine ⟨hb₁_mem, (Finset.mem_filter.mp hb₂_mem_A₂).1, hb₁_lt_b₂, fun c hc ⟨h1, h2⟩ ↦ ?_⟩
      have hc_A₂ : c ∈ A₂ := Finset.mem_filter.mpr ⟨hc, h1⟩
      exact absurd (lt_of_lt_of_le h2 (A₂.min'_le c hc_A₂)) (Nat.lt_irrefl c)
    have hbₘ_eq : bₘ = A.max' hA_ne := by
      apply le_antisymm
      · exact A.le_max' bₘ (Finset.filter_subset _ A (A₂.max'_mem hA₂_ne))
      · have hb₂_le_max : b₂ ≤ A.max' hA_ne :=
          A.le_max' b₂ (Finset.filter_subset _ A hb₂_mem_A₂)
        have hmax_A₂ : A.max' hA_ne ∈ A₂ :=
          Finset.mem_filter.mpr ⟨A.max'_mem hA_ne, lt_of_lt_of_le hb₁_lt_b₂ hb₂_le_max⟩
        exact A₂.le_max' (A.max' hA_ne) hmax_A₂
    let f₁ := (quasiJohnsonGraphLeEmb V A b₁).toHom
    let f₂ := (quasiJohnsonGraphGtEmb V A b₁).toHom
    have hf₁ : Function.Injective f₁ := (quasiJohnsonGraphLeEmb V A b₁).injective
    have hf₂ : Function.Injective f₂ := (quasiJohnsonGraphGtEmb V A b₁).injective
    have hdisj := disjoint_range_quasiJohnsonGraphLeEmb_gtEmb V A b₁
    have hcov := mem_range_quasiJohnsonGraphLeEmb_or_gtEmb V A b₁
    have hcard_A₁ : 3 ≤ Fintype.card (QuasiJohnsonVertex V A₁) :=
      le_trans hn (card_quasiJohnsonVertex_ge_of_mem (hA₁_eq ▸ Finset.mem_singleton_self b₁)
        hb₁_bounds.1 (by omega))
    have hG₁_ham : IsHamiltonConnected (quasiJohnsonGraph V A₁) := by
      let iso := quasiJohnsonGraphIsoJohnsonOfEqSingleton (V := V) hA₁_eq
      exact (isHamiltonConnected_iff_of_iso iso.symm).mp
        (isHamiltonConnected_johnsonGraph (by omega))
    have hf₁_card (x : QuasiJohnsonVertex V A₁) : (f₁ x).1.card = b₁ :=
      Finset.mem_singleton.mp (hA₁_eq ▸ x.2)
    have hstep_f₁ {x y : QuasiJohnsonVertex V A₁} {q : (quasiJohnsonGraph V A₁).Walk x y}
        (hq : HasStepIn Set.univ q) :
        HasStepIn {w | w.1.card = A.min' hA_ne} (q.map f₁) :=
      hq.map f₁ fun z _ ↦ hf₁_card z
    have hstep_f₂ (k : ℕ) {x y : QuasiJohnsonVertex V A₂}
        {q : (quasiJohnsonGraph V A₂).Walk x y} (hq : HasStepIn {z | z.1.card = k} q) :
        HasStepIn {w | w.1.card = k} (q.map f₂) :=
      hq.map f₂ fun z hz ↦ hz
    have hcross (u₁ : QuasiJohnsonVertex V A₁) (v₂ : QuasiJohnsonVertex V A₂) :
        ∃ p : (quasiJohnsonGraph V A).Walk (f₁ u₁) (f₂ v₂),
          p.IsHamiltonian ∧
          HasStepIn {w | w.1.card = A.min' hA_ne} p ∧
          HasStepIn {w | w.1.card = A.max' hA_ne} p := by
      obtain ⟨a₁, hu₁a₁⟩ := exists_ne_of_three_le_card hcard_A₁ u₁
      obtain ⟨a', ha'_card, ha'_ne, hadj⟩ :=
        exists_adj_quasiJohnsonGraph_succ_ne_of_three_le hn hcons (hA₂_bounds b₂ hb₂_mem_A₂).2
          (hf₁_card a₁) (f₂ v₂)
      let a₂ : QuasiJohnsonVertex V A₂ :=
        ⟨a'.1, Finset.mem_filter.mpr ⟨a'.2, ha'_card ▸ hb₁_lt_b₂⟩⟩
      have ha₂v₂ : a₂ ≠ v₂ := fun h ↦ ha'_ne (congrArg f₂ h)
      obtain ⟨p₁, hp₁⟩ := hG₁_ham.exists_isHamiltonian hu₁a₁
      obtain ⟨p₂, hp₂, -, hp₂_max⟩ := ih A₂.card hA₂_lt A₂ rfl hn hA₂_ne hA₂_bounds ha₂v₂
      have hadj' : (quasiJohnsonGraph V A).Adj (f₁ a₁) (f₂ a₂) := hadj
      refine ⟨(p₁.map f₁).append (SimpleGraph.Walk.cons hadj' (p₂.map f₂)),
        isHamiltonian_bridge f₁ f₂ hf₁ hf₂ hdisj hcov hp₁ hp₂ hadj',
        (hstep_f₁ (hasStepIn_univ_of_ne hu₁a₁ p₁)).append_left _, ?_⟩
      rw [← hbₘ_eq]
      exact ((hstep_f₂ bₘ hp₂_max).cons_right hadj').append_right (p₁.map f₁)
    rcases hcov u with ⟨u₁, rfl⟩ | ⟨u₂, rfl⟩ <;>
      rcases hcov v with ⟨v₁, rfl⟩ | ⟨v₂, rfl⟩
    · have hu₁v₁ : u₁ ≠ v₁ := fun h ↦ huv (congrArg f₁ h)
      obtain ⟨p, hp⟩ := hG₁_ham.exists_isHamiltonian hu₁v₁
      have hlen : 2 ≤ p.length := two_le_length_of_isHamiltonian hp hcard_A₁
      obtain ⟨a, b, hab, p₁, p₂, -, -, rfl⟩ := hasStepIn_univ_of_ne hu₁v₁ p
      have hp_rem := hasStepIn_left_or_right_of_split hp.isPath hlen
      obtain ⟨a', b', ha'_card, hb'_card, ha'b', ha, hb⟩ :=
        exists_adj_quasiJohnsonGraph_succ_pair_of_three_le hn hcons (hA₂_bounds b₂ hb₂_mem_A₂).2
          (hf₁_card a) (hf₁_card b)
      let a₂ : QuasiJohnsonVertex V A₂ :=
        ⟨a'.1, Finset.mem_filter.mpr ⟨a'.2, ha'_card ▸ hb₁_lt_b₂⟩⟩
      let b₂' : QuasiJohnsonVertex V A₂ :=
        ⟨b'.1, Finset.mem_filter.mpr ⟨b'.2, hb'_card ▸ hb₁_lt_b₂⟩⟩
      have ha₂b₂' : a₂ ≠ b₂' := fun h ↦ ha'b' (congrArg f₂ h)
      obtain ⟨r, hr, -, hr_max⟩ := ih A₂.card hA₂_lt A₂ rfl hn hA₂_ne hA₂_bounds ha₂b₂'
      have ha' : (quasiJohnsonGraph V A).Adj (f₁ a) (f₂ a₂) := ha
      have hb' : (quasiJohnsonGraph V A).Adj (f₂ b₂') (f₁ b) := hb.symm
      refine ⟨_, isHamiltonian_splice f₁ f₂ hf₁ hf₂ hdisj hcov hp hr ha' hb',
        hasStepIn_splice_outer (p₁.map f₁) ha' (r.map f₂) hb' (p₂.map f₁)
          (hp_rem.imp hstep_f₁ hstep_f₁), ?_⟩
      rw [← hbₘ_eq]
      exact hasStepIn_splice_middle (p₁.map f₁) ha' (r.map f₂) hb' (p₂.map f₁)
        (hstep_f₂ bₘ hr_max)
    · exact hcross u₁ v₂
    · obtain ⟨p, hp, hp_min, hp_max⟩ := hcross v₁ u₂
      exact ⟨p.reverse, isHamiltonian_reverse hp, hp_min.reverse, hp_max.reverse⟩
    · have hu₂v₂ : u₂ ≠ v₂ := fun h ↦ huv (congrArg f₂ h)
      obtain ⟨p, hp, hp_min, hp_max⟩ := ih A₂.card hA₂_lt A₂ rfl hn hA₂_ne hA₂_bounds hu₂v₂
      obtain ⟨c, d, hcd, p₁, p₂, hc_card, hd_card, rfl⟩ := hp_min
      have hp_rem : HasStepIn {z | z.1.card = bₘ} p₁ ∨ HasStepIn {z | z.1.card = bₘ} p₂ := by
        rcases eq_or_lt_of_le (A₂.min'_le bₘ (A₂.max'_mem hA₂_ne)) with h_eq | h_lt
        · have hcard_A₂ : 3 ≤ Fintype.card (QuasiJohnsonVertex V A₂) :=
            le_trans hn (card_quasiJohnsonVertex_ge_of_mem hb₂_mem_A₂
              (hA₂_bounds b₂ hb₂_mem_A₂).1 (by have := (hA₂_bounds b₂ hb₂_mem_A₂).2; omega))
          have hlen := two_le_length_of_isHamiltonian hp hcard_A₂
          have hall_bₘ (z : QuasiJohnsonVertex V A₂) : z.1.card = bₘ :=
            le_antisymm (A₂.le_max' z.1.card z.2) (h_eq ▸ A₂.min'_le z.1.card z.2)
          exact (hasStepIn_left_or_right_of_split hp.isPath hlen).imp
            (fun h ↦ h.mono_set fun z _ ↦ hall_bₘ z)
            (fun h ↦ h.mono_set fun z _ ↦ hall_bₘ z)
        · have hc_not : c ∉ ({z : QuasiJohnsonVertex V A₂ | z.1.card = bₘ}) := by
            change c.1.card ≠ bₘ
            rw [hc_card]
            exact ne_of_lt h_lt
          exact hp_max.of_append_cons_of_notMem hc_not
      have hA_le : ∀ a ∈ A, a ≤ Fintype.card V :=
        fun a ha ↦ le_trans (hA a ha).2 (Nat.sub_le (Fintype.card V) 1)
      have hfc_card : (f₂ c).1.card = b₂ := hc_card
      have hfd_card : (f₂ d).1.card = b₂ := hd_card
      obtain ⟨c', d', hc'_card, hd'_card, hc'd', hc, hd⟩ :=
        exists_adj_quasiJohnsonGraph_pred_pair_of_three_le hn hA_le hcons hb₁_bounds.1 hfc_card
          hfd_card
      let c₁ : QuasiJohnsonVertex V A₁ :=
        ⟨c'.1, Finset.mem_filter.mpr ⟨c'.2, le_of_eq hc'_card⟩⟩
      let d₁ : QuasiJohnsonVertex V A₁ :=
        ⟨d'.1, Finset.mem_filter.mpr ⟨d'.2, le_of_eq hd'_card⟩⟩
      have hc₁d₁ : c₁ ≠ d₁ := fun h ↦ hc'd' (congrArg f₁ h)
      obtain ⟨r, hr⟩ := hG₁_ham.exists_isHamiltonian hc₁d₁
      have hc' : (quasiJohnsonGraph V A).Adj (f₂ c) (f₁ c₁) := hc
      have hd' : (quasiJohnsonGraph V A).Adj (f₁ d₁) (f₂ d) := hd.symm
      refine ⟨_, isHamiltonian_splice f₂ f₁ hf₂ hf₁ hdisj.symm (fun w ↦ (hcov w).symm)
          hp hr hc' hd',
        hasStepIn_splice_middle (p₁.map f₂) hc' (r.map f₁) hd' (p₂.map f₂)
          (hstep_f₁ (hasStepIn_univ_of_ne hc₁d₁ r)), ?_⟩
      rw [← hbₘ_eq]
      exact hasStepIn_splice_outer (p₁.map f₂) hc' (r.map f₁) hd' (p₂.map f₂)
        (hp_rem.imp (hstep_f₂ bₘ) (hstep_f₂ bₘ))

/-- Strengthened Hamilton-connectedness for `quasiJohnsonGraph V A` when `3 ≤ Fintype.card V` and
every `a ∈ A` satisfies `1 ≤ a ≤ Fintype.card V - 1`: between any two distinct vertices `u ≠ v`,
there exists a Hamiltonian walk traversing at least one intra-level edge at `A.min'` and at least
one intra-level edge at `A.max'`. -/
theorem exists_isHamiltonian_hasStepIn_min_max_quasiJohnsonGraph
    {V : Type*} [Fintype V] [DecidableEq V] {A : Finset ℕ}
    (hn : 3 ≤ Fintype.card V) (hA_ne : A.Nonempty)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V - 1)
    {u v : QuasiJohnsonVertex V A} (huv : u ≠ v) :
    ∃ p : (quasiJohnsonGraph V A).Walk u v,
      p.IsHamiltonian ∧
      HasStepIn {w | w.1.card = A.min' hA_ne} p ∧
      HasStepIn {w | w.1.card = A.max' hA_ne} p :=
  exists_isHamiltonian_hasStepIn_min_max_aux A.card A rfl hn hA_ne hA huv

end BoundaryStepHamiltonian

/-! ### 4. Hamilton-Connectedness of Quasi-Johnson Graphs -/

section HamiltonConnected

/-- For `3 ≤ Fintype.card V` and any nonempty `A ⊆ [1, Fintype.card V]`, the quasi-Johnson graph
`quasiJohnsonGraph V A` is Hamilton-connected (Alspach, 2013). -/
theorem isHamiltonConnected_quasiJohnsonGraph_of_three_le
    {V : Type*} [Fintype V] [DecidableEq V] {A : Finset ℕ}
    (hn : 3 ≤ Fintype.card V) (hA_ne : A.Nonempty)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V) :
    IsHamiltonConnected (quasiJohnsonGraph V A) := by
  have hne : Nonempty (QuasiJohnsonVertex V A) :=
    nonempty_quasiJohnsonVertex hA_ne fun a ha ↦ (hA a ha).2
  refine isHamiltonConnected_iff.mpr ⟨hne, fun u v huv ↦ ?_⟩
  let n := Fintype.card V
  by_cases hn_mem : n ∈ A
  · let A₁ := A.filter (· ≤ n - 1)
    let A₂ := A.filter (n - 1 < ·)
    have hA₂_univ (z : QuasiJohnsonVertex V A₂) : z.1 = Finset.univ := by
      have hz := Finset.mem_filter.mp z.2
      have hle := (hA z.1.card hz.1).2
      exact Finset.eq_univ_of_card z.1 (by omega)
    have hA₂_sub : Subsingleton (QuasiJohnsonVertex V A₂) :=
      ⟨fun z₁ z₂ ↦ Subtype.ext ((hA₂_univ z₁).trans (hA₂_univ z₂).symm)⟩
    have hnil_ham (z : QuasiJohnsonVertex V A₂) :
        (SimpleGraph.Walk.nil : (quasiJohnsonGraph V A₂).Walk z z).IsHamiltonian := by
      rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_forall_mem_support]
      exact ⟨SimpleGraph.Walk.IsPath.nil, fun w ↦ by simp [Subsingleton.elim w z]⟩
    by_cases hA₁_ne : A₁.Nonempty
    · have hA₁_bounds : ∀ a ∈ A₁, 1 ≤ a ∧ a ≤ n - 1 := fun a ha ↦ by
        obtain ⟨haA, hale⟩ := Finset.mem_filter.mp ha
        exact ⟨(hA a haA).1, hale⟩
      let bₘ := A₁.max' hA₁_ne
      have hbₘ_mem_A₁ : bₘ ∈ A₁ := A₁.max'_mem hA₁_ne
      have hbₘ_bounds := hA₁_bounds bₘ hbₘ_mem_A₁
      have hcons : ConsecutiveIn A bₘ n := by
        rw [consecutiveIn_iff]
        refine ⟨(Finset.mem_filter.mp hbₘ_mem_A₁).1, hn_mem, by omega, fun d hd ⟨hd1, hd2⟩ ↦ ?_⟩
        have hd_A₁ : d ∈ A₁ := Finset.mem_filter.mpr ⟨hd, by omega⟩
        exact absurd (lt_of_le_of_lt (A₁.le_max' d hd_A₁) hd1) (Nat.lt_irrefl d)
      let f₁ := (quasiJohnsonGraphLeEmb V A (n - 1)).toHom
      let f₂ := (quasiJohnsonGraphGtEmb V A (n - 1)).toHom
      have hf₁ : Function.Injective f₁ := (quasiJohnsonGraphLeEmb V A (n - 1)).injective
      have hf₂ : Function.Injective f₂ := (quasiJohnsonGraphGtEmb V A (n - 1)).injective
      have hdisj := disjoint_range_quasiJohnsonGraphLeEmb_gtEmb V A (n - 1)
      have hcov := mem_range_quasiJohnsonGraphLeEmb_or_gtEmb V A (n - 1)
      let c₀ : QuasiJohnsonVertex V A₂ :=
        ⟨Finset.univ, Finset.mem_filter.mpr ⟨hn_mem, by rw [Finset.card_univ]; omega⟩⟩
      have hadj_top {x : QuasiJohnsonVertex V A₁} (hx : x.1.card = bₘ)
          (z : QuasiJohnsonVertex V A₂) :
          (quasiJohnsonGraph V A).Adj (f₁ x) (f₂ z) := by
        have hz_card : (f₂ z).1.card = n := by
          change z.1.card = n
          rw [hA₂_univ z, Finset.card_univ]
        have hcons' : ConsecutiveIn A (f₁ x).1.card (f₂ z).1.card := by
          rwa [show (f₁ x).1.card = bₘ from hx, hz_card]
        rw [quasiJohnsonGraph_adj_of_consecutiveIn hcons']
        change x.1 ⊆ z.1
        rw [hA₂_univ z]
        exact Finset.subset_univ x.1
      have hcross (u₁ : QuasiJohnsonVertex V A₁) (v₂ : QuasiJohnsonVertex V A₂) :
          ∃ p : (quasiJohnsonGraph V A).Walk (f₁ u₁) (f₂ v₂), p.IsHamiltonian := by
        have hcard_lvl : 3 ≤ Fintype.card {s : Finset V // s.card = bₘ} := by
          rw [SimpleGraph.card_finset_card_eq]
          exact le_trans hn (le_choose_of_pos_of_lt hbₘ_bounds.1 (by omega))
        obtain ⟨s₁, hs₁⟩ := Finset.card_pos.mp (by
          rw [Finset.card_univ]
          omega : 0 < (Finset.univ : Finset {s : Finset V // s.card = bₘ}).card)
        obtain ⟨s₂, hs₁₂⟩ := exists_ne_of_three_le_card hcard_lvl s₁
        let emb := quasiJohnsonLevelEmb V hbₘ_mem_A₁
        have ha₁_ex : ∃ a₁ : QuasiJohnsonVertex V A₁, u₁ ≠ a₁ ∧ a₁.1.card = bₘ := by
          by_cases hu : u₁ ≠ emb s₁
          · exact ⟨emb s₁, hu, s₁.2⟩
          · push Not at hu
            exact ⟨emb s₂, fun h ↦ hs₁₂ (emb.injective (hu.symm.trans h)), s₂.2⟩
        obtain ⟨a₁, hu₁a₁, ha₁_card⟩ := ha₁_ex
        obtain ⟨p₁, hp₁, -, -⟩ :=
          exists_isHamiltonian_hasStepIn_min_max_quasiJohnsonGraph hn hA₁_ne hA₁_bounds hu₁a₁
        exact ⟨_, isHamiltonian_bridge f₁ f₂ hf₁ hf₂ hdisj hcov hp₁ (hnil_ham v₂)
          (hadj_top ha₁_card v₂)⟩
      rcases hcov u with ⟨u₁, rfl⟩ | ⟨u₂, rfl⟩ <;>
        rcases hcov v with ⟨v₁, rfl⟩ | ⟨v₂, rfl⟩
      · have hu₁v₁ : u₁ ≠ v₁ := fun h ↦ huv (congrArg f₁ h)
        obtain ⟨p, hp, -, hp_max⟩ :=
          exists_isHamiltonian_hasStepIn_min_max_quasiJohnsonGraph hn hA₁_ne hA₁_bounds hu₁v₁
        obtain ⟨a, b, hab, p₁, p₂, ha_card, hb_card, rfl⟩ := hp_max
        exact ⟨_, isHamiltonian_splice f₁ f₂ hf₁ hf₂ hdisj hcov hp (hnil_ham c₀)
          (hadj_top ha_card c₀) (hadj_top hb_card c₀).symm⟩
      · exact hcross u₁ v₂
      · obtain ⟨p, hp⟩ := hcross v₁ u₂
        exact ⟨p.reverse, isHamiltonian_reverse hp⟩
      · exact (huv (congrArg f₂ (Subsingleton.elim u₂ v₂))).elim
    · have hu_univ : u.1 = Finset.univ := by
        have hnot : ¬ u.1.card ≤ n - 1 := fun hle ↦
          hA₁_ne ⟨u.1.card, Finset.mem_filter.mpr ⟨u.2, hle⟩⟩
        have hle := (hA u.1.card u.2).2
        exact Finset.eq_univ_of_card u.1 (by omega)
      have hv_univ : v.1 = Finset.univ := by
        have hnot : ¬ v.1.card ≤ n - 1 := fun hle ↦
          hA₁_ne ⟨v.1.card, Finset.mem_filter.mpr ⟨v.2, hle⟩⟩
        have hle := (hA v.1.card v.2).2
        exact Finset.eq_univ_of_card v.1 (by omega)
      exact (huv (Subtype.ext (hu_univ.trans hv_univ.symm))).elim
  · have hA' : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V - 1 := fun a ha ↦ by
      obtain ⟨h1, h2⟩ := hA a ha
      have hne_n : a ≠ n := fun h ↦ hn_mem (h ▸ ha)
      exact ⟨h1, by omega⟩
    obtain ⟨p, hp, -, -⟩ :=
      exists_isHamiltonian_hasStepIn_min_max_quasiJohnsonGraph hn hA_ne hA' huv
    exact ⟨p, hp⟩

private lemma quasiJohnsonGraph_eq_top_of_card_two {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset ℕ} (hcard : Fintype.card V = 2) (hA : A = {1, 2}) :
    quasiJohnsonGraph V A = ⊤ := by
  ext u v
  rw [SimpleGraph.top_adj]
  refine ⟨SimpleGraph.Adj.ne, fun huv ↦ ?_⟩
  have hu : u.1.card = 1 ∨ u.1.card = 2 := by simpa [hA] using u.2
  have hv : v.1.card = 1 ∨ v.1.card = 2 := by simpa [hA] using v.2
  have hcons : ConsecutiveIn A 1 2 := hA ▸ consecutiveIn_pair (by decide)
  rcases hu with hu1 | hu2 <;> rcases hv with hv1 | hv2
  · rw [quasiJohnsonGraph_adj_of_card_eq (hu1.trans hv1.symm), hu1]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hu1
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hv1
    have hxy : x ≠ y := fun h ↦ huv (Subtype.ext (by rw [hx, hy, h]))
    have hinter : u.1 ∩ v.1 = ∅ := by
      rw [hx, hy]
      exact Finset.singleton_inter_of_notMem (Finset.mem_singleton.not.mpr hxy)
    rw [hinter, Finset.card_empty]
  · have hv_univ : v.1 = Finset.univ := Finset.eq_univ_of_card v.1 (hv2.trans hcard.symm)
    have hcons' : ConsecutiveIn A u.1.card v.1.card := by rwa [hu1, hv2]
    exact (quasiJohnsonGraph_adj_of_consecutiveIn hcons').mpr (hv_univ ▸ Finset.subset_univ u.1)
  · have hu_univ : u.1 = Finset.univ := Finset.eq_univ_of_card u.1 (hu2.trans hcard.symm)
    have hcons' : ConsecutiveIn A v.1.card u.1.card := by rwa [hv1, hu2]
    exact ((quasiJohnsonGraph_adj_of_consecutiveIn hcons').mpr
      (hu_univ ▸ Finset.subset_univ v.1)).symm
  · have hu_univ : u.1 = Finset.univ := Finset.eq_univ_of_card u.1 (hu2.trans hcard.symm)
    have hv_univ : v.1 = Finset.univ := Finset.eq_univ_of_card v.1 (hv2.trans hcard.symm)
    exact (huv (Subtype.ext (hu_univ.trans hv_univ.symm))).elim

/-- Every finite quasi-Johnson graph `quasiJohnsonGraph V A` with nonempty `A ⊆ [1, Fintype.card V]`
is Hamilton-connected, across all ground-set cardinalities `Fintype.card V`. -/
theorem isHamiltonConnected_quasiJohnsonGraph
    {V : Type*} [Fintype V] [DecidableEq V] {A : Finset ℕ}
    (hA_ne : A.Nonempty) (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V) :
    IsHamiltonConnected (quasiJohnsonGraph V A) := by
  by_cases hn3 : 3 ≤ Fintype.card V
  · exact isHamiltonConnected_quasiJohnsonGraph_of_three_le hn3 hA_ne hA
  · obtain ⟨a₀, ha₀⟩ := hA_ne
    have h1_le_n : 1 ≤ Fintype.card V := le_trans (hA a₀ ha₀).1 (hA a₀ ha₀).2
    have hne : Nonempty (QuasiJohnsonVertex V A) :=
      nonempty_quasiJohnsonVertex ⟨a₀, ha₀⟩ fun a ha ↦ (hA a ha).2
    rcases (by omega : Fintype.card V = 1 ∨ Fintype.card V = 2) with hcard1 | hcard2
    · have : Subsingleton (QuasiJohnsonVertex V A) := ⟨fun u v ↦ Subtype.ext (by
        have hu := hA u.1.card u.2
        have hv := hA v.1.card v.2
        have hu_u := Finset.eq_univ_of_card u.1 (by omega)
        have hv_u := Finset.eq_univ_of_card v.1 (by omega)
        exact hu_u.trans hv_u.symm)⟩
      exact isHamiltonConnected_of_subsingleton _
    · by_cases hA_card1 : A.card ≤ 1
      · have hA_eq : A = {a₀} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨ha₀,
            fun a ha ↦ Finset.card_le_one.mp hA_card1 a ha a₀ ha₀⟩
        let iso := quasiJohnsonGraphIsoJohnsonOfEqSingleton (V := V) hA_eq
        exact (isHamiltonConnected_iff_of_iso iso.symm).mp
          (isHamiltonConnected_johnsonGraph (hA a₀ ha₀).2)
      · have hA_sub : A ⊆ {1, 2} := fun a ha ↦ by
          have hab := hA a ha
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        have hA_eq : A = {1, 2} :=
          Finset.eq_of_subset_of_card_le hA_sub (by
            have hc : ({1, 2} : Finset ℕ).card = 2 := by decide
            omega)
        rw [quasiJohnsonGraph_eq_top_of_card_two hcard2 hA_eq]
        exact isHamiltonConnected_top

/-- Specialization to `Fin n` (`3 ≤ n`): `quasiJohnsonGraph (Fin n) A` is Hamilton-connected for any
nonempty `A ⊆ [1, n]`. -/
theorem isHamiltonConnected_quasiJohnsonGraph_fin_of_three_le {n : ℕ} {A : Finset ℕ}
    (hn : 3 ≤ n) (hA_ne : A.Nonempty) (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n) :
    IsHamiltonConnected (quasiJohnsonGraph (Fin n) A) :=
  isHamiltonConnected_quasiJohnsonGraph_of_three_le ((Fintype.card_fin n).symm ▸ hn) hA_ne
    fun a ha ↦ (Fintype.card_fin n).symm ▸ hA a ha

/-- Specialization to `Fin n`: `quasiJohnsonGraph (Fin n) A` is Hamilton-connected for any nonempty
`A ⊆ [1, n]`. -/
theorem isHamiltonConnected_quasiJohnsonGraph_fin {n : ℕ} {A : Finset ℕ}
    (hA_ne : A.Nonempty) (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n) :
    IsHamiltonConnected (quasiJohnsonGraph (Fin n) A) :=
  isHamiltonConnected_quasiJohnsonGraph hA_ne fun a ha ↦ (Fintype.card_fin n).symm ▸ hA a ha

end HamiltonConnected

/-! ### 5. Local-to-Global `EP2C` Extension Combinators -/

section EP2CCombinators

/-- Downward `EP2C` extension combinator: extends `P2C` paths `(p, q)` on
`quasiJohnsonGraph V (A.filter (lo - 1 < ·))` across all levels below `lo` to `P2C` paths on
`quasiJohnsonGraph V A` by splicing a Hamiltonian walk on `A.filter (· ≤ lo - 1)` into a level-`lo`
step of `p`, while preserving a step at level `hi` (`lo ≤ hi`) on one of the two resulting walks. -/
theorem exists_isP2CPaths_extend_below_quasiJohnsonGraph
    {V : Type*} [Fintype V] [DecidableEq V] {A : Finset ℕ}
    (hn : 3 ≤ Fintype.card V)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V - 1)
    {lo hi : ℕ} (hlohi : lo ≤ hi)
    {u v x y : QuasiJohnsonVertex V (A.filter (lo - 1 < ·))}
    {p : (quasiJohnsonGraph V (A.filter (lo - 1 < ·))).Walk u v}
    {q : (quasiJohnsonGraph V (A.filter (lo - 1 < ·))).Walk x y}
    (hpq : IsP2CPaths p q)
    (hp_lo : HasStepIn {w | w.1.card = lo} p)
    (hhi_eq : lo = hi → HasStepIn {w | w.1.card = hi} q)
    (hhi_lt : lo < hi →
      HasStepIn {w | w.1.card = hi} p ∨ HasStepIn {w | w.1.card = hi} q) :
    ∃ (p' : (quasiJohnsonGraph V A).Walk
        (quasiJohnsonGraphGtEmb V A (lo - 1) u) (quasiJohnsonGraphGtEmb V A (lo - 1) v))
      (q' : (quasiJohnsonGraph V A).Walk
        (quasiJohnsonGraphGtEmb V A (lo - 1) x) (quasiJohnsonGraphGtEmb V A (lo - 1) y)),
      IsP2CPaths p' q' ∧
      (HasStepIn {w | w.1.card = hi} p' ∨ HasStepIn {w | w.1.card = hi} q') := by
  let A_low := A.filter (· ≤ lo - 1)
  let f_low := (quasiJohnsonGraphLeEmb V A (lo - 1)).toHom
  let f_up := (quasiJohnsonGraphGtEmb V A (lo - 1)).toHom
  have hf_low : Function.Injective f_low := (quasiJohnsonGraphLeEmb V A (lo - 1)).injective
  have hf_up : Function.Injective f_up := (quasiJohnsonGraphGtEmb V A (lo - 1)).injective
  have hdisj := disjoint_range_quasiJohnsonGraphLeEmb_gtEmb V A (lo - 1)
  have hcov := mem_range_quasiJohnsonGraphLeEmb_or_gtEmb V A (lo - 1)
  have hstep_up {z₁ z₂ : QuasiJohnsonVertex V (A.filter (lo - 1 < ·))}
      {r : (quasiJohnsonGraph V (A.filter (lo - 1 < ·))).Walk z₁ z₂}
      (hr : HasStepIn {w | w.1.card = hi} r) :
      HasStepIn {w | w.1.card = hi} (r.map f_up) :=
    hr.map f_up fun z hz ↦ hz
  by_cases hA_low_ne : A_low.Nonempty
  · obtain ⟨a, b, hab, p₁, p₂, ha_card, hb_card, rfl⟩ := hp_lo
    have hlo_mem : lo ∈ A := ha_card ▸ (Finset.mem_filter.mp a.2).1
    have hlo_pos : 1 ≤ lo := (hA lo hlo_mem).1
    let b_prev := A_low.max' hA_low_ne
    have hb_prev_mem : b_prev ∈ A_low := A_low.max'_mem hA_low_ne
    obtain ⟨hb_prev_A, hb_prev_le⟩ := Finset.mem_filter.mp hb_prev_mem
    have hcons : ConsecutiveIn A b_prev lo := by
      rw [consecutiveIn_iff]
      refine ⟨hb_prev_A, hlo_mem, by omega, fun c hc ⟨hc1, hc2⟩ ↦ ?_⟩
      have hc_low : c ∈ A_low := Finset.mem_filter.mpr ⟨hc, by omega⟩
      exact absurd (lt_of_le_of_lt (A_low.le_max' c hc_low) hc1) (Nat.lt_irrefl c)
    have hA_le : ∀ c ∈ A, c ≤ Fintype.card V :=
      fun c hc ↦ le_trans (hA c hc).2 (Nat.sub_le (Fintype.card V) 1)
    have hfa_card : (f_up a).1.card = lo := ha_card
    have hfb_card : (f_up b).1.card = lo := hb_card
    obtain ⟨a', b', ha'_card, hb'_card, ha'b', ha_adj, hb_adj⟩ :=
      exists_adj_quasiJohnsonGraph_pred_pair_of_three_le hn hA_le hcons (hA b_prev hb_prev_A).1
        hfa_card hfb_card
    let a_low : QuasiJohnsonVertex V A_low :=
      ⟨a'.1, Finset.mem_filter.mpr ⟨a'.2, ha'_card ▸ hb_prev_le⟩⟩
    let b_low : QuasiJohnsonVertex V A_low :=
      ⟨b'.1, Finset.mem_filter.mpr ⟨b'.2, hb'_card ▸ hb_prev_le⟩⟩
    have ha_low_ne : a_low ≠ b_low := fun h ↦ ha'b' (congrArg f_low h)
    have hA_low_bounds : ∀ c ∈ A_low, 1 ≤ c ∧ c ≤ Fintype.card V := fun c hc ↦ by
      have hcA := (Finset.mem_filter.mp hc).1
      exact ⟨(hA c hcA).1, hA_le c hcA⟩
    obtain ⟨r, hr⟩ :=
      (isHamiltonConnected_quasiJohnsonGraph_of_three_le hn hA_low_ne
        hA_low_bounds).exists_isHamiltonian ha_low_ne
    have ha' : (quasiJohnsonGraph V A).Adj (f_up a) (f_low a_low) := ha_adj
    have hb' : (quasiJohnsonGraph V A).Adj (f_low b_low) (f_up b) := hb_adj.symm
    refine ⟨_, _, isP2CPaths_splice_hamiltonian f_up f_low hf_up hf_low hdisj.symm
      (fun w ↦ (hcov w).symm) hpq hr ha' hb', ?_⟩
    rcases eq_or_lt_of_le hlohi with heq | hlt
    · exact Or.inr (hstep_up (hhi_eq heq))
    · rcases hhi_lt hlt with hp_hi | hq_hi
      · have ha_not : a ∉ ({w : QuasiJohnsonVertex V (A.filter (lo - 1 < ·)) | w.1.card = hi}) := by
          change a.1.card ≠ hi
          rw [ha_card]
          exact ne_of_lt hlt
        exact Or.inl (hasStepIn_splice_outer (p₁.map f_up) ha' (r.map f_low) hb' (p₂.map f_up)
          ((hp_hi.of_append_cons_of_notMem ha_not).imp hstep_up hstep_up))
      · exact Or.inr (hstep_up hq_hi)
  · have hf_up_bij : Function.Bijective f_up := ⟨hf_up, fun w ↦ by
      rcases hcov w with ⟨z_low, rfl⟩ | hz_up
      · exact (hA_low_ne ⟨z_low.1.card, z_low.2⟩).elim
      · exact hz_up⟩
    refine ⟨p.map f_up, q.map f_up, hpq.map f_up hf_up_bij, ?_⟩
    rcases eq_or_lt_of_le hlohi with heq | hlt
    · exact Or.inr (hstep_up (hhi_eq heq))
    · exact (hhi_lt hlt).imp hstep_up hstep_up

private lemma exists_isP2CPaths_extend_above_left
    {V : Type*} [Fintype V] [DecidableEq V] {A : Finset ℕ}
    (hn : 3 ≤ Fintype.card V) (hA_ne : A.Nonempty)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V - 1)
    {hi : ℕ}
    {u v x y : QuasiJohnsonVertex V (A.filter (· ≤ hi))}
    {p : (quasiJohnsonGraph V (A.filter (· ≤ hi))).Walk u v}
    {q : (quasiJohnsonGraph V (A.filter (· ≤ hi))).Walk x y}
    (hpq : IsP2CPaths p q)
    (hp_hi : HasStepIn {w | w.1.card = hi} p) :
    ∃ (p' : (quasiJohnsonGraph V A).Walk
        (quasiJohnsonGraphLeEmb V A hi u) (quasiJohnsonGraphLeEmb V A hi v))
      (q' : (quasiJohnsonGraph V A).Walk
        (quasiJohnsonGraphLeEmb V A hi x) (quasiJohnsonGraphLeEmb V A hi y)),
      IsP2CPaths p' q' ∧
      HasStepIn {w | w.1.card = A.max' hA_ne} p' := by
  obtain ⟨c, d, hcd, p₁, p₂, hc_card, hd_card, rfl⟩ := hp_hi
  have hhi_mem : hi ∈ A := hc_card ▸ (Finset.mem_filter.mp c.2).1
  let A_gt := A.filter (hi < ·)
  let f_le := (quasiJohnsonGraphLeEmb V A hi).toHom
  let f_gt := (quasiJohnsonGraphGtEmb V A hi).toHom
  have hf_le : Function.Injective f_le := (quasiJohnsonGraphLeEmb V A hi).injective
  have hf_gt : Function.Injective f_gt := (quasiJohnsonGraphGtEmb V A hi).injective
  have hdisj := disjoint_range_quasiJohnsonGraphLeEmb_gtEmb V A hi
  have hcov := mem_range_quasiJohnsonGraphLeEmb_or_gtEmb V A hi
  by_cases hA_gt_ne : A_gt.Nonempty
  · have hA_gt_bounds : ∀ a ∈ A_gt, 1 ≤ a ∧ a ≤ Fintype.card V - 1 :=
      fun a ha ↦ hA a (Finset.filter_subset _ A ha)
    let b_next := A_gt.min' hA_gt_ne
    let b_max := A_gt.max' hA_gt_ne
    have hb_next_mem : b_next ∈ A_gt := A_gt.min'_mem hA_gt_ne
    obtain ⟨hb_next_A, hhi_lt_next⟩ := Finset.mem_filter.mp hb_next_mem
    have hcons : ConsecutiveIn A hi b_next := by
      rw [consecutiveIn_iff]
      refine ⟨hhi_mem, hb_next_A, hhi_lt_next, fun z hz ⟨hz1, hz2⟩ ↦ ?_⟩
      have hz_gt : z ∈ A_gt := Finset.mem_filter.mpr ⟨hz, hz1⟩
      exact absurd (lt_of_lt_of_le hz2 (A_gt.min'_le z hz_gt)) (Nat.lt_irrefl z)
    have hb_max_eq : b_max = A.max' hA_ne := by
      apply le_antisymm
      · exact A.le_max' b_max (Finset.filter_subset _ A (A_gt.max'_mem hA_gt_ne))
      · have hnext_le_max : b_next ≤ A.max' hA_ne := A.le_max' b_next hb_next_A
        have hmax_gt : A.max' hA_ne ∈ A_gt :=
          Finset.mem_filter.mpr ⟨A.max'_mem hA_ne, lt_of_lt_of_le hhi_lt_next hnext_le_max⟩
        exact A_gt.le_max' (A.max' hA_ne) hmax_gt
    have hfc_card : (f_le c).1.card = hi := hc_card
    have hfd_card : (f_le d).1.card = hi := hd_card
    obtain ⟨c', d', hc'_card, hd'_card, hc'd', hc_adj, hd_adj⟩ :=
      exists_adj_quasiJohnsonGraph_succ_pair_of_three_le hn hcons (hA b_next hb_next_A).2
        hfc_card hfd_card
    let c_gt : QuasiJohnsonVertex V A_gt :=
      ⟨c'.1, Finset.mem_filter.mpr ⟨c'.2, hc'_card ▸ hhi_lt_next⟩⟩
    let d_gt : QuasiJohnsonVertex V A_gt :=
      ⟨d'.1, Finset.mem_filter.mpr ⟨d'.2, hd'_card ▸ hhi_lt_next⟩⟩
    have hc_gt_ne : c_gt ≠ d_gt := fun h ↦ hc'd' (congrArg f_gt h)
    obtain ⟨r, hr, -, hr_max⟩ :=
      exists_isHamiltonian_hasStepIn_min_max_quasiJohnsonGraph hn hA_gt_ne hA_gt_bounds hc_gt_ne
    have hc' : (quasiJohnsonGraph V A).Adj (f_le c) (f_gt c_gt) := hc_adj
    have hd' : (quasiJohnsonGraph V A).Adj (f_gt d_gt) (f_le d) := hd_adj.symm
    refine ⟨_, _, isP2CPaths_splice_hamiltonian f_le f_gt hf_le hf_gt hdisj hcov hpq hr hc' hd',
      ?_⟩
    rw [← hb_max_eq]
    exact hasStepIn_splice_middle (p₁.map f_le) hc' (r.map f_gt) hd' (p₂.map f_le)
      (hr_max.map f_gt fun z hz ↦ hz)
  · have hf_le_bij : Function.Bijective f_le := ⟨hf_le, fun w ↦ by
      rcases hcov w with hz_le | ⟨z_gt, rfl⟩
      · exact hz_le
      · exact (hA_gt_ne ⟨z_gt.1.card, z_gt.2⟩).elim⟩
    have hmax_eq : A.max' hA_ne = hi := by
      apply le_antisymm
      · have hnot : ¬ hi < A.max' hA_ne := fun hlt ↦
          hA_gt_ne ⟨A.max' hA_ne, Finset.mem_filter.mpr ⟨A.max'_mem hA_ne, hlt⟩⟩
        omega
      · exact A.le_max' hi hhi_mem
    have hp_step : HasStepIn {w | w.1.card = hi} (p₁.append (SimpleGraph.Walk.cons hcd p₂)) :=
      ⟨c, d, hcd, p₁, p₂, hc_card, hd_card, rfl⟩
    refine ⟨_, q.map f_le, hpq.map f_le hf_le_bij, ?_⟩
    rw [hmax_eq]
    exact hp_step.map f_le fun z hz ↦ hz

/-- Upward `EP2C` extension combinator: extends `P2C` paths `(p, q)` on
`quasiJohnsonGraph V (A.filter (· ≤ hi))` across all levels above `hi` to `P2C` paths on
`quasiJohnsonGraph V A` by splicing a Hamiltonian walk on `A.filter (hi < ·)` into a level-`hi`
step, while guaranteeing a boundary step at `A.max'` on one of the two resulting walks. -/
theorem exists_isP2CPaths_extend_above_quasiJohnsonGraph
    {V : Type*} [Fintype V] [DecidableEq V] {A : Finset ℕ}
    (hn : 3 ≤ Fintype.card V) (hA_ne : A.Nonempty)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V - 1)
    {hi : ℕ}
    {u v x y : QuasiJohnsonVertex V (A.filter (· ≤ hi))}
    {p : (quasiJohnsonGraph V (A.filter (· ≤ hi))).Walk u v}
    {q : (quasiJohnsonGraph V (A.filter (· ≤ hi))).Walk x y}
    (hpq : IsP2CPaths p q)
    (hhi_step : HasStepIn {w | w.1.card = hi} p ∨ HasStepIn {w | w.1.card = hi} q) :
    ∃ (p' : (quasiJohnsonGraph V A).Walk
        (quasiJohnsonGraphLeEmb V A hi u) (quasiJohnsonGraphLeEmb V A hi v))
      (q' : (quasiJohnsonGraph V A).Walk
        (quasiJohnsonGraphLeEmb V A hi x) (quasiJohnsonGraphLeEmb V A hi y)),
      IsP2CPaths p' q' ∧
      (HasStepIn {w | w.1.card = A.max' hA_ne} p' ∨
        HasStepIn {w | w.1.card = A.max' hA_ne} q') := by
  rcases hhi_step with hp_hi | hq_hi
  · obtain ⟨p', q', hpq', hp'_max⟩ :=
      exists_isP2CPaths_extend_above_left hn hA_ne hA hpq hp_hi
    exact ⟨p', q', hpq', Or.inl hp'_max⟩
  · obtain ⟨q', p', hqp', hq'_max⟩ :=
      exists_isP2CPaths_extend_above_left hn hA_ne hA hpq.swap hq_hi
    exact ⟨p', q', hqp'.swap, Or.inr hq'_max⟩

private lemma inter_Icc_eq_filter_le_filter_gt (A : Finset ℕ) {lo : ℕ} (hi : ℕ) (hlo : 1 ≤ lo) :
    A ∩ Finset.Icc lo hi = (A.filter (· ≤ hi)).filter (lo - 1 < ·) := by
  ext c
  simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_filter]
  exact ⟨fun ⟨hc, h1, h2⟩ ↦ ⟨⟨hc, h2⟩, by omega⟩, fun ⟨⟨hc, h2⟩, h1⟩ ↦ ⟨hc, by omega, h2⟩⟩

/-- Combined local-to-global `EP2C` extension combinator on `quasiJohnsonGraph V A`: extends local
`P2C` paths `(p, q)` on `quasiJohnsonGraph V (A ∩ Finset.Icc lo hi)` (`lo ≤ hi`) across both lower
levels (`< lo`) and upper levels (`> hi`), yielding global `P2C` paths on `quasiJohnsonGraph V A`
that also traverse at least one intra-level edge at `A.max'`. -/
theorem exists_isP2CPaths_ep2c_quasiJohnsonGraph
    {V : Type*} [Fintype V] [DecidableEq V] {A : Finset ℕ}
    (hn : 3 ≤ Fintype.card V) (hA_ne : A.Nonempty)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V - 1)
    {lo hi : ℕ} (hlohi : lo ≤ hi)
    {u v x y : QuasiJohnsonVertex V (A ∩ Finset.Icc lo hi)}
    {p : (quasiJohnsonGraph V (A ∩ Finset.Icc lo hi)).Walk u v}
    {q : (quasiJohnsonGraph V (A ∩ Finset.Icc lo hi)).Walk x y}
    (hpq : IsP2CPaths p q)
    (heq_steps : lo = hi →
      HasStepIn {w | w.1.card = lo} p ∧ HasStepIn {w | w.1.card = hi} q)
    (hlt_steps : lo < hi →
      (HasStepIn {w | w.1.card = lo} p ∨ HasStepIn {w | w.1.card = lo} q) ∧
        (HasStepIn {w | w.1.card = hi} p ∨ HasStepIn {w | w.1.card = hi} q)) :
    ∃ (p' : (quasiJohnsonGraph V A).Walk
        (quasiJohnsonGraphIccEmb V A lo hi u) (quasiJohnsonGraphIccEmb V A lo hi v))
      (q' : (quasiJohnsonGraph V A).Walk
        (quasiJohnsonGraphIccEmb V A lo hi x) (quasiJohnsonGraphIccEmb V A lo hi y)),
      IsP2CPaths p' q' ∧
      (HasStepIn {w | w.1.card = A.max' hA_ne} p' ∨
        HasStepIn {w | w.1.card = A.max' hA_ne} q') := by
  have hlo_step_any : HasStepIn {w | w.1.card = lo} p ∨ HasStepIn {w | w.1.card = lo} q := by
    rcases eq_or_lt_of_le hlohi with heq | hlt
    · exact Or.inl (heq_steps heq).1
    · exact (hlt_steps hlt).1
  have hlo_pos : 1 ≤ lo := by
    rcases hlo_step_any with ⟨a, _, _, _, _, ha, -, -⟩ | ⟨a, _, _, _, _, ha, -, -⟩ <;>
      exact (hA lo (ha ▸ (Finset.mem_inter.mp a.2).1)).1
  let A_le := A.filter (· ≤ hi)
  have hA_le_bounds : ∀ a ∈ A_le, 1 ≤ a ∧ a ≤ Fintype.card V - 1 :=
    fun a ha ↦ hA a (Finset.filter_subset _ A ha)
  let e_loc := quasiJohnsonGraphCongrIso (V := V) (inter_Icc_eq_filter_le_filter_gt A hi hlo_pos)
  let p₁ := p.map e_loc.toHom
  let q₁ := q.map e_loc.toHom
  have hpq₁ : IsP2CPaths p₁ q₁ := hpq.map e_loc.toHom e_loc.bijective
  have hstep_loc (k : ℕ) {z₁ z₂ : QuasiJohnsonVertex V (A ∩ Finset.Icc lo hi)}
      {r : (quasiJohnsonGraph V (A ∩ Finset.Icc lo hi)).Walk z₁ z₂}
      (hr : HasStepIn {w | w.1.card = k} r) :
      HasStepIn {w | w.1.card = k} (r.map e_loc.toHom) :=
    hr.map e_loc.toHom fun z hz ↦ hz
  have hmid :
      ∃ (p₂ : (quasiJohnsonGraph V A_le).Walk
          (quasiJohnsonGraphGtEmb V A_le (lo - 1) (e_loc u))
          (quasiJohnsonGraphGtEmb V A_le (lo - 1) (e_loc v)))
        (q₂ : (quasiJohnsonGraph V A_le).Walk
          (quasiJohnsonGraphGtEmb V A_le (lo - 1) (e_loc x))
          (quasiJohnsonGraphGtEmb V A_le (lo - 1) (e_loc y))),
        IsP2CPaths p₂ q₂ ∧
        (HasStepIn {w | w.1.card = hi} p₂ ∨ HasStepIn {w | w.1.card = hi} q₂) := by
    rcases eq_or_lt_of_le hlohi with heq | hlt
    · obtain ⟨hp_lo, hq_hi⟩ := heq_steps heq
      exact exists_isP2CPaths_extend_below_quasiJohnsonGraph hn hA_le_bounds hlohi hpq₁
        (hstep_loc lo hp_lo) (fun _ ↦ hstep_loc hi hq_hi)
        (fun hlt' ↦ absurd heq (ne_of_lt hlt'))
    · obtain ⟨hlo_or, hhi_or⟩ := hlt_steps hlt
      rcases hlo_or with hp_lo | hq_lo
      · exact exists_isP2CPaths_extend_below_quasiJohnsonGraph hn hA_le_bounds hlohi hpq₁
          (hstep_loc lo hp_lo) (fun heq' ↦ absurd heq' (ne_of_lt hlt))
          (fun _ ↦ hhi_or.imp (hstep_loc hi) (hstep_loc hi))
      · obtain ⟨q₂, p₂, hqp₂, hstep₂⟩ :=
          exists_isP2CPaths_extend_below_quasiJohnsonGraph hn hA_le_bounds hlohi hpq₁.swap
            (hstep_loc lo hq_lo) (fun heq' ↦ absurd heq' (ne_of_lt hlt))
            (fun _ ↦ hhi_or.symm.imp (hstep_loc hi) (hstep_loc hi))
        exact ⟨p₂, q₂, hqp₂.swap, hstep₂.symm⟩
  obtain ⟨p₂, q₂, hpq₂, hhi₂⟩ := hmid
  exact exists_isP2CPaths_extend_above_quasiJohnsonGraph hn hA_ne hA hpq₂ hhi₂

/-- Strict-interval specialization of `exists_isP2CPaths_ep2c_quasiJohnsonGraph` for `lo < hi`. -/
theorem exists_isP2CPaths_ep2c_lt_quasiJohnsonGraph
    {V : Type*} [Fintype V] [DecidableEq V] {A : Finset ℕ}
    (hn : 3 ≤ Fintype.card V) (hA_ne : A.Nonempty)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V - 1)
    {lo hi : ℕ} (hlohi : lo < hi)
    {u v x y : QuasiJohnsonVertex V (A ∩ Finset.Icc lo hi)}
    {p : (quasiJohnsonGraph V (A ∩ Finset.Icc lo hi)).Walk u v}
    {q : (quasiJohnsonGraph V (A ∩ Finset.Icc lo hi)).Walk x y}
    (hpq : IsP2CPaths p q)
    (hlo_step : HasStepIn {w | w.1.card = lo} p ∨ HasStepIn {w | w.1.card = lo} q)
    (hhi_step : HasStepIn {w | w.1.card = hi} p ∨ HasStepIn {w | w.1.card = hi} q) :
    ∃ (p' : (quasiJohnsonGraph V A).Walk
        (quasiJohnsonGraphIccEmb V A lo hi u) (quasiJohnsonGraphIccEmb V A lo hi v))
      (q' : (quasiJohnsonGraph V A).Walk
        (quasiJohnsonGraphIccEmb V A lo hi x) (quasiJohnsonGraphIccEmb V A lo hi y)),
      IsP2CPaths p' q' ∧
      (HasStepIn {w | w.1.card = A.max' hA_ne} p' ∨
        HasStepIn {w | w.1.card = A.max' hA_ne} q') :=
  exists_isP2CPaths_ep2c_quasiJohnsonGraph hn hA_ne hA (le_of_lt hlohi) hpq
    (fun heq ↦ absurd heq (ne_of_lt hlohi)) (fun _ ↦ ⟨hlo_step, hhi_step⟩)

/-- Single-level specialization of `exists_isP2CPaths_ep2c_quasiJohnsonGraph`: extends `P2C` paths
`(p, q)` between distinct terminal pairs `u ≠ v` and `x ≠ y` in a single Johnson level
`SimpleGraph.johnsonGraph V a` (`a ∈ A`) to `P2C` paths on `quasiJohnsonGraph V A` with a step at
`A.max'`. -/
theorem exists_isP2CPaths_ep2c_level_quasiJohnsonGraph
    {V : Type*} [Fintype V] [DecidableEq V] {A : Finset ℕ}
    (hn : 3 ≤ Fintype.card V) (hA_ne : A.Nonempty)
    (hA : ∀ b ∈ A, 1 ≤ b ∧ b ≤ Fintype.card V - 1)
    {a : ℕ} (ha : a ∈ A)
    {u v x y : {s : Finset V // s.card = a}} (huv : u ≠ v) (hxy : x ≠ y)
    {p : (SimpleGraph.johnsonGraph V a).Walk u v}
    {q : (SimpleGraph.johnsonGraph V a).Walk x y}
    (hpq : IsP2CPaths p q) :
    ∃ (p' : (quasiJohnsonGraph V A).Walk
        (quasiJohnsonLevelEmb V ha u) (quasiJohnsonLevelEmb V ha v))
      (q' : (quasiJohnsonGraph V A).Walk
        (quasiJohnsonLevelEmb V ha x) (quasiJohnsonLevelEmb V ha y)),
      IsP2CPaths p' q' ∧
      (HasStepIn {w | w.1.card = A.max' hA_ne} p' ∨
        HasStepIn {w | w.1.card = A.max' hA_ne} q') := by
  have hIcc : A ∩ Finset.Icc a a = {a} := by
    ext c
    simp only [Finset.mem_inter, Finset.Icc_self, Finset.mem_singleton]
    exact ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨hc ▸ ha, hc⟩⟩
  let iso := (quasiJohnsonGraphIsoJohnsonOfEqSingleton (V := V) hIcc).symm
  have hp_step : HasStepIn {w | w.1.card = a} (p.map iso.toHom) :=
    (hasStepIn_univ_of_ne huv p).map iso.toHom fun z _ ↦ z.2
  have hq_step : HasStepIn {w | w.1.card = a} (q.map iso.toHom) :=
    (hasStepIn_univ_of_ne hxy q).map iso.toHom fun z _ ↦ z.2
  exact exists_isP2CPaths_ep2c_quasiJohnsonGraph hn hA_ne hA le_rfl
    (hpq.map iso.toHom iso.bijective) (fun _ ↦ ⟨hp_step, hq_step⟩)
    (fun hlt ↦ absurd hlt (Nat.lt_irrefl a))

/-- Concrete intended-domain witness: the 3-level quasi-Johnson graph
`quasiJohnsonGraph (Fin 4) {1, 2, 3}` on 14 vertices is Hamilton-connected. -/
theorem isHamiltonConnected_quasiJohnsonGraph_fin_four_one_two_three :
    IsHamiltonConnected (quasiJohnsonGraph (Fin 4) {1, 2, 3}) :=
  isHamiltonConnected_quasiJohnsonGraph_fin_of_three_le (by decide) (by decide) (by decide)

end EP2CCombinators

end Papers.arxiv_2507_15463
