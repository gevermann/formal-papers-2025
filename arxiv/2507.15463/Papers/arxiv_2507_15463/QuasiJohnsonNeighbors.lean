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

public import Papers.arxiv_2507_15463.Defs

/-!
# Inter-Level Neighbor Existence in Quasi-Johnson Graphs

This module establishes the inter-level neighbor-existence theorems for quasi-Johnson graphs
`quasiJohnsonGraph V A` for the formalization of `arXiv:2507.15463v1` under standard Lean axioms:

1. **Three-vertex inter-level neighbor helpers (`3 ≤ Fintype.card V`)**: upward and downward
   inter-level neighbors avoiding a single prescribed vertex, and pairs of distinct inter-level
   neighbors for two vertices in the same level, used in the inductive proof that quasi-Johnson
   graphs are Hamilton-connected for `3 ≤ Fintype.card V`.
2. **Single-forbidden-vertex inter-level neighbors (`4 ≤ Fintype.card V`)**: every vertex in a
   non-maximal (resp. non-minimal) level of `quasiJohnsonGraph V A` has an adjacent vertex in the
   next higher (resp. next lower) level distinct from any prescribed vertex `s`, in both
   consecutive-cardinality and `quasiJohnsonLevel`-indexed forms together with `Fin n`
   specializations.
3. **Paired two-forbidden-vertex inter-level neighbors (`4 ≤ Fintype.card V`)**: any two distinct
   vertices in a common level admit distinct neighbors in the adjacent higher level (when all levels
   are strictly below `Fintype.card V - 1`) or adjacent lower level (when all levels are strictly
   above `1`), both avoiding any two prescribed vertices `s` and `t`, together with the two-level
   `{1, Fintype.card V - 1}` bidirectional case, unified boundary helpers, level-indexed
   formulations, and `Fin n` specializations.
4. **Sharpness and concrete intended-domain witnesses**: explicit counterexamples on `Fin 3` and
   `Fin 4` demonstrating the necessity of the cardinality and boundary bounds, alongside a concrete
   joint-satisfiability witness on `Fin 5`.

## Main declarations

- `Papers.arxiv_2507_15463.consecutiveIn_pair`
- `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_succ_ne_of_three_le`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_pred_ne_of_three_le`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_succ_pair_of_three_le`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_pred_pair_of_three_le`
- `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_succ_ne`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_pred_ne`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_level_succ_ne`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_level_pred_ne`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_fin_succ_ne`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_fin_pred_ne`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_fin_level_succ_ne`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_fin_level_pred_ne`
- `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_succ_ne_pair_of_lt`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_pred_ne_pair_of_one_lt`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_succ_ne_pair`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_pred_ne_pair`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_one_sub_one_ne_pair`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_sub_one_one_ne_pair`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_succ_one_ne_pair`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_pred_card_sub_one_ne_pair`
- `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_level_succ_ne_pair`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_level_pred_ne_pair`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_level_zero_one_ne_pair`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_level_one_zero_ne_pair`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_fin_succ_ne_pair`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_fin_pred_ne_pair`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_fin_one_sub_one_ne_pair`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_fin_sub_one_one_ne_pair`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_fin_pred_sub_one_ne_pair`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_fin_level_succ_ne_pair`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_fin_level_pred_ne_pair`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_fin_level_zero_one_ne_pair`,
  `Papers.arxiv_2507_15463.exists_adj_quasiJohnsonGraph_fin_level_one_zero_ne_pair`

## Source correspondence

- Section 2, Lemma 5 (i), (ii), and the $A = \{1, n - 1\}$ bidirectional special case (generalizing
  by allowing arbitrary $s, t$ without requiring $s \ne t$).
- Section 2, Lemma 6 (i) and (ii), together with `3 ≤ n` inter-level neighbor lemmas supporting
  Section 2, Lemma 2.

## Formalization Notes

None in Lemmas 5 and 6 formalized in this module.
-/

@[expose] public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2507_15463

/-! ### 1. Superset Constructions, Neighbor-Set Bounds, and Complement Duality -/

section InternalHelpers

/-- Any two strictly ordered natural numbers `p < q` are consecutive in the pair `{p, q}`. -/
theorem consecutiveIn_pair {p q : ℕ} (hpq : p < q) : ConsecutiveIn {p, q} p q := by
  rw [consecutiveIn_iff]
  refine ⟨Finset.mem_insert_self p {q},
    Finset.mem_insert_of_mem (Finset.mem_singleton_self q), hpq, fun c hc ⟨hpc, hcq⟩ ↦ ?_⟩
  rcases Finset.mem_insert.mp hc with hcp | hc'
  · exact Nat.lt_irrefl c (hcp ▸ hpc)
  · rw [Finset.mem_singleton.mp hc'] at hcq
    exact Nat.lt_irrefl q hcq

/-- Upward inter-level neighbor set of `u` at target cardinality `q` in `quasiJohnsonGraph V A`. -/
private def upwardNeighbors {V : Type*} [Fintype V] [DecidableEq V] (A : Finset ℕ) (q : ℕ)
    (u : QuasiJohnsonVertex V A) : Finset (QuasiJohnsonVertex V A) :=
  Finset.univ.filter fun w ↦ w.1.card = q ∧ (quasiJohnsonGraph V A).Adj u w

private lemma mem_upwardNeighbors {V : Type*} [Fintype V] [DecidableEq V] {A : Finset ℕ} {q : ℕ}
    {u w : QuasiJohnsonVertex V A} :
    w ∈ upwardNeighbors A q u ↔ w.1.card = q ∧ (quasiJohnsonGraph V A).Adj u w := by
  simp [upwardNeighbors]

private lemma mem_upwardNeighbors_iff_subset {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset ℕ} {p q : ℕ} (hpq : ConsecutiveIn A p q) {u w : QuasiJohnsonVertex V A}
    (hu : u.1.card = p) :
    w ∈ upwardNeighbors A q u ↔ w.1.card = q ∧ u.1 ⊆ w.1 := by
  rw [mem_upwardNeighbors]
  refine ⟨fun ⟨hw, hadj⟩ ↦ ⟨hw, ?_⟩, fun ⟨hw, hsub⟩ ↦ ⟨hw, ?_⟩⟩
  · have hcons : ConsecutiveIn A u.1.card w.1.card := by rwa [hu, hw]
    exact (quasiJohnsonGraph_adj_of_consecutiveIn hcons).mp hadj
  · have hcons : ConsecutiveIn A u.1.card w.1.card := by rwa [hu, hw]
    exact (quasiJohnsonGraph_adj_of_consecutiveIn hcons).mpr hsub

/-- Fixing a `(q - p - 1)`-element subset `T ⊆ u.1ᶜ` and varying a single additional element over
`u.1ᶜ \ T` produces `Fintype.card V + 1 - q` pairwise distinct `q`-element supersets of `u.1`. -/
private lemma card_upwardNeighbors_ge {V : Type*} [Fintype V] [DecidableEq V] {A : Finset ℕ}
    {p q : ℕ} (hpq : ConsecutiveIn A p q) (hq : q ≤ Fintype.card V)
    {u : QuasiJohnsonVertex V A} (hu : u.1.card = p) :
    Fintype.card V + 1 - q ≤ (upwardNeighbors A q u).card := by
  obtain ⟨_, hqA, hlt, _⟩ := consecutiveIn_iff.mp hpq
  have hu_compl : (u.1ᶜ).card = Fintype.card V - p := by
    rw [Finset.card_compl, hu]
  have hr_le : q - p - 1 ≤ (u.1ᶜ).card := by
    rw [hu_compl]
    omega
  obtain ⟨T, hT_sub, hT_card⟩ := (u.1ᶜ).exists_subset_card_eq hr_le
  let R : Finset V := u.1ᶜ \ T
  have hR_card : R.card = Fintype.card V + 1 - q := by
    have hsdiff := Finset.card_sdiff_add_card_eq_card hT_sub
    rw [hu_compl, hT_card] at hsdiff
    dsimp only [R]
    omega
  have hg_card {x : V} (hx : x ∈ R) : (u.1 ∪ insert x T).card = q := by
    obtain ⟨hx_compl, hx_not_T⟩ := Finset.mem_sdiff.mp hx
    have hx_not_u : x ∉ u.1 := Finset.mem_compl.mp hx_compl
    have hdisj_uT : Disjoint u.1 T :=
      Finset.disjoint_left.mpr fun z hzu hzT ↦ (Finset.mem_compl.mp (hT_sub hzT)) hzu
    have hdisj : Disjoint u.1 (insert x T) :=
      Finset.disjoint_insert_right.mpr ⟨hx_not_u, hdisj_uT⟩
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hx_not_T, hu, hT_card]
    omega
  let f : {x : V // x ∈ R} → QuasiJohnsonVertex V A :=
    fun x ↦ ⟨u.1 ∪ insert x.1 T, (hg_card x.2).symm ▸ hqA⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have hval : u.1 ∪ insert x.1 T = u.1 ∪ insert y.1 T := congrArg Subtype.val hxy
    have hx_mem : x.1 ∈ u.1 ∪ insert y.1 T :=
      hval ▸ Finset.mem_union_right u.1 (Finset.mem_insert_self x.1 T)
    obtain ⟨hx_compl, hx_not_T⟩ := Finset.mem_sdiff.mp x.2
    have hx_not_u : x.1 ∉ u.1 := Finset.mem_compl.mp hx_compl
    rcases Finset.mem_union.mp hx_mem with hxu | hx_ins
    · exact (hx_not_u hxu).elim
    · rcases Finset.mem_insert.mp hx_ins with hxy_eq | hxT
      · exact hxy_eq
      · exact (hx_not_T hxT).elim
  have hsub : R.attach.image f ⊆ upwardNeighbors A q u := by
    intro w hw
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hw
    exact (mem_upwardNeighbors_iff_subset hpq hu).mpr ⟨hg_card x.2, Finset.subset_union_left⟩
  calc
    Fintype.card V + 1 - q = R.card := hR_card.symm
    _ = R.attach.card := Finset.card_attach.symm
    _ = (R.attach.image f).card := (Finset.card_image_of_injective R.attach hf_inj).symm
    _ ≤ (upwardNeighbors A q u).card := Finset.card_le_card hsub

/-- Selecting an element of `S` distinct from a prescribed element `s` when `2 ≤ S.card`. -/
private lemma exists_mem_ne_of_two_le_card {α : Type*} {S : Finset α}
    (hS : 2 ≤ S.card) (s : α) : ∃ x ∈ S, x ≠ s := by
  classical
  have hpos : 0 < (S.erase s).card := by
    by_cases hs : s ∈ S
    · rw [Finset.card_erase_of_mem hs]
      omega
    · rw [Finset.erase_eq_of_notMem hs]
      omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
  exact ⟨x, hmem, hne⟩

private lemma card_sub_two_le_card_erase_two {α : Type*} [DecidableEq α] (S : Finset α)
    (s t : α) : S.card - 2 ≤ ((S.erase s).erase t).card := by
  have h₁ : S.card - 1 ≤ (S.erase s).card := by
    by_cases hs : s ∈ S
    · rw [Finset.card_erase_of_mem hs]
    · rw [Finset.erase_eq_of_notMem hs]
      omega
  have h₂ : (S.erase s).card - 1 ≤ ((S.erase s).erase t).card := by
    by_cases ht : t ∈ S.erase s
    · rw [Finset.card_erase_of_mem ht]
    · rw [Finset.erase_eq_of_notMem ht]
      omega
  omega

/-- Distinct representatives in `S₁ \ {s, t}` and `S₂ \ {s, t}` when `3 ≤ S₁.card`,
`3 ≤ S₂.card`, and `4 ≤ (S₁ ∪ S₂).card`. -/
private lemma exists_ne_mem_erase_two_of_card {α : Type*} [DecidableEq α] {S₁ S₂ : Finset α}
    (h₁ : 3 ≤ S₁.card) (h₂ : 3 ≤ S₂.card) (h₁₂ : 4 ≤ (S₁ ∪ S₂).card) (s t : α) :
    ∃ x ∈ S₁, ∃ y ∈ S₂, x ≠ s ∧ x ≠ t ∧ y ≠ s ∧ y ≠ t ∧ x ≠ y := by
  have hT₁ : 1 ≤ ((S₁.erase s).erase t).card := by
    have h := card_sub_two_le_card_erase_two S₁ s t
    omega
  have hT₂ : 1 ≤ ((S₂.erase s).erase t).card := by
    have h := card_sub_two_le_card_erase_two S₂ s t
    omega
  have hunion_eq :
      (S₁.erase s).erase t ∪ (S₂.erase s).erase t = ((S₁ ∪ S₂).erase s).erase t := by
    ext z
    simp [and_or_left]
  have hT₁₂ : 2 ≤ ((S₁.erase s).erase t ∪ (S₂.erase s).erase t).card := by
    rw [hunion_eq]
    have h := card_sub_two_le_card_erase_two (S₁ ∪ S₂) s t
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_ne_mem_of_card hT₁ hT₂ hT₁₂
  obtain ⟨hxt, hxs_mem⟩ := Finset.mem_erase.mp hx
  obtain ⟨hxs, hxS₁⟩ := Finset.mem_erase.mp hxs_mem
  obtain ⟨hyt, hys_mem⟩ := Finset.mem_erase.mp hy
  obtain ⟨hys, hyS₂⟩ := Finset.mem_erase.mp hys_mem
  exact ⟨x, hxS₁, y, hyS₂, hxs, hxt, hys, hyt, hxy⟩

/-- Reversing consecutive cardinalities under `a ↦ n - a` when every element of `A` is `≤ n`. -/
private lemma consecutiveIn_image_sub_of_consecutiveIn {n : ℕ} {A : Finset ℕ}
    (hA : ∀ a ∈ A, a ≤ n) {p q : ℕ} (hpq : ConsecutiveIn A p q) :
    ConsecutiveIn (A.image (n - ·)) (n - q) (n - p) := by
  obtain ⟨hp, hq, hlt, hmid⟩ := consecutiveIn_iff.mp hpq
  have hp_le := hA p hp
  have hq_le := hA q hq
  rw [consecutiveIn_iff]
  refine ⟨Finset.mem_image.mpr ⟨q, hq, rfl⟩, Finset.mem_image.mpr ⟨p, hp, rfl⟩, by omega, ?_⟩
  intro d hd ⟨hd₁, hd₂⟩
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
  have hc_le := hA c hc
  exact hmid c hc ⟨by omega, by omega⟩

private lemma card_quasiJohnsonGraphComplIso {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset ℕ} (hA : ∀ a ∈ A, a ≤ Fintype.card V) (u : QuasiJohnsonVertex V A) :
    (quasiJohnsonGraphComplIso hA u).1.card = Fintype.card V - u.1.card := by
  rw [quasiJohnsonGraphComplIso_apply_val, Finset.card_compl]

private lemma card_symm_quasiJohnsonGraphComplIso {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset ℕ} (hA : ∀ a ∈ A, a ≤ Fintype.card V)
    (w : QuasiJohnsonVertex V (A.image (Fintype.card V - ·))) {k : ℕ} (hk : k ≤ Fintype.card V)
    (hw : w.1.card = Fintype.card V - k) :
    ((quasiJohnsonGraphComplIso hA).symm w).1.card = k := by
  rw [quasiJohnsonGraphComplIso_symm_apply_val, Finset.card_compl, hw]
  omega

end InternalHelpers

/-! ### 2. Three-Vertex Inter-Level Neighbor Helpers (`3 ≤ Fintype.card V`) -/

section ThreeVertexHelpers

/-- When `3 ≤ Fintype.card V`, `ConsecutiveIn A p q`, and `q ≤ Fintype.card V - 1`, every vertex `u`
of cardinality `p` in `quasiJohnsonGraph V A` has an adjacent vertex `u'` of cardinality `q`
distinct from any prescribed vertex `s`. -/
theorem exists_adj_quasiJohnsonGraph_succ_ne_of_three_le {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset ℕ} (hn : 3 ≤ Fintype.card V) {p q : ℕ} (hpq : ConsecutiveIn A p q)
    (hq : q ≤ Fintype.card V - 1) {u : QuasiJohnsonVertex V A} (hu : u.1.card = p)
    (s : QuasiJohnsonVertex V A) :
    ∃ u' : QuasiJohnsonVertex V A,
      u'.1.card = q ∧ u' ≠ s ∧ (quasiJohnsonGraph V A).Adj u u' := by
  have hq_lt : q + 1 ≤ Fintype.card V :=
    (Nat.le_sub_iff_add_le (Nat.le_trans (by decide : 1 ≤ 3) hn)).mp hq
  have hcard : 2 ≤ (upwardNeighbors A q u).card := by
    have h := card_upwardNeighbors_ge hpq (Nat.le_of_succ_le hq_lt) hu
    omega
  obtain ⟨u', hu'_mem, hu'_ne⟩ := exists_mem_ne_of_two_le_card hcard s
  obtain ⟨hu'_card, hadj⟩ := mem_upwardNeighbors.mp hu'_mem
  exact ⟨u', hu'_card, hu'_ne, hadj⟩

/-- Dual downward neighbor helper for `3 ≤ Fintype.card V`: when every `a ∈ A` satisfies
`a ≤ Fintype.card V`, `ConsecutiveIn A p q`, and `1 ≤ p`, every vertex `u` of cardinality `q` in
`quasiJohnsonGraph V A` has an adjacent vertex `u'` of cardinality `p` distinct from `s`. -/
theorem exists_adj_quasiJohnsonGraph_pred_ne_of_three_le {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset ℕ} (hn : 3 ≤ Fintype.card V) (hA : ∀ a ∈ A, a ≤ Fintype.card V) {p q : ℕ}
    (hpq : ConsecutiveIn A p q) (hp : 1 ≤ p) {u : QuasiJohnsonVertex V A} (hu : u.1.card = q)
    (s : QuasiJohnsonVertex V A) :
    ∃ u' : QuasiJohnsonVertex V A,
      u'.1.card = p ∧ u' ≠ s ∧ (quasiJohnsonGraph V A).Adj u u' := by
  let e := quasiJohnsonGraphComplIso hA
  have hpq' := consecutiveIn_image_sub_of_consecutiveIn hA hpq
  have hp_bound : Fintype.card V - p ≤ Fintype.card V - 1 :=
    Nat.sub_le_sub_left hp (Fintype.card V)
  have hu' : (e u).1.card = Fintype.card V - q := by
    rw [card_quasiJohnsonGraphComplIso, hu]
  obtain ⟨w, hw_card, hw_ne, hadj⟩ :=
    exists_adj_quasiJohnsonGraph_succ_ne_of_three_le hn hpq' hp_bound hu' (e s)
  refine ⟨e.symm w,
    card_symm_quasiJohnsonGraphComplIso hA w (hA p (consecutiveIn_iff.mp hpq).1) hw_card,
    fun h ↦ hw_ne (by simpa [e] using congrArg e h), ?_⟩
  exact (e.map_rel_iff.mp (by simpa [e] using hadj))

/-- When `3 ≤ Fintype.card V`, `ConsecutiveIn A p q`, and `q ≤ Fintype.card V - 1`, any two vertices
`u` and `v` of cardinality `p` in `quasiJohnsonGraph V A` admit distinct neighbors `u' ≠ v'` of
cardinality `q`. -/
theorem exists_adj_quasiJohnsonGraph_succ_pair_of_three_le {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset ℕ} (hn : 3 ≤ Fintype.card V) {p q : ℕ} (hpq : ConsecutiveIn A p q)
    (hq : q ≤ Fintype.card V - 1) {u v : QuasiJohnsonVertex V A} (hu : u.1.card = p)
    (hv : v.1.card = p) :
    ∃ u' v' : QuasiJohnsonVertex V A,
      u'.1.card = q ∧ v'.1.card = q ∧ u' ≠ v' ∧
        (quasiJohnsonGraph V A).Adj u u' ∧ (quasiJohnsonGraph V A).Adj v v' := by
  have hq_lt : q + 1 ≤ Fintype.card V :=
    (Nat.le_sub_iff_add_le (Nat.le_trans (by decide : 1 ≤ 3) hn)).mp hq
  have hNu : 2 ≤ (upwardNeighbors A q u).card := by
    have h := card_upwardNeighbors_ge hpq (Nat.le_of_succ_le hq_lt) hu
    omega
  have hNv : 2 ≤ (upwardNeighbors A q v).card := by
    have h := card_upwardNeighbors_ge hpq (Nat.le_of_succ_le hq_lt) hv
    omega
  have hunion : 2 ≤ (upwardNeighbors A q u ∪ upwardNeighbors A q v).card :=
    Nat.le_trans hNu (Finset.card_le_card Finset.subset_union_left)
  obtain ⟨u', hu'_mem, v', hv'_mem, huv'⟩ :=
    exists_ne_mem_of_card (Nat.le_of_succ_le hNu) (Nat.le_of_succ_le hNv) hunion
  obtain ⟨hu'_card, hadj_u⟩ := mem_upwardNeighbors.mp hu'_mem
  obtain ⟨hv'_card, hadj_v⟩ := mem_upwardNeighbors.mp hv'_mem
  exact ⟨u', v', hu'_card, hv'_card, huv', hadj_u, hadj_v⟩

/-- Dual downward distinct-neighbor pair helper for `3 ≤ Fintype.card V`: when every `a ∈ A`
satisfies `a ≤ Fintype.card V`, `ConsecutiveIn A p q`, and `1 ≤ p`, any two vertices `u` and `v` of
cardinality `q` admit distinct neighbors `u' ≠ v'` of cardinality `p`. -/
theorem exists_adj_quasiJohnsonGraph_pred_pair_of_three_le {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset ℕ} (hn : 3 ≤ Fintype.card V) (hA : ∀ a ∈ A, a ≤ Fintype.card V) {p q : ℕ}
    (hpq : ConsecutiveIn A p q) (hp : 1 ≤ p) {u v : QuasiJohnsonVertex V A} (hu : u.1.card = q)
    (hv : v.1.card = q) :
    ∃ u' v' : QuasiJohnsonVertex V A,
      u'.1.card = p ∧ v'.1.card = p ∧ u' ≠ v' ∧
        (quasiJohnsonGraph V A).Adj u u' ∧ (quasiJohnsonGraph V A).Adj v v' := by
  let e := quasiJohnsonGraphComplIso hA
  have hpq' := consecutiveIn_image_sub_of_consecutiveIn hA hpq
  have hp_bound : Fintype.card V - p ≤ Fintype.card V - 1 :=
    Nat.sub_le_sub_left hp (Fintype.card V)
  have hu' : (e u).1.card = Fintype.card V - q := by
    rw [card_quasiJohnsonGraphComplIso, hu]
  have hv' : (e v).1.card = Fintype.card V - q := by
    rw [card_quasiJohnsonGraphComplIso, hv]
  obtain ⟨w₁, w₂, hw₁, hw₂, hw₁₂, hadj₁, hadj₂⟩ :=
    exists_adj_quasiJohnsonGraph_succ_pair_of_three_le hn hpq' hp_bound hu' hv'
  have hp_le : p ≤ Fintype.card V := hA p (consecutiveIn_iff.mp hpq).1
  refine ⟨e.symm w₁, e.symm w₂,
    card_symm_quasiJohnsonGraphComplIso hA w₁ hp_le hw₁,
    card_symm_quasiJohnsonGraphComplIso hA w₂ hp_le hw₂,
    e.symm.injective.ne hw₁₂,
    e.map_rel_iff.mp (by simpa [e] using hadj₁),
    e.map_rel_iff.mp (by simpa [e] using hadj₂)⟩

end ThreeVertexHelpers

/-! ### 3. Single-Forbidden-Vertex Inter-Level Neighbors (`4 ≤ Fintype.card V`) -/

section SingleForbiddenNeighbor

/-- For `4 ≤ Fintype.card V` and `A ⊆ [1, Fintype.card V - 1]`, any vertex `u` at cardinality `p`
with `ConsecutiveIn A p q` has a neighbor `u'` at cardinality `q` distinct from `s`. -/
theorem exists_adj_quasiJohnsonGraph_succ_ne {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset ℕ} (hn : 4 ≤ Fintype.card V)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V - 1) {p q : ℕ} (hpq : ConsecutiveIn A p q)
    {u : QuasiJohnsonVertex V A} (hu : u.1.card = p) (s : QuasiJohnsonVertex V A) :
    ∃ u' : QuasiJohnsonVertex V A,
      u'.1.card = q ∧ u' ≠ s ∧ (quasiJohnsonGraph V A).Adj u u' :=
  exists_adj_quasiJohnsonGraph_succ_ne_of_three_le (Nat.le_of_succ_le hn) hpq
    (hA q (consecutiveIn_iff.mp hpq).2.1).2 hu s

/-- For `4 ≤ Fintype.card V` and `A ⊆ [1, Fintype.card V - 1]`, any vertex `u` at cardinality `q`
with `ConsecutiveIn A p q` has a neighbor `u'` at cardinality `p` distinct from `s`. -/
theorem exists_adj_quasiJohnsonGraph_pred_ne {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset ℕ} (hn : 4 ≤ Fintype.card V)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V - 1) {p q : ℕ} (hpq : ConsecutiveIn A p q)
    {u : QuasiJohnsonVertex V A} (hu : u.1.card = q) (s : QuasiJohnsonVertex V A) :
    ∃ u' : QuasiJohnsonVertex V A,
      u'.1.card = p ∧ u' ≠ s ∧ (quasiJohnsonGraph V A).Adj u u' :=
  exists_adj_quasiJohnsonGraph_pred_ne_of_three_le (Nat.le_of_succ_le hn)
    (fun a ha ↦ Nat.le_trans (hA a ha).2 (Nat.sub_le (Fintype.card V) 1)) hpq
    (hA p (consecutiveIn_iff.mp hpq).1).1 hu s

/-- Level-indexed upward neighbor avoiding `s`: for `4 ≤ Fintype.card V` and
`A ⊆ [1, Fintype.card V - 1]`, any vertex `u` in a non-top level `(quasiJohnsonLevel A u).val + 1 <
A.card` has an adjacent vertex `u'` in the next level distinct from `s`. -/
theorem exists_adj_quasiJohnsonGraph_level_succ_ne {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset ℕ} (hn : 4 ≤ Fintype.card V)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V - 1) {u : QuasiJohnsonVertex V A}
    (hi : (quasiJohnsonLevel A u).val + 1 < A.card) (s : QuasiJohnsonVertex V A) :
    ∃ u' : QuasiJohnsonVertex V A,
      (quasiJohnsonLevel A u').val = (quasiJohnsonLevel A u).val + 1 ∧
        u' ≠ s ∧ (quasiJohnsonGraph V A).Adj u u' := by
  let j : Fin A.card := ⟨(quasiJohnsonLevel A u).val + 1, hi⟩
  have hpq : ConsecutiveIn A (A.orderEmbOfFin rfl (quasiJohnsonLevel A u))
      (A.orderEmbOfFin rfl j) :=
    (consecutiveIn_orderEmbOfFin_iff (quasiJohnsonLevel A u) j).mpr rfl
  obtain ⟨u', hu'_card, hu'_ne, hadj⟩ :=
    exists_adj_quasiJohnsonGraph_succ_ne hn hA hpq (orderEmbOfFin_quasiJohnsonLevel A u).symm s
  have hj_eq : quasiJohnsonLevel A u' = j :=
    (A.orderEmbOfFin rfl).injective ((orderEmbOfFin_quasiJohnsonLevel A u').trans hu'_card)
  exact ⟨u', congrArg Fin.val hj_eq, hu'_ne, hadj⟩

/-- Level-indexed downward neighbor avoiding `s`: for `4 ≤ Fintype.card V` and
`A ⊆ [1, Fintype.card V - 1]`, any vertex `u` in a positive level `0 < (quasiJohnsonLevel A u).val`
has an adjacent vertex `u'` in the preceding level distinct from `s`. -/
theorem exists_adj_quasiJohnsonGraph_level_pred_ne {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset ℕ} (hn : 4 ≤ Fintype.card V)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V - 1) {u : QuasiJohnsonVertex V A}
    (hi : 0 < (quasiJohnsonLevel A u).val) (s : QuasiJohnsonVertex V A) :
    ∃ u' : QuasiJohnsonVertex V A,
      (quasiJohnsonLevel A u').val + 1 = (quasiJohnsonLevel A u).val ∧
        u' ≠ s ∧ (quasiJohnsonGraph V A).Adj u u' := by
  let j : Fin A.card := ⟨(quasiJohnsonLevel A u).val - 1,
    Nat.lt_trans (Nat.sub_lt hi Nat.zero_lt_one) (quasiJohnsonLevel A u).isLt⟩
  have hpq : ConsecutiveIn A (A.orderEmbOfFin rfl j)
      (A.orderEmbOfFin rfl (quasiJohnsonLevel A u)) :=
    (consecutiveIn_orderEmbOfFin_iff j (quasiJohnsonLevel A u)).mpr (Nat.sub_add_cancel hi)
  obtain ⟨u', hu'_card, hu'_ne, hadj⟩ :=
    exists_adj_quasiJohnsonGraph_pred_ne hn hA hpq (orderEmbOfFin_quasiJohnsonLevel A u).symm s
  have hj_eq : quasiJohnsonLevel A u' = j :=
    (A.orderEmbOfFin rfl).injective ((orderEmbOfFin_quasiJohnsonLevel A u').trans hu'_card)
  refine ⟨u', ?_, hu'_ne, hadj⟩
  rw [congrArg Fin.val hj_eq]
  exact Nat.sub_add_cancel hi

/-- `Fin n` specialization of `exists_adj_quasiJohnsonGraph_succ_ne`. -/
theorem exists_adj_quasiJohnsonGraph_fin_succ_ne {n : ℕ} {A : Finset ℕ} (hn : 4 ≤ n)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n - 1) {p q : ℕ} (hpq : ConsecutiveIn A p q)
    {u : QuasiJohnsonVertex (Fin n) A} (hu : u.1.card = p) (s : QuasiJohnsonVertex (Fin n) A) :
    ∃ u' : QuasiJohnsonVertex (Fin n) A,
      u'.1.card = q ∧ u' ≠ s ∧ (quasiJohnsonGraph (Fin n) A).Adj u u' :=
  exists_adj_quasiJohnsonGraph_succ_ne ((Fintype.card_fin n).symm ▸ hn)
    (fun a ha ↦ (Fintype.card_fin n).symm ▸ hA a ha) hpq hu s

/-- `Fin n` specialization of `exists_adj_quasiJohnsonGraph_pred_ne`. -/
theorem exists_adj_quasiJohnsonGraph_fin_pred_ne {n : ℕ} {A : Finset ℕ} (hn : 4 ≤ n)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n - 1) {p q : ℕ} (hpq : ConsecutiveIn A p q)
    {u : QuasiJohnsonVertex (Fin n) A} (hu : u.1.card = q) (s : QuasiJohnsonVertex (Fin n) A) :
    ∃ u' : QuasiJohnsonVertex (Fin n) A,
      u'.1.card = p ∧ u' ≠ s ∧ (quasiJohnsonGraph (Fin n) A).Adj u u' :=
  exists_adj_quasiJohnsonGraph_pred_ne ((Fintype.card_fin n).symm ▸ hn)
    (fun a ha ↦ (Fintype.card_fin n).symm ▸ hA a ha) hpq hu s

/-- `Fin n` specialization of `exists_adj_quasiJohnsonGraph_level_succ_ne`. -/
theorem exists_adj_quasiJohnsonGraph_fin_level_succ_ne {n : ℕ} {A : Finset ℕ} (hn : 4 ≤ n)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n - 1) {u : QuasiJohnsonVertex (Fin n) A}
    (hi : (quasiJohnsonLevel A u).val + 1 < A.card) (s : QuasiJohnsonVertex (Fin n) A) :
    ∃ u' : QuasiJohnsonVertex (Fin n) A,
      (quasiJohnsonLevel A u').val = (quasiJohnsonLevel A u).val + 1 ∧
        u' ≠ s ∧ (quasiJohnsonGraph (Fin n) A).Adj u u' :=
  exists_adj_quasiJohnsonGraph_level_succ_ne ((Fintype.card_fin n).symm ▸ hn)
    (fun a ha ↦ (Fintype.card_fin n).symm ▸ hA a ha) hi s

/-- `Fin n` specialization of `exists_adj_quasiJohnsonGraph_level_pred_ne`. -/
theorem exists_adj_quasiJohnsonGraph_fin_level_pred_ne {n : ℕ} {A : Finset ℕ} (hn : 4 ≤ n)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n - 1) {u : QuasiJohnsonVertex (Fin n) A}
    (hi : 0 < (quasiJohnsonLevel A u).val) (s : QuasiJohnsonVertex (Fin n) A) :
    ∃ u' : QuasiJohnsonVertex (Fin n) A,
      (quasiJohnsonLevel A u').val + 1 = (quasiJohnsonLevel A u).val ∧
        u' ≠ s ∧ (quasiJohnsonGraph (Fin n) A).Adj u u' :=
  exists_adj_quasiJohnsonGraph_level_pred_ne ((Fintype.card_fin n).symm ▸ hn)
    (fun a ha ↦ (Fintype.card_fin n).symm ▸ hA a ha) hi s

end SingleForbiddenNeighbor

/-! ### 4. Paired Two-Forbidden-Vertex Inter-Level Neighbors (`4 ≤ Fintype.card V`) -/

section PairedForbiddenNeighbors

/-- For two distinct vertices `u ≠ v` at cardinality `p` with `ConsecutiveIn A p q` and
`q + 2 ≤ Fintype.card V`, the union of their upward neighbor sets at cardinality `q` has size at
least `4`. -/
private lemma four_le_card_union_upwardNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset ℕ} {p q : ℕ} (hpq : ConsecutiveIn A p q) (hq : q + 2 ≤ Fintype.card V)
    {u v : QuasiJohnsonVertex V A} (hu : u.1.card = p) (hv : v.1.card = p) (huv : u ≠ v) :
    4 ≤ (upwardNeighbors A q u ∪ upwardNeighbors A q v).card := by
  let Nu := upwardNeighbors A q u
  let Nv := upwardNeighbors A q v
  have hNu : 3 ≤ Nu.card := by
    have h := card_upwardNeighbors_ge hpq (by omega) hu
    dsimp only [Nu]
    omega
  have hNv : 3 ≤ Nv.card := by
    have h := card_upwardNeighbors_ge hpq (by omega) hv
    dsimp only [Nv]
    omega
  by_cases hdisj : Disjoint Nu Nv
  · rw [Finset.card_union_of_disjoint hdisj]
    omega
  · obtain ⟨w₀, hw₀_u, hw₀_v⟩ := Finset.not_disjoint_iff.mp hdisj
    obtain ⟨hw₀_card, hu_sub⟩ := (mem_upwardNeighbors_iff_subset hpq hu).mp hw₀_u
    obtain ⟨-, hv_sub⟩ := (mem_upwardNeighbors_iff_subset hpq hv).mp hw₀_v
    obtain ⟨_, hqA, hlt, _⟩ := consecutiveIn_iff.mp hpq
    have hu_not_sub_v : ¬ u.1 ⊆ v.1 := fun hsub ↦
      huv (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by omega)))
    have hv_not_sub_u : ¬ v.1 ⊆ u.1 := fun hsub ↦
      huv (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by omega)).symm)
    obtain ⟨i₁, hi₁_u, hi₁_not_v⟩ := Finset.not_subset.mp hu_not_sub_v
    obtain ⟨j₁, hj₁_v, hj₁_not_u⟩ := Finset.not_subset.mp hv_not_sub_u
    have hi₁_w₀ : i₁ ∈ w₀.1 := hu_sub hi₁_u
    have hj₁_w₀ : j₁ ∈ w₀.1 := hv_sub hj₁_v
    have hij : i₁ ≠ j₁ := fun h ↦ hi₁_not_v (h ▸ hj₁_v)
    have hw₀_compl : 2 ≤ (w₀.1ᶜ).card := by
      rw [Finset.card_compl, hw₀_card]
      omega
    obtain ⟨K, hK_sub, hK_card⟩ := (w₀.1ᶜ).exists_subset_card_eq hw₀_compl
    obtain ⟨k₁, k₂, hk₁₂, hK_eq⟩ := Finset.card_eq_two.mp hK_card
    have hk₁_not : k₁ ∉ w₀.1 :=
      Finset.mem_compl.mp (hK_sub (hK_eq ▸ Finset.mem_insert_self k₁ {k₂}))
    have hk₂_not : k₂ ∉ w₀.1 :=
      Finset.mem_compl.mp
        (hK_sub (hK_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k₂)))
    have hcard_swap {r k : V} (hr : r ∈ w₀.1) (hk : k ∉ w₀.1) :
        (insert k (w₀.1.erase r)).card = q := by
      have hk_er : k ∉ w₀.1.erase r := fun h ↦ hk (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hk_er, Finset.card_erase_of_mem hr, hw₀_card]
      omega
    let z₁ : QuasiJohnsonVertex V A :=
      ⟨insert k₁ (w₀.1.erase j₁), (hcard_swap hj₁_w₀ hk₁_not).symm ▸ hqA⟩
    let z₂ : QuasiJohnsonVertex V A :=
      ⟨insert k₂ (w₀.1.erase j₁), (hcard_swap hj₁_w₀ hk₂_not).symm ▸ hqA⟩
    let z₃ : QuasiJohnsonVertex V A :=
      ⟨insert k₁ (w₀.1.erase i₁), (hcard_swap hi₁_w₀ hk₁_not).symm ▸ hqA⟩
    have hz₁_Nu : z₁ ∈ Nu := by
      refine (mem_upwardNeighbors_iff_subset hpq hu).mpr ⟨hcard_swap hj₁_w₀ hk₁_not, ?_⟩
      intro x hx
      exact Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨fun hxj ↦ hj₁_not_u (hxj ▸ hx), hu_sub hx⟩)
    have hz₂_Nu : z₂ ∈ Nu := by
      refine (mem_upwardNeighbors_iff_subset hpq hu).mpr ⟨hcard_swap hj₁_w₀ hk₂_not, ?_⟩
      intro x hx
      exact Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨fun hxj ↦ hj₁_not_u (hxj ▸ hx), hu_sub hx⟩)
    have hz₃_Nv : z₃ ∈ Nv := by
      refine (mem_upwardNeighbors_iff_subset hpq hv).mpr ⟨hcard_swap hi₁_w₀ hk₁_not, ?_⟩
      intro x hx
      exact Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨fun hxi ↦ hi₁_not_v (hxi ▸ hx), hv_sub hx⟩)
    have hw₀_ne_z₁ : w₀ ≠ z₁ := by
      intro h
      have hval : w₀.1 = insert k₁ (w₀.1.erase j₁) := congrArg Subtype.val h
      exact hk₁_not (hval.symm ▸ Finset.mem_insert_self k₁ _)
    have hw₀_ne_z₂ : w₀ ≠ z₂ := by
      intro h
      have hval : w₀.1 = insert k₂ (w₀.1.erase j₁) := congrArg Subtype.val h
      exact hk₂_not (hval.symm ▸ Finset.mem_insert_self k₂ _)
    have hw₀_ne_z₃ : w₀ ≠ z₃ := by
      intro h
      have hval : w₀.1 = insert k₁ (w₀.1.erase i₁) := congrArg Subtype.val h
      exact hk₁_not (hval.symm ▸ Finset.mem_insert_self k₁ _)
    have hz₁_ne_z₂ : z₁ ≠ z₂ := by
      intro h
      have hval : insert k₁ (w₀.1.erase j₁) = insert k₂ (w₀.1.erase j₁) := congrArg Subtype.val h
      have hk₁_mem : k₁ ∈ insert k₂ (w₀.1.erase j₁) :=
        hval ▸ Finset.mem_insert_self k₁ (w₀.1.erase j₁)
      rcases Finset.mem_insert.mp hk₁_mem with heq | hmem
      · exact hk₁₂ heq
      · exact hk₁_not (Finset.mem_of_mem_erase hmem)
    have hz₁_ne_z₃ : z₁ ≠ z₃ := by
      intro h
      have hval : insert k₁ (w₀.1.erase j₁) = insert k₁ (w₀.1.erase i₁) := congrArg Subtype.val h
      have hi₁_z₁ : i₁ ∈ insert k₁ (w₀.1.erase j₁) :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hij, hi₁_w₀⟩)
      have hi₁_z₃ : i₁ ∈ insert k₁ (w₀.1.erase i₁) := hval ▸ hi₁_z₁
      rcases Finset.mem_insert.mp hi₁_z₃ with heq | hmem
      · exact hk₁_not (heq ▸ hi₁_w₀)
      · exact Finset.notMem_erase i₁ w₀.1 hmem
    have hz₂_ne_z₃ : z₂ ≠ z₃ := by
      intro h
      have hval : insert k₂ (w₀.1.erase j₁) = insert k₁ (w₀.1.erase i₁) := congrArg Subtype.val h
      have hk₂_mem : k₂ ∈ insert k₁ (w₀.1.erase i₁) :=
        hval ▸ Finset.mem_insert_self k₂ (w₀.1.erase j₁)
      rcases Finset.mem_insert.mp hk₂_mem with heq | hmem
      · exact hk₁₂ heq.symm
      · exact hk₂_not (Finset.mem_of_mem_erase hmem)
    let W : Finset (QuasiJohnsonVertex V A) := {w₀, z₁, z₂, z₃}
    have hW_sub : W ⊆ Nu ∪ Nv := by
      intro z hz
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact Finset.mem_union_left Nv hw₀_u
      · exact Finset.mem_union_left Nv hz₁_Nu
      · exact Finset.mem_union_left Nv hz₂_Nu
      · exact Finset.mem_union_right Nu hz₃_Nv
    have hW_card : W.card = 4 := by
      simp [W, hw₀_ne_z₁, hw₀_ne_z₂, hw₀_ne_z₃, hz₁_ne_z₂, hz₁_ne_z₃, hz₂_ne_z₃]
    exact hW_card ▸ Finset.card_le_card hW_sub

/-- Pointwise-bound upward distinct-neighbor pair theorem: when `4 ≤ Fintype.card V`,
`ConsecutiveIn A p q`, and `q < Fintype.card V - 1`, any two distinct vertices `u ≠ v` at
cardinality `p` admit distinct neighbors `u' ≠ v'` at cardinality `q` avoiding any two prescribed
vertices `s` and `t`. -/
theorem exists_adj_quasiJohnsonGraph_succ_ne_pair_of_lt {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset ℕ} (hn : 4 ≤ Fintype.card V) {p q : ℕ} (hpq : ConsecutiveIn A p q)
    (hq : q < Fintype.card V - 1) {u v : QuasiJohnsonVertex V A} (hu : u.1.card = p)
    (hv : v.1.card = p) (huv : u ≠ v) (s t : QuasiJohnsonVertex V A) :
    ∃ u' v' : QuasiJohnsonVertex V A,
      u'.1.card = q ∧ v'.1.card = q ∧ u' ≠ s ∧ u' ≠ t ∧ v' ≠ s ∧ v' ≠ t ∧ u' ≠ v' ∧
      (quasiJohnsonGraph V A).Adj u u' ∧ (quasiJohnsonGraph V A).Adj v v' := by
  have hq2 : (q + 1) + 1 ≤ Fintype.card V :=
    (Nat.le_sub_iff_add_le (Nat.le_trans (by decide : 1 ≤ 4) hn)).mp hq
  have hNu : 3 ≤ (upwardNeighbors A q u).card := by
    have h := card_upwardNeighbors_ge hpq (by omega) hu
    omega
  have hNv : 3 ≤ (upwardNeighbors A q v).card := by
    have h := card_upwardNeighbors_ge hpq (by omega) hv
    omega
  have hunion : 4 ≤ (upwardNeighbors A q u ∪ upwardNeighbors A q v).card :=
    four_le_card_union_upwardNeighbors hpq hq2 hu hv huv
  obtain ⟨u', hu'_mem, v', hv'_mem, hu's, hu't, hv's, hv't, huv'⟩ :=
    exists_ne_mem_erase_two_of_card hNu hNv hunion s t
  obtain ⟨hu'_card, hadj_u⟩ := mem_upwardNeighbors.mp hu'_mem
  obtain ⟨hv'_card, hadj_v⟩ := mem_upwardNeighbors.mp hv'_mem
  exact ⟨u', v', hu'_card, hv'_card, hu's, hu't, hv's, hv't, huv', hadj_u, hadj_v⟩

/-- Pointwise-bound downward distinct-neighbor pair theorem: when `4 ≤ Fintype.card V`, every
`a ∈ A` satisfies `a ≤ Fintype.card V`, `ConsecutiveIn A p q`, and `1 < p`, any two distinct
vertices `u ≠ v` at cardinality `q` admit distinct neighbors `u' ≠ v'` at cardinality `p` avoiding
`s` and `t`. -/
theorem exists_adj_quasiJohnsonGraph_pred_ne_pair_of_one_lt {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset ℕ} (hn : 4 ≤ Fintype.card V) (hA : ∀ a ∈ A, a ≤ Fintype.card V) {p q : ℕ}
    (hpq : ConsecutiveIn A p q) (hp : 1 < p) {u v : QuasiJohnsonVertex V A} (hu : u.1.card = q)
    (hv : v.1.card = q) (huv : u ≠ v) (s t : QuasiJohnsonVertex V A) :
    ∃ u' v' : QuasiJohnsonVertex V A,
      u'.1.card = p ∧ v'.1.card = p ∧ u' ≠ s ∧ u' ≠ t ∧ v' ≠ s ∧ v' ≠ t ∧ u' ≠ v' ∧
      (quasiJohnsonGraph V A).Adj u u' ∧ (quasiJohnsonGraph V A).Adj v v' := by
  let e := quasiJohnsonGraphComplIso hA
  have hpq' := consecutiveIn_image_sub_of_consecutiveIn hA hpq
  have hp_le : p ≤ Fintype.card V := hA p (consecutiveIn_iff.mp hpq).1
  have hp_lt : Fintype.card V - p < Fintype.card V - 1 := by omega
  have hu' : (e u).1.card = Fintype.card V - q := by
    rw [card_quasiJohnsonGraphComplIso, hu]
  have hv' : (e v).1.card = Fintype.card V - q := by
    rw [card_quasiJohnsonGraphComplIso, hv]
  obtain ⟨w₁, w₂, hw₁, hw₂, hw₁s, hw₁t, hw₂s, hw₂t, hw₁₂, hadj₁, hadj₂⟩ :=
    exists_adj_quasiJohnsonGraph_succ_ne_pair_of_lt hn hpq' hp_lt hu' hv' (e.injective.ne huv)
      (e s) (e t)
  refine ⟨e.symm w₁, e.symm w₂,
    card_symm_quasiJohnsonGraphComplIso hA w₁ hp_le hw₁,
    card_symm_quasiJohnsonGraphComplIso hA w₂ hp_le hw₂,
    fun h ↦ hw₁s (by simpa [e] using congrArg e h),
    fun h ↦ hw₁t (by simpa [e] using congrArg e h),
    fun h ↦ hw₂s (by simpa [e] using congrArg e h),
    fun h ↦ hw₂t (by simpa [e] using congrArg e h),
    e.symm.injective.ne hw₁₂,
    e.map_rel_iff.mp (by simpa [e] using hadj₁),
    e.map_rel_iff.mp (by simpa [e] using hadj₂)⟩

/-- Upward paired distinct-neighbor theorem: when `4 ≤ Fintype.card V` and every `a ∈ A` satisfies
`1 ≤ a ∧ a < Fintype.card V - 1`, any two distinct vertices `u ≠ v` at cardinality `p` with
`ConsecutiveIn A p q` admit distinct neighbors `u' ≠ v'` at cardinality `q` avoiding `s` and `t`. -/
theorem exists_adj_quasiJohnsonGraph_succ_ne_pair {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset ℕ} (hn : 4 ≤ Fintype.card V)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a < Fintype.card V - 1) {p q : ℕ} (hpq : ConsecutiveIn A p q)
    {u v : QuasiJohnsonVertex V A} (hu : u.1.card = p) (hv : v.1.card = p) (huv : u ≠ v)
    (s t : QuasiJohnsonVertex V A) :
    ∃ u' v' : QuasiJohnsonVertex V A,
      u'.1.card = q ∧ v'.1.card = q ∧ u' ≠ s ∧ u' ≠ t ∧ v' ≠ s ∧ v' ≠ t ∧ u' ≠ v' ∧
      (quasiJohnsonGraph V A).Adj u u' ∧ (quasiJohnsonGraph V A).Adj v v' :=
  exists_adj_quasiJohnsonGraph_succ_ne_pair_of_lt hn hpq
    (hA q (consecutiveIn_iff.mp hpq).2.1).2 hu hv huv s t

/-- Downward paired distinct-neighbor theorem: when `4 ≤ Fintype.card V` and every `a ∈ A`
satisfies `1 < a ∧ a ≤ Fintype.card V - 1`, any two distinct vertices `u ≠ v` at cardinality `q`
with `ConsecutiveIn A p q` admit distinct neighbors `u' ≠ v'` at cardinality `p` avoiding `s` and
`t`. -/
theorem exists_adj_quasiJohnsonGraph_pred_ne_pair {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset ℕ} (hn : 4 ≤ Fintype.card V)
    (hA : ∀ a ∈ A, 1 < a ∧ a ≤ Fintype.card V - 1) {p q : ℕ} (hpq : ConsecutiveIn A p q)
    {u v : QuasiJohnsonVertex V A} (hu : u.1.card = q) (hv : v.1.card = q) (huv : u ≠ v)
    (s t : QuasiJohnsonVertex V A) :
    ∃ u' v' : QuasiJohnsonVertex V A,
      u'.1.card = p ∧ v'.1.card = p ∧ u' ≠ s ∧ u' ≠ t ∧ v' ≠ s ∧ v' ≠ t ∧ u' ≠ v' ∧
      (quasiJohnsonGraph V A).Adj u u' ∧ (quasiJohnsonGraph V A).Adj v v' :=
  exists_adj_quasiJohnsonGraph_pred_ne_pair_of_one_lt hn
    (fun a ha ↦ Nat.le_trans (hA a ha).2 (Nat.sub_le (Fintype.card V) 1)) hpq
    (hA p (consecutiveIn_iff.mp hpq).1).1 hu hv huv s t

/-- Two-level `{1, Fintype.card V - 1}` upward distinct-neighbor theorem: for `4 ≤ Fintype.card V`
and `A = {1, Fintype.card V - 1}`, any two distinct vertices `u ≠ v` at cardinality `1` admit
distinct neighbors `u' ≠ v'` at cardinality `Fintype.card V - 1` avoiding `s` and `t`. -/
theorem exists_adj_quasiJohnsonGraph_one_sub_one_ne_pair {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset ℕ} (hn : 4 ≤ Fintype.card V) (hA : A = {1, Fintype.card V - 1})
    {u v : QuasiJohnsonVertex V A} (hu : u.1.card = 1) (hv : v.1.card = 1) (huv : u ≠ v)
    (s t : QuasiJohnsonVertex V A) :
    ∃ u' v' : QuasiJohnsonVertex V A,
      u'.1.card = Fintype.card V - 1 ∧ v'.1.card = Fintype.card V - 1 ∧
        u' ≠ s ∧ u' ≠ t ∧ v' ≠ s ∧ v' ≠ t ∧ u' ≠ v' ∧
        (quasiJohnsonGraph V A).Adj u u' ∧ (quasiJohnsonGraph V A).Adj v v' := by
  let q := Fintype.card V - 1
  have h1q : 1 < q := by omega
  have hpq : ConsecutiveIn A 1 q := hA ▸ consecutiveIn_pair h1q
  have hqA : q ∈ A := (consecutiveIn_iff.mp hpq).2.1
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hu
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hv
  have hij : i ≠ j := fun h ↦ huv (Subtype.ext (by rw [hi, hj, h]))
  have hw_card (z : V) : (Finset.univ.erase z).card = q := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
  let w : V → QuasiJohnsonVertex V A :=
    fun z ↦ ⟨Finset.univ.erase z, (hw_card z).symm ▸ hqA⟩
  have hw_inj : Function.Injective w := by
    intro z₁ z₂ hz
    have hval : Finset.univ.erase z₁ = Finset.univ.erase z₂ := congrArg Subtype.val hz
    by_contra hne
    have hz₁_mem : z₁ ∈ Finset.univ.erase z₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ z₁⟩
    exact Finset.notMem_erase z₁ Finset.univ (hval ▸ hz₁_mem)
  let Nu := upwardNeighbors A q u
  let Nv := upwardNeighbors A q v
  have hw_Nu {z : V} (hz : z ≠ i) : w z ∈ Nu := by
    refine (mem_upwardNeighbors_iff_subset hpq hu).mpr ⟨hw_card z, ?_⟩
    rw [hi, Finset.singleton_subset_iff]
    exact Finset.mem_erase.mpr ⟨hz.symm, Finset.mem_univ i⟩
  have hw_Nv {z : V} (hz : z ≠ j) : w z ∈ Nv := by
    refine (mem_upwardNeighbors_iff_subset hpq hv).mpr ⟨hw_card z, ?_⟩
    rw [hj, Finset.singleton_subset_iff]
    exact Finset.mem_erase.mpr ⟨hz.symm, Finset.mem_univ j⟩
  have hNu : 3 ≤ Nu.card := by
    have hsub : (Finset.univ.erase i).image w ⊆ Nu := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      exact hw_Nu (Finset.mem_erase.mp hz).1
    have hc : ((Finset.univ.erase i).image w).card = q := by
      rw [Finset.card_image_of_injective _ hw_inj, hw_card]
    have hle := Finset.card_le_card hsub
    omega
  have hNv : 3 ≤ Nv.card := by
    have hsub : (Finset.univ.erase j).image w ⊆ Nv := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      exact hw_Nv (Finset.mem_erase.mp hz).1
    have hc : ((Finset.univ.erase j).image w).card = q := by
      rw [Finset.card_image_of_injective _ hw_inj, hw_card]
    have hle := Finset.card_le_card hsub
    omega
  have hunion : 4 ≤ (Nu ∪ Nv).card := by
    have hsub : Finset.univ.image w ⊆ Nu ∪ Nv := by
      intro x hx
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hx
      by_cases hzi : z = i
      · exact Finset.mem_union_right Nu (hw_Nv (hzi ▸ hij))
      · exact Finset.mem_union_left Nv (hw_Nu hzi)
    have hc : (Finset.univ.image w).card = Fintype.card V := by
      rw [Finset.card_image_of_injective _ hw_inj, Finset.card_univ]
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨u', hu'_mem, v', hv'_mem, hu's, hu't, hv's, hv't, huv'⟩ :=
    exists_ne_mem_erase_two_of_card hNu hNv hunion s t
  obtain ⟨hu'_card, hadj_u⟩ := mem_upwardNeighbors.mp hu'_mem
  obtain ⟨hv'_card, hadj_v⟩ := mem_upwardNeighbors.mp hv'_mem
  exact ⟨u', v', hu'_card, hv'_card, hu's, hu't, hv's, hv't, huv', hadj_u, hadj_v⟩

/-- Two-level `{1, Fintype.card V - 1}` downward distinct-neighbor theorem: for
`4 ≤ Fintype.card V` and `A = {1, Fintype.card V - 1}`, any two distinct vertices `u ≠ v` at
cardinality `Fintype.card V - 1` admit distinct neighbors `u' ≠ v'` at cardinality `1` avoiding `s`
and `t`. -/
theorem exists_adj_quasiJohnsonGraph_sub_one_one_ne_pair {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset ℕ} (hn : 4 ≤ Fintype.card V) (hA : A = {1, Fintype.card V - 1})
    {u v : QuasiJohnsonVertex V A} (hu : u.1.card = Fintype.card V - 1)
    (hv : v.1.card = Fintype.card V - 1) (huv : u ≠ v) (s t : QuasiJohnsonVertex V A) :
    ∃ u' v' : QuasiJohnsonVertex V A,
      u'.1.card = 1 ∧ v'.1.card = 1 ∧ u' ≠ s ∧ u' ≠ t ∧ v' ≠ s ∧ v' ≠ t ∧ u' ≠ v' ∧
      (quasiJohnsonGraph V A).Adj u u' ∧ (quasiJohnsonGraph V A).Adj v v' := by
  have hA_le : ∀ a ∈ A, a ≤ Fintype.card V := by
    intro a ha
    rw [hA] at ha
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · omega
    · rw [Finset.mem_singleton.mp ha']
      exact Nat.sub_le (Fintype.card V) 1
  let e := quasiJohnsonGraphComplIso hA_le
  have hA_img : A.image (Fintype.card V - ·) = {1, Fintype.card V - 1} := by
    ext b
    simp only [hA, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, rfl | rfl, rfl⟩
      · exact Or.inr rfl
      · exact Or.inl (by omega)
    · rintro (rfl | rfl)
      · exact ⟨Fintype.card V - 1, Or.inr rfl, by omega⟩
      · exact ⟨1, Or.inl rfl, rfl⟩
  have hu' : (e u).1.card = 1 := by
    rw [card_quasiJohnsonGraphComplIso, hu]
    omega
  have hv' : (e v).1.card = 1 := by
    rw [card_quasiJohnsonGraphComplIso, hv]
    omega
  obtain ⟨w₁, w₂, hw₁, hw₂, hw₁s, hw₁t, hw₂s, hw₂t, hw₁₂, hadj₁, hadj₂⟩ :=
    exists_adj_quasiJohnsonGraph_one_sub_one_ne_pair hn hA_img hu' hv' (e.injective.ne huv)
      (e s) (e t)
  have h1_le : 1 ≤ Fintype.card V := by omega
  refine ⟨e.symm w₁, e.symm w₂,
    card_symm_quasiJohnsonGraphComplIso hA_le w₁ h1_le hw₁,
    card_symm_quasiJohnsonGraphComplIso hA_le w₂ h1_le hw₂,
    fun h ↦ hw₁s (by simpa [e] using congrArg e h),
    fun h ↦ hw₁t (by simpa [e] using congrArg e h),
    fun h ↦ hw₂s (by simpa [e] using congrArg e h),
    fun h ↦ hw₂t (by simpa [e] using congrArg e h),
    e.symm.injective.ne hw₁₂,
    e.map_rel_iff.mp (by simpa [e] using hadj₁),
    e.map_rel_iff.mp (by simpa [e] using hadj₂)⟩

private lemma eq_pair_one_card_sub_one_of_consecutiveIn {n : ℕ} {A : Finset ℕ}
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n - 1) (hpq : ConsecutiveIn A 1 (n - 1)) :
    A = {1, n - 1} := by
  obtain ⟨h1A, hnA, -, hmid⟩ := consecutiveIn_iff.mp hpq
  ext a
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ha ↦ ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hA a ha
    have hnot := hmid a ha
    omega
  · rintro (rfl | rfl)
    · exact h1A
    · exact hnA

/-- Unified upward distinct-neighbor theorem from cardinality `1`: when `4 ≤ Fintype.card V`,
`A ⊆ [1, Fintype.card V - 1]`, and `ConsecutiveIn A 1 q`, any two distinct vertices `u ≠ v` at
cardinality `1` admit distinct neighbors `u' ≠ v'` at cardinality `q` avoiding `s` and `t`. -/
theorem exists_adj_quasiJohnsonGraph_succ_one_ne_pair {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset ℕ} (hn : 4 ≤ Fintype.card V)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V - 1) {q : ℕ} (hpq : ConsecutiveIn A 1 q)
    {u v : QuasiJohnsonVertex V A} (hu : u.1.card = 1) (hv : v.1.card = 1) (huv : u ≠ v)
    (s t : QuasiJohnsonVertex V A) :
    ∃ u' v' : QuasiJohnsonVertex V A,
      u'.1.card = q ∧ v'.1.card = q ∧ u' ≠ s ∧ u' ≠ t ∧ v' ≠ s ∧ v' ≠ t ∧ u' ≠ v' ∧
      (quasiJohnsonGraph V A).Adj u u' ∧ (quasiJohnsonGraph V A).Adj v v' := by
  have hq_le : q ≤ Fintype.card V - 1 := (hA q (consecutiveIn_iff.mp hpq).2.1).2
  rcases lt_or_eq_of_le hq_le with hq_lt | rfl
  · exact exists_adj_quasiJohnsonGraph_succ_ne_pair_of_lt hn hpq hq_lt hu hv huv s t
  · exact exists_adj_quasiJohnsonGraph_one_sub_one_ne_pair hn
      (eq_pair_one_card_sub_one_of_consecutiveIn hA hpq) hu hv huv s t

/-- Unified downward distinct-neighbor theorem from cardinality `Fintype.card V - 1`: when
`4 ≤ Fintype.card V`, `A ⊆ [1, Fintype.card V - 1]`, and `ConsecutiveIn A p (Fintype.card V - 1)`,
any two distinct vertices `u ≠ v` at cardinality `Fintype.card V - 1` admit distinct neighbors
`u' ≠ v'` at cardinality `p` avoiding `s` and `t` (covering both `1 < p` and `p = 1`). -/
theorem exists_adj_quasiJohnsonGraph_pred_card_sub_one_ne_pair {V : Type*} [Fintype V]
    [DecidableEq V] {A : Finset ℕ} (hn : 4 ≤ Fintype.card V)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V - 1) {p : ℕ}
    (hpq : ConsecutiveIn A p (Fintype.card V - 1)) {u v : QuasiJohnsonVertex V A}
    (hu : u.1.card = Fintype.card V - 1) (hv : v.1.card = Fintype.card V - 1) (huv : u ≠ v)
    (s t : QuasiJohnsonVertex V A) :
    ∃ u' v' : QuasiJohnsonVertex V A,
      u'.1.card = p ∧ v'.1.card = p ∧ u' ≠ s ∧ u' ≠ t ∧ v' ≠ s ∧ v' ≠ t ∧ u' ≠ v' ∧
      (quasiJohnsonGraph V A).Adj u u' ∧ (quasiJohnsonGraph V A).Adj v v' := by
  have hp_ge : 1 ≤ p := (hA p (consecutiveIn_iff.mp hpq).1).1
  rcases lt_or_eq_of_le hp_ge with hp_gt | hp_eq
  · exact exists_adj_quasiJohnsonGraph_pred_ne_pair_of_one_lt hn
      (fun a ha ↦ Nat.le_trans (hA a ha).2 (Nat.sub_le (Fintype.card V) 1)) hpq hp_gt
      hu hv huv s t
  · subst hp_eq
    exact exists_adj_quasiJohnsonGraph_sub_one_one_ne_pair hn
      (eq_pair_one_card_sub_one_of_consecutiveIn hA hpq) hu hv huv s t

/-! #### Level-Indexed and `Fin n` Specializations for Paired Forbidden Neighbors -/

/-- Level-indexed upward paired distinct-neighbor theorem: for `4 ≤ Fintype.card V` and
`A ⊆ [1, Fintype.card V - 2]`, any two distinct vertices `u ≠ v` in the same non-top level admit
distinct neighbors `u' ≠ v'` in the next level avoiding `s` and `t`. -/
theorem exists_adj_quasiJohnsonGraph_level_succ_ne_pair {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset ℕ} (hn : 4 ≤ Fintype.card V)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a < Fintype.card V - 1) {u v : QuasiJohnsonVertex V A}
    (huv_lvl : quasiJohnsonLevel A u = quasiJohnsonLevel A v)
    (hi : (quasiJohnsonLevel A u).val + 1 < A.card) (huv : u ≠ v)
    (s t : QuasiJohnsonVertex V A) :
    ∃ u' v' : QuasiJohnsonVertex V A,
      (quasiJohnsonLevel A u').val = (quasiJohnsonLevel A u).val + 1 ∧
        (quasiJohnsonLevel A v').val = (quasiJohnsonLevel A u).val + 1 ∧
        u' ≠ s ∧ u' ≠ t ∧ v' ≠ s ∧ v' ≠ t ∧ u' ≠ v' ∧
        (quasiJohnsonGraph V A).Adj u u' ∧ (quasiJohnsonGraph V A).Adj v v' := by
  let j : Fin A.card := ⟨(quasiJohnsonLevel A u).val + 1, hi⟩
  have hpq : ConsecutiveIn A (A.orderEmbOfFin rfl (quasiJohnsonLevel A u))
      (A.orderEmbOfFin rfl j) :=
    (consecutiveIn_orderEmbOfFin_iff (quasiJohnsonLevel A u) j).mpr rfl
  have hv_card : v.1.card = A.orderEmbOfFin rfl (quasiJohnsonLevel A u) := by
    rw [huv_lvl, orderEmbOfFin_quasiJohnsonLevel]
  obtain ⟨u', v', hu'_card, hv'_card, hu's, hu't, hv's, hv't, huv', hadj_u, hadj_v⟩ :=
    exists_adj_quasiJohnsonGraph_succ_ne_pair hn hA hpq
      (orderEmbOfFin_quasiJohnsonLevel A u).symm hv_card huv s t
  have hju : quasiJohnsonLevel A u' = j :=
    (A.orderEmbOfFin rfl).injective ((orderEmbOfFin_quasiJohnsonLevel A u').trans hu'_card)
  have hjv : quasiJohnsonLevel A v' = j :=
    (A.orderEmbOfFin rfl).injective ((orderEmbOfFin_quasiJohnsonLevel A v').trans hv'_card)
  exact ⟨u', v', congrArg Fin.val hju, congrArg Fin.val hjv,
    hu's, hu't, hv's, hv't, huv', hadj_u, hadj_v⟩

/-- Level-indexed downward paired distinct-neighbor theorem: for `4 ≤ Fintype.card V` and
`A ⊆ [2, Fintype.card V - 1]`, any two distinct vertices `u ≠ v` in the same positive level admit
distinct neighbors `u' ≠ v'` in the preceding level avoiding `s` and `t`. -/
theorem exists_adj_quasiJohnsonGraph_level_pred_ne_pair {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset ℕ} (hn : 4 ≤ Fintype.card V)
    (hA : ∀ a ∈ A, 1 < a ∧ a ≤ Fintype.card V - 1) {u v : QuasiJohnsonVertex V A}
    (huv_lvl : quasiJohnsonLevel A u = quasiJohnsonLevel A v)
    (hi : 0 < (quasiJohnsonLevel A u).val) (huv : u ≠ v)
    (s t : QuasiJohnsonVertex V A) :
    ∃ u' v' : QuasiJohnsonVertex V A,
      (quasiJohnsonLevel A u').val + 1 = (quasiJohnsonLevel A u).val ∧
        (quasiJohnsonLevel A v').val + 1 = (quasiJohnsonLevel A u).val ∧
        u' ≠ s ∧ u' ≠ t ∧ v' ≠ s ∧ v' ≠ t ∧ u' ≠ v' ∧
        (quasiJohnsonGraph V A).Adj u u' ∧ (quasiJohnsonGraph V A).Adj v v' := by
  let j : Fin A.card := ⟨(quasiJohnsonLevel A u).val - 1,
    Nat.lt_trans (Nat.sub_lt hi Nat.zero_lt_one) (quasiJohnsonLevel A u).isLt⟩
  have hpq : ConsecutiveIn A (A.orderEmbOfFin rfl j)
      (A.orderEmbOfFin rfl (quasiJohnsonLevel A u)) :=
    (consecutiveIn_orderEmbOfFin_iff j (quasiJohnsonLevel A u)).mpr (Nat.sub_add_cancel hi)
  have hv_card : v.1.card = A.orderEmbOfFin rfl (quasiJohnsonLevel A u) := by
    rw [huv_lvl, orderEmbOfFin_quasiJohnsonLevel]
  obtain ⟨u', v', hu'_card, hv'_card, hu's, hu't, hv's, hv't, huv', hadj_u, hadj_v⟩ :=
    exists_adj_quasiJohnsonGraph_pred_ne_pair hn hA hpq
      (orderEmbOfFin_quasiJohnsonLevel A u).symm hv_card huv s t
  have hju : quasiJohnsonLevel A u' = j :=
    (A.orderEmbOfFin rfl).injective ((orderEmbOfFin_quasiJohnsonLevel A u').trans hu'_card)
  have hjv : quasiJohnsonLevel A v' = j :=
    (A.orderEmbOfFin rfl).injective ((orderEmbOfFin_quasiJohnsonLevel A v').trans hv'_card)
  have hsub : j.val + 1 = (quasiJohnsonLevel A u).val := Nat.sub_add_cancel hi
  exact ⟨u', v', (congrArg Fin.val hju).trans rfl ▸ hsub,
    (congrArg Fin.val hjv).trans rfl ▸ hsub, hu's, hu't, hv's, hv't, huv', hadj_u, hadj_v⟩

private lemma level_pair_iff {V : Type*} {A : Finset ℕ} {m : ℕ} (hm : 1 < m) (hA : A = {1, m})
    (u : QuasiJohnsonVertex V A) :
    ((quasiJohnsonLevel A u).val = 0 ↔ u.1.card = 1) ∧
      ((quasiJohnsonLevel A u).val = 1 ↔ u.1.card = m) := by
  have hcard : A.card = 2 := by
    rw [hA]
    exact Finset.card_pair (Nat.ne_of_lt hm)
  let i₀ : Fin A.card := ⟨0, by omega⟩
  let i₁ : Fin A.card := ⟨1, by omega⟩
  have hi₀_mem : A.orderEmbOfFin rfl i₀ ∈ ({1, m} : Finset ℕ) :=
    hA ▸ Finset.orderEmbOfFin_mem A rfl i₀
  have hi₁_mem : A.orderEmbOfFin rfl i₁ ∈ ({1, m} : Finset ℕ) :=
    hA ▸ Finset.orderEmbOfFin_mem A rfl i₁
  have hlt : A.orderEmbOfFin rfl i₀ < A.orderEmbOfFin rfl i₁ :=
    (A.orderEmbOfFin rfl).lt_iff_lt.mpr (by change (0 : ℕ) < 1; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi₀_mem hi₁_mem
  have hi₀_eq : A.orderEmbOfFin rfl i₀ = 1 := by omega
  have hi₁_eq : A.orderEmbOfFin rfl i₁ = m := by omega
  constructor
  · constructor
    · intro h0
      have hfin : quasiJohnsonLevel A u = i₀ := Fin.ext h0
      rw [← orderEmbOfFin_quasiJohnsonLevel A u, hfin, hi₀_eq]
    · intro hu1
      have hfin : quasiJohnsonLevel A u = i₀ :=
        (A.orderEmbOfFin rfl).injective
          ((orderEmbOfFin_quasiJohnsonLevel A u).trans (hu1.trans hi₀_eq.symm))
      exact congrArg Fin.val hfin
  · constructor
    · intro h1
      have hfin : quasiJohnsonLevel A u = i₁ := Fin.ext h1
      rw [← orderEmbOfFin_quasiJohnsonLevel A u, hfin, hi₁_eq]
    · intro hum
      have hfin : quasiJohnsonLevel A u = i₁ :=
        (A.orderEmbOfFin rfl).injective
          ((orderEmbOfFin_quasiJohnsonLevel A u).trans (hum.trans hi₁_eq.symm))
      exact congrArg Fin.val hfin

/-- Level-indexed `{1, Fintype.card V - 1}` upward distinct-neighbor theorem from level `0` to
level `1`. -/
theorem exists_adj_quasiJohnsonGraph_level_zero_one_ne_pair {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset ℕ} (hn : 4 ≤ Fintype.card V) (hA : A = {1, Fintype.card V - 1})
    {u v : QuasiJohnsonVertex V A} (hu : (quasiJohnsonLevel A u).val = 0)
    (hv : (quasiJohnsonLevel A v).val = 0) (huv : u ≠ v) (s t : QuasiJohnsonVertex V A) :
    ∃ u' v' : QuasiJohnsonVertex V A,
      (quasiJohnsonLevel A u').val = 1 ∧ (quasiJohnsonLevel A v').val = 1 ∧
        u' ≠ s ∧ u' ≠ t ∧ v' ≠ s ∧ v' ≠ t ∧ u' ≠ v' ∧
        (quasiJohnsonGraph V A).Adj u u' ∧ (quasiJohnsonGraph V A).Adj v v' := by
  have hm : 1 < Fintype.card V - 1 := by omega
  have hu1 : u.1.card = 1 := ((level_pair_iff hm hA u).1).mp hu
  have hv1 : v.1.card = 1 := ((level_pair_iff hm hA v).1).mp hv
  obtain ⟨u', v', hu'_card, hv'_card, hu's, hu't, hv's, hv't, huv', hadj_u, hadj_v⟩ :=
    exists_adj_quasiJohnsonGraph_one_sub_one_ne_pair hn hA hu1 hv1 huv s t
  exact ⟨u', v', ((level_pair_iff hm hA u').2).mpr hu'_card,
    ((level_pair_iff hm hA v').2).mpr hv'_card,
    hu's, hu't, hv's, hv't, huv', hadj_u, hadj_v⟩

/-- Level-indexed `{1, Fintype.card V - 1}` downward distinct-neighbor theorem from level `1` to
level `0`. -/
theorem exists_adj_quasiJohnsonGraph_level_one_zero_ne_pair {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset ℕ} (hn : 4 ≤ Fintype.card V) (hA : A = {1, Fintype.card V - 1})
    {u v : QuasiJohnsonVertex V A} (hu : (quasiJohnsonLevel A u).val = 1)
    (hv : (quasiJohnsonLevel A v).val = 1) (huv : u ≠ v) (s t : QuasiJohnsonVertex V A) :
    ∃ u' v' : QuasiJohnsonVertex V A,
      (quasiJohnsonLevel A u').val = 0 ∧ (quasiJohnsonLevel A v').val = 0 ∧
        u' ≠ s ∧ u' ≠ t ∧ v' ≠ s ∧ v' ≠ t ∧ u' ≠ v' ∧
        (quasiJohnsonGraph V A).Adj u u' ∧ (quasiJohnsonGraph V A).Adj v v' := by
  have hm : 1 < Fintype.card V - 1 := by omega
  have hum : u.1.card = Fintype.card V - 1 := ((level_pair_iff hm hA u).2).mp hu
  have hvm : v.1.card = Fintype.card V - 1 := ((level_pair_iff hm hA v).2).mp hv
  obtain ⟨u', v', hu'_card, hv'_card, hu's, hu't, hv's, hv't, huv', hadj_u, hadj_v⟩ :=
    exists_adj_quasiJohnsonGraph_sub_one_one_ne_pair hn hA hum hvm huv s t
  exact ⟨u', v', ((level_pair_iff hm hA u').1).mpr hu'_card,
    ((level_pair_iff hm hA v').1).mpr hv'_card,
    hu's, hu't, hv's, hv't, huv', hadj_u, hadj_v⟩

/-- `Fin n` specialization of `exists_adj_quasiJohnsonGraph_succ_ne_pair`. -/
theorem exists_adj_quasiJohnsonGraph_fin_succ_ne_pair {n : ℕ} {A : Finset ℕ} (hn : 4 ≤ n)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a < n - 1) {p q : ℕ} (hpq : ConsecutiveIn A p q)
    {u v : QuasiJohnsonVertex (Fin n) A} (hu : u.1.card = p) (hv : v.1.card = p) (huv : u ≠ v)
    (s t : QuasiJohnsonVertex (Fin n) A) :
    ∃ u' v' : QuasiJohnsonVertex (Fin n) A,
      u'.1.card = q ∧ v'.1.card = q ∧ u' ≠ s ∧ u' ≠ t ∧ v' ≠ s ∧ v' ≠ t ∧ u' ≠ v' ∧
      (quasiJohnsonGraph (Fin n) A).Adj u u' ∧ (quasiJohnsonGraph (Fin n) A).Adj v v' :=
  exists_adj_quasiJohnsonGraph_succ_ne_pair ((Fintype.card_fin n).symm ▸ hn)
    (fun a ha ↦ (Fintype.card_fin n).symm ▸ hA a ha) hpq hu hv huv s t

/-- `Fin n` specialization of `exists_adj_quasiJohnsonGraph_pred_ne_pair`. -/
theorem exists_adj_quasiJohnsonGraph_fin_pred_ne_pair {n : ℕ} {A : Finset ℕ} (hn : 4 ≤ n)
    (hA : ∀ a ∈ A, 1 < a ∧ a ≤ n - 1) {p q : ℕ} (hpq : ConsecutiveIn A p q)
    {u v : QuasiJohnsonVertex (Fin n) A} (hu : u.1.card = q) (hv : v.1.card = q) (huv : u ≠ v)
    (s t : QuasiJohnsonVertex (Fin n) A) :
    ∃ u' v' : QuasiJohnsonVertex (Fin n) A,
      u'.1.card = p ∧ v'.1.card = p ∧ u' ≠ s ∧ u' ≠ t ∧ v' ≠ s ∧ v' ≠ t ∧ u' ≠ v' ∧
      (quasiJohnsonGraph (Fin n) A).Adj u u' ∧ (quasiJohnsonGraph (Fin n) A).Adj v v' :=
  exists_adj_quasiJohnsonGraph_pred_ne_pair ((Fintype.card_fin n).symm ▸ hn)
    (fun a ha ↦ (Fintype.card_fin n).symm ▸ hA a ha) hpq hu hv huv s t

/-- `Fin n` specialization of `exists_adj_quasiJohnsonGraph_one_sub_one_ne_pair`. -/
theorem exists_adj_quasiJohnsonGraph_fin_one_sub_one_ne_pair {n : ℕ} {A : Finset ℕ} (hn : 4 ≤ n)
    (hA : A = {1, n - 1}) {u v : QuasiJohnsonVertex (Fin n) A} (hu : u.1.card = 1)
    (hv : v.1.card = 1) (huv : u ≠ v) (s t : QuasiJohnsonVertex (Fin n) A) :
    ∃ u' v' : QuasiJohnsonVertex (Fin n) A,
      u'.1.card = n - 1 ∧ v'.1.card = n - 1 ∧
        u' ≠ s ∧ u' ≠ t ∧ v' ≠ s ∧ v' ≠ t ∧ u' ≠ v' ∧
        (quasiJohnsonGraph (Fin n) A).Adj u u' ∧ (quasiJohnsonGraph (Fin n) A).Adj v v' := by
  simpa [Fintype.card_fin] using
    exists_adj_quasiJohnsonGraph_one_sub_one_ne_pair ((Fintype.card_fin n).symm ▸ hn)
      ((Fintype.card_fin n).symm ▸ hA) hu hv huv s t

/-- `Fin n` specialization of `exists_adj_quasiJohnsonGraph_sub_one_one_ne_pair`. -/
theorem exists_adj_quasiJohnsonGraph_fin_sub_one_one_ne_pair {n : ℕ} {A : Finset ℕ} (hn : 4 ≤ n)
    (hA : A = {1, n - 1}) {u v : QuasiJohnsonVertex (Fin n) A} (hu : u.1.card = n - 1)
    (hv : v.1.card = n - 1) (huv : u ≠ v) (s t : QuasiJohnsonVertex (Fin n) A) :
    ∃ u' v' : QuasiJohnsonVertex (Fin n) A,
      u'.1.card = 1 ∧ v'.1.card = 1 ∧ u' ≠ s ∧ u' ≠ t ∧ v' ≠ s ∧ v' ≠ t ∧ u' ≠ v' ∧
      (quasiJohnsonGraph (Fin n) A).Adj u u' ∧ (quasiJohnsonGraph (Fin n) A).Adj v v' :=
  exists_adj_quasiJohnsonGraph_sub_one_one_ne_pair ((Fintype.card_fin n).symm ▸ hn)
    ((Fintype.card_fin n).symm ▸ hA) ((Fintype.card_fin n).symm ▸ hu)
    ((Fintype.card_fin n).symm ▸ hv) huv s t

/-- `Fin n` specialization of `exists_adj_quasiJohnsonGraph_pred_card_sub_one_ne_pair`. -/
theorem exists_adj_quasiJohnsonGraph_fin_pred_sub_one_ne_pair {n : ℕ} {A : Finset ℕ} (hn : 4 ≤ n)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n - 1) {p : ℕ} (hpq : ConsecutiveIn A p (n - 1))
    {u v : QuasiJohnsonVertex (Fin n) A} (hu : u.1.card = n - 1) (hv : v.1.card = n - 1)
    (huv : u ≠ v) (s t : QuasiJohnsonVertex (Fin n) A) :
    ∃ u' v' : QuasiJohnsonVertex (Fin n) A,
      u'.1.card = p ∧ v'.1.card = p ∧ u' ≠ s ∧ u' ≠ t ∧ v' ≠ s ∧ v' ≠ t ∧ u' ≠ v' ∧
      (quasiJohnsonGraph (Fin n) A).Adj u u' ∧ (quasiJohnsonGraph (Fin n) A).Adj v v' :=
  exists_adj_quasiJohnsonGraph_pred_card_sub_one_ne_pair ((Fintype.card_fin n).symm ▸ hn)
    (fun a ha ↦ (Fintype.card_fin n).symm ▸ hA a ha) ((Fintype.card_fin n).symm ▸ hpq)
    ((Fintype.card_fin n).symm ▸ hu) ((Fintype.card_fin n).symm ▸ hv) huv s t

/-- `Fin n` specialization of `exists_adj_quasiJohnsonGraph_level_succ_ne_pair`. -/
theorem exists_adj_quasiJohnsonGraph_fin_level_succ_ne_pair {n : ℕ} {A : Finset ℕ} (hn : 4 ≤ n)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a < n - 1) {u v : QuasiJohnsonVertex (Fin n) A}
    (huv_lvl : quasiJohnsonLevel A u = quasiJohnsonLevel A v)
    (hi : (quasiJohnsonLevel A u).val + 1 < A.card) (huv : u ≠ v)
    (s t : QuasiJohnsonVertex (Fin n) A) :
    ∃ u' v' : QuasiJohnsonVertex (Fin n) A,
      (quasiJohnsonLevel A u').val = (quasiJohnsonLevel A u).val + 1 ∧
        (quasiJohnsonLevel A v').val = (quasiJohnsonLevel A u).val + 1 ∧
        u' ≠ s ∧ u' ≠ t ∧ v' ≠ s ∧ v' ≠ t ∧ u' ≠ v' ∧
        (quasiJohnsonGraph (Fin n) A).Adj u u' ∧ (quasiJohnsonGraph (Fin n) A).Adj v v' :=
  exists_adj_quasiJohnsonGraph_level_succ_ne_pair ((Fintype.card_fin n).symm ▸ hn)
    (fun a ha ↦ (Fintype.card_fin n).symm ▸ hA a ha) huv_lvl hi huv s t

/-- `Fin n` specialization of `exists_adj_quasiJohnsonGraph_level_pred_ne_pair`. -/
theorem exists_adj_quasiJohnsonGraph_fin_level_pred_ne_pair {n : ℕ} {A : Finset ℕ} (hn : 4 ≤ n)
    (hA : ∀ a ∈ A, 1 < a ∧ a ≤ n - 1) {u v : QuasiJohnsonVertex (Fin n) A}
    (huv_lvl : quasiJohnsonLevel A u = quasiJohnsonLevel A v)
    (hi : 0 < (quasiJohnsonLevel A u).val) (huv : u ≠ v)
    (s t : QuasiJohnsonVertex (Fin n) A) :
    ∃ u' v' : QuasiJohnsonVertex (Fin n) A,
      (quasiJohnsonLevel A u').val + 1 = (quasiJohnsonLevel A u).val ∧
        (quasiJohnsonLevel A v').val + 1 = (quasiJohnsonLevel A u).val ∧
        u' ≠ s ∧ u' ≠ t ∧ v' ≠ s ∧ v' ≠ t ∧ u' ≠ v' ∧
        (quasiJohnsonGraph (Fin n) A).Adj u u' ∧ (quasiJohnsonGraph (Fin n) A).Adj v v' :=
  exists_adj_quasiJohnsonGraph_level_pred_ne_pair ((Fintype.card_fin n).symm ▸ hn)
    (fun a ha ↦ (Fintype.card_fin n).symm ▸ hA a ha) huv_lvl hi huv s t

/-- `Fin n` specialization of `exists_adj_quasiJohnsonGraph_level_zero_one_ne_pair`. -/
theorem exists_adj_quasiJohnsonGraph_fin_level_zero_one_ne_pair {n : ℕ} {A : Finset ℕ}
    (hn : 4 ≤ n) (hA : A = {1, n - 1}) {u v : QuasiJohnsonVertex (Fin n) A}
    (hu : (quasiJohnsonLevel A u).val = 0) (hv : (quasiJohnsonLevel A v).val = 0) (huv : u ≠ v)
    (s t : QuasiJohnsonVertex (Fin n) A) :
    ∃ u' v' : QuasiJohnsonVertex (Fin n) A,
      (quasiJohnsonLevel A u').val = 1 ∧ (quasiJohnsonLevel A v').val = 1 ∧
        u' ≠ s ∧ u' ≠ t ∧ v' ≠ s ∧ v' ≠ t ∧ u' ≠ v' ∧
        (quasiJohnsonGraph (Fin n) A).Adj u u' ∧ (quasiJohnsonGraph (Fin n) A).Adj v v' :=
  exists_adj_quasiJohnsonGraph_level_zero_one_ne_pair ((Fintype.card_fin n).symm ▸ hn)
    ((Fintype.card_fin n).symm ▸ hA) hu hv huv s t

/-- `Fin n` specialization of `exists_adj_quasiJohnsonGraph_level_one_zero_ne_pair`. -/
theorem exists_adj_quasiJohnsonGraph_fin_level_one_zero_ne_pair {n : ℕ} {A : Finset ℕ}
    (hn : 4 ≤ n) (hA : A = {1, n - 1}) {u v : QuasiJohnsonVertex (Fin n) A}
    (hu : (quasiJohnsonLevel A u).val = 1) (hv : (quasiJohnsonLevel A v).val = 1) (huv : u ≠ v)
    (s t : QuasiJohnsonVertex (Fin n) A) :
    ∃ u' v' : QuasiJohnsonVertex (Fin n) A,
      (quasiJohnsonLevel A u').val = 0 ∧ (quasiJohnsonLevel A v').val = 0 ∧
        u' ≠ s ∧ u' ≠ t ∧ v' ≠ s ∧ v' ≠ t ∧ u' ≠ v' ∧
        (quasiJohnsonGraph (Fin n) A).Adj u u' ∧ (quasiJohnsonGraph (Fin n) A).Adj v v' :=
  exists_adj_quasiJohnsonGraph_level_one_zero_ne_pair ((Fintype.card_fin n).symm ▸ hn)
    ((Fintype.card_fin n).symm ▸ hA) hu hv huv s t

end PairedForbiddenNeighbors

/-! ### 5. Sharpness Counterexamples and Intended-Domain Non-Vacuity Witnesses -/

section SharpnessAndWitnesses

/-- Necessity of the strict upper bound `q < Fintype.card V - 1` for upward paired neighbor
avoidance beyond `{1, n - 1}`: in `quasiJohnsonGraph (Fin 4) {1, 2, 3}`, `{0, 1}` in level `2` has
only two neighbors `{0, 1, 2}` and `{0, 1, 3}` in level `3`, so no neighbor in level `3` avoids
both `{0, 1, 2}` and `{0, 1, 3}`. -/
theorem not_forall_exists_adj_quasiJohnsonGraph_fin_four_succ_ne_two :
    ∃ u v s t : QuasiJohnsonVertex (Fin 4) {1, 2, 3},
      u.1.card = 2 ∧ v.1.card = 2 ∧ u ≠ v ∧ s ≠ t ∧
        ¬ ∃ u' : QuasiJohnsonVertex (Fin 4) {1, 2, 3},
          u'.1.card = 3 ∧ u' ≠ s ∧ u' ≠ t ∧
            (quasiJohnsonGraph (Fin 4) {1, 2, 3}).Adj u u' := by
  let u : QuasiJohnsonVertex (Fin 4) {1, 2, 3} := ⟨{0, 1}, by decide⟩
  let v : QuasiJohnsonVertex (Fin 4) {1, 2, 3} := ⟨{0, 2}, by decide⟩
  let s : QuasiJohnsonVertex (Fin 4) {1, 2, 3} := ⟨{0, 1, 2}, by decide⟩
  let t : QuasiJohnsonVertex (Fin 4) {1, 2, 3} := ⟨{0, 1, 3}, by decide⟩
  refine ⟨u, v, s, t, by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨u', hu'3, hu's, hu't, hadj⟩
  have hcons : ConsecutiveIn ({1, 2, 3} : Finset ℕ) u.1.card u'.1.card := by
    rw [hu'3]
    decide
  have hsub : ({0, 1} : Finset (Fin 4)) ⊆ u'.1 :=
    (quasiJohnsonGraph_adj_of_consecutiveIn hcons).mp hadj
  have h0 : (0 : Fin 4) ∈ u'.1 := hsub (by decide)
  have h1 : (1 : Fin 4) ∈ u'.1 := hsub (by decide)
  have h2_or_3 : (2 : Fin 4) ∈ u'.1 ∨ (3 : Fin 4) ∈ u'.1 := by
    by_contra hnone
    push Not at hnone
    have hle : u'.1 ⊆ ({0, 1} : Finset (Fin 4)) := by
      intro x hx
      fin_cases x
      · decide
      · decide
      · exact (hnone.1 hx).elim
      · exact (hnone.2 hx).elim
    have hc := Finset.card_le_card hle
    rw [hu'3] at hc
    exact absurd hc (by decide)
  rcases h2_or_3 with h2 | h3
  · have hsub_s : s.1 ⊆ u'.1 := by
      intro x hx
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    exact hu's (Subtype.ext (Finset.eq_of_subset_of_card_le hsub_s (by rw [hu'3]; decide)).symm)
  · have hsub_t : t.1 ⊆ u'.1 := by
      intro x hx
      simp only [t, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    exact hu't (Subtype.ext (Finset.eq_of_subset_of_card_le hsub_t (by rw [hu'3]; decide)).symm)

/-- Necessity of `4 ≤ n` for the two-level `{1, n - 1}` paired neighbor property: on `Fin 3` with
`A = {1, 2}`, the singleton `{0}` has only two supersets `{0, 1}` and `{0, 2}` of size `2`, so no
neighbor in level `2` avoids both `{0, 1}` and `{0, 2}`. -/
theorem not_forall_exists_adj_quasiJohnsonGraph_fin_three_one_two :
    ∃ u v s t : QuasiJohnsonVertex (Fin 3) {1, 2},
      u.1.card = 1 ∧ v.1.card = 1 ∧ u ≠ v ∧ s ≠ t ∧
        ¬ ∃ u' : QuasiJohnsonVertex (Fin 3) {1, 2},
          u'.1.card = 2 ∧ u' ≠ s ∧ u' ≠ t ∧
            (quasiJohnsonGraph (Fin 3) {1, 2}).Adj u u' := by
  let u : QuasiJohnsonVertex (Fin 3) {1, 2} := ⟨{0}, by decide⟩
  let v : QuasiJohnsonVertex (Fin 3) {1, 2} := ⟨{1}, by decide⟩
  let s : QuasiJohnsonVertex (Fin 3) {1, 2} := ⟨{0, 1}, by decide⟩
  let t : QuasiJohnsonVertex (Fin 3) {1, 2} := ⟨{0, 2}, by decide⟩
  refine ⟨u, v, s, t, by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨u', hu'2, hu's, hu't, hadj⟩
  have hcons : ConsecutiveIn ({1, 2} : Finset ℕ) u.1.card u'.1.card := by
    rw [hu'2]
    decide
  have hsub : ({0} : Finset (Fin 3)) ⊆ u'.1 :=
    (quasiJohnsonGraph_adj_of_consecutiveIn hcons).mp hadj
  have h0 : (0 : Fin 3) ∈ u'.1 := hsub (by decide)
  have h1_or_2 : (1 : Fin 3) ∈ u'.1 ∨ (2 : Fin 3) ∈ u'.1 := by
    by_contra hnone
    push Not at hnone
    have hle : u'.1 ⊆ ({0} : Finset (Fin 3)) := by
      intro x hx
      fin_cases x
      · decide
      · exact (hnone.1 hx).elim
      · exact (hnone.2 hx).elim
    have hc := Finset.card_le_card hle
    rw [hu'2] at hc
    exact absurd hc (by decide)
  rcases h1_or_2 with h1 | h2
  · have hsub_s : s.1 ⊆ u'.1 := by
      intro x hx
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact hu's (Subtype.ext (Finset.eq_of_subset_of_card_le hsub_s (by rw [hu'2]; decide)).symm)
  · have hsub_t : t.1 ⊆ u'.1 := by
      intro x hx
      simp only [t, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact hu't (Subtype.ext (Finset.eq_of_subset_of_card_le hsub_t (by rw [hu'2]; decide)).symm)

/-- Concrete intended-domain non-vacuity witness on the 3-level quasi-Johnson graph
`quasiJohnsonGraph (Fin 5) {1, 2, 3}` (`1 ≤ a < 5 - 1 = 4` for all `a ∈ {1, 2, 3}`): distinct
2-element subsets `{0, 1}` and `{0, 2}` admit distinct neighbors in level `3` avoiding any two
prescribed vertices `s` and `t`. -/
theorem exists_adj_quasiJohnsonGraph_fin_five_one_two_three_witness
    (s t : QuasiJohnsonVertex (Fin 5) {1, 2, 3}) :
    let u : QuasiJohnsonVertex (Fin 5) {1, 2, 3} := ⟨{0, 1}, by decide⟩
    let v : QuasiJohnsonVertex (Fin 5) {1, 2, 3} := ⟨{0, 2}, by decide⟩
    ∃ u' v' : QuasiJohnsonVertex (Fin 5) {1, 2, 3},
      u'.1.card = 3 ∧ v'.1.card = 3 ∧ u' ≠ s ∧ u' ≠ t ∧ v' ≠ s ∧ v' ≠ t ∧ u' ≠ v' ∧
      (quasiJohnsonGraph (Fin 5) {1, 2, 3}).Adj u u' ∧
      (quasiJohnsonGraph (Fin 5) {1, 2, 3}).Adj v v' :=
  exists_adj_quasiJohnsonGraph_fin_succ_ne_pair (by decide : 4 ≤ 5) (by decide)
    (by decide : ConsecutiveIn ({1, 2, 3} : Finset ℕ) 2 3) (by decide) (by decide) (by decide) s t

end SharpnessAndWitnesses

end Papers.arxiv_2507_15463
