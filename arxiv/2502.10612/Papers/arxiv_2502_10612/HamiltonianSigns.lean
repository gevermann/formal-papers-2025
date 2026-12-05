module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyong Yan, "Hamiltonian Cycles in Signed
   and Multisigned Complete Graphs", arXiv:2502.10612 (v1), https://arxiv.org/abs/2502.10612v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10612.Hourglass

/-!
# Hamiltonian Cycles in Signed and Multisigned Complete Graphs

This module formalizes the balance characterization, the Consistent Triangle Multisign Lemma,
and the complete classification of Hamiltonian cycle signs and multisigns in signed and
multisigned complete graphs from Xiyong Yan, "Hamiltonian Cycles in Signed and Multisigned
Complete Graphs" (`arXiv:2502.10612v1`), under standard Lean axioms:

1. **Characterization of unbalanced complete graphs**: A multisigned complete graph on `V` is
   unbalanced if and only if it contains a triangle (`3`-clique) with non-identity multisign,
   established without finiteness or decidable-equality assumptions on `V`, together with the
   complementary balanced equivalence and signed specializations (`-1` / `+1` triangles).
2. **Consistent Triangle Multisign Lemma**: In a multisigned complete graph on `n ≥ 4` vertices,
   if all Hamiltonian cycles share the same multisign, then any two triangles sharing an edge
   have equal multisigns (by the Hourglass Lemma), and hence by set-difference induction all
   triangles have equal multisigns.
3. **Classification of Hamiltonian cycle multisigns and signs**: Complete equivalences between
   uniform or mixed Hamiltonian cycle multisigns (and ordinary signs) and uniform or mixed
   triangle multisigns (and ordinary signs) together with the parity of `Fintype.card V` when
   `4 ≤ Fintype.card V`.
4. **Non-vacuity witnesses on $K_4$ and $K_5$**: Concrete intended-domain edge labelings on
   `Fin 5` ($K_5$, odd order) and `Fin 4` ($K_4$, even order) witnessing all main-theorem
   regimes for both `2`-component multisigns and `ℤˣ`-valued signs.

## Main declarations

* **Unbalanced and balanced characterizations (`Section 4`)**:
  `not_isMultisignBalanced_iff_exists_triangle`, `isMultisignBalanced_iff_forall_triangle`,
  `not_isBalanced_iff_exists_neg_triangle`, `isBalanced_iff_forall_pos_triangle`.
* **Consistent Triangle Multisign Lemma (`Section 4`)**:
  `triangleMultisign_eq_of_shared_edge`, `triangleMultisign_eq_of_forall_isHamiltonianCycle_eq`,
  `triangleSign_eq_of_forall_isHamiltonianCycle_eq`.
* **Multisigned complete graph classification (`Section 5`)**:
  `exists_is3Clique_completeGraph`, `exists_isHamiltonianCycle_completeGraph`,
  `walkMultisign_eq_pow_of_forall_triangle`,
  `forall_isHamiltonianCycle_walkMultisign_eq_of_ne_one_iff`,
  `forall_isHamiltonianCycle_walkMultisign_eq_one_iff`,
  `exists_isHamiltonianCycle_walkMultisign_ne_iff`.
* **Signed complete graph classification (`Section 5`)**:
  `forall_isHamiltonianCycle_sign_eq_neg_one_iff`,
  `forall_isHamiltonianCycle_sign_eq_one_iff`,
  `exists_pos_and_neg_isHamiltonianCycle_iff`.
* **Concrete intended-domain witnesses (`Fin 4` and `Fin 5`)**:
  `sampleMultisign`, `constEdgeLabeling`, `singleNegEdgeLabeling`, `twoEdgeMultisignLabeling`,
  `fin5_const_sampleMultisign_regime`, `fin4_const_sampleMultisign_regime`,
  `fin5_and_fin4_const_neg_sign_regimes`, `fin4_singleNeg_both_hamiltonian_signs`,
  `fin4_twoEdge_distinct_hamiltonian_multisigns`.

## Source correspondence

Corresponds to `article..tex` (`arXiv:2502.10612v1`):

* **Section 4, Lemma 4.2**: `not_isMultisignBalanced_iff_exists_triangle`,
  `isMultisignBalanced_iff_forall_triangle`, `not_isBalanced_iff_exists_neg_triangle`,
  `isBalanced_iff_forall_pos_triangle`.
* **Section 4, Lemma 4.3 (`\label{cor1}`, Consistent Triangle Multisign Lemma)**:
  `triangleMultisign_eq_of_shared_edge`, `triangleMultisign_eq_of_forall_isHamiltonianCycle_eq`,
  `triangleSign_eq_of_forall_isHamiltonianCycle_eq`.
* **Section 5, Theorem 5.1**: `forall_isHamiltonianCycle_sign_eq_neg_one_iff`,
  `forall_isHamiltonianCycle_sign_eq_one_iff`, `exists_pos_and_neg_isHamiltonianCycle_iff`.
* **Section 5, Theorem 5.2**:
  `forall_isHamiltonianCycle_walkMultisign_eq_of_ne_one_iff`,
  `forall_isHamiltonianCycle_walkMultisign_eq_one_iff`,
  `exists_isHamiltonianCycle_walkMultisign_ne_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open SimpleGraph

namespace Papers.arxiv_2502_10612

/-! ### 1. Characterization of Unbalanced and Balanced Complete Graphs -/

section BalanceCharacterization

/-- A multisigned complete graph on `V` is unbalanced if and only if it contains a triangle
(`3`-clique) whose multisign is not `1`. -/
theorem not_isMultisignBalanced_iff_exists_triangle {V : Type*} {m : ℕ}
    (σ : (completeGraph V).EdgeLabeling (MultisignGroup m)) :
    ¬ IsMultisignBalanced σ ↔
      ∃ (t : Finset V) (ht : (completeGraph V).IsNClique 3 t), triangleMultisign σ ht ≠ 1 := by
  rw [isMultisignBalanced_def]
  push Not
  constructor
  · rintro ⟨u, c, hc, hne⟩
    by_contra h_all
    push Not at h_all
    apply hne
    rw [walkMultisign_eq_prod_fanTriangle_of_isCycle σ hc]
    exact Finset.prod_eq_one fun r _ ↦ h_all _ _
  · rintro ⟨t, ht, hne⟩
    obtain ⟨u, c, hc, _, hmul⟩ := exists_isCycle_length_three_walkMultisign_eq σ ht
    exact ⟨u, c, hc, by rw [hmul]; exact hne⟩

/-- A multisigned complete graph on `V` is balanced if and only if every triangle (`3`-clique)
has multisign `1`. -/
theorem isMultisignBalanced_iff_forall_triangle {V : Type*} {m : ℕ}
    (σ : (completeGraph V).EdgeLabeling (MultisignGroup m)) :
    IsMultisignBalanced σ ↔
      ∀ ⦃t : Finset V⦄ (ht : (completeGraph V).IsNClique 3 t), triangleMultisign σ ht = 1 := by
  rw [← not_iff_not, not_isMultisignBalanced_iff_exists_triangle]
  push Not
  rfl

/-- A signed complete graph on `V` is unbalanced if and only if it contains a negative triangle
(`3`-clique with sign `-1`). -/
theorem not_isBalanced_iff_exists_neg_triangle {V : Type*}
    (σ : (completeGraph V).EdgeLabeling ℤˣ) :
    ¬ SimpleGraph.IsBalanced σ ↔
      ∃ (t : Finset V) (ht : (completeGraph V).IsNClique 3 t), triangleSign σ ht = -1 := by
  rw [← isMultisignBalanced_toSingletonMultisign_iff,
    not_isMultisignBalanced_iff_exists_triangle]
  refine exists_congr fun t ↦ exists_congr fun ht ↦ ?_
  rw [triangleMultisign_toSingletonMultisign]
  rcases Int.units_eq_one_or (triangleSign σ ht) with h | h
  · rw [h]
    exact ⟨fun hne ↦ (hne (funext fun _ ↦ rfl)).elim, fun h1 ↦ by simp at h1⟩
  · rw [h]
    exact ⟨fun _ ↦ rfl, fun _ hfun ↦ by have h0 := congrFun hfun 0; simp at h0⟩

/-- A signed complete graph on `V` is balanced if and only if every triangle (`3`-clique) is
positive (`triangleSign σ ht = 1`). -/
theorem isBalanced_iff_forall_pos_triangle {V : Type*}
    (σ : (completeGraph V).EdgeLabeling ℤˣ) :
    SimpleGraph.IsBalanced σ ↔
      ∀ ⦃t : Finset V⦄ (ht : (completeGraph V).IsNClique 3 t), triangleSign σ ht = 1 := by
  rw [← isMultisignBalanced_toSingletonMultisign_iff, isMultisignBalanced_iff_forall_triangle]
  refine forall_congr' fun t ↦ forall_congr' fun ht ↦ ?_
  rw [triangleMultisign_toSingletonMultisign]
  exact ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩

end BalanceCharacterization

/-! ### 2. Consistent Triangle Multisign Lemma -/

section ConsistentTriangleMultisign

/-- Extends an injective `4`-tuple `(l, m', p, q)` in a finite type `V` with `4 ≤ Fintype.card V`
to a full bijection `v : Fin (Fintype.card V) ≃ V` sending `0, 1, 2, 3` to `l, m', p, q`. -/
private noncomputable def extendFourVertices {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 4 ≤ Fintype.card V) {l m' p q : V} (hlm : l ≠ m') (hlp : l ≠ p) (hlq : l ≠ q)
    (hmp : m' ≠ p) (hmq : m' ≠ q) (hpq : p ≠ q) :
    {v : Fin (Fintype.card V) ≃ V //
      v ⟨0, by lia⟩ = l ∧ v ⟨1, by lia⟩ = m' ∧ v ⟨2, by lia⟩ = p ∧ v ⟨3, by lia⟩ = q} := by
  let S : Finset V := {l, m', p, q}
  have hcardS : S.card = 4 := by
    simp [S, hlm, hlp, hlq, hmp, hmq, hpq]
  let f0 : Fin 4 → S := fun i ↦ match i with
    | ⟨0, _⟩ => ⟨l, by simp [S]⟩
    | ⟨1, _⟩ => ⟨m', by simp [S]⟩
    | ⟨2, _⟩ => ⟨p, by simp [S]⟩
    | ⟨3, _⟩ => ⟨q, by simp [S]⟩
  have hf0_inj : Function.Injective f0 := by
    intro i j hij
    have hval : (f0 i).1 = (f0 j).1 := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp [f0] at hval ⊢ <;> tauto
  let eS : Fin 4 ≃ S := Equiv.ofBijective f0
    ((Fintype.bijective_iff_injective_and_card f0).mpr
      ⟨hf0_inj, by rw [Fintype.card_fin, Fintype.card_coe, hcardS]⟩)
  have hcardSc : Fintype.card {x : V // x ∉ S} = Fintype.card V - 4 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hcardS]
  let eSc : Fin (Fintype.card V - 4) ≃ {x : V // x ∉ S} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcardSc])
  let splitFin : Fin (Fintype.card V) ≃ Fin 4 ⊕ Fin (Fintype.card V - 4) :=
    (finCongr (show Fintype.card V = 4 + (Fintype.card V - 4) by lia)).trans
      finSumFinEquiv.symm
  let sumV : {x : V // x ∈ S} ⊕ {x : V // x ∉ S} ≃ V := Equiv.sumCompl (· ∈ S)
  let v : Fin (Fintype.card V) ≃ V :=
    splitFin.trans ((Equiv.sumCongr eS eSc).trans sumV)
  have hv_lt : ∀ (k : ℕ) (hk : k < 4),
      v ⟨k, by lia⟩ = (f0 ⟨k, hk⟩).1 := by
    intro k hk
    have hsplit : splitFin ⟨k, by lia⟩ = Sum.inl ⟨k, hk⟩ := by
      apply splitFin.symm.injective
      rw [Equiv.symm_apply_apply]
      simp [splitFin, finCongr]
    simp [v, hsplit, eS, sumV]
  exact ⟨v, hv_lt 0 (by decide), hv_lt 1 (by decide), hv_lt 2 (by decide), hv_lt 3 (by decide)⟩

/-- Shared-edge step for the Consistent Triangle Multisign Lemma: in a multisigned complete graph
on `V` with `4 ≤ Fintype.card V`, if all Hamiltonian cycles have equal multisign, then for any
four pairwise distinct vertices `l, m', p, q`, the triangles `{l, m', q}` and `{l, p, q}` sharing
the edge `{l, q}` have the same multisign. -/
theorem triangleMultisign_eq_of_shared_edge {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (σ : (completeGraph V).EdgeLabeling (MultisignGroup m)) (hn : 4 ≤ Fintype.card V)
    (hH : ∀ ⦃u₁ : V⦄ (c₁ : (completeGraph V).Walk u₁ u₁) ⦃u₂ : V⦄
      (c₂ : (completeGraph V).Walk u₂ u₂),
      c₁.IsHamiltonianCycle → c₂.IsHamiltonianCycle →
        walkMultisign σ c₁ = walkMultisign σ c₂)
    {l m' p q : V} (hlm : l ≠ m') (hlp : l ≠ p) (hlq : l ≠ q)
    (hmp : m' ≠ p) (hmq : m' ≠ q) (hpq : p ≠ q)
    (ht₁ : (completeGraph V).IsNClique 3 {l, m', q})
    (ht₂ : (completeGraph V).IsNClique 3 {l, p, q}) :
    triangleMultisign σ ht₁ = triangleMultisign σ ht₂ := by
  obtain ⟨v, hv0, hv1, hv2, hv3⟩ := extendFourVertices hn hlm hlp hlq hmp hmq hpq
  let i : Fin (Fintype.card V) := ⟨0, by lia⟩
  let j : Fin (Fintype.card V) := ⟨2, by lia⟩
  have hij : i < j := by change (0 : ℕ) < 2; decide
  have hci : cycSucc i = ⟨1, by lia⟩ := Fin.ext (cycSucc_val_of_lt (by change 0 + 1 < _; lia))
  have hcj : cycSucc j = ⟨3, by lia⟩ := Fin.ext (cycSucc_val_of_lt (by change 2 + 1 < _; lia))
  have hdist : [v i, v (cycSucc i), v j, v (cycSucc j)].Nodup := by
    rw [hci, hcj]
    change [v ⟨0, by lia⟩, v ⟨1, by lia⟩, v ⟨2, by lia⟩, v ⟨3, by lia⟩].Nodup
    rw [hv0, hv1, hv2, hv3]
    simp [hlm, hlp, hlq, hmp, hmq, hpq]
  have hn3 : 3 ≤ Fintype.card V :=
    Nat.le_trans (by decide) (four_le_of_hourglass_nodup v hdist)
  have hwalk_eq :
      walkMultisign σ (vertexCycle hn3 v.injective) =
        walkMultisign σ (vertexCycle hn3 (twoOptEquiv v i j).injective) :=
    hH _ _ (isHamiltonianCycle_vertexCycle hn3 v)
      (isHamiltonianCycle_twoOptEquiv hn3 v i j)
  have hhour := (hourglass_walkMultisign_eq_iff σ v hij hdist).mp hwalk_eq
  have hget : ∀ {x y x' y' : V} (hx : x = x') (hy : y = y')
      (hxy : (completeGraph V).Adj x y) (hxy' : (completeGraph V).Adj x' y'),
      σ.get x y hxy = σ.get x' y' hxy' := by
    intro x y x' y' hx hy _ _; subst hx hy; rfl
  have hvi : v i = l := hv0
  have hvci : v (cycSucc i) = m' := (congrArg v hci).trans hv1
  have hvj : v j = p := hv2
  have hvcj : v (cycSucc j) = q := (congrArg v hcj).trans hv3
  have heq4 :
      σ.get l m' hlm * σ.get p q hpq = σ.get l p hlp * σ.get m' q hmq := by
    calc
      σ.get l m' hlm * σ.get p q hpq
        = σ.get (v i) (v (cycSucc i))
            (by simp only [List.nodup_cons, List.mem_cons] at hdist; tauto) *
          σ.get (v j) (v (cycSucc j))
            (by simp only [List.nodup_cons, List.mem_cons] at hdist; tauto) :=
          congrArg₂ (· * ·) (hget hvi.symm hvci.symm _ _) (hget hvj.symm hvcj.symm _ _)
      _ = σ.get (v i) (v j)
            (by simp only [List.nodup_cons, List.mem_cons] at hdist; tauto) *
          σ.get (v (cycSucc i)) (v (cycSucc j))
            (by simp only [List.nodup_cons, List.mem_cons] at hdist; tauto) := hhour
      _ = σ.get l p hlp * σ.get m' q hmq :=
          congrArg₂ (· * ·) (hget hvi hvj _ _) (hget hvci hvcj _ _)
  rw [triangleMultisign_triple σ hlm hmq hlq ht₁,
    triangleMultisign_triple σ hlp hpq hlq ht₂]
  calc
    σ.get l m' hlm * σ.get m' q hmq * σ.get l q hlq
      = σ.get l m' hlm * σ.get m' q hmq * (σ.get p q hpq * σ.get p q hpq) *
          σ.get l q hlq := by rw [multisign_mul_self, mul_one]
    _ = (σ.get l m' hlm * σ.get p q hpq) * σ.get m' q hmq * σ.get p q hpq *
          σ.get l q hlq := by ac_rfl
    _ = (σ.get l p hlp * σ.get m' q hmq) * σ.get m' q hmq * σ.get p q hpq *
          σ.get l q hlq := by rw [heq4]
    _ = σ.get l p hlp * (σ.get m' q hmq * σ.get m' q hmq) * σ.get p q hpq *
          σ.get l q hlq := by ac_rfl
    _ = σ.get l p hlp * σ.get p q hpq * σ.get l q hlq := by rw [multisign_mul_self, mul_one]

/-- **Consistent Triangle Multisign Lemma**: in a multisigned complete graph on `V` with
`4 ≤ Fintype.card V`, if all Hamiltonian cycles have the same multisign, then any two triangles
(`3`-cliques) have the same multisign. -/
theorem triangleMultisign_eq_of_forall_isHamiltonianCycle_eq {V : Type*} [Fintype V]
    [DecidableEq V] {m : ℕ} (σ : (completeGraph V).EdgeLabeling (MultisignGroup m))
    (hn : 4 ≤ Fintype.card V)
    (hH : ∀ ⦃u₁ : V⦄ (c₁ : (completeGraph V).Walk u₁ u₁) ⦃u₂ : V⦄
      (c₂ : (completeGraph V).Walk u₂ u₂),
      c₁.IsHamiltonianCycle → c₂.IsHamiltonianCycle →
        walkMultisign σ c₁ = walkMultisign σ c₂)
    ⦃t₁ t₂ : Finset V⦄ (ht₁ : (completeGraph V).IsNClique 3 t₁)
    (ht₂ : (completeGraph V).IsNClique 3 t₂) :
    triangleMultisign σ ht₁ = triangleMultisign σ ht₂ := by
  suffices hstep : ∀ (d : ℕ) ⦃s₁ s₂ : Finset V⦄
      (hs₁ : (completeGraph V).IsNClique 3 s₁) (hs₂ : (completeGraph V).IsNClique 3 s₂),
      (s₁ \ s₂).card = d → triangleMultisign σ hs₁ = triangleMultisign σ hs₂ from
    hstep (t₁ \ t₂).card ht₁ ht₂ rfl
  intro d
  induction d with
  | zero =>
    intro s₁ s₂ hs₁ hs₂ hd
    have hsub : s₁ ⊆ s₂ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hd)
    have heq : s₁ = s₂ := Finset.eq_of_subset_of_card_le hsub (by rw [hs₁.2, hs₂.2])
    exact triangleMultisign_congr σ heq
  | succ d ih =>
    intro s₁ s₂ hs₁ hs₂ hd
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (s₁ \ s₂).card by lia)
    rw [Finset.mem_sdiff] at hx
    obtain ⟨hx1, hx2⟩ := hx
    have hnot_sub : ¬ s₂ ⊆ s₁ := by
      intro hsub
      have heq : s₂ = s₁ := Finset.eq_of_subset_of_card_le hsub (by rw [hs₁.2, hs₂.2])
      exact hx2 (heq ▸ hx1)
    obtain ⟨y, hy2, hy1⟩ := Finset.not_subset.mp hnot_sub
    have hcard_er : (s₁.erase x).card = 2 := by
      rw [Finset.card_erase_of_mem hx1, hs₁.2]
    obtain ⟨a, b, hab, her_eq⟩ := Finset.card_eq_two.mp hcard_er
    have ha_er : a ∈ s₁.erase x := by rw [her_eq]; simp
    have hb_er : b ∈ s₁.erase x := by rw [her_eq]; simp
    have ha_s1 : a ∈ s₁ := Finset.mem_of_mem_erase ha_er
    have hb_s1 : b ∈ s₁ := Finset.mem_of_mem_erase hb_er
    have hax : a ≠ x := Finset.ne_of_mem_erase ha_er
    have hbx : b ≠ x := Finset.ne_of_mem_erase hb_er
    have hay : a ≠ y := fun h ↦ hy1 (h ▸ ha_s1)
    have hby : b ≠ y := fun h ↦ hy1 (h ▸ hb_s1)
    have hxy : x ≠ y := fun h ↦ hx2 (h ▸ hy2)
    have hs1_eq : s₁ = {a, x, b} := by
      calc
        s₁ = insert x (s₁.erase x) := (Finset.insert_erase hx1).symm
        _ = insert x {a, b} := by rw [her_eq]
        _ = {a, x, b} := by ext z; simp; tauto
    let s₁' : Finset V := {a, y, b}
    have hs1_tri : (completeGraph V).IsNClique 3 {a, x, b} :=
      SimpleGraph.is3Clique_triple_iff.mpr ⟨hax, hab, hbx.symm⟩
    have hs1'_tri : (completeGraph V).IsNClique 3 s₁' :=
      SimpleGraph.is3Clique_triple_iff.mpr ⟨hay, hab, hby.symm⟩
    have hshared : triangleMultisign σ hs₁ = triangleMultisign σ hs1'_tri := by
      rw [triangleMultisign_congr σ hs1_eq (ht₂ := hs1_tri)]
      exact triangleMultisign_eq_of_shared_edge σ hn hH hax hay hab hxy hbx.symm hby.symm
        hs1_tri hs1'_tri
    have hsdiff_eq : s₁' \ s₂ = (s₁ \ s₂).erase x := by
      ext z
      simp only [s₁', hs1_eq, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨ rfl | rfl | rfl, hz2 ⟩
        · exact ⟨hax, Or.inl rfl, hz2⟩
        · exact (hz2 hy2).elim
        · exact ⟨hbx, Or.inr (Or.inr rfl), hz2⟩
      · rintro ⟨hzx, rfl | rfl | rfl, hz2⟩
        · exact ⟨Or.inl rfl, hz2⟩
        · exact (hzx rfl).elim
        · exact ⟨Or.inr (Or.inr rfl), hz2⟩
    have hd' : (s₁' \ s₂).card = d := by
      rw [hsdiff_eq, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hx1, hx2⟩), hd]
      rfl
    exact hshared.trans (ih hs1'_tri hs₂ hd')

/-- Signed specialization of the Consistent Triangle Multisign Lemma: in a signed complete graph
on `V` with `4 ≤ Fintype.card V`, if all Hamiltonian cycles have the same sign, then all triangles
have the same sign. -/
theorem triangleSign_eq_of_forall_isHamiltonianCycle_eq {V : Type*} [Fintype V] [DecidableEq V]
    (σ : (completeGraph V).EdgeLabeling ℤˣ) (hn : 4 ≤ Fintype.card V)
    (hH : ∀ ⦃u₁ : V⦄ (c₁ : (completeGraph V).Walk u₁ u₁) ⦃u₂ : V⦄
      (c₂ : (completeGraph V).Walk u₂ u₂),
      c₁.IsHamiltonianCycle → c₂.IsHamiltonianCycle → c₁.sign σ = c₂.sign σ)
    ⦃t₁ t₂ : Finset V⦄ (ht₁ : (completeGraph V).IsNClique 3 t₁)
    (ht₂ : (completeGraph V).IsNClique 3 t₂) :
    triangleSign σ ht₁ = triangleSign σ ht₂ := by
  have hH' : ∀ ⦃u₁ : V⦄ (c₁ : (completeGraph V).Walk u₁ u₁) ⦃u₂ : V⦄
      (c₂ : (completeGraph V).Walk u₂ u₂),
      c₁.IsHamiltonianCycle → c₂.IsHamiltonianCycle →
        walkMultisign (toSingletonMultisign σ) c₁ =
          walkMultisign (toSingletonMultisign σ) c₂ := by
    intro u₁ c₁ u₂ c₂ hc₁ hc₂
    rw [walkMultisign_toSingletonMultisign, walkMultisign_toSingletonMultisign]
    exact funext fun _ ↦ hH c₁ c₂ hc₁ hc₂
  have h := congrFun
    (triangleMultisign_eq_of_forall_isHamiltonianCycle_eq (toSingletonMultisign σ) hn hH' ht₁ ht₂)
    0
  simpa only [triangleMultisign_toSingletonMultisign] using h

end ConsistentTriangleMultisign

/-! ### 3. Classification of Hamiltonian Cycle Multisigns in Multisigned Complete Graphs -/

section MultisignedClassification

/-- Every complete graph on at least `3` vertices contains a triangle (`3`-clique). -/
theorem exists_is3Clique_completeGraph {V : Type*} [Fintype V] (hn : 3 ≤ Fintype.card V) :
    ∃ t : Finset V, (completeGraph V).IsNClique 3 t := by
  classical
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  refine ⟨{e ⟨0, by lia⟩, e ⟨1, by lia⟩, e ⟨2, by lia⟩}, ?_⟩
  rw [SimpleGraph.is3Clique_triple_iff]
  exact ⟨e.injective.ne (by simp), e.injective.ne (by simp), e.injective.ne (by simp)⟩

/-- Every complete graph on at least `3` vertices contains a Hamiltonian cycle. -/
theorem exists_isHamiltonianCycle_completeGraph {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) :
    ∃ (u : V) (c : (completeGraph V).Walk u u), c.IsHamiltonianCycle := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  exact ⟨e ⟨0, by lia⟩, vertexCycle hn e.injective, isHamiltonianCycle_vertexCycle hn e⟩

/-- If every triangle (`3`-clique) in a multisigned complete graph on `V` has multisign `h`, then
every Hamiltonian cycle `c` has multisign `h ^ (Fintype.card V - 2)`. -/
theorem walkMultisign_eq_pow_of_forall_triangle {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (σ : (completeGraph V).EdgeLabeling (MultisignGroup m)) {h : MultisignGroup m}
    (htri : ∀ ⦃t : Finset V⦄ (ht : (completeGraph V).IsNClique 3 t),
      triangleMultisign σ ht = h)
    {u : V} {c : (completeGraph V).Walk u u} (hc : c.IsHamiltonianCycle) :
    walkMultisign σ c = h ^ (Fintype.card V - 2) := by
  rw [walkMultisign_eq_prod_fanTriangle_of_isCycle σ hc.isCycle,
    Finset.prod_congr rfl fun r _ ↦ htri _, Finset.prod_const, Finset.card_fin, hc.length_eq]

private lemma odd_sub_two_iff {n : ℕ} (hn : 2 ≤ n) : Odd (n - 2) ↔ Odd n := by
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k + 1, by lia⟩
  · rintro ⟨k, hk⟩; exact ⟨k - 1, by lia⟩

private lemma even_sub_two_iff {n : ℕ} (hn : 2 ≤ n) : Even (n - 2) ↔ Even n := by
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k + 1, by lia⟩
  · rintro ⟨k, hk⟩; exact ⟨k - 1, by lia⟩

/-- For a fixed non-identity multisign `g ≠ 1` in a multisigned complete graph on `V` with
`4 ≤ Fintype.card V`, every Hamiltonian cycle has multisign `g` if and only if every triangle has
multisign `g` and `Fintype.card V` is odd. -/
theorem forall_isHamiltonianCycle_walkMultisign_eq_of_ne_one_iff {V : Type*} [Fintype V]
    [DecidableEq V] {m : ℕ} (σ : (completeGraph V).EdgeLabeling (MultisignGroup m))
    (hn : 4 ≤ Fintype.card V) {g : MultisignGroup m} (hg : g ≠ 1) :
    (∀ ⦃u : V⦄ (c : (completeGraph V).Walk u u),
      c.IsHamiltonianCycle → walkMultisign σ c = g) ↔
      (∀ ⦃t : Finset V⦄ (ht : (completeGraph V).IsNClique 3 t),
        triangleMultisign σ ht = g) ∧ Odd (Fintype.card V) := by
  have hn3 : 3 ≤ Fintype.card V := Nat.le_trans (by decide) hn
  have hn2 : 2 ≤ Fintype.card V := Nat.le_trans (by decide) hn
  constructor
  · intro hH
    have hH_eq : ∀ ⦃u₁ : V⦄ (c₁ : (completeGraph V).Walk u₁ u₁) ⦃u₂ : V⦄
        (c₂ : (completeGraph V).Walk u₂ u₂),
        c₁.IsHamiltonianCycle → c₂.IsHamiltonianCycle →
          walkMultisign σ c₁ = walkMultisign σ c₂ :=
      fun _ c₁ _ c₂ hc₁ hc₂ ↦ (hH c₁ hc₁).trans (hH c₂ hc₂).symm
    obtain ⟨u₀, c₀, hc₀⟩ := exists_isHamiltonianCycle_completeGraph hn3
    obtain ⟨t₀, ht₀⟩ := exists_is3Clique_completeGraph hn3
    let h := triangleMultisign σ ht₀
    have htri_all : ∀ ⦃t : Finset V⦄ (ht : (completeGraph V).IsNClique 3 t),
        triangleMultisign σ ht = h :=
      fun _ ht ↦ triangleMultisign_eq_of_forall_isHamiltonianCycle_eq σ hn hH_eq ht ht₀
    have hc₀_pow : g = h ^ (Fintype.card V - 2) :=
      (hH c₀ hc₀).symm.trans (walkMultisign_eq_pow_of_forall_triangle σ htri_all hc₀)
    have hodd : Odd (Fintype.card V) := by
      rcases Nat.even_or_odd (Fintype.card V) with heven | hodd
      · rw [multisign_pow_even h ((even_sub_two_iff hn2).mpr heven)] at hc₀_pow
        exact (hg hc₀_pow).elim
      · exact hodd
    have hh_eq : h = g := by
      rw [multisign_pow_odd h ((odd_sub_two_iff hn2).mpr hodd)] at hc₀_pow
      exact hc₀_pow.symm
    exact ⟨fun _ ht ↦ (htri_all ht).trans hh_eq, hodd⟩
  · rintro ⟨htri, hodd⟩ u c hc
    rw [walkMultisign_eq_pow_of_forall_triangle σ htri hc]
    exact multisign_pow_odd g ((odd_sub_two_iff hn2).mpr hodd)

/-- In a multisigned complete graph on `V` with `4 ≤ Fintype.card V`, every Hamiltonian cycle has
identity multisign `1` if and only if either all triangles share a common non-identity multisign
`h ≠ 1` and `Fintype.card V` is even, or all triangles have identity multisign `1`. -/
theorem forall_isHamiltonianCycle_walkMultisign_eq_one_iff {V : Type*} [Fintype V]
    [DecidableEq V] {m : ℕ} (σ : (completeGraph V).EdgeLabeling (MultisignGroup m))
    (hn : 4 ≤ Fintype.card V) :
    (∀ ⦃u : V⦄ (c : (completeGraph V).Walk u u),
      c.IsHamiltonianCycle → walkMultisign σ c = 1) ↔
      (∃ h : MultisignGroup m, h ≠ 1 ∧
        (∀ ⦃t : Finset V⦄ (ht : (completeGraph V).IsNClique 3 t),
          triangleMultisign σ ht = h) ∧ Even (Fintype.card V)) ∨
      (∀ ⦃t : Finset V⦄ (ht : (completeGraph V).IsNClique 3 t),
        triangleMultisign σ ht = 1) := by
  have hn3 : 3 ≤ Fintype.card V := Nat.le_trans (by decide) hn
  have hn2 : 2 ≤ Fintype.card V := Nat.le_trans (by decide) hn
  constructor
  · intro hH
    have hH_eq : ∀ ⦃u₁ : V⦄ (c₁ : (completeGraph V).Walk u₁ u₁) ⦃u₂ : V⦄
        (c₂ : (completeGraph V).Walk u₂ u₂),
        c₁.IsHamiltonianCycle → c₂.IsHamiltonianCycle →
          walkMultisign σ c₁ = walkMultisign σ c₂ :=
      fun _ c₁ _ c₂ hc₁ hc₂ ↦ (hH c₁ hc₁).trans (hH c₂ hc₂).symm
    obtain ⟨t₀, ht₀⟩ := exists_is3Clique_completeGraph hn3
    let h := triangleMultisign σ ht₀
    have htri_all : ∀ ⦃t : Finset V⦄ (ht : (completeGraph V).IsNClique 3 t),
        triangleMultisign σ ht = h :=
      fun _ ht ↦ triangleMultisign_eq_of_forall_isHamiltonianCycle_eq σ hn hH_eq ht ht₀
    by_cases hh : h = 1
    · exact Or.inr fun _ ht ↦ (htri_all ht).trans hh
    · refine Or.inl ⟨h, hh, htri_all, ?_⟩
      obtain ⟨u₀, c₀, hc₀⟩ := exists_isHamiltonianCycle_completeGraph hn3
      have hc₀_pow : (1 : MultisignGroup m) = h ^ (Fintype.card V - 2) :=
        (hH c₀ hc₀).symm.trans (walkMultisign_eq_pow_of_forall_triangle σ htri_all hc₀)
      rcases Nat.even_or_odd (Fintype.card V) with heven | hodd
      · exact heven
      · rw [multisign_pow_odd h ((odd_sub_two_iff hn2).mpr hodd)] at hc₀_pow
        exact (hh hc₀_pow.symm).elim
  · rintro (⟨h, _, htri, heven⟩ | htri1) u c hc
    · rw [walkMultisign_eq_pow_of_forall_triangle σ htri hc]
      exact multisign_pow_even h ((even_sub_two_iff hn2).mpr heven)
    · rw [walkMultisign_eq_pow_of_forall_triangle σ htri1 hc, one_pow]

/-- In a multisigned complete graph on `V` with `4 ≤ Fintype.card V`, there exist two Hamiltonian
cycles with distinct multisigns if and only if there exist two triangles (`3`-cliques) with
distinct multisigns. -/
theorem exists_isHamiltonianCycle_walkMultisign_ne_iff {V : Type*} [Fintype V]
    [DecidableEq V] {m : ℕ} (σ : (completeGraph V).EdgeLabeling (MultisignGroup m))
    (hn : 4 ≤ Fintype.card V) :
    (∃ (u₁ : V) (c₁ : (completeGraph V).Walk u₁ u₁) (u₂ : V)
      (c₂ : (completeGraph V).Walk u₂ u₂),
      c₁.IsHamiltonianCycle ∧ c₂.IsHamiltonianCycle ∧
        walkMultisign σ c₁ ≠ walkMultisign σ c₂) ↔
      ∃ (t₁ t₂ : Finset V) (ht₁ : (completeGraph V).IsNClique 3 t₁)
        (ht₂ : (completeGraph V).IsNClique 3 t₂),
        triangleMultisign σ ht₁ ≠ triangleMultisign σ ht₂ := by
  rw [← not_iff_not]
  push Not
  constructor
  · intro hH t₁ t₂ ht₁ ht₂
    exact triangleMultisign_eq_of_forall_isHamiltonianCycle_eq σ hn
      (fun u₁ c₁ u₂ c₂ hc₁ hc₂ ↦ hH u₁ c₁ u₂ c₂ hc₁ hc₂) ht₁ ht₂
  · intro hT u₁ c₁ u₂ c₂ hc₁ hc₂
    obtain ⟨t₀, ht₀⟩ := exists_is3Clique_completeGraph (Nat.le_trans (by decide) hn)
    have htri_all : ∀ ⦃t : Finset V⦄ (ht : (completeGraph V).IsNClique 3 t),
        triangleMultisign σ ht = triangleMultisign σ ht₀ :=
      fun t ht ↦ hT t t₀ ht ht₀
    rw [walkMultisign_eq_pow_of_forall_triangle σ htri_all hc₁,
      walkMultisign_eq_pow_of_forall_triangle σ htri_all hc₂]

end MultisignedClassification

/-! ### 4. Classification of Hamiltonian Cycle Signs in Signed Complete Graphs -/

section SignedClassification

private lemma const_neg_one_ne_one : (fun _ : Fin 1 ↦ (-1 : ℤˣ)) ≠ 1 := by
  intro h; have h0 := congrFun h 0; simp at h0

/-- In a signed complete graph on `V` with `4 ≤ Fintype.card V`, every Hamiltonian cycle is
negative (`c.sign σ = -1`) if and only if every triangle is negative (`triangleSign σ ht = -1`)
and `Fintype.card V` is odd. -/
theorem forall_isHamiltonianCycle_sign_eq_neg_one_iff {V : Type*} [Fintype V]
    [DecidableEq V] (σ : (completeGraph V).EdgeLabeling ℤˣ) (hn : 4 ≤ Fintype.card V) :
    (∀ ⦃u : V⦄ (c : (completeGraph V).Walk u u),
      c.IsHamiltonianCycle → c.sign σ = -1) ↔
      (∀ ⦃t : Finset V⦄ (ht : (completeGraph V).IsNClique 3 t),
        triangleSign σ ht = -1) ∧ Odd (Fintype.card V) := by
  have hmul := forall_isHamiltonianCycle_walkMultisign_eq_of_ne_one_iff
    (toSingletonMultisign σ) hn const_neg_one_ne_one
  have hlhs :
      (∀ ⦃u : V⦄ (c : (completeGraph V).Walk u u),
        c.IsHamiltonianCycle → c.sign σ = -1) ↔
      (∀ ⦃u : V⦄ (c : (completeGraph V).Walk u u),
        c.IsHamiltonianCycle →
          walkMultisign (toSingletonMultisign σ) c = fun _ ↦ -1) := by
    refine forall_congr' fun u ↦ forall_congr' fun c ↦ imp_congr_right fun _ ↦ ?_
    rw [walkMultisign_toSingletonMultisign]
    exact ⟨fun h ↦ funext fun _ ↦ h, fun h ↦ congrFun h 0⟩
  have hrhs :
      (∀ ⦃t : Finset V⦄ (ht : (completeGraph V).IsNClique 3 t),
        triangleMultisign (toSingletonMultisign σ) ht = fun _ ↦ -1) ↔
      (∀ ⦃t : Finset V⦄ (ht : (completeGraph V).IsNClique 3 t),
        triangleSign σ ht = -1) := by
    refine forall_congr' fun t ↦ forall_congr' fun ht ↦ ?_
    rw [triangleMultisign_toSingletonMultisign]
    exact ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
  rw [hlhs, hmul, hrhs]

/-- In a signed complete graph on `V` with `4 ≤ Fintype.card V`, every Hamiltonian cycle is
positive (`c.sign σ = 1`) if and only if either every triangle is negative and `Fintype.card V`
is even, or every triangle is positive. -/
theorem forall_isHamiltonianCycle_sign_eq_one_iff {V : Type*} [Fintype V]
    [DecidableEq V] (σ : (completeGraph V).EdgeLabeling ℤˣ) (hn : 4 ≤ Fintype.card V) :
    (∀ ⦃u : V⦄ (c : (completeGraph V).Walk u u),
      c.IsHamiltonianCycle → c.sign σ = 1) ↔
      ((∀ ⦃t : Finset V⦄ (ht : (completeGraph V).IsNClique 3 t),
        triangleSign σ ht = -1) ∧ Even (Fintype.card V)) ∨
      (∀ ⦃t : Finset V⦄ (ht : (completeGraph V).IsNClique 3 t),
        triangleSign σ ht = 1) := by
  have hmul := forall_isHamiltonianCycle_walkMultisign_eq_one_iff (toSingletonMultisign σ) hn
  have hlhs :
      (∀ ⦃u : V⦄ (c : (completeGraph V).Walk u u),
        c.IsHamiltonianCycle → c.sign σ = 1) ↔
      (∀ ⦃u : V⦄ (c : (completeGraph V).Walk u u),
        c.IsHamiltonianCycle → walkMultisign (toSingletonMultisign σ) c = 1) := by
    refine forall_congr' fun u ↦ forall_congr' fun c ↦ imp_congr_right fun _ ↦ ?_
    rw [walkMultisign_toSingletonMultisign]
    exact ⟨fun h ↦ funext fun _ ↦ h, fun h ↦ congrFun h 0⟩
  rw [hlhs, hmul]
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨h, hh_ne, htri, heven⟩
      have hh0 : h 0 = -1 := by
        rcases Int.units_eq_one_or (h 0) with h1 | hm1
        · exfalso; apply hh_ne; funext i; rw [Subsingleton.elim i 0, h1]; rfl
        · exact hm1
      refine ⟨fun t ht ↦ ?_, heven⟩
      have h0 := congrFun (htri ht) 0
      rw [triangleMultisign_toSingletonMultisign] at h0
      exact h0.trans hh0
    · rintro ⟨htri, heven⟩
      refine ⟨fun _ ↦ -1, const_neg_one_ne_one, fun t ht ↦ ?_, heven⟩
      rw [triangleMultisign_toSingletonMultisign]
      exact funext fun _ ↦ htri ht
  · refine forall_congr' fun t ↦ forall_congr' fun ht ↦ ?_
    rw [triangleMultisign_toSingletonMultisign]
    exact ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩

/-- In a signed complete graph on `V` with `4 ≤ Fintype.card V`, there exist both a positive
Hamiltonian cycle and a negative Hamiltonian cycle if and only if there exist both a positive
triangle and a negative triangle. -/
theorem exists_pos_and_neg_isHamiltonianCycle_iff {V : Type*} [Fintype V]
    [DecidableEq V] (σ : (completeGraph V).EdgeLabeling ℤˣ) (hn : 4 ≤ Fintype.card V) :
    ((∃ (u : V) (c : (completeGraph V).Walk u u),
        c.IsHamiltonianCycle ∧ c.sign σ = 1) ∧
      (∃ (u : V) (c : (completeGraph V).Walk u u),
        c.IsHamiltonianCycle ∧ c.sign σ = -1)) ↔
      (∃ (t : Finset V) (ht : (completeGraph V).IsNClique 3 t),
        triangleSign σ ht = 1) ∧
      (∃ (t : Finset V) (ht : (completeGraph V).IsNClique 3 t),
        triangleSign σ ht = -1) := by
  have hmul := exists_isHamiltonianCycle_walkMultisign_ne_iff (toSingletonMultisign σ) hn
  have hlhs :
      ((∃ (u : V) (c : (completeGraph V).Walk u u),
          c.IsHamiltonianCycle ∧ c.sign σ = 1) ∧
        (∃ (u : V) (c : (completeGraph V).Walk u u),
          c.IsHamiltonianCycle ∧ c.sign σ = -1)) ↔
      (∃ (u₁ : V) (c₁ : (completeGraph V).Walk u₁ u₁) (u₂ : V)
        (c₂ : (completeGraph V).Walk u₂ u₂),
        c₁.IsHamiltonianCycle ∧ c₂.IsHamiltonianCycle ∧
          walkMultisign (toSingletonMultisign σ) c₁ ≠
            walkMultisign (toSingletonMultisign σ) c₂) := by
    constructor
    · rintro ⟨⟨u₁, c₁, hc₁, hs₁⟩, ⟨u₂, c₂, hc₂, hs₂⟩⟩
      refine ⟨u₁, c₁, u₂, c₂, hc₁, hc₂, fun heq ↦ ?_⟩
      have h0 := congrFun heq 0
      rw [walkMultisign_toSingletonMultisign, walkMultisign_toSingletonMultisign,
        hs₁, hs₂] at h0
      simp at h0
    · rintro ⟨u₁, c₁, u₂, c₂, hc₁, hc₂, hne⟩
      have hs_ne : c₁.sign σ ≠ c₂.sign σ := by
        intro hs
        apply hne
        rw [walkMultisign_toSingletonMultisign, walkMultisign_toSingletonMultisign, hs]
      rcases Int.units_eq_one_or (c₁.sign σ) with h1 | h1 <;>
        rcases Int.units_eq_one_or (c₂.sign σ) with h2 | h2
      · exact (hs_ne (h1.trans h2.symm)).elim
      · exact ⟨⟨u₁, c₁, hc₁, h1⟩, ⟨u₂, c₂, hc₂, h2⟩⟩
      · exact ⟨⟨u₂, c₂, hc₂, h2⟩, ⟨u₁, c₁, hc₁, h1⟩⟩
      · exact (hs_ne (h1.trans h2.symm)).elim
  have hrhs :
      (∃ (t₁ t₂ : Finset V) (ht₁ : (completeGraph V).IsNClique 3 t₁)
        (ht₂ : (completeGraph V).IsNClique 3 t₂),
        triangleMultisign (toSingletonMultisign σ) ht₁ ≠
          triangleMultisign (toSingletonMultisign σ) ht₂) ↔
      ((∃ (t : Finset V) (ht : (completeGraph V).IsNClique 3 t),
          triangleSign σ ht = 1) ∧
        (∃ (t : Finset V) (ht : (completeGraph V).IsNClique 3 t),
          triangleSign σ ht = -1)) := by
    constructor
    · rintro ⟨t₁, t₂, ht₁, ht₂, hne⟩
      have hs_ne : triangleSign σ ht₁ ≠ triangleSign σ ht₂ := by
        intro hs
        apply hne
        rw [triangleMultisign_toSingletonMultisign, triangleMultisign_toSingletonMultisign, hs]
      rcases Int.units_eq_one_or (triangleSign σ ht₁) with h1 | h1 <;>
        rcases Int.units_eq_one_or (triangleSign σ ht₂) with h2 | h2
      · exact (hs_ne (h1.trans h2.symm)).elim
      · exact ⟨⟨t₁, ht₁, h1⟩, ⟨t₂, ht₂, h2⟩⟩
      · exact ⟨⟨t₂, ht₂, h2⟩, ⟨t₁, ht₁, h1⟩⟩
      · exact (hs_ne (h1.trans h2.symm)).elim
    · rintro ⟨⟨t₁, ht₁, hs₁⟩, ⟨t₂, ht₂, hs₂⟩⟩
      refine ⟨t₁, t₂, ht₁, ht₂, fun heq ↦ ?_⟩
      have h0 := congrFun heq 0
      rw [triangleMultisign_toSingletonMultisign, triangleMultisign_toSingletonMultisign,
        hs₁, hs₂] at h0
      simp at h0
  rw [hlhs, hmul, hrhs]

end SignedClassification

/-! ### 5. Concrete Intended-Domain Witnesses on $K_4$ and $K_5$ -/

section Witnesses

/-- A non-identity `2`-component multisign `![-1, 1] ∈ MultisignGroup 2`. -/
def sampleMultisign : MultisignGroup 2 := ![-1, 1]

/-- Definitional expansion of `sampleMultisign`. -/
theorem sampleMultisign_def : sampleMultisign = ![-1, 1] := rfl

/-- Evaluation of `sampleMultisign` at coordinate `0`. -/
@[simp, grind =]
theorem sampleMultisign_zero : sampleMultisign 0 = -1 := rfl

/-- Evaluation of `sampleMultisign` at coordinate `1`. -/
@[simp, grind =]
theorem sampleMultisign_one : sampleMultisign 1 = 1 := rfl

/-- `sampleMultisign` is distinct from the identity `1` in `MultisignGroup 2`. -/
theorem sampleMultisign_ne_one : sampleMultisign ≠ 1 := by
  intro h
  have h0 := congrFun h 0
  simp at h0

/-- Constant edge labeling assigning the label `g` to every edge of `Γ`. -/
def constEdgeLabeling {V K : Type*} {Γ : SimpleGraph V} (g : K) : Γ.EdgeLabeling K :=
  fun _ ↦ g

/-- Definitional expansion of `constEdgeLabeling`. -/
theorem constEdgeLabeling_def {V K : Type*} {Γ : SimpleGraph V} (g : K) :
    (constEdgeLabeling g : Γ.EdgeLabeling K) = fun _ ↦ g := rfl

/-- Evaluation of `constEdgeLabeling` on an edge `e ∈ Γ.edgeSet`. -/
@[simp, grind =]
theorem constEdgeLabeling_apply {V K : Type*} {Γ : SimpleGraph V} (g : K) (e : Γ.edgeSet) :
    constEdgeLabeling g e = g := rfl

/-- Evaluation of `constEdgeLabeling` via `EdgeLabeling.get`. -/
@[simp, grind =]
theorem constEdgeLabeling_get {V K : Type*} {Γ : SimpleGraph V} (g : K) {u v : V}
    (h : Γ.Adj u v) : (constEdgeLabeling g).get u v h = g := rfl

/-- Under `constEdgeLabeling g` with `g : MultisignGroup m`, every triangle (`3`-clique) has
multisign `g` (`g * g * g = g`). -/
theorem triangleMultisign_constEdgeLabeling {V : Type*} {m : ℕ} {Γ : SimpleGraph V}
    (g : MultisignGroup m) {t : Finset V} (ht : Γ.IsNClique 3 t) :
    triangleMultisign (constEdgeLabeling g) ht = g := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, hteq⟩ := SimpleGraph.is3Clique_iff.mp ht
  have ht3 : Γ.IsNClique 3 {a, b, c} := SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩
  rw [triangleMultisign_congr (constEdgeLabeling g) hteq (ht₂ := ht3),
    triangleMultisign_triple (constEdgeLabeling g) hab hbc hac ht3,
    constEdgeLabeling_get, constEdgeLabeling_get, constEdgeLabeling_get,
    multisign_mul_self, one_mul]

/-- Under `constEdgeLabeling s` with `s : ℤˣ`, every triangle (`3`-clique) has sign `s`. -/
theorem triangleSign_constEdgeLabeling {V : Type*} {Γ : SimpleGraph V}
    (s : ℤˣ) {t : Finset V} (ht : Γ.IsNClique 3 t) :
    triangleSign (constEdgeLabeling s) ht = s := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, hteq⟩ := SimpleGraph.is3Clique_iff.mp ht
  have ht3 : Γ.IsNClique 3 {a, b, c} := SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩
  rw [triangleSign_congr (constEdgeLabeling s) hteq (ht₂ := ht3),
    triangleSign_triple (constEdgeLabeling s) hab hbc hac ht3,
    constEdgeLabeling_get, constEdgeLabeling_get, constEdgeLabeling_get]
  rcases Int.units_eq_one_or s with rfl | rfl <;> decide

/-- Non-vacuity witness on $K_5$ (`Fin 5`, odd order `n = 5 ≥ 4`): under the constant multisign
labeling `constEdgeLabeling sampleMultisign`, the graph is unbalanced, every triangle has
multisign `sampleMultisign ≠ 1`, there exists a Hamiltonian cycle, and every Hamiltonian cycle
has multisign `sampleMultisign`. -/
theorem fin5_const_sampleMultisign_regime :
    let σ : (completeGraph (Fin 5)).EdgeLabeling (MultisignGroup 2) :=
      constEdgeLabeling sampleMultisign
    ¬ IsMultisignBalanced σ ∧
      (∀ ⦃t : Finset (Fin 5)⦄ (ht : (completeGraph (Fin 5)).IsNClique 3 t),
        triangleMultisign σ ht = sampleMultisign) ∧
      (∃ (u : Fin 5) (c : (completeGraph (Fin 5)).Walk u u), c.IsHamiltonianCycle) ∧
      (∀ ⦃u : Fin 5⦄ (c : (completeGraph (Fin 5)).Walk u u),
        c.IsHamiltonianCycle → walkMultisign σ c = sampleMultisign) := by
  intro σ
  have hn4 : 4 ≤ Fintype.card (Fin 5) := by decide
  have hn3 : 3 ≤ Fintype.card (Fin 5) := by decide
  have hodd : Odd (Fintype.card (Fin 5)) := ⟨2, by decide⟩
  have htri : ∀ ⦃t : Finset (Fin 5)⦄ (ht : (completeGraph (Fin 5)).IsNClique 3 t),
      triangleMultisign σ ht = sampleMultisign :=
    fun _ ht ↦ triangleMultisign_constEdgeLabeling sampleMultisign ht
  obtain ⟨t₀, ht₀⟩ := exists_is3Clique_completeGraph hn3
  have hunbal : ¬ IsMultisignBalanced σ :=
    (not_isMultisignBalanced_iff_exists_triangle σ).mpr
      ⟨t₀, ht₀, by rw [htri ht₀]; exact sampleMultisign_ne_one⟩
  have hham : ∀ ⦃u : Fin 5⦄ (c : (completeGraph (Fin 5)).Walk u u),
      c.IsHamiltonianCycle → walkMultisign σ c = sampleMultisign :=
    (forall_isHamiltonianCycle_walkMultisign_eq_of_ne_one_iff σ hn4 sampleMultisign_ne_one).mpr
      ⟨htri, hodd⟩
  exact ⟨hunbal, htri, exists_isHamiltonianCycle_completeGraph hn3, hham⟩

/-- Non-vacuity witness on $K_4$ (`Fin 4`, even order `n = 4 ≥ 4`): under the constant multisign
labeling `constEdgeLabeling sampleMultisign`, the graph is unbalanced and every triangle has
non-identity multisign `sampleMultisign ≠ 1`, yet every Hamiltonian cycle has identity multisign
`1`. -/
theorem fin4_const_sampleMultisign_regime :
    let σ : (completeGraph (Fin 4)).EdgeLabeling (MultisignGroup 2) :=
      constEdgeLabeling sampleMultisign
    ¬ IsMultisignBalanced σ ∧
      (∀ ⦃t : Finset (Fin 4)⦄ (ht : (completeGraph (Fin 4)).IsNClique 3 t),
        triangleMultisign σ ht = sampleMultisign) ∧
      (∃ (u : Fin 4) (c : (completeGraph (Fin 4)).Walk u u), c.IsHamiltonianCycle) ∧
      (∀ ⦃u : Fin 4⦄ (c : (completeGraph (Fin 4)).Walk u u),
        c.IsHamiltonianCycle → walkMultisign σ c = 1) := by
  intro σ
  have hn4 : 4 ≤ Fintype.card (Fin 4) := by decide
  have hn3 : 3 ≤ Fintype.card (Fin 4) := by decide
  have heven : Even (Fintype.card (Fin 4)) := ⟨2, by decide⟩
  have htri : ∀ ⦃t : Finset (Fin 4)⦄ (ht : (completeGraph (Fin 4)).IsNClique 3 t),
      triangleMultisign σ ht = sampleMultisign :=
    fun _ ht ↦ triangleMultisign_constEdgeLabeling sampleMultisign ht
  obtain ⟨t₀, ht₀⟩ := exists_is3Clique_completeGraph hn3
  have hunbal : ¬ IsMultisignBalanced σ :=
    (not_isMultisignBalanced_iff_exists_triangle σ).mpr
      ⟨t₀, ht₀, by rw [htri ht₀]; exact sampleMultisign_ne_one⟩
  have hham : ∀ ⦃u : Fin 4⦄ (c : (completeGraph (Fin 4)).Walk u u),
      c.IsHamiltonianCycle → walkMultisign σ c = 1 :=
    (forall_isHamiltonianCycle_walkMultisign_eq_one_iff σ hn4).mpr
      (Or.inl ⟨sampleMultisign, sampleMultisign_ne_one, htri, heven⟩)
  exact ⟨hunbal, htri, exists_isHamiltonianCycle_completeGraph hn3, hham⟩

/-- Signed non-vacuity witness on $K_5$ (`Fin 5`) and $K_4$ (`Fin 4`) under the all-negative
labeling `constEdgeLabeling (-1 : ℤˣ)`: on $K_5$ every Hamiltonian cycle is negative, while on
$K_4$ the graph is unbalanced yet every Hamiltonian cycle is positive. -/
theorem fin5_and_fin4_const_neg_sign_regimes :
    (¬ SimpleGraph.IsBalanced
        (constEdgeLabeling (-1) : (completeGraph (Fin 5)).EdgeLabeling ℤˣ) ∧
      ∀ ⦃u : Fin 5⦄ (c : (completeGraph (Fin 5)).Walk u u),
        c.IsHamiltonianCycle → c.sign (constEdgeLabeling (-1)) = -1) ∧
    (¬ SimpleGraph.IsBalanced
        (constEdgeLabeling (-1) : (completeGraph (Fin 4)).EdgeLabeling ℤˣ) ∧
      ∀ ⦃u : Fin 4⦄ (c : (completeGraph (Fin 4)).Walk u u),
        c.IsHamiltonianCycle → c.sign (constEdgeLabeling (-1)) = 1) := by
  constructor
  · obtain ⟨t₅, ht₅⟩ := exists_is3Clique_completeGraph (V := Fin 5) (by decide)
    refine ⟨(not_isBalanced_iff_exists_neg_triangle _).mpr
      ⟨t₅, ht₅, triangleSign_constEdgeLabeling (-1) ht₅⟩, ?_⟩
    exact (forall_isHamiltonianCycle_sign_eq_neg_one_iff _ (by decide)).mpr
      ⟨fun _ ht ↦ triangleSign_constEdgeLabeling (-1) ht, ⟨2, by decide⟩⟩
  · obtain ⟨t₄, ht₄⟩ := exists_is3Clique_completeGraph (V := Fin 4) (by decide)
    refine ⟨(not_isBalanced_iff_exists_neg_triangle _).mpr
      ⟨t₄, ht₄, triangleSign_constEdgeLabeling (-1) ht₄⟩, ?_⟩
    exact (forall_isHamiltonianCycle_sign_eq_one_iff _ (by decide)).mpr
      (Or.inl ⟨fun _ ht ↦ triangleSign_constEdgeLabeling (-1) ht, ⟨2, by decide⟩⟩)

/-- Signed edge labeling on `completeGraph (Fin 4)` assigning `-1` to the single edge `s(0, 1)`
and `1` to all other edges. -/
def singleNegEdgeLabeling : (completeGraph (Fin 4)).EdgeLabeling ℤˣ :=
  fun e ↦ if e.1 = s(0, 1) then -1 else 1

/-- Definitional expansion of `singleNegEdgeLabeling`. -/
theorem singleNegEdgeLabeling_def :
    singleNegEdgeLabeling =
      fun (e : (completeGraph (Fin 4)).edgeSet) ↦ if e.1 = s(0, 1) then (-1 : ℤˣ) else 1 := rfl

/-- Evaluation of `singleNegEdgeLabeling` on `e ∈ (completeGraph (Fin 4)).edgeSet`. -/
@[simp, grind =]
theorem singleNegEdgeLabeling_apply (e : (completeGraph (Fin 4)).edgeSet) :
    singleNegEdgeLabeling e = if e.1 = s(0, 1) then -1 else 1 := rfl

/-- Evaluation of `singleNegEdgeLabeling` via `EdgeLabeling.get`. -/
@[simp, grind =]
theorem singleNegEdgeLabeling_get {u v : Fin 4} (h : (completeGraph (Fin 4)).Adj u v) :
    singleNegEdgeLabeling.get u v h = if s(u, v) = s(0, 1) then -1 else 1 := rfl

/-- Non-vacuity witness for mixed signs on $K_4$ (`Fin 4`): `singleNegEdgeLabeling` admits both
a positive triangle (`{0, 2, 3}`) and a negative triangle (`{0, 1, 2}`), and therefore admits both
a positive Hamiltonian cycle and a negative Hamiltonian cycle. -/
theorem fin4_singleNeg_both_hamiltonian_signs :
    ((∃ (t : Finset (Fin 4)) (ht : (completeGraph (Fin 4)).IsNClique 3 t),
        triangleSign singleNegEdgeLabeling ht = 1) ∧
      (∃ (t : Finset (Fin 4)) (ht : (completeGraph (Fin 4)).IsNClique 3 t),
        triangleSign singleNegEdgeLabeling ht = -1)) ∧
    ((∃ (u : Fin 4) (c : (completeGraph (Fin 4)).Walk u u),
        c.IsHamiltonianCycle ∧ c.sign singleNegEdgeLabeling = 1) ∧
      (∃ (u : Fin 4) (c : (completeGraph (Fin 4)).Walk u u),
        c.IsHamiltonianCycle ∧ c.sign singleNegEdgeLabeling = -1)) := by
  have ht_pos : (completeGraph (Fin 4)).IsNClique 3 ({0, 2, 3} : Finset (Fin 4)) :=
    SimpleGraph.is3Clique_triple_iff.mpr ⟨by decide, by decide, by decide⟩
  have ht_neg : (completeGraph (Fin 4)).IsNClique 3 ({0, 1, 2} : Finset (Fin 4)) :=
    SimpleGraph.is3Clique_triple_iff.mpr ⟨by decide, by decide, by decide⟩
  have hs_pos : triangleSign singleNegEdgeLabeling ht_pos = 1 := by
    rw [triangleSign_triple singleNegEdgeLabeling (by decide) (by decide) (by decide) ht_pos]
    decide
  have hs_neg : triangleSign singleNegEdgeLabeling ht_neg = -1 := by
    rw [triangleSign_triple singleNegEdgeLabeling (by decide) (by decide) (by decide) ht_neg]
    decide
  have htri_both :
      (∃ (t : Finset (Fin 4)) (ht : (completeGraph (Fin 4)).IsNClique 3 t),
        triangleSign singleNegEdgeLabeling ht = 1) ∧
      (∃ (t : Finset (Fin 4)) (ht : (completeGraph (Fin 4)).IsNClique 3 t),
        triangleSign singleNegEdgeLabeling ht = -1) :=
    ⟨⟨{0, 2, 3}, ht_pos, hs_pos⟩, ⟨{0, 1, 2}, ht_neg, hs_neg⟩⟩
  exact ⟨htri_both,
    (exists_pos_and_neg_isHamiltonianCycle_iff singleNegEdgeLabeling (by decide)).mpr htri_both⟩

/-- Two-component multisign edge labeling on `completeGraph (Fin 4)` assigning `![-1, 1]` to
`s(0, 1)`, `![1, -1]` to `s(2, 3)`, and `1` to all remaining edges. -/
def twoEdgeMultisignLabeling : (completeGraph (Fin 4)).EdgeLabeling (MultisignGroup 2) :=
  fun e ↦ if e.1 = s(0, 1) then ![-1, 1] else if e.1 = s(2, 3) then ![1, -1] else 1

/-- Definitional expansion of `twoEdgeMultisignLabeling`. -/
theorem twoEdgeMultisignLabeling_def :
    twoEdgeMultisignLabeling =
      fun (e : (completeGraph (Fin 4)).edgeSet) ↦
        if e.1 = s(0, 1) then (![-1, 1] : MultisignGroup 2)
        else if e.1 = s(2, 3) then ![1, -1] else 1 := rfl

/-- Evaluation of `twoEdgeMultisignLabeling` on `e ∈ (completeGraph (Fin 4)).edgeSet`. -/
@[simp, grind =]
theorem twoEdgeMultisignLabeling_apply (e : (completeGraph (Fin 4)).edgeSet) :
    twoEdgeMultisignLabeling e =
      if e.1 = s(0, 1) then ![-1, 1] else if e.1 = s(2, 3) then ![1, -1] else 1 := rfl

/-- Evaluation of `twoEdgeMultisignLabeling` via `EdgeLabeling.get`. -/
@[simp, grind =]
theorem twoEdgeMultisignLabeling_get {u v : Fin 4} (h : (completeGraph (Fin 4)).Adj u v) :
    twoEdgeMultisignLabeling.get u v h =
      if s(u, v) = s(0, 1) then ![-1, 1] else if s(u, v) = s(2, 3) then ![1, -1] else 1 := rfl

/-- Non-vacuity witness for distinct `2`-component multisigns on $K_4$ (`Fin 4`): under
`twoEdgeMultisignLabeling`, the triangles `{0, 1, 2}` and `{0, 2, 3}` have distinct multisigns
(`![-1, 1]` and `![1, -1]`), and consequently $K_4$ contains two Hamiltonian cycles with distinct
multisigns. -/
theorem fin4_twoEdge_distinct_hamiltonian_multisigns :
    (∃ (t₁ t₂ : Finset (Fin 4)) (ht₁ : (completeGraph (Fin 4)).IsNClique 3 t₁)
      (ht₂ : (completeGraph (Fin 4)).IsNClique 3 t₂),
      triangleMultisign twoEdgeMultisignLabeling ht₁ ≠
        triangleMultisign twoEdgeMultisignLabeling ht₂) ∧
    (∃ (u₁ : Fin 4) (c₁ : (completeGraph (Fin 4)).Walk u₁ u₁) (u₂ : Fin 4)
      (c₂ : (completeGraph (Fin 4)).Walk u₂ u₂),
      c₁.IsHamiltonianCycle ∧ c₂.IsHamiltonianCycle ∧
        walkMultisign twoEdgeMultisignLabeling c₁ ≠
          walkMultisign twoEdgeMultisignLabeling c₂) := by
  have ht₁ : (completeGraph (Fin 4)).IsNClique 3 ({0, 1, 2} : Finset (Fin 4)) :=
    SimpleGraph.is3Clique_triple_iff.mpr ⟨by decide, by decide, by decide⟩
  have ht₂ : (completeGraph (Fin 4)).IsNClique 3 ({0, 2, 3} : Finset (Fin 4)) :=
    SimpleGraph.is3Clique_triple_iff.mpr ⟨by decide, by decide, by decide⟩
  have hne : triangleMultisign twoEdgeMultisignLabeling ht₁ ≠
      triangleMultisign twoEdgeMultisignLabeling ht₂ := by
    rw [triangleMultisign_triple twoEdgeMultisignLabeling (by decide) (by decide) (by decide) ht₁,
      triangleMultisign_triple twoEdgeMultisignLabeling (by decide) (by decide) (by decide) ht₂]
    intro heq
    have h0 := congrFun heq 0
    revert h0
    decide
  have htri_ex :
      ∃ (t₁ t₂ : Finset (Fin 4)) (ht₁ : (completeGraph (Fin 4)).IsNClique 3 t₁)
        (ht₂ : (completeGraph (Fin 4)).IsNClique 3 t₂),
        triangleMultisign twoEdgeMultisignLabeling ht₁ ≠
          triangleMultisign twoEdgeMultisignLabeling ht₂ :=
    ⟨{0, 1, 2}, {0, 2, 3}, ht₁, ht₂, hne⟩
  exact ⟨htri_ex,
    (exists_isHamiltonianCycle_walkMultisign_ne_iff twoEdgeMultisignLabeling (by decide)).mpr
      htri_ex⟩

end Witnesses

end Papers.arxiv_2502_10612
