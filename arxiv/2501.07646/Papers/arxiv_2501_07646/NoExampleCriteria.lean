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

public import Papers.arxiv_2501_07646.CounterexampleType
public import Papers.arxiv_2501_07646.DecreasingConditions
public import Papers.arxiv_2501_07646.DFSCompleteness

/-!
# Used Coordinates and No-Example Criteria

Formalization of coordinate-support sets (`ProductSubstructure.usedLeftCoords`,
`ProductSubstructure.usedRightCoords`), the coordinate-restriction embedding lemmas
(`exists_subpartition_of_card_usedCoords_le`, `exists_subpartition_of_card_usedCoords_le_of_inv`),
the parametric sharp no-example criteria in both minimum and right-extension forms under the
paper's exact thresholds `2 * h < min m n` and `2 * h < n` (`noExampleCriterion_min`,
`noExampleCriterion_right`, and their filtered DFS-height variants), and matching validity
(`isValid_of_matching`), following Section 5.1 of Manisha Garg and Igor Mineyev, *"On zero-divisors
and units in group rings of torsion-free CAT(0) groups"*, `arXiv:2501.07646v2` under standard Lean
axioms. See `NoExampleWitnesses.lean` for non-vacuity witnesses, the `(1, 1)` boundary case, and
unrestricted `IsValid` non-triggerability proofs.

## Main declarations

- **Coordinate support and embeddings**:
  `Papers.arxiv_2501_07646.ProductSubstructure.usedLeftCoords`,
  `Papers.arxiv_2501_07646.ProductSubstructure.usedRightCoords`,
  `Papers.arxiv_2501_07646.ProductSubstructure.card_usedLeftCoords_le_two_mul_card`,
  `Papers.arxiv_2501_07646.ProductSubstructure.card_usedRightCoords_le_two_mul_card`,
  `Papers.arxiv_2501_07646.prodCastLE`,
  `Papers.arxiv_2501_07646.ProductSubstructure.embedCoords`,
  `Papers.arxiv_2501_07646.isValid_of_embedCoords`,
  `Papers.arxiv_2501_07646.exists_subpartition_of_card_usedCoords_le`,
  `Papers.arxiv_2501_07646.exists_subpartition_of_card_usedCoords_le_of_inv`.
- **Parametric no-example criteria and matching validity**:
  `Papers.arxiv_2501_07646.forall_dfsSearchOutputs_card_le_iff`,
  `Papers.arxiv_2501_07646.forall_dfsSearchOutputs_card_le_of_inv_iff`,
  `Papers.arxiv_2501_07646.noExampleCriterion_min`,
  `Papers.arxiv_2501_07646.noExampleCriterion_min_of_dfsSearchOutputs`,
  `Papers.arxiv_2501_07646.noExampleCriterion_right`,
  `Papers.arxiv_2501_07646.noExampleCriterion_right_of_dfsSearchOutputs`,
  `Papers.arxiv_2501_07646.isValid_of_matching`.

## Source correspondence

- `main.tex` (`arXiv:2501.07646v2`):
  - Section 5.1 (Remark "No example criterion", lines 1739--1754; line 1761):
    `usedLeftCoords`, `usedRightCoords`, `exists_subpartition_of_card_usedCoords_le_of_inv`,
    `noExampleCriterion_min`, `noExampleCriterion_right`.

## Source discrepancies

- Section 5.1 (lines 1747--1752) states `2h < min{m,n}` and `2h < n` without explicitly
  excluding the `(m, n) = (1, 1)` (`h = 0`) boundary case, where `2 * 0 < 1` holds yet
  `singletonOddPartition` satisfies `HasCounterexampleOfType 1 1`
  (`noExampleCriterion_one_one_boundary` in `NoExampleWitnesses.lean`). Requiring `2 ≤ m ∧ 2 ≤ n`
  in (i) and `1 ≤ m ∧ 2 ≤ n` in (ii) makes the paper's exact bounds `2 * h < min m n` and
  `2 * h < n` true for full even-or-odd structures. Under unrestricted `IsValid`, neither
  criterion ever triggers when `2 ≤ m ∧ 2 ≤ n` (`not_exists_noExampleCriterion_min_of_isValid`,
  `not_exists_noExampleCriterion_right_of_isValid`), confirming Section 5.1 (line 1761).
-/

public section

open scoped ENNReal Sym2

namespace Papers.arxiv_2501_07646

open SimpleGraph

namespace ProductSubstructure

section UsedCoords
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Finite set of `A`-coordinates appearing in cells of `P`. -/
def usedLeftCoords [DecidableEq A] (P : ProductSubstructure A B) : Finset A :=
  P.cells.biUnion fun C ↦ C.image Prod.fst

/-- Finite set of `B`-coordinates appearing in cells of `P`. -/
def usedRightCoords [DecidableEq B] (P : ProductSubstructure A B) : Finset B :=
  P.cells.biUnion fun C ↦ C.image Prod.snd

/-- Unfolding lemma for `usedLeftCoords`. -/
lemma usedLeftCoords_def [DecidableEq A] (P : ProductSubstructure A B) :
    P.usedLeftCoords = P.cells.biUnion fun C ↦ C.image Prod.fst := by rfl

/-- Unfolding lemma for `usedRightCoords`. -/
lemma usedRightCoords_def [DecidableEq B] (P : ProductSubstructure A B) :
    P.usedRightCoords = P.cells.biUnion fun C ↦ C.image Prod.snd := by rfl

/-- Membership characterization for `usedLeftCoords`. -/
@[simp, grind =] theorem mem_usedLeftCoords_iff [DecidableEq A] {P : ProductSubstructure A B}
    {a : A} : a ∈ P.usedLeftCoords ↔ ∃ C ∈ P.cells, ∃ b : B, (a, b) ∈ C := by
  rw [usedLeftCoords_def, Finset.mem_biUnion]
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ ?_; rw [Finset.mem_image]
  exact ⟨fun ⟨p, hp, hpa⟩ ↦ ⟨p.2, by simpa [← hpa] using hp⟩, fun ⟨b, hb⟩ ↦ ⟨(a, b), hb, rfl⟩⟩

/-- Membership characterization for `usedRightCoords`. -/
@[simp, grind =] theorem mem_usedRightCoords_iff [DecidableEq B] {P : ProductSubstructure A B}
    {b : B} : b ∈ P.usedRightCoords ↔ ∃ C ∈ P.cells, ∃ a : A, (a, b) ∈ C := by
  rw [usedRightCoords_def, Finset.mem_biUnion]
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ ?_; rw [Finset.mem_image]
  exact ⟨fun ⟨p, hp, hpb⟩ ↦ ⟨p.1, by simpa [← hpb] using hp⟩, fun ⟨a, ha⟩ ↦ ⟨(a, b), ha, rfl⟩⟩

/-- Any `2`-cell subpartition `P` uses at most `2 * P.cells.card` distinct `A`-coordinates. -/
theorem card_usedLeftCoords_le_two_mul_card [DecidableEq A] {P : ProductSubstructure A B}
    (heven : P.IsEven) : P.usedLeftCoords.card ≤ 2 * P.cells.card := by
  rw [usedLeftCoords_def]
  calc (P.cells.biUnion fun C ↦ C.image Prod.fst).card
      ≤ ∑ C ∈ P.cells, (C.image Prod.fst).card := Finset.card_biUnion_le
    _ ≤ ∑ C ∈ P.cells, C.card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ = ∑ _C ∈ P.cells, 2 := Finset.sum_congr rfl fun C hC ↦ heven C hC
    _ = 2 * P.cells.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Any `2`-cell subpartition `P` uses at most `2 * P.cells.card` distinct `B`-coordinates. -/
theorem card_usedRightCoords_le_two_mul_card [DecidableEq B] {P : ProductSubstructure A B}
    (heven : P.IsEven) : P.usedRightCoords.card ≤ 2 * P.cells.card := by
  rw [usedRightCoords_def]
  calc (P.cells.biUnion fun C ↦ C.image Prod.snd).card
      ≤ ∑ C ∈ P.cells, (C.image Prod.snd).card := Finset.card_biUnion_le
    _ ≤ ∑ C ∈ P.cells, C.card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ = ∑ _C ∈ P.cells, 2 := Finset.sum_congr rfl fun C hC ↦ heven C hC
    _ = 2 * P.cells.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end UsedCoords

end ProductSubstructure

section NoExampleCriteria

private lemma card_filter_lt_eq {m m' : ℕ} (hm : m ≤ m') :
    ((Finset.univ : Finset (Fin m')).filter fun x ↦ x.val < m).card = m := by
  trans (Finset.univ : Finset (Fin m)).card
  · refine Finset.card_bij (fun x hx ↦ ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      fun i _ ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt hm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩
  · exact Finset.card_fin m

private lemma exists_perm_lt_of_card_le {m m' : ℕ} (hm : m ≤ m') (s : Finset (Fin m'))
    (hs : s.card ≤ m) : ∃ σ : Equiv.Perm (Fin m'), ∀ x ∈ s, (σ x).val < m := by
  classical
  let p : Finset (Fin m') := Finset.univ.filter fun x ↦ x.val < m
  have hp_card : p.card = m := card_filter_lt_eq hm
  let s₂ := s \ p; let t₂ := p \ s
  have hs₂_le : s₂.card ≤ t₂.card := by
    have h1 := Finset.card_inter_add_card_sdiff s p
    have h2 := Finset.card_inter_add_card_sdiff p s
    rw [Finset.inter_comm] at h2; dsimp only [s₂, t₂]; omega
  obtain ⟨u, hu_sub, hu_card⟩ := Finset.exists_subset_card_eq hs₂_le
  have hdisj : Disjoint s₂ u := Finset.disjoint_left.mpr fun _ hxs hxu ↦
    (Finset.mem_sdiff.mp (hu_sub hxu)).2 (Finset.mem_sdiff.mp hxs).1
  let e : (s₂ : Set (Fin m')) ≃ (u : Set (Fin m')) := Fintype.equivOfCardEq (by simp [hu_card])
  let f : Fin m' → Fin m' := fun x ↦
    if hx : x ∈ s₂ then (e ⟨x, hx⟩).1 else if hy : x ∈ u then (e.symm ⟨x, hy⟩).1 else x
  have hinv : Function.LeftInverse f f := fun x ↦ by
    dsimp only [f]; by_cases hx : x ∈ s₂
    · have hy : (e ⟨x, hx⟩).1 ∈ u := Finset.mem_coe.mp (e ⟨x, hx⟩).2
      have hnot : (e ⟨x, hx⟩).1 ∉ s₂ := Finset.disjoint_right.mp hdisj hy
      simp only [hx, hnot, ↓reduceDIte]
      change (if hy' : (e ⟨x, hx⟩).1 ∈ u then (e.symm ⟨_, hy'⟩).1 else _) = x
      simp only [hy, ↓reduceDIte]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
    · by_cases hy : x ∈ u
      · have hx' : (e.symm ⟨x, hy⟩).1 ∈ s₂ := Finset.mem_coe.mp (e.symm ⟨x, hy⟩).2
        simp only [hx, hy, ↓reduceDIte]
        change (if hx'' : (e.symm ⟨x, hy⟩).1 ∈ s₂ then (e ⟨_, hx''⟩).1 else _) = x
        simp only [hx', ↓reduceDIte]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hy⟩)
      · simp only [hx, hy, ↓reduceDIte]
  refine ⟨⟨f, f, hinv, hinv⟩, fun x hx ↦ ?_⟩
  change (f x).val < m; dsimp only [f]
  by_cases hxp : x ∈ p
  · have hxs2 : x ∉ s₂ := fun h ↦ (Finset.mem_sdiff.mp h).2 hxp
    have hxu : x ∉ u := fun h ↦ (Finset.mem_sdiff.mp (hu_sub h)).2 hx
    simp only [hxs2, hxu, ↓reduceDIte]; exact (Finset.mem_filter.mp hxp).2
  · have hxs2 : x ∈ s₂ := Finset.mem_sdiff.mpr ⟨hx, hxp⟩
    simp only [hxs2, ↓reduceDIte]
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hu_sub (e ⟨x, hxs2⟩).2)).1).2

/-- Coordinate-wise inclusion embedding `Fin m × Fin n ↪ Fin m' × Fin n'` for `m ≤ m'` and
`n ≤ n'`. -/
def prodCastLE {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') :
    Fin m × Fin n ↪ Fin m' × Fin n' where
  toFun q := (Fin.castLE hm q.1, Fin.castLE hn q.2)
  inj' _ _ h := Prod.ext (Fin.ext (congrArg (fun p : Fin m' × Fin n' ↦ p.1.val) h))
    (Fin.ext (congrArg (fun p : Fin m' × Fin n' ↦ p.2.val) h))

/-- Evaluation of `prodCastLE` on a pair of bounded indices. -/
lemma prodCastLE_mk {m n m' n' : ℕ} {hm : m ≤ m'} {hn : n ≤ n'}
    {p : Fin m' × Fin n'} (h1 : p.1.val < m) (h2 : p.2.val < n) :
    prodCastLE hm hn (⟨p.1.val, h1⟩, ⟨p.2.val, h2⟩) = p :=
  Prod.ext (Fin.ext rfl) (Fin.ext rfl)

/-- Componentwise evaluation of `prodCastLE`. -/
lemma prodCastLE_apply {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (q : Fin m × Fin n) :
    prodCastLE hm hn q = (Fin.castLE hm q.1, Fin.castLE hn q.2) := by rfl

private noncomputable def restrictOfLt {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (P : ProductSubstructure (Fin m') (Fin n'))
    (hlt : ∀ C ∈ P.cells, ∀ p ∈ C, p.1.val < m ∧ p.2.val < n) :
    ProductSubstructure (Fin m) (Fin n) where
  cells := P.cells.image fun C ↦
    C.preimage (prodCastLE hm hn) (prodCastLE hm hn).injective.injOn
  pairwiseDisjoint X hX Y hY hne := by
    rw [Finset.mem_coe, Finset.mem_image] at hX hY
    rcases hX with ⟨CX, hCX, rfl⟩; rcases hY with ⟨CY, hCY, rfl⟩
    have hCne : CX ≠ CY := fun h ↦ hne (by subst h; rfl)
    change Disjoint _ _; rw [Finset.disjoint_left]; intro q hqX hqY
    dsimp only [id_eq] at hqX hqY
    rw [Finset.mem_preimage] at hqX hqY
    exact Finset.disjoint_left.mp (P.pairwiseDisjoint hCX hCY hCne) hqX hqY
  nonempty_of_mem _ hX := by
    rw [Finset.mem_image] at hX; rcases hX with ⟨CX, hCX, rfl⟩
    obtain ⟨p, hp⟩ := P.nonempty_of_mem hCX; obtain ⟨h1, h2⟩ := hlt CX hCX p hp
    exact ⟨(⟨p.1.val, h1⟩, ⟨p.2.val, h2⟩),
      Finset.mem_preimage.mpr (by rw [prodCastLE_mk]; exact hp)⟩
  disjointVertex X hX := by
    rw [Finset.mem_image] at hX; rcases hX with ⟨CX, hCX, rfl⟩
    rw [isDisjointVertexCell_iff]; intro q₁ hq₁ q₂ hq₂ hqne
    rw [Finset.mem_preimage] at hq₁ hq₂
    have hdv := isDisjointVertexCell_iff.mp (P.disjointVertex hCX) hq₁ hq₂
      fun h ↦ hqne ((prodCastLE hm hn).injective h)
    exact ⟨fun h ↦ hdv.1 (congrArg (Fin.castLE hm) h),
      fun h ↦ hdv.2 (congrArg (Fin.castLE hn) h)⟩

private lemma restrictOfLt_preserves {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    {P : ProductSubstructure (Fin m') (Fin n')} (heven : P.IsEven) (hval : P.IsValid)
    (hlt : ∀ C ∈ P.cells, ∀ p ∈ C, p.1.val < m ∧ p.2.val < n) :
    let Q := restrictOfLt hm hn P hlt
    Q.IsEven ∧ Q.IsValid ∧ Q.cells.card = P.cells.card := by
  classical
  let fA : Fin m → Fin m' := Fin.castLE hm; let fB : Fin n → Fin n' := Fin.castLE hn
  let f := prodCastLE hm hn; let Q := restrictOfLt hm hn P hlt
  have hf_inj : Function.Injective f := f.injective
  have hmap {C : Finset (Fin m' × Fin n')} (hC : C ∈ P.cells) :
      (C.preimage f hf_inj.injOn).image f = C := by
    ext p; simp only [Finset.mem_image, Finset.mem_preimage]
    exact ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ hq, fun hp ↦ let ⟨h1, h2⟩ := hlt C hC p hp
      ⟨(⟨p.1.val, h1⟩, ⟨p.2.val, h2⟩), by rw [prodCastLE_mk]; exact hp, prodCastLE_mk h1 h2⟩⟩
  have hQ_mem (C₀ : Finset (Fin m × Fin n)) :
      C₀ ∈ Q.cells ↔ ∃ C ∈ P.cells, C.preimage f hf_inj.injOn = C₀ := Finset.mem_image
  have hQ_even : Q.IsEven := fun C₀ hC₀ ↦ by
    obtain ⟨C, hC, rfl⟩ := (hQ_mem C₀).mp hC₀
    rw [← Finset.card_image_of_injective _ hf_inj, hmap hC]; exact heven C hC
  have hQ_card : Q.cells.card = P.cells.card := Finset.card_image_of_injOn fun C₁ hC₁ C₂ hC₂ heq ↦
    calc C₁ = (C₁.preimage f hf_inj.injOn).image f := (hmap hC₁).symm
      _ = (C₂.preimage f hf_inj.injOn).image f := congrArg (Finset.image f) heq
      _ = C₂ := hmap hC₂
  have hadjA (a₁ a₂ : Fin m) :
      Q.undirHorizGraphA.Adj a₁ a₂ ↔ P.undirHorizGraphA.Adj (fA a₁) (fA a₂) := by
    simp only [ProductSubstructure.undirHorizGraphA_adj]
    refine ⟨fun ⟨b₁, b₂, C₀, hC₀, _, h1, h2, hne⟩ ↦ ?_,
      fun ⟨b₁', b₂', C, hC, hc, h1, h2, hne⟩ ↦ ?_⟩
    · obtain ⟨C, hC, rfl⟩ := (hQ_mem C₀).mp hC₀; rw [Finset.mem_preimage] at h1 h2
      exact ⟨fB b₁, fB b₂, C, hC, heven C hC, h1, h2, fun h ↦ hne (hf_inj h)⟩
    · have hb1 := (hlt C hC _ h1).2; have hb2 := (hlt C hC _ h2).2
      have hf1 : f (a₁, ⟨b₁'.val, hb1⟩) = (fA a₁, b₁') := Prod.ext (Fin.ext rfl) (Fin.ext rfl)
      have hf2 : f (a₂, ⟨b₂'.val, hb2⟩) = (fA a₂, b₂') := Prod.ext (Fin.ext rfl) (Fin.ext rfl)
      refine ⟨⟨b₁'.val, hb1⟩, ⟨b₂'.val, hb2⟩, C.preimage f hf_inj.injOn,
        (hQ_mem _).mpr ⟨C, hC, rfl⟩,
        ?_, Finset.mem_preimage.mpr (hf1 ▸ h1), Finset.mem_preimage.mpr (hf2 ▸ h2),
        fun h ↦ hne (hf1.symm.trans ((congrArg f h).trans hf2))⟩
      rw [← Finset.card_image_of_injective _ hf_inj, hmap hC]; exact hc
  have hadjB (b₁ b₂ : Fin n) :
      Q.undirHorizGraphB.Adj b₁ b₂ ↔ P.undirHorizGraphB.Adj (fB b₁) (fB b₂) := by
    simp only [ProductSubstructure.undirHorizGraphB_adj]
    refine ⟨fun ⟨a₁, a₂, C₀, hC₀, _, h1, h2, hne⟩ ↦ ?_,
      fun ⟨a₁', a₂', C, hC, hc, h1, h2, hne⟩ ↦ ?_⟩
    · obtain ⟨C, hC, rfl⟩ := (hQ_mem C₀).mp hC₀; rw [Finset.mem_preimage] at h1 h2
      exact ⟨fA a₁, fA a₂, C, hC, heven C hC, h1, h2, fun h ↦ hne (hf_inj h)⟩
    · have ha1 := (hlt C hC _ h1).1; have ha2 := (hlt C hC _ h2).1
      have hf1 : f (⟨a₁'.val, ha1⟩, b₁) = (a₁', fB b₁) := Prod.ext (Fin.ext rfl) (Fin.ext rfl)
      have hf2 : f (⟨a₂'.val, ha2⟩, b₂) = (a₂', fB b₂) := Prod.ext (Fin.ext rfl) (Fin.ext rfl)
      refine ⟨⟨a₁'.val, ha1⟩, ⟨a₂'.val, ha2⟩, C.preimage f hf_inj.injOn,
        (hQ_mem _).mpr ⟨C, hC, rfl⟩,
        ?_, Finset.mem_preimage.mpr (hf1 ▸ h1), Finset.mem_preimage.mpr (hf2 ▸ h2),
        fun h ↦ hne (hf1.symm.trans ((congrArg f h).trans hf2))⟩
      rw [← Finset.card_image_of_injective _ hf_inj, hmap hC]; exact hc
  have hboundA {x y : Fin m'} (h : P.undirHorizGraphA.Adj x y) : x.val < m ∧ y.val < m := by
    obtain ⟨_, _, C, hC, _, h1, h2, _⟩ := h; exact ⟨(hlt C hC _ h1).1, (hlt C hC _ h2).1⟩
  have hboundB {x y : Fin n'} (h : P.undirHorizGraphB.Adj x y) : x.val < n ∧ y.val < n := by
    obtain ⟨_, _, C, hC, _, h1, h2, _⟩ := h; exact ⟨(hlt C hC _ h1).2, (hlt C hC _ h2).2⟩
  let toEdge : Q.HorizEdge → P.HorizEdge
    | Sum.inl ⟨e, he⟩ => Sum.inl ⟨Sym2.map fA e, by
        induction e using Sym2.ind with | h a₁ a₂ => exact (hadjA a₁ a₂).mp he⟩
    | Sum.inr ⟨e, he⟩ => Sum.inr ⟨Sym2.map fB e, by
        induction e using Sym2.ind with | h b₁ b₂ => exact (hadjB b₁ b₂).mp he⟩
  have htoEdge_bij : Function.Bijective toEdge := by
    refine ⟨?_, ?_⟩
    · rintro (⟨e₁, _⟩ | ⟨e₁, _⟩) (⟨e₂, _⟩ | ⟨e₂, _⟩) h
      · exact congrArg Sum.inl (Subtype.ext (Sym2.map.injective (Fin.castLE_injective hm)
          (Subtype.ext_iff.mp (Sum.inl.inj h))))
      · cases h
      · cases h
      · exact congrArg Sum.inr (Subtype.ext (Sym2.map.injective (Fin.castLE_injective hn)
          (Subtype.ext_iff.mp (Sum.inr.inj h))))
    · rintro (⟨e, he⟩ | ⟨e, he⟩)
      · induction e using Sym2.ind with | h x y =>
        obtain ⟨hx, hy⟩ := hboundA he
        exact ⟨Sum.inl ⟨s(⟨x.val, hx⟩, ⟨y.val, hy⟩), (hadjA _ _).mpr (by simpa [fA] using he)⟩,
          by simp [toEdge, fA]⟩
      · induction e using Sym2.ind with | h x y =>
        obtain ⟨hx, hy⟩ := hboundB he
        exact ⟨Sum.inr ⟨s(⟨x.val, hx⟩, ⟨y.val, hy⟩), (hadjB _ _).mpr (by simpa [fB] using he)⟩,
          by simp [toEdge, fB]⟩
  let edgeEquiv : Q.HorizEdge ≃ P.HorizEdge := Equiv.ofBijective toEdge htoEdge_bij
  have hcl_iff (e₁ e₂ : Q.HorizEdge) :
      Q.CellLinked e₁ e₂ ↔ P.CellLinked (edgeEquiv e₁) (edgeEquiv e₂) := by
    have hstep {a a' : Fin m} {b b' : Fin n} {C₀ : Finset (Fin m × Fin n)}
        (hC₀ : C₀ ∈ Q.cells) (hc₀ : C₀.card = 2) (h1 : (a, b) ∈ C₀) (h2 : (a', b') ∈ C₀)
        (hne : (a, b) ≠ (a', b')) :
        P.CellLinked (edgeEquiv (Sum.inl ⟨s(a, a'), ⟨b, b', C₀, hC₀, hc₀, h1, h2, hne⟩⟩))
          (edgeEquiv (Sum.inr ⟨s(b, b'), ⟨a, a', C₀, hC₀, hc₀, h1, h2, hne⟩⟩)) := by
      obtain ⟨C, hC, rfl⟩ := (hQ_mem C₀).mp hC₀; rw [Finset.mem_preimage] at h1 h2
      exact .inl ⟨fA a, fA a', fB b, fB b', C, hC, heven C hC, h1, h2, fun h ↦ hne (hf_inj h),
        rfl, rfl⟩
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [ProductSubstructure.cellLinked_def] at h
      rcases h with ⟨a, a', b, b', C₀, hC₀, hc₀, h1, h2, hne, rfl, rfl⟩ |
          ⟨a, a', b, b', C₀, hC₀, hc₀, h1, h2, hne, rfl, rfl⟩
      exacts [hstep hC₀ hc₀ h1 h2 hne, (hstep hC₀ hc₀ h1 h2 hne).symm]
    · have hback {u₁ : {e : Sym2 (Fin m) // e ∈ Q.undirHorizGraphA.edgeSet}}
          {u₂ : {e : Sym2 (Fin n) // e ∈ Q.undirHorizGraphB.edgeSet}}
          {x x' : Fin m'} {y y' : Fin n'}
          {C : Finset (Fin m' × Fin n')} (hC : C ∈ P.cells) (hc : C.card = 2)
          (h1 : (x, y) ∈ C) (h2 : (x', y') ∈ C) (hne : (x, y) ≠ (x', y'))
          (he1 : toEdge (Sum.inl u₁) = Sum.inl ⟨s(x, x'), ⟨y, y', C, hC, hc, h1, h2, hne⟩⟩)
          (he2 : toEdge (Sum.inr u₂) = Sum.inr ⟨s(y, y'), ⟨x, x', C, hC, hc, h1, h2, hne⟩⟩) :
          ∃ (a a' : Fin m) (b b' : Fin n) (C₀ : Finset (Fin m × Fin n)) (hC₀ : C₀ ∈ Q.cells)
            (hc₀ : C₀.card = 2) (h1₀ : (a, b) ∈ C₀) (h2₀ : (a', b') ∈ C₀)
            (hne₀ : (a, b) ≠ (a', b')),
            (Sum.inl u₁ : Q.HorizEdge) =
                Sum.inl ⟨s(a, a'), ⟨b, b', C₀, hC₀, hc₀, h1₀, h2₀, hne₀⟩⟩ ∧
              (Sum.inr u₂ : Q.HorizEdge) =
                Sum.inr ⟨s(b, b'), ⟨a, a', C₀, hC₀, hc₀, h1₀, h2₀, hne₀⟩⟩ := by
        have hx := hlt C hC _ h1; have hy := hlt C hC _ h2
        let a : Fin m := ⟨x.val, hx.1⟩; let a' : Fin m := ⟨x'.val, hy.1⟩
        let b : Fin n := ⟨y.val, hx.2⟩; let b' : Fin n := ⟨y'.val, hy.2⟩
        let C₀ := C.preimage f hf_inj.injOn
        have hC₀ : C₀ ∈ Q.cells := (hQ_mem C₀).mpr ⟨C, hC, rfl⟩
        have hc₀ : C₀.card = 2 := by
          rw [← Finset.card_image_of_injective _ hf_inj, hmap hC]; exact hc
        have h1₀ : (a, b) ∈ C₀ := Finset.mem_preimage.mpr
          ((prodCastLE_mk hx.1 hx.2).symm ▸ h1)
        have h2₀ : (a', b') ∈ C₀ := Finset.mem_preimage.mpr
          ((prodCastLE_mk hy.1 hy.2).symm ▸ h2)
        have hne₀ : (a, b) ≠ (a', b') := fun h ↦ hne
          ((prodCastLE_mk hx.1 hx.2).symm.trans ((congrArg f h).trans (prodCastLE_mk hy.1 hy.2)))
        have hu1' : u₁.1 = s(a, a') := Sym2.map.injective (Fin.castLE_injective hm)
          (by simpa [toEdge, fA, a, a'] using congrArg Subtype.val (Sum.inl.inj he1))
        have hu2' : u₂.1 = s(b, b') := Sym2.map.injective (Fin.castLE_injective hn)
          (by simpa [toEdge, fB, b, b'] using congrArg Subtype.val (Sum.inr.inj he2))
        have h_inl : (Sum.inl u₁ : Q.HorizEdge) =
            Sum.inl ⟨s(a, a'), ⟨b, b', C₀, hC₀, hc₀, h1₀, h2₀, hne₀⟩⟩ :=
          congrArg Sum.inl (Subtype.ext hu1')
        have h_inr : (Sum.inr u₂ : Q.HorizEdge) =
            Sum.inr ⟨s(b, b'), ⟨a, a', C₀, hC₀, hc₀, h1₀, h2₀, hne₀⟩⟩ :=
          congrArg Sum.inr (Subtype.ext hu2')
        exact ⟨a, a', b, b', C₀, hC₀, hc₀, h1₀, h2₀, hne₀, h_inl, h_inr⟩
      rw [ProductSubstructure.cellLinked_def] at h
      rcases h with ⟨x, x', y, y', C, hC, hc, h1, h2, hne, he1, he2⟩ |
          ⟨x, x', y, y', C, hC, hc, h1, h2, hne, he1, he2⟩
      · rcases e₁ with u₁ | u₁ <;> rcases e₂ with u₂ | u₂
        · cases he2
        · exact .inl (hback hC hc h1 h2 hne he1 he2)
        · cases he1
        · cases he1
      · rcases e₁ with u₁ | u₁ <;> rcases e₂ with u₂ | u₂
        · cases he2
        · cases he1
        · exact .inr (hback hC hc h1 h2 hne he1 he2)
        · cases he1
  let colEquiv : Q.Color ≃ P.Color :=
    { toFun := Quotient.lift (fun e ↦ P.colorMap (edgeEquiv e)) fun _ _ h ↦ Quotient.sound (by
        induction h with
        | rel _ _ hr => exact .rel _ _ ((hcl_iff _ _).mp hr)
        | refl => exact .refl _ | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
      invFun := Quotient.lift (fun e' ↦ Q.colorMap (edgeEquiv.symm e')) fun _ _ h ↦
        Quotient.sound (by
          induction h with
          | rel _ _ hr => exact .rel _ _ ((hcl_iff _ _).mpr (by simpa using hr))
          | refl => exact .refl _ | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
      left_inv := fun c ↦ by
        induction c using Quotient.ind with | _ e =>
        change Q.colorMap (edgeEquiv.symm (edgeEquiv e)) = Q.colorMap e
        rw [Equiv.symm_apply_apply]
      right_inv := fun c ↦ by
        induction c using Quotient.ind with | _ e' =>
        change P.colorMap (edgeEquiv (edgeEquiv.symm e')) = P.colorMap e'
        rw [Equiv.apply_symm_apply] }
  have hcol_inl (a₁ a₂ : Fin m) (h : Q.undirHorizGraphA.Adj a₁ a₂) :
      colEquiv (Q.colorMap (Sum.inl ⟨s(a₁, a₂), h⟩)) =
        P.colorMap (Sum.inl ⟨s(fA a₁, fA a₂), (hadjA a₁ a₂).mp h⟩) := by
    change P.colorMap (edgeEquiv (Sum.inl ⟨s(a₁, a₂), h⟩)) = _
    exact congrArg (P.colorMap ∘ Sum.inl) (Subtype.ext (Sym2.map_mk fA a₁ a₂))
  have hcol_inr (b₁ b₂ : Fin n) (h : Q.undirHorizGraphB.Adj b₁ b₂) :
      colEquiv (Q.colorMap (Sum.inr ⟨s(b₁, b₂), h⟩)) =
        P.colorMap (Sum.inr ⟨s(fB b₁, fB b₂), (hadjB b₁ b₂).mp h⟩) := by
    change P.colorMap (edgeEquiv (Sum.inr ⟨s(b₁, b₂), h⟩)) = _
    exact congrArg (P.colorMap ∘ Sum.inr) (Subtype.ext (Sym2.map_mk fB b₁ b₂))
  have hQ_val : Q.IsValid := by
    rw [ProductSubstructure.isValid_iff_exists_hasNoFold_and_hasTripleGirth]
    obtain ⟨O, hf, _, htg⟩ := hval
    have hisOA : (⟨fun a₁ a₂ ↦ O.horizA.Adj (fA a₁) (fA a₂)⟩ : Digraph (Fin m)).IsOrientationOf
        Q.undirHorizGraphA := by
      rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
      refine ⟨by ext x y; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj,
          iff_false, not_and]; exact O.isOrientationA.isOriented.not_adj_symm, by
        ext x y; simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj, hadjA]
        exact ⟨fun h ↦ h.elim O.isOrientationA.adj_of_adj
            fun h' ↦ (O.isOrientationA.adj_of_adj h').symm,
          O.isOrientationA.adj_or_adj_of_adj⟩⟩
    have hisOB : (⟨fun b₁ b₂ ↦ O.horizB.Adj (fB b₁) (fB b₂)⟩ : Digraph (Fin n)).IsOrientationOf
        Q.undirHorizGraphB := by
      rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
      refine ⟨by ext x y; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj,
          iff_false, not_and]; exact O.isOrientationB.isOriented.not_adj_symm, by
        ext x y; simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj, hadjB]
        exact ⟨fun h ↦ h.elim O.isOrientationB.adj_of_adj
            fun h' ↦ (O.isOrientationB.adj_of_adj h').symm,
          O.isOrientationB.adj_or_adj_of_adj⟩⟩
    let OQ : Q.Orientation :=
      { horizA := ⟨fun a₁ a₂ ↦ O.horizA.Adj (fA a₁) (fA a₂)⟩
        horizB := ⟨fun b₁ b₂ ↦ O.horizB.Adj (fB b₁) (fB b₂)⟩
        isOrientationA := hisOA, isOrientationB := hisOB
        compat := fun C₀ hC₀ _ a a' b b' h1 h2 hne ↦ by
          obtain ⟨C, hC, rfl⟩ := (hQ_mem C₀).mp hC₀; rw [Finset.mem_preimage] at h1 h2
          exact O.compat hC (heven C hC) h1 h2 fun h ↦ hne (hf_inj h) }
    have harc (v w : Fin m ⊕ Fin n) (mv : Q.MiddleVert) :
        OQ.HasIncidentArcTag v w mv ↔
          O.HasIncidentArcTag (Sum.map fA fB v) (Sum.map fA fB w) (colEquiv mv.1, mv.2) := by
      rcases v with a₁ | b₁ <;> rcases w with a₂ | b₂ <;> rcases mv with ⟨c, _ | _⟩ <;>
        simp only [Sum.map_inl, Sum.map_inr,
          ProductSubstructure.Orientation.hasIncidentArcTag_inl_inl_outDir,
          ProductSubstructure.Orientation.hasIncidentArcTag_inl_inl_inDir,
          ProductSubstructure.Orientation.hasIncidentArcTag_inr_inr_outDir,
          ProductSubstructure.Orientation.hasIncidentArcTag_inr_inr_inDir,
          ProductSubstructure.Orientation.not_hasIncidentArcTag_inl_inr,
          ProductSubstructure.Orientation.not_hasIncidentArcTag_inr_inl]
      · exact ⟨fun ⟨h, ha, hc⟩ ↦ ⟨(hadjA _ _).mp h, ha, by rw [← hc, hcol_inl]⟩,
          fun ⟨h, ha, hc⟩ ↦ ⟨(hadjA _ _).mpr h, ha,
            colEquiv.injective (by rw [hcol_inl]; exact hc)⟩⟩
      · exact ⟨fun ⟨h, ha, hc⟩ ↦ ⟨(hadjA _ _).mp h, ha, by rw [← hc, hcol_inl]⟩,
          fun ⟨h, ha, hc⟩ ↦ ⟨(hadjA _ _).mpr h, ha,
            colEquiv.injective (by rw [hcol_inl]; exact hc)⟩⟩
      · exact ⟨fun ⟨h, hb, hc⟩ ↦ ⟨(hadjB _ _).mp h, hb, by rw [← hc, hcol_inr]⟩,
          fun ⟨h, hb, hc⟩ ↦ ⟨(hadjB _ _).mpr h, hb,
            colEquiv.injective (by rw [hcol_inr]; exact hc)⟩⟩
      · exact ⟨fun ⟨h, hb, hc⟩ ↦ ⟨(hadjB _ _).mp h, hb, by rw [← hc, hcol_inr]⟩,
          fun ⟨h, hb, hc⟩ ↦ ⟨(hadjB _ _).mpr h, hb,
            colEquiv.injective (by rw [hcol_inr]; exact hc)⟩⟩
    have hsurj {v : Fin m ⊕ Fin n} {w' : Fin m' ⊕ Fin n'} {mv : Q.MiddleVert}
        (h : O.HasIncidentArcTag (Sum.map fA fB v) w' (colEquiv mv.1, mv.2)) :
        ∃ w : Fin m ⊕ Fin n, Sum.map fA fB w = w' := by
      rcases v with a₁ | b₁ <;> rcases w' with a₂ | b₂ <;> rcases mv with ⟨c, _ | _⟩
      · exact ⟨Sum.inl ⟨a₂.val, (hboundA h.1).1⟩, congrArg Sum.inl (Fin.ext rfl)⟩
      · exact ⟨Sum.inl ⟨a₂.val, (hboundA h.1).2⟩, congrArg Sum.inl (Fin.ext rfl)⟩
      all_goals try exact h.elim
      · exact ⟨Sum.inr ⟨b₂.val, (hboundB h.1).1⟩, congrArg Sum.inr (Fin.ext rfl)⟩
      · exact ⟨Sum.inr ⟨b₂.val, (hboundB h.1).2⟩, congrArg Sum.inr (Fin.ext rfl)⟩
    have hnfQ : OQ.HasNoFold := by
      rw [OQ.hasNoFold_iff_arcTag_inj]; intro v w₁ w₂ mv h₁ h₂
      have heq := O.hasNoFold_iff_arcTag_inj.mp hf
        ((harc v w₁ mv).mp h₁) ((harc v w₂ mv).mp h₂)
      exact (Sum.map_injective.mpr ⟨Fin.castLE_injective hm, Fin.castLE_injective hn⟩) heq
    have hmlEmb : OQ.middleLink ↪g O.middleLink :=
      { toFun := Sum.map (Sum.map fA fB) (Prod.map colEquiv id)
        inj' := fun x₁ x₂ h ↦ by
          rcases x₁ with v₁ | ⟨c₁, d₁⟩ <;> rcases x₂ with v₂ | ⟨c₂, d₂⟩
          · simp only [Sum.map_inl, Sum.inl.injEq] at h
            exact congrArg Sum.inl
              ((Sum.map_injective.mpr ⟨Fin.castLE_injective hm, Fin.castLE_injective hn⟩) h)
          · cases h
          · cases h
          · simp only [Sum.map_inr, Sum.inr.injEq, Prod.map_apply, id_eq, Prod.mk.injEq] at h
            exact congrArg Sum.inr (Prod.ext (colEquiv.injective h.1) h.2)
        map_rel_iff' := by
          rintro (v₁ | ⟨c₁, d₁⟩) (v₂ | ⟨c₂, d₂⟩)
          · change O.middleLink.Adj (Sum.inl (Sum.map fA fB v₁)) (Sum.inl (Sum.map fA fB v₂)) ↔
              OQ.middleLink.Adj (Sum.inl v₁) (Sum.inl v₂)
            simp only [ProductSubstructure.Orientation.middleLink_adj_inl_inl]
          · change O.middleLink.Adj (Sum.inl (Sum.map fA fB v₁)) (Sum.inr (colEquiv c₂, d₂)) ↔
              OQ.middleLink.Adj (Sum.inl v₁) (Sum.inr (c₂, d₂))
            rw [ProductSubstructure.Orientation.middleLink_adj_inl_inr,
              ProductSubstructure.Orientation.middleLink_adj_inl_inr,
              OQ.middleAdj_iff_exists_arcTag, O.middleAdj_iff_exists_arcTag]
            exact ⟨fun ⟨w', hw'⟩ ↦ let ⟨w, hw⟩ := hsurj (mv := (c₂, d₂)) hw'
                ⟨w, (harc v₁ w (c₂, d₂)).mpr (hw ▸ hw')⟩,
              fun ⟨w, hw⟩ ↦ ⟨_, (harc v₁ w (c₂, d₂)).mp hw⟩⟩
          · change O.middleLink.Adj (Sum.inr (colEquiv c₁, d₁)) (Sum.inl (Sum.map fA fB v₂)) ↔
              OQ.middleLink.Adj (Sum.inr (c₁, d₁)) (Sum.inl v₂)
            rw [ProductSubstructure.Orientation.middleLink_adj_inr_inl,
              ProductSubstructure.Orientation.middleLink_adj_inr_inl,
              OQ.middleAdj_iff_exists_arcTag, O.middleAdj_iff_exists_arcTag]
            exact ⟨fun ⟨w', hw'⟩ ↦ let ⟨w, hw⟩ := hsurj (mv := (c₁, d₁)) hw'
                ⟨w, (harc v₂ w (c₁, d₁)).mpr (hw ▸ hw')⟩,
              fun ⟨w, hw⟩ ↦ ⟨_, (harc v₂ w (c₁, d₁)).mp hw⟩⟩
          · change O.middleLink.Adj (Sum.inr (colEquiv c₁, d₁)) (Sum.inr (colEquiv c₂, d₂)) ↔
              OQ.middleLink.Adj (Sum.inr (c₁, d₁)) (Sum.inr (c₂, d₂))
            simp only [ProductSubstructure.Orientation.middleLink_adj_inr_inr] }
    have hegA : P.undirHorizGraphA.egirth ≤ Q.undirHorizGraphA.egirth :=
      SimpleGraph.IsContained.egirth_le
        ⟨⟨⟨fA, fun {a₁ a₂} h ↦ (hadjA a₁ a₂).mp h⟩, Fin.castLE_injective hm⟩⟩
    have hegB : P.undirHorizGraphB.egirth ≤ Q.undirHorizGraphB.egirth :=
      SimpleGraph.IsContained.egirth_le
        ⟨⟨⟨fB, fun {b₁ b₂} h ↦ (hadjB b₁ b₂).mp h⟩, Fin.castLE_injective hn⟩⟩
    have hml : halfGirth O.middleLink ≤ halfGirth OQ.middleLink :=
      halfGirth_le_of_isContained ⟨hmlEmb.toCopy⟩
    have hgp {p q : ℕ} (hgp : O.HasGirthPair p q) : OQ.HasGirthPair p q := by
      rw [ProductSubstructure.Orientation.hasGirthPair_def, OQ.ugirth_horizAB]
      rw [ProductSubstructure.Orientation.hasGirthPair_def, O.ugirth_horizAB] at hgp
      exact ⟨hgp.1.trans (min_le_min hegA hegB), hgp.2.trans hml⟩
    exact ⟨OQ, hnfQ, htg.imp hgp fun h ↦ h.imp hgp hgp⟩
  exact ⟨hQ_even, hQ_val, hQ_card⟩

/-- Coordinate-wise inclusion embedding of a `ProductSubstructure (Fin m) (Fin n)` into
`ProductSubstructure (Fin m') (Fin n')` for `m ≤ m'` and `n ≤ n'`. -/
def ProductSubstructure.embedCoords {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (P : ProductSubstructure (Fin m) (Fin n)) : ProductSubstructure (Fin m') (Fin n') where
  cells := P.cells.map (Finset.mapEmbedding (prodCastLE hm hn)).toEmbedding
  pairwiseDisjoint := fun X hX Y hY hne ↦ by
    rw [Finset.mem_coe, Finset.mem_map] at hX hY
    rcases hX with ⟨CX, hCX, rfl⟩; rcases hY with ⟨CY, hCY, rfl⟩
    have hCne : CX ≠ CY := fun h ↦ hne (by subst h; rfl)
    change Disjoint _ _; rw [Finset.disjoint_left]; intro p hpX hpY
    change p ∈ CX.map (prodCastLE hm hn) at hpX
    change p ∈ CY.map (prodCastLE hm hn) at hpY
    rw [Finset.mem_map] at hpX hpY
    rcases hpX with ⟨q₁, hq₁, rfl⟩; rcases hpY with ⟨q₂, hq₂, hqeq⟩
    have hq := (prodCastLE hm hn).injective hqeq; subst hq
    exact Finset.disjoint_left.mp (P.pairwiseDisjoint hCX hCY hCne) hq₁ hq₂
  nonempty_of_mem _ hX := by
    rw [Finset.mem_map] at hX; rcases hX with ⟨CX, hCX, rfl⟩
    exact (P.nonempty_of_mem hCX).map
  disjointVertex _ hX := by
    rw [Finset.mem_map] at hX; rcases hX with ⟨CX, hCX, rfl⟩
    rw [isDisjointVertexCell_iff]; intro p₁ hp₁ p₂ hp₂ hpne
    change p₁ ∈ CX.map (prodCastLE hm hn) at hp₁
    change p₂ ∈ CX.map (prodCastLE hm hn) at hp₂
    rw [Finset.mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨q₁, hq₁, rfl⟩; rcases hp₂ with ⟨q₂, hq₂, rfl⟩
    have hqne : q₁ ≠ q₂ := fun h ↦ hpne (congrArg (prodCastLE hm hn) h)
    have hdv := P.disjointVertex hCX hq₁ hq₂ hqne
    exact ⟨fun h ↦ hdv.1 (Fin.castLE_injective hm h),
      fun h ↦ hdv.2 (Fin.castLE_injective hn h)⟩

/-- Cells characterization of `ProductSubstructure.embedCoords`. -/
lemma cells_embedCoords {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (P : ProductSubstructure (Fin m) (Fin n)) :
    (P.embedCoords hm hn).cells =
      P.cells.map (Finset.mapEmbedding (prodCastLE hm hn)).toEmbedding := by rfl

/-- Membership characterization for `(P.embedCoords hm hn).cells`. -/
lemma mem_cells_embedCoords_iff {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    {P : ProductSubstructure (Fin m) (Fin n)} {C' : Finset (Fin m' × Fin n')} :
    C' ∈ (P.embedCoords hm hn).cells ↔ ∃ C ∈ P.cells, C.map (prodCastLE hm hn) = C' := by
  rw [cells_embedCoords, Finset.mem_map]; rfl

private lemma twoCellSubstructure_embedCoords {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (P : ProductSubstructure (Fin m) (Fin n)) :
    (P.embedCoords hm hn).twoCellSubstructure = P.twoCellSubstructure.embedCoords hm hn := by
  ext C'
  rw [ProductSubstructure.mem_cells_twoCellSubstructure_iff, mem_cells_embedCoords_iff,
    mem_cells_embedCoords_iff]
  constructor
  · rintro ⟨⟨C, hC, rfl⟩, hc⟩
    rw [Finset.card_map] at hc
    exact ⟨C, ProductSubstructure.mem_cells_twoCellSubstructure_iff.mpr ⟨hC, hc⟩, rfl⟩
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨hCP, hc⟩ := ProductSubstructure.mem_cells_twoCellSubstructure_iff.mp hC
    exact ⟨⟨C, hCP, rfl⟩, by rw [Finset.card_map, hc]⟩

private lemma restrictOfLt_embedCoords {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (P : ProductSubstructure (Fin m') (Fin n'))
    (hlt : ∀ C ∈ P.cells, ∀ p ∈ C, p.1.val < m ∧ p.2.val < n) :
    (restrictOfLt hm hn P hlt).embedCoords hm hn = P := by
  ext C'
  rw [mem_cells_embedCoords_iff]
  change (∃ C₀ ∈ (restrictOfLt hm hn P hlt).cells, C₀.map (prodCastLE hm hn) = C') ↔
    C' ∈ P.cells
  constructor
  · rintro ⟨C₀, hC₀, rfl⟩
    change C₀ ∈ P.cells.image _ at hC₀
    rw [Finset.mem_image] at hC₀; rcases hC₀ with ⟨C, hC, rfl⟩
    have hmap : (C.preimage (prodCastLE hm hn) (prodCastLE hm hn).injective.injOn).map
        (prodCastLE hm hn) = C := by
      ext p; simp only [Finset.mem_map, Finset.mem_preimage]
      exact ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ hq, fun hp ↦ let ⟨h1, h2⟩ := hlt C hC p hp
        ⟨(⟨p.1.val, h1⟩, ⟨p.2.val, h2⟩), by rw [prodCastLE_mk]; exact hp, prodCastLE_mk h1 h2⟩⟩
    rwa [hmap]
  · intro hC'
    let C₀ := C'.preimage (prodCastLE hm hn) (prodCastLE hm hn).injective.injOn
    refine ⟨C₀, Finset.mem_image.mpr ⟨C', hC', rfl⟩, ?_⟩
    ext p; simp only [C₀, Finset.mem_map, Finset.mem_preimage]
    exact ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ hq, fun hp ↦ let ⟨h1, h2⟩ := hlt C' hC' p hp
      ⟨(⟨p.1.val, h1⟩, ⟨p.2.val, h2⟩), by rw [prodCastLE_mk]; exact hp, prodCastLE_mk h1 h2⟩⟩

/-- Coordinate inclusion `embedCoords` reflects `IsEven`. -/
lemma isEven_of_embedCoords {m n m' n' : ℕ} {hm : m ≤ m'} {hn : n ≤ n'}
    {Q : ProductSubstructure (Fin m) (Fin n)} (heven : (Q.embedCoords hm hn).IsEven) :
    Q.IsEven := fun C hC ↦ by
  have h := heven (C.map (prodCastLE hm hn)) ((mem_cells_embedCoords_iff hm hn).mpr ⟨C, hC, rfl⟩)
  simpa using h

/-- Coordinate inclusion `embedCoords` reflects validity `IsValid`. -/
theorem isValid_of_embedCoords {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    {Q : ProductSubstructure (Fin m) (Fin n)} (hval : (Q.embedCoords hm hn).IsValid) :
    Q.IsValid := by
  classical
  let Q₂ := Q.twoCellSubstructure
  have hval₂ : (Q₂.embedCoords hm hn).IsValid := by
    rw [← twoCellSubstructure_embedCoords]
    exact (Q.embedCoords hm hn).isValid_twoCellSubstructure_iff.mpr hval
  have heven₂ : (Q₂.embedCoords hm hn).IsEven := by
    rw [← twoCellSubstructure_embedCoords]
    exact (Q.embedCoords hm hn).isEven_twoCellSubstructure
  have hlt : ∀ C' ∈ (Q₂.embedCoords hm hn).cells, ∀ p ∈ C', p.1.val < m ∧ p.2.val < n := by
    intro C' hC' p hp
    rcases (mem_cells_embedCoords_iff hm hn).mp hC' with ⟨C, _, rfl⟩
    rcases Finset.mem_map.mp hp with ⟨q, _, rfl⟩
    exact ⟨q.1.isLt, q.2.isLt⟩
  have hres := restrictOfLt_preserves hm hn heven₂ hval₂ hlt
  have hrec : restrictOfLt hm hn (Q₂.embedCoords hm hn) hlt = Q₂ := by
    ext C
    change C ∈ (Q₂.embedCoords hm hn).cells.image _ ↔ C ∈ Q₂.cells
    rw [Finset.mem_image]
    constructor
    · rintro ⟨C', hC', rfl⟩
      rcases (mem_cells_embedCoords_iff hm hn).mp hC' with ⟨D, hD, rfl⟩
      have hpre : (D.map (prodCastLE hm hn)).preimage (prodCastLE hm hn)
          (prodCastLE hm hn).injective.injOn = D := by
        ext q; simp
      rwa [hpre]
    · intro hC
      refine ⟨C.map (prodCastLE hm hn), (mem_cells_embedCoords_iff hm hn).mpr ⟨C, hC, rfl⟩, ?_⟩
      ext q; simp
  rw [← Q.isValid_twoCellSubstructure_iff]
  simpa [hrec] using hres.2.1

/-- Embedding lemma: any valid `2`-cell subpartition `P` on `Fin m' × Fin n'` using `≤ m`
`A`-coordinates (`m ≤ m'`) and `≤ n` `B`-coordinates (`n ≤ n'`) embeds into a valid `2`-cell
subpartition `Q` on `Fin m × Fin n` with the same number of cells. -/
theorem exists_subpartition_of_card_usedCoords_le {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    {P : ProductSubstructure (Fin m') (Fin n')} (heven : P.IsEven) (hval : P.IsValid)
    (hA : P.usedLeftCoords.card ≤ m) (hB : P.usedRightCoords.card ≤ n) :
    ∃ Q : ProductSubstructure (Fin m) (Fin n),
      Q.IsEven ∧ Q.IsValid ∧ Q.cells.card = P.cells.card := by
  obtain ⟨σ, hσ⟩ := exists_perm_lt_of_card_le hm P.usedLeftCoords hA
  obtain ⟨τ, hτ⟩ := exists_perm_lt_of_card_le hn P.usedRightCoords hB
  let P₁ := P.mapEquiv σ τ
  have heven₁ : P₁.IsEven := (P.isEven_mapEquiv_iff σ τ).mpr heven
  have hval₁ : P₁.IsValid := (P.isValid_mapEquiv_iff σ τ).mpr hval
  have hlt₁ : ∀ C ∈ P₁.cells, ∀ p ∈ C, p.1.val < m ∧ p.2.val < n := by
    intro C hC p hp
    rw [ProductSubstructure.mem_cells_mapEquiv_iff] at hC
    have hp' : (σ.symm p.1, τ.symm p.2) ∈ (σ.symm.prodCongr τ.symm).finsetCongr C := by
      rw [mem_finsetCongr_iff]; simpa using hp
    exact ⟨by simpa using hσ _ (ProductSubstructure.mem_usedLeftCoords_iff.mpr ⟨_, hC, _, hp'⟩),
      by simpa using hτ _ (ProductSubstructure.mem_usedRightCoords_iff.mpr ⟨_, hC, _, hp'⟩)⟩
  obtain ⟨hQ_even, hQ_val, hQ_card⟩ := restrictOfLt_preserves hm hn heven₁ hval₁ hlt₁
  exact ⟨restrictOfLt hm hn P₁ hlt₁, hQ_even, hQ_val, hQ_card.trans (P.card_cells_mapEquiv σ τ)⟩

/-- Parametric coordinate-restriction embedding lemma for any `SubpartitionIso`-invariant and
`embedCoords`-reflected predicate `Φ`. -/
theorem exists_subpartition_of_card_usedCoords_le_of_inv
    (Φ : ∀ {k l : ℕ}, ProductSubstructure (Fin k) (Fin l) → Prop)
    (hiso : ∀ {k l : ℕ} {P₁ P₂ : ProductSubstructure (Fin k) (Fin l)},
      P₁.SubpartitionIso P₂ → Φ P₁ → Φ P₂)
    (hembed : ∀ {k l k' l' : ℕ} (hk : k ≤ k') (hl : l ≤ l')
      {P : ProductSubstructure (Fin k) (Fin l)}, Φ (P.embedCoords hk hl) → Φ P)
    {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    {P : ProductSubstructure (Fin m') (Fin n')} (hΦ : Φ P)
    (hA : P.usedLeftCoords.card ≤ m) (hB : P.usedRightCoords.card ≤ n) :
    ∃ Q : ProductSubstructure (Fin m) (Fin n), Φ Q ∧ Q.cells.card = P.cells.card := by
  obtain ⟨σ, hσ⟩ := exists_perm_lt_of_card_le hm P.usedLeftCoords hA
  obtain ⟨τ, hτ⟩ := exists_perm_lt_of_card_le hn P.usedRightCoords hB
  let P₁ := P.mapEquiv σ τ
  have hP_iso : P.SubpartitionIso P₁ :=
    (P.subpartitionIso_iff).mpr ⟨σ, τ, rfl⟩
  have hΦ₁ : Φ P₁ := hiso hP_iso hΦ
  have hlt₁ : ∀ C ∈ P₁.cells, ∀ p ∈ C, p.1.val < m ∧ p.2.val < n := by
    intro C hC p hp
    rw [ProductSubstructure.mem_cells_mapEquiv_iff] at hC
    have hp' : (σ.symm p.1, τ.symm p.2) ∈ (σ.symm.prodCongr τ.symm).finsetCongr C := by
      rw [mem_finsetCongr_iff]; simpa using hp
    exact ⟨by simpa using hσ _ (ProductSubstructure.mem_usedLeftCoords_iff.mpr ⟨_, hC, _, hp'⟩),
      by simpa using hτ _ (ProductSubstructure.mem_usedRightCoords_iff.mpr ⟨_, hC, _, hp'⟩)⟩
  let Q := restrictOfLt hm hn P₁ hlt₁
  have hQ_embed : Q.embedCoords hm hn = P₁ := restrictOfLt_embedCoords hm hn P₁ hlt₁
  have hQ_card : Q.cells.card = P.cells.card := by
    have he1 : (Q.embedCoords hm hn).cells.card = Q.cells.card := by
      rw [cells_embedCoords, Finset.card_map]
    rw [← he1, hQ_embed]
    exact P.card_cells_mapEquiv σ τ
  exact ⟨Q, hembed hm hn (hQ_embed ▸ hΦ₁), hQ_card⟩

/-- Equivalence between a height bound on `dfsSearchOutputs m n` and a cell-count bound over all
valid `2`-cell subpartitions on `Fin m × Fin n`. -/
theorem forall_dfsSearchOutputs_card_le_iff {m n h : ℕ} :
    (∀ v ∈ dfsSearchOutputs m n, v.1.cells.card ≤ h) ↔
      (∀ P : ProductSubstructure (Fin m) (Fin n), P.IsEven → P.IsValid → P.cells.card ≤ h) := by
  refine ⟨fun hdfs P heven hval ↦ ?_, fun hall v _ ↦ hall v.1
      (ProductSubstructure.isEven_of_isSequentiallyLeftAligned
        (ProductSubstructure.isValidLeftAligned_iff.mp v.2).2)
      (ProductSubstructure.isValidLeftAligned_iff.mp v.2).1⟩
  obtain ⟨v, hv, hiso⟩ := dfsSearchOutputs_complete hval heven
  rw [hiso.card_cells_eq]; exact hdfs v hv

/-- Parametric DFS equivalence: a cell-count bound over `{v ∈ dfsSearchOutputs m n | Φ v.1}` is
equivalent to a cell-count bound over all `Φ`-structures on `Fin m × Fin n`. -/
theorem forall_dfsSearchOutputs_card_le_of_inv_iff
    (Φ : ∀ {k l : ℕ}, ProductSubstructure (Fin k) (Fin l) → Prop)
    (hvalid : ∀ {k l : ℕ} {P : ProductSubstructure (Fin k) (Fin l)},
      Φ P → P.IsEven ∧ P.IsValid)
    (hiso : ∀ {k l : ℕ} {P₁ P₂ : ProductSubstructure (Fin k) (Fin l)},
      P₁.SubpartitionIso P₂ → Φ P₁ → Φ P₂)
    {m n h : ℕ} :
    (∀ v ∈ dfsSearchOutputs m n, Φ v.1 → v.1.cells.card ≤ h) ↔
      (∀ P : ProductSubstructure (Fin m) (Fin n), Φ P → P.cells.card ≤ h) := by
  refine ⟨fun hdfs P hΦ ↦ ?_, fun hall v _ hΦ ↦ hall v.1 hΦ⟩
  obtain ⟨heven, hval⟩ := hvalid hΦ
  obtain ⟨v, hv, hPiso⟩ := dfsSearchOutputs_complete hval heven
  rw [hPiso.card_cells_eq]
  exact hdfs v hv (hiso hPiso hΦ)

private lemma twoCellSubstructure_card_eq_div_two {m' n' : ℕ}
    {P : ProductSubstructure (Fin m') (Fin n')} (hfull : P.IsFullPartition)
    (heo : P.IsEvenOrOdd) : P.twoCellSubstructure.cells.card = (m' * n') / 2 := by
  rcases P.isEvenOrOdd_iff.mp heo with heven | hodd
  · have hmul := P.card_mul_eq_two_mul_card_cells hfull heven
    rw [Fintype.card_fin, Fintype.card_fin] at hmul
    rw [ProductSubstructure.twoCellSubstructure_eq_self_of_isEven heven]; omega
  · have hmul := P.card_mul_add_one_eq_two_mul_card_cells hfull hodd
    have hc := P.card_cells_twoCellSubstructure_add_one_of_isOdd hodd
    rw [Fintype.card_fin, Fintype.card_fin] at hmul; omega

private lemma exists_subset_twoCell_usedCoords_le {m' n' h : ℕ}
    {P : ProductSubstructure (Fin m') (Fin n')}
    (hfull : P.IsFullPartition) (heo : P.IsEvenOrOdd)
    (hh : 1 ≤ h) (hcard : h + 1 ≤ P.twoCellSubstructure.cells.card) :
    ∃ Q : ProductSubstructure (Fin m') (Fin n'),
      Q ≤ P.twoCellSubstructure ∧ Q.cells.card = h + 1 ∧
      Q.usedLeftCoords.card ≤ 2 * h + 1 ∧ Q.usedRightCoords.card ≤ 2 * h + 1 := by
  classical
  let T := P.twoCellSubstructure
  have hT_pos : 0 < T.cells.card := Nat.lt_of_lt_of_le (Nat.succ_pos h) hcard
  obtain ⟨C₁, hC₁T⟩ := Finset.card_pos.mp hT_pos
  obtain ⟨hC₁P, hc₁⟩ := ProductSubstructure.mem_cells_twoCellSubstructure_iff.mp hC₁T
  obtain ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, hpq, hC₁_eq⟩ := Finset.card_eq_two.mp hc₁
  have hp_mem : (a₁, b₁) ∈ C₁ := hC₁_eq ▸ Finset.mem_insert_self _ _
  have hq_mem : (a₂, b₂) ∈ C₁ := hC₁_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨ha_ne, hb_ne⟩ := P.disjointVertex hC₁P hp_mem hq_mem hpq
  dsimp only at ha_ne hb_ne
  let u₁ : Fin m' × Fin n' := (a₁, b₂)
  let u₂ : Fin m' × Fin n' := (a₂, b₁)
  have hu_ne : u₁ ≠ u₂ := fun e ↦ ha_ne (congrArg Prod.fst e)
  have hu₁_not : u₁ ∉ C₁ := by
    rw [hC₁_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, u₁]
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact hb_ne h.symm
    · exact ha_ne h
  have hu₂_not : u₂ ∉ C₁ := by
    rw [hC₁_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, u₂]
    rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact ha_ne h.symm
    · exact hb_ne h
  obtain ⟨D₁, hD₁P, hu₁D₁⟩ := hfull u₁
  obtain ⟨D₂, hD₂P, hu₂D₂⟩ := hfull u₂
  have hD_two : D₁ ∈ T.cells ∨ D₂ ∈ T.cells := by
    by_contra hnone; push Not at hnone
    rcases P.isEvenOrOdd_iff.mp heo with heven | hodd
    · exact hnone.1
        (ProductSubstructure.mem_cells_twoCellSubstructure_iff.mpr ⟨hD₁P, heven D₁ hD₁P⟩)
    · obtain ⟨⟨C₀, _, huniq⟩, hcards⟩ := P.isOdd_iff.mp hodd
      have hcD₁ : D₁.card = 1 := (hcards D₁ hD₁P).resolve_right fun h2 ↦
        hnone.1 (ProductSubstructure.mem_cells_twoCellSubstructure_iff.mpr ⟨hD₁P, h2⟩)
      have hcD₂ : D₂.card = 1 := (hcards D₂ hD₂P).resolve_right fun h2 ↦
        hnone.2 (ProductSubstructure.mem_cells_twoCellSubstructure_iff.mpr ⟨hD₂P, h2⟩)
      have hDeq : D₁ = D₂ := (huniq D₁ ⟨hD₁P, hcD₁⟩).trans (huniq D₂ ⟨hD₂P, hcD₂⟩).symm
      rw [← hDeq] at hu₂D₂
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcD₁
      rw [hx, Finset.mem_singleton] at hu₁D₁ hu₂D₂
      exact hu_ne (hu₁D₁.trans hu₂D₂.symm)
  obtain ⟨C₂, hC₂T, hC₂_hit⟩ : ∃ C₂ ∈ T.cells, u₁ ∈ C₂ ∨ u₂ ∈ C₂ :=
    hD_two.elim (fun h1 ↦ ⟨D₁, h1, .inl hu₁D₁⟩) fun h2 ↦ ⟨D₂, h2, .inr hu₂D₂⟩
  have hC₂_ne : C₂ ≠ C₁ := by
    rintro rfl; exact hC₂_hit.elim hu₁_not hu₂_not
  have hc₂ : C₂.card = 2 := (ProductSubstructure.mem_cells_twoCellSubstructure_iff.mp hC₂T).2
  have hU_left : (C₁.image Prod.fst ∪ C₂.image Prod.fst).card ≤ 3 := by
    have hinter : 1 ≤ (C₁.image Prod.fst ∩ C₂.image Prod.fst).card := Finset.card_pos.mpr (by
      rcases hC₂_hit with h1 | h2
      · exact ⟨a₁, Finset.mem_inter.mpr
          ⟨Finset.mem_image.mpr ⟨_, hp_mem, rfl⟩, Finset.mem_image.mpr ⟨_, h1, rfl⟩⟩⟩
      · exact ⟨a₂, Finset.mem_inter.mpr
          ⟨Finset.mem_image.mpr ⟨_, hq_mem, rfl⟩, Finset.mem_image.mpr ⟨_, h2, rfl⟩⟩⟩)
    have hcu := Finset.card_union_add_card_inter (C₁.image Prod.fst) (C₂.image Prod.fst)
    have h1 : (C₁.image Prod.fst).card ≤ 2 := Finset.card_image_le.trans hc₁.le
    have h2 : (C₂.image Prod.fst).card ≤ 2 := Finset.card_image_le.trans hc₂.le
    omega
  have hU_right : (C₁.image Prod.snd ∪ C₂.image Prod.snd).card ≤ 3 := by
    have hinter : 1 ≤ (C₁.image Prod.snd ∩ C₂.image Prod.snd).card := Finset.card_pos.mpr (by
      rcases hC₂_hit with h1 | h2
      · exact ⟨b₂, Finset.mem_inter.mpr
          ⟨Finset.mem_image.mpr ⟨_, hq_mem, rfl⟩, Finset.mem_image.mpr ⟨_, h1, rfl⟩⟩⟩
      · exact ⟨b₁, Finset.mem_inter.mpr
          ⟨Finset.mem_image.mpr ⟨_, hp_mem, rfl⟩, Finset.mem_image.mpr ⟨_, h2, rfl⟩⟩⟩)
    have hcu := Finset.card_union_add_card_inter (C₁.image Prod.snd) (C₂.image Prod.snd)
    have h1 : (C₁.image Prod.snd).card ≤ 2 := Finset.card_image_le.trans hc₁.le
    have h2 : (C₂.image Prod.snd).card ≤ 2 := Finset.card_image_le.trans hc₂.le
    omega
  let pair : Finset (Finset (Fin m' × Fin n')) := {C₁, C₂}
  have hpair_sub : pair ⊆ T.cells := fun C hC ↦ by
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hC
    exact hC.elim (fun e ↦ e ▸ hC₁T) fun e ↦ e ▸ hC₂T
  have hpair_card : pair.card = 2 := Finset.card_pair hC₂_ne.symm
  have hrem_card : h - 1 ≤ (T.cells \ pair).card := by
    have hs : (T.cells \ pair).card = T.cells.card - pair.card :=
      Finset.card_sdiff_of_subset hpair_sub
    have hT_ge : h + 1 ≤ T.cells.card := hcard
    rw [hs, hpair_card]; omega
  obtain ⟨S', hS'_sub, hS'_card⟩ := Finset.exists_subset_card_eq hrem_card
  let S := pair ∪ S'
  have hS_sub : S ⊆ T.cells := Finset.union_subset hpair_sub (hS'_sub.trans Finset.sdiff_subset)
  have hdisj_S : Disjoint pair S' := Finset.disjoint_left.mpr fun C hCp hCS' ↦
    (Finset.mem_sdiff.mp (hS'_sub hCS')).2 hCp
  have hS_card : S.card = h + 1 := by
    rw [Finset.card_union_of_disjoint hdisj_S, hpair_card, hS'_card]; omega
  let Q : ProductSubstructure (Fin m') (Fin n') :=
    { cells := S
      pairwiseDisjoint := T.pairwiseDisjoint.subset hS_sub
      nonempty_of_mem _ hC := T.nonempty_of_mem (hS_sub hC)
      disjointVertex _ hC := T.disjointVertex (hS_sub hC) }
  have hQ_le : Q ≤ T := hS_sub
  have hQ_left : Q.usedLeftCoords.card ≤ 2 * h + 1 := by
    rw [ProductSubstructure.usedLeftCoords_def]
    change (S.biUnion fun C ↦ C.image Prod.fst).card ≤ 2 * h + 1
    rw [show S = pair ∪ S' by rfl, Finset.union_biUnion]
    have hpair_bi : (pair.biUnion fun C ↦ C.image Prod.fst) =
        C₁.image Prod.fst ∪ C₂.image Prod.fst := by
      simp [pair]
    have hS'_le : (S'.biUnion fun C ↦ C.image Prod.fst).card ≤ 2 * S'.card := by
      calc (S'.biUnion fun C ↦ C.image Prod.fst).card
          ≤ ∑ C ∈ S', (C.image Prod.fst).card := Finset.card_biUnion_le
        _ ≤ ∑ C ∈ S', C.card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ = ∑ _C ∈ S', 2 := Finset.sum_congr rfl fun C hC ↦
            (ProductSubstructure.mem_cells_twoCellSubstructure_iff.mp
              (hS'_sub.trans Finset.sdiff_subset hC)).2
        _ = 2 * S'.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    refine (Finset.card_union_le _ _).trans ?_
    rw [hpair_bi]; omega
  have hQ_right : Q.usedRightCoords.card ≤ 2 * h + 1 := by
    rw [ProductSubstructure.usedRightCoords_def]
    change (S.biUnion fun C ↦ C.image Prod.snd).card ≤ 2 * h + 1
    rw [show S = pair ∪ S' by rfl, Finset.union_biUnion]
    have hpair_bi : (pair.biUnion fun C ↦ C.image Prod.snd) =
        C₁.image Prod.snd ∪ C₂.image Prod.snd := by
      simp [pair]
    have hS'_le : (S'.biUnion fun C ↦ C.image Prod.snd).card ≤ 2 * S'.card := by
      calc (S'.biUnion fun C ↦ C.image Prod.snd).card
          ≤ ∑ C ∈ S', (C.image Prod.snd).card := Finset.card_biUnion_le
        _ ≤ ∑ C ∈ S', C.card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ = ∑ _C ∈ S', 2 := Finset.sum_congr rfl fun C hC ↦
            (ProductSubstructure.mem_cells_twoCellSubstructure_iff.mp
              (hS'_sub.trans Finset.sdiff_subset hC)).2
        _ = 2 * S'.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    refine (Finset.card_union_le _ _).trans ?_
    rw [hpair_bi]; omega
  exact ⟨Q, hQ_le, hS_card, hQ_left, hQ_right⟩

/-- Sharp no-example criterion (minimum form) for an arbitrary decreasing, isomorphism-invariant,
and coordinate-embedding-reflected search constraint `Φ`: if `2 ≤ m`, `2 ≤ n`, every `Φ`-structure
on `Fin m × Fin n` has at most `h` cells, and `2 * h < min m n`, then no full even-or-odd
product structure `P'` on `Fin m' × Fin n'` (`m ≤ m'`, `n ≤ n'`) can satisfy
`Φ P'.twoCellSubstructure`. -/
theorem noExampleCriterion_min
    (Φ : ∀ {k l : ℕ}, ProductSubstructure (Fin k) (Fin l) → Prop)
    (hmono : ∀ {k l : ℕ} {P Q : ProductSubstructure (Fin k) (Fin l)}, P ≤ Q → Φ Q → Φ P)
    (hiso : ∀ {k l : ℕ} {P₁ P₂ : ProductSubstructure (Fin k) (Fin l)},
      P₁.SubpartitionIso P₂ → Φ P₁ → Φ P₂)
    (hembed : ∀ {k l k' l' : ℕ} (hk : k ≤ k') (hl : l ≤ l')
      {P : ProductSubstructure (Fin k) (Fin l)}, Φ (P.embedCoords hk hl) → Φ P)
    {m n h : ℕ} (hm2 : 2 ≤ m) (hn2 : 2 ≤ n)
    (hmax : ∀ P : ProductSubstructure (Fin m) (Fin n), Φ P → P.cells.card ≤ h)
    (hbound : 2 * h < min m n) :
    ∀ {m' n' : ℕ}, m ≤ m' → n ≤ n' →
      ¬ ∃ P' : ProductSubstructure (Fin m') (Fin n'),
        P'.IsFullPartition ∧ P'.IsEvenOrOdd ∧ Φ P'.twoCellSubstructure := by
  classical
  rintro m' n' hm hn ⟨P', hfull, heo, hΦ⟩
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · have hmul : 4 ≤ m' * n' := by nlinarith
    have hcard_ge : 1 ≤ P'.twoCellSubstructure.cells.card := by
      rw [twoCellSubstructure_card_eq_div_two hfull heo]; omega
    obtain ⟨C₁, hC₁⟩ := Finset.card_pos.mp hcard_ge
    let Q₀ : ProductSubstructure (Fin m') (Fin n') :=
      { cells := {C₁}
        pairwiseDisjoint := by simp
        nonempty_of_mem _ hC :=
          P'.twoCellSubstructure.nonempty_of_mem (Finset.mem_singleton.mp hC ▸ hC₁)
        disjointVertex _ hC :=
          P'.twoCellSubstructure.disjointVertex (Finset.mem_singleton.mp hC ▸ hC₁) }
    have hQ₀_le : Q₀ ≤ P'.twoCellSubstructure := Finset.singleton_subset_iff.mpr hC₁
    have hQ₀_even : Q₀.IsEven := P'.isEven_twoCellSubstructure.mono hQ₀_le
    have hA : Q₀.usedLeftCoords.card ≤ m :=
      (ProductSubstructure.card_usedLeftCoords_le_two_mul_card hQ₀_even).trans
        (by change 2 * ({C₁} : Finset _).card ≤ m; simpa using hm2)
    have hB : Q₀.usedRightCoords.card ≤ n :=
      (ProductSubstructure.card_usedRightCoords_le_two_mul_card hQ₀_even).trans
        (by change 2 * ({C₁} : Finset _).card ≤ n; simpa using hn2)
    obtain ⟨Q, hQΦ, hQcard⟩ := exists_subpartition_of_card_usedCoords_le_of_inv Φ hiso hembed
      hm hn (hmono hQ₀_le hΦ) hA hB
    have hle := hmax Q hQΦ
    have hc1 : Q₀.cells.card = 1 := Finset.card_singleton C₁
    omega
  · have hm_lt : 2 * h + 1 ≤ m' :=
      (Nat.succ_le_of_lt (lt_of_lt_of_le hbound (min_le_left m n))).trans hm
    have hn_lt : 2 * h + 1 ≤ n' :=
      (Nat.succ_le_of_lt (lt_of_lt_of_le hbound (min_le_right m n))).trans hn
    have hcard_ge : h + 1 ≤ P'.twoCellSubstructure.cells.card := by
      rw [twoCellSubstructure_card_eq_div_two hfull heo]
      have hmul : (2 * h + 1) * (2 * h + 1) ≤ m' * n' := Nat.mul_le_mul hm_lt hn_lt
      have h4 : 2 * (h + 1) ≤ m' * n' := by nlinarith
      omega
    obtain ⟨Q₀, hQ₀_le, hQ₀_card, hQ₀_left, hQ₀_right⟩ :=
      exists_subset_twoCell_usedCoords_le hfull heo hh hcard_ge
    have hA : Q₀.usedLeftCoords.card ≤ m := hQ₀_left.trans (by
      have := lt_of_lt_of_le hbound (min_le_left m n); omega)
    have hB : Q₀.usedRightCoords.card ≤ n := hQ₀_right.trans (by
      have := lt_of_lt_of_le hbound (min_le_right m n); omega)
    obtain ⟨Q, hQΦ, hQcard⟩ := exists_subpartition_of_card_usedCoords_le_of_inv Φ hiso hembed
      hm hn (hmono hQ₀_le hΦ) hA hB
    have hle := hmax Q hQΦ
    omega

/-- Filtered DFS-height phrasing of `noExampleCriterion_min`. -/
theorem noExampleCriterion_min_of_dfsSearchOutputs
    (Φ : ∀ {k l : ℕ}, ProductSubstructure (Fin k) (Fin l) → Prop)
    (hvalid : ∀ {k l : ℕ} {P : ProductSubstructure (Fin k) (Fin l)},
      Φ P → P.IsEven ∧ P.IsValid)
    (hmono : ∀ {k l : ℕ} {P Q : ProductSubstructure (Fin k) (Fin l)}, P ≤ Q → Φ Q → Φ P)
    (hiso : ∀ {k l : ℕ} {P₁ P₂ : ProductSubstructure (Fin k) (Fin l)},
      P₁.SubpartitionIso P₂ → Φ P₁ → Φ P₂)
    (hembed : ∀ {k l k' l' : ℕ} (hk : k ≤ k') (hl : l ≤ l')
      {P : ProductSubstructure (Fin k) (Fin l)}, Φ (P.embedCoords hk hl) → Φ P)
    {m n h : ℕ} (hm2 : 2 ≤ m) (hn2 : 2 ≤ n)
    (hmax : ∀ v ∈ dfsSearchOutputs m n, Φ v.1 → v.1.cells.card ≤ h)
    (hbound : 2 * h < min m n) :
    ∀ {m' n' : ℕ}, m ≤ m' → n ≤ n' →
      ¬ ∃ P' : ProductSubstructure (Fin m') (Fin n'),
        P'.IsFullPartition ∧ P'.IsEvenOrOdd ∧ Φ P'.twoCellSubstructure :=
  noExampleCriterion_min Φ hmono hiso hembed hm2 hn2
    ((forall_dfsSearchOutputs_card_le_of_inv_iff Φ hvalid hiso).mp hmax) hbound

/-- Sharp no-example criterion (right-extension form) for an arbitrary decreasing,
isomorphism-invariant, and coordinate-embedding-reflected refinement `Φ` of `IsValid`: if
`1 ≤ m`, `2 ≤ n`, every `Φ`-structure on `Fin m × Fin n` has at most `h` cells, and `2 * h < n`,
then no full even-or-odd product structure `P'` on `Fin m × Fin n'` (`n ≤ n'`) can satisfy
`Φ P'.twoCellSubstructure`. -/
theorem noExampleCriterion_right
    (Φ : ∀ {k l : ℕ}, ProductSubstructure (Fin k) (Fin l) → Prop)
    (hvalid : ∀ {k l : ℕ} {P : ProductSubstructure (Fin k) (Fin l)}, Φ P → P.IsValid)
    (hmono : ∀ {k l : ℕ} {P Q : ProductSubstructure (Fin k) (Fin l)}, P ≤ Q → Φ Q → Φ P)
    (hiso : ∀ {k l : ℕ} {P₁ P₂ : ProductSubstructure (Fin k) (Fin l)},
      P₁.SubpartitionIso P₂ → Φ P₁ → Φ P₂)
    (hembed : ∀ {k l k' l' : ℕ} (hk : k ≤ k') (hl : l ≤ l')
      {P : ProductSubstructure (Fin k) (Fin l)}, Φ (P.embedCoords hk hl) → Φ P)
    {m n h : ℕ} (hm1 : 1 ≤ m) (hn2 : 2 ≤ n)
    (hmax : ∀ P : ProductSubstructure (Fin m) (Fin n), Φ P → P.cells.card ≤ h)
    (hbound : 2 * h < n) :
    ∀ {n' : ℕ}, n ≤ n' →
      ¬ ∃ P' : ProductSubstructure (Fin m) (Fin n'),
        P'.IsFullPartition ∧ P'.IsEvenOrOdd ∧ Φ P'.twoCellSubstructure := by
  classical
  rintro n' hn ⟨P', hfull, heo, hΦ⟩
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · have hval' : P'.IsValid := P'.isValid_twoCellSubstructure_iff.mp (hvalid hΦ)
    exact not_hasCounterexampleOfType_one_left (by omega : 2 ≤ n')
      (hasCounterexampleOfType_iff.mpr
        ⟨P', P'.isCounterexampleStructure_iff.mpr ⟨hfull, heo, hval'⟩⟩)
  · rcases Nat.eq_zero_or_pos h with rfl | hh
    · have hmul : 4 ≤ m * n' := by nlinarith
      have hcard_ge : 1 ≤ P'.twoCellSubstructure.cells.card := by
        rw [twoCellSubstructure_card_eq_div_two hfull heo]; omega
      obtain ⟨C₁, hC₁⟩ := Finset.card_pos.mp hcard_ge
      let Q₀ : ProductSubstructure (Fin m) (Fin n') :=
        { cells := {C₁}
          pairwiseDisjoint := by simp
          nonempty_of_mem _ hC :=
            P'.twoCellSubstructure.nonempty_of_mem (Finset.mem_singleton.mp hC ▸ hC₁)
          disjointVertex _ hC :=
            P'.twoCellSubstructure.disjointVertex (Finset.mem_singleton.mp hC ▸ hC₁) }
      have hQ₀_le : Q₀ ≤ P'.twoCellSubstructure := Finset.singleton_subset_iff.mpr hC₁
      have hQ₀_even : Q₀.IsEven := P'.isEven_twoCellSubstructure.mono hQ₀_le
      have hA : Q₀.usedLeftCoords.card ≤ m := by
        simpa [Fintype.card_fin] using Finset.card_le_univ Q₀.usedLeftCoords
      have hB : Q₀.usedRightCoords.card ≤ n :=
        (ProductSubstructure.card_usedRightCoords_le_two_mul_card hQ₀_even).trans
          (by change 2 * ({C₁} : Finset _).card ≤ n; simpa using hn2)
      obtain ⟨Q, hQΦ, hQcard⟩ := exists_subpartition_of_card_usedCoords_le_of_inv Φ hiso hembed
        le_rfl hn (hmono hQ₀_le hΦ) hA hB
      have hle := hmax Q hQΦ
      have hc1 : Q₀.cells.card = 1 := Finset.card_singleton C₁
      omega
    · have hcard_ge : h + 1 ≤ P'.twoCellSubstructure.cells.card := by
        rw [twoCellSubstructure_card_eq_div_two hfull heo]
        have hn_lt : 2 * h + 1 ≤ n' := (Nat.succ_le_of_lt hbound).trans hn
        have h4 : 2 * (h + 1) ≤ m * n' := by nlinarith
        omega
      obtain ⟨Q₀, hQ₀_le, hQ₀_card, _, hQ₀_right⟩ :=
        exists_subset_twoCell_usedCoords_le hfull heo hh hcard_ge
      have hA : Q₀.usedLeftCoords.card ≤ m := by
        simpa [Fintype.card_fin] using Finset.card_le_univ Q₀.usedLeftCoords
      have hB : Q₀.usedRightCoords.card ≤ n := hQ₀_right.trans (by omega)
      obtain ⟨Q, hQΦ, hQcard⟩ := exists_subpartition_of_card_usedCoords_le_of_inv Φ hiso hembed
        le_rfl hn (hmono hQ₀_le hΦ) hA hB
      have hle := hmax Q hQΦ
      omega

/-- Filtered DFS-height phrasing of `noExampleCriterion_right`. -/
theorem noExampleCriterion_right_of_dfsSearchOutputs
    (Φ : ∀ {k l : ℕ}, ProductSubstructure (Fin k) (Fin l) → Prop)
    (hvalid : ∀ {k l : ℕ} {P : ProductSubstructure (Fin k) (Fin l)},
      Φ P → P.IsEven ∧ P.IsValid)
    (hmono : ∀ {k l : ℕ} {P Q : ProductSubstructure (Fin k) (Fin l)}, P ≤ Q → Φ Q → Φ P)
    (hiso : ∀ {k l : ℕ} {P₁ P₂ : ProductSubstructure (Fin k) (Fin l)},
      P₁.SubpartitionIso P₂ → Φ P₁ → Φ P₂)
    (hembed : ∀ {k l k' l' : ℕ} (hk : k ≤ k') (hl : l ≤ l')
      {P : ProductSubstructure (Fin k) (Fin l)}, Φ (P.embedCoords hk hl) → Φ P)
    {m n h : ℕ} (hm1 : 1 ≤ m) (hn2 : 2 ≤ n)
    (hmax : ∀ v ∈ dfsSearchOutputs m n, Φ v.1 → v.1.cells.card ≤ h)
    (hbound : 2 * h < n) :
    ∀ {n' : ℕ}, n ≤ n' →
      ¬ ∃ P' : ProductSubstructure (Fin m) (Fin n'),
        P'.IsFullPartition ∧ P'.IsEvenOrOdd ∧ Φ P'.twoCellSubstructure :=
  noExampleCriterion_right Φ (fun hΦ ↦ (hvalid hΦ).2) hmono hiso hembed hm1 hn2
    ((forall_dfsSearchOutputs_card_le_of_inv_iff Φ hvalid hiso).mp hmax) hbound

private lemma twoCell_eq_of_ne {α : Type*} {C : Finset α} (hc : C.card = 2)
    {x y z : α} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) (hxy : x ≠ y) (hxz : x ≠ z) : y = z := by
  classical
  obtain ⟨u, v, _, hC⟩ := Finset.card_eq_two.mp hc; subst hC
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp_all

/-- Any `2`-cell subpartition whose cells have pairwise disjoint `A`- and `B`-projections is
valid. -/
theorem isValid_of_matching {m n : ℕ} {P : ProductSubstructure (Fin m) (Fin n)}
    (heven : P.IsEven)
    (hpair : (P.cells : Set (Finset (Fin m × Fin n))).Pairwise fun C D ↦
      Disjoint (C.image Prod.fst) (D.image Prod.fst) ∧
        Disjoint (C.image Prod.snd) (D.image Prod.snd)) : P.IsValid := by
  have huniq_cell_A {C₁ C₂ : Finset (Fin m × Fin n)} (hC₁ : C₁ ∈ P.cells) (hC₂ : C₂ ∈ P.cells)
      {a : Fin m} {b₁ b₂ : Fin n} (h1 : (a, b₁) ∈ C₁) (h2 : (a, b₂) ∈ C₂) :
      C₁ = C₂ ∧ b₁ = b₂ := by
    have hCeq : C₁ = C₂ := by_contra fun hne ↦ Finset.disjoint_left.mp (hpair hC₁ hC₂ hne).1
      (Finset.mem_image.mpr ⟨(a, b₁), h1, rfl⟩) (Finset.mem_image.mpr ⟨(a, b₂), h2, rfl⟩)
    subst hCeq
    have heq : (a, b₁) = (a, b₂) :=
      by_contra fun hne ↦ (P.disjointVertex hC₁ h1 h2 hne).1 rfl
    exact ⟨rfl, (Prod.mk.inj heq).2⟩
  have huniq_cell_B {C₁ C₂ : Finset (Fin m × Fin n)} (hC₁ : C₁ ∈ P.cells) (hC₂ : C₂ ∈ P.cells)
      {a₁ a₂ : Fin m} {b : Fin n} (h1 : (a₁, b) ∈ C₁) (h2 : (a₂, b) ∈ C₂) :
      C₁ = C₂ ∧ a₁ = a₂ := by
    have hCeq : C₁ = C₂ := by_contra fun hne ↦ Finset.disjoint_left.mp (hpair hC₁ hC₂ hne).2
      (Finset.mem_image.mpr ⟨(a₁, b), h1, rfl⟩) (Finset.mem_image.mpr ⟨(a₂, b), h2, rfl⟩)
    subst hCeq
    have heq : (a₁, b) = (a₂, b) :=
      by_contra fun hne ↦ (P.disjointVertex hC₁ h1 h2 hne).2 rfl
    exact ⟨rfl, (Prod.mk.inj heq).1⟩
  have huniqA (a a₁ a₂ : Fin m) :
      P.undirHorizGraphA.Adj a a₁ → P.undirHorizGraphA.Adj a a₂ → a₁ = a₂ := by
    rintro ⟨b₁, b₁', C₁, hC₁, hc₁, h11, h12, hne₁⟩ ⟨b₂, b₂', C₂, hC₂, _, h21, h22, hne₂⟩
    obtain ⟨rfl, rfl⟩ := huniq_cell_A hC₁ hC₂ h11 h21
    exact (Prod.mk.inj (twoCell_eq_of_ne hc₁ h11 h12 h22 hne₁ hne₂)).1
  have huniqB (b b₁ b₂ : Fin n) :
      P.undirHorizGraphB.Adj b b₁ → P.undirHorizGraphB.Adj b b₂ → b₁ = b₂ := by
    rintro ⟨a₁, a₁', C₁, hC₁, hc₁, h11, h12, hne₁⟩ ⟨a₂, a₂', C₂, hC₂, _, h21, h22, hne₂⟩
    obtain ⟨rfl, rfl⟩ := huniq_cell_B hC₁ hC₂ h11 h21
    exact (Prod.mk.inj (twoCell_eq_of_ne hc₁ h11 h12 h22 hne₁ hne₂)).2
  let O : P.Orientation :=
    { horizA := ⟨fun a a' ↦ P.undirHorizGraphA.Adj a a' ∧ a < a'⟩
      horizB := ⟨fun b b' ↦ ∃ a a' : Fin m, ∃ C ∈ P.cells, (a, b) ∈ C ∧ (a', b') ∈ C ∧ a < a'⟩
      isOrientationA := by
        rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
        refine ⟨by
          ext x y
          simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
          rintro ⟨_, hlt1⟩ _ hlt2; exact lt_asymm hlt1 hlt2, by
          ext x y; simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj]
          exact ⟨fun h ↦ h.elim And.left fun h' ↦ h'.1.symm,
            fun h ↦ (lt_or_gt_of_ne h.ne).imp (fun hlt ↦ ⟨h, hlt⟩) fun hgt ↦ ⟨h.symm, hgt⟩⟩⟩
      isOrientationB := by
        rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
        refine ⟨by
          ext b b'
          simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
          rintro ⟨a₁, a₁', C₁, hC₁, h11, h12, hlt1⟩ ⟨a₂, a₂', C₂, hC₂, h21, h22, hlt2⟩
          obtain ⟨rfl, rfl⟩ := huniq_cell_B hC₁ hC₂ h11 h22
          obtain ⟨_, rfl⟩ := huniq_cell_B hC₁ hC₂ h12 h21; exact lt_asymm hlt1 hlt2, by
          ext b b'; simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj,
            ProductSubstructure.undirHorizGraphB_adj]
          refine ⟨fun h ↦ h.elim (fun ⟨a, a', C, hC, h1, h2, hlt⟩ ↦
              ⟨a, a', C, hC, heven C hC, h1, h2, fun e ↦ hlt.ne (congrArg Prod.fst e)⟩)
              (fun ⟨a, a', C, hC, h1, h2, hlt⟩ ↦
              ⟨a', a, C, hC, heven C hC, h2, h1, fun e ↦ hlt.ne (congrArg Prod.fst e).symm⟩),
            fun ⟨a, a', C, hC, _, h1, h2, hne⟩ ↦
              (lt_or_gt_of_ne (P.disjointVertex hC h1 h2 hne).1).imp
                (fun hlt ↦ ⟨a, a', C, hC, h1, h2, hlt⟩) fun hgt ↦ ⟨a', a, C, hC, h2, h1, hgt⟩⟩⟩
      compat C hC hc a a' b b' h1 h2 hne :=
        (lt_or_gt_of_ne (P.disjointVertex hC h1 h2 hne).1).imp
          (fun hlt ↦ ⟨⟨⟨b, b', C, hC, hc, h1, h2, hne⟩, hlt⟩, ⟨a, a', C, hC, h1, h2, hlt⟩⟩)
          (fun hgt ↦ ⟨⟨⟨b', b, C, hC, hc, h2, h1, hne.symm⟩, hgt⟩,
            ⟨a', a, C, hC, h2, h1, hgt⟩⟩) }
  have hnf : O.HasNoFold :=
    ⟨fun a a₁ a₂ h₁ h₂ _ _ _ ↦ huniqA a a₁ a₂ h₁ h₂,
     fun a a₁ a₂ h₁ h₂ _ _ _ ↦ huniqA a a₁ a₂ h₁.symm h₂.symm,
     fun b b₁ b₂ h₁ h₂ _ _ _ ↦ huniqB b b₁ b₂ h₁ h₂,
     fun b b₁ b₂ h₁ h₂ _ _ _ ↦ huniqB b b₁ b₂ h₁.symm h₂.symm⟩
  have hegA : P.undirHorizGraphA.egirth = ⊤ := egirth_eq_top_of_deg_le_one huniqA
  have hegB : P.undirHorizGraphB.egirth = ⊤ := egirth_eq_top_of_deg_le_one huniqB
  have hegML : O.middleLink.egirth = ⊤ := by
    refine egirth_eq_top_of_bipartite_unique _
      (fun x ↦ match x with | Sum.inl _ => false | Sum.inr _ => true)
      (by rintro (v₁ | m₁) (v₂ | m₂) h <;> simp at h ⊢) ?_
    rintro (v | _) (v₁ | ⟨c₁, d₁⟩) (v₂ | ⟨c₂, d₂⟩) hfalse h₁ h₂
    · exact h₁.elim
    · exact h₁.elim
    · exact h₂.elim
    · rcases v with a | b <;> cases d₁ <;> cases d₂ <;>
        simp only [ProductSubstructure.Orientation.middleLink_adj_inl_inr,
          ProductSubstructure.Orientation.middleAdj_inl_outDir,
          ProductSubstructure.Orientation.middleAdj_inl_inDir,
          ProductSubstructure.Orientation.middleAdj_inr_outDir,
          ProductSubstructure.Orientation.middleAdj_inr_inDir] at h₁ h₂
      · obtain ⟨a₁, h1, _, rfl⟩ := h₁; obtain ⟨a₂, h2, _, rfl⟩ := h₂
        obtain rfl := huniqA a a₁ a₂ h1.symm h2.symm; rfl
      · obtain ⟨a₁, h1, ha₁, _⟩ := h₁; obtain ⟨a₂, h2, ha₂, _⟩ := h₂
        obtain rfl := huniqA a a₁ a₂ h1.symm h2
        exact (O.isOrientationA.isOriented.not_adj_symm ha₁ ha₂).elim
      · obtain ⟨a₁, h1, ha₁, _⟩ := h₁; obtain ⟨a₂, h2, ha₂, _⟩ := h₂
        obtain rfl := huniqA a a₁ a₂ h1 h2.symm
        exact (O.isOrientationA.isOriented.not_adj_symm ha₁ ha₂).elim
      · obtain ⟨a₁, h1, _, rfl⟩ := h₁; obtain ⟨a₂, h2, _, rfl⟩ := h₂
        obtain rfl := huniqA a a₁ a₂ h1 h2; rfl
      · obtain ⟨b₁, h1, _, rfl⟩ := h₁; obtain ⟨b₂, h2, _, rfl⟩ := h₂
        obtain rfl := huniqB b b₁ b₂ h1.symm h2.symm; rfl
      · obtain ⟨b₁, h1, hb₁, _⟩ := h₁; obtain ⟨b₂, h2, hb₂, _⟩ := h₂
        obtain rfl := huniqB b b₁ b₂ h1.symm h2
        exact (O.isOrientationB.isOriented.not_adj_symm hb₁ hb₂).elim
      · obtain ⟨b₁, h1, hb₁, _⟩ := h₁; obtain ⟨b₂, h2, hb₂, _⟩ := h₂
        obtain rfl := huniqB b b₁ b₂ h1 h2.symm
        exact (O.isOrientationB.isOriented.not_adj_symm hb₁ hb₂).elim
      · obtain ⟨b₁, h1, _, rfl⟩ := h₁; obtain ⟨b₂, h2, _, rfl⟩ := h₂
        obtain rfl := huniqB b b₁ b₂ h1 h2; rfl
    all_goals exact Bool.noConfusion hfalse
  rw [ProductSubstructure.isValid_iff_exists_hasNoFold_and_hasTripleGirth]
  refine ⟨O, hnf, .inl ?_⟩
  rw [ProductSubstructure.Orientation.hasGirthPair_def, O.ugirth_horizAB, hegA, hegB, halfGirth_def,
    hegML, ENat.toENNReal_top, ENNReal.top_div_of_ne_top (by simp)]
  simp

end NoExampleCriteria

end Papers.arxiv_2501_07646
