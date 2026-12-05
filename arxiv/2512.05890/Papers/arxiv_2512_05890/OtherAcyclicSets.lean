module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassie Archer, Aaron Geary, Robert P.
   Laudone, "Seaweed algebras with restricted part sizes", arXiv:2512.05890v3,
   https://arxiv.org/abs/2512.05890. Original paper copyright (c) 2026 Kassie Archer, Aaron Geary,
   Robert P. Laudone, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2512_05890.AcyclicOneJ

/-!
# Acyclicity of Subsets of `{1, 2, 3}` and `{1, 3, 4}` (Theorem 4.1)

Section 4 (`lines 932–1025`) of Kassie Archer, Aaron Geary, and Robert P. Laudone,
*Seaweed algebras with restricted part sizes* (`arXiv:2512.05890v3`), under standard Lean axioms:
- `isAcyclicSet_of_subset` (Theorem 4.1, `lines 935–1023`): every `J ⊆ {1, 2, 3}` or
  `J ⊆ {1, 3, 4}` is acyclic, with named corollaries `isAcyclicSet_one_two_three`,
  `isAcyclicSet_one_three_four`, `isAcyclicSet_two_three`, and `isAcyclicSet_three_four`.
- `twoFourCycleMeander`, `not_isAcyclicSet_two_four` (`line 1025`): sharpness witness
  `\frac{2|4}{4|2}` showing that neither `{2, 4}` nor `{1, 2, 3, 4}` is acyclic.
-/

public section

namespace Papers.arxiv_2512_05890

/-! ### Helper lemmas for block arcs and minimal cycle nodes -/

private lemma sizeUpTo_index_add_blocksFun' {n : ℕ} (c : Composition n) (i : Fin c.length) :
    c.sizeUpTo i + c.blocksFun i = c.sizeUpTo (i.val + 1) := by
  simpa [Composition.blocksFun] using (c.sizeUpTo_succ i.isLt).symm

private lemma mem_partialSums_sizeUpTo_of_pos' {n : ℕ} (c : Composition n) (i : Fin c.length)
    (hpos : 0 < c.sizeUpTo i) : c.sizeUpTo i ∈ partialSums c := by
  have hi0 : 0 < i.val := by
    by_contra h; have hi : i.val = 0 := by omega
    rw [hi, c.sizeUpTo_zero] at hpos; omega
  exact mem_partialSums_iff.mpr
    ⟨⟨i.val - 1, by omega⟩, by rw [show i.val - 1 + 1 = i.val by omega]⟩

private lemma mem_partialSums_sizeUpTo_add' {n : ℕ} (c : Composition n) (i : Fin c.length) :
    c.sizeUpTo i + c.blocksFun i ∈ partialSums c := by
  rw [sizeUpTo_index_add_blocksFun']; exact mem_partialSums_iff.mpr ⟨i, rfl⟩

private lemma compArcPerm_eq_of_mem_block' {n : ℕ} (c : Composition n) (i : Fin c.length)
    {w : Fin n} (hlo : c.sizeUpTo i ≤ w.val) (hhi : w.val < c.sizeUpTo i + c.blocksFun i) :
    (compArcPerm c w : ℕ) = 2 * c.sizeUpTo i + c.blocksFun i - 1 - w.val := by
  let k : Fin (c.blocksFun i) := ⟨w.val - c.sizeUpTo i, by omega⟩
  have hw : c.embedding i k = w := Fin.ext (by simp [Composition.coe_embedding, k]; omega)
  rw [← hw, compArcPerm_embedding, Composition.coe_embedding, Fin.val_rev]; dsimp [k]; omega

private lemma block_info_of_lt_compArcPerm {n : ℕ} {J : Set ℕ} {c : Composition n}
    (hc : HasPartsIn J c) {v : Fin n} (hv : v < compArcPerm c v) :
    c.blocksFun (c.index v) ∈ J ∧ c.sizeUpTo (c.index v) ≤ v.val ∧
      2 * (v.val - c.sizeUpTo (c.index v)) + 1 < c.blocksFun (c.index v) := by
  set i := c.index v
  have hmem : c.blocksFun i ∈ J := (hasPartsIn_iff.mp hc) (c.blocksFun i) (List.getElem_mem i.isLt)
  have hlo : c.sizeUpTo i ≤ v.val := c.sizeUpTo_index_le v
  have hhi : v.val < c.sizeUpTo i + c.blocksFun i := by
    rw [sizeUpTo_index_add_blocksFun']; exact c.lt_sizeUpTo_index_succ v
  have harc := compArcPerm_eq_of_mem_block' c i hlo hhi
  have hlt : v.val < (compArcPerm c v : ℕ) := hv
  exact ⟨hmem, hlo, by omega⟩

private lemma block_pair_ne_of_indecomp {n : ℕ} {J : Set ℕ} (hn : ∀ m ∈ J, m < n)
    {M : Meander n} (hInd : M.IsIndecomposable) (hparts : M.HasPartsIn J) (v₀ : Fin n) :
    (M.upper.sizeUpTo (M.upper.index v₀), M.upper.blocksFun (M.upper.index v₀)) ≠
      (M.lower.sizeUpTo (M.lower.index v₀), M.lower.blocksFun (M.lower.index v₀)) := by
  intro heq
  rcases Prod.mk.inj heq with ⟨hstart, hlen⟩
  rw [Meander.hasPartsIn_iff] at hparts
  set iU := M.upper.index v₀; set iL := M.lower.index v₀
  have hbU_mem : M.upper.blocksFun iU ∈ J :=
    (hasPartsIn_iff.mp hparts.1) (M.upper.blocksFun iU) (List.getElem_mem iU.isLt)
  have hbU_lt : M.upper.blocksFun iU < n := hn _ hbU_mem
  have hbU_pos : 0 < M.upper.blocksFun iU := M.upper.blocks_pos (List.getElem_mem iU.isLt)
  have hn_pos : 1 ≤ n := by have := v₀.isLt; omega
  have hinter := (M.isIndecomposable_iff_inter_partialSums hn_pos).mp hInd
  have hum := mem_partialSums_sizeUpTo_add' M.upper iU
  have hlm := mem_partialSums_sizeUpTo_add' M.lower iL
  rw [← hstart, ← hlen] at hlm
  have hadd : M.upper.sizeUpTo iU + M.upper.blocksFun iU = n := by
    have hm := Finset.mem_inter.mpr ⟨hum, hlm⟩
    rwa [hinter, Finset.mem_singleton] at hm
  have hpos : 0 < M.upper.sizeUpTo iU := by omega
  have hm0 := Finset.mem_inter.mpr
    ⟨mem_partialSums_sizeUpTo_of_pos' M.upper iU hpos,
      hstart ▸ mem_partialSums_sizeUpTo_of_pos' M.lower iL (hstart ▸ hpos)⟩
  rw [hinter, Finset.mem_singleton] at hm0; omega

/-! ### Theorem 4.1: Acyclicity of subsets of `{1, 2, 3}` and `{1, 3, 4}` -/

private lemma not_isCycleComponent_of_one_two_three {n : ℕ} {J : Set ℕ} (hJ : J ⊆ {1, 2, 3})
    (hn : ∀ m ∈ J, m < n) {M : Meander n} (hInd : M.IsIndecomposable)
    (hparts : M.HasPartsIn J) (v₀ : Fin n)
    (hu_lt : v₀ < M.upperArc v₀) (hl_lt : v₀ < M.lowerArc v₀)
    (hcr : ∀ w : Fin n, M.meanderGraph.Reachable v₀ w → M.upperArc w ≠ w ∧ M.lowerArc w ≠ w) :
    False := by
  have hne := block_pair_ne_of_indecomp hn hInd hparts v₀
  rw [Meander.hasPartsIn_iff] at hparts
  have hu := block_info_of_lt_compArcPerm hparts.1 hu_lt
  have hl := block_info_of_lt_compArcPerm hparts.2 hl_lt
  set iU := M.upper.index v₀; set iL := M.lower.index v₀
  set u₀ := M.upper.sizeUpTo iU; set ℓ₀ := M.lower.sizeUpTo iL
  set bU := M.upper.blocksFun iU; set bL := M.lower.blocksFun iL
  have hU : ∀ w : Fin n, u₀ ≤ w.val → w.val < u₀ + bU →
      (M.upperArc w : ℕ) = 2 * u₀ + bU - 1 - w.val := fun w h1 h2 ↦ by
    rw [Meander.upperArc_def, compArcPerm_eq_of_mem_block' M.upper iU h1 h2]
  have hL : ∀ w : Fin n, ℓ₀ ≤ w.val → w.val < ℓ₀ + bL →
      (M.lowerArc w : ℕ) = 2 * ℓ₀ + bL - 1 - w.val := fun w h1 h2 ↦ by
    rw [Meander.lowerArc_def, compArcPerm_eq_of_mem_block' M.lower iL h1 h2]
  have hbU : bU = 2 ∨ bU = 3 := by
    have := hJ hu.1; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this; omega
  have hbL : bL = 2 ∨ bL = 3 := by
    have := hJ hl.1; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this; omega
  have hu0 : u₀ = v₀.val := by rcases hbU with h | h <;> omega
  have hl0 : ℓ₀ = v₀.val := by rcases hbL with h | h <;> omega
  rcases hbU with hbU2 | hbU3 <;> rcases hbL with hbL2 | hbL3
  · exact hne (Prod.ext (hu0.trans hl0.symm) (hbU2.trans hbL2.symm))
  · let v₁ := M.upperArc v₀
    have hv₁ : v₁.val = v₀.val + 1 := by rw [hU v₀ (by omega) (by omega)]; omega
    exact (hcr v₁ (M.reachable_upperArc v₀)).2
      (Fin.ext (by rw [hL v₁ (by omega) (by omega)]; omega))
  · let v₁ := M.lowerArc v₀
    have hv₁ : v₁.val = v₀.val + 1 := by rw [hL v₀ (by omega) (by omega)]; omega
    exact (hcr v₁ (M.reachable_lowerArc v₀)).1
      (Fin.ext (by rw [hU v₁ (by omega) (by omega)]; omega))
  · exact hne (Prod.ext (hu0.trans hl0.symm) (hbU3.trans hbL3.symm))

private lemma not_isCycleComponent_of_one_three_four {n : ℕ} {J : Set ℕ} (hJ : J ⊆ {1, 3, 4})
    (hn : ∀ m ∈ J, m < n) {M : Meander n} (hInd : M.IsIndecomposable)
    (hparts : M.HasPartsIn J) (v₀ : Fin n)
    (hmin : ∀ w : Fin n, M.meanderGraph.Reachable v₀ w → v₀ ≤ w)
    (hu_lt : v₀ < M.upperArc v₀) (hl_lt : v₀ < M.lowerArc v₀)
    (hcr : ∀ w : Fin n, M.meanderGraph.Reachable v₀ w → M.upperArc w ≠ w ∧ M.lowerArc w ≠ w) :
    False := by
  have hne := block_pair_ne_of_indecomp hn hInd hparts v₀
  rw [Meander.hasPartsIn_iff] at hparts
  have hu := block_info_of_lt_compArcPerm hparts.1 hu_lt
  have hl := block_info_of_lt_compArcPerm hparts.2 hl_lt
  set iU := M.upper.index v₀; set iL := M.lower.index v₀
  set u₀ := M.upper.sizeUpTo iU; set ℓ₀ := M.lower.sizeUpTo iL
  set bU := M.upper.blocksFun iU; set bL := M.lower.blocksFun iL
  have hU : ∀ w : Fin n, u₀ ≤ w.val → w.val < u₀ + bU →
      (M.upperArc w : ℕ) = 2 * u₀ + bU - 1 - w.val := fun w h1 h2 ↦ by
    rw [Meander.upperArc_def, compArcPerm_eq_of_mem_block' M.upper iU h1 h2]
  have hL : ∀ w : Fin n, ℓ₀ ≤ w.val → w.val < ℓ₀ + bL →
      (M.lowerArc w : ℕ) = 2 * ℓ₀ + bL - 1 - w.val := fun w h1 h2 ↦ by
    rw [Meander.lowerArc_def, compArcPerm_eq_of_mem_block' M.lower iL h1 h2]
  have hbU : bU = 3 ∨ bU = 4 := by
    have := hJ hu.1; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this; omega
  have hbL : bL = 3 ∨ bL = 4 := by
    have := hJ hl.1; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this; omega
  rcases hbU with hbU3 | hbU4 <;> rcases hbL with hbL3 | hbL4
  · exact hne (Prod.ext (by omega) (hbU3.trans hbL3.symm))
  · rcases (by omega : ℓ₀ = v₀.val ∨ ℓ₀ + 1 = v₀.val) with hℓ | hℓ
    · let v₁ := M.upperArc v₀; let v₂ := M.lowerArc v₁
      have hv₁ : v₁.val = v₀.val + 2 := by rw [hU v₀ (by omega) (by omega)]; omega
      have hv₂ : v₂.val = v₀.val + 1 := by rw [hL v₁ (by omega) (by omega)]; omega
      exact (hcr v₂ ((M.reachable_upperArc v₀).trans (M.reachable_lowerArc v₁))).1
        (Fin.ext (by rw [hU v₂ (by omega) (by omega)]; omega))
    · let v₁ := M.lowerArc v₀
      have hv₁ : v₁.val = v₀.val + 1 := by rw [hL v₀ (by omega) (by omega)]; omega
      exact (hcr v₁ (M.reachable_lowerArc v₀)).1
        (Fin.ext (by rw [hU v₁ (by omega) (by omega)]; omega))
  · rcases (by omega : u₀ = v₀.val ∨ u₀ + 1 = v₀.val) with hu' | hu'
    · let v₁ := M.lowerArc v₀; let v₂ := M.upperArc v₁
      have hv₁ : v₁.val = v₀.val + 2 := by rw [hL v₀ (by omega) (by omega)]; omega
      have hv₂ : v₂.val = v₀.val + 1 := by rw [hU v₁ (by omega) (by omega)]; omega
      exact (hcr v₂ ((M.reachable_lowerArc v₀).trans (M.reachable_upperArc v₁))).2
        (Fin.ext (by rw [hL v₂ (by omega) (by omega)]; omega))
    · let v₁ := M.upperArc v₀
      have hv₁ : v₁.val = v₀.val + 1 := by rw [hU v₀ (by omega) (by omega)]; omega
      exact (hcr v₁ (M.reachable_upperArc v₀)).2
        (Fin.ext (by rw [hL v₁ (by omega) (by omega)]; omega))
  · have hul_ne : u₀ ≠ ℓ₀ := fun h ↦ hne (Prod.ext h (hbU4.trans hbL4.symm))
    rcases (by omega : (u₀ + 1 = v₀.val ∧ ℓ₀ = v₀.val) ∨
        (ℓ₀ + 1 = v₀.val ∧ u₀ = v₀.val)) with ⟨hu', hℓ'⟩ | ⟨hℓ', hu'⟩
    · let v₁ := M.upperArc v₀; let v₂ := M.lowerArc v₁; let v₃ := M.upperArc v₂
      have hv₁ : v₁.val = v₀.val + 1 := by rw [hU v₀ (by omega) (by omega)]; omega
      have hv₂ : v₂.val = v₀.val + 2 := by rw [hL v₁ (by omega) (by omega)]; omega
      have hv₃ : v₃.val = u₀ := by rw [hU v₂ (by omega) (by omega)]; omega
      have := hmin v₃ ((M.reachable_upperArc v₀).trans
        ((M.reachable_lowerArc v₁).trans (M.reachable_upperArc v₂)))
      omega
    · let v₁ := M.lowerArc v₀; let v₂ := M.upperArc v₁; let v₃ := M.lowerArc v₂
      have hv₁ : v₁.val = v₀.val + 1 := by rw [hL v₀ (by omega) (by omega)]; omega
      have hv₂ : v₂.val = v₀.val + 2 := by rw [hU v₁ (by omega) (by omega)]; omega
      have hv₃ : v₃.val = ℓ₀ := by rw [hL v₂ (by omega) (by omega)]; omega
      have := hmin v₃ ((M.reachable_lowerArc v₀).trans
        ((M.reachable_upperArc v₁).trans (M.reachable_lowerArc v₂)))
      omega

/-- Theorem 4.1 (`lines 935–1023`): if `J ⊆ {1, 2, 3}` or `J ⊆ {1, 3, 4}`, then `J` is an
acyclic part-size set. -/
theorem isAcyclicSet_of_subset {J : Set ℕ} (hJ : J ⊆ {1, 2, 3} ∨ J ⊆ {1, 3, 4}) :
    IsAcyclicSet J := by
  classical
  have hfin : J.Finite := hJ.elim (fun h ↦ (Set.toFinite _).subset h)
    (fun h ↦ (Set.toFinite _).subset h)
  refine ⟨hfin, fun n hn M hM ↦ ?_⟩
  rw [mem_restrictedIndecompMeanders_iff] at hM
  rw [Meander.isAcyclic_iff_forall_path]; intro C
  rw [Meander.isPathComponent_iff_not_isCycleComponent]; intro hcyc
  let S := Finset.univ.filter fun w : Fin n ↦ w ∈ C.supp
  have hne : S.Nonempty := by
    rcases C.nonempty_supp with ⟨u, hu⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  let v₀ := S.min' hne
  have hv₀ : v₀ ∈ C.supp := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
  have hC : M.meanderGraph.connectedComponentMk v₀ = C := by
    simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using hv₀
  have hmin : ∀ w : Fin n, M.meanderGraph.Reachable v₀ w → v₀ ≤ w := fun w hr ↦
    Finset.min'_le S w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, by
      simpa [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hC, SimpleGraph.ConnectedComponent.eq]
        using hr.symm⟩)
  have hcr : ∀ w : Fin n, M.meanderGraph.Reachable v₀ w → M.upperArc w ≠ w ∧ M.lowerArc w ≠ w :=
    fun w hr ↦ (M.isCycleComponent_def C).mp hcyc w (by
      simpa [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hC, SimpleGraph.ConnectedComponent.eq]
        using hr.symm)
  have hne_arc := (M.isCycleComponent_def C).mp hcyc v₀ hv₀
  have hu_lt := lt_of_le_of_ne (hmin _ (M.reachable_upperArc v₀)) (Ne.symm hne_arc.1)
  have hl_lt := lt_of_le_of_ne (hmin _ (M.reachable_lowerArc v₀)) (Ne.symm hne_arc.2)
  rcases hJ with h123 | h134
  · exact not_isCycleComponent_of_one_two_three h123 hn hM.1 hM.2 v₀ hu_lt hl_lt hcr
  · exact not_isCycleComponent_of_one_three_four h134 hn hM.1 hM.2 v₀ hmin hu_lt hl_lt hcr

/-- Corollary of Theorem 4.1: `{1, 2, 3}` is acyclic. -/
theorem isAcyclicSet_one_two_three : IsAcyclicSet {1, 2, 3} :=
  isAcyclicSet_of_subset (Or.inl Set.Subset.rfl)

/-- Corollary of Theorem 4.1: `{1, 3, 4}` is acyclic. -/
theorem isAcyclicSet_one_three_four : IsAcyclicSet {1, 3, 4} :=
  isAcyclicSet_of_subset (Or.inr Set.Subset.rfl)

/-- Corollary of Theorem 4.1: `{2, 3}` is acyclic. -/
theorem isAcyclicSet_two_three : IsAcyclicSet {2, 3} :=
  isAcyclicSet_of_subset (Or.inl fun _ hx ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto)

/-- Corollary of Theorem 4.1: `{3, 4}` is acyclic. -/
theorem isAcyclicSet_three_four : IsAcyclicSet {3, 4} :=
  isAcyclicSet_of_subset (Or.inr fun _ hx ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto)

/-! ### Sharpness remark (`line 1025`): `\frac{2|4}{4|2}` -/

/-- The indecomposable meander `\frac{2|4}{4|2}` of size `6` (`line 1025`). -/
@[expose] def twoFourCycleMeander : Meander 6 where
  upper := compOfList [2, 4] (by decide)
  lower := compOfList [4, 2] (by decide)

/-- The meander `\frac{2|4}{4|2}` is indecomposable. -/
theorem twoFourCycleMeander_isIndecomposable : twoFourCycleMeander.IsIndecomposable := by
  rw [Meander.isIndecomposable_iff_inter_partialSums (by decide)]
  have hU : partialSums twoFourCycleMeander.upper = {2, 6} := by
    ext m; simp only [mem_partialSums_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨⟨i, hi⟩, h⟩ ↦ ?_, fun hm ↦ ?_⟩
    · have hi' : i = 0 ∨ i = 1 := by
        change i < ([2, 4] : List ℕ).length at hi; simp at hi; omega
      rcases hi' with rfl | rfl
      · exact Or.inl (h.symm.trans (show twoFourCycleMeander.upper.sizeUpTo 1 = 2 by decide))
      · exact Or.inr (h.symm.trans (show twoFourCycleMeander.upper.sizeUpTo 2 = 6 by decide))
    · rcases hm with rfl | rfl
      · exact ⟨⟨0, by decide⟩, by decide⟩
      · exact ⟨⟨1, by decide⟩, by decide⟩
  have hL : partialSums twoFourCycleMeander.lower = {4, 6} := by
    ext m; simp only [mem_partialSums_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨⟨i, hi⟩, h⟩ ↦ ?_, fun hm ↦ ?_⟩
    · have hi' : i = 0 ∨ i = 1 := by
        change i < ([4, 2] : List ℕ).length at hi; simp at hi; omega
      rcases hi' with rfl | rfl
      · exact Or.inl (h.symm.trans (show twoFourCycleMeander.lower.sizeUpTo 1 = 4 by decide))
      · exact Or.inr (h.symm.trans (show twoFourCycleMeander.lower.sizeUpTo 2 = 6 by decide))
    · rcases hm with rfl | rfl
      · exact ⟨⟨0, by decide⟩, by decide⟩
      · exact ⟨⟨1, by decide⟩, by decide⟩
  rw [hU, hL]; decide

/-- The meander `\frac{2|4}{4|2}` contains a cycle (and hence is not acyclic). -/
theorem twoFourCycleMeander_not_isAcyclic : ¬ twoFourCycleMeander.IsAcyclic := by
  rw [Meander.isAcyclic_iff_compCycleCount_eq_zero]; decide

/-- Sharpness remark (`line 1025`): neither `{2, 4}` nor `{1, 2, 3, 4}` is acyclic, as witnessed
by `twoFourCycleMeander` (`\frac{2|4}{4|2}`). -/
theorem not_isAcyclicSet_two_four :
    ¬ IsAcyclicSet {2, 4} ∧ ¬ IsAcyclicSet {1, 2, 3, 4} := by
  have hparts24 : twoFourCycleMeander.HasPartsIn {2, 4} := by
    rw [Meander.hasPartsIn_iff, hasPartsIn_iff, hasPartsIn_iff]
    refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩ <;>
      simp only [twoFourCycleMeander, blocks_compOfList, List.mem_cons, List.not_mem_nil,
        or_false] at hb <;>
      rcases hb with rfl | rfl <;> simp
  have hparts1234 : twoFourCycleMeander.HasPartsIn {1, 2, 3, 4} := by
    rw [Meander.hasPartsIn_iff, hasPartsIn_iff, hasPartsIn_iff]
    refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩ <;>
      simp only [twoFourCycleMeander, blocks_compOfList, List.mem_cons, List.not_mem_nil,
        or_false] at hb <;>
      rcases hb with rfl | rfl <;> simp
  refine ⟨fun hAcyc ↦ ?_, fun hAcyc ↦ ?_⟩
  · exact twoFourCycleMeander_not_isAcyclic (hAcyc.2 6
      (fun m hm ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm; omega)
      twoFourCycleMeander
      (mem_restrictedIndecompMeanders_iff.mpr ⟨twoFourCycleMeander_isIndecomposable, hparts24⟩))
  · exact twoFourCycleMeander_not_isAcyclic (hAcyc.2 6
      (fun m hm ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm; omega)
      twoFourCycleMeander
      (mem_restrictedIndecompMeanders_iff.mpr ⟨twoFourCycleMeander_isIndecomposable, hparts1234⟩))

end Papers.arxiv_2512_05890
end
