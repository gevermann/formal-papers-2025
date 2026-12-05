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

public import Papers.arxiv_2512_05890.Structure
public import Papers.arxiv_2512_05890.OddPartsIndex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Acyclic Sets `{1, j}` and Enumeration for `{1, 2}`

Section 3 (`lines 433–590`) of Kassie Archer, Aaron Geary, and Robert P. Laudone,
*Seaweed algebras with restricted part sizes* (`arXiv:2512.05890v3`), under standard Lean axioms:
- `IsAcyclicSet`, `restrictedIndecompMeanders_singleton_one`, `isAcyclicSet_singleton_one`
- `isAcyclicSet_pair_one_iff` (Proposition 3.1)
- `evenTwosComp`, `oddTwosComp`, `oneTwoPlusMeander`, `indecompCount_one_two`,
  `restrictedIndecompMeanders_one_two_of_three_le`, `indecompMeanderGF_one_two_eq`,
  `meanderGF_one_two_eq`, `meanderGF_one_two_scale` (Theorem 3.2)
- `oneTwoAlternatingFour`, `oneTwoAlternating_four_decomposable` (`n = 4` proof-text witness)
-/

public section

namespace Papers.arxiv_2512_05890

/-! ### Acyclic sets and the `{1}` boundary -/

/-- A part-size set `J : Set ℕ` is acyclic if `J` is finite and every indecomposable meander
in `\mathcal{I}_n^J` is acyclic whenever `n > m` for all `m ∈ J`. -/
@[expose] def IsAcyclicSet (J : Set ℕ) : Prop :=
  J.Finite ∧ ∀ n : ℕ, (∀ m ∈ J, m < n) → ∀ M ∈ restrictedIndecompMeanders J n, M.IsAcyclic

theorem isAcyclicSet_def (J : Set ℕ) : IsAcyclicSet J ↔
    J.Finite ∧ ∀ n : ℕ, (∀ m ∈ J, m < n) → ∀ M ∈ restrictedIndecompMeanders J n, M.IsAcyclic :=
  Iff.rfl

theorem isAcyclicSet_iff {J : Set ℕ} : IsAcyclicSet J ↔
    J.Finite ∧ ∀ n : ℕ, (∀ m ∈ J, m < n) → ∀ M ∈ restrictedIndecompMeanders J n, M.IsAcyclic :=
  Iff.rfl

/-- For `n ≥ 2`, there are no indecomposable meanders with all parts equal to `1`. -/
theorem restrictedIndecompMeanders_singleton_one {n : ℕ} (hn : 2 ≤ n) :
    restrictedIndecompMeanders {1} n = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]; intro M hM
  rw [mem_restrictedIndecompMeanders_iff, Meander.hasPartsIn_iff] at hM
  have hone : ∀ c : Composition n, HasPartsIn {1} c → 1 ∈ partialSums c := fun c hc ↦ by
    rcases hcons : c.blocks with _ | ⟨b, bs⟩
    · exfalso; have h0 := (Composition.blocks_eq_nil c).mp hcons; omega
    · have hb : b = 1 := Set.mem_singleton_iff.mp ((hasPartsIn_iff.mp hc) b (by rw [hcons]; simp))
      exact mem_partialSums_iff.mpr ⟨⟨0, by simp [Composition.length, hcons]⟩,
        by simp [Composition.sizeUpTo, hcons, hb]⟩
  have hm := Finset.mem_inter.mpr ⟨hone M.upper hM.2.1, hone M.lower hM.2.2⟩
  rw [(M.isIndecomposable_iff_inter_partialSums (by omega)).mp hM.1, Finset.mem_singleton] at hm
  omega

/-- The singleton set `{1}` is acyclic vacuously for `n ≥ 2`. -/
theorem isAcyclicSet_singleton_one : IsAcyclicSet {1} := by
  refine ⟨Set.finite_singleton 1, fun n hn M hM ↦ ?_⟩
  have h2 : 2 ≤ n := by have := hn 1 (Set.mem_singleton 1); omega
  rw [restrictedIndecompMeanders_singleton_one h2] at hM; simp at hM

/-! ### Proposition 3.1: Characterization of acyclic pairs `{1, j}` -/

private lemma sizeUpTo_index_add_blocksFun {n : ℕ} (c : Composition n) (i : Fin c.length) :
    c.sizeUpTo i + c.blocksFun i = c.sizeUpTo (i.val + 1) := by
  simpa [Composition.blocksFun] using (c.sizeUpTo_succ i.isLt).symm

private lemma mem_partialSums_sizeUpTo_of_pos {n : ℕ} (c : Composition n) (i : Fin c.length)
    (hpos : 0 < c.sizeUpTo i) : c.sizeUpTo i ∈ partialSums c := by
  have hi0 : 0 < i.val := by
    by_contra h; have hi : i.val = 0 := by omega
    rw [hi, c.sizeUpTo_zero] at hpos; omega
  exact mem_partialSums_iff.mpr
    ⟨⟨i.val - 1, by omega⟩, by rw [show i.val - 1 + 1 = i.val by omega]⟩

private lemma mem_partialSums_sizeUpTo_add {n : ℕ} (c : Composition n) (i : Fin c.length) :
    c.sizeUpTo i + c.blocksFun i ∈ partialSums c :=
  by rw [sizeUpTo_index_add_blocksFun]; exact mem_partialSums_iff.mpr ⟨i, rfl⟩

private lemma compArcPerm_eq_of_mem_block {n : ℕ} (c : Composition n) (i : Fin c.length)
    {w : Fin n} (hlo : c.sizeUpTo i ≤ w.val) (hhi : w.val < c.sizeUpTo i + c.blocksFun i) :
    (compArcPerm c w : ℕ) = 2 * c.sizeUpTo i + c.blocksFun i - 1 - w.val := by
  let k : Fin (c.blocksFun i) := ⟨w.val - c.sizeUpTo i, by omega⟩
  have hw : c.embedding i k = w := Fin.ext (by simp [Composition.coe_embedding, k]; omega)
  rw [← hw, compArcPerm_embedding, Composition.coe_embedding, Fin.val_rev]; dsimp [k]; omega

private lemma block_of_lt_compArcPerm {n j : ℕ} {c : Composition n} (hc : HasPartsIn {1, j} c)
    {v : Fin n} (hv : v < compArcPerm c v) :
    c.blocksFun (c.index v) = j ∧ c.sizeUpTo (c.index v) ≤ v.val ∧
      v.val < c.sizeUpTo (c.index v) + j / 2 := by
  set i := c.index v; have hlo : c.sizeUpTo i ≤ v.val := c.sizeUpTo_index_le v
  have hhi : v.val < c.sizeUpTo i + c.blocksFun i := by
    rw [sizeUpTo_index_add_blocksFun]; exact c.lt_sizeUpTo_index_succ v
  have harc := compArcPerm_eq_of_mem_block c i hlo hhi
  have hlt : v.val < (compArcPerm c v : ℕ) := hv
  rcases (hasPartsIn_iff.mp hc) (c.blocksFun i) (List.getElem_mem i.isLt) with hb1 | hbj
  · rw [show c.blocksFun i = 1 from hb1] at harc hhi; omega
  · have hpos : 0 < j := hbj ▸ c.blocks_pos (List.getElem_mem i.isLt)
    rw [show c.blocksFun i = j from hbj] at harc hhi; exact ⟨hbj, hlo, by omega⟩

private lemma u_ne_l_of_indecomp {n j : ℕ} (hj : 1 ≤ j) (hjn : j < n) {M : Meander n}
    (hInd : M.IsIndecomposable) (hparts : M.HasPartsIn {1, j}) (v₀ : Fin n)
    (hu_lt : v₀ < M.upperArc v₀) (hl_lt : v₀ < M.lowerArc v₀) :
    M.upper.sizeUpTo (M.upper.index v₀) ≠ M.lower.sizeUpTo (M.lower.index v₀) := by
  intro heq; rw [Meander.hasPartsIn_iff] at hparts
  have hu := block_of_lt_compArcPerm hparts.1 hu_lt
  have hl := block_of_lt_compArcPerm hparts.2 hl_lt
  have hum := mem_partialSums_sizeUpTo_add M.upper (M.upper.index v₀)
  have hlm := mem_partialSums_sizeUpTo_add M.lower (M.lower.index v₀)
  rw [hu.1] at hum; rw [hl.1, ← heq] at hlm
  have hinter := (M.isIndecomposable_iff_inter_partialSums (by omega)).mp hInd
  have hadd : M.upper.sizeUpTo (M.upper.index v₀) + j = n := by
    have hm := Finset.mem_inter.mpr ⟨hum, hlm⟩; rwa [hinter, Finset.mem_singleton] at hm
  have hpos : 0 < M.upper.sizeUpTo (M.upper.index v₀) := by omega
  have hm0 := Finset.mem_inter.mpr
    ⟨mem_partialSums_sizeUpTo_of_pos M.upper (M.upper.index v₀) hpos,
     heq ▸ mem_partialSums_sizeUpTo_of_pos M.lower (M.lower.index v₀) (heq ▸ hpos)⟩
  rw [hinter, Finset.mem_singleton] at hm0; omega

private lemma not_isCycleComponent_of_u_lt_l {n j : ℕ}
    (hj : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 7) (M : Meander n)
    (hparts : M.HasPartsIn {1, j}) (v₀ : Fin n)
    (hmin : ∀ w : Fin n, M.meanderGraph.Reachable v₀ w → v₀ ≤ w)
    (hu_lt : v₀ < M.upperArc v₀) (hl_lt : v₀ < M.lowerArc v₀)
    (hult : M.upper.sizeUpTo (M.upper.index v₀) < M.lower.sizeUpTo (M.lower.index v₀)) :
    ¬ M.IsCycleComponent (M.meanderGraph.connectedComponentMk v₀) := by
  intro hcyc; rw [Meander.hasPartsIn_iff] at hparts
  have hu := block_of_lt_compArcPerm hparts.1 hu_lt
  have hl := block_of_lt_compArcPerm hparts.2 hl_lt
  set iU := M.upper.index v₀; set iL := M.lower.index v₀
  set u₀ := M.upper.sizeUpTo iU; set ℓ₀ := M.lower.sizeUpTo iL
  have hU : ∀ w : Fin n, u₀ ≤ w.val → w.val < u₀ + j →
      (M.upperArc w : ℕ) = 2 * u₀ + j - 1 - w.val := fun w h1 h2 ↦ by
    rw [Meander.upperArc_def, compArcPerm_eq_of_mem_block M.upper iU h1 (hu.1 ▸ h2), hu.1]
  have hL : ∀ w : Fin n, ℓ₀ ≤ w.val → w.val < ℓ₀ + j →
      (M.lowerArc w : ℕ) = 2 * ℓ₀ + j - 1 - w.val := fun w h1 h2 ↦ by
    rw [Meander.lowerArc_def, compArcPerm_eq_of_mem_block M.lower iL h1 (hl.1 ▸ h2), hl.1]
  have hcr : ∀ w : Fin n, M.meanderGraph.Reachable v₀ w → M.upperArc w ≠ w ∧ M.lowerArc w ≠ w :=
    fun w hr ↦ (M.isCycleComponent_def _).mp hcyc w (by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
      exact hr.symm)
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · let v₁ := M.upperArc v₀; let v₂ := M.lowerArc v₁; let v₃ := M.upperArc v₂
    have hv₁ : v₁.val = u₀ + 2 := by rw [hU v₀ (by omega) (by omega)]; omega
    have hv₂ : v₂.val = u₀ + 3 := by rw [hL v₁ (by omega) (by omega)]; omega
    have hv₃ : v₃.val = u₀ := by rw [hU v₂ (by omega) (by omega)]; omega
    have := hmin v₃ ((M.reachable_upperArc v₀).trans
      ((M.reachable_lowerArc v₁).trans (M.reachable_upperArc v₂))); omega
  · let v₁ := M.upperArc v₀
    have hv₁ : v₁.val = u₀ + 3 := by rw [hU v₀ (by omega) (by omega)]; omega
    exact (hcr v₁ (M.reachable_upperArc v₀)).2
      (Fin.ext (by rw [hL v₁ (by omega) (by omega)]; omega))
  · by_cases hℓ1 : ℓ₀ = u₀ + 1
    · by_cases hv1 : v₀.val = u₀ + 1
      · let v₁ := M.upperArc v₀; let v₂ := M.lowerArc v₁
        have hv₁ : v₁.val = u₀ + 5 := by rw [hU v₀ (by omega) (by omega)]; omega
        have hv₂ : v₂.val = u₀ + 3 := by rw [hL v₁ (by omega) (by omega)]; omega
        exact (hcr v₂ ((M.reachable_upperArc v₀).trans (M.reachable_lowerArc v₁))).1
          (Fin.ext (by rw [hU v₂ (by omega) (by omega)]; omega))
      · let v₁ := M.upperArc v₀
        have hv₁ : v₁.val = u₀ + 4 := by rw [hU v₀ (by omega) (by omega)]; omega
        exact (hcr v₁ (M.reachable_upperArc v₀)).2
          (Fin.ext (by rw [hL v₁ (by omega) (by omega)]; omega))
    · let v₁ := M.upperArc v₀; let v₂ := M.lowerArc v₁; let v₃ := M.upperArc v₂
      have hv₁ : v₁.val = u₀ + 4 := by rw [hU v₀ (by omega) (by omega)]; omega
      have hv₂ : v₂.val = u₀ + 6 := by rw [hL v₁ (by omega) (by omega)]; omega
      have hv₃ : v₃.val = u₀ := by rw [hU v₂ (by omega) (by omega)]; omega
      have := hmin v₃ ((M.reachable_upperArc v₀).trans
        ((M.reachable_lowerArc v₁).trans (M.reachable_upperArc v₂))); omega

private lemma swap_reachable_iff {n : ℕ} (M : Meander n) (u v : Fin n) :
    M.swap.meanderGraph.Reachable u v ↔ M.meanderGraph.Reachable u v := by
  rw [← M.swap.reachBool_eq_true_iff, M.reachBool_swap, M.reachBool_eq_true_iff]

private lemma isAcyclicSet_of_small_j {j : ℕ} (hj : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 7) :
    IsAcyclicSet ({1, j} : Set ℕ) := by
  classical
  refine ⟨Set.toFinite _, fun n hn M hM ↦ ?_⟩
  have h1n := hn 1 (by simp); have hjn := hn j (by simp)
  have hj1 : 1 ≤ j := by rcases hj with rfl | rfl | rfl | rfl | rfl <;> omega
  rw [mem_restrictedIndecompMeanders_iff] at hM
  rw [Meander.isAcyclic_iff_forall_path]; intro C
  rw [Meander.isPathComponent_iff_not_isCycleComponent]; intro hcyc
  let S := Finset.univ.filter fun w : Fin n ↦ w ∈ C.supp
  have hne : S.Nonempty := by
    rcases C.nonempty_supp with ⟨u, hu⟩; exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  let v₀ := S.min' hne
  have hv₀ : v₀ ∈ C.supp := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
  have hC : M.meanderGraph.connectedComponentMk v₀ = C := by
    simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using hv₀
  have hmin : ∀ w : Fin n, M.meanderGraph.Reachable v₀ w → v₀ ≤ w := fun w hr ↦
    Finset.min'_le S w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, by
      simpa [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hC, SimpleGraph.ConnectedComponent.eq]
        using hr.symm⟩)
  have hne_arc := (M.isCycleComponent_def C).mp hcyc v₀ hv₀
  have hu_lt := lt_of_le_of_ne (hmin _ (M.reachable_upperArc v₀)) (Ne.symm hne_arc.1)
  have hl_lt := lt_of_le_of_ne (hmin _ (M.reachable_lowerArc v₀)) (Ne.symm hne_arc.2)
  rcases lt_or_gt_of_ne (u_ne_l_of_indecomp hj1 hjn hM.1 hM.2 v₀ hu_lt hl_lt) with hlt | hgt
  · exact not_isCycleComponent_of_u_lt_l hj M hM.2 v₀ hmin hu_lt hl_lt hlt (hC ▸ hcyc)
  · have hcyc' : M.swap.IsCycleComponent (M.swap.meanderGraph.connectedComponentMk v₀) := by
      rw [Meander.isCycleComponent_def]; intro w hw
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
        swap_reachable_iff] at hw
      simpa [Meander.swap_upperArc, Meander.swap_lowerArc] using ((M.isCycleComponent_def C).mp
        hcyc w (by simpa [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hC,
          SimpleGraph.ConnectedComponent.eq] using hw)).symm
    exact not_isCycleComponent_of_u_lt_l hj M.swap ((Meander.hasPartsIn_swap_iff).mpr hM.2)
      v₀ (fun w hr ↦ hmin w ((swap_reachable_iff M v₀ w).mp hr)) hl_lt hu_lt hgt hcyc'

private lemma sizeUpTo_append {a b : ℕ} (c₁ : Composition a) (c₂ : Composition b) (k : ℕ) :
    (c₁.append c₂).sizeUpTo k =
      if k ≤ c₁.length then c₁.sizeUpTo k else a + c₂.sizeUpTo (k - c₁.length) := by
  rw [Composition.sizeUpTo, Composition.append_blocks]; split_ifs with hk
  · rw [List.take_append_of_le_length hk]; rfl
  · have hge : c₁.blocks.length ≤ k := by dsimp [Composition.length] at hk; omega
    rw [List.take_append, List.take_of_length_le hge, List.sum_append, c₁.blocks_sum]; rfl

private lemma partialSums_append {a b : ℕ} (c₁ : Composition a) (c₂ : Composition b) :
    partialSums (c₁.append c₂) = partialSums c₁ ∪ (partialSums c₂).image (a + ·) := by
  ext m; simp only [mem_partialSums_iff, Finset.mem_union, Finset.mem_image]; constructor
  · rintro ⟨i, rfl⟩; rw [sizeUpTo_append]; split_ifs with hi
    · exact Or.inl ⟨⟨i.val, by dsimp [Composition.length] at *; omega⟩, rfl⟩
    · refine Or.inr ⟨_, ⟨⟨i.val - c₁.length, by
        have := i.isLt; simp [Composition.length, Composition.append_blocks] at *; omega⟩, rfl⟩,
        by congr 2; dsimp; omega⟩
  · rintro (⟨i, rfl⟩ | ⟨y, ⟨j, rfl⟩, rfl⟩)
    · refine ⟨⟨i.val, by simp [Composition.length, Composition.append_blocks]; omega⟩, ?_⟩
      rw [sizeUpTo_append, ite_eq_left_iff.mpr (by dsimp; omega)]
    · refine ⟨⟨c₁.length + j.val, by simp [Composition.length, Composition.append_blocks]⟩, ?_⟩
      rw [sizeUpTo_append, ite_eq_right_iff.mpr (by dsimp; omega)]; congr 2; dsimp; omega

private lemma listArcVal_append_block (L₁ : List ℕ) (b : ℕ) (L₂ : List ℕ) {k : ℕ} (hk : k < b) :
    listArcVal (L₁ ++ b :: L₂) (L₁.sum + k) = L₁.sum + (b - 1 - k) := by
  rw [listArcVal_append, ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel_left]; simp [hk]

private lemma not_isAcyclic_of_cycle_set {n : ℕ} (M : Meander n) (S : Finset (Fin n))
    (a₀ : Fin n) (ha₀ : a₀ ∈ S)
    (hinv : ∀ v ∈ S, M.upperArc v ∈ S ∧ M.lowerArc v ∈ S ∧ M.upperArc v ≠ v ∧ M.lowerArc v ≠ v) :
    ¬ M.IsAcyclic := by
  rw [Meander.isAcyclic_iff_forall_path]; intro hpath
  let C := M.meanderGraph.connectedComponentMk a₀
  apply (M.isPathComponent_iff_not_isCycleComponent C).mp (hpath C)
  rw [Meander.isCycleComponent_def]; intro v hv
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hv
  have hvS : ∀ w, M.meanderGraph.Reachable a₀ w → w ∈ S := fun w hreach ↦ by
    rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
    induction hreach with
    | refl => exact ha₀
    | @tail b _ _ hadj ih =>
      rcases (M.meanderGraph_adj b _).mp hadj with ⟨_, rfl | rfl⟩
      · exact (hinv b ih).1
      · exact (hinv b ih).2.1
  exact ⟨(hinv v (hvS v hv.symm)).2.2.1, (hinv v (hvS v hv.symm)).2.2.2⟩

private lemma exists_nonAcyclic_of_twoJCycle {j r s : ℕ} (hs : 1 ≤ s) (hj : 2 * s + 1 < j)
    (hrs : 3 * s = j + r) :
    ∃ (n : ℕ), (∀ m ∈ ({1, j} : Set ℕ), m < n) ∧
      ∃ M ∈ restrictedIndecompMeanders {1, j} n, ¬ M.IsAcyclic := by
  let n := 2 * j + r + s; let cj := Composition.single j (by omega)
  let cU := ((cj.append (Composition.ones r)).append (cj.append (Composition.ones s))).cast
    (by omega : j + r + (j + s) = n)
  let cL := (((Composition.ones s).append cj).append ((Composition.ones r).append cj)).cast
    (by omega : s + j + (r + j) = n)
  let M : Meander n := ⟨cU, cL⟩
  refine ⟨n, fun m hm ↦ by rcases hm with rfl | rfl <;> omega, M, ?_, ?_⟩
  · rw [mem_restrictedIndecompMeanders_iff,
      Meander.isIndecomposable_iff_inter_partialSums (by omega), Meander.hasPartsIn_iff]
    have hUb : ∀ x ∈ partialSums cU, (j ≤ x ∧ x ≤ j + r) ∨ (2 * j + r ≤ x ∧ x ≤ n) := by
      simp only [cU, partialSums_cast, partialSums_append, partialSums_single, partialSums_ones,
        cj, Finset.image_union, Finset.image_singleton, Finset.image_image, Function.comp_apply,
        Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc]
      rintro x ((rfl | ⟨a, ha, rfl⟩) | (rfl | ⟨a, ha, rfl⟩)) <;> omega
    have hLb : ∀ x ∈ partialSums cL,
        (1 ≤ x ∧ x ≤ s) ∨ (s + j ≤ x ∧ x ≤ s + j + r) ∨ x = n := by
      simp only [cL, partialSums_cast, partialSums_append, partialSums_single, partialSums_ones,
        cj, Finset.image_union, Finset.image_singleton, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_Icc]
      rintro x ((⟨hx1, hxs⟩ | rfl) | (⟨a, ha, rfl⟩ | rfl)) <;> omega
    refine ⟨?_, ⟨?_, ?_⟩⟩
    · ext x; simp only [M, Finset.mem_inter, Finset.mem_singleton]
      refine ⟨fun ⟨hxU, hxL⟩ ↦ ?_, ?_⟩
      · rcases hUb x hxU with h1 | h1 <;> rcases hLb x hxL with h2 | h2 | h2 <;> omega
      · rintro rfl; exact ⟨self_mem_partialSums cU (by omega), self_mem_partialSums cL (by omega)⟩
    · simp [M, cU, cj, hasPartsIn_append_iff, Or.comm]
    · simp [M, cL, cj, hasPartsIn_append_iff, Or.comm]
  · let a₀ : Fin n := ⟨s, by omega⟩; let a₁ : Fin n := ⟨j - 1 - s, by omega⟩
    let a₂ : Fin n := ⟨j + r, by omega⟩; let a₃ : Fin n := ⟨2 * j + r - 1, by omega⟩
    let a₄ : Fin n := ⟨2 * j + 2 * r - s, by omega⟩; let a₅ : Fin n := ⟨s + j - 1, by omega⟩
    let S : Finset (Fin n) := {a₀, a₁, a₂, a₃, a₄, a₅}
    let uL := [j] ++ List.replicate r 1 ++ [j] ++ List.replicate s 1
    let lL := List.replicate s 1 ++ [j] ++ List.replicate r 1 ++ [j]
    have hU_val : ∀ w : Fin n, (M.upperArc w : ℕ) = listArcVal uL w.val := fun w ↦ by
      simp [M, Meander.upperArc_def, cU, cj, uL, Composition.append_blocks, List.append_assoc]
    have hL_val : ∀ w : Fin n, (M.lowerArc w : ℕ) = listArcVal lL w.val := fun w ↦ by
      simp [M, Meander.lowerArc_def, cL, cj, lL, Composition.append_blocks, List.append_assoc]
    have hU1 : ∀ k < j, listArcVal uL k = j - 1 - k := fun k hk ↦ by
      rw [show uL = j :: (List.replicate r 1 ++ [j] ++ List.replicate s 1) by simp [uL],
        listArcVal_cons, ite_eq_left_iff.mpr (by omega)]
    have hU3 : ∀ k < j, listArcVal uL (j + r + k) = j + r + (j - 1 - k) := fun k hk ↦ by
      have h := listArcVal_append_block ([j] ++ List.replicate r 1) j (List.replicate s 1) hk
      simp only [List.sum_append, List.sum_singleton, List.sum_replicate,
        smul_eq_mul, mul_one] at h
      rwa [show uL = ([j] ++ List.replicate r 1) ++ j :: List.replicate s 1 by simp [uL]]
    have hL2 : ∀ k < j, listArcVal lL (s + k) = s + (j - 1 - k) := fun k hk ↦ by
      have h := listArcVal_append_block (List.replicate s 1) j (List.replicate r 1 ++ [j]) hk
      simp only [List.sum_replicate, smul_eq_mul, mul_one] at h
      rwa [show lL = List.replicate s 1 ++ j :: (List.replicate r 1 ++ [j]) by simp [lL]]
    have hL4 : ∀ k < j, listArcVal lL (s + j + r + k) = s + j + r + (j - 1 - k) := fun k hk ↦ by
      have h := listArcVal_append_block (List.replicate s 1 ++ [j] ++ List.replicate r 1) j [] hk
      simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one,
        List.sum_singleton] at h
      rwa [show lL = (List.replicate s 1 ++ [j] ++ List.replicate r 1) ++ j :: [] by simp [lL]]
    have hu0 : M.upperArc a₀ = a₁ :=
      Fin.ext (by rw [hU_val, show a₀.val = s from rfl, hU1 s (by omega)])
    have hu2 : M.upperArc a₂ = a₃ := Fin.ext (by
      rw [hU_val, show a₂.val = j + r + 0 by simp [a₂], hU3 0 (by omega)]; dsimp [a₃]; omega)
    have hu5 : M.upperArc a₅ = a₄ := Fin.ext (by
      rw [hU_val, show a₅.val = j + r + (s - r - 1) by dsimp [a₅]; omega,
        hU3 (s - r - 1) (by omega)]; dsimp [a₄]; omega)
    have hl0 : M.lowerArc a₀ = a₅ := Fin.ext (by
      rw [hL_val, show a₀.val = s + 0 by simp [a₀], hL2 0 (by omega)]; dsimp [a₅]; omega)
    have hl1 : M.lowerArc a₁ = a₂ := Fin.ext (by
      rw [hL_val, show a₁.val = s + (j - 1 - 2 * s) by dsimp [a₁]; omega,
        hL2 (j - 1 - 2 * s) (by omega)]; dsimp [a₂]; omega)
    have hl3 : M.lowerArc a₃ = a₄ := Fin.ext (by
      rw [hL_val, show a₃.val = s + j + r + (j - 1 - s) by dsimp [a₃]; omega,
        hL4 (j - 1 - s) (by omega)]; dsimp [a₄]; omega)
    have hu1 := hu0 ▸ M.upperArc_apply_apply a₀; have hu3 := hu2 ▸ M.upperArc_apply_apply a₂
    have hu4 := hu5 ▸ M.upperArc_apply_apply a₅; have hl5 := hl0 ▸ M.lowerArc_apply_apply a₀
    have hl2 := hl1 ▸ M.lowerArc_apply_apply a₁; have hl4 := hl3 ▸ M.lowerArc_apply_apply a₃
    refine not_isAcyclic_of_cycle_set M S a₀ (by simp [S]) fun v hv ↦ ?_
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hu0, hu1, hu2, hu3, hu4, hu5, hl0, hl1, hl2, hl3, hl4, hl5, S,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, ne_eq, true_or, or_true,
        true_and] <;> dsimp [a₀, a₁, a₂, a₃, a₄, a₅] <;> omega

/-- Proposition 3.1 (`\label{prop: 1jAcyclic}`, lines 437–572): for `j ≥ 2`, the part-size pair
`{1, j}` is acyclic if and only if `j ∈ {2, 3, 4, 5, 7}`. -/
theorem isAcyclicSet_pair_one_iff {j : ℕ} (hj : 2 ≤ j) :
    IsAcyclicSet ({1, j} : Set ℕ) ↔ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 7 := by
  refine ⟨fun hAcyc ↦ ?_, isAcyclicSet_of_small_j⟩; by_contra hnot
  rcases (by omega : (j % 2 = 0 ∧ 6 ≤ j) ∨ (j % 2 = 1 ∧ 9 ≤ j)) with ⟨_, _⟩ | ⟨_, _⟩
  · obtain ⟨n, hn, M, hM, hnotA⟩ := exists_nonAcyclic_of_twoJCycle (j := j)
      (r := j / 2 - 3) (s := j / 2 - 1) (by omega) (by omega) (by omega)
    exact hnotA (hAcyc.2 n hn M hM)
  · obtain ⟨n, hn, M, hM, hnotA⟩ := exists_nonAcyclic_of_twoJCycle (j := j)
      (r := j / 2 - 4) (s := j / 2 - 1) (by omega) (by omega) (by omega)
    exact hnotA (hAcyc.2 n hn M hM)

/-! ### Theorem 3.2: Classification and enumeration for `{1, 2}` -/

/-- Composition of `n` into `n / 2` parts of size `2`, followed by `1` when `n` is odd. -/
@[expose] def evenTwosComp (n : ℕ) : Composition n where
  blocks := List.replicate (n / 2) 2 ++ if n % 2 = 0 then [] else [1]
  blocks_pos := by
    intro x hx; simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | hx; · omega
    · split_ifs at hx with h <;> simp_all
  blocks_sum := by
    rw [List.sum_append, List.sum_replicate, smul_eq_mul]; split_ifs with h <;> simp <;> omega

/-- Composition of `n ≥ 1` starting with `1`, followed by `evenTwosComp (n - 1)`. -/
@[expose] def oddTwosComp (n : ℕ) (hn : 1 ≤ n) : Composition n :=
  ((Composition.single 1 (by omega)).append (evenTwosComp (n - 1))).cast (by omega)

/-- Canonical indecomposable `{1, 2}` meander `M₊(n)` (`1 ≤ n`) with upper composition
`evenTwosComp n` (`2|\cdots|2|[1]`) and lower composition `oddTwosComp n` (`1|2|\cdots|2|[1]`). -/
@[expose] def oneTwoPlusMeander (n : ℕ) (hn : 1 ≤ n) : Meander n where
  upper := evenTwosComp n
  lower := oddTwosComp n hn

@[simp] theorem blocks_evenTwosComp (n : ℕ) :
    (evenTwosComp n).blocks = List.replicate (n / 2) 2 ++ if n % 2 = 0 then [] else [1] := rfl

@[simp] theorem blocks_oddTwosComp (n : ℕ) (hn : 1 ≤ n) :
    (oddTwosComp n hn).blocks = 1 :: (evenTwosComp (n - 1)).blocks := by
  simp [oddTwosComp, Composition.append_blocks]

@[simp] theorem oneTwoPlusMeander_upper (n : ℕ) (hn : 1 ≤ n) :
    (oneTwoPlusMeander n hn).upper = evenTwosComp n := rfl

@[simp] theorem oneTwoPlusMeander_lower (n : ℕ) (hn : 1 ≤ n) :
    (oneTwoPlusMeander n hn).lower = oddTwosComp n hn := rfl

private lemma partialSums_evenTwosComp :
    ∀ n : ℕ, partialSums (evenTwosComp n) =
      (Finset.Icc 1 n).filter fun m ↦ m % 2 = 0 ∨ m = n
  | 0 => by ext m; simp
  | 1 => by
    rw [show evenTwosComp 1 = Composition.single 1 (by decide) from by ext1; simp,
      partialSums_single]; ext m; simp; omega
  | n + 2 => by
    have heq : evenTwosComp (n + 2) =
        ((Composition.single 2 (by decide)).append (evenTwosComp n)).cast (by omega) := by
      ext1; simp [Composition.append_blocks, show (n + 2) / 2 = n / 2 + 1 by omega,
        List.replicate_succ, show (n + 2) % 2 = n % 2 by omega]
    rw [heq, partialSums_cast, partialSums_append, partialSums_single, partialSums_evenTwosComp n]
    ext m; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun h ↦ by rcases h with rfl | ⟨y, ⟨⟨hy1, hyn⟩, hy⟩, rfl⟩ <;> omega,
      fun ⟨⟨hm1, hmle⟩, hpar⟩ ↦ if hm2 : m = 2 then Or.inl hm2 else
        Or.inr ⟨m - 2, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩⟩

private lemma partialSums_oddTwosComp (n : ℕ) (hn : 1 ≤ n) :
    partialSums (oddTwosComp n hn) = (Finset.Icc 1 n).filter fun m ↦ m % 2 = 1 ∨ m = n := by
  rw [oddTwosComp, partialSums_cast, partialSums_append, partialSums_single,
    partialSums_evenTwosComp]
  ext m; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
    Finset.mem_Icc]
  refine ⟨fun h ↦ by rcases h with rfl | ⟨y, ⟨⟨hy1, hyn⟩, hy⟩, rfl⟩ <;> omega,
    fun ⟨⟨hm1, hmn⟩, hmpar⟩ ↦ if hm : m = 1 then Or.inl hm else
      Or.inr ⟨m - 1, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩⟩

private lemma partialSums_inj {n : ℕ} (hn : 1 ≤ n) {c₁ c₂ : Composition n}
    (h : partialSums c₁ = partialSums c₂) : c₁ = c₂ := by
  let e : Composition n ≃ Finset (Fin (n - 1)) :=
    (compositionEquiv n).trans (compositionAsSetEquiv n)
  have hm : ∀ c : Composition n, ∀ i : Fin (n - 1), i ∈ e c ↔ 1 + i.val ∈ partialSums c :=
    fun c i ↦ by
      rw [mem_partialSums_iff_mem_boundaries (by omega) (by omega)]
      simp only [e, Equiv.trans_apply, compositionAsSetEquiv, Equiv.coe_fn_mk,
        Set.mem_toFinset, Set.mem_ofPred_eq]
      simp [compositionEquiv, Composition.toCompositionAsSet_boundaries]
  exact e.injective (Finset.ext fun i ↦ by rw [hm c₁ i, hm c₂ i, h])

private lemma oneTwo_gap_step {n : ℕ} {c : Composition n} (hc : HasPartsIn {1, 2} c)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) (hnot : m ∉ partialSums c) :
    m + 1 ∈ partialSums c := by
  let i := c.index ⟨m, hmn⟩
  have hbm := (hasPartsIn_iff.mp hc) (c.blocksFun i) (List.getElem_mem i.isLt)
  have hlo : c.sizeUpTo i ≤ m := c.sizeUpTo_index_le ⟨m, hmn⟩
  have hhi : m < c.sizeUpTo i + c.blocksFun i := by
    rw [sizeUpTo_index_add_blocksFun]; exact c.lt_sizeUpTo_index_succ ⟨m, hmn⟩
  have hane : c.sizeUpTo i ≠ m :=
    fun ham ↦ hnot (ham ▸ mem_partialSums_sizeUpTo_of_pos c i (by omega))
  have hb2 : c.blocksFun i = 2 :=
    hbm.elim (fun h1 ↦ by exfalso; change c.blocksFun i = 1 at h1; omega) id
  have hadd := mem_partialSums_sizeUpTo_add c i
  rw [hb2] at hadd; rwa [show m + 1 = c.sizeUpTo i + 2 by omega]

private lemma hasPartsIn_evenTwosComp (n : ℕ) : HasPartsIn {1, 2} (evenTwosComp n) := by
  rw [hasPartsIn_iff, blocks_evenTwosComp]; intro b hb
  simp only [List.mem_append, List.mem_replicate] at hb
  rcases hb with ⟨_, rfl⟩ | hb; · simp
  · split_ifs at hb with h <;> simp_all

private lemma oneTwoPlusMeander_mem {n : ℕ} (hn : 1 ≤ n) :
    oneTwoPlusMeander n hn ∈ restrictedIndecompMeanders {1, 2} n := by
  rw [mem_restrictedIndecompMeanders_iff, Meander.isIndecomposable_iff_inter_partialSums hn,
    Meander.hasPartsIn_iff]
  refine ⟨by ext m; simp only [oneTwoPlusMeander_upper, oneTwoPlusMeander_lower,
      partialSums_evenTwosComp, partialSums_oddTwosComp n hn, Finset.mem_inter,
      Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; omega,
    hasPartsIn_evenTwosComp n, ?_⟩
  rw [oneTwoPlusMeander_lower, oddTwosComp, hasPartsIn_cast_iff, hasPartsIn_append_iff]
  exact ⟨by simp, hasPartsIn_evenTwosComp (n - 1)⟩

private lemma oddPartsCount_evenTwosComp (n : ℕ) :
    oddPartsCount (evenTwosComp n) = if n % 2 = 0 then 0 else 1 := by
  rw [oddPartsCount_def, blocks_evenTwosComp, List.countP_append, List.countP_replicate,
    ite_eq_right_iff.mpr (fun heq ↦ by simp at heq), Nat.zero_add]
  by_cases h : n % 2 = 0 <;> simp [h]

/-- For `n ≥ 3`, `M₊(n)` has index `1` (`line 585`). -/
theorem meanderIndex_oneTwoPlusMeander {n : ℕ} (hn : 3 ≤ n) :
    (oneTwoPlusMeander n (by omega)).meanderIndex = 1 := by
  have hAcyc := ((isAcyclicSet_pair_one_iff (by decide)).mpr (Or.inl rfl)).2 n
    (fun m hm ↦ by rcases hm with rfl | rfl <;> omega) _ (oneTwoPlusMeander_mem (by omega))
  have h2 := two_mul_meanderIndex_of_isAcyclic hAcyc
  have hodd : oddPartsCount (oddTwosComp n (by omega)) =
      1 + oddPartsCount (evenTwosComp (n - 1)) := by
    rw [oddPartsCount_def, blocks_oddTwosComp, List.countP_cons, ← oddPartsCount_def]
    simp [add_comm]
  rw [oneTwoPlusMeander_upper, oneTwoPlusMeander_lower, hodd, oddPartsCount_evenTwosComp,
    oddPartsCount_evenTwosComp] at h2
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
    simp [h, show (n - 1) % 2 = 1 - n % 2 by omega] at h2 <;> omega

private lemma parity_partialSums_ext {n : ℕ} (hn : 1 ≤ n) (c : Composition n) (r : ℕ)
    (h : ∀ m : ℕ, 1 ≤ m → m < n → (m % 2 = r ↔ m ∈ partialSums c)) :
    partialSums c = (Finset.Icc 1 n).filter fun m ↦ m % 2 = r ∨ m = n := by
  ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun hm ↦ ?_, fun ⟨⟨hm1, hmle⟩, hmpar⟩ ↦ ?_⟩
  · have hb := bounds_of_mem_partialSums hm
    exact (eq_or_lt_of_le hb.2).elim (fun h ↦ ⟨hb, Or.inr h⟩)
      (fun hlt ↦ ⟨hb, Or.inl ((h m hb.1 hlt).mpr hm)⟩)
  · exact (eq_or_lt_of_le hmle).elim (fun h ↦ h ▸ self_mem_partialSums c hn)
      (fun hlt ↦ (h m hm1 hlt).mp (hmpar.resolve_right (by omega)))

private lemma eq_oneTwoPlus_swap_of_one_mem_upper {n : ℕ} (hn : 3 ≤ n) {M : Meander n}
    (hInd : M.IsIndecomposable) (hparts : M.HasPartsIn {1, 2}) (h1U : 1 ∈ partialSums M.upper) :
    M = (oneTwoPlusMeander n (by omega)).swap := by
  rw [Meander.hasPartsIn_iff] at hparts
  have hinter := (M.isIndecomposable_iff_inter_partialSums (by omega)).mp hInd
  have hdisj : ∀ {m : ℕ}, m < n → m ∈ partialSums M.upper → m ∈ partialSums M.lower → False :=
    fun {m} _ hmU hmL ↦ by
      have hm := Finset.mem_inter.mpr ⟨hmU, hmL⟩; rw [hinter, Finset.mem_singleton] at hm; omega
  have hpar : ∀ m : ℕ, 1 ≤ m → m < n →
      (m % 2 = 1 → m ∈ partialSums M.upper) ∧ (m % 2 = 0 → m ∈ partialSums M.lower) := by
    intro m; induction m with
    | zero => intro hm1; omega
    | succ m ih =>
      intro hm1 hmn; rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · exact ⟨fun _ ↦ h1U, fun h0 ↦ by omega⟩
      · have ih' := ih hmpos (by omega)
        rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1'
        · exact ⟨fun _ ↦ oneTwo_gap_step hparts.1 hmpos (by omega)
              fun hU ↦ hdisj (by omega) hU (ih'.2 hm0), fun h0 ↦ by omega⟩
        · exact ⟨fun h1 ↦ by omega, fun _ ↦ oneTwo_gap_step hparts.2 hmpos (by omega)
              fun hL ↦ hdisj (by omega) (ih'.1 hm1') hL⟩
  have hU_eq : partialSums M.upper = partialSums (oddTwosComp n (by omega)) := by
    rw [partialSums_oddTwosComp]
    exact parity_partialSums_ext (by omega) M.upper 1 fun m hm1 hlt ↦
      ⟨fun hm ↦ (hpar m hm1 hlt).1 hm, fun hm ↦ Or.elim (Nat.mod_two_eq_zero_or_one m)
        (fun h0 ↦ absurd ((hpar m hm1 hlt).2 h0) (fun hL ↦ hdisj hlt hm hL)) id⟩
  have hL_eq : partialSums M.lower = partialSums (evenTwosComp n) := by
    rw [partialSums_evenTwosComp]
    exact parity_partialSums_ext (by omega) M.lower 0 fun m hm1 hlt ↦
      ⟨fun hm ↦ (hpar m hm1 hlt).2 hm, fun hm ↦ Or.elim (Nat.mod_two_eq_zero_or_one m) id
        (fun h1 ↦ absurd ((hpar m hm1 hlt).1 h1) (fun hU ↦ hdisj hlt hU hm))⟩
  exact Meander.ext (partialSums_inj (by omega) hU_eq) (partialSums_inj (by omega) hL_eq)

/-- Theorem 3.2 classification (`n ≥ 3`): `M₊(n)` and `M₊(n).swap` are the only two elements of
`\mathcal{I}_n^{\{1,2\}}`. -/
theorem restrictedIndecompMeanders_one_two_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    restrictedIndecompMeanders {1, 2} n =
      {oneTwoPlusMeander n (by omega), (oneTwoPlusMeander n (by omega)).swap} := by
  ext M; simp only [Finset.mem_insert, Finset.mem_singleton]; refine ⟨fun hM ↦ ?_, ?_⟩
  · rw [mem_restrictedIndecompMeanders_iff] at hM
    by_cases h1U : 1 ∈ partialSums M.upper
    · exact Or.inr (eq_oneTwoPlus_swap_of_one_mem_upper hn hM.1 hM.2 h1U)
    · by_cases h1L : 1 ∈ partialSums M.lower
      · exact Or.inl (by
          simpa using congr_arg Meander.swap (eq_oneTwoPlus_swap_of_one_mem_upper hn
            ((Meander.isIndecomposable_swap_iff M).mpr hM.1)
            ((Meander.hasPartsIn_swap_iff).mpr hM.2) h1L))
      · exfalso; have hm := Finset.mem_inter.mpr
          ⟨oneTwo_gap_step (Meander.hasPartsIn_iff.mp hM.2).1 le_rfl (by omega) h1U,
           oneTwo_gap_step (Meander.hasPartsIn_iff.mp hM.2).2 le_rfl (by omega) h1L⟩
        rw [(M.isIndecomposable_iff_inter_partialSums (by omega)).mp hM.1,
          Finset.mem_singleton] at hm; omega
  · rintro (rfl | rfl)
    · exact oneTwoPlusMeander_mem (by omega)
    · simpa [mem_restrictedIndecompMeanders_iff] using oneTwoPlusMeander_mem (by omega)

/-- For `n ≥ 3`, `M₊(n) ≠ M₊(n).swap`. -/
theorem oneTwoPlusMeander_ne_swap {n : ℕ} (hn : 3 ≤ n) :
    oneTwoPlusMeander n (by omega) ≠ (oneTwoPlusMeander n (by omega)).swap := by
  intro h; have h1 := congr_arg (fun X ↦ firstPart X.upper) h
  rw [oneTwoPlusMeander_upper, Meander.swap_upper, oneTwoPlusMeander_lower, firstPart_def,
    firstPart_def, blocks_evenTwosComp, blocks_oddTwosComp,
    show n / 2 = (n / 2 - 1) + 1 by omega, List.replicate_succ] at h1
  simp at h1

private lemma composition_one_unique (c : Composition 1) : c = Composition.single 1 (by decide) :=
  partialSums_inj le_rfl (by
    ext m; simp only [partialSums_single, Finset.mem_singleton]
    exact ⟨fun hm ↦ by have := bounds_of_mem_partialSums hm; omega,
      fun hm ↦ hm ▸ self_mem_partialSums c le_rfl⟩)

private lemma composition_two_cases (c : Composition 2) :
    c = Composition.single 2 (by decide) ∨ c = Composition.ones 2 := by
  by_cases h1 : 1 ∈ partialSums c
  · refine Or.inr (partialSums_inj (by decide) ?_); rw [partialSums_ones]; ext m
    simp only [Finset.mem_Icc]
    exact ⟨fun hm ↦ bounds_of_mem_partialSums hm, fun ⟨hm1, hm2⟩ ↦ (eq_or_lt_of_le hm2).elim
      (fun h ↦ h ▸ self_mem_partialSums c (by decide)) (fun _ ↦ by rwa [show m = 1 by omega])⟩
  · refine Or.inl (partialSums_inj (by decide) ?_); rw [partialSums_single]; ext m
    simp only [Finset.mem_singleton]
    exact ⟨fun hm ↦ by have := bounds_of_mem_partialSums hm; by_contra hne; exact h1 (by
        rwa [show 1 = m by omega]), fun hm ↦ hm ▸ self_mem_partialSums c (by decide)⟩

/-- For `n = 1`, `\mathcal{I}_1^{\{1,2\}} = \{\frac{1}{1}\}` of index `1`. -/
theorem restrictedIndecompMeanders_one_two_one :
    restrictedIndecompMeanders {1, 2} 1 = {oneTwoPlusMeander 1 le_rfl} := by
  ext M; simp only [mem_restrictedIndecompMeanders_iff, Finset.mem_singleton]
  exact ⟨fun _ ↦ Meander.ext
      ((composition_one_unique M.upper).trans (composition_one_unique (evenTwosComp 1)).symm)
      ((composition_one_unique M.lower).trans
        (composition_one_unique (oddTwosComp 1 le_rfl)).symm),
    fun h ↦ h ▸ (mem_restrictedIndecompMeanders_iff).mp (oneTwoPlusMeander_mem le_rfl)⟩

/-- For `n = 2`, `\mathcal{I}_2^{\{1,2\}} = \{\frac{2}{2}, \frac{2}{1|1}, \frac{1|1}{2}\}`. -/
theorem restrictedIndecompMeanders_one_two_two :
    restrictedIndecompMeanders {1, 2} 2 =
      {⟨Composition.single 2 (by decide), Composition.single 2 (by decide)⟩,
       oneTwoPlusMeander 2 (by decide), (oneTwoPlusMeander 2 (by decide)).swap} := by
  have hE : evenTwosComp 2 = Composition.single 2 (by decide) := by ext1; simp
  have hO : oddTwosComp 2 (by decide) = Composition.ones 2 := by ext1; simp
  ext M; simp only [mem_restrictedIndecompMeanders_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hInd, _⟩ ↦ ?_, ?_⟩
  · rcases composition_two_cases M.upper with hu | hu <;>
      rcases composition_two_cases M.lower with hl | hl
    · exact Or.inl (Meander.ext hu hl)
    · exact Or.inr (Or.inl (Meander.ext (hu.trans hE.symm) (hl.trans hO.symm)))
    · exact Or.inr (Or.inr (Meander.ext (hu.trans hO.symm) (hl.trans hE.symm)))
    · exfalso; have hm : 1 ∈ partialSums M.upper ∩ partialSums M.lower := by
        rw [hu, hl, partialSums_ones]; simp
      rw [(M.isIndecomposable_iff_inter_partialSums (by decide)).mp hInd,
        Finset.mem_singleton] at hm; omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨(Meander.isIndecomposable_iff_inter_partialSums (by decide)).mpr (by simp),
        Meander.hasPartsIn_iff.mpr ⟨by simp, by simp⟩⟩
    · exact (mem_restrictedIndecompMeanders_iff).mp (oneTwoPlusMeander_mem (by decide))
    · simpa using (mem_restrictedIndecompMeanders_iff).mp (oneTwoPlusMeander_mem (by decide))

/-- Exact values of `i_{n,k}^{\{1,2\}}` for all `n, k : ℕ`. -/
theorem indecompCount_one_two (n k : ℕ) :
    indecompCount {1, 2} n k =
      if n = 1 ∧ k = 1 then 1 else if n = 2 ∧ k = 1 then 2
      else if n = 2 ∧ k = 2 then 1 else if 3 ≤ n ∧ k = 1 then 2 else 0 := by
  classical
  by_cases hn0 : n = 0
  · subst hn0; simp
  · by_cases hn1 : n = 1
    · subst hn1; rw [indecompCount_def, restrictedIndecompMeanders_one_two_one,
        Finset.filter_singleton, show (oneTwoPlusMeander 1 le_rfl).meanderIndex = 1 by
          rw [Meander.meanderIndex_eq_compIndex]; decide]
      rcases k with _ | _ | k <;> simp
    · by_cases hn2 : n = 2
      · subst hn2; rw [indecompCount_def, restrictedIndecompMeanders_one_two_two]
        have hi22 : (⟨Composition.single 2 (by decide), Composition.single 2 (by decide)⟩ :
            Meander 2).meanderIndex = 2 := by rw [Meander.meanderIndex_eq_compIndex]; decide
        have hi21 : (oneTwoPlusMeander 2 (by decide)).meanderIndex = 1 := by
          rw [Meander.meanderIndex_eq_compIndex]; decide
        have hne3 : oneTwoPlusMeander 2 (by decide) ≠ (oneTwoPlusMeander 2 (by decide)).swap :=
          fun h ↦ by have hb := congr_arg (fun X ↦ X.upper.blocks) h; simp at hb
        rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton, hi22,
          Meander.meanderIndex_swap, hi21]
        rcases k with _ | _ | _ | k <;> simp [Finset.card_pair hne3]
      · have hn3 : 3 ≤ n := by omega
        rw [indecompCount_def, restrictedIndecompMeanders_one_two_of_three_le hn3,
          Finset.filter_insert, Finset.filter_singleton, Meander.meanderIndex_swap,
          meanderIndex_oneTwoPlusMeander hn3]
        by_cases hk : k = 1
        · subst hk; simp [Finset.card_pair (oneTwoPlusMeander_ne_swap hn3), hn1, hn2, hn3]
        · simp [hn1, hn2, hk, Ne.symm hk]

/-- Polynomial equation `(1 - x) I_{\{1,2\}}(x, y) = xy(1 - x) + x^2 y^2(1 - x) + 2 x^2 y`. -/
theorem indecompMeanderGF_one_two_mul :
    indecompMeanderGF {1, 2} * (1 - gfX) =
      gfX * gfY * (1 - gfX) + gfX ^ 2 * gfY ^ 2 * (1 - gfX) + 2 * gfX ^ 2 * gfY := by
  rw [show indecompMeanderGF {1, 2} * (1 - gfX) =
      indecompMeanderGF {1, 2} - (gfX ^ 1 * gfY ^ 0) * indecompMeanderGF {1, 2} by ring,
    show gfX * gfY * (1 - gfX) + gfX ^ 2 * gfY ^ 2 * (1 - gfX) + 2 * gfX ^ 2 * gfY =
      gfX ^ 1 * gfY ^ 1 + gfX ^ 2 * gfY ^ 1 + gfX ^ 2 * gfY ^ 2 - gfX ^ 3 * gfY ^ 2 by ring]
  apply ext_bivDeg; intro n k
  simp_rw [map_sub, map_add, coeff_indecompMeanderGF, bivDeg_zero_apply, bivDeg_one_apply,
    coeff_bivDeg_gfX_pow_mul_gfY_pow_mul, coeff_indecompMeanderGF, bivDeg_zero_apply,
    bivDeg_one_apply, coeff_bivDeg_gfX_pow_mul_gfY_pow, indecompCount_one_two]
  by_cases hn0 : n = 0
  · subst hn0; rcases k with _ | _ | _ | k <;> simp
  · by_cases hn1 : n = 1
    · subst hn1; rcases k with _ | _ | _ | k <;> simp
    · by_cases hn2 : n = 2
      · subst hn2; rcases k with _ | _ | _ | k <;> simp; norm_num
      · by_cases hn3 : n = 3
        · subst hn3; rcases k with _ | _ | _ | k <;> simp
        · by_cases hk : k = 1
          · subst hk; simp [hn1, hn2, hn3, show 1 ≤ n by omega, show 3 ≤ n by omega,
              show n - 1 ≠ 1 by omega, show n - 1 ≠ 2 by omega, show 3 ≤ n - 1 by omega]
          · simp [hn1, hn2, hn3, show 1 ≤ n by omega, show n - 1 ≠ 1 by omega,
              show n - 1 ≠ 2 by omega, hk]

/-- Explicit bivariate generating function for indecomposable `{1, 2}` meanders (`line 587`):
`I_{\{1,2\}}(x, y) = xy + x^2 y^2 + \frac{2 x^2 y}{1 - x}`. -/
theorem indecompMeanderGF_one_two_eq :
    indecompMeanderGF {1, 2} =
      gfX * gfY + gfX ^ 2 * gfY ^ 2 + 2 * gfX ^ 2 * gfY * (1 - gfX)⁻¹ := by
  have hc : MvPowerSeries.constantCoeff (1 - gfX : MvPowerSeries (Fin 2) ℚ) ≠ 0 := by simp
  rw [(MvPowerSeries.eq_mul_inv_iff_mul_eq hc).mpr indecompMeanderGF_one_two_mul,
    add_mul, add_mul, mul_assoc (gfX * gfY), mul_assoc (gfX ^ 2 * gfY ^ 2),
    MvPowerSeries.mul_inv_cancel _ hc, mul_one, mul_one]

/-- Polynomial equation for Theorem 3.2:
`A_{\{1,2\}}(x, y) ((1 - xy - x^2 y^2)(1 - x) - 2 x^2 y) = 1 - x`. -/
theorem meanderGF_one_two_mul :
    meanderGF {1, 2} *
        ((1 - gfX * gfY - gfX ^ 2 * gfY ^ 2) * (1 - gfX) - 2 * gfX ^ 2 * gfY) = 1 - gfX := by
  have h := meanderGF_mul_eq_of_indecomp indecompMeanderGF_one_two_mul; convert h using 2; ring

/-- Theorem 3.2 (`\label{thm: 12Indec}`, line 579):
`A_{\{1,2\}}(x, y) = \frac{1 - x}{(1 - xy - x^2 y^2)(1 - x) - 2 x^2 y}`. -/
theorem meanderGF_one_two_eq :
    meanderGF {1, 2} = (1 - gfX) *
      ((1 - gfX * gfY - gfX ^ 2 * gfY ^ 2) * (1 - gfX) - 2 * gfX ^ 2 * gfY)⁻¹ := by
  have h := meanderGF_eq_mul_inv_of_indecomp indecompMeanderGF_one_two_mul (by simp)
  convert h using 3; ring

/-- Theorem 3.2 (`\label{thm: 12Indec}`, line 581): for any integer `c ≥ 1`,
`A_{\{c,2c\}}(x, y) = A_{\{1,2\}}(x^c, y^c)`. -/
theorem meanderGF_one_two_scale {c : ℕ} (hc : 1 ≤ c) :
    meanderGF {c, 2 * c} = MvPowerSeries.subst
      (fun s : Fin 2 ↦ (MvPowerSeries.X s : MvPowerSeries (Fin 2) ℚ) ^ c)
      (meanderGF {1, 2}) := by
  have hset : ({c, 2 * c} : Set ℕ) = scalePartSet c {1, 2} := by ext x; simp [Nat.mul_comm]
  rw [hset, meanderGF_scalePartSet (by omega)]

/-- Explicit scaled rational form for `A_{\{c,2c\}}(x, y)` (`c ≥ 1`). -/
theorem meanderGF_one_two_scale_eq {c : ℕ} (hc : 1 ≤ c) :
    meanderGF {c, 2 * c} = (1 - gfX ^ c) *
      ((1 - gfX ^ c * gfY ^ c - gfX ^ (2 * c) * gfY ^ (2 * c)) * (1 - gfX ^ c) -
        2 * gfX ^ (2 * c) * gfY ^ c)⁻¹ := by
  rw [meanderGF_one_two_scale hc, substPow_inv_eq (by omega) meanderGF_one_two_mul (by simp)]
  have ha : MvPowerSeries.HasSubst
      (fun s : Fin 2 ↦ (MvPowerSeries.X s : MvPowerSeries (Fin 2) ℚ) ^ c) :=
    MvPowerSeries.HasSubst.X_pow (by omega)
  rw [← MvPowerSeries.coe_substAlgHom ha]
  simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, MvPowerSeries.coe_substAlgHom,
    MvPowerSeries.subst_X ha, ← pow_mul, show c * 2 = 2 * c from Nat.mul_comm c 2]

/-! ### Proof-text witness at `n = 4` (`line 585`) -/

/-- The alternating `n = 4` meander `\frac{1|2|1}{2|1|1}` printed in the proof of Theorem 3.2
(`line 585`). -/
@[expose] def oneTwoAlternatingFour : Meander 4 where
  upper := compOfList [1, 2, 1] (by decide)
  lower := compOfList [2, 1, 1] (by decide)

/-- Witness that `oneTwoAlternatingFour` (`\frac{1|2|1}{2|1|1}`) is decomposable
(`3 ∈ PS(λ) ∩ PS(μ)` and `¬ IsIndecomposable`). -/
theorem oneTwoAlternating_four_decomposable :
    3 ∈ partialSums oneTwoAlternatingFour.upper ∧ 3 ∈ partialSums oneTwoAlternatingFour.lower ∧
      oneTwoAlternatingFour.IsDecomposable ∧ ¬ oneTwoAlternatingFour.IsIndecomposable := by
  have hu : 3 ∈ partialSums oneTwoAlternatingFour.upper :=
    mem_partialSums_iff.mpr ⟨⟨1, by decide⟩, by decide⟩
  have hl : 3 ∈ partialSums oneTwoAlternatingFour.lower :=
    mem_partialSums_iff.mpr ⟨⟨1, by decide⟩, by decide⟩
  have hd := oneTwoAlternatingFour.isDecomposable_iff_exists_common_lt.mpr ⟨3, by decide, hu, hl⟩
  exact ⟨hu, hl, hd, fun hInd ↦ ((Meander.isIndecomposable_def _).mp hInd).2 hd⟩

end Papers.arxiv_2512_05890
end
