module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Lu, Qi Shen, "The row left rank of a
   quaternion unit gain graph in terms of maximum degree", arXiv:2504.06674,
   https://arxiv.org/abs/2504.06674. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2504_06674/README.md.
-/

public import Papers.arxiv_2504_06674.Basic
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Combinatorics.SimpleGraph.TreeMatchingRank
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import Mathlib.Tactic.FinCases

/-!
# Preliminary Rank Results for Quaternion Unit Gain Graphs

Formalization of the deletion, component, path, and cycle lemmas from Section 2 of Yong Lu and Qi
Shen, *"The row left rank of a quaternion unit gain graph in terms of maximum degree"*
(`arXiv:2504.06674`), proved under standard Lean axioms:

- `Papers.arxiv_2504_06674.lemma_2_3_deleteVert`, `lemma_2_3_induce`: vertex deletion bounds
  `r(Φ) - 2 ≤ r(Φ - v) ≤ r(Φ)` and induced subgraph rank monotonicity (`le:2.3`).
- `Papers.arxiv_2504_06674.rowLeftRank_deleteVert_of_degree_eq_zero`: deleting an isolated
  vertex preserves `rowLeftRank`.
- `Papers.arxiv_2504_06674.lemma_2_5`: pendant-edge pivot rank identity
  `r(Φ) = r(Φ - x - y) + 2` (`le:2.5`).
- `Papers.arxiv_2504_06674.lemma_2_6_a`, `lemma_2_6_b`: connected-component rank additivity
  `r(Φ) = ∑ C, r(Φ[C])`, and `r(Φ) = 0 ↔ Φ.graph = ⊥` (`le:2.6`).
- `Papers.arxiv_2504_06674.lemma_2_9`: row left rank of any quaternion unit gain path `P_n^φ`
  (`n - 1` for odd `n`, `n` for even `n`) (`le:2.9`).
- `Papers.arxiv_2504_06674.lemma_2_2`: row left rank of any quaternion unit gain cycle `C_n^φ`
  (`n ≥ 3`): `n - 2` (Type 1), `n` (Type 2 or 3), `n - 1` (Type 4) (`le:2.2`).
-/

@[expose] public section

namespace Papers.arxiv_2504_06674

open scoped Matrix Quaternion

section DeletionAndComponents

variable {V : Type*}

private lemma divRingRank_submatrix_fintype_congr {m n D : Type*} [DivisionRing D]
    (A : Matrix m n D) {r : Type*} {c : Type*} (fr : r → m) (fc : c → n)
    (inst₁ inst₂ : Fintype c) :
    @Matrix.divRingRank r c D _ inst₁ (A.submatrix fr fc) =
      @Matrix.divRingRank r c D _ inst₂ (A.submatrix fr fc) := by
  cases Subsingleton.elim inst₁ inst₂; rfl

/-- **Lemma 2.3 (`le:2.3`)**: Deleting a vertex changes the row left rank by at most `2`, and
induced subgraphs have rank at most the ambient rank. -/
theorem lemma_2_3_deleteVert [Fintype V] (Φ : QuatUnitGainGraph V) (v : V)
    [Fintype ({v}ᶜ : Set V)] :
    Φ.rowLeftRank - 2 ≤ (Φ.deleteVert v).rowLeftRank ∧
      (Φ.deleteVert v).rowLeftRank ≤ Φ.rowLeftRank := by
  classical
  have h1 : Φ.adjMatrix.divRingRank ≤
      @Matrix.divRingRank _ _ ℍ _ (Subtype.fintype _)
        (Φ.adjMatrix.submatrix ((↑) : ({v}ᶜ : Set V) → V) ((↑) : ({v}ᶜ : Set V) → V)) + 2 :=
    Matrix.le_divRingRank_submatrix_compl_singleton_add_two Φ.adjMatrix v
  have h2 : @Matrix.divRingRank _ _ ℍ _ (Subtype.fintype _)
      (Φ.adjMatrix.submatrix ((↑) : ({v}ᶜ : Set V) → V) ((↑) : ({v}ᶜ : Set V) → V)) ≤
      Φ.adjMatrix.divRingRank :=
    Matrix.divRingRank_submatrix_compl_singleton_le Φ.adjMatrix v
  rw [QuatUnitGainGraph.rowLeftRank_def, QuatUnitGainGraph.rowLeftRank_def,
    QuatUnitGainGraph.adjMatrix_induce]
  have heq := divRingRank_submatrix_fintype_congr Φ.adjMatrix
    ((↑) : ({v}ᶜ : Set V) → V) ((↑) : ({v}ᶜ : Set V) → V) ‹_› (Subtype.fintype _)
  rw [heq]
  exact ⟨Nat.sub_le_of_le_add h1, h2⟩

/-- **Lemma 2.3 (`le:2.3`, induced subgraph monotonicity)**: `r(Φ[S]) ≤ r(Φ)`. -/
theorem lemma_2_3_induce [Fintype V] (Φ : QuatUnitGainGraph V) (S : Set V) [Fintype S] :
    (Φ.induce S).rowLeftRank ≤ Φ.rowLeftRank := by
  rw [QuatUnitGainGraph.rowLeftRank_def, QuatUnitGainGraph.rowLeftRank_def,
    QuatUnitGainGraph.adjMatrix_induce]
  exact Matrix.divRingRank_submatrix_le Φ.adjMatrix (Subtype.val : S → V) Subtype.val

private lemma adjMatrix_induce_compl_eq_zero_off_support {V : Type*} [Fintype V]
    (Φ : QuatUnitGainGraph V) (S : Set V)
    (hsupp : ∀ u, u ∉ S → ∀ w, Φ.adjMatrix u w = 0)
    (hsupp_col : ∀ w, w ∉ S → ∀ u, Φ.adjMatrix u w = 0) [Fintype S] :
    Φ.rowLeftRank = (Φ.induce S).rowLeftRank := by
  classical
  let M' : Matrix S S ℍ := (Φ.induce S).adjMatrix
  let extendZero : (S → ℍ) →ₗ[ℍᵐᵒᵖ] (V → ℍ) :=
    { toFun := fun v i ↦ if hi : i ∈ S then v ⟨i, hi⟩ else 0
      map_add' := fun v w ↦ funext fun i ↦ by by_cases hi : i ∈ S <;> simp [hi]
      map_smul' := fun c v ↦ funext fun i ↦ by by_cases hi : i ∈ S <;> simp [hi] }
  have hinj : Function.Injective extendZero := fun v w hvw ↦ funext fun i ↦ by
    have hi := congrFun hvw i.1
    simpa [extendZero, i.2] using hi
  have hcol_eq : ∀ j : S, extendZero (M'.col j) = Φ.adjMatrix.col j.1 := fun j ↦ funext fun i ↦ by
    by_cases hi : i ∈ S
    · simp [extendZero, hi, M']
    · change (if hi' : i ∈ S then M'.col j ⟨i, hi'⟩ else 0) = Φ.adjMatrix i j.1
      simp only [hi, ↓reduceDIte]
      exact (hsupp i hi j.1).symm
  have hmap : M'.rightColSpace.map extendZero = Φ.adjMatrix.rightColSpace := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, Matrix.rightColSpace_eq_span_cols, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      change extendZero (M'.col j) ∈ Φ.adjMatrix.rightColSpace
      rw [hcol_eq j]
      exact Φ.adjMatrix.col_mem_rightColSpace j.1
    · rw [Matrix.rightColSpace_eq_span_cols, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : j ∈ S
      · rw [← hcol_eq ⟨j, hj⟩]
        exact Submodule.mem_map_of_mem (M'.col_mem_rightColSpace ⟨j, hj⟩)
      · have hzero : Φ.adjMatrix.col j = 0 := funext fun i ↦ hsupp_col j hj i
        rw [hzero]
        exact Submodule.zero_mem _
  have heq : Module.finrank ℍᵐᵒᵖ M'.rightColSpace =
      Module.finrank ℍᵐᵒᵖ (M'.rightColSpace.map extendZero) :=
    (M'.rightColSpace.equivMapOfInjective extendZero hinj).finrank_eq
  rw [QuatUnitGainGraph.rowLeftRank_def, QuatUnitGainGraph.rowLeftRank_def,
    Matrix.divRingRank_def, Matrix.divRingRank_def, ← hmap, heq]

/-- Deleting an isolated vertex (`degree = 0`) preserves `rowLeftRank`. -/
theorem rowLeftRank_deleteVert_of_degree_eq_zero [Fintype V] (Φ : QuatUnitGainGraph V)
    [DecidableRel Φ.graph.Adj] {x : V} (hx : Φ.graph.degree x = 0)
    [Fintype ({x}ᶜ : Set V)] :
    Φ.rowLeftRank = (Φ.deleteVert x).rowLeftRank := by
  have hno : ∀ v, ¬ Φ.graph.Adj x v := by
    intro v hv
    have : 0 < Φ.graph.degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
      exact ⟨v, (SimpleGraph.mem_neighborFinset Φ.graph x v).mpr hv⟩
    omega
  refine adjMatrix_induce_compl_eq_zero_off_support Φ ({x}ᶜ : Set V) ?_ ?_
  · intro u hu w
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hu
    subst hu
    exact Φ.gain_nonadj (hno w)
  · intro w hw u
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hw
    subst hw
    exact Φ.gain_nonadj fun h ↦ hno u h.symm

/-- **Lemma 2.5 (`le:2.5`)**: If `x` is a pendant vertex of `Φ` adjacent to `y`, then
`r(Φ) = r(Φ - x - y) + 2`. -/
theorem lemma_2_5 [Fintype V] (Φ : QuatUnitGainGraph V) [DecidableRel Φ.graph.Adj]
    {x y : V} (hx : Φ.graph.IsPendant x) (hxy : Φ.graph.Adj x y)
    [Fintype ({x, y}ᶜ : Set V)] :
    Φ.rowLeftRank = (Φ.deleteVerts {x, y}).rowLeftRank + 2 := by
  classical
  have huniq : ∀ z : V, Φ.graph.Adj x z → z = y :=
    fun z hz ↦ hx.existsUnique_adj.unique hz hxy
  have hne : x ≠ y := hxy.ne
  have hxy_ne0 : Φ.adjMatrix x y ≠ 0 := Φ.gain_ne_zero hxy
  have hyx_ne0 : Φ.adjMatrix y x ≠ 0 := Φ.gain_ne_zero hxy.symm
  have hcol_x : ∀ z : V, z ≠ y → Φ.adjMatrix z x = 0 := by
    intro z hzy
    exact Φ.gain_nonadj fun hzx ↦ hzy (huniq z hzx.symm)
  have hrow_x : ∀ z : V, z ≠ y → Φ.adjMatrix x z = 0 := by
    intro z hzy
    exact Φ.gain_nonadj fun hxz ↦ hzy (huniq z hxz)
  have hrank := Matrix.divRingRank_eq_divRingRank_submatrix_compl_pair_add_two Φ.adjMatrix hne
    hrow_x hcol_x hxy_ne0 hyx_ne0
  rw [QuatUnitGainGraph.rowLeftRank_def, QuatUnitGainGraph.rowLeftRank_def,
    QuatUnitGainGraph.adjMatrix_induce]
  have heq := divRingRank_submatrix_fintype_congr Φ.adjMatrix
    ((↑) : ({x, y}ᶜ : Set V) → V) ((↑) : ({x, y}ᶜ : Set V) → V) ‹_› (Subtype.fintype _)
  rw [heq, hrank]

private lemma sum_fintype_congr {ι : Type*} (inst₁ inst₂ : Fintype ι) (f g : ι → ℕ)
    (h : ∀ i, f i = g i) :
    @Finset.sum ι ℕ _ (@Finset.univ ι inst₁) f =
      @Finset.sum ι ℕ _ (@Finset.univ ι inst₂) g := by
  cases Subsingleton.elim inst₁ inst₂
  exact Finset.sum_congr rfl fun i _ ↦ h i

/-- **Lemma 2.6(a) (`le:2.6`)**: The row left rank of `Φ` is the sum of the row left ranks of its
connected components `Φ[C]`. -/
theorem lemma_2_6_a [Fintype V] (Φ : QuatUnitGainGraph V)
    [inst : ∀ C : Φ.graph.ConnectedComponent, Fintype C.supp] :
    Φ.rowLeftRank =
      ∑ C : Φ.graph.ConnectedComponent, (Φ.induce C.supp).rowLeftRank := by
  classical
  let e : (Σ C : Φ.graph.ConnectedComponent, C.supp) ≃ V :=
    { toFun := fun p ↦ p.2.1
      invFun := fun v ↦ ⟨Φ.graph.connectedComponentMk v, ⟨v, rfl⟩⟩
      left_inv := by
        rintro ⟨C, v, hv⟩
        subst hv
        rfl
      right_inv := fun _ ↦ rfl }
  let B : ∀ C : Φ.graph.ConnectedComponent, Matrix C.supp C.supp ℍ :=
    fun C ↦ (Φ.induce C.supp).adjMatrix
  have hmat : Φ.adjMatrix.reindex e.symm e.symm = Matrix.blockDiagonal' B := by
    refine Matrix.ext fun p₁ p₂ ↦ ?_
    rcases p₁ with ⟨C₁, v₁, hv₁⟩
    rcases p₂ with ⟨C₂, v₂, hv₂⟩
    simp only [Matrix.reindex_apply, Matrix.blockDiagonal'_apply, e]
    by_cases hC : C₁ = C₂
    · subst hC
      simp [B]
    · simp only [hC, ↓reduceDIte]
      change Φ.gain v₁ v₂ = 0
      refine Φ.gain_nonadj fun hadj ↦ hC ?_
      rw [← hv₁, ← hv₂, SimpleGraph.ConnectedComponent.eq]
      exact hadj.reachable
  rw [QuatUnitGainGraph.rowLeftRank_def, ← Matrix.divRingRank_reindex Φ.adjMatrix e.symm e.symm,
    hmat, Matrix.divRingRank_blockDiagonal']
  refine sum_fintype_congr _ _ _ _ fun C ↦ ?_
  rw [QuatUnitGainGraph.rowLeftRank_def]

/-- **Lemma 2.6(b) (`le:2.6`)**: `r(Φ) = 0` if and only if `Φ` has no edges (`Φ.graph = ⊥`). -/
theorem lemma_2_6_b [Fintype V] (Φ : QuatUnitGainGraph V) :
    Φ.rowLeftRank = 0 ↔ Φ.graph = ⊥ := by
  rw [QuatUnitGainGraph.rowLeftRank_def, Matrix.divRingRank_eq_zero_iff]
  constructor
  · intro hA
    ext u v
    simp only [SimpleGraph.bot_adj, iff_false]
    intro hadj
    have h0 : Φ.adjMatrix u v = 0 := congrArg (fun M : Matrix V V ℍ ↦ M u v) hA
    exact Φ.gain_ne_zero hadj h0
  · intro hbot
    refine Matrix.ext fun u v ↦ ?_
    rw [QuatUnitGainGraph.adjMatrix_apply, Matrix.zero_apply]
    refine Φ.gain_nonadj ?_
    simp [hbot]

end DeletionAndComponents

/-! ### Path and Cycle Rank Computations (`le:2.9` and `le:2.2`) -/

section PathAndCycleRank

private def pathPotentialGo {n : ℕ} (Φ : QuatUnitGainGraph (Fin n)) (hn : 0 < n) : ℕ → ℍ
  | 0 => 1
  | k + 1 =>
      pathPotentialGo Φ hn k *
        Φ.gain ⟨k % n, Nat.mod_lt _ hn⟩ ⟨(k + 1) % n, Nat.mod_lt _ hn⟩

private def pathPotential {n : ℕ} (Φ : QuatUnitGainGraph (Fin n)) (i : Fin n) : ℍ :=
  pathPotentialGo Φ (Fin.pos i) i.val

private lemma pathPotential_succ {n : ℕ} (Φ : QuatUnitGainGraph (Fin n)) (k : ℕ)
    (hk : k + 1 < n) :
    pathPotential Φ ⟨k + 1, hk⟩ =
      pathPotential Φ ⟨k, Nat.lt_of_succ_lt hk⟩ *
        Φ.gain ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ := by
  dsimp only [pathPotential, pathPotentialGo]
  have h1 : (⟨k % n, Nat.mod_lt _ (Nat.lt_trans (Nat.zero_lt_succ k) hk)⟩ : Fin n) =
      ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.ext (Nat.mod_eq_of_lt (Nat.lt_of_succ_lt hk))
  have h2 : (⟨(k + 1) % n, Nat.mod_lt _ (Nat.lt_trans (Nat.zero_lt_succ k) hk)⟩ : Fin n) =
      ⟨k + 1, hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
  rw [h1, h2]

private lemma norm_pathPotential {n : ℕ} (Φ : QuatUnitGainGraph (Fin n))
    (hgraph : Φ.graph = SimpleGraph.pathGraph n) (i : Fin n) :
    ‖pathPotential Φ i‖ = 1 := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => simp [pathPotential, pathPotentialGo]
  | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hadj : Φ.graph.Adj ⟨k, hk'⟩ ⟨k + 1, hk⟩ := by
        rw [hgraph, SimpleGraph.pathGraph_adj]
        left; rfl
      rw [pathPotential_succ, norm_mul, ih hk', Φ.gain_unit hadj, mul_one]

private lemma switch_pathPotential_eq_trivial {n : ℕ} (Φ : QuatUnitGainGraph (Fin n))
    (hgraph : Φ.graph = SimpleGraph.pathGraph n) :
    Φ.switch (pathPotential Φ) (norm_pathPotential Φ hgraph) =
      QuatUnitGainGraph.trivial (SimpleGraph.pathGraph n) := by
  classical
  refine QuatUnitGainGraph.ext ?_ (funext fun u ↦ funext fun v ↦ ?_)
  · simpa [QuatUnitGainGraph.switch_graph, QuatUnitGainGraph.trivial_graph] using hgraph
  · rw [QuatUnitGainGraph.switch_gain, QuatUnitGainGraph.trivial_gain]
    by_cases hadj : Φ.graph.Adj u v
    · have hadjP : (SimpleGraph.pathGraph n).Adj u v := hgraph ▸ hadj
      rw [SimpleGraph.pathGraph_adj] at hadjP
      have hgraphP : (SimpleGraph.pathGraph n).Adj u v := hgraph ▸ hadj
      simp only [hgraphP, ↓reduceIte]
      rcases hadjP with huv | hvu
      · have hv_lt : u.val + 1 < n := huv ▸ v.isLt
        have hv_eq : v = ⟨u.val + 1, hv_lt⟩ := Fin.ext huv.symm
        have hu_eq : (⟨u.val, Nat.lt_of_succ_lt hv_lt⟩ : Fin n) = u := Fin.ext rfl
        have hstep : pathPotential Φ v = pathPotential Φ u * Φ.gain u v := by
          rw [hv_eq, pathPotential_succ, hu_eq]
        have hpv : ‖pathPotential Φ v‖ = 1 := norm_pathPotential Φ hgraph v
        rw [← hstep, mul_star_eq_one_of_norm_eq_one hpv]
      · have hu_lt : v.val + 1 < n := hvu ▸ u.isLt
        have hu_eq : u = ⟨v.val + 1, hu_lt⟩ := Fin.ext hvu.symm
        have hv_eq : (⟨v.val, Nat.lt_of_succ_lt hu_lt⟩ : Fin n) = v := Fin.ext rfl
        have hstep : pathPotential Φ u = pathPotential Φ v * Φ.gain v u := by
          rw [hu_eq, pathPotential_succ, hv_eq]
        have hpv : ‖pathPotential Φ v‖ = 1 := norm_pathPotential Φ hgraph v
        calc
          pathPotential Φ u * Φ.gain u v * star (pathPotential Φ v)
              = (pathPotential Φ v * Φ.gain v u) * Φ.gain u v * star (pathPotential Φ v) := by
                rw [hstep]
          _ = pathPotential Φ v * (Φ.gain v u * Φ.gain u v) * star (pathPotential Φ v) := by
                simp only [mul_assoc]
          _ = pathPotential Φ v * 1 * star (pathPotential Φ v) := by
                rw [Φ.gain_symm_mul_gain hadj]
          _ = 1 := by rw [mul_one, mul_star_eq_one_of_norm_eq_one hpv]
    · have hnadjp : ¬ (SimpleGraph.pathGraph n).Adj u v := fun h ↦ hadj (hgraph ▸ h)
      simp only [hnadjp, ↓reduceIte, Φ.gain_nonadj hadj, mul_zero, zero_mul]

private lemma maxMatchingSize_pathGraph (n : ℕ) :
    (SimpleGraph.pathGraph n).maxMatchingSize = n / 2 := by
  classical
  cases n with
  | zero =>
      simpa using (SimpleGraph.pathGraph 0).two_mul_maxMatchingSize_le_card
  | succ m =>
      let Mset : Finset (Sym2 (Fin (m + 1))) :=
        (Finset.univ.filter fun k : Fin m ↦ Even k.val).image
          fun k ↦ s(Fin.castSucc k, k.succ)
      have hMset :
          (SimpleGraph.pathGraph (m + 1)).IsMatchingSet (Mset : Set (Sym2 (Fin (m + 1)))) := by
        refine ⟨?_, ?_⟩
        · intro e he
          simp only [Mset, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and] at he
          rcases he with ⟨k, _, rfl⟩
          rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]
          left; simp
        · intro e₁ he₁ e₂ he₂ hne
          simp only [Mset, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and] at he₁ he₂
          rcases he₁ with ⟨k₁, hk₁, rfl⟩
          rcases he₂ with ⟨k₂, hk₂, rfl⟩
          have hk_ne : k₁.val ≠ k₂.val := fun h ↦ hne (by rw [Fin.ext h])
          rw [Set.disjoint_left]
          intro v hv₁ hv₂
          rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with h | h <;>
            · have hval := congrArg Fin.val h
              simp only [Fin.val_castSucc, Fin.val_succ] at hval
              obtain ⟨t₁, ht₁⟩ := hk₁
              obtain ⟨t₂, ht₂⟩ := hk₂
              omega
      have hcard_M : Mset.card = (m + 1) / 2 := by
        rw [Finset.card_image_of_injective]
        · have hsub : (Finset.univ.filter fun k : Fin m ↦ Even k.val).card = (m + 1) / 2 := by
            clear Mset hMset
            induction m with
            | zero => simp
            | succ k ih =>
                have hsplit :
                    (Finset.univ.filter fun i : Fin (k + 1) ↦ Even i.val) =
                      (Finset.image Fin.castSucc
                        (Finset.univ.filter fun i : Fin k ↦ Even i.val)) ∪
                        (if Even k then {Fin.last k} else ∅) := by
                  ext i
                  induction i using Fin.lastCases with
                  | last =>
                      split_ifs with hev <;> simp [hev]
                  | cast j =>
                      split_ifs with hev <;>
                        simp [(Fin.castSucc_injective k).eq_iff,
                          Fin.ne_of_lt (Fin.castSucc_lt_last j)]
                rw [hsplit]
                have hdisj : Disjoint
                    (Finset.image Fin.castSucc
                      (Finset.univ.filter fun i : Fin k ↦ Even i.val))
                    (if Even k then {Fin.last k} else ∅) := by
                  split_ifs
                  · rw [Finset.disjoint_singleton_right]
                    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                      not_exists, not_and]
                    intro j _
                    exact Fin.ne_of_lt (Fin.castSucc_lt_last j)
                  · exact Finset.disjoint_empty_right _
                rw [Finset.card_union_of_disjoint hdisj,
                  Finset.card_image_of_injective _ (Fin.castSucc_injective k), ih]
                split_ifs with hev
                · rw [Finset.card_singleton]; obtain ⟨t, ht⟩ := hev; omega
                · rw [Finset.card_empty]; obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hev; omega
          exact hsub
        · intro k₁ k₂ h
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact Fin.castSucc_injective _ h1
          · have h1' := congrArg Fin.val h1
            have h2' := congrArg Fin.val h2
            simp only [Fin.val_castSucc, Fin.val_succ] at h1' h2'
            omega
      have hle := hMset.card_le_maxMatchingSize
      have hup := (SimpleGraph.pathGraph (m + 1)).two_mul_maxMatchingSize_le_card
      rw [Fintype.card_fin] at hup
      omega

/-- **Lemma 2.9 (`le:2.9`)**: Every quaternion unit gain path `P_n^φ` has row left rank `n - 1` if
`n` is odd and `n` if `n` is even. -/
theorem lemma_2_9 {V : Type*} [Fintype V] (Φ : QuatUnitGainGraph V) {n : ℕ}
    (hpath : Nonempty (Φ.graph ≃g SimpleGraph.pathGraph n)) :
    Φ.rowLeftRank = if Even n then n else n - 1 := by
  classical
  obtain ⟨e⟩ := hpath
  let Φ' : QuatUnitGainGraph (Fin n) := Φ.comap e.symm.toEquiv
  have hiso : Φ'.Iso Φ := Φ.comapIso e.symm.toEquiv
  have hgraph' : Φ'.graph = SimpleGraph.pathGraph n := by
    ext i j
    exact e.symm.map_adj_iff (v := i) (w := j)
  have hr : Φ.rowLeftRank = (QuatUnitGainGraph.trivial (SimpleGraph.pathGraph n)).rowLeftRank := by
    rw [← hiso.rowLeftRank_eq, ← QuatUnitGainGraph.rowLeftRank_switch Φ' (pathPotential Φ')
      (norm_pathPotential Φ' hgraph'), switch_pathPotential_eq_trivial Φ' hgraph']
  rw [hr, QuatUnitGainGraph.rowLeftRank_trivial_eq_rank]
  have htree : (SimpleGraph.pathGraph n).IsAcyclic := by
    cases n with
    | zero =>
        intro v c hc
        exact Fin.elim0 v
    | succ m =>
        exact ((SimpleGraph.isTree_pathGraph (n := m + 1)).mpr (Nat.succ_ne_zero m)).isAcyclic
  rw [htree.rank_adjMatrix_eq_two_mul_maxMatchingSize, maxMatchingSize_pathGraph]
  by_cases hn : Even n
  · obtain ⟨k, rfl⟩ := hn
    have h2k : Even (k + k) := ⟨k, rfl⟩
    simp only [h2k, ↓reduceIte]; omega
  · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hn
    subst hk
    simp only [show ¬ Even (2 * k + 1) by intro h; obtain ⟨t, ht⟩ := h; omega, ↓reduceIte]
    omega

private def cyclePotentialGo {n : ℕ} (Φ : QuatUnitGainGraph (Fin n)) (hn : 0 < n) : ℕ → ℍ
  | 0 => 1
  | j + 1 =>
      cyclePotentialGo Φ hn j *
        Φ.gain ⟨j % n, Nat.mod_lt _ hn⟩ ⟨(j + 1) % n, Nat.mod_lt _ hn⟩

private lemma cyclePotentialGo_zero {n : ℕ} (Φ : QuatUnitGainGraph (Fin n)) (hn : 0 < n) :
    cyclePotentialGo Φ hn 0 = 1 := rfl

private lemma cyclePotentialGo_succ {n : ℕ} (Φ : QuatUnitGainGraph (Fin n)) (hn : 0 < n)
    (j : ℕ) :
    cyclePotentialGo Φ hn (j + 1) =
      cyclePotentialGo Φ hn j *
        Φ.gain ⟨j % n, Nat.mod_lt _ hn⟩ ⟨(j + 1) % n, Nat.mod_lt _ hn⟩ := rfl

private def cyclePotential {n : ℕ} (Φ : QuatUnitGainGraph (Fin n)) (k : Fin n) : ℍ :=
  cyclePotentialGo Φ (Fin.pos k) k.val

private lemma walkGain_copy {V : Type*} (Φ : QuatUnitGainGraph V) {u v u' v' : V}
    (p : Φ.graph.Walk u v) (hu : u = u') (hv : v = v') :
    Φ.walkGain (p.copy hu hv) = Φ.walkGain p := by
  subst hu; subst hv; rfl

private lemma cycleGraph_adj_mod_succ {n : ℕ} (hm3 : 3 ≤ n) (k : ℕ) :
    (SimpleGraph.cycleGraph n).Adj ⟨k % n, Nat.mod_lt _ (by omega)⟩
      ⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
  let _ : NeZero n := ⟨by omega⟩
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hmod : (⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
      (⟨k % n, Nat.mod_lt _ (by omega)⟩ : Fin n) + 1 := Fin.ext <| by
    rw [Fin.val_add, h1]
    dsimp only
    rw [Nat.mod_add_mod]
  rw [hmod]
  exact TauCeti.cycleGraph_adj_add_one hm3 _

private def cycleStartWalk {n : ℕ} (Φ : QuatUnitGainGraph (Fin n))
    (hm3 : 3 ≤ n) (hgraph : Φ.graph = SimpleGraph.cycleGraph n) :
    ∀ k : ℕ, Φ.graph.Walk ⟨0, by omega⟩ ⟨k % n, Nat.mod_lt _ (by omega)⟩
  | 0 => .nil
  | k + 1 =>
      have hadj : Φ.graph.Adj ⟨k % n, Nat.mod_lt _ (by omega)⟩
          ⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
        rw [hgraph]; exact cycleGraph_adj_mod_succ hm3 k
      (cycleStartWalk Φ hm3 hgraph k).concat hadj

private lemma walkGain_concat {V : Type*} (Φ : QuatUnitGainGraph V) {u v w : V}
    (p : Φ.graph.Walk u v) (h : Φ.graph.Adj v w) :
    Φ.walkGain (p.concat h) = Φ.walkGain p * Φ.gain v w := by
  rw [SimpleGraph.Walk.concat_eq_append, Φ.walkGain_append]
  simp

private lemma cycleStartWalk_succ {n : ℕ} (Φ : QuatUnitGainGraph (Fin n))
    (hm3 : 3 ≤ n) (hgraph : Φ.graph = SimpleGraph.cycleGraph n) (k : ℕ) :
    cycleStartWalk Φ hm3 hgraph (k + 1) =
      (cycleStartWalk Φ hm3 hgraph k).concat
        (hgraph ▸ cycleGraph_adj_mod_succ hm3 k) := rfl

private lemma length_cycleStartWalk {n : ℕ} (Φ : QuatUnitGainGraph (Fin n))
    (hm3 : 3 ≤ n) (hgraph : Φ.graph = SimpleGraph.cycleGraph n) (k : ℕ) :
    (cycleStartWalk Φ hm3 hgraph k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [cycleStartWalk_succ, SimpleGraph.Walk.length_concat, ih]

private lemma walkGain_cycleStartWalk {n : ℕ} (Φ : QuatUnitGainGraph (Fin n))
    (hm3 : 3 ≤ n) (hgraph : Φ.graph = SimpleGraph.cycleGraph n) (k : ℕ) :
    Φ.walkGain (cycleStartWalk Φ hm3 hgraph k) = cyclePotentialGo Φ (by omega) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [cycleStartWalk_succ, walkGain_concat, ih, cyclePotentialGo_succ]

private lemma norm_cyclePotential {n : ℕ} (Φ : QuatUnitGainGraph (Fin n))
    (hm3 : 3 ≤ n) (hgraph : Φ.graph = SimpleGraph.cycleGraph n) (k : Fin n) :
    ‖cyclePotential Φ k‖ = 1 := by
  have hpos : 0 < n := by omega
  suffices h : ∀ j : ℕ, ‖cyclePotentialGo Φ hpos j‖ = 1 from h k.val
  intro j
  induction j with
  | zero => simp [cyclePotentialGo_zero]
  | succ j ih =>
      have hadj : Φ.graph.Adj ⟨j % n, Nat.mod_lt _ hpos⟩ ⟨(j + 1) % n, Nat.mod_lt _ hpos⟩ := by
        rw [hgraph]; exact cycleGraph_adj_mod_succ hm3 j
      rw [cyclePotentialGo_succ, norm_mul, ih, Φ.gain_unit hadj, mul_one]

/-- Canonical cycle adjacency matrix `C_n(q)` on `Fin n` with gain `q` on edge `(n - 1, 0)`
and `1` along `(i, i + 1)` for `i + 1 < n`. -/
private def canonicalCycleMatrix (n : ℕ) (q : ℍ) : Matrix (Fin n) (Fin n) ℍ :=
  Matrix.of fun i j ↦
    if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1
    else if i.val + 1 = n ∧ j.val = 0 then q
    else if j.val + 1 = n ∧ i.val = 0 then star q
    else 0

private lemma canonicalCycleMatrix_apply_step {n : ℕ} (q : ℍ) (i j : Fin n)
    (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    canonicalCycleMatrix n q i j = 1 := by
  dsimp only [canonicalCycleMatrix, Matrix.of_apply]
  simp only [h, ↓reduceIte]

private lemma canonicalCycleMatrix_apply_wrap {n : ℕ} (hn : 3 ≤ n) (q : ℍ) (i j : Fin n)
    (hi : i.val + 1 = n) (hj : j.val = 0) :
    canonicalCycleMatrix n q i j = q := by
  dsimp only [canonicalCycleMatrix, Matrix.of_apply]
  split_ifs with h1 h2
  · exfalso; omega
  · rfl
  · exfalso; exact h2 ⟨hi, hj⟩
  · exfalso; exact h2 ⟨hi, hj⟩

private lemma canonicalCycleMatrix_apply_rev_wrap {n : ℕ} (hn : 3 ≤ n) (q : ℍ) (i j : Fin n)
    (hj : j.val + 1 = n) (hi : i.val = 0) :
    canonicalCycleMatrix n q i j = star q := by
  dsimp only [canonicalCycleMatrix, Matrix.of_apply]
  split_ifs with h1 h2 h3
  · exfalso; omega
  · exfalso; omega
  · rfl
  · exfalso; exact h3 ⟨hj, hi⟩

private lemma canonicalCycleMatrix_apply_zero {n : ℕ} (q : ℍ) (i j : Fin n)
    (h1 : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val))
    (h2 : ¬ (i.val + 1 = n ∧ j.val = 0))
    (h3 : ¬ (j.val + 1 = n ∧ i.val = 0)) :
    canonicalCycleMatrix n q i j = 0 := by
  dsimp only [canonicalCycleMatrix, Matrix.of_apply]
  simp only [h1, h2, h3, ↓reduceIte]

private lemma cyclePotentialGo_pred_add_one {n : ℕ} (Φ : QuatUnitGainGraph (Fin n)) (hn : 0 < n)
    (k : ℕ) (hk : 1 ≤ k) :
    cyclePotentialGo Φ hn k =
      cyclePotentialGo Φ hn (k - 1) *
        Φ.gain ⟨(k - 1) % n, Nat.mod_lt _ hn⟩ ⟨k % n, Nat.mod_lt _ hn⟩ := by
  cases k with
  | zero => omega
  | succ m => rfl

private lemma switch_cyclePotential_adjMatrix {n : ℕ} (Φ : QuatUnitGainGraph (Fin n))
    (hm3 : 3 ≤ n) (hgraph : Φ.graph = SimpleGraph.cycleGraph n) :
    let d := cyclePotential Φ
    let hd := norm_cyclePotential Φ hm3 hgraph
    let hnn : (⟨n % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
      Fin.ext (by simp [Nat.mod_self])
    let c0 : Φ.graph.Walk ⟨0, by omega⟩ ⟨0, by omega⟩ :=
      (cycleStartWalk Φ hm3 hgraph n).copy rfl hnn
    (Φ.switch d hd).adjMatrix = canonicalCycleMatrix n (Φ.walkGain c0) := by
  dsimp only
  let _ : NeZero n := ⟨by omega⟩
  have h1val : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hnn : (⟨n % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
    Fin.ext (by simp [Nat.mod_self])
  have hc0 : Φ.walkGain ((cycleStartWalk Φ hm3 hgraph n).copy rfl hnn) =
      cyclePotentialGo Φ (by omega) (n - 1) *
        Φ.gain ⟨(n - 1) % n, Nat.mod_lt _ (by omega)⟩ ⟨n % n, Nat.mod_lt _ (by omega)⟩ := by
    rw [walkGain_copy, walkGain_cycleStartWalk]
    exact cyclePotentialGo_pred_add_one Φ (by omega) n (by omega)
  refine Matrix.ext fun i j ↦ ?_
  by_cases hadj : Φ.graph.Adj i j
  · have hadjC : (SimpleGraph.cycleGraph n).Adj i j := hgraph ▸ hadj
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadjC with rfl | rfl
    · by_cases hi_last : i.val + 1 = n
      · have hi1 : (i + 1).val = 0 := by rw [Fin.val_add, h1val, hi_last, Nat.mod_self]
        have hi_eq : i.val = n - 1 := by omega
        have hi_fin : i = ⟨(n - 1) % n, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by dsimp; rw [hi_eq, Nat.mod_eq_of_lt (by omega)])
        have hi1_fin : i + 1 = ⟨n % n, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by dsimp; rw [hi1, Nat.mod_self])
        have hstep : cyclePotential Φ i = cyclePotentialGo Φ (by omega) (n - 1) := by
          change cyclePotentialGo Φ (Fin.pos i) i.val = _; rw [hi_eq]
        have hi1_1 : cyclePotential Φ (i + 1) = 1 := by
          change cyclePotentialGo Φ (Fin.pos (i + 1)) (i + 1).val = 1
          rw [hi1, cyclePotentialGo_zero]
        rw [QuatUnitGainGraph.adjMatrix_apply,
          canonicalCycleMatrix_apply_wrap hm3 _ i (i + 1) hi_last hi1,
          QuatUnitGainGraph.switch_gain]
        rw [hi1_1, star_one, mul_one, hc0, hstep]
        exact congrArg (cyclePotentialGo Φ (by omega) (n - 1) * ·)
          (congrArg₂ Φ.gain hi_fin hi1_fin)
      · have hi1 : (i + 1).val = i.val + 1 := by
          rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
        have hstep : cyclePotential Φ (i + 1) = cyclePotential Φ i * Φ.gain i (i + 1) := by
          change cyclePotentialGo Φ (Fin.pos (i + 1)) (i + 1).val =
            cyclePotentialGo Φ (Fin.pos i) i.val * Φ.gain i (i + 1)
          rw [hi1, cyclePotentialGo_succ]
          have h1 : (⟨i.val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i :=
            Fin.ext (Nat.mod_eq_of_lt i.isLt)
          have h2 : (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i + 1 :=
            Fin.ext (by dsimp; rw [← hi1, Nat.mod_eq_of_lt (by omega)])
          rw [h1, h2]
        rw [QuatUnitGainGraph.adjMatrix_apply,
          canonicalCycleMatrix_apply_step _ i (i + 1) (Or.inl hi1.symm),
          QuatUnitGainGraph.switch_gain]
        rw [← hstep, mul_star_eq_one_of_norm_eq_one (norm_cyclePotential Φ hm3 hgraph (i + 1))]
    · by_cases hj_last : j.val + 1 = n
      · have hj1 : (j + 1).val = 0 := by rw [Fin.val_add, h1val, hj_last, Nat.mod_self]
        have hj_eq : j.val = n - 1 := by omega
        have hj_fin : j = ⟨(n - 1) % n, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by dsimp; rw [hj_eq, Nat.mod_eq_of_lt (by omega)])
        have hj1_fin : j + 1 = ⟨n % n, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by dsimp; rw [hj1, Nat.mod_self])
        have hstep : cyclePotential Φ j = cyclePotentialGo Φ (by omega) (n - 1) := by
          change cyclePotentialGo Φ (Fin.pos j) j.val = _; rw [hj_eq]
        have hj1_1 : cyclePotential Φ (j + 1) = 1 := by
          change cyclePotentialGo Φ (Fin.pos (j + 1)) (j + 1).val = 1
          rw [hj1, cyclePotentialGo_zero]
        rw [QuatUnitGainGraph.adjMatrix_apply,
          canonicalCycleMatrix_apply_rev_wrap hm3 _ (j + 1) j hj_last hj1,
          QuatUnitGainGraph.switch_gain]
        rw [Φ.gain_symm hadj.symm, hj1_1, one_mul, hc0, star_mul, hstep]
        exact congrArg (· * star (cyclePotentialGo Φ (by omega) (n - 1)))
          (congrArg star (congrArg₂ Φ.gain hj_fin hj1_fin))
      · have hj1 : (j + 1).val = j.val + 1 := by
          rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
        have hstep : cyclePotential Φ (j + 1) = cyclePotential Φ j * Φ.gain j (j + 1) := by
          change cyclePotentialGo Φ (Fin.pos (j + 1)) (j + 1).val =
            cyclePotentialGo Φ (Fin.pos j) j.val * Φ.gain j (j + 1)
          rw [hj1, cyclePotentialGo_succ]
          have h1 : (⟨j.val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = j :=
            Fin.ext (Nat.mod_eq_of_lt j.isLt)
          have h2 : (⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = j + 1 :=
            Fin.ext (by dsimp; rw [← hj1, Nat.mod_eq_of_lt (by omega)])
          rw [h1, h2]
        rw [QuatUnitGainGraph.adjMatrix_apply,
          canonicalCycleMatrix_apply_step _ (j + 1) j (Or.inr hj1.symm),
          QuatUnitGainGraph.switch_gain]
        have hpj1 : ‖cyclePotential Φ (j + 1)‖ = 1 := norm_cyclePotential Φ hm3 hgraph (j + 1)
        calc
          cyclePotential Φ (j + 1) * Φ.gain (j + 1) j * star (cyclePotential Φ j)
              = (cyclePotential Φ j * Φ.gain j (j + 1)) * Φ.gain (j + 1) j *
                  star (cyclePotential Φ j) := by rw [hstep]
          _ = cyclePotential Φ j * (Φ.gain j (j + 1) * Φ.gain (j + 1) j) *
                star (cyclePotential Φ j) := by simp only [mul_assoc]
          _ = cyclePotential Φ j * 1 * star (cyclePotential Φ j) := by
                rw [Φ.gain_mul_gain_symm hadj.symm]
          _ = 1 := by
                have hpj : ‖cyclePotential Φ j‖ = 1 := norm_cyclePotential Φ hm3 hgraph j
                rw [mul_one, mul_star_eq_one_of_norm_eq_one hpj]
  · have hnadjC : ¬ (SimpleGraph.cycleGraph n).Adj i j := fun h ↦ hadj (hgraph ▸ h)
    have h1 : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
      rintro (h | h)
      · exact hnadjC (by
          have hij : j = i + 1 := Fin.ext (by
            rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega), h])
          rw [hij]; exact TauCeti.cycleGraph_adj_add_one hm3 i)
      · exact hnadjC (by
          have hji : i = j + 1 := Fin.ext (by
            rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega), h])
          rw [hji]; exact (TauCeti.cycleGraph_adj_add_one hm3 j).symm)
    have h2 : ¬ (i.val + 1 = n ∧ j.val = 0) := by
      rintro ⟨hi, hj⟩
      exact hnadjC (by
        have hji : j = i + 1 := Fin.ext (by
          rw [hj, Fin.val_add, h1val, hi, Nat.mod_self])
        rw [hji]; exact TauCeti.cycleGraph_adj_add_one hm3 i)
    have h3 : ¬ (j.val + 1 = n ∧ i.val = 0) := by
      rintro ⟨hj, hi⟩
      exact hnadjC (by
        have hij : i = j + 1 := Fin.ext (by
          rw [hi, Fin.val_add, h1val, hj, Nat.mod_self])
        rw [hij]; exact (TauCeti.cycleGraph_adj_add_one hm3 j).symm)
    rw [QuatUnitGainGraph.adjMatrix_apply,
      canonicalCycleMatrix_apply_zero _ i j h1 h2 h3,
      QuatUnitGainGraph.switch_gain]
    rw [Φ.gain_nonadj hadj, mul_zero, zero_mul]

private lemma canonicalCycle_mulVec_apply_zero {n : ℕ} (hn : 3 ≤ n) (q : ℍ)
    (x : Fin n → ℍ) :
    (canonicalCycleMatrix n q *ᵥ x) ⟨0, by omega⟩ =
      x ⟨1, by omega⟩ + star q * x ⟨n - 1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  have h01 : (⟨1, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have h0n : (⟨n - 1, by omega⟩ : Fin n) ∈
      (Finset.univ : Finset (Fin n)).erase ⟨1, by omega⟩ := by
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro h
    have hval := congrArg Fin.val h
    dsimp only at hval
    omega
  rw [← Finset.add_sum_erase _ _ h01, ← Finset.add_sum_erase _ _ h0n]
  have hsum : ∑ i ∈ ((Finset.univ : Finset (Fin n)).erase ⟨1, by omega⟩).erase ⟨n - 1, by omega⟩,
      canonicalCycleMatrix n q ⟨0, by omega⟩ i * x i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hi
    rcases hi with ⟨hin, hi1, _⟩
    have hi_n1 : i.val ≠ n - 1 := fun h ↦ hin (Fin.ext h)
    have hi_1 : i.val ≠ 1 := fun h ↦ hi1 (Fin.ext h)
    have h0entry : canonicalCycleMatrix n q ⟨0, by omega⟩ i = 0 :=
      canonicalCycleMatrix_apply_zero q ⟨0, by omega⟩ i (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega)
    rw [h0entry, zero_mul]
  have ht1 : canonicalCycleMatrix n q ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 :=
    canonicalCycleMatrix_apply_step q ⟨0, by omega⟩ ⟨1, by omega⟩ (Or.inl rfl)
  have ht2 : canonicalCycleMatrix n q ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = star q :=
    canonicalCycleMatrix_apply_rev_wrap hn q ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (by dsimp; omega) rfl
  rw [ht1, ht2, one_mul, hsum, add_zero]

private lemma canonicalCycle_mulVec_apply_last {n : ℕ} (hn : 3 ≤ n) (q : ℍ)
    (x : Fin n → ℍ) :
    (canonicalCycleMatrix n q *ᵥ x) ⟨n - 1, by omega⟩ =
      q * x ⟨0, by omega⟩ + x ⟨n - 2, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  have hn0 : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have hn2 : (⟨n - 2, by omega⟩ : Fin n) ∈
      (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩ := by
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro h
    have hval := congrArg Fin.val h
    dsimp only at hval
    omega
  rw [← Finset.add_sum_erase _ _ hn0, ← Finset.add_sum_erase _ _ hn2]
  have hsum : ∑ i ∈ ((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).erase ⟨n - 2, by omega⟩,
      canonicalCycleMatrix n q ⟨n - 1, by omega⟩ i * x i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hi
    rcases hi with ⟨hin2, hi0, _⟩
    have hi_n2 : i.val ≠ n - 2 := fun h ↦ hin2 (Fin.ext h)
    have hi_0 : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
    have hi_lt : i.val < n := i.isLt
    have h0entry : canonicalCycleMatrix n q ⟨n - 1, by omega⟩ i = 0 :=
      canonicalCycleMatrix_apply_zero q ⟨n - 1, by omega⟩ i (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega)
    rw [h0entry, zero_mul]
  have ht0 : canonicalCycleMatrix n q ⟨n - 1, by omega⟩ ⟨0, by omega⟩ = q :=
    canonicalCycleMatrix_apply_wrap hn q ⟨n - 1, by omega⟩ ⟨0, by omega⟩ (by dsimp; omega) rfl
  have ht2 : canonicalCycleMatrix n q ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ = 1 :=
    canonicalCycleMatrix_apply_step q ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ (Or.inr (by dsimp; omega))
  rw [ht0, ht2, one_mul, hsum, add_zero]

private lemma canonicalCycle_mulVec_apply_interior {n : ℕ} (_hn : 3 ≤ n) (q : ℍ)
    (x : Fin n → ℍ) {k : ℕ} (hk0 : 0 < k) (hkn : k + 1 < n) :
    (canonicalCycleMatrix n q *ᵥ x) ⟨k, by omega⟩ =
      x ⟨k - 1, by omega⟩ + x ⟨k + 1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  have hkm : (⟨k - 1, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have hkp : (⟨k + 1, by omega⟩ : Fin n) ∈
      (Finset.univ : Finset (Fin n)).erase ⟨k - 1, by omega⟩ := by
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro h
    have hval := congrArg Fin.val h
    dsimp only at hval
    omega
  rw [← Finset.add_sum_erase _ _ hkm, ← Finset.add_sum_erase _ _ hkp]
  have hsum : ∑ i ∈
      ((Finset.univ : Finset (Fin n)).erase ⟨k - 1, by omega⟩).erase ⟨k + 1, by omega⟩,
      canonicalCycleMatrix n q ⟨k, by omega⟩ i * x i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hi
    rcases hi with ⟨hip, him, _⟩
    have hi_p : i.val ≠ k + 1 := fun h ↦ hip (Fin.ext h)
    have hi_m : i.val ≠ k - 1 := fun h ↦ him (Fin.ext h)
    have hi_lt : i.val < n := i.isLt
    have h0entry : canonicalCycleMatrix n q ⟨k, by omega⟩ i = 0 :=
      canonicalCycleMatrix_apply_zero q ⟨k, by omega⟩ i (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega)
    rw [h0entry, zero_mul]
  have htm : canonicalCycleMatrix n q ⟨k, by omega⟩ ⟨k - 1, by omega⟩ = 1 :=
    canonicalCycleMatrix_apply_step q ⟨k, by omega⟩ ⟨k - 1, by omega⟩ (Or.inr (by dsimp; omega))
  have htp : canonicalCycleMatrix n q ⟨k, by omega⟩ ⟨k + 1, by omega⟩ = 1 :=
    canonicalCycleMatrix_apply_step q ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (Or.inl rfl)
  rw [htm, htp, one_mul, one_mul, hsum, add_zero]

private lemma coe_pow_neg_one_smul (a : ℝ) (x : ℍ) : (a : ℍ) * x = a • x :=
  Quaternion.coe_mul_eq_smul a x

private lemma canonicalCycle_ker_mulVec_iff {n : ℕ} (hn : 3 ≤ n) (q : ℍ) (x : Fin n → ℍ) :
    canonicalCycleMatrix n q *ᵥ x = 0 ↔
      (∀ k : Fin n,
        (Even k.val → x k = ((-1 : ℝ) ^ (k.val / 2) : ℝ) • x ⟨0, by omega⟩) ∧
        (Odd k.val → x k = ((-1 : ℝ) ^ ((k.val - 1) / 2) : ℝ) • x ⟨1, by omega⟩)) ∧
      (x ⟨1, by omega⟩ + star q * x ⟨n - 1, by omega⟩ = 0) ∧
      (q * x ⟨0, by omega⟩ + x ⟨n - 2, by omega⟩ = 0) := by
  constructor
  · intro hAx
    have h0 : x ⟨1, by omega⟩ + star q * x ⟨n - 1, by omega⟩ = 0 := by
      rw [← canonicalCycle_mulVec_apply_zero hn q x, hAx]; rfl
    have hn1 : q * x ⟨0, by omega⟩ + x ⟨n - 2, by omega⟩ = 0 := by
      rw [← canonicalCycle_mulVec_apply_last hn q x, hAx]; rfl
    refine ⟨?_, h0, hn1⟩
    intro k
    rcases k with ⟨kv, hkv⟩
    induction kv using Nat.strong_induction_on with | _ kv ih =>
    rcases Nat.lt_trichotomy kv 1 with hk0 | hk1 | hk2
    · have : kv = 0 := by omega
      subst this
      exact ⟨fun _ ↦ by simp, fun hodd ↦ (Nat.not_even_iff_odd.mpr hodd Even.zero).elim⟩
    · subst hk1
      exact ⟨fun hev ↦ (Nat.not_even_iff_odd.mpr odd_one hev).elim, fun _ ↦ by simp⟩
    · have hk_ge2 : 2 ≤ kv := by omega
      have hpos : 0 < kv - 1 := by omega
      have hlt : (kv - 1) + 1 < n := by omega
      have hint : x ⟨(kv - 1) - 1, by omega⟩ + x ⟨(kv - 1) + 1, by omega⟩ = 0 := by
        rw [← canonicalCycle_mulVec_apply_interior hn q x hpos hlt, hAx]; rfl
      have hstep : x ⟨kv, hkv⟩ = - x ⟨kv - 2, by omega⟩ := by
        have heq1 : (⟨(kv - 1) + 1, by omega⟩ : Fin n) = ⟨kv, hkv⟩ :=
          Fin.ext (by dsimp only; omega)
        have heq2 : (⟨(kv - 1) - 1, by omega⟩ : Fin n) = ⟨kv - 2, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [heq1, heq2] at hint
        exact eq_neg_of_add_eq_zero_right hint
      have ih2 := ih (kv - 2) (by omega) (by omega)
      constructor
      · intro hev
        rcases hev with ⟨t, rfl⟩
        have hev2 : Even (t + t - 2) := ⟨t - 1, by omega⟩
        rw [hstep, ih2.1 hev2]
        have hdiv : (t + t) / 2 = (t + t - 2) / 2 + 1 := by omega
        rw [hdiv, pow_succ', neg_one_mul, neg_smul]
      · intro hodd
        rcases hodd with ⟨t, rfl⟩
        have hodd2 : Odd (2 * t + 1 - 2) := ⟨t - 1, by omega⟩
        rw [hstep, ih2.2 hodd2]
        have hdiv : (2 * t + 1 - 1) / 2 = (2 * t + 1 - 2 - 1) / 2 + 1 := by omega
        rw [hdiv, pow_succ', neg_one_mul, neg_smul]
  · rintro ⟨hk, h0, hn1⟩
    refine funext fun i ↦ ?_
    rw [Pi.zero_apply]
    rcases i with ⟨iv, hiv⟩
    by_cases hi0 : iv = 0
    · subst hi0; rw [canonicalCycle_mulVec_apply_zero hn q x, h0]
    · by_cases hin : iv = n - 1
      · subst hin; rw [canonicalCycle_mulVec_apply_last hn q x, hn1]
      · have hpos : 0 < iv := by omega
        have hlt : iv + 1 < n := by omega
        rw [canonicalCycle_mulVec_apply_interior hn q x hpos hlt]
        rcases Nat.even_or_odd (iv - 1) with hev | hodd
        · have hevp : Even (iv + 1) := by obtain ⟨t, ht⟩ := hev; exact ⟨t + 1, by omega⟩
          rw [(hk ⟨iv - 1, by omega⟩).1 hev, (hk ⟨iv + 1, by omega⟩).1 hevp]
          have hdiv : (iv + 1) / 2 = (iv - 1) / 2 + 1 := by omega
          rw [hdiv, pow_succ', neg_one_mul, neg_smul, add_neg_cancel]
        · obtain ⟨t, ht⟩ := hodd
          have hodd' : Odd (iv - 1) := ⟨t, ht⟩
          have hoddp : Odd (iv + 1) := ⟨t + 1, by omega⟩
          rw [(hk ⟨iv - 1, by omega⟩).2 hodd', (hk ⟨iv + 1, by omega⟩).2 hoddp]
          have hdiv : (iv + 1 - 1) / 2 = (iv - 1 - 1) / 2 + 1 := by omega
          rw [hdiv, pow_succ', neg_one_mul, neg_smul, add_neg_cancel]

private lemma finrank_pi_quaternion_op (k : ℕ) :
    Module.finrank ℍᵐᵒᵖ (Fin k → ℍ) = k := by
  let e : (Fin k → ℍ) ≃ₗ[ℍᵐᵒᵖ] (Fin k → ℍᵐᵒᵖ) :=
    { toFun := fun x i ↦ MulOpposite.op (x i)
      invFun := fun x i ↦ MulOpposite.unop (x i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c x ↦ funext fun i ↦ by
        change MulOpposite.op (x i * MulOpposite.unop c) = c * MulOpposite.op (x i)
        rw [MulOpposite.op_mul, MulOpposite.op_unop] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

private lemma ker_finrank_canonicalCycle {n : ℕ} (hn : 3 ≤ n) {q : ℍ} (hq : ‖q‖ = 1) :
    Module.finrank ℍᵐᵒᵖ (LinearMap.ker (canonicalCycleMatrix n q).rightMulVecLin) =
      match QuatUnitGainGraph.cycleTypeOfGain n q with
      | .type1 => 2
      | .type2 => 0
      | .type3 => 0
      | .type4 => 1 := by
  classical
  let K := LinearMap.ker (canonicalCycleMatrix n q).rightMulVecLin
  have hstar_q : star q * q = 1 := star_mul_eq_one_of_norm_eq_one hq
  have hq_star : q * star q = 1 := mul_star_eq_one_of_norm_eq_one hq
  by_cases hev : Even n
  · have hn2_even : Even (n - 2) := by obtain ⟨t, rfl⟩ := hev; exact ⟨t - 1, by omega⟩
    have hn1_odd : Odd (n - 1) := by obtain ⟨t, rfl⟩ := hev; exact ⟨t - 1, by omega⟩
    have hdiv1 : ((n - 1) - 1) / 2 = n / 2 - 1 := by omega
    have hdiv2 : (n - 2) / 2 = n / 2 - 1 := by omega
    have hn2_pos : 1 ≤ n / 2 := by obtain ⟨t, ht⟩ := hev; omega
    let s : ℝ := (-1 : ℝ) ^ (n / 2)
    have hs_sq : s * (-1 : ℝ) = (-1 : ℝ) ^ (n / 2 - 1) := by
      have : (-1 : ℝ) ^ (n / 2) = (-1 : ℝ) ^ (n / 2 - 1) * (-1 : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hn2_pos]
      dsimp [s]; rw [this, mul_assoc]; norm_num
    have hker_iff : ∀ x : Fin n → ℍ,
        x ∈ K ↔
          (∀ k : Fin n,
            (Even k.val → x k = ((-1 : ℝ) ^ (k.val / 2) : ℝ) • x ⟨0, by omega⟩) ∧
            (Odd k.val → x k = ((-1 : ℝ) ^ ((k.val - 1) / 2) : ℝ) • x ⟨1, by omega⟩)) ∧
          (q - (s : ℍ)) * x ⟨0, by omega⟩ = 0 ∧
          (q - (s : ℍ)) * x ⟨1, by omega⟩ = 0 := by
      intro x
      change canonicalCycleMatrix n q *ᵥ x = 0 ↔ _
      rw [canonicalCycle_ker_mulVec_iff hn q x]
      refine and_congr_right fun hk ↦ ?_
      have hx_n1 : x ⟨n - 1, by omega⟩ = (-s) • x ⟨1, by omega⟩ := by
        rw [(hk ⟨n - 1, by omega⟩).2 hn1_odd, hdiv1, ← hs_sq]
        have : (-1 : ℝ) ^ (n / 2) * (-1 : ℝ) = -s := by simp [s]
        rw [this]
      have hx_n2 : x ⟨n - 2, by omega⟩ = (-s) • x ⟨0, by omega⟩ := by
        rw [(hk ⟨n - 2, by omega⟩).1 hn2_even, hdiv2, ← hs_sq]
        have : (-1 : ℝ) ^ (n / 2) * (-1 : ℝ) = -s := by simp [s]
        rw [this]
      have eq1 : (x ⟨1, by omega⟩ + star q * x ⟨n - 1, by omega⟩ = 0) ↔
          (q - (s : ℍ)) * x ⟨1, by omega⟩ = 0 := by
        rw [hx_n1, ← coe_pow_neg_one_smul (-s) (x ⟨1, by omega⟩)]
        have hmul : q * (x ⟨1, by omega⟩ + star q * (↑(-s) * x ⟨1, by omega⟩)) =
            (q - (s : ℍ)) * x ⟨1, by omega⟩ := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, hq_star, one_mul, Quaternion.coe_neg,
            neg_mul, ← sub_eq_add_neg, ← sub_mul]
        constructor
        · intro h; rw [← hmul, h, mul_zero]
        · intro h
          have h' : q * (x ⟨1, by omega⟩ + star q * (↑(-s) * x ⟨1, by omega⟩)) = 0 := by
            rw [hmul, h]
          exact (mul_eq_zero.mp h').resolve_left (ne_zero_of_norm_eq_one hq)
      have eq2 : (q * x ⟨0, by omega⟩ + x ⟨n - 2, by omega⟩ = 0) ↔
          (q - (s : ℍ)) * x ⟨0, by omega⟩ = 0 := by
        rw [hx_n2, ← coe_pow_neg_one_smul (-s) (x ⟨0, by omega⟩), Quaternion.coe_neg,
          neg_mul, ← sub_eq_add_neg, ← sub_mul]
      tauto
    by_cases htype : q = (s : ℍ)
    · have htype' : QuatUnitGainGraph.cycleTypeOfGain n q = .type1 := by
        rw [QuatUnitGainGraph.cycleTypeOfGain_even hev]
        split_ifs with h
        · rfl
        · exact absurd htype h
      rw [htype']
      dsimp only
      let ev : K →ₗ[ℍᵐᵒᵖ] (Fin 2 → ℍ) :=
        { toFun := fun x i ↦ if i = 0 then x.1 ⟨0, by omega⟩ else x.1 ⟨1, by omega⟩
          map_add' := fun x y ↦ funext fun i ↦ by fin_cases i <;> rfl
          map_smul' := fun c x ↦ funext fun i ↦ by fin_cases i <;> rfl }
      let mkK : (Fin 2 → ℍ) → K := fun ab ↦
        ⟨fun k ↦ if Even k.val then ((-1 : ℝ) ^ (k.val / 2) : ℝ) • ab 0
            else ((-1 : ℝ) ^ ((k.val - 1) / 2) : ℝ) • ab 1, by
          rw [hker_iff]
          refine ⟨fun k ↦ ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩, ?_, ?_⟩
          · simp [hk]
          · simp [Nat.not_even_iff_odd.mpr hk]
          · simp [htype]
          · simp [htype]⟩
      have hev_bij : Function.Bijective ev := by
        refine ⟨fun x y hxy ↦ Subtype.ext (funext fun k ↦ ?_), fun ab ↦ ⟨mkK ab, ?_⟩⟩
        · have hx := (hker_iff x.1).mp x.2
          have hy := (hker_iff y.1).mp y.2
          have h0 : x.1 ⟨0, by omega⟩ = y.1 ⟨0, by omega⟩ := congrFun hxy 0
          have h1 : x.1 ⟨1, by omega⟩ = y.1 ⟨1, by omega⟩ := congrFun hxy 1
          rcases Nat.even_or_odd k.val with hk | hk
          · rw [(hx.1 k).1 hk, (hy.1 k).1 hk, h0]
          · rw [(hx.1 k).2 hk, (hy.1 k).2 hk, h1]
        · refine funext fun i ↦ ?_
          fin_cases i
          · simp [ev, mkK]
          · simp [ev, mkK, show ¬ Even (1 : ℕ) from Nat.not_even_iff_odd.mpr odd_one]
      let eLin : K ≃ₗ[ℍᵐᵒᵖ] (Fin 2 → ℍ) := LinearEquiv.ofBijective ev hev_bij
      rw [eLin.finrank_eq, finrank_pi_quaternion_op]
    · have htype' : QuatUnitGainGraph.cycleTypeOfGain n q = .type2 := by
        rw [QuatUnitGainGraph.cycleTypeOfGain_even hev]
        split_ifs with h
        · exact absurd h htype
        · rfl
      rw [htype']
      dsimp only
      have hne0 : q - (s : ℍ) ≠ 0 := sub_ne_zero.mpr htype
      have hbot : K = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x hx
        obtain ⟨hk, hx0, hx1⟩ := (hker_iff x).mp hx
        have h0 : x ⟨0, by omega⟩ = 0 := (mul_eq_zero.mp hx0).resolve_left hne0
        have h1 : x ⟨1, by omega⟩ = 0 := (mul_eq_zero.mp hx1).resolve_left hne0
        refine funext fun k ↦ ?_
        rcases Nat.even_or_odd k.val with hke | hko
        · rw [(hk k).1 hke, h0, smul_zero]; rfl
        · rw [(hk k).2 hko, h1, smul_zero]; rfl
      change Module.finrank ℍᵐᵒᵖ K = 0
      rw [hbot, finrank_bot]
  · obtain ⟨t, rfl⟩ : ∃ t, n = 2 * t + 1 := Nat.not_even_iff_odd.mp hev
    have hn1_even : Even ((2 * t + 1) - 1) := ⟨t, by omega⟩
    have hn2_odd : Odd ((2 * t + 1) - 2) := ⟨t - 1, by omega⟩
    have hdiv1 : ((2 * t + 1) - 1) / 2 = t := by omega
    have hdiv2 : (((2 * t + 1) - 2) - 1) / 2 = t - 1 := by omega
    have ht1 : 1 ≤ t := by omega
    let s : ℝ := (-1 : ℝ) ^ t
    have hs_sq : (-1 : ℝ) ^ (t - 1) = -s := by
      have : (-1 : ℝ) ^ t = (-1 : ℝ) ^ (t - 1) * (-1 : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel ht1]
      dsimp [s]; linarith
    have hker_iff : ∀ x : Fin (2 * t + 1) → ℍ,
        x ∈ K ↔
          (∀ k : Fin (2 * t + 1),
            (Even k.val → x k = ((-1 : ℝ) ^ (k.val / 2) : ℝ) • x ⟨0, by omega⟩) ∧
            (Odd k.val → x k = ((-1 : ℝ) ^ ((k.val - 1) / 2) : ℝ) • x ⟨1, by omega⟩)) ∧
          (x ⟨1, by omega⟩ = -((s : ℍ) * star q * x ⟨0, by omega⟩)) ∧
          (((2 * q.re : ℝ) : ℍ) * x ⟨0, by omega⟩ = 0) := by
      intro x
      change canonicalCycleMatrix (2 * t + 1) q *ᵥ x = 0 ↔ _
      rw [canonicalCycle_ker_mulVec_iff hn q x]
      refine and_congr_right fun hk ↦ ?_
      have hx_n1 : x ⟨(2 * t + 1) - 1, by omega⟩ = s • x ⟨0, by omega⟩ := by
        rw [(hk ⟨(2 * t + 1) - 1, by omega⟩).1 hn1_even, hdiv1]
      have hx_n2 : x ⟨(2 * t + 1) - 2, by omega⟩ = (-s) • x ⟨1, by omega⟩ := by
        rw [(hk ⟨(2 * t + 1) - 2, by omega⟩).2 hn2_odd, hdiv2, hs_sq]
      rw [hx_n1, hx_n2, ← coe_pow_neg_one_smul s, ← coe_pow_neg_one_smul (-s)]
      have hcomm_s : ∀ y : ℍ, (s : ℍ) * y = y * (s : ℍ) := fun y ↦ Quaternion.coe_commutes s y
      have hs2 : (s : ℍ) * (s : ℍ) = 1 := by
        rw [← Quaternion.coe_mul]
        have hs1 : s * s = 1 := by
          dsimp [s]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
        rw [hs1, Quaternion.coe_one]
      have hq_add_star : q + star q = ((2 * q.re : ℝ) : ℍ) := Quaternion.self_add_star' q
      have h0_iff :
          (x ⟨1, by omega⟩ + star q * ((s : ℍ) * x ⟨0, by omega⟩) = 0) ↔
            (x ⟨1, by omega⟩ = -((s : ℍ) * star q * x ⟨0, by omega⟩)) := by
        rw [← mul_assoc, hcomm_s (star q), mul_assoc]
        constructor
        · intro h; exact eq_neg_of_add_eq_zero_left h
        · intro h; rw [h, neg_add_cancel]
      rw [h0_iff]
      refine and_congr_right fun hx1 ↦ ?_
      have hn1_eq : q * x ⟨0, by omega⟩ + (↑(-s) : ℍ) * x ⟨1, by omega⟩ =
          ((2 * q.re : ℝ) : ℍ) * x ⟨0, by omega⟩ := by
        rw [hx1, Quaternion.coe_neg, neg_mul, mul_neg, neg_neg, ← mul_assoc, ← mul_assoc, hs2,
          one_mul, ← add_mul, hq_add_star]
      rw [hn1_eq]
    have hs_ne0 : s ≠ 0 := pow_ne_zero t (by norm_num)
    have hre_iff : (((( (-1 : ℝ) ^ (((2 * t + 1) - 1) / 2) : ℝ) : ℍ) * q).re ≠ 0) ↔ q.re ≠ 0 := by
      have hpow' : ((2 * t + 1) - 1) / 2 = t := by omega
      rw [hpow']
      change ((s : ℍ) * q).re ≠ 0 ↔ q.re ≠ 0
      rw [Quaternion.coe_mul_eq_smul, Quaternion.re_smul, smul_eq_mul, mul_ne_zero_iff]
      simp [hs_ne0]
    by_cases hre : q.re ≠ 0
    · have htype : QuatUnitGainGraph.cycleTypeOfGain (2 * t + 1) q = .type3 := by
        rw [QuatUnitGainGraph.cycleTypeOfGain_odd hev]
        split_ifs with h
        · rfl
        · exact absurd (hre_iff.mpr hre) h
      rw [htype]
      dsimp only
      have hcoef : ((2 * q.re : ℝ) : ℍ) ≠ 0 := fun hc ↦ by
        have h' := congrArg QuaternionAlgebra.re hc
        simp only [Quaternion.re_coe, Quaternion.re_zero] at h'
        exact hre (by linarith)
      have hbot : K = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x hx
        obtain ⟨hk, hx1, hx0⟩ := (hker_iff x).mp hx
        have h0 : x ⟨0, by omega⟩ = 0 := (mul_eq_zero.mp hx0).resolve_left hcoef
        have h1 : x ⟨1, by omega⟩ = 0 := by rw [hx1, h0, mul_zero, neg_zero]
        refine funext fun k ↦ ?_
        rcases Nat.even_or_odd k.val with hke | hko
        · rw [(hk k).1 hke, h0, smul_zero]; rfl
        · rw [(hk k).2 hko, h1, smul_zero]; rfl
      change Module.finrank ℍᵐᵒᵖ K = 0
      rw [hbot, finrank_bot]
    · push Not at hre
      have htype : QuatUnitGainGraph.cycleTypeOfGain (2 * t + 1) q = .type4 := by
        have hre' : ¬ ((((-1 : ℝ) ^ (((2 * t + 1) - 1) / 2) : ℝ) : ℍ) * q).re ≠ 0 := by
          rw [hre_iff]; exact not_not.mpr hre
        rw [QuatUnitGainGraph.cycleTypeOfGain_odd hev]
        simp only [hre', ↓reduceIte]
      rw [htype]
      dsimp only
      let ev : K →ₗ[ℍᵐᵒᵖ] (Fin 1 → ℍ) :=
        { toFun := fun x _ ↦ x.1 ⟨0, by omega⟩
          map_add' := fun x y ↦ rfl
          map_smul' := fun c x ↦ rfl }
      let mkK : (Fin 1 → ℍ) → K := fun a ↦
        ⟨fun k ↦ if Even k.val then ((-1 : ℝ) ^ (k.val / 2) : ℝ) • a 0
            else ((-1 : ℝ) ^ ((k.val - 1) / 2) : ℝ) • (-((s : ℍ) * star q * a 0)), by
          rw [hker_iff]
          have h0 : (if Even (0 : ℕ) then ((-1 : ℝ) ^ (0 / 2) : ℝ) • a 0
              else ((-1 : ℝ) ^ (((0 : ℕ) - 1) / 2) : ℝ) • (-((s : ℍ) * star q * a 0))) = a 0 := by
            simp
          have h1 : (if Even (1 : ℕ) then ((-1 : ℝ) ^ (1 / 2) : ℝ) • a 0
              else ((-1 : ℝ) ^ (((1 : ℕ) - 1) / 2) : ℝ) • (-((s : ℍ) * star q * a 0))) =
              -((s : ℍ) * star q * a 0) := by
            simp [show ¬ Even (1 : ℕ) from Nat.not_even_iff_odd.mpr odd_one]
          refine ⟨fun k ↦ ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩, ?_, ?_⟩
          · simp [hk]
          · simp [Nat.not_even_iff_odd.mpr hk]
          · exact h1.trans (congrArg (fun z ↦ -((s : ℍ) * star q * z)) h0.symm)
          · simp [hre]⟩
      have hev_bij : Function.Bijective ev := by
        refine ⟨fun x y hxy ↦ Subtype.ext (funext fun k ↦ ?_), fun a ↦ ⟨mkK a, ?_⟩⟩
        · have hx := (hker_iff x.1).mp x.2
          have hy := (hker_iff y.1).mp y.2
          have h0 : x.1 ⟨0, by omega⟩ = y.1 ⟨0, by omega⟩ := congrFun hxy 0
          have h1 : x.1 ⟨1, by omega⟩ = y.1 ⟨1, by omega⟩ := by
            rw [hx.2.1, hy.2.1, h0]
          rcases Nat.even_or_odd k.val with hk | hk
          · rw [(hx.1 k).1 hk, (hy.1 k).1 hk, h0]
          · rw [(hx.1 k).2 hk, (hy.1 k).2 hk, h1]
        · refine funext fun i ↦ ?_
          fin_cases i
          simp [ev, mkK]
      let eLin : K ≃ₗ[ℍᵐᵒᵖ] (Fin 1 → ℍ) := LinearEquiv.ofBijective ev hev_bij
      rw [eLin.finrank_eq, finrank_pi_quaternion_op]

private lemma getVert_cycleStartWalk {n : ℕ} (Φ : QuatUnitGainGraph (Fin n)) (hm3 : 3 ≤ n)
    (hgraph : Φ.graph = SimpleGraph.cycleGraph n) (k i : ℕ) (hik : i ≤ k) :
    (cycleStartWalk Φ hm3 hgraph k).getVert i = ⟨i % n, Nat.mod_lt _ (by omega)⟩ := by
  induction k generalizing i with
  | zero =>
      obtain rfl : i = 0 := by omega
      exact Fin.ext (Nat.zero_mod n).symm
  | succ k ih =>
      rcases Nat.eq_or_lt_of_le hik with rfl | hlt
      · have hlen : (cycleStartWalk Φ hm3 hgraph (k + 1)).length = k + 1 :=
          length_cycleStartWalk Φ hm3 hgraph (k + 1)
        have hget := (cycleStartWalk Φ hm3 hgraph (k + 1)).getVert_length
        rw [hlen] at hget
        exact hget
      · rw [cycleStartWalk_succ, SimpleGraph.Walk.concat_eq_append,
          SimpleGraph.Walk.getVert_append']
        split_ifs with h
        · exact ih i (by omega)
        · exfalso; rw [length_cycleStartWalk] at h; omega

private lemma walkGain_eq_walkGain_of_getVert {V : Type*} (Φ : QuatUnitGainGraph V) :
    ∀ {u v : V} (p q : Φ.graph.Walk u v), p.length = q.length →
      (∀ i ≤ p.length, p.getVert i = q.getVert i) → Φ.walkGain p = Φ.walkGain q
  | _, _, .nil, .nil, _, _ => rfl
  | _, _, .nil, .cons _ _, hlen, _ => by simp at hlen
  | _, _, .cons _ _, .nil, hlen, _ => by simp at hlen
  | u, v, .cons (v := b₁) h₁ p, .cons (v := b₂) h₂ q, hlen, hvert => by
      have hb : b₁ = b₂ := by
        have hget1 := hvert 1 (by simp)
        simpa [SimpleGraph.Walk.getVert_cons] using hget1
      subst hb
      have hlen' : p.length = q.length := by simpa using hlen
      have hvert' : ∀ i ≤ p.length, p.getVert i = q.getVert i := fun i hi ↦ by
        have := hvert (i + 1) (by simp; omega)
        simpa [SimpleGraph.Walk.getVert_cons] using this
      rw [QuatUnitGainGraph.walkGain_cons, QuatUnitGainGraph.walkGain_cons,
        walkGain_eq_walkGain_of_getVert Φ p q hlen' hvert']

private lemma cycleType_rotate_walk {V : Type*} [DecidableEq V] (Φ : QuatUnitGainGraph V) {v u : V}
    (c : Φ.graph.Walk v v) (hu : u ∈ c.support) :
    Φ.cycleType (c.rotate u hu) = Φ.cycleType c := by
  have hspec : (c.takeUntil u hu).append (c.dropUntil u hu) = c := c.take_spec hu
  change Φ.cycleType ((c.dropUntil u hu).append (c.takeUntil u hu)) = Φ.cycleType c
  rw [Φ.cycleType_rotate (c.takeUntil u hu) (c.dropUntil u hu), hspec]

private lemma cycleGraph_walk_cycle_eq_cycleStartWalk_or_reverse {n : ℕ}
    (Φ : QuatUnitGainGraph (Fin n)) (hm3 : 3 ≤ n)
    (hgraph : Φ.graph = SimpleGraph.cycleGraph n)
    {v₀ : Fin n} (c : Φ.graph.Walk v₀ v₀) (hc : c.IsCycle) :
    ∃ c' : Φ.graph.Walk ⟨0, by omega⟩ ⟨0, by omega⟩,
      Φ.cycleType c' = Φ.cycleType c ∧
      c'.length = n ∧
      (∀ i ≤ n, c'.getVert i = ⟨i % n, Nat.mod_lt _ (by omega)⟩) := by
  classical
  let _ : NeZero n := ⟨by omega⟩
  have h1val : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hmem_all : ∀ z : Fin n, z ∈ c.support := by
    have hclosed : ∀ x y : Fin n, x ∈ c.support → Φ.graph.Adj x y → y ∈ c.support := by
      intro x y hx hxy
      let c₁ := c.rotate x hx
      have hc₁ : c₁.IsCycle := hc.rotate hx
      have hne : c₁.snd ≠ c₁.penultimate := hc₁.snd_ne_penultimate
      have h1 : (SimpleGraph.cycleGraph n).Adj x c₁.snd := hgraph ▸ c₁.adj_snd hc₁.not_nil
      have h2 : (SimpleGraph.cycleGraph n).Adj x c₁.penultimate :=
        hgraph ▸ (c₁.adj_penultimate hc₁.not_nil).symm
      have hy' : (SimpleGraph.cycleGraph n).Adj x y := hgraph ▸ hxy
      rcases TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj h1 h2 hy' with h12 | h2y | hy1
      · exact (hne h12).elim
      · rw [← h2y]
        exact (c.mem_support_rotate_iff x hx).mp (c₁.getVert_mem_support (c₁.length - 1))
      · rw [hy1]
        exact (c.mem_support_rotate_iff x hx).mp (c₁.getVert_mem_support 1)
    intro z
    have hpre : (SimpleGraph.cycleGraph n).Preconnected := SimpleGraph.preconnected_cycleGraph
    obtain ⟨w⟩ := hpre v₀ z
    have hw : ∀ {a b : Fin n}, (SimpleGraph.cycleGraph n).Walk a b → a ∈ c.support →
        b ∈ c.support := fun p ha ↦ by
      induction p with
      | nil => exact ha
      | @cons a b d hab q ih => exact ih (hclosed a b ha (hgraph ▸ hab))
    exact hw w (SimpleGraph.Walk.start_mem_support c)
  have h0 : (⟨0, by omega⟩ : Fin n) ∈ c.support := hmem_all ⟨0, by omega⟩
  let c₀ := c.rotate ⟨0, by omega⟩ h0
  have hc₀ : c₀.IsCycle := hc.rotate h0
  have hmem₀ : ∀ z : Fin n, z ∈ c₀.support := fun z ↦
    (c.mem_support_rotate_iff ⟨0, by omega⟩ h0).mpr (hmem_all z)
  have hmem_tail : ∀ z : Fin n, z ∈ c₀.support.tail := by
    revert hc₀ hmem₀
    generalize c₀ = w
    intro hw hmw z
    cases w with
    | nil => exact (hw.not_nil .nil).elim
    | @cons _ b _ hab q =>
        have hz := hmw z
        rw [SimpleGraph.Walk.support_cons] at hz ⊢
        rcases List.mem_cons.mp hz with rfl | hzq
        · simpa using SimpleGraph.Walk.end_mem_support q
        · exact hzq
  have hlen₀ : c₀.length = n := by
    have hnodup : c₀.support.tail.Nodup := hc₀.support_nodup
    have hsub : Finset.univ ⊆ c₀.support.tail.toFinset := fun z _ ↦
      List.mem_toFinset.mpr (hmem_tail z)
    have hcard₁ : Fintype.card (Fin n) ≤ c₀.support.tail.length := by
      have := Finset.card_le_card hsub
      rwa [Finset.card_univ, List.toFinset_card_of_nodup hnodup] at this
    have hcard₂ : c₀.support.tail.length ≤ Fintype.card (Fin n) := hnodup.length_le_card
    have hlen_tail : c₀.support.tail.length = c₀.length := by
      rw [List.length_tail, SimpleGraph.Walk.length_support, Nat.add_sub_cancel]
    rw [Fintype.card_fin, hlen_tail] at hcard₁ hcard₂
    omega
  have hnbr_zero : ∀ w : Fin n, Φ.graph.Adj ⟨0, by omega⟩ w →
      w = ⟨1, by omega⟩ ∨ w = ⟨n - 1, by omega⟩ := by
    intro w hw
    have hw' : (SimpleGraph.cycleGraph n).Adj ⟨0, by omega⟩ w := hgraph ▸ hw
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hw' with rfl | h0w
    · left; exact Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < n)])
    · right
      have hwval : (w.val + 1) % n = 0 := by
        have := congrArg Fin.val h0w
        simpa [Fin.val_add, h1val] using this.symm
      ext
      dsimp only
      have hw_lt := w.isLt
      rcases Nat.lt_or_ge (w.val + 1) n with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at hwval; omega
      · have : w.val + 1 = n := by omega
        omega
  have hstep_walk : ∀ (wwalk : Φ.graph.Walk ⟨0, by omega⟩ ⟨0, by omega⟩),
      wwalk.IsCycle → wwalk.length = n → wwalk.snd = ⟨1, by omega⟩ →
      ∀ i ≤ n, wwalk.getVert i = ⟨i % n, Nat.mod_lt _ (by omega)⟩ := by
    intro wwalk hww hww_len hww_snd i hi
    induction i using Nat.strong_induction_on with | _ i ih =>
    rcases Nat.lt_trichotomy i 1 with hi0 | hi1 | hi2
    · obtain rfl : i = 0 := by omega
      rw [SimpleGraph.Walk.getVert_zero]
      exact Fin.ext (Nat.zero_mod n).symm
    · subst hi1
      refine hww_snd.trans (Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]))
    · have hk1 : i - 1 ≤ n := by omega
      have hk2 : i - 2 ≤ n := by omega
      have hprev := ih (i - 1) (by omega) hk1
      have hpprev := ih (i - 2) (by omega) hk2
      have hadj : (SimpleGraph.cycleGraph n).Adj (wwalk.getVert (i - 1)) (wwalk.getVert i) := by
        rw [← hgraph]
        have heq : (i - 1) + 1 = i := by omega
        simpa [heq] using wwalk.adj_getVert_succ (by omega : i - 1 < wwalk.length)
      have hne_prev : wwalk.getVert (i - 2) ≠ wwalk.getVert i := by
        have h1 : (i - 1) - 1 = i - 2 := by omega
        have h2 : (i - 1) + 1 = i := by omega
        simpa [h1, h2] using
          hww.getVert_sub_one_ne_getVert_add_one (by omega : i - 1 ≤ wwalk.length)
      rw [hprev] at hadj
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with hadd | hsub
      · rw [hadd]
        ext
        rw [Fin.val_add, h1val]
        simp [Nat.mod_eq_of_lt (by omega : i - 1 < n), show (i - 1) + 1 = i by omega]
      · exfalso
        apply hne_prev
        rw [hpprev]
        ext
        dsimp only
        have h_add : ((wwalk.getVert i).val + 1) % n = (i - 1) % n := by
          have := congrArg Fin.val hsub
          simpa [Fin.val_add, h1val] using this.symm
        have hlt_i : (wwalk.getVert i).val < n := (wwalk.getVert i).isLt
        have hm1 : (i - 2) % n = i - 2 := Nat.mod_eq_of_lt (by omega)
        have hm2 : (i - 1) % n = i - 1 := Nat.mod_eq_of_lt (by omega)
        rw [hm2] at h_add
        rw [hm1]
        rcases Nat.lt_or_ge ((wwalk.getVert i).val + 1) n with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at h_add; omega
        · have : (wwalk.getVert i).val + 1 = n := by omega
          rw [this, Nat.mod_self] at h_add; omega
  rcases hnbr_zero c₀.snd (c₀.adj_snd hc₀.not_nil) with hsnd1 | hsndn
  · refine ⟨c₀, cycleType_rotate_walk Φ c h0, hlen₀, hstep_walk c₀ hc₀ hlen₀ hsnd1⟩
  · have hpen1 : c₀.penultimate = ⟨1, by omega⟩ := by
      rcases hnbr_zero c₀.penultimate (c₀.adj_penultimate hc₀.not_nil).symm with h1 | hn1
      · exact h1
      · exact (hc₀.snd_ne_penultimate (hsndn.trans hn1.symm)).elim
    have hrev_snd : c₀.reverse.snd = ⟨1, by omega⟩ := by
      rw [SimpleGraph.Walk.snd_reverse]; exact hpen1
    have hrev_cyc : c₀.reverse.IsCycle := hc₀.reverse
    have hrev_len : c₀.reverse.length = n := by
      rw [SimpleGraph.Walk.length_reverse, hlen₀]
    refine ⟨c₀.reverse, ?_, hrev_len, hstep_walk c₀.reverse hrev_cyc hrev_len hrev_snd⟩
    rw [Φ.cycleType_reverse]
    exact cycleType_rotate_walk Φ c h0

private lemma walkGain_map_iso {V W : Type*} (Φ₁ : QuatUnitGainGraph V) (Φ₂ : QuatUnitGainGraph W)
    (e : Φ₁.Iso Φ₂) {u v : V} (p : Φ₁.graph.Walk u v) :
    Φ₂.walkGain (p.map e.toGraphIso.toHom) = Φ₁.walkGain p := by
  induction p with
  | nil => rfl
  | @cons a b x hab w ih =>
      change Φ₂.gain (e.toEquiv a) (e.toEquiv b) *
          Φ₂.walkGain (w.map e.toGraphIso.toHom) =
        Φ₁.gain a b * Φ₁.walkGain w
      rw [ih, e.map_gain' a b]

/-- **Lemma 2.2 (`le:2.2`)**: The row left rank of a quaternion unit gain cycle `C_n^φ` (`n ≥ 3`)
equals `n - 2` for Type 1, `n` for Type 2 or 3, and `n - 1` for Type 4. -/
theorem lemma_2_2 {V : Type*} [Fintype V] (Φ : QuatUnitGainGraph V) {n : ℕ} (hn : 3 ≤ n)
    (hcyc : Nonempty (Φ.graph ≃g SimpleGraph.cycleGraph n)) :
    ∀ (v₀ : V) (c : Φ.graph.Walk v₀ v₀), c.IsCycle →
      Φ.rowLeftRank =
        match Φ.cycleType c with
        | .type1 => n - 2
        | .type2 => n
        | .type3 => n
        | .type4 => n - 1 := by
  classical
  obtain ⟨e⟩ := hcyc
  let Φ' : QuatUnitGainGraph (Fin n) := Φ.comap e.symm.toEquiv
  have hiso : Φ'.Iso Φ := Φ.comapIso e.symm.toEquiv
  have hgraph' : Φ'.graph = SimpleGraph.cycleGraph n := by
    ext i j
    exact e.symm.map_adj_iff (v := i) (w := j)
  let d := cyclePotential Φ'
  let hd := norm_cyclePotential Φ' hn hgraph'
  have hnn : (⟨n % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
    Fin.ext (by simp [Nat.mod_self])
  let c₀ : Φ'.graph.Walk ⟨0, by omega⟩ ⟨0, by omega⟩ :=
    (cycleStartWalk Φ' hn hgraph' n).copy rfl hnn
  let q := Φ'.walkGain c₀
  have hq : ‖q‖ = 1 := Φ'.norm_walkGain c₀
  have hadj_switch : (Φ'.switch d hd).adjMatrix = canonicalCycleMatrix n q :=
    switch_cyclePotential_adjMatrix Φ' hn hgraph'
  have hr_eq : Φ.rowLeftRank = (canonicalCycleMatrix n q).divRingRank := by
    rw [← hiso.rowLeftRank_eq, ← QuatUnitGainGraph.rowLeftRank_switch Φ' d hd,
      QuatUnitGainGraph.rowLeftRank_def, hadj_switch]
  have hr_ker : Module.finrank ℍᵐᵒᵖ (LinearMap.ker (canonicalCycleMatrix n q).rightMulVecLin) +
      (canonicalCycleMatrix n q).divRingRank = n := by
    simpa [Fintype.card_fin] using
      Matrix.finrank_ker_rightMulVecLin_add_divRingRank (canonicalCycleMatrix n q)
  have hker := ker_finrank_canonicalCycle hn hq
  intro v₀ c hc
  let c_map : Φ'.graph.Walk (hiso.symm.toGraphIso v₀) (hiso.symm.toGraphIso v₀) :=
    c.map hiso.symm.toGraphIso.toHom
  have hc_map : c_map.IsCycle := hc.map hiso.symm.toGraphIso.injective
  have hgain_map : Φ'.walkGain c_map = Φ.walkGain c :=
    walkGain_map_iso Φ Φ' hiso.symm c
  have htype_map : Φ'.cycleType c_map = Φ.cycleType c := by
    rw [QuatUnitGainGraph.cycleType_def, QuatUnitGainGraph.cycleType_def,
      SimpleGraph.Walk.length_map, hgain_map]
  obtain ⟨c', htype_c', hlen_c', hvert_c'⟩ :=
    cycleGraph_walk_cycle_eq_cycleStartWalk_or_reverse Φ' hn hgraph' c_map hc_map
  have hc₀_len : c₀.length = n := by
    simp [c₀, length_cycleStartWalk]
  have hc₀_vert : ∀ i ≤ n, c₀.getVert i = ⟨i % n, Nat.mod_lt _ (by omega)⟩ := fun i hi ↦ by
    simp only [c₀, SimpleGraph.Walk.getVert_copy]
    exact getVert_cycleStartWalk Φ' hn hgraph' n i hi
  have hgain_c' : Φ'.walkGain c' = q := by
    refine walkGain_eq_walkGain_of_getVert Φ' c' c₀ (hlen_c'.trans hc₀_len.symm) fun i hi ↦ ?_
    rw [hvert_c' i (by omega), hc₀_vert i (by omega)]
  have htype_final : QuatUnitGainGraph.cycleTypeOfGain n q = Φ.cycleType c := by
    rw [← htype_map, ← htype_c', QuatUnitGainGraph.cycleType_def, hlen_c', hgain_c']
  rw [hr_eq, ← htype_final]
  cases h : QuatUnitGainGraph.cycleTypeOfGain n q <;> rw [h] at hker <;> dsimp only at hker ⊢
  · exact Nat.eq_sub_of_add_eq' (by rw [hker] at hr_ker; exact hr_ker)
  · rw [hker, zero_add] at hr_ker; exact hr_ker
  · rw [hker, zero_add] at hr_ker; exact hr_ker
  · exact Nat.eq_sub_of_add_eq' (by rw [hker] at hr_ker; exact hr_ker)

end PathAndCycleRank

end Papers.arxiv_2504_06674
