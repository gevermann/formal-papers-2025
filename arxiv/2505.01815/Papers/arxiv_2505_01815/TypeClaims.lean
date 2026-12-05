module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Michael A. Henning, "Paired
   domination in graphs with minimum degree four", arXiv:2505.01815,
   https://arxiv.org/abs/2505.01815, DOI: https://doi.org/10.1016/j.disc.2025.114923. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01815.ColoredComponents
public import Papers.arxiv_2505_01815.DegreeClaims

/-!
# Elimination of Type-1 and Type-2 Components and Greedy Augmentation (Claims 11–12)

Elimination of both remaining active component types in the colored graph $G_D$ and the iterative
greedy $D$-desirable-set augmentation argument yielding the $\frac{10}{17}|V|$ paired-domination
upper bound:
- **Elimination of type-1 components**: when $4 \le \delta(G)$, $\{v \mid 5 \le \deg_G(v)\}$ is
  independent in $G$, $G[D]$ admits a perfect matching, and no $D$-desirable set exists,
  `activeColoredGraph G D` has no type-1 connected component (`not_isTypeOneComponent`),
  proved by extracting an alternating amber–beige cycle $C^1$ and splitting on the parity of its
  half-length $k$ and whether a beige neighbor of $V(C^1) \cap A$ exits $V(C^1) \cap A$.
- **Elimination of type-2 components**: when $4 \le \delta(G)$, $G[D]$ admits a perfect matching,
  and no $D$-desirable set exists, `activeColoredGraph G D` has no type-2 connected component
  (`not_isTypeTwoComponent`), proved by taking $S = V(Q) \cap A$ and double-counting
  edges between $S$ and $V(Q) \cap B$.
- **Iterative greedy $D$-desirable-set augmentation**: whenever every matched subset $D$ with
  $\mathrm{w}(G_D) > 0$ admits a $D$-desirable augmenting set, strong induction on
  $\mathrm{w}(G_D)$ extends any matched finset $D_0$ to a paired dominating finset $D \supseteq D_0$
  satisfying $153(|D| - |D_0|) \le 2\,\mathrm{w}(G_{D_0})$
  (`exists_superset_isPairedDominatingSet_of_isDesirableSet`), specializing at
  $D_0 = \emptyset$ ($\mathrm{w}(G_\emptyset) = 45|V|$) to produce a paired dominating finset $D$
  with $17|D| \le 10|V|$
  (`exists_isPairedDominatingSet_of_forall_exists_isDesirableSet`) and hence
  $17\,\gamma_{\mathrm{pr}}(G) \le 10|V|$
  (`pairedDominationNumber_le_of_forall_exists_isDesirableSet`).

## Main declarations

- `not_isTypeOneComponent`: no connected component of `activeColoredGraph G D` is a
  type-1 component when $4 \le \delta(G)$, $\{v \mid 5 \le \deg_G(v)\}$ is independent, $G[D]$ has
  a perfect matching, and no $D$-desirable set exists.
- `not_isTypeTwoComponent`: no connected component of `activeColoredGraph G D` is a
  type-2 component when $4 \le \delta(G)$, $G[D]$ has a perfect matching, and no $D$-desirable set
  exists.
- `exists_superset_isPairedDominatingSet_of_isDesirableSet`: iterative $D$-desirable
  augmentation from any matched finset $D_0$ to a paired dominating finset $D \supseteq D_0$ with
  $153(|D| - |D_0|) \le 2\,\mathrm{w}(G_{D_0})$.
- `exists_isPairedDominatingSet_of_forall_exists_isDesirableSet`: existence of a paired
  dominating finset $D$ with $17|D| \le 10|V|$ from universal $D$-desirable augmentation.
- `pairedDominationNumber_le_of_forall_exists_isDesirableSet`: the bound
  $17\,\gamma_{\mathrm{pr}}(G) \le 10|V|$ from universal $D$-desirable augmentation.

## Source correspondence

Corresponds to `main.tex` (Section 4):
- `\label{c:claim11}` (elimination of type-1 components in $G_D$):
  `not_isTypeOneComponent`.
- `\label{c:claim12}` (elimination of type-2 components in $G_D$):
  `not_isTypeTwoComponent`.
- `\label{S:proof}` (iterative greedy $D$-desirable-set weight-descent deduction of
  $\gamma_{\mathrm{pr}}(G) \le |D| \le \frac{10}{17}|V|$ following `\label{c:claim12}`):
  `exists_superset_isPairedDominatingSet_of_isDesirableSet`,
  `exists_isPairedDominatingSet_of_forall_exists_isDesirableSet`,
  `pairedDominationNumber_le_of_forall_exists_isDesirableSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_01815

open SimpleGraph

/-! ### 1. Combinatorial, Potential-Drop, and Cycle-Rotation Helpers -/

section Helpers

private lemma mul_card_le_sum {α : Type*} {T : Finset α} {f : α → ℕ} {c : ℕ}
    (h : ∀ x ∈ T, c ≤ f x) : c * T.card ≤ ∑ x ∈ T, f x := by
  calc c * T.card = ∑ _ ∈ T, c := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ T, f x := Finset.sum_le_sum h

private lemma sum_le_mul_card {α : Type*} {T : Finset α} {f : α → ℕ} {c : ℕ}
    (h : ∀ x ∈ T, f x ≤ c) : ∑ x ∈ T, f x ≤ c * T.card := by
  calc ∑ x ∈ T, f x ≤ ∑ _ ∈ T, c := Finset.sum_le_sum h
    _ = c * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma sum_eq_mul_card {α : Type*} {T : Finset α} {f : α → ℕ} {c : ℕ}
    (h : ∀ x ∈ T, f x = c) : ∑ x ∈ T, f x = c * T.card := by
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma pairwiseDisjoint_univ_amber_beige {ι V : Type*} [Fintype ι] [DecidableEq V]
    {G : SimpleGraph V} {D : Set V} {f g : ι → V}
    (hfinj : Function.Injective f) (hginj : Function.Injective g)
    (hfA : ∀ i, f i ∈ amberSet G D) (hgB : ∀ i, g i ∈ beigeSet G D) :
    ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint fun i ↦ ({f i, g i} : Finset V) := by
  intro i _ j _ hij
  refine Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxi hxj
  rcases hxi with rfl | rfl <;> rcases hxj with h | h
  · exact hij (hfinj h)
  · exact notMem_amberSet_of_mem_beigeSet (hgB j) (h ▸ hfA i)
  · exact notMem_amberSet_of_mem_beigeSet (hgB i) (h.symm ▸ hfA j)
  · exact hij (hginj h)

private lemma exists_isPerfectMatching_union_biUnion_univ {ι V : Type*} [Fintype ι] [DecidableEq V]
    {G : SimpleGraph V} {D : Set V}
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    {f g : ι → V} (hfinj : Function.Injective f) (hginj : Function.Injective g)
    (hfA : ∀ i, f i ∈ amberSet G D) (hgB : ∀ i, g i ∈ beigeSet G D)
    (hadj : ∀ i, G.Adj (f i) (g i)) :
    ∃ M : (G.induce (D ∪ ((Finset.univ.biUnion fun i : ι ↦
        ({f i, g i} : Finset V)) : Set V))).Subgraph, M.IsPerfectMatching := by
  have hdisjI := pairwiseDisjoint_univ_amber_beige hfinj hginj hfA hgB
  have hdisjD : Disjoint D
      ((Finset.univ.biUnion fun i : ι ↦ ({f i, g i} : Finset V)) : Set V) := by
    rw [Set.disjoint_right]
    intro x hx
    obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx)
    rcases Finset.mem_insert.mp hxi with rfl | hxi'
    · exact notMem_of_mem_amberSet hD (hfA i)
    · rw [Finset.mem_singleton.mp hxi']
      exact notMem_of_mem_beigeSet (hgB i)
  exact exists_isPerfectMatching_induce_union hdisjD hD
    (exists_isPerfectMatching_induce_biUnion_pair (fun i _ ↦ hadj i) hdisjI)

private lemma isDesirableSet_biUnion_univ_of_amber_beige {ι V : Type*} [Fintype ι] [Nonempty ι]
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} {D : Set V}
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    {f g : ι → V} (hfinj : Function.Injective f) (hginj : Function.Injective g)
    (hfA : ∀ i, f i ∈ amberSet G D) (hgB : ∀ i, g i ∈ beigeSet G D)
    (hadj : ∀ i, G.Adj (f i) (g i)) (Z : Finset V)
    (hle : 153 * Fintype.card ι ≤
      ∑ v ∈ Z, (pdVertexWeight G D v - pdVertexWeight G
        (D ∪ ((Finset.univ.biUnion fun i : ι ↦ ({f i, g i} : Finset V)) : Set V)) v)) :
    IsDesirableSet G D (Finset.univ.biUnion fun i : ι ↦ ({f i, g i} : Finset V)) := by
  refine isDesirableSet_biUnion_pair_of_sum_le hD Finset.univ_nonempty (fun i _ ↦ hadj i)
    (pairwiseDisjoint_univ_amber_beige hfinj hginj hfA hgB)
    (fun i _ ↦ notMem_of_mem_amberSet hD (hfA i))
    (fun i _ ↦ notMem_of_mem_beigeSet (hgB i)) Z ?_
  rwa [Finset.card_univ]

private lemma sum_drop_amber_zero_beige_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D S : Set V}
    (hD' : ∃ M : (G.induce (D ∪ S)).Subgraph, M.IsPerfectMatching)
    {Z_A Z_B : Finset V}
    (hZA : ∀ x ∈ Z_A, x ∈ amberSet G D ∧ amberDegree G D x = 0 ∧ x ∈ G.setNeighborSet S)
    (hZB : ∀ y ∈ Z_B, y ∈ beigeOfDeg G D 2 ∧ amberNeighborFinset G D y ⊆ Z_A) :
    45 * Z_A.card + 29 * Z_B.card ≤
      ∑ v ∈ Z_A ∪ Z_B, (pdVertexWeight G D v - pdVertexWeight G (D ∪ S) v) := by
  have hd : Disjoint Z_A Z_B :=
    (disjoint_amberFinset_beigeFinset G D).mono
      (fun x hx ↦ mem_amberFinset.mpr (hZA x hx).1)
      (fun y hy ↦ mem_beigeFinset.mpr (mem_beigeOfDeg.mp (hZB y hy).1).1)
  have hZA_nbhd : (Z_A : Set V) ⊆ G.setNeighborSet S := fun x hx ↦ (hZA x hx).2.2
  rw [Finset.sum_union hd,
    sum_eq_mul_card (T := Z_A) fun x hx ↦ by
      obtain ⟨hxA, hx0, hxS⟩ := hZA x hx
      obtain ⟨s, hs, hsx⟩ := (G.mem_setNeighborSet S x).mp hxS
      have hdeg0 : amberDegree G (D ∪ S) x = 0 := by
        have hle := amberDegree_anti (G := G) (S := D) (T := D ∪ S) Set.subset_union_left x
        omega
      exact pdVertexWeight_sub_eq_of_amberDegree_eq_zero hD' hxA ⟨s, hs, hsx⟩ hdeg0,
    sum_eq_mul_card (T := Z_B) fun y hy ↦ by
      obtain ⟨hyB2, hyU⟩ := hZB y hy
      rw [pdVertexWeight_sub_eq_self_of_mem_beigeSet_of_amberNeighborFinset_subset hD' hZA_nbhd
        (mem_beigeOfDeg.mp hyB2).1 hyU, pdVertexWeight_of_mem_beigeOfDeg_two hyB2]]

private lemma sum_drop_amber_zero_beige_two_eq_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D S : Set V}
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hD' : ∃ M : (G.induce (D ∪ S)).Subgraph, M.IsPerfectMatching)
    (hΔB4 : maxAmberDegreeBeige G D ≤ 4)
    {Z_A Z_B : Finset V}
    (hZA : ∀ x ∈ Z_A, x ∈ amberSet G D ∧ amberDegree G D x = 0 ∧
      4 ≤ beigeDegree G D x ∧ x ∈ G.setNeighborSet S)
    (hZB : ∀ y ∈ Z_B, y ∈ beigeOfDeg G D 2 ∧ amberNeighborFinset G D y ⊆ Z_A)
    (hcard : Z_B.card = Z_A.card) :
    78 * Z_A.card ≤
      ∑ v ∈ Z_A ∪ Z_B ∪ (beigeFinset G D \ Z_B),
        (pdVertexWeight G D v - pdVertexWeight G (D ∪ S) v) := by
  let B_ext := beigeFinset G D \ Z_B
  have hZA_subA : Z_A ⊆ amberFinset G D := fun x hx ↦ mem_amberFinset.mpr (hZA x hx).1
  have hZB_subB : Z_B ⊆ beigeFinset G D :=
    fun y hy ↦ mem_beigeFinset.mpr (mem_beigeOfDeg.mp (hZB y hy).1).1
  have hd_ext : Disjoint (Z_A ∪ Z_B) B_ext :=
    Finset.disjoint_union_left.mpr
      ⟨(disjoint_amberFinset_beigeFinset G D).mono hZA_subA Finset.sdiff_subset,
        Finset.disjoint_sdiff⟩
  have hmain := sum_drop_amber_zero_beige_two hD'
    (fun x hx ↦ ⟨(hZA x hx).1, (hZA x hx).2.1, (hZA x hx).2.2.2⟩) hZB
  have hB_union : Z_B ∪ B_ext = beigeFinset G D := Finset.union_sdiff_of_subset hZB_subB
  have hsum_beige : 4 * Z_A.card ≤
      (∑ x ∈ Z_A, setDegree G Z_B x) + (∑ x ∈ Z_A, setDegree G B_ext x) := by
    rw [← Finset.sum_add_distrib]
    refine (mul_card_le_sum (T := Z_A) fun x hx ↦ ?_).trans_eq
      (Finset.sum_congr rfl fun x _ ↦ by rw [← setDegree_union Finset.disjoint_sdiff, hB_union])
    rw [setDegree_beigeFinset_of_mem_amberSet (hZA x hx).1]
    exact (hZA x hx).2.2.1
  have hsum_ZB : ∑ x ∈ Z_A, setDegree G Z_B x ≤ 2 * Z_B.card := by
    rw [sum_setDegree_comm G Z_A Z_B]
    refine sum_le_mul_card fun y hy ↦ ?_
    calc setDegree G Z_A y ≤ setDegree G (amberFinset G D) y := setDegree_mono hZA_subA y
      _ = amberDegree G D y := setDegree_amberFinset G D y
      _ = 2 := (mem_beigeOfDeg.mp (hZB y hy).1).2
  have hZA_sub_inter : (Z_A : Set V) ⊆ amberSet G D ∩ G.setNeighborSet S :=
    fun x hx ↦ ⟨(hZA x hx).1, (hZA x hx).2.2.2⟩
  have hB_ext_drop : 2 * ∑ x ∈ Z_A, setDegree G B_ext x ≤
      ∑ y ∈ B_ext, (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y) :=
    two_mul_sum_setDegree_le_sum_pdVertexWeight_sub hD hD' hΔB4 hZA_sub_inter Finset.sdiff_subset
  rw [Finset.sum_union hd_ext]
  omega

private lemma adj_cycle_half_step {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    {v u : Fin k → V}
    (hadj_vu : ∀ i : Fin k, G.Adj (v i) (u i) ∧
      G.Adj (u i) (v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩))
    (i : Fin k) :
    G.Adj (u ⟨2 * (i.val / 2), by have := i.isLt; omega⟩) (v i) := by
  rcases Nat.mod_two_eq_zero_or_one i.val with h0 | h1
  · have hi : (⟨2 * (i.val / 2), by have := i.isLt; omega⟩ : Fin k) = i :=
      Fin.ext (by dsimp; omega)
    rw [hi]
    exact (hadj_vu i).1.symm
  · have hi : (⟨(2 * (i.val / 2) + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i := by
      ext
      dsimp
      have hlt : 2 * (i.val / 2) + 1 < k := by have := i.isLt; omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    have h2 := (hadj_vu ⟨2 * (i.val / 2), by have := i.isLt; omega⟩).2
    rwa [hi] at h2

private lemma rotate_alternating_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D : Set V} {Q : (activeColoredGraph G D).ConnectedComponent}
    {k : ℕ} (hk : 2 ≤ k) {v u : Fin k → V}
    (hvinj : Function.Injective v) (huinj : Function.Injective u)
    (hv_mem : ∀ i, v i ∈ amberSet G D ∧ amberDegree G D (v i) = 0 ∧
      (∃ hv : v i ∈ amberSet G D ∪ beigeSet G D, ⟨v i, hv⟩ ∈ Q.supp))
    (hu_mem : ∀ i, u i ∈ beigeOfDeg G D 2 ∧
      (∃ hu : u i ∈ amberSet G D ∪ beigeSet G D, ⟨u i, hu⟩ ∈ Q.supp))
    (hadj_vu : ∀ i : Fin k, G.Adj (v i) (u i) ∧
      G.Adj (u i) (v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩))
    (hunbhd : ∀ i : Fin k, amberNeighborFinset G D (u i) =
      {v i, v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩})
    (i₀ : Fin k) :
    ∃ v' u' : Fin k → V,
      Function.Injective v' ∧ Function.Injective u' ∧
      Finset.univ.image v' = Finset.univ.image v ∧
      v' ⟨k - 1, by omega⟩ = v i₀ ∧
      (∀ i, v' i ∈ amberSet G D ∧ amberDegree G D (v' i) = 0 ∧
        (∃ hv : v' i ∈ amberSet G D ∪ beigeSet G D, ⟨v' i, hv⟩ ∈ Q.supp)) ∧
      (∀ i, u' i ∈ beigeOfDeg G D 2 ∧
        (∃ hu : u' i ∈ amberSet G D ∪ beigeSet G D, ⟨u' i, hu⟩ ∈ Q.supp)) ∧
      (∀ i : Fin k, G.Adj (v' i) (u' i) ∧
        G.Adj (u' i) (v' ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i : Fin k, amberNeighborFinset G D (u' i) =
        {v' i, v' ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩}) := by
  let σ : Fin k → Fin k := fun t ↦ ⟨(i₀.val + 1 + t.val) % k, Nat.mod_lt _ (by omega)⟩
  have hσ_mod : ∀ t : Fin k,
      (t.val + (i₀.val + 1) < k ∧ (σ t).val = i₀.val + 1 + t.val) ∨
        (k ≤ t.val + (i₀.val + 1) ∧ (σ t).val = i₀.val + 1 + t.val - k) := by
    intro t
    have hi₀ := i₀.isLt
    have ht := t.isLt
    rcases lt_or_ge (i₀.val + 1 + t.val) k with hlt | hge
    · exact Or.inl ⟨by omega, Nat.mod_eq_of_lt hlt⟩
    · refine Or.inr ⟨by omega, ?_⟩
      dsimp [σ]
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
  have hσ_inj : Function.Injective σ := by
    intro t₁ t₂ h
    have hval : (σ t₁).val = (σ t₂).val := congrArg Fin.val h
    have ht₁ := t₁.isLt
    have ht₂ := t₂.isLt
    rcases hσ_mod t₁ with ⟨_, h₁⟩ | ⟨_, h₁⟩ <;> rcases hσ_mod t₂ with ⟨_, h₂⟩ | ⟨_, h₂⟩ <;>
      exact Fin.ext (by omega)
  have hσ_surj : Function.Surjective σ := Finite.injective_iff_bijective.mp hσ_inj |>.2
  have hσ_step : ∀ t : Fin k,
      (⟨((σ t).val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
        σ ⟨(t.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
    intro t
    ext
    dsimp [σ]
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  have hσ_last : σ ⟨k - 1, by omega⟩ = i₀ := by
    ext
    dsimp [σ]
    have hadd : i₀.val + 1 + (k - 1) = i₀.val + k := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt]
  refine ⟨v ∘ σ, u ∘ σ, hvinj.comp hσ_inj, huinj.comp hσ_inj, ?_, congrArg v hσ_last,
    fun t ↦ hv_mem (σ t), fun t ↦ hu_mem (σ t), fun t ↦ ?_, fun t ↦ ?_⟩
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨t, h⟩ ↦ ⟨σ t, h⟩, fun ⟨i, h⟩ ↦ let ⟨t, ht⟩ := hσ_surj i; ⟨t, ht ▸ h⟩⟩
  · obtain ⟨h1, h2⟩ := hadj_vu (σ t)
    rw [hσ_step t] at h2
    exact ⟨h1, h2⟩
  · have h := hunbhd (σ t)
    rw [hσ_step t] at h
    exact h

end Helpers

/-! ### 2. Elimination of Type-1 and Type-2 Components (Claims 11–12) -/

section TypeElimination

/-- When `4 ≤ G.minDegree`, `{v | 5 ≤ G.degree v}` is independent in `G`, `G[D]` admits a perfect
matching, and `G` contains no $D$-desirable set, `activeColoredGraph G D` has no type-1
connected component. -/
theorem not_isTypeOneComponent {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : Set V}
    (hδ : 4 ≤ G.minDegree)
    (hindep : G.IsIndepSet {v : V | 5 ≤ G.degree v})
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hno : ¬ ∃ S, IsDesirableSet G D S)
    (Q : (activeColoredGraph G D).ConnectedComponent) :
    ¬ IsTypeOneComponent G D Q := by
  classical
  intro hQ
  have hΔB4 : maxAmberDegreeBeige G D ≤ 4 := maxAmberDegreeBeige_le_four hindep hD hno
  obtain ⟨k, hk, v, u, hvinj, huinj, hv_mem, hu_mem, hadj_vu, hunbhd⟩ :=
    hQ.exists_alternating_cycle hδ hD
  let V_A : Finset V := Finset.univ.image v
  let U_B : Finset V := Finset.univ.image u
  have hVA_card : V_A.card = k := by
    rw [Finset.card_image_of_injective _ hvinj, Finset.card_fin]
  have hUB_card : U_B.card = k := by
    rw [Finset.card_image_of_injective _ huinj, Finset.card_fin]
  have hv_beige4 : ∀ x ∈ V_A, 4 ≤ beigeDegree G D x := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hviA, -, hviAB, hviQ⟩ := hv_mem i
    exact hQ.four_le_beigeDegree hδ hD hviQ hviA
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hk_eq : k = 2 * m := by omega
    have hm1 : 1 ≤ m := by omega
    have : Nonempty (Fin m) := ⟨⟨0, hm1⟩⟩
    let f : Fin m → V := fun j ↦ v ⟨2 * j.val, by have := j.isLt; omega⟩
    let g : Fin m → V := fun j ↦ u ⟨2 * j.val, by have := j.isLt; omega⟩
    have hfinj : Function.Injective f := fun j₁ j₂ h ↦ by
      have hval := congrArg Fin.val (hvinj h)
      exact Fin.ext (by dsimp at hval; omega)
    have hginj : Function.Injective g := fun j₁ j₂ h ↦ by
      have hval := congrArg Fin.val (huinj h)
      exact Fin.ext (by dsimp at hval; omega)
    have hfA : ∀ j, f j ∈ amberSet G D := fun j ↦ (hv_mem _).1
    have hgB : ∀ j, g j ∈ beigeSet G D := fun j ↦ (mem_beigeOfDeg.mp (hu_mem _).1).1
    have hadj_fg : ∀ j, G.Adj (f j) (g j) := fun j ↦ (hadj_vu _).1
    let S : Finset V := Finset.univ.biUnion fun j : Fin m ↦ ({f j, g j} : Finset V)
    have hD' := exists_isPerfectMatching_union_biUnion_univ hD hfinj hginj hfA hgB hadj_fg
    have hVA_prop : ∀ x ∈ V_A, x ∈ amberSet G D ∧ amberDegree G D x = 0 ∧
        4 ≤ beigeDegree G D x ∧ x ∈ G.setNeighborSet (S : Set V) := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨(hv_mem i).1, (hv_mem i).2.1, hv_beige4 (v i) hx, ?_⟩
      let j : Fin m := ⟨i.val / 2, by have := i.isLt; omega⟩
      have hgjS : g j ∈ (S : Set V) :=
        Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp⟩)
      exact (G.mem_setNeighborSet (S : Set V) (v i)).mpr
        ⟨g j, hgjS, adj_cycle_half_step hk hadj_vu i⟩
    have hUB_prop : ∀ y ∈ U_B, y ∈ beigeOfDeg G D 2 ∧ amberNeighborFinset G D y ⊆ V_A := by
      intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      refine ⟨(hu_mem i).1, ?_⟩
      rw [hunbhd i]
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact Finset.mem_image_of_mem v (Finset.mem_univ i)
      · rw [Finset.mem_singleton.mp hw']
        exact Finset.mem_image_of_mem v (Finset.mem_univ _)
    have hdrop := sum_drop_amber_zero_beige_two_eq_card hD hD' hΔB4 hVA_prop hUB_prop
      (hUB_card.trans hVA_card.symm)
    refine hno ⟨S, isDesirableSet_biUnion_univ_of_amber_beige hD hfinj hginj hfA hgB hadj_fg
      (V_A ∪ U_B ∪ (beigeFinset G D \ U_B)) ?_⟩
    rw [Fintype.card_fin]
    omega
  · have hm1 : 1 ≤ m := by omega
    by_cases hexit : ∃ z ∈ beigeSet G D, (∃ i₀ : Fin k, G.Adj (v i₀) z) ∧
        ∃ z' ∈ amberSet G D, z' ∉ V_A ∧ G.Adj z z'
    · obtain ⟨z, hzB, ⟨i₀, hvi₀z⟩, z', hz'A, hz'notVA, hzz'⟩ := hexit
      obtain ⟨v', u', hvinj', huinj', hVA_eq, hv'last, hv_mem', hu_mem', hadj_vu', hunbhd'⟩ :=
        rotate_alternating_cycle hk hvinj huinj hv_mem hu_mem hadj_vu hunbhd i₀
      change Finset.univ.image v' = V_A at hVA_eq
      obtain ⟨hvi₀A, -, hvi₀AB, hvi₀Q⟩ := hv_mem i₀
      have hzQ : ⟨z, Or.inr hzB⟩ ∈ Q.supp :=
        mem_supp_activeColoredGraph_of_coloredGraph_adj hvi₀Q
          (coloredGraph_adj.mpr ⟨hvi₀z, Or.inl hvi₀A⟩)
      have hzB2 : z ∈ beigeOfDeg G D 2 :=
        (isTypeOneComponent_iff.mp hQ).2 ⟨z, Or.inr hzB⟩ hzQ hzB
      have hz'_nbhd : z' ∈ amberNeighborFinset G D z := mem_amberNeighborFinset.mpr ⟨hzz', hz'A⟩
      have hz'Q : ⟨z', Or.inl hz'A⟩ ∈ Q.supp :=
        mem_supp_activeColoredGraph_of_mem_amberNeighborFinset hzQ hz'_nbhd
      have hz'deg0 : amberDegree G D z' = 0 :=
        (isTypeOneComponent_iff.mp hQ).1 ⟨z', Or.inl hz'A⟩ hz'Q hz'A
      have hz'beige4 : 4 ≤ beigeDegree G D z' := hQ.four_le_beigeDegree hδ hD hz'Q hz'A
      have hvi₀VA : v i₀ ∈ V_A := Finset.mem_image_of_mem v (Finset.mem_univ i₀)
      have hz_nbhd_sub : amberNeighborFinset G D z ⊆ insert z' V_A := by
        have hpair_eq : amberNeighborFinset G D z = {v i₀, z'} := by
          refine (Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_).symm
          · rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact mem_amberNeighborFinset.mpr ⟨hvi₀z.symm, hvi₀A⟩
            · rw [Finset.mem_singleton.mp hw']
              exact hz'_nbhd
          · have hne_vz' : v i₀ ≠ z' := fun h ↦ hz'notVA (h ▸ hvi₀VA)
            rw [Finset.card_pair hne_vz', ← amberDegree_def, (mem_beigeOfDeg.mp hzB2).2]
        rw [hpair_eq]
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Finset.mem_insert_of_mem hvi₀VA
        · rw [Finset.mem_singleton.mp hw']
          exact Finset.mem_insert_self z' V_A
      let U_B' : Finset V := Finset.univ.image u'
      have hUB'_card : U_B'.card = k := by
        rw [Finset.card_image_of_injective _ huinj', Finset.card_fin]
      have hu'_sub_VA : ∀ t : Fin k, amberNeighborFinset G D (u' t) ⊆ V_A := by
        intro t w hw
        rw [hunbhd' t] at hw
        rw [← hVA_eq]
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Finset.mem_image_of_mem v' (Finset.mem_univ t)
        · rw [Finset.mem_singleton.mp hw']
          exact Finset.mem_image_of_mem v' (Finset.mem_univ _)
      have hz_not_UB' : z ∉ U_B' := by
        intro hzU
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hzU
        exact hz'notVA (hu'_sub_VA t hz'_nbhd)
      let f : Option (Fin m) → V := fun
        | none => z'
        | some j => v' ⟨2 * j.val, by have := j.isLt; omega⟩
      let g : Option (Fin m) → V := fun
        | none => z
        | some j => u' ⟨2 * j.val, by have := j.isLt; omega⟩
      have hfinj : Function.Injective f := by
        rintro (_ | j₁) (_ | j₂) h
        · rfl
        · dsimp [f] at h
          exact (hz'notVA (by
            rw [← hVA_eq, h]; exact Finset.mem_image_of_mem v' (Finset.mem_univ _))).elim
        · dsimp [f] at h
          exact (hz'notVA (by
            rw [← hVA_eq, ← h]; exact Finset.mem_image_of_mem v' (Finset.mem_univ _))).elim
        · have hval := congrArg Fin.val (hvinj' h)
          exact congrArg some (Fin.ext (by dsimp at hval; omega))
      have hginj : Function.Injective g := by
        rintro (_ | j₁) (_ | j₂) h
        · rfl
        · dsimp [g] at h
          exact (hz_not_UB' (by
            rw [h]; exact Finset.mem_image_of_mem u' (Finset.mem_univ _))).elim
        · dsimp [g] at h
          exact (hz_not_UB' (by
            rw [← h]; exact Finset.mem_image_of_mem u' (Finset.mem_univ _))).elim
        · have hval := congrArg Fin.val (huinj' h)
          exact congrArg some (Fin.ext (by dsimp at hval; omega))
      have hfA : ∀ o, f o ∈ amberSet G D := by
        rintro (_ | j)
        · exact hz'A
        · exact (hv_mem' _).1
      have hgB : ∀ o, g o ∈ beigeSet G D := by
        rintro (_ | j)
        · exact hzB
        · exact (mem_beigeOfDeg.mp (hu_mem' _).1).1
      have hadj_fg : ∀ o, G.Adj (f o) (g o) := by
        rintro (_ | j)
        · exact hzz'.symm
        · exact (hadj_vu' _).1
      let S : Finset V := Finset.univ.biUnion fun o : Option (Fin m) ↦ ({f o, g o} : Finset V)
      have hD' := exists_isPerfectMatching_union_biUnion_univ hD hfinj hginj hfA hgB hadj_fg
      let Z_A : Finset V := insert z' V_A
      let Z_B : Finset V := insert z U_B'
      have hZA_card : Z_A.card = k + 1 := by
        rw [Finset.card_insert_of_notMem hz'notVA, hVA_card]
      have hZB_card : Z_B.card = k + 1 := by
        rw [Finset.card_insert_of_notMem hz_not_UB', hUB'_card]
      have hgnoneS : g none ∈ (S : Set V) :=
        Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨none, Finset.mem_univ none, by simp⟩)
      have hZA_prop : ∀ x ∈ Z_A, x ∈ amberSet G D ∧ amberDegree G D x = 0 ∧
          4 ≤ beigeDegree G D x ∧ x ∈ G.setNeighborSet (S : Set V) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with hxz' | hxVA
        · rw [hxz']
          exact ⟨hz'A, hz'deg0, hz'beige4,
            (G.mem_setNeighborSet (S : Set V) z').mpr ⟨g none, hgnoneS, hzz'⟩⟩
        · have hxVA' : x ∈ Finset.univ.image v' := by rwa [hVA_eq]
          obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hxVA'
          refine ⟨(hv_mem' t).1, (hv_mem' t).2.1, hv_beige4 (v' t) hxVA, ?_⟩
          rcases lt_or_ge t.val (2 * m) with hlt | hge
          · let j : Fin m := ⟨t.val / 2, by omega⟩
            have hgjS : g (some j) ∈ (S : Set V) :=
              Finset.mem_coe.mpr
                (Finset.mem_biUnion.mpr ⟨some j, Finset.mem_univ (some j), by simp⟩)
            exact (G.mem_setNeighborSet (S : Set V) (v' t)).mpr
              ⟨g (some j), hgjS, adj_cycle_half_step hk hadj_vu' t⟩
          · have hteq : t = ⟨k - 1, by omega⟩ := Fin.ext (by have := t.isLt; dsimp; omega)
            rw [hteq, hv'last]
            exact (G.mem_setNeighborSet (S : Set V) (v i₀)).mpr ⟨g none, hgnoneS, hvi₀z.symm⟩
      have hZB_prop : ∀ y ∈ Z_B, y ∈ beigeOfDeg G D 2 ∧ amberNeighborFinset G D y ⊆ Z_A := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyUB'
        · exact ⟨hzB2, hz_nbhd_sub⟩
        · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hyUB'
          exact ⟨(hu_mem' t).1, (hu'_sub_VA t).trans (Finset.subset_insert z' V_A)⟩
      have hdrop := sum_drop_amber_zero_beige_two_eq_card hD hD' hΔB4 hZA_prop hZB_prop
        (hZB_card.trans hZA_card.symm)
      refine hno ⟨S, isDesirableSet_biUnion_univ_of_amber_beige hD hfinj hginj hfA hgB hadj_fg
        (Z_A ∪ Z_B ∪ (beigeFinset G D \ Z_B)) ?_⟩
      rw [Fintype.card_option, Fintype.card_fin]
      omega
    · push Not at hexit
      let B_C : Finset V := (beigeFinset G D).filter fun y ↦ ∃ i : Fin k, G.Adj (v i) y
      have hBC_prop : ∀ y ∈ B_C, y ∈ beigeOfDeg G D 2 ∧ amberNeighborFinset G D y ⊆ V_A := by
        intro y hy
        obtain ⟨hyBF, i₀, hvi₀y⟩ := Finset.mem_filter.mp hy
        have hyB : y ∈ beigeSet G D := mem_beigeFinset.mp hyBF
        obtain ⟨hvi₀A, -, hvi₀AB, hvi₀Q⟩ := hv_mem i₀
        have hyQ : ⟨y, Or.inr hyB⟩ ∈ Q.supp :=
          mem_supp_activeColoredGraph_of_coloredGraph_adj hvi₀Q
            (coloredGraph_adj.mpr ⟨hvi₀y, Or.inl hvi₀A⟩)
        refine ⟨(isTypeOneComponent_iff.mp hQ).2 ⟨y, Or.inr hyB⟩ hyQ hyB, fun z' hz' ↦ ?_⟩
        obtain ⟨hyz', hz'A⟩ := mem_amberNeighborFinset.mp hz'
        by_contra hz'notVA
        exact hexit y hyB ⟨i₀, hvi₀y⟩ z' hz'A hz'notVA hyz'
      have hBC_card : 2 * k ≤ B_C.card := by
        have hVA_subA : V_A ⊆ amberFinset G D := by
          intro x hx
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
          exact mem_amberFinset.mpr (hv_mem i).1
        have h4k : 4 * V_A.card ≤ ∑ x ∈ V_A, setDegree G B_C x := by
          refine mul_card_le_sum fun x hx ↦ ?_
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
          have hfilt : B_C.filter (G.Adj (v i)) = (beigeFinset G D).filter (G.Adj (v i)) := by
            ext y
            simp only [B_C, Finset.mem_filter]
            exact ⟨fun ⟨⟨hyB, _⟩, hadj⟩ ↦ ⟨hyB, hadj⟩,
              fun ⟨hyB, hadj⟩ ↦ ⟨⟨hyB, i, hadj⟩, hadj⟩⟩
          rw [setDegree_def G B_C (v i), hfilt, ← setDegree_def G (beigeFinset G D) (v i),
            setDegree_beigeFinset_of_mem_amberSet (hv_mem i).1]
          exact hv_beige4 (v i) hx
        have h2BC : ∑ x ∈ V_A, setDegree G B_C x ≤ 2 * B_C.card := by
          rw [sum_setDegree_comm G V_A B_C]
          refine sum_le_mul_card fun y hy ↦ ?_
          calc setDegree G V_A y ≤ setDegree G (amberFinset G D) y := setDegree_mono hVA_subA y
            _ = amberDegree G D y := setDegree_amberFinset G D y
            _ = 2 := (mem_beigeOfDeg.mp (hBC_prop y hy).1).2
        omega
      let f : Fin (m + 1) → V := fun j ↦ v ⟨2 * j.val, by have := j.isLt; omega⟩
      let g : Fin (m + 1) → V := fun j ↦ u ⟨2 * j.val, by have := j.isLt; omega⟩
      have hfinj : Function.Injective f := fun j₁ j₂ h ↦ by
        have hval := congrArg Fin.val (hvinj h)
        exact Fin.ext (by dsimp at hval; omega)
      have hginj : Function.Injective g := fun j₁ j₂ h ↦ by
        have hval := congrArg Fin.val (huinj h)
        exact Fin.ext (by dsimp at hval; omega)
      have hfA : ∀ j, f j ∈ amberSet G D := fun j ↦ (hv_mem _).1
      have hgB : ∀ j, g j ∈ beigeSet G D := fun j ↦ (mem_beigeOfDeg.mp (hu_mem _).1).1
      have hadj_fg : ∀ j, G.Adj (f j) (g j) := fun j ↦ (hadj_vu _).1
      let S : Finset V := Finset.univ.biUnion fun j : Fin (m + 1) ↦ ({f j, g j} : Finset V)
      have hD' := exists_isPerfectMatching_union_biUnion_univ hD hfinj hginj hfA hgB hadj_fg
      have hVA_dom : ∀ x ∈ V_A,
          x ∈ amberSet G D ∧ amberDegree G D x = 0 ∧ x ∈ G.setNeighborSet (S : Set V) := by
        intro x hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        let j : Fin (m + 1) := ⟨i.val / 2, by have := i.isLt; omega⟩
        have hgjS : g j ∈ (S : Set V) :=
          Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp⟩)
        exact ⟨(hv_mem i).1, (hv_mem i).2.1,
          (G.mem_setNeighborSet (S : Set V) (v i)).mpr
            ⟨g j, hgjS, adj_cycle_half_step hk hadj_vu i⟩⟩
      have hdrop := sum_drop_amber_zero_beige_two hD' hVA_dom hBC_prop
      refine hno ⟨S, isDesirableSet_biUnion_univ_of_amber_beige hD hfinj hginj hfA hgB hadj_fg
        (V_A ∪ B_C) ?_⟩
      rw [Fintype.card_fin]
      omega

/-- When `4 ≤ G.minDegree`, `G[D]` admits a perfect matching, and `G` contains no $D$-desirable
set, `activeColoredGraph G D` has no type-2 connected component. -/
theorem not_isTypeTwoComponent {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : Set V}
    (hδ : 4 ≤ G.minDegree)
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hno : ¬ ∃ S, IsDesirableSet G D S)
    (Q : (activeColoredGraph G D).ConnectedComponent) :
    ¬ IsTypeTwoComponent G D Q := by
  classical
  intro hQ
  let S : Finset V :=
    Finset.univ.filter fun v ↦ ∃ hv : v ∈ amberSet G D, ⟨v, Or.inl hv⟩ ∈ Q.supp
  let Q_B : Finset V :=
    Finset.univ.filter fun y ↦ ∃ hy : y ∈ beigeSet G D, ⟨y, Or.inr hy⟩ ∈ Q.supp
  have hS_mem : ∀ v : V, v ∈ S ↔ ∃ hv : v ∈ amberSet G D, ⟨v, Or.inl hv⟩ ∈ Q.supp := by
    intro v
    simp [S]
  have hQB_mem : ∀ y : V, y ∈ Q_B ↔ ∃ hy : y ∈ beigeSet G D, ⟨y, Or.inr hy⟩ ∈ Q.supp := by
    intro y
    simp [Q_B]
  have hne : S.Nonempty := by
    obtain ⟨⟨v₀, hv₀A | hv₀B⟩, hx₀Q⟩ := Q.nonempty_supp
    · exact ⟨v₀, (hS_mem v₀).mpr ⟨hv₀A, hx₀Q⟩⟩
    · obtain ⟨u, hu⟩ := Finset.one_le_card.mp
        (amberDegree_def G D v₀ ▸ one_le_amberDegree_of_mem_beigeSet hD hv₀B)
      exact ⟨u, (hS_mem u).mpr ⟨(mem_amberNeighborFinset.mp hu).2,
        mem_supp_activeColoredGraph_of_mem_amberNeighborFinset hx₀Q hu⟩⟩
  have hdisj : Disjoint D (S : Set V) := by
    rw [Set.disjoint_right]
    intro v hv
    obtain ⟨hvA, -⟩ := (hS_mem v).mp (Finset.mem_coe.mp hv)
    exact notMem_of_mem_amberSet hD hvA
  have hS_coe : (S : Set V) = {v : V | ∃ hv : v ∈ amberSet G D, ⟨v, Or.inl hv⟩ ∈ Q.supp} := by
    ext v
    exact hS_mem v
  have hS_match : ∃ M : (G.induce (S : Set V)).Subgraph, M.IsPerfectMatching := by
    rw [hS_coe]
    exact hQ.exists_isPerfectMatching_amber
  have hD' := exists_isPerfectMatching_induce_union hdisj hD hS_match
  have hS_sub_nbhd : (S : Set V) ⊆ G.setNeighborSet (S : Set V) := by
    obtain ⟨M, hM⟩ := hS_match
    intro x hx
    obtain ⟨w, hw, -⟩ := Subgraph.isPerfectMatching_iff.mp hM ⟨x, hx⟩
    exact (G.mem_setNeighborSet (S : Set V) x).mpr ⟨w.1, w.2, (M.adj_sub hw).symm⟩
  have hS_subA : S ⊆ amberFinset G D := fun x hx ↦ mem_amberFinset.mpr ((hS_mem x).mp hx).1
  have hQB_subB : Q_B ⊆ beigeFinset G D := fun y hy ↦ mem_beigeFinset.mpr ((hQB_mem y).mp hy).1
  have hd_SQB : Disjoint S Q_B := (disjoint_amberFinset_beigeFinset G D).mono hS_subA hQB_subB
  have hQB_B2 : ∀ y ∈ Q_B, y ∈ beigeOfDeg G D 2 := by
    intro y hy
    obtain ⟨hyB, hyQ⟩ := (hQB_mem y).mp hy
    exact (isTypeTwoComponent_iff.mp hQ).2 ⟨y, Or.inr hyB⟩ hyQ hyB
  have hS_drop : ∑ x ∈ S,
      (pdVertexWeight G D x - pdVertexWeight G (D ∪ (S : Set V)) x) = 45 * S.card :=
    sum_eq_mul_card fun x hx ↦
      pdVertexWeight_sub_eq_of_mem_amberSet_of_mem_right hD' ((hS_mem x).mp hx).1 hx
  have hQB_drop : ∑ y ∈ Q_B,
      (pdVertexWeight G D y - pdVertexWeight G (D ∪ (S : Set V)) y) = 29 * Q_B.card := by
    refine sum_eq_mul_card fun y hy ↦ ?_
    obtain ⟨hyB, hyQ⟩ := (hQB_mem y).mp hy
    have hyU : amberNeighborFinset G D y ⊆ S := fun u hu ↦
      (hS_mem u).mpr ⟨(mem_amberNeighborFinset.mp hu).2,
        mem_supp_activeColoredGraph_of_mem_amberNeighborFinset hyQ hu⟩
    rw [pdVertexWeight_sub_eq_self_of_mem_beigeSet_of_amberNeighborFinset_subset hD' hS_sub_nbhd
      hyB hyU, pdVertexWeight_of_mem_beigeOfDeg_two (hQB_B2 y hy)]
  have hcard_rel : 3 * S.card ≤ 2 * Q_B.card := by
    have h3S : 3 * S.card ≤ ∑ x ∈ S, setDegree G Q_B x := by
      refine mul_card_le_sum fun x hx ↦ ?_
      obtain ⟨hxA, hxQ⟩ := (hS_mem x).mp hx
      have hfilt : Q_B.filter (G.Adj x) = (beigeFinset G D).filter (G.Adj x) := by
        ext y
        simp only [Finset.mem_filter, hQB_mem, mem_beigeFinset]
        exact ⟨fun ⟨⟨hyB, _⟩, hadj⟩ ↦ ⟨hyB, hadj⟩, fun ⟨hyB, hadj⟩ ↦
          ⟨⟨hyB, mem_supp_activeColoredGraph_of_coloredGraph_adj hxQ
            (coloredGraph_adj.mpr ⟨hadj, Or.inl hxA⟩)⟩, hadj⟩⟩
      rw [setDegree_def G Q_B x, hfilt, ← setDegree_def G (beigeFinset G D) x,
        setDegree_beigeFinset_of_mem_amberSet hxA]
      exact hQ.three_le_beigeDegree hδ hD hxQ hxA
    have h2QB : ∑ x ∈ S, setDegree G Q_B x ≤ 2 * Q_B.card := by
      rw [sum_setDegree_comm G S Q_B]
      refine sum_le_mul_card fun y hy ↦ ?_
      calc setDegree G S y ≤ setDegree G (amberFinset G D) y := setDegree_mono hS_subA y
        _ = amberDegree G D y := setDegree_amberFinset G D y
        _ = 2 := (mem_beigeOfDeg.mp (hQB_B2 y hy)).2
    omega
  refine hno ⟨S, isDesirableSet_of_sum_le hD hne hdisj hS_match (S ∪ Q_B) ?_⟩
  rw [Finset.sum_union hd_SQB, hS_drop, hQB_drop]
  omega

end TypeElimination

/-! ### 3. Iterative Greedy $D$-Desirable-Set Augmentation -/

section GreedyAugmentation

/-- If every matched subset $D$ with $\mathrm{w}(G_D) > 0$ admits a $D$-desirable augmenting set,
then any matched finset $D_0$ extends to a paired dominating finset $D \supseteq D_0$ satisfying
$153(|D| - |D_0|) \le 2\,\mathrm{w}(G_{D_0})$. -/
theorem exists_superset_isPairedDominatingSet_of_isDesirableSet
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hstep : ∀ D : Set V, (∃ M : (G.induce D).Subgraph, M.IsPerfectMatching) →
      0 < pdGraphWeight G D → ∃ S : Finset V, IsDesirableSet G D S)
    (D₀ : Finset V)
    (hD₀ : ∃ M : (G.induce (D₀ : Set V)).Subgraph, M.IsPerfectMatching) :
    ∃ D : Finset V, D₀ ⊆ D ∧ G.IsPairedDominatingSet (D : Set V) ∧
      153 * (D.card - D₀.card) ≤ 2 * pdGraphWeight G (D₀ : Set V) := by
  classical
  suffices ∀ (w : ℕ) (D₀ : Finset V),
      (∃ M : (G.induce (D₀ : Set V)).Subgraph, M.IsPerfectMatching) →
      pdGraphWeight G (D₀ : Set V) = w →
      ∃ D : Finset V, D₀ ⊆ D ∧ G.IsPairedDominatingSet (D : Set V) ∧
        153 * (D.card - D₀.card) ≤ 2 * w from this (pdGraphWeight G (D₀ : Set V)) D₀ hD₀ rfl
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro D₀ hD₀ hw
    by_cases hw0 : w = 0
    · exact ⟨D₀, Finset.Subset.refl D₀,
        (isPairedDominatingSet_iff_pdGraphWeight_eq_zero hD₀).mpr (hw.trans hw0), by omega⟩
    · obtain ⟨S, hS⟩ := hstep (D₀ : Set V) hD₀ (by omega)
      let D₁ : Finset V := D₀ ∪ S
      have hD₁_coe : (D₁ : Set V) = (D₀ : Set V) ∪ (S : Set V) := Finset.coe_union D₀ S
      have hD₁_match : ∃ M : (G.induce (D₁ : Set V)).Subgraph, M.IsPerfectMatching :=
        hD₁_coe ▸ hS.exists_isPerfectMatching_union hD₀
      have hw_lt : pdGraphWeight G (D₁ : Set V) < w := by
        rw [hD₁_coe, ← hw]
        exact hS.pdGraphWeight_union_lt
      have hnat : 153 * S.card + 2 * pdGraphWeight G (D₁ : Set V) ≤ 2 * w := by
        rw [hD₁_coe, ← hw]
        exact hS.nat_le
      have hD₁_card : D₁.card = D₀.card + S.card :=
        Finset.card_union_of_disjoint (Finset.disjoint_coe.mp hS.disjoint)
      obtain ⟨D, hsub, hPD, hle⟩ := ih (pdGraphWeight G (D₁ : Set V)) hw_lt D₁ hD₁_match rfl
      have hcard_le : D₁.card ≤ D.card := Finset.card_le_card hsub
      exact ⟨D, Finset.subset_union_left.trans hsub, hPD, by omega⟩

/-- If every matched subset $D$ with $\mathrm{w}(G_D) > 0$ admits a $D$-desirable augmenting set,
then `G` admits a paired dominating finset `D` satisfying `17 * D.card ≤ 10 * Fintype.card V`. -/
theorem exists_isPairedDominatingSet_of_forall_exists_isDesirableSet
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hstep : ∀ D : Set V, (∃ M : (G.induce D).Subgraph, M.IsPerfectMatching) →
      0 < pdGraphWeight G D → ∃ S : Finset V, IsDesirableSet G D S) :
    ∃ D : Finset V, G.IsPairedDominatingSet (D : Set V) ∧ 17 * D.card ≤ 10 * Fintype.card V := by
  have hemp : ∃ M : (G.induce ((∅ : Finset V) : Set V)).Subgraph, M.IsPerfectMatching :=
    ⟨⊥, Subgraph.isPerfectMatching_iff.mpr fun x ↦ (by simpa using x.2 : False).elim⟩
  obtain ⟨D, -, hPD, hle⟩ :=
    exists_superset_isPairedDominatingSet_of_isDesirableSet hstep ∅ hemp
  rw [Finset.card_empty, Nat.sub_zero, Finset.coe_empty, pdGraphWeight_empty G] at hle
  exact ⟨D, hPD, by omega⟩

/-- If every matched subset $D$ with $\mathrm{w}(G_D) > 0$ admits a $D$-desirable augmenting set,
then `17 * G.pairedDominationNumber ≤ 10 * Fintype.card V`. -/
theorem pairedDominationNumber_le_of_forall_exists_isDesirableSet
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hstep : ∀ D : Set V, (∃ M : (G.induce D).Subgraph, M.IsPerfectMatching) →
      0 < pdGraphWeight G D → ∃ S : Finset V, IsDesirableSet G D S) :
    17 * G.pairedDominationNumber ≤ 10 * Fintype.card V := by
  obtain ⟨D, hPD, hcard⟩ := exists_isPairedDominatingSet_of_forall_exists_isDesirableSet hstep
  have hmin := pairedDominationNumber_le_of_isPairedDominatingSet hPD
  omega

end GreedyAugmentation

end Papers.arxiv_2505_01815
