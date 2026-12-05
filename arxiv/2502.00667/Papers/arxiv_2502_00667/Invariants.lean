module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun-ichi Maezawa, Akira Saito, "Preorder
   induced by rainbow forbidden subgraphs", arXiv:2502.00667, https://arxiv.org/abs/2502.00667,
   DOI: https://doi.org/10.1016/j.disc.2025.114817. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_00667/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import Papers.arxiv_2502_00667.Domain

import PaperLib.Combinatorics.GraphMinor.TreeAttachment
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Graph Invariants Reflecting the Rainbow-Forbidden Preorder

Formalizes Section 3 ("Invariants of Graphs Reflecting $\le$") of `arXiv:2502.00667`:
- Subgraph monotonicity of the cyclomatic number (`cyclomaticNumber_le_of_isContained`,
  corresponding to $H_1 \subseteq H_2 \implies \dim H_1 \le \dim H_2$);
- **Theorem `\ref{invariants}`**: for $H_1, H_2 \in \mathcal{H}$ with $H_1 \le H_2$:
  1. $|E(H_1)| \le |E(H_2)| + 1$ (`card_edgeFinset_le_add_one_of_rainbowPreorder`),
  2. $|V(H_1)| \le |V(H_2)| + 2$ (`card_verts_le_add_two_of_rainbowPreorder`),
  3. $\Delta(H_1) \le \Delta(H_2) + 1$ (`maxDegree_le_add_one_of_rainbowPreorder`), and when
     $\Delta(H_1) = \Delta(H_2) + 1$, $H_1$ has at most two vertices of maximum degree and any
     two distinct vertices of degree $\Delta(H_2) + 1$ are adjacent
     (`card_maxDegree_verts_le_two_and_adj_of_rainbowPreorder`),
  4. if $H_2$ is not a tree, $\dim H_1 \le \dim H_2$
     (`cyclomaticNumber_le_of_not_isTree_of_rainbowPreorder`);
- **Theorem `\ref{dim_tree}`**: if $H_1 \in \mathcal{H}$, $T$ is a finite tree, and
  $H_1 \le T$, then $H_1$ is a tree (`isTree_of_rainbowPreorder_isTree`);
- **Theorem `\ref{dim_monotone}`**: for all $H_1, H_2 \in \mathcal{H}$, $H_1 \le H_2$ implies
  $\dim H_1 \le \dim H_2$ (`cyclomaticNumber_le_of_rainbowPreorder`).

## Main declarations

- `Papers.arxiv_2502_00667.cyclomaticNumber_le_of_isContained`
- `Papers.arxiv_2502_00667.card_edgeFinset_le_add_one_of_rainbowPreorder`
- `Papers.arxiv_2502_00667.card_verts_le_add_two_of_rainbowPreorder`
- `Papers.arxiv_2502_00667.maxDegree_le_add_one_of_rainbowPreorder`
- `Papers.arxiv_2502_00667.card_maxDegree_verts_le_two_and_adj_of_rainbowPreorder`,
  `Papers.arxiv_2502_00667.card_maxDegree_verts_le_two_of_rainbowPreorder`,
  `Papers.arxiv_2502_00667.adj_of_degree_eq_maxDegree_add_one_of_rainbowPreorder`
- `Papers.arxiv_2502_00667.cyclomaticNumber_le_of_not_isTree_of_rainbowPreorder`
- `Papers.arxiv_2502_00667.isTree_of_rainbowPreorder_isTree`
- `Papers.arxiv_2502_00667.cyclomaticNumber_le_of_rainbowPreorder`

## Source correspondence

Corresponds to `rainbow_forbidden_for_arXiv.tex`, Section 3
(lines 499–879): subgraph dimension remark (L531–533), Theorem `\label{invariants}` (L539–561,
proof L562–783), Theorem `\label{dim_tree}` (L803–807, proof L808–868), and Theorem
`\label{dim_monotone}` (L874–878).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2502_00667

open SimpleGraph

private lemma IsInFamilyH.connected {W : Type*} {H : SimpleGraph W} (hH : IsInFamilyH H) :
    H.Connected :=
  (isInFamilyH_iff.mp hH).1

/-! ### 1. Subgraph Monotonicity of Cyclomatic Number and Degree Bounds -/

/-- Subgraph containment preserves or decreases the cyclomatic number: if $G_1 \sqsubseteq G_2$,
then $\dim G_1 \le \dim G_2$. -/
theorem cyclomaticNumber_le_of_isContained {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    [Fintype G₁.edgeSet] [Fintype G₂.edgeSet] (hsub : G₁ ⊑ G₂) :
    G₁.cyclomaticNumber ≤ G₂.cyclomaticNumber := by
  classical
  obtain ⟨g⟩ := hsub
  have hmap_mem : ∀ e : G₁.edgeFinset, Sym2.map g e.1 ∈ G₂.edgeFinset := fun e ↦
    mem_edgeFinset.mpr (g.toHom.map_mem_edgeSet (mem_edgeFinset.mp e.2))
  have hmap_inj : Function.Injective (fun e : G₁.edgeFinset ↦ Sym2.map g e.1) :=
    fun _ _ h ↦ Subtype.ext (Sym2.map.injective g.injective h)
  let extend : (G₁.edgeFinset → ZMod 2) → (G₂.edgeFinset → ZMod 2) :=
    fun φ e' ↦ ∑ e : G₁.edgeFinset, if Sym2.map g e.1 = e'.1 then φ e else 0
  have hext_mem : ∀ φ : G₁.cycleSpace, extend φ.1 ∈ G₂.cycleSpace := by
    intro ⟨φ, hφ⟩
    rw [mem_cycleSpace_iff_modTwoBoundary] at hφ ⊢
    ext v
    rw [modTwoBoundary_apply, Pi.zero_apply]
    have hcomm : (∑ e' : G₂.edgeFinset, if v ∈ e'.1 then extend φ e' else 0) =
        ∑ e : G₁.edgeFinset,
          ∑ e' : G₂.edgeFinset, if v ∈ e'.1 ∧ Sym2.map g e.1 = e'.1 then φ e else 0 := by
      simp_rw [extend]
      have hite : ∀ e' : G₂.edgeFinset,
          (if v ∈ e'.1 then ∑ e : G₁.edgeFinset, if Sym2.map g e.1 = e'.1 then φ e else 0
           else 0) =
          ∑ e : G₁.edgeFinset, if v ∈ e'.1 ∧ Sym2.map g e.1 = e'.1 then φ e else 0 := by
        intro e'
        by_cases hv : v ∈ e'.1 <;> simp [hv]
      simp_rw [hite]
      exact Finset.sum_comm
    rw [hcomm]
    have hinner : ∀ e : G₁.edgeFinset,
        (∑ e' : G₂.edgeFinset, if v ∈ e'.1 ∧ Sym2.map g e.1 = e'.1 then φ e else 0) =
        if v ∈ Sym2.map g e.1 then φ e else 0 := by
      intro e
      rw [Finset.sum_eq_single ⟨Sym2.map g e.1, hmap_mem e⟩]
      · simp
      · intro e' _ hne
        have hval : Sym2.map g e.1 ≠ e'.1 := fun h ↦ hne (Subtype.ext h.symm)
        simp [hval]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    simp_rw [hinner]
    by_cases hv : ∃ w : W₁, g w = v
    · obtain ⟨w, rfl⟩ := hv
      have hmem_iff : ∀ e : G₁.edgeFinset, g w ∈ Sym2.map g e.1 ↔ w ∈ e.1 := by
        intro e
        rw [Sym2.mem_map]
        refine ⟨fun ⟨u, hu, hgu⟩ ↦ g.injective hgu ▸ hu, fun hw ↦ ⟨w, hw, rfl⟩⟩
      simp_rw [hmem_iff]
      have hbw := congrFun hφ w
      rwa [modTwoBoundary_apply, Pi.zero_apply] at hbw
    · refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hnot : v ∉ Sym2.map g e.1 := by
        rw [Sym2.mem_map]
        rintro ⟨w, _, rfl⟩
        exact hv ⟨w, rfl⟩
      simp [hnot]
  let ψ : G₁.cycleSpace → G₂.cycleSpace := fun φ ↦ ⟨extend φ.1, hext_mem φ⟩
  have hψ_inj : Function.Injective ψ := by
    intro φ₁ φ₂ heq
    apply Subtype.ext
    ext e₀
    have hval := congrFun (congrArg Subtype.val heq) ⟨Sym2.map g e₀.1, hmap_mem e₀⟩
    have heval : ∀ φ : G₁.edgeFinset → ZMod 2,
        extend φ ⟨Sym2.map g e₀.1, hmap_mem e₀⟩ = φ e₀ := by
      intro φ
      dsimp [extend]
      rw [Finset.sum_eq_single e₀]
      · simp
      · intro e _ hne
        have hne_map : Sym2.map g e.1 ≠ Sym2.map g e₀.1 := fun h ↦ hne (hmap_inj h)
        simp [hne_map]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    change extend φ₁.1 ⟨Sym2.map g e₀.1, hmap_mem e₀⟩ =
      extend φ₂.1 ⟨Sym2.map g e₀.1, hmap_mem e₀⟩ at hval
    rwa [heval, heval] at hval
  have hcard : Fintype.card G₁.cycleSpace ≤ Fintype.card G₂.cycleSpace :=
    Fintype.card_le_of_injective ψ hψ_inj
  rw [G₁.card_cycleSpace, G₂.card_cycleSpace] at hcard
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hcard

private lemma card_edgeFinset_le_of_copy {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (g : Copy G₁ G₂) :
    G₁.edgeFinset.card ≤ G₂.edgeFinset.card := by
  rw [← G₁.card_edgeSet, ← G₂.card_edgeSet]
  exact Fintype.card_le_of_injective g.toHom.mapEdgeSet
    (Hom.mapEdgeSet.injective g.toHom g.injective)

private lemma degree_bounds_of_copy {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (g : Copy H G) (d : ℕ) (x y : V)
    (hle_all : ∀ z : V, G.degree z ≤ d + 1)
    (hle_other : ∀ z : V, z ≠ x → z ≠ y → G.degree z ≤ d)
    (hxy : G.Adj x y ∨ y = x) :
    H.maxDegree ≤ d + 1 ∧
    (H.maxDegree = d + 1 →
      (Finset.univ.filter fun w : W ↦ H.degree w = H.maxDegree).card ≤ 2 ∧
      ∀ u v : W, u ≠ v → H.degree u = d + 1 → H.degree v = d + 1 → H.Adj u v) := by
  classical
  have hmax : H.maxDegree ≤ d + 1 :=
    H.maxDegree_le_of_forall_degree_le (d + 1) fun w ↦ (g.degree_le w).trans (hle_all (g w))
  refine ⟨hmax, fun hmax_eq ↦ ?_⟩
  have hmem_pair : ∀ w : W, H.degree w = d + 1 → g w ∈ ({x, y} : Finset V) := by
    intro w hw
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot
    push Not at hnot
    have h1 := g.degree_le w
    have h2 := hle_other (g w) hnot.1 hnot.2
    omega
  have hcard_le : (Finset.univ.filter fun w : W ↦ H.degree w = H.maxDegree).card ≤ 2 := by
    have hsub : (Finset.univ.filter fun w : W ↦ H.degree w = H.maxDegree).image g ⊆
        ({x, y} : Finset V) := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      rw [Finset.mem_filter] at hw
      exact hmem_pair w (hw.2.trans hmax_eq)
    calc (Finset.univ.filter fun w : W ↦ H.degree w = H.maxDegree).card
        = ((Finset.univ.filter fun w : W ↦ H.degree w = H.maxDegree).image g).card :=
          (Finset.card_image_of_injective _ g.injective).symm
      _ ≤ ({x, y} : Finset V).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  refine ⟨hcard_le, fun u v huv hu hv ↦ ?_⟩
  have hgu := Finset.mem_insert.mp (hmem_pair u hu)
  have hgv := Finset.mem_insert.mp (hmem_pair v hv)
  rw [Finset.mem_singleton] at hgu hgv
  have hGadj : G.Adj (g u) (g v) := by
    rcases hxy with hadj | hyeq
    · rcases hgu with hux | huy <;> rcases hgv with hvx | hvy
      · exact absurd (g.injective (hux.trans hvx.symm)) huv
      · rw [hux, hvy]; exact hadj
      · rw [huy, hvx]; exact hadj.symm
      · exact absurd (g.injective (huy.trans hvy.symm)) huv
    · rw [hyeq] at hgu hgv
      have hux : g u = x := hgu.elim id id
      have hvx : g v = x := hgv.elim id id
      exact absurd (g.injective (hux.trans hvx.symm)) huv
  have hdeg_gu : G.degree (g u) = d + 1 :=
    le_antisymm (hle_all (g u)) (hu ▸ g.degree_le u)
  have hsub_nbr : (H.neighborFinset u).image g ⊆ G.neighborFinset (g u) := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [mem_neighborFinset] at hw ⊢
    exact g.toHom.map_adj hw
  have heq_nbr : (H.neighborFinset u).image g = G.neighborFinset (g u) := by
    refine Finset.eq_of_subset_of_card_le hsub_nbr ?_
    have hc1 : ((H.neighborFinset u).image (g : W → V)).card = (H.neighborFinset u).card :=
      Finset.card_image_of_injective (H.neighborFinset u) g.injective
    rw [hc1, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hu, hdeg_gu]
  have hmem_gv : g v ∈ (H.neighborFinset u).image g := by
    rw [heq_nbr, mem_neighborFinset]
    exact hGadj
  rw [Finset.mem_image] at hmem_gv
  obtain ⟨w, hw, hgw⟩ := hmem_gv
  obtain rfl := g.injective hgw
  exact (mem_neighborFinset H u w).mp hw

/-! ### 2. Invariants of Graphs under `RainbowPreorder` (`Theorem \ref{invariants}`) -/

private lemma exists_edge_not_isBridge_if_not_isTree {W : Type*} [Finite W]
    {H : SimpleGraph W} (hH : IsInFamilyH H) :
    ∃ e₁ ∈ H.edgeSet, ¬ H.IsTree → ¬ H.IsBridge e₁ := by
  classical
  have := Fintype.ofFinite W
  by_cases hT : H.IsTree
  · have hpos : 0 < H.edgeFinset.card := by
      have h3 := three_le_card_edgeFinset_of_isInFamilyH hH
      omega
    obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp hpos
    exact ⟨e₁, mem_edgeFinset.mp he₁, fun hnt ↦ (hnt hT).elim⟩
  · have hnotAcyc : ¬ H.IsAcyclic := fun hAcyc ↦ hT ⟨hH.connected, hAcyc⟩
    rw [isAcyclic_iff_forall_isBridge] at hnotAcyc
    push Not at hnotAcyc
    obtain ⟨e₁, he₁, hnb⟩ := hnotAcyc
    exact ⟨e₁, he₁, fun _ ↦ hnb⟩

private abbrev invariantsPalette (W₂ : Type*) (k : ℕ) : Type _ :=
  Option (Sym2 W₂ ⊕ Fin k)

private def invariantsColorPair {W₂ : Type*} [DecidableEq W₂] (H₂ : SimpleGraph W₂)
    [DecidableRel H₂.Adj] (e₁ : Sym2 W₂) (k : ℕ) :
    (W₂ ⊕ (Fin k × Bool)) → (W₂ ⊕ (Fin k × Bool)) → invariantsPalette W₂ k
  | .inl x, .inl y =>
      if H₂.Adj x y ∧ s(x, y) ≠ e₁ then some (.inl s(x, y)) else none
  | .inr u, .inr v =>
      if u.1 = v.1 ∧ u.2 ≠ v.2 then some (.inr u.1) else none
  | .inl _, .inr _ => none
  | .inr _, .inl _ => none

private def invariantsColorSym2 {W₂ : Type*} [DecidableEq W₂] (H₂ : SimpleGraph W₂)
    [DecidableRel H₂.Adj] (e₁ : Sym2 W₂) (k : ℕ) :
    Sym2 (W₂ ⊕ (Fin k × Bool)) → invariantsPalette W₂ k :=
  Sym2.lift ⟨invariantsColorPair H₂ e₁ k, by
    rintro (x | u) (y | v)
    · dsimp [invariantsColorPair]
      have hiff : (H₂.Adj x y ∧ s(x, y) ≠ e₁) ↔ (H₂.Adj y x ∧ s(y, x) ≠ e₁) := by
        rw [H₂.adj_comm, Sym2.eq_swap]
      by_cases h : H₂.Adj x y ∧ s(x, y) ≠ e₁
      · have h' := hiff.mp h
        simp [h, h', Sym2.eq_swap]
      · have h' : ¬ (H₂.Adj y x ∧ s(y, x) ≠ e₁) := fun hc ↦ h (hiff.mpr hc)
        simp [h, h']
    · rfl
    · rfl
    · dsimp [invariantsColorPair]
      by_cases h1 : u.1 = v.1
      · rw [h1]
        by_cases h2 : u.2 = v.2 <;> simp [h2, eq_comm]
      · have h1' : v.1 ≠ u.1 := Ne.symm h1
        simp [h1, h1']⟩

private lemma not_all_inr_of_isRainbowCopy {W₁ W₂ : Type*} [Finite W₁] [DecidableEq W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} [DecidableRel H₂.Adj]
    (h₁ : IsInFamilyH H₁) (e₁ : Sym2 W₂) (k : ℕ)
    (f : Copy H₁ (⊤ : SimpleGraph (W₂ ⊕ (Fin k × Bool))))
    (hf : (EdgeLabeling.ofSym2 ⊤ (invariantsColorSym2 H₂ e₁ k)).IsRainbowGraphCopy f) :
    ∃ w₀ : W₁, ∃ x₀ : W₂, f w₀ = .inl x₀ := by
  classical
  have := Fintype.ofFinite W₁
  let C : TopEdgeLabeling (W₂ ⊕ (Fin k × Bool)) (invariantsPalette W₂ k) :=
    EdgeLabeling.ofSym2 ⊤ (invariantsColorSym2 H₂ e₁ k)
  by_contra hnoX
  push Not at hnoX
  have hallY : ∀ w : W₁, ∃ y : Fin k × Bool, f w = .inr y := by
    intro w
    rcases hfw : f w with x | y
    · exact absurd hfw (hnoX w x)
    · exact ⟨y, rfl⟩
  choose gfun hgfun using hallY
  have hg_inj : Function.Injective gfun := fun u v huv ↦
    f.injective ((hgfun u).trans ((congrArg Sum.inr huv).trans (hgfun v).symm))
  have hnonmatch_unique : ∀ {u₁ v₁ u₂ v₂ : W₁} (ha₁ : H₁.Adj u₁ v₁) (ha₂ : H₁.Adj u₂ v₂),
      (gfun u₁).1 ≠ (gfun v₁).1 → (gfun u₂).1 ≠ (gfun v₂).1 → s(u₁, v₁) = s(u₂, v₂) := by
    intro u₁ v₁ u₂ v₂ ha₁ ha₂ hn₁ hn₂
    apply (EdgeLabeling.isRainbowGraphCopy_iff_get.mp hf) ha₁ ha₂
    have hc₁ : C.get (f u₁) (f v₁) (f.toHom.map_adj ha₁) = none := by
      rw [EdgeLabeling.ofSym2_get, hgfun u₁, hgfun v₁]
      change (if (gfun u₁).1 = (gfun v₁).1 ∧ (gfun u₁).2 ≠ (gfun v₁).2
        then (some (Sum.inr (gfun u₁).1) : invariantsPalette W₂ k) else none) = none
      simp [hn₁]
    have hc₂ : C.get (f u₂) (f v₂) (f.toHom.map_adj ha₂) = none := by
      rw [EdgeLabeling.ofSym2_get, hgfun u₂, hgfun v₂]
      change (if (gfun u₂).1 = (gfun v₂).1 ∧ (gfun u₂).2 ≠ (gfun v₂).2
        then (some (Sum.inr (gfun u₂).1) : invariantsPalette W₂ k) else none) = none
      simp [hn₂]
    exact hc₁.trans hc₂.symm
  by_cases hcrossY : ∃ u₀ v₀ : W₁, H₁.Adj u₀ v₀ ∧ (gfun u₀).1 ≠ (gfun v₀).1
  · obtain ⟨u₀, v₀, hadj₀, hne_j⟩ := hcrossY
    let j₁ := (gfun u₀).1
    let b₁ := (gfun u₀).2
    let j₂ := (gfun v₀).1
    let b₂ := (gfun v₀).2
    have htwo_fibers : ∀ w : W₁, (gfun w).1 = j₁ ∨ (gfun w).1 = j₂ := by
      intro w
      obtain ⟨p⟩ := h₁.connected.preconnected u₀ w
      have hwalk : ∀ {a b : W₁} (q : H₁.Walk a b),
          ((gfun a).1 = j₁ ∨ (gfun a).1 = j₂) → ((gfun b).1 = j₁ ∨ (gfun b).1 = j₂) := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons a b c hab rest ih =>
          intro ha_mem
          by_cases hs : s(a, b) = s(u₀, v₀)
          · rw [Sym2.eq_iff] at hs
            rcases hs with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact ih (Or.inr rfl)
            · exact ih (Or.inl rfl)
          · have heq_j : (gfun a).1 = (gfun b).1 := by
              by_contra hne_ab
              exact hs (hnonmatch_unique hab hadj₀ hne_ab hne_j)
            exact ih (heq_j ▸ ha_mem)
      exact hwalk p (Or.inl rfl)
    let toFin4 : W₁ → Fin 4 := fun w ↦
      if (gfun w).1 = j₁ then (if (gfun w).2 = b₁ then 1 else 0)
      else (if (gfun w).2 = b₂ then 2 else 3)
    have hbool_iff : ∀ {x y z : Bool}, ((x = z) ↔ (y = z)) → x = y := by
      intro x y z h
      cases x <;> cases y <;> cases z <;> simp_all
    have htoFin4_inj : Function.Injective toFin4 := by
      intro w₁ w₂ heq
      dsimp [toFin4] at heq
      by_cases h₁_j : (gfun w₁).1 = j₁ <;> by_cases h₂_j : (gfun w₂).1 = j₁ <;>
        simp only [h₁_j, h₂_j, ↓reduceIte] at heq
      · have hb : (gfun w₁).2 = (gfun w₂).2 := by
          apply hbool_iff (z := b₁)
          by_cases hb₁ : (gfun w₁).2 = b₁ <;> by_cases hb₂ : (gfun w₂).2 = b₁ <;>
            simp_all
        exact hg_inj (Prod.ext (h₁_j.trans h₂_j.symm) hb)
      · by_cases hb₁ : (gfun w₁).2 = b₁ <;> by_cases hb₂ : (gfun w₂).2 = b₂ <;>
          simp [hb₁, hb₂] at heq
      · by_cases hb₁ : (gfun w₁).2 = b₂ <;> by_cases hb₂ : (gfun w₂).2 = b₁ <;>
          simp [hb₁, hb₂] at heq
      · have hw₁_j₂ : (gfun w₁).1 = j₂ := (htwo_fibers w₁).resolve_left h₁_j
        have hw₂_j₂ : (gfun w₂).1 = j₂ := (htwo_fibers w₂).resolve_left h₂_j
        have hb : (gfun w₁).2 = (gfun w₂).2 := by
          apply hbool_iff (z := b₂)
          by_cases hb₁ : (gfun w₁).2 = b₂ <;> by_cases hb₂ : (gfun w₂).2 = b₂ <;>
            simp_all
        exact hg_inj (Prod.ext (hw₁_j₂.trans hw₂_j₂.symm) hb)
    have hcopyP4 : Copy H₁ (pathGraph 4) :=
      { toHom :=
          { toFun := toFin4
            map_rel' := by
              intro u v huv
              by_cases hs : s(u, v) = s(u₀, v₀)
              · have hu₀_val : toFin4 u₀ = 1 := by simp [toFin4, j₁, b₁]
                have hv₀_val : toFin4 v₀ = 2 := by simp [toFin4, j₁, b₂, hne_j.symm]
                rw [Sym2.eq_iff] at hs
                rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rw [hu₀_val, hv₀_val]; decide
                · rw [hv₀_val, hu₀_val]; decide
              · have hj_eq : (gfun u).1 = (gfun v).1 := by
                  by_contra hne_uv
                  exact hs (hnonmatch_unique huv hadj₀ hne_uv hne_j)
                have hb_ne : (gfun u).2 ≠ (gfun v).2 := fun hbeq ↦
                  huv.ne (hg_inj (Prod.ext hj_eq hbeq))
                dsimp [toFin4]
                by_cases hj : (gfun u).1 = j₁
                · have hj' : (gfun v).1 = j₁ := hj_eq.symm.trans hj
                  simp only [hj, hj', ↓reduceIte]
                  cases hbu : (gfun u).2 <;> cases hbv : (gfun v).2 <;> cases b₁ <;>
                    first | exact absurd (hbu.trans hbv.symm) hb_ne | decide
                · have hj' : (gfun v).1 ≠ j₁ := fun h ↦ hj (hj_eq.trans h)
                  simp only [hj, hj', ↓reduceIte]
                  cases hbu : (gfun u).2 <;> cases hbv : (gfun v).2 <;> cases b₂ <;>
                    first | exact absurd (hbu.trans hbv.symm) hb_ne | decide }
        injective' := htoFin4_inj }
    exact not_isContained_pathGraph_four_of_isInFamilyH h₁ ⟨hcopyP4⟩
  · push Not at hcrossY
    obtain ⟨w₀⟩ := h₁.connected.nonempty
    have hall_same : ∀ w : W₁, (gfun w).1 = (gfun w₀).1 := by
      intro w
      obtain ⟨p⟩ := h₁.connected.preconnected w₀ w
      have hwalk : ∀ {a b : W₁} (q : H₁.Walk a b), (gfun a).1 = (gfun b).1 := by
        intro a b q
        induction q with
        | nil => rfl
        | @cons a b c hab rest ih => exact (hcrossY a b hab).trans ih
      exact (hwalk p).symm
    have hcard_le2 : Fintype.card W₁ ≤ 2 := by
      have hinj_bool : Function.Injective (fun w : W₁ ↦ (gfun w).2) := fun u v hbeq ↦
        hg_inj (Prod.ext ((hall_same u).trans (hall_same v).symm) hbeq)
      simpa using Fintype.card_le_of_injective _ hinj_bool
    have hcard3 := three_le_card_of_isInFamilyH h₁
    omega

private lemma invariants_case_A1 {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (h₂ : IsInFamilyH H₂) {e₁ : Sym2 W₂} (he₁ : e₁ ∈ H₂.edgeSet)
    (hnb_if : ¬ H₂.IsTree → ¬ H₂.IsBridge e₁) {x y : W₂} (hxy : x ≠ y)
    (g₁ : Copy H₁ ((H₂.deleteEdges {e₁}) ⊔ SimpleGraph.fromEdgeSet {s(x, y)})) :
    H₁.edgeFinset.card ≤ H₂.edgeFinset.card + 1 ∧
    Fintype.card W₁ ≤ Fintype.card W₂ + 2 ∧
    H₁.maxDegree ≤ H₂.maxDegree + 1 ∧
    (H₁.maxDegree = H₂.maxDegree + 1 →
      (Finset.univ.filter fun v : W₁ ↦ H₁.degree v = H₁.maxDegree).card ≤ 2 ∧
      ∀ u v : W₁, u ≠ v → H₁.degree u = H₂.maxDegree + 1 →
        H₁.degree v = H₂.maxDegree + 1 → H₁.Adj u v) ∧
    (¬ H₂.IsTree → H₁.cyclomaticNumber ≤ H₂.cyclomaticNumber) := by
  classical
  let G₁ : SimpleGraph W₂ := (H₂.deleteEdges {e₁}) ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
  have hG₁_adj_xy : G₁.Adj x y := Or.inr ⟨Set.mem_singleton _, hxy⟩
  have hG₁_edges_sub : G₁.edgeFinset ⊆ insert s(x, y) (H₂.edgeFinset.erase e₁) := by
    intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with | _ a b =>
    change G₁.Adj a b at he
    simp only [G₁, sup_adj, deleteEdges_adj, Set.mem_singleton_iff, fromEdgeSet_adj] at he
    rw [Finset.mem_insert, Finset.mem_erase, mem_edgeFinset]
    rcases he with ⟨hab, hne⟩ | ⟨heq, _⟩
    · exact Or.inr ⟨hne, hab⟩
    · exact Or.inl heq
  have he₁_fin : e₁ ∈ H₂.edgeFinset := mem_edgeFinset.mpr he₁
  have hG₁_card_edges : G₁.edgeFinset.card ≤ H₂.edgeFinset.card := by
    have h1 := (Finset.card_le_card hG₁_edges_sub).trans (Finset.card_insert_le _ _)
    have h2 := Finset.card_erase_of_mem he₁_fin
    have h3 := three_le_card_edgeFinset_of_isInFamilyH h₂
    omega
  have hedge_le : H₁.edgeFinset.card ≤ H₂.edgeFinset.card + 1 := by
    have hc : H₁.edgeFinset.card ≤ G₁.edgeFinset.card := by
      rw [← H₁.card_edgeSet, ← G₁.card_edgeSet]
      exact Fintype.card_le_of_injective g₁.toHom.mapEdgeSet
        (Hom.mapEdgeSet.injective g₁.toHom g₁.injective)
    omega
  have hvert_le : Fintype.card W₁ ≤ Fintype.card W₂ + 2 :=
    (Fintype.card_le_of_injective g₁ g₁.injective).trans (by omega)
  have hdeg_all : ∀ z : W₂, G₁.degree z ≤ H₂.maxDegree + 1 := by
    intro z
    have hsub : G₁.neighborFinset z ⊆
        insert (if z = x then y else x) (H₂.neighborFinset z) := by
      intro w hw
      rw [mem_neighborFinset] at hw
      simp only [G₁, sup_adj, deleteEdges_adj, Set.mem_singleton_iff, fromEdgeSet_adj,
        Sym2.eq_iff] at hw
      rw [Finset.mem_insert, mem_neighborFinset]
      rcases hw with ⟨hzw, _⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
      · exact Or.inr hzw
      · simp
      · simp [hxy.symm]
    calc G₁.degree z = (G₁.neighborFinset z).card := (card_neighborFinset_eq_degree _ _).symm
      _ ≤ (insert (if z = x then y else x) (H₂.neighborFinset z)).card := Finset.card_le_card hsub
      _ ≤ (H₂.neighborFinset z).card + 1 := Finset.card_insert_le _ _
      _ = H₂.degree z + 1 := by rw [card_neighborFinset_eq_degree]
      _ ≤ H₂.maxDegree + 1 := Nat.add_le_add_right (H₂.degree_le_maxDegree z) 1
  have hdeg_other : ∀ z : W₂, z ≠ x → z ≠ y → G₁.degree z ≤ H₂.maxDegree := by
    intro z hzx hzy
    have hsub : G₁.neighborFinset z ⊆ H₂.neighborFinset z := by
      intro w hw
      rw [mem_neighborFinset] at hw ⊢
      simp only [G₁, sup_adj, deleteEdges_adj, Set.mem_singleton_iff, fromEdgeSet_adj,
        Sym2.eq_iff] at hw
      rcases hw with ⟨hzw, _⟩ | ⟨⟨rfl, _⟩ | ⟨rfl, _⟩, _⟩
      · exact hzw
      · exact absurd rfl hzx
      · exact absurd rfl hzy
    calc G₁.degree z = (G₁.neighborFinset z).card := (card_neighborFinset_eq_degree _ _).symm
      _ ≤ (H₂.neighborFinset z).card := Finset.card_le_card hsub
      _ = H₂.degree z := card_neighborFinset_eq_degree _ _
      _ ≤ H₂.maxDegree := H₂.degree_le_maxDegree z
  have hdeg := degree_bounds_of_copy g₁ H₂.maxDegree x y hdeg_all hdeg_other (Or.inl hG₁_adj_xy)
  refine ⟨hedge_le, hvert_le, hdeg.1, hdeg.2, fun hnt ↦ ?_⟩
  have hconn_del : (H₂.deleteEdges {e₁}).Connected :=
    h₂.connected.preconnected.connected_deleteEdges_of_not_isBridge (hnb_if hnt)
  have hconn_G₁ : G₁.Connected := hconn_del.mono le_sup_left
  have hcyc_H₁_G₁ : H₁.cyclomaticNumber ≤
      @cyclomaticNumber W₂ G₁ _ G₁.fintypeEdgeSet :=
    @cyclomaticNumber_le_of_isContained W₁ W₂ _ _ H₁ G₁ _ G₁.fintypeEdgeSet ⟨g₁⟩
  have hc₁ : @cyclomaticNumber W₂ G₁ _ G₁.fintypeEdgeSet + Fintype.card W₂ =
      (@edgeFinset W₂ G₁ G₁.fintypeEdgeSet).card + 1 :=
    @Connected.cyclomaticNumber_add_card_verts W₂ G₁ _ G₁.fintypeEdgeSet hconn_G₁
  have hef_eq : @edgeFinset W₂ G₁ G₁.fintypeEdgeSet = G₁.edgeFinset := by
    ext e; simp
  rw [hef_eq] at hc₁
  have hc₂ := h₂.connected.cyclomaticNumber_add_card_verts
  omega

/-- Auxiliary graph obtained from `H₂` by deleting edge `e₁` and attaching a `2`-vertex bridge
tail `Bool` at `(x₀, b₀)`. -/
def bridgeTailGraph {W₂ : Type*} (H₂ : SimpleGraph W₂) (e₁ : Sym2 W₂)
    (x₀ : W₂) (b₀ : Bool) : SimpleGraph (W₂ ⊕ Bool) where
  Adj p q :=
    match p, q with
    | .inl x, .inl y => (H₂.deleteEdges {e₁}).Adj x y
    | .inl x, .inr b => x = x₀ ∧ b = b₀
    | .inr b, .inl x => x = x₀ ∧ b = b₀
    | .inr b₁, .inr b₂ => b₁ ≠ b₂
  symm := ⟨by
    rintro (x | b₁) (y | b₂) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (x | b) h
    · exact (H₂.deleteEdges {e₁}).loopless.irrefl x h
    · exact h rfl⟩

/-- Decidable adjacency instance for `bridgeTailGraph`. -/
instance instDecidableRelBridgeTailGraphAdj {W₂ : Type*} [DecidableEq W₂]
    (H₂ : SimpleGraph W₂) [DecidableRel H₂.Adj] (e₁ : Sym2 W₂) (x₀ : W₂) (b₀ : Bool) :
    DecidableRel (bridgeTailGraph H₂ e₁ x₀ b₀).Adj :=
  fun p q ↦ match p, q with
    | .inl x, .inl y => inferInstanceAs (Decidable ((H₂.deleteEdges {e₁}).Adj x y))
    | .inl x, .inr b => inferInstanceAs (Decidable (x = x₀ ∧ b = b₀))
    | .inr b, .inl x => inferInstanceAs (Decidable (x = x₀ ∧ b = b₀))
    | .inr b₁, .inr b₂ => inferInstanceAs (Decidable (b₁ ≠ b₂))

private lemma invariants_case_B {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (h₂ : IsInFamilyH H₂) {e₁ : Sym2 W₂} (he₁ : e₁ ∈ H₂.edgeSet)
    (hnb_if : ¬ H₂.IsTree → ¬ H₂.IsBridge e₁) (x₀ : W₂) (b₀ : Bool)
    (g₂ : Copy H₁ (bridgeTailGraph H₂ e₁ x₀ b₀)) :
    H₁.edgeFinset.card ≤ H₂.edgeFinset.card + 1 ∧
    Fintype.card W₁ ≤ Fintype.card W₂ + 2 ∧
    H₁.maxDegree ≤ H₂.maxDegree + 1 ∧
    (H₁.maxDegree = H₂.maxDegree + 1 →
      (Finset.univ.filter fun v : W₁ ↦ H₁.degree v = H₁.maxDegree).card ≤ 2 ∧
      ∀ u v : W₁, u ≠ v → H₁.degree u = H₂.maxDegree + 1 →
        H₁.degree v = H₂.maxDegree + 1 → H₁.Adj u v) ∧
    (¬ H₂.IsTree → H₁.cyclomaticNumber ≤ H₂.cyclomaticNumber) := by
  classical
  let G₂ := bridgeTailGraph H₂ e₁ x₀ b₀
  have hcard_V : Fintype.card (W₂ ⊕ Bool) = Fintype.card W₂ + 2 := by
    rw [Fintype.card_sum, Fintype.card_bool]
  have hvert_le : Fintype.card W₁ ≤ Fintype.card W₂ + 2 :=
    (Fintype.card_le_of_injective g₂ g₂.injective).trans hcard_V.le
  let S_inl : Finset (Sym2 (W₂ ⊕ Bool)) :=
    (H₂.edgeFinset.erase e₁).image (Sym2.map Sum.inl)
  have hnot_inl_map_inr : ∀ {e' : Sym2 W₂} {p q : W₂ ⊕ Bool},
      Sym2.map Sum.inl e' = s(p, q) → (∃ x, p = .inl x) ∧ (∃ y, q = .inl y) := by
    intro e' p q hmap
    induction e' using Sym2.ind with | _ a b =>
    change s(Sum.inl a, Sum.inl b) = s(p, q) at hmap
    rw [Sym2.eq_iff] at hmap
    rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    · exact ⟨⟨b, rfl⟩, ⟨a, rfl⟩⟩
  have hG₂_edges : G₂.edgeFinset =
      insert s(.inl x₀, .inr b₀) (insert s(.inr b₀, .inr (!b₀)) S_inl) := by
    ext e
    induction e using Sym2.ind with | _ p q =>
    rw [mem_edgeFinset, Finset.mem_insert, Finset.mem_insert]
    rcases p with x | b₁ <;> rcases q with y | b₂
    · constructor
      · intro hadj
        obtain ⟨hxy, hne⟩ := deleteEdges_adj.mp hadj
        rw [Set.mem_singleton_iff] at hne
        exact Or.inr (Or.inr (Finset.mem_image.mpr
          ⟨s(x, y), Finset.mem_erase.mpr ⟨hne, mem_edgeFinset.mpr hxy⟩, rfl⟩))
      · rintro (heq | heq | hmem)
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h⟩ | ⟨h, _⟩ <;> nomatch h
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> nomatch h
        · rw [Finset.mem_image] at hmem
          obtain ⟨e', he', hmap⟩ := hmem
          obtain ⟨hne, he'_mem⟩ := Finset.mem_erase.mp he'
          rw [mem_edgeFinset] at he'_mem
          induction e' using Sym2.ind with | _ a b =>
          change s(Sum.inl a, Sum.inl b) = s(Sum.inl x, Sum.inl y) at hmap
          rw [Sym2.eq_iff] at hmap
          rcases hmap with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · obtain rfl := Sum.inl.inj ha
            obtain rfl := Sum.inl.inj hb
            exact deleteEdges_adj.mpr ⟨he'_mem, Set.notMem_singleton_iff.mpr hne⟩
          · obtain rfl := Sum.inl.inj ha
            obtain rfl := Sum.inl.inj hb
            exact deleteEdges_adj.mpr
              ⟨he'_mem.symm, Set.notMem_singleton_iff.mpr (by rwa [Sym2.eq_swap])⟩
    · constructor
      · rintro ⟨rfl, rfl⟩
        exact Or.inl rfl
      · rintro (heq | heq | hmem)
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hx, hb⟩ | ⟨hx, _⟩
          · exact ⟨Sum.inl.inj hx, Sum.inr.inj hb⟩
          · nomatch hx
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hx, _⟩ | ⟨hx, _⟩ <;> nomatch hx
        · rw [Finset.mem_image] at hmem
          obtain ⟨e', _, hmap⟩ := hmem
          obtain ⟨_, ⟨_, hq⟩⟩ := hnot_inl_map_inr hmap
          nomatch hq
    · constructor
      · rintro ⟨rfl, rfl⟩
        exact Or.inl Sym2.eq_swap
      · rintro (heq | heq | hmem)
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hx, _⟩ | ⟨hb, hx⟩
          · nomatch hx
          · exact ⟨Sum.inl.inj hx, Sum.inr.inj hb⟩
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, hy⟩ | ⟨_, hy⟩ <;> nomatch hy
        · rw [Finset.mem_image] at hmem
          obtain ⟨e', _, hmap⟩ := hmem
          obtain ⟨⟨_, hp⟩, _⟩ := hnot_inl_map_inr hmap
          nomatch hp
    · constructor
      · intro hne
        right; left
        rw [Sym2.eq_iff]
        cases b₀ <;> cases b₁ <;> cases b₂
        · exact (hne rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (hne rfl).elim
        · exact (hne rfl).elim
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact (hne rfl).elim
      · rintro (heq | heq | hmem)
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> nomatch h
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · obtain rfl := Sum.inr.inj h1
            obtain rfl := Sum.inr.inj h2
            change b₁ ≠ !b₁
            cases b₁ <;> decide
          · obtain rfl := Sum.inr.inj h1
            obtain rfl := Sum.inr.inj h2
            change (!b₂) ≠ b₂
            cases b₂ <;> decide
        · rw [Finset.mem_image] at hmem
          obtain ⟨e', _, hmap⟩ := hmem
          obtain ⟨⟨_, hp⟩, _⟩ := hnot_inl_map_inr hmap
          nomatch hp
  have hS_card : S_inl.card = H₂.edgeFinset.card - 1 := by
    rw [Finset.card_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
      Finset.card_erase_of_mem (mem_edgeFinset.mpr he₁)]
  have hnot_mem1 : s(.inr b₀, .inr (!b₀)) ∉ S_inl := by
    rw [Finset.mem_image]
    rintro ⟨e', _, hmap⟩
    obtain ⟨⟨_, hp⟩, _⟩ := hnot_inl_map_inr hmap
    nomatch hp
  have hnot_mem2 : s(.inl x₀, .inr b₀) ∉ insert s(.inr b₀, .inr (!b₀)) S_inl := by
    rw [Finset.mem_insert, Finset.mem_image]
    rintro (heq | ⟨e', _, hmap⟩)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨ha, _⟩ | ⟨ha, _⟩ <;> nomatch ha
    · obtain ⟨_, ⟨_, hq⟩⟩ := hnot_inl_map_inr hmap
      nomatch hq
  have hG₂_card_edges : G₂.edgeFinset.card = H₂.edgeFinset.card + 1 := by
    rw [hG₂_edges, Finset.card_insert_of_notMem hnot_mem2,
      Finset.card_insert_of_notMem hnot_mem1, hS_card]
    have h3 := three_le_card_edgeFinset_of_isInFamilyH h₂
    omega
  have hedge_le : H₁.edgeFinset.card ≤ H₂.edgeFinset.card + 1 :=
    (card_edgeFinset_le_of_copy (G₂ := G₂) g₂).trans hG₂_card_edges.le
  have hd2 : 2 ≤ H₂.maxDegree := two_le_maxDegree_of_isInFamilyH h₂
  have hdeg_inr : ∀ b : Bool, G₂.degree (.inr b) ≤ 2 := by
    intro b
    have hsub : G₂.neighborFinset (.inr b) ⊆ {.inl x₀, .inr (!b)} := by
      intro q hq
      rw [mem_neighborFinset] at hq
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases q with y | b'
      · exact Or.inl (congrArg Sum.inl hq.1)
      · right
        apply congrArg Sum.inr
        cases b <;> cases b' <;> simp_all
    calc G₂.degree (.inr b) = (G₂.neighborFinset (.inr b)).card :=
          (card_neighborFinset_eq_degree _ _).symm
      _ ≤ ({.inl x₀, .inr (!b)} : Finset (W₂ ⊕ Bool)).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  have hdeg_inl_other : ∀ x : W₂, x ≠ x₀ → G₂.degree (.inl x) ≤ H₂.maxDegree := by
    intro x hxx₀
    have hsub : G₂.neighborFinset (.inl x) ⊆ (H₂.neighborFinset x).image Sum.inl := by
      intro q hq
      rw [mem_neighborFinset] at hq
      rcases q with y | b
      · exact Finset.mem_image_of_mem Sum.inl ((mem_neighborFinset H₂ x y).mpr hq.1)
      · exact absurd hq.1 hxx₀
    calc G₂.degree (.inl x) = (G₂.neighborFinset (.inl x)).card :=
          (card_neighborFinset_eq_degree _ _).symm
      _ ≤ ((H₂.neighborFinset x).image Sum.inl).card := Finset.card_le_card hsub
      _ = (H₂.neighborFinset x).card := Finset.card_image_of_injective _ Sum.inl_injective
      _ = H₂.degree x := card_neighborFinset_eq_degree _ _
      _ ≤ H₂.maxDegree := H₂.degree_le_maxDegree x
  have hdeg_x₀ : G₂.degree (.inl x₀) ≤ H₂.maxDegree + 1 := by
    have hsub : G₂.neighborFinset (.inl x₀) ⊆
        insert (.inr b₀) ((H₂.neighborFinset x₀).image Sum.inl) := by
      intro q hq
      rw [mem_neighborFinset] at hq
      rw [Finset.mem_insert]
      rcases q with y | b
      · exact Or.inr (Finset.mem_image_of_mem Sum.inl ((mem_neighborFinset H₂ x₀ y).mpr hq.1))
      · exact Or.inl (congrArg Sum.inr hq.2)
    calc G₂.degree (.inl x₀) = (G₂.neighborFinset (.inl x₀)).card :=
          (card_neighborFinset_eq_degree _ _).symm
      _ ≤ (insert (.inr b₀) ((H₂.neighborFinset x₀).image Sum.inl)).card :=
          Finset.card_le_card hsub
      _ ≤ ((H₂.neighborFinset x₀).image Sum.inl).card + 1 := Finset.card_insert_le _ _
      _ = H₂.degree x₀ + 1 := by
          rw [Finset.card_image_of_injective _ Sum.inl_injective, card_neighborFinset_eq_degree]
      _ ≤ H₂.maxDegree + 1 := Nat.add_le_add_right (H₂.degree_le_maxDegree x₀) 1
  have hdeg_all : ∀ z : W₂ ⊕ Bool, G₂.degree z ≤ H₂.maxDegree + 1 := by
    rintro (x | b)
    · by_cases hx : x = x₀
      · exact hx ▸ hdeg_x₀
      · exact (hdeg_inl_other x hx).trans (by omega)
    · exact (hdeg_inr b).trans (by omega)
  have hdeg_other : ∀ z : W₂ ⊕ Bool, z ≠ .inl x₀ → z ≠ .inl x₀ →
      G₂.degree z ≤ H₂.maxDegree := by
    rintro (x | b) hne _
    · exact hdeg_inl_other x fun h ↦ hne (congrArg Sum.inl h)
    · exact (hdeg_inr b).trans hd2
  have hdeg := degree_bounds_of_copy g₂ H₂.maxDegree (.inl x₀) (.inl x₀)
    hdeg_all hdeg_other (Or.inr rfl)
  refine ⟨hedge_le, hvert_le, hdeg.1, hdeg.2, fun hnt ↦ ?_⟩
  have hconn_del : (H₂.deleteEdges {e₁}).Connected :=
    h₂.connected.preconnected.connected_deleteEdges_of_not_isBridge (hnb_if hnt)
  let inlHom : H₂.deleteEdges {e₁} →g G₂ := ⟨Sum.inl, fun h ↦ h⟩
  have hreach_x₀ : ∀ z : W₂ ⊕ Bool, G₂.Reachable (.inl x₀) z := by
    rintro (x | b)
    · obtain ⟨p⟩ := hconn_del.preconnected x₀ x
      exact ⟨p.map inlHom⟩
    · have hadj_b₀ : G₂.Adj (.inl x₀) (.inr b₀) := ⟨rfl, rfl⟩
      by_cases hb : b = b₀
      · exact hb ▸ hadj_b₀.reachable
      · have hadj_bb : G₂.Adj (.inr b₀) (.inr b) := Ne.symm hb
        exact hadj_b₀.reachable.trans hadj_bb.reachable
  have hconn_G₂ : G₂.Connected :=
    Connected.mk fun p q ↦ (hreach_x₀ p).symm.trans (hreach_x₀ q)
  have hcyc_H₁_G₂ : H₁.cyclomaticNumber ≤ G₂.cyclomaticNumber :=
    cyclomaticNumber_le_of_isContained (G₂ := G₂) ⟨g₂⟩
  have hcG₂ := hconn_G₂.cyclomaticNumber_add_card_verts
  have hcH₂ := h₂.connected.cyclomaticNumber_add_card_verts
  rw [hcard_V, hG₂_card_edges] at hcG₂
  omega

private theorem invariants_master {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (h₁ : IsInFamilyH H₁) (h₂ : IsInFamilyH H₂) (hle : RainbowPreorder H₁ H₂) :
    H₁.edgeFinset.card ≤ H₂.edgeFinset.card + 1 ∧
    Fintype.card W₁ ≤ Fintype.card W₂ + 2 ∧
    H₁.maxDegree ≤ H₂.maxDegree + 1 ∧
    (H₁.maxDegree = H₂.maxDegree + 1 →
      (Finset.univ.filter fun v : W₁ ↦ H₁.degree v = H₁.maxDegree).card ≤ 2 ∧
      ∀ u v : W₁, u ≠ v → H₁.degree u = H₂.maxDegree + 1 →
        H₁.degree v = H₂.maxDegree + 1 → H₁.Adj u v) ∧
    (¬ H₂.IsTree → H₁.cyclomaticNumber ≤ H₂.cyclomaticNumber) := by
  classical
  obtain ⟨k, -, hforall⟩ := hle.exists_threshold_forall_finite
  obtain ⟨e₁, he₁, hnb_if⟩ := exists_edge_not_isBridge_if_not_isTree h₂
  let V := W₂ ⊕ (Fin k × Bool)
  let C : TopEdgeLabeling V (invariantsPalette W₂ k) :=
    EdgeLabeling.ofSym2 ⊤ (invariantsColorSym2 H₂ e₁ k)
  have hcnt : k ≤ C.colorCount := by
    refine C.le_colorCount_of_injective_fin C.finite_usedColors
      (fun j : Fin k ↦ some (.inr j))
      (fun i j hij ↦ Sum.inr.inj (Option.some.inj hij))
      (fun j ↦ ?_)
    have hne : ((.inr (j, false) : V) ≠ .inr (j, true)) := by simp
    refine ⟨⟨s(.inr (j, false), .inr (j, true)), hne⟩, ?_⟩
    change invariantsColorPair H₂ e₁ k (.inr (j, false)) (.inr (j, true)) = some (.inr j)
    simp [invariantsColorPair]
  let embX : Copy H₂ (⊤ : SimpleGraph V) :=
    ⟨⟨Sum.inl, fun h ↦ Sum.inl_injective.ne h.ne⟩, Sum.inl_injective⟩
  have hembX_rb : C.IsRainbowGraphCopy embX := by
    rw [EdgeLabeling.isRainbowGraphCopy_iff_get]
    intro x₁ y₁ x₂ y₂ h₁₂ h₂₂ heq
    change invariantsColorPair H₂ e₁ k (.inl x₁) (.inl y₁) =
      invariantsColorPair H₂ e₁ k (.inl x₂) (.inl y₂) at heq
    simp only [invariantsColorPair, h₁₂, h₂₂, true_and] at heq
    by_cases hn₁ : s(x₁, y₁) = e₁ <;> by_cases hn₂ : s(x₂, y₂) = e₁
    · exact hn₁.trans hn₂.symm
    · exfalso; simp [hn₁, hn₂] at heq
    · exfalso; simp [hn₁, hn₂] at heq
    · have h1 : (if s(x₁, y₁) ≠ e₁
          then (some (Sum.inl s(x₁, y₁)) : invariantsPalette W₂ k) else none) =
          some (Sum.inl s(x₁, y₁)) := ite_eq_left_iff.mpr fun h ↦ (h hn₁).elim
      have h2 : (if s(x₂, y₂) ≠ e₁
          then (some (Sum.inl s(x₂, y₂)) : invariantsPalette W₂ k) else none) =
          some (Sum.inl s(x₂, y₂)) := ite_eq_left_iff.mpr fun h ↦ (h hn₂).elim
      rw [h1, h2] at heq
      exact Sum.inl.inj (Option.some.inj heq)
  have hnot_free₂ : ¬ C.IsRainbowFree H₂ := fun hf ↦ hf embX hembX_rb
  have hnot_free₁ : ¬ C.IsRainbowFree H₁ := fun hf₁ ↦ hnot_free₂ (hforall C hcnt hf₁)
  rw [EdgeLabeling.not_isRainbowFree_iff] at hnot_free₁
  obtain ⟨f, hf⟩ := hnot_free₁
  obtain ⟨w₀, x₀, hw₀⟩ := not_all_inr_of_isRainbowCopy h₁ e₁ k f hf
  have hnone_unique : ∀ {u₁ v₁ u₂ v₂ : W₁} (ha₁ : H₁.Adj u₁ v₁) (ha₂ : H₁.Adj u₂ v₂),
      C.get (f u₁) (f v₁) (f.toHom.map_adj ha₁) = none →
      C.get (f u₂) (f v₂) (f.toHom.map_adj ha₂) = none →
      s(u₁, v₁) = s(u₂, v₂) :=
    fun ha₁ ha₂ hn₁ hn₂ ↦
      (EdgeLabeling.isRainbowGraphCopy_iff_get.mp hf) ha₁ ha₂ (hn₁.trans hn₂.symm)
  by_cases hcross : ∃ (u₀ v₀ : W₁), H₁.Adj u₀ v₀ ∧
      ∃ (x₀' : W₂) (y₀ : Fin k × Bool), f u₀ = .inl x₀' ∧ f v₀ = .inr y₀
  · obtain ⟨u₀, v₀, hadj₀, x₀', ⟨j₀, b₀⟩, hfu₀, hfv₀⟩ := hcross
    have hc₀_none : C.get (f u₀) (f v₀) (f.toHom.map_adj hadj₀) = none := by
      rw [EdgeLabeling.ofSym2_get, hfu₀, hfv₀]
      rfl
    have hfiber_j₀ : ∀ {a z : W₁} (p : H₁.Walk a z) (y : Fin k × Bool) (x : W₂),
        f a = .inr y → f z = .inl x → y.1 = j₀ := by
      intro a z p
      induction p with
      | nil =>
        intro y x ha hz
        have h := ha.symm.trans hz
        nomatch h
      | @cons a b c hab rest ih =>
        intro y x ha hc
        rcases hfb : f b with xb | yb
        · have hbn : C.get (f a) (f b) (f.toHom.map_adj hab) = none := by
            rw [EdgeLabeling.ofSym2_get, ha, hfb]
            rfl
          have hs := hnone_unique hab hadj₀ hbn hc₀_none
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have h := ha.symm.trans hfu₀
            nomatch h
          · have hy : y = (j₀, b₀) := Sum.inr.inj (ha.symm.trans hfv₀)
            exact congrArg Prod.fst hy
        · have hne_s : s(a, b) ≠ s(u₀, v₀) := by
            rw [ne_eq, Sym2.eq_iff]
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · have h := ha.symm.trans hfu₀; nomatch h
            · have h := hfb.symm.trans hfu₀; nomatch h
          have hnot_none : C.get (f a) (f b) (f.toHom.map_adj hab) ≠ none :=
            fun hn ↦ hne_s (hnone_unique hab hadj₀ hn hc₀_none)
          rw [EdgeLabeling.ofSym2_get, ha, hfb] at hnot_none
          change (if y.1 = yb.1 ∧ y.2 ≠ yb.2
            then (some (Sum.inr y.1) : invariantsPalette W₂ k) else none) ≠ none at hnot_none
          have hy_eq : y.1 = yb.1 := by
            by_contra hne_j
            simp [hne_j] at hnot_none
          exact hy_eq.trans (ih yb x hfb hc)
    have hall_j₀ : ∀ w : W₁, ∀ y : Fin k × Bool, f w = .inr y → y.1 = j₀ := by
      intro w y hfw
      obtain ⟨p⟩ := h₁.connected.preconnected w w₀
      exact hfiber_j₀ p y x₀ hfw hw₀
    let mapV : W₁ → W₂ ⊕ Bool := fun w ↦
      match f w with
      | .inl x => .inl x
      | .inr y => .inr y.2
    have hmapV_inj : Function.Injective mapV := by
      intro w₁ w₂ heq
      dsimp [mapV] at heq
      rcases h₁' : f w₁ with x₁ | y₁ <;> rcases h₂' : f w₂ with x₂ | y₂ <;>
        rw [h₁', h₂'] at heq <;> dsimp at heq
      · obtain rfl := Sum.inl.inj heq
        exact f.injective (h₁'.trans h₂'.symm)
      · nomatch heq
      · nomatch heq
      · have hj₁ := hall_j₀ w₁ y₁ h₁'
        have hj₂ := hall_j₀ w₂ y₂ h₂'
        have hy : y₁ = y₂ := Prod.ext (hj₁.trans hj₂.symm) (Sum.inr.inj heq)
        exact f.injective (h₁'.trans ((congrArg Sum.inr hy).trans h₂'.symm))
    let g₂ : Copy H₁ (bridgeTailGraph H₂ e₁ x₀' b₀) :=
      { toHom :=
          { toFun := mapV
            map_rel' := by
              intro u v huv
              by_cases hs : s(u, v) = s(u₀, v₀)
              · rw [Sym2.eq_iff] at hs
                rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simp [mapV, hfu₀, hfv₀, bridgeTailGraph]
                · simp [mapV, hfu₀, hfv₀, bridgeTailGraph]
              · have hnot_none : C.get (f u) (f v) (f.toHom.map_adj huv) ≠ none :=
                  fun hn ↦ hs (hnone_unique huv hadj₀ hn hc₀_none)
                dsimp [mapV]
                rcases hfu : f u with xu | yu <;> rcases hfv : f v with xv | yv
                · rw [EdgeLabeling.ofSym2_get, hfu, hfv] at hnot_none
                  change (if H₂.Adj xu xv ∧ s(xu, xv) ≠ e₁
                    then (some (Sum.inl s(xu, xv)) : invariantsPalette W₂ k)
                    else none) ≠ none at hnot_none
                  have hcond : H₂.Adj xu xv ∧ s(xu, xv) ≠ e₁ := by
                    by_contra hnc; simp [hnc] at hnot_none
                  exact deleteEdges_adj.mpr ⟨hcond.1, Set.notMem_singleton_iff.mpr hcond.2⟩
                · exfalso
                  apply hnot_none
                  rw [EdgeLabeling.ofSym2_get, hfu, hfv]
                  rfl
                · exfalso
                  apply hnot_none
                  rw [EdgeLabeling.ofSym2_get, hfu, hfv]
                  rfl
                · rw [EdgeLabeling.ofSym2_get, hfu, hfv] at hnot_none
                  change (if yu.1 = yv.1 ∧ yu.2 ≠ yv.2
                    then (some (Sum.inr yu.1) : invariantsPalette W₂ k)
                    else none) ≠ none at hnot_none
                  have hcond : yu.1 = yv.1 ∧ yu.2 ≠ yv.2 := by
                    by_contra hnc; simp [hnc] at hnot_none
                  exact hcond.2 }
        injective' := hmapV_inj }
    exact invariants_case_B h₂ he₁ hnb_if x₀' b₀ g₂
  · push Not at hcross
    have hallX : ∀ w : W₁, ∃ x : W₂, f w = .inl x := by
      intro w
      obtain ⟨p⟩ := h₁.connected.preconnected w₀ w
      have hwalk : ∀ {a b : W₁} (q : H₁.Walk a b),
          (∃ x : W₂, f a = .inl x) → ∃ x : W₂, f b = .inl x := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons a b c hab rest ih =>
          rintro ⟨xa, hfa⟩
          rcases hfb : f b with xb | yb
          · exact ih ⟨xb, hfb⟩
          · exact absurd hfb (hcross a b hab xa yb hfa)
      exact hwalk p ⟨x₀, hw₀⟩
    choose gfun hgfun using hallX
    have hg_inj : Function.Injective gfun := fun u v huv ↦
      f.injective ((hgfun u).trans ((congrArg Sum.inl huv).trans (hgfun v).symm))
    by_cases hnone_ex : ∃ u₀ v₀ : W₁, ∃ ha : H₁.Adj u₀ v₀,
        C.get (f u₀) (f v₀) (f.toHom.map_adj ha) = none
    · obtain ⟨u₀, v₀, hadj₀, hc₀⟩ := hnone_ex
      have hxy : gfun u₀ ≠ gfun v₀ := hg_inj.ne hadj₀.ne
      let g₁ : Copy H₁ ((H₂.deleteEdges {e₁}) ⊔
          SimpleGraph.fromEdgeSet {s(gfun u₀, gfun v₀)}) :=
        { toHom :=
            { toFun := gfun
              map_rel' := by
                intro u v huv
                by_cases hs : s(u, v) = s(u₀, v₀)
                · right
                  rw [fromEdgeSet_adj, Set.mem_singleton_iff]
                  refine ⟨?_, hg_inj.ne huv.ne⟩
                  rw [Sym2.eq_iff] at hs ⊢
                  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact Or.inl ⟨rfl, rfl⟩
                  · exact Or.inr ⟨rfl, rfl⟩
                · left
                  have hnot_none : C.get (f u) (f v) (f.toHom.map_adj huv) ≠ none :=
                    fun hn ↦ hs (hnone_unique huv hadj₀ hn hc₀)
                  rw [EdgeLabeling.ofSym2_get, hgfun u, hgfun v] at hnot_none
                  change (if H₂.Adj (gfun u) (gfun v) ∧ s(gfun u, gfun v) ≠ e₁
                    then (some (Sum.inl s(gfun u, gfun v)) : invariantsPalette W₂ k)
                    else none) ≠ none at hnot_none
                  have hcond : H₂.Adj (gfun u) (gfun v) ∧ s(gfun u, gfun v) ≠ e₁ := by
                    by_contra hnc; simp [hnc] at hnot_none
                  exact deleteEdges_adj.mpr ⟨hcond.1, Set.notMem_singleton_iff.mpr hcond.2⟩ }
          injective' := hg_inj }
      exact invariants_case_A1 h₂ he₁ hnb_if hxy g₁
    · push Not at hnone_ex
      induction e₁ using Sym2.ind with | _ x₁ y₁ =>
      have hxy₁ : x₁ ≠ y₁ := (H₂.mem_edgeSet.mp he₁).ne
      let g₁ : Copy H₁ ((H₂.deleteEdges {s(x₁, y₁)}) ⊔
          SimpleGraph.fromEdgeSet {s(x₁, y₁)}) :=
        { toHom :=
            { toFun := gfun
              map_rel' := by
                intro u v huv
                left
                have hnot_none : C.get (f u) (f v) (f.toHom.map_adj huv) ≠ none :=
                  hnone_ex u v huv
                rw [EdgeLabeling.ofSym2_get, hgfun u, hgfun v] at hnot_none
                change (if H₂.Adj (gfun u) (gfun v) ∧ s(gfun u, gfun v) ≠ s(x₁, y₁)
                  then (some (Sum.inl s(gfun u, gfun v)) : invariantsPalette W₂ k)
                  else none) ≠ none at hnot_none
                have hcond : H₂.Adj (gfun u) (gfun v) ∧ s(gfun u, gfun v) ≠ s(x₁, y₁) := by
                  by_contra hnc
                  exact hnot_none (ite_eq_right_iff.mpr fun h ↦ (hnc h).elim)
                exact deleteEdges_adj.mpr ⟨hcond.1, Set.notMem_singleton_iff.mpr hcond.2⟩ }
          injective' := hg_inj }
      exact invariants_case_A1 h₂ he₁ hnb_if hxy₁ g₁

/-- For $H_1, H_2 \in \mathcal{H}$, $H_1 \le H_2$ implies $|E(H_1)| \le |E(H_2)| + 1$. -/
theorem card_edgeFinset_le_add_one_of_rainbowPreorder {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (h₁ : IsInFamilyH H₁) (h₂ : IsInFamilyH H₂) (hle : RainbowPreorder H₁ H₂) :
    H₁.edgeFinset.card ≤ H₂.edgeFinset.card + 1 :=
  (invariants_master h₁ h₂ hle).1

/-- For $H_1, H_2 \in \mathcal{H}$, $H_1 \le H_2$ implies $|V(H_1)| \le |V(H_2)| + 2$. -/
theorem card_verts_le_add_two_of_rainbowPreorder {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (h₁ : IsInFamilyH H₁) (h₂ : IsInFamilyH H₂) (hle : RainbowPreorder H₁ H₂) :
    Fintype.card W₁ ≤ Fintype.card W₂ + 2 := by
  classical
  exact (invariants_master h₁ h₂ hle).2.1

/-- For $H_1, H_2 \in \mathcal{H}$, $H_1 \le H_2$ implies $\Delta(H_1) \le \Delta(H_2) + 1$. -/
theorem maxDegree_le_add_one_of_rainbowPreorder {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (h₁ : IsInFamilyH H₁) (h₂ : IsInFamilyH H₂) (hle : RainbowPreorder H₁ H₂) :
    H₁.maxDegree ≤ H₂.maxDegree + 1 :=
  (invariants_master h₁ h₂ hle).2.2.1

/-- If $H_1, H_2 \in \mathcal{H}$, $H_1 \le H_2$, and $\Delta(H_1) = \Delta(H_2) + 1$, then $H_1$
contains at most two vertices of degree $\Delta(H_1)$, and any two distinct vertices of $H_1$ of
degree $\Delta(H_2) + 1$ are adjacent. -/
theorem card_maxDegree_verts_le_two_and_adj_of_rainbowPreorder {W₁ W₂ : Type*}
    [Fintype W₁] [Fintype W₂] {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (h₁ : IsInFamilyH H₁) (h₂ : IsInFamilyH H₂) (hle : RainbowPreorder H₁ H₂)
    (hmax : H₁.maxDegree = H₂.maxDegree + 1) :
    (Finset.univ.filter fun v : W₁ ↦ H₁.degree v = H₁.maxDegree).card ≤ 2 ∧
    ∀ u v : W₁, u ≠ v → H₁.degree u = H₂.maxDegree + 1 →
      H₁.degree v = H₂.maxDegree + 1 → H₁.Adj u v :=
  (invariants_master h₁ h₂ hle).2.2.2.1 hmax

/-- If $H_1, H_2 \in \mathcal{H}$, $H_1 \le H_2$, and $\Delta(H_1) = \Delta(H_2) + 1$, then $H_1$
contains at most two vertices of degree $\Delta(H_1)$. -/
theorem card_maxDegree_verts_le_two_of_rainbowPreorder {W₁ W₂ : Type*}
    [Fintype W₁] [Fintype W₂] {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (h₁ : IsInFamilyH H₁) (h₂ : IsInFamilyH H₂) (hle : RainbowPreorder H₁ H₂)
    (hmax : H₁.maxDegree = H₂.maxDegree + 1) :
    (Finset.univ.filter fun v : W₁ ↦ H₁.degree v = H₁.maxDegree).card ≤ 2 :=
  (card_maxDegree_verts_le_two_and_adj_of_rainbowPreorder h₁ h₂ hle hmax).1

/-- If $H_1, H_2 \in \mathcal{H}$, $H_1 \le H_2$, and two distinct vertices $u, v$ of $H_1$ have
degree $\Delta(H_2) + 1$, then $u$ and $v$ are adjacent in $H_1$. -/
theorem adj_of_degree_eq_maxDegree_add_one_of_rainbowPreorder {W₁ W₂ : Type*}
    [Fintype W₁] [Fintype W₂] {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (h₁ : IsInFamilyH H₁) (h₂ : IsInFamilyH H₂) (hle : RainbowPreorder H₁ H₂)
    {u v : W₁} (huv : u ≠ v) (hu : H₁.degree u = H₂.maxDegree + 1)
    (hv : H₁.degree v = H₂.maxDegree + 1) : H₁.Adj u v := by
  have hmax : H₁.maxDegree = H₂.maxDegree + 1 :=
    le_antisymm (maxDegree_le_add_one_of_rainbowPreorder h₁ h₂ hle)
      (hu ▸ H₁.degree_le_maxDegree u)
  exact (card_maxDegree_verts_le_two_and_adj_of_rainbowPreorder h₁ h₂ hle hmax).2 u v huv hu hv

/-- If $H_1, H_2 \in \mathcal{H}$, $H_2$ is not a tree, and $H_1 \le H_2$, then
$\dim H_1 \le \dim H_2$. -/
theorem cyclomaticNumber_le_of_not_isTree_of_rainbowPreorder {W₁ W₂ : Type*}
    [Fintype W₁] [Fintype W₂] {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (h₁ : IsInFamilyH H₁) (h₂ : IsInFamilyH H₂) (hnt : ¬ H₂.IsTree)
    (hle : RainbowPreorder H₁ H₂) :
    H₁.cyclomaticNumber ≤ H₂.cyclomaticNumber :=
  (invariants_master h₁ h₂ hle).2.2.2.2 hnt

/-! ### 3. Tree Preservation and Monotonicity of Dimension
(`Theorems \ref{dim_tree}` & `\ref{dim_monotone}`) -/

private lemma posEndpoint_injective {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    Function.Injective (fun e : T.edgeSet ↦ hT.posEndpoint r e.2) := by
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hv
  let u₁ := hT.negEndpoint r he₁
  let v₁ := hT.posEndpoint r he₁
  let u₂ := hT.negEndpoint r he₂
  let v₂ := hT.posEndpoint r he₂
  have hv_eq : v₁ = v₂ := hv
  have hd₁ : T.dist r u₁ + 1 = T.dist r v₁ := hT.dist_negEndpoint_add_one_eq_posEndpoint r he₁
  have hd₂ : T.dist r u₂ + 1 = T.dist r v₁ := by
    have h := hT.dist_negEndpoint_add_one_eq_posEndpoint r he₂
    change T.dist r u₂ + 1 = T.dist r v₂ at h
    rwa [← hv_eq] at h
  have hu_eq : u₁ = u₂ := by
    by_contra hne
    have hadj₁ : T.Adj u₁ v₁ := hT.adj_negEndpoint_posEndpoint r he₁
    have hadj₂ : T.Adj u₂ v₁ := by
      have h := hT.adj_negEndpoint_posEndpoint r he₂
      change T.Adj u₂ v₂ at h
      rwa [← hv_eq] at h
    have hne_edge : s(v₁, u₂) ≠ s(u₁, v₁) := by
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact hadj₁.ne h1.symm
      · exact hne h2.symm
    have hdel_adj : (T.deleteEdges {s(u₁, v₁)}).Adj v₁ u₂ :=
      deleteEdges_adj.mpr ⟨hadj₂.symm, Set.notMem_singleton_iff.mpr hne_edge⟩
    have hu₂_mem : u₂ ∈ T.bridgeReachSet v₁ u₁ := by
      rw [mem_bridgeReachSet, Sym2.eq_swap]
      exact hdel_adj.reachable
    have hr_mem : r ∈ T.bridgeReachSet u₁ v₁ :=
      hT.root_mem_bridgeReachSet_negEndpoint_posEndpoint r he₁
    have hdist : T.dist r u₂ = T.dist r u₁ + 1 + T.dist v₁ u₂ :=
      hT.connected.dist_eq_add_one_add_of_isBridge (hT.isBridge_of_adj hadj₁) hr_mem hu₂_mem
    omega
  apply Subtype.ext
  change e₁ = e₂
  have hs₁ : s(u₁, v₁) = e₁ := hT.sym2_negEndpoint_posEndpoint r he₁
  have hs₂ : s(u₂, v₂) = e₂ := hT.sym2_negEndpoint_posEndpoint r he₂
  rw [← hs₁, ← hs₂, hu_eq, hv_eq]

private def maxIndexColorSym2 (m : ℕ) : Sym2 (Fin m) → ℕ :=
  Sym2.lift ⟨fun i j ↦ max i.val j.val, fun i j ↦ Nat.max_comm i.val j.val⟩

/-- For $H_1 \in \mathcal{H}$ and a tree $T \in \mathcal{H}$, if $H_1 \le T$, then $H_1$ is a
tree. -/
theorem isTree_of_rainbowPreorder_isTree {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    {H₁ : SimpleGraph W₁} {T : SimpleGraph W₂}
    (h₁ : IsInFamilyH H₁) (hT_H : IsInFamilyH T) (hT : T.IsTree)
    (hle : RainbowPreorder H₁ T) : H₁.IsTree := by
  classical
  have := Fintype.ofFinite W₁
  have := Fintype.ofFinite W₂
  obtain ⟨t₀, -, hforall⟩ := hle.exists_threshold_forall_finite
  let n := Fintype.card W₂
  let t := max t₀ n
  have ht_ge_t₀ : t₀ ≤ t := le_max_left _ _
  have ht_ge_n : n ≤ t := le_max_right _ _
  obtain ⟨r⟩ := hT_H.connected.nonempty
  let e₀ : W₂ ≃ Fin n := Fintype.equivFin W₂
  let d : Fin n → ℕ := fun i ↦ T.dist r (e₀.symm i)
  let σ : Equiv.Perm (Fin n) := Tuple.sort d
  let idx : W₂ ≃ Fin n := e₀.trans σ.symm
  have hidx_lt : ∀ {u v : W₂}, T.dist r u < T.dist r v → idx u < idx v := by
    intro u v hlt
    by_contra hge
    have hle_idx : idx v ≤ idx u := not_lt.mp hge
    have hmono := Tuple.monotone_sort d hle_idx
    have hdu : (d ∘ σ) (idx u) = T.dist r u := by simp [d, idx, σ]
    have hdv : (d ∘ σ) (idx v) = T.dist r v := by simp [d, idx, σ]
    rw [hdv, hdu] at hmono
    omega
  let C : TopEdgeLabeling (Fin (t + 1)) ℕ :=
    EdgeLabeling.ofSym2 ⊤ (maxIndexColorSym2 (t + 1))
  have hcnt : t₀ ≤ C.colorCount := by
    refine ht_ge_t₀.trans (C.le_colorCount_of_injective_fin C.finite_usedColors
      (fun i : Fin t ↦ i.val + 1)
      (fun i j hij ↦ Fin.ext (by dsimp at hij; omega))
      (fun i ↦ ?_))
    have hne : (⟨0, by omega⟩ : Fin (t + 1)) ≠ ⟨i.val + 1, by omega⟩ :=
      fun h ↦ by have hv := congrArg Fin.val h; change 0 = i.val + 1 at hv; omega
    refine ⟨⟨s(⟨0, by omega⟩, ⟨i.val + 1, by omega⟩), hne⟩, ?_⟩
    change max 0 (i.val + 1) = i.val + 1
    omega
  let embT_fun : W₂ → Fin (t + 1) := fun w ↦ ⟨(idx w).val + 1, by omega⟩
  have hembT_inj : Function.Injective embT_fun := fun u v huv ↦ by
    have hv := congrArg Fin.val huv
    change (idx u).val + 1 = (idx v).val + 1 at hv
    exact idx.injective (Fin.ext (by omega))
  let embT : Copy T (⊤ : SimpleGraph (Fin (t + 1))) :=
    ⟨⟨embT_fun, fun h ↦ hembT_inj.ne h.ne⟩, hembT_inj⟩
  have hembT_rb : C.IsRainbowGraphCopy embT := by
    rw [EdgeLabeling.isRainbowGraphCopy_iff]
    intro e₁ e₂ heq
    have hcol : ∀ e : T.edgeSet,
        EdgeLabeling.pullback C embT.toHom e = (idx (hT.posEndpoint r e.2)).val + 1 := by
      intro e
      let u := hT.negEndpoint r e.2
      let v := hT.posEndpoint r e.2
      have hsym : e.1 = s(u, v) := (hT.sym2_negEndpoint_posEndpoint r e.2).symm
      have hd : T.dist r u < T.dist r v := by
        have hstep : T.dist r u + 1 = T.dist r v :=
          hT.dist_negEndpoint_add_one_eq_posEndpoint r e.2
        omega
      have hlt : (idx u).val < (idx v).val := hidx_lt hd
      change maxIndexColorSym2 (t + 1) (Sym2.map embT_fun e.1) = (idx v).val + 1
      rw [hsym]
      change max ((idx u).val + 1) ((idx v).val + 1) = (idx v).val + 1
      omega
    rw [hcol e₁, hcol e₂] at heq
    have hval : (idx (hT.posEndpoint r e₁.2)).val = (idx (hT.posEndpoint r e₂.2)).val :=
      Nat.add_right_cancel heq
    exact posEndpoint_injective hT r (idx.injective (Fin.ext hval))
  have hnot_free_T : ¬ C.IsRainbowFree T := fun hf ↦ hf embT hembT_rb
  have hnot_free₁ : ¬ C.IsRainbowFree H₁ := fun hf₁ ↦ hnot_free_T (hforall C hcnt hf₁)
  rw [EdgeLabeling.not_isRainbowFree_iff] at hnot_free₁
  obtain ⟨f, hf⟩ := hnot_free₁
  refine ⟨h₁.connected, fun u₀ c hc ↦ ?_⟩
  let γ : SimpleCycle H₁ := SimpleCycle.ofWalk c hc
  let Vγ : Finset W₁ := Finset.univ.filter fun w ↦ ∃ e ∈ γ.edges, w ∈ e
  have hγ_ne : γ.edges.Nonempty := by
    rw [← Finset.card_pos, ← SimpleCycle.length_def]
    have h3 := γ.three_le_length
    omega
  obtain ⟨e₀', he₀'⟩ := hγ_ne
  have hVγ_ne : Vγ.Nonempty := by
    obtain ⟨⟨a, b⟩, rfl⟩ := Sym2.mk_surjective e₀'
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, s(a, b), he₀', Sym2.mem_mk_left a b⟩⟩
  obtain ⟨w_max, hw_mem, hw_max⟩ := Finset.exists_max_image Vγ (fun w ↦ (f w).val) hVγ_ne
  have hw_ex : ∃ e ∈ γ.edges, w_max ∈ e := (Finset.mem_filter.mp hw_mem).2
  have hcard2 : (γ.edges.filter fun e ↦ w_max ∈ e).card = 2 :=
    γ.card_edges_incident_of_mem hw_ex
  have h1lt : 1 < (γ.edges.filter fun e ↦ w_max ∈ e).card := by rw [hcard2]; decide
  obtain ⟨e₁, he₁, e₂, he₂, hne₁₂⟩ := Finset.one_lt_card.mp h1lt
  rw [Finset.mem_filter] at he₁ he₂
  have hcol_wmax : ∀ {e : Sym2 W₁} (he_mem : e ∈ γ.edges), w_max ∈ e →
      EdgeLabeling.pullback C f.toHom ⟨e, γ.edges_subset_edgeSet he_mem⟩ = (f w_max).val := by
    intro e he_mem hw_in
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hw_in
    have hz_mem : z ∈ Vγ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ z, s(w_max, z), he_mem, Sym2.mem_mk_right w_max z⟩
    have hz_le : (f z).val ≤ (f w_max).val := hw_max z hz_mem
    change max (f w_max).val (f z).val = (f w_max).val
    exact max_eq_left hz_le
  have heq_col : EdgeLabeling.pullback C f.toHom ⟨e₁, γ.edges_subset_edgeSet he₁.1⟩ =
      EdgeLabeling.pullback C f.toHom ⟨e₂, γ.edges_subset_edgeSet he₂.1⟩ :=
    (hcol_wmax he₁.1 he₁.2).trans (hcol_wmax he₂.1 he₂.2).symm
  exact hne₁₂ (congrArg Subtype.val (hf heq_col))

/-- For all $H_1, H_2 \in \mathcal{H}$, $H_1 \le H_2$ implies $\dim H_1 \le \dim H_2$. -/
theorem cyclomaticNumber_le_of_rainbowPreorder {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (h₁ : IsInFamilyH H₁) (h₂ : IsInFamilyH H₂) (hle : RainbowPreorder H₁ H₂) :
    H₁.cyclomaticNumber ≤ H₂.cyclomaticNumber := by
  by_cases hT : H₂.IsTree
  · have hT₁ : H₁.IsTree := isTree_of_rainbowPreorder_isTree h₁ h₂ hT hle
    rw [hT₁.cyclomaticNumber_eq_zero, hT.cyclomaticNumber_eq_zero]
  · exact cyclomaticNumber_le_of_not_isTree_of_rainbowPreorder h₁ h₂ hT hle

end Papers.arxiv_2502_00667
