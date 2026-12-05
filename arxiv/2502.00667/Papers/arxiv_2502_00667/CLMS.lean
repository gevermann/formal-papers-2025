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

public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2502_00667.Invariants

import Mathlib.Tactic.FinCases

/-!
# Proper Supergraph Characterization (`Cui-Liu-Magnant-Saito`) and Boundary Witnesses

Formalizes the Cui-Liu-Magnant-Saito proper-supergraph characterization for the rainbow-forbidden
preorder on connected finite simple graphs (`arXiv:2502.00667`), together with order-$3$ boundary
cases and disconnected counterexamples on $\mathcal{H}_0$:
- `IsStrictSubgraph`: the proper subgraph relation $H_2 \subsetneq H_1$ (`H₂ ⊑ H₁ ∧
  IsEmpty (H₁ ≃g H₂)`), equivalent on finite graphs to `H₂ ⊑ H₁ ∧ ¬ (H₁ ⊑ H₂)`
  (`isStrictSubgraph_iff_isContained_and_not_isContained`);
- `rainbowPreorder_subdividedStar_starGraph` and `rainbowEquiv_subdividedStar_starGraph`: for
  every $k \ge 1$, $K_{1,k}^+ \le K_{1,k}$ and hence $K_{1,k}^+ \equiv K_{1,k}$;
- `not_rainbowPreorder_starGraph_succ`: for every $k \ge 2$, $K_{1,k+1} \not\le K_{1,k}$;
- `not_rainbowPreorder_Z1Graph_cycleGraph_three` and
  `not_rainbowPreorder_of_isStrictSubgraph_cycleGraph_three`: $Z_1 \not\le C_3$, and no connected
  proper supergraph $H \supsetneq C_3$ satisfies $H \le C_3$;
- `clms_connected_iff`: for connected finite graphs $H_1, H_2$ with $|V(H_2)| \ge 4$, both
  $H_2 \subsetneq H_1$ and $H_1 \le H_2$ hold iff $(H_1, H_2) \simeq (K_{1,k}^+, K_{1,k})$ for
  some $k \ge 3$, proved unconditionally under standard Lean axioms;
- `clms_disconnected_counterexample` and `clms_disconnected_path4_counterexample`: explicit
  disconnected counterexamples on $\mathcal{H}_0$ with $|V(H_2)| = 4$.

## Main declarations

- `Papers.arxiv_2502_00667.IsStrictSubgraph`,
  `Papers.arxiv_2502_00667.isStrictSubgraph_iff_isContained_and_not_isContained`,
  `Papers.arxiv_2502_00667.isStrictSubgraph_subdividedStar_starGraph`
- `Papers.arxiv_2502_00667.rainbowPreorder_subdividedStar_starGraph`,
  `Papers.arxiv_2502_00667.rainbowEquiv_subdividedStar_starGraph`
- `Papers.arxiv_2502_00667.not_rainbowPreorder_starGraph_succ`
- `Papers.arxiv_2502_00667.not_rainbowPreorder_Z1Graph_cycleGraph_three`,
  `Papers.arxiv_2502_00667.not_rainbowPreorder_of_isStrictSubgraph_cycleGraph_three`
- `Papers.arxiv_2502_00667.clms_connected_iff`
- `Papers.arxiv_2502_00667.clms_disconnected_counterexample`,
  `Papers.arxiv_2502_00667.clms_disconnected_path4_counterexample`

## Source correspondence

Corresponds to `rainbow_forbidden_for_arXiv.tex`
(`arXiv:2502.00667`), Section 1, Theorem `\label{clms}` (lines 277-284, citing Cui, Liu, Magnant,
Saito, *Discrete Math.* 344 (2021), 112267), and its applications at lines 900, 2106, 2330, 2382,
2419-2421, 2475, and 2484-2488.

## Formalization Notes

1. **Connectedness hypothesis in Theorem `\label{clms}` (lines 277-284)**: In Section 1, Theorem
   `\label{clms}` is stated on $\mathcal{H}_0$ (all finite simple graphs, lines 144-146) assuming
   only $|V(H_2)| \ge 4$. Without connectedness of both $H_1$ and $H_2$, the forward direction
   fails: $(H_1, H_2) = (C_4 \sqcup K_1, C_4)$ (`clms_disconnected_counterexample`) and
   $(H_1, H_2) = (P_4, 2K_2)$ (`clms_disconnected_path4_counterexample`) both satisfy
   $|V(H_2)| = 4$, $H_2 \subsetneq H_1$, and $H_1 \le H_2$, yet are not isomorphic to
   $(K_{1,k}^+, K_{1,k})$. Adding connectedness of $H_1$ and $H_2$ (matching Section 2 and the
   cited source) yields `clms_connected_iff`.
2. **Order-$3$ invocations at lines 900 and 2330**: At line 900 ($Z_1 \not\le C_3$) and line 2330
   (no connected $H \supsetneq C_3$ satisfies $H \le C_3$), the text cites Theorem `\label{clms}`
   with $H_2 = C_3$, which has $|V(C_3)| = 3 < 4$ (outside the $|V(H_2)| \ge 4$ hypothesis, where
   $(K_{1,2}^+, K_{1,2}) = (P_4, P_3)$ satisfies $P_3 \subsetneq P_4$ and $P_4 \le P_3$). Both
   order-$3$ statements hold for $C_3$ and are proved directly as
   `not_rainbowPreorder_Z1Graph_cycleGraph_three` and
   `not_rainbowPreorder_of_isStrictSubgraph_cycleGraph_three`.
-/

public section

namespace Papers.arxiv_2502_00667

open SimpleGraph

private lemma IsInFamilyH.connected {W : Type*} {H : SimpleGraph W} (hH : IsInFamilyH H) :
    H.Connected :=
  (isInFamilyH_iff.mp hH).1

private lemma copy_top_get_eq {W V K : Type*} (C : TopEdgeLabeling V K) {G : SimpleGraph W}
    (f : Copy G ⊤) {a b : W} {p q : V} (hab : G.Adj a b) (ha : f a = p) (hb : f b = q)
    (hpq : (⊤ : SimpleGraph V).Adj p q) :
    C.get (f a) (f b) (f.toHom.map_adj hab) = C.get p q hpq :=
  congrArg C (Subtype.ext (congrArg₂ (fun x y ↦ s(x, y)) ha hb))

private lemma card_image_copy_univ {W₁ W₂ : Type*} [Fintype W₁] [DecidableEq W₂]
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (f : Copy G₁ G₂) :
    (Finset.univ.image f).card = Fintype.card W₁ := by
  have hinj : Function.Injective (f : W₁ → W₂) := f.injective
  rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ]

/-! ### 1. Strict Subgraph Containment (`IsStrictSubgraph`) -/

/-- `IsStrictSubgraph H₂ H₁` ($H_2 \subsetneq H_1$) asserts that $H_2$ embeds as a (not
necessarily induced) subgraph into $H_1$, while $H_1$ and $H_2$ are not isomorphic. -/
def IsStrictSubgraph {W₁ W₂ : Type*} (H₂ : SimpleGraph W₂) (H₁ : SimpleGraph W₁) : Prop :=
  H₂ ⊑ H₁ ∧ IsEmpty (H₁ ≃g H₂)

/-- Definitional expansion of `IsStrictSubgraph`. -/
lemma isStrictSubgraph_def {W₁ W₂ : Type*} (H₂ : SimpleGraph W₂) (H₁ : SimpleGraph W₁) :
    IsStrictSubgraph H₂ H₁ = (H₂ ⊑ H₁ ∧ IsEmpty (H₁ ≃g H₂)) := by rfl

@[simp, grind =]
lemma isStrictSubgraph_iff {W₁ W₂ : Type*} {H₂ : SimpleGraph W₂} {H₁ : SimpleGraph W₁} :
    IsStrictSubgraph H₂ H₁ ↔ H₂ ⊑ H₁ ∧ IsEmpty (H₁ ≃g H₂) := by rfl

/-- `IsStrictSubgraph` is invariant under graph isomorphisms on both arguments. -/
theorem isStrictSubgraph_congr {W₁ W₂ W₃ W₄ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {H₃ : SimpleGraph W₃} {H₄ : SimpleGraph W₄}
    (e₂ : H₂ ≃g H₄) (e₁ : H₁ ≃g H₃) :
    IsStrictSubgraph H₂ H₁ ↔ IsStrictSubgraph H₄ H₃ := by
  refine ⟨fun ⟨hsub, hiso⟩ ↦ ⟨(isContained_congr e₂ e₁).mp hsub,
      ⟨fun f ↦ hiso.false (e₁.trans (f.trans e₂.symm))⟩⟩,
    fun ⟨hsub, hiso⟩ ↦ ⟨(isContained_congr e₂ e₁).mpr hsub,
      ⟨fun f ↦ hiso.false (e₁.symm.trans (f.trans e₂))⟩⟩⟩

private noncomputable def isoOfCopyCardEq {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (f : Copy G₁ G₂) (hV : Fintype.card W₁ = Fintype.card W₂)
    (hE : Nat.card G₁.edgeSet = Nat.card G₂.edgeSet) : G₁ ≃g G₂ := by
  classical
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hV⟩
  have hfE_bij : Function.Bijective f.mapEdgeSet := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hE
    exact (Fintype.bijective_iff_injective_and_card f.mapEdgeSet).mpr ⟨f.mapEdgeSet.injective, hE⟩
  refine ⟨Equiv.ofBijective f hf_bij, fun {u v} ↦ ⟨fun hadj ↦ ?_, fun hadj ↦ f.toHom.map_adj hadj⟩⟩
  obtain ⟨⟨e₀, he₀⟩, heq⟩ := hfE_bij.surjective ⟨s(f u, f v), hadj⟩
  induction e₀ using Sym2.ind with | _ a b =>
  have hsym : Sym2.map f s(a, b) = Sym2.map f s(u, v) := congrArg Subtype.val heq
  rwa [Sym2.map.injective f.injective hsym] at he₀

private noncomputable def isoOfCopyEdgeFinsetCardEq {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (f : Copy G₁ G₂) (hV : Fintype.card W₁ = Fintype.card W₂)
    (hE : G₁.edgeFinset.card = G₂.edgeFinset.card) : G₁ ≃g G₂ :=
  isoOfCopyCardEq f hV (by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_edgeSet, card_edgeSet, hE])

/-- Two finite simple graphs that mutually embed as subgraphs of one another are isomorphic. -/
theorem nonempty_iso_of_isContained_of_isContained {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (h₁₂ : H₁ ⊑ H₂) (h₂₁ : H₂ ⊑ H₁) : Nonempty (H₁ ≃g H₂) := by
  classical
  have := Fintype.ofFinite W₁; have := Fintype.ofFinite W₂
  obtain ⟨g⟩ := h₁₂; obtain ⟨f⟩ := h₂₁
  have hV : Fintype.card W₁ = Fintype.card W₂ :=
    le_antisymm (Fintype.card_le_of_injective g g.injective)
      (Fintype.card_le_of_injective f f.injective)
  have hE : Nat.card H₁.edgeSet = Nat.card H₂.edgeSet := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact le_antisymm (Fintype.card_le_of_injective g.mapEdgeSet g.mapEdgeSet.injective)
      (Fintype.card_le_of_injective f.mapEdgeSet f.mapEdgeSet.injective)
  exact ⟨isoOfCopyCardEq g hV hE⟩

/-- For finite simple graphs, `IsStrictSubgraph H₂ H₁` holds if and only if $H_2$ embeds into $H_1$
and $H_1$ does not embed into $H_2$. -/
theorem isStrictSubgraph_iff_isContained_and_not_isContained {W₁ W₂ : Type*}
    [Finite W₁] [Finite W₂] {H₂ : SimpleGraph W₂} {H₁ : SimpleGraph W₁} :
    IsStrictSubgraph H₂ H₁ ↔ H₂ ⊑ H₁ ∧ ¬ (H₁ ⊑ H₂) := by
  refine ⟨fun ⟨h₂₁, hiso⟩ ↦ ⟨h₂₁, fun h₁₂ ↦ ?_⟩,
    fun ⟨h₂₁, hn₁₂⟩ ↦ ⟨h₂₁, ⟨fun e ↦ hn₁₂ ⟨e.toCopy⟩⟩⟩⟩
  obtain ⟨e⟩ := nonempty_iso_of_isContained_of_isContained h₁₂ h₂₁
  exact hiso.false e

/-- For every $k \ge 1$, the star $K_{1,k}$ is a strict subgraph of $K_{1,k}^+$. -/
theorem isStrictSubgraph_subdividedStar_starGraph {k : ℕ} (hk : 1 ≤ k) :
    IsStrictSubgraph (starGraph (0 : Fin (k + 1))) (subdividedStar k) := by
  refine ⟨starGraph_isContained_subdividedStar hk, ⟨fun e ↦ ?_⟩⟩
  have h := Fintype.card_congr e.toEquiv
  rw [card_verts_subdividedStar hk, Fintype.card_fin] at h
  omega

/-! ### 2. Backward Direction: `subdividedStar k ≤ starGraph 0` and Equivalence -/

private lemma isRainbowCopy_copySubdividedStar {V K : Type*} {C : TopEdgeLabeling V K}
    {k : ℕ} (hk : 1 ≤ k) {r w : V} {u : Fin k → V}
    (hu_inj : Function.Injective u) (hur : ∀ i, u i ≠ r) (hwr : w ≠ r) (hwu : ∀ i, w ≠ u i)
    (her : ∀ i, (⊤ : SimpleGraph V).Adj r (u i))
    (hew : (⊤ : SimpleGraph V).Adj (u ⟨0, hk⟩) w)
    (hc_inj : Function.Injective (fun i : Fin k ↦ C.get r (u i) (her i)))
    (hbw : ∀ i : Fin k, C.get (u ⟨0, hk⟩) w hew ≠ C.get r (u i) (her i)) :
    C.IsRainbowGraphCopy (copySubdividedStar hk hu_inj hur hwr hwu her hew) := by
  let W_sub := Option (Σ i : Fin k, Fin (if i.val = 0 then 2 else 1))
  let g := copySubdividedStar hk hu_inj hur hwr hwu her hew
  let leafIdx : Fin k → W_sub := fun i ↦ some ⟨i, ⟨0, by split_ifs <;> omega⟩⟩
  let idxLast : W_sub := some ⟨⟨0, hk⟩, ⟨1, by simp⟩⟩
  have hedge_class : ∀ {x y : W_sub} (hxy : (subdividedStar k).Adj x y),
      (∃ i : Fin k, s(x, y) = s(none, leafIdx i) ∧
        C.get (g x) (g y) (g.toHom.map_adj hxy) = C.get r (u i) (her i)) ∨
      (s(x, y) = s(leafIdx ⟨0, hk⟩, idxLast) ∧
        C.get (g x) (g y) (g.toHom.map_adj hxy) = C.get (u ⟨0, hk⟩) w hew) := by
    rintro (⟨⟩ | ⟨i₁, ⟨j₁, hj₁⟩⟩) (⟨⟩ | ⟨i₂, ⟨j₂, hj₂⟩⟩) hxy
    · exact absurd hxy ((subdividedStar k).loopless.irrefl none)
    · simp only [spiderGraph_adj_none_some] at hxy
      obtain rfl : j₂ = 0 := hxy
      refine Or.inl ⟨i₂, rfl, congrArg C (Subtype.ext ?_)⟩
      change s(g none, g (leafIdx i₂)) = s(r, u i₂)
      rw [copySubdividedStar_none, copySubdividedStar_leaf]
    · simp only [spiderGraph_adj_some_none] at hxy
      obtain rfl : j₁ = 0 := hxy
      refine Or.inl ⟨i₁, Sym2.eq_swap, congrArg C (Subtype.ext ?_)⟩
      change s(g (leafIdx i₁), g none) = s(r, u i₁)
      rw [copySubdividedStar_leaf, copySubdividedStar_none, Sym2.eq_swap]
    · simp only [spiderGraph_adj_some_some] at hxy
      rcases hxy with ⟨hi, hj⟩
      rcases j₁ with _ | j₁ <;> rcases j₂ with _ | j₂
      · omega
      · obtain rfl : j₂ = 0 := by omega
        have hi2_0 : i₂.val = 0 := by by_contra hne; simp [hne] at hj₂
        have hx : (some ⟨i₁, ⟨0, hj₁⟩⟩ : W_sub) = leafIdx ⟨0, hk⟩ :=
          congrArg leafIdx (Fin.ext (by rw [hi, hi2_0]))
        have hy : (some ⟨i₂, ⟨1, hj₂⟩⟩ : W_sub) = idxLast := by
          cases i₂; dsimp at hi2_0; subst hi2_0; rfl
        refine Or.inr ⟨congrArg₂ (fun a b ↦ s(a, b)) hx hy, congrArg C (Subtype.ext ?_)⟩
        change s(g (some ⟨i₁, ⟨0, hj₁⟩⟩), g (some ⟨i₂, ⟨1, hj₂⟩⟩)) = s(u ⟨0, hk⟩, w)
        rw [hx, hy, copySubdividedStar_leaf, copySubdividedStar_last]
      · obtain rfl : j₁ = 0 := by omega
        have hi1_0 : i₁.val = 0 := by by_contra hne; simp [hne] at hj₁
        have hx : (some ⟨i₁, ⟨1, hj₁⟩⟩ : W_sub) = idxLast := by
          cases i₁; dsimp at hi1_0; subst hi1_0; rfl
        have hy : (some ⟨i₂, ⟨0, hj₂⟩⟩ : W_sub) = leafIdx ⟨0, hk⟩ :=
          congrArg leafIdx (Fin.ext (by rw [← hi, hi1_0]))
        refine Or.inr ⟨(congrArg₂ (fun a b ↦ s(a, b)) hx hy).trans Sym2.eq_swap,
          congrArg C (Subtype.ext ?_)⟩
        change s(g (some ⟨i₁, ⟨1, hj₁⟩⟩), g (some ⟨i₂, ⟨0, hj₂⟩⟩)) = s(u ⟨0, hk⟩, w)
        rw [hx, hy, copySubdividedStar_last, copySubdividedStar_leaf, Sym2.eq_swap]
      · have hi1_0 : i₁.val = 0 := by by_contra hne; simp [hne] at hj₁
        have hi2_0 : i₂.val = 0 := by by_contra hne; simp [hne] at hj₂
        simp [hi1_0] at hj₁; simp [hi2_0] at hj₂; omega
  rw [EdgeLabeling.isRainbowGraphCopy_iff_get]
  intro x₁ y₁ x₂ y₂ h₁ h₂ heq
  rcases hedge_class h₁ with ⟨i₁, hs₁, hc₁⟩ | ⟨hs₁, hc₁⟩ <;>
    rcases hedge_class h₂ with ⟨i₂, hs₂, hc₂⟩ | ⟨hs₂, hc₂⟩
  · rw [hs₁, hs₂, hc_inj (hc₁.symm.trans (heq.trans hc₂))]
  · exact absurd (hc₂.symm.trans (heq.symm.trans hc₁)) (hbw i₁)
  · exact absurd (hc₁.symm.trans (heq.trans hc₂)) (hbw i₂)
  · exact hs₁.trans hs₂.symm

private lemma not_isRainbowFree_subdividedStar_of_star_ne {V K : Type*}
    {C : TopEdgeLabeling V K} {k : ℕ} (hk : 1 ≤ k) {r : V}
    {u : Fin (k + 2) → V} (hu_inj : Function.Injective u)
    (hur : ∀ m, (⊤ : SimpleGraph V).Adj r (u m))
    (hc_inj : Function.Injective (fun m : Fin (k + 2) ↦ C.get r (u m) (hur m)))
    (hu01 : (⊤ : SimpleGraph V).Adj (u 0) (u ⟨1, by omega⟩))
    (hne0 : C.get (u 0) (u ⟨1, by omega⟩) hu01 ≠ C.get r (u 0) (hur 0)) :
    ¬ C.IsRainbowFree (subdividedStar k) := by
  classical
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  let b := C.get (u 0) (u ⟨1, by omega⟩) hu01
  let c : Fin (k' + 3) → K := fun m ↦ C.get r (u m) (hur m)
  let tailIdx : Fin (k' + 1) → Fin (k' + 3) := fun j ↦ ⟨j.val + 2, by omega⟩
  have htail_inj : Function.Injective tailIdx := fun j₁ j₂ h ↦ by
    have hv : j₁.val + 2 = j₂.val + 2 := congrArg Fin.val h; exact Fin.ext (by omega)
  let skip : Fin (k' + 1) :=
    if hex : ∃ j₀ : Fin (k' + 1), c (tailIdx j₀) = b then Classical.choose hex else 0
  have hskip_ne : ∀ t : Fin k', c (tailIdx (skip.succAbove t)) ≠ b := by
    intro t ht_eq; dsimp [skip] at ht_eq; split_ifs at ht_eq with hex
    · exact Fin.succAbove_ne _ t (htail_inj (hc_inj (ht_eq.trans (Classical.choose_spec hex).symm)))
    · exact hex ⟨_, ht_eq⟩
  let pickIdx : Fin (k' + 1) → Fin (k' + 3) := fun i ↦
    if hi : i.val = 0 then 0 else tailIdx (skip.succAbove ⟨i.val - 1, by omega⟩)
  have hpick_inj : Function.Injective pickIdx := by
    intro i₁ i₂ heq; dsimp [pickIdx] at heq; split_ifs at heq with h1 h2 h2
    · exact Fin.ext (by omega)
    · have hv : 0 = (skip.succAbove _).val + 2 := congrArg Fin.val heq; omega
    · have hv : (skip.succAbove _).val + 2 = 0 := congrArg Fin.val heq; omega
    · have hv : i₁.val - 1 = i₂.val - 1 :=
        congrArg Fin.val (Fin.succAbove_right_injective (htail_inj heq))
      exact Fin.ext (by omega)
  let u' : Fin (k' + 1) → V := fun i ↦ u (pickIdx i)
  have hu'_inj : Function.Injective u' := hu_inj.comp hpick_inj
  have hur' : ∀ i, u' i ≠ r := fun i ↦ Ne.symm (hur (pickIdx i))
  have hwr : u ⟨1, by omega⟩ ≠ r := Ne.symm (hur ⟨1, by omega⟩)
  have hwu' : ∀ i, u ⟨1, by omega⟩ ≠ u' i := by
    intro i heq; have hidx := hu_inj heq; dsimp [pickIdx] at hidx; split_ifs at hidx with hi
    · have hv : 1 = 0 := congrArg Fin.val hidx; omega
    · have hv : 1 = (skip.succAbove _).val + 2 := congrArg Fin.val hidx; omega
  have her' : ∀ i, (⊤ : SimpleGraph V).Adj r (u' i) := fun i ↦ hur (pickIdx i)
  have hp0 : pickIdx ⟨0, hk⟩ = 0 := by simp [pickIdx]
  have hew' : (⊤ : SimpleGraph V).Adj (u' ⟨0, hk⟩) (u ⟨1, by omega⟩) := by
    change u (pickIdx ⟨0, hk⟩) ≠ u ⟨1, by omega⟩; rw [hp0]; exact hu01
  have hc'_inj : Function.Injective (fun i : Fin (k' + 1) ↦ C.get r (u' i) (her' i)) :=
    hc_inj.comp hpick_inj
  have hbw : ∀ i : Fin (k' + 1), C.get (u' ⟨0, hk⟩) (u ⟨1, by omega⟩) hew' ≠
      C.get r (u' i) (her' i) := by
    intro i
    have hget_b : C.get (u' ⟨0, hk⟩) (u ⟨1, by omega⟩) hew' = b :=
      congrArg C (Subtype.ext (by
        change s(u (pickIdx ⟨0, hk⟩), u ⟨1, by omega⟩) = s(u 0, u ⟨1, by omega⟩); rw [hp0]))
    rw [hget_b]; change b ≠ c (pickIdx i); dsimp [pickIdx]; split_ifs with hi
    · exact hne0
    · exact (hskip_ne ⟨i.val - 1, by omega⟩).symm
  exact fun hfree ↦ hfree (copySubdividedStar hk hu'_inj hur' hwr hwu' her' hew')
    (isRainbowCopy_copySubdividedStar hk hu'_inj hur' hwr hwu' her' hew' hc'_inj hbw)

private lemma colorDegree_le_of_isRainbowFree_subdividedStar {V K : Type*} [Finite V]
    {C : TopEdgeLabeling V K} {k : ℕ} (hk : 1 ≤ k)
    (hfree : C.IsRainbowFree (subdividedStar k)) (r : V) :
    C.colorDegree r ≤ k + 1 := by
  classical
  have := Fintype.ofFinite V
  by_contra hgt
  have hdeg : k + 2 ≤ C.colorDegree r := by omega
  have hfin_inc : (C.incidentColorSet r).Finite := C.finite_incidentColorSet_of_finite r
  have hcard_finset : Fintype.card hfin_inc.toFinset = C.colorDegree r := by
    rw [Fintype.card_coe, EdgeLabeling.colorDegree_def, Set.ncard_eq_toFinset_card _ hfin_inc]
  let eqv := (Fintype.equivFinOfCardEq hcard_finset).symm
  let col : Fin (k + 2) → K := fun m ↦ (eqv ⟨m.val, lt_of_lt_of_le m.isLt hdeg⟩).1
  have hcol_inj : Function.Injective col := fun m₁ m₂ heq ↦ by
    have hsub : eqv ⟨m₁.val, lt_of_lt_of_le m₁.isLt hdeg⟩ =
        eqv ⟨m₂.val, lt_of_lt_of_le m₂.isLt hdeg⟩ := Subtype.ext heq
    have hfin := congrArg Fin.val (eqv.injective hsub)
    exact Fin.ext hfin
  have hcol_mem : ∀ m : Fin (k + 2),
      ∃ (z : V) (hz : (⊤ : SimpleGraph V).Adj r z), C.get r z hz = col m := fun m ↦
    EdgeLabeling.mem_incidentColorSet_iff.mp
      (hfin_inc.mem_toFinset.mp (eqv ⟨m.val, lt_of_lt_of_le m.isLt hdeg⟩).2)
  choose u hur hcol_eq using hcol_mem
  have hc_inj : Function.Injective (fun m : Fin (k + 2) ↦ C.get r (u m) (hur m)) :=
    fun m₁ m₂ heq ↦ hcol_inj ((hcol_eq m₁).symm.trans (heq.trans (hcol_eq m₂)))
  have hu_inj : Function.Injective u := fun m₁ m₂ heq ↦
    hc_inj (congrArg C (Subtype.ext (congrArg (fun z ↦ s(r, z)) heq)))
  have h01_idx : (0 : Fin (k + 2)) ≠ ⟨1, by omega⟩ := by
    intro h; have hv : 0 = 1 := congrArg Fin.val h; omega
  have hu01 : (⊤ : SimpleGraph V).Adj (u 0) (u ⟨1, by omega⟩) := hu_inj.ne h01_idx
  by_cases hne0 : C.get (u 0) (u ⟨1, by omega⟩) hu01 ≠ C.get r (u 0) (hur 0)
  · exact not_isRainbowFree_subdividedStar_of_star_ne hk hu_inj hur hc_inj hu01 hne0 hfree
  · push Not at hne0
    let σ := Equiv.swap (0 : Fin (k + 2)) ⟨1, by omega⟩
    let u₂ : Fin (k + 2) → V := u ∘ σ
    have hu₂_inj : Function.Injective u₂ := hu_inj.comp σ.injective
    have hur₂ : ∀ m, (⊤ : SimpleGraph V).Adj r (u₂ m) := fun m ↦ hur (σ m)
    have hc₂_inj : Function.Injective (fun m : Fin (k + 2) ↦ C.get r (u₂ m) (hur₂ m)) :=
      hc_inj.comp σ.injective
    have hu₂_0 : u₂ 0 = u ⟨1, by omega⟩ := by simp [u₂, σ]
    have hu₂_1 : u₂ ⟨1, by omega⟩ = u 0 := by simp [u₂, σ]
    have hu₂_01 : (⊤ : SimpleGraph V).Adj (u₂ 0) (u₂ ⟨1, by omega⟩) := hu₂_inj.ne h01_idx
    have hne0' : C.get (u₂ 0) (u₂ ⟨1, by omega⟩) hu₂_01 ≠ C.get r (u₂ 0) (hur₂ 0) := by
      have hsym_edge : C.get (u₂ 0) (u₂ ⟨1, by omega⟩) hu₂_01 =
          C.get (u 0) (u ⟨1, by omega⟩) hu01 :=
        congrArg C (Subtype.ext (by
          change s(u₂ 0, u₂ ⟨1, by omega⟩) = s(u 0, u ⟨1, by omega⟩)
          rw [hu₂_0, hu₂_1, Sym2.eq_swap]))
      have hsym_r : C.get r (u₂ 0) (hur₂ 0) = C.get r (u ⟨1, by omega⟩) (hur ⟨1, by omega⟩) :=
        congrArg C (Subtype.ext (congrArg (fun z ↦ s(r, z)) hu₂_0))
      rw [hsym_edge, hne0, hsym_r]; exact hc_inj.ne h01_idx
    exact not_isRainbowFree_subdividedStar_of_star_ne hk hu₂_inj hur₂ hc₂_inj hu₂_01 hne0' hfree

private lemma ncard_biUnion_finset_le {α β : Type*} (S : Finset α) (F : α → Set β) (B : ℕ)
    (hfin : ∀ x ∈ S, (F x).Finite) (hle : ∀ x ∈ S, (F x).ncard ≤ B) :
    (⋃ x ∈ (S : Set α), F x).Finite ∧ (⋃ x ∈ (S : Set α), F x).ncard ≤ S.card * B := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hU_fin, hU_le⟩ := ih (fun x hx ↦ hfin x (Finset.mem_insert_of_mem hx))
      (fun x hx ↦ hle x (Finset.mem_insert_of_mem hx))
    have hfa_fin : (F a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfa_le : (F a).ncard ≤ B := hle a (Finset.mem_insert_self a s)
    have heq_set : (⋃ x ∈ ((insert a s : Finset α) : Set α), F x) =
        F a ∪ ⋃ x ∈ (s : Set α), F x := by simp
    rw [heq_set, Finset.card_insert_of_notMem ha, Nat.succ_mul]
    have hle_u := Set.ncard_union_le (F a) (⋃ x ∈ (s : Set α), F x)
    exact ⟨hfa_fin.union hU_fin, by omega⟩

/-- For every $k \ge 1$, the subdivided star $K_{1,k}^+$ precedes the star $K_{1,k}$ in the
rainbow-forbidden preorder. -/
theorem rainbowPreorder_subdividedStar_starGraph {k : ℕ} (hk : 1 ≤ k) :
    RainbowPreorder (subdividedStar k) (starGraph (0 : Fin (k + 1))) := by
  rw [rainbowPreorder_iff]
  refine ⟨(k + 1) * (k + 1) + 1, by positivity, fun V _ C hcnt hfree ↦ ?_⟩
  classical
  rw [EdgeLabeling.isRainbowFree_iff]
  intro f hf
  let S : Finset V := Finset.univ.image f
  have hS_card : S.card = k + 1 := by dsimp [S]; rw [card_image_copy_univ, Fintype.card_fin]
  let bad : Set ℕ := ⋃ v ∈ (S : Set V), C.incidentColorSet v
  have hbad_bound : bad.Finite ∧ bad.ncard ≤ S.card * (k + 1) :=
    ncard_biUnion_finset_le S C.incidentColorSet (k + 1)
      (fun v _ ↦ C.finite_incidentColorSet_of_finite v)
      (fun v _ ↦ by
        rw [← EdgeLabeling.colorDegree_def]
        exact colorDegree_le_of_isRainbowFree_subdividedStar hk hfree v)
  have hex_good : ∃ b ∈ C.usedColors, b ∉ bad := by
    by_contra hsub_not; push Not at hsub_not
    have hle_nc : C.usedColors.ncard ≤ bad.ncard := Set.ncard_le_ncard hsub_not hbad_bound.1
    rw [← EdgeLabeling.colorCount_def] at hle_nc
    have hbad_le := hbad_bound.2; rw [hS_card] at hbad_le; omega
  obtain ⟨b, hb_used, hb_not_bad⟩ := hex_good
  obtain ⟨⟨s_xy, hxy⟩, hC_xy⟩ := EdgeLabeling.mem_usedColors_iff.mp hb_used
  induction s_xy using Sym2.ind with | _ x y =>
  have hxy_ne : x ≠ y := (⊤ : SimpleGraph V).mem_edgeSet.mp hxy
  have hget_xy : C.get x y hxy_ne = b := hC_xy
  have hmem_bad_of_adj : ∀ {z₁ z₂ : V} (hz : (⊤ : SimpleGraph V).Adj z₁ z₂),
      z₁ ∈ S → C.get z₁ z₂ hz ∈ bad := fun hz hz₁ ↦
    Set.mem_biUnion (Finset.mem_coe.mpr hz₁) (C.mem_incidentColorSet_of_adj hz)
  have hx_not_S : x ∉ S := fun hxS ↦ hb_not_bad (hget_xy ▸ hmem_bad_of_adj hxy_ne hxS)
  have hy_not_S : y ∉ S := fun hyS ↦ by
    have hswap : C.get y x hxy_ne.symm = b :=
      (congrArg C (Subtype.ext Sym2.eq_swap)).trans hget_xy
    exact hb_not_bad (hswap ▸ hmem_bad_of_adj hxy_ne.symm hyS)
  let r : V := f 0
  have hr_mem_S : r ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ 0)
  let u : Fin k → V := fun i ↦ f ⟨i.val + 1, by omega⟩
  have hu_mem_S : ∀ i : Fin k, u i ∈ S := fun i ↦ Finset.mem_image_of_mem f (Finset.mem_univ _)
  have hu_inj : Function.Injective u := fun i₁ i₂ heq ↦ by
    have hv : i₁.val + 1 = i₂.val + 1 := congrArg Fin.val (f.injective heq)
    exact Fin.ext (by omega)
  have hstar_adj : ∀ i : Fin k, (starGraph (0 : Fin (k + 1))).Adj 0 ⟨i.val + 1, by omega⟩ :=
    fun i ↦ starGraph_adj.mpr
      ⟨fun h ↦ by have hv : 0 = i.val + 1 := congrArg Fin.val h; omega, Or.inl rfl⟩
  have her : ∀ i : Fin k, (⊤ : SimpleGraph V).Adj r (u i) :=
    fun i ↦ f.toHom.map_adj (hstar_adj i)
  have hc_inj : Function.Injective (fun i : Fin k ↦ C.get r (u i) (her i)) := by
    intro i₁ i₂ heq
    have hs := (EdgeLabeling.isRainbowGraphCopy_iff_get.mp hf) (hstar_adj i₁) (hstar_adj i₂) heq
    rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨h1, _⟩
    · have hv : i₁.val + 1 = i₂.val + 1 := congrArg Fin.val h2; exact Fin.ext (by omega)
    · have hv : 0 = i₂.val + 1 := congrArg Fin.val h1; omega
  have hrx : (⊤ : SimpleGraph V).Adj r x := fun h ↦ hx_not_S (h ▸ hr_mem_S)
  let c_rx := C.get r x hrx
  let m₀ : Fin k :=
    if hex_m : ∃ m : Fin k, c_rx = C.get r (u m) (her m) then Classical.choose hex_m else ⟨0, hk⟩
  let σ : Equiv.Perm (Fin k) := Equiv.swap (⟨0, hk⟩ : Fin k) m₀
  let u' : Fin k → V := fun i ↦ if i = ⟨0, hk⟩ then x else u (σ i)
  have hu'_inj : Function.Injective u' := by
    intro i₁ i₂ heq; dsimp [u'] at heq; split_ifs at heq with h1 h2 h2
    · exact h1.trans h2.symm
    · exact absurd (heq ▸ hu_mem_S (σ i₂)) hx_not_S
    · exact absurd (heq.symm ▸ hu_mem_S (σ i₁)) hx_not_S
    · exact σ.injective (hu_inj heq)
  have hur' : ∀ i : Fin k, u' i ≠ r := fun i ↦ by
    dsimp [u']; split_ifs with hi
    · exact Ne.symm hrx
    · exact Ne.symm (her (σ i))
  have hyr : y ≠ r := fun h ↦ hy_not_S (h ▸ hr_mem_S)
  have hyu' : ∀ i : Fin k, y ≠ u' i := fun i ↦ by
    dsimp [u']; split_ifs with hi
    · exact hxy_ne.symm
    · exact fun h ↦ hy_not_S (h ▸ hu_mem_S (σ i))
  have her' : ∀ i : Fin k, (⊤ : SimpleGraph V).Adj r (u' i) := fun i ↦ (hur' i).symm
  have hew' : (⊤ : SimpleGraph V).Adj (u' ⟨0, hk⟩) y := by simp [u', hxy_ne]
  have hc_ne_rx : ∀ i : Fin k, i ≠ ⟨0, hk⟩ → C.get r (u (σ i)) (her (σ i)) ≠ c_rx := by
    intro i hi heq
    have hσ_ne : σ i ≠ m₀ := by
      have h0 : σ ⟨0, hk⟩ = m₀ := Equiv.swap_apply_left _ _
      exact fun hm ↦ hi (σ.injective (hm.trans h0.symm))
    dsimp [m₀] at hσ_ne; split_ifs at hσ_ne with hex_m
    · exact hσ_ne (hc_inj (heq.trans (Classical.choose_spec hex_m)))
    · exact hex_m ⟨σ i, heq.symm⟩
  have hc'_inj : Function.Injective (fun i : Fin k ↦ C.get r (u' i) (her' i)) := by
    intro i₁ i₂ heq; dsimp at heq
    have hc_u' : ∀ i : Fin k, i ≠ ⟨0, hk⟩ →
        C.get r (u' i) (her' i) = C.get r (u (σ i)) (her (σ i)) := fun i hi ↦
      congrArg C (Subtype.ext (by change s(r, u' i) = s(r, u (σ i)); simp [u', hi]))
    have hc_0 : C.get r (u' ⟨0, hk⟩) (her' ⟨0, hk⟩) = c_rx :=
      congrArg C (Subtype.ext (by change s(r, u' ⟨0, hk⟩) = s(r, x); simp [u']))
    by_cases h1 : i₁ = ⟨0, hk⟩ <;> by_cases h2 : i₂ = ⟨0, hk⟩
    · exact h1.trans h2.symm
    · exact absurd ((hc_u' i₂ h2).symm.trans ((h1 ▸ heq).symm.trans hc_0)) (hc_ne_rx i₂ h2)
    · exact absurd ((hc_u' i₁ h1).symm.trans ((h2 ▸ heq).trans hc_0)) (hc_ne_rx i₁ h1)
    · exact σ.injective (hc_inj ((hc_u' i₁ h1).symm.trans (heq.trans (hc_u' i₂ h2))))
  have hbw : ∀ i : Fin k, C.get (u' ⟨0, hk⟩) y hew' ≠ C.get r (u' i) (her' i) := by
    intro i heq
    have hget_b : C.get (u' ⟨0, hk⟩) y hew' = b :=
      (congrArg C (Subtype.ext (by change s(u' ⟨0, hk⟩, y) = s(x, y); simp [u']))).trans hget_xy
    exact hb_not_bad (hget_b ▸ heq ▸ hmem_bad_of_adj (her' i) hr_mem_S)
  exact hfree (copySubdividedStar hk hu'_inj hur' hyr hyu' her' hew')
    (isRainbowCopy_copySubdividedStar hk hu'_inj hur' hyr hyu' her' hew' hc'_inj hbw)

/-- For every $k \ge 1$, the subdivided star $K_{1,k}^+$ and the star $K_{1,k}$ are equivalent
under mutual rainbow-forbidden implication (`RainbowEquiv`). -/
theorem rainbowEquiv_subdividedStar_starGraph {k : ℕ} (hk : 1 ≤ k) :
    RainbowEquiv (subdividedStar k) (starGraph (0 : Fin (k + 1))) :=
  rainbowEquiv_iff.mpr
    ⟨rainbowPreorder_subdividedStar_starGraph hk,
      RainbowPreorder.of_isContained (starGraph_isContained_subdividedStar hk)⟩

/-! ### 3. Auxiliary Host Coloring and Non-Implication Witnesses (`K_{1,k+1} ≰ K_{1,k}`,
`Z_1 ≰ C_3`) -/

private abbrev clmsPalette (W₂ : Type*) (m : ℕ) : Type _ :=
  Option (Sym2 W₂ ⊕ Fin m)

private def clmsColorPair {W₂ : Type*} [DecidableEq W₂] (H₂ : SimpleGraph W₂)
    [DecidableRel H₂.Adj] (e₁ : Sym2 W₂) (m : ℕ) :
    (W₂ ⊕ (Fin m × Bool)) → (W₂ ⊕ (Fin m × Bool)) → clmsPalette W₂ m
  | .inl x, .inl y => if H₂.Adj x y ∧ s(x, y) ≠ e₁ then some (.inl s(x, y)) else none
  | .inr u, .inr v => if u.1 = v.1 ∧ u.2 ≠ v.2 then some (.inr u.1) else none
  | .inl _, .inr _ => none
  | .inr _, .inl _ => none

private def clmsColorSym2 {W₂ : Type*} [DecidableEq W₂] (H₂ : SimpleGraph W₂)
    [DecidableRel H₂.Adj] (e₁ : Sym2 W₂) (m : ℕ) :
    Sym2 (W₂ ⊕ (Fin m × Bool)) → clmsPalette W₂ m :=
  Sym2.lift ⟨clmsColorPair H₂ e₁ m, by
    rintro (x | u) (y | v)
    · dsimp [clmsColorPair]
      have hiff : (H₂.Adj x y ∧ s(x, y) ≠ e₁) ↔ (H₂.Adj y x ∧ s(y, x) ≠ e₁) := by
        rw [H₂.adj_comm, Sym2.eq_swap]
      by_cases h : H₂.Adj x y ∧ s(x, y) ≠ e₁
      · have h' := hiff.mp h; simp [h, h', Sym2.eq_swap]
      · have h' : ¬ (H₂.Adj y x ∧ s(y, x) ≠ e₁) := fun hc ↦ h (hiff.mpr hc); simp [h, h']
    · rfl
    · rfl
    · dsimp [clmsColorPair]
      by_cases h1 : u.1 = v.1
      · rw [h1]; by_cases h2 : u.2 = v.2 <;> simp [h2, eq_comm]
      · have h1' : v.1 ≠ u.1 := Ne.symm h1; simp [h1, h1']⟩

private abbrev clmsLabeling {W₂ : Type*} [DecidableEq W₂] (H₂ : SimpleGraph W₂)
    [DecidableRel H₂.Adj] (e₁ : Sym2 W₂) (m : ℕ) :
    TopEdgeLabeling (W₂ ⊕ (Fin m × Bool)) (clmsPalette W₂ m) :=
  EdgeLabeling.ofSym2 ⊤ (clmsColorSym2 H₂ e₁ m)

private lemma clmsLabeling_get_inl_inl {W₂ : Type*} [DecidableEq W₂] (H₂ : SimpleGraph W₂)
    [DecidableRel H₂.Adj] (e₁ : Sym2 W₂) (m : ℕ) {x y : W₂}
    (h : (⊤ : SimpleGraph (W₂ ⊕ (Fin m × Bool))).Adj (.inl x) (.inl y)) :
    (clmsLabeling H₂ e₁ m).get (.inl x) (.inl y) h =
      if H₂.Adj x y ∧ s(x, y) ≠ e₁ then some (.inl s(x, y)) else none :=
  EdgeLabeling.ofSym2_get ⊤ (clmsColorSym2 H₂ e₁ m) h

private lemma clmsLabeling_get_inr_inr {W₂ : Type*} [DecidableEq W₂] (H₂ : SimpleGraph W₂)
    [DecidableRel H₂.Adj] (e₁ : Sym2 W₂) (m : ℕ) {u v : Fin m × Bool}
    (h : (⊤ : SimpleGraph (W₂ ⊕ (Fin m × Bool))).Adj (.inr u) (.inr v)) :
    (clmsLabeling H₂ e₁ m).get (.inr u) (.inr v) h =
      if u.1 = v.1 ∧ u.2 ≠ v.2 then some (.inr u.1) else none :=
  EdgeLabeling.ofSym2_get ⊤ (clmsColorSym2 H₂ e₁ m) h

private lemma clmsLabeling_get_inl_inr {W₂ : Type*} [DecidableEq W₂] (H₂ : SimpleGraph W₂)
    [DecidableRel H₂.Adj] (e₁ : Sym2 W₂) (m : ℕ) {x : W₂} {y : Fin m × Bool}
    (h : (⊤ : SimpleGraph (W₂ ⊕ (Fin m × Bool))).Adj (.inl x) (.inr y)) :
    (clmsLabeling H₂ e₁ m).get (.inl x) (.inr y) h = none :=
  EdgeLabeling.ofSym2_get ⊤ (clmsColorSym2 H₂ e₁ m) h

private lemma clmsLabeling_get_inr_inl {W₂ : Type*} [DecidableEq W₂] (H₂ : SimpleGraph W₂)
    [DecidableRel H₂.Adj] (e₁ : Sym2 W₂) (m : ℕ) {y : Fin m × Bool} {x : W₂}
    (h : (⊤ : SimpleGraph (W₂ ⊕ (Fin m × Bool))).Adj (.inr y) (.inl x)) :
    (clmsLabeling H₂ e₁ m).get (.inr y) (.inl x) h = none :=
  EdgeLabeling.ofSym2_get ⊤ (clmsColorSym2 H₂ e₁ m) h

private lemma le_colorCount_clmsLabeling {W₂ : Type*} [Finite W₂] [DecidableEq W₂]
    (H₂ : SimpleGraph W₂) [DecidableRel H₂.Adj] (e₁ : Sym2 W₂) (m : ℕ) :
    m ≤ (clmsLabeling H₂ e₁ m).colorCount := by
  let C := clmsLabeling H₂ e₁ m
  refine C.le_colorCount_of_injective_fin C.finite_usedColors
    (fun j : Fin m ↦ some (.inr j)) (fun _ _ hij ↦ Sum.inr.inj (Option.some.inj hij)) (fun j ↦ ?_)
  have hne : ((.inr (j, false) : W₂ ⊕ (Fin m × Bool)) ≠ .inr (j, true)) := by simp
  refine ⟨⟨s(.inr (j, false), .inr (j, true)), hne⟩, ?_⟩
  change clmsColorPair H₂ e₁ m (.inr (j, false)) (.inr (j, true)) = some (.inr j)
  simp [clmsColorPair]

private lemma not_isRainbowFree_clmsLabeling {W₂ : Type*} [DecidableEq W₂]
    (H₂ : SimpleGraph W₂) [DecidableRel H₂.Adj] {e₁ : Sym2 W₂}
    (m : ℕ) : ¬ (clmsLabeling H₂ e₁ m).IsRainbowFree H₂ := by
  let C := clmsLabeling H₂ e₁ m
  let embX : Copy H₂ (⊤ : SimpleGraph (W₂ ⊕ (Fin m × Bool))) :=
    ⟨⟨Sum.inl, fun h ↦ Sum.inl_injective.ne h.ne⟩, Sum.inl_injective⟩
  have hembX_rb : C.IsRainbowGraphCopy embX := by
    rw [EdgeLabeling.isRainbowGraphCopy_iff_get]
    intro x₁ y₁ x₂ y₂ h₁₂ h₂₂ heq
    change clmsColorPair H₂ e₁ m (.inl x₁) (.inl y₁) =
      clmsColorPair H₂ e₁ m (.inl x₂) (.inl y₂) at heq
    simp only [clmsColorPair, h₁₂, h₂₂, true_and] at heq
    split_ifs at heq with hn₁ hn₂ hn₂
    · exact Sum.inl.inj (Option.some.inj heq)
    · push Not at hn₁ hn₂; exact hn₁.trans hn₂.symm
  exact fun hfree ↦ hfree embX hembX_rb

private lemma colorDegree_clmsLabeling_inr_le_two {W₂ : Type*} [DecidableEq W₂]
    (H₂ : SimpleGraph W₂) [DecidableRel H₂.Adj] (e₁ : Sym2 W₂) (m : ℕ) (y : Fin m × Bool) :
    (clmsLabeling H₂ e₁ m).colorDegree (.inr y) ≤ 2 := by
  let T : Finset (clmsPalette W₂ m) := {none, some (.inr y.1)}
  have hsub : (clmsLabeling H₂ e₁ m).incidentColorSet (.inr y) ⊆ (T : Set (clmsPalette W₂ m)) := by
    intro c hc
    obtain ⟨z, hz, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hc
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    rcases z with j | y'
    · rw [clmsLabeling_get_inr_inl]; exact Or.inl rfl
    · rw [clmsLabeling_get_inr_inr]
      split_ifs with hcond
      · exact Or.inr rfl
      · exact Or.inl rfl
  rw [EdgeLabeling.colorDegree_def]
  exact (Set.ncard_le_ncard hsub T.finite_toSet).trans
    (by rw [Set.ncard_coe_finset]; exact Finset.card_le_two)

private lemma colorDegree_clmsLabeling_inl_bounds {W₂ : Type*} [Fintype W₂] [DecidableEq W₂]
    (H₂ : SimpleGraph W₂) [DecidableRel H₂.Adj] (e₁ : Sym2 W₂) (m : ℕ) (x : W₂) :
    (clmsLabeling H₂ e₁ m).colorDegree (.inl x) ≤ H₂.degree x + 1 ∧
    ((∃ x' : W₂, H₂.Adj x x' ∧ s(x, x') = e₁) →
      (clmsLabeling H₂ e₁ m).colorDegree (.inl x) ≤ H₂.degree x) := by
  let N_filt := (H₂.neighborFinset x).filter fun j ↦ s(x, j) ≠ e₁
  let T : Finset (clmsPalette W₂ m) := insert none (N_filt.image fun j ↦ some (.inl s(x, j)))
  have hsub : (clmsLabeling H₂ e₁ m).incidentColorSet (.inl x) ⊆
      (T : Set (clmsPalette W₂ m)) := by
    intro c hc
    obtain ⟨z, hz, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hc
    rw [Finset.mem_coe, Finset.mem_insert]
    rcases z with j | y'
    · rw [clmsLabeling_get_inl_inl]
      split_ifs with hcond
      · exact Or.inr (Finset.mem_image.mpr
          ⟨j, Finset.mem_filter.mpr ⟨(mem_neighborFinset H₂ x j).mpr hcond.1, hcond.2⟩, rfl⟩)
      · exact Or.inl rfl
    · rw [clmsLabeling_get_inl_inr]; exact Or.inl rfl
  have hcdeg_T : (clmsLabeling H₂ e₁ m).colorDegree (.inl x) ≤ T.card := by
    rw [EdgeLabeling.colorDegree_def]
    exact (Set.ncard_le_ncard hsub T.finite_toSet).trans (by rw [Set.ncard_coe_finset])
  have hT_le_filt : T.card ≤ N_filt.card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
  have hfilt_le : N_filt.card ≤ H₂.degree x :=
    (Finset.card_filter_le _ _).trans (by rw [card_neighborFinset_eq_degree])
  refine ⟨hcdeg_T.trans (hT_le_filt.trans (by omega)), ?_⟩
  rintro ⟨x', hx'_adj, hx'_eq⟩
  have hsub_er : N_filt ⊆ (H₂.neighborFinset x).erase x' := fun j hj ↦ by
    obtain ⟨hj_nbr, hj_ne⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_erase.mpr ⟨fun h ↦ hj_ne (h ▸ hx'_eq), hj_nbr⟩
  have hx'_mem : x' ∈ H₂.neighborFinset x := (mem_neighborFinset H₂ x x').mpr hx'_adj
  have hcard_er : ((H₂.neighborFinset x).erase x').card = H₂.degree x - 1 := by
    rw [Finset.card_erase_of_mem hx'_mem, card_neighborFinset_eq_degree]
  have hdeg_pos : 1 ≤ H₂.degree x := by
    rw [← card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨x', hx'_mem⟩
  have hfilt_lt := Finset.card_le_card hsub_er
  omega

/-- For every $k \ge 2$, the star $K_{1,k+1}$ does not precede $K_{1,k}$ in the rainbow-forbidden
preorder. -/
theorem not_rainbowPreorder_starGraph_succ {k : ℕ} (hk : 2 ≤ k) :
    ¬ RainbowPreorder (starGraph (0 : Fin (k + 2))) (starGraph (0 : Fin (k + 1))) := by
  apply not_rainbowPreorder_of_forall_finite
  intro t _
  let H₂ := starGraph (0 : Fin (k + 1))
  let i₁ : Fin (k + 1) := ⟨1, by omega⟩
  let e₁ : Sym2 (Fin (k + 1)) := s(0, i₁)
  have hadj_01 : H₂.Adj 0 i₁ := starGraph_adj.mpr
    ⟨fun h ↦ by have hv : 0 = 1 := congrArg Fin.val h; omega, Or.inl rfl⟩
  let C := clmsLabeling H₂ e₁ t
  refine ⟨Fin (k + 1) ⊕ (Fin t × Bool), inferInstance, clmsPalette (Fin (k + 1)) t, C,
    le_colorCount_clmsLabeling H₂ e₁ t, ?_, not_isRainbowFree_clmsLabeling H₂ t⟩
  apply EdgeLabeling.IsRainbowFree.of_maxColorDegree_lt_maxDegree
  have hmax_deg : k + 1 ≤ (starGraph (0 : Fin (k + 2))).maxDegree := by
    have hdeg0 : (starGraph (0 : Fin (k + 2))).degree 0 = k + 1 := by
      rw [degree_starGraph_center, Fintype.card_fin]; omega
    exact hdeg0 ▸ (starGraph (0 : Fin (k + 2))).degree_le_maxDegree 0
  have hmax_cdeg : C.maxColorDegree ≤ k := by
    rw [EdgeLabeling.maxColorDegree_le_iff]
    rintro (x | y)
    · by_cases hx0 : x = 0
      · subst hx0
        have hdeg0 : H₂.degree 0 = k := by
          rw [degree_starGraph_center, Fintype.card_fin]; omega
        exact ((colorDegree_clmsLabeling_inl_bounds H₂ e₁ t 0).2 ⟨i₁, hadj_01, rfl⟩).trans hdeg0.le
      · have hdegx : H₂.degree x = 1 := degree_starGraph_of_ne_center hx0
        exact ((colorDegree_clmsLabeling_inl_bounds H₂ e₁ t x).1).trans (by omega)
    · exact (colorDegree_clmsLabeling_inr_le_two H₂ e₁ t y).trans hk
  omega

/-- $Z_1$ (`Z1Graph`, a triangle with one pendant edge) does not precede $C_3$ (`cycleGraph 3`) in
the rainbow-forbidden preorder. -/
theorem not_rainbowPreorder_Z1Graph_cycleGraph_three :
    ¬ RainbowPreorder Z1Graph (cycleGraph 3) := by
  apply not_rainbowPreorder_of_forall_finite
  intro t _
  let H₂ := cycleGraph 3
  let e₁ : Sym2 (Fin 3) := s(0, 1)
  have hadj01_C3 : H₂.Adj 0 1 := by decide
  let V := Fin 3 ⊕ (Fin t × Bool)
  let C := clmsLabeling H₂ e₁ t
  refine ⟨V, inferInstance, clmsPalette (Fin 3) t, C,
    le_colorCount_clmsLabeling H₂ e₁ t, ?_, not_isRainbowFree_clmsLabeling H₂ t⟩
  rw [EdgeLabeling.isRainbowFree_iff]
  intro f hf
  have hdeg_Z1_0 : Z1Graph.degree 0 = 3 := by decide
  have hcdeg_f0 : 3 ≤ C.colorDegree (f 0) := by
    have h := hf.degree_le_colorDegree 0 (C.finite_incidentColorSet_of_finite (f 0)); omega
  have hcdeg_le2 : ∀ v : V, v ≠ .inl 2 → C.colorDegree v ≤ 2 := by
    rintro (x | y) hne
    · fin_cases x
      · have hd0 : H₂.degree 0 = 2 := by decide
        exact ((colorDegree_clmsLabeling_inl_bounds H₂ e₁ t 0).2 ⟨1, hadj01_C3, rfl⟩).trans hd0.le
      · have hd1 : H₂.degree 1 = 2 := by decide
        exact ((colorDegree_clmsLabeling_inl_bounds H₂ e₁ t 1).2
          ⟨0, hadj01_C3.symm, Sym2.eq_swap⟩).trans hd1.le
      · exact absurd rfl hne
    · exact colorDegree_clmsLabeling_inr_le_two H₂ e₁ t y
  have hf0 : f 0 = .inl 2 := by by_contra hne; have := hcdeg_le2 (f 0) hne; omega
  have ha01 : Z1Graph.Adj 0 1 := by decide
  have ha02 : Z1Graph.Adj 0 2 := by decide
  have ha03 : Z1Graph.Adj 0 3 := by decide
  have ha12 : Z1Graph.Adj 1 2 := by decide
  have hnone_unique : ∀ {u₁ v₁ u₂ v₂ : Fin 4} (h₁ : Z1Graph.Adj u₁ v₁) (h₂ : Z1Graph.Adj u₂ v₂),
      C.get (f u₁) (f v₁) (f.toHom.map_adj h₁) = none →
      C.get (f u₂) (f v₂) (f.toHom.map_adj h₂) = none → s(u₁, v₁) = s(u₂, v₂) :=
    fun h₁ h₂ hn₁ hn₂ ↦ (EdgeLabeling.isRainbowGraphCopy_iff_get.mp hf) h₁ h₂ (hn₁.trans hn₂.symm)
  have hget2_inr : ∀ {i : Fin 4} (hi : Z1Graph.Adj 0 i) (y : Fin t × Bool),
      f i = .inr y → C.get (f 0) (f i) (f.toHom.map_adj hi) = none := fun hi y hfi ↦ by
    rw [copy_top_get_eq C f hi hf0 hfi (by simp), clmsLabeling_get_inl_inr]
  rcases hf1 : f 1 with j₁ | y₁ <;> rcases hf2 : f 2 with j₂ | y₂
  · have hj₁_ne2 : j₁ ≠ 2 := fun h ↦
      (by decide : (1 : Fin 4) ≠ 0) (f.injective (hf1.trans ((congrArg Sum.inl h).trans hf0.symm)))
    have hj₂_ne2 : j₂ ≠ 2 := fun h ↦
      (by decide : (2 : Fin 4) ≠ 0) (f.injective (hf2.trans ((congrArg Sum.inl h).trans hf0.symm)))
    have hj₁₂_ne : j₁ ≠ j₂ := fun h ↦
      (by decide : (1 : Fin 4) ≠ 2) (f.injective (hf1.trans ((congrArg Sum.inl h).trans hf2.symm)))
    have hs12 : s(j₁, j₂) = e₁ := by
      fin_cases j₁ <;> fin_cases j₂ <;>
        first | exact absurd rfl hj₁_ne2 | exact absurd rfl hj₂_ne2 |
          exact absurd rfl hj₁₂_ne | rfl | exact Sym2.eq_swap
    have hc12_none : C.get (f 1) (f 2) (f.toHom.map_adj ha12) = none := by
      rw [copy_top_get_eq C f ha12 hf1 hf2 (Sum.inl_injective.ne hj₁₂_ne), clmsLabeling_get_inl_inl]
      simp [hs12]
    have ⟨y₃, hf3⟩ : ∃ y₃, f 3 = .inr y₃ := by
      rcases hf3 : f 3 with j₃ | y₃
      · exfalso
        let g4 : Fin 4 → Fin 3 := ![2, j₁, j₂, j₃]
        have hg4 : ∀ i : Fin 4, (.inl (g4 i) : V) = f i := fun i ↦ by
          fin_cases i
          · exact hf0.symm
          · exact hf1.symm
          · exact hf2.symm
          · exact hf3.symm
        have hg4_inj : Function.Injective g4 := fun a b hab ↦
          f.injective ((hg4 a).symm.trans ((congrArg Sum.inl hab).trans (hg4 b)))
        have hle43 := Fintype.card_le_of_injective g4 hg4_inj
        simp at hle43
      · exact ⟨y₃, rfl⟩
    exact absurd (hnone_unique ha12 ha03 hc12_none (hget2_inr ha03 y₃ hf3)) (by decide)
  · have hc12_none : C.get (f 1) (f 2) (f.toHom.map_adj ha12) = none := by
      rw [copy_top_get_eq C f ha12 hf1 hf2 (by simp), clmsLabeling_get_inl_inr]
    exact absurd (hnone_unique ha02 ha12 (hget2_inr ha02 y₂ hf2) hc12_none) (by decide)
  · have hc12_none : C.get (f 1) (f 2) (f.toHom.map_adj ha12) = none := by
      rw [copy_top_get_eq C f ha12 hf1 hf2 (by simp), clmsLabeling_get_inr_inl]
    exact absurd (hnone_unique ha01 ha12 (hget2_inr ha01 y₁ hf1) hc12_none) (by decide)
  · exact absurd (hnone_unique ha01 ha02 (hget2_inr ha01 y₁ hf1) (hget2_inr ha02 y₂ hf2))
      (by decide)

/-! ### 4. Pendant-Extension Reduction and Connected Characterization (`Theorem \ref{clms}`) -/

private lemma card_verts_and_edges_eq_add_one_of_isStrictSubgraph_of_rainbowPreorder
    {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (h₁ : IsInFamilyH H₁) (h₂ : IsInFamilyH H₂)
    (hsub : IsStrictSubgraph H₂ H₁) (hle : RainbowPreorder H₁ H₂) :
    Fintype.card W₁ = Fintype.card W₂ + 1 ∧ H₁.edgeFinset.card = H₂.edgeFinset.card + 1 := by
  have hcyc_le₁ := cyclomaticNumber_le_of_isContained hsub.1
  have hcyc_le₂ := cyclomaticNumber_le_of_rainbowPreorder h₁ h₂ hle
  have hc₁ := h₁.connected.cyclomaticNumber_add_card_verts
  have hc₂ := h₂.connected.cyclomaticNumber_add_card_verts
  obtain ⟨g⟩ := hsub.1
  have hV_le := Fintype.card_le_of_injective g g.injective
  have hV_ne : Fintype.card W₁ ≠ Fintype.card W₂ := fun hV_eq ↦
    hsub.2.false (isoOfCopyEdgeFinsetCardEq g hV_eq.symm (by omega)).symm
  have hE_le := card_edgeFinset_le_add_one_of_rainbowPreorder h₁ h₂ hle
  omega

private lemma exists_unique_outside_and_adj_copy {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    [DecidableEq W₁] {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (hconn₁ : H₁.Connected) (hconn₂ : H₂.Connected)
    (g : Copy H₂ H₁) (hV : Fintype.card W₁ = Fintype.card W₂ + 1) :
    ∃ (w₁ : W₁) (v₂ : W₂),
      w₁ ∉ Finset.univ.image g ∧
      (∀ z : W₁, z ≠ w₁ → z ∈ Finset.univ.image g) ∧ H₁.Adj w₁ (g v₂) := by
  let S : Finset W₁ := Finset.univ.image g
  have hS_card : S.card = Fintype.card W₂ := card_image_copy_univ g
  have hcompl_card : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hS_card, hV]; omega
  obtain ⟨w₁, hw₁_eq⟩ := Finset.card_eq_one.mp hcompl_card
  have hw₁_not_S : w₁ ∉ S := (Finset.mem_sdiff.mp (hw₁_eq ▸ Finset.mem_singleton_self w₁)).2
  have hall_other : ∀ z : W₁, z ≠ w₁ → z ∈ S := fun z hzw ↦ by
    by_contra hzS
    have hz_in : z ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzS⟩
    rw [hw₁_eq, Finset.mem_singleton] at hz_in; exact hzw hz_in
  obtain ⟨v₀⟩ := hconn₂.nonempty
  have hwv₀ : w₁ ≠ g v₀ := fun h ↦ hw₁_not_S (h ▸ Finset.mem_image_of_mem g (Finset.mem_univ v₀))
  obtain ⟨p⟩ := hconn₁.preconnected w₁ (g v₀)
  cases p with
  | nil => exact absurd rfl hwv₀
  | @cons _ z _ hadj _ =>
    obtain ⟨v₂, _, hgv₂⟩ := Finset.mem_image.mp (hall_other z hadj.ne.symm)
    exact ⟨w₁, v₂, hw₁_not_S, hall_other, hgv₂ ▸ hadj⟩

/-- No connected proper supergraph $H \supsetneq C_3$ precedes $C_3$ in the rainbow-forbidden
preorder. -/
theorem not_rainbowPreorder_of_isStrictSubgraph_cycleGraph_three
    {W : Type*} [Finite W] {H : SimpleGraph W}
    (hconn : H.Connected) (hsub : IsStrictSubgraph (cycleGraph 3) H) :
    ¬ RainbowPreorder H (cycleGraph 3) := by
  classical
  have := Fintype.ofFinite W
  intro hle
  have hC3 : IsInFamilyH (cycleGraph 3) := isInFamilyH_cycleGraph (by omega)
  have hH : IsInFamilyH H := isInFamilyH_of_connected_of_isContained hconn hC3 hsub.1
  obtain ⟨hV, hE⟩ :=
    card_verts_and_edges_eq_add_one_of_isStrictSubgraph_of_rainbowPreorder hH hC3 hsub hle
  have hC3_V : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  have hC3_E : (cycleGraph 3).edgeFinset.card = 3 := by
    have hedges : (cycleGraph 3).edgeFinset = {s(0, 1), s(1, 2), s(2, 0)} := by
      ext e; refine Sym2.ind (fun u v ↦ ?_) e; fin_cases u <;> fin_cases v <;> decide
    rw [hedges]; decide
  rw [hC3_V] at hV; rw [hC3_E] at hE
  obtain ⟨g⟩ := hsub.1
  obtain ⟨w₁, v₂, hw₁_not, _, hadj_w⟩ :=
    exists_unique_outside_and_adj_copy hconn hC3.connected g (by rw [hC3_V]; exact hV)
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 v₂
  have hσ_inj : Function.Injective (g ∘ σ) := g.injective.comp σ.injective
  have hmem_img : ∀ i : Fin 3, g i ∈ Finset.univ.image g :=
    fun i ↦ Finset.mem_image_of_mem g (Finset.mem_univ i)
  have hC3_complete : ∀ i j : Fin 3, i ≠ j → (cycleGraph 3).Adj i j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have ecd : H.Adj (g (σ 0)) w₁ := by simp [σ, hadj_w.symm]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  let gZ1 : Copy Z1Graph H := copyZ1Graph
    (c := g (σ 0)) (a := g (σ 1)) (b := g (σ 2)) (d := w₁)
    (hσ_inj.ne h01) (hσ_inj.ne h02) (fun h ↦ hw₁_not (h ▸ hmem_img (σ 0)))
    (hσ_inj.ne h12) (fun h ↦ hw₁_not (h ▸ hmem_img (σ 1)))
    (fun h ↦ hw₁_not (h ▸ hmem_img (σ 2)))
    (g.toHom.map_adj (hC3_complete (σ 0) (σ 1) (σ.injective.ne h01)))
    (g.toHom.map_adj (hC3_complete (σ 0) (σ 2) (σ.injective.ne h02)))
    ecd (g.toHom.map_adj (hC3_complete (σ 1) (σ 2) (σ.injective.ne h12)))
  have hZ1_E : Z1Graph.edgeFinset.card = H.edgeFinset.card := by
    have hedges : Z1Graph.edgeFinset = {s(0, 1), s(0, 2), s(0, 3), s(1, 2)} := by
      ext e; refine Sym2.ind (fun u v ↦ ?_) e; fin_cases u <;> fin_cases v <;> decide
    have hZ : Z1Graph.edgeFinset.card = 4 := by rw [hedges]; decide
    rw [hZ, hE]
  let eZ1 : Z1Graph ≃g H := isoOfCopyEdgeFinsetCardEq gZ1 (by rw [hV]; decide) hZ1_E
  exact not_rainbowPreorder_Z1Graph_cycleGraph_three ((rainbowPreorder_congr_left eZ1).mpr hle)

private def clmsBridgeTailGraph {W₂ : Type*} (H₂ : SimpleGraph W₂) (e₁ : Sym2 W₂)
    (x₀ : W₂) (b₀ : Bool) : SimpleGraph (W₂ ⊕ Bool) where
  Adj p q :=
    match p, q with
    | .inl x, .inl y => (H₂.deleteEdges {e₁}).Adj x y
    | .inl x, .inr b => x = x₀ ∧ b = b₀
    | .inr b, .inl x => x = x₀ ∧ b = b₀
    | .inr b₁, .inr b₂ => b₁ ≠ b₂
  symm := ⟨by rintro (x | b₁) (y | b₂) h <;> first | exact h.symm | exact h⟩
  loopless := ⟨by
    rintro (x | b) h
    · exact (H₂.deleteEdges {e₁}).loopless.irrefl x h
    · exact h rfl⟩

private instance instDecidableRelClmsBridgeTailGraphAdj {W₂ : Type*} [DecidableEq W₂]
    (H₂ : SimpleGraph W₂) [DecidableRel H₂.Adj] (e₁ : Sym2 W₂) (x₀ : W₂) (b₀ : Bool) :
    DecidableRel (clmsBridgeTailGraph H₂ e₁ x₀ b₀).Adj :=
  fun p q ↦ match p, q with
    | .inl x, .inl y => inferInstanceAs (Decidable ((H₂.deleteEdges {e₁}).Adj x y))
    | .inl x, .inr b => inferInstanceAs (Decidable (x = x₀ ∧ b = b₀))
    | .inr b, .inl x => inferInstanceAs (Decidable (x = x₀ ∧ b = b₀))
    | .inr b₁, .inr b₂ => inferInstanceAs (Decidable (b₁ ≠ b₂))

private lemma card_edgeFinset_clmsBridgeTailGraph_le {W₂ : Type*} [Fintype W₂] [DecidableEq W₂]
    {H₂ : SimpleGraph W₂} [DecidableRel H₂.Adj] (h₂ : IsInFamilyH H₂)
    {e₁ : Sym2 W₂} (he₁ : e₁ ∈ H₂.edgeSet) (x₀ : W₂) (b₀ : Bool) :
    (clmsBridgeTailGraph H₂ e₁ x₀ b₀).edgeFinset.card ≤ H₂.edgeFinset.card + 1 := by
  let S_inl : Finset (Sym2 (W₂ ⊕ Bool)) := (H₂.edgeFinset.erase e₁).image (Sym2.map Sum.inl)
  have hsub : (clmsBridgeTailGraph H₂ e₁ x₀ b₀).edgeFinset ⊆
      insert s(.inl x₀, .inr b₀) (insert s(.inr b₀, .inr (!b₀)) S_inl) := by
    intro e he
    induction e using Sym2.ind with | _ p q =>
    rw [mem_edgeFinset] at he; rw [Finset.mem_insert, Finset.mem_insert]
    rcases p with x | b₁ <;> rcases q with y | b₂
    · obtain ⟨hxy, hne⟩ := deleteEdges_adj.mp he
      exact Or.inr (Or.inr (Finset.mem_image.mpr
        ⟨s(x, y), Finset.mem_erase.mpr ⟨Set.notMem_singleton_iff.mp hne,
          mem_edgeFinset.mpr hxy⟩, rfl⟩))
    · obtain ⟨hx, hb⟩ := he; exact Or.inl (by rw [hx, hb])
    · obtain ⟨hx, hb⟩ := he; exact Or.inl (by rw [hx, hb, Sym2.eq_swap])
    · refine Or.inr (Or.inl ?_); rw [Sym2.eq_iff]
      cases b₀ <;> cases b₁ <;> cases b₂ <;>
        first | exact (he rfl).elim | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le s(.inl x₀, .inr b₀) (insert s(.inr b₀, .inr (!b₀)) S_inl)
  have h3 := Finset.card_insert_le s(.inr b₀, .inr (!b₀)) S_inl
  have h4 : S_inl.card ≤ (H₂.edgeFinset.erase e₁).card := Finset.card_image_le
  have h5 := Finset.card_erase_of_mem (mem_edgeFinset.mpr he₁)
  have h6 := three_le_card_edgeFinset_of_isInFamilyH h₂
  omega

private lemma exists_copy_clmsBridgeTailGraph {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (h₁ : IsInFamilyH H₁) (h₂ : IsInFamilyH H₂) {e₁ : Sym2 W₂} (he₁ : e₁ ∈ H₂.edgeSet)
    (hedges : H₁.edgeFinset.card = H₂.edgeFinset.card + 1) (hle : RainbowPreorder H₁ H₂) :
    ∃ (x₀ : W₂) (b₀ : Bool), Nonempty (Copy H₁ (clmsBridgeTailGraph H₂ e₁ x₀ b₀)) := by
  classical
  obtain ⟨m, _, hforall⟩ := hle.exists_threshold_forall_finite
  let V := W₂ ⊕ (Fin m × Bool)
  let C := clmsLabeling H₂ e₁ m
  have hnot_free₁ : ¬ C.IsRainbowFree H₁ :=
    fun hf₁ ↦ not_isRainbowFree_clmsLabeling H₂ m
      (hforall C (le_colorCount_clmsLabeling H₂ e₁ m) hf₁)
  obtain ⟨f, hf⟩ := EdgeLabeling.not_isRainbowFree_iff.mp hnot_free₁
  have hnone_unique : ∀ {u₁ v₁ u₂ v₂ : W₁} (ha₁ : H₁.Adj u₁ v₁) (ha₂ : H₁.Adj u₂ v₂),
      C.get (f u₁) (f v₁) (f.toHom.map_adj ha₁) = none →
      C.get (f u₂) (f v₂) (f.toHom.map_adj ha₂) = none → s(u₁, v₁) = s(u₂, v₂) :=
    fun ha₁ ha₂ hn₁ hn₂ ↦
      (EdgeLabeling.isRainbowGraphCopy_iff_get.mp hf) ha₁ ha₂ (hn₁.trans hn₂.symm)
  have h3_edges : 3 ≤ H₂.edgeFinset.card := three_le_card_edgeFinset_of_isInFamilyH h₂
  have hcard_img : (Finset.univ.image (EdgeLabeling.pullback C f.toHom)).card =
      H₁.edgeFinset.card := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, card_edgeSet]
  have hex_inl : ∃ (w₀ : W₁) (x₀ : W₂), f w₀ = .inl x₀ := by
    by_contra hnoX; push Not at hnoX
    have hallY : ∀ w : W₁, ∃ y : Fin m × Bool, f w = .inr y := fun w ↦ by
      rcases hfw : f w with x | y
      · exact absurd hfw (hnoX w x)
      · exact ⟨y, rfl⟩
    choose gfun hgfun using hallY
    have hg_inj : Function.Injective gfun := fun u v huv ↦
      f.injective ((hgfun u).trans ((congrArg Sum.inr huv).trans (hgfun v).symm))
    obtain ⟨w_base⟩ := h₁.connected.nonempty
    let j₁ : Fin m := (gfun w_base).1
    have htwo_j : ∃ j₂ : Fin m, ∀ w : W₁, (gfun w).1 = j₁ ∨ (gfun w).1 = j₂ := by
      by_cases hex_cr : ∃ u₀ v₀ : W₁, H₁.Adj u₀ v₀ ∧ (gfun u₀).1 ≠ (gfun v₀).1
      · obtain ⟨u₀, v₀, hadj₀, hne_j⟩ := hex_cr
        have hc₀ : C.get (f u₀) (f v₀) (f.toHom.map_adj hadj₀) = none := by
          rw [copy_top_get_eq C f hadj₀ (hgfun u₀) (hgfun v₀)
            (Sum.inr_injective.ne (hg_inj.ne hadj₀.ne)), clmsLabeling_get_inr_inr]
          simp [hne_j]
        let j_other : Fin m :=
          if (gfun u₀).1 = j₁ then (gfun v₀).1
          else if (gfun v₀).1 = j₁ then (gfun u₀).1 else j₁
        refine ⟨j_other, fun w ↦ ?_⟩
        obtain ⟨p⟩ := h₁.connected.preconnected w_base w
        have hwalk : ∀ {a b : W₁} (q : H₁.Walk a b),
            ((gfun a).1 = j₁ ∨ (gfun a).1 = j_other) →
            ((gfun b).1 = j₁ ∨ (gfun b).1 = j_other) := by
          intro a b q; induction q with
          | nil => exact id
          | @cons a b _ hab _ ih =>
            intro ha_mem
            by_cases hs : s(a, b) = s(u₀, v₀)
            · refine ih ?_
              rcases Sym2.eq_iff.mp hs with ⟨hau, hbv⟩ | ⟨hav, hbu⟩
              · rw [hau] at ha_mem; rw [hbv]
                by_cases hu : (gfun u₀).1 = j₁ <;> by_cases hv : (gfun v₀).1 = j₁ <;>
                  simp_all [j_other]
              · rw [hav] at ha_mem; rw [hbu]
                by_cases hu : (gfun u₀).1 = j₁ <;> by_cases hv : (gfun v₀).1 = j₁ <;>
                  simp_all [j_other]
            · have heq_ab : (gfun a).1 = (gfun b).1 := by
                by_contra hne_ab
                have hcab : C.get (f a) (f b) (f.toHom.map_adj hab) = none := by
                  rw [copy_top_get_eq C f hab (hgfun a) (hgfun b)
                    (Sum.inr_injective.ne (hg_inj.ne hab.ne)), clmsLabeling_get_inr_inr]
                  simp [hne_ab]
                exact hs (hnone_unique hab hadj₀ hcab hc₀)
              exact ih (heq_ab ▸ ha_mem)
        exact hwalk p (Or.inl rfl)
      · push Not at hex_cr
        refine ⟨j₁, fun w ↦ Or.inl ?_⟩
        obtain ⟨p⟩ := h₁.connected.preconnected w_base w
        have hwalk : ∀ {a b : W₁} (q : H₁.Walk a b), (gfun a).1 = (gfun b).1 := by
          intro a b q; induction q with
          | nil => rfl
          | @cons a b _ hab _ ih => exact (hex_cr a b hab).trans ih
        exact (hwalk p).symm
    obtain ⟨j₂, hj₂⟩ := htwo_j
    let P3 : Finset (clmsPalette W₂ m) := {none, some (.inr j₁), some (.inr j₂)}
    have hsub3 : Finset.univ.image (EdgeLabeling.pullback C f.toHom) ⊆ P3 := by
      intro col hcol
      obtain ⟨⟨e_uv, he_uv⟩, _, rfl⟩ := Finset.mem_image.mp hcol
      induction e_uv using Sym2.ind with | _ u v =>
      change C.get (f u) (f v) (f.toHom.map_adj he_uv) ∈ P3
      rw [copy_top_get_eq C f he_uv (hgfun u) (hgfun v)
        (Sum.inr_injective.ne (hg_inj.ne he_uv.ne)), clmsLabeling_get_inr_inr]
      split_ifs with hm
      · rcases hj₂ u with h | h <;> simp [P3, h]
      · simp [P3]
    have hP3_le : P3.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
    have hle3 := Finset.card_le_card hsub3
    omega
  obtain ⟨w₀, x₀, hw₀⟩ := hex_inl
  have hcross : ∃ (u₀ v₀ : W₁), H₁.Adj u₀ v₀ ∧
      ∃ (x₀' : W₂) (y₀ : Fin m × Bool), f u₀ = .inl x₀' ∧ f v₀ = .inr y₀ := by
    by_contra hncross; push Not at hncross
    have hallX : ∀ w : W₁, ∃ x : W₂, f w = .inl x := by
      intro w; obtain ⟨p⟩ := h₁.connected.preconnected w₀ w
      have hwalk : ∀ {a b : W₁} (q : H₁.Walk a b),
          (∃ x : W₂, f a = .inl x) → ∃ x : W₂, f b = .inl x := by
        intro a b q; induction q with
        | nil => exact id
        | @cons a b _ hab _ ih =>
          rintro ⟨xa, hfa⟩; rcases hfb : f b with xb | yb
          · exact ih ⟨xb, hfb⟩
          · exact absurd hfb (hncross a b hab xa yb hfa)
      exact hwalk p ⟨x₀, hw₀⟩
    choose gfun hgfun using hallX
    have hg_inj : Function.Injective gfun := fun u v huv ↦
      f.injective ((hgfun u).trans ((congrArg Sum.inl huv).trans (hgfun v).symm))
    let P : Finset (clmsPalette W₂ m) :=
      insert none ((H₂.edgeFinset.erase e₁).image fun e' ↦ some (.inl e'))
    have hsub_P : Finset.univ.image (EdgeLabeling.pullback C f.toHom) ⊆ P := by
      intro col hcol
      obtain ⟨⟨e_uv, he_uv⟩, _, rfl⟩ := Finset.mem_image.mp hcol
      induction e_uv using Sym2.ind with | _ u v =>
      change C.get (f u) (f v) (f.toHom.map_adj he_uv) ∈ P
      rw [copy_top_get_eq C f he_uv (hgfun u) (hgfun v)
        (Sum.inl_injective.ne (hg_inj.ne he_uv.ne)), clmsLabeling_get_inl_inl]
      split_ifs with hcond
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨s(gfun u, gfun v), Finset.mem_erase.mpr ⟨hcond.2, mem_edgeFinset.mpr hcond.1⟩, rfl⟩)
      · simp [P]
    have hcard_P : P.card ≤ H₂.edgeFinset.card := by
      have h1 := Finset.card_insert_le none
        ((H₂.edgeFinset.erase e₁).image fun e' ↦ (some (.inl e') : clmsPalette W₂ m))
      have h2 : ((H₂.edgeFinset.erase e₁).image
          fun e' ↦ (some (.inl e') : clmsPalette W₂ m)).card ≤ (H₂.edgeFinset.erase e₁).card :=
        Finset.card_image_le
      have h3 := Finset.card_erase_of_mem (mem_edgeFinset.mpr he₁)
      dsimp [P]; omega
    have hle_P := Finset.card_le_card hsub_P
    omega
  obtain ⟨u₀, v₀, hadj₀, x₀', ⟨j₀, b₀⟩, hfu₀, hfv₀⟩ := hcross
  have hc₀_none : C.get (f u₀) (f v₀) (f.toHom.map_adj hadj₀) = none := by
    rw [copy_top_get_eq C f hadj₀ hfu₀ hfv₀ (by simp), clmsLabeling_get_inl_inr]
  have hfiber_j₀ : ∀ {a z : W₁} (p : H₁.Walk a z) (y : Fin m × Bool) (x : W₂),
      f a = .inr y → f z = .inl x → y.1 = j₀ := by
    intro a z p; induction p with
    | nil => intro y x ha hz; have h := ha.symm.trans hz; nomatch h
    | @cons a b _ hab _ ih =>
      intro y x ha hc
      rcases hfb : f b with xb | yb
      · have hbn : C.get (f a) (f b) (f.toHom.map_adj hab) = none := by
          rw [copy_top_get_eq C f hab ha hfb (by simp), clmsLabeling_get_inr_inl]
        rcases Sym2.eq_iff.mp (hnone_unique hab hadj₀ hbn hc₀_none) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h := ha.symm.trans hfu₀; nomatch h
        · exact congrArg Prod.fst (Sum.inr.inj (ha.symm.trans hfv₀))
      · have hne_s : s(a, b) ≠ s(u₀, v₀) := by
          rw [ne_eq, Sym2.eq_iff]
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · have h := ha.symm.trans hfu₀; nomatch h
          · have h := hfb.symm.trans hfu₀; nomatch h
        have hnot_none : C.get (f a) (f b) (f.toHom.map_adj hab) ≠ none :=
          fun hn ↦ hne_s (hnone_unique hab hadj₀ hn hc₀_none)
        have hne_yb : y ≠ yb := fun hy_eq ↦
          hab.ne (f.injective (ha.trans ((congrArg Sum.inr hy_eq).trans hfb.symm)))
        rw [copy_top_get_eq C f hab ha hfb (Sum.inr_injective.ne hne_yb),
          clmsLabeling_get_inr_inr] at hnot_none
        have hy_eq : y.1 = yb.1 := by by_contra hne_j; simp [hne_j] at hnot_none
        exact hy_eq.trans (ih yb x hfb hc)
  have hall_j₀ : ∀ w : W₁, ∀ y : Fin m × Bool, f w = .inr y → y.1 = j₀ := fun w y hfw ↦ by
    obtain ⟨p⟩ := h₁.connected.preconnected w w₀; exact hfiber_j₀ p y x₀ hfw hw₀
  let mapV : W₁ → W₂ ⊕ Bool := fun w ↦ match f w with | .inl x => .inl x | .inr y => .inr y.2
  have hmapV_inj : Function.Injective mapV := by
    intro w₁ w₂ heq; dsimp [mapV] at heq
    rcases h₁' : f w₁ with x₁ | y₁ <;> rcases h₂' : f w₂ with x₂ | y₂ <;>
      rw [h₁', h₂'] at heq <;> dsimp at heq
    · obtain rfl := Sum.inl.inj heq; exact f.injective (h₁'.trans h₂'.symm)
    · nomatch heq
    · nomatch heq
    · have hy : y₁ = y₂ :=
        Prod.ext ((hall_j₀ w₁ y₁ h₁').trans (hall_j₀ w₂ y₂ h₂').symm) (Sum.inr.inj heq)
      exact f.injective (h₁'.trans ((congrArg Sum.inr hy).trans h₂'.symm))
  refine ⟨x₀', b₀, ⟨{
    toHom := {
      toFun := mapV
      map_rel' := by
        intro u v huv
        by_cases hs : s(u, v) = s(u₀, v₀)
        · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [mapV, hfu₀, hfv₀, clmsBridgeTailGraph]
        · have hnot_none : C.get (f u) (f v) (f.toHom.map_adj huv) ≠ none :=
            fun hn ↦ hs (hnone_unique huv hadj₀ hn hc₀_none)
          dsimp [mapV]
          rcases hfu : f u with xu | yu <;> rcases hfv : f v with xv | yv
          · have hne_x : xu ≠ xv := fun hx ↦
              huv.ne (f.injective (hfu.trans ((congrArg Sum.inl hx).trans hfv.symm)))
            rw [copy_top_get_eq C f huv hfu hfv (Sum.inl_injective.ne hne_x),
              clmsLabeling_get_inl_inl] at hnot_none
            have hcond : H₂.Adj xu xv ∧ s(xu, xv) ≠ e₁ := by
              by_contra hnc; simp [hnc] at hnot_none
            exact deleteEdges_adj.mpr ⟨hcond.1, Set.notMem_singleton_iff.mpr hcond.2⟩
          · exact absurd (by rw [copy_top_get_eq C f huv hfu hfv (by simp),
              clmsLabeling_get_inl_inr]) hnot_none
          · exact absurd (by rw [copy_top_get_eq C f huv hfu hfv (by simp),
              clmsLabeling_get_inr_inl]) hnot_none
          · have hne_y : yu ≠ yv := fun hy ↦
              huv.ne (f.injective (hfu.trans ((congrArg Sum.inr hy).trans hfv.symm)))
            rw [copy_top_get_eq C f huv hfu hfv (Sum.inr_injective.ne hne_y),
              clmsLabeling_get_inr_inr] at hnot_none
            have hcond : yu.1 = yv.1 ∧ yu.2 ≠ yv.2 := by
              by_contra hnc; simp [hnc] at hnot_none
            exact hcond.2 }
    injective' := hmapV_inj }⟩⟩

private lemma isTree_of_isStrictSubgraph_of_rainbowPreorder
    {W₁ W₂ : Type*} [Finite W₁] [Finite W₂] {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (h₁ : IsInFamilyH H₁) (h₂ : IsInFamilyH H₂)
    (hsub : IsStrictSubgraph H₂ H₁) (hle : RainbowPreorder H₁ H₂) :
    H₂.IsTree := by
  classical
  have := Fintype.ofFinite W₁; have := Fintype.ofFinite W₂
  by_contra hnt
  have hnotAcyc : ¬ H₂.IsAcyclic := fun hAcyc ↦ hnt ⟨h₂.connected, hAcyc⟩
  rw [isAcyclic_iff_forall_isBridge] at hnotAcyc; push Not at hnotAcyc
  obtain ⟨e₁, he₁, hnb⟩ := hnotAcyc
  obtain ⟨_, hE⟩ :=
    card_verts_and_edges_eq_add_one_of_isStrictSubgraph_of_rainbowPreorder h₁ h₂ hsub hle
  obtain ⟨x₀, b₀, ⟨g₂⟩⟩ := exists_copy_clmsBridgeTailGraph h₁ h₂ he₁ hE hle
  let G₂ := clmsBridgeTailGraph H₂ e₁ x₀ b₀
  have hconn_del : (H₂.deleteEdges {e₁}).Connected :=
    h₂.connected.preconnected.connected_deleteEdges_of_not_isBridge hnb
  let inlHom : H₂.deleteEdges {e₁} →g G₂ := ⟨Sum.inl, fun h ↦ h⟩
  have hreach_x₀ : ∀ z : W₂ ⊕ Bool, G₂.Reachable (.inl x₀) z := by
    rintro (x | b)
    · obtain ⟨p⟩ := hconn_del.preconnected x₀ x; exact ⟨p.map inlHom⟩
    · have hadj_b₀ : G₂.Adj (.inl x₀) (.inr b₀) := ⟨rfl, rfl⟩
      by_cases hb : b = b₀
      · exact hb ▸ hadj_b₀.reachable
      · exact hadj_b₀.reachable.trans (Adj.reachable (Ne.symm hb : G₂.Adj (.inr b₀) (.inr b)))
  have hconn_G₂ : G₂.Connected :=
    Connected.mk fun p q ↦ (hreach_x₀ p).symm.trans (hreach_x₀ q)
  have hcyc_H₂_H₁ := cyclomaticNumber_le_of_isContained hsub.1
  have hcyc_H₁_G₂ := cyclomaticNumber_le_of_isContained (G₂ := G₂) ⟨g₂⟩
  have hcG₂ := hconn_G₂.cyclomaticNumber_add_card_verts
  have hcH₂ := h₂.connected.cyclomaticNumber_add_card_verts
  have hG₂_V : Fintype.card (W₂ ⊕ Bool) = Fintype.card W₂ + 2 := by
    rw [Fintype.card_sum, Fintype.card_bool]
  have hG₂_E : G₂.edgeFinset.card ≤ H₂.edgeFinset.card + 1 :=
    card_edgeFinset_clmsBridgeTailGraph_le h₂ he₁ x₀ b₀
  rw [hG₂_V] at hcG₂
  omega

private def clmsProj {W₂ : Type*} (x₀ : W₂) : W₂ ⊕ Bool → W₂
  | .inl x => x
  | .inr _ => x₀

private lemma reachable_deleteEdges_of_reachable_clmsBridgeTailGraph
    {W₂ : Type*} (H₂ : SimpleGraph W₂) (e₁ : Sym2 W₂) (x₀ : W₂) (b₀ : Bool)
    {p q : W₂ ⊕ Bool} (hr : (clmsBridgeTailGraph H₂ e₁ x₀ b₀).Reachable p q) :
    (H₂.deleteEdges {e₁}).Reachable (clmsProj x₀ p) (clmsProj x₀ q) := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact Reachable.refl _
  | @cons a b _ hab _ ih =>
    have hstep : (H₂.deleteEdges {e₁}).Reachable (clmsProj x₀ a) (clmsProj x₀ b) := by
      rcases a with xa | ba <;> rcases b with xb | bb
      · exact Adj.reachable hab
      · dsimp [clmsProj]; rw [hab.1]
      · dsimp [clmsProj]; rw [hab.1]
      · exact Reachable.refl x₀
    exact hstep.trans ih

private lemma degree_eq_one_or_degree_eq_one_of_isStrictSubgraph_of_rainbowPreorder
    {W₁ W₂ : Type*} [Finite W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} [DecidableRel H₂.Adj]
    (h₁ : IsInFamilyH H₁) (h₂ : IsInFamilyH H₂) (hT₂ : H₂.IsTree)
    (hsub : IsStrictSubgraph H₂ H₁) (hle : RainbowPreorder H₁ H₂)
    {a b : W₂} (hadj : H₂.Adj a b) :
    H₂.degree a = 1 ∨ H₂.degree b = 1 := by
  classical
  have := Fintype.ofFinite W₁
  by_contra hnot; push Not at hnot; obtain ⟨hda, hdb⟩ := hnot
  have hex_other : ∀ {u v : W₂}, H₂.Adj u v → H₂.degree u ≠ 1 →
      ∃ u' : W₂, H₂.Adj u u' ∧ s(u, u') ≠ s(u, v) := by
    intro u v huv hdu
    have hv_mem : v ∈ H₂.neighborFinset u := (mem_neighborFinset H₂ u v).mpr huv
    have hpos_u : 1 ≤ (H₂.neighborFinset u).card := Finset.card_pos.mpr ⟨v, hv_mem⟩
    have herase_pos : 0 < ((H₂.neighborFinset u).erase v).card := by
      rw [Finset.card_erase_of_mem hv_mem]
      rw [card_neighborFinset_eq_degree] at hpos_u ⊢; omega
    obtain ⟨u', hu'⟩ := Finset.card_pos.mp herase_pos
    obtain ⟨hu'_ne, hu'_nbr⟩ := Finset.mem_erase.mp hu'
    refine ⟨u', (mem_neighborFinset H₂ u u').mp hu'_nbr, ?_⟩
    rw [ne_eq, Sym2.eq_iff]; rintro (⟨_, rfl⟩ | ⟨huv_eq, _⟩)
    · exact hu'_ne rfl
    · exact huv.ne huv_eq
  obtain ⟨a', ha'_adj, ha'_ne⟩ := hex_other hadj hda
  obtain ⟨b', hb'_adj, hb'_ne⟩ := hex_other hadj.symm hdb
  have hb'_ne' : s(b, b') ≠ s(a, b) := by rw [Sym2.eq_swap (a := a) (b := b)]; exact hb'_ne
  have he_ab : s(a, b) ∈ H₂.edgeSet := H₂.mem_edgeSet.mpr hadj
  obtain ⟨_, hE⟩ :=
    card_verts_and_edges_eq_add_one_of_isStrictSubgraph_of_rainbowPreorder h₁ h₂ hsub hle
  obtain ⟨x₀, b₀, ⟨g₂⟩⟩ := exists_copy_clmsBridgeTailGraph h₁ h₂ he_ab hE hle
  let G₂ := clmsBridgeTailGraph H₂ s(a, b) x₀ b₀
  have hg₂E_bij : Function.Bijective g₂.mapEdgeSet := by
    refine (Fintype.bijective_iff_injective_and_card g₂.mapEdgeSet).mpr
      ⟨g₂.mapEdgeSet.injective, ?_⟩
    have hle_inj := Fintype.card_le_of_injective g₂.mapEdgeSet g₂.mapEdgeSet.injective
    have hG₂_le : G₂.edgeFinset.card ≤ H₂.edgeFinset.card + 1 :=
      card_edgeFinset_clmsBridgeTailGraph_le h₂ he_ab x₀ b₀
    rw [card_edgeSet, card_edgeSet] at hle_inj ⊢
    change H₁.edgeFinset.card ≤ G₂.edgeFinset.card at hle_inj
    change H₁.edgeFinset.card = G₂.edgeFinset.card
    omega
  have mem_range_inl_of_del : ∀ {u u' : W₂}, H₂.Adj u u' → s(u, u') ≠ s(a, b) →
      ∃ w : W₁, g₂ w = .inl u := by
    intro u u' hu_adj hu_ne
    have hG₂_adj : G₂.Adj (.inl u) (.inl u') :=
      deleteEdges_adj.mpr ⟨hu_adj, Set.notMem_singleton_iff.mpr hu_ne⟩
    obtain ⟨⟨e_w, _⟩, heq_e⟩ := hg₂E_bij.surjective ⟨s(.inl u, .inl u'), hG₂_adj⟩
    have hsym : Sym2.map g₂ e_w = s(.inl u, .inl u') := congrArg Subtype.val heq_e
    induction e_w using Sym2.ind with | _ w₁ w₂ =>
    rcases Sym2.eq_iff.mp hsym with ⟨hw, _⟩ | ⟨_, hw⟩
    · exact ⟨w₁, hw⟩
    · exact ⟨w₂, hw⟩
  obtain ⟨w_a, hw_a⟩ := mem_range_inl_of_del ha'_adj ha'_ne
  obtain ⟨w_b, hw_b⟩ := mem_range_inl_of_del hb'_adj hb'_ne'
  obtain ⟨p_ab⟩ := h₁.connected.preconnected w_a w_b
  have hreach_G₂ : G₂.Reachable (.inl a) (.inl b) := by
    rw [← hw_a, ← hw_b]; exact ⟨p_ab.map g₂.toHom⟩
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT₂.isAcyclic hadj)
    (reachable_deleteEdges_of_reachable_clmsBridgeTailGraph H₂ s(a, b) x₀ b₀ hreach_G₂)

private lemma nonempty_iso_starGraph_of_isTree_of_adj_degree_eq_one
    {W₂ : Type*} [Fintype W₂] {H₂ : SimpleGraph W₂} [DecidableRel H₂.Adj]
    (h₂ : IsInFamilyH H₂) (hT₂ : H₂.IsTree) {k : ℕ} (hk_card : Fintype.card W₂ = k + 1)
    (hleaf : ∀ {a b : W₂}, H₂.Adj a b → H₂.degree a = 1 ∨ H₂.degree b = 1) :
    Nonempty (H₂ ≃g starGraph (0 : Fin (k + 1))) := by
  classical
  have hne : Nonempty W₂ := h₂.connected.nonempty
  obtain ⟨r, hr_max⟩ := exists_maximal_degree_vertex H₂
  have hr_deg2 : 2 ≤ H₂.degree r := hr_max ▸ two_le_maxDegree_of_isInFamilyH h₂
  have huniv : H₂.IsUniversal r := by
    intro x hxr
    obtain ⟨w⟩ := h₂.connected.preconnected r x
    let p := w.toPath; have hp : p.1.IsPath := p.2
    cases hp_val : p.1 with
    | nil => exact absurd rfl hxr.symm
    | @cons _ u _ hadj_ru q =>
      have hu_deg1 : H₂.degree u = 1 := (hleaf hadj_ru).resolve_left (by omega)
      cases q with
      | nil => exact hadj_ru
      | @cons _ z _ hadj_uz _ =>
        exfalso
        obtain ⟨_, _, huniq_u⟩ := degree_eq_one_iff_existsUnique_adj.mp hu_deg1
        have hzr : z = r := (huniq_u z hadj_uz).trans (huniq_u r hadj_ru.symm).symm
        subst hzr; have hnodup := hp.support_nodup; rw [hp_val] at hnodup; simp at hnodup
  have hH₂_eq : H₂ = starGraph r :=
    eq_starGraph_of_isUniversal_of_cliqueFree_three huniv hT₂.isAcyclic.cliqueFree_three
  let e₀ : W₂ ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hk_card
  let e : W₂ ≃ Fin (k + 1) := e₀.trans (Equiv.swap (e₀ r) 0)
  have her : e r = 0 := by simp [e]
  refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
  rw [hH₂_eq, starGraph_adj, starGraph_adj, e.injective.ne_iff]
  have hur : u = r ↔ e u = 0 := ⟨fun h ↦ h ▸ her, fun h ↦ e.injective (h.trans her.symm)⟩
  have hvr : v = r ↔ e v = 0 := ⟨fun h ↦ h ▸ her, fun h ↦ e.injective (h.trans her.symm)⟩
  rw [hur, hvr]

/-- **Cui-Liu-Magnant-Saito Proper Supergraph Characterization** (connected form): for connected
finite simple graphs $H_1, H_2$ with $|V(H_2)| \ge 4$, both $H_2 \subsetneq H_1$ and $H_1 \le H_2$
hold if and only if $(H_1, H_2) \simeq (K_{1,k}^+, K_{1,k})$ for some $k \ge 3$. -/
theorem clms_connected_iff {W₁ W₂ : Type*} [Finite W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (hconn₁ : H₁.Connected) (hconn₂ : H₂.Connected) (hcard : 4 ≤ Fintype.card W₂) :
    (IsStrictSubgraph H₂ H₁ ∧ RainbowPreorder H₁ H₂) ↔
      ∃ k : ℕ, 3 ≤ k ∧ Nonempty (H₁ ≃g subdividedStar k) ∧
        Nonempty (H₂ ≃g starGraph (0 : Fin (k + 1))) := by
  classical
  have := Fintype.ofFinite W₁
  constructor
  · rintro ⟨hsub, hle⟩
    have h₂ : IsInFamilyH H₂ := by
      by_contra hnH₂
      rw [isInFamilyH_iff_connected_and_not_isContained_pathGraph_four] at hnH₂; push Not at hnH₂
      obtain ⟨n, _, hn4, ⟨e_path⟩⟩ :=
        (isContained_pathGraph_four_iff_exists_iso hconn₂).mp (hnH₂ hconn₂)
      have hcard_n : Fintype.card W₂ = n := by simpa using Fintype.card_congr e_path.toEquiv
      obtain rfl : n = 4 := by omega
      have h₁ : IsInFamilyH H₁ := by
        rw [isInFamilyH_iff_connected_and_not_isContained_pathGraph_four]
        exact ⟨hconn₁, fun h1_P4 ↦
          (isStrictSubgraph_iff_isContained_and_not_isContained.mp hsub).2
            (h1_P4.trans ⟨e_path.symm.toCopy⟩)⟩
      obtain ⟨t, -, hforall⟩ := hle.exists_threshold_forall_finite
      obtain ⟨_, C, hcnt, hfree₁⟩ :=
        exists_isRainbowFree_of_isInFamilyH h₁ (t := max t 4)
      have hfree_P4 : C.IsRainbowFree (pathGraph 4) :=
        (EdgeLabeling.IsRainbowFree.congr_left e_path).mp
          (hforall C ((le_max_left t 4).trans hcnt) hfree₁)
      exact TopEdgeLabeling.not_isRainbowFree_pathGraph_four C
        ((le_max_right t 4).trans hcnt) hfree_P4
    have h₁ : IsInFamilyH H₁ := isInFamilyH_of_connected_of_isContained hconn₁ h₂ hsub.1
    have hT₂ : H₂.IsTree := isTree_of_isStrictSubgraph_of_rainbowPreorder h₁ h₂ hsub hle
    let k : ℕ := Fintype.card W₂ - 1
    have hk3 : 3 ≤ k := by omega
    have hk_card : Fintype.card W₂ = k + 1 := by omega
    obtain ⟨e₂⟩ := nonempty_iso_starGraph_of_isTree_of_adj_degree_eq_one h₂ hT₂ hk_card
      (fun hadj ↦
        degree_eq_one_or_degree_eq_one_of_isStrictSubgraph_of_rainbowPreorder h₁ h₂ hT₂ hsub hle
          hadj)
    obtain ⟨hV, hE⟩ :=
      card_verts_and_edges_eq_add_one_of_isStrictSubgraph_of_rainbowPreorder h₁ h₂ hsub hle
    have hE₂ : H₂.edgeFinset.card = k := by have h := hT₂.card_edgeFinset; omega
    have hV₁ : Fintype.card W₁ = k + 2 := by omega
    have hE₁ : H₁.edgeFinset.card = k + 1 := by omega
    obtain ⟨g_raw⟩ := hsub.1
    let g : Copy (starGraph (0 : Fin (k + 1))) H₁ := g_raw.comp e₂.symm.toCopy
    obtain ⟨w₁, v₂, hw₁_not, _, hadj_w⟩ :=
      exists_unique_outside_and_adj_copy hconn₁ (connected_starGraph 0) g
        (by rw [Fintype.card_fin]; exact hV₁)
    have hmem_img : ∀ i : Fin (k + 1), g i ∈ Finset.univ.image g :=
      fun i ↦ Finset.mem_image_of_mem g (Finset.mem_univ i)
    by_cases hv₂0 : v₂ = 0
    · exfalso; subst hv₂0
      let starFun : Fin (k + 2) → W₁ := fun j ↦
        if hj : j.val < k + 1 then g ⟨j.val, hj⟩ else w₁
      have hstar_inj : Function.Injective starFun := by
        intro j₁ j₂ heq; dsimp [starFun] at heq; split_ifs at heq with h1 h2 h2
        · have hfin := congrArg Fin.val (g.injective heq); exact Fin.ext hfin
        · exact absurd (heq.symm ▸ hmem_img _) hw₁_not
        · exact absurd (heq ▸ hmem_img _) hw₁_not
        · have := j₁.isLt; have := j₂.isLt; exact Fin.ext (by omega)
      have hstarFun_0 : starFun 0 = g 0 := by simp [starFun]
      let gStar : Copy (starGraph (0 : Fin (k + 2))) H₁ := {
        toHom := {
          toFun := starFun
          map_rel' := by
            intro j₁ j₂ hj; rcases starGraph_adj.mp hj with ⟨hne, rfl | rfl⟩
            · rw [hstarFun_0]; dsimp [starFun]; split_ifs with h2
              · exact g.toHom.map_adj (starGraph_adj.mpr
                  ⟨fun h ↦ hne (by have hfin := congrArg Fin.val h; exact Fin.ext hfin),
                    Or.inl rfl⟩)
              · exact hadj_w.symm
            · rw [hstarFun_0]; dsimp [starFun]; split_ifs with h1
              · exact g.toHom.map_adj (starGraph_adj.mpr
                  ⟨fun h ↦ hne (by have hfin := congrArg Fin.val h; exact Fin.ext hfin),
                    Or.inr rfl⟩)
              · exact hadj_w }
        injective' := hstar_inj }
      have hstar_E : (starGraph (0 : Fin (k + 2))).edgeFinset.card = k + 1 := by
        have h := (isTree_starGraph (0 : Fin (k + 2))).card_edgeFinset
        rw [Fintype.card_fin] at h; omega
      let eStar : starGraph (0 : Fin (k + 2)) ≃g H₁ :=
        isoOfCopyEdgeFinsetCardEq gStar (by rw [Fintype.card_fin, hV₁]) (by rw [hstar_E, hE₁])
      exact not_rainbowPreorder_starGraph_succ (by omega)
        ((rainbowPreorder_congr eStar.symm e₂).mp hle)
    · have hv₂_pos : 1 ≤ v₂.val :=
        (Nat.eq_zero_or_pos v₂.val).resolve_left fun h0 ↦ hv₂0 (Fin.ext h0)
      let m_idx : Fin k := ⟨v₂.val - 1, by omega⟩
      let σ : Equiv.Perm (Fin k) := Equiv.swap ⟨0, by omega⟩ m_idx
      let u : Fin k → W₁ := fun i ↦ g ⟨(σ i).val + 1, by omega⟩
      have hu_inj : Function.Injective u := fun i₁ i₂ heq ↦ by
        have hv : (σ i₁).val + 1 = (σ i₂).val + 1 := congrArg Fin.val (g.injective heq)
        exact σ.injective (Fin.ext (by omega))
      have hur : ∀ i : Fin k, u i ≠ g 0 := fun i h ↦ by
        have hv : (σ i).val + 1 = 0 := congrArg Fin.val (g.injective h); omega
      have hwr : w₁ ≠ g 0 := fun h ↦ hw₁_not (h ▸ hmem_img 0)
      have hwu : ∀ i : Fin k, w₁ ≠ u i := fun i h ↦ hw₁_not (h ▸ hmem_img _)
      have her : ∀ i : Fin k, H₁.Adj (g 0) (u i) := fun i ↦
        g.toHom.map_adj (starGraph_adj.mpr
          ⟨fun h ↦ by have hv : 0 = (σ i).val + 1 := congrArg Fin.val h; omega, Or.inl rfl⟩)
      have hew : H₁.Adj (u ⟨0, by omega⟩) w₁ := by
        have hσ0 : (σ ⟨0, by omega⟩).val = v₂.val - 1 :=
          congrArg Fin.val (Equiv.swap_apply_left (⟨0, by omega⟩ : Fin k) m_idx)
        have hu0 : u ⟨0, by omega⟩ = g v₂ :=
          congrArg g (Fin.ext (by change (σ ⟨0, _⟩).val + 1 = v₂.val; omega))
        rw [hu0]; exact hadj_w.symm
      let gSub : Copy (subdividedStar k) H₁ :=
        copySubdividedStar (by omega) hu_inj hur hwr hwu her hew
      let e₁ : subdividedStar k ≃g H₁ :=
        isoOfCopyEdgeFinsetCardEq gSub
          (by rw [card_verts_subdividedStar (by omega), hV₁])
          (by rw [card_edgeFinset_subdividedStar (by omega), hE₁])
      exact ⟨k, hk3, ⟨e₁.symm⟩, ⟨e₂⟩⟩
  · rintro ⟨k, hk3, ⟨e₁⟩, ⟨e₂⟩⟩
    exact ⟨(isStrictSubgraph_congr e₂.symm e₁.symm).mp
        (isStrictSubgraph_subdividedStar_starGraph (by omega)),
      (rainbowPreorder_congr e₁.symm e₂.symm).mp
        (rainbowPreorder_subdividedStar_starGraph (by omega))⟩

/-! ### 5. Disconnected Counterexamples on $\mathcal{H}_0$ -/

/-- Explicit disconnected-$H_1$ counterexample on $\mathcal{H}_0$ (`cycleGraph 4 ⊕g ⊥` over
`cycleGraph 4`): $|V(C_4)| = 4 \ge 4$, $C_4 \subsetneq C_4 \sqcup K_1$, and
$C_4 \sqcup K_1 \le C_4$, yet $(C_4 \sqcup K_1, C_4)$ is not isomorphic to
$(K_{1,k}^+, K_{1,k})$ for any $k \ge 3$. -/
theorem clms_disconnected_counterexample :
    4 ≤ Fintype.card (Fin 4) ∧
    IsStrictSubgraph (cycleGraph 4) (cycleGraph 4 ⊕g (⊥ : SimpleGraph Unit)) ∧
    RainbowPreorder (cycleGraph 4 ⊕g (⊥ : SimpleGraph Unit)) (cycleGraph 4) ∧
    ¬ ∃ k : ℕ, 3 ≤ k ∧
      Nonempty ((cycleGraph 4 ⊕g (⊥ : SimpleGraph Unit)) ≃g subdividedStar k) ∧
      Nonempty (cycleGraph 4 ≃g starGraph (0 : Fin (k + 1))) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · refine ⟨⟨Embedding.sumInl.toCopy⟩, ⟨fun e ↦ ?_⟩⟩
    have h := Fintype.card_congr e.toEquiv; simp at h
  · rw [rainbowPreorder_iff]
    refine ⟨7, by omega, fun V _ C hcnt hfree ↦ ?_⟩
    classical
    rw [EdgeLabeling.isRainbowFree_iff]
    intro f hf
    have hV5 : 5 ≤ Fintype.card V := by
      by_contra hlt5
      let T : Finset ℕ := Finset.univ.image fun e : (⊤ : SimpleGraph V).edgeSet ↦ C e
      have hsub : C.usedColors ⊆ (T : Set ℕ) := fun _ ⟨e, he⟩ ↦
        he ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ e))
      have hcnt_le : C.colorCount ≤ (⊤ : SimpleGraph V).edgeFinset.card := by
        rw [EdgeLabeling.colorCount_def]
        exact (Set.ncard_le_ncard hsub T.finite_toSet).trans (by
          rw [Set.ncard_coe_finset]
          exact Finset.card_image_le.trans (by rw [Finset.card_univ, card_edgeSet]))
      rw [card_edgeFinset_top_eq_card_choose_two] at hcnt_le
      have hch : (Fintype.card V).choose 2 ≤ (4 : ℕ).choose 2 :=
        Nat.choose_le_choose 2 (by omega)
      have h42 : (4 : ℕ).choose 2 = 6 := by decide
      omega
    have himg_lt : (Finset.univ.image f).card < (Finset.univ : Finset V).card := by
      rw [card_image_copy_univ, Fintype.card_fin, Finset.card_univ]; omega
    have hex_out : ∃ v₀ : V, v₀ ∉ Finset.univ.image f := by
      by_contra hall_in; push Not at hall_in
      exact absurd (Finset.card_le_card (fun v _ ↦ hall_in v : Finset.univ ⊆ _)) (by omega)
    obtain ⟨v₀, hv₀⟩ := hex_out
    have hfv₀ : ∀ i : Fin 4, f i ≠ v₀ :=
      fun i h ↦ hv₀ (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
    let extFun : Fin 4 ⊕ Unit → V := Sum.elim f (fun _ ↦ v₀)
    have hext_inj : Function.Injective extFun := by
      rintro (i | ⟨⟩) (j | ⟨⟩) heq
      · exact congrArg Sum.inl (f.injective heq)
      · exact absurd heq (hfv₀ i)
      · exact absurd heq.symm (hfv₀ j)
      · rfl
    let fExt : Copy (cycleGraph 4 ⊕g (⊥ : SimpleGraph Unit)) (⊤ : SimpleGraph V) :=
      ⟨⟨extFun, fun {p q} hpq ↦ hext_inj.ne ((cycleGraph 4 ⊕g ⊥).ne_of_adj hpq)⟩, hext_inj⟩
    have hfExt_rb : C.IsRainbowGraphCopy fExt := by
      rw [EdgeLabeling.isRainbowGraphCopy_iff_get]
      rintro (i₁ | ⟨⟩) (j₁ | ⟨⟩) (i₂ | ⟨⟩) (j₂ | ⟨⟩) h₁ h₂ heq
      · simp only [sum_adj_inl] at h₁ h₂
        exact congrArg (Sym2.map Sum.inl)
          ((EdgeLabeling.isRainbowGraphCopy_iff_get.mp hf) h₁ h₂ heq)
      all_goals simp at h₁ h₂
    exact hfree fExt hfExt_rb
  · rintro ⟨k, -, ⟨e₁⟩, _⟩
    exact not_connected_sum (e₁.connected_iff.mpr (connected_subdividedStar k))

/-- Explicit connected-$H_1$, disconnected-$H_2$ counterexample on $\mathcal{H}_0$ (`pathGraph 4`
over `pathGraph 2 ⊕g pathGraph 2`): $|V(2K_2)| = 4 \ge 4$, $P_4$ is connected,
$2K_2 \subsetneq P_4$, and $P_4 \le 2K_2$, yet $(P_4, 2K_2)$ is not isomorphic to
$(K_{1,k}^+, K_{1,k})$ for any $k \ge 3$. -/
theorem clms_disconnected_path4_counterexample :
    4 ≤ Fintype.card (Fin 2 ⊕ Fin 2) ∧
    (pathGraph 4).Connected ∧
    IsStrictSubgraph (pathGraph 2 ⊕g pathGraph 2) (pathGraph 4) ∧
    RainbowPreorder (pathGraph 4) (pathGraph 2 ⊕g pathGraph 2) ∧
    ¬ ∃ k : ℕ, 3 ≤ k ∧
      Nonempty (pathGraph 4 ≃g subdividedStar k) ∧
      Nonempty ((pathGraph 2 ⊕g pathGraph 2) ≃g starGraph (0 : Fin (k + 1))) := by
  refine ⟨by decide, connected_pathGraph_add_one 3, ?_, rainbowPreorder_pathGraph_four _, ?_⟩
  · refine ⟨⟨{
      toHom := {
        toFun | .inl 0 => 0 | .inl 1 => 1 | .inr 0 => 2 | .inr 1 => 3
        map_rel' := by
          rintro (i | i) (j | j) hij
          · simp only [sum_adj_inl] at hij
            fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
          · simp at hij
          · simp at hij
          · simp only [sum_adj_inr] at hij
            fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide }
      injective' := by
        rintro (i | i) (j | j) heq <;>
          fin_cases i <;> fin_cases j <;> first | exact absurd heq (by decide) | rfl }⟩,
      ⟨fun e ↦ not_connected_sum (e.connected_iff.mp (connected_pathGraph_add_one 3))⟩⟩
  · rintro ⟨k, hk3, ⟨e₁⟩, _⟩
    have h := Fintype.card_congr e₁.toEquiv
    rw [Fintype.card_fin, card_verts_subdividedStar (by omega)] at h
    omega

end Papers.arxiv_2502_00667
