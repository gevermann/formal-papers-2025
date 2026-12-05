module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Carey, Marina Maciel Ansanelli, Elie
   Wolfe, Robin J. Evans, "Distinguishability of causal structures under latent confounding and
   selection", arXiv:2509.20433, https://arxiv.org/abs/2509.20433, DOI:
   https://doi.org/10.1515/jci-2025-0067. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20433.SmDG
public import Papers.arxiv_2509_20433.InvariancesSpecial

/-!
# Unshielded-Collider Elimination and Clique-Potential Absorption

Formalizes selected-vertex deletion `eraseSel`, unshielded-collider absence
`CausalGraph.HasNoUnshieldedCollidersOn`, constructive topological clique-potential absorption
(`exists_param_absorb_clique_potential`), and Lemma `le:no-unshielded-colliders`
(`obsEquiv_eraseSel_of_no_unshielded_colliders`) of `arXiv:2509.20433` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), together with `nc_ofKernels_visFun`, `postMulSum`,
`paSp`, and `paMk` for downstream observational-equivalence proofs.

## Main declarations

- `Papers.«arxiv-2509.20433».eraseSel`, `eraseSel_adj`
- `Papers.«arxiv-2509.20433».CausalGraph.HasNoUnshieldedCollidersOn`,
  `CausalGraph.hasNoUnshieldedCollidersOn_iff`
- `Papers.«arxiv-2509.20433».exists_param_absorb_clique_potential`
- `Papers.«arxiv-2509.20433».obsEquiv_eraseSel_of_no_unshielded_colliders`

## Source correspondence

- `arXiv:2509.20433`, `supp_arXiv.tex`, `app_selected_removal2`: `le:no-unshielded-colliders`.

## Formalization notes

- None in this module.
-/

public section

namespace Papers.arxiv_2509_20433

open ProbabilityTheory

universe u v w

/-- Delete a single selected vertex `s₀ : D.S` from `D` (`D_{-s₀}`). -/
@[expose] noncomputable def eraseSel {V : Type u} (D : CausalDAG V) (s₀ : D.S) : CausalDAG V :=
  let mv := CausalVertex.mapNonVis (V := V) (M₁ := D.M) id (Subtype.val : {s : D.S // s ≠ s₀} → _)
  let g : Digraph (CausalVertex V D.M {s : D.S // s ≠ s₀}) := ⟨fun u w ↦ D.graph.Adj (mv u) (mv w)⟩
  { M := D.M, S := {s : D.S // s ≠ s₀},
    instFintypeS := @Subtype.fintype D.S (· ≠ s₀) (Classical.decPred _) D.instFintypeS,
    graph := g, acyclic := Digraph.Hom.isAcyclic_of_codomain
      ({ toFun := mv, map_rel' := id } : Digraph.Hom g D.graph) D.acyclic }

/-- Adjacency characterization for `eraseSel D s₀`. -/
@[simp] lemma eraseSel_adj {V : Type u} (D : CausalDAG V) (s₀ : D.S)
    (u w : (eraseSel D s₀).Vertex) : (eraseSel D s₀).graph.Adj u w ↔ D.graph.Adj
      ((CausalVertex.mapNonVis id Subtype.val : (eraseSel D s₀).Vertex → D.Vertex) u)
      ((CausalVertex.mapNonVis id Subtype.val : (eraseSel D s₀).Vertex → D.Vertex) w) := Iff.rfl

/-- `G` has no unshielded colliders on `A` if every `u₁ → z ← u₂` (`z ∈ A`, `u₁ ≠ u₂`) has an
edge between `u₁` and `u₂`. -/
@[expose] def CausalGraph.HasNoUnshieldedCollidersOn {V : Type u} (G : CausalGraph V)
    (A : Set G.Vertex) : Prop := ∀ z ∈ A, ∀ u₁ u₂ : G.Vertex,
  G.graph.Adj u₁ z → G.graph.Adj u₂ z → u₁ ≠ u₂ → G.graph.Adj u₁ u₂ ∨ G.graph.Adj u₂ u₁

/-- Characterization of `CausalGraph.HasNoUnshieldedCollidersOn`. -/
@[simp] lemma CausalGraph.hasNoUnshieldedCollidersOn_iff {V : Type u} {G : CausalGraph V}
    {A : Set G.Vertex} : G.HasNoUnshieldedCollidersOn A ↔ ∀ z ∈ A, ∀ u₁ u₂ : G.Vertex,
      G.graph.Adj u₁ z → G.graph.Adj u₂ z → u₁ ≠ u₂ → G.graph.Adj u₁ u₂ ∨ G.graph.Adj u₂ u₁ :=
  Iff.rfl

/-! ### Constructive Clique-Potential Absorption and Lemma `le:no-unshielded-colliders` -/

lemma nc_ofKernels_visFun {V : Type u} {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] {αM : G.M → Type (max u v)} [∀ m, Fintype (αM m)] [∀ m, Nonempty (αM m)]
    {αS : G.S → Type (max u v)} [∀ s, Fintype (αS s)] {zeroS visF margK selK hMarg hSel}
    (c : V) (pa) : (CausalParam.ofKernels (G := G) (α := α) αM αS zeroS visF margK selK hMarg
      hSel).visFun c pa = visF c pa := by
  have h0 := (CausalParam.ofKernelsK_vis visF margK selK c pa (ULift.up (visF c pa))).symm.trans
    ((CausalParam.ofKernels (G := G) (α := α) αM αS zeroS visF margK selK hMarg hSel).K_vis_apply
      c pa (ULift.up (visF c pa)))
  rw [indEq_self] at h0; by_contra hne; exact one_ne_zero (h0.trans (indEq_of_ne (Ne.symm hne)))

lemma postMulSum {β : Type*} [Fintype β] {w : β → ℝ} (hw : ∀ y, 0 ≤ w y) (x : β) :
    posteriorDist w x * (∑ y, w y) = w x := by
  rw [posteriorDist_apply]; split_ifs with hpos; · exact div_mul_cancel₀ _ hpos.ne'
  · have hz := le_antisymm (not_lt.mp hpos) (Finset.sum_nonneg fun y _ ↦ hw y)
    rw [hz, mul_zero, (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hw y).mp hz x (Finset.mem_univ _)]

private lemma nonempty_vis_of_pos {V : Type u} {α : V → Type v} {f : (∀ a, α a) → ℝ}
    (h : 0 < ∑' x, f x) : ∀ a : V, Nonempty (α a) := by
  classical
  by_contra hnot; push Not at hnot; obtain ⟨a₀, ha₀⟩ := hnot
  have _ : IsEmpty (∀ a : V, α a) := ⟨fun g ↦ ha₀.false (g a₀)⟩; exact h.ne' tsum_empty

private lemma inN {V : Type*} {G : Digraph V} {u w : V} (h : G.Adj u w) :
    u ∈ G.inNeighborSet w := Digraph.mem_inNeighborSet_iff.mpr h

/-- Type of parent assignments at vertex `w` in `D` for space families `(α, αM, αS)`. -/
abbrev paSp {V : Type u} (D : CausalDAG V) (α : V → Type v) (αM : D.M → Type (max u v))
    (αS : D.S → Type (max u v)) (w : D.Vertex) :=
  ∀ u : D.graph.inNeighborSet w, causalSpaceFamily α αM αS u.1

/-- Restriction of `P.mkAssign xV xM P.zeroS` to the parent set of `w` in `D`. -/
noncomputable abbrev paMk {V : Type u} {D : CausalDAG V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam D.toCausalGraph α) (xV : ∀ a, α a)
    (xM : ∀ m, P.αM m) {w : D.Vertex} (u : D.graph.inNeighborSet w) : P.vertexSpace u.1 :=
  P.mkAssign xV xM P.zeroS u.1

@[simp] lemma paMk_apply {V : Type u} {D : CausalDAG V} {α : V → Type v} [∀ a, Fintype (α a)]
    (P : CausalParam D.toCausalGraph α) (xV : ∀ a, α a) (xM : ∀ m, P.αM m) {w : D.Vertex}
    (u : D.graph.inNeighborSet w) : paMk P xV xM u = P.mkAssign xV xM P.zeroS u.1 := rfl

lemma paMk_eq {V : Type u} {D : CausalDAG V} {α : V → Type v} [∀ a, Fintype (α a)]
    (P : CausalParam D.toCausalGraph α) (w : D.Vertex) (xV₁ xV₂ : ∀ a, α a)
    (xM₁ xM₂ : ∀ m, P.αM m) (hV : ∀ a, D.graph.Adj (.vis a) w → xV₁ a = xV₂ a)
    (hM : ∀ m, D.graph.Adj (.marg m) w → xM₁ m = xM₂ m) :
    (fun u : D.graph.inNeighborSet w ↦ P.mkAssign xV₁ xM₁ P.zeroS u.1) =
      paMk P xV₂ xM₂ (w := w) := funext fun ⟨u, hu⟩ ↦ by cases u with
  | vis a => exact (P.mkAssign_vis ..).trans ((hV a hu) ▸ (P.mkAssign_vis ..).symm)
  | marg m => exact (P.mkAssign_marg ..).trans ((hM m hu) ▸ (P.mkAssign_marg ..).symm)
  | sel s => exact (P.mkAssign_sel ..).trans (P.mkAssign_sel ..).symm

private lemma ne_of_adj_sel_self {V : Type u} {D : CausalDAG V} {s s₀ : D.S}
    (h : (.sel s : D.Vertex) ∈ D.graph.inNeighborSet (.sel s₀)) : s ≠ s₀ := by
  intro hs; subst hs
  exact D.acyclic.not_transGen_self (.sel s) (.single (Digraph.mem_inNeighborSet_iff.mp h))

private lemma absorb_clique_ind {V : Type u} [Fintype V] (D : CausalDAG V) {A : Set D.Vertex}
    (hAnc : D.graph.IsAncestral A) (hNoU : D.toCausalGraph.HasNoUnshieldedCollidersOn A)
    (σ : Fin (Fintype.card D.Vertex) ≃ D.Vertex) (hσ : D.graph.IsTopologicalOrdering σ)
    {α : V → Type v} [∀ a, Fintype (α a)] [∀ a, Nonempty (α a)] :
    ∀ (k : ℕ) (P : CausalParam D.toCausalGraph α) (C : Set D.Vertex), C ⊆ A →
      (∀ u ∈ C, ∀ w ∈ C, u ≠ w → D.graph.Adj u w ∨ D.graph.Adj w u) →
      (∀ w ∈ C, (σ.symm w).val < k) → ∀ (ψ : (∀ w : D.Vertex, P.vertexSpace w) → ℝ),
      (∀ x, 0 ≤ ψ x) → (∀ x y, (∀ w ∈ C, x w = y w) → ψ x = ψ y) →
      0 < (∑' xV : ∀ a, α a, ∑' xM : ∀ m, P.αM m, bayesianJointDist D.graph P.K
        (P.mkAssign xV xM P.zeroS) * ψ (P.mkAssign xV xM P.zeroS)) →
      ∃ (P' : CausalParam D.toCausalGraph α) (c : ℝ), 0 < c ∧ ∀ xV : ∀ a, α a,
        (∑' xM : ∀ m, P.αM m, bayesianJointDist D.graph P.K (P.mkAssign xV xM P.zeroS) *
          ψ (P.mkAssign xV xM P.zeroS)) = c * smoJointWeight P' xV := by
  classical
  intro k; induction k with
  | zero =>
    intro P C _ _ hk ψ hψ_nn hψ_dep hPos
    let x₀ : ∀ w : D.Vertex, P.vertexSpace w := fun _ ↦ Classical.arbitrary _
    have hψ_c x : ψ x = ψ x₀ := hψ_dep x x₀ fun w hw ↦ absurd (hk w hw) (Nat.not_lt_zero _)
    refine ⟨P, ψ x₀, lt_of_le_of_ne (hψ_nn x₀) fun h ↦ hPos.ne' (by simp [hψ_c, ← h]), fun xV ↦ ?_⟩
    rw [smoJointWeight_def, tsum_fintype, tsum_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [hψ_c, mul_comm]
  | succ k ih =>
    intro P C hCA hClique hk ψ hψ_nn hψ_dep hPos
    by_cases hlt : k < Fintype.card D.Vertex
    · let iS : Fin (Fintype.card D.Vertex) := ⟨k, hlt⟩
      by_cases hwS : σ iS ∈ C
      · have hTop := D.acyclic.isTopologicalOrdering_iff_adj_imp_lt.mp hσ
        have hPaSub u (hu : u ∈ C) (hne : u ≠ σ iS) : u ∈ D.graph.inNeighborSet (σ iS) :=
          (hClique u hu (σ iS) hwS hne).elim inN fun h ↦ absurd (lt_of_le_of_ne
            (Nat.lt_succ_iff.mp (hk u hu)) fun heq ↦ hne ((σ.apply_symm_apply u).symm.trans
              (congrArg σ (Fin.ext heq)))) (Nat.not_lt.mpr (lt_of_eq_of_lt
                (congrArg Fin.val (σ.symm_apply_apply iS)).symm (hTop h)).le)
        have hIn {w₀} (hw₀ : w₀ = σ iS) : {u | u ∈ D.graph.inNeighborSet w₀} ⊆ A ∧
            (∀ u ∈ D.graph.inNeighborSet w₀, ∀ w ∈ D.graph.inNeighborSet w₀, u ≠ w →
              D.graph.Adj u w ∨ D.graph.Adj w u) ∧
            ∀ u ∈ D.graph.inNeighborSet w₀, (σ.symm u).val < k := by
          subst hw₀; exact ⟨fun _ hu ↦ hAnc hu (hCA hwS), fun u hu w hw hne ↦
            hNoU (σ iS) (hCA hwS) u w hu hw hne, fun _ hu ↦
              lt_of_lt_of_eq (hTop hu) (congrArg Fin.val (σ.symm_apply_apply iS))⟩
        let extPa w₀ (pa : ∀ u : D.graph.inNeighborSet w₀, P.vertexSpace u.1)
            (y : P.vertexSpace w₀) w : P.vertexSpace w := if hw : w = w₀ then hw ▸ y else
          if hu : D.graph.Adj w w₀ then pa ⟨w, inN hu⟩ else Classical.arbitrary _
        have hψ_ext w₀ (hw₀ : w₀ = σ iS) x : ψ x = ψ (extPa w₀ (fun u ↦ x u.1) (x w₀)) := by
          subst hw₀; refine hψ_dep x _ fun w hw ↦ ?_; dsimp only [extPa]
          by_cases heq : w = σ iS; · subst heq; simp
          · simp [heq, Digraph.mem_inNeighborSet_iff.mp (hPaSub w hw heq)]
        rcases hCase : σ iS with vS | mS | sS
        · let ψ' (x : ∀ w, P.vertexSpace w) :=
            ψ (extPa (.vis vS) (fun u ↦ x u.1) (ULift.up (P.visFun vS (fun u ↦ x u.1))))
          have hPEq xV xM : bayesianJointDist D.graph P.K (P.mkAssign xV xM P.zeroS) *
              ψ (P.mkAssign xV xM P.zeroS) = bayesianJointDist D.graph P.K
                (P.mkAssign xV xM P.zeroS) * ψ' (P.mkAssign xV xM P.zeroS) := by
            by_cases hv : xV vS = P.visFun vS (paMk P xV xM)
            · exact congrArg (_ * ·) ((hψ_ext (.vis vS) hCase.symm _).trans (by
                rw [P.mkAssign_vis, hv]))
            · rw [bayesianJointDist_apply, Finset.prod_eq_zero (Finset.mem_univ (.vis vS))
                (by rw [P.mkAssign_vis, P.K_vis_apply, indEq_of_ne hv]), zero_mul, zero_mul]
          obtain ⟨h1, h2, h3⟩ := hIn hCase.symm
          obtain ⟨P', c, hc, hEq⟩ := ih P _ h1 h2 h3 ψ' (fun _ ↦ hψ_nn _)
            (fun _ _ hxy ↦ congrArg (fun pa ↦ ψ (extPa (.vis vS) pa (ULift.up (P.visFun vS pa))))
              (funext fun ⟨u, hu⟩ ↦ hxy u hu)) (lt_of_lt_of_eq hPos (by simp_rw [hPEq]))
          exact ⟨P', c, hc, fun xV ↦ Eq.trans (by simp_rw [hPEq]) (hEq xV)⟩
        · let ψAt pa y := ψ (extPa (.marg mS) pa y)
          let mK m (pa : ∀ u : D.graph.inNeighborSet (.marg m), P.vertexSpace u.1) (x : P.αM m) :=
            if hm : m = mS then posteriorDist (fun y ↦
              P.K (.marg mS) (hm ▸ pa) y * ψAt (hm ▸ pa) y) (hm ▸ x) else P.K (.marg m) pa x
          let P1 : CausalParam D.toCausalGraph α := CausalParam.ofKernels P.αM P.αS P.zeroS
            P.visFun mK (fun s pa x ↦ P.K (.sel s) pa x) (fun m _ ↦ by
              dsimp only [mK]; split_ifs with hm
              · subst hm; exact isProbDist_posteriorDist fun y ↦
                  mul_nonneg (P.isCPT.nonneg (.marg m) _ y) (hψ_nn _)
              · exact P.isCPT (.marg m) _) (fun s pa ↦ P.isCPT (.sel s) pa)
          have hP1_m m pa x : P1.K (.marg m) pa x = mK m pa x := CausalParam.ofKernelsK_marg ..
          have hP1_s s pa x : P1.K (.sel s) pa x = P.K (.sel s) pa x :=
            CausalParam.ofKernelsK_sel ..
          let ψ' (x : ∀ w, P1.vertexSpace w) :=
            ∑ y : P.αM mS, P.K (.marg mS) (fun u ↦ x u.1) y * ψAt (fun u ↦ x u.1) y
          have hPEq xV xM : bayesianJointDist D.graph P.K (P.mkAssign xV xM P.zeroS) *
              ψ (P.mkAssign xV xM P.zeroS) = bayesianJointDist D.graph P1.K
                (P1.mkAssign xV xM P1.zeroS) * ψ' (P1.mkAssign xV xM P1.zeroS) := by
            let asg := P.mkAssign xV xM P.zeroS
            have hx1 : P1.mkAssign xV xM P1.zeroS = asg := funext fun
              | .vis _ => (P1.mkAssign_vis ..).trans (P.mkAssign_vis ..).symm
              | .marg _ => (P1.mkAssign_marg ..).trans (P.mkAssign_marg ..).symm
              | .sel _ => (P1.mkAssign_sel ..).trans (P.mkAssign_sel ..).symm
            rw [hx1, hψ_ext (.marg mS) hCase.symm _, bayesianJointDist_apply,
              bayesianJointDist_apply, Fintype.prod_eq_mul_prod_subtype_ne _ (.marg mS),
              Fintype.prod_eq_mul_prod_subtype_ne (fun w ↦ P1.K w (fun u ↦ asg u.1) (asg w))
                (.marg mS)]
            have hO : (∏ w : {w : D.Vertex // w ≠ .marg mS}, P.K w.1 (fun u ↦ asg u.1) (asg w.1))
                = ∏ w : {w : D.Vertex // w ≠ .marg mS}, P1.K w.1 (fun u ↦ asg u.1) (asg w.1) :=
              Finset.prod_congr rfl fun
                | ⟨.vis _, _⟩, _ => by
                  dsimp only; rw [P.K_vis_apply, P1.K_vis_apply, nc_ofKernels_visFun]
                | ⟨.marg _, hw⟩, _ => by
                  rw [hP1_m]; dsimp only [mK]
                  exact (dite_eq_right_iff.mpr fun hm ↦ (hw (congrArg _ hm)).elim).symm
                | ⟨.sel _, _⟩, _ => (hP1_s ..).symm
            have hPost : P1.K (.marg mS) (fun u ↦ asg u.1) (asg (.marg mS)) * ψ' asg =
                P.K (.marg mS) (fun u ↦ asg u.1) (asg (.marg mS)) *
                  ψAt (fun u ↦ asg u.1) (asg (.marg mS)) := by
              rw [hP1_m]; dsimp only [mK]; rw [dite_eq_left_iff.mpr fun hm ↦ (hm rfl).elim]
              exact postMulSum (fun y ↦ mul_nonneg (P.isCPT.nonneg (.marg mS) _ y) (hψ_nn _)) _
            rw [← hO, mul_right_comm (P.K _ _ _), mul_right_comm (P1.K _ _ _), hPost]
          obtain ⟨h1, h2, h3⟩ := hIn hCase.symm
          obtain ⟨P', c, hc, hEq⟩ := ih P1 _ h1 h2 h3 ψ'
            (fun _ ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg (P.isCPT.nonneg (.marg mS) _ y)
              (hψ_nn _)) (fun _ _ hxy ↦ congrArg (fun pa ↦ ∑ y : P.αM mS,
                P.K (.marg mS) pa y * ψAt pa y) (funext fun ⟨u, hu⟩ ↦ hxy u hu))
            (lt_of_lt_of_eq hPos (by simp_rw [hPEq]; rfl))
          exact ⟨P', c, hc, fun xV ↦ Eq.trans (by simp_rw [hPEq]; rfl) (hEq xV)⟩
        · let ψ' (x : ∀ w, P.vertexSpace w) :=
            ψ (fun w ↦ if hw : w = .sel sS then hw ▸ P.zeroS sS else x w)
          have hC'lt w (hw : w ∈ C \ {.sel sS}) : (σ.symm w).val < k := lt_of_le_of_ne
            (Nat.lt_succ_iff.mp (hk w hw.1)) fun heq ↦ hw.2 (hCase ▸
              (σ.apply_symm_apply w).symm.trans (congrArg σ (Fin.ext heq)))
          have hψ'_eq xV xM : ψ (P.mkAssign xV xM P.zeroS) = ψ' (P.mkAssign xV xM P.zeroS) :=
            congrArg ψ (funext fun w ↦ by
              split_ifs with hw <;> [subst hw; rfl]; exact P.mkAssign_sel _ _ _ _)
          obtain ⟨P', c, hc, hEq⟩ := ih P (C \ {.sel sS}) (Set.sdiff_subset.trans hCA)
            (fun u hu w hw hne ↦ hClique u hu.1 w hw.1 hne) hC'lt ψ' (fun _ ↦ hψ_nn _)
            (fun _ _ hxy ↦ hψ_dep _ _ fun w hw ↦ by
              by_cases hwe : w = .sel sS <;> [simp [hwe]; simpa [hwe] using hxy w ⟨hw, hwe⟩])
            (lt_of_lt_of_eq hPos (by simp_rw [hψ'_eq]))
          exact ⟨P', c, hc, fun xV ↦ Eq.trans (by simp_rw [hψ'_eq]) (hEq xV)⟩
      · exact ih P C hCA hClique (fun w hw ↦ lt_of_le_of_ne (Nat.lt_succ_iff.mp (hk w hw)) fun h ↦
          hwS (((σ.apply_symm_apply w).symm.trans (congrArg σ (Fin.ext h :
            σ.symm w = iS))) ▸ hw)) ψ hψ_nn hψ_dep hPos
    · exact ih P C hCA hClique (fun w _ ↦ lt_of_lt_of_le (σ.symm w).2 (not_lt.mp hlt))
        ψ hψ_nn hψ_dep hPos

/-- Constructive topological clique-potential absorption (`le:no-unshielded-colliders`). -/
theorem exists_param_absorb_clique_potential {V : Type u} [Fintype V] (D : CausalDAG V)
    {A : Set D.Vertex} (hAnc : D.graph.IsAncestral A)
    (hNoUnsh : D.toCausalGraph.HasNoUnshieldedCollidersOn A)
    {α : V → Type v} [∀ a, Fintype (α a)] (P : CausalParam D.toCausalGraph α)
    {C : Set D.Vertex} (hCA : C ⊆ A)
    (hClique : ∀ u ∈ C, ∀ w ∈ C, u ≠ w → D.graph.Adj u w ∨ D.graph.Adj w u)
    (ψ : (∀ w : D.Vertex, P.vertexSpace w) → ℝ) (hψ_nn : ∀ x, 0 ≤ ψ x)
    (hψ_dep : ∀ x y, (∀ w ∈ C, x w = y w) → ψ x = ψ y)
    (hPos : 0 < ∑' xV : ∀ a, α a, ∑' xM : ∀ m, P.αM m,
      bayesianJointDist D.graph P.K (P.mkAssign xV xM P.zeroS) * ψ (P.mkAssign xV xM P.zeroS)) :
    ∃ (P' : CausalParam D.toCausalGraph α) (c : ℝ), 0 < c ∧ ∀ xV : ∀ a, α a,
      (∑' xM : ∀ m, P.αM m, bayesianJointDist D.graph P.K (P.mkAssign xV xM P.zeroS) *
        ψ (P.mkAssign xV xM P.zeroS)) = c * smoJointWeight P' xV := by
  classical
  have _ : ∀ a : V, Nonempty (α a) := nonempty_vis_of_pos hPos
  obtain ⟨σ, hσ⟩ := D.acyclic.exists_isTopologicalOrdering
  exact absorb_clique_ind D hAnc hNoUnsh σ hσ (Fintype.card D.Vertex) P C hCA hClique
    (fun w _ ↦ (σ.symm w).2) ψ hψ_nn hψ_dep hPos

private noncomputable abbrev rCastPa {V : Type u} {D : CausalDAG V} (s₀ : D.S)
    {α : V → Type v} [∀ a, Fintype (α a)]
    (P : CausalParam D.toCausalGraph α) (w' : (eraseSel D s₀).Vertex)
    (pa : paSp (eraseSel D s₀) α P.αM (fun s : (eraseSel D s₀).S ↦ P.αS s.1) w') :
    ∀ u : D.graph.inNeighborSet (CausalVertex.mapNonVis id Subtype.val w'), P.vertexSpace u.1
  | ⟨.vis a, hu⟩ => pa ⟨.vis a, hu⟩ | ⟨.marg m, hu⟩ => pa ⟨.marg m, hu⟩
  | ⟨.sel s, hu⟩ => @dite _ (s = s₀) (Classical.propDecidable _)
      (fun hs ↦ hs ▸ P.zeroS s₀) (fun hs ↦ pa ⟨.sel ⟨s, hs⟩, hu⟩)

/-- Lemma `le:no-unshielded-colliders` (`supp_arXiv.tex:1165-1190`): deleting a selected
vertex `s₀` whose ancestry `an_D(s₀)` contains no unshielded colliders preserves observational
equivalence. -/
theorem obsEquiv_eraseSel_of_no_unshielded_colliders {V : Type u} [Fintype V]
    (D : CausalDAG V) (s₀ : D.S)
    (hNoUnsh : D.toCausalGraph.HasNoUnshieldedCollidersOn (D.toCausalGraph.ancestors {.sel s₀}))
    (α : V → Type v) [∀ a, Fintype (α a)] : ObsEquiv D (eraseSel D s₀) α := by
  classical
  let ι : (eraseSel D s₀).toCausalGraph.SubgraphEmbedding D.toCausalGraph :=
    ⟨Function.Embedding.refl _, ⟨Subtype.val, Subtype.val_injective⟩, fun h ↦ h⟩
  refine obsEquiv_iff.mpr (Set.Subset.antisymm (obsDominates_iff.mp ?_)
    (obsDominates_iff.mp (obsDominates_of_isSubgraph ι α)))
  rw [obsDominates_iff]; intro p hp; obtain ⟨P, hsel, rfl⟩ := mem_smoModel_iff.mp hp
  let mapV : (eraseSel D s₀).Vertex → D.Vertex := CausalVertex.mapNonVis id Subtype.val
  have hmap_inj : Function.Injective mapV := by
    rintro (a | m | ⟨s, _⟩) (b | m' | ⟨s', _⟩) h <;> cases h <;> rfl
  let _ : ∀ m : (eraseSel D s₀).M, Fintype (P.αM m) := P.instFintypeαM
  let _ : ∀ m : (eraseSel D s₀).M, Nonempty (P.αM m) := P.instNonemptyαM
  let _ : ∀ s : (eraseSel D s₀).S, Fintype (P.αS s.1) := fun s ↦ P.instFintypeαS s.1
  let P₀ : CausalParam (eraseSel D s₀).toCausalGraph α := CausalParam.ofKernels P.αM
    (fun s : (eraseSel D s₀).S ↦ P.αS s.1) (fun s ↦ P.zeroS s.1)
    (fun a pa ↦ P.visFun a (rCastPa s₀ P (.vis a) pa))
    (fun m pa ↦ P.K (.marg m) (rCastPa s₀ P (.marg m) pa))
    (fun s pa ↦ P.K (.sel s.1) (rCastPa s₀ P (.sel s) pa))
    (fun m _ ↦ P.isCPT (.marg m) _) (fun s _ ↦ P.isCPT (.sel s.1) _)
  have hP₀_v a pa : P₀.visFun a pa = P.visFun a (rCastPa s₀ P (.vis a) pa) :=
    nc_ofKernels_visFun a pa
  have hP₀_m m pa x : P₀.K (.marg m) pa x = P.K (.marg m) (rCastPa s₀ P (.marg m) pa) x :=
    CausalParam.ofKernelsK_marg ..
  have hP₀_s s pa x : P₀.K (.sel s) pa x = P.K (.sel s.1) (rCastPa s₀ P (.sel s) pa) x :=
    CausalParam.ofKernelsK_sel ..
  let castS₀ (x' : ∀ w' : (eraseSel D s₀).Vertex, P₀.vertexSpace w') :
      ∀ u : D.graph.inNeighborSet (.sel s₀), P.vertexSpace u.1
    | ⟨.vis a, _⟩ => x' (.vis a) | ⟨.marg m, _⟩ => x' (.marg m)
    | ⟨.sel s, hu⟩ => x' (.sel ⟨s, ne_of_adj_sel_self hu⟩)
  let ψ x' := P.K (.sel s₀) (castS₀ x') (P.zeroS s₀)
  have hW xV : smoJointWeight P xV = ∑' xM : ∀ m, P₀.αM m, bayesianJointDist
      (eraseSel D s₀).graph P₀.K (P₀.mkAssign xV xM P₀.zeroS) * ψ (P₀.mkAssign xV xM P₀.zeroS) := by
    rw [smoJointWeight_def, tsum_fintype, tsum_fintype]; refine Finset.sum_congr rfl fun xM _ ↦ ?_
    let xM₀ : ∀ m : (eraseSel D s₀).M, P₀.αM m := xM
    have hceq w' : rCastPa s₀ P w' (paMk P₀ xV xM₀) =
        fun u : D.graph.inNeighborSet (mapV w') ↦ P.mkAssign xV xM P.zeroS u.1 :=
      funext fun ⟨u, hu⟩ ↦ by
        rcases u with a | m | s <;> dsimp only [rCastPa, paMk]
        · exact (P₀.mkAssign_vis ..).trans (P.mkAssign_vis ..).symm
        · exact (P₀.mkAssign_marg ..).trans (P.mkAssign_marg ..).symm
        · split_ifs with hs
          · subst hs; exact (P.mkAssign_sel ..).symm
          · exact (P₀.mkAssign_sel xV xM₀ P₀.zeroS _).trans (P.mkAssign_sel ..).symm
    change bayesianJointDist D.graph P.K (P.mkAssign xV xM P.zeroS) = bayesianJointDist
      (eraseSel D s₀).graph P₀.K (P₀.mkAssign xV xM₀ P₀.zeroS) * ψ (P₀.mkAssign xV xM₀ P₀.zeroS)
    rw [bayesianJointDist_apply, bayesianJointDist_apply, prod_causalVertex, prod_causalVertex,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀), prod_erase_eq_subtype s₀,
      mul_comm (P.K (.sel s₀) _ _), ← mul_assoc]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun a _ ↦ by
        rw [P₀.mkAssign_vis, P.mkAssign_vis, P₀.K_vis_apply, P.K_vis_apply, hP₀_v]
        exact congrArg (fun pa ↦ indEq (xV a) (P.visFun a pa)) (hceq (.vis a)).symm)
      (Finset.prod_congr rfl fun m _ ↦ by
        let m₀ : (eraseSel D s₀).M := m
        rw [show P.mkAssign xV xM P.zeroS (.marg m) = xM m from P.mkAssign_marg ..,
          show P₀.mkAssign xV xM₀ P₀.zeroS (.marg m₀) = xM₀ m₀ from P₀.mkAssign_marg .., hP₀_m m₀]
        exact congrArg (fun pa ↦ P.K (.marg m) pa (xM m)) (hceq (.marg m₀)).symm))
      (by rw [congrArg (fun i ↦ @Finset.prod _ _ _ (@Finset.univ _ i) _) (Subsingleton.elim _ _)]
          exact Finset.prod_congr rfl fun s _ ↦ by
            let s' : (eraseSel D s₀).S := s
            rw [show P.mkAssign xV xM P.zeroS (.sel s.1) = P.zeroS s.1 from P.mkAssign_sel ..,
              show P₀.mkAssign xV xM₀ P₀.zeroS (.sel s') = P₀.zeroS s' from P₀.mkAssign_sel ..,
              hP₀_s s']
            exact congrArg (fun pa ↦ P.K (.sel s.1) pa (P.zeroS s.1)) (hceq (.sel s')).symm))
      (by rw [P.mkAssign_sel]; exact congrArg (fun pa ↦ P.K (.sel s₀) pa (P.zeroS s₀))
            (funext fun ⟨u, hu⟩ ↦ by
              rcases u with a | m | s <;> dsimp only [castS₀]
              · exact (P.mkAssign_vis ..).trans (P₀.mkAssign_vis ..).symm
              · exact (P.mkAssign_marg ..).trans (P₀.mkAssign_marg ..).symm
              · exact (P.mkAssign_sel ..).trans
                  (P₀.mkAssign_sel xV xM₀ P₀.zeroS ⟨s, ne_of_adj_sel_self hu⟩).symm))
  have hPos : 0 < ∑' xV : ∀ a, α a, ∑' xM : ∀ m, P₀.αM m,
      bayesianJointDist (eraseSel D s₀).graph P₀.K (P₀.mkAssign xV xM P₀.zeroS) *
        ψ (P₀.mkAssign xV xM P₀.zeroS) := lt_of_lt_of_eq hsel (by
    rw [smoSelProb_def, tsum_fintype, tsum_fintype]; exact Finset.sum_congr rfl fun x _ ↦ hW x)
  obtain ⟨P', c, hc, hAb⟩ := exists_param_absorb_clique_potential (eraseSel D s₀)
    (A := {w' | mapV w' ∈ D.toCausalGraph.ancestors {.sel s₀}})
    (fun _ _ huw hw ↦ let ⟨z, hz, hzw⟩ := CausalGraph.mem_ancestors_iff.mp hw
      CausalGraph.mem_ancestors_iff.mpr ⟨z, hz, .head ((eraseSel_adj D s₀ _ _).mp huw) hzw⟩)
    (fun _ hz' _ _ h₁ h₂ hne ↦ hNoUnsh _ hz' _ _ h₁ h₂ (hmap_inj.ne hne))
    P₀ (C := {w' | D.graph.Adj (mapV w') (.sel s₀)})
    (fun _ hw' ↦ CausalGraph.mem_ancestors_iff (G := D.toCausalGraph).mpr ⟨_, rfl, .single hw'⟩)
    (fun _ hu' _ hw' hne ↦ hNoUnsh (.sel s₀) (CausalGraph.mem_ancestors_iff
      (G := D.toCausalGraph).mpr ⟨.sel s₀, rfl, .refl⟩) _ _ hu' hw' (hmap_inj.ne hne))
    ψ (fun _ ↦ P.isCPT.nonneg (.sel s₀) _ _) (fun _ _ hxy ↦ congrArg
      (fun pa ↦ P.K (.sel s₀) pa (P.zeroS s₀)) (funext fun ⟨u, hu⟩ ↦ by
        rcases u with a | m | s <;> dsimp only [castS₀] <;> [exact hxy (.vis a) hu;
          exact hxy (.marg m) hu; exact hxy (.sel ⟨s, ne_of_adj_sel_self hu⟩) hu])) hPos
  have hDist := smoDist_eq_of_smoJointWeight_smul P P' hc fun xV ↦ (hW xV).trans (hAb xV)
  exact mem_smoModel_iff.mpr ⟨P', hDist.1.mp hsel, hDist.2⟩

end Papers.arxiv_2509_20433
