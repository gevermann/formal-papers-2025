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

public import Papers.arxiv_2509_20433.ObsEquivNoColliders
import Papers.arxiv_2509_20433.InvariancesSpecial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Proposition 10 Counterexample (`figRunningObsEx3` vs `figRunningObsEx5`)

Formalizes Figures `fig_running_obs_ex3` and `fig_running_obs_ex5` of `arXiv:2509.20433` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), proving:
- `prop10_canGraph_sel_mismatch_ex3_ex5`: both smDGs share `selSys` while having `card S = 1` vs
  `card S = 2`, refuting the naive assumption in Proposition 10 (`prop:equivalence`);
- `figRunningObsEx3_obsEquiv_ex5`: direct observational equivalence over all finite alphabets `α`.

## Main declarations

- `Papers.«arxiv-2509.20433».figRunningObsEx3`, `figRunningObsEx5`
- `Papers.«arxiv-2509.20433».figRunningObsEx3_selSys_eq_ex5`
- `Papers.«arxiv-2509.20433».figRunningObsEx3_isLiftable`, `figRunningObsEx5_isLiftable`
- `Papers.«arxiv-2509.20433».prop10_canGraph_sel_mismatch_ex3_ex5`
- `Papers.«arxiv-2509.20433».figRunningObsEx3_obsEquiv_ex5`

## Source correspondence

- `arXiv:2509.20433`, `smdag_arXiv.tex`, `subsec:leveraging-mdag`: `prop:equivalence`,
  `fig_running_obs_ex3`, `fig_running_obs_ex5`.

## Formalization notes

- Proposition 10 (`prop:equivalence`, `smdag_arXiv.tex:1578-1595`): prose assumes liftable smDGs
  sharing `selSys` share selected vertices in `can(G)`, failing on `figRunningObsEx3`
  (`card S = 1`) vs `figRunningObsEx5` (`card S = 2`, special edge `2 → 0`;
  `prop10_canGraph_sel_mismatch_ex3_ex5`).
-/

public section

namespace Papers.arxiv_2509_20433

open ProbabilityTheory

universe v

private lemma inN {V : Type*} {G : Digraph V} {u w : V} (h : G.Adj u w) :
    u ∈ G.inNeighborSet w := Digraph.mem_inNeighborSet_iff.mpr h

private lemma nonempty_vis_of_pos {V : Type*} {α : V → Type v} {f : (∀ a, α a) → ℝ}
    (h : 0 < ∑' x, f x) : ∀ a : V, Nonempty (α a) := by
  classical
  by_contra hnot; push Not at hnot; obtain ⟨a₀, ha₀⟩ := hnot
  have _ : IsEmpty (∀ a : V, α a) := ⟨fun g ↦ ha₀.false (g a₀)⟩; exact h.ne' tsum_empty

/-- `fig_running_obs_ex3` (`smdag_arXiv.tex:1500`): `V = {0,1,2,3}`, no edges,
`margSys = ofGenerator {{0,1,2}, {3}}`, `selSys = ofGenerator {{2,3}}`. -/
@[expose] def figRunningObsEx3 : SmDG (Fin 4) :=
  { dirGraph := { Adj := fun _ _ ↦ False },
    margSys := IndependenceSystem.ofGenerator {{0, 1, 2}, {3}},
    selSys := IndependenceSystem.ofGenerator {{2, 3}} }

/-- `fig_running_obs_ex5` (`smdag_arXiv.tex:1615`): `V = {0,1,2,3}`, edges `1 → 0`, `2 → 0`,
`margSys = ofGenerator {{0}, {1,2}, {3}}`, `selSys = ofGenerator {{2,3}}`. -/
@[expose] def figRunningObsEx5 : SmDG (Fin 4) :=
  { dirGraph := { Adj := fun u w ↦ (u = 1 ∧ w = 0) ∨ (u = 2 ∧ w = 0) },
    margSys := IndependenceSystem.ofGenerator {{0}, {1, 2}, {3}},
    selSys := IndependenceSystem.ofGenerator {{2, 3}} }

/-- Both `figRunningObsEx3` and `figRunningObsEx5` share the same selected independence system. -/
lemma figRunningObsEx3_selSys_eq_ex5 : figRunningObsEx3.selSys = figRunningObsEx5.selSys := rfl

private lemma transGen_10 {r : Fin 4 → Fin 4 → Prop} (hr : ∀ x y, r x y → x = 1 ∧ y = 0)
    {x y : Fin 4} (h : Relation.TransGen r x y) : x = 1 ∧ y = 0 := by
  induction h with | single h1 => exact hr _ _ h1 | tail _ h2 ih => cases ih.2; cases (hr _ _ h2).1

private lemma ex5_ord_iff (a b : Fin 4) : figRunningObsEx5.IsOrdinaryEdge a b ↔ a = 1 ∧ b = 0 := by
  rw [SmDG.isOrdinaryEdge_iff]; refine ⟨fun ⟨h, hn⟩ ↦ h.elim id fun h2 ↦ (hn
    ⟨IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{2, 3}, rfl, by simp [h2.1]⟩),
     IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{0}, .inl rfl, by simp [h2.2]⟩)⟩).elim,
    fun ⟨ha, hb⟩ ↦ ⟨.inl ⟨ha, hb⟩, fun ⟨h1, _⟩ ↦ ?_⟩⟩
  rcases IndependenceSystem.mem_ofGenerator_iff.mp h1 with h0 | ⟨_, rfl, hs'⟩
  · exact Set.singleton_ne_empty _ h0
  · subst ha; exact absurd (hs' rfl : (1 : Fin 4) ∈ ({2, 3} : Set (Fin 4))) (by decide)

/-- `figRunningObsEx3` is liftable. -/
lemma figRunningObsEx3_isLiftable : figRunningObsEx3.IsLiftable := by
  rw [SmDG.isLiftable_iff_ordinaryDigraph_isAcyclic, Digraph.isAcyclic_iff]
  intro _ hv; cases hv <;> rename_i h <;> exact (SmDG.isOrdinaryEdge_iff.mp h).1

/-- `figRunningObsEx5` is liftable. -/
lemma figRunningObsEx5_isLiftable : figRunningObsEx5.IsLiftable := by
  rw [SmDG.isLiftable_iff_ordinaryDigraph_isAcyclic, Digraph.isAcyclic_iff]
  intro _ hv; obtain ⟨rfl, h0⟩ := transGen_10 (fun x y h ↦ (ex5_ord_iff x y).mp h) hv; cases h0

private lemma mem_maxFaces_anti {V : Type*} {gen : Set (Set V)} (hne : ∀ C ∈ gen, C.Nonempty)
    (hanti : ∀ C₁ ∈ gen, ∀ C₂ ∈ gen, C₁ ⊆ C₂ → C₁ = C₂) {F : Set V} :
    F ∈ (IndependenceSystem.ofGenerator gen).nonemptyMaxFaces ↔ F ∈ gen := by
  rw [IndependenceSystem.mem_nonemptyMaxFaces_iff, IndependenceSystem.mem_maximalFaces_iff]
  refine ⟨fun ⟨hm, hne'⟩ ↦ ?_, fun hF ↦ ⟨⟨IndependenceSystem.mem_ofGenerator_iff.mpr
      (.inr ⟨F, hF, .rfl⟩), fun C hC hFC ↦ ?_⟩, hne F hF⟩⟩
  · rcases IndependenceSystem.mem_ofGenerator_iff.mp hm.prop with rfl | ⟨C, hC, hFC⟩
    · exact (hne'.ne_empty rfl).elim
    · exact (hm.eq_of_le (IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨C, hC, .rfl⟩)) hFC) ▸ hC
  · rcases IndependenceSystem.mem_ofGenerator_iff.mp hC with rfl | ⟨D, hD, hCD⟩
    · exact ((hne F hF).ne_empty (Set.eq_empty_of_subset hFC rfl)).elim
    · exact hCD.trans (hanti F hF D hD (hFC.trans hCD)).symm.subset

private lemma sel23_max {F : Set (Fin 4)} : F ∈ (IndependenceSystem.ofGenerator
    ({{2, 3}} : Set (Set (Fin 4)))).nonemptyMaxFaces ↔ F = {2, 3} :=
  mem_maxFaces_anti (fun _ h ↦ by cases h; exact ⟨2, by simp⟩)
    (fun _ h1 _ h2 _ ↦ by cases h1; cases h2; rfl)

private lemma ex5_sp_uniq (e : figRunningObsEx5.SpecialEdgeType) : e.1 = (2, 0) := by
  obtain ⟨h1 | h2, ha, _⟩ := SmDG.isSpecialEdge_iff.mp e.2
  · rcases IndependenceSystem.mem_ofGenerator_iff.mp ha with h0 | ⟨_, rfl, hsub⟩
    · exact (Set.singleton_ne_empty 1 (h1.1 ▸ h0)).elim
    · exact absurd (hsub (h1.1 ▸ rfl) : (1 : Fin 4) ∈ ({2, 3} : Set (Fin 4))) (by decide)
  · exact Prod.ext h2.1 h2.2

private lemma hsp5_ex : figRunningObsEx5.IsSpecialEdge 2 0 := SmDG.isSpecialEdge_iff.mpr
  ⟨.inr ⟨rfl, rfl⟩, IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{2, 3}, rfl, by simp⟩),
   IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{0}, .inl rfl, by simp⟩)⟩

/-- Counterexample to the naive phrasing of Proposition 10 (`prop:equivalence`). -/
theorem prop10_canGraph_sel_mismatch_ex3_ex5 : Fintype.card figRunningObsEx3.canGraph.S = 1 ∧
    Fintype.card figRunningObsEx5.canGraph.S = 2 ∧
    IsEmpty (figRunningObsEx3.canGraph.S ≃ figRunningObsEx5.canGraph.S) := by
  have h3 : Fintype.card figRunningObsEx3.canGraph.S = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨.inr ⟨{2, 3}, sel23_max.mpr rfl⟩, fun
      | .inl e => False.elim (SmDG.isSpecialEdge_iff.mp e.2).1
      | .inr F => congrArg Sum.inr (Subtype.ext (sel23_max.mp F.2))⟩
  have h5 : Fintype.card figRunningObsEx5.canGraph.S = 2 := Fintype.card_congr ({
    toFun := (fun | .inl _ => (0 : Fin 2) | .inr _ => 1),
    invFun := (fun | 0 => .inl ⟨(2, 0), hsp5_ex⟩ | 1 => .inr ⟨{2, 3}, sel23_max.mpr rfl⟩),
    left_inv := (fun | .inl e => congrArg Sum.inl (Subtype.ext (ex5_sp_uniq e).symm)
                     | .inr F => congrArg Sum.inr (Subtype.ext (sel23_max.mp F.2).symm)),
    right_inv := fun i ↦ by fin_cases i <;> rfl } : figRunningObsEx5.canGraph.S ≃ Fin 2)
  exact ⟨h3, h5, ⟨fun e ↦ by have h := Fintype.card_congr e; omega⟩⟩

private abbrev dagEx3 : CausalDAG (Fin 4) :=
  { M := Fin 2, S := Unit, graph := { Adj := fun u w ↦ match u, w with
      | .marg m, .vis a => if m = 0 then a ≠ 3 else a = 3
      | .vis a, .sel _ => a = 2 ∨ a = 3 | _, _ => False }
    acyclic := isAcyclic_of_source_marg_sink_sel (fun u _ h ↦ by cases u <;> exact h)
      (fun _ w h ↦ by cases w <;> exact h) Digraph.isAcyclic_bot fun _ _ h ↦ h }

private abbrev dagEx5 : CausalDAG (Fin 4) :=
  { M := Fin 4, S := Fin 2, graph := { Adj := fun u w ↦ match u, w with
      | .vis a, .vis b => a = 1 ∧ b = 0 | .marg m, .sel s => m = 0 ∧ s = 0
      | .vis a, .sel s => if s = 0 then a = 2 else a = 2 ∨ a = 3
      | .marg m, .vis b => (m = 0 ∧ b = 0) ∨ (m = 1 ∧ b = 0) ∨
          (m = 2 ∧ (b = 1 ∨ b = 2)) ∨ (m = 3 ∧ b = 3)
      | _, _ => False }
    acyclic := isAcyclic_of_source_marg_sink_sel (D := { Adj := fun a b ↦ a = 1 ∧ b = 0 })
      (fun u _ h ↦ by cases u <;> exact h) (fun _ w h ↦ by cases w <;> exact h)
      (Digraph.isAcyclic_iff.mpr fun _ h ↦ by
        obtain ⟨rfl, h0⟩ := transGen_10 (fun _ _ h ↦ h) h; cases h0) fun _ _ h ↦ h }

private lemma ex3_canDAG_iso : Nonempty ((figRunningObsEx3.canDAG
    figRunningObsEx3_isLiftable).toCausalGraph.NonVisIso dagEx3.toCausalGraph) := by
  classical
  have hF F : F ∈ figRunningObsEx3.margSys.nonemptyMaxFaces ↔
      F ∈ ({{0, 1, 2}, {3}} : Set (Set (Fin 4))) := mem_maxFaces_anti
    (by rintro _ (rfl | rfl) <;> simp) (fun _ h1 _ h2 hs ↦ by
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> first | rfl | simp at hs)
  have h03 : (0 : Fin 4) ∉ ({3} : Set (Fin 4)) := by decide
  exact ⟨{
    equivM := {
      toFun := (fun | .inl e => False.elim (SmDG.isSpecialEdge_iff.mp e.2).1
                    | .inr A => if (0 : Fin 4) ∈ A.1 then 0 else 1),
      invFun := (fun | 0 => .inr ⟨{0, 1, 2}, (hF _).mpr (.inl rfl)⟩
                     | 1 => .inr ⟨{3}, (hF _).mpr (.inr rfl)⟩),
      left_inv := (fun | .inl e => False.elim (SmDG.isSpecialEdge_iff.mp e.2).1
                       | .inr ⟨_, h⟩ => by
                         rcases (hF _).mp h with rfl | rfl <;> (simp [h03]; rfl)),
      right_inv := fun i ↦ by fin_cases i <;> simp [h03] }
    equivS := {
      toFun := fun _ ↦ (), invFun := fun _ ↦ .inr ⟨{2, 3}, sel23_max.mpr rfl⟩,
      left_inv := (fun | .inl e => False.elim (SmDG.isSpecialEdge_iff.mp e.2).1
                       | .inr F => congrArg Sum.inr (Subtype.ext (sel23_max.mp F.2).symm)),
      right_inv := fun () ↦ rfl }
    adj_iff := fun u w ↦ by
      rcases u with a | (e | ⟨F, hF'⟩) | (e | _) <;> rcases w with b | (e' | _) | (e' | F') <;>
        first | exact (SmDG.isSpecialEdge_iff.mp e.2).1.elim |
          exact (SmDG.isSpecialEdge_iff.mp e'.2).1.elim | rfl |
          exact ⟨False.elim, fun h ↦ (SmDG.isOrdinaryEdge_iff.mp h).1⟩ |
          (change (a = 2 ∨ a = 3) ↔ a ∈ F'.1; rw [sel23_max.mp F'.2]; fin_cases a <;> simp) |
          (change _ ↔ b ∈ F; rcases (hF _).mp hF' with rfl | rfl <;>
            (fin_cases b <;> simp [h03])) }⟩

private lemma ex5_canDAG_iso : Nonempty ((figRunningObsEx5.canDAG
    figRunningObsEx5_isLiftable).toCausalGraph.NonVisIso dagEx5.toCausalGraph) := by
  classical
  have hF F : F ∈ figRunningObsEx5.margSys.nonemptyMaxFaces ↔
      F ∈ ({{0}, {1, 2}, {3}} : Set (Set (Fin 4))) := mem_maxFaces_anti
    (by rintro _ (rfl | rfl | rfl) <;> simp)
    (fun _ h1 _ h2 hs ↦ by rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
      first | rfl | simp at hs)
  have h012 : (0 : Fin 4) ∉ ({1, 2} : Set (Fin 4)) := by decide
  have h03 : (0 : Fin 4) ∉ ({3} : Set (Fin 4)) := by decide
  have h13 : (1 : Fin 4) ∉ ({3} : Set (Fin 4)) := by decide
  exact ⟨{
    equivM := {
      toFun := (fun | .inl _ => 0
                    | .inr A => if (0 : Fin 4) ∈ A.1 then 1 else
                        if (1 : Fin 4) ∈ A.1 then 2 else 3),
      invFun := (fun | 0 => .inl ⟨(2, 0), hsp5_ex⟩ | 1 => .inr ⟨{0}, (hF _).mpr (.inl rfl)⟩
                     | 2 => .inr ⟨{1, 2}, (hF _).mpr (.inr (.inl rfl))⟩
                     | 3 => .inr ⟨{3}, (hF _).mpr (.inr (.inr rfl))⟩),
      left_inv := (fun | .inl e => congrArg Sum.inl (Subtype.ext (ex5_sp_uniq e).symm)
                       | .inr ⟨_, h⟩ => by
                         rcases (hF _).mp h with rfl | rfl | rfl <;> (simp [h012, h03, h13]; rfl)),
      right_inv := fun i ↦ by fin_cases i <;> simp [h012, h03, h13] }
    equivS := {
      toFun := (fun | .inl _ => 0 | .inr _ => 1),
      invFun := (fun | 0 => .inl ⟨(2, 0), hsp5_ex⟩ | 1 => .inr ⟨{2, 3}, sel23_max.mpr rfl⟩),
      left_inv := (fun | .inl e => congrArg Sum.inl (Subtype.ext (ex5_sp_uniq e).symm)
                       | .inr F => congrArg Sum.inr (Subtype.ext (sel23_max.mp F.2).symm)),
      right_inv := fun i ↦ by fin_cases i <;> rfl }
    adj_iff := fun u w ↦ by
      rcases u with a | (e | ⟨F, hF'⟩) | _ <;> rcases w with b | _ | (e' | F') <;> try rfl
      · exact (ex5_ord_iff a b).symm
      · change dagEx5.graph.Adj (.vis a) (.sel 0) ↔ a = e'.1.1
        rw [ex5_sp_uniq e']; fin_cases a <;> simp
      · change (if (1 : Fin 2) = 0 then a = 2 else a = 2 ∨ a = 3) ↔ a ∈ F'.1
        rw [sel23_max.mp F'.2]; fin_cases a <;> simp
      · change _ ↔ b = e.1.2; rw [ex5_sp_uniq e]; fin_cases b <;> simp
      · change (0 : Fin 4) = 0 ∧ (0 : Fin 2) = 0 ↔ e = e'
        rw [Subtype.ext_iff, ex5_sp_uniq e, ex5_sp_uniq e']; simp
      · change (0 : Fin 4) = 0 ∧ (1 : Fin 2) = 0 ↔ False; simp
      · change _ ↔ b ∈ F
        rcases (hF _).mp hF' with rfl | rfl | rfl <;> (fin_cases b <;> simp [h012, h03, h13])
      · change _ ↔ False; rcases (hF _).mp hF' with rfl | rfl | rfl <;> simp [h012, h03, h13]
      · change _ ↔ False; rcases (hF _).mp hF' with rfl | rfl | rfl <;> simp [h012, h03, h13] }⟩

private abbrev mk2 {α : Fin 2 → Type v} (a : α 0) (b : α 1) : ∀ i : Fin 2, α i | 0 => a | 1 => b
private abbrev mk4 {α : Fin 4 → Type v} (a : α 0) (b : α 1) (c : α 2) (d : α 3) :
    ∀ i : Fin 4, α i | 0 => a | 1 => b | 2 => c | 3 => d
private noncomputable abbrev ex3Fv {α : Fin 4 → Type v} [∀ a, Fintype (α a)]
    (P : CausalParam dagEx3.toCausalGraph α) (dV : ∀ a, α a) (a : Fin 4)
    (xm : ∀ m : Fin 2, P.αM m) : α a := P.visFun a (paMk P dV xm)

private lemma dagEx3_smoJointWeight {α : Fin 4 → Type v} [∀ a, Fintype (α a)]
    (P : CausalParam dagEx3.toCausalGraph α) (dV : ∀ a, α a) (dm : ∀ m : Fin 2, P.αM m)
    (xV : ∀ a, α a) : smoJointWeight P xV = (∑ xm0 : P.αM 0, P.K (.marg 0) (paMk P dV dm) xm0 *
        indEq (xV 0) (ex3Fv P dV 0 (mk2 xm0 (dm 1))) * indEq (xV 1)
        (ex3Fv P dV 1 (mk2 xm0 (dm 1))) * indEq (xV 2) (ex3Fv P dV 2 (mk2 xm0 (dm 1)))) *
      (∑ xm1 : P.αM 1, P.K (.marg 1) (paMk P dV dm) xm1 *
        indEq (xV 3) (ex3Fv P dV 3 (mk2 (dm 0) xm1))) *
      P.K (.sel ()) (paMk P xV dm) (P.zeroS ()) := by
  classical
  let e3M : (∀ m : dagEx3.M, P.αM m) ≃ P.αM 0 × P.αM 1 := ⟨fun f ↦ (f 0, f 1),
    fun p ↦ mk2 p.1 p.2, fun f ↦ funext fun i ↦ by fin_cases i <;> rfl, fun _ ↦ rfl⟩
  rw [smoJointWeight_def, tsum_fintype, ← e3M.symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun xm0 _ ↦ Finset.sum_congr rfl fun xm1 _ ↦ ?_
  rw [bayesianJointDist_apply, prod_causalVertex, Fin.prod_univ_four, Fin.prod_univ_two,
    Fintype.prod_unique (ι := Unit)]
  simp only [P.K_vis_apply, P.mkAssign_vis, P.mkAssign_marg, P.mkAssign_sel]
  have hV0 (a : Fin 4) (ha : a ≠ 3) := paMk_eq P (.vis a) xV dV (e3M.symm (xm0, xm1))
    (mk2 xm0 (dm 1)) nofun fun m h ↦ by fin_cases m <;> [rfl; exact absurd (by simpa using h) ha]
  rw [hV0 0 (by decide), hV0 1 (by decide), hV0 2 (by decide), paMk_eq P (.vis 3) xV dV _
      (mk2 (dm 0) xm1) nofun (fun m h ↦ by fin_cases m <;> [exact absurd h (by decide); rfl]),
    paMk_eq P (.marg 0) _ dV _ dm nofun nofun, paMk_eq P (.marg 1) _ dV _ dm nofun nofun,
    paMk_eq P (.sel ()) xV xV _ dm (fun _ _ ↦ rfl) nofun]
  dsimp only [ex3Fv]; rw [show e3M.symm (xm0, xm1) 0 = xm0 from rfl,
    show e3M.symm (xm0, xm1) 1 = xm1 from rfl]; ring

private noncomputable def dagEx5_wABC {α : Fin 4 → Type v} [∀ a, Fintype (α a)]
    (P : CausalParam dagEx5.toCausalGraph α) (dV : ∀ a, α a) (dm : ∀ m : Fin 4, P.αM m)
    (abc : α 0 × α 1 × α 2) : ℝ := ∑ xm0 : P.αM 0, ∑ xm1 : P.αM 1, ∑ xm2 : P.αM 2,
  let a {w} := paMk P (mk4 abc.1 abc.2.1 abc.2.2 (dV 3)) (mk4 xm0 xm1 xm2 (dm 3)) (w := w)
  (P.K (.marg 0) a xm0 * P.K (.marg 1) a xm1 * P.K (.marg 2) a xm2) *
    (P.K (.vis 0) a (ULift.up abc.1) * P.K (.vis 1) a (ULift.up abc.2.1) *
      P.K (.vis 2) a (ULift.up abc.2.2) * P.K (.sel 0) a (P.zeroS 0))

private noncomputable def dagEx5_wD {α : Fin 4 → Type v} [∀ a, Fintype (α a)]
    (P : CausalParam dagEx5.toCausalGraph α) (dV : ∀ a, α a) (dm : ∀ m : Fin 4, P.αM m)
    (c : α 2) (d : α 3) : ℝ := let xD := mk4 (dV 0) (dV 1) c d
  (∑ xm3 : P.αM 3, let a {w} := paMk P xD (mk4 (dm 0) (dm 1) (dm 2) xm3) (w := w)
    P.K (.marg 3) a xm3 * P.K (.vis 3) a (ULift.up d)) * P.K (.sel 1) (paMk P xD dm) (P.zeroS 1)

private lemma dagEx5_smoJointWeight {α : Fin 4 → Type v} [∀ a, Fintype (α a)]
    (P : CausalParam dagEx5.toCausalGraph α) (dV : ∀ a, α a) (dm : ∀ m : Fin 4, P.αM m)
    (xV : ∀ a, α a) : smoJointWeight P xV =
      dagEx5_wABC P dV dm (xV 0, xV 1, xV 2) * dagEx5_wD P dV dm (xV 2) (xV 3) := by
  classical
  let e5M : (∀ m : dagEx5.M, P.αM m) ≃ P.αM 0 × P.αM 1 × P.αM 2 × P.αM 3 :=
    ⟨fun f ↦ (f 0, f 1, f 2, f 3), fun p ↦ mk4 p.1 p.2.1 p.2.2.1 p.2.2.2,
      fun f ↦ funext fun i ↦ by fin_cases i <;> rfl, fun _ ↦ rfl⟩
  rw [smoJointWeight_def, tsum_fintype, ← e5M.symm.sum_comp]; simp_rw [Fintype.sum_prod_type]
  dsimp only [dagEx5_wABC, dagEx5_wD]; simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun xm0 _ ↦ Finset.sum_congr rfl fun xm1 _ ↦
    Finset.sum_congr rfl fun xm2 _ ↦ Finset.sum_congr rfl fun xm3 _ ↦ ?_
  let xVA := mk4 (xV 0) (xV 1) (xV 2) (dV 3); let xVD := mk4 (dV 0) (dV 1) (xV 2) (xV 3)
  let xMA := mk4 xm0 xm1 xm2 (dm 3); let xMD := mk4 (dm 0) (dm 1) (dm 2) xm3
  rw [bayesianJointDist_apply, prod_causalVertex, Fin.prod_univ_four, Fin.prod_univ_four,
    Fin.prod_univ_two]; simp only [P.mkAssign_vis, P.mkAssign_marg, P.mkAssign_sel]
  have hVA (a : Fin 4) (ha : a ≠ 3) := paMk_eq P (.vis a) xV xVA (e5M.symm (xm0, xm1, xm2, xm3))
    xMA (fun _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl) (fun m h ↦ by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | rfl | exact absurd rfl ha)
  have hM (m : Fin 4) xV' xM' := paMk_eq P (.marg m) xV xV' (e5M.symm (xm0, xm1, xm2, xm3))
    xM' nofun nofun
  rw [hVA 0 (by decide), hVA 1 (by decide), hVA 2 (by decide), paMk_eq P (.vis 3) xV xVD _ xMD
      nofun (fun m h ↦ by fin_cases m <;> first | rfl | exact absurd h (by decide)),
    hM 0 xVA xMA, hM 1 xVA xMA, hM 2 xVA xMA, hM 3 xVD xMD, paMk_eq P (.sel 0) xV xVA _ xMA
      (fun a h ↦ by fin_cases a <;> first | rfl | exact absurd h (by decide))
      (fun m h ↦ by fin_cases m <;> first | rfl | exact absurd h (by decide)),
    paMk_eq P (.sel 1) xV xVD _ dm (fun a h ↦ by
      fin_cases a <;> first | rfl | exact absurd h (by decide)) nofun]
  rw [show e5M.symm (xm0, xm1, xm2, xm3) 0 = xm0 from rfl, show e5M.symm (xm0, xm1, xm2, xm3) 1 =
    xm1 from rfl, show e5M.symm (xm0, xm1, xm2, xm3) 2 = xm2 from rfl,
    show e5M.symm (xm0, xm1, xm2, xm3) 3 = xm3 from rfl]; ring

private lemma dagEx3_obsDom_ex5 (α : Fin 4 → Type v) [∀ a, Fintype (α a)] :
    ObsDominates dagEx3 dagEx5 α := by
  classical
  rw [obsDominates_iff]; intro p hp; obtain ⟨P, hsel, rfl⟩ := mem_smoModel_iff.mp hp
  have hne := nonempty_vis_of_pos (by simpa only [smoSelProb_def] using hsel)
  let _ := hne; let dV : ∀ a : Fin 4, α a := fun a ↦ (hne a).some
  let dm : ∀ m : dagEx3.M, P.αM m := fun m ↦ (P.instNonemptyαM m).some
  let w3 (b : α 1) (c : α 2) (a : α 0) : ℝ := ∑ xm : P.αM 0, P.K (.marg 0) (paMk P dV dm) xm *
    indEq a (ex3Fv P dV 0 (mk2 xm (dm 1))) * indEq b (ex3Fv P dV 1 (mk2 xm (dm 1))) *
    indEq c (ex3Fv P dV 2 (mk2 xm (dm 1)))
  have hw3_nn (b c a) : 0 ≤ w3 b c a := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg
    (mul_nonneg (P.isCPT.nonneg _ _ _) (indEq_nonneg _ _)) (indEq_nonneg _ _)) (indEq_nonneg _ _)
  let αM5 : Fin 4 → Type v | 0 => α 2 | 1 => α 1 × α 2 → α 0 | 2 => P.αM 0 | 3 => P.αM 1
  let αS5 : Fin 2 → Type v | 0 => ULift (Fin 2) | 1 => P.αS ()
  let _ : ∀ m, Fintype (αM5 m) := fun m ↦ match m with
    | 0 | 1 => inferInstance | 2 => P.instFintypeαM 0 | 3 => P.instFintypeαM 1
  let _ : ∀ m, Nonempty (αM5 m) := fun m ↦ match m with
    | 0 => hne 2 | 1 => ⟨fun _ ↦ dV 0⟩ | 2 => P.instNonemptyαM 0 | 3 => P.instNonemptyαM 1
  let _ : ∀ s, Fintype (αS5 s) := fun s ↦ match s with
    | 0 => inferInstance | 1 => P.instFintypeαS ()
  let mapS1 (pa : paSp dagEx5 α αM5 αS5 (.sel 1)) (u : dagEx3.graph.inNeighborSet (.sel ())) :
      P.vertexSpace u.1 := match u.1, u.2 with
    | .vis 2, _ => pa ⟨.vis 2, .inl rfl⟩ | .vis 3, _ => pa ⟨.vis 3, .inr rfl⟩
    | .vis 0, h | .vis 1, h => False.elim (by simp at h) | .marg _, h | .sel _, h => False.elim h
  let visF5 : ∀ a : Fin 4, paSp dagEx5 α αM5 αS5 (.vis a) → α a
    | 0, pa => (pa ⟨.marg 1, inN (by simp)⟩)
        ((pa ⟨.vis 1, inN (by simp)⟩).down, pa ⟨.marg 0, inN (by simp)⟩)
    | 1, pa => ex3Fv P dV 1 (mk2 (pa ⟨.marg 2, inN (by simp)⟩) (dm 1))
    | 2, pa => ex3Fv P dV 2 (mk2 (pa ⟨.marg 2, inN (by simp)⟩) (dm 1))
    | 3, pa => ex3Fv P dV 3 (mk2 (dm 0) (pa ⟨.marg 3, inN (by simp)⟩))
  let margK5 : ∀ m : Fin 4, paSp dagEx5 α αM5 αS5 (.marg m) → αM5 m → ℝ
    | 0, _ => unifDist (α 2)
    | 1, _ => fun g ↦ ∏ bc : α 1 × α 2, posteriorDist (w3 bc.1 bc.2) (g bc)
    | 2, _ => P.K (.marg 0) (paMk P dV dm) | 3, _ => P.K (.marg 1) (paMk P dV dm)
  let selK5 : ∀ s : Fin 2, paSp dagEx5 α αM5 αS5 (.sel s) → αS5 s → ℝ
    | 0, pa => bernoulliULift (indEq (pa ⟨.vis 2, inN (by simp)⟩).down
        (pa ⟨.marg 0, inN (by simp)⟩)) | 1, pa => P.K (.sel ()) (mapS1 pa)
  let P5 : CausalParam dagEx5.toCausalGraph α := CausalParam.ofKernels αM5 αS5
    (fun | 0 => ULift.up 0 | 1 => P.zeroS ()) visF5 margK5 selK5 (fun
      | 0, _ => isProbDist_unifDist _ | 2, _ => P.isCPT (.marg 0) _ | 3, _ => P.isCPT (.marg 1) _
      | 1, _ => isProbDist_pi fun bc ↦ isProbDist_posteriorDist (hw3_nn bc.1 bc.2))
    (fun | 0, _ => isProbDist_bernoulliULift (indEq_nonneg _ _) (indEq_le_one _ _)
         | 1, _ => P.isCPT (.sel ()) _)
  let dm5 : ∀ m : Fin 4, P5.αM m := fun m ↦ (P5.instNonemptyαM m).some
  have hP5_v c pa : P5.visFun c pa = visF5 c pa := nc_ofKernels_visFun c pa
  have hP5_m m pa x : P5.K (.marg m) pa x = margK5 m pa x := CausalParam.ofKernelsK_marg ..
  have hP5_s s pa x : P5.K (.sel s) pa x = selK5 s pa x := CausalParam.ofKernelsK_sel ..
  have hDist := smoDist_eq_of_smoJointWeight_smul P5 P (inv_pos.mpr
      (Nat.cast_pos.mpr Fintype.card_pos) : (0 : ℝ) < (Fintype.card (α 2) : ℝ)⁻¹) fun xV ↦ by
    rw [dagEx5_smoJointWeight P5 dV dm5 xV, dagEx3_smoJointWeight P dV dm xV]
    have hs1 : mapS1 (paMk P5 (mk4 (dV 0) (dV 1) (xV 2) (xV 3)) dm5) = paMk P xV dm :=
      funext fun ⟨u, hu⟩ ↦ by
        rcases u with a | _ | _ <;> [skip; exact False.elim hu; exact False.elim hu]
        have hu' : dagEx3.graph.Adj (.vis a) (.sel ()) := hu
        fin_cases a <;> first | exact absurd hu' (by decide) |
          (dsimp only [mapS1]; rw [paMk_apply, paMk_apply, P5.mkAssign_vis, P.mkAssign_vis]; rfl)
    dsimp only [dagEx5_wABC, dagEx5_wD]; simp_rw [P5.K_vis_apply, hP5_v, hP5_m, hP5_s]
    dsimp only [visF5, margK5, selK5]; simp only [P5.mkAssign_vis, P5.mkAssign_marg]; rw [hs1]
    rw [Finset.sum_eq_single (xV 2) (fun y2 _ hy2 ↦ Finset.sum_eq_zero fun g _ ↦
      Finset.sum_eq_zero fun xm0 _ ↦ by simp only [show P5.zeroS 0 = ULift.up (0 : Fin 2)
        from rfl, bernoulliULift_zero, indEq_of_ne hy2.symm, mul_zero]) (by simp)]
    simp only [indEq_self, show P5.zeroS 0 = ULift.up (0 : Fin 2) from rfl,
      bernoulliULift_zero, mul_one, unifDist_apply]
    have hG : (∑ g : α 1 × α 2 → α 0, (∏ bc, posteriorDist (w3 bc.1 bc.2) (g bc)) *
        indEq (xV 0) (g (xV 1, xV 2))) = posteriorDist (w3 (xV 1) (xV 2)) (xV 0) := by
      convert split_pi_point_sum (fun bc a ↦ posteriorDist (w3 bc.1 bc.2) a) (xV 1, xV 2)
        (fun bc _ ↦ isProbDist_posteriorDist (hw3_nn bc.1 bc.2)) (fun a ↦ indEq (xV 0) a)
        using 0; simp [indEq_eq_ite]
    have hwSum : (∑ a : α 0, w3 (xV 1) (xV 2) a) = ∑ xm0 : P.αM 0, P.K (.marg 0) (paMk P dV dm)
        xm0 * indEq (xV 1) (ex3Fv P dV 1 (mk2 xm0 (dm 1))) *
        indEq (xV 2) (ex3Fv P dV 2 (mk2 xm0 (dm 1))) := by
      simp only [w3]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun xm0 _ ↦ ?_
      rw [Finset.sum_eq_single (ex3Fv P dV 0 (mk2 xm0 (dm 1))) (fun a _ ha ↦ by
        simp [indEq_of_ne ha]) (by simp)]; simp [indEq_self]
    have hFact : (∑ g : α 1 × α 2 → α 0, ∑ xm0 : P.αM 0, ((Fintype.card (α 2) : ℝ)⁻¹ *
        ∏ bc, posteriorDist (w3 bc.1 bc.2) (g bc)) * P.K (.marg 0) (paMk P dV dm) xm0 *
        (indEq (xV 0) (g (xV 1, xV 2)) * indEq (xV 1) (ex3Fv P dV 1 (mk2 xm0 (dm 1))) *
        indEq (xV 2) (ex3Fv P dV 2 (mk2 xm0 (dm 1))))) =
        (Fintype.card (α 2) : ℝ)⁻¹ * w3 (xV 1) (xV 2) (xV 0) := by
      rw [← postMulSum (hw3_nn (xV 1) (xV 2)) (xV 0), ← hG, hwSum]
      simp_rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    change _ = _; rw [hFact, show P5.zeroS 1 = P.zeroS () from rfl]; ring
  exact mem_smoModel_iff.mpr ⟨P5, hDist.1.mpr hsel, hDist.2.symm⟩

private lemma dagEx5_obsDom_ex3 (α : Fin 4 → Type v) [∀ a, Fintype (α a)] :
    ObsDominates dagEx5 dagEx3 α := by
  classical
  rw [obsDominates_iff]; intro p hp; obtain ⟨P, hsel, rfl⟩ := mem_smoModel_iff.mp hp
  have hne := nonempty_vis_of_pos (by simpa only [smoSelProb_def] using hsel)
  let _ := hne; let dV : ∀ a : Fin 4, α a := fun a ↦ (hne a).some
  let dm : ∀ m : dagEx5.M, P.αM m := fun m ↦ (P.instNonemptyαM m).some
  have hwABC_nn (abc) : 0 ≤ dagEx5_wABC P dV dm abc := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
      (P.isCPT.nonneg _ _ _) (P.isCPT.nonneg _ _ _)) (P.isCPT.nonneg _ _ _)) (mul_nonneg
      (mul_nonneg (mul_nonneg (P.isCPT.nonneg _ _ _) (P.isCPT.nonneg _ _ _))
      (P.isCPT.nonneg _ _ _)) (P.isCPT.nonneg _ _ _))
  let Z : ℝ := ∑ abc : α 0 × α 1 × α 2, dagEx5_wABC P dV dm abc
  have hZpos : 0 < Z := by
    rw [smoSelProb_def, tsum_fintype] at hsel
    obtain ⟨xV, _, hxV⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsel.ne'
    have hwDnn : 0 ≤ dagEx5_wD P dV dm (xV 2) (xV 3) := mul_nonneg (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (P.isCPT.nonneg _ _ _) (P.isCPT.nonneg _ _ _)) (P.isCPT.nonneg _ _ _)
    exact lt_of_lt_of_le (pos_of_mul_pos_left (dagEx5_smoJointWeight P dV dm xV ▸
      lt_of_le_of_ne (smoJointWeight_nonneg P xV) hxV.symm) hwDnn)
      (Finset.single_le_sum (fun abc _ ↦ hwABC_nn abc) (Finset.mem_univ _))
  let αM3 : Fin 2 → Type v | 0 => α 0 × α 1 × α 2 | 1 => P.αM 3
  let _ : ∀ m, Fintype (αM3 m) := fun m ↦ match m with | 0 => inferInstance | 1 => P.instFintypeαM 3
  let _ : ∀ m, Nonempty (αM3 m) := fun m ↦ match m with
    | 0 => ⟨(dV 0, dV 1, dV 2)⟩ | 1 => P.instNonemptyαM 3
  let mapV3 (pa : paSp dagEx3 α αM3 (fun _ ↦ P.αS 1) (.vis 3))
      (u : dagEx5.graph.inNeighborSet (.vis 3)) : P.vertexSpace u.1 := match u.1, u.2 with
    | .marg 3, _ => pa ⟨.marg 1, rfl⟩
    | .marg 0, h | .marg 1, h | .marg 2, h | .vis _, h => False.elim (by simp at h)
    | .sel _, h => False.elim h
  let mapS1' (pa : paSp dagEx3 α αM3 (fun _ ↦ P.αS 1) (.sel ()))
      (u : dagEx5.graph.inNeighborSet (.sel 1)) : P.vertexSpace u.1 := match u.1, u.2 with
    | .vis 2, _ => pa ⟨.vis 2, .inl rfl⟩ | .vis 3, _ => pa ⟨.vis 3, .inr rfl⟩
    | .vis 0, h | .vis 1, h | .marg _, h => False.elim (by simp at h) | .sel _, h => False.elim h
  let visF3 : ∀ a : Fin 4, paSp dagEx3 α αM3 (fun _ ↦ P.αS 1) (.vis a) → α a
    | 0, pa => (pa ⟨.marg 0, inN (by simp)⟩).1 | 1, pa => (pa ⟨.marg 0, inN (by simp)⟩).2.1
    | 2, pa => (pa ⟨.marg 0, inN (by simp)⟩).2.2 | 3, pa => P.visFun 3 (mapV3 pa)
  let margK3 : ∀ m : Fin 2, paSp dagEx3 α αM3 (fun _ ↦ P.αS 1) (.marg m) → αM3 m → ℝ
    | 0, _ => posteriorDist (dagEx5_wABC P dV dm) | 1, _ => P.K (.marg 3) (paMk P dV dm)
  let P3 : CausalParam dagEx3.toCausalGraph α := CausalParam.ofKernels αM3
    (fun _ ↦ P.αS 1) (fun _ ↦ P.zeroS 1) visF3 margK3 (fun _ pa ↦ P.K (.sel 1) (mapS1' pa))
    (fun | 0, _ => isProbDist_posteriorDist hwABC_nn | 1, _ => P.isCPT (.marg 3) _)
    (fun () _ ↦ P.isCPT (.sel 1) _)
  let dm3 : ∀ m : Fin 2, P3.αM m := fun m ↦ (P3.instNonemptyαM m).some
  have hP3_v c pa : P3.visFun c pa = visF3 c pa := nc_ofKernels_visFun c pa
  have hP3_m m pa x : P3.K (.marg m) pa x = margK3 m pa x := CausalParam.ofKernelsK_marg ..
  have hP3_s pa x : P3.K (.sel ()) pa x = P.K (.sel 1) (mapS1' pa) x :=
    CausalParam.ofKernelsK_sel visF3 margK3 (fun _ pa ↦ P.K (.sel 1) (mapS1' pa)) () pa x
  have hDist := smoDist_eq_of_smoJointWeight_smul P3 P (inv_pos.mpr hZpos) fun xV ↦ by
    rw [dagEx3_smoJointWeight P3 dV dm3 xV, dagEx5_smoJointWeight P dV dm xV]
    let xVD := mk4 (dV 0) (dV 1) (xV 2) (xV 3)
    have hp3' (xm3 : P3.αM 1) : mapV3 (paMk P3 dV (mk2 (dm3 0) xm3)) =
        paMk P xVD (mk4 (dm 0) (dm 1) (dm 2) xm3) := funext fun ⟨u, hu⟩ ↦ by
      rcases u with _ | m | _ <;> [exact False.elim (by simp at hu); skip; exact False.elim hu]
      have hu' : dagEx5.graph.Adj (.marg m) (.vis 3) := hu
      fin_cases m <;> dsimp only [Fin.isValue] at hu' <;> first | exact absurd hu' (by decide) |
        (dsimp only [mapV3]; rw [paMk_apply, paMk_apply, P3.mkAssign_marg, P.mkAssign_marg])
    have hs1 : mapS1' (paMk P3 xV dm3) = paMk P xVD dm := funext fun ⟨u, hu⟩ ↦ by
      rcases u with a | _ | _ <;> [skip; exact False.elim (by simp at hu); exact False.elim hu]
      have hu' : dagEx5.graph.Adj (.vis a) (.sel 1) := hu
      fin_cases a <;> first | exact absurd hu' (by decide) |
        (dsimp only [mapS1']; rw [paMk_apply, paMk_apply, P3.mkAssign_vis, P.mkAssign_vis])
    dsimp only [dagEx5_wD, ex3Fv]; simp only [hP3_v, hP3_m, hP3_s, visF3, margK3]
    simp_rw [P3.mkAssign_marg, P.K_vis_apply, hp3']; rw [hs1]
    have hSum3 : (∑ xm3 : P.αM 3, P.K (.marg 3) (paMk P dV dm) xm3 *
          indEq (xV 3) (P.visFun 3 (paMk P xVD (mk4 (dm 0) (dm 1) (dm 2) xm3)))) =
        ∑ xm3 : P.αM 3, P.K (.marg 3) (paMk P xVD (mk4 (dm 0) (dm 1) (dm 2) xm3)) xm3 *
          indEq (xV 3) (P.visFun 3 (paMk P xVD (mk4 (dm 0) (dm 1) (dm 2) xm3))) :=
      Finset.sum_congr rfl fun xm3 _ ↦ congrArg (· * _) (congrArg (P.K (.marg 3) · xm3)
        (paMk_eq P (.marg 3) dV xVD dm (mk4 (dm 0) (dm 1) (dm 2) xm3) nofun nofun))
    change _ = _; rw [show P3.zeroS () = P.zeroS 1 from rfl, ← hSum3]
    simp_rw [indEq_eq_ite, mul_assoc]
    rw [Finset.sum_eq_single (xV 0, xV 1, xV 2) (fun abc _ habc ↦ by
      by_cases h0 : xV 0 = abc.1 <;> by_cases h1 : xV 1 = abc.2.1 <;> by_cases h2 : xV 2 = abc.2.2
      · exact absurd (Prod.ext h0.symm (Prod.ext h1.symm h2.symm)) habc
      all_goals simp only [h0, h1, h2, ↓reduceIte, mul_zero, zero_mul]) (by simp)]
    simp only [↓reduceIte, mul_one, posteriorDist_apply]; split_ifs with h
    · simp only [Z]; ring
    · exact absurd hZpos h
  exact mem_smoModel_iff.mpr ⟨P3, hDist.1.mpr hsel, hDist.2.symm⟩

/-- Direct proof that `figRunningObsEx3` and `figRunningObsEx5` are observationally equivalent
(`prop:equivalence`, `smdag_arXiv.tex:1500-1635`). -/
theorem figRunningObsEx3_obsEquiv_ex5 (α : Fin 4 → Type v) [∀ a, Fintype (α a)] :
    SmDG.ObsEquiv figRunningObsEx3 figRunningObsEx5
      figRunningObsEx3_isLiftable figRunningObsEx5_isLiftable α := by
  have h3 := obsEquiv_iff.mp (obsEquiv_of_nonVisIso ex3_canDAG_iso.some α)
  have h5 := obsEquiv_iff.mp (obsEquiv_of_nonVisIso ex5_canDAG_iso.some α)
  rw [SmDG.obsEquiv_iff, obsEquiv_iff, h3, h5, ← obsEquiv_iff]
  exact obsEquiv_iff.mpr (Set.Subset.antisymm (obsDominates_iff.mp (dagEx3_obsDom_ex5 α))
    (obsDominates_iff.mp (dagEx5_obsDom_ex3 α)))

end Papers.arxiv_2509_20433
