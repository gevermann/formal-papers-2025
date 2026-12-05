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

public import Papers.arxiv_2509_20433.CanonicalDefs
import Papers.arxiv_2509_20433.InvariancesSpecial
import Papers.arxiv_2509_20433.InvariancesSplit
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Redundant-Vertex Elimination, Canonicalization Invariance, and One-Shot smDG Lifting

Proves Proposition 5 (`prop_remove_redund`, Section 4.5, Appendix B.5) of `arXiv:2509.20433`,
`IsCanonicalDAG (canonicalize D)`, and the one-shot Observe&Do equivalence to `canDAG`.

## Main declarations

- `Papers.«arxiv-2509.20433».obsAndDoEquiv_rmvRedMAt`, `obsAndDoEquiv_rmvRedM`
- `Papers.«arxiv-2509.20433».obsAndDoEquiv_rmvRedSAt`, `obsAndDoEquiv_rmvRedS`
- `Papers.«arxiv-2509.20433».isToSpecial_rmvRedS_rmvRedM`, `isIrredundant_rmvRedS_rmvRedM`
- `Papers.«arxiv-2509.20433».isCanonicalDAG_canonicalize`, `obsAndDoEquiv_canDAG_of_isToSpecial`
-/

public section

namespace Papers.arxiv_2509_20433

open ProbabilityTheory

universe u v

/-! ### Part 1: Projection Transport, Isolated-Vertex Dropping, and `RmvRedM` / `RmvRedS` -/

private lemma prod_option_split {α β : Type u} [Fintype α] (p : α → Option β) (f : α → ℝ)
    [Fintype {x : α // (p x).isSome}] [Fintype {x : α // p x = none}] :
    (∏ x : α, f x) = (∏ x : {x : α // (p x).isSome}, f x.1) *
      ∏ x₀ : {x : α // p x = none}, f x₀.1 := by
  classical
  have h2 : (∏ x : {x : α // ¬ (p x).isSome}, f x.1) = ∏ x : {x : α // p x = none}, f x.1 :=
    Fintype.prod_equiv (Equiv.subtypeEquivRight fun x ↦ by cases p x <;> simp) _ _ fun _ ↦ rfl
  refine (Fintype.prod_subtype_mul_prod_subtype (fun x ↦ (p x).isSome) f).symm.trans
    (congrArg₂ (· * ·) ?_ (h2.trans ?_)) <;>
    exact congrArg (fun i ↦ @Finset.prod _ _ _ (@Finset.univ _ i) _) (Subsingleton.elim _ _)

private def equivOptionSigma {α β : Type u} (p : α → Option β) :
    {x : α // (p x).isSome} ≃ Σ y : β, {x : α // p x = some y} where
  toFun x := ⟨Option.get _ x.2, ⟨x.1, (Option.some_get x.2).symm⟩⟩
  invFun q := ⟨q.2.1, by simp [q.2.2]⟩
  left_inv _ := rfl
  right_inv := fun ⟨_, ⟨_, hx⟩⟩ ↦ Sigma.ext (Option.some.inj ((Option.some_get _).trans hx))
    ((Subtype.heq_iff_coe_eq fun _ ↦ by simp [Option.some.inj ((Option.some_get _).trans hx)]).mpr
      rfl)

private noncomputable def castInPaProjDrop {V : Type u} {D₁ D₂ : CausalDAG V}
    (hNoOutS₁ : ∀ s : D₁.S, ∀ w : D₁.Vertex, ¬ D₁.graph.Adj (.sel s) w)
    (projM : D₁.M → Option D₂.M) (projS : D₁.S → Option D₂.S)
    (hAdjMV : ∀ {m : D₁.M} {b : V}, D₁.graph.Adj (.marg m) (.vis b) →
      ∃ m₂, projM m = some m₂ ∧ D₂.graph.Adj (.marg m₂) (.vis b))
    (hAdjMS : ∀ {m : D₁.M} {s : D₁.S} {s₂ : D₂.S}, D₁.graph.Adj (.marg m) (.sel s) →
      projS s = some s₂ → ∃ m₂, projM m = some m₂ ∧ D₂.graph.Adj (.marg m₂) (.sel s₂))
    (hAdjVV : ∀ {a b : V}, D₁.graph.Adj (.vis a) (.vis b) → D₂.graph.Adj (.vis a) (.vis b))
    (hAdjVS : ∀ {a : V} {s : D₁.S} {s₂ : D₂.S}, D₁.graph.Adj (.vis a) (.sel s) →
      projS s = some s₂ → D₂.graph.Adj (.vis a) (.sel s₂))
    {α : V → Type v} {αM₁ : D₁.M → Type (max u v)} {αS₁ : D₁.S → Type (max u v)}
    {αS₂ : D₂.S → Type (max u v)} (w₁ : D₁.Vertex) (w₂ : D₂.Vertex)
    (hw : match w₁, w₂ with
      | .vis a, .vis b => a = b | .sel s₁, .sel s₂ => projS s₁ = some s₂ | _, _ => False)
    (pa₂ : ∀ u₂ : D₂.graph.inNeighborSet w₂, causalSpaceFamily α
      (fun m₂ ↦ ∀ m₁ : {m₁ : D₁.M // projM m₁ = some m₂}, αM₁ m₁.1) αS₂ u₂.1) :
    ∀ u₁ : D₁.graph.inNeighborSet w₁, causalSpaceFamily α αM₁ αS₁ u₁.1
  | ⟨.vis a, hu⟩ => pa₂ ⟨.vis a, Digraph.mem_inNeighborSet_iff.mpr (by
      have h := Digraph.mem_inNeighborSet_iff.mp hu; cases w₁ <;> cases w₂ <;>
        first | exact False.elim hw | exact hAdjVS h hw | (subst hw; exact hAdjVV h))⟩
  | ⟨.marg m₁, hu⟩ => by
      classical
      have hex : ∃ m₂, projM m₁ = some m₂ ∧ D₂.graph.Adj (.marg m₂) w₂ := by
        have h := Digraph.mem_inNeighborSet_iff.mp hu; cases w₁ <;> cases w₂ <;>
          first | exact False.elim hw | exact hAdjMS h hw |
            (obtain ⟨m₂, hm₂, ha⟩ := hAdjMV h; exact ⟨m₂, hm₂, hw ▸ ha⟩)
      exact (pa₂ ⟨.marg hex.choose, Digraph.mem_inNeighborSet_iff.mpr hex.choose_spec.2⟩)
        ⟨m₁, hex.choose_spec.1⟩
  | ⟨.sel s₀, hu⟩ => (hNoOutS₁ s₀ w₁ (Digraph.mem_inNeighborSet_iff.mp hu)).elim

private lemma dominates_of_proj_drop {V : Type u} [Fintype V] {D₁ D₂ : CausalDAG V}
    (hET₁ : D₁.toCausalGraph.IsExogTerm) (projM : D₁.M → Option D₂.M) (projS : D₁.S → Option D₂.S)
    (hAdjMV : ∀ {m : D₁.M} {b : V}, D₁.graph.Adj (.marg m) (.vis b) →
      ∃ m₂, projM m = some m₂ ∧ D₂.graph.Adj (.marg m₂) (.vis b))
    (hAdjMS : ∀ {m : D₁.M} {s : D₁.S} {s₂ : D₂.S}, D₁.graph.Adj (.marg m) (.sel s) →
      projS s = some s₂ → ∃ m₂, projM m = some m₂ ∧ D₂.graph.Adj (.marg m₂) (.sel s₂))
    (hAdjVV : ∀ {a b : V}, D₁.graph.Adj (.vis a) (.vis b) → D₂.graph.Adj (.vis a) (.vis b))
    (hAdjVS : ∀ {a : V} {s : D₁.S} {s₂ : D₂.S}, D₁.graph.Adj (.vis a) (.sel s) →
      projS s = some s₂ → D₂.graph.Adj (.vis a) (.sel s₂))
    (hNoneS : ∀ s : D₁.S, projS s = none → ∀ u, ¬ D₁.graph.Adj u (.sel s))
    (α : V → Type v) [∀ a, Fintype (α a)] : ObsAndDoDominates D₁ D₂ α := by
  classical
  have ⟨hNoInM₁, hNoOutS₁⟩ := (CausalGraph.isExogTerm_def D₁.toCausalGraph).mp hET₁
  let _ : ∀ p : D₁.M → Prop, Fintype (Subtype p) := fun _ ↦ Subtype.fintype _
  let _ : ∀ p : D₁.S → Prop, Fintype (Subtype p) := fun _ ↦ Subtype.fintype _
  refine obsAndDoDominates_of_forall_param fun P hne ↦ ?_
  let empM (m₁ : D₁.M) : ∀ u : D₁.graph.inNeighborSet (.marg m₁), P.vertexSpace u.1 :=
    fun u ↦ (hNoInM₁ u.1 m₁ (Digraph.mem_inNeighborSet_iff.mp u.2)).elim
  let empS (s₁ : D₁.S) (hs₁ : projS s₁ = none) :
      ∀ u : D₁.graph.inNeighborSet (.sel s₁), P.vertexSpace u.1 :=
    fun u ↦ (hNoneS s₁ hs₁ u.1 (Digraph.mem_inNeighborSet_iff.mp u.2)).elim
  let αM' : D₂.M → Type (max u v) := fun m₂ ↦ ∀ m₁ : {m₁ : D₁.M // projM m₁ = some m₂}, P.αM m₁.1
  let αS' : D₂.S → Type (max u v) := fun _ ↦ ULift.{max u v} (Fin 2)
  let castPa := @castInPaProjDrop _ _ _ hNoOutS₁ projM projS hAdjMV hAdjMS hAdjVV hAdjVS α P.αM
    P.αS αS'
  let visF' := fun b pa₂ ↦ P.visFun b (castPa (.vis b) (.vis b) rfl pa₂)
  let margK' := fun (m₂ : D₂.M) (_ : ∀ u₂ : D₂.graph.inNeighborSet (.marg m₂),
      causalSpaceFamily α αM' αS' u₂.1) (x₂ : αM' m₂) ↦ ∏ m₁, P.K (.marg m₁.1) (empM m₁.1) (x₂ m₁)
  let P' := CausalParam.ofKernels (G := D₂.toCausalGraph) αM' αS' (fun _ ↦ ULift.up 0) visF'
    margK' (fun s₂ pa₂ ↦ bernoulliULift (∏ s₁ : {s₁ : D₁.S // projS s₁ = some s₂},
      P.K (.sel s₁.1) (castPa (.sel s₁.1) (.sel s₂) s₁.2 pa₂) (P.zeroS s₁.1)))
    (fun _ _ ↦ isProbDist_pi fun m₁ ↦ P.isCPT (.marg m₁.1) (empM m₁.1))
    (fun _ _ ↦ isProbDist_bernoulliULift (Finset.prod_nonneg fun _ _ ↦ P.isCPT.nonneg _ _ _)
      (prod_le_one_of_nonneg _ (fun _ _ ↦ P.isCPT.nonneg _ _ _) fun s₁ _ ↦
        (P.isCPT (.sel s₁.1) _).le_one _))
  let c : ℝ :=
    ∏ s₀ : {s : D₁.S // projS s = none}, P.K (.sel s₀.1) (empS s₀.1 s₀.2) (P.zeroS s₀.1)
  have hcPos : 0 < c := by
    by_contra hnpos
    obtain ⟨s₀, _, hs₀⟩ := Finset.prod_eq_zero_iff.mp (le_antisymm (not_lt.mp hnpos)
      (Finset.prod_nonneg fun s _ ↦ P.isCPT.nonneg (.sel s.1) _ _))
    obtain ⟨⟨Q, _⟩, hmem⟩ := hne; refine (mem_smiPairs_iff.mp hmem).2.1.ne' ?_
    rw [smiSelProb_def, tsum_fintype]; refine Finset.sum_eq_zero fun ⟨xSharp, xFlat⟩ _ ↦ ?_
    rw [smiJointWeight_def, tsum_fintype]; refine Finset.sum_eq_zero fun xM _ ↦ ?_
    have hK0 : P.K (.sel s₀.1) (fun u ↦ P.mkAssign xSharp xM P.zeroS u.1)
        (P.mkAssign xFlat xM P.zeroS (.sel s₀.1)) = 0 := by
      rw [CausalParam.mkAssign_sel]
      exact (congrArg (fun pa ↦ P.K (.sel s₀.1) pa (P.zeroS s₀.1)) (funext fun u ↦
        (hNoneS s₀.1 s₀.2 u.1 (Digraph.mem_inNeighborSet_iff.mp u.2)).elim)).trans hs₀
    rw [smiFullJoint_def, Finset.prod_eq_zero (Finset.mem_univ (.sel s₀.1)) hK0, mul_zero]
  refine ⟨P', smiPairs_eq_of_smiJointWeight_smul P P' hcPos fun Q _ xSharp xFlat ↦ ?_⟩
  simp only [smiJointWeight_def, tsum_fintype, smiFullJoint_def]
  have hPiEq : ∀ (f : ∀ m₂ : D₂.M, αM' m₂) {m₁ : D₁.M} {x y : D₂.M}
      (hx : projM m₁ = some x) (hy : projM m₁ = some y), f x ⟨m₁, hx⟩ = f y ⟨m₁, hy⟩ :=
    fun f _ _ _ hx hy ↦ by cases Option.some.inj (hx.symm.trans hy); rfl
  let eM : (∀ m₁ : D₁.M, P.αM m₁) ≃
      (∀ m₂ : D₂.M, αM' m₂) × (∀ m₀ : {m : D₁.M // projM m = none}, P.αM m₀.1) :=
    { toFun := fun xM ↦ (fun _ m₁ ↦ xM m₁.1, fun m₀ ↦ xM m₀.1)
      invFun := fun p m ↦ if h : (projM m).isSome then
          p.1 (Option.get _ h) ⟨m, (Option.some_get h).symm⟩
        else p.2 ⟨m, Option.not_isSome_iff_eq_none.mp h⟩
      left_inv := fun xM ↦ by funext m; dsimp only; split_ifs <;> rfl
      right_inv := fun p ↦ Prod.ext (funext fun _ ↦ funext fun ⟨_, hm₁⟩ ↦ by
        dsimp only; split_ifs with hs; · exact hPiEq p.1 (Option.some_get hs).symm hm₁
        simp [hm₁] at hs) (funext fun ⟨_, hm⟩ ↦ by
        dsimp only; split_ifs with hs; · simp [hm] at hs
        · rfl) }
  change (∑ xM : (∀ m₁ : D₁.M, P.αM m₁), Q xSharp * (∏ w : D₁.Vertex,
      P.K w (fun u ↦ P.mkAssign xSharp xM P.zeroS u.1) (P.mkAssign xFlat xM P.zeroS w))) =
    c * (∑ xM' : (∀ m₂ : D₂.M, P'.αM m₂), Q xSharp * (∏ w : D₂.Vertex,
      P'.K w (fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1) (P'.mkAssign xFlat xM' P'.zeroS w)))
  rw [Fintype.sum_equiv eM _ (fun p ↦ Q xSharp * (∏ w : D₁.Vertex,
      P.K w (fun u ↦ P.mkAssign xSharp (eM.symm p) P.zeroS u.1)
        (P.mkAssign xFlat (eM.symm p) P.zeroS w))) (fun _ ↦ by simp [eM]),
    Fintype.sum_prod_type]
  have hSumEq : ∀ (xM' : ∀ m₂ : D₂.M, P'.αM m₂)
        (xM₀ : ∀ m₀ : {m : D₁.M // projM m = none}, P.αM m₀.1),
      Q xSharp * (∏ w : D₁.Vertex,
        P.K w (fun u ↦ P.mkAssign xSharp (eM.symm (xM', xM₀)) P.zeroS u.1)
          (P.mkAssign xFlat (eM.symm (xM', xM₀)) P.zeroS w)) =
        (∏ m₀ : {m : D₁.M // projM m = none}, P.K (.marg m₀.1) (empM m₀.1) (xM₀ m₀)) *
          (c * (Q xSharp * (∏ w : D₂.Vertex, P'.K w (fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1)
            (P'.mkAssign xFlat xM' P'.zeroS w)))) := fun xM' xM₀ ↦ by
    have hxM_pos : ∀ m {m₂} (hm : projM m = some m₂), eM.symm (xM', xM₀) m = xM' m₂ ⟨m, hm⟩ :=
      fun m _ hm ↦ by
        change (if h : (projM m).isSome then _ else _) = _; split_ifs with hs
        · exact hPiEq xM' (Option.some_get hs).symm hm
        · simp [hm] at hs
    have hxM_neg : ∀ m (hm : projM m = none), eM.symm (xM', xM₀) m = xM₀ ⟨m, hm⟩ := fun m hm ↦ by
      change (if h : (projM m).isSome then _ else _) = _; split_ifs with hs
      · simp [hm] at hs
      · rfl
    rw [prod_causalVertex, prod_causalVertex]
    have hVis : (∏ b : V, P.K (.vis b)
          (fun u ↦ P.mkAssign xSharp (eM.symm (xM', xM₀)) P.zeroS u.1)
          (P.mkAssign xFlat (eM.symm (xM', xM₀)) P.zeroS (.vis b))) =
        ∏ b : V, P'.K (.vis b) (fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1)
          (P'.mkAssign xFlat xM' P'.zeroS (.vis b)) := Finset.prod_congr rfl fun b _ ↦ by
      rw [CausalParam.mkAssign_vis, CausalParam.mkAssign_vis, P.K_vis_apply]
      refine (congrArg (indEq (xFlat b)) (congrArg (P.visFun b) ?_)).trans
        (CausalParam.ofKernelsK_vis visF' margK' _ b _ _).symm
      funext ⟨u, hu⟩; rcases u with _ | m | s <;> dsimp only [visF', castPa, castInPaProjDrop]
      · rw [CausalParam.mkAssign_vis, CausalParam.mkAssign_vis]
      · rw [CausalParam.mkAssign_marg, CausalParam.mkAssign_marg]; exact hxM_pos m _
      · exact (hNoOutS₁ s (.vis b) (Digraph.mem_inNeighborSet_iff.mp hu)).elim
    have hMarg : (∏ m₁ : D₁.M, P.K (.marg m₁)
          (fun u ↦ P.mkAssign xSharp (eM.symm (xM', xM₀)) P.zeroS u.1)
          (P.mkAssign xFlat (eM.symm (xM', xM₀)) P.zeroS (.marg m₁))) =
        (∏ m₂ : D₂.M, P'.K (.marg m₂) (fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1)
          (P'.mkAssign xFlat xM' P'.zeroS (.marg m₂))) *
          ∏ m₀ : {m : D₁.M // projM m = none}, P.K (.marg m₀.1) (empM m₀.1) (xM₀ m₀) := by
      rw [prod_option_split projM]
      refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun m₀ _ ↦ ?_)
      · have hK' : ∀ m₂, P'.K (.marg m₂) (fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1)
            (P'.mkAssign xFlat xM' P'.zeroS (.marg m₂)) =
            ∏ m₁ : {m₁ : D₁.M // projM m₁ = some m₂}, P.K (.marg m₁.1) (empM m₁.1)
              (xM' m₂ m₁) := fun m₂ ↦ by
          rw [CausalParam.mkAssign_marg]; exact CausalParam.ofKernelsK_marg visF' margK' _ m₂ _ _
        simp_rw [hK']
        refine (Fintype.prod_equiv (equivOptionSigma projM) _ (fun p ↦ P.K (.marg p.2.1)
          (empM p.2.1) (xM' p.1 p.2)) fun m₁ ↦ ?_).trans (Fintype.prod_sigma _)
        rw [CausalParam.mkAssign_marg, hxM_pos m₁.1 (Option.some_get m₁.2).symm]; congr 1
        exact funext fun u ↦ (hNoInM₁ u.1 m₁.1 (Digraph.mem_inNeighborSet_iff.mp u.2)).elim
      · rw [CausalParam.mkAssign_marg, hxM_neg m₀.1 m₀.2]; congr 1
        exact funext fun u ↦ (hNoInM₁ u.1 m₀.1 (Digraph.mem_inNeighborSet_iff.mp u.2)).elim
    have hSel : (∏ s₁ : D₁.S, P.K (.sel s₁)
          (fun u ↦ P.mkAssign xSharp (eM.symm (xM', xM₀)) P.zeroS u.1)
          (P.mkAssign xFlat (eM.symm (xM', xM₀)) P.zeroS (.sel s₁))) =
        c * ∏ s₂ : D₂.S, P'.K (.sel s₂) (fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1)
          (P'.mkAssign xFlat xM' P'.zeroS (.sel s₂)) := by
      rw [prod_option_split projS, mul_comm]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun s₀ _ ↦ ?_) ?_
      · rw [CausalParam.mkAssign_sel]; congr 1
        exact funext fun u ↦ (hNoneS s₀.1 s₀.2 u.1 (Digraph.mem_inNeighborSet_iff.mp u.2)).elim
      · have hK' : ∀ s₂, P'.K (.sel s₂) (fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1)
            (P'.mkAssign xFlat xM' P'.zeroS (.sel s₂)) =
            ∏ s₁ : {s₁ : D₁.S // projS s₁ = some s₂},
              P.K (.sel s₁.1) (castPa (.sel s₁.1) (.sel s₂) s₁.2
                fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1) (P.zeroS s₁.1) := fun s₂ ↦ by
          rw [CausalParam.mkAssign_sel]
          exact (CausalParam.ofKernelsK_sel visF' margK' _ s₂ _ _).trans (bernoulliULift_zero _)
        simp_rw [hK']
        refine (Fintype.prod_equiv (equivOptionSigma projS) _ (fun p ↦ P.K (.sel p.2.1)
          (castPa (.sel p.2.1) (.sel p.1) p.2.2 fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1)
          (P.zeroS p.2.1)) fun s₁ ↦ ?_).trans (Fintype.prod_sigma _)
        rw [CausalParam.mkAssign_sel]; congr 1; funext ⟨u, hu⟩
        rcases u with _ | m | s' <;> dsimp only [castPa, castInPaProjDrop]
        · rw [CausalParam.mkAssign_vis, CausalParam.mkAssign_vis]
        · rw [CausalParam.mkAssign_marg, CausalParam.mkAssign_marg]; exact hxM_pos m _
        · exact (hNoOutS₁ s' (.sel s₁.1) (Digraph.mem_inNeighborSet_iff.mp hu)).elim
    rw [hVis, hMarg, hSel]; ring
  refine (congrArg (fun inst ↦ @Finset.sum _ _ _ (@Finset.univ _ inst) _)
      (Subsingleton.elim _ (@Pi.instFintype _ _ _ _ fun m₂ ↦ P'.instFintypeαM m₂))).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun xM' _ ↦ ?_
  simp_rw [hSumEq xM', ← Finset.sum_mul]
  rw [(isProbDist_pi fun m₀ : {m : D₁.M // projM m = none} ↦
    P.isCPT (.marg m₀.1) (empM m₀.1)).sum_eq_one, one_mul]

private lemma dominates_of_proj {V : Type u} [Fintype V] {D₁ D₂ : CausalDAG V}
    (hET₁ : D₁.toCausalGraph.IsExogTerm) (projM : D₁.M → D₂.M) (projS : D₁.S → D₂.S)
    (hAdj : ∀ {u w : D₁.Vertex}, D₁.graph.Adj u w →
      D₂.graph.Adj (CausalVertex.mapNonVis projM projS u) (CausalVertex.mapNonVis projM projS w))
    (α : V → Type v) [∀ a, Fintype (α a)] : ObsAndDoDominates D₁ D₂ α :=
  dominates_of_proj_drop hET₁ (fun m ↦ some (projM m)) (fun s ↦ some (projS s))
    (fun h ↦ ⟨_, rfl, hAdj h⟩) (fun h hs ↦ ⟨_, rfl, Option.some.inj hs ▸ hAdj h⟩)
    (fun h ↦ hAdj h) (fun h hs ↦ Option.some.inj hs ▸ hAdj h) (fun _ h ↦ by simp at h) α

private lemma dominates_drop_isolated {V : Type u} [Fintype V] {D : CausalDAG V}
    (hET : D.toCausalGraph.IsExogTerm) (pM : D.M → Prop) (pS : D.S → Prop)
    (hIsoM : ∀ m, ¬ pM m → ∀ w, ¬ D.graph.Adj (.marg m) w)
    (hIsoS : ∀ s, ¬ pS s → ∀ u, ¬ D.graph.Adj u (.sel s))
    (α : V → Type v) [∀ a, Fintype (α a)] : ObsAndDoDominates D (induceNonVisDAG D pM pS) α := by
  classical
  let _ := Classical.decPred pM; let _ := Classical.decPred pS
  let projM : D.M → Option (induceNonVisDAG D pM pS).M :=
    fun m ↦ if hm : pM m then some ⟨m, hm⟩ else none
  let projS : D.S → Option (induceNonVisDAG D pM pS).S :=
    fun s ↦ if hs : pS s then some ⟨s, hs⟩ else none
  have hProjM : ∀ {m} (hm : pM m), projM m = some ⟨m, hm⟩ := fun hm ↦ by simp [projM, hm]
  have hProjS_inj : ∀ {s} {s₂ : (induceNonVisDAG D pM pS).S}, projS s = some s₂ → s = s₂.1 :=
    fun {s s₂} hs ↦ by
      dsimp only [projS] at hs; split_ifs at hs; exact congrArg Subtype.val (Option.some.inj hs)
  refine dominates_of_proj_drop hET projM projS
    (fun {m b} h ↦ let hm := by_contra fun hn ↦ hIsoM m hn (.vis b) h; ⟨⟨m, hm⟩, hProjM hm, h⟩)
    (fun {m s s₂} h hs ↦ let hm := by_contra fun hn ↦ hIsoM m hn (.sel s) h
      ⟨⟨m, hm⟩, hProjM hm, by change D.graph.Adj (.marg m) (.sel s₂.1); exact hProjS_inj hs ▸ h⟩)
    (fun h ↦ h) (fun {a s s₂} h hs ↦ by
      change D.graph.Adj (.vis a) (.sel s₂.1); exact hProjS_inj hs ▸ h)
    (fun s hs u hu ↦ by
      by_cases hps : pS s; · dsimp only [projS] at hs; split_ifs at hs
      · exact hIsoS s hps u hu) α

private lemma isExogTerm_induce {V : Type u} {D : CausalDAG V} (hET : D.toCausalGraph.IsExogTerm)
    (pM : D.M → Prop) (pS : D.S → Prop) : (induceNonVisDAG D pM pS).toCausalGraph.IsExogTerm :=
  let ⟨hM, hS⟩ := (CausalGraph.isExogTerm_def D.toCausalGraph).mp hET
  (CausalGraph.isExogTerm_def _).mpr ⟨fun _ m' h ↦ hM _ m'.1 h, fun s' _ h ↦ hS s'.1 _ h⟩

private lemma obsAndDoEquiv_induce {V : Type u} [Fintype V] {D : CausalDAG V}
    (hET : D.toCausalGraph.IsExogTerm) (pM : D.M → Prop) (repM : ∀ m : D.M, ¬ pM m → D.M)
    (hRepMemM : ∀ m (hm : ¬ pM m), pM (repM m hm)) (hRepCovM : ∀ m (hm : ¬ pM m),
      D.toCausalGraph.children (.marg m) ⊆ D.toCausalGraph.children (.marg (repM m hm)))
    (pS : D.S → Prop) (repS : ∀ s : D.S, ¬ pS s → D.S)
    (hRepMemS : ∀ s (hs : ¬ pS s), pS (repS s hs)) (hRepCovS : ∀ s (hs : ¬ pS s),
      D.toCausalGraph.parents (.sel s) ⊆ D.toCausalGraph.parents (.sel (repS s hs)))
    (α : V → Type v) [∀ a, Fintype (α a)] : ObsAndDoEquiv D (induceNonVisDAG D pM pS) α := by
  classical
  have ⟨hNoInM, hNoOutS⟩ := (CausalGraph.isExogTerm_def D.toCausalGraph).mp hET
  let projM (m : D.M) : (induceNonVisDAG D pM pS).M :=
    if hm : pM m then ⟨m, hm⟩ else ⟨repM m hm, hRepMemM m hm⟩
  let projS (s : D.S) : (induceNonVisDAG D pM pS).S :=
    if hs : pS s then ⟨s, hs⟩ else ⟨repS s hs, hRepMemS s hs⟩
  have hcovM : ∀ m w, D.graph.Adj (.marg m) w → D.graph.Adj (.marg (projM m).1) w := fun m w h ↦
    if hm : pM m then by simpa [projM, hm] using h
    else by simpa [projM, hm] using
      CausalGraph.mem_children_iff.mp (hRepCovM m hm (CausalGraph.mem_children_iff.mpr h))
  have hcovS : ∀ s u, D.graph.Adj u (.sel s) → D.graph.Adj u (.sel (projS s).1) := fun s u h ↦
    if hs : pS s then by simpa [projS, hs] using h
    else by simpa [projS, hs] using
      CausalGraph.mem_parents_iff.mp (hRepCovS s hs (CausalGraph.mem_parents_iff.mpr h))
  have hfwd := dominates_of_proj hET projM projS (fun {u w} h ↦ by
    rcases u with a | m | s <;> rcases w with b | m' | s' <;>
      first | exact (hNoInM _ _ h).elim | exact (hNoOutS _ _ h).elim | exact h |
        exact hcovS s' _ h | exact hcovM m _ h | exact hcovS s' _ (hcovM m _ h)) α
  exact obsAndDoEquiv_iff.mpr (Set.Subset.antisymm (obsAndDoDominates_iff.mp hfwd)
    (obsAndDoDominates_iff.mp (dominates_of_proj (isExogTerm_induce hET pM pS)
      Subtype.val Subtype.val (fun h ↦ h) α)))

/-- Removing redundant marginalized vertex `m₁` covered by `m₂` preserves Observe&Do equiv. -/
theorem obsAndDoEquiv_rmvRedMAt {V : Type u} [Fintype V] {D : CausalDAG V}
    (hET : D.toCausalGraph.IsExogTerm) {m₁ m₂ : D.M} (hne : m₁ ≠ m₂)
    (hsub : D.toCausalGraph.children (.marg m₁) ⊆ D.toCausalGraph.children (.marg m₂))
    (α : V → Type v) [∀ a, Fintype (α a)] : ObsAndDoEquiv D (rmvRedMAt D m₁) α :=
  obsAndDoEquiv_induce hET (· ≠ m₁) (fun _ _ ↦ m₂) (fun _ _ ↦ hne.symm)
    (fun _ hm ↦ (not_not.mp hm).symm ▸ hsub) (fun _ ↦ True) (fun s _ ↦ s)
    (fun _ _ ↦ trivial) (fun _ hs ↦ (hs trivial).elim) α

private lemma exists_max_cov {X Y : Type*} [Finite X] (f : X → Set Y) (x : X) :
    ∃ x₂ : X, (∃ C : {A | Maximal (fun B ↦ ∃ y : X, f y = B) A},
      Classical.choose (Set.mem_ofPred.mp C.2).prop = x₂) ∧ f x ⊆ f x₂ := by
  classical
  obtain ⟨C, hsub, hmax⟩ := (Set.finite_range f).exists_le_maximal ⟨x, rfl⟩
  have hC : C ∈ {A | Maximal (fun B ↦ ∃ y : X, f y = B) A} := hmax
  exact ⟨Classical.choose (Set.mem_ofPred.mp hC).prop, ⟨⟨C, hC⟩, rfl⟩,
    (Classical.choose_spec (Set.mem_ofPred.mp hC).prop).symm ▸ hsub⟩

/-- Removing all redundant marginalized vertices (`rmvRedM`) preserves Observe&Do equivalence. -/
theorem obsAndDoEquiv_rmvRedM {V : Type u} [Fintype V] {D : CausalDAG V}
    (hET : D.toCausalGraph.IsExogTerm) (α : V → Type v) [∀ a, Fintype (α a)] :
    ObsAndDoEquiv D (rmvRedM D) α :=
  let f := fun m : D.M ↦ D.toCausalGraph.children (.marg m)
  obsAndDoEquiv_induce hET _ (fun m _ ↦ (exists_max_cov f m).choose)
    (fun m _ ↦ (exists_max_cov f m).choose_spec.1) (fun m _ ↦ (exists_max_cov f m).choose_spec.2)
    (fun _ ↦ True) (fun s _ ↦ s) (fun _ _ ↦ trivial) (fun _ hs ↦ (hs trivial).elim) α

/-- Removing redundant selected vertex `s₁` covered by `s₂ ≠ s₁` preserves Observe&Do equiv. -/
theorem obsAndDoEquiv_rmvRedSAt {V : Type u} [Fintype V] {D : CausalDAG V}
    (hET : D.toCausalGraph.IsExogTerm) {s₁ s₂ : D.S} (hne : s₁ ≠ s₂)
    (hsub : D.toCausalGraph.parents (.sel s₁) ⊆ D.toCausalGraph.parents (.sel s₂))
    (α : V → Type v) [∀ a, Fintype (α a)] : ObsAndDoEquiv D (rmvRedSAt D s₁) α :=
  obsAndDoEquiv_induce hET (fun _ ↦ True) (fun m _ ↦ m) (fun _ _ ↦ trivial)
    (fun _ hm ↦ (hm trivial).elim) (· ≠ s₁) (fun _ _ ↦ s₂) (fun _ _ ↦ hne.symm)
    (fun _ hs ↦ (not_not.mp hs).symm ▸ hsub) α

/-- Removing all redundant selected vertices (`rmvRedS`) preserves Observe&Do equivalence. -/
theorem obsAndDoEquiv_rmvRedS {V : Type u} [Fintype V] {D : CausalDAG V}
    (hET : D.toCausalGraph.IsExogTerm) (α : V → Type v) [∀ a, Fintype (α a)] :
    ObsAndDoEquiv D (rmvRedS D) α :=
  let f := fun s : D.S ↦ D.toCausalGraph.parents (.sel s)
  obsAndDoEquiv_induce hET (fun _ ↦ True) (fun m _ ↦ m) (fun _ _ ↦ trivial)
    (fun _ hm ↦ (hm trivial).elim) _ (fun s _ ↦ (exists_max_cov f s).choose)
    (fun s _ ↦ (exists_max_cov f s).choose_spec.1)
    (fun s _ ↦ (exists_max_cov f s).choose_spec.2) α

/-! ### Part 2: `IsToSpecial`, `IsIrredundant`, and `IsCanonicalDAG (canonicalize D)` -/

private lemma isToSpecial_induce {V : Type u} {D : CausalDAG V} (pM : D.M → Prop)
    (pS : D.S → Prop) (hTS : D.toCausalGraph.IsToSpecial) :
    (induceNonVisDAG D pM pS).toCausalGraph.IsToSpecial := by
  have ⟨⟨⟨hET, hMM, hSS⟩, hSp⟩, hNoConv⟩ := hTS
  let G := (induceNonVisDAG D pM pS).toCausalGraph
  refine ⟨⟨⟨isExogTerm_induce hET pM pS,
    fun m₁ m₂ ⟨s₀, h₁, h₂⟩ ↦ Subtype.ext (hMM m₁.1 m₂.1 ⟨s₀.1, h₁, h₂⟩),
    fun s₁ s₂ ⟨m₀, h₁, h₂⟩ ↦ Subtype.ext (hSS s₁.1 s₂.1 ⟨m₀.1, h₁, h₂⟩)⟩, fun m' s' h ↦ ?_⟩,
    fun a b ⟨hvis, ⟨s', hs'⟩, ⟨m', hm'⟩⟩ ↦ hNoConv a b ⟨hvis, ⟨s'.1, hs'⟩, ⟨m'.1, hm'⟩⟩⟩
  obtain ⟨_, ⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩ := hSp m'.1 s'.1 h
  refine ⟨h, ⟨a, (CausalGraph.mem_visParentsSel_iff (G := G)).mpr
      ((CausalGraph.mem_visParentsSel_iff (G := D.toCausalGraph)).mp ha), fun y hy ↦ hua y
      ((CausalGraph.mem_visParentsSel_iff (G := D.toCausalGraph)).mpr
        ((CausalGraph.mem_visParentsSel_iff (G := G)).mp hy))⟩,
    ⟨b, (CausalGraph.mem_visChildrenMarg_iff (G := G)).mpr
      ((CausalGraph.mem_visChildrenMarg_iff (G := D.toCausalGraph)).mp hb), fun y hy ↦ hub y
      ((CausalGraph.mem_visChildrenMarg_iff (G := D.toCausalGraph)).mpr
        ((CausalGraph.mem_visChildrenMarg_iff (G := G)).mp hy))⟩⟩

/-- `rmvRedS ∘ rmvRedM` preserves `IsToSpecial` (`prop_remove_redund`). -/
theorem isToSpecial_rmvRedS_rmvRedM {V : Type u} {D : CausalDAG V}
    (hTS : D.toCausalGraph.IsToSpecial) : (rmvRedS (rmvRedM D)).toCausalGraph.IsToSpecial :=
  isToSpecial_induce _ _ (isToSpecial_induce _ _ hTS)

private lemma irr_subtype_of_cov {V : Type u} {D : CausalDAG V} {X : Type u}
    (f : X → Set (CausalVertex V D.M D.S)) (MSet : Set (Set (CausalVertex V D.M D.S)))
    (hM : ∀ C ∈ MSet, ∃ x : X, f x = C) {C₁ C₂ : MSet} {x₁ x₂ : X}
    (hC₁ : Classical.choose (hM C₁.1 C₁.2) = x₁) (hC₂ : Classical.choose (hM C₂.1 C₂.2) = x₂)
    (hMax : ∀ A ∈ MSet, ∀ B ∈ MSet, A ⊆ B → A = B) (hsub : f x₁ ⊆ f x₂) : x₁ = x₂ :=
  have hCeq : C₁ = C₂ := Subtype.ext (hMax C₁.1 C₁.2 C₂.1 C₂.2
    ((hC₁ ▸ (Classical.choose_spec (hM C₁.1 C₁.2)).symm).symm ▸
      (hC₂ ▸ (Classical.choose_spec (hM C₂.1 C₂.2)).symm).symm ▸ hsub))
  hC₁.symm.trans ((congrArg (fun C : MSet ↦ Classical.choose (hM C.1 C.2)) hCeq).trans hC₂)

private lemma induce_child_lift {V : Type u} {D : CausalDAG V} {pM : D.M → Prop} {pS : D.S → Prop}
    {m₁ m₂ : (induceNonVisDAG D pM pS).M} {w : (induceNonVisDAG D pM pS).Vertex}
    (hsub : (induceNonVisDAG D pM pS).toCausalGraph.children (.marg m₁) ⊆
      (induceNonVisDAG D pM pS).toCausalGraph.children (.marg m₂))
    (hw : D.graph.Adj (.marg m₁.1) (CausalVertex.mapNonVis Subtype.val Subtype.val w)) :
    D.graph.Adj (.marg m₂.1) (CausalVertex.mapNonVis Subtype.val Subtype.val w) :=
  let G := (induceNonVisDAG D pM pS).toCausalGraph
  (CausalGraph.mem_children_iff (G := G)).mp
    (hsub ((CausalGraph.mem_children_iff (G := G)).mpr hw))

private lemma induce_parent_lift {V : Type u} {D : CausalDAG V} {pM : D.M → Prop}
    {pS : D.S → Prop} {s₁ s₂ : (induceNonVisDAG D pM pS).S}
    {u : (induceNonVisDAG D pM pS).Vertex}
    (hsub : (induceNonVisDAG D pM pS).toCausalGraph.parents (.sel s₁) ⊆
      (induceNonVisDAG D pM pS).toCausalGraph.parents (.sel s₂))
    (hu : D.graph.Adj (CausalVertex.mapNonVis Subtype.val Subtype.val u) (.sel s₁.1)) :
    D.graph.Adj (CausalVertex.mapNonVis Subtype.val Subtype.val u) (.sel s₂.1) :=
  let G := (induceNonVisDAG D pM pS).toCausalGraph
  (CausalGraph.mem_parents_iff (G := G)).mp (hsub ((CausalGraph.mem_parents_iff (G := G)).mpr hu))

/-- `rmvRedS ∘ rmvRedM` establishes `IsIrredundant` (`prop_remove_redund`). -/
theorem isIrredundant_rmvRedS_rmvRedM {V : Type u} {D : CausalDAG V}
    (hTS : D.toCausalGraph.IsToSpecial) : (rmvRedS (rmvRedM D)).toCausalGraph.IsIrredundant := by
  have ⟨hNoInM, hNoOutS⟩ := (CausalGraph.isExogTerm_def D.toCausalGraph).mp hTS.1.1.1
  have hTSM : (rmvRedM D).toCausalGraph.IsToSpecial := isToSpecial_induce _ _ hTS
  let D₁ := rmvRedM D
  have hIrrM : ∀ m₁ m₂ : D₁.M,
      D₁.toCausalGraph.children (.marg m₁) ⊆ D₁.toCausalGraph.children (.marg m₂) → m₁ = m₂ := by
    rintro ⟨m₁, C₁, hC₁⟩ ⟨m₂, C₂, hC₂⟩ hsub
    refine Subtype.ext (irr_subtype_of_cov _ D.toCausalGraph.MaxMargChildSet
      (fun _ hC ↦ (Set.mem_ofPred.mp hC).prop) hC₁ hC₂ (fun _ hA _ hB h ↦
        (Set.mem_ofPred.mp hA).eq_of_le (Set.mem_ofPred.mp hB).prop h) fun w hw ↦ ?_)
    rw [CausalGraph.mem_children_iff] at hw ⊢; rcases w with b | m' | s'
    · exact induce_child_lift hsub (w := .vis b) hw
    · exact (hNoInM (.marg m₁) m' hw).elim
    · exact induce_child_lift hsub (w := .sel ⟨s', trivial⟩) hw
  refine ⟨?_, ?_⟩
  · rintro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ hsub; refine Subtype.ext (hIrrM m₁ m₂ fun w hw ↦ ?_)
    rw [CausalGraph.mem_children_iff] at hw ⊢; rcases w with b | m' | s'
    · exact induce_child_lift (D := D₁) hsub (w := .vis b) hw
    · exact (hNoInM (.marg m₁.1) m'.1 hw).elim
    · have hs' : ∃ P : D₁.toCausalGraph.MaxSelParentSet,
          Classical.choose (Set.mem_ofPred.mp P.2).prop = s' := by
        by_contra hns; let f := fun s : D₁.S ↦ D₁.toCausalGraph.parents (.sel s)
        let s₂ := (exists_max_cov f s').choose; have hs₂ := (exists_max_cov f s').choose_spec
        exact hns (hTSM.1.1.2.2 s' s₂ ⟨m₁, hw,
          CausalGraph.mem_parents_iff.mp (hs₂.2 (CausalGraph.mem_parents_iff.mpr hw))⟩ ▸ hs₂.1)
      exact induce_child_lift (D := D₁) hsub (w := .sel ⟨s', hs'⟩) hw
  · rintro ⟨s₁, P₁, hP₁⟩ ⟨s₂, P₂, hP₂⟩ hsub
    refine Subtype.ext (irr_subtype_of_cov _ D₁.toCausalGraph.MaxSelParentSet
      (fun _ hP ↦ (Set.mem_ofPred.mp hP).prop) hP₁ hP₂ (fun _ hA _ hB h ↦
        (Set.mem_ofPred.mp hA).eq_of_le (Set.mem_ofPred.mp hB).prop h) fun w hw ↦ ?_)
    rw [CausalGraph.mem_parents_iff] at hw ⊢; rcases w with a | m' | s'
    · exact induce_parent_lift (D := D₁) hsub (u := .vis a) hw
    · exact induce_parent_lift (D := D₁) hsub (u := .marg ⟨m', trivial⟩) hw
    · exact (hNoOutS s'.1 (.sel s₁.1) hw).elim

private lemma eqvGen_sharesMargParent_adj_eq {V : Type u} {D2 : CausalDAG V}
    (hMM2 : ∀ m₁ m₂ : D2.M, D2.toCausalGraph.SharesSelChild m₁ m₂ → m₁ = m₂)
    {x y : D2.S} (h : Relation.EqvGen D2.toCausalGraph.SharesMargParent x y) :
    (∀ {m₁ m₂ : D2.M}, D2.graph.Adj (.marg m₁) (.sel x) → D2.graph.Adj (.marg m₂) (.sel y) →
      m₁ = m₂) ∧
    (x = y ∨ ∃ m : D2.M, D2.graph.Adj (.marg m) (.sel x) ∧ D2.graph.Adj (.marg m) (.sel y)) := by
  induction h with
  | rel _ _ r => obtain ⟨m₀, ha, hb⟩ := r; exact ⟨fun h1 h2 ↦
      (hMM2 _ m₀ ⟨_, h1, ha⟩).trans (hMM2 m₀ _ ⟨_, hb, h2⟩), Or.inr ⟨m₀, ha, hb⟩⟩
  | refl _ => exact ⟨fun h1 h2 ↦ hMM2 _ _ ⟨_, h1, h2⟩, Or.inl rfl⟩
  | symm _ _ _ ih => exact ⟨fun h1 h2 ↦ (ih.1 h2 h1).symm,
      ih.2.elim (Or.inl ·.symm) fun ⟨m, ha, hb⟩ ↦ Or.inr ⟨m, hb, ha⟩⟩
  | trans _ b _ _ _ ih1 ih2 =>
    rcases ih1.2 with rfl | ⟨m₁, ha, hb₁⟩; · exact ih2
    rcases ih2.2 with rfl | ⟨m₂, hb₂, hc⟩; · exact ⟨ih1.1, Or.inr ⟨m₁, ha, hb₁⟩⟩
    have hm := hMM2 m₁ m₂ ⟨b, hb₁, hb₂⟩; subst hm
    exact ⟨fun hA hC ↦ (ih1.1 hA hb₁).trans (ih2.1 hb₁ hC), Or.inr ⟨m₁, ha, hc⟩⟩

private lemma isMerged_mergeS_mergeM_exog_term {V : Type u} {D : CausalDAG V} :
    (mergeS (mergeM (exog (term D)))).toCausalGraph.IsMerged := by
  let D2 := mergeM (exog (term D))
  have hMM2 : ∀ m₁ m₂ : D2.M, D2.toCausalGraph.SharesSelChild m₁ m₂ → m₁ = m₂ := by
    intro m₁ m₂ ⟨s₀, h1, h2⟩
    induction m₁ using Quot.ind with | _ a₁ => induction m₂ using Quot.ind with | _ a₂ =>
    obtain ⟨_, hx₁, ha₁⟩ := h1; obtain ⟨_, hx₂, ha₂⟩ := h2
    exact hx₁.symm.trans ((Quot.sound ⟨s₀, ha₁, ha₂⟩).trans hx₂)
  refine ⟨(CausalGraph.isExogTerm_def _).mpr ⟨fun u _ ↦ by rcases u with _ | _ | _ <;> exact id,
    fun _ w ↦ by rcases w with _ | _ | _ <;> exact id⟩, ?_, ?_⟩
  · intro m₁ m₂ ⟨s₀, h1, h2⟩; induction s₀ using Quot.ind with | _ s₀ =>
    obtain ⟨s₁, hs₁, hm₁⟩ := h1; obtain ⟨s₂, hs₂, hm₂⟩ := h2
    have he1 := eqvGen_sharesMargParent_adj_eq hMM2 (Quot.eqvGen_exact hs₁)
    have he2 := eqvGen_sharesMargParent_adj_eq hMM2 (Quot.eqvGen_exact hs₂)
    rcases he1.2 with rfl | ⟨m₀, _, h0⟩; · exact (he2.1 hm₂ hm₁).symm
    exact (he1.1 hm₁ h0).trans (he2.1 hm₂ h0).symm
  · intro s₁ s₂ ⟨m₀, h1, h2⟩
    induction s₁ using Quot.ind with | _ a₁ => induction s₂ using Quot.ind with | _ a₂ =>
    obtain ⟨_, hx₁, ha₁⟩ := h1; obtain ⟨_, hx₂, ha₂⟩ := h2
    exact hx₁.symm.trans ((Quot.sound ⟨m₀, ha₁, ha₂⟩).trans hx₂)

private lemma exogTerm_of_noInM_noOutS {V : Type u} {G : CausalGraph V} (hM : ∀ u m,
    ¬ G.graph.Adj u (.marg m)) (hS : ∀ s w, ¬ G.graph.Adj (.sel s) w) : G.IsExogTerm :=
  (CausalGraph.isExogTerm_def G).mpr ⟨hM, hS⟩

private def nonVisIso_of_exogTerm {V : Type u} {G₁ G₂ : CausalGraph V}
    (hET1 : G₁.IsExogTerm) (hET2 : G₂.IsExogTerm) (eM : G₁.M ≃ G₂.M) (eS : G₁.S ≃ G₂.S)
    (hVV : ∀ a b : V, G₂.graph.Adj (.vis a) (.vis b) ↔ G₁.graph.Adj (.vis a) (.vis b))
    (hVS : ∀ a s, G₂.graph.Adj (.vis a) (.sel (eS s)) ↔ G₁.graph.Adj (.vis a) (.sel s))
    (hMV : ∀ m b, G₂.graph.Adj (.marg (eM m)) (.vis b) ↔ G₁.graph.Adj (.marg m) (.vis b))
    (hMS : ∀ m s, G₂.graph.Adj (.marg (eM m)) (.sel (eS s)) ↔ G₁.graph.Adj (.marg m) (.sel s)) :
    G₁.NonVisIso G₂ where
  equivM := eM; equivS := eS
  adj_iff u w := by
    have ⟨hM1, hS1⟩ := (CausalGraph.isExogTerm_def G₁).mp hET1
    have ⟨hM2, hS2⟩ := (CausalGraph.isExogTerm_def G₂).mp hET2
    rcases u with a | m | s <;> rcases w with b | m' | s' <;>
      first | exact hVV a b | exact hVS a s' | exact hMV m b | exact hMS m s' |
        exact ⟨fun h ↦ (hM2 _ _ h).elim, fun h ↦ (hM1 _ _ h).elim⟩ |
        exact ⟨fun h ↦ (hS2 _ _ h).elim, fun h ↦ (hS1 _ _ h).elim⟩

private lemma nonVisIso_adj_symm {V : Type u} {G₁ G₂ : CausalGraph V} (e : G₁.NonVisIso G₂) :
    (∀ a b : V, G₂.graph.Adj (.vis a) (.vis b) ↔ G₁.graph.Adj (.vis a) (.vis b)) ∧
    (∀ a s, G₂.graph.Adj (.vis a) (.sel s) ↔ G₁.graph.Adj (.vis a) (.sel (e.equivS.symm s))) ∧
    (∀ m b, G₂.graph.Adj (.marg m) (.vis b) ↔ G₁.graph.Adj (.marg (e.equivM.symm m)) (.vis b)) ∧
    (∀ m s, G₂.graph.Adj (.marg m) (.sel s) ↔
      G₁.graph.Adj (.marg (e.equivM.symm m)) (.sel (e.equivS.symm s))) :=
  ⟨fun a b ↦ e.adj_iff (.vis a) (.vis b),
   fun a s ↦ by have h := e.adj_iff (.vis a) (.sel (e.equivS.symm s))
                rwa [CausalVertex.mapNonVis_vis, CausalVertex.mapNonVis_sel,
                  e.equivS.apply_symm_apply] at h,
   fun m b ↦ by have h := e.adj_iff (.marg (e.equivM.symm m)) (.vis b)
                rwa [CausalVertex.mapNonVis_marg, CausalVertex.mapNonVis_vis,
                  e.equivM.apply_symm_apply] at h,
   fun m s ↦ by have h := e.adj_iff (.marg (e.equivM.symm m)) (.sel (e.equivS.symm s))
                rwa [CausalVertex.mapNonVis_marg, CausalVertex.mapNonVis_sel,
                  e.equivM.apply_symm_apply, e.equivS.apply_symm_apply] at h⟩

private def equiv_quot_of_trivial {α : Type*} (r : α → α → Prop)
    (hTriv : ∀ x y : α, r x y → x = y) : α ≃ Quot r where
  toFun := Quot.mk r; invFun := Quot.lift id hTriv
  left_inv _ := rfl; right_inv := Quot.ind fun _ ↦ rfl

private lemma quot_adj_eq {α : Type*} (r : α → α → Prop) (hTriv : ∀ x y, r x y → x = y)
    {P : α → Prop} {a : α} : (∃ x : α, Quot.mk r x = Quot.mk r a ∧ P x) ↔ P a :=
  ⟨fun ⟨_, hx, hPx⟩ ↦ (equiv_quot_of_trivial r hTriv).injective hx ▸ hPx, (⟨a, rfl, ·⟩)⟩

private def equiv_sum_inl_empty {α β : Type*} (h : β → False) : α ≃ α ⊕ β where
  toFun := Sum.inl; invFun := Sum.elim id fun x ↦ (h x).elim
  left_inv _ := rfl; right_inv | .inl _ => rfl | .inr x => (h x).elim

private noncomputable def ind_iso_of_all {V : Type u} {D₁ D₂ : CausalDAG V}
    (e : D₁.toCausalGraph.NonVisIso D₂.toCausalGraph) {pM : D₂.M → Prop} {pS : D₂.S → Prop}
    (hpM : ∀ m, pM m) (hpS : ∀ s, pS s) :
    D₁.toCausalGraph.NonVisIso (induceNonVisDAG D₂ pM pS).toCausalGraph :=
  e.trans { equivM := (Equiv.subtypeUnivEquiv hpM).symm
            equivS := (Equiv.subtypeUnivEquiv hpS).symm
            adj_iff := fun u w ↦ by rcases u with _ | _ | _ <;> rcases w with _ | _ | _ <;> rfl }

/-- Every causal DAG `D` canonicalizes to a canonical DAG (`IsCanonicalDAG (canonicalize D)`). -/
theorem isCanonicalDAG_canonicalize {V : Type u} [Fintype V] (D : CausalDAG V) :
    IsCanonicalDAG (canonicalize D) := by
  classical
  have hTS4 :
      (toSpecial (splitMtoS (mergeS (mergeM (exog (term D)))))).toCausalGraph.IsToSpecial :=
    isToSpecial_toSpecial (isSplit_splitMtoS (isMerged_mergeS_mergeM_exog_term (D := D)))
  let D6 := canonicalize D
  have ⟨⟨⟨hET, hMM, hSS⟩, hSp⟩, hNoConv⟩ : D6.toCausalGraph.IsToSpecial :=
    isToSpecial_rmvRedS_rmvRedM hTS4
  have hIrr : D6.toCausalGraph.IsIrredundant := isIrredundant_rmvRedS_rmvRedM hTS4
  have ⟨hNoInM, hNoOutS⟩ := (CausalGraph.isExogTerm_def D6.toCausalGraph).mp hET
  let D_ET := exog (term D6)
  have e12 : D6.toCausalGraph.NonVisIso D_ET.toCausalGraph :=
    { equivM := Equiv.refl D6.M, equivS := Equiv.refl D6.S
      adj_iff := fun u w ↦ by
        have h1 : D_ET.graph.Adj (CausalVertex.mapNonVis (Equiv.refl D6.M) (Equiv.refl D6.S) u)
            (CausalVertex.mapNonVis (Equiv.refl D6.M) (Equiv.refl D6.S) w) ↔ D_ET.graph.Adj u w :=
          by cases u <;> cases w <;> exact Iff.rfl
        exact h1.trans ((exog_adj (term D6) u w).trans ⟨fun ⟨_, h⟩ ↦ by
            rcases h with hdir | ⟨_, _, h1, _, _⟩; · exact hdir.1
            · exact (hNoInM _ _ h1.1).elim,
          fun h ↦ ⟨fun m' hc ↦ hNoInM u m' (hc ▸ h),
            Or.inl ⟨h, fun s hc ↦ hNoOutS s w (hc ▸ h)⟩⟩⟩) }
  let D_MM := mergeM D_ET
  have hET_MM := exogTerm_of_noInM_noOutS (G := D_MM.toCausalGraph)
    (fun u _ ↦ by cases u <;> exact id) (fun _ w ↦ by cases w <;> exact id)
  have hMM_ET : ∀ m₁ m₂ : D_ET.M, D_ET.toCausalGraph.SharesSelChild m₁ m₂ → m₁ = m₂ :=
    fun m₁ m₂ ⟨s, h1, h2⟩ ↦ e12.equivM.symm.injective (hMM _ _ ⟨e12.equivS.symm s,
      (nonVisIso_adj_symm e12).2.2.2 m₁ s |>.mp h1, (nonVisIso_adj_symm e12).2.2.2 m₂ s |>.mp h2⟩)
  have e13 := e12.trans (nonVisIso_of_exogTerm (isExogTerm_exog_term D6) hET_MM
    (equiv_quot_of_trivial _ hMM_ET) (Equiv.refl D_ET.S) (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
    (fun _ _ ↦ quot_adj_eq _ hMM_ET) (fun _ _ ↦ quot_adj_eq _ hMM_ET))
  let D_MS := mergeS D_MM
  have hET_MS := exogTerm_of_noInM_noOutS (G := D_MS.toCausalGraph)
    (fun u _ ↦ by cases u <;> exact id) (fun _ w ↦ by cases w <;> exact id)
  have hSS_MM : ∀ s₁ s₂ : D_MM.S, D_MM.toCausalGraph.SharesMargParent s₁ s₂ → s₁ = s₂ :=
    fun s₁ s₂ ⟨m, h1, h2⟩ ↦ e13.equivS.symm.injective (hSS _ _ ⟨e13.equivM.symm m,
      (nonVisIso_adj_symm e13).2.2.2 m s₁ |>.mp h1, (nonVisIso_adj_symm e13).2.2.2 m s₂ |>.mp h2⟩)
  have e14 := e13.trans (nonVisIso_of_exogTerm hET_MM hET_MS (Equiv.refl D_MM.M)
    (equiv_quot_of_trivial _ hSS_MM) (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ quot_adj_eq _ hSS_MM)
    (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ quot_adj_eq _ hSS_MM))
  let D_Sp := splitMtoS D_MS
  have hET_Sp := exogTerm_of_noInM_noOutS (G := D_Sp.toCausalGraph)
    (fun u _ ↦ by rcases u with _ | (_ | _) | _ <;> exact id)
    (fun _ w ↦ by rcases w with _ | _ | (_ | _) <;> exact id)
  have a14 := nonVisIso_adj_symm e14; let _ := D6.toCausalGraph
  have hSpMS : ∀ m s, D_MS.graph.Adj (.marg m) (.sel s) → D_MS.toCausalGraph.IsSpecialPair m s :=
    fun m s h ↦ by
      obtain ⟨_, ⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩ := hSp _ _ (a14.2.2.2 m s |>.mp h)
      refine ⟨h, ⟨a, CausalGraph.mem_visParentsSel_iff.mpr
        (a14.2.1 a s |>.mpr (CausalGraph.mem_visParentsSel_iff.mp ha)), fun y hy ↦ hua y
        (CausalGraph.mem_visParentsSel_iff.mpr (a14.2.1 y s |>.mp
          (CausalGraph.mem_visParentsSel_iff.mp hy)))⟩,
        ⟨b, CausalGraph.mem_visChildrenMarg_iff.mpr (a14.2.2.1 m b |>.mpr
          (CausalGraph.mem_visChildrenMarg_iff.mp hb)), fun y hy ↦ hub y
          (CausalGraph.mem_visChildrenMarg_iff.mpr (a14.2.2.1 m y |>.mp
            (CausalGraph.mem_visChildrenMarg_iff.mp hy)))⟩⟩
  have e15 := e14.trans (nonVisIso_of_exogTerm hET_MS hET_Sp
    (equiv_sum_inl_empty fun t ↦ t.1.2.2 (hSpMS _ _ t.1.2.1))
    (equiv_sum_inl_empty fun t ↦ t.1.2.2 (hSpMS _ _ t.1.2.1)) (fun _ _ ↦ Iff.rfl)
    (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl) (fun m s ↦ ⟨fun h ↦ h.1, hSpMS m s⟩))
  let D_TS := toSpecial D_Sp; have a15 := nonVisIso_adj_symm e15
  have hET_TS := exogTerm_of_noInM_noOutS (G := D_TS.toCausalGraph)
    (fun u _ ↦ by rcases u with _ | (_ | _) | _ <;> exact id)
    (fun _ w ↦ by rcases w with _ | _ | (_ | _) <;> exact id)
  have hNC : ∀ a b, ¬ D_Sp.toCausalGraph.IsConvertibleVisEdge a b :=
    fun a b ⟨hab, ⟨s, hs⟩, ⟨m, hm⟩⟩ ↦ hNoConv a b ⟨(a15.1 a b).mp hab,
      ⟨e15.equivS.symm s, (a15.2.1 a s).mp hs⟩, ⟨e15.equivM.symm m, (a15.2.2.1 m b).mp hm⟩⟩
  have e16 := e15.trans (nonVisIso_of_exogTerm hET_Sp hET_TS
    (equiv_sum_inl_empty fun e ↦ hNC _ _ e.2) (equiv_sum_inl_empty fun e ↦ hNC _ _ e.2)
    (fun a b ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hNC a b⟩⟩) (fun _ _ ↦ Iff.rfl)
    (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl))
  let D_RM := rmvRedM D_TS; have a16 := nonVisIso_adj_symm e16
  have hpM : ∀ m : D_TS.M, ∃ C : D_TS.toCausalGraph.MaxMargChildSet,
      Classical.choose (Set.mem_ofPred.mp C.2).prop = m := fun m ↦ by
    obtain ⟨m', ⟨C, hC⟩, hsub⟩ := exists_max_cov (fun x ↦ D_TS.toCausalGraph.children (.marg x)) m
    have hm_eq : e16.equivM.symm m = e16.equivM.symm m' := hIrr.1 _ _ fun w hw ↦ by
      rw [CausalGraph.mem_children_iff] at hw ⊢; rcases w with b | m'' | s'
      · exact (a16.2.2.1 m' b).mp (CausalGraph.mem_children_iff.mp
          (hsub (CausalGraph.mem_children_iff.mpr ((a16.2.2.1 m b).mpr hw))))
      · exact (hNoInM _ _ hw).elim
      · simpa using (a16.2.2.2 m' (e16.equivS s')).mp (CausalGraph.mem_children_iff.mp
          (hsub (CausalGraph.mem_children_iff.mpr ((a16.2.2.2 m (e16.equivS s')).mpr
            (by simpa using hw)))))
    exact ⟨C, hC.trans (e16.equivM.symm.injective hm_eq).symm⟩
  have e17 := ind_iso_of_all e16 hpM fun _ ↦ trivial; have a17 := nonVisIso_adj_symm e17
  have hpS : ∀ s : D_RM.S, ∃ P : D_RM.toCausalGraph.MaxSelParentSet,
      Classical.choose (Set.mem_ofPred.mp P.2).prop = s := fun s ↦ by
    obtain ⟨s', ⟨P, hP⟩, hsub⟩ := exists_max_cov (fun x ↦ D_RM.toCausalGraph.parents (.sel x)) s
    have hs_eq : e17.equivS.symm s = e17.equivS.symm s' := hIrr.2 _ _ fun w hw ↦ by
      rw [CausalGraph.mem_parents_iff] at hw ⊢; rcases w with a | m' | s''
      · exact (a17.2.1 a s').mp (CausalGraph.mem_parents_iff.mp
          (hsub (CausalGraph.mem_parents_iff.mpr ((a17.2.1 a s).mpr hw))))
      · simpa using (a17.2.2.2 (e17.equivM m') s').mp (CausalGraph.mem_parents_iff.mp
          (hsub (CausalGraph.mem_parents_iff.mpr ((a17.2.2.2 (e17.equivM m') s).mpr
            (by simpa using hw)))))
      · exact (hNoOutS _ _ hw).elim
    exact ⟨P, hP.trans (e17.equivS.symm.injective hs_eq).symm⟩
  rw [isCanonicalDAG_def]; exact ⟨ind_iso_of_all e17 (fun _ ↦ trivial) hpS⟩

/-! ### Part 3: One-Shot Observe&Do Equivalence to `canDAG (slpOfGraph D)` -/

/-- Every Stage-4 (`IsToSpecial`) DAG `D` is Observe&Do equivalent to `(slpOfGraph D).canDAG`. -/
theorem obsAndDoEquiv_canDAG_of_isToSpecial {V : Type u} [Fintype V] {D : CausalDAG V}
    (hTS : D.toCausalGraph.IsToSpecial) (α : V → Type v) [∀ a, Fintype (α a)] :
    ∃ hLift : (slpOfGraph D.toCausalGraph).IsLiftable,
      ObsAndDoEquiv D ((slpOfGraph D.toCausalGraph).canDAG hLift) α := by
  classical
  let G := slpOfGraph D.toCausalGraph
  have ⟨⟨⟨hET, hMM, hSS⟩, hSp⟩, hNoConv⟩ := hTS
  have ⟨hNoInM, hNoOutS⟩ := (CausalGraph.isExogTerm_def D.toCausalGraph).mp hET
  have hSing : ∀ {gen : Set (Set V)} {x : V}, ({x} : Set V) ∈ IndependenceSystem.ofGenerator gen →
      ∃ C ∈ gen, x ∈ C := fun {gen x} h ↦ (IndependenceSystem.mem_ofGenerator_iff.mp h).elim
    (fun h0 ↦ (Set.singleton_ne_empty x h0).elim) fun ⟨C, hC, hs⟩ ↦ ⟨C, hC, hs rfl⟩
  have hMemSing : ∀ {gen : Set (Set V)} {S : Set V} {x : V}, S ∈ gen → x ∈ S →
      ({x} : Set V) ∈ IndependenceSystem.ofGenerator gen := fun hS hx ↦
    IndependenceSystem.mem_ofGenerator_iff.mpr (Or.inr ⟨_, hS, Set.singleton_subset_iff.mpr hx⟩)
  have hOrd_imp : ∀ a b : V, G.IsOrdinaryEdge a b → D.graph.Adj (.vis a) (.vis b) :=
    fun a b h ↦ by
      obtain ⟨hadj, hnot⟩ := G.isOrdinaryEdge_iff.mp h
      rcases hadj with hvis | ⟨m, s, has, _, hmb⟩; · exact hvis
      exact (hnot ⟨hMemSing ⟨s, rfl⟩ (CausalGraph.mem_visParentsSel_iff.mpr has),
        hMemSing ⟨m, rfl⟩ (CausalGraph.mem_visChildrenMarg_iff.mpr hmb)⟩).elim
  have hVis_imp : ∀ a b : V, D.graph.Adj (.vis a) (.vis b) → G.IsOrdinaryEdge a b := fun a b h ↦
    G.isOrdinaryEdge_iff.mpr ⟨Or.inl h, fun ⟨ha, hb⟩ ↦ hNoConv a b ⟨h,
      let ⟨_, ⟨s, rfl⟩, hs⟩ := hSing ha; ⟨s, CausalGraph.mem_visParentsSel_iff.mp hs⟩,
      let ⟨_, ⟨m, rfl⟩, hm⟩ := hSing hb; ⟨m, CausalGraph.mem_visChildrenMarg_iff.mp hm⟩⟩⟩
  have hLift : G.IsLiftable := SmDG.isLiftable_iff.mpr (isAcyclic_of_source_marg_sink_sel
    (fun u _ h ↦ by rcases u with _ | (_ | _) | (_ | _) <;> exact h)
    (fun _ w h ↦ by rcases w with _ | (_ | _) | (_ | _) <;> exact h)
    D.visDigraph_isAcyclic hOrd_imp)
  refine ⟨hLift, ?_⟩
  let Dcan := G.canDAG hLift
  have hET_can := exogTerm_of_noInM_noOutS (G := Dcan.toCausalGraph)
    (fun u _ h ↦ by rcases u with _ | (_ | _) | (_ | _) <;> exact h)
    (fun _ w h ↦ by rcases w with _ | (_ | _) | (_ | _) <;> exact h)
  let pM (m : D.M) : Prop := (D.toCausalGraph.children (.marg m)).Nonempty
  let pS (s : D.S) : Prop := (D.toCausalGraph.parents (.sel s)).Nonempty
  let D₀ := induceNonVisDAG D pM pS
  have hDrop : ObsAndDoDominates D D₀ α := dominates_drop_isolated hET pM pS
    (fun _ hm _ hw ↦ hm ⟨_, CausalGraph.mem_children_iff.mpr hw⟩)
    (fun _ hs _ hu ↦ hs ⟨_, CausalGraph.mem_parents_iff.mpr hu⟩) α
  have hSpEdge : ∀ {m : D.M} {s : D.S}, D.graph.Adj (.marg m) (.sel s) →
      ∃ e : G.SpecialEdgeType, (∀ a, D.graph.Adj (.vis a) (.sel s) ↔ a = e.1.1) ∧
        (∀ b, D.graph.Adj (.marg m) (.vis b) ↔ b = e.1.2) := fun {m s} hms ↦ by
    obtain ⟨_, ⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩ := hSp m s hms
    have has := CausalGraph.mem_visParentsSel_iff.mp ha
    have hmb := CausalGraph.mem_visChildrenMarg_iff.mp hb
    exact ⟨⟨(a, b), G.isSpecialEdge_iff.mpr ⟨Or.inr ⟨m, s, has, hms, hmb⟩,
        hMemSing ⟨s, rfl⟩ ha, hMemSing ⟨m, rfl⟩ hb⟩⟩,
      fun x ↦ ⟨fun hx ↦ hua x (CausalGraph.mem_visParentsSel_iff.mpr hx), (· ▸ has)⟩,
      fun y ↦ ⟨fun hy ↦ hub y (CausalGraph.mem_visChildrenMarg_iff.mpr hy), (· ▸ hmb)⟩⟩
  have hMaxFace : ∀ {gen : Set (Set V)} {S : Set V}, S ∈ gen → S.Nonempty →
      ∃ F ∈ (IndependenceSystem.ofGenerator gen).nonemptyMaxFaces, S ⊆ F :=
    fun {gen S} hS hne ↦ by
      let faces : Set (Set V) := (IndependenceSystem.ofGenerator gen : Set (Set V))
      obtain ⟨F, hsub, hmax⟩ := (Set.toFinite faces).exists_le_maximal
        (IndependenceSystem.mem_ofGenerator_iff.mpr (Or.inr ⟨S, hS, Set.Subset.rfl⟩))
      exact ⟨F, IndependenceSystem.mem_nonemptyMaxFaces_iff.mpr
        ⟨IndependenceSystem.mem_maximalFaces_iff.mpr hmax, hne.mono hsub⟩, hsub⟩
  have hMaxM : ∀ m : D.M, (¬ ∃ s : D.S, D.graph.Adj (.marg m) (.sel s)) → pM m →
      ∃ A : G.MargFaceType, D.toCausalGraph.visChildrenMarg m ⊆ A.1 := fun m hns ⟨w, hw⟩ ↦ by
    rcases w with b | m' | s'
    · obtain ⟨A, hA, hsub⟩ := hMaxFace (Set.mem_range_self m)
        ⟨b, CausalGraph.mem_visChildrenMarg_iff.mpr (CausalGraph.mem_children_iff.mp hw)⟩
      exact ⟨⟨A, hA⟩, hsub⟩
    · exact (hNoInM (.marg m) m' (CausalGraph.mem_children_iff.mp hw)).elim
    · exact (hns ⟨s', CausalGraph.mem_children_iff.mp hw⟩).elim
  have hMaxS : ∀ s : D.S, (¬ ∃ m : D.M, D.graph.Adj (.marg m) (.sel s)) → pS s →
      ∃ B : G.SelFaceType, D.toCausalGraph.visParentsSel s ⊆ B.1 := fun s hnm ⟨u, hu⟩ ↦ by
    rcases u with a | m' | s'
    · obtain ⟨B, hB, hsub⟩ := hMaxFace (Set.mem_range_self s)
        ⟨a, CausalGraph.mem_visParentsSel_iff.mpr (CausalGraph.mem_parents_iff.mp hu)⟩
      exact ⟨⟨B, hB⟩, hsub⟩
    · exact (hnm ⟨m', CausalGraph.mem_parents_iff.mp hu⟩).elim
    · exact (hNoOutS s' (.sel s) (CausalGraph.mem_parents_iff.mp hu)).elim
  let projM_fwd : D₀.M → Dcan.M := fun m' ↦ if h : ∃ s : D.S, D.graph.Adj (.marg m'.1) (.sel s)
    then .inl (hSpEdge h.choose_spec).choose else .inr (hMaxM m'.1 h m'.2).choose
  let projS_fwd : D₀.S → Dcan.S := fun s' ↦ if h : ∃ m : D.M, D.graph.Adj (.marg m) (.sel s'.1)
    then .inl (hSpEdge h.choose_spec).choose else .inr (hMaxS s'.1 h s'.2).choose
  have hFwd₀ := dominates_of_proj (isExogTerm_induce hET pM pS) projM_fwd projS_fwd
    (fun {u w} h ↦ by
      rcases u with a | m' | s' <;> rcases w with b | m'' | s'' <;>
        try first | exact (hNoInM _ _ h).elim | exact (hNoOutS _ _ h).elim
      · rw [CausalVertex.mapNonVis_vis]; exact hVis_imp a b h
      · rw [CausalVertex.mapNonVis_vis, CausalVertex.mapNonVis_sel]
        by_cases hms : ∃ m : D.M, D.graph.Adj (.marg m) (.sel s''.1) <;>
          simp only [projS_fwd, hms, ↓reduceDIte]
        · exact ((hSpEdge hms.choose_spec).choose_spec.1 a).mp h
        · exact (hMaxS s''.1 hms s''.2).choose_spec (CausalGraph.mem_visParentsSel_iff.mpr h)
      · rw [CausalVertex.mapNonVis_marg, CausalVertex.mapNonVis_vis]
        by_cases hms : ∃ s : D.S, D.graph.Adj (.marg m'.1) (.sel s) <;>
          simp only [projM_fwd, hms, ↓reduceDIte]
        · exact ((hSpEdge hms.choose_spec).choose_spec.2 b).mp h
        · exact (hMaxM m'.1 hms m'.2).choose_spec (CausalGraph.mem_visChildrenMarg_iff.mpr h)
      · have h1 : ∃ s, D.graph.Adj (.marg m'.1) (.sel s) := ⟨s''.1, h⟩
        have h2 : ∃ m, D.graph.Adj (.marg m) (.sel s''.1) := ⟨m'.1, h⟩
        rw [CausalVertex.mapNonVis_marg, CausalVertex.mapNonVis_sel]
        simp only [projM_fwd, projS_fwd, h1, h2, ↓reduceDIte]
        have hs_eq := hSS _ _ ⟨m'.1, h1.choose_spec, h⟩
        have hm_eq := hMM _ _ ⟨s''.1, h2.choose_spec, h⟩
        let e₁ := (hSpEdge h1.choose_spec).choose; let e₂ := (hSpEdge h2.choose_spec).choose
        exact Subtype.ext (Prod.ext (((hSpEdge h2.choose_spec).choose_spec.1 e₁.1.1).mp
          (hs_eq ▸ ((hSpEdge h1.choose_spec).choose_spec.1 e₁.1.1).mpr rfl))
          ((((hSpEdge h1.choose_spec).choose_spec.2 e₂.1.2).mp
            (hm_eq ▸ ((hSpEdge h2.choose_spec).choose_spec.2 e₂.1.2).mpr rfl)).symm))) α
  have hSpecWit : ∀ e : G.SpecialEdgeType, ∃ ms : D.M × D.S, D.graph.Adj (.vis e.1.1) (.sel ms.2)
      ∧ D.graph.Adj (.marg ms.1) (.sel ms.2) ∧ D.graph.Adj (.marg ms.1) (.vis e.1.2) := fun e ↦ by
    obtain ⟨hadj, ha, hb⟩ := G.isSpecialEdge_iff.mp e.2
    rcases hadj with hvis | ⟨m, s, h1, h2, h3⟩
    · exact ((G.isOrdinaryEdge_iff.mp (hVis_imp _ _ hvis)).2 ⟨ha, hb⟩).elim
    · exact ⟨(m, s), h1, h2, h3⟩
  have hFaceMem : ∀ {gen : Set (Set V)} {A : Set V},
      A ∈ (IndependenceSystem.ofGenerator gen).nonemptyMaxFaces → ∃ C ∈ gen, A ⊆ C := fun hA ↦ by
    obtain ⟨hmax, hne⟩ := IndependenceSystem.mem_nonemptyMaxFaces_iff.mp hA
    rcases IndependenceSystem.mem_ofGenerator_iff.mp
        (IndependenceSystem.mem_maximalFaces_iff.mp hmax).prop with h0 | ⟨C, hC, hsub⟩
    · exact (hne.ne_empty h0).elim
    · exact ⟨C, hC, hsub⟩
  have hFaceM : ∀ A : G.MargFaceType, ∃ m : D.M, A.1 ⊆ D.toCausalGraph.visChildrenMarg m :=
    fun A ↦ let ⟨_, ⟨m, rfl⟩, hsub⟩ := hFaceMem A.2; ⟨m, hsub⟩
  have hFaceS : ∀ B : G.SelFaceType, ∃ s : D.S, B.1 ⊆ D.toCausalGraph.visParentsSel s :=
    fun B ↦ let ⟨_, ⟨s, rfl⟩, hsub⟩ := hFaceMem B.2; ⟨s, hsub⟩
  have hFwd := (obsAndDoDominates_iff.mp hDrop).trans (obsAndDoDominates_iff.mp hFwd₀)
  have hBwd := dominates_of_proj hET_can
    (fun | .inl e => (hSpecWit e).choose.1 | .inr A => (hFaceM A).choose)
    (fun | .inl e => (hSpecWit e).choose.2 | .inr B => (hFaceS B).choose) (fun {u w} h ↦ by
    rcases u with a | (e | A) | s <;> rcases w with b | m' | (e' | B) <;> try exact False.elim h
    · exact hOrd_imp a b h
    · cases (h : a = e'.1.1); exact (hSpecWit e').choose_spec.1
    · exact CausalGraph.mem_visParentsSel_iff.mp ((hFaceS B).choose_spec h)
    · cases (h : b = e.1.2); exact (hSpecWit e).choose_spec.2.2
    · cases (h : e = e'); exact (hSpecWit e).choose_spec.2.1
    · exact CausalGraph.mem_visChildrenMarg_iff.mp ((hFaceM A).choose_spec h)) α
  exact obsAndDoEquiv_iff.mpr (Set.Subset.antisymm hFwd (obsAndDoDominates_iff.mp hBwd))

end Papers.arxiv_2509_20433
