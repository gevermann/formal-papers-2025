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

public import Papers.arxiv_2509_20433.ObsEquivAddMarg
import Papers.arxiv_2509_20433.InvariancesSpecial
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Backward Simulation and Proposition 7.1 (`prop:selected-to-marginal`)

Formalizes the district-factorization backward simulation and the full observational equivalence
theorem `obsEquiv_addMargFace_of_selectedToMarginal` (Proposition 7.1, `prop:selected-to-marginal`)
of `arXiv:2509.20433` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2509.20433».obsEquiv_addMargFace_of_selectedToMarginal`

## Source correspondence

- `arXiv:2509.20433`, `smdag_arXiv.tex`, Section `sec_added_marg_node`
  (`prop:selected-to-marginal`); `supp_arXiv.tex`, Appendix `app_selected_to_marginal`.

## Formalization notes

- None in this module.
-/

public section

namespace Papers.arxiv_2509_20433

open ProbabilityTheory

universe u v

section BwdSelToMarg
variable {V : Type u} [Fintype V] {G : SmDG V} {V_s : Set V} {α : V → Type v} [∀ a, Fintype (α a)]

private lemma prod_nonneg' {ι : Type*} [Fintype ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ ∏ i, f i := Finset.prod_nonneg fun i _ ↦ hf i
private lemma cast_sub_app {α : Type*} {β : α → Type*} (f : ∀ a, β a) {a₁ a₂ : α} (h : a₁ = a₂)
    (ht : β a₁ = β a₂ := congrArg β h) : cast ht (f a₁) = f a₂ := by subst h; rfl
private abbrev bwdG (G : SmDG V) (V_s : Set V) := addMargFace G V_s
private abbrev bwdEIn (G : SmDG V) (V_s : Set V) :=
  {e' : (bwdG G V_s).SpecialEdgeType // e'.1.2 ∈ V_s}
private abbrev bwdEOut (G : SmDG V) (V_s : Set V) :=
  {e' : (bwdG G V_s).SpecialEdgeType // e'.1.2 ∉ V_s}
private abbrev bwdAOut (A_Vs : (bwdG G V_s).MargFaceType) :=
  {A' : (bwdG G V_s).MargFaceType // A' ≠ A_Vs}
private abbrev bwdYA (A_Vs : (bwdG G V_s).MargFaceType)
    (P0' : CausalParam (bwdG G V_s).canGraph α) :=
  P0'.αM (canInrM A_Vs) × (∀ e' : bwdEIn G V_s, P0'.αM (canInlM e'.1))
private abbrev bwdYOut (A_Vs : (bwdG G V_s).MargFaceType)
    (P0' : CausalParam (bwdG G V_s).canGraph α) :=
  (∀ e' : bwdEOut G V_s, P0'.αM (canInlM e'.1)) × (∀ A' : bwdAOut A_Vs, P0'.αM (canInrM A'.1))
private noncomputable def bwdEM'Inv (A_Vs : (bwdG G V_s).MargFaceType)
    (P0' : CausalParam (bwdG G V_s).canGraph α) (yA : bwdYA A_Vs P0') (yOut : bwdYOut A_Vs P0') :
    ∀ m' : (bwdG G V_s).canGraph.M, P0'.αM m'
  | .inr A' =>
      let _ := Classical.propDecidable; if h : A' = A_Vs then h ▸ yA.1 else yOut.2 ⟨A', h⟩
  | .inl e' =>
      let _ := Classical.propDecidable; if he : e'.1.2 ∈ V_s then yA.2 ⟨e', he⟩ else yOut.1 ⟨e', he⟩
private noncomputable def bwdOutDft (A_Vs : (bwdG G V_s).MargFaceType)
    (P0' : CausalParam (bwdG G V_s).canGraph α) : bwdYOut A_Vs P0' :=
  (fun e' ↦ (P0'.instNonemptyαM (.inl e'.1)).some, fun A' ↦ (P0'.instNonemptyαM (.inr A'.1)).some)
private noncomputable def bwdADft (A_Vs : (bwdG G V_s).MargFaceType)
    (P0' : CausalParam (bwdG G V_s).canGraph α) : bwdYA A_Vs P0' :=
  ((P0'.instNonemptyαM (.inr A_Vs)).some, fun e' ↦ (P0'.instNonemptyαM (.inl e'.1)).some)
private noncomputable abbrev bwdMk (A_Vs : (bwdG G V_s).MargFaceType)
    (P0' : CausalParam (bwdG G V_s).canGraph α) (xV : ∀ a, α a)
    (yA : bwdYA A_Vs P0') (yOut : bwdYOut A_Vs P0') :=
  P0'.mkAssign xV (bwdEM'Inv A_Vs P0' yA yOut) P0'.zeroS
private noncomputable def bwdBlockTerm (A_Vs : (bwdG G V_s).MargFaceType)
    (B_Vs : (bwdG G V_s).SelFaceType) (P0' : CausalParam (bwdG G V_s).canGraph α)
    (xV : ∀ a, α a) (yA : bwdYA A_Vs P0') : ℝ := by classical
  let asIn := bwdMk A_Vs P0' xV yA (bwdOutDft A_Vs P0')
  let asVis := bwdMk A_Vs P0' xV (bwdADft A_Vs P0') (bwdOutDft A_Vs P0')
  exact (∏ b : {v : V // v ∈ V_s}, indEq (xV b.1) (P0'.visFun b.1 fun w' ↦ asIn w'.1)) *
    (P0'.K (.marg (canInrM A_Vs)) (emptyMargPa_canGraph _) yA.1 * ∏ e' : bwdEIn G V_s,
      P0'.K (.marg (canInlM e'.1)) (emptyMargPa_canGraph _) (yA.2 e')) * ((∏ e' : bwdEIn G V_s,
      P0'.K (.sel (canInlS e'.1)) (fun w' ↦ asIn w'.1) (P0'.zeroS _)) *
      P0'.K (.sel (canInrS B_Vs)) (fun w' ↦ asVis w'.1) (P0'.zeroS (canInrS B_Vs)))
private noncomputable def bwdBlockA (A_Vs : (bwdG G V_s).MargFaceType)
    (B_Vs : (bwdG G V_s).SelFaceType) (P0' : CausalParam (bwdG G V_s).canGraph α)
    (xV : ∀ a, α a) : ℝ := by classical exact ∑ yA, bwdBlockTerm A_Vs B_Vs P0' xV yA

private lemma bwdBlockA_indep (hPaSub : ∀ a ∈ V_s, G.parents a ⊆ V_s)
    (A_Vs : (bwdG G V_s).MargFaceType) (B_Vs : (bwdG G V_s).SelFaceType) (hB_Vs : B_Vs.1 = V_s)
    (P0' : CausalParam (bwdG G V_s).canGraph α) {x₁ x₂ : ∀ a, α a}
    (hag : ∀ a ∈ V_s, x₁ a = x₂ a) :
    bwdBlockA A_Vs B_Vs P0' x₁ = bwdBlockA A_Vs B_Vs P0' x₂ := by classical
  have step yA yOut (w') (hw : ∀ a, w' = .vis a → a ∈ V_s) :
      bwdMk A_Vs P0' x₁ yA yOut w' = bwdMk A_Vs P0' x₂ yA yOut w' := by
    rcases w' with a | _ | _ <;> simp only [bwdMk, P0'.mkAssign_vis, P0'.mkAssign_marg,
      P0'.mkAssign_sel]; exact congrArg ULift.up (hag a (hw a rfl))
  refine Finset.sum_congr rfl fun yA _ ↦ congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun b _ ↦ by
      rw [hag b.1 b.2]; congr 2; exact funext fun ⟨w, hw⟩ ↦ step _ _ w fun a h ↦
        hPaSub b.1 b.2 (SmDG.mem_parents_iff.mpr ((bwdG G V_s).isOrdinaryEdge_iff.mp
          (Digraph.mem_inNeighborSet_iff.mp (h ▸ hw))).1)) rfl)
    (congrArg₂ (· * ·) (Finset.prod_congr rfl fun e' _ ↦ congrArg (fun pa ↦ P0'.K _ pa _) <|
      funext fun ⟨w, hw⟩ ↦ step _ _ w fun a h ↦ (Digraph.mem_inNeighborSet_iff.mp (h ▸ hw) :
        a = e'.1.1.1) ▸ hPaSub e'.1.1.2 e'.2 (SmDG.mem_parents_iff.mpr
        ((bwdG G V_s).isSpecialEdge_iff.mp e'.1.2).1))
      (congrArg (fun pa ↦ P0'.K _ pa _) <| funext fun ⟨w, hw⟩ ↦ step _ _ w fun a h ↦
        hB_Vs ▸ Digraph.mem_inNeighborSet_iff.mp (h ▸ hw)))

private lemma bwdBlockA_bounds (A_Vs : (bwdG G V_s).MargFaceType)
    (B_Vs : (bwdG G V_s).SelFaceType) (P0' : CausalParam (bwdG G V_s).canGraph α)
    (xV : ∀ a, α a) : 0 ≤ bwdBlockA A_Vs B_Vs P0' xV ∧ bwdBlockA A_Vs B_Vs P0' xV ≤ 1 := by
  classical
  have h0 := P0'.isCPT.nonneg
  have hK w pa z : P0'.K w pa z ≤ 1 := (Finset.single_le_sum (fun x _ ↦ h0 w pa x)
    (Finset.mem_univ z)).trans (P0'.isCPT.sum_eq_one w pa).le
  have hterm yA : 0 ≤ bwdBlockTerm A_Vs B_Vs P0' xV yA ∧ bwdBlockTerm A_Vs B_Vs P0' xV yA ≤
      P0'.K (.marg (canInrM A_Vs)) (emptyMargPa_canGraph _) yA.1 * ∏ e' : bwdEIn G V_s,
        P0'.K (.marg (canInlM e'.1)) (emptyMargPa_canGraph _) (yA.2 e') :=
    let nn1 := mul_nonneg (prod_nonneg' fun _ ↦ indEq_nonneg _ _) (mul_nonneg (h0 _ _ _)
      (prod_nonneg' fun _ ↦ h0 _ _ _))
    ⟨mul_nonneg nn1 (mul_nonneg (prod_nonneg' fun _ ↦ h0 _ _ _) (h0 _ _ _)),
      (mul_le_of_le_one_right nn1 ((mul_le_of_le_one_right (prod_nonneg' fun _ ↦ h0 _ _ _)
        (hK _ _ _)).trans (Finset.prod_le_one₀ (fun _ _ ↦ h0 _ _ _) fun _ _ ↦ hK _ _ _))).trans
        (mul_le_of_le_one_left (mul_nonneg (h0 _ _ _) (prod_nonneg' fun _ ↦ h0 _ _ _))
          (Finset.prod_le_one₀ (fun _ _ ↦ indEq_nonneg _ _) fun _ _ ↦ by
            rw [indEq_eq_ite]; split_ifs <;> norm_num))⟩
  refine ⟨Finset.sum_nonneg fun yA _ ↦ (hterm yA).1, (Finset.sum_le_sum fun yA _ ↦
    (hterm yA).2).trans ?_⟩
  rw [Fintype.sum_prod_type]
  have h1 := (isProbDist_pi_prod (fun e' : bwdEIn G V_s ↦ P0'.K (.marg (canInlM e'.1))
    (emptyMargPa_canGraph (.inl e'.1))) fun _ ↦ P0'.isCPT _ _).sum_eq_one
  simp_rw [← Finset.mul_sum, h1, mul_one]
  exact (P0'.isCPT (.marg (canInrM A_Vs)) (emptyMargPa_canGraph _)).sum_eq_one.le

private noncomputable def bwdTermOut (A_Vs : (bwdG G V_s).MargFaceType)
    (B_Vs : (bwdG G V_s).SelFaceType) (P0' : CausalParam (bwdG G V_s).canGraph α)
    (xV : ∀ a, α a) (yOut : bwdYOut A_Vs P0') : ℝ := by classical
  let asOut := bwdMk A_Vs P0' xV (bwdADft A_Vs P0') yOut
  let asDef := bwdMk A_Vs P0' xV (bwdADft A_Vs P0') (bwdOutDft A_Vs P0')
  exact (∏ b : {b : V // b ∉ V_s}, indEq (xV b.1) (P0'.visFun b.1 fun w' ↦ asOut w'.1)) *
    ((∏ e' : bwdEOut G V_s, P0'.K (.marg (canInlM e'.1)) (emptyMargPa_canGraph _) (yOut.1 e')) *
     (∏ A' : bwdAOut A_Vs, P0'.K (.marg (canInrM A'.1)) (emptyMargPa_canGraph _) (yOut.2 A'))) *
    ((∏ e' : bwdEOut G V_s, P0'.K (.sel (canInlS e'.1)) (fun w' ↦ asOut w'.1) (P0'.zeroS _)) *
      (∏ B : {B : (bwdG G V_s).SelFaceType // B ≠ B_Vs},
        P0'.K (.sel (canInrS B.1)) (fun w' ↦ asDef w'.1) (P0'.zeroS (canInrS B.1))))

private lemma bwd_factor_P' (hVs_ne : V_s.Nonempty)
    (hDisj : ∀ V_m ∈ G.margSys, (V_s ∩ V_m).Nonempty → V_m ⊆ V_s)
    (A_Vs : (bwdG G V_s).MargFaceType) (hA_Vs : A_Vs.1 = V_s) (B_Vs : (bwdG G V_s).SelFaceType)
    (P0' : CausalParam (bwdG G V_s).canGraph α) (xV : ∀ a, α a) (yA yOut) :
    bayesianJointDist (bwdG G V_s).canGraph.graph P0'.K (bwdMk A_Vs P0' xV yA yOut) =
      bwdBlockTerm A_Vs B_Vs P0' xV yA * bwdTermOut A_Vs B_Vs P0' xV yOut := by classical
  let mk := bwdMk A_Vs P0' xV; have hM := addMargFace_margMax_mem_or_eq G hVs_ne hDisj
  rw [bayesianJointDist_canGraph (bwdG G V_s) P0' xV (bwdEM'Inv A_Vs P0' yA yOut),
    prod_split_pred (· ∈ V_s), prod_split_pred (fun e' : (bwdG G V_s).SpecialEdgeType ↦
      e'.1.2 ∈ V_s), Fintype.prod_eq_mul_prod_subtype_ne _ A_Vs, prod_split_pred
      (fun e' : (bwdG G V_s).SpecialEdgeType ↦ e'.1.2 ∈ V_s),
    Fintype.prod_eq_mul_prod_subtype_ne _ B_Vs]
  have eq1 w' (he : ∀ e', w' = .marg (.inl e') → e'.1.2 ∈ V_s)
      (hA : ∀ A', w' = .marg (.inr A') → A' = A_Vs) (hs : ∀ s', w' ≠ .sel s') :
      mk yA yOut w' = mk yA (bwdOutDft A_Vs P0') w' := by
    dsimp only [mk, bwdMk]; cases w' with
    | vis _ => rw [P0'.mkAssign_vis, P0'.mkAssign_vis] | sel s' => exact (hs s' rfl).elim
    | marg m' => rw [P0'.mkAssign_marg, P0'.mkAssign_marg]; cases m' with
      | inl e' => dsimp only [bwdEM'Inv]; rw [dite_eq_left (he e' rfl), dite_eq_left (he e' rfl)]
      | inr A' => dsimp only [bwdEM'Inv]; rw [dite_eq_left (hA A' rfl), dite_eq_left (hA A' rfl)]
  have eq2 w' (he : ∀ e', w' = .marg (.inl e') → e'.1.2 ∉ V_s)
      (hA : ∀ A', w' = .marg (.inr A') → A' ≠ A_Vs) (hs : ∀ s', w' ≠ .sel s') :
      mk yA yOut w' = mk (bwdADft A_Vs P0') yOut w' := by
    dsimp only [mk, bwdMk]; cases w' with
    | vis _ => rw [P0'.mkAssign_vis, P0'.mkAssign_vis] | sel s' => exact (hs s' rfl).elim
    | marg m' => rw [P0'.mkAssign_marg, P0'.mkAssign_marg]; cases m' with
      | inl e' => dsimp only [bwdEM'Inv]; rw [dite_eq_right (he e' rfl), dite_eq_right (he e' rfl)]
      | inr A' => dsimp only [bwdEM'Inv]; rw [dite_eq_right (hA A' rfl), dite_eq_right (hA A' rfl)]
  have hv1 (b : {v : V // v ∈ V_s}) : P0'.visFun b.1 (fun w' ↦ mk yA yOut w'.1) =
      P0'.visFun b.1 (fun w' ↦ mk yA (bwdOutDft _ _) w'.1) := congrArg (P0'.visFun b.1) <|
    funext fun ⟨w', hw'⟩ ↦ eq1 w' (fun e' he ↦ (Digraph.mem_inNeighborSet_iff.mp (he ▸ hw') :
      b.1 = e'.1.2) ▸ b.2) (fun A' hA ↦ Subtype.ext ((by_contra fun hne ↦ Set.disjoint_left.mp
        (hM.2.1 A'.1 A'.2 hne).2 b.2 (Digraph.mem_inNeighborSet_iff.mp (hA ▸ hw'))).trans
        hA_Vs.symm)) fun _ hs ↦ elimSel_canGraph (hs ▸ hw')
  have hv2 (b : {b : V // b ∉ V_s}) : P0'.visFun b.1 (fun w' ↦ mk yA yOut w'.1) =
      P0'.visFun b.1 (fun w' ↦ mk (bwdADft _ _) yOut w'.1) := congrArg (P0'.visFun b.1) <|
    funext fun ⟨w', hw'⟩ ↦ eq2 w' (fun e' he h1 ↦ b.2 ((Digraph.mem_inNeighborSet_iff.mp
      (he ▸ hw') : b.1 = e'.1.2) ▸ h1)) (fun A' hA h1 ↦ by
        have hm : b.1 ∈ A'.1 := Digraph.mem_inNeighborSet_iff.mp (hA ▸ hw')
        rw [h1, hA_Vs] at hm; exact b.2 hm) fun _ hs ↦ elimSel_canGraph (hs ▸ hw')
  have hs1 (e' : bwdEIn G V_s) : P0'.K (.sel (.inl e'.1)) (fun w' ↦ mk yA yOut w'.1) (P0'.zeroS _)
      = P0'.K (.sel (.inl e'.1)) (fun w' ↦ mk yA (bwdOutDft _ _) w'.1) (P0'.zeroS _) :=
    congrArg (fun pa ↦ P0'.K _ pa _) <| funext fun ⟨w', hw'⟩ ↦ eq1 w' (fun _ he ↦
      (Digraph.mem_inNeighborSet_iff.mp (he ▸ hw') : _ = e'.1) ▸ e'.2) (fun A' hA ↦
      (not_inNeighborSet_selInl_margInr e'.1 A' (hA ▸ hw')).elim) fun _ hs ↦
      elimSel_canGraph (hs ▸ hw')
  have hs2 (e' : bwdEOut G V_s) : P0'.K (.sel (.inl e'.1)) (fun w' ↦ mk yA yOut w'.1)
      (P0'.zeroS _) = P0'.K (.sel (.inl e'.1)) (fun w' ↦ mk (bwdADft _ _) yOut w'.1)
      (P0'.zeroS _) := congrArg (fun pa ↦ P0'.K _ pa _) <| funext fun ⟨w', hw'⟩ ↦ eq2 w' (fun _ he
      ↦ (Digraph.mem_inNeighborSet_iff.mp (he ▸ hw') : _ = e'.1) ▸ e'.2) (fun A' hA ↦
      (not_inNeighborSet_selInl_margInr e'.1 A' (hA ▸ hw')).elim) fun _ hs ↦
      elimSel_canGraph (hs ▸ hw')
  have hSelB (B' : (bwdG G V_s).SelFaceType) : P0'.K (.sel (.inr B')) (fun w' ↦ mk yA yOut w'.1)
      (P0'.zeroS _) = P0'.K (.sel (.inr B')) (fun w' ↦ mk (bwdADft _ _) (bwdOutDft _ _) w'.1)
      (P0'.zeroS _) := congrArg (fun pa ↦ P0'.K _ pa _) <| funext fun ⟨w', hw'⟩ ↦
    match w', hw' with
    | .vis _, _ => by dsimp only [mk, bwdMk]; rw [P0'.mkAssign_vis, P0'.mkAssign_vis]
    | .marg m, hw => (not_inNeighborSet_selInr_marg _ m hw).elim
    | .sel _, hw => elimSel_canGraph hw
  dsimp only [mk, bwdMk] at hv1 hv2 hs1 hs2 hSelB; simp_rw [hv1, hv2, hs1, hs2, hSelB]
  simp_rw [show bwdEM'Inv A_Vs P0' yA yOut (canInrM A_Vs) = yA.1 from dite_eq_left rfl,
    show ∀ e' : bwdEIn G V_s, bwdEM'Inv A_Vs P0' yA yOut (.inl e'.1) = yA.2 e' from
      fun e' ↦ dite_eq_left e'.2,
    show ∀ e' : bwdEOut G V_s, bwdEM'Inv A_Vs P0' yA yOut (.inl e'.1) = yOut.1 e' from
      fun e' ↦ dite_eq_right e'.2,
    show ∀ A' : bwdAOut A_Vs, bwdEM'Inv A_Vs P0' yA yOut (.inr A'.1) = yOut.2 A' from
      fun A' ↦ dite_eq_right A'.2]
  dsimp only [bwdBlockTerm, bwdTermOut]; ring

private lemma selectedToMarginal_bwd_helper (G : SmDG V) (hLift : G.IsLiftable) (V_s : Set V)
    (hVs_ne : V_s.Nonempty) (hVs_sel : V_s ∈ G.selSys.maximalFaces)
    (hPaSub : ∀ a ∈ V_s, G.parents a ⊆ V_s) (hMargCov : ∀ v ∈ V_s, {v} ∈ G.margSys)
    (hDisj : ∀ V_m ∈ G.margSys, (V_s ∩ V_m).Nonempty → V_m ⊆ V_s)
    (hLift' : (bwdG G V_s).IsLiftable) (α : V → Type v) [∀ a, Fintype (α a)]
    (P' : CausalParam ((bwdG G V_s).canDAG hLift').toCausalGraph α) (hsel' : 0 < smoSelProb P') :
    ∃ P : CausalParam (G.canDAG hLift).toCausalGraph α,
      0 < smoSelProb P ∧ smoDist P' = smoDist P := by classical
  let G' := bwdG G V_s; let P0' : CausalParam G'.canGraph α := P'
  obtain ⟨xV0, _, _⟩ := pos_of_smoSelProb_pos G' P' hsel'
  obtain ⟨hSpec, hOrd⟩ := addMarg_edges_iff G hMargCov
  have hM := addMargFace_margMax_mem_or_eq G hVs_ne hDisj
  let A_Vs : G'.MargFaceType := ⟨V_s, hM.1⟩
  let B_Vs : G'.SelFaceType := ⟨V_s, IndependenceSystem.mem_nonemptyMaxFaces_iff.mpr
    ⟨hVs_sel, hVs_ne⟩⟩
  let toSpec (e : G.SpecialEdgeType) : G'.SpecialEdgeType := ⟨e.1, (hSpec _ _).mp e.2⟩
  let ofSpec (e' : G'.SpecialEdgeType) : G.SpecialEdgeType := ⟨e'.1, (hSpec _ _).mpr e'.2⟩
  let covS (v : V) (hv : v ∈ V_s) :=
    G.margSys.exists_nonemptyMaxFaces_superset (hMargCov v hv) ⟨v, rfl⟩
  let cov0 (v : V) : G.MargFaceType := if hv : v ∈ V_s then
    ⟨(covS v hv).choose, (covS v hv).choose_spec.1⟩
    else ⟨(covS _ hVs_ne.some_mem).choose, (covS _ hVs_ne.some_mem).choose_spec.1⟩
  have hcov_mem v (hv : v ∈ V_s) : v ∈ (cov0 v).1 := by
    dsimp only [cov0]; rw [dite_eq_left hv]; exact (covS v hv).choose_spec.2 rfl
  have hcov_sub v (hv : v ∈ V_s) : (cov0 v).1 ⊆ V_s :=
    hDisj _ (nonemptyMaxFaces_spec (cov0 v).2).1 ⟨v, hv, hcov_mem v hv⟩
  let mapFace := addMargMapFace G hVs_ne hDisj
  have hmap_out (A : G.MargFaceType) (hn : ¬ A.1 ⊆ V_s) :
      (mapFace A).1 = A.1 ∧ mapFace A ≠ A_Vs :=
    ⟨(addMargMapFace_spec G hVs_ne hDisj A).1 hn, fun heq ↦
      hn (le_trans (addMargMapFace_spec G hVs_ne hDisj A).2 (congrArg Subtype.val heq).le)⟩
  let backFace (A' : bwdAOut A_Vs) : G.MargFaceType :=
    ⟨A'.1.1, (hM.2.1 A'.1.1 A'.1.2 fun h1 ↦ A'.2 (Subtype.ext h1)).1⟩
  have hback_not (A' : bwdAOut A_Vs) : ¬ (backFace A').1 ⊆ V_s := fun hsub ↦
    let ⟨v, hv⟩ := (nonemptyMaxFaces_spec A'.1.2).2.2
    Set.disjoint_left.mp (hM.2.1 A'.1.1 A'.1.2 fun h1 ↦ A'.2 (Subtype.ext h1)).2 (hsub hv) hv
  have hback_left A (hn : ¬ A.1 ⊆ V_s) : backFace ⟨mapFace A, (hmap_out A hn).2⟩ = A :=
    Subtype.ext ((addMargMapFace_spec G hVs_ne hDisj A).1 hn)
  have hback_right (A' : bwdAOut A_Vs) : mapFace (backFace A') = A'.1 :=
    Subtype.ext ((addMargMapFace_spec G hVs_ne hDisj (backFace A')).1 (hback_not A'))
  let αM : G.canGraph.M → Type (max u v)
    | .inl e => (e.1.2 ∉ V_s → P0'.αM (canInlM (toSpec e)))
    | .inr A => (∀ v : {v : V // v ∈ V_s ∧ cov0 v = A}, ULift.{u, v} (α v.1)) ×
        (¬ A.1 ⊆ V_s → P0'.αM (canInrM (mapFace A)))
  let αS : G.canGraph.S → Type (max u v)
    | .inl e => (e.1.2 ∉ V_s → P0'.αS (canInlS (toSpec e)))
    | .inr B => ULift.{max u v, 0} (Fin 2) × P0'.αS (canInrS B)
  let pullVis b (hb : b ∉ V_s) (pa : ∀ u : G.canGraph.graph.inNeighborSet (.vis b),
      causalSpaceFamily α αM αS u.1) : ∀ u' : G'.canGraph.graph.inNeighborSet (.vis b),
      P0'.vertexSpace u'.1
    | ⟨.vis a, hw'⟩ => pa ⟨.vis a, Digraph.mem_inNeighborSet_iff.mpr ((hOrd a b).mpr hw')⟩
    | ⟨.marg (.inl e'), hw'⟩ => pa ⟨.marg (canInlM (ofSpec e')), hw'⟩
        ((Digraph.mem_inNeighborSet_iff.mp hw' : b = e'.1.2) ▸ hb)
    | ⟨.marg (.inr A'), hw'⟩ => if hAne : A' = A_Vs then
          False.elim (hb (by rw [hAne] at hw'; exact hw'))
        else cast (congrArg (fun z ↦ P0'.αM (canInrM z)) (hback_right ⟨A', hAne⟩))
          ((pa ⟨.marg (canInrM (backFace ⟨A', hAne⟩)), hw'⟩).2 (hback_not ⟨A', hAne⟩))
    | ⟨.sel _, hw'⟩ => elimSel_canGraph hw'
  let hMSel (e' : G.SpecialEdgeType) (x : αM (canInlM e')) : P0'.αM (canInlM (toSpec e')) :=
    if he : e'.1.2 ∉ V_s then x he else (P0'.instNonemptyαM _).some
  let visF b (pa : ∀ u : G.canGraph.graph.inNeighborSet (.vis b),
      causalSpaceFamily α αM αS u.1) : α b :=
    if hb : b ∈ V_s then ((pa ⟨.marg (.inr (cov0 b)), Digraph.mem_inNeighborSet_iff.mpr
      (hcov_mem b hb)⟩).1 ⟨b, hb, rfl⟩).down else P0'.visFun b (pullVis b hb pa)
  let margK : ∀ m : G.canGraph.M, (∀ u : G.canGraph.graph.inNeighborSet (.marg m),
      causalSpaceFamily α αM αS u.1) → αM m → ℝ
    | .inl e, _, x => if he : e.1.2 ∉ V_s then P0'.K (.marg (.inl (toSpec e)))
        (emptyMargPa_canGraph _) (x he) else 1
    | .inr A, _, x => (∏ v : {v : V // v ∈ V_s ∧ cov0 v = A}, unifDist (ULift.{u, v} (α v.1))
        (x.1 v)) * (if hA : ¬ A.1 ⊆ V_s then P0'.K (.marg (.inr (mapFace A)))
          (emptyMargPa_canGraph _) (x.2 hA) else 1)
  let selK : ∀ s : G.canGraph.S, (∀ u : G.canGraph.graph.inNeighborSet (.sel s),
      causalSpaceFamily α αM αS u.1) → αS s → ℝ
    | .inl e, pa, y => if he : e.1.2 ∉ V_s then P0'.K (.sel (.inl (toSpec e)))
        (pullSelInlSpec toSpec (fun _ ↦ rfl) hMSel e pa) (y he) else 1
    | .inr B, pa, y => if hB : B = (B_Vs : G.SelFaceType) then bernoulliULift (bwdBlockA A_Vs B_Vs
        P0' fun a ↦ if ha : a ∈ V_s then (pa ⟨.vis a, Digraph.mem_inNeighborSet_iff.mpr
          (show a ∈ B.1 from hB ▸ ha)⟩).down else xV0 a) y.1 * indEq y.2 (P0'.zeroS _)
      else indEq y.1.down 0 * P0'.K (.sel (.inr B)) (pullSelInr (G₁ := G') (G₂ := G) rfl B pa) y.2
  let P : CausalParam G.canGraph α := @CausalParam.ofKernels V G.canGraph α _ αM
    (fun | .inl _ => inferInstance | .inr _ => @instFintypeProd _ _ Pi.instFintype inferInstance)
    (fun | .inl _ => ⟨fun _ ↦ (P0'.instNonemptyαM _).some⟩
         | .inr _ => ⟨⟨fun v ↦ .up (xV0 v.1), fun _ ↦ (P0'.instNonemptyαM _).some⟩⟩)
    αS (fun | .inl _ => inferInstance
            | .inr B => @instFintypeProd _ _ inferInstance (P0'.instFintypeαS (canInrS B)))
    (fun | .inl _ => fun _ ↦ P0'.zeroS _ | .inr B => (.up 0, P0'.zeroS (.inr B))) visF margK selK
    (fun | .inl _, _ => isProbDist_dite_prop fun _ ↦ P0'.isCPT _ _
         | .inr A, _ => @isProbDist_prod _ _ Pi.instFintype inferInstance _ _
             (@isProbDist_pi_prod _ _ _ _ Pi.instFintype _ fun (w : {v : V // v ∈ V_s ∧
               cov0 v = A}) ↦ @isProbDist_unifDist _ _ ⟨ULift.up (xV0 w.1)⟩)
             (@isProbDist_dite_prop (¬ A.1 ⊆ V_s) _ _ (P0'.instFintypeαM _) inferInstance
               _ fun _ ↦ P0'.isCPT _ _))
    (fun | .inl _, _ => isProbDist_dite_prop fun _ ↦ P0'.isCPT _ _
         | .inr _, _ => by dsimp only [selK]; split_ifs
                           · exact @isProbDist_prod _ _ inferInstance (P0'.instFintypeαS _) _ _
                               (isProbDist_bernoulliULift (bwdBlockA_bounds A_Vs B_Vs P0' _).1
                                 (bwdBlockA_bounds A_Vs B_Vs P0' _).2)
                               (@isProbDist_indEq _ (P0'.instFintypeαS _) _)
                           · exact @isProbDist_prod _ _ inferInstance (P0'.instFintypeαS _) _ _
                               ((isProbDist_indEq (0 : Fin 2)).comp_equiv Equiv.ulift)
                               (P0'.isCPT _ _))
  let V_in := {v : V // v ∈ V_s}; let T_in := ∀ v : V_in, ULift.{u, v} (α v.1)
  let eMInv (yIn : T_in) (yOut : bwdYOut A_Vs P0') : ∀ m : G.canGraph.M, P.αM m
    | .inl e => fun he ↦ yOut.1 ⟨toSpec e, he⟩
    | .inr A => (fun v ↦ yIn ⟨v.1, v.2.1⟩, fun hA ↦ yOut.2 ⟨mapFace A, (hmap_out A hA).2⟩)
  let eM : (∀ m : G.canGraph.M, P.αM m) ≃ T_in × bwdYOut A_Vs P0' :=
    { toFun := fun x ↦ (fun v ↦ (x (canInrM (cov0 v.1))).1 ⟨v.1, v.2, rfl⟩,
        (fun e' ↦ x (canInlM (ofSpec e'.1)) e'.2, fun A' ↦ cast (congrArg
          (fun z ↦ P0'.αM (canInrM z)) (hback_right A'))
          ((x (canInrM (backFace A'))).2 (hback_not A'))))
      invFun := fun y ↦ eMInv y.1 y.2
      left_inv := fun x ↦ funext fun m ↦ match m with
        | .inl _ => rfl
        | .inr A => Prod.ext (funext fun ⟨_, _, hc⟩ ↦ by cases hc; rfl) (funext fun hA ↦
            (by intro A₁ h1 ht h; cases h; rfl : ∀ A₁ (h1 : ¬ A₁.1 ⊆ V_s) (ht : P0'.αM (canInrM
              (mapFace A₁)) = P0'.αM (canInrM (mapFace A))), A₁ = A → cast ht
              ((x (canInrM A₁)).2 h1) = (x (canInrM A)).2 hA) _ _ _ (hback_left A hA))
      right_inv := fun y ↦ Prod.ext rfl (Prod.ext rfl (funext fun A' ↦
        cast_sub_app y.2.2 (Subtype.ext (hback_right A')))) }
  let eM' : (∀ m' : G'.canGraph.M, P0'.αM m') ≃ bwdYA A_Vs P0' × bwdYOut A_Vs P0' :=
    { toFun := fun y ↦ ((y (.inr A_Vs), fun e' ↦ y (.inl e'.1)),
        (fun e' ↦ y (.inl e'.1), fun A' ↦ y (.inr A'.1)))
      invFun := fun y ↦ bwdEM'Inv A_Vs P0' y.1 y.2
      left_inv := fun _ ↦ funext fun m' ↦ match m' with
        | .inl _ => by dsimp [bwdEM'Inv]; split_ifs <;> rfl
        | .inr _ => by dsimp only [bwdEM'Inv]; split_ifs with h <;> [cases h; skip] <;> simp
      right_inv := fun _ ↦ Prod.ext (Prod.ext (dite_eq_left rfl) (funext fun e' ↦ dite_eq_left
        e'.2)) (Prod.ext (funext fun e' ↦ dite_eq_right e'.2)
          (funext fun A' ↦ dite_eq_right A'.2)) }
  let eEOut : {e : G.SpecialEdgeType // e.1.2 ∉ V_s} ≃ bwdEOut G V_s :=
    ⟨fun e ↦ ⟨toSpec e.1, e.2⟩, fun e' ↦ ⟨ofSpec e'.1, e'.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hFactor xV yIn yOut :
      bayesianJointDist G.canGraph.graph P.K (P.mkAssign xV (eMInv yIn yOut) P.zeroS) =
        ((∏ v : V_in, unifDist (ULift.{u, v} (α v.1)) (yIn v)) *
          (∏ v : V_in, indEq (xV v.1) (yIn v).down)) *
        (bwdBlockA A_Vs B_Vs P0' xV * bwdTermOut A_Vs B_Vs P0' xV yOut) := by
    let mk := P.mkAssign xV (eMInv yIn yOut) P.zeroS; let mk' := bwdMk A_Vs P0' xV
    have hKm m pa x : P.K (.marg m) pa x = margK m pa x := CausalParam.ofKernelsK_marg ..
    have hKs s pa y : P.K (.sel s) pa y = selK s pa y := CausalParam.ofKernelsK_sel ..
    rw [bayesianJointDist_canGraph G P xV (eMInv yIn yOut)]
    have hV : (∏ b : V, indEq (xV b) (P.visFun b fun w ↦ mk w.1)) =
        (∏ v : V_in, indEq (xV v.1) (yIn v).down) * ∏ b : {b : V // b ∉ V_s},
          indEq (xV b.1) (P0'.visFun b.1 fun w' ↦ mk' (bwdADft A_Vs P0') yOut w'.1) := by
      rw [prod_split_pred (· ∈ V_s)]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun b _ ↦ congrArg (indEq _) ?_)
        (Finset.prod_congr rfl fun b _ ↦ congrArg (indEq _) ?_)
      · rw [ofKernels_visFun]; dsimp only [visF]; rw [dite_eq_left b.2]
        exact congrArg (fun x : P.αM (.inr (cov0 b.1)) ↦ (x.1 ⟨b.1, b.2, rfl⟩).down)
          (P.mkAssign_marg xV _ P.zeroS (.inr (cov0 b.1)))
      · rw [ofKernels_visFun]; dsimp only [visF]; rw [dite_eq_right b.2]
        refine congrArg (P0'.visFun b.1) (funext fun ⟨w', hw'⟩ ↦ ?_)
        rcases w' with a | (e' | A') | _
        · dsimp only [pullVis, mk, mk', bwdMk]; rw [P.mkAssign_vis, P0'.mkAssign_vis]
        · have he : e'.1.2 ∉ V_s := fun h1 ↦ b.2 ((show b.1 = e'.1.2 from hw') ▸ h1)
          dsimp only [pullVis, mk, mk', bwdMk]
          change (P.mkAssign _ _ _ (.marg (.inl (ofSpec e')))) he = _
          rw [P.mkAssign_marg _ _ _ (.inl (ofSpec e')), P0'.mkAssign_marg _ _ _ (.inl e')]
          exact (dite_eq_right he).symm
        · dsimp only [pullVis]; split_ifs with hAne
          · exact False.elim (b.2 (by rw [hAne] at hw'; exact hw'))
          · change cast _ ((mk (.marg (canInrM (backFace ⟨A', hAne⟩)))).2 _) =
              mk' (bwdADft A_Vs P0') yOut (.marg (canInrM A'))
            dsimp only [mk, mk', bwdMk]; rw [P.mkAssign_marg _ _ _ (canInrM _),
              P0'.mkAssign_marg _ _ _ (canInrM A')]; dsimp only [eMInv, bwdEM'Inv]
            rw [dite_eq_right hAne]
            exact cast_sub_app (α := bwdAOut A_Vs) yOut.2 (Subtype.ext
              (a1 := ⟨mapFace (backFace ⟨A', hAne⟩), (hmap_out _ (hback_not ⟨A', hAne⟩)).2⟩)
              (a2 := ⟨A', hAne⟩) (hback_right ⟨A', hAne⟩))
        · exact elimSel_canGraph hw'
    have hME : (∏ e : G.SpecialEdgeType, P.K (.marg (canInlM e)) (emptyMargPa_canGraph _)
          (eMInv yIn yOut (canInlM e))) = ∏ e' : bwdEOut G V_s, P0'.K (.marg (canInlM e'.1))
          (emptyMargPa_canGraph _) (yOut.1 e') := by
      rw [prod_split_pred (fun e : G.SpecialEdgeType ↦ e.1.2 ∈ V_s), Finset.prod_eq_one
        (fun e _ ↦ by rw [hKm]; exact dite_eq_right (not_not.mpr e.2)), one_mul]
      exact Fintype.prod_equiv eEOut _ _ fun e ↦ by rw [hKm]; exact dite_eq_left e.2
    have hMA : (∏ A : G.MargFaceType, P.K (.marg (canInrM A)) (emptyMargPa_canGraph _)
          (eMInv yIn yOut (canInrM A))) = (∏ v : V_in, unifDist (ULift.{u, v} (α v.1)) (yIn v)) *
          ∏ A' : bwdAOut A_Vs, P0'.K (.marg (canInrM A'.1)) (emptyMargPa_canGraph _) (yOut.2 A')
        := by
      rw [prod_split_pred (fun A : G.MargFaceType ↦ A.1 ⊆ V_s)]; refine congrArg₂ (· * ·) ?_ ?_
      · let eqvV : (Σ A : {A : G.MargFaceType // A.1 ⊆ V_s}, {v : V // v ∈ V_s ∧ cov0 v = A.1})
            ≃ V_in := ⟨fun p ↦ ⟨p.2.1, p.2.2.1⟩, fun v ↦ ⟨⟨cov0 v.1, hcov_sub v.1 v.2⟩,
          ⟨v.1, v.2, rfl⟩⟩, fun p ↦ by rcases p with ⟨⟨_, _⟩, ⟨_, _, hc⟩⟩; cases hc; rfl,
          fun _ ↦ rfl⟩
        rw [← (Fintype.prod_sigma _).symm.trans (Fintype.prod_equiv eqvV _ _ fun _ ↦ rfl)]
        exact Finset.prod_congr rfl fun A _ ↦ by
          rw [hKm]; dsimp only [margK, eMInv]; rw [dite_eq_right (not_not.mpr A.2), mul_one]; rfl
      · refine Fintype.prod_equiv ⟨fun A ↦ ⟨mapFace A.1, (hmap_out A.1 A.2).2⟩,
          fun A' ↦ ⟨backFace A', hback_not A'⟩, fun A ↦ Subtype.ext (hback_left A.1 A.2),
          fun A' ↦ Subtype.ext (hback_right A')⟩ _ _ fun A ↦ by
          rw [hKm]; dsimp only [margK, eMInv]; rw [dite_eq_left A.2]
          have _ : IsEmpty {v : V // v ∈ V_s ∧ cov0 v = A.1} :=
            ⟨fun v ↦ A.2 (v.2.2 ▸ hcov_sub v.1 v.2.1)⟩
          rw [Fintype.prod_empty, one_mul]; rfl
    have hSE : (∏ e : G.SpecialEdgeType, P.K (.sel (canInlS e)) (fun w ↦ mk w.1)
          (P.zeroS (canInlS e))) = ∏ e' : bwdEOut G V_s, P0'.K (.sel (canInlS e'.1))
          (fun w' ↦ mk' (bwdADft A_Vs P0') yOut w'.1) (P0'.zeroS (canInlS e'.1)) := by
      rw [prod_split_pred (fun e : G.SpecialEdgeType ↦ e.1.2 ∈ V_s), Finset.prod_eq_one
        (fun e _ ↦ by rw [hKs]; exact dite_eq_right (not_not.mpr e.2)), one_mul]
      refine Fintype.prod_equiv eEOut _ _ fun e ↦ ?_
      rw [hKs]; dsimp only [selK]; rw [dite_eq_left e.2]
      exact congrArg (fun pa ↦ P0'.K (.sel (canInlS _)) pa _)
        (pullSelInlSpec_mkAssign toSpec (fun _ ↦ rfl) P0' P hMSel e.1 xV _ _ _ _
          (by dsimp only [hMSel, eMInv, bwdEM'Inv]; rw [dite_eq_left e.2, dite_eq_right e.2]))
    have hSB : (∏ B : G.SelFaceType, P.K (.sel (canInrS B)) (fun w ↦ mk w.1)
          (P.zeroS (canInrS B))) = bwdBlockA A_Vs B_Vs P0' xV *
          ∏ B : {B : G'.SelFaceType // B ≠ B_Vs}, P0'.K (.sel (canInrS B.1))
            (fun w' ↦ mk' (bwdADft A_Vs P0') (bwdOutDft A_Vs P0') w'.1)
            (P0'.zeroS (canInrS B.1)) := by
      rw [Fintype.prod_eq_mul_prod_subtype_ne (fun B : G.SelFaceType ↦
        P.K (.sel (canInrS B)) (fun w ↦ mk w.1) (P.zeroS (canInrS B))) (B_Vs : G.SelFaceType)]
      refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun B _ ↦ by
        rw [hKs]; dsimp only [selK]; rw [dite_eq_right B.2]
        change indEq (0 : Fin 2) 0 * P0'.K (.sel (.inr B.1)) _ (P0'.zeroS _) = _
        rw [indEq_self, one_mul, pullSelInr_mkAssign (G₁ := G') (G₂ := G) rfl P0' P B.1 xV])
      rw [hKs]; dsimp only [selK]; split_ifs with hB <;> [skip; exact (hB rfl).elim]
      change bernoulliULift _ (ULift.up 0) * indEq (P0'.zeroS _) (P0'.zeroS _) = _
      rw [bernoulliULift_zero, indEq_self, mul_one]
      exact bwdBlockA_indep hPaSub A_Vs B_Vs rfl P0' fun a ha ↦ by
        rw [dite_eq_left ha]; exact congrArg ULift.down (P.mkAssign_vis _ _ _ _)
    rw [hV, hME, hMA, hSE, hSB]; dsimp only [bwdTermOut]; ring
  let c : ℝ := ∏ v : V_in, (Fintype.card (ULift.{u, v} (α v.1)) : ℝ)⁻¹
  have hc : 0 < c := let _ : ∀ a, Nonempty (α a) := fun a ↦ ⟨xV0 a⟩
    Finset.prod_pos fun _ _ ↦ inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hW xV : smoJointWeight P xV = c * smoJointWeight P0' xV := by
    have : ∀ m, Fintype (P.αM m) := P.instFintypeαM
    rw [smoJointWeight_def, smoJointWeight_def, tsum_fintype, tsum_fintype,
      sum_split_2 eM _ _ (hFactor xV), sum_split_2 eM' _ (fun yA yOut ↦
        bwdBlockTerm A_Vs B_Vs P0' xV yA * bwdTermOut A_Vs B_Vs P0' xV yOut)
      (bwd_factor_P' hVs_ne hDisj A_Vs rfl B_Vs P0' xV), Finset.mul_sum]
    refine Finset.sum_congr rfl fun yOut _ ↦ ?_
    rw [← Finset.sum_mul, sum_pi_unif_indEq_one]; dsimp only [bwdBlockA]; rw [Finset.sum_mul]
  have hDist := smoDist_eq_of_smoJointWeight_smul P P0' hc hW
  exact ⟨P, hDist.1.mpr hsel', hDist.2.symm⟩

end BwdSelToMarg

/-- Proposition 7.1 (`prop:selected-to-marginal`): adding a maximal selected face `V_s` satisfying
`pa_G(V_s) ⊆ V_s`, `{v} ∈ L` for all `v ∈ V_s`, and `V_s ∩ V_m ≠ ∅ → V_m ⊆ V_s` for all `V_m ∈ L`
to `G.margSys` preserves liftability and observational equivalence. -/
theorem obsEquiv_addMargFace_of_selectedToMarginal {V : Type u} [Fintype V] (G : SmDG V)
    (hLift : G.IsLiftable) (V_s : Set V) (hVs_sel : V_s ∈ G.selSys.maximalFaces)
    (hPaSub : ∀ a ∈ V_s, G.parents a ⊆ V_s) (hMargCov : ∀ v ∈ V_s, {v} ∈ G.margSys)
    (hDisj : ∀ V_m ∈ G.margSys, (V_s ∩ V_m).Nonempty → V_m ⊆ V_s)
    (α : V → Type v) [∀ a, Fintype (α a)] :
    SmDG.ObsEquiv G (addMargFace G V_s) hLift
      (isLiftable_addMargFace_of_selectedToMarginal G hLift V_s hMargCov) α := by
  rcases V_s.eq_empty_or_nonempty with rfl | hVs_ne
  · have hEq : addMargFace G ∅ = G := SmDG.ext rfl (IndependenceSystem.ext (Set.ext fun A ↦ by
      change A ∈ IndependenceSystem.ofGenerator (insert ∅ G.margSys.faces) ↔ A ∈ G.margSys
      rw [IndependenceSystem.mem_ofGenerator_iff]
      refine ⟨?_, fun hA ↦ Or.inr ⟨A, Or.inr hA, Set.Subset.rfl⟩⟩
      rintro (rfl | ⟨C, rfl | hC, hAC⟩)
      exacts [G.margSys.empty_mem, (Set.subset_empty_iff.mp hAC) ▸ G.margSys.empty_mem,
        G.margSys.subset_mem hC hAC])) rfl
    exact (by intro G' h h1 h2; subst h; rw [SmDG.obsEquiv_iff, obsEquiv_iff] :
      ∀ (G' : SmDG V) (_ : G = G') h1 h2, SmDG.ObsEquiv G G' h1 h2 α) _ hEq.symm hLift _
  · have hLift' := isLiftable_addMargFace_of_selectedToMarginal G hLift V_s hMargCov
    rw [SmDG.obsEquiv_iff, obsEquiv_iff]
    exact Set.Subset.antisymm (obsDominates_iff.mp (obsDominates_of_forall_param
      (selectedToMarginal_fwd_helper G hLift V_s hVs_ne hMargCov hDisj hLift' α)))
      (obsDominates_iff.mp (obsDominates_of_forall_param (selectedToMarginal_bwd_helper G hLift
        V_s hVs_ne hVs_sel hPaSub hMargCov hDisj hLift' α)))

end Papers.arxiv_2509_20433
