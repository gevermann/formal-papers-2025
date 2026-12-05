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
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum

/-!
# Observe-Or-Do Separation and Positive-Selection Indistinguishability

This module formalizes the Observe-Or-Do distinguishability analysis of Appendix D
(`supp_arXiv.tex`, Section `app_obs_or_do`) of `arXiv:2509.20433` under standard Lean axioms:

- Unrestricted Observe-Or-Do separation (`smiObsOrDoModel_figObsOrDo1_ne_figObsOrDo2`): on binary
  visible state space `Fin 2`, `figObsOrDo1` admits a parameterization whose passive selection
  event has probability `0` while every full intervention on `V` has positive selection
  probability, separating `smiObsOrDoModel figObsOrDo1` from `smiObsOrDoModel figObsOrDo2`.
- Sharp positive-passive-selection Observe-Or-Do indistinguishability
  (`smiObsOrDoPosModel_figObsOrDo1_eq_figObsOrDo2`): over every finite state-space family `α`,
  restricting to parameterizations with positive passive selection probability (`0 < smoSelProb P`)
  makes `figObsOrDo1` and `figObsOrDo2` generate identical Observe-Or-Do models.

## Main declarations

- `Papers.«arxiv-2509.20433».smiObsOrDoModel_figObsOrDo1_ne_figObsOrDo2`
- `Papers.«arxiv-2509.20433».smiObsOrDoPosModel_figObsOrDo1_eq_figObsOrDo2`

## Source correspondence

- `arXiv:2509.20433`, `supp_arXiv.tex`, Section `app_obs_or_do`: Figures `fig_obs_or_do1` and
  `fig_obs_or_do2`, and Proposition 11 (`prop_app_figs`).

## Formalization notes

- Proposition 11 (`prop_app_figs`, `supp_arXiv.tex:1041-1081`): the proof divides by the passive
  selection probability `P(s = 0) = ∑_v w(v)` (`supp_arXiv.tex:1076`), which can vanish when `m → s`
  is present (`figObsOrDo1`). Under unrestricted parameterizations, `figObsOrDo1` and `figObsOrDo2`
  have distinct Observe-Or-Do models (`smiObsOrDoModel_figObsOrDo1_ne_figObsOrDo2`); under the
  positive-passive-selection condition `0 < smoSelProb P`, their Observe-Or-Do models coincide over
  every finite state-space family (`smiObsOrDoPosModel_figObsOrDo1_eq_figObsOrDo2`).
-/

public section

namespace Papers.arxiv_2509_20433

open ProbabilityTheory

universe u v

/-! ### Unit-vertex weight factorizations and Observe-Or-Do scaling invariance -/

private lemma prod_causalVertex_unit {M S : Type} [Fintype M] [Fintype S] [Unique M] [Unique S]
    (f : CausalVertex Unit M S → ℝ) :
    (∏ w : CausalVertex Unit M S, f w) =
      f (.vis ()) * (f (.marg default) * f (.sel default)) := by
  let g : Unit ⊕ M ⊕ S → ℝ :=
    Sum.elim (fun v ↦ f (.vis v)) (Sum.elim (fun m ↦ f (.marg m)) (fun s ↦ f (.sel s)))
  have hfg : ∀ w, f w = g (causalVertexEquivSum Unit M S w) := by rintro (_ | _ | _) <;> simp [g]
  simp_rw [hfg]
  rw [(causalVertexEquivSum Unit M S).prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp [g, Finset.univ_unique]

private lemma smoJointWeight_unit {G : CausalGraph Unit} [Unique G.M] [Unique G.S]
    {α : Unit → Type v} [∀ a, Fintype (α a)] (P : CausalParam G α) (xV : ∀ a, α a) :
    smoJointWeight P xV = ∑ m : P.αM default,
      P.K (.vis ()) (fun u ↦ P.mkAssign xV ((Equiv.piUnique P.αM).symm m) P.zeroS u.1)
        (ULift.up (xV ())) *
      (P.K (.marg default) (fun u ↦ P.mkAssign xV ((Equiv.piUnique P.αM).symm m) P.zeroS u.1) m *
        P.K (.sel default) (fun u ↦ P.mkAssign xV ((Equiv.piUnique P.αM).symm m) P.zeroS u.1)
          (P.zeroS default)) := by
  classical
  rw [smoJointWeight_def, tsum_fintype, ← (Equiv.piUnique P.αM).symm.sum_comp]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [bayesianJointDist_apply, prod_causalVertex_unit]
  simp only [CausalParam.mkAssign_vis, CausalParam.mkAssign_marg, CausalParam.mkAssign_sel,
    Equiv.piUnique_symm_apply, uniqueElim_default]

private lemma smiObsOrDoJointWeight_unit_mem {G : CausalGraph Unit} [Unique G.M] [Unique G.S]
    {α : Unit → Type v} [∀ a, Fintype (α a)] (P : CausalParam G α)
    {Z : Set Unit} (hZ : () ∈ Z) (Q : (∀ a : Z, α a.1) → ℝ) (xV : ∀ a, α a) :
    smiObsOrDoJointWeight P Z Q xV = Q (fun a ↦ xV a.1) * ∑ m : P.αM default,
      P.K (.marg default) (fun u ↦ P.mkAssign xV ((Equiv.piUnique P.αM).symm m) P.zeroS u.1) m *
      P.K (.sel default) (fun u ↦ P.mkAssign xV ((Equiv.piUnique P.αM).symm m) P.zeroS u.1)
        (P.zeroS default) := by
  classical
  rw [smiObsOrDoJointWeight_def, tsum_fintype, ← (Equiv.piUnique P.αM).symm.sum_comp]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [prod_causalVertex_unit]; simp [hZ]

private lemma smiObsOrDoJointWeight_unit_notMem {G : CausalGraph Unit} [Unique G.M] [Unique G.S]
    {α : Unit → Type v} [∀ a, Fintype (α a)] (P : CausalParam G α)
    {Z : Set Unit} (hZ : () ∉ Z) (Q : (∀ a : Z, α a.1) → ℝ) (xV : ∀ a, α a) :
    smiObsOrDoJointWeight P Z Q xV = Q (fun a ↦ xV a.1) * smoJointWeight P xV := by
  classical
  rw [smiObsOrDoJointWeight_def, tsum_fintype, ← (Equiv.piUnique P.αM).symm.sum_comp,
    smoJointWeight_unit]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [prod_causalVertex_unit]; simp [hZ]

private lemma smiObsOrDoPairs_eq_of_smul {V : Type u} [Fintype V] {G₁ G₂ : CausalGraph V}
    {α : V → Type v} [∀ a, Fintype (α a)] (P₁ : CausalParam G₁ α) (P₂ : CausalParam G₂ α)
    (h : ∀ (Z : Set V) (Q : (∀ a : Z, α a.1) → ℝ), IsProbMass Q →
      ∃ c : ℝ, 0 < c ∧ ∀ xV,
        smiObsOrDoJointWeight P₁ Z Q xV = c * smiObsOrDoJointWeight P₂ Z Q xV) :
    smiObsOrDoPairs P₁ = smiObsOrDoPairs P₂ := by
  classical
  have sub : ∀ {H₁ H₂ : CausalGraph V} (Q₁ : CausalParam H₁ α) (Q₂ : CausalParam H₂ α),
      (∀ (Z : Set V) (Q : (∀ a : Z, α a.1) → ℝ), IsProbMass Q →
        ∃ c : ℝ, 0 < c ∧ ∀ xV,
          smiObsOrDoJointWeight Q₁ Z Q xV = c * smiObsOrDoJointWeight Q₂ Z Q xV) →
      smiObsOrDoPairs Q₁ ⊆ smiObsOrDoPairs Q₂ := by
    intro H₁ H₂ Q₁ Q₂ hQ pair hpair
    rw [mem_smiObsOrDoPairs_iff] at hpair ⊢
    rcases hpair with ⟨hpm, hpos, hdist⟩
    obtain ⟨c, hc, hwt⟩ := hQ pair.Z pair.Q hpm
    have hsel : smiObsOrDoSelProb Q₁ pair.Z pair.Q = c * smiObsOrDoSelProb Q₂ pair.Z pair.Q := by
      simp only [smiObsOrDoSelProb_def, tsum_fintype, hwt, ← Finset.mul_sum]
    refine ⟨hpm, (mul_pos_iff_of_pos_left hc).mp (hsel ▸ hpos), hdist.trans (funext fun xV ↦ ?_)⟩
    rw [smiObsOrDoDist_def, smiObsOrDoDist_def, hwt xV, hsel, mul_div_mul_left _ _ hc.ne']
  refine Set.Subset.antisymm (sub P₁ P₂ h) (sub P₂ P₁ fun Z Q hQ ↦ ?_)
  obtain ⟨c, hc, hwt⟩ := h Z Q hQ
  exact ⟨c⁻¹, inv_pos.mpr hc, fun xV ↦ by rw [hwt xV, inv_mul_cancel_left₀ hc.ne']⟩

/-! ### Proposition 11: Separation on unrestricted models and equality on positive models -/

/-- On binary visible state space `Fin 2`, the unrestricted Observe-Or-Do models of `figObsOrDo1`
and `figObsOrDo2` are distinct (`smiObsOrDoModel figObsOrDo1 ≠ smiObsOrDoModel figObsOrDo2`). -/
theorem smiObsOrDoModel_figObsOrDo1_ne_figObsOrDo2 :
    smiObsOrDoModel figObsOrDo1 (fun _ ↦ Fin 2) ≠
      smiObsOrDoModel figObsOrDo2 (fun _ ↦ Fin 2) := by
  classical
  intro hEq
  let m1 : figObsOrDo1.M := default
  let P : CausalParam figObsOrDo1.toCausalGraph (fun _ ↦ Fin 2) :=
    CausalParam.ofKernels (fun _ ↦ Fin 2) (fun _ ↦ ULift.{0} (Fin 2)) (fun _ ↦ ULift.up 0)
      (fun _ pa ↦ pa ⟨.marg m1, trivial⟩) (fun _ _ ↦ unifDist (Fin 2))
      (fun _ pa ↦ bernoulliULift
        (if (pa ⟨.vis (), trivial⟩).down = pa ⟨.marg m1, trivial⟩ then 0 else 1))
      (fun _ _ ↦ isProbDist_unifDist (Fin 2))
      (fun _ _ ↦ by split_ifs <;> exact isProbDist_bernoulliULift (by norm_num) (by norm_num))
  have hSmoZero : ∀ xV : Unit → Fin 2, smoJointWeight P xV = 0 := fun xV ↦ by
    rw [smoJointWeight_unit P xV]; refine Finset.sum_eq_zero fun m _ ↦ ?_
    dsimp only [P, m1]
    simp only [CausalParam.ofKernelsK_vis, CausalParam.ofKernelsK_marg, CausalParam.ofKernelsK_sel,
      CausalParam.mkAssign_vis, CausalParam.mkAssign_marg, Equiv.piUnique_symm_apply,
      uniqueElim_default, bernoulliULift_zero, indEq_eq_ite]
    split_ifs <;> ring
  have hMemP : smiObsOrDoPairs P ∈ smiObsOrDoModel figObsOrDo2 (fun _ ↦ Fin 2) :=
    hEq ▸ mem_smiObsOrDoModel_iff.mpr ⟨P, rfl⟩
  obtain ⟨P', hPairs⟩ := mem_smiObsOrDoModel_iff.mp hMemP
  let m2 : figObsOrDo2.M := default; let s2 : figObsOrDo2.S := default
  have hPosSel : ∀ b : Fin 2, 0 < P'.K (.sel s2) (fun u ↦ P'.mkAssign (fun _ ↦ b)
      ((Equiv.piUnique P'.αM).symm (Classical.arbitrary (P'.αM m2))) P'.zeroS u.1)
      (P'.zeroS s2) := fun b ↦ by
    let Qb : (∀ _ : (Set.univ : Set Unit), Fin 2) → ℝ := fun z ↦ indEq (z ⟨(), trivial⟩) b
    have hQb : IsProbMass Qb := by
      rw [isProbMass_iff, tsum_fintype]
      let eqv : (∀ _ : (Set.univ : Set Unit), Fin 2) ≃ Fin 2 :=
        { toFun := fun z ↦ z ⟨(), trivial⟩, invFun := fun x _ ↦ x,
          left_inv := fun z ↦ funext fun ⟨⟨⟩, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
      refine ⟨fun _ ↦ indEq_nonneg _ _, ?_⟩
      rw [← eqv.symm.sum_comp]; fin_cases b <;> simp [Qb, eqv, indEq_eq_ite]
    have hSelP : 0 < smiObsOrDoSelProb P Set.univ Qb := by
      rw [smiObsOrDoSelProb_def, tsum_fintype, ← (Equiv.funUnique Unit (Fin 2)).symm.sum_comp]
      have hpos_b : 0 < smiObsOrDoJointWeight P Set.univ Qb
          ((Equiv.funUnique Unit (Fin 2)).symm b) := by
        rw [smiObsOrDoJointWeight_unit_mem P trivial Qb]
        dsimp only [Qb, P, m1]
        simp only [Equiv.funUnique_symm_apply, uniqueElim_default,
          CausalParam.ofKernelsK_marg, CausalParam.ofKernelsK_sel, CausalParam.mkAssign_vis,
          CausalParam.mkAssign_marg, Equiv.piUnique_symm_apply, unifDist_apply,
          bernoulliULift_zero, Fintype.card_fin]
        fin_cases b <;> norm_num [Fin.sum_univ_two]
      refine lt_of_lt_of_le hpos_b (Finset.single_le_sum
        (f := fun y ↦ smiObsOrDoJointWeight P Set.univ Qb ((Equiv.funUnique Unit (Fin 2)).symm y))
        (fun y _ ↦ ?_) (Finset.mem_univ b))
      rw [smiObsOrDoJointWeight_unit_mem P trivial Qb]
      exact mul_nonneg (hQb.nonneg (fun a ↦ (Equiv.funUnique Unit (Fin 2)).symm y a.1))
        (Finset.sum_nonneg fun m _ ↦ mul_nonneg (P.isCPT.nonneg _ _ _) (P.isCPT.nonneg _ _ _))
    have hPairMem : (⟨Set.univ, Qb, smiObsOrDoDist P Set.univ Qb⟩ : ObsOrDoPair Unit _) ∈
        smiObsOrDoPairs P' := hPairs ▸ mem_smiObsOrDoPairs_iff.mpr ⟨hQb, hSelP, rfl⟩
    have hSelP' : 0 < ∑' xV, smiObsOrDoJointWeight P' Set.univ Qb xV :=
      smiObsOrDoSelProb_def P' Set.univ Qb ▸ (mem_smiObsOrDoPairs_iff.mp hPairMem).2.1
    rw [tsum_fintype] at hSelP'
    obtain ⟨xV, _, hxV⟩ := Finset.exists_ne_zero_of_sum_ne_zero hSelP'.ne'
    rw [smiObsOrDoJointWeight_unit_mem P' trivial Qb] at hxV
    have hxb : xV () = b := by by_contra hne; exact hxV (by simp [Qb, indEq_of_ne hne])
    have hxVeq : xV = fun _ ↦ b := funext fun ⟨⟩ ↦ hxb; subst hxVeq
    obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hxV)
    have hne0 := right_ne_zero_of_mul hm
    have hpaEq : (fun u : figObsOrDo2.graph.inNeighborSet (.sel s2) ↦
        P'.mkAssign (fun _ ↦ b) ((Equiv.piUnique P'.αM).symm m) P'.zeroS u.1) =
        (fun u : figObsOrDo2.graph.inNeighborSet (.sel s2) ↦ P'.mkAssign (fun _ ↦ b)
          ((Equiv.piUnique P'.αM).symm (Classical.arbitrary (P'.αM m2))) P'.zeroS u.1) := by
      funext ⟨u, hu⟩
      cases u <;> [simp only [CausalParam.mkAssign_vis]; exact hu.elim; exact hu.elim]
    rw [hpaEq] at hne0; exact lt_of_le_of_ne (P'.isCPT.nonneg _ _ _) hne0.symm
  let Q0 : (∀ _ : (∅ : Set Unit), Fin 2) → ℝ := fun _ ↦ 1
  have hQ0 : IsProbMass Q0 := by
    let _ : Unique (∀ _ : (∅ : Set Unit), Fin 2) :=
      ⟨⟨fun a ↦ a.2.elim⟩, fun f ↦ funext fun a ↦ a.2.elim⟩
    rw [isProbMass_iff, tsum_fintype]; simp [Q0, Finset.univ_unique]
  let paM2 : ∀ u : figObsOrDo2.graph.inNeighborSet (.marg m2), P'.vertexSpace u.1 :=
    fun ⟨u, hu⟩ ↦ by cases u <;> exact hu.elim
  obtain ⟨m₀, _, hm₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((P'.isCPT.sum_eq_one (.marg m2) paM2).trans_ne one_ne_zero)
  have hm₀ : 0 < P'.K (.marg m2) paM2 m₀ := lt_of_le_of_ne (P'.isCPT.nonneg _ _ _) hm₀_ne.symm
  let b₀ : Fin 2 := P'.visFun ()
    (fun u ↦ P'.mkAssign (fun _ ↦ 0) ((Equiv.piUnique P'.αM).symm m₀) P'.zeroS u.1)
  have hVisEq : P'.visFun ()
      (fun u ↦ P'.mkAssign (fun _ ↦ b₀) ((Equiv.piUnique P'.αM).symm m₀) P'.zeroS u.1) = b₀ := by
    congr 1; funext ⟨u, hu⟩; cases u <;>
      [exact hu.elim; simp only [CausalParam.mkAssign_marg]; exact hu.elim]
  have hSelP'0 : 0 < smiObsOrDoSelProb P' ∅ Q0 := by
    rw [smiObsOrDoSelProb_def, tsum_fintype]
    have hpos0 : 0 < smiObsOrDoJointWeight P' ∅ Q0 (fun _ ↦ b₀) := by
      rw [smiObsOrDoJointWeight_unit_notMem P' (Set.notMem_empty ()) Q0, smoJointWeight_unit P']
      dsimp only [Q0]; rw [one_mul]
      have hterm : 0 < P'.K (.vis ())
            (fun u ↦ P'.mkAssign (fun _ ↦ b₀) ((Equiv.piUnique P'.αM).symm m₀) P'.zeroS u.1)
            (ULift.up b₀) *
          (P'.K (.marg m2)
              (fun u ↦ P'.mkAssign (fun _ ↦ b₀) ((Equiv.piUnique P'.αM).symm m₀) P'.zeroS u.1) m₀ *
            P'.K (.sel s2)
              (fun u ↦ P'.mkAssign (fun _ ↦ b₀) ((Equiv.piUnique P'.αM).symm m₀) P'.zeroS u.1)
              (P'.zeroS s2)) := by
        rw [P'.K_vis_apply, hVisEq]; simp only [indEq_self, one_mul]
        have hpaM : (fun u : figObsOrDo2.graph.inNeighborSet (.marg m2) ↦
            P'.mkAssign (fun _ ↦ b₀) ((Equiv.piUnique P'.αM).symm m₀) P'.zeroS u.1) = paM2 := by
          funext ⟨u, hu⟩; cases u <;> exact hu.elim
        have hpaS : (fun u : figObsOrDo2.graph.inNeighborSet (.sel s2) ↦
            P'.mkAssign (fun _ ↦ b₀) ((Equiv.piUnique P'.αM).symm m₀) P'.zeroS u.1) =
            (fun u : figObsOrDo2.graph.inNeighborSet (.sel s2) ↦ P'.mkAssign (fun _ ↦ b₀)
              ((Equiv.piUnique P'.αM).symm (Classical.arbitrary (P'.αM m2))) P'.zeroS u.1) := by
          funext ⟨u, hu⟩; cases u <;>
            [simp only [CausalParam.mkAssign_vis]; exact hu.elim; exact hu.elim]
        rw [hpaM, hpaS]; exact mul_pos hm₀ (hPosSel b₀)
      exact lt_of_lt_of_le hterm (Finset.single_le_sum
        (f := fun m ↦ P'.K (.vis ())
            (fun u ↦ P'.mkAssign (fun _ ↦ b₀) ((Equiv.piUnique P'.αM).symm m) P'.zeroS u.1)
            (ULift.up b₀) *
          (P'.K (.marg m2)
              (fun u ↦ P'.mkAssign (fun _ ↦ b₀) ((Equiv.piUnique P'.αM).symm m) P'.zeroS u.1) m *
            P'.K (.sel s2)
              (fun u ↦ P'.mkAssign (fun _ ↦ b₀) ((Equiv.piUnique P'.αM).symm m) P'.zeroS u.1)
              (P'.zeroS s2)))
        (fun m _ ↦ mul_nonneg (P'.isCPT.nonneg _ _ _)
          (mul_nonneg (P'.isCPT.nonneg _ _ _) (P'.isCPT.nonneg _ _ _))) (Finset.mem_univ m₀))
    exact lt_of_lt_of_le hpos0 (Finset.single_le_sum (fun xV _ ↦ by
      rw [smiObsOrDoJointWeight_unit_notMem P' (Set.notMem_empty ()) Q0]
      exact mul_nonneg zero_le_one (smoJointWeight_nonneg P' xV)) (Finset.mem_univ _))
  have hInP : (⟨∅, Q0, smiObsOrDoDist P' ∅ Q0⟩ : ObsOrDoPair Unit _) ∈ smiObsOrDoPairs P :=
    hPairs.symm ▸ mem_smiObsOrDoPairs_iff.mpr ⟨hQ0, hSelP'0, rfl⟩
  have hPosP0 : 0 < ∑' xV, smiObsOrDoJointWeight P ∅ Q0 xV :=
    smiObsOrDoSelProb_def P ∅ Q0 ▸ (mem_smiObsOrDoPairs_iff.mp hInP).2.1
  rw [tsum_fintype] at hPosP0
  exact hPosP0.ne' (Finset.sum_eq_zero fun xV _ ↦ by
    rw [smiObsOrDoJointWeight_unit_notMem P (Set.notMem_empty ()) Q0, hSmoZero xV, mul_zero])

/-- Over every finite state-space family `α`, `figObsOrDo1` and `figObsOrDo2` generate the exact
same positive-selection Observe-Or-Do model `smiObsOrDoPosModel`. -/
theorem smiObsOrDoPosModel_figObsOrDo1_eq_figObsOrDo2 (α : Unit → Type v) [∀ a, Fintype (α a)] :
    smiObsOrDoPosModel figObsOrDo1 α = smiObsOrDoPosModel figObsOrDo2 α := by
  classical
  let m1 : figObsOrDo1.M := default; let s1 : figObsOrDo1.S := default
  let m2 : figObsOrDo2.M := default
  refine Set.Subset.antisymm ?_ ?_
  · intro Pstar hPstar
    obtain ⟨P, hsel, rfl⟩ := mem_smiObsOrDoPosModel_iff.mp hPstar
    rw [mem_smiObsOrDoPosModel_iff]
    have hselSum : smoSelProb P = ∑ y : α (), smoJointWeight P (fun _ ↦ y) := by
      rw [smoSelProb_def, tsum_fintype, ← (Equiv.funUnique Unit (α ())).symm.sum_comp]; rfl
    obtain ⟨y₀, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hselSum ▸ hsel.ne')
    let _ : Nonempty (α ()) := ⟨y₀⟩
    let paM0 : ∀ u : figObsOrDo1.graph.inNeighborSet (.marg m1), P.vertexSpace u.1 :=
      fun ⟨u, hu⟩ ↦ by cases u <;> exact hu.elim
    let r : α () → ℝ := fun y ↦ ∑ m : P.αM m1, P.K (.marg m1) paM0 m *
      P.K (.sel s1) (fun u ↦ P.mkAssign (fun _ ↦ y) ((Equiv.piUnique P.αM).symm m) P.zeroS u.1)
        (P.zeroS s1)
    let w : α () → ℝ := fun y ↦ smoJointWeight P (fun _ ↦ y)
    have hr0 : ∀ y, 0 ≤ r y := fun y ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (P.isCPT.nonneg _ _ _) (P.isCPT.nonneg _ _ _)
    have hr1 : ∀ y, r y ≤ 1 := fun y ↦
      le_trans (Finset.sum_le_sum fun m _ ↦ mul_le_of_le_one_right (P.isCPT.nonneg _ _ _)
        (le_trans (Finset.single_le_sum (fun s _ ↦ P.isCPT.nonneg _ _ s)
          (Finset.mem_univ (P.zeroS s1))) (P.isCPT.sum_eq_one (.sel s1) _).le))
        (P.isCPT.sum_eq_one (.marg m1) paM0).le
    have hwr : ∀ y, w y ≤ r y := fun y ↦ by
      dsimp only [w, r]; rw [smoJointWeight_unit P]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have hpaM : (fun u : figObsOrDo1.graph.inNeighborSet (.marg m1) ↦
          P.mkAssign (fun _ ↦ y) ((Equiv.piUnique P.αM).symm m) P.zeroS u.1) = paM0 := by
        funext ⟨u, hu⟩; cases u <;> exact hu.elim
      rw [hpaM]
      have hle1 : P.K (.vis ())
          (fun u ↦ P.mkAssign (fun _ ↦ y) ((Equiv.piUnique P.αM).symm m) P.zeroS u.1)
          (ULift.up y) ≤ 1 := by rw [P.K_vis_apply, indEq_eq_ite]; split_ifs <;> norm_num
      exact mul_le_of_le_one_left (mul_nonneg (P.isCPT.nonneg _ _ _) (P.isCPT.nonneg _ _ _)) hle1
    let wt : α () → ℝ := fun y ↦ if r y = 0 then 0 else w y / r y
    have hwt0 : ∀ y, 0 ≤ wt y := fun y ↦ by
      dsimp only [wt]; split_ifs; · exact le_rfl
      · exact div_nonneg (smoJointWeight_nonneg P _) (hr0 y)
    have hwt_mul : ∀ y, wt y * r y = w y := fun y ↦ by
      dsimp only [wt]; split_ifs with hr
      · rw [zero_mul]; exact (le_antisymm (hr ▸ hwr y) (smoJointWeight_nonneg P _)).symm
      · exact div_mul_cancel₀ (w y) hr
    let c : ℝ := ∑ y : α (), wt y
    have hc : 0 < c := lt_of_lt_of_le hsel <| by
      rw [hselSum]; refine Finset.sum_le_sum fun y _ ↦ ?_
      change w y ≤ wt y; rw [← hwt_mul y]; exact mul_le_of_le_one_right (hwt0 y) (hr1 y)
    let P' : CausalParam figObsOrDo2.toCausalGraph α :=
      CausalParam.ofKernels (fun _ ↦ ULift.{0} (α ())) (fun _ ↦ ULift.{v} (Fin 2))
        (fun _ ↦ ULift.up 0) (fun a pa ↦ match a with | () => (pa ⟨.marg m2, trivial⟩).down)
        (fun _ _ ym ↦ wt ym.down / c) (fun _ pa ↦ bernoulliULift (r (pa ⟨.vis (), trivial⟩).down))
        (fun _ _ ↦ isProbDist_iff.mpr ⟨fun ym ↦ div_nonneg (hwt0 ym.down) hc.le, by
          rw [← Equiv.ulift.symm.sum_comp, ← Finset.sum_div]; exact div_self hc.ne'⟩)
        (fun _ _ ↦ isProbDist_bernoulliULift (hr0 _) (hr1 _))
    have hSmoEq : ∀ xV : ∀ a, α a, smoJointWeight P' xV = c⁻¹ * smoJointWeight P xV := fun xV ↦ by
      rw [smoJointWeight_unit P', ← Equiv.ulift.symm.sum_comp]
      have hsum : (∑ y : α (),
          P'.K (.vis ())
              (fun u ↦ P'.mkAssign xV
                ((Equiv.piUnique P'.αM).symm (Equiv.ulift.symm y)) P'.zeroS u.1)
              (ULift.up (xV ())) *
            (P'.K (.marg default)
                (fun u ↦ P'.mkAssign xV
                  ((Equiv.piUnique P'.αM).symm (Equiv.ulift.symm y)) P'.zeroS u.1)
                (Equiv.ulift.symm y) *
              P'.K (.sel default)
                (fun u ↦ P'.mkAssign xV
                  ((Equiv.piUnique P'.αM).symm (Equiv.ulift.symm y)) P'.zeroS u.1)
                (P'.zeroS default))) = wt (xV ()) / c * r (xV ()) := by
        rw [Finset.sum_eq_single (xV ())]
        · dsimp only [P', m2]
          simp only [Equiv.ulift_symm_down, CausalParam.ofKernelsK_vis, CausalParam.ofKernelsK_marg,
            CausalParam.ofKernelsK_sel, CausalParam.mkAssign_vis, CausalParam.mkAssign_marg,
            Equiv.piUnique_symm_apply, uniqueElim_default, bernoulliULift_zero, indEq_self, one_mul]
        · intro y _ hy; dsimp only [P', m2]
          simp only [Equiv.ulift_symm_down, CausalParam.ofKernelsK_vis, CausalParam.mkAssign_marg,
            Equiv.piUnique_symm_apply, uniqueElim_default, indEq_of_ne (Ne.symm hy), zero_mul]
        · exact fun h ↦ (h (Finset.mem_univ _)).elim
      rw [hsum, div_mul_eq_mul_div, hwt_mul, div_eq_inv_mul]
    have hsel' : 0 < smoSelProb P' :=
      ((smoDist_eq_of_smoJointWeight_smul P' P (inv_pos.mpr hc) hSmoEq).1).mpr hsel
    refine ⟨P', hsel', (smiObsOrDoPairs_eq_of_smul P' P fun Z Q _ ↦ ?_).symm⟩
    by_cases hZ : () ∈ Z
    · refine ⟨1, zero_lt_one, fun xV ↦ ?_⟩
      rw [one_mul, smiObsOrDoJointWeight_unit_mem P' hZ, smiObsOrDoJointWeight_unit_mem P hZ]
      congr 1; rw [← Equiv.ulift.symm.sum_comp]
      have h1 : (∑ y : α (),
          P'.K (.marg default)
              (fun u ↦ P'.mkAssign xV
                ((Equiv.piUnique P'.αM).symm (Equiv.ulift.symm y)) P'.zeroS u.1)
              (Equiv.ulift.symm y) *
            P'.K (.sel default)
              (fun u ↦ P'.mkAssign xV
                ((Equiv.piUnique P'.αM).symm (Equiv.ulift.symm y)) P'.zeroS u.1)
              (P'.zeroS default)) = (∑ y : α (), wt y / c) * r (xV ()) := by
        dsimp only [P']
        simp only [Equiv.ulift_symm_down, CausalParam.ofKernelsK_marg, CausalParam.ofKernelsK_sel,
          CausalParam.mkAssign_vis, bernoulliULift_zero, ← Finset.sum_mul]
      have hsum1 : ∑ y : α (), wt y / c = 1 := by rw [← Finset.sum_div]; exact div_self hc.ne'
      rw [h1, hsum1, one_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hpaM : paM0 = (fun u : figObsOrDo1.graph.inNeighborSet (.marg m1) ↦
          P.mkAssign xV ((Equiv.piUnique P.αM).symm m) P.zeroS u.1) := by
        funext ⟨u, hu⟩; cases u <;> exact hu.elim
      have hxV : (fun _ : Unit ↦ xV ()) = xV := funext fun ⟨⟩ ↦ rfl
      rw [hpaM, hxV]
    · exact ⟨c⁻¹, inv_pos.mpr hc, fun xV ↦ by
        rw [smiObsOrDoJointWeight_unit_notMem P' hZ, smiObsOrDoJointWeight_unit_notMem P hZ,
          hSmoEq xV, mul_left_comm]⟩
  · intro Pstar hPstar
    obtain ⟨P₂, hsel₂, rfl⟩ := mem_smiObsOrDoPosModel_iff.mp hPstar
    rw [mem_smiObsOrDoPosModel_iff]
    have mapA : ∀ {u w : CausalVertex Unit Unit Unit},
        figObsOrDo2.graph.Adj u w → figObsOrDo1.graph.Adj u w := by
      rintro (⟨⟩ | ⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩ | ⟨⟩) h <;> first | exact h | exact h.elim
    have mapIn : ∀ (w : CausalVertex Unit Unit Unit) (u : figObsOrDo2.graph.inNeighborSet w),
        (u.1 : figObsOrDo1.Vertex) ∈ figObsOrDo1.graph.inNeighborSet w := fun _ u ↦
      Digraph.mem_inNeighborSet_iff.mpr (mapA (Digraph.mem_inNeighborSet_iff.mp u.2))
    let cast21 : ∀ u : CausalVertex Unit Unit Unit,
        causalSpaceFamily α (fun _ : figObsOrDo1.M ↦ P₂.αM default)
          (fun _ : figObsOrDo1.S ↦ P₂.αS default) u → P₂.vertexSpace u
      | .vis _, x => x
      | .marg (), x => x
      | .sel (), x => x
    let P₁ : CausalParam figObsOrDo1.toCausalGraph α :=
      CausalParam.ofKernels (fun _ ↦ P₂.αM default) (fun _ ↦ P₂.αS default)
        (fun _ ↦ P₂.zeroS default)
        (fun a pa ↦ P₂.visFun a (fun u ↦ cast21 u.1 (pa ⟨u.1, mapIn (.vis a) u⟩)))
        (fun _ pa ↦ P₂.K (.marg default) (fun u ↦ cast21 u.1 (pa ⟨u.1, mapIn (.marg ()) u⟩)))
        (fun _ pa ↦ P₂.K (.sel default) (fun u ↦ cast21 u.1 (pa ⟨u.1, mapIn (.sel ()) u⟩)))
        (fun _ _ ↦ P₂.isCPT (.marg default) _) (fun _ _ ↦ P₂.isCPT (.sel default) _)
    have hKeq : ∀ (xV : ∀ a, α a) (m : P₂.αM default),
        P₁.K (.vis ()) (fun u ↦ P₁.mkAssign xV ((Equiv.piUnique P₁.αM).symm m) P₁.zeroS u.1)
            (ULift.up (xV ())) =
          P₂.K (.vis ()) (fun u ↦ P₂.mkAssign xV ((Equiv.piUnique P₂.αM).symm m) P₂.zeroS u.1)
            (ULift.up (xV ())) ∧
        P₁.K (.marg default) (fun u ↦ P₁.mkAssign xV ((Equiv.piUnique P₁.αM).symm m) P₁.zeroS u.1)
            m =
          P₂.K (.marg default) (fun u ↦ P₂.mkAssign xV ((Equiv.piUnique P₂.αM).symm m) P₂.zeroS u.1)
            m ∧
        P₁.K (.sel default) (fun u ↦ P₁.mkAssign xV ((Equiv.piUnique P₁.αM).symm m) P₁.zeroS u.1)
            (P₁.zeroS default) =
          P₂.K (.sel default) (fun u ↦ P₂.mkAssign xV ((Equiv.piUnique P₂.αM).symm m) P₂.zeroS u.1)
            (P₂.zeroS default) := fun xV m ↦ by
      have hpa : ∀ w : figObsOrDo2.Vertex,
          (fun u : figObsOrDo2.graph.inNeighborSet w ↦
            cast21 u.1 (P₁.mkAssign xV ((Equiv.piUnique P₁.αM).symm m) P₁.zeroS u.1)) =
          (fun u : figObsOrDo2.graph.inNeighborSet w ↦
            P₂.mkAssign xV ((Equiv.piUnique P₂.αM).symm m) P₂.zeroS u.1) := by
        intro w; funext ⟨u, _⟩
        cases u with
        | vis v =>
          cases v
          exact (P₁.mkAssign_vis xV _ P₁.zeroS ()).trans (P₂.mkAssign_vis xV _ P₂.zeroS ()).symm
        | marg m' =>
          cases m'
          exact (P₁.mkAssign_marg xV ((Equiv.piUnique P₁.αM).symm m) P₁.zeroS default).trans
            (((Equiv.piUnique P₁.αM).apply_symm_apply m).trans
              (((Equiv.piUnique P₂.αM).apply_symm_apply m).symm.trans
                (P₂.mkAssign_marg xV ((Equiv.piUnique P₂.αM).symm m) P₂.zeroS default).symm))
        | sel s' =>
          cases s'
          exact (P₁.mkAssign_sel xV _ P₁.zeroS default).trans
            (P₂.mkAssign_sel xV _ P₂.zeroS default).symm
      refine ⟨?_, ?_, ?_⟩
      · rw [P₂.K_vis_apply]; dsimp only [P₁]; rw [CausalParam.ofKernelsK_vis, hpa]
      · dsimp only [P₁]; rw [CausalParam.ofKernelsK_marg, hpa]
      · dsimp only [P₁]; rw [CausalParam.ofKernelsK_sel, hpa]
    have hSmoEq : ∀ xV : ∀ a, α a, smoJointWeight P₁ xV = 1 * smoJointWeight P₂ xV := fun xV ↦ by
      rw [one_mul, smoJointWeight_unit P₁, smoJointWeight_unit P₂]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      obtain ⟨h1, h2, h3⟩ := hKeq xV m; rw [h1, h2, h3]
    have hsel₁ : 0 < smoSelProb P₁ :=
      ((smoDist_eq_of_smoJointWeight_smul P₁ P₂ zero_lt_one hSmoEq).1).mpr hsel₂
    refine ⟨P₁, hsel₁,
      (smiObsOrDoPairs_eq_of_smul P₁ P₂ fun Z Q _ ↦ ⟨1, zero_lt_one, fun xV ↦ ?_⟩).symm⟩
    rw [one_mul]
    by_cases hZ : () ∈ Z
    · rw [smiObsOrDoJointWeight_unit_mem P₁ hZ, smiObsOrDoJointWeight_unit_mem P₂ hZ]
      congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
      obtain ⟨_, h2, h3⟩ := hKeq xV m; rw [h2, h3]
    · rw [smiObsOrDoJointWeight_unit_notMem P₁ hZ, smiObsOrDoJointWeight_unit_notMem P₂ hZ,
        hSmoEq xV, one_mul]

end Papers.arxiv_2509_20433
