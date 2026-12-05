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

public import Papers.arxiv_2509_20433.ObsEquivSpecialEdge
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Counterexamples to Naive Proposition 8 and Corollary 1

Formalizes explicit `Fin 3` counterexamples showing that Proposition 8
(`prop:special-edge-in-district-removal`) and Corollary 1 (`prop:self-loop-smo-equivalent`) of
`arXiv:2509.20433` fail without additional ancestry/isolation hypotheses on the tail `a`, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2509.20433».prop8_counterexample`
- `Papers.«arxiv-2509.20433».cor1_counterexample`

## Source correspondence

- `arXiv:2509.20433`, `smdag_arXiv.tex`, Section `sec_remove_special_obs`: Proposition 8
  (`prop:special-edge-in-district-removal`) and Corollary 1 (`prop:self-loop-smo-equivalent`);
  `supp_arXiv.tex`, Appendix `app_proof_special_edge_obs_removal`.

## Formalization notes

- `prop8_counterexample` exhibits `0 → 1 → 2` with `L = cl({0}) ∪ cl({1, 2})`, `S = cl({1})`,
  where removing special edge `1 → 2` changes the binary SMO model.
- `cor1_counterexample` exhibits `0 → 2 ← 1` with special self-loop `2 → 2`,
  `L = cl({0}) ∪ cl({1}) ∪ cl({2})`, `S = cl({2})`, where removing `2 → 2` changes the binary SMO
  model.
-/

public section

namespace Papers.arxiv_2509_20433

open ProbabilityTheory

universe u v

private noncomputable abbrev finBinParam {n : ℕ} (G : SmDG (Fin n))
    (visF : ∀ b : Fin n, (∀ u : G.canGraph.graph.inNeighborSet (.vis b), causalSpaceFamily
      (fun _ ↦ Fin 2) (fun _ ↦ ULift (Fin 2)) (fun _ ↦ ULift (Fin 2)) u.1) → Fin 2) :
    CausalParam G.canGraph (fun _ ↦ Fin 2) :=
  @CausalParam.ofKernels _ G.canGraph (fun _ ↦ Fin 2) _ (fun _ ↦ ULift (Fin 2)) _ _
    (fun _ ↦ ULift (Fin 2)) _ (fun _ ↦ ULift.up 0) visF (fun _ _ ↦ unifDist _)
    (fun | .inl e, pa, y => indEq y.down (if (pa ⟨.vis e.1.1, rfl⟩).down =
            (pa ⟨.marg (canInlM e), rfl⟩).down then 0 else 1)
         | .inr _, _, y => indEq y.down 0)
    (fun _ _ ↦ isProbDist_unifDist _) fun s _ ↦ by
      cases s <;> exact (isProbDist_indEq _).comp_equiv Equiv.ulift

private lemma finBinParam_pos {n : ℕ} (G : SmDG (Fin n)) (visF) (xV : Fin n → Fin 2)
    (xM : ∀ m, (finBinParam G visF).αM m) (hv : ∀ b, xV b = visF b (fun w ↦
      (finBinParam G visF).mkAssign xV xM (finBinParam G visF).zeroS w.1))
    (hs : ∀ e : G.SpecialEdgeType, xV e.1.1 = (xM (canInlM e)).down) :
    0 < smoSelProb (finBinParam G visF) ∧ 0 < smoDist (finBinParam G visF) xV := by classical
  let P0 := finBinParam G visF; refine smoDist_pos_of_witness P0 xV xM ?_
  rw [bayesianJointDist_canGraph G P0 xV xM]
  exact mul_pos (mul_pos (Finset.prod_pos fun b _ ↦ by
      rw [ofKernels_visFun, ← hv b, indEq_self]; exact zero_lt_one)
    (mul_pos (Finset.prod_pos fun _ _ ↦ by simp [P0]) (Finset.prod_pos fun _ _ ↦ by simp [P0])))
    (mul_pos (Finset.prod_pos fun e _ ↦ by simp [P0, hs e])
      (Finset.prod_pos fun _ _ ↦ by simp [P0]))

private lemma finBinSel_eq {n : ℕ} (G : SmDG (Fin n)) (visF) (xV : Fin n → Fin 2)
    (xM : ∀ m, (finBinParam G visF).αM m) (e : G.SpecialEdgeType)
    (hs : 0 < (finBinParam G visF).K (.sel (canInlS e)) (fun w ↦ (finBinParam G visF).mkAssign
      xV xM (finBinParam G visF).zeroS w.1) ((finBinParam G visF).zeroS (canInlS e))) :
    xV e.1.1 = (xM (canInlM e)).down := by
  let P0 := finBinParam G visF
  have hs' : 0 < CausalParam.ofKernelsK visF (fun _ _ ↦ unifDist _) _ (.sel (canInlS e))
      (fun w ↦ P0.mkAssign xV xM P0.zeroS w.1) (P0.zeroS (canInlS e)) := hs
  rw [CausalParam.ofKernelsK_sel] at hs'; simp only [P0.mkAssign_vis, P0.mkAssign_marg] at hs'
  by_contra hne; change 0 < indEq (0 : Fin 2) (if xV e.1.1 = _ then 0 else 1) at hs'
  rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, indEq_of_ne (by decide)] at hs'
  exact lt_irrefl 0 hs'

private lemma smoDist_zero_of_forall_bayesian_eq_zero {V : Type u} [Fintype V] (G : SmDG V)
    {α : V → Type v} [∀ a, Fintype (α a)] (P : CausalParam G.canGraph α) {xV : ∀ a, α a}
    (h : ∀ xM, bayesianJointDist G.canGraph.graph P.K (P.mkAssign xV xM P.zeroS) = 0) :
    smoDist P xV = 0 := by classical
  rw [smoDist_apply, smoJointWeight_def, tsum_fintype, Finset.sum_eq_zero fun xM _ ↦ h xM,
    zero_div]

private lemma selInr_eq_fin3_singleton {G' : SmDG (Fin 3)} {s₀ : Fin 3}
    (hsel : G'.selSys = IndependenceSystem.ofGenerator {{s₀}})
    (P' : CausalParam G'.canGraph (fun _ ↦ Fin 2)) (x₁ x₂ : Fin 3 → Fin 2)
    (xM₁ xM₂ : ∀ m', P'.αM m') (h : x₁ s₀ = x₂ s₀) (B : G'.SelFaceType) :
    P'.K (.sel (canInrS B)) (fun w ↦ P'.mkAssign x₁ xM₁ P'.zeroS w.1) (P'.zeroS (canInrS B)) =
      P'.K (.sel (canInrS B)) (fun w ↦ P'.mkAssign x₂ xM₂ P'.zeroS w.1) (P'.zeroS (.inr B)) :=
  congrArg (fun pa ↦ P'.K _ pa _) <| funext fun ⟨w, hw⟩ ↦ match w, hw with
  | .vis u, hw => by
      have hB : B.1 = {s₀} := Set.mem_singleton_iff.mp <| (mem_nonemptyMaxFaces_ofGenerator_iff
        {{s₀}} (by rintro _ rfl; simp) (by rintro _ rfl _ rfl _; rfl)).mp (hsel ▸ B.2)
      obtain rfl : u = s₀ := Set.mem_singleton_iff.mp (hB ▸ Digraph.mem_inNeighborSet_iff.mp hw)
      dsimp only; rw [P'.mkAssign_vis, P'.mkAssign_vis, h]
  | .marg m, hw => (not_inNeighborSet_selInr_marg _ m hw).elim
  | .sel _, hw => elimSel_canGraph hw

private lemma contra_obsEquiv_fin3 {G G' : SmDG (Fin 3)} {hLift : G.IsLiftable}
    {hLift' : G'.IsLiftable} (hEq : SmDG.ObsEquiv G G' hLift hLift' (fun _ ↦ Fin 2))
    (hEmptyE' : IsEmpty G'.SpecialEdgeType) {s₀ b₀ b₁ : Fin 3}
    (hsel : G'.selSys = IndependenceSystem.ofGenerator {{s₀}})
    (hAll : ∀ b : Fin 3, b = s₀ ∨ b = b₀ ∨ b = b₁) (hne₀ : b₀ ≠ s₀) (hne₁ : b₁ ≠ s₀)
    (hNoVis₀ : ∀ u, ¬ G'.IsOrdinaryEdge u b₀) (hNoVis₁ : ∀ u, ¬ G'.IsOrdinaryEdge u b₁)
    (m_sp : G'.MargFaceType) (hMarg₀ : ∀ A : G'.MargFaceType, b₀ ∈ A.1 → A ≠ m_sp)
    (hMarg₁ : ∀ A : G'.MargFaceType, b₁ ∈ A.1 → A = m_sp)
    (P0 : CausalParam G.canGraph (fun _ ↦ Fin 2)) (z₀ z₀₁ z₁ z_base : Fin 3 → Fin 2)
    (hz₀s : z₀ s₀ = 0) (hz₀₁s : z₀₁ s₀ = 1) (hzb₀ : z_base b₀ = z₀ b₀) (hzb₁ : z_base b₁ = z₁ b₁)
    (hsel₀ : 0 < smoSelProb P0) (hp₀ : 0 < smoDist P0 z₀) (hp₀₁ : 0 < smoDist P0 z₀₁)
    (hp₁ : 0 < smoDist P0 z₁)
    (hzero : ∀ a : Fin 2, smoDist P0 (fun i ↦ if i = s₀ then a else z_base i) = 0) : False := by
  classical
  rw [SmDG.obsEquiv_iff, obsEquiv_iff] at hEq
  obtain ⟨P', _, hDist⟩ := mem_smoModel_iff.mp (hEq ▸ mem_smoModel_iff.mpr ⟨P0, hsel₀, rfl⟩)
  let P0' : CausalParam G'.canGraph (fun _ ↦ Fin 2) := P'
  obtain ⟨xM₀', hxM₀'⟩ := pos_of_smoDist_pos G' P0' (hDist ▸ hp₀)
  obtain ⟨xM₀₁', hxM₀₁'⟩ := pos_of_smoDist_pos G' P0' (hDist ▸ hp₀₁)
  obtain ⟨xM₁', hxM₁'⟩ := pos_of_smoDist_pos G' P0' (hDist ▸ hp₁)
  obtain ⟨hv₀', _, hmA₀', _, hsB₀'⟩ := extract_of_bayesian_pos G' P0' hxM₀'
  obtain ⟨_, _, _, _, hsB₀₁'⟩ := extract_of_bayesian_pos G' P0' hxM₀₁'
  obtain ⟨hv₁', _, hmA₁', _, _⟩ := extract_of_bayesian_pos G' P0' hxM₁'
  let xM_mix : ∀ m', P0'.αM m' := fun
    | .inl e' => (hEmptyE'.false e').elim
    | .inr A => if A = m_sp then xM₁' (.inr A) else xM₀' (.inr A)
  let a_mix := P0'.visFun s₀ fun w ↦ P0'.mkAssign z_base xM_mix P0'.zeroS w.1
  let xV_mix : Fin 3 → Fin 2 := fun i ↦ if i = s₀ then a_mix else z_base i
  have hStep b (hb : b ≠ s₀) z (xM_z : ∀ m', P0'.αM m') (hzb : z_base b = z b)
      (hNV : ∀ u, ¬ G'.IsOrdinaryEdge u b) (hvz : z b = P0'.visFun b fun w ↦
        P0'.mkAssign z xM_z P0'.zeroS w.1) (hEM : ∀ A : G'.MargFaceType, b ∈ A.1 →
        xM_mix (.inr A) = xM_z (.inr A)) :
      xV_mix b = P0'.visFun b fun w ↦ P0'.mkAssign xV_mix xM_mix P0'.zeroS w.1 := by
    dsimp only [xV_mix]; rw [ite_eq_right_iff.mpr fun h ↦ (hb h).elim, hzb]
    exact hvz.trans <| congrArg (P0'.visFun b) <| funext fun ⟨w, hw⟩ ↦ match w, hw with
      | .vis u, hw => (hNV u hw).elim | .marg (.inl e'), _ => (hEmptyE'.false e').elim
      | .marg (.inr A), hw => (P0'.mkAssign_marg _ _ _ (.inr A)).trans
          ((hEM A hw).symm.trans (P0'.mkAssign_marg _ _ _ (.inr A)).symm)
      | .sel _, hw => elimSel_canGraph hw
  refine (smoDist_pos_of_witness P0' xV_mix xM_mix ?_).2.ne'
    ((congrFun hDist _).symm.trans (hzero a_mix))
  rw [bayesianJointDist_canGraph G' P0' xV_mix xM_mix]
  refine mul_pos (mul_pos (Finset.prod_pos fun b _ ↦ ?_) (mul_pos (Finset.prod_pos fun e' _ ↦
    (hEmptyE'.false e').elim) (Finset.prod_pos fun A _ ↦ by
      dsimp only [xM_mix]; split_ifs <;> [exact hmA₁' A; exact hmA₀' A])))
    (mul_pos (Finset.prod_pos fun e' _ ↦ (hEmptyE'.false e').elim) (Finset.prod_pos fun B _ ↦ ?_))
  · suffices hv : xV_mix b = P0'.visFun b fun w ↦ P0'.mkAssign xV_mix xM_mix P0'.zeroS w.1 by
      rw [← hv, indEq_self]; exact zero_lt_one
    rcases hAll b with rfl | hb₀ | hb₁
    · dsimp only [xV_mix]; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      exact congrArg (P0'.visFun _) <| funext fun ⟨w, hw⟩ ↦ match w, hw with
        | .vis u, hw => by
          rw [P0'.mkAssign_vis, P0'.mkAssign_vis]
          have hns : u ≠ b := fun h ↦ (Digraph.isAcyclic_iff.mp
            ((SmDG.isLiftable_iff_ordinaryDigraph_isAcyclic G').mp hLift')) u (.single (h ▸ hw))
          exact congrArg ULift.up (ite_eq_right_iff.mpr fun h ↦ (hns h).elim).symm
        | .marg _, _ => by rw [P0'.mkAssign_marg, P0'.mkAssign_marg]
        | .sel _, hw => elimSel_canGraph hw
    · exact hb₀ ▸ hStep b₀ hne₀ z₀ xM₀' hzb₀ hNoVis₀ (hv₀' _) fun A hw ↦
        ite_eq_right_iff.mpr fun h ↦ (hMarg₀ A hw h).elim
    · exact hb₁ ▸ hStep b₁ hne₁ z₁ xM₁' hzb₁ hNoVis₁ (hv₁' _) fun A hw ↦
        ite_eq_left_iff.mpr fun h ↦ (h (hMarg₁ A hw)).elim
  · by_cases ha0 : a_mix = 0
    · rw [selInr_eq_fin3_singleton hsel P0' xV_mix z₀ xM_mix xM₀' (by simp [xV_mix, ha0, hz₀s])]
      exact hsB₀' B
    · have ha1 : a_mix = 1 := by revert ha0; generalize a_mix = c; fin_cases c <;> simp
      rw [selInr_eq_fin3_singleton hsel P0' xV_mix z₀₁ xM_mix xM₀₁'
        (by simp [xV_mix, ha1, hz₀₁s])]; exact hsB₀₁' B

private lemma isEmpty_removeEdge_special {V : Type u} (G : SmDG V) (a b : V)
    (h : ∀ u v, G.IsSpecialEdge u v → u = a ∧ v = b) :
    IsEmpty (removeEdge G a b).SpecialEdgeType :=
  ⟨fun e' ↦ let h2 := (removeEdge_isSpecialEdge_iff G a b _ _).mp e'.2; h2.2 (h _ _ h2.1)⟩

/-- Explicit `Fin 3` counterexample (`0 → 1 → 2`, `L = cl({0}) ∪ cl({1, 2})`, `S = cl({1})`)
showing Proposition 8 (`prop:special-edge-in-district-removal`, `smdag_arXiv.tex:1405-1408`)
fails without additional ancestry/isolation assumptions on `a`
(see `README.md` `## Formalization Notes`). -/
theorem prop8_counterexample :
    ∃ (G : SmDG (Fin 3)) (hLift : G.IsLiftable) (V_m : Set (Fin 3)),
      G.IsSpecialEdge 1 2 ∧ V_m ∈ G.margSys.nonemptyMaxFaces ∧ (1 : Fin 3) ∈ V_m ∧
        (2 : Fin 3) ∈ V_m ∧ ¬ SmDG.ObsEquiv G (removeEdge G 1 2) hLift
          (isLiftable_removeEdge G hLift 1 2) (fun _ ↦ Fin 2) := by classical
  let G : SmDG (Fin 3) := ⟨{ Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) },
    IndependenceSystem.ofGenerator {{0}, {1, 2}}, IndependenceSystem.ofGenerator {{1}}⟩
  have hSpec12 : G.IsSpecialEdge 1 2 := G.isSpecialEdge_iff.mpr ⟨Or.inr ⟨rfl, rfl⟩, by simp [G],
    IndependenceSystem.mem_ofGenerator_iff.mpr (Or.inr ⟨{1, 2}, Or.inr rfl, by simp⟩)⟩
  have hLift : G.IsLiftable := G.isLiftable_iff_ordinaryDigraph_isAcyclic.mpr <| isAcyclic_of_lt
    fun _ _ huv ↦ by rcases (G.isOrdinaryEdge_iff.mp huv).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      decide
  have hMaxM C : C ∈ G.margSys.nonemptyMaxFaces ↔ C = {0} ∨ C = {1, 2} :=
    mem_nonemptyMaxFaces_ofGenerator_iff {{0}, {1, 2}} (by rintro _ (rfl | rfl) <;> simp) (by
      rintro _ (rfl | rfl) _ (rfl | rfl) h; exacts [rfl, absurd (Set.singleton_subset_iff.mp h)
        (by simp), absurd (h (Set.mem_insert 1 _)) (by simp), rfl])
  let m₀ : G.MargFaceType := ⟨{0}, (hMaxM _).mpr (Or.inl rfl)⟩
  let m₁₂ : G.MargFaceType := ⟨{1, 2}, (hMaxM _).mpr (Or.inr rfl)⟩
  let e₀ : G.SpecialEdgeType := ⟨(1, 2), hSpec12⟩
  have hmne : m₀ ≠ m₁₂ := fun h ↦ by
    simpa [m₀, m₁₂] using congrArg (fun x : G.MargFaceType ↦ (0 : Fin 3) ∈ x.1) h
  have he_eq (e : G.SpecialEdgeType) : e = e₀ := Subtype.ext <| by
    rcases (G.isSpecialEdge_iff.mp e.2).1 with ⟨h1, _⟩ | ⟨h1, h2⟩
    exacts [absurd (h1 ▸ (G.isSpecialEdge_iff.mp e.2).2.1) (by simp [G]), Prod.ext h1 h2]
  refine ⟨G, hLift, {1, 2}, hSpec12, m₁₂.2, by simp, by simp, fun hEq ↦ ?_⟩
  have hv01 : G.canGraph.graph.Adj (.vis 0) (.vis 1) :=
    G.isOrdinaryEdge_iff.mpr ⟨Or.inl ⟨rfl, rfl⟩, by simp [G]⟩
  let visF (b : Fin 3) (pa : ∀ u : G.canGraph.graph.inNeighborSet (.vis b), causalSpaceFamily
      (fun _ ↦ Fin 2) (fun _ ↦ ULift (Fin 2)) (fun _ ↦ ULift (Fin 2)) u.1) : Fin 2 := match b with
    | 0 => (pa ⟨.marg (canInrM m₀), Set.mem_singleton 0⟩).down
    | 1 => (pa ⟨.vis 0, hv01⟩).down + (pa ⟨.marg (canInrM m₁₂), Or.inl rfl⟩).down
    | 2 => (pa ⟨.marg (canInlM e₀), rfl⟩).down + (pa ⟨.marg (canInrM m₁₂), Or.inr rfl⟩).down
  let P0 := finBinParam G visF
  have hP_pos (xV : Fin 3 → Fin 2) (h02 : xV 0 = xV 2) : 0 < smoSelProb P0 ∧ 0 < smoDist P0 xV :=
    let xM : ∀ m, P0.αM m := fun m ↦ match m with
      | .inl _ => .up (xV 1) | .inr A => if A = m₀ then .up (xV 0) else .up (xV 1 - xV 0)
    finBinParam_pos G visF xV xM (fun b ↦ by
      rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;>
        simp only [visF, P0, xM, CausalParam.mkAssign_vis, CausalParam.mkAssign_marg, ← h02]
      · simp
      · rw [ite_eq_right_iff.mpr fun h ↦ (hmne h.symm).elim]
        exact (by decide : ∀ a c : Fin 2, c = a + (c - a)) _ _
      · rw [ite_eq_right_iff.mpr fun h ↦ (hmne h.symm).elim]
        exact (by decide : ∀ a c : Fin 2, a = c + (c - a)) _ _) fun e ↦ by cases he_eq e; rfl
  have hP_zero (xV : Fin 3 → Fin 2) (hne : xV 0 ≠ xV 2) : smoDist P0 xV = 0 :=
    smoDist_zero_of_forall_bayesian_eq_zero G P0 fun xM ↦ by
      by_contra hne0; obtain ⟨hv, _, _, hselE, _⟩ := extract_of_bayesian_pos G P0
        (lt_of_le_of_ne (bayesian_nonneg G P0 xV xM) (Ne.symm hne0))
      have h1 := hv 1; have h2 := hv 2; rw [ofKernels_visFun] at h1 h2; dsimp only [visF] at h1 h2
      rw [P0.mkAssign_vis, P0.mkAssign_marg] at h1; rw [P0.mkAssign_marg, P0.mkAssign_marg] at h2
      rw [← finBinSel_eq G visF xV xM e₀ (hselE e₀)] at h2
      exact hne (by rw [h2, h1]; exact (by decide : ∀ a hm : Fin 2, a = (a + hm) + hm) _ _)
  exact contra_obsEquiv_fin3 hEq (isEmpty_removeEdge_special G 1 2 fun u v huv ↦
      Prod.ext_iff.mp (congrArg Subtype.val (he_eq ⟨(u, v), huv⟩))) (s₀ := 1) (b₀ := 2) (b₁ := 0)
    rfl (fun b ↦ by fin_cases b <;> simp) (by decide) (by decide) (fun _ hu ↦ by simp [G] at hu)
    (fun _ hu ↦ by simp [G] at hu) m₀ (fun A hw hA ↦ absurd (hA ▸ hw) (by simp [m₀]))
    (fun A hw ↦ ((hMaxM A.1).mp A.2).elim (fun h ↦ Subtype.ext h) fun h ↦ absurd hw (h ▸ by
      decide)) P0 ![0, 0, 0] ![0, 1, 0] ![1, 0, 1] ![1, 0, 0] rfl rfl rfl rfl
    (hP_pos ![0, 0, 0] rfl).1 (hP_pos ![0, 0, 0] rfl).2 (hP_pos ![0, 1, 0] rfl).2
    (hP_pos ![1, 0, 1] rfl).2 fun _ ↦ hP_zero _ (by simp)

/-- Explicit `Fin 3` counterexample (`0 → 2 ← 1`, `2 → 2`, `L = cl({0}) ∪ cl({1}) ∪ cl({2})`,
`S = cl({2})`) showing Corollary 1 (`prop:self-loop-smo-equivalent`, `smdag_arXiv.tex:1413-1418`)
fails without additional ancestry/isolation assumptions on `a`
(see `README.md` `## Formalization Notes`). -/
theorem cor1_counterexample :
    ∃ (G : SmDG (Fin 3)) (hLift : G.IsLiftable),
      G.dirGraph.Adj 2 2 ∧ G.IsSpecialEdge 2 2 ∧ ¬ SmDG.ObsEquiv G (removeEdge G 2 2) hLift
        (isLiftable_removeEdge G hLift 2 2) (fun _ ↦ Fin 2) := by classical
  let G : SmDG (Fin 3) :=
    ⟨{ Adj := fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 2) },
      IndependenceSystem.ofGenerator {{0}, {1}, {2}}, IndependenceSystem.ofGenerator {{2}}⟩
  have hSpec22 : G.IsSpecialEdge 2 2 :=
    G.isSpecialEdge_iff.mpr ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), by simp [G], by simp [G]⟩
  have hLift : G.IsLiftable := G.isLiftable_iff_ordinaryDigraph_isAcyclic.mpr <| isAcyclic_of_lt
    fun _ _ huv ↦ by rcases (G.isOrdinaryEdge_iff.mp huv).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;> first | decide | exact ((G.isOrdinaryEdge_iff.mp huv).2 (by simp [G])).elim
  have hMaxM C : C ∈ G.margSys.nonemptyMaxFaces ↔ C = {0} ∨ C = {1} ∨ C = {2} :=
    mem_nonemptyMaxFaces_ofGenerator_iff {{0}, {1}, {2}} (by rintro _ (rfl | rfl | rfl) <;> simp)
      (by rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) h <;>
        first | rfl | exact absurd (Set.singleton_subset_iff.mp h) (by simp))
  let m₀ : G.MargFaceType := ⟨{0}, (hMaxM _).mpr (Or.inl rfl)⟩
  let m₁ : G.MargFaceType := ⟨{1}, (hMaxM _).mpr (Or.inr (Or.inl rfl))⟩
  let e₀ : G.SpecialEdgeType := ⟨(2, 2), hSpec22⟩
  have hm01 : m₀ ≠ m₁ := fun h ↦ by
    simpa [m₀, m₁] using congrArg (fun x : G.MargFaceType ↦ (0 : Fin 3) ∈ x.1) h
  have he_eq (e : G.SpecialEdgeType) : e = e₀ := Subtype.ext <| by
    rcases (G.isSpecialEdge_iff.mp e.2).1 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact absurd (h1 ▸ (G.isSpecialEdge_iff.mp e.2).2.1) (by simp [G])
    · exact absurd (h1 ▸ (G.isSpecialEdge_iff.mp e.2).2.1) (by simp [G])
    · exact Prod.ext h1 h2
  refine ⟨G, hLift, Or.inr (Or.inr ⟨rfl, rfl⟩), hSpec22, fun hEq ↦ ?_⟩
  have hv02 : G.canGraph.graph.Adj (.vis 0) (.vis 2) :=
    G.isOrdinaryEdge_iff.mpr ⟨Or.inl ⟨rfl, rfl⟩, by simp [G]⟩
  have hv12 : G.canGraph.graph.Adj (.vis 1) (.vis 2) :=
    G.isOrdinaryEdge_iff.mpr ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), by simp [G]⟩
  let visF (b : Fin 3) (pa : ∀ u : G.canGraph.graph.inNeighborSet (.vis b), causalSpaceFamily
      (fun _ ↦ Fin 2) (fun _ ↦ ULift (Fin 2)) (fun _ ↦ ULift (Fin 2)) u.1) : Fin 2 := match b with
    | 0 => (pa ⟨.marg (canInrM m₀), Set.mem_singleton 0⟩).down
    | 1 => (pa ⟨.marg (canInrM m₁), Set.mem_singleton 1⟩).down
    | 2 => (pa ⟨.marg (canInlM e₀), rfl⟩).down + ((pa ⟨.vis 0, hv02⟩).down -
        (pa ⟨.vis 1, hv12⟩).down)
  let P0 := finBinParam G visF
  have hP_pos (xV : Fin 3 → Fin 2) (h01 : xV 0 = xV 1) : 0 < smoSelProb P0 ∧ 0 < smoDist P0 xV :=
    let xM : ∀ m, P0.αM m := fun m ↦ match m with
      | .inl _ => .up (xV 2)
      | .inr A => if A = m₀ then .up (xV 0) else if A = m₁ then .up (xV 1) else .up 0
    finBinParam_pos G visF xV xM (fun b ↦ by
      rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;>
        simp [visF, P0, xM, hm01.symm, h01]) fun e ↦ by cases he_eq e; rfl
  have hP_zero (xV : Fin 3 → Fin 2) (hne : xV 0 ≠ xV 1) : smoDist P0 xV = 0 :=
    smoDist_zero_of_forall_bayesian_eq_zero G P0 fun xM ↦ by
      by_contra hne0; obtain ⟨hv, _, _, hselE, _⟩ := extract_of_bayesian_pos G P0
        (lt_of_le_of_ne (bayesian_nonneg G P0 xV xM) (Ne.symm hne0))
      have h2 := hv 2; rw [ofKernels_visFun] at h2; dsimp only [visF] at h2
      rw [P0.mkAssign_vis, P0.mkAssign_vis, P0.mkAssign_marg,
        ← finBinSel_eq G visF xV xM e₀ (hselE e₀)] at h2
      exact hne ((by decide : ∀ x0 x1 x2 : Fin 2, x2 = x2 + (x0 - x1) → x0 = x1) _ _ _ h2)
  exact contra_obsEquiv_fin3 hEq (isEmpty_removeEdge_special G 2 2 fun u v huv ↦
      Prod.ext_iff.mp (congrArg Subtype.val (he_eq ⟨(u, v), huv⟩))) (s₀ := 2) (b₀ := 0) (b₁ := 1)
    rfl (fun b ↦ by fin_cases b <;> simp) (by decide) (by decide) (fun _ hu ↦ by simp [G] at hu)
    (fun _ hu ↦ by simp [G] at hu) m₁ (fun A hw hA ↦ absurd (hA ▸ hw) (by simp [m₁]))
    (fun A hw ↦ (hMaxM A.1).mp A.2 |>.elim (fun h ↦ absurd hw (h ▸ by decide))
      (fun h ↦ h.elim (fun h1 ↦ Subtype.ext h1) fun h2 ↦ absurd hw (h2 ▸ by decide)))
    P0 ![0, 0, 0] ![0, 0, 1] ![1, 1, 1] ![0, 1, 0] rfl rfl rfl rfl
    (hP_pos ![0, 0, 0] rfl).1 (hP_pos ![0, 0, 0] rfl).2 (hP_pos ![0, 0, 1] rfl).2
    (hP_pos ![1, 1, 1] rfl).2 fun _ ↦ hP_zero _ (by simp)

end Papers.arxiv_2509_20433
