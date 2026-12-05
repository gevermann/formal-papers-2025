module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, Anael Vaknin, "Approximation
   and parameterized algorithms for covering disjointness-compliable set families",
   arXiv:2512.20180, https://arxiv.org/abs/2512.20180. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2512_20180.ParameterizedProper
import Mathlib.Tactic.Linarith

/-!
# Parameterized Algorithms for Terminal-Separable Families (Section 5, Theorem `t:fpt` Part 2)

Sharp `IsTerminalSeparable` repair of Section 5 (`main.tex:1070-1089`) and Theorem `t:fpt` Part 2
(`main.tex:377-383`) of `arXiv:2512.20180`. Re-exports the exact proper-family FPT algorithm from
`ParameterizedProper.lean`.

## Main definitions

* `tsBlockCover`, `tsBlockCost`, `tsDP`, `tsDPOps`, `tsHaloCalls`: Section 5 subset DP for
  terminal-separable disjointness-compliable set families.

## Main results

* `terminalSeparable_union_covers`, `restrictedFamily_singleton_eq_haloFamily`.
* `tsBlockCover_sound`, `tsBlockCost_approx`, `section5_block_approx`.
* `tsDP_sound`, `tsDP_approx`, `theorem_fpt_terminalSeparable`, `tsDP_ops_bound`.
-/

namespace Papers.arxiv_2512_20180

public section

section TerminalSeparableFPT

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Terminal-separability decomposition lemma (sharp repair of Section 5, `main.tex:1070-1089`)**:
When `ℱ` is terminal-separable, taking the union of any `restrictedFamily ℱ S`-cover in
`G \ (T \ S)` and any `restrictedFamily ℱ (U \ S)`-cover in `G \ (T \ (U \ S))` yields a feasible
`restrictedFamily ℱ U`-cover in `G \ (T \ U)`. -/
theorem terminalSeparable_union_covers {G : SimpleGraph V} {ℱ : Set (Finset V)}
    (hsep : IsTerminalSeparable ℱ) {U S : Finset V} (hUT : U ⊆ terminals ℱ) (hSU : S ⊆ U)
    {H₁ H₂ : Finset (Sym2 V)}
    (hH₁ : IsFeasibleCover (deleteVertsGraph G (terminals ℱ \ S)) (restrictedFamily ℱ S) H₁)
    (hH₂ : IsFeasibleCover (deleteVertsGraph G (terminals ℱ \ (U \ S)))
      (restrictedFamily ℱ (U \ S)) H₂) :
    IsFeasibleCover (deleteVertsGraph G (terminals ℱ \ U)) (restrictedFamily ℱ U) (H₁ ∪ H₂) := by
  let T := terminals ℱ
  have hH₁_G : ∀ e ∈ H₁, e ∈ (deleteVertsGraph G (T \ U)).edgeSet := fun e he => by
    have h := mem_deleteVertsGraph_edgeSet_iff.mp (hH₁.subset_edgeSet e he)
    rw [mem_deleteVertsGraph_edgeSet_iff]
    exact ⟨h.1, fun z hz => h.2 z (Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hz).1, fun hzS => (Finset.mem_sdiff.mp hz).2 (hSU hzS)⟩)⟩
  have hH₂_G : ∀ e ∈ H₂, e ∈ (deleteVertsGraph G (T \ U)).edgeSet := fun e he => by
    have h := mem_deleteVertsGraph_edgeSet_iff.mp (hH₂.subset_edgeSet e he)
    rw [mem_deleteVertsGraph_edgeSet_iff]
    exact ⟨h.1, fun z hz => h.2 z (Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hz).1,
        fun hzUS => (Finset.mem_sdiff.mp hz).2 (Finset.sdiff_subset hzUS)⟩)⟩
  refine isFeasibleCover_iff.mpr ⟨fun e he => (Finset.mem_union.mp he).elim (hH₁_G e) (hH₂_G e), ?_⟩
  rw [coversFamily_iff]
  intro A hA
  obtain ⟨hAF, hAdisj⟩ := mem_restrictedFamily_iff.mp hA
  rcases (isTerminalSeparable_iff.mp hsep) hAF S (hSU.trans hUT) with hLeft | hRight
  · -- `A \ (T \ S) ∈ restrictedFamily ℱ S`, covered by `H₁` avoiding `T \ S`
    have hmem₁ : A \ (T \ S) ∈ restrictedFamily ℱ S :=
      mem_restrictedFamily_iff.mpr ⟨hLeft, Finset.sdiff_disjoint⟩
    obtain ⟨e, he₁, hecov⟩ :=
      edgeSetCoversSet_iff.mp ((coversFamily_iff.mp hH₁.coversFamily) _ hmem₁)
    obtain ⟨u, w, rfl, hu, hw⟩ := edgeCoversSet_iff.mp hecov
    have huA : u ∈ A := (Finset.mem_sdiff.mp hu).1
    have hw_not_TS : w ∉ T \ S := fun h =>
      (mem_deleteVertsGraph_edgeSet_iff.mp (hH₁.subset_edgeSet s(u, w) he₁)).2 w h
        (Sym2.mem_mk_right u w)
    have hwA : w ∉ A := fun h => hw (Finset.mem_sdiff.mpr ⟨h, hw_not_TS⟩)
    exact edgeSetCoversSet_iff.mpr ⟨s(u, w), Finset.mem_union_left H₂ he₁,
      edgeCoversSet_mk_iff.mpr (Or.inl ⟨huA, hwA⟩)⟩
  · -- `A \ S ∈ restrictedFamily ℱ (U \ S)`, covered by `H₂` avoiding `S`
    have hdisj₂ : Disjoint (A \ S) (T \ (U \ S)) := by
      rw [Finset.disjoint_left]
      intro x hx hxR
      obtain ⟨hxA, hx_nS⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hxT, hx_nUS⟩ := Finset.mem_sdiff.mp hxR
      by_cases hxU : x ∈ U
      · exact hx_nUS (Finset.mem_sdiff.mpr ⟨hxU, hx_nS⟩)
      · exact Finset.disjoint_left.mp hAdisj hxA (Finset.mem_sdiff.mpr ⟨hxT, hxU⟩)
    have hmem₂ : A \ S ∈ restrictedFamily ℱ (U \ S) :=
      mem_restrictedFamily_iff.mpr ⟨hRight, hdisj₂⟩
    obtain ⟨e, he₂, hecov⟩ :=
      edgeSetCoversSet_iff.mp ((coversFamily_iff.mp hH₂.coversFamily) _ hmem₂)
    obtain ⟨u, w, rfl, hu, hw⟩ := edgeCoversSet_iff.mp hecov
    have huA : u ∈ A := (Finset.mem_sdiff.mp hu).1
    have hw_not_S : w ∉ S := fun h =>
      (mem_deleteVertsGraph_edgeSet_iff.mp (hH₂.subset_edgeSet s(u, w) he₂)).2 w
        (Finset.mem_sdiff.mpr ⟨hUT (hSU h), fun h' => (Finset.mem_sdiff.mp h').2 h⟩)
        (Sym2.mem_mk_right u w)
    have hwA : w ∉ A := fun h => hw (Finset.mem_sdiff.mpr ⟨h, hw_not_S⟩)
    exact edgeSetCoversSet_iff.mpr ⟨s(u, w), Finset.mem_union_right H₁ he₂,
      edgeCoversSet_mk_iff.mpr (Or.inl ⟨huA, hwA⟩)⟩

/-- Restricted family `restrictedFamily ℱ {t}` coincides with `haloFamily ℱ {t}` for any
disjointness-compliable family `ℱ` (`∅ ∉ ℱ`). -/
theorem restrictedFamily_singleton_eq_haloFamily {ℱ : Set (Finset V)}
    (hℱ : IsDisjointnessCompliable ℱ) (hempty : (∅ : Finset V) ∉ ℱ) (t : V) :
    restrictedFamily ℱ {t} = haloFamily ℱ {t} := by
  ext A
  rw [mem_restrictedFamily_iff, mem_haloFamily_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro hdisj C' hC' hne hsub
    obtain ⟨u, rfl, huT⟩ := core_eq_singleton hℱ hempty hC'
    have hut : u ≠ t := fun h => hne (by rw [h])
    exact Finset.disjoint_left.mp hdisj (hsub (Finset.mem_singleton_self u))
      (Finset.mem_sdiff.mpr ⟨huT, Finset.notMem_singleton.mpr hut⟩)
  · intro hall
    rw [Finset.disjoint_left]
    intro u huA huTS
    obtain ⟨huT, hut⟩ := Finset.mem_sdiff.mp huTS
    have hcore : IsCore ℱ {u} := (isCore_singleton_iff hempty).mpr huT
    have hne : ({u} : Finset V) ≠ {t} := fun h =>
      Finset.notMem_singleton.mp hut (Finset.singleton_injective h)
    exact hall {u} hcore hne (Finset.singleton_subset_iff.mpr huA)

/-- Per-block candidate cost table `tsBlockCost` for the Section 5 subset DP over terminal-separable
families: for each nonempty `S ⊆ T`, evaluates the minimum cost among feasible
`restrictedFamily ℱ S`-covers in `G \ (T \ S)` achieved by the Section 5 block procedure
(returning `none` when infeasible). -/
noncomputable def tsBlockCover (G : SimpleGraph V) (c : Sym2 V → ℝ) (ℱ : Set (Finset V))
    (haloAlg : ∀ (J : Finset (Sym2 V)) (c₀ : (edgeGraph J).ConnectedComponent),
      IsCore (residualFamily ℱ J) {c₀} → Finset (Sym2 (edgeGraph J).ConnectedComponent))
    (S : Finset V) : Option (Finset (Sym2 V)) := by
  classical
  exact if hSne : ∃ a, a ∈ S then
    match dwSteinerCost G c (terminals ℱ) S with
    | none => none
    | some d_S =>
      if hEx : ∃ H_S : Finset (Sym2 V),
          IsSteinerSpanning (deleteVertsGraph G (terminals ℱ \ S)) S H_S ∧
          edgeSetCost c H_S ≤ d_S then
        let H₀ : Finset (Sym2 V) := if S.card = 1 then ∅ else hEx.choose
        let s₀ : V := hSne.choose
        let c_S : (edgeGraph H₀).ConnectedComponent := (edgeGraph H₀).connectedComponentMk s₀
        if hcS : IsCore (residualFamily ℱ H₀) {c_S} then
          let B := H₀ ∪ (haloAlg H₀ c_S hcS).image (liftEdge G c H₀)
          if IsFeasibleCover (deleteVertsGraph G (terminals ℱ \ S)) (restrictedFamily ℱ S) B then
            some B
          else none
        else
          if IsFeasibleCover (deleteVertsGraph G (terminals ℱ \ S)) (restrictedFamily ℱ S) H₀ then
            some H₀
          else none
      else none
  else none

/-- Cost entry of `tsBlockCover`. -/
noncomputable def tsBlockCost (G : SimpleGraph V) (c : Sym2 V → ℝ) (ℱ : Set (Finset V))
    (haloAlg : ∀ (J : Finset (Sym2 V)) (c₀ : (edgeGraph J).ConnectedComponent),
      IsCore (residualFamily ℱ J) {c₀} → Finset (Sym2 (edgeGraph J).ConnectedComponent))
    (S : Finset V) : Option ℝ :=
  (tsBlockCover G c ℱ haloAlg S).map (edgeSetCost c)

/-- **Subset DP `tsDP` for terminal-separable families** (sharp repair of Section 5,
`main.tex:1070-1089`): `tsDP ∅ = some 0`, and for nonempty `U ⊆ T`,
`tsDP U = min_{∅ ≠ S ⊆ U} (tsBlockCost S + tsDP (U \ S))`. -/
noncomputable def tsDP (G : SimpleGraph V) (c : Sym2 V → ℝ) (ℱ : Set (Finset V))
    (haloAlg : ∀ (J : Finset (Sym2 V)) (c₀ : (edgeGraph J).ConnectedComponent),
      IsCore (residualFamily ℱ J) {c₀} → Finset (Sym2 (edgeGraph J).ConnectedComponent))
    (U : Finset V) : Option ℝ :=
  if U = ∅ then some 0
  else
    optMinFinset (U.powerset.erase ∅).attach (fun S =>
      have hlt : (U \ S.1).card < U.card := by
        have hsub := Finset.mem_powerset.mp (Finset.mem_erase.mp S.2).2
        have hne : S.1.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp S.2).1
        rw [Finset.card_sdiff_of_subset hsub]
        have hpos := hne.card_pos
        have hle := Finset.card_le_card hsub
        omega
      optAdd (tsBlockCost G c ℱ haloAlg S.1) (tsDP G c ℱ haloAlg (U \ S.1)))
termination_by U.card

theorem tsBlockCover_sound {G : SimpleGraph V} {c : Sym2 V → ℝ} {ℱ : Set (Finset V)}
    {haloAlg : ∀ (J : Finset (Sym2 V)) (c₀ : (edgeGraph J).ConnectedComponent),
      IsCore (residualFamily ℱ J) {c₀} → Finset (Sym2 (edgeGraph J).ConnectedComponent)}
    {S : Finset V} {B : Finset (Sym2 V)}
    (hB : tsBlockCover G c ℱ haloAlg S = some B) :
    IsFeasibleCover (deleteVertsGraph G (terminals ℱ \ S)) (restrictedFamily ℱ S) B := by
  classical
  unfold tsBlockCover at hB
  by_cases hSne : ∃ a, a ∈ S
  · simp only [hSne, ↓reduceDIte] at hB
    cases hdw : dwSteinerCost G c (terminals ℱ) S with
    | none => rw [hdw] at hB; cases hB
    | some d_S =>
      rw [hdw] at hB
      dsimp only at hB
      by_cases hEx : ∃ H_S : Finset (Sym2 V),
          IsSteinerSpanning (deleteVertsGraph G (terminals ℱ \ S)) S H_S ∧
          edgeSetCost c H_S ≤ d_S
      · simp only [hEx, ↓reduceDIte] at hB
        set H₀ : Finset (Sym2 V) := if S.card = 1 then ∅ else hEx.choose
        set c_S := (edgeGraph H₀).connectedComponentMk hSne.choose
        by_cases hcS : IsCore (residualFamily ℱ H₀) {c_S}
        · simp only [H₀, c_S, hcS, ↓reduceDIte] at hB
          set B₁ := (if S.card = 1 then ∅ else hEx.choose) ∪
            (haloAlg (if S.card = 1 then ∅ else hEx.choose)
              ((edgeGraph (if S.card = 1 then ∅ else hEx.choose)).connectedComponentMk hSne.choose)
              hcS).image (liftEdge G c (if S.card = 1 then ∅ else hEx.choose))
          by_cases hfeas : IsFeasibleCover (deleteVertsGraph G (terminals ℱ \ S))
              (restrictedFamily ℱ S) B₁
          · simp only [B₁, hfeas, ↓reduceIte, Option.some.injEq] at hB
            exact hB ▸ hfeas
          · simp only [B₁, hfeas, ↓reduceIte, reduceCtorEq] at hB
        · simp only [H₀, c_S, hcS, ↓reduceDIte] at hB
          by_cases hfeas : IsFeasibleCover (deleteVertsGraph G (terminals ℱ \ S))
              (restrictedFamily ℱ S) (if S.card = 1 then ∅ else hEx.choose)
          · simp only [hfeas, ↓reduceIte, Option.some.injEq] at hB
            exact hB ▸ hfeas
          · simp only [hfeas, ↓reduceIte, reduceCtorEq] at hB
      · simp only [hEx, ↓reduceDIte] at hB; cases hB
  · simp only [hSne, ↓reduceDIte] at hB; cases hB

theorem tsBlockCost_approx {G : SimpleGraph V} {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e)
    {ℱ : Set (Finset V)} (hℱ : IsDisjointnessCompliable ℱ) (hempty : (∅ : Finset V) ∉ ℱ)
    {α : ℝ} (hα : 1 ≤ α)
    {haloAlg : ∀ (J : Finset (Sym2 V)) (c₀ : (edgeGraph J).ConnectedComponent),
      IsCore (residualFamily ℱ J) {c₀} → Finset (Sym2 (edgeGraph J).ConnectedComponent)}
    (hhalo : ∀ (J : Finset (Sym2 V)), (∀ e ∈ J, e ∈ G.edgeSet) →
      ∀ (c₀ : (edgeGraph J).ConnectedComponent) (hc₀ : IsCore (residualFamily ℱ J) {c₀}),
        (∃ R, IsRestrictedCover (contractGraph G J) (residualFamily ℱ J) {c₀} R) →
        IsRestrictedCover (contractGraph G J) (residualFamily ℱ J) {c₀} (haloAlg J c₀ hc₀) ∧
        ∀ R, IsRestrictedCover (contractGraph G J) (residualFamily ℱ J) {c₀} R →
          edgeSetCost (contractCost G c J) (haloAlg J c₀ hc₀) ≤
            α * edgeSetCost (contractCost G c J) R)
    {S : Finset V} (hST : S ⊆ terminals ℱ) (hSne : S.Nonempty)
    {H_opt : Finset (Sym2 V)}
    (hHopt_cov : IsFeasibleCover (deleteVertsGraph G (terminals ℱ \ S))
      (restrictedFamily ℱ S) H_opt)
    (hHopt_conn : ∀ u ∈ S, ∀ v ∈ S, (edgeGraph H_opt).Reachable u v) :
    optLE (tsBlockCost G c ℱ haloAlg S)
      (some ((if S.card = 1 then α else α + 1) * edgeSetCost c H_opt)) := by
  classical
  let T := terminals ℱ
  let G_S := deleteVertsGraph G (T \ S)
  have hHopt_sp : IsSteinerSpanning G_S S H_opt :=
    isSteinerSpanning_iff.mpr ⟨hHopt_cov.subset_edgeSet, hHopt_conn⟩
  have hdw_le := (dwSteinerCost_spec hc hST).2 H_opt hHopt_sp
  have hSne' : ∃ a, a ∈ S := hSne
  unfold tsBlockCost tsBlockCover
  simp only [hSne', ↓reduceDIte]
  cases hdw : dwSteinerCost G c T S with
  | none => rw [hdw] at hdw_le; exact (optLE_none_some.mp hdw_le).elim
  | some d_S =>
    rw [hdw, optLE_some_some] at hdw_le
    dsimp only
    have hEx : ∃ H_S : Finset (Sym2 V),
        IsSteinerSpanning (deleteVertsGraph G (terminals ℱ \ S)) S H_S ∧
        edgeSetCost c H_S ≤ d_S :=
      (dwSteinerCost_spec hc hST).1 d_S hdw
    simp only [hEx, ↓reduceDIte]
    let H_S := hEx.choose
    have hHS_sp : IsSteinerSpanning G_S S H_S := hEx.choose_spec.1
    have hHS_cost_d : edgeSetCost c H_S ≤ d_S := hEx.choose_spec.2
    let H₀ : Finset (Sym2 V) := if S.card = 1 then ∅ else H_S
    have hH₀_sp : IsSteinerSpanning G_S S H₀ := by
      by_cases h1 : S.card = 1
      · simp only [H₀, h1, ↓reduceIte]
        obtain ⟨t, htS⟩ := Finset.card_eq_one.mp h1
        refine isSteinerSpanning_iff.mpr ⟨fun _ h => (Finset.notMem_empty _ h).elim,
          fun a ha b hb => ?_⟩
        rw [htS, Finset.mem_singleton] at ha hb; subst ha; subst hb; exact .refl _
      · simp only [H₀, h1, ↓reduceIte]; exact hHS_sp
    have hH₀_sp' := isSteinerSpanning_iff.mp hH₀_sp
    have hH₀_cost : edgeSetCost c H₀ ≤ (if S.card = 1 then 0 else 1) * edgeSetCost c H_opt := by
      by_cases h1 : S.card = 1
      · simp [H₀, h1, edgeSetCost_empty]
      · simp only [H₀, h1, ↓reduceIte, one_mul]; exact hHS_cost_d.trans hdw_le
    have hH₀_G : ∀ e ∈ H₀, e ∈ G.edgeSet := fun e he =>
      (mem_deleteVertsGraph_edgeSet_iff.mp (hH₀_sp'.1 e he)).1
    have hH₀_avoid : ∀ e ∈ H₀, ∀ v ∈ T \ S, v ∉ e := fun e he =>
      (mem_deleteVertsGraph_edgeSet_iff.mp (hH₀_sp'.1 e he)).2
    let s₀ : V := hSne'.choose
    have hs₀ : s₀ ∈ S := hSne'.choose_spec
    let c_S : (edgeGraph H₀).ConnectedComponent := (edgeGraph H₀).connectedComponentMk s₀
    have hS_in_cS : S ⊆ compVerts H₀ c_S := fun u hu =>
      mem_compVerts_iff.mpr (SimpleGraph.ConnectedComponent.eq.mpr (hH₀_sp'.2 u hu s₀ hs₀))
    have hTS_comp_eq : ∀ v ∈ T \ S,
        compVerts H₀ ((edgeGraph H₀).connectedComponentMk v) = {v} := by
      intro v hv
      ext x
      rw [mem_compVerts_iff, Finset.mem_singleton]
      refine ⟨fun hEq => ?_, fun h => h ▸ rfl⟩
      by_contra hne
      obtain ⟨e, heH₀, hve⟩ := exists_edge_inc_of_reachable_ne
        (SimpleGraph.ConnectedComponent.exact hEq) (Ne.symm hne)
      exact hH₀_avoid e heH₀ v hv hve
    have hres_dc := residualFamily_isDisjointnessCompliable hℱ H₀
    have hres_emp := residualFamily_notMem_empty hempty H₀
    let _ : Fintype (edgeGraph H₀).ConnectedComponent :=
      Quotient.fintype (SimpleGraph.reachableSetoid (edgeGraph H₀))
    by_cases hcS : IsCore (residualFamily ℱ H₀) {c_S}
    · simp only [H₀, H_S, c_S, s₀, hcS, ↓reduceDIte]
      have hHopt_G : ∀ e ∈ H_opt, e ∈ G.edgeSet := fun e he =>
        (mem_deleteVertsGraph_edgeSet_iff.mp (hHopt_cov.subset_edgeSet e he)).1
      have hproj_rest : IsRestrictedCover (contractGraph G H₀) (residualFamily ℱ H₀) {c_S}
          (projectEdgeSet H₀ H_opt) := by
        rw [isRestrictedCover_iff, isFeasibleCover_iff, coversFamily_iff]
        refine ⟨⟨projectEdgeSet_subset_edgeSet hHopt_G, fun B hB => ?_⟩,
          fun e' he' C' hC' hne c' hc' hc'e' => ?_⟩
        · obtain ⟨hB_res, hB_no⟩ := mem_haloFamily_iff.mp hB
          have hU_mem : uncontract H₀ B ∈ ℱ := mem_residualFamily_iff.mp hB_res
          have hU_disj : Disjoint (uncontract H₀ B) (T \ S) := by
            rw [Finset.disjoint_left]
            intro v hvU hvTS
            let cv := (edgeGraph H₀).connectedComponentMk v
            have hcv_in_B : cv ∈ B := mem_uncontract_iff.mp hvU
            have hcv_ne : cv ≠ c_S := by
              intro hEq
              have hs_in : s₀ ∈ compVerts H₀ cv := hEq.symm ▸ mem_compVerts_iff.mpr rfl
              rw [hTS_comp_eq v hvTS, Finset.mem_singleton] at hs_in
              exact (Finset.mem_sdiff.mp hvTS).2 (hs_in ▸ hs₀)
            have hcv_core : IsCore (residualFamily ℱ H₀) {cv} := by
              refine (isCore_singleton_iff hres_emp).mpr (mem_terminals_iff.mpr
                (mem_residualFamily_iff.mpr ?_))
              rw [← compVerts_eq_uncontract, hTS_comp_eq v hvTS]
              exact mem_terminals_iff.mp (Finset.mem_sdiff.mp hvTS).1
            exact hB_no {cv} hcv_core (fun h => hcv_ne (Finset.singleton_injective h))
              (Finset.singleton_subset_iff.mpr hcv_in_B)
          obtain ⟨e, heOpt, hecov⟩ := edgeSetCoversSet_iff.mp
            ((coversFamily_iff.mp hHopt_cov.coversFamily) (uncontract H₀ B)
              (mem_restrictedFamily_iff.mpr ⟨hU_mem, hU_disj⟩))
          obtain ⟨u, w, rfl, hu, hw⟩ := edgeCoversSet_iff.mp hecov
          have hne_c : (edgeGraph H₀).connectedComponentMk u ≠
              (edgeGraph H₀).connectedComponentMk w := fun hEq =>
            hw (mem_uncontract_iff.mpr (hEq ▸ mem_uncontract_iff.mp hu))
          have he'_mem : s((edgeGraph H₀).connectedComponentMk u,
              (edgeGraph H₀).connectedComponentMk w) ∈ projectEdgeSet H₀ H_opt :=
            mem_projectEdgeSet_iff.mpr ⟨⟨s(u, w), heOpt, rfl⟩,
              by simpa [Sym2.mk_isDiag_iff] using hne_c⟩
          exact edgeSetCoversSet_iff.mpr ⟨_, he'_mem,
            edgeCoversSet_mk_iff.mpr (Or.inl ⟨mem_uncontract_iff.mp hu,
              fun h => hw (mem_uncontract_iff.mpr h)⟩)⟩
        · obtain ⟨u_c, rfl, hu_cT⟩ := core_eq_singleton hres_dc hres_emp hC'
          have hc'eq : c' = u_c := Finset.mem_singleton.mp hc'
          subst hc'eq
          have hne' : c' ≠ c_S := fun h => hne (by rw [h])
          have hc'_F : compVerts H₀ c' ∈ ℱ := by
            rw [compVerts_eq_uncontract, ← mem_residualFamily_iff]; exact mem_terminals_iff.mp hu_cT
          obtain ⟨t, htT, htC'⟩ := exists_terminal_mem hℱ hempty hc'_F
          have ht_nS : t ∉ S := fun htS =>
            hne' ((mem_compVerts_iff.mp htC').symm.trans (mem_compVerts_iff.mp (hS_in_cS htS)))
          have hc'_sing : compVerts H₀ c' = {t} := by
            rw [← mem_compVerts_iff.mp htC']
            exact hTS_comp_eq t (Finset.mem_sdiff.mpr ⟨htT, ht_nS⟩)
          obtain ⟨⟨e, heOpt, rfl⟩, _⟩ := mem_projectEdgeSet_iff.mp he'
          obtain ⟨v, hve, hvc'⟩ := Sym2.mem_map.mp hc'e'
          have hvt : v = t := Finset.mem_singleton.mp (hc'_sing ▸ mem_compVerts_iff.mpr hvc')
          subst hvt
          exact (mem_deleteVertsGraph_edgeSet_iff.mp (hHopt_cov.subset_edgeSet e heOpt)).2 v
            (Finset.mem_sdiff.mpr ⟨htT, ht_nS⟩) hve
      obtain ⟨hAlg_rest, hAlg_le⟩ := hhalo H₀ hH₀_G c_S hcS ⟨_, hproj_rest⟩
      let R_c := haloAlg H₀ c_S hcS
      have hAlg_rest' := isRestrictedCover_iff.mp hAlg_rest
      have hRc_G : ∀ e' ∈ R_c, e' ∈ (contractGraph G H₀).edgeSet := hAlg_rest'.1.subset_edgeSet
      let R_lift := R_c.image (liftEdge G c H₀)
      let B := H₀ ∪ R_lift
      have hRlift_G_S : ∀ e ∈ R_lift, e ∈ G_S.edgeSet := by
        intro e he
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
        have heG := liftEdge_mem_edgeSet (c := c) (hRc_G e' he')
        rw [mem_deleteVertsGraph_edgeSet_iff]
        refine ⟨heG, fun v hv hve => ?_⟩
        let cv := (edgeGraph H₀).connectedComponentMk v
        have hcv_ne : cv ≠ c_S := by
          intro hEq
          have hs_in : s₀ ∈ compVerts H₀ cv := hEq.symm ▸ mem_compVerts_iff.mpr rfl
          rw [hTS_comp_eq v hv, Finset.mem_singleton] at hs_in
          exact (Finset.mem_sdiff.mp hv).2 (hs_in ▸ hs₀)
        have hcv_core : IsCore (residualFamily ℱ H₀) {cv} := by
          refine (isCore_singleton_iff hres_emp).mpr (mem_terminals_iff.mpr
            (mem_residualFamily_iff.mpr ?_))
          rw [← compVerts_eq_uncontract, hTS_comp_eq v hv]
          exact mem_terminals_iff.mp (Finset.mem_sdiff.mp hv).1
        have hcv_in_e' : cv ∈ e' := by
          rw [← map_liftEdge (c := c) (hRc_G e' he')]
          exact Sym2.mem_map.mpr ⟨v, hve, rfl⟩
        exact hAlg_rest'.2 e' he' {cv} hcv_core
          (fun h => hcv_ne (Finset.singleton_injective h)) cv (Finset.mem_singleton_self cv)
          hcv_in_e'
      have hB_cov : CoversFamily (restrictedFamily ℱ S) B := by
        rw [coversFamily_iff]
        intro A hA
        obtain ⟨hAF, hAdisj⟩ := mem_restrictedFamily_iff.mp hA
        by_cases hH₀_c : EdgeSetCoversSet H₀ A
        · exact edgeSetCoversSet_mono Finset.subset_union_left hH₀_c
        · obtain ⟨B_c, hBc_eq⟩ := exists_uncontract_eq_of_not_covers hH₀_c
          have hBc_halo : B_c ∈ haloFamily (residualFamily ℱ H₀) {c_S} := by
            refine mem_haloFamily_iff.mpr ⟨mem_residualFamily_iff.mpr (hBc_eq ▸ hAF),
              fun C' hC' hne hsub => ?_⟩
            obtain ⟨c₁, rfl, hc₁T⟩ := core_eq_singleton hres_dc hres_emp hC'
            have hc₁_ne : c₁ ≠ c_S := fun h => hne (by rw [h])
            have hc₁_F : compVerts H₀ c₁ ∈ ℱ := by
              rw [compVerts_eq_uncontract, ← mem_residualFamily_iff]
              exact mem_terminals_iff.mp hc₁T
            obtain ⟨t, htT, htC₁⟩ := exists_terminal_mem hℱ hempty hc₁_F
            have ht_nS : t ∉ S := fun htS =>
              hc₁_ne ((mem_compVerts_iff.mp htC₁).symm.trans (mem_compVerts_iff.mp (hS_in_cS htS)))
            have htA : t ∈ A := by
              rw [← hBc_eq, mem_uncontract_iff, mem_compVerts_iff.mp htC₁]
              exact hsub (Finset.mem_singleton_self c₁)
            exact Finset.disjoint_left.mp hAdisj htA (Finset.mem_sdiff.mpr ⟨htT, ht_nS⟩)
          obtain ⟨e', he', he'cov⟩ := edgeSetCoversSet_iff.mp
            ((coversFamily_iff.mp hAlg_rest'.1.coversFamily) B_c hBc_halo)
          have hmap := map_liftEdge (c := c) (hRc_G e' he')
          have hecov : EdgeCoversSet (liftEdge G c H₀ e') A := by
            generalize hL : liftEdge G c H₀ e' = e at hmap ⊢
            induction e using Sym2.ind with
            | _ u w =>
              rw [← hmap] at he'cov
              change EdgeCoversSet s((edgeGraph H₀).connectedComponentMk u,
                (edgeGraph H₀).connectedComponentMk w) B_c at he'cov
              rcases edgeCoversSet_mk_iff.mp he'cov with ⟨hu, hw⟩ | ⟨hw, hu⟩
              · exact edgeCoversSet_mk_iff.mpr (Or.inl
                  ⟨hBc_eq ▸ mem_uncontract_iff.mpr hu,
                    fun h => hw (mem_uncontract_iff.mp (hBc_eq.symm ▸ h))⟩)
              · exact edgeCoversSet_mk_iff.mpr (Or.inr
                  ⟨hBc_eq ▸ mem_uncontract_iff.mpr hw,
                    fun h => hu (mem_uncontract_iff.mp (hBc_eq.symm ▸ h))⟩)
          exact edgeSetCoversSet_iff.mpr
            ⟨liftEdge G c H₀ e', Finset.mem_union_right H₀ (Finset.mem_image_of_mem _ he'), hecov⟩
      have hB_feas : IsFeasibleCover G_S (restrictedFamily ℱ S) B :=
        isFeasibleCover_iff.mpr ⟨fun e he =>
          (Finset.mem_union.mp he).elim (hH₀_sp'.1 e) (hRlift_G_S e), hB_cov⟩
      have hB_feas' : IsFeasibleCover (deleteVertsGraph G (terminals ℱ \ S))
          (restrictedFamily ℱ S) ((if S.card = 1 then ∅ else hEx.choose) ∪
          (haloAlg (if S.card = 1 then ∅ else hEx.choose)
            ((edgeGraph (if S.card = 1 then ∅ else hEx.choose)).connectedComponentMk hSne'.choose)
            hcS).image (liftEdge G c (if S.card = 1 then ∅ else hEx.choose))) := hB_feas
      simp only [hB_feas', ↓reduceIte, Option.map_some, optLE_some_some]
      have hRlift_cost : edgeSetCost c R_lift = edgeSetCost (contractCost G c H₀) R_c := by
        rw [edgeSetCost_eq_sum, edgeSetCost_eq_sum, Finset.sum_image]
        · exact Finset.sum_congr rfl fun e' he' => (contractCost_eq_c_liftEdge (hRc_G e' he')).symm
        · intro e₁ he₁ e₂ he₂ hEq
          rw [← map_liftEdge (c := c) (hRc_G e₁ he₁), hEq, map_liftEdge (c := c) (hRc_G e₂ he₂)]
      have hR_bound : edgeSetCost c R_lift ≤ α * edgeSetCost c H_opt := by
        calc edgeSetCost c R_lift
            = edgeSetCost (contractCost G c H₀) R_c := hRlift_cost
          _ ≤ α * edgeSetCost (contractCost G c H₀) (projectEdgeSet H₀ H_opt) :=
              hAlg_le _ hproj_rest
          _ ≤ α * edgeSetCost c H_opt :=
              mul_le_mul_of_nonneg_left (edgeSetCost_projectEdgeSet_le hc hHopt_G) (by linarith)
      have hu := edgeSetCost_union_le hc H₀ R_lift
      change edgeSetCost c (H₀ ∪ R_lift) ≤ (if S.card = 1 then α else α + 1) * edgeSetCost c H_opt
      refine hu.trans ?_
      split_ifs at hH₀_cost ⊢ <;> nlinarith
    · simp only [H₀, H_S, c_S, s₀, hcS, ↓reduceDIte]
      have hcS_notMem : compVerts H₀ c_S ∉ ℱ := fun hmem =>
        hcS ((isCore_singleton_iff hres_emp).mpr (mem_terminals_iff.mpr
          (mem_residualFamily_iff.mpr (by rwa [← compVerts_eq_uncontract]))))
      have hH₀_cov : CoversFamily (restrictedFamily ℱ S) H₀ := by
        rw [coversFamily_iff]
        intro A hA
        obtain ⟨hAF, hAdisj⟩ := mem_restrictedFamily_iff.mp hA
        by_contra hnotcov
        obtain ⟨B, hB⟩ := exists_uncontract_eq_of_not_covers hnotcov
        have hBmem : B ∈ residualFamily ℱ H₀ := mem_residualFamily_iff.mpr (hB ▸ hAF)
        obtain ⟨C, hCcore, hCB⟩ := exists_core_subset hBmem
        obtain ⟨c₁, rfl, hc₁T⟩ := core_eq_singleton hres_dc hres_emp hCcore
        have hc₁_F : compVerts H₀ c₁ ∈ ℱ := by
          rw [compVerts_eq_uncontract, ← mem_residualFamily_iff]; exact mem_terminals_iff.mp hc₁T
        have hc₁_ne : c₁ ≠ c_S := fun h => hcS_notMem (h ▸ hc₁_F)
        obtain ⟨t, htT, htC₁⟩ := exists_terminal_mem hℱ hempty hc₁_F
        have ht_nS : t ∉ S := fun htS =>
          hc₁_ne ((mem_compVerts_iff.mp htC₁).symm.trans (mem_compVerts_iff.mp (hS_in_cS htS)))
        have htA : t ∈ A := by
          rw [← hB, mem_uncontract_iff, mem_compVerts_iff.mp htC₁]
          exact hCB (Finset.mem_singleton_self c₁)
        exact Finset.disjoint_left.mp hAdisj htA (Finset.mem_sdiff.mpr ⟨htT, ht_nS⟩)
      have hH₀_feas : IsFeasibleCover (deleteVertsGraph G (terminals ℱ \ S))
          (restrictedFamily ℱ S) (if S.card = 1 then ∅ else hEx.choose) :=
        isFeasibleCover_iff.mpr ⟨hH₀_sp'.1, hH₀_cov⟩
      simp only [hH₀_feas, ↓reduceIte, Option.map_some, optLE_some_some]
      have hopt_nn := edgeSetCost_nonneg hc H_opt
      change edgeSetCost c H₀ ≤ (if S.card = 1 then α else α + 1) * edgeSetCost c H_opt
      split_ifs at hH₀_cost ⊢ <;> nlinarith

/-- Single-block `(α + 1)`-approximation (`main.tex:1079-1083`): corollary of `tsBlockCost_approx`
and `tsBlockCover_sound`. -/
theorem section5_block_approx {G : SimpleGraph V} {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e)
    {ℱ : Set (Finset V)} (hℱ : IsDisjointnessCompliable ℱ) (hempty : (∅ : Finset V) ∉ ℱ)
    {α : ℝ} (hα : 1 ≤ α)
    (haloAlg : ∀ (J : Finset (Sym2 V)) (c₀ : (edgeGraph J).ConnectedComponent),
      IsCore (residualFamily ℱ J) {c₀} → Finset (Sym2 (edgeGraph J).ConnectedComponent))
    (hhalo : ∀ (J : Finset (Sym2 V)), (∀ e ∈ J, e ∈ G.edgeSet) →
      ∀ (c₀ : (edgeGraph J).ConnectedComponent) (hc₀ : IsCore (residualFamily ℱ J) {c₀}),
        (∃ R, IsRestrictedCover (contractGraph G J) (residualFamily ℱ J) {c₀} R) →
        IsRestrictedCover (contractGraph G J) (residualFamily ℱ J) {c₀} (haloAlg J c₀ hc₀) ∧
        ∀ R, IsRestrictedCover (contractGraph G J) (residualFamily ℱ J) {c₀} R →
          edgeSetCost (contractCost G c J) (haloAlg J c₀ hc₀) ≤
            α * edgeSetCost (contractCost G c J) R)
    {S : Finset V} (hST : S ⊆ terminals ℱ) (hSne : S.Nonempty)
    {H_opt : Finset (Sym2 V)}
    (hHopt_cov : IsFeasibleCover (deleteVertsGraph G (terminals ℱ \ S))
      (restrictedFamily ℱ S) H_opt)
    (hHopt_conn : ∀ u ∈ S, ∀ v ∈ S, (edgeGraph H_opt).Reachable u v) :
    ∃ B : Finset (Sym2 V),
      IsFeasibleCover (deleteVertsGraph G (terminals ℱ \ S)) (restrictedFamily ℱ S) B ∧
      edgeSetCost c B ≤ (if S.card = 1 then α else α + 1) * edgeSetCost c H_opt := by
  have hle := tsBlockCost_approx hc hℱ hempty hα hhalo hST hSne hHopt_cov hHopt_conn
  unfold tsBlockCost at hle
  cases hB : tsBlockCover G c ℱ haloAlg S with
  | none => rw [hB] at hle; exact (optLE_none_some.mp hle).elim
  | some B =>
    rw [hB, Option.map_some, optLE_some_some] at hle
    exact ⟨B, tsBlockCover_sound hB, hle⟩

/-- Soundness of `tsDP` under `IsTerminalSeparable ℱ`: if `tsDP G c ℱ haloAlg U = some d`, there
exists a feasible `restrictedFamily ℱ U`-cover in `deleteVertsGraph G (T \ U)` of cost `≤ d`. -/
theorem tsDP_sound {G : SimpleGraph V} {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e)
    {ℱ : Set (Finset V)} (hsep : IsTerminalSeparable ℱ)
    (hℱ : IsDisjointnessCompliable ℱ) (hempty : (∅ : Finset V) ∉ ℱ)
    {haloAlg : ∀ (J : Finset (Sym2 V)) (c₀ : (edgeGraph J).ConnectedComponent),
      IsCore (residualFamily ℱ J) {c₀} → Finset (Sym2 (edgeGraph J).ConnectedComponent)} :
    ∀ {n : ℕ} {U : Finset V} {d : ℝ}, U.card = n → U ⊆ terminals ℱ →
      tsDP G c ℱ haloAlg U = some d →
      ∃ J : Finset (Sym2 V),
        IsFeasibleCover (deleteVertsGraph G (terminals ℱ \ U)) (restrictedFamily ℱ U) J ∧
        edgeSetCost c J ≤ d := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U d hcard hUT hd
    classical
    rw [tsDP] at hd
    by_cases hU0 : U = ∅
    · subst hU0
      simp only [↓reduceIte, Option.some.injEq] at hd
      refine ⟨∅, isFeasibleCover_iff.mpr ⟨fun _ h => (Finset.notMem_empty _ h).elim,
        coversFamily_iff.mpr fun A hA => ?_⟩, by rw [edgeSetCost_empty, hd]⟩
      obtain ⟨hAF, hAdisj⟩ := mem_restrictedFamily_iff.mp hA
      rw [Finset.sdiff_empty] at hAdisj
      obtain ⟨t, htT, htA⟩ := exists_terminal_mem hℱ hempty hAF
      exact (Finset.disjoint_left.mp hAdisj htA htT).elim
    · simp only [hU0, ↓reduceIte] at hd
      obtain ⟨S, _, hSeq⟩ := exists_mem_of_optMinFinset_eq_some hd
      have hSU : S.1 ⊆ U := Finset.mem_powerset.mp (Finset.mem_erase.mp S.2).2
      have hSne : S.1.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp S.2).1
      cases h1 : tsBlockCost G c ℱ haloAlg S.1 with
      | none => rw [h1, optAdd_none_left] at hSeq; cases hSeq
      | some d₁ =>
        cases h2 : tsDP G c ℱ haloAlg (U \ S.1) with
        | none => rw [h1, h2, optAdd_none_right] at hSeq; cases hSeq
        | some d₂ =>
          rw [h1, h2, optAdd_some_some] at hSeq
          injection hSeq with hSeq
          unfold tsBlockCost at h1
          cases hB : tsBlockCover G c ℱ haloAlg S.1 with
          | none => rw [hB] at h1; cases h1
          | some B =>
            rw [hB, Option.map_some] at h1
            injection h1 with hd₁_eq
            have hB_feas := tsBlockCover_sound hB
            have hlt : (U \ S.1).card < n := by
              rw [Finset.card_sdiff_of_subset hSU]
              have := hSne.card_pos; have := Finset.card_le_card hSU; omega
            obtain ⟨H₂, hH₂_feas, hH₂_cost⟩ :=
              ih (U \ S.1).card hlt rfl (Finset.sdiff_subset.trans hUT) h2
            refine ⟨B ∪ H₂, terminalSeparable_union_covers hsep hUT hSU hB_feas hH₂_feas, ?_⟩
            have := edgeSetCost_union_le hc B H₂
            linarith

/-- Approximation guarantee of `tsDP`: for every `U ⊆ T` and every feasible
`restrictedFamily ℱ U`-cover `J` in `deleteVertsGraph G (T \ U)`,
`tsDP G c ℱ haloAlg U ≤ some ((α + 1) * edgeSetCost c J)`. -/
theorem tsDP_approx {G : SimpleGraph V} {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e)
    {ℱ : Set (Finset V)} (hℱ : IsDisjointnessCompliable ℱ) (hempty : (∅ : Finset V) ∉ ℱ)
    {α : ℝ} (hα : 1 ≤ α)
    {haloAlg : ∀ (J : Finset (Sym2 V)) (c₀ : (edgeGraph J).ConnectedComponent),
      IsCore (residualFamily ℱ J) {c₀} → Finset (Sym2 (edgeGraph J).ConnectedComponent)}
    (hhalo : ∀ (J : Finset (Sym2 V)), (∀ e ∈ J, e ∈ G.edgeSet) →
      ∀ (c₀ : (edgeGraph J).ConnectedComponent) (hc₀ : IsCore (residualFamily ℱ J) {c₀}),
        (∃ R, IsRestrictedCover (contractGraph G J) (residualFamily ℱ J) {c₀} R) →
        IsRestrictedCover (contractGraph G J) (residualFamily ℱ J) {c₀} (haloAlg J c₀ hc₀) ∧
        ∀ R, IsRestrictedCover (contractGraph G J) (residualFamily ℱ J) {c₀} R →
          edgeSetCost (contractCost G c J) (haloAlg J c₀ hc₀) ≤
            α * edgeSetCost (contractCost G c J) R) :
    ∀ {n : ℕ} {U : Finset V} {J : Finset (Sym2 V)}, U.card = n → U ⊆ terminals ℱ →
      IsFeasibleCover (deleteVertsGraph G (terminals ℱ \ U)) (restrictedFamily ℱ U) J →
      optLE (tsDP G c ℱ haloAlg U) (some ((α + 1) * edgeSetCost c J)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U J hcard hUT hJfeas
    classical
    rw [tsDP]
    by_cases hU0 : U = ∅
    · subst hU0
      simp only [↓reduceIte, optLE_some_some]
      exact mul_nonneg (by linarith) (edgeSetCost_nonneg hc J)
    · simp only [hU0, ↓reduceIte]
      have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU0
      obtain ⟨u₀, hu₀U⟩ := hUne
      let T := terminals ℱ
      let c₀ := (edgeGraph J).connectedComponentMk u₀
      let S := compVerts J c₀ ∩ U
      let H := compEdges J c₀
      have hSU : S ⊆ U := Finset.inter_subset_right
      have hSne : S.Nonempty := ⟨u₀, Finset.mem_inter.mpr ⟨mem_compVerts_iff.mpr rfl, hu₀U⟩⟩
      have hC_disj_TU : Disjoint (compVerts J c₀) (T \ U) := by
        rw [Finset.disjoint_left]
        intro v hvC hvTU
        have hvu : v ≠ u₀ := fun h => (Finset.mem_sdiff.mp hvTU).2 (h ▸ hu₀U)
        obtain ⟨e, heJ, hve⟩ := exists_edge_inc_of_reachable_ne
          (SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hvC)).symm hvu
        exact (mem_deleteVertsGraph_edgeSet_iff.mp (hJfeas.subset_edgeSet e heJ)).2 v hvTU hve
      have hC_inter_T : compVerts J c₀ ∩ T = S := by
        ext x; simp only [S, Finset.mem_inter]
        refine ⟨fun ⟨hxC, hxT⟩ => ⟨hxC, by
          by_contra hxnU
          exact Finset.disjoint_left.mp hC_disj_TU hxC (Finset.mem_sdiff.mpr ⟨hxT, hxnU⟩)⟩,
          fun ⟨hxC, hxU⟩ => ⟨hxC, hUT hxU⟩⟩
      -- `H` is a feasible cover of `restrictedFamily ℱ S` in `G \ (T \ S)` and spans `S`
      have hH_G : ∀ e ∈ H, e ∈ (deleteVertsGraph G (T \ S)).edgeSet := by
        intro e he
        obtain ⟨heJ, heC⟩ := mem_compEdges_iff.mp he
        have heG := (mem_deleteVertsGraph_edgeSet_iff.mp (hJfeas.subset_edgeSet e heJ)).1
        rw [mem_deleteVertsGraph_edgeSet_iff]
        refine ⟨heG, fun z hz hze => ?_⟩
        obtain ⟨hzT, hznS⟩ := Finset.mem_sdiff.mp hz
        exact hznS (hC_inter_T ▸ Finset.mem_inter.mpr ⟨heC z hze, hzT⟩)
      have hH_conn : ∀ a ∈ S, ∀ b ∈ S, (edgeGraph H).Reachable a b := by
        intro a ha b hb
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact
          ((mem_compVerts_iff.mp (Finset.mem_inter.mp ha).1).trans
            (mem_compVerts_iff.mp (Finset.mem_inter.mp hb).1).symm)
        have hwalk : ∀ {x y : V} (q : (edgeGraph J).Walk x y), x ∈ compVerts J c₀ →
            (edgeGraph H).Reachable x y := by
          intro x y q
          induction q with
          | nil => intro _; exact SimpleGraph.Reachable.refl _
          | @cons x₁ y₁ z₁ hxy _ ihq =>
            intro hx₁
            have hy₁ : y₁ ∈ compVerts J c₀ := mem_compVerts_iff.mpr
              ((SimpleGraph.ConnectedComponent.eq.mpr hxy.reachable).symm.trans
                (mem_compVerts_iff.mp hx₁))
            have hmem : s(x₁, y₁) ∈ H := mem_compEdges_iff.mpr
              ⟨(edgeGraph_adj_iff.mp hxy).1, fun w hw => by
                rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
            exact (edgeGraph_adj_iff.mpr ⟨hmem, hxy.ne⟩).reachable.trans (ihq hy₁)
        exact hwalk p (Finset.mem_inter.mp ha).1
      have hH_cov : CoversFamily (restrictedFamily ℱ S) H := by
        rw [coversFamily_iff]
        intro A hA
        obtain ⟨hAF, hAdisj⟩ := mem_restrictedFamily_iff.mp hA
        have hA₁_mem : A ∩ compVerts J c₀ ∈ ℱ := by
          rcases (isDisjointnessCompliable_iff.mp hℱ) hAF Finset.inter_subset_left with h1 | h2
          · exact h1
          · exfalso
            obtain ⟨t, htT, ht2⟩ := exists_terminal_mem hℱ hempty h2
            obtain ⟨htA, htNotIn⟩ := Finset.mem_sdiff.mp ht2
            have htS : t ∈ S := by
              by_contra htnS
              exact Finset.disjoint_left.mp hAdisj htA (Finset.mem_sdiff.mpr ⟨htT, htnS⟩)
            exact htNotIn (Finset.mem_inter.mpr ⟨htA, (Finset.mem_inter.mp htS).1⟩)
        have hA₁_disj : Disjoint (A ∩ compVerts J c₀) (T \ U) :=
          Disjoint.mono_left Finset.inter_subset_right hC_disj_TU
        obtain ⟨e, heJ, hecov⟩ := edgeSetCoversSet_iff.mp
          ((coversFamily_iff.mp hJfeas.coversFamily) (A ∩ compVerts J c₀)
            (mem_restrictedFamily_iff.mpr ⟨hA₁_mem, hA₁_disj⟩))
        obtain ⟨x, y, rfl, hx, hy⟩ := edgeCoversSet_iff.mp hecov
        obtain ⟨hxA, hxC⟩ := Finset.mem_inter.mp hx
        have heG := (mem_deleteVertsGraph_edgeSet_iff.mp (hJfeas.subset_edgeSet s(x, y) heJ)).1
        have hadj : (edgeGraph J).Adj x y := edgeGraph_adj_iff.mpr ⟨heJ, G.ne_of_adj heG⟩
        have hyC : y ∈ compVerts J c₀ := mem_compVerts_iff.mpr
          ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm.trans
            (mem_compVerts_iff.mp hxC))
        have hyA : y ∉ A := fun hyA => hy (Finset.mem_inter.mpr ⟨hyA, hyC⟩)
        have heH : s(x, y) ∈ H := mem_compEdges_iff.mpr ⟨heJ, fun w hw => by
          rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
        exact edgeSetCoversSet_iff.mpr ⟨s(x, y), heH, edgeCoversSet_mk_iff.mpr (Or.inl ⟨hxA, hyA⟩)⟩
      -- `J \ H` is a feasible cover of `restrictedFamily ℱ (U \ S)` in `G \ (T \ (U \ S))`
      have hJdiff_G : ∀ e ∈ J \ H, e ∈ (deleteVertsGraph G (T \ (U \ S))).edgeSet := by
        intro e he
        obtain ⟨heJ, heH⟩ := Finset.mem_sdiff.mp he
        have hdel := mem_deleteVertsGraph_edgeSet_iff.mp (hJfeas.subset_edgeSet e heJ)
        rw [mem_deleteVertsGraph_edgeSet_iff]
        refine ⟨hdel.1, fun v hv hve => ?_⟩
        obtain ⟨hvT, hvnUS⟩ := Finset.mem_sdiff.mp hv
        by_cases hvU : v ∈ U
        · have hvS : v ∈ S := by
            by_contra hxn; exact hvnUS (Finset.mem_sdiff.mpr ⟨hvU, hxn⟩)
          have hvC : v ∈ compVerts J c₀ := (Finset.mem_inter.mp hvS).1
          refine heH (mem_compEdges_iff.mpr ⟨heJ, fun w hwe => ?_⟩)
          induction e using Sym2.ind with
          | _ a b =>
            have hadj : (edgeGraph J).Adj a b := edgeGraph_adj_iff.mpr ⟨heJ, G.ne_of_adj hdel.1⟩
            rcases Sym2.mem_iff.mp hve with rfl | rfl <;> rcases Sym2.mem_iff.mp hwe with rfl | rfl
            · exact hvC
            · exact mem_compVerts_iff.mpr
                ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm.trans
                  (mem_compVerts_iff.mp hvC))
            · exact mem_compVerts_iff.mpr
                ((SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).symm.trans
                  (mem_compVerts_iff.mp hvC))
            · exact hvC
        · exact hdel.2 v (Finset.mem_sdiff.mpr ⟨hvT, hvU⟩) hve
      have hJdiff_cov : CoversFamily (restrictedFamily ℱ (U \ S)) (J \ H) := by
        rw [coversFamily_iff]
        intro A hA
        obtain ⟨hAF, hAdisj⟩ := mem_restrictedFamily_iff.mp hA
        have hA₂_mem : A \ compVerts J c₀ ∈ ℱ := by
          rcases (isDisjointnessCompliable_iff.mp hℱ) hAF Finset.inter_subset_left with h1 | h2
          · exfalso
            obtain ⟨t, htT, ht1⟩ := exists_terminal_mem hℱ hempty h1
            obtain ⟨htA, htC⟩ := Finset.mem_inter.mp ht1
            have htU : t ∈ U := by
              by_contra htnU
              exact Finset.disjoint_left.mp hAdisj htA
                (Finset.mem_sdiff.mpr ⟨htT, fun h => htnU (Finset.sdiff_subset h)⟩)
            have htS : t ∈ S := Finset.mem_inter.mpr ⟨htC, htU⟩
            exact Finset.disjoint_left.mp hAdisj htA
              (Finset.mem_sdiff.mpr ⟨htT, fun h => (Finset.mem_sdiff.mp h).2 htS⟩)
          · simpa [Finset.sdiff_inter_self_left] using h2
        have hA₂_disj : Disjoint (A \ compVerts J c₀) (T \ U) := by
          rw [Finset.disjoint_left]
          intro x hx hxTU
          exact Finset.disjoint_left.mp hAdisj (Finset.mem_sdiff.mp hx).1
            (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hxTU).1,
              fun h => (Finset.mem_sdiff.mp hxTU).2 (Finset.sdiff_subset h)⟩)
        obtain ⟨e, heJ, hecov⟩ := edgeSetCoversSet_iff.mp
          ((coversFamily_iff.mp hJfeas.coversFamily) (A \ compVerts J c₀)
            (mem_restrictedFamily_iff.mpr ⟨hA₂_mem, hA₂_disj⟩))
        obtain ⟨x, y, rfl, hx, hy⟩ := edgeCoversSet_iff.mp hecov
        obtain ⟨hxA, hxNotC⟩ := Finset.mem_sdiff.mp hx
        have heNotH : s(x, y) ∉ H := fun heH =>
          hxNotC ((mem_compEdges_iff.mp heH).2 x (Sym2.mem_mk_left x y))
        have heG := (mem_deleteVertsGraph_edgeSet_iff.mp (hJfeas.subset_edgeSet s(x, y) heJ)).1
        have hadj : (edgeGraph J).Adj x y := edgeGraph_adj_iff.mpr ⟨heJ, G.ne_of_adj heG⟩
        have hyNotC : y ∉ compVerts J c₀ := fun hyC =>
          hxNotC (mem_compVerts_iff.mpr
            ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans
              (mem_compVerts_iff.mp hyC)))
        have hyA : y ∉ A := fun hyA => hy (Finset.mem_sdiff.mpr ⟨hyA, hyNotC⟩)
        exact edgeSetCoversSet_iff.mpr ⟨s(x, y), Finset.mem_sdiff.mpr ⟨heJ, heNotH⟩,
          edgeCoversSet_mk_iff.mpr (Or.inl ⟨hxA, hyA⟩)⟩
      -- Combine block bound for `S` and IH bound for `U \ S`
      have hblk := tsBlockCost_approx hc hℱ hempty hα hhalo (hSU.trans hUT) hSne
        (isFeasibleCover_iff.mpr ⟨hH_G, hH_cov⟩) hH_conn
      have hblk' : optLE (tsBlockCost G c ℱ haloAlg S) (some ((α + 1) * edgeSetCost c H)) := by
        refine optLE_trans hblk (optLE_some_some.mpr ?_)
        have hHnn := edgeSetCost_nonneg hc H
        split_ifs <;> nlinarith
      have hlt : (U \ S).card < n := by
        rw [Finset.card_sdiff_of_subset hSU]
        have := hSne.card_pos; have := Finset.card_le_card hSU; omega
      have hrest := ih (U \ S).card hlt rfl (Finset.sdiff_subset.trans hUT)
        (isFeasibleCover_iff.mpr ⟨hJdiff_G, hJdiff_cov⟩)
      have hSmem : S ∈ U.powerset.erase ∅ :=
        Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hSne, Finset.mem_powerset.mpr hSU⟩
      have hmin := optMinFinset_le (a := ⟨S, hSmem⟩) (f := fun S' =>
        optAdd (tsBlockCost G c ℱ haloAlg S'.1) (tsDP G c ℱ haloAlg (U \ S'.1)))
        (Finset.mem_attach _ _)
      have hHsub : H ⊆ J := fun e he => (mem_compEdges_iff.mp he).1
      have hsplit : edgeSetCost c H + edgeSetCost c (J \ H) = edgeSetCost c J := by
        rw [← edgeSetCost_union_of_disjoint c Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset hHsub]
      have hsum : (α + 1) * edgeSetCost c H + (α + 1) * edgeSetCost c (J \ H) =
          (α + 1) * edgeSetCost c J := by rw [← mul_add, hsplit]
      have hcomb := optLE_trans hmin (optAdd_mono hblk' hrest)
      rw [optAdd_some_some, hsum] at hcomb
      exact hcomb

/-- **Theorem `t:fpt` Part 2 (sharp `IsTerminalSeparable` repair, `main.tex:377-383`,
`main.tex:1070-1089`)**: for every terminal-separable disjointness-compliable family `ℱ` (`∅ ∉ ℱ`)
on a finite graph `(G, c)` with nonnegative edge costs, given an `α`-approximate (`α ≥ 1`)
restricted halo-cover oracle `haloAlg` on contracted instances of `ℱ`, whenever `ℱ` admits a
feasible cover `J_opt`, the Section 5 subset DP `tsDP` returns a feasible `ℱ`-cover `J_out` of cost
at most `(α + 1) * edgeSetCost c J_opt`. -/
theorem theorem_fpt_terminalSeparable {G : SimpleGraph V} {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e)
    {ℱ : Set (Finset V)} (hℱ : IsDisjointnessCompliable ℱ) (hempty : (∅ : Finset V) ∉ ℱ)
    (hsep : IsTerminalSeparable ℱ) {α : ℝ} (hα : 1 ≤ α)
    (haloAlg : ∀ (J : Finset (Sym2 V)) (c₀ : (edgeGraph J).ConnectedComponent),
      IsCore (residualFamily ℱ J) {c₀} → Finset (Sym2 (edgeGraph J).ConnectedComponent))
    (hhalo : ∀ (J : Finset (Sym2 V)), (∀ e ∈ J, e ∈ G.edgeSet) →
      ∀ (c₀ : (edgeGraph J).ConnectedComponent) (hc₀ : IsCore (residualFamily ℱ J) {c₀}),
        (∃ R, IsRestrictedCover (contractGraph G J) (residualFamily ℱ J) {c₀} R) →
        IsRestrictedCover (contractGraph G J) (residualFamily ℱ J) {c₀} (haloAlg J c₀ hc₀) ∧
        ∀ R, IsRestrictedCover (contractGraph G J) (residualFamily ℱ J) {c₀} R →
          edgeSetCost (contractCost G c J) (haloAlg J c₀ hc₀) ≤
            α * edgeSetCost (contractCost G c J) R)
    (hfeas : ∃ J : Finset (Sym2 V), IsFeasibleCover G ℱ J) :
    ∃ d : ℝ, tsDP G c ℱ haloAlg (terminals ℱ) = some d ∧
      ∃ J_out : Finset (Sym2 V),
        IsFeasibleCover G ℱ J_out ∧
        edgeSetCost c J_out ≤ d ∧
        ∀ J_opt : Finset (Sym2 V), IsFeasibleCover G ℱ J_opt →
          edgeSetCost c J_out ≤ (α + 1) * edgeSetCost c J_opt := by
  have hG_eq : deleteVertsGraph G (terminals ℱ \ terminals ℱ) = G := by
    ext u v
    have h1 := mem_deleteVertsGraph_edgeSet_iff (G := G) (D := terminals ℱ \ terminals ℱ)
      (e := s(u, v))
    rw [Finset.sdiff_self] at h1
    simpa [SimpleGraph.mem_edgeSet] using h1
  have hF_eq : restrictedFamily ℱ (terminals ℱ) = ℱ := by
    ext A
    rw [mem_restrictedFamily_iff, Finset.sdiff_self]
    simp
  obtain ⟨J₀, hJ₀⟩ := hfeas
  have hle0 := tsDP_approx hc hℱ hempty hα hhalo rfl Finset.Subset.rfl (by rwa [hG_eq, hF_eq])
  cases hd : tsDP G c ℱ haloAlg (terminals ℱ) with
  | none => rw [hd] at hle0; exact (optLE_none_some.mp hle0).elim
  | some d =>
    obtain ⟨J_out, hOut_feas, hOut_cost⟩ := tsDP_sound hc hsep hℱ hempty rfl Finset.Subset.rfl hd
    rw [hG_eq, hF_eq] at hOut_feas
    refine ⟨d, rfl, J_out, hOut_feas, hOut_cost, fun J_opt hOpt => ?_⟩
    have hle := tsDP_approx hc hℱ hempty hα hhalo rfl Finset.Subset.rfl (by rwa [hG_eq, hF_eq])
    rw [hd, optLE_some_some] at hle
    exact hOut_cost.trans hle

/-- Total DP transitions of `tsDP` across all `U ⊆ T` and nonempty `S ⊆ U` (plus the all-subsets
Dreyfus–Wagner table `dwTotalTransitions T`). -/
def tsDPOps (T : Finset V) : ℕ :=
  dwTotalTransitions T + ∑ U ∈ T.powerset, (U.powerset.erase ∅).card

/-- Number of `haloAlg` oracle calls made by `tsDP` (at most one per nonempty `S ⊆ T`). -/
def tsHaloCalls (T : Finset V) : ℕ :=
  (T.powerset.erase ∅).card

/-- **Running-time and oracle-call bounds for `tsDP`** (`O*(3^τ)` DP transitions and `≤ 2^τ`
`haloAlg` calls, `main.tex:380-383`):
`tsDPOps T ≤ (|V| + 1) * 3^|T| + |V|^2 * 2^|T|` and `tsHaloCalls T ≤ 2^|T|`. -/
theorem tsDP_ops_bound (T : Finset V) :
    tsDPOps T ≤ (Fintype.card V + 1) * 3 ^ T.card + (Fintype.card V) ^ 2 * 2 ^ T.card ∧
    tsHaloCalls T ≤ 2 ^ T.card := by
  constructor
  · unfold tsDPOps
    have h1 := dw_ops_bound T
    have h2 : ∑ U ∈ T.powerset, (U.powerset.erase ∅).card ≤ 3 ^ T.card := by
      calc ∑ U ∈ T.powerset, (U.powerset.erase ∅).card
          ≤ ∑ U ∈ T.powerset, U.powerset.card :=
            Finset.sum_le_sum fun U _ => Finset.card_le_card (Finset.erase_subset ∅ _)
        _ = ∑ U ∈ T.powerset, 2 ^ U.card :=
            Finset.sum_congr rfl fun U _ => Finset.card_powerset U
        _ = 3 ^ T.card := sum_powerset_two_pow T
    have h3 : Fintype.card V * 3 ^ T.card + 3 ^ T.card = (Fintype.card V + 1) * 3 ^ T.card := by
      rw [add_mul, one_mul]
    omega
  · unfold tsHaloCalls
    calc (T.powerset.erase ∅).card
        ≤ T.powerset.card := Finset.card_le_card (Finset.erase_subset ∅ _)
      _ = 2 ^ T.card := Finset.card_powerset T

end TerminalSeparableFPT

end

end Papers.arxiv_2512_20180
