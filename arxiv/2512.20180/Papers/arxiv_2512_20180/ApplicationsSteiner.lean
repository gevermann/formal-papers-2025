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

public import Papers.arxiv_2512_20180.ApplicationsGP2P
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.Linarith

/-!
# Applications of Theorem `t:main`: Quota Tree & Covering/Group Steiner Variants

Formalization of Sections 4.1–4.2 (`main.tex:784-947`) and Theorem `t:MGS` (`main.tex:354-359`)
of `arXiv:2512.20180`:

* **Multiroot Quota Tree**: Lemma `l:MQT` (`main.tex:797-817`) and terminal separability.
* **Multi-Instance Quota Tree**: disjointness-compliability, terminal separability, and single-core
  reduction (`main.tex:819-846`).
* **Multiroot Group Steiner & Multiroot Covering Steiner**: Lemma `l:MGST` (`main.tex:924-947`) and
  Theorem `t:MGS` (`main.tex:354-359`), plus terminal separability and explicit Group Steiner
  specialization (`main.tex:866-890`).

## Main definitions

* `MultirootQuotaTreeInstance.contract`, `MultirootQuotaTreeInstance.haloQuotaTree`.
* `MultiInstanceQuotaTreeInstance.contract`, `MultiInstanceQuotaTreeInstance.haloMIQT`.
* `CoveringSteinerInstance.IsFeasible`, `MultirootCoveringSteinerInstance.residualHaloCS`.

## Main results

* `quotaTree_isDisjointnessCompliable`, `mqt_isDisjointnessCompliable`, `lemma_MQT_approx`:
  Lemma `l:MQT` (`main.tex:797-817`).
* `miqt_props`, `miqt_approx_of_single_core`: Multi-Instance Quota Tree (`main.tex:819-846`).
* `mcs_props`, `theorem_MGS_approx`, `theorem_MGST_group_approx`: Lemma `l:MGST` and Theorem `t:MGS`
  (`main.tex:354-359`, `866-947`).
-/

namespace Papers.arxiv_2512_20180

public section

section MultirootQuotaTreeApplications

universe u
variable {V : Type u}

/-- Single-root Quota Tree family `{A : r ∈ A ∧ b(A) < q}` is disjointness-compliable and
excludes `∅`. -/
theorem quotaTree_isDisjointnessCompliable [DecidableEq V] (Q : QuotaTreeInstance V) :
    IsDisjointnessCompliable Q.family ∧ (∅ : Finset V) ∉ Q.family := by
  refine ⟨?_, ?_⟩
  · rw [isDisjointnessCompliable_iff]
    intro A A' hA hsub
    simp only [QuotaTreeInstance.mem_family_iff] at hA ⊢
    by_cases hr : Q.root ∈ A'
    · left
      exact ⟨hr, lt_of_le_of_lt (Finset.sum_le_sum_of_subset hsub) hA.2⟩
    · right
      exact ⟨Finset.mem_sdiff.mpr ⟨hA.1, hr⟩,
        lt_of_le_of_lt (Finset.sum_le_sum_of_subset Finset.sdiff_subset) hA.2⟩
  · rw [QuotaTreeInstance.mem_family_iff]; simp

/-- **Lemma `l:MQT` (part 1)** (`main.tex:799`) and terminal separability: the Multiroot Quota
Tree family is disjointness-compliable, excludes `∅`, and is terminal-separable (Corollary 1). -/
theorem mqt_isDisjointnessCompliable [Fintype V] [DecidableEq V]
    (I : MultirootQuotaTreeInstance V) :
    IsDisjointnessCompliable I.family ∧ (∅ : Finset V) ∉ I.family ∧
      IsTerminalSeparable I.family := by
  have hdc : IsDisjointnessCompliable I.family := by
    rw [isDisjointnessCompliable_iff]
    intro A A' hA hsub
    obtain ⟨r, hrR, hrA, hsum⟩ := (MultirootQuotaTreeInstance.mem_family_iff I).mp hA
    by_cases hr' : r ∈ A'
    · left
      exact (MultirootQuotaTreeInstance.mem_family_iff I).mpr
        ⟨r, hrR, hr', lt_of_le_of_lt (Finset.sum_le_sum_of_subset hsub) hsum⟩
    · right
      exact (MultirootQuotaTreeInstance.mem_family_iff I).mpr
        ⟨r, hrR, Finset.mem_sdiff.mpr ⟨hrA, hr'⟩,
          lt_of_le_of_lt (Finset.sum_le_sum_of_subset Finset.sdiff_subset) hsum⟩
  have hemp : (∅ : Finset V) ∉ I.family := by
    rw [MultirootQuotaTreeInstance.mem_family_iff]; simp
  have hsep : IsTerminalSeparable I.family := by
    rw [isTerminalSeparable_iff]
    intro A hA S _
    obtain ⟨r, hrR, hrA, hsum⟩ := (MultirootQuotaTreeInstance.mem_family_iff I).mp hA
    by_cases hrS : r ∈ S
    · left
      refine (MultirootQuotaTreeInstance.mem_family_iff I).mpr
        ⟨r, hrR, Finset.mem_sdiff.mpr ⟨hrA, fun h => (Finset.mem_sdiff.mp h).2 hrS⟩,
          lt_of_le_of_lt (Finset.sum_le_sum_of_subset Finset.sdiff_subset) hsum⟩
    · right
      refine (MultirootQuotaTreeInstance.mem_family_iff I).mpr
        ⟨r, hrR, Finset.mem_sdiff.mpr ⟨hrA, hrS⟩,
          lt_of_le_of_lt (Finset.sum_le_sum_of_subset Finset.sdiff_subset) hsum⟩
  exact ⟨hdc, hemp, hsep⟩

theorem mqt_terminals_subset_roots [Fintype V] (I : MultirootQuotaTreeInstance V) :
    terminals I.family ⊆ I.roots := by
  intro v hv
  rw [mem_terminals_iff, MultirootQuotaTreeInstance.mem_family_iff] at hv
  obtain ⟨r, hrR, hr_eq, _⟩ := hv
  rw [Finset.mem_singleton] at hr_eq
  exact hr_eq ▸ hrR

theorem mqt_numCores_le_roots [Fintype V] (I : MultirootQuotaTreeInstance V) :
    numCores I.family ∅ ≤ I.roots.card := by
  classical
  have ⟨hdc, hemp, _⟩ := mqt_isDisjointnessCompliable I
  rw [numCores_empty_eq_card_terminals hdc hemp]
  exact Finset.card_le_card (mqt_terminals_subset_roots I)

/-- Contracted residual Multiroot Quota Tree instance (`main.tex:808-810`). -/
noncomputable def MultirootQuotaTreeInstance.contract [Fintype V]
    (I : MultirootQuotaTreeInstance V) (J : Finset (Sym2 V)) :
    MultirootQuotaTreeInstance (edgeGraph J).ConnectedComponent where
  graph := contractGraph I.graph J
  cost := contractCost I.graph I.cost J
  charge := fun c => ∑ v ∈ compVerts J c, I.charge v
  roots := by
    classical
    exact I.roots.image (edgeGraph J).connectedComponentMk
  demand := fun c => by
    classical
    exact (compVerts J c ∩ I.roots).sup I.demand

theorem mqt_residualFamily_eq [Fintype V] (I : MultirootQuotaTreeInstance V)
    (J : Finset (Sym2 V)) :
    residualFamily I.family J = (I.contract J).family := by
  classical
  ext B
  rw [mem_residualFamily_iff, MultirootQuotaTreeInstance.mem_family_iff,
    MultirootQuotaTreeInstance.mem_family_iff]
  have hsum : ∑ v ∈ uncontract J B, I.charge v = ∑ c ∈ B, ∑ v ∈ compVerts J c, I.charge v := by
    have hEq : uncontract J B = B.biUnion (compVerts J) := by
      ext v; simp only [mem_uncontract_iff, Finset.mem_biUnion, mem_compVerts_iff]
      exact ⟨fun hv => ⟨_, hv, rfl⟩, fun ⟨_, hc, h⟩ => h ▸ hc⟩
    rw [hEq, Finset.sum_biUnion]
    intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne ((mem_compVerts_iff.mp hv₁).symm.trans (mem_compVerts_iff.mp hv₂))
  change (∃ r ∈ I.roots, r ∈ uncontract J B ∧ (∑ v ∈ uncontract J B, I.charge v) < I.demand r) ↔
    ∃ c ∈ I.roots.image (edgeGraph J).connectedComponentMk, c ∈ B ∧
      (∑ c' ∈ B, ∑ v ∈ compVerts J c', I.charge v) < (compVerts J c ∩ I.roots).sup I.demand
  rw [hsum]
  constructor
  · rintro ⟨r, hrR, hrU, hlt⟩
    let c := (edgeGraph J).connectedComponentMk r
    refine ⟨c, Finset.mem_image_of_mem _ hrR, mem_uncontract_iff.mp hrU, ?_⟩
    have hr_in : r ∈ compVerts J c ∩ I.roots :=
      Finset.mem_inter.mpr ⟨mem_compVerts_iff.mpr rfl, hrR⟩
    exact lt_of_lt_of_le hlt (Finset.le_sup hr_in)
  · rintro ⟨c, _, hcB, hlt⟩
    have hne : (compVerts J c ∩ I.roots).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sup_empty] at hlt
      simp at hlt
    obtain ⟨r, hr_in, hr_max⟩ := Finset.exists_max_image (compVerts J c ∩ I.roots) I.demand hne
    have hsup_eq : (compVerts J c ∩ I.roots).sup I.demand = I.demand r :=
      le_antisymm (Finset.sup_le fun r' hr' => hr_max r' hr') (Finset.le_sup hr_in)
    rw [hsup_eq] at hlt
    exact ⟨r, (Finset.mem_inter.mp hr_in).2,
      mem_uncontract_iff.mpr ((mem_compVerts_iff.mp (Finset.mem_inter.mp hr_in).1).symm ▸ hcB), hlt⟩

/-- Single-core Quota Tree instance for a terminal `t` of Multiroot Quota Tree
(`main.tex:812-814`). -/
noncomputable def MultirootQuotaTreeInstance.haloQuotaTree [Fintype V] [DecidableEq V]
    (I : MultirootQuotaTreeInstance V) (t : V) : QuotaTreeInstance V where
  graph := deleteVertsGraph I.graph ((terminals I.family).erase t)
  cost := I.cost
  root := t
  charge := I.charge
  quota := I.demand t

theorem mqt_restricted_iff_quotaTree [Fintype V] [DecidableEq V]
    (I : MultirootQuotaTreeInstance V) {t : V} (ht : t ∈ terminals I.family)
    {R : Finset (Sym2 V)} :
    IsRestrictedCover I.graph I.family {t} R ↔ (I.haloQuotaTree t).IsFeasible R := by
  have ⟨hdc, hemp, _⟩ := mqt_isDisjointnessCompliable I
  have htR : t ∈ I.roots := mqt_terminals_subset_roots I ht
  rw [isRestrictedCover_iff_deleteVerts hdc hemp, isFeasibleCover_iff,
    QuotaTreeInstance.isFeasible_iff]
  refine and_congr_right fun hRdel => ?_
  have ht_in_comp : t ∈ compVerts R ((edgeGraph R).connectedComponentMk t) :=
    mem_compVerts_iff.mpr rfl
  constructor
  · intro hcov
    let C := compVerts R ((edgeGraph R).connectedComponentMk t)
    by_contra hlt; push Not at hlt
    have hChalo : C ∈ haloFamily I.family {t} := by
      refine mem_haloFamily_iff.mpr ⟨(MultirootQuotaTreeInstance.mem_family_iff I).mpr
        ⟨t, htR, ht_in_comp, hlt⟩, fun C' hC' hne hsub => ?_⟩
      obtain ⟨u, rfl, huT⟩ := core_eq_singleton hdc hemp hC'
      have hut : u ≠ t := fun h => hne (by rw [h])
      have huC : u ∈ C := hsub (Finset.mem_singleton_self u)
      have hreach : (edgeGraph R).Reachable t u :=
        (SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp huC)).symm
      obtain ⟨e, heR, hue⟩ := exists_edge_inc_of_reachable_ne hreach hut
      exact (mem_deleteVertsGraph_edgeSet_iff.mp (hRdel e heR)).2 u
        (Finset.mem_erase.mpr ⟨hut, huT⟩) hue
    obtain ⟨e, heR, hecov⟩ := edgeSetCoversSet_iff.mp ((coversFamily_iff.mp hcov) C hChalo)
    obtain ⟨u, w, rfl, huC, hwC⟩ := edgeCoversSet_iff.mp hecov
    have hadj : (edgeGraph R).Adj u w := edgeGraph_adj_iff.mpr ⟨heR, fun h => hwC (h ▸ huC)⟩
    have hEq := SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    exact hwC (mem_compVerts_iff.mpr (hEq.symm.trans (mem_compVerts_iff.mp huC)))
  · intro hqt
    rw [coversFamily_iff]
    intro A hA
    obtain ⟨hAF, hAno⟩ := mem_haloFamily_iff.mp hA
    obtain ⟨r, hrR, hrA, hlt⟩ := (MultirootQuotaTreeInstance.mem_family_iff I).mp hAF
    have hrt : r = t := by
      by_contra hne
      have hrT : r ∈ terminals I.family := by
        rw [mem_terminals_iff, MultirootQuotaTreeInstance.mem_family_iff]
        refine ⟨r, hrR, Finset.mem_singleton_self r, ?_⟩
        calc ∑ v ∈ ({r} : Finset V), I.charge v ≤ ∑ v ∈ A, I.charge v :=
              Finset.sum_le_sum_of_subset (Finset.singleton_subset_iff.mpr hrA)
          _ < I.demand r := hlt
      exact hAno {r} ((isCore_singleton_iff hemp).mpr hrT)
        (fun h => hne (Finset.singleton_injective h)) (Finset.singleton_subset_iff.mpr hrA)
    subst hrt
    by_contra hnotcov
    have hCsubA : compVerts R ((edgeGraph R).connectedComponentMk r) ⊆ A := by
      intro w hw
      have hr : (edgeGraph R).Reachable r w :=
        (SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hw)).symm
      exact (mem_iff_of_reachable_of_not_covers hnotcov hr).mp hrA
    have hle : ∑ v ∈ compVerts R ((edgeGraph R).connectedComponentMk r), I.charge v ≤
        ∑ v ∈ A, I.charge v := Finset.sum_le_sum_of_subset hCsubA
    change I.demand r ≤ ∑ v ∈ compVerts R ((edgeGraph R).connectedComponentMk r), I.charge v at hqt
    omega

/-- Single-core halo oracle reduction for Multiroot Quota Tree (`main.tex:808-814`), reused by
both `lemma_MQT_approx` and `corollary_mqt_fpt`. -/
theorem mqt_halo_oracle [Fintype V] {α : ℝ}
    (qtAlg : ∀ {W : Type u} [Fintype W] [DecidableEq W], QuotaTreeInstance W → Finset (Sym2 W))
    (hqt : ∀ {W : Type u} [Fintype W] [DecidableEq W] (Q : QuotaTreeInstance W),
      (∀ e, 0 ≤ Q.cost e) → (∃ R, Q.IsFeasible R) →
        Q.IsFeasible (qtAlg Q) ∧
        ∀ R, Q.IsFeasible R → edgeSetCost Q.cost (qtAlg Q) ≤ α * edgeSetCost Q.cost R)
    (I : MultirootQuotaTreeInstance V) (hc : ∀ e, 0 ≤ I.cost e) :
    ∃ haloAlg : ∀ (J : Finset (Sym2 V)) (c₀ : (edgeGraph J).ConnectedComponent),
      IsCore (residualFamily I.family J) {c₀} → Finset (Sym2 (edgeGraph J).ConnectedComponent),
    ∀ (J : Finset (Sym2 V)), (∀ e ∈ J, e ∈ I.graph.edgeSet) →
      ∀ (c₀ : (edgeGraph J).ConnectedComponent)
        (hc₀ : IsCore (residualFamily I.family J) {c₀}),
        (∃ R, IsRestrictedCover (contractGraph I.graph J) (residualFamily I.family J) {c₀} R) →
        IsRestrictedCover (contractGraph I.graph J) (residualFamily I.family J) {c₀}
          (haloAlg J c₀ hc₀) ∧
        ∀ R, IsRestrictedCover (contractGraph I.graph J) (residualFamily I.family J) {c₀} R →
          edgeSetCost (contractCost I.graph I.cost J) (haloAlg J c₀ hc₀) ≤
            α * edgeSetCost (contractCost I.graph I.cost J) R := by
  classical
  refine ⟨fun J c₀ _ =>
    let _ : Fintype (edgeGraph J).ConnectedComponent :=
      Quotient.fintype (SimpleGraph.reachableSetoid (edgeGraph J))
    qtAlg ((I.contract J).haloQuotaTree c₀), ?_⟩
  intro J _ c₀ hc₀ hex
  let _ : Fintype (edgeGraph J).ConnectedComponent :=
    Quotient.fintype (SimpleGraph.reachableSetoid (edgeGraph J))
  have hc₀T : c₀ ∈ terminals (I.contract J).family := by
    rw [mem_terminals_iff, ← mqt_residualFamily_eq]; exact hc₀.mem
  have hiff : ∀ R, IsRestrictedCover (contractGraph I.graph J) (residualFamily I.family J)
      {c₀} R ↔ ((I.contract J).haloQuotaTree c₀).IsFeasible R := by
    intro R; rw [mqt_residualFamily_eq]
    exact mqt_restricted_iff_quotaTree (I.contract J) hc₀T
  have hqt_feas : ∃ R, ((I.contract J).haloQuotaTree c₀).IsFeasible R := by
    obtain ⟨R, hR⟩ := hex; exact ⟨R, (hiff R).mp hR⟩
  have hspec := hqt ((I.contract J).haloQuotaTree c₀) (contractCost_nonneg hc J) hqt_feas
  exact ⟨(hiff _).mpr hspec.1, fun R hR => hspec.2 R ((hiff R).mp hR)⟩

private theorem log_approx_mono {V : Type*} {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e)
    {α : ℝ} {k m : ℕ} (hm : 1 ≤ m) (hkm : k ≤ m) {J_out J_opt : Finset (Sym2 V)}
    (h1 : edgeSetCost c J_out ≤ (α + max α 2 * Real.log (k : ℝ)) * edgeSetCost c J_opt) :
    edgeSetCost c J_out ≤ (α + max α 2 * Real.log (m : ℝ)) * edgeSetCost c J_opt := by
  have hlog_le : Real.log (k : ℝ) ≤ Real.log (m : ℝ) := by
    by_cases h0 : k = 0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (Nat.one_le_cast.mpr hm)
    · exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hkm)
  have hopt_nn : 0 ≤ edgeSetCost c J_opt := edgeSetCost_nonneg hc J_opt
  have hρ_nn : 0 ≤ max α 2 := le_trans (by norm_num) (le_max_right α 2)
  have hfac := add_le_add (le_refl α) (mul_le_mul_of_nonneg_left hlog_le hρ_nn)
  exact h1.trans (mul_le_mul_of_nonneg_right hfac hopt_nn)

/-- **Lemma `l:MQT`** (`main.tex:797-817`): given any `α`-approximate Quota Tree algorithm
(`α ≥ 1`; for `α = 3`, ratio `3 * (Real.log |R| + 1)`), Algorithm `alg:a` solves Multiroot Quota
Tree with approximation ratio `α + max α 2 * Real.log |R|`. -/
theorem lemma_MQT_approx [Finite V] {α : ℝ} (hα : 1 ≤ α)
    (qtAlg : ∀ {W : Type u} [Fintype W] [DecidableEq W], QuotaTreeInstance W → Finset (Sym2 W))
    (hqt : ∀ {W : Type u} [Fintype W] [DecidableEq W] (Q : QuotaTreeInstance W),
      (∀ e, 0 ≤ Q.cost e) → (∃ R, Q.IsFeasible R) →
        Q.IsFeasible (qtAlg Q) ∧
        ∀ R, Q.IsFeasible R → edgeSetCost Q.cost (qtAlg Q) ≤ α * edgeSetCost Q.cost R)
    (I : MultirootQuotaTreeInstance V) (hc : ∀ e, 0 ≤ I.cost e)
    (hR_pos : 1 ≤ I.roots.card)
    (hfeas : ∃ J : Finset (Sym2 V), IsFeasibleCover I.graph I.family J) :
    ∃ J_out : Finset (Sym2 V),
      IsFeasibleCover I.graph I.family J_out ∧
      ∀ J_opt : Finset (Sym2 V), IsFeasibleCover I.graph I.family J_opt →
        edgeSetCost I.cost J_out ≤
          (α + max α 2 * Real.log (I.roots.card : ℝ)) * edgeSetCost I.cost J_opt := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have ⟨hdc, hemp, _⟩ := mqt_isDisjointnessCompliable I
  obtain ⟨haloAlg, hhalo⟩ := mqt_halo_oracle qtAlg hqt I hc
  obtain ⟨hOut_cov, hOut_le⟩ := spiderCoveringAlg_approx hc hdc hemp hα haloAlg hhalo hfeas
  refine ⟨spiderCoveringAlg I.graph I.cost hc I.family haloAlg, hOut_cov, fun J_opt hJ_opt => ?_⟩
  exact log_approx_mono hc hR_pos (mqt_numCores_le_roots I) (hOut_le J_opt hJ_opt)

theorem miqt_isDisjointnessCompliable [Fintype V] [DecidableEq V] {ι : Type*}
    (I : MultiInstanceQuotaTreeInstance V ι) :
    IsDisjointnessCompliable I.family ∧ (∅ : Finset V) ∉ I.family ∧
      IsTerminalSeparable I.family := by
  have hdc : IsDisjointnessCompliable I.family := by
    rw [isDisjointnessCompliable_iff]
    intro A A' hA hsub
    obtain ⟨i, hiA, hsum⟩ := (MultiInstanceQuotaTreeInstance.mem_family_iff I).mp hA
    by_cases hi' : I.root i ∈ A'
    · left
      exact (MultiInstanceQuotaTreeInstance.mem_family_iff I).mpr
        ⟨i, hi', lt_of_le_of_lt (Finset.sum_le_sum_of_subset hsub) hsum⟩
    · right
      exact (MultiInstanceQuotaTreeInstance.mem_family_iff I).mpr
        ⟨i, Finset.mem_sdiff.mpr ⟨hiA, hi'⟩,
          lt_of_le_of_lt (Finset.sum_le_sum_of_subset Finset.sdiff_subset) hsum⟩
  have hemp : (∅ : Finset V) ∉ I.family := by
    rw [MultiInstanceQuotaTreeInstance.mem_family_iff]; simp
  have hsep : IsTerminalSeparable I.family := by
    rw [isTerminalSeparable_iff]
    intro A hA S _
    obtain ⟨i, hiA, hsum⟩ := (MultiInstanceQuotaTreeInstance.mem_family_iff I).mp hA
    by_cases hiS : I.root i ∈ S
    · left
      exact (MultiInstanceQuotaTreeInstance.mem_family_iff I).mpr
        ⟨i, Finset.mem_sdiff.mpr ⟨hiA, fun h => (Finset.mem_sdiff.mp h).2 hiS⟩,
          lt_of_le_of_lt (Finset.sum_le_sum_of_subset Finset.sdiff_subset) hsum⟩
    · right
      exact (MultiInstanceQuotaTreeInstance.mem_family_iff I).mpr
        ⟨i, Finset.mem_sdiff.mpr ⟨hiA, hiS⟩,
          lt_of_le_of_lt (Finset.sum_le_sum_of_subset Finset.sdiff_subset) hsum⟩
  exact ⟨hdc, hemp, hsep⟩

/-- **Multi-Instance Quota Tree** (`main.tex:819-846`): its set family is disjointness-compliable,
excludes `∅`, is terminal-separable, and has at most `q = |ι|` initial cores. -/
theorem miqt_props [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι]
    (I : MultiInstanceQuotaTreeInstance V ι) :
    IsDisjointnessCompliable I.family ∧ (∅ : Finset V) ∉ I.family ∧
      IsTerminalSeparable I.family ∧ numCores I.family ∅ ≤ Fintype.card ι := by
  classical
  have ⟨hdc, hemp, hsep⟩ := miqt_isDisjointnessCompliable I
  have hcores : numCores I.family ∅ ≤ Fintype.card ι := by
    rw [numCores_empty_eq_card_terminals hdc hemp]
    have hsub : terminals I.family ⊆ Finset.univ.image I.root := by
      intro v hv
      rw [mem_terminals_iff, MultiInstanceQuotaTreeInstance.mem_family_iff] at hv
      obtain ⟨i, hi, _⟩ := hv
      rw [Finset.mem_singleton] at hi
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  exact ⟨hdc, hemp, hsep, hcores⟩

/-- Contracted residual Multi-Instance Quota Tree instance (`main.tex:838-839`). -/
noncomputable def MultiInstanceQuotaTreeInstance.contract [Fintype V] {ι : Type*}
    (I : MultiInstanceQuotaTreeInstance V ι) (J : Finset (Sym2 V)) :
    MultiInstanceQuotaTreeInstance (edgeGraph J).ConnectedComponent ι where
  graph := contractGraph I.graph J
  cost := contractCost I.graph I.cost J
  charge := fun i c => ∑ v ∈ compVerts J c, I.charge i v
  root := fun i => (edgeGraph J).connectedComponentMk (I.root i)
  quota := I.quota

theorem miqt_residualFamily_eq [Fintype V] {ι : Type*} (I : MultiInstanceQuotaTreeInstance V ι)
    (J : Finset (Sym2 V)) :
    residualFamily I.family J = (I.contract J).family := by
  classical
  ext B
  rw [mem_residualFamily_iff, MultiInstanceQuotaTreeInstance.mem_family_iff,
    MultiInstanceQuotaTreeInstance.mem_family_iff]
  have hsum : ∀ i, ∑ v ∈ uncontract J B, I.charge i v =
      ∑ c ∈ B, ∑ v ∈ compVerts J c, I.charge i v := by
    intro i
    have hEq : uncontract J B = B.biUnion (compVerts J) := by
      ext v; simp only [mem_uncontract_iff, Finset.mem_biUnion, mem_compVerts_iff]
      exact ⟨fun hv => ⟨_, hv, rfl⟩, fun ⟨_, hc, h⟩ => h ▸ hc⟩
    rw [hEq, Finset.sum_biUnion]
    intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne ((mem_compVerts_iff.mp hv₁).symm.trans (mem_compVerts_iff.mp hv₂))
  refine exists_congr fun i => ?_
  rw [mem_uncontract_iff, hsum i]
  rfl

/-- Single-root Multi-Instance Quota Tree instance corresponding to a single terminal `t`
(`main.tex:840-845`): all active indices have root `t`, on `G \ (T \ {t})`. -/
noncomputable def MultiInstanceQuotaTreeInstance.haloMIQT [Fintype V] [DecidableEq V] {ι : Type*}
    (I : MultiInstanceQuotaTreeInstance V ι) (t : V) :
    MultiInstanceQuotaTreeInstance V ι where
  graph := deleteVertsGraph I.graph ((terminals I.family).erase t)
  cost := I.cost
  charge := I.charge
  root := fun _ => t
  quota := fun i => if I.root i = t then I.quota i else 0

theorem miqt_restricted_iff_haloMIQT [Fintype V] [DecidableEq V] {ι : Type*}
    (I : MultiInstanceQuotaTreeInstance V ι) {t : V} {R : Finset (Sym2 V)} :
    IsRestrictedCover I.graph I.family {t} R ↔
      IsFeasibleCover (I.haloMIQT t).graph (I.haloMIQT t).family R := by
  have ⟨hdc, hemp, _⟩ := miqt_isDisjointnessCompliable I
  rw [isRestrictedCover_iff_deleteVerts hdc hemp, isFeasibleCover_iff, isFeasibleCover_iff]
  refine and_congr_right fun hRdel => ?_
  rw [coversFamily_iff, coversFamily_iff]
  constructor
  · intro hcov A hA
    obtain ⟨i, htA, hlt⟩ := (MultiInstanceQuotaTreeInstance.mem_family_iff (I.haloMIQT t)).mp hA
    change t ∈ A at htA
    change ∑ v ∈ A, I.charge i v < (if I.root i = t then I.quota i else 0) at hlt
    have hri : I.root i = t := by
      by_contra hne
      simp [hne] at hlt
    simp only [hri, ↓reduceIte] at hlt
    let D := (terminals I.family).erase t
    let A' := A \ D
    have hA'_halo : A' ∈ haloFamily I.family {t} := by
      refine mem_haloFamily_iff.mpr ⟨(MultiInstanceQuotaTreeInstance.mem_family_iff I).mpr
        ⟨i, Finset.mem_sdiff.mpr ⟨hri ▸ htA, fun h => (Finset.mem_erase.mp h).1 hri⟩,
          lt_of_le_of_lt (Finset.sum_le_sum_of_subset Finset.sdiff_subset) hlt⟩,
        fun C' hC' hne hsub => ?_⟩
      obtain ⟨u, rfl, huT⟩ := core_eq_singleton hdc hemp hC'
      have hut : u ≠ t := fun h => hne (by rw [h])
      exact (Finset.mem_sdiff.mp (hsub (Finset.mem_singleton_self u))).2
        (Finset.mem_erase.mpr ⟨hut, huT⟩)
    obtain ⟨e, heR, hcov'⟩ := edgeSetCoversSet_iff.mp (hcov A' hA'_halo)
    obtain ⟨u, w, rfl, huA', hwA'⟩ := edgeCoversSet_iff.mp hcov'
    have huA : u ∈ A := (Finset.mem_sdiff.mp huA').1
    have hwD : w ∉ D := fun hw =>
      (mem_deleteVertsGraph_edgeSet_iff.mp (hRdel s(u, w) heR)).2 w hw (Sym2.mem_mk_right u w)
    have hwA : w ∉ A := fun hw => hwA' (Finset.mem_sdiff.mpr ⟨hw, hwD⟩)
    exact edgeSetCoversSet_iff.mpr ⟨s(u, w), heR, edgeCoversSet_iff.mpr ⟨u, w, rfl, huA, hwA⟩⟩
  · intro hcov A hA
    obtain ⟨hAF, hAno⟩ := mem_haloFamily_iff.mp hA
    obtain ⟨i, hiA, hlt⟩ := (MultiInstanceQuotaTreeInstance.mem_family_iff I).mp hAF
    have hri : I.root i = t := by
      by_contra hne
      have hiT : I.root i ∈ terminals I.family := by
        rw [mem_terminals_iff, MultiInstanceQuotaTreeInstance.mem_family_iff]
        refine ⟨i, Finset.mem_singleton_self _, ?_⟩
        calc ∑ v ∈ ({I.root i} : Finset V), I.charge i v ≤ ∑ v ∈ A, I.charge i v :=
              Finset.sum_le_sum_of_subset (Finset.singleton_subset_iff.mpr hiA)
          _ < I.quota i := hlt
      exact hAno {I.root i} ((isCore_singleton_iff hemp).mpr hiT)
        (fun h => hne (Finset.singleton_injective h)) (Finset.singleton_subset_iff.mpr hiA)
    have hA_halo : A ∈ (I.haloMIQT t).family := by
      rw [MultiInstanceQuotaTreeInstance.mem_family_iff]
      refine ⟨i, hri ▸ hiA, ?_⟩
      change ∑ v ∈ A, I.charge i v < if I.root i = t then I.quota i else 0
      simpa [hri] using hlt
    exact hcov A hA_halo

/-- **Multi-Instance Quota Tree single-core reduction** (`main.tex:844-845`): given any
`α`-approximate algorithm (`α ≥ 1`) for single-root Multi-Instance Quota Tree, Algorithm `alg:a`
achieves approximation ratio `α + max α 2 * Real.log q` (hence `≤ α * (Real.log q + 1)` when
`α ≥ 2`), where `q = Fintype.card ι`. -/
theorem miqt_approx_of_single_core [Finite V] {ι : Type*} [Fintype ι] {α : ℝ} (hα : 1 ≤ α)
    (srAlg : ∀ {W : Type u} [Fintype W] [DecidableEq W],
      MultiInstanceQuotaTreeInstance W ι → Finset (Sym2 W))
    (hsr : ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (Q : MultiInstanceQuotaTreeInstance W ι),
      (∀ e, 0 ≤ Q.cost e) → (∃ r₀ : W, ∀ i, Q.root i = r₀) →
      (∃ R, IsFeasibleCover Q.graph Q.family R) →
        IsFeasibleCover Q.graph Q.family (srAlg Q) ∧
        ∀ R, IsFeasibleCover Q.graph Q.family R →
          edgeSetCost Q.cost (srAlg Q) ≤ α * edgeSetCost Q.cost R)
    (I : MultiInstanceQuotaTreeInstance V ι) (hc : ∀ e, 0 ≤ I.cost e)
    (hq_pos : 1 ≤ Fintype.card ι)
    (hfeas : ∃ J : Finset (Sym2 V), IsFeasibleCover I.graph I.family J) :
    ∃ J_out : Finset (Sym2 V),
      IsFeasibleCover I.graph I.family J_out ∧
      ∀ J_opt : Finset (Sym2 V), IsFeasibleCover I.graph I.family J_opt →
        edgeSetCost I.cost J_out ≤
          (α + max α 2 * Real.log (Fintype.card ι : ℝ)) * edgeSetCost I.cost J_opt := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have ⟨hdc, hemp, _, hcores_le⟩ := miqt_props I
  let haloAlg : ∀ (J : Finset (Sym2 V)) (c₀ : (edgeGraph J).ConnectedComponent),
      IsCore (residualFamily I.family J) {c₀} → Finset (Sym2 (edgeGraph J).ConnectedComponent) :=
    fun J c₀ _ =>
      let _ : Fintype (edgeGraph J).ConnectedComponent :=
        Quotient.fintype (SimpleGraph.reachableSetoid (edgeGraph J))
      srAlg ((I.contract J).haloMIQT c₀)
  have hhalo : ∀ (J : Finset (Sym2 V)) (_hJG : ∀ e ∈ J, e ∈ I.graph.edgeSet)
      (c₀ : (edgeGraph J).ConnectedComponent)
      (hc₀ : IsCore (residualFamily I.family J) {c₀}),
      (∃ R, IsRestrictedCover (contractGraph I.graph J) (residualFamily I.family J) {c₀} R) →
      IsRestrictedCover (contractGraph I.graph J) (residualFamily I.family J) {c₀}
        (haloAlg J c₀ hc₀) ∧
      ∀ R, IsRestrictedCover (contractGraph I.graph J) (residualFamily I.family J) {c₀} R →
        edgeSetCost (contractCost I.graph I.cost J) (haloAlg J c₀ hc₀) ≤
          α * edgeSetCost (contractCost I.graph I.cost J) R := by
    intro J _ c₀ hc₀ hex
    let _ : Fintype (edgeGraph J).ConnectedComponent :=
      Quotient.fintype (SimpleGraph.reachableSetoid (edgeGraph J))
    have hiff : ∀ R, IsRestrictedCover (contractGraph I.graph J) (residualFamily I.family J)
        {c₀} R ↔ IsFeasibleCover ((I.contract J).haloMIQT c₀).graph
          ((I.contract J).haloMIQT c₀).family R := by
      intro R; rw [miqt_residualFamily_eq]
      exact miqt_restricted_iff_haloMIQT (I.contract J)
    have hsr_feas : ∃ R, IsFeasibleCover ((I.contract J).haloMIQT c₀).graph
        ((I.contract J).haloMIQT c₀).family R := by
      obtain ⟨R, hR⟩ := hex; exact ⟨R, (hiff R).mp hR⟩
    have hspec := hsr ((I.contract J).haloMIQT c₀) (contractCost_nonneg hc J) ⟨c₀, fun _ => rfl⟩
      hsr_feas
    exact ⟨(hiff _).mpr hspec.1, fun R hR => hspec.2 R ((hiff R).mp hR)⟩
  obtain ⟨hOut_cov, hOut_le⟩ := spiderCoveringAlg_approx hc hdc hemp hα haloAlg hhalo hfeas
  refine ⟨spiderCoveringAlg I.graph I.cost hc I.family haloAlg, hOut_cov, fun J_opt hJ_opt => ?_⟩
  exact log_approx_mono hc hq_pos hcores_le (hOut_le J_opt hJ_opt)

end MultirootQuotaTreeApplications

section MultirootCoveringSteinerApplications

variable {V : Type*}

/-- Feasible solution to single-root **Covering Steiner** (`main.tex:189-191`):
`J ⊆ E(G)` such that the connected component of `r` in `(V, J)` contains at least `k_X` vertices
from every group `X ∈ 𝒳`. -/
def CoveringSteinerInstance.IsFeasible [Fintype V] [DecidableEq V]
    (I : CoveringSteinerInstance V) (J : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ J, e ∈ I.graph.edgeSet) ∧
    ∀ X ∈ I.groups, I.demand X ≤
      (compVerts J ((edgeGraph J).connectedComponentMk I.root) ∩ X).card

theorem CoveringSteinerInstance.isFeasible_iff [Fintype V] [DecidableEq V]
    (I : CoveringSteinerInstance V) {J : Finset (Sym2 V)} :
    I.IsFeasible J ↔
      (∀ e ∈ J, e ∈ I.graph.edgeSet) ∧
        ∀ X ∈ I.groups, I.demand X ≤
          (compVerts J ((edgeGraph J).connectedComponentMk I.root) ∩ X).card := Iff.rfl

/-- **Lemma `l:MGST` (part 1)** (`main.tex:925`) and terminal separability: the Multiroot Covering
Steiner family (and hence Multiroot Group Steiner) is disjointness-compliable, excludes `∅`, is
terminal-separable (enabling Corollary 2), and has at most `|R|` initial cores. -/
theorem mcs_props [Fintype V] [DecidableEq V] (I : MultirootCoveringSteinerInstance V) :
    IsDisjointnessCompliable I.family ∧ (∅ : Finset V) ∉ I.family ∧
      IsTerminalSeparable I.family ∧ numCores I.family ∅ ≤ I.roots.card := by
  have hdc : IsDisjointnessCompliable I.family := by
    rw [isDisjointnessCompliable_iff]
    intro A A' hA hsub
    obtain ⟨r, hrR, hrA, X, hXg, hlt⟩ := (MultirootCoveringSteinerInstance.mem_family_iff I).mp hA
    by_cases hr' : r ∈ A'
    · left
      exact (MultirootCoveringSteinerInstance.mem_family_iff I).mpr
        ⟨r, hrR, hr', X, hXg,
          lt_of_le_of_lt (Finset.card_le_card (Finset.inter_subset_inter_right hsub)) hlt⟩
    · right
      exact (MultirootCoveringSteinerInstance.mem_family_iff I).mpr
        ⟨r, hrR, Finset.mem_sdiff.mpr ⟨hrA, hr'⟩, X, hXg,
          lt_of_le_of_lt
            (Finset.card_le_card (Finset.inter_subset_inter_right Finset.sdiff_subset)) hlt⟩
  have hemp : (∅ : Finset V) ∉ I.family := by
    rw [MultirootCoveringSteinerInstance.mem_family_iff]; simp
  have hsep : IsTerminalSeparable I.family := by
    rw [isTerminalSeparable_iff]
    intro A hA S _
    obtain ⟨r, hrR, hrA, X, hXg, hlt⟩ := (MultirootCoveringSteinerInstance.mem_family_iff I).mp hA
    by_cases hrS : r ∈ S
    · left
      exact (MultirootCoveringSteinerInstance.mem_family_iff I).mpr
        ⟨r, hrR, Finset.mem_sdiff.mpr ⟨hrA, fun h => (Finset.mem_sdiff.mp h).2 hrS⟩, X, hXg,
          lt_of_le_of_lt
            (Finset.card_le_card (Finset.inter_subset_inter_right Finset.sdiff_subset)) hlt⟩
    · right
      exact (MultirootCoveringSteinerInstance.mem_family_iff I).mpr
        ⟨r, hrR, Finset.mem_sdiff.mpr ⟨hrA, hrS⟩, X, hXg,
          lt_of_le_of_lt
            (Finset.card_le_card (Finset.inter_subset_inter_right Finset.sdiff_subset)) hlt⟩
  have hcores : numCores I.family ∅ ≤ I.roots.card := by
    rw [numCores_empty_eq_card_terminals hdc hemp]
    have hsub : terminals I.family ⊆ I.roots := by
      intro v hv
      rw [mem_terminals_iff, MultirootCoveringSteinerInstance.mem_family_iff] at hv
      obtain ⟨r, hrR, hreq, _⟩ := hv
      rw [Finset.mem_singleton] at hreq
      exact hreq ▸ hrR
    exact Finset.card_le_card hsub
  exact ⟨hdc, hemp, hsep, hcores⟩

/-- Uncontracted zero-cost-`J` single-root Covering Steiner instance for a residual core `c₀` of
`MultirootCoveringSteinerInstance` (`main.tex:939-945`). -/
noncomputable def MultirootCoveringSteinerInstance.residualHaloCS [Fintype V] [DecidableEq V]
    (I : MultirootCoveringSteinerInstance V) (J : Finset (Sym2 V))
    (c₀ : (edgeGraph J).ConnectedComponent) : CoveringSteinerInstance V := by
  classical
  let _ : Fintype (edgeGraph J).ConnectedComponent :=
    Quotient.fintype (SimpleGraph.reachableSetoid (edgeGraph J))
  let otherCores : Finset (edgeGraph J).ConnectedComponent :=
    (terminals (residualFamily I.family J)).erase c₀
  let forbid : Finset V := uncontract J otherCores
  let rootVert : V := c₀.exists_rep.choose
  let localRoots : Finset V := compVerts J c₀ ∩ I.roots
  exact
    { graph := deleteVertsGraph I.graph forbid
      cost := fun e => if e ∈ J then 0 else I.cost e
      root := rootVert
      groups := localRoots.biUnion I.groups
      demand := fun X => localRoots.sup (fun r => if X ∈ I.groups r then I.demand r X else 0) }

/-- Single-core halo oracle reduction for Multiroot Covering Steiner (`main.tex:939-945`), reused by
both the `(α + max α 2 * log |R|)`-approximation (`theorem_MGS_approx`) and the `O*(3^|R|)`
`(α + 1)`-approximation (`corollary_mcs_fpt`). -/
theorem mcs_halo_oracle [Fintype V] [DecidableEq V] {α : ℝ} (hα : 1 ≤ α)
    (I : MultirootCoveringSteinerInstance V) (hc : ∀ e, 0 ≤ I.cost e)
    (csAlg : CoveringSteinerInstance V → Finset (Sym2 V))
    (hcs : ∀ (Q : CoveringSteinerInstance V),
      Q.graph ≤ I.graph →
      (∀ e, 0 ≤ Q.cost e) →
      Q.groups ⊆ I.roots.biUnion I.groups →
      (∀ X ∈ Q.groups, Q.demand X ≤ I.roots.sup (fun r => I.demand r X)) →
      (∃ R, Q.IsFeasible R) →
        Q.IsFeasible (csAlg Q) ∧
        ∀ R, Q.IsFeasible R → edgeSetCost Q.cost (csAlg Q) ≤ α * edgeSetCost Q.cost R) :
    ∀ (J : Finset (Sym2 V)), (∀ e ∈ J, e ∈ I.graph.edgeSet) →
      ∀ (c₀ : (edgeGraph J).ConnectedComponent),
      IsCore (residualFamily I.family J) {c₀} →
      (∃ R, IsRestrictedCover (contractGraph I.graph J) (residualFamily I.family J) {c₀} R) →
      IsRestrictedCover (contractGraph I.graph J) (residualFamily I.family J) {c₀}
        (projectEdgeSet J (csAlg (I.residualHaloCS J c₀))) ∧
      ∀ R, IsRestrictedCover (contractGraph I.graph J) (residualFamily I.family J) {c₀} R →
        edgeSetCost (contractCost I.graph I.cost J)
          (projectEdgeSet J (csAlg (I.residualHaloCS J c₀))) ≤
          α * edgeSetCost (contractCost I.graph I.cost J) R := by
  classical
  have ⟨hdc, hemp, _, _⟩ := mcs_props I
  intro J hJG c₀ hc₀ hex
  let _ : Fintype (edgeGraph J).ConnectedComponent :=
    Quotient.fintype (SimpleGraph.reachableSetoid (edgeGraph J))
  have hres_dc := residualFamily_isDisjointnessCompliable hdc J
  have hres_emp : (∅ : Finset (edgeGraph J).ConnectedComponent) ∉ residualFamily I.family J := by
    rw [mem_residualFamily_iff]
    have hEq : uncontract J (∅ : Finset (edgeGraph J).ConnectedComponent) = ∅ := by
      ext v; simp [mem_uncontract_iff]
    rw [hEq]; exact hemp
  let Q := I.residualHaloCS J c₀
  let otherCores : Finset (edgeGraph J).ConnectedComponent :=
    (terminals (residualFamily I.family J)).erase c₀
  let forbid : Finset V := uncontract J otherCores
  let rootVert : V := c₀.exists_rep.choose
  have hQ_graph : Q.graph = deleteVertsGraph I.graph forbid := rfl
  have hQ_cost : ∀ e, Q.cost e = if e ∈ J then 0 else I.cost e := fun _ => rfl
  have hQ_root : Q.root = rootVert := rfl
  have hQ_groups : Q.groups = (compVerts J c₀ ∩ I.roots).biUnion I.groups := rfl
  have hQ_demand : ∀ X, Q.demand X = (compVerts J c₀ ∩ I.roots).sup
      (fun r => if X ∈ I.groups r then I.demand r X else 0) := fun _ => rfl
  have hroot_rep : (edgeGraph J).connectedComponentMk rootVert = c₀ := c₀.exists_rep.choose_spec
  have hroot_not_forbid : rootVert ∉ forbid := by
    intro hf
    have h1 := mem_uncontract_iff.mp hf
    rw [hroot_rep] at h1
    exact (Finset.mem_erase.mp h1).1 rfl
  have hQ_sub : Q.graph ≤ I.graph := by
    rw [hQ_graph]
    intro u v hadj
    exact I.graph.mem_edgeSet.mp (mem_deleteVertsGraph_edgeSet_iff.mp
      ((deleteVertsGraph I.graph forbid).mem_edgeSet.mpr hadj)).1
  have hQ_cost_nn : ∀ e, 0 ≤ Q.cost e := fun e => by
    rw [hQ_cost]
    split_ifs
    · exact le_rfl
    · exact hc e
  have hQ_groups_sub : Q.groups ⊆ I.roots.biUnion I.groups := by
    rw [hQ_groups]
    intro X hX
    obtain ⟨r, hr, hXr⟩ := Finset.mem_biUnion.mp hX
    exact Finset.mem_biUnion.mpr ⟨r, (Finset.mem_inter.mp hr).2, hXr⟩
  have hQ_dem_le : ∀ X ∈ Q.groups, Q.demand X ≤ I.roots.sup (fun r => I.demand r X) := by
    intro X _
    rw [hQ_demand]
    refine Finset.sup_le fun r hr => ?_
    split_ifs
    · exact Finset.le_sup (f := fun r => I.demand r X) (Finset.mem_inter.mp hr).2
    · exact Nat.zero_le _
  -- Forward direction: any restricted `ℱ^J({c₀})`-cover `R` lifts to a feasible `Q`-solution
  -- of `Q.cost` at most `contractCost R`.
  have hlift_feas : ∀ R : Finset (Sym2 (edgeGraph J).ConnectedComponent),
      IsRestrictedCover (contractGraph I.graph J) (residualFamily I.family J) {c₀} R →
      ∃ S_V : Finset (Sym2 V), Q.IsFeasible S_V ∧
        edgeSetCost Q.cost S_V ≤ edgeSetCost (contractCost I.graph I.cost J) R := by
    intro R hR
    rw [isRestrictedCover_iff_deleteVerts hres_dc hres_emp, isFeasibleCover_iff] at hR
    obtain ⟨hR_del, hR_cov⟩ := hR
    have hR_G : ∀ e' ∈ R, e' ∈ (contractGraph I.graph J).edgeSet := fun e' he' =>
      (mem_deleteVertsGraph_edgeSet_iff.mp (hR_del e' he')).1
    let S_lift : Finset (Sym2 V) := R.image (liftEdge I.graph I.cost J)
    let J_safe : Finset (Sym2 V) := J.filter (fun e => ∀ v ∈ forbid, v ∉ e)
    let S_V : Finset (Sym2 V) := S_lift ∪ J_safe
    have hS_lift_avoid : ∀ e ∈ S_lift, ∀ v ∈ forbid, v ∉ e := by
      intro e he v hv hve
      obtain ⟨e', he'R, rfl⟩ := Finset.mem_image.mp he
      have hmap := map_liftEdge (c := I.cost) (hR_G e' he'R)
      have hcomp_in : (edgeGraph J).connectedComponentMk v ∈ e' := by
        rw [← hmap]; exact Sym2.mem_map.mpr ⟨v, hve, rfl⟩
      exact (mem_deleteVertsGraph_edgeSet_iff.mp (hR_del e' he'R)).2 _ (mem_uncontract_iff.mp hv)
        hcomp_in
    have hS_V_G : ∀ e ∈ S_V, e ∈ Q.graph.edgeSet := by
      intro e he
      rw [hQ_graph, mem_deleteVertsGraph_edgeSet_iff]
      rcases Finset.mem_union.mp he with h1 | h2
      · obtain ⟨e', he'R, rfl⟩ := Finset.mem_image.mp h1
        exact ⟨liftEdge_mem_edgeSet (hR_G e' he'R), hS_lift_avoid _ h1⟩
      · exact ⟨hJG e (Finset.mem_filter.mp h2).1, (Finset.mem_filter.mp h2).2⟩
    have hcomp_no_forbid : ∀ v ∈ compVerts S_V ((edgeGraph S_V).connectedComponentMk rootVert),
        v ∉ forbid := by
      intro v hv
      have hr : (edgeGraph S_V).Reachable rootVert v :=
        (SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hv)).symm
      obtain ⟨p⟩ := hr
      have hlast_nf : ∀ {x y : V} (q : (edgeGraph S_V).Walk x y), x ∉ forbid → y ∉ forbid := by
        intro x y q
        induction q with
        | nil => exact id
        | @cons u w z huw _ ihq =>
          intro _
          have hmemG := hS_V_G s(u, w) (edgeGraph_adj_iff.mp huw).1
          rw [hQ_graph, mem_deleteVertsGraph_edgeSet_iff] at hmemG
          exact ihq (fun hw => hmemG.2 w hw (Sym2.mem_mk_right u w))
      exact hlast_nf p hroot_not_forbid
    let K := compVerts S_V ((edgeGraph S_V).connectedComponentMk rootVert)
    let B : Finset (edgeGraph J).ConnectedComponent :=
      Finset.univ.filter (fun c' => c' ∉ otherCores ∧ ∃ v ∈ compVerts J c', v ∈ K)
    have hJ_to_SV : ∀ {x y : V}, (edgeGraph J).Reachable x y →
        (edgeGraph J).connectedComponentMk y ∉ otherCores → (edgeGraph S_V).Reachable x y := by
      intro x y ⟨p⟩
      induction p with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons a b d hab q ih =>
        intro hnotother
        have ha_eq : (edgeGraph J).connectedComponentMk a =
            (edgeGraph J).connectedComponentMk d :=
          SimpleGraph.ConnectedComponent.eq.mpr
            (SimpleGraph.Reachable.trans hab.reachable ⟨q⟩)
        have hb_eq : (edgeGraph J).connectedComponentMk b =
            (edgeGraph J).connectedComponentMk d :=
          SimpleGraph.ConnectedComponent.eq.mpr ⟨q⟩
        have hab_safe : s(a, b) ∈ J_safe := by
          refine Finset.mem_filter.mpr ⟨(edgeGraph_adj_iff.mp hab).1, fun z hz hze => ?_⟩
          rw [Sym2.mem_iff] at hze
          rcases hze with rfl | rfl
          · exact hnotother (ha_eq ▸ mem_uncontract_iff.mp hz)
          · exact hnotother (hb_eq ▸ mem_uncontract_iff.mp hz)
        have hadj : (edgeGraph S_V).Adj a b :=
          edgeGraph_adj_iff.mpr ⟨Finset.mem_union_right _ hab_safe, hab.ne⟩
        exact hadj.reachable.trans (ih hnotother)
    have hK_eq_uncontract : K = uncontract J B := by
      ext v
      rw [mem_uncontract_iff]
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hvK
        refine ⟨fun hother => hcomp_no_forbid v hvK (mem_uncontract_iff.mpr hother),
          v, mem_compVerts_iff.mpr rfl, hvK⟩
      · rintro ⟨hnotother, w, hwC, hwK⟩
        have hrJ : (edgeGraph J).Reachable w v :=
          SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hwC)
        exact mem_compVerts_iff.mpr
          ((SimpleGraph.ConnectedComponent.eq.mpr (hJ_to_SV hrJ hnotother)).symm.trans
            (mem_compVerts_iff.mp hwK))
    have hR_not_cov_B : ¬ EdgeSetCoversSet R B := by
      intro hcov
      obtain ⟨e', he'R, hce'⟩ := edgeSetCoversSet_iff.mp hcov
      obtain ⟨c₁, c₂, rfl, hc₁B, hc₂B⟩ := edgeCoversSet_iff.mp hce'
      have he'G := hR_G s(c₁, c₂) he'R
      have hmap := map_liftEdge (c := I.cost) he'G
      have hlift_mem : liftEdge I.graph I.cost J s(c₁, c₂) ∈ S_V :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ he'R)
      have hlift_G : liftEdge I.graph I.cost J s(c₁, c₂) ∈ I.graph.edgeSet :=
        liftEdge_mem_edgeSet he'G
      generalize hL : liftEdge I.graph I.cost J s(c₁, c₂) = e at hmap hlift_mem hlift_G
      induction e using Sym2.ind with
      | _ u w =>
        have huw_adj : (edgeGraph S_V).Adj u w :=
          edgeGraph_adj_iff.mpr ⟨hlift_mem, I.graph.ne_of_adj hlift_G⟩
        change s((edgeGraph J).connectedComponentMk u,
          (edgeGraph J).connectedComponentMk w) = s(c₁, c₂) at hmap
        rw [Sym2.eq_iff] at hmap
        rcases hmap with ⟨hu, hw⟩ | ⟨hu, hw⟩
        · have huK : u ∈ K := by rw [hK_eq_uncontract, mem_uncontract_iff, hu]; exact hc₁B
          have hwK : w ∈ K := mem_compVerts_iff.mpr
            ((SimpleGraph.ConnectedComponent.eq.mpr huw_adj.reachable).symm.trans
              (mem_compVerts_iff.mp huK))
          rw [hK_eq_uncontract, mem_uncontract_iff, hw] at hwK
          exact hc₂B hwK
        · have hwK : w ∈ K := by rw [hK_eq_uncontract, mem_uncontract_iff, hw]; exact hc₁B
          have huK : u ∈ K := mem_compVerts_iff.mpr
            ((SimpleGraph.ConnectedComponent.eq.mpr huw_adj.symm.reachable).symm.trans
              (mem_compVerts_iff.mp hwK))
          rw [hK_eq_uncontract, mem_uncontract_iff, hu] at huK
          exact hc₂B huK
    have hK_not_F : K ∉ I.family := by
      intro hKF
      have hB_halo : B ∈ haloFamily (residualFamily I.family J) {c₀} := by
        refine mem_haloFamily_iff.mpr ⟨mem_residualFamily_iff.mpr (hK_eq_uncontract ▸ hKF),
          fun C' hC' hne hsub => ?_⟩
        obtain ⟨c', rfl, hc'T⟩ := core_eq_singleton hres_dc hres_emp hC'
        have hc'ne : c' ≠ c₀ := fun h => hne (by rw [h])
        have hc'B : c' ∈ B := hsub (Finset.mem_singleton_self c')
        exact (Finset.mem_filter.mp hc'B).2.1 (Finset.mem_erase.mpr ⟨hc'ne, hc'T⟩)
      exact hR_not_cov_B ((coversFamily_iff.mp hR_cov) B hB_halo)
    have hS_V_feas : Q.IsFeasible S_V := by
      refine (CoveringSteinerInstance.isFeasible_iff Q).mpr ⟨hS_V_G, fun X _ => ?_⟩
      rw [hQ_demand, hQ_root]
      refine Finset.sup_le fun r hr => ?_
      split_ifs with hXr
      · by_contra hlt; push Not at hlt
        have hrK : r ∈ K := by
          rw [hK_eq_uncontract, mem_uncontract_iff,
            mem_compVerts_iff.mp (Finset.mem_inter.mp hr).1]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun h => (Finset.mem_erase.mp h).1 rfl, rootVert,
            mem_compVerts_iff.mpr hroot_rep, mem_compVerts_iff.mpr rfl⟩
        exact hK_not_F ((MultirootCoveringSteinerInstance.mem_family_iff I).mpr
          ⟨r, (Finset.mem_inter.mp hr).2, hrK, X, hXr, hlt⟩)
      · exact Nat.zero_le _
    have hS_V_cost : edgeSetCost Q.cost S_V ≤ edgeSetCost (contractCost I.graph I.cost J) R := by
      have h1 := edgeSetCost_union_le hQ_cost_nn S_lift J_safe
      have hJ_safe0 : edgeSetCost Q.cost J_safe = 0 := by
        rw [edgeSetCost_eq_sum]
        refine Finset.sum_eq_zero fun e he => ?_
        have heJ : e ∈ J := (Finset.mem_filter.mp he).1
        rw [hQ_cost]; simp [heJ]
      have hlift_le : edgeSetCost Q.cost S_lift ≤ edgeSetCost I.cost S_lift := by
        rw [edgeSetCost_eq_sum, edgeSetCost_eq_sum]
        refine Finset.sum_le_sum fun e _ => ?_
        rw [hQ_cost]
        split_ifs
        · exact hc e
        · exact le_rfl
      have hlift_eq :
          edgeSetCost I.cost S_lift = edgeSetCost (contractCost I.graph I.cost J) R := by
        rw [edgeSetCost_eq_sum, edgeSetCost_eq_sum, Finset.sum_image]
        · refine Finset.sum_congr rfl fun e' he' =>
            (contractCost_eq_c_liftEdge (hR_G e' he')).symm
        · intro e₁ he₁ e₂ he₂ hEq
          have m₁ := map_liftEdge (c := I.cost) (hR_G e₁ he₁)
          have m₂ := map_liftEdge (c := I.cost) (hR_G e₂ he₂)
          rw [← m₁, hEq, m₂]
      linarith
    exact ⟨S_V, hS_V_feas, hS_V_cost⟩
  -- Backward direction: any feasible `Q`-solution `S_V` projects to a restricted
  -- `ℱ^J({c₀})`-cover of `contractCost` at most `edgeSetCost Q.cost S_V`.
  have hproj_rest : ∀ S_V : Finset (Sym2 V), Q.IsFeasible S_V →
      IsRestrictedCover (contractGraph I.graph J) (residualFamily I.family J) {c₀}
        (projectEdgeSet J S_V) ∧
      edgeSetCost (contractCost I.graph I.cost J) (projectEdgeSet J S_V) ≤
        edgeSetCost Q.cost S_V := by
    intro S_V hSV
    obtain ⟨hSV_G, hSV_cov⟩ := (CoveringSteinerInstance.isFeasible_iff Q).mp hSV
    have hSV_del : ∀ e ∈ S_V, e ∈ (deleteVertsGraph I.graph forbid).edgeSet := fun e he =>
      hQ_graph ▸ hSV_G e he
    have hSV_IG : ∀ e ∈ S_V, e ∈ I.graph.edgeSet := fun e he =>
      (mem_deleteVertsGraph_edgeSet_iff.mp (hSV_del e he)).1
    constructor
    · rw [isRestrictedCover_iff_deleteVerts hres_dc hres_emp, isFeasibleCover_iff]
      refine ⟨fun e' he' => mem_deleteVertsGraph_edgeSet_iff.mpr
        ⟨projectEdgeSet_subset_edgeSet hSV_IG e' he', fun c' hc' hc'e' => ?_⟩, ?_⟩
      · obtain ⟨⟨e, heSV, rfl⟩, _⟩ := mem_projectEdgeSet_iff.mp he'
        obtain ⟨v, hve, hv_eq⟩ := Sym2.mem_map.mp hc'e'
        have hvf : v ∈ forbid := mem_uncontract_iff.mpr (hv_eq.symm ▸ hc')
        exact (mem_deleteVertsGraph_edgeSet_iff.mp (hSV_del e heSV)).2 v hvf hve
      · rw [coversFamily_iff]
        intro B hB
        obtain ⟨hB_res, hB_no⟩ := mem_haloFamily_iff.mp hB
        obtain ⟨r, hrR, hrU, X, hXg, hlt⟩ :=
          (MultirootCoveringSteinerInstance.mem_family_iff I).mp
            (mem_residualFamily_iff.mp hB_res)
        have hrc₀ : (edgeGraph J).connectedComponentMk r = c₀ := by
          by_contra hne
          let c_r := (edgeGraph J).connectedComponentMk r
          have hc_r_mem : compVerts J c_r ∈ I.family := by
            refine (MultirootCoveringSteinerInstance.mem_family_iff I).mpr
              ⟨r, hrR, mem_compVerts_iff.mpr rfl, X, hXg, ?_⟩
            have hsub : compVerts J c_r ⊆ uncontract J B := fun w hw =>
              mem_uncontract_iff.mpr ((mem_compVerts_iff.mp hw).symm ▸ mem_uncontract_iff.mp hrU)
            exact lt_of_le_of_lt (Finset.card_le_card (Finset.inter_subset_inter_right hsub)) hlt
          have hcore : IsCore (residualFamily I.family J) {c_r} :=
            (isCore_singleton_iff hres_emp).mpr
              (mem_terminals_iff.mpr (mem_residualFamily_iff.mpr
                (by rw [← compVerts_eq_uncontract]; exact hc_r_mem)))
          exact hB_no {c_r} hcore (fun h => hne (Finset.singleton_injective h))
            (Finset.singleton_subset_iff.mpr (mem_uncontract_iff.mp hrU))
        have hr_local : r ∈ compVerts J c₀ ∩ I.roots :=
          Finset.mem_inter.mpr ⟨mem_compVerts_iff.mpr hrc₀, hrR⟩
        have hX_Q : X ∈ Q.groups := hQ_groups ▸ Finset.mem_biUnion.mpr ⟨r, hr_local, hXg⟩
        have hdem_le : I.demand r X ≤ Q.demand X := by
          rw [hQ_demand]
          have h1 : (if X ∈ I.groups r then I.demand r X else 0) ≤
              (compVerts J c₀ ∩ I.roots).sup
                (fun r' => if X ∈ I.groups r' then I.demand r' X else 0) :=
            Finset.le_sup (f := fun r' => if X ∈ I.groups r' then I.demand r' X else 0) hr_local
          simpa [hXg] using h1
        have hroot_in_U : rootVert ∈ uncontract J B := by
          rw [mem_uncontract_iff, hroot_rep, ← hrc₀]
          exact mem_uncontract_iff.mp hrU
        by_contra hnotcov
        have hSV_notcov : ¬ EdgeSetCoversSet S_V (uncontract J B) := by
          intro hcU
          obtain ⟨e, heSV, hce⟩ := edgeSetCoversSet_iff.mp hcU
          obtain ⟨u, w, rfl, hu, hw⟩ := edgeCoversSet_iff.mp hce
          have hne : (edgeGraph J).connectedComponentMk u ≠
              (edgeGraph J).connectedComponentMk w := fun hEq =>
            hw (mem_uncontract_iff.mpr (hEq ▸ mem_uncontract_iff.mp hu))
          have he'_mem : s((edgeGraph J).connectedComponentMk u,
              (edgeGraph J).connectedComponentMk w) ∈ projectEdgeSet J S_V :=
            mem_projectEdgeSet_iff.mpr ⟨⟨s(u, w), heSV, rfl⟩,
              by simpa [Sym2.mk_isDiag_iff] using hne⟩
          exact hnotcov (edgeSetCoversSet_iff.mpr ⟨_, he'_mem,
            edgeCoversSet_iff.mpr ⟨_, _, rfl, mem_uncontract_iff.mp hu,
              fun h => hw (mem_uncontract_iff.mpr h)⟩⟩)
        have hK_sub : compVerts S_V ((edgeGraph S_V).connectedComponentMk rootVert) ⊆
            uncontract J B := by
          intro w hw
          have hr : (edgeGraph S_V).Reachable rootVert w :=
            (SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hw)).symm
          exact (mem_iff_of_reachable_of_not_covers hSV_notcov hr).mp hroot_in_U
        have hcov_X := hSV_cov X hX_Q
        rw [hQ_root] at hcov_X
        have hle_X : (compVerts S_V ((edgeGraph S_V).connectedComponentMk rootVert) ∩ X).card ≤
            (uncontract J B ∩ X).card :=
          Finset.card_le_card (Finset.inter_subset_inter_right hK_sub)
        omega
    · let S_nonJ : Finset (Sym2 V) := S_V.filter (fun e => e ∉ J)
      have hproj_eq : projectEdgeSet J S_V = projectEdgeSet J S_nonJ := by
        ext e'
        simp only [mem_projectEdgeSet_iff, S_nonJ, Finset.mem_filter]
        refine and_congr_left fun hnd => ⟨?_, fun ⟨e, ⟨he, _⟩, hm⟩ => ⟨e, he, hm⟩⟩
        rintro ⟨e, heSV, rfl⟩
        refine ⟨e, ⟨heSV, fun heJ => ?_⟩, rfl⟩
        induction e using Sym2.ind with
        | _ u w =>
          by_cases huw : u = w
          · subst huw; exact hnd (Sym2.mk_isDiag_iff.mpr rfl)
          · have hadj : (edgeGraph J).Adj u w := edgeGraph_adj_iff.mpr ⟨heJ, huw⟩
            have hEq := SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
            exact hnd (by
              change (s((edgeGraph J).connectedComponentMk u,
                (edgeGraph J).connectedComponentMk w)).IsDiag
              rw [hEq]; exact Sym2.mk_isDiag_iff.mpr rfl)
      rw [hproj_eq]
      have h1 := edgeSetCost_projectEdgeSet_le hc (J := J) (H := S_nonJ)
        (fun e he => hSV_IG e (Finset.mem_filter.mp he).1)
      have h2 : edgeSetCost I.cost S_nonJ = edgeSetCost Q.cost S_V := by
        rw [edgeSetCost_eq_sum, edgeSetCost_eq_sum,
          ← Finset.sum_subset (Finset.filter_subset (fun e => e ∉ J) S_V)]
        · refine Finset.sum_congr rfl fun e he => ?_
          have hneJ : e ∉ J := (Finset.mem_filter.mp he).2
          rw [hQ_cost]; simp [hneJ]
        · intro e he hnot
          have heJ : e ∈ J := by
            by_contra hn; exact hnot (Finset.mem_filter.mpr ⟨he, hn⟩)
          rw [hQ_cost]; simp [heJ]
      exact h1.trans_eq h2
  obtain ⟨R₀, hR₀⟩ := hex
  obtain ⟨S₀, hS₀_feas, _⟩ := hlift_feas R₀ hR₀
  obtain ⟨hAlg_feas, hAlg_le⟩ :=
    hcs Q hQ_sub hQ_cost_nn hQ_groups_sub hQ_dem_le ⟨S₀, hS₀_feas⟩
  obtain ⟨hProj_rest, hProj_cost⟩ := hproj_rest (csAlg Q) hAlg_feas
  refine ⟨hProj_rest, fun R hR => ?_⟩
  obtain ⟨S_R, hS_R_feas, hS_R_cost⟩ := hlift_feas R hR
  calc edgeSetCost (contractCost I.graph I.cost J)
        (projectEdgeSet J (csAlg (I.residualHaloCS J c₀)))
      ≤ edgeSetCost Q.cost (csAlg Q) := hProj_cost
    _ ≤ α * edgeSetCost Q.cost S_R := hAlg_le S_R hS_R_feas
    _ ≤ α * edgeSetCost (contractCost I.graph I.cost J) R :=
        mul_le_mul_of_nonneg_left hS_R_cost (by linarith)

/-- **Lemma `l:MGST` and Theorem `t:MGS`** (`main.tex:354-359`, `924-947`):
given any `α`-approximate single-root Covering Steiner algorithm (`α ≥ 1`) on subgraphs of `I.graph`
with nonnegative costs and group family contained in `⋃_{r ∈ R} 𝒳^r`, Algorithm `alg:a` solves
Multiroot Covering Steiner with approximation ratio `α + max α 2 * Real.log |R|`. -/
theorem theorem_MGS_approx [Fintype V] [DecidableEq V] {α : ℝ} (hα : 1 ≤ α)
    (I : MultirootCoveringSteinerInstance V) (hc : ∀ e, 0 ≤ I.cost e)
    (hR_pos : 1 ≤ I.roots.card)
    (csAlg : CoveringSteinerInstance V → Finset (Sym2 V))
    (hcs : ∀ (Q : CoveringSteinerInstance V),
      Q.graph ≤ I.graph →
      (∀ e, 0 ≤ Q.cost e) →
      Q.groups ⊆ I.roots.biUnion I.groups →
      (∀ X ∈ Q.groups, Q.demand X ≤ I.roots.sup (fun r => I.demand r X)) →
      (∃ R, Q.IsFeasible R) →
        Q.IsFeasible (csAlg Q) ∧
        ∀ R, Q.IsFeasible R → edgeSetCost Q.cost (csAlg Q) ≤ α * edgeSetCost Q.cost R)
    (hfeas : ∃ J : Finset (Sym2 V), IsFeasibleCover I.graph I.family J) :
    ∃ J_out : Finset (Sym2 V),
      IsFeasibleCover I.graph I.family J_out ∧
      ∀ J_opt : Finset (Sym2 V), IsFeasibleCover I.graph I.family J_opt →
        edgeSetCost I.cost J_out ≤
          (α + max α 2 * Real.log (I.roots.card : ℝ)) * edgeSetCost I.cost J_opt := by
  classical
  have ⟨hdc, hemp, _, hcores_le⟩ := mcs_props I
  let haloAlg : ∀ (J : Finset (Sym2 V)) (c₀ : (edgeGraph J).ConnectedComponent),
      IsCore (residualFamily I.family J) {c₀} → Finset (Sym2 (edgeGraph J).ConnectedComponent) :=
    fun J c₀ _ => projectEdgeSet J (csAlg (I.residualHaloCS J c₀))
  have hhalo := mcs_halo_oracle hα I hc csAlg hcs
  obtain ⟨hOut_cov, hOut_le⟩ := spiderCoveringAlg_approx hc hdc hemp hα haloAlg hhalo hfeas
  refine ⟨spiderCoveringAlg I.graph I.cost hc I.family haloAlg, hOut_cov, fun J_opt hJ_opt => ?_⟩
  exact log_approx_mono hc hR_pos hcores_le (hOut_le J_opt hJ_opt)

/-- Specialization of `theorem_MGS_approx` to **Multiroot Group Steiner** (`main.tex:866-890`),
where every group demand is `1` (`k^r_X = 1`), requiring only an `α`-approximate single-root
Group Steiner algorithm (`∀ X ∈ Q.groups, Q.demand X ≤ 1`). -/
theorem theorem_MGST_group_approx [Fintype V] [DecidableEq V] {α : ℝ} (hα : 1 ≤ α)
    (I : MultirootCoveringSteinerInstance V) (hc : ∀ e, 0 ≤ I.cost e)
    (hunit : ∀ r ∈ I.roots, ∀ X, I.demand r X ≤ 1)
    (hR_pos : 1 ≤ I.roots.card)
    (gstAlg : CoveringSteinerInstance V → Finset (Sym2 V))
    (hgst : ∀ (Q : CoveringSteinerInstance V),
      Q.graph ≤ I.graph →
      (∀ e, 0 ≤ Q.cost e) →
      Q.groups ⊆ I.roots.biUnion I.groups →
      (∀ X ∈ Q.groups, Q.demand X ≤ 1) →
      (∃ R, Q.IsFeasible R) →
        Q.IsFeasible (gstAlg Q) ∧
        ∀ R, Q.IsFeasible R → edgeSetCost Q.cost (gstAlg Q) ≤ α * edgeSetCost Q.cost R)
    (hfeas : ∃ J : Finset (Sym2 V), IsFeasibleCover I.graph I.family J) :
    ∃ J_out : Finset (Sym2 V),
      IsFeasibleCover I.graph I.family J_out ∧
      ∀ J_opt : Finset (Sym2 V), IsFeasibleCover I.graph I.family J_opt →
        edgeSetCost I.cost J_out ≤
          (α + max α 2 * Real.log (I.roots.card : ℝ)) * edgeSetCost I.cost J_opt := by
  refine theorem_MGS_approx hα I hc hR_pos gstAlg (fun Q hG hQc hQgrp hQdem hQfeas => ?_) hfeas
  refine hgst Q hG hQc hQgrp (fun X hX => (hQdem X hX).trans ?_) hQfeas
  exact Finset.sup_le fun r hr => hunit r hr X

end MultirootCoveringSteinerApplications

end

end Papers.arxiv_2512_20180
