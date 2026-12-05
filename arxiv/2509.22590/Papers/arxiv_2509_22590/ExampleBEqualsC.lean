module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Dow, Hayden Pecoraro, "New examples in
   the study of selectively separable spaces", arXiv:2509.22590,
   https://arxiv.org/abs/2509.22590. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22590.BranchSelection

open Filter Topology Cardinal

namespace Papers.arxiv_2509_22590

public section

/-! ### Enumerating $\mathbb{Q} \times [\mathbb{Q}]^{\aleph_0}$ by $\mathfrak{c}$ -/

private noncomputable def enumRatInfPairs :
    Set.Iio Cardinal.continuum.ord ≃ ℚ × {A : Set ℚ // A.Infinite} := by
  classical
  have hcard_dom : #(Set.Iio Cardinal.continuum.ord) = Cardinal.lift.{1, 0} Cardinal.continuum := by
    simp
  have hle1 : #(ℚ × {A : Set ℚ // A.Infinite}) ≤ Cardinal.continuum := by
    calc #(ℚ × {A : Set ℚ // A.Infinite})
        ≤ #(ℚ × Set ℚ) := by
          refine Cardinal.mk_le_of_injective
            (f := fun p : ℚ × {A : Set ℚ // A.Infinite} ↦ (p.1, p.2.1)) ?_
          intro a b h
          exact Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)
      _ = #ℚ * #(Set ℚ) := by
          rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
      _ = Cardinal.aleph0 * Cardinal.continuum := by
          rw [Cardinal.mk_denumerable ℚ, Cardinal.mk_set, Cardinal.mk_denumerable ℚ,
            Cardinal.two_power_aleph0]
      _ = Cardinal.continuum := by
          rw [Cardinal.mul_eq_max le_rfl Cardinal.aleph0_lt_continuum.le,
            max_eq_right Cardinal.aleph0_lt_continuum.le]
  let evenRat : ℕ → ℚ := fun n ↦ (2 * n : ℚ)
  let oddRat : ℕ → ℚ := fun n ↦ (2 * n + 1 : ℚ)
  have heven_inj : Function.Injective evenRat := by
    intro a b h
    have hq : (2 * a : ℚ) = (2 * b : ℚ) := h
    have : 2 * a = 2 * b := by exact_mod_cast hq
    omega
  have hodd_inj : Function.Injective oddRat := by
    intro a b h
    have hq : (2 * a + 1 : ℚ) = (2 * b + 1 : ℚ) := h
    have : 2 * a + 1 = 2 * b + 1 := by exact_mod_cast hq
    omega
  let embedSet : Set ℕ → {A : Set ℚ // A.Infinite} := fun S ↦
    ⟨(evenRat '' S) ∪ (oddRat '' Sᶜ), by
      by_cases hS : S.Infinite
      · exact (hS.image heven_inj.injOn).mono Set.subset_union_left
      · have hSc : Sᶜ.Infinite := by
          intro hfin
          have huniv : (Set.univ : Set ℕ).Finite := by
            have heq : (Set.univ : Set ℕ) = S ∪ Sᶜ := (Set.union_compl_self S).symm
            rw [heq]
            exact (Set.not_infinite.mp hS).union hfin
          exact Set.infinite_univ huniv
        exact (hSc.image hodd_inj.injOn).mono Set.subset_union_right⟩
  have hembed_inj : Function.Injective embedSet := by
    intro S₁ S₂ h
    have heq : (embedSet S₁).1 = (embedSet S₂).1 := congr_arg Subtype.val h
    ext n
    constructor <;> intro hn
    · have hmem : evenRat n ∈ (embedSet S₂).1 := heq ▸ Or.inl ⟨n, hn, rfl⟩
      rcases hmem with ⟨m, hm, hqm⟩ | ⟨m, _, hqm⟩
      · exact heven_inj hqm ▸ hm
      · exfalso
        have hq : (2 * m + 1 : ℚ) = (2 * n : ℚ) := hqm
        have : 2 * m + 1 = 2 * n := by exact_mod_cast hq
        omega
    · have hmem : evenRat n ∈ (embedSet S₁).1 := heq.symm ▸ Or.inl ⟨n, hn, rfl⟩
      rcases hmem with ⟨m, hm, hqm⟩ | ⟨m, _, hqm⟩
      · exact heven_inj hqm ▸ hm
      · exfalso
        have hq : (2 * m + 1 : ℚ) = (2 * n : ℚ) := hqm
        have : 2 * m + 1 = 2 * n := by exact_mod_cast hq
        omega
  have hle2 : Cardinal.continuum ≤ #(ℚ × {A : Set ℚ // A.Infinite}) := by
    calc Cardinal.continuum
        = #(Set ℕ) := by
          rw [Cardinal.mk_set, Cardinal.mk_denumerable ℕ, Cardinal.two_power_aleph0]
      _ ≤ #(ℚ × {A : Set ℚ // A.Infinite}) :=
          Cardinal.mk_le_of_injective (f := fun S : Set ℕ ↦ ((0 : ℚ), embedSet S))
            fun _ _ h ↦ hembed_inj (congr_arg Prod.snd h)
  have hcard_eq : Cardinal.lift.{0, 1} #(Set.Iio Cardinal.continuum.ord) =
      Cardinal.lift.{1, 0} #(ℚ × {A : Set ℚ // A.Infinite}) := by
    rw [Cardinal.lift_uzero, hcard_dom, le_antisymm hle1 hle2]
  let e := Classical.choice (Cardinal.eq.mp hcard_eq)
  exact (Equiv.ulift.symm.trans e).trans Equiv.ulift

/-! ### Recursive construction of $\tau_{\mathfrak{c}}$ under $\mathfrak{b} = \mathfrak{c}$ -/

private structure StageData where
  τ : Set (Set ℚ)
  ℐ : Set (Set ℚ)

private def ValidStage (hbc : Cardinal.boundingNumber = Cardinal.continuum)
    (α : Ordinal.{0}) (s : StageData) : Prop :=
  IsClopenBasis s.τ ∧
  tau0 ⊆ s.τ ∧
  (α < Cardinal.continuum.ord → #s.τ < Cardinal.continuum ∧ #s.ℐ < Cardinal.continuum) ∧
  (∀ I ∈ s.ℐ, ∃ q : ℚ, SeqConvergesIn s.τ I q) ∧
  (∀ q : ℚ, ∀ t : List Bool, ∃ I ∈ s.ℐ, I ⊆ Q_part t ∧ SeqConvergesIn s.τ I q) ∧
  (∀ I ∈ s.ℐ, IsPrefixChain (phiMap '' I) ∨ IsPrefixAntiChain (phiMap '' I)) ∧
  (∀ (β : Ordinal.{0}) (hβ : β < Cardinal.continuum.ord), β < α →
    (enumRatInfPairs ⟨β, hβ⟩).1 ∈
      @closure ℚ (basisTopology s.τ) (enumRatInfPairs ⟨β, hβ⟩).2.1 \
        (enumRatInfPairs ⟨β, hβ⟩).2.1 →
    ∃ I ∈ s.ℐ, I ⊆ (enumRatInfPairs ⟨β, hβ⟩).2.1 ∧
      SeqConvergesIn s.τ I (enumRatInfPairs ⟨β, hβ⟩).1) ∧
  (∀ (β : Ordinal.{0}) (hβ : β < Cardinal.continuum.ord), β < α →
    ∃ ρ : ℕ → Bool,
      @IsClosed ℚ (basisTopology s.τ) (badBranchSet ⟨β, hbc.symm ▸ hβ⟩ ρ))

private lemma seqConvergesIn_of_subset_basis {τ₁ τ₂ : Set (Set ℚ)} (hsub : τ₁ ⊆ τ₂)
    {I : Set ℚ} {q : ℚ} (hconv : SeqConvergesIn τ₂ I q) : SeqConvergesIn τ₁ I q := by
  have h := seqConvergesIn_iff.mp hconv
  exact seqConvergesIn_iff.mpr ⟨h.1, fun W hW hqW ↦ h.2 W (hsub hW) hqW⟩

private lemma closure_mono_of_subset_basis {τ₁ τ₂ : Set (Set ℚ)} (hsub : τ₁ ⊆ τ₂)
    (A : Set ℚ) : @closure ℚ (basisTopology τ₂) A ⊆ @closure ℚ (basisTopology τ₁) A := by
  intro x hx
  rw [@mem_closure_iff ℚ (basisTopology τ₁)]
  intro O hO hxO
  have hO2 : @IsOpen ℚ (basisTopology τ₂) O := TopologicalSpace.generateFrom_anti hsub O hO
  exact (@mem_closure_iff ℚ (basisTopology τ₂)).mp hx O hO2 hxO

private lemma isClosed_mono_of_subset_basis {τ₁ τ₂ : Set (Set ℚ)} (hsub : τ₁ ⊆ τ₂)
    {B : Set ℚ} (hB : @IsClosed ℚ (basisTopology τ₁) B) :
    @IsClosed ℚ (basisTopology τ₂) B := by
  rw [← @isOpen_compl_iff ℚ B (basisTopology τ₁)] at hB
  rw [← @isOpen_compl_iff ℚ B (basisTopology τ₂)]
  exact TopologicalSpace.generateFrom_anti hsub Bᶜ hB

private lemma extract_chain_or_antichain_subseq {τ : Set (Set ℚ)} {J : Set ℚ} {q : ℚ}
    (hJ : SeqConvergesIn τ J q) :
    ∃ I : Set ℚ, I ⊆ J ∧ SeqConvergesIn τ I q ∧
      (IsPrefixChain (phiMap '' I) ∨ IsPrefixAntiChain (phiMap '' I)) := by
  classical
  have hJ' := seqConvergesIn_iff.mp hJ
  by_cases hex_t : ∃ t : List Bool, (J ∩ Q_part t).Infinite
  · obtain ⟨t, ht_inf⟩ := hex_t
    refine ⟨J ∩ Q_part t, Set.inter_subset_left,
      seqConvergesIn_iff.mpr ⟨ht_inf, fun W hW hqW ↦ (hJ'.2 W hW hqW).subset
        fun x ⟨⟨hxJ, _⟩, hxW⟩ ↦ ⟨hxJ, hxW⟩⟩, Or.inl ?_⟩
    rw [isPrefixChain_iff]
    rintro _ ⟨x, ⟨_, hxQ⟩, rfl⟩ _ ⟨y, ⟨_, hyQ⟩, rfl⟩
    rw [mem_Q_part_iff_phiMap_eq.mp hxQ, mem_Q_part_iff_phiMap_eq.mp hyQ]
    exact Or.inl List.prefix_rfl
  · push Not at hex_t
    have hT_inf : (phiMap '' J).Infinite := by
      intro hT_fin
      have hsub : J ⊆ ⋃ t ∈ hT_fin.toFinset, (J ∩ Q_part t) := by
        intro x hxJ
        refine Set.mem_iUnion₂.mpr ⟨phiMap x, hT_fin.mem_toFinset.mpr ⟨x, hxJ, rfl⟩, hxJ, ?_⟩
        exact mem_Q_part_iff_phiMap_eq.mpr rfl
      exact hJ'.1 (((Finset.finite_toSet hT_fin.toFinset).biUnion fun t _ ↦ hex_t t).subset hsub)
    obtain ⟨T', hT'_sub, hT'_inf, hT'_prop⟩ := exists_infinite_chain_or_antichain hT_inf
    have : Infinite T' := Set.infinite_coe_iff.mpr hT'_inf
    have hex_pt : ∀ t : T', ∃ x ∈ J, phiMap x = t.1 := fun t ↦ hT'_sub t.2
    choose x hxJ hx_phi using hex_pt
    have hx_inj : Function.Injective x := fun a b h ↦
      Subtype.ext ((hx_phi a).symm.trans (congr_arg phiMap h |>.trans (hx_phi b)))
    have hI_inf : (Set.range x).Infinite := Set.infinite_range_of_injective hx_inj
    have hI_sub : Set.range x ⊆ J := by rintro _ ⟨t, rfl⟩; exact hxJ t
    have hI_img : phiMap '' Set.range x = T' := by
      ext s
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        rw [hx_phi t]
        exact t.2
      · intro hs
        exact ⟨x ⟨s, hs⟩, ⟨⟨s, hs⟩, rfl⟩, hx_phi ⟨s, hs⟩⟩
    refine ⟨Set.range x, hI_sub,
      seqConvergesIn_iff.mpr ⟨hI_inf, fun W hW hqW ↦ (hJ'.2 W hW hqW).subset
        fun y ⟨hyI, hyW⟩ ↦ ⟨hI_sub hyI, hyW⟩⟩, ?_⟩
    rwa [hI_img]

private lemma isClosed_badBranchSet_of_subsingleton {τ : Set (Set ℚ)} (hτ : IsClopenBasis τ)
    (htau0 : tau0 ⊆ τ) {U : ℕ → Set ℚ} (hU_open : ∀ n : ℕ, @IsOpen ℚ (basisTopology τ) (U n))
    (hU_cov : (⋃ n : ℕ, U n) = Set.univ) {B : Set ℚ}
    (hUB : ∀ n : ℕ, (U n ∩ B).Subsingleton) :
    @IsClosed ℚ (basisTopology τ) B := by
  let _ : TopologicalSpace ℚ := basisTopology τ
  have : T2Space ℚ := hτ.t2Space_of_tau0_subset htau0
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hxB
  have hx_univ : x ∈ ⋃ n : ℕ, U n := hU_cov.symm ▸ Set.mem_univ x
  obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx_univ
  by_cases hex_y : ∃ y : ℚ, y ∈ U n ∩ B
  · obtain ⟨y, hyU, hyB⟩ := hex_y
    have hxy : x ≠ y := fun h ↦ hxB (h ▸ hyB)
    refine ⟨U n \ {y}, ?_, (hU_open n).sdiff isClosed_singleton, ⟨hxn, hxy⟩⟩
    intro z ⟨hzU, hzy⟩ hzB
    exact hzy (hUB n ⟨hzU, hzB⟩ ⟨hyU, hyB⟩)
  · push Not at hex_y
    refine ⟨U n, fun z hzU hzB ↦ hex_y z ⟨hzU, hzB⟩, hU_open n, hxn⟩

private lemma not_mem_seqClosureStep_empty (τ : Set (Set ℚ)) (r : ℚ) :
    r ∉ seqClosureStep τ ∅ := by
  intro h0
  rcases mem_seqClosureStep_iff.mp h0 with hmem | ⟨I, hIsub, hIconv⟩
  · exact hmem
  · exact (seqConvergesIn_iff.mp hIconv).1.nonempty.ne_empty (Set.subset_empty_iff.mp hIsub)

private noncomputable def initialStage : StageData where
  τ := tau0
  ℐ := Set.range fun p : ℚ × List Bool ↦
    Classical.choose (exists_seqConvergesIn_Q_part p.1 p.2)

private lemma validStage_zero (hbc : Cardinal.boundingNumber = Cardinal.continuum) :
    ValidStage hbc 0 initialStage := by
  refine ⟨isClopenBasis_tau0, Set.Subset.rfl, fun _ ↦ ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact countable_tau0.le_aleph0.trans_lt Cardinal.aleph0_lt_continuum
  · let _ : Encodable (List Bool) := Encodable.ofCountable (List Bool)
    let _ : Denumerable (List Bool) := Denumerable.ofEncodableOfInfinite (List Bool)
    calc #(initialStage.ℐ) ≤ #(ℚ × List Bool) := Cardinal.mk_range_le
      _ ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
      _ < Cardinal.continuum := Cardinal.aleph0_lt_continuum
  · rintro _ ⟨p, rfl⟩
    exact ⟨p.1, (Classical.choose_spec (exists_seqConvergesIn_Q_part p.1 p.2)).2⟩
  · intro q t
    refine ⟨Classical.choose (exists_seqConvergesIn_Q_part q t), ⟨(q, t), rfl⟩, ?_⟩
    exact Classical.choose_spec (exists_seqConvergesIn_Q_part q t)
  · rintro _ ⟨p, rfl⟩
    refine Or.inl ?_
    rw [isPrefixChain_iff]
    have hsub := (Classical.choose_spec (exists_seqConvergesIn_Q_part p.1 p.2)).1
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [mem_Q_part_iff_phiMap_eq.mp (hsub hx), mem_Q_part_iff_phiMap_eq.mp (hsub hy)]
    exact Or.inl List.prefix_rfl
  · intro β _ hβ0
    exact (not_lt_of_ge (bot_le : (0 : Ordinal.{0}) ≤ β) hβ0).elim
  · intro β _ hβ0
    exact (not_lt_of_ge (bot_le : (0 : Ordinal.{0}) ≤ β) hβ0).elim

private lemma exists_succStage_witness (hbc : Cardinal.boundingNumber = Cardinal.continuum)
    {β : Ordinal.{0}} (hβ : β < Cardinal.continuum.ord)
    {prev : StageData} (hprev : ValidStage hbc β prev) :
    ∃ next : StageData,
      prev.τ ⊆ next.τ ∧ prev.ℐ ⊆ next.ℐ ∧ ValidStage hbc (β + 1) next := by
  classical
  let p := enumRatInfPairs ⟨β, hβ⟩
  let r_β : ℚ := p.1
  let A_β : Set ℚ := p.2.1
  let hβ_b : β < Cardinal.boundingNumber.ord := hbc.symm ▸ hβ
  let idx : {α : Ordinal.{0} // α < Cardinal.boundingNumber.ord} := ⟨β, hβ_b⟩
  have hex_J_of_step : r_β ∈ seqClosureStep prev.τ A_β → r_β ∉ A_β →
      ∃ I : Set ℚ, I ⊆ A_β ∧ SeqConvergesIn prev.τ I r_β ∧
        (IsPrefixChain (phiMap '' I) ∨ IsPrefixAntiChain (phiMap '' I)) := by
    intro hr_step hrA
    rcases mem_seqClosureStep_iff.mp hr_step with hmem | ⟨J, hJA, hJconv⟩
    · exact (hrA hmem).elim
    · obtain ⟨I, hIJ, hIconv, hIprop⟩ := extract_chain_or_antichain_subseq hJconv
      exact ⟨I, hIJ.trans hJA, hIconv, hIprop⟩
  let ℐ' : Set (Set ℚ) :=
    if hc : r_β ∈ seqClosureStep prev.τ A_β ∧ r_β ∉ A_β then
      (insert (Classical.choose (hex_J_of_step hc.1 hc.2)) prev.ℐ : Set (Set ℚ))
    else
      prev.ℐ
  let A_arg : Set ℚ :=
    if r_β ∈ seqClosureStep prev.τ A_β ∧ r_β ∉ A_β then ∅
    else if r_β ∈ A_β then ∅
    else A_β
  have hℐ_sub : prev.ℐ ⊆ ℐ' := by
    dsimp only [ℐ']
    split_ifs
    · exact Set.subset_insert _ _
    · exact Set.Subset.rfl
  have hℐ'_lt : #ℐ' < Cardinal.continuum := by
    dsimp only [ℐ']
    split_ifs with hc
    · calc #(insert (Classical.choose (hex_J_of_step hc.1 hc.2)) prev.ℐ : Set (Set ℚ))
          ≤ #prev.ℐ + 1 := Cardinal.mk_insert_le
        _ < Cardinal.continuum :=
            Cardinal.add_lt_of_lt Cardinal.aleph0_lt_continuum.le (hprev.2.2.1 hβ).2
              (Cardinal.one_lt_aleph0.trans_le Cardinal.aleph0_lt_continuum.le)
    · exact (hprev.2.2.1 hβ).2
  have hℐ'_conv : ∀ I ∈ ℐ', ∃ q : ℚ, SeqConvergesIn prev.τ I q := by
    intro I hI
    dsimp only [ℐ'] at hI
    split_ifs at hI with hc
    · rcases Set.mem_insert_iff.mp hI with rfl | hIprev
      · exact ⟨r_β, (Classical.choose_spec (hex_J_of_step hc.1 hc.2)).2.1⟩
      · exact hprev.2.2.2.1 I hIprev
    · exact hprev.2.2.2.1 I hI
  have hℐ'_chain : ∀ I ∈ ℐ', IsPrefixChain (phiMap '' I) ∨ IsPrefixAntiChain (phiMap '' I) := by
    intro I hI
    dsimp only [ℐ'] at hI
    split_ifs at hI with hc
    · rcases Set.mem_insert_iff.mp hI with rfl | hIprev
      · exact (Classical.choose_spec (hex_J_of_step hc.1 hc.2)).2.2
      · exact hprev.2.2.2.2.2.1 I hIprev
    · exact hprev.2.2.2.2.2.1 I hI
  have hr_arg : r_β ∉ seqClosureStep prev.τ A_arg := by
    dsimp only [A_arg]
    split_ifs with hc hrA
    · exact not_mem_seqClosureStep_empty prev.τ r_β
    · exact not_mem_seqClosureStep_empty prev.τ r_β
    · exact fun hst ↦ hc ⟨hst, hrA⟩
  obtain ⟨ρ_β, hρ_ad⟩ := exists_branch_almostDisjoint hℐ'_lt hℐ'_chain
  let B_β : Set ℚ := badBranchSet idx ρ_β
  have hsum_lt : #prev.τ + #ℐ' < Cardinal.boundingNumber := by
    rw [hbc]
    exact Cardinal.add_lt_of_lt Cardinal.aleph0_lt_continuum.le (hprev.2.2.1 hβ).1 hℐ'_lt
  obtain ⟨_, U, _, hU_cov, hU_disj, _, h_conv_pres, hUB_sub, hrU0, hU0_disj, _, _⟩ :=
    exists_extension_mainLemma hprev.1 hprev.2.1 hℐ'_conv hsum_lt
      (unboundedFam idx) (fun I hI ↦ hρ_ad idx I hI) hr_arg
  let τ' := extendBasis prev.τ U
  have hτ_sub : prev.τ ⊆ τ' := fun W hW ↦ mem_extendBasis_iff.mpr (Or.inl hW)
  have hτ'_basis : IsClopenBasis τ' := hprev.1.extendBasis hU_cov hU_disj
  have hτ'_tau0 : tau0 ⊆ τ' := hprev.2.1.trans hτ_sub
  have hUn_open : ∀ n : ℕ, @IsOpen ℚ (basisTopology τ') (U n) := by
    intro n
    let _ : TopologicalSpace ℚ := basisTopology τ'
    rw [isOpen_iff_forall_mem_open]
    intro x hxU
    have hmem : basicNbhd x 0 ∩ U n ∈ τ' := mem_extendBasis_iff.mpr
      (Or.inr ⟨basicNbhd x 0, hprev.2.1 (basicNbhd_mem_tau0 x 0), n, rfl⟩)
    exact ⟨basicNbhd x 0 ∩ U n, Set.inter_subset_right, hτ'_basis.isOpen hmem,
      mem_basicNbhd_self x 0, hxU⟩
  refine ⟨⟨τ', ℐ'⟩, hτ_sub, hℐ_sub, hτ'_basis, hτ'_tau0, ?_, ?_, ?_, hℐ'_chain, ?_, ?_⟩
  · intro _
    refine ⟨?_, hℐ'_lt⟩
    let pairImg : Set (Set ℚ) := Set.range fun q : prev.τ × ℕ ↦ q.1.1 ∩ U q.2
    have hsub_union : τ' ⊆ (prev.τ ∪ pairImg : Set (Set ℚ)) := by
      intro W hW
      rcases mem_extendBasis_iff.mp hW with hWτ | ⟨V, hVτ, n, rfl⟩
      · exact Or.inl hWτ
      · exact Or.inr ⟨(⟨V, hVτ⟩, n), rfl⟩
    calc #τ' ≤ #(prev.τ ∪ pairImg : Set (Set ℚ)) := Cardinal.mk_le_mk_of_subset hsub_union
      _ ≤ #prev.τ + #pairImg := Cardinal.mk_union_le _ _
      _ ≤ #prev.τ + #(prev.τ × ℕ) := by gcongr; exact Cardinal.mk_range_le
      _ = #prev.τ + #prev.τ * Cardinal.aleph0 := by
          rw [Cardinal.mk_prod, Cardinal.mk_denumerable ℕ, Cardinal.lift_id, Cardinal.lift_id]
      _ < Cardinal.continuum := by
          refine Cardinal.add_lt_of_lt Cardinal.aleph0_lt_continuum.le (hprev.2.2.1 hβ).1 ?_
          exact Cardinal.mul_lt_of_lt Cardinal.aleph0_lt_continuum.le (hprev.2.2.1 hβ).1
            Cardinal.aleph0_lt_continuum
  · intro I hI
    obtain ⟨q, hq⟩ := hℐ'_conv I hI
    exact ⟨q, h_conv_pres I hI q hq⟩
  · intro q t
    obtain ⟨I, hIprev, hIQ, hIconv⟩ := hprev.2.2.2.2.1 q t
    exact ⟨I, hℐ_sub hIprev, hIQ, h_conv_pres I (hℐ_sub hIprev) q hIconv⟩
  · intro γ hγ hγ_lt hcl
    rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hγ_lt) with hγ_lt_β | rfl
    · have hcl_prev : (enumRatInfPairs ⟨γ, hγ⟩).1 ∈
          @closure ℚ (basisTopology prev.τ) (enumRatInfPairs ⟨γ, hγ⟩).2.1 \
            (enumRatInfPairs ⟨γ, hγ⟩).2.1 :=
        ⟨closure_mono_of_subset_basis hτ_sub _ hcl.1, hcl.2⟩
      obtain ⟨I, hIprev, hIA, hIconv⟩ := hprev.2.2.2.2.2.2.1 γ hγ hγ_lt_β hcl_prev
      exact ⟨I, hℐ_sub hIprev, hIA, h_conv_pres I (hℐ_sub hIprev) _ hIconv⟩
    · have hr_in_step : r_β ∈ seqClosureStep prev.τ A_β := by
        by_contra hnot_step
        have hnot_cond : ¬ (r_β ∈ seqClosureStep prev.τ A_β ∧ r_β ∉ A_β) := fun hc ↦ hnot_step hc.1
        have hA_eq : A_arg = A_β := by
          dsimp only [A_arg]
          rw [ite_eq_right_iff.mpr fun hc ↦ (hnot_cond hc).elim,
            ite_eq_right_iff.mpr fun hrA ↦ (hcl.2 hrA).elim]
        obtain ⟨x, hxU0, hxA⟩ :=
          (@mem_closure_iff ℚ (basisTopology τ')).mp hcl.1 (U 0) (hUn_open 0) hrU0
        have hx_step : x ∈ seqClosureStep prev.τ A_arg := by
          rw [hA_eq]
          exact mem_seqClosureStep_iff.mpr (Or.inl hxA)
        exact Set.disjoint_left.mp hU0_disj hxU0 hx_step
      have hc : r_β ∈ seqClosureStep prev.τ A_β ∧ r_β ∉ A_β := ⟨hr_in_step, hcl.2⟩
      let I_β := Classical.choose (hex_J_of_step hc.1 hc.2)
      have hIβ_spec := Classical.choose_spec (hex_J_of_step hc.1 hc.2)
      have hIβ_mem : I_β ∈ ℐ' := by
        dsimp only [ℐ']
        exact dite_eq_left_of_eq_true (eq_true hc) ▸ Set.mem_insert _ _
      exact ⟨I_β, hIβ_mem, hIβ_spec.1, h_conv_pres I_β hIβ_mem r_β hIβ_spec.2.1⟩
  · intro γ hγ hγ_lt
    rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hγ_lt) with hγ_lt_β | rfl
    · obtain ⟨ρ, hρ_cl⟩ := hprev.2.2.2.2.2.2.2 γ hγ hγ_lt_β
      exact ⟨ρ, isClosed_mono_of_subset_basis hτ_sub hρ_cl⟩
    · exact ⟨ρ_β, isClosed_badBranchSet_of_subsingleton hτ'_basis hτ'_tau0 hUn_open hU_cov hUB_sub⟩

private lemma exists_limitStage_witness (hbc : Cardinal.boundingNumber = Cardinal.continuum)
    {l : Ordinal.{0}} (hl : Order.IsSuccLimit l) (_hl_le : l ≤ Cardinal.continuum.ord)
    {prev : ∀ β < l, StageData}
    (hvalid : ∀ (β : Ordinal.{0}) (hβ : β < l), ValidStage hbc β (prev β hβ))
    (hmono : ∀ {β₁ β₂ : Ordinal.{0}} (h₁ : β₁ < l) (h₂ : β₂ < l), β₁ ≤ β₂ →
      (prev β₁ h₁).τ ⊆ (prev β₂ h₂).τ ∧ (prev β₁ h₁).ℐ ⊆ (prev β₂ h₂).ℐ) :
    let next : StageData :=
      ⟨⋃ β : Set.Iio l, (prev β.1 β.2).τ, ⋃ β : Set.Iio l, (prev β.1 β.2).ℐ⟩
    (∀ (β : Ordinal.{0}) (hβ : β < l),
      (prev β hβ).τ ⊆ next.τ ∧ (prev β hβ).ℐ ⊆ next.ℐ) ∧
    ValidStage hbc l next := by
  classical
  let τ_l := ⋃ β : Set.Iio l, (prev β.1 β.2).τ
  let ℐ_l := ⋃ β : Set.Iio l, (prev β.1 β.2).ℐ
  have h0l : (0 : Ordinal.{0}) < l := hl.pos
  have hsub_each : ∀ (β : Ordinal.{0}) (hβ : β < l),
      (prev β hβ).τ ⊆ τ_l ∧ (prev β hβ).ℐ ⊆ ℐ_l := fun β hβ ↦
    ⟨Set.subset_iUnion (fun x : Set.Iio l ↦ (prev x.1 x.2).τ) ⟨β, hβ⟩,
     Set.subset_iUnion (fun x : Set.Iio l ↦ (prev x.1 x.2).ℐ) ⟨β, hβ⟩⟩
  have hτl_basis : IsClopenBasis τ_l := by
    have : Nonempty (Set.Iio l) := ⟨⟨0, h0l⟩⟩
    refine IsClopenBasis.iUnion_chain (fun β : Set.Iio l ↦ (hvalid β.1 β.2).1) ?_
    intro i j
    refine ⟨⟨max i.1 j.1, Set.mem_Iio.mpr (max_lt i.2 j.2)⟩,
      (hmono i.2 (max_lt i.2 j.2) (le_max_left _ _)).1,
      (hmono j.2 (max_lt i.2 j.2) (le_max_right _ _)).1⟩
  have hτl_tau0 : tau0 ⊆ τ_l := (hvalid 0 h0l).2.1.trans (hsub_each 0 h0l).1
  have hconv_l : ∀ I ∈ ℐ_l, ∃ q : ℚ, SeqConvergesIn τ_l I q := by
    intro I hI
    obtain ⟨⟨β₁, hβ₁⟩, hI₁⟩ := Set.mem_iUnion.mp hI
    obtain ⟨q, hq⟩ := (hvalid β₁ hβ₁).2.2.2.1 I hI₁
    refine ⟨q, seqConvergesIn_iff.mpr ⟨(seqConvergesIn_iff.mp hq).1, fun W hW hqW ↦ ?_⟩⟩
    obtain ⟨⟨β₂, hβ₂⟩, hW₂⟩ := Set.mem_iUnion.mp hW
    let β₃ := max β₁ β₂
    have hβ₃ : β₃ < l := max_lt hβ₁ hβ₂
    obtain ⟨q', hq'⟩ := (hvalid β₃ hβ₃).2.2.2.1 I ((hmono hβ₁ hβ₃ (le_max_left _ _)).2 hI₁)
    have hqq' : q' = q := by
      have hsub13 := (hmono hβ₁ hβ₃ (le_max_left _ _)).1
      have hq'1 := seqConvergesIn_of_subset_basis hsub13 hq'
      let _ : TopologicalSpace ℚ := basisTopology (prev β₁ hβ₁).τ
      have ht2 := (hvalid β₁ hβ₁).1.t2Space_of_tau0_subset (hvalid β₁ hβ₁).2.1
      by_contra hne
      obtain ⟨U₁, U₂, hU₁, hU₂, hq'U₁, hqU₂, hdisj⟩ := t2_separation hne
      obtain ⟨V₁, hV₁, hq'V₁, hV₁U₁⟩ :=
        @TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open
          ℚ (basisTopology (prev β₁ hβ₁).τ) (prev β₁ hβ₁).τ (hvalid β₁ hβ₁).1.isTopologicalBasis
          q' U₁ hq'U₁ hU₁
      obtain ⟨V₂, hV₂, hqV₂, hV₂U₂⟩ :=
        @TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open
          ℚ (basisTopology (prev β₁ hβ₁).τ) (prev β₁ hβ₁).τ (hvalid β₁ hβ₁).1.isTopologicalBasis
          q U₂ hqU₂ hU₂
      obtain ⟨x, hxI, hxn⟩ :=
        ((seqConvergesIn_iff.mp hq'1).1.sdiff
          (((seqConvergesIn_iff.mp hq'1).2 V₁ hV₁ hq'V₁).union
            ((seqConvergesIn_iff.mp hq).2 V₂ hV₂ hqV₂))).nonempty
      have hxV₁ : x ∈ V₁ := by by_contra hnot; exact hxn (Or.inl ⟨hxI, hnot⟩)
      have hxV₂ : x ∈ V₂ := by by_contra hnot; exact hxn (Or.inr ⟨hxI, hnot⟩)
      exact Set.disjoint_left.mp hdisj (hV₁U₁ hxV₁) (hV₂U₂ hxV₂)
    subst hqq'
    exact (seqConvergesIn_iff.mp hq').2 W ((hmono hβ₂ hβ₃ (le_max_right _ _)).1 hW₂) hqW
  refine ⟨hsub_each, hτl_basis, hτl_tau0, ?_, hconv_l, ?_, ?_, ?_, ?_⟩
  · intro hl_lt
    have hreg_c : Cardinal.continuum.IsRegular := hbc ▸ isRegular_boundingNumber
    have hcard_iio : #(Set.Iio l) = Cardinal.lift.{1, 0} l.card := by simp
    have hl_card_lt : l.card < Cardinal.continuum := Cardinal.lt_ord.mp hl_lt
    have hlift_lt : Cardinal.lift.{0, 1} #(Set.Iio l) <
        (Cardinal.lift.{1, 0} Cardinal.continuum).ord.cof := by
      rw [Cardinal.lift_uzero, hcard_iio, ← Cardinal.lift_ord, ← Ordinal.lift_cof, hreg_c.cof_ord]
      exact Cardinal.lift_lt.mpr hl_card_lt
    have hsup_τ : (⨆ β : Set.Iio l, #(prev β.1 β.2).τ) < Cardinal.continuum :=
      Cardinal.lift_iSup_lt_of_lt_cof_ord (a := Cardinal.continuum) hlift_lt fun β ↦
        ((hvalid β.1 β.2).2.2.1 (β.2.trans hl_lt)).1
    have hsup_ℐ : (⨆ β : Set.Iio l, #(prev β.1 β.2).ℐ) < Cardinal.continuum :=
      Cardinal.lift_iSup_lt_of_lt_cof_ord (a := Cardinal.continuum) hlift_lt fun β ↦
        ((hvalid β.1 β.2).2.2.1 (β.2.trans hl_lt)).2
    have hle_τ : #τ_l ≤ l.card * ⨆ β : Set.Iio l, #(prev β.1 β.2).τ := by
      rw [← Cardinal.lift_le.{1, 0}]
      have h1 : Cardinal.lift.{1, 0} #τ_l ≤ #(Σ β : Set.Iio l, ↥(prev β.1 β.2).τ) := by
        have hex : ∀ W : τ_l, ∃ β : Set.Iio l, W.1 ∈ (prev β.1 β.2).τ := fun W ↦
          Set.mem_iUnion.mp W.2
        choose idx hidx using hex
        have hmk := (@Cardinal.lift_mk_le.{1, 0} τ_l (Σ β : Set.Iio l, ↥(prev β.1 β.2).τ)).mpr
          ⟨⟨fun W ↦ ⟨idx W, ⟨W.1, hidx W⟩⟩,
            fun _ _ h ↦ Subtype.ext (congr_arg (fun s : Σ β : Set.Iio l, ↥(prev β.1 β.2).τ ↦
              s.2.1) h)⟩⟩
        rwa [Cardinal.lift_id] at hmk
      calc Cardinal.lift.{1, 0} #τ_l
          ≤ #(Σ β : Set.Iio l, ↥(prev β.1 β.2).τ) := h1
        _ = Cardinal.sum.{1, 0} fun β : Set.Iio l ↦ #(prev β.1 β.2).τ :=
            Cardinal.mk_sigma _
        _ ≤ Cardinal.sum.{1, 0} fun _ : Set.Iio l ↦ (⨆ β : Set.Iio l, #(prev β.1 β.2).τ) :=
            Cardinal.sum_le_sum.{1, 0} _ _ fun β ↦
              le_ciSup ⟨Cardinal.continuum, fun _ ⟨γ, hγ⟩ ↦ hγ ▸
                ((hvalid γ.1 γ.2).2.2.1 (γ.2.trans hl_lt)).1.le⟩ β
        _ = #(Set.Iio l) * Cardinal.lift.{1, 0} (⨆ β : Set.Iio l, #(prev β.1 β.2).τ) := by
            rw [Cardinal.sum_const, Cardinal.lift_uzero]
        _ = Cardinal.lift.{1, 0} (l.card * ⨆ β : Set.Iio l, #(prev β.1 β.2).τ) := by
            rw [hcard_iio, Cardinal.lift_mul]
    have hle_ℐ : #ℐ_l ≤ l.card * ⨆ β : Set.Iio l, #(prev β.1 β.2).ℐ := by
      rw [← Cardinal.lift_le.{1, 0}]
      have h1 : Cardinal.lift.{1, 0} #ℐ_l ≤ #(Σ β : Set.Iio l, ↥(prev β.1 β.2).ℐ) := by
        have hex : ∀ I : ℐ_l, ∃ β : Set.Iio l, I.1 ∈ (prev β.1 β.2).ℐ := fun I ↦
          Set.mem_iUnion.mp I.2
        choose idx hidx using hex
        have hmk := (@Cardinal.lift_mk_le.{1, 0} ℐ_l (Σ β : Set.Iio l, ↥(prev β.1 β.2).ℐ)).mpr
          ⟨⟨fun I ↦ ⟨idx I, ⟨I.1, hidx I⟩⟩,
            fun _ _ h ↦ Subtype.ext (congr_arg (fun s : Σ β : Set.Iio l, ↥(prev β.1 β.2).ℐ ↦
              s.2.1) h)⟩⟩
        rwa [Cardinal.lift_id] at hmk
      calc Cardinal.lift.{1, 0} #ℐ_l
          ≤ #(Σ β : Set.Iio l, ↥(prev β.1 β.2).ℐ) := h1
        _ = Cardinal.sum.{1, 0} fun β : Set.Iio l ↦ #(prev β.1 β.2).ℐ :=
            Cardinal.mk_sigma _
        _ ≤ Cardinal.sum.{1, 0} fun _ : Set.Iio l ↦ (⨆ β : Set.Iio l, #(prev β.1 β.2).ℐ) :=
            Cardinal.sum_le_sum.{1, 0} _ _ fun β ↦
              le_ciSup ⟨Cardinal.continuum, fun _ ⟨γ, hγ⟩ ↦ hγ ▸
                ((hvalid γ.1 γ.2).2.2.1 (γ.2.trans hl_lt)).2.le⟩ β
        _ = #(Set.Iio l) * Cardinal.lift.{1, 0} (⨆ β : Set.Iio l, #(prev β.1 β.2).ℐ) := by
            rw [Cardinal.sum_const, Cardinal.lift_uzero]
        _ = Cardinal.lift.{1, 0} (l.card * ⨆ β : Set.Iio l, #(prev β.1 β.2).ℐ) := by
            rw [hcard_iio, Cardinal.lift_mul]
    exact ⟨hle_τ.trans_lt (Cardinal.mul_lt_of_lt Cardinal.aleph0_lt_continuum.le hl_card_lt hsup_τ),
      hle_ℐ.trans_lt (Cardinal.mul_lt_of_lt Cardinal.aleph0_lt_continuum.le hl_card_lt hsup_ℐ)⟩
  · intro q t
    obtain ⟨I, hI0, hIQ, hIconv0⟩ := (hvalid 0 h0l).2.2.2.2.1 q t
    have hIl : I ∈ ℐ_l := (hsub_each 0 h0l).2 hI0
    obtain ⟨q', hq'⟩ := hconv_l I hIl
    have hqq' : q' = q := by
      have hq'0 := seqConvergesIn_of_subset_basis (hsub_each 0 h0l).1 hq'
      let _ : TopologicalSpace ℚ := basisTopology (prev 0 h0l).τ
      have ht2 := (hvalid 0 h0l).1.t2Space_of_tau0_subset (hvalid 0 h0l).2.1
      by_contra hne
      obtain ⟨U₁, U₂, hU₁, hU₂, hq'U₁, hqU₂, hdisj⟩ := t2_separation hne
      obtain ⟨V₁, hV₁, hq'V₁, hV₁U₁⟩ :=
        @TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open
          ℚ (basisTopology (prev 0 h0l).τ) (prev 0 h0l).τ (hvalid 0 h0l).1.isTopologicalBasis
          q' U₁ hq'U₁ hU₁
      obtain ⟨V₂, hV₂, hqV₂, hV₂U₂⟩ :=
        @TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open
          ℚ (basisTopology (prev 0 h0l).τ) (prev 0 h0l).τ (hvalid 0 h0l).1.isTopologicalBasis
          q U₂ hqU₂ hU₂
      obtain ⟨x, hxI, hxn⟩ :=
        ((seqConvergesIn_iff.mp hq'0).1.sdiff
          (((seqConvergesIn_iff.mp hq'0).2 V₁ hV₁ hq'V₁).union
            ((seqConvergesIn_iff.mp hIconv0).2 V₂ hV₂ hqV₂))).nonempty
      have hxV₁ : x ∈ V₁ := by by_contra hnot; exact hxn (Or.inl ⟨hxI, hnot⟩)
      have hxV₂ : x ∈ V₂ := by by_contra hnot; exact hxn (Or.inr ⟨hxI, hnot⟩)
      exact Set.disjoint_left.mp hdisj (hV₁U₁ hxV₁) (hV₂U₂ hxV₂)
    subst hqq'
    exact ⟨I, hIl, hIQ, hq'⟩
  · intro I hI
    obtain ⟨⟨β, hβ⟩, hIβ⟩ := Set.mem_iUnion.mp hI
    exact (hvalid β hβ).2.2.2.2.2.1 I hIβ
  · intro β hβ hβl hcl
    have hβ1 : β + 1 < l := hl.add_one_lt hβl
    have hcl1 : (enumRatInfPairs ⟨β, hβ⟩).1 ∈
        @closure ℚ (basisTopology (prev (β + 1) hβ1).τ) (enumRatInfPairs ⟨β, hβ⟩).2.1 \
          (enumRatInfPairs ⟨β, hβ⟩).2.1 :=
      ⟨closure_mono_of_subset_basis (hsub_each (β + 1) hβ1).1 _ hcl.1, hcl.2⟩
    obtain ⟨I, hI1, hIA, hIconv1⟩ :=
      (hvalid (β + 1) hβ1).2.2.2.2.2.2.1 β hβ (Order.lt_add_one_iff.mpr le_rfl) hcl1
    have hIl : I ∈ ℐ_l := (hsub_each (β + 1) hβ1).2 hI1
    obtain ⟨q', hq'⟩ := hconv_l I hIl
    have hqq' : q' = (enumRatInfPairs ⟨β, hβ⟩).1 := by
      have hq'1 := seqConvergesIn_of_subset_basis (hsub_each (β + 1) hβ1).1 hq'
      let _ : TopologicalSpace ℚ := basisTopology (prev (β + 1) hβ1).τ
      have ht2 := (hvalid (β + 1) hβ1).1.t2Space_of_tau0_subset (hvalid (β + 1) hβ1).2.1
      by_contra hne
      obtain ⟨U₁, U₂, hU₁, hU₂, hq'U₁, hqU₂, hdisj⟩ := t2_separation hne
      obtain ⟨V₁, hV₁, hq'V₁, hV₁U₁⟩ :=
        @TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open
          ℚ (basisTopology (prev (β + 1) hβ1).τ) (prev (β + 1) hβ1).τ
          (hvalid (β + 1) hβ1).1.isTopologicalBasis q' U₁ hq'U₁ hU₁
      obtain ⟨V₂, hV₂, hqV₂, hV₂U₂⟩ :=
        @TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open
          ℚ (basisTopology (prev (β + 1) hβ1).τ) (prev (β + 1) hβ1).τ
          (hvalid (β + 1) hβ1).1.isTopologicalBasis _ U₂ hqU₂ hU₂
      obtain ⟨x, hxI, hxn⟩ :=
        ((seqConvergesIn_iff.mp hq'1).1.sdiff
          (((seqConvergesIn_iff.mp hq'1).2 V₁ hV₁ hq'V₁).union
            ((seqConvergesIn_iff.mp hIconv1).2 V₂ hV₂ hqV₂))).nonempty
      have hxV₁ : x ∈ V₁ := by by_contra hnot; exact hxn (Or.inl ⟨hxI, hnot⟩)
      have hxV₂ : x ∈ V₂ := by by_contra hnot; exact hxn (Or.inr ⟨hxI, hnot⟩)
      exact Set.disjoint_left.mp hdisj (hV₁U₁ hxV₁) (hV₂U₂ hxV₂)
    subst hqq'
    exact ⟨I, hIl, hIA, hq'⟩
  · intro β hβ hβl
    have hβ1 : β + 1 < l := hl.add_one_lt hβl
    obtain ⟨ρ, hρ_cl⟩ :=
      (hvalid (β + 1) hβ1).2.2.2.2.2.2.2 β hβ (Order.lt_add_one_iff.mpr le_rfl)
    exact ⟨ρ, isClosed_mono_of_subset_basis (hsub_each (β + 1) hβ1).1 hρ_cl⟩

/-- **Theorem 2** (`Hseparable.tex:91-93, 516-520`): if $\mathfrak{b} = \mathfrak{c}$, there
exists a countable, Hausdorff, zero-dimensional Fréchet–Urysohn space that is not
$H$-separable and has $\pi$-weight $\mathfrak{c}$. -/
theorem exists_countable_frechetUrysohn_not_isHSeparable_piWeight_continuum
    (hbc : Cardinal.boundingNumber = Cardinal.continuum) :
    ∃ (X : Type) (_ : TopologicalSpace X),
      Countable X ∧ T2Space X ∧ ZeroDimensionalSpace X ∧ FrechetUrysohnSpace X ∧
      ¬ Topology.IsHSeparableSpace X ∧ TopologicalSpace.piWeight X = Cardinal.continuum := by
  classical
  let succFn : Ordinal.{0} → StageData → StageData := fun β prev ↦
    if h : β < Cardinal.continuum.ord ∧ ValidStage hbc β prev then
      Classical.choose (exists_succStage_witness hbc h.1 h.2)
    else prev
  let limFn : (l : Ordinal.{0}) → Order.IsSuccLimit l → (∀ β < l, StageData) → StageData :=
    fun l _ IH ↦
      ⟨⋃ β : Set.Iio l, (IH β.1 β.2).τ, ⋃ β : Set.Iio l, (IH β.1 β.2).ℐ⟩
  let stage : Ordinal.{0} → StageData := fun α ↦
    Ordinal.limitRecOn α initialStage succFn limFn
  have hstage_inv : ∀ α : Ordinal.{0}, α ≤ Cardinal.continuum.ord →
      ValidStage hbc α (stage α) ∧
      ∀ γ ≤ α, (stage γ).τ ⊆ (stage α).τ ∧ (stage γ).ℐ ⊆ (stage α).ℐ := by
    intro α
    refine Ordinal.limitRecOn α ?_ ?_ ?_
    · intro _
      have h0 : stage 0 = initialStage := Ordinal.limitRecOn_zero _ _ _
      rw [h0]
      refine ⟨validStage_zero hbc, fun γ hγ ↦ ?_⟩
      obtain rfl : γ = 0 := nonpos_iff_eq_zero.mp hγ
      rw [h0]
      exact ⟨Set.Subset.rfl, Set.Subset.rfl⟩
    · intro β ih hβ1
      have hβ : β < Cardinal.continuum.ord := lt_of_lt_of_le (Order.lt_add_one_iff.mpr le_rfl) hβ1
      obtain ⟨hβ_valid, hβ_mono⟩ := ih hβ.le
      have hstep_eq : stage (β + 1) =
          Classical.choose (exists_succStage_witness hbc hβ hβ_valid) := by
        dsimp only [stage]
        rw [Ordinal.limitRecOn_add_one]
        dsimp only [succFn]
        exact dite_eq_left_of_eq_true (eq_true ⟨hβ, hβ_valid⟩)
      have hspec := Classical.choose_spec (exists_succStage_witness hbc hβ hβ_valid)
      rw [hstep_eq]
      refine ⟨hspec.2.2, fun γ hγ ↦ ?_⟩
      rcases lt_or_eq_of_le hγ with hγ_lt | rfl
      · have hγ_le : γ ≤ β := Order.lt_add_one_iff.mp hγ_lt
        exact ⟨(hβ_mono γ hγ_le).1.trans hspec.1, (hβ_mono γ hγ_le).2.trans hspec.2.1⟩
      · rw [hstep_eq]
        exact ⟨Set.Subset.rfl, Set.Subset.rfl⟩
    · intro l hl ih hl_le
      have hlim_eq : stage l =
          ⟨⋃ β : Set.Iio l, (stage β.1).τ, ⋃ β : Set.Iio l, (stage β.1).ℐ⟩ := by
        dsimp only [stage]
        rw [Ordinal.limitRecOn_limit _ _ _ _ hl]
      have hlim_w := exists_limitStage_witness hbc hl hl_le
        (fun β hβ ↦ (ih β hβ (hβ.le.trans hl_le)).1)
        (fun {β₁ β₂} h₁ h₂ h12 ↦ (ih β₂ h₂ (h₂.le.trans hl_le)).2 β₁ h12)
      rw [hlim_eq]
      refine ⟨hlim_w.2, fun γ hγ ↦ ?_⟩
      rcases lt_or_eq_of_le hγ with hγ_lt | rfl
      · exact hlim_w.1 γ hγ_lt
      · rw [hlim_eq]
        exact ⟨Set.Subset.rfl, Set.Subset.rfl⟩
  let s_final := stage Cardinal.continuum.ord
  have hfinal := (hstage_inv Cardinal.continuum.ord le_rfl).1
  let τ_c := s_final.τ
  let _ : TopologicalSpace ℚ := basisTopology τ_c
  have hτ_basis : IsClopenBasis τ_c := hfinal.1
  have hτ_tau0 : tau0 ⊆ τ_c := hfinal.2.1
  have : T2Space ℚ := hτ_basis.t2Space_of_tau0_subset hτ_tau0
  have hQ_dense : ∀ t : List Bool, Dense (Q_part t) := by
    intro t
    rw [dense_iff_inter_open]
    intro O hO hOne
    obtain ⟨q, hqO⟩ := hOne
    obtain ⟨W, hWτ, hqW, hWO⟩ :=
      @TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open
        ℚ (basisTopology τ_c) τ_c hτ_basis.isTopologicalBasis q O hqO hO
    obtain ⟨I, _, hIQ, hIconv⟩ := hfinal.2.2.2.2.1 q t
    have hconv' := seqConvergesIn_iff.mp hIconv
    obtain ⟨x, hxI, hxW⟩ := (hconv'.1.sdiff (hconv'.2 W hWτ hqW)).nonempty
    have hxW' : x ∈ W := by by_contra hnot; exact hxW ⟨hxI, hnot⟩
    exact ⟨x, hWO hxW', hIQ hxI⟩
  have h_not_H : ¬ Topology.IsHSeparableSpace ℚ :=
    not_isHSeparableSpace_of_dense_Q_part hτ_basis hQ_dense
      (fun α ↦ hfinal.2.2.2.2.2.2.2 α.1 (hbc ▸ α.2) (hbc ▸ α.2))
  have h_fu : FrechetUrysohnSpace ℚ := by
    refine ⟨fun A q hq ↦ ?_⟩
    by_cases hqA : q ∈ A
    · exact ⟨fun _ ↦ q, fun _ ↦ hqA, tendsto_const_nhds⟩
    · have hA_inf : A.Infinite := by
        intro hA_fin
        have hA_cl : IsClosed A := hA_fin.isClosed
        exact hqA (hA_cl.closure_eq ▸ hq)
      let p : ℚ × {A : Set ℚ // A.Infinite} := (q, ⟨A, hA_inf⟩)
      let idx := enumRatInfPairs.symm p
      have hidx_eq : enumRatInfPairs idx = p := enumRatInfPairs.apply_symm_apply p
      have hcl_idx : (enumRatInfPairs idx).1 ∈
          closure (enumRatInfPairs idx).2.1 \ (enumRatInfPairs idx).2.1 := by
        rw [hidx_eq]
        exact ⟨hq, hqA⟩
      obtain ⟨I, _, hIA, hIconv⟩ := hfinal.2.2.2.2.2.2.1 idx.1 idx.2 idx.2 hcl_idx
      rw [hidx_eq] at hIA hIconv
      exact seqConvergesIn_imp_mem_seqClosure hτ_basis hIconv hIA
  have h_pi_eq : TopologicalSpace.piWeight ℚ = Cardinal.continuum := by
    apply le_antisymm
    · have hle_tau : TopologicalSpace.piWeight ℚ ≤ #τ_c :=
        (TopologicalSpace.piWeight_le_topologicalWeight (X := ℚ)).trans
          (TopologicalSpace.topologicalWeight_le_card_of_isTopologicalBasis
            hτ_basis.isTopologicalBasis)
      have hle_pow : #τ_c ≤ Cardinal.continuum := by
        calc #τ_c ≤ #(Set ℚ) := Cardinal.mk_set_le τ_c
          _ = Cardinal.continuum := by
              rw [Cardinal.mk_set, Cardinal.mk_denumerable ℚ, Cardinal.two_power_aleph0]
      exact hle_tau.trans hle_pow
    · rw [← hbc]
      by_contra! hlt
      have hlt' : TopologicalSpace.piWeight ℚ < Cardinal.lift.{0} Cardinal.boundingNumber := by
        simpa using hlt
      exact h_not_H (Topology.IsHSeparableSpace.of_countable_piWeight_lt_boundingNumber hlt')
  refine ⟨ℚ, basisTopology τ_c, inferInstance, inferInstance,
    hτ_basis.zeroDimensionalSpace, h_fu, h_not_H, h_pi_eq⟩

end

end Papers.arxiv_2509_22590
