module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Ramanujam, Vaishnavi Sundararajan, S P
   Suresh, "Protocol insecurity with finitely many sessions and XOR", arXiv:2506.24072,
   https://arxiv.org/abs/2506.24072. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_24072.Zaps

/-!
# Typed Terms in Proofs and Typed Normal Derivations

This module formalizes Section 3.2 (`main.tex:570–645`) of R Ramanujam, Vaishnavi Sundararajan,
and S P Suresh, *Protocol insecurity with finitely many sessions and XOR* (`arXiv:2506.24072`).

## Main definitions

* `Papers.arxiv_2506_24072.IsTypedDeriv`: typed derivations (`def:typed-proofs`,
  `main.tex:617–619`).

## Main results

* `Papers.arxiv_2506_24072.cor_whconst_proofs`: Corollary `cor:whconst-proofs`
  (`main.tex:585–592`).
* `Papers.arxiv_2506_24072.lem_sigmax_in_sigmaTp`, `lem_sigmax_in_sigmaTp_of_zero_mem`,
  `counterexample_lem_sigmax_in_sigmaTp_literal`: Lemma `lem:sigmax-in-sigmaTp`
  (`main.tex:596–605`) with its sharp `t ≠ 0` repair and compiling counterexample when `0 ∉ X₀`.
* `Papers.arxiv_2506_24072.lem_earlier_proof`: Lemma `lem:earlier-proof` (`main.tex:607–612`).
* `Papers.arxiv_2506_24072.thm_rustur`: Theorem `thm:rustur` (`main.tex:621–645`).
-/

public section

namespace Papers.arxiv_2506_24072

universe u v w

section TypedProofs
variable {V : Type u} {N : Type v} {K : Type w}
variable [LinearOrder V] [LinearOrder N] [LinearOrder K]

/-! ### Corollary `cor:whconst-proofs` (`main.tex:585–592`) -/

/-- **Corollary `cor:whconst-proofs`** (`main.tex:585–592`): if `X ∪ {t} ⊆ T_p` and `X ⊢_dy t`,
then there is a proof `π*` of `nf(Xσ) ⊢ nf(tσ)` with `terms(π*) ⊆ nf(T_p σ)` such that every
subproof `δ*` of `π*` ending in `pk`, `pair`, `senc`, or `aenc` has conclusion in `nf(Dσ)`. -/
theorem cor_whconst_proofs {k : ℕ} {zero : N} {keyToName : K ↪ N} {secret : N}
    {prot : Protocol V N K} {sessions : Fin k → Session V N K}
    {ξ : List (Term V N K × Term V N K)} {σ : Subst V N K}
    {X : Finset (Term V N K)} {t : Term V N K}
    (hXt : insert t X ⊆ constSet keyToName secret prot sessions ξ)
    (hder : Derivation.Derives zero keyToName X t) :
    ∃ π' : Derivation zero keyToName (Term.nf zero (σ.apply t)),
      π'.axioms ⊆ σ.nfApplySet zero X ∧
      π'.terms ⊆ σ.nfApplySet zero (constSet keyToName secret prot sessions ξ) ∧
      ∀ {s' : Term V N K} (δ' : Derivation zero keyToName s'),
        Derivation.IsSubproof δ' π' →
        (δ'.lastRule = .pk ∨ δ'.lastRule = .pair ∨ δ'.lastRule = .senc ∨ δ'.lastRule = .aenc) →
        s' ∈ typedSet zero keyToName secret prot sessions ξ σ := by
  rcases Derivation.exists_normal_derivation hder with ⟨π, hπn, hπax⟩
  have hterms : π.terms ⊆ constSet keyToName secret prot sessions ξ := by
    have hsub := (Derivation.subterm_property π hπn hπax).1
    have hst := Term.subtermsSet_mono (keyToName := keyToName) hXt
    rw [subtermsSet_constSet] at hst
    exact hsub.trans hst
  refine ⟨Derivation.substDeriv σ π, ?_, ?_, ?_⟩
  · rw [Derivation.axioms_substDeriv]
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
    exact Subst.mem_nfApplySet.mpr ⟨a, hπax ha, rfl⟩
  · rw [Derivation.terms_substDeriv]
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
    exact Subst.mem_nfApplySet.mpr ⟨a, hterms ha, rfl⟩
  · intro s' δ' hsub hlr
    rcases Derivation.exists_preimage_of_isSubproof_substDeriv σ π δ' hsub with
      ⟨s, δ, hδsub, rfl, hδlr⟩
    have hs_const : s ∈ constSet keyToName secret prot sessions ξ :=
      hterms hδsub.conc_mem_terms
    have hs_std_nv : s.IsStandard ∧ ¬ s.IsVar := by
      rw [hδlr] at hlr
      cases δ with
      | pk _ => exact ⟨trivial, by simp⟩
      | pair _ _ => exact ⟨trivial, by simp⟩
      | senc _ _ => exact ⟨trivial, by simp⟩
      | aenc _ _ => exact ⟨trivial, by simp⟩
      | ax _ | splitL _ | splitR _ | sdec _ _ | adec _ _ | xor _ _ =>
        simp at hlr
    exact mem_typedSet.mpr ⟨s, mem_stdNonVarSet.mpr ⟨hs_const, hs_std_nv⟩, rfl⟩

/-! ### Lemma `lem:sigmax-in-sigmaTp` (`main.tex:596–605`) -/

private theorem mem_nfXorSet_exists_tp {zero : N} {ts : List (Term V N K)} {v : Term V N K}
    (hv : v ∈ Term.nfXorSet zero ts) :
    ∃ u ∈ ts, v ∈ Term.stdFactors zero (Term.nf zero u) := by
  induction ts with
  | nil => simp at hv
  | cons u us ih =>
    simp only [Term.nfXorSet_cons, Finset.mem_symmDiff] at hv
    rcases hv with ⟨hu, _⟩ | ⟨hus, _⟩
    · exact ⟨u, List.mem_cons_self, hu⟩
    · rcases ih hus with ⟨w, hw, hvw⟩
      exact ⟨w, List.mem_cons_of_mem u hw, hvw⟩

/-- Helper: in any derivation `δ` whose conclusion `s` contains standard nonzero `t` as a subterm,
if `t` is not a subterm of any immediate premise of `δ`, then `δ` ends in `ax`, `pk`, `pair`,
`senc`, or `aenc`, and in the constructor cases `t = s`. -/
private theorem minimal_subproof_subterm_cases {zero : N} {keyToName : K ↪ N}
    {t s : Term V N K} (htstd : t.IsStandard) (htnz : t ≠ .name zero)
    (δ : Derivation zero keyToName s)
    (hts : t ∈ Term.subterms keyToName s)
    (hch : Derivation.ChildrenSat (fun w => t ∉ Term.subterms keyToName w) δ) :
    δ.lastRule = .ax ∨
      (t = s ∧ (δ.lastRule = .pk ∨ δ.lastRule = .pair ∨
        δ.lastRule = .senc ∨ δ.lastRule = .aenc)) := by
  cases δ with
  | ax _ => exact Or.inl rfl
  | splitL π =>
    exfalso
    exact hch (Term.mem_subterms_trans (by
      rw [Term.subterms_pair]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Term.self_mem_subterms _ _))) hts)
  | splitR π =>
    exfalso
    exact hch (Term.mem_subterms_trans (by
      rw [Term.subterms_pair]
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Term.self_mem_subterms _ _))) hts)
  | sdec π₁ _ =>
    exfalso
    exact hch.1 (Term.mem_subterms_trans (by
      rw [Term.subterms_senc]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Term.self_mem_subterms _ _))) hts)
  | adec π₁ _ =>
    exfalso
    exact hch.1 (Term.mem_subterms_trans (by
      simp [Term.subterms_aenc, Term.self_mem_subterms]) hts)
  | pk _ =>
    simp only [Term.subterms_pk, Finset.mem_insert, Finset.mem_singleton] at hts
    rcases hts with rfl | rfl
    · exact Or.inr ⟨rfl, Or.inl rfl⟩
    · exact absurd (Term.self_mem_subterms keyToName _) hch
  | pair _ _ =>
    simp only [Term.subterms_pair, Finset.mem_insert, Finset.mem_union] at hts
    rcases hts with rfl | h1 | h2
    · exact Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩
    · exact absurd h1 hch.1
    · exact absurd h2 hch.2
  | senc _ _ =>
    simp only [Term.subterms_senc, Finset.mem_insert, Finset.mem_union] at hts
    rcases hts with rfl | h1 | h2
    · exact Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact absurd h1 hch.1
    · exact absurd h2 hch.2
  | aenc _ _ =>
    rename_i u k' _ _
    simp only [Term.subterms_aenc, Finset.mem_insert] at hts
    rcases hts with rfl | rfl | rfl | hu
    · exact Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩
    · exact absurd (Term.self_mem_subterms keyToName (.pk k')) hch.2
    · exact absurd (by simp [Term.subterms_pk]) hch.2
    · exact absurd hu hch.1
  | xor ps ht =>
    rename_i ts
    exfalso
    have hsnorm : Term.IsNormalized zero s := Derivation.isNormalized_conc (.xor ps ht)
    have hsf : Term.stdFactors zero s = Term.nfXorSet zero ts := by
      rw [ht, Term.stdFactors_nf_xor]
    have hex_fac : ∃ f ∈ Term.stdFactors zero s, t ∈ Term.subterms keyToName f := by
      by_cases hsstd : s.IsStandard
      · have hsnz : s ≠ .name zero := by
          intro h0; rw [h0, Term.subterms_name, Finset.mem_singleton] at hts; exact htnz hts
        refine ⟨s, ?_, hts⟩
        rw [Term.stdFactors_of_standard_ne_zero hsstd hsnz]
        exact Finset.mem_singleton_self s
      · cases hs_eq : s with
        | var _ | name _ | pk _ | pair _ _ | senc _ _ | aenc _ _ =>
          exact absurd (hs_eq ▸ trivial) hsstd
        | xor ls =>
          rw [hs_eq, Term.subterms_xor_eq, Finset.mem_insert, Finset.mem_biUnion] at hts
          rcases hts with rfl | ⟨f, hf, htf⟩
          · exact absurd htstd (by simp)
          · have hsnz : Term.xor ls ≠ .name zero := by simp
            rw [Multiset.mem_toFinset] at hf
            have hnorm' : Term.IsNormalized zero (.xor ls) := hs_eq ▸ hsnorm
            exact ⟨f, (Term.mem_factors_iff_mem_stdFactors hnorm' hsnz).mp hf, htf⟩
    rcases hex_fac with ⟨f, hf, htf⟩
    rw [hsf] at hf
    rcases mem_nfXorSet_exists_tp hf with ⟨u, hu, hfu⟩
    have hunorm : Term.IsNormalized zero u :=
      Derivation.isNormalized_conc (Derivation.getByMem ps hu)
    rw [hunorm.nf_eq] at hfu
    have hunz : u ≠ .name zero := fun h => by
      rw [h, Term.stdFactors_name_zero] at hfu; exact Finset.notMem_empty f hfu
    have hffac : f ∈ u.factors := (Term.mem_factors_iff_mem_stdFactors hunorm hunz).mpr hfu
    exact hch u hu (Term.mem_subterms_trans (Term.factor_mem_subterms hffac) htf)

/-- **Lemma `lem:sigmax-in-sigmaTp`** (`main.tex:596–605`), sharp repaired statement:
if `i ≤ ξ.length` and `t` is a standard normalized **nonzero** term in `st(nf(Xᵢσ))`, then either
`t` is typed or `t ∈ st(nf(r_k σ))` for some `k < i`. -/
theorem lem_sigmax_in_sigmaTp {k : ℕ} {zero : N} {keyToName : K ↪ N} {secret : N}
    {prot : Protocol V N K} {sessions : Fin k → Session V N K}
    {ξ : List (Term V N K × Term V N K)} {σ : Subst V N K}
    (hprot : prot.WellFormed zero keyToName)
    (hrun : IsRunOfSessions zero keyToName prot sessions ξ σ)
    {i : ℕ} (hi : i ≤ ξ.length) {t : Term V N K}
    (htstd : t.IsStandard) (htnorm : Term.IsNormalized zero t) (htnz : t ≠ .name zero)
    (htmem : t ∈ Term.subtermsSet keyToName
      (σ.nfApplySet zero (knowledgeAt prot.initKnowledge ξ i))) :
    IsTyped zero (typedSet zero keyToName secret prot sessions ξ σ) t ∨
      ∃ j < i, ∃ hj : j < ξ.length,
        t ∈ Term.subterms keyToName (Term.nf zero (σ.apply (ξ[j]).1)) := by
  rcases Term.mem_subtermsSet.mp htmem with ⟨w, hw, htw⟩
  rcases Subst.mem_nfApplySet.mp hw with ⟨u, hu, rfl⟩
  rcases mem_knowledgeAt.mp hu with hu0 | ⟨p, hp, rfl⟩
  · left
    have ⟨hug, hunorm⟩ := hprot.1 u hu0
    have hnf_u : Term.nf zero (σ.apply u) = u := by
      rw [σ.apply_eq_self_of_isGround hug, hunorm.nf_eq]
    rw [hnf_u] at htw
    have ht_const : t ∈ constSet keyToName secret prot sessions ξ :=
      mem_constSet_trans (initKnowledge_subset_constSet keyToName secret prot sessions ξ hu0) htw
    have htg : t.IsGround := by
      simp only [Term.isGround_iff_vars_eq_empty, Finset.eq_empty_iff_forall_notMem] at hug ⊢
      intro x hx; exact hug x (Term.vars_subset_of_mem_subterms htw hx)
    have htnv : ¬ t.IsVar := by
      cases t with
      | var _ => simp at htg
      | name _ | pk _ | pair _ _ | senc _ _ | aenc _ _ | xor _ => simp
    have htD : t ∈ stdNonVarSet keyToName secret prot sessions ξ :=
      mem_stdNonVarSet.mpr ⟨ht_const, htstd, htnv⟩
    refine ⟨htstd, htnorm, mem_typedSet.mpr ⟨t, htD, ?_⟩⟩
    rw [σ.apply_eq_self_of_isGround htg, htnorm.nf_eq]
  · rcases List.mem_iff_getElem.mp hp with ⟨m, hm_take, rfl⟩
    have hm_lt : m < ξ.length := by rw [List.length_take] at hm_take; omega
    have hm_i : m < i := by rw [List.length_take] at hm_take; omega
    have hget : (ξ.take i)[m] = ξ[m] := by simp
    rw [hget] at htw
    rcases obs_honest_sends (secret := secret) hprot hrun hm_lt with ⟨Y, hYD, hYg, hYder⟩
    have hXt : insert (ξ[m]).2 (Y ∪ receivesUpTo ξ m) ⊆
        constSet keyToName secret prot sessions ξ := by
      refine Finset.insert_subset
        (stepTerms_subset_constSet _ _ _ _ _ (mem_stepTerms.mpr ⟨ξ[m], List.getElem_mem hm_lt,
          Or.inr rfl⟩))
        (Finset.union_subset (fun y hy => (mem_stdNonVarSet.mp (hYD hy)).1) ?_)
      intro r hr
      rcases mem_receivesUpTo.mp hr with ⟨l, _, hllen, rfl⟩
      exact stepTerms_subset_constSet _ _ _ _ _
        (mem_stepTerms.mpr ⟨ξ[l], List.getElem_mem hllen, Or.inl rfl⟩)
    rcases cor_whconst_proofs (σ := σ) hXt hYder with ⟨π', hπ'ax, _, hπ'cons⟩
    rcases Derivation.exists_minimal_subproof (fun w => t ∈ Term.subterms keyToName w) π' htw with
      ⟨s, δ, hδsub, hts, hδch⟩
    rcases minimal_subproof_subterm_cases htstd htnz δ hts hδch with hax | ⟨rfl, hcons⟩
    · have hs_ax : s ∈ δ.axioms := by
        cases δ with
        | ax _ => simp
        | splitL _ | splitR _ | sdec _ _ | adec _ _ | pk _ | pair _ _ | senc _ _ | aenc _ _
        | xor _ _ => simp at hax
      have hsU : s ∈ σ.nfApplySet zero (Y ∪ receivesUpTo ξ m) :=
        hπ'ax (hδsub.axioms_subset hs_ax)
      rw [Subst.nfApplySet_union, Finset.mem_union] at hsU
      rcases hsU with hsY | hsR
      · left
        rcases Subst.mem_nfApplySet.mp hsY with ⟨y, hy, rfl⟩
        have ⟨hyg, hynorm⟩ := hYg y hy
        have hy_eq : Term.nf zero (σ.apply y) = y := by
          rw [σ.apply_eq_self_of_isGround hyg, hynorm.nf_eq]
        rw [hy_eq] at hts
        have ht_const : t ∈ constSet keyToName secret prot sessions ξ :=
          mem_constSet_trans (mem_stdNonVarSet.mp (hYD hy)).1 hts
        have htg : t.IsGround := by
          simp only [Term.isGround_iff_vars_eq_empty, Finset.eq_empty_iff_forall_notMem] at hyg ⊢
          intro x hx; exact hyg x (Term.vars_subset_of_mem_subterms hts hx)
        have htnv : ¬ t.IsVar := by
          cases t with
          | var _ => simp at htg
          | name _ | pk _ | pair _ _ | senc _ _ | aenc _ _ | xor _ => simp
        refine ⟨htstd, htnorm, mem_typedSet.mpr
          ⟨t, mem_stdNonVarSet.mpr ⟨ht_const, htstd, htnv⟩, ?_⟩⟩
        rw [σ.apply_eq_self_of_isGround htg, htnorm.nf_eq]
      · right
        rcases Subst.mem_nfApplySet.mp hsR with ⟨r, hr, rfl⟩
        rcases mem_receivesUpTo.mp hr with ⟨l, hlm, hllen, rfl⟩
        exact ⟨l, lt_of_le_of_lt hlm hm_i, hllen, hts⟩
    · left
      exact ⟨htstd, htnorm, hπ'cons δ hδsub hcons⟩

/-- Literal corollary of Lemma `lem:sigmax-in-sigmaTp` (`main.tex:596–598`) when `0 ∈ X₀`:
`0` is automatically typed, so the `t ≠ 0` guard is unnecessary. -/
theorem lem_sigmax_in_sigmaTp_of_zero_mem {k : ℕ} {zero : N} {keyToName : K ↪ N} {secret : N}
    {prot : Protocol V N K} {sessions : Fin k → Session V N K}
    {ξ : List (Term V N K × Term V N K)} {σ : Subst V N K}
    (hprot : prot.WellFormed zero keyToName)
    (hrun : IsRunOfSessions zero keyToName prot sessions ξ σ)
    (h0mem : Term.name zero ∈ prot.initKnowledge)
    {i : ℕ} (hi : i ≤ ξ.length) {t : Term V N K}
    (htstd : t.IsStandard) (htnorm : Term.IsNormalized zero t)
    (htmem : t ∈ Term.subtermsSet keyToName
      (σ.nfApplySet zero (knowledgeAt prot.initKnowledge ξ i))) :
    IsTyped zero (typedSet zero keyToName secret prot sessions ξ σ) t ∨
      ∃ j < i, ∃ hj : j < ξ.length,
        t ∈ Term.subterms keyToName (Term.nf zero (σ.apply (ξ[j]).1)) := by
  by_cases ht0 : t = .name zero
  · subst ht0
    left
    have h0D : Term.name zero ∈ stdNonVarSet keyToName secret prot sessions ξ :=
      mem_stdNonVarSet.mpr
        ⟨initKnowledge_subset_constSet keyToName secret prot sessions ξ h0mem,
          trivial, by simp⟩
    exact ⟨trivial, Term.isNormalized_name zero zero,
      mem_typedSet.mpr ⟨.name zero, h0D, by simp⟩⟩
  · exact lem_sigmax_in_sigmaTp hprot hrun hi htstd htnorm ht0 htmem

/-! ### Lemma `lem:earlier-proof` (`main.tex:607–612`) -/

/-- **Lemma `lem:earlier-proof`** (`main.tex:607–612`), proved unconditionally (even without
`0 ∈ X₀`): if `i ≤ ξ.length` and `t` is standard with a normal proof `π` of `nf(Xᵢσ) ⊢ t` ending
in a destructor rule, then either `t` is typed or `nf(Xₗσ) ⊢_dy t` for some `l < i`. -/
theorem lem_earlier_proof {k : ℕ} {zero : N} {keyToName : K ↪ N} {secret : N}
    {prot : Protocol V N K} {sessions : Fin k → Session V N K}
    {ξ : List (Term V N K × Term V N K)} {σ : Subst V N K}
    (hprot : prot.WellFormed zero keyToName)
    (hrun : IsRunOfSessions zero keyToName prot sessions ξ σ)
    {i : ℕ} (hi : i ≤ ξ.length) {t : Term V N K}
    (htstd : t.IsStandard)
    (π : Derivation zero keyToName t) (hπn : π.IsNormal) (hπd : π.IsDestructor)
    (hπax : π.axioms ⊆ σ.nfApplySet zero (knowledgeAt prot.initKnowledge ξ i)) :
    IsTyped zero (typedSet zero keyToName secret prot sessions ξ σ) t ∨
      ∃ l < i, Derivation.Derives zero keyToName
        (σ.nfApplySet zero (knowledgeAt prot.initKnowledge ξ l)) t := by
  have htnorm : Term.IsNormalized zero t := Derivation.isNormalized_conc π
  have htsub : t ∈ Term.subtermsSet keyToName
      (σ.nfApplySet zero (knowledgeAt prot.initKnowledge ξ i)) :=
    (Derivation.subterm_property π hπn hπax).2 hπd (Derivation.conc_mem_terms π)
  by_cases ht0 : t = .name zero
  · subst ht0
    cases i with
    | zero =>
      left
      rw [knowledgeAt_zero] at htsub
      rcases Term.mem_subtermsSet.mp htsub with ⟨w, hw, h0w⟩
      rcases Subst.mem_nfApplySet.mp hw with ⟨u, hu0, rfl⟩
      have ⟨hug, hunorm⟩ := hprot.1 u hu0
      rw [σ.apply_eq_self_of_isGround hug, hunorm.nf_eq] at h0w
      have h0D : Term.name zero ∈ stdNonVarSet keyToName secret prot sessions ξ :=
        mem_stdNonVarSet.mpr
          ⟨mem_constSet_trans (initKnowledge_subset_constSet _ _ _ _ _ hu0) h0w,
            trivial, by simp⟩
      exact ⟨trivial, Term.isNormalized_name zero zero,
        mem_typedSet.mpr ⟨.name zero, h0D, by simp⟩⟩
    | succ i' =>
      exact Or.inr ⟨0, Nat.zero_lt_succ i', Derivation.derives_zero _⟩
  · rcases lem_sigmax_in_sigmaTp (secret := secret) hprot hrun hi htstd htnorm ht0 htsub with
      htyped | ⟨i', hi'i, hi'len, hti'⟩
    · exact Or.inl htyped
    · classical
      let P : ℕ → Prop := fun j =>
        ∃ hj : j < ξ.length, t ∈ Term.subterms keyToName (Term.nf zero (σ.apply (ξ[j]).1))
      have hexP : ∃ j, P j := ⟨i', hi'len, hti'⟩
      let j := Nat.find hexP
      have hjP : P j := Nat.find_spec hexP
      have hj_le : j ≤ i' := Nat.find_min' hexP ⟨hi'len, hti'⟩
      have hj_lt_i : j < i := lt_of_le_of_lt hj_le hi'i
      rcases hjP with ⟨hj_len, htj⟩
      have hj_der := hrun.2.2.2.2.2.2 j hj_len
      rcases Derivation.exists_normal_derivation hj_der with ⟨ρ, hρn, hρax⟩
      rcases Derivation.exists_minimal_subproof (fun w => t ∈ Term.subterms keyToName w) ρ htj with
        ⟨s, χ, hχsub, hts, hχch⟩
      have hχn : χ.IsNormal := hχsub.isNormal hρn
      have hχax : χ.axioms ⊆ σ.nfApplySet zero (knowledgeAt prot.initKnowledge ξ j) :=
        hχsub.axioms_subset.trans hρax
      by_cases hχd : χ.IsDestructor
      · have hs_sub : s ∈ Term.subtermsSet keyToName
            (σ.nfApplySet zero (knowledgeAt prot.initKnowledge ξ j)) :=
          (Derivation.subterm_property χ hχn hχax).2 hχd (Derivation.conc_mem_terms χ)
        have ht_sub_j : t ∈ Term.subtermsSet keyToName
            (σ.nfApplySet zero (knowledgeAt prot.initKnowledge ξ j)) :=
          Term.mem_subtermsSet_trans hs_sub hts
        rcases lem_sigmax_in_sigmaTp (secret := secret) hprot hrun (le_of_lt hj_len)
          htstd htnorm ht0 ht_sub_j with htyped | ⟨m, hmj, hmlen, htm⟩
        · exact Or.inl htyped
        · exact absurd ⟨hmlen, htm⟩ (Nat.find_min hexP hmj)
      · have hχc : χ.IsConstructor := Classical.not_not.mp hχd
        rcases minimal_subproof_subterm_cases htstd ht0 χ hts hχch with hax | ⟨rfl, _⟩
        · exfalso
          cases χ with
          | ax _ => simp at hχc
          | splitL _ | splitR _ | sdec _ _ | adec _ _ | pk _ | pair _ _ | senc _ _ | aenc _ _
          | xor _ _ => simp at hax
        · exact Or.inr ⟨j, hj_lt_i, χ, hχax⟩

/-! ### Typed derivations (`def:typed-proofs`) and Theorem `thm:rustur` (`main.tex:617–645`) -/

/-- **Definition `def:typed-proofs`** (`main.tex:617–619`): a derivation `π` is *typed* with
respect to `Tset` if every subproof `δ` of `π` either ends in a constructor rule, has a typed
conclusion, or has a non-standard conclusion. -/
@[expose] def IsTypedDeriv {zero : N} {keyToName : K ↪ N}
    (Tset : Finset (Term V N K)) {t : Term V N K} (π : Derivation zero keyToName t) : Prop :=
  ∀ {s : Term V N K} (δ : Derivation zero keyToName s),
    Derivation.IsSubproof δ π →
      δ.IsConstructor ∨ IsTyped zero Tset s ∨ ¬ s.IsStandard

private theorem allDeriv_isTypedDeriv_of_isSubproofList {zero : N} {keyToName : K ↪ N}
    {Tset : Finset (Term V N K)} :
    {ls : List (Term V N K)} → (qs : DerivList zero keyToName ls) →
    (∀ {s} (δ : Derivation zero keyToName s), Derivation.IsSubproofList δ qs →
      δ.IsConstructor ∨ IsTyped zero Tset s ∨ ¬ s.IsStandard) →
    Derivation.AllDeriv (IsTypedDeriv Tset) qs
  | _, .nil, _ => trivial
  | _, .cons π qs', hq =>
    ⟨fun δ hδ => hq δ (.head qs' hδ),
     allDeriv_isTypedDeriv_of_isSubproofList qs' (fun δ hδ => hq δ (.tail π hδ))⟩

private theorem isTypedDeriv_subproofClosed {zero : N} {keyToName : K ↪ N}
    (Tset : Finset (Term V N K)) :
    Derivation.SubproofClosed (V := V) (zero := zero) (keyToName := keyToName)
      (IsTypedDeriv Tset) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ h _ _ hs; exact h _ (.splitL hs)
  · intro _ _ _ h _ _ hs; exact h _ (.splitR hs)
  · intro _ _ _ _ h; exact ⟨fun _ hs => h _ (.sdec₁ _ hs), fun _ hs => h _ (.sdec₂ _ hs)⟩
  · intro _ _ _ _ h; exact ⟨fun _ hs => h _ (.adec₁ _ hs), fun _ hs => h _ (.adec₂ _ hs)⟩
  · intro _ _ h _ _ hs; exact h _ (.pk hs)
  · intro _ _ _ _ h; exact ⟨fun _ hs => h _ (.pair₁ _ hs), fun _ hs => h _ (.pair₂ _ hs)⟩
  · intro _ _ _ _ h; exact ⟨fun _ hs => h _ (.senc₁ _ hs), fun _ hs => h _ (.senc₂ _ hs)⟩
  · intro _ _ _ _ h; exact ⟨fun _ hs => h _ (.aenc₁ _ hs), fun _ hs => h _ (.aenc₂ _ hs)⟩
  · intro _ _ ps _ h
    exact allDeriv_isTypedDeriv_of_isSubproofList ps (fun δ hδ => h δ (.xor hδ))

private theorem isTypedDeriv_of_isSubproofList {zero : N} {keyToName : K ↪ N}
    {Tset : Finset (Term V N K)} :
    {ls : List (Term V N K)} → {qs : DerivList zero keyToName ls} →
    Derivation.AllDeriv (IsTypedDeriv Tset) qs →
    ∀ {s} (δ : Derivation zero keyToName s), Derivation.IsSubproofList δ qs →
      δ.IsConstructor ∨ IsTyped zero Tset s ∨ ¬ s.IsStandard
  | _, .nil, _, _, _, h => by cases h
  | _, .cons π qs', hq, _, δ, h => by
    have hhead : IsTypedDeriv Tset π := hq.1
    have htail : ∀ {s} (δ : Derivation zero keyToName s), Derivation.IsSubproofList δ qs' →
        δ.IsConstructor ∨ IsTyped zero Tset s ∨ ¬ s.IsStandard :=
      isTypedDeriv_of_isSubproofList hq.2
    cases h with
    | head _ h1 => exact hhead δ h1
    | tail _ h2 => exact htail δ h2

private theorem isTypedDeriv_xor_of_ok {zero : N} {keyToName : K ↪ N}
    {Tset : Finset (Term V N K)} {ts : List (Term V N K)} {t : Term V N K}
    (qs : DerivList zero keyToName ts) (ht : t = Term.nf zero (.xor ts))
    (hroot : ¬ t.IsStandard ∨ IsTyped zero Tset t ∨ t = .name zero)
    (hqs : Derivation.AllDeriv (IsTypedDeriv Tset) qs) :
    IsTypedDeriv Tset (Derivation.xor qs ht) := by
  intro s δ hsub
  cases hsub with
  | refl =>
    rcases hroot with hns | hty | hz
    · exact Or.inr (Or.inr hns)
    · exact Or.inr (Or.inl hty)
    · exact Or.inl ((Derivation.isConstructor_xor_iff qs ht).mpr (Or.inr hz))
  | xor hlist => exact isTypedDeriv_of_isSubproofList hqs δ hlist

private theorem isTypedDeriv_zero {zero : N} {keyToName : K ↪ N}
    (Tset : Finset (Term V N K)) :
    IsTypedDeriv Tset (Derivation.xor (V := V) (zero := zero) (keyToName := keyToName)
      (t := .name zero) .nil (by simp)) :=
  isTypedDeriv_xor_of_ok (V := V) (zero := zero) (keyToName := keyToName) (Tset := Tset)
    .nil (by simp) (Or.inr (Or.inr rfl)) trivial

private theorem isTypedDeriv_ax {zero : N} {keyToName : K ↪ N}
    {Tset : Finset (Term V N K)} {t : Term V N K} (ht : Term.IsNormalized zero t)
    (hroot : IsTyped zero Tset t ∨ ¬ t.IsStandard) :
    IsTypedDeriv Tset (Derivation.ax (keyToName := keyToName) ht) := by
  intro s δ hsub
  cases hsub
  exact Or.inr hroot

private theorem isTypedDeriv_pk {zero : N} {keyToName : K ↪ N}
    {Tset : Finset (Term V N K)} {k : K}
    {π : Derivation (V := V) zero keyToName (.name (keyToName k))}
    (h : IsTypedDeriv Tset π) : IsTypedDeriv Tset (.pk π) := by
  intro s δ hsub
  cases hsub with
  | refl => exact Or.inl (by simp)
  | pk h1 => exact h δ h1

private theorem isTypedDeriv_pair {zero : N} {keyToName : K ↪ N}
    {Tset : Finset (Term V N K)} {u v : Term V N K}
    {π₁ : Derivation zero keyToName u} {π₂ : Derivation zero keyToName v}
    (h₁ : IsTypedDeriv Tset π₁) (h₂ : IsTypedDeriv Tset π₂) :
    IsTypedDeriv Tset (.pair π₁ π₂) := by
  intro s δ hsub
  cases hsub with
  | refl => exact Or.inl (by simp)
  | pair₁ _ h1 => exact h₁ δ h1
  | pair₂ _ h2 => exact h₂ δ h2

private theorem isTypedDeriv_senc {zero : N} {keyToName : K ↪ N}
    {Tset : Finset (Term V N K)} {u v : Term V N K}
    {π₁ : Derivation zero keyToName u} {π₂ : Derivation zero keyToName v}
    (h₁ : IsTypedDeriv Tset π₁) (h₂ : IsTypedDeriv Tset π₂) :
    IsTypedDeriv Tset (.senc π₁ π₂) := by
  intro s δ hsub
  cases hsub with
  | refl => exact Or.inl (by simp)
  | senc₁ _ h1 => exact h₁ δ h1
  | senc₂ _ h2 => exact h₂ δ h2

private theorem isTypedDeriv_aenc {zero : N} {keyToName : K ↪ N}
    {Tset : Finset (Term V N K)} {u : Term V N K} {k : K}
    {π₁ : Derivation zero keyToName u} {π₂ : Derivation zero keyToName (.pk k)}
    (h₁ : IsTypedDeriv Tset π₁) (h₂ : IsTypedDeriv Tset π₂) :
    IsTypedDeriv Tset (.aenc π₁ π₂) := by
  intro s δ hsub
  cases hsub with
  | refl => exact Or.inl (by simp)
  | aenc₁ _ h1 => exact h₁ δ h1
  | aenc₂ _ h2 => exact h₂ δ h2

private theorem isTypedDeriv_splitL {zero : N} {keyToName : K ↪ N}
    {Tset : Finset (Term V N K)} {u v : Term V N K}
    {π : Derivation zero keyToName (.pair u v)}
    (h : IsTypedDeriv Tset π) (hroot : IsTyped zero Tset u ∨ ¬ u.IsStandard) :
    IsTypedDeriv Tset (.splitL π) := by
  intro s δ hsub
  cases hsub with
  | refl => exact Or.inr hroot
  | splitL h1 => exact h δ h1

private theorem isTypedDeriv_splitR {zero : N} {keyToName : K ↪ N}
    {Tset : Finset (Term V N K)} {u v : Term V N K}
    {π : Derivation zero keyToName (.pair u v)}
    (h : IsTypedDeriv Tset π) (hroot : IsTyped zero Tset v ∨ ¬ v.IsStandard) :
    IsTypedDeriv Tset (.splitR π) := by
  intro s δ hsub
  cases hsub with
  | refl => exact Or.inr hroot
  | splitR h1 => exact h δ h1

private theorem isTypedDeriv_sdec {zero : N} {keyToName : K ↪ N}
    {Tset : Finset (Term V N K)} {u v : Term V N K}
    {π₁ : Derivation zero keyToName (.senc u v)} {π₂ : Derivation zero keyToName v}
    (h₁ : IsTypedDeriv Tset π₁) (h₂ : IsTypedDeriv Tset π₂)
    (hroot : IsTyped zero Tset u ∨ ¬ u.IsStandard) :
    IsTypedDeriv Tset (.sdec π₁ π₂) := by
  intro s δ hsub
  cases hsub with
  | refl => exact Or.inr hroot
  | sdec₁ _ h1 => exact h₁ δ h1
  | sdec₂ _ h2 => exact h₂ δ h2

private theorem isTypedDeriv_adec {zero : N} {keyToName : K ↪ N}
    {Tset : Finset (Term V N K)} {u : Term V N K} {k : K}
    {π₁ : Derivation zero keyToName (.aenc u k)}
    {π₂ : Derivation zero keyToName (.name (keyToName k))}
    (h₁ : IsTypedDeriv Tset π₁) (h₂ : IsTypedDeriv Tset π₂)
    (hroot : IsTyped zero Tset u ∨ ¬ u.IsStandard) :
    IsTypedDeriv Tset (.adec π₁ π₂) := by
  intro s δ hsub
  cases hsub with
  | refl => exact Or.inr hroot
  | adec₁ _ h1 => exact h₁ δ h1
  | adec₂ _ h2 => exact h₂ δ h2

mutual
  private theorem thm_rustur_step {k : ℕ} {zero : N} {keyToName : K ↪ N} {secret : N}
      {prot : Protocol V N K} {sessions : Fin k → Session V N K}
      {ξ : List (Term V N K × Term V N K)} {σ : Subst V N K}
      (hprot : prot.WellFormed zero keyToName)
      (hrun : IsRunOfSessions zero keyToName prot sessions ξ σ)
      {i : ℕ} (hi : i ≤ ξ.length)
      (hprev : ∀ j < i, ∀ t,
        Derivation.Derives zero keyToName
          (σ.nfApplySet zero (knowledgeAt prot.initKnowledge ξ j)) t →
        ∃ ρ : Derivation zero keyToName t,
          ρ.IsNormal ∧ IsTypedDeriv (typedSet zero keyToName secret prot sessions ξ σ) ρ ∧
          ρ.axioms ⊆ σ.nfApplySet zero (knowledgeAt prot.initKnowledge ξ j)) :
      {t : Term V N K} → (π : Derivation zero keyToName t) →
        π.IsNormal →
        π.axioms ⊆ σ.nfApplySet zero (knowledgeAt prot.initKnowledge ξ i) →
        ∃ π' : Derivation zero keyToName t,
          π'.IsNormal ∧ IsTypedDeriv (typedSet zero keyToName secret prot sessions ξ σ) π' ∧
          π'.axioms ⊆ σ.nfApplySet zero (knowledgeAt prot.initKnowledge ξ i)
    | t, .ax ht, hπn, hπax => by
      let Tset := typedSet zero keyToName secret prot sessions ξ σ
      by_cases hok : IsTyped zero Tset t ∨ ¬ t.IsStandard
      · exact ⟨.ax ht, hπn, isTypedDeriv_ax ht hok, hπax⟩
      · have htstd : t.IsStandard := Classical.not_not.mp (fun h => hok (Or.inr h))
        have hd : (Derivation.ax (keyToName := keyToName) ht).IsDestructor := by
          simp [Derivation.IsDestructor, Derivation.IsConstructor, Derivation.lastRule]
        rcases lem_earlier_proof (secret := secret) hprot hrun hi htstd (.ax ht) hπn hd hπax with
          hty | ⟨l, hli, hlder⟩
        · exact absurd (Or.inl hty) hok
        · rcases hprev l hli t hlder with ⟨ρ, hρn, hρty, hρax⟩
          exact ⟨ρ, hρn, hρty, hρax.trans
            (Subst.nfApplySet_mono (knowledgeAt_mono prot.initKnowledge ξ (le_of_lt hli)))⟩
    | u, .splitL (t₂ := v) π₁, hπn, hπax => by
      let Tset := typedSet zero keyToName secret prot sessions ξ σ
      by_cases hok : IsTyped zero Tset u ∨ ¬ u.IsStandard
      · have hax₁ : π₁.axioms ⊆ σ.nfApplySet zero (knowledgeAt prot.initKnowledge ξ i) := by
          simpa using hπax
        rcases thm_rustur_step hprot hrun hi hprev π₁ hπn.2 hax₁ with ⟨π₁', h₁n, h₁ty, h₁ax⟩
        cases π₁' with
        | pair δ₁ _ =>
          rw [Derivation.axioms_pair] at h₁ax
          exact ⟨δ₁, h₁n.1, fun δ hδ => h₁ty δ (.pair₁ _ hδ),
            Finset.subset_union_left.trans h₁ax⟩
        | ax ht =>
          exact ⟨.splitL (.ax ht), ⟨by simp [Derivation.IsConstructor, Derivation.lastRule], h₁n⟩,
            isTypedDeriv_splitL h₁ty hok, by simpa using h₁ax⟩
        | splitL δ =>
          exact ⟨.splitL (.splitL δ),
            ⟨by simp [Derivation.IsConstructor, Derivation.lastRule], h₁n⟩,
            isTypedDeriv_splitL h₁ty hok, by simpa using h₁ax⟩
        | splitR δ =>
          exact ⟨.splitL (.splitR δ),
            ⟨by simp [Derivation.IsConstructor, Derivation.lastRule], h₁n⟩,
            isTypedDeriv_splitL h₁ty hok, by simpa using h₁ax⟩
        | sdec δ₁ δ₂ =>
          exact ⟨.splitL (.sdec δ₁ δ₂),
            ⟨by simp [Derivation.IsConstructor, Derivation.lastRule], h₁n⟩,
            isTypedDeriv_splitL h₁ty hok, by simpa using h₁ax⟩
        | adec δ₁ δ₂ =>
          exact ⟨.splitL (.adec δ₁ δ₂),
            ⟨by simp [Derivation.IsConstructor, Derivation.lastRule], h₁n⟩,
            isTypedDeriv_splitL h₁ty hok, by simpa using h₁ax⟩
        | xor ps ht =>
          exact ⟨.splitL (.xor ps ht),
            ⟨by simp [Derivation.IsConstructor, Derivation.lastRule], h₁n⟩,
            isTypedDeriv_splitL h₁ty hok, by simpa using h₁ax⟩
      · have hustd : u.IsStandard := Classical.not_not.mp (fun h => hok (Or.inr h))
        have hd : (Derivation.splitL π₁).IsDestructor := by
          simp [Derivation.IsDestructor, Derivation.IsConstructor, Derivation.lastRule]
        rcases lem_earlier_proof (secret := secret) hprot hrun hi hustd (.splitL π₁) hπn hd hπax
          with hty | ⟨l, hli, hlder⟩
        · exact absurd (Or.inl hty) hok
        · rcases hprev l hli u hlder with ⟨ρ, hρn, hρty, hρax⟩
          exact ⟨ρ, hρn, hρty, hρax.trans
            (Subst.nfApplySet_mono (knowledgeAt_mono prot.initKnowledge ξ (le_of_lt hli)))⟩
    | v, .splitR (t₁ := u) π₁, hπn, hπax => by
      let Tset := typedSet zero keyToName secret prot sessions ξ σ
      by_cases hok : IsTyped zero Tset v ∨ ¬ v.IsStandard
      · have hax₁ : π₁.axioms ⊆ σ.nfApplySet zero (knowledgeAt prot.initKnowledge ξ i) := by
          simpa using hπax
        rcases thm_rustur_step hprot hrun hi hprev π₁ hπn.2 hax₁ with ⟨π₁', h₁n, h₁ty, h₁ax⟩
        cases π₁' with
        | pair _ δ₂ =>
          rw [Derivation.axioms_pair] at h₁ax
          exact ⟨δ₂, h₁n.2, fun δ hδ => h₁ty δ (.pair₂ _ hδ),
            Finset.subset_union_right.trans h₁ax⟩
        | ax ht =>
          exact ⟨.splitR (.ax ht), ⟨by simp [Derivation.IsConstructor, Derivation.lastRule], h₁n⟩,
            isTypedDeriv_splitR h₁ty hok, by simpa using h₁ax⟩
        | splitL δ =>
          exact ⟨.splitR (.splitL δ),
            ⟨by simp [Derivation.IsConstructor, Derivation.lastRule], h₁n⟩,
            isTypedDeriv_splitR h₁ty hok, by simpa using h₁ax⟩
        | splitR δ =>
          exact ⟨.splitR (.splitR δ),
            ⟨by simp [Derivation.IsConstructor, Derivation.lastRule], h₁n⟩,
            isTypedDeriv_splitR h₁ty hok, by simpa using h₁ax⟩
        | sdec δ₁ δ₂ =>
          exact ⟨.splitR (.sdec δ₁ δ₂),
            ⟨by simp [Derivation.IsConstructor, Derivation.lastRule], h₁n⟩,
            isTypedDeriv_splitR h₁ty hok, by simpa using h₁ax⟩
        | adec δ₁ δ₂ =>
          exact ⟨.splitR (.adec δ₁ δ₂),
            ⟨by simp [Derivation.IsConstructor, Derivation.lastRule], h₁n⟩,
            isTypedDeriv_splitR h₁ty hok, by simpa using h₁ax⟩
        | xor ps ht =>
          exact ⟨.splitR (.xor ps ht),
            ⟨by simp [Derivation.IsConstructor, Derivation.lastRule], h₁n⟩,
            isTypedDeriv_splitR h₁ty hok, by simpa using h₁ax⟩
      · have hvstd : v.IsStandard := Classical.not_not.mp (fun h => hok (Or.inr h))
        have hd : (Derivation.splitR π₁).IsDestructor := by
          simp [Derivation.IsDestructor, Derivation.IsConstructor, Derivation.lastRule]
        rcases lem_earlier_proof (secret := secret) hprot hrun hi hvstd (.splitR π₁) hπn hd hπax
          with hty | ⟨l, hli, hlder⟩
        · exact absurd (Or.inl hty) hok
        · rcases hprev l hli v hlder with ⟨ρ, hρn, hρty, hρax⟩
          exact ⟨ρ, hρn, hρty, hρax.trans
            (Subst.nfApplySet_mono (knowledgeAt_mono prot.initKnowledge ξ (le_of_lt hli)))⟩
    | u, .sdec (v := v) π₁ π₂, hπn, hπax => by
      let Tset := typedSet zero keyToName secret prot sessions ξ σ
      by_cases hok : IsTyped zero Tset u ∨ ¬ u.IsStandard
      · rw [Derivation.axioms_sdec] at hπax
        rcases thm_rustur_step hprot hrun hi hprev π₁ hπn.2.1
          (Finset.subset_union_left.trans hπax) with ⟨π₁', h₁n, h₁ty, h₁ax⟩
        rcases thm_rustur_step hprot hrun hi hprev π₂ hπn.2.2
          (Finset.subset_union_right.trans hπax) with ⟨π₂', h₂n, h₂ty, h₂ax⟩
        cases π₁' with
        | senc δ₁ _ =>
          rw [Derivation.axioms_senc] at h₁ax
          exact ⟨δ₁, h₁n.1, fun δ hδ => h₁ty δ (.senc₁ _ hδ),
            Finset.subset_union_left.trans h₁ax⟩
        | ax ht =>
          exact ⟨.sdec (.ax ht) π₂',
            ⟨by simp [Derivation.IsConstructor, Derivation.lastRule], h₁n, h₂n⟩,
            isTypedDeriv_sdec h₁ty h₂ty hok,
            by rw [Derivation.axioms_sdec]; exact Finset.union_subset h₁ax h₂ax⟩
        | splitL δ =>
          exact ⟨.sdec (.splitL δ) π₂',
            ⟨by simp [Derivation.IsConstructor, Derivation.lastRule], h₁n, h₂n⟩,
            isTypedDeriv_sdec h₁ty h₂ty hok,
            by rw [Derivation.axioms_sdec]; exact Finset.union_subset h₁ax h₂ax⟩
        | splitR δ =>
          exact ⟨.sdec (.splitR δ) π₂',
            ⟨by simp [Derivation.IsConstructor, Derivation.lastRule], h₁n, h₂n⟩,
            isTypedDeriv_sdec h₁ty h₂ty hok,
            by rw [Derivation.axioms_sdec]; exact Finset.union_subset h₁ax h₂ax⟩
        | sdec δ₁ δ₂ =>
          exact ⟨.sdec (.sdec δ₁ δ₂) π₂',
            ⟨by simp [Derivation.IsConstructor, Derivation.lastRule], h₁n, h₂n⟩,
            isTypedDeriv_sdec h₁ty h₂ty hok,
            by rw [Derivation.axioms_sdec]; exact Finset.union_subset h₁ax h₂ax⟩
        | adec δ₁ δ₂ =>
          exact ⟨.sdec (.adec δ₁ δ₂) π₂',
            ⟨by simp [Derivation.IsConstructor, Derivation.lastRule], h₁n, h₂n⟩,
            isTypedDeriv_sdec h₁ty h₂ty hok,
            by rw [Derivation.axioms_sdec]; exact Finset.union_subset h₁ax h₂ax⟩
        | xor ps ht =>
          exact ⟨.sdec (.xor ps ht) π₂',
            ⟨by simp [Derivation.IsConstructor, Derivation.lastRule], h₁n, h₂n⟩,
            isTypedDeriv_sdec h₁ty h₂ty hok,
            by rw [Derivation.axioms_sdec]; exact Finset.union_subset h₁ax h₂ax⟩
      · have hustd : u.IsStandard := Classical.not_not.mp (fun h => hok (Or.inr h))
        have hd : (Derivation.sdec π₁ π₂).IsDestructor := by
          simp [Derivation.IsDestructor, Derivation.IsConstructor, Derivation.lastRule]
        rcases lem_earlier_proof (secret := secret) hprot hrun hi hustd (.sdec π₁ π₂) hπn hd hπax
          with hty | ⟨l, hli, hlder⟩
        · exact absurd (Or.inl hty) hok
        · rcases hprev l hli u hlder with ⟨ρ, hρn, hρty, hρax⟩
          exact ⟨ρ, hρn, hρty, hρax.trans
            (Subst.nfApplySet_mono (knowledgeAt_mono prot.initKnowledge ξ (le_of_lt hli)))⟩
    | u, .adec (k := k') π₁ π₂, hπn, hπax => by
      let Tset := typedSet zero keyToName secret prot sessions ξ σ
      by_cases hok : IsTyped zero Tset u ∨ ¬ u.IsStandard
      · rw [Derivation.axioms_adec] at hπax
        rcases thm_rustur_step hprot hrun hi hprev π₁ hπn.2.1
          (Finset.subset_union_left.trans hπax) with ⟨π₁', h₁n, h₁ty, h₁ax⟩
        rcases thm_rustur_step hprot hrun hi hprev π₂ hπn.2.2
          (Finset.subset_union_right.trans hπax) with ⟨π₂', h₂n, h₂ty, h₂ax⟩
        cases π₁' with
        | aenc δ₁ _ =>
          rw [Derivation.axioms_aenc] at h₁ax
          exact ⟨δ₁, h₁n.1, fun δ hδ => h₁ty δ (.aenc₁ _ hδ),
            Finset.subset_union_left.trans h₁ax⟩
        | ax ht =>
          exact ⟨.adec (.ax ht) π₂',
            ⟨by simp [Derivation.IsConstructor, Derivation.lastRule], h₁n, h₂n⟩,
            isTypedDeriv_adec h₁ty h₂ty hok,
            by rw [Derivation.axioms_adec]; exact Finset.union_subset h₁ax h₂ax⟩
        | splitL δ =>
          exact ⟨.adec (.splitL δ) π₂',
            ⟨by simp [Derivation.IsConstructor, Derivation.lastRule], h₁n, h₂n⟩,
            isTypedDeriv_adec h₁ty h₂ty hok,
            by rw [Derivation.axioms_adec]; exact Finset.union_subset h₁ax h₂ax⟩
        | splitR δ =>
          exact ⟨.adec (.splitR δ) π₂',
            ⟨by simp [Derivation.IsConstructor, Derivation.lastRule], h₁n, h₂n⟩,
            isTypedDeriv_adec h₁ty h₂ty hok,
            by rw [Derivation.axioms_adec]; exact Finset.union_subset h₁ax h₂ax⟩
        | sdec δ₁ δ₂ =>
          exact ⟨.adec (.sdec δ₁ δ₂) π₂',
            ⟨by simp [Derivation.IsConstructor, Derivation.lastRule], h₁n, h₂n⟩,
            isTypedDeriv_adec h₁ty h₂ty hok,
            by rw [Derivation.axioms_adec]; exact Finset.union_subset h₁ax h₂ax⟩
        | adec δ₁ δ₂ =>
          exact ⟨.adec (.adec δ₁ δ₂) π₂',
            ⟨by simp [Derivation.IsConstructor, Derivation.lastRule], h₁n, h₂n⟩,
            isTypedDeriv_adec h₁ty h₂ty hok,
            by rw [Derivation.axioms_adec]; exact Finset.union_subset h₁ax h₂ax⟩
        | xor ps ht =>
          exact ⟨.adec (.xor ps ht) π₂',
            ⟨by simp [Derivation.IsConstructor, Derivation.lastRule], h₁n, h₂n⟩,
            isTypedDeriv_adec h₁ty h₂ty hok,
            by rw [Derivation.axioms_adec]; exact Finset.union_subset h₁ax h₂ax⟩
      · have hustd : u.IsStandard := Classical.not_not.mp (fun h => hok (Or.inr h))
        have hd : (Derivation.adec π₁ π₂).IsDestructor := by
          simp [Derivation.IsDestructor, Derivation.IsConstructor, Derivation.lastRule]
        rcases lem_earlier_proof (secret := secret) hprot hrun hi hustd (.adec π₁ π₂) hπn hd hπax
          with hty | ⟨l, hli, hlder⟩
        · exact absurd (Or.inl hty) hok
        · rcases hprev l hli u hlder with ⟨ρ, hρn, hρty, hρax⟩
          exact ⟨ρ, hρn, hρty, hρax.trans
            (Subst.nfApplySet_mono (knowledgeAt_mono prot.initKnowledge ξ (le_of_lt hli)))⟩
    | .pk k', .pk π₁, hπn, hπax => by
      have hax₁ : π₁.axioms ⊆ σ.nfApplySet zero (knowledgeAt prot.initKnowledge ξ i) := by
        simpa using hπax
      rcases thm_rustur_step hprot hrun hi hprev π₁ hπn hax₁ with ⟨π₁', h₁n, h₁ty, h₁ax⟩
      exact ⟨.pk π₁', h₁n, isTypedDeriv_pk h₁ty, by simpa using h₁ax⟩
    | .pair u v, .pair π₁ π₂, hπn, hπax => by
      rw [Derivation.axioms_pair] at hπax
      rcases thm_rustur_step hprot hrun hi hprev π₁ hπn.1
        (Finset.subset_union_left.trans hπax) with ⟨π₁', h₁n, h₁ty, h₁ax⟩
      rcases thm_rustur_step hprot hrun hi hprev π₂ hπn.2
        (Finset.subset_union_right.trans hπax) with ⟨π₂', h₂n, h₂ty, h₂ax⟩
      exact ⟨.pair π₁' π₂', ⟨h₁n, h₂n⟩, isTypedDeriv_pair h₁ty h₂ty,
        by rw [Derivation.axioms_pair]; exact Finset.union_subset h₁ax h₂ax⟩
    | .senc u v, .senc π₁ π₂, hπn, hπax => by
      rw [Derivation.axioms_senc] at hπax
      rcases thm_rustur_step hprot hrun hi hprev π₁ hπn.1
        (Finset.subset_union_left.trans hπax) with ⟨π₁', h₁n, h₁ty, h₁ax⟩
      rcases thm_rustur_step hprot hrun hi hprev π₂ hπn.2
        (Finset.subset_union_right.trans hπax) with ⟨π₂', h₂n, h₂ty, h₂ax⟩
      exact ⟨.senc π₁' π₂', ⟨h₁n, h₂n⟩, isTypedDeriv_senc h₁ty h₂ty,
        by rw [Derivation.axioms_senc]; exact Finset.union_subset h₁ax h₂ax⟩
    | .aenc u k', .aenc π₁ π₂, hπn, hπax => by
      rw [Derivation.axioms_aenc] at hπax
      rcases thm_rustur_step hprot hrun hi hprev π₁ hπn.1
        (Finset.subset_union_left.trans hπax) with ⟨π₁', h₁n, h₁ty, h₁ax⟩
      rcases thm_rustur_step hprot hrun hi hprev π₂ hπn.2
        (Finset.subset_union_right.trans hπax) with ⟨π₂', h₂n, h₂ty, h₂ax⟩
      exact ⟨.aenc π₁' π₂', ⟨h₁n, h₂n⟩, isTypedDeriv_aenc h₁ty h₂ty,
        by rw [Derivation.axioms_aenc]; exact Finset.union_subset h₁ax h₂ax⟩
    | t, .xor ps ht, hπn, hπax => by
      let Tset := typedSet zero keyToName secret prot sessions ξ σ
      by_cases hok : ¬ t.IsStandard ∨ IsTyped zero Tset t ∨ t = .name zero
      · have haxList : Derivation.axiomsList ps ⊆
            σ.nfApplySet zero (knowledgeAt prot.initKnowledge ξ i) := by simpa using hπax
        rcases thm_rustur_list hprot hrun hi hprev ps hπn.2.2.2.2.2 haxList with
          ⟨ps', hps'n, hps'ty, hps'ax⟩
        let ⟨π', hπ'n, hπ'ax, hπ'ty⟩ :=
          Derivation.normalizeXor
            (isTypedDeriv_subproofClosed Tset)
            (isTypedDeriv_zero Tset)
            (fun qs ht' _ hqs => isTypedDeriv_xor_of_ok qs ht' hok hqs)
            ps' ht hps'n hps'ty
        exact ⟨π', hπ'n, hπ'ty, hπ'ax.trans hps'ax⟩
      · have htstd : t.IsStandard := Classical.not_not.mp (fun h => hok (Or.inl h))
        have htnz : t ≠ .name zero := fun h => hok (Or.inr (Or.inr h))
        have hd : (Derivation.xor ps ht).IsDestructor := by
          simp [Derivation.IsDestructor, Derivation.IsConstructor, Derivation.lastRule, htstd, htnz]
        rcases lem_earlier_proof (secret := secret) hprot hrun hi htstd (.xor ps ht) hπn hd hπax
          with hty | ⟨l, hli, hlder⟩
        · exact absurd (Or.inr (Or.inl hty)) hok
        · rcases hprev l hli t hlder with ⟨ρ, hρn, hρty, hρax⟩
          exact ⟨ρ, hρn, hρty, hρax.trans
            (Subst.nfApplySet_mono (knowledgeAt_mono prot.initKnowledge ξ (le_of_lt hli)))⟩

  private theorem thm_rustur_list {k : ℕ} {zero : N} {keyToName : K ↪ N} {secret : N}
      {prot : Protocol V N K} {sessions : Fin k → Session V N K}
      {ξ : List (Term V N K × Term V N K)} {σ : Subst V N K}
      (hprot : prot.WellFormed zero keyToName)
      (hrun : IsRunOfSessions zero keyToName prot sessions ξ σ)
      {i : ℕ} (hi : i ≤ ξ.length)
      (hprev : ∀ j < i, ∀ t,
        Derivation.Derives zero keyToName
          (σ.nfApplySet zero (knowledgeAt prot.initKnowledge ξ j)) t →
        ∃ ρ : Derivation zero keyToName t,
          ρ.IsNormal ∧ IsTypedDeriv (typedSet zero keyToName secret prot sessions ξ σ) ρ ∧
          ρ.axioms ⊆ σ.nfApplySet zero (knowledgeAt prot.initKnowledge ξ j)) :
      {ts : List (Term V N K)} → (ps : DerivList zero keyToName ts) →
        Derivation.IsNormalList ps →
        Derivation.axiomsList ps ⊆ σ.nfApplySet zero (knowledgeAt prot.initKnowledge ξ i) →
        ∃ ps' : DerivList zero keyToName ts,
          Derivation.IsNormalList ps' ∧
          Derivation.AllDeriv
            (IsTypedDeriv (typedSet zero keyToName secret prot sessions ξ σ)) ps' ∧
          Derivation.axiomsList ps' ⊆ σ.nfApplySet zero (knowledgeAt prot.initKnowledge ξ i)
    | _, .nil, _, _ => ⟨.nil, trivial, trivial, by simp⟩
    | _, .cons π ps, hns, hax => by
      have hπn := ((Derivation.isNormalList_cons_iff π ps).mp hns).1
      have hpsn := ((Derivation.isNormalList_cons_iff π ps).mp hns).2
      rw [Derivation.axiomsList_cons] at hax
      rcases thm_rustur_step hprot hrun hi hprev π hπn
        (Finset.subset_union_left.trans hax) with ⟨π', hπ'n, hπ'ty, hπ'ax⟩
      rcases thm_rustur_list hprot hrun hi hprev ps hpsn
        (Finset.subset_union_right.trans hax) with ⟨ps', hps'n, hps'ty, hps'ax⟩
      exact ⟨.cons π' ps', (Derivation.isNormalList_cons_iff π' ps').mpr ⟨hπ'n, hps'n⟩,
        ⟨hπ'ty, hps'ty⟩, by rw [Derivation.axiomsList_cons]; exact Finset.union_subset hπ'ax hps'ax⟩
end

/-- **Theorem `thm:rustur`** (`main.tex:621–645`): for every `i ≤ ξ.length` and every term `t`,
if `nf(Xᵢσ) ⊢_dy t`, then there exists a typed normal derivation of `nf(Xᵢσ) ⊢ t`. -/
theorem thm_rustur {k : ℕ} {zero : N} {keyToName : K ↪ N} {secret : N}
    {prot : Protocol V N K} {sessions : Fin k → Session V N K}
    {ξ : List (Term V N K × Term V N K)} {σ : Subst V N K}
    (hprot : prot.WellFormed zero keyToName)
    (hrun : IsRunOfSessions zero keyToName prot sessions ξ σ)
    {i : ℕ} (hi : i ≤ ξ.length) {t : Term V N K}
    (hder : Derivation.Derives zero keyToName
      (σ.nfApplySet zero (knowledgeAt prot.initKnowledge ξ i)) t) :
    ∃ π : Derivation zero keyToName t,
      π.IsNormal ∧ IsTypedDeriv (typedSet zero keyToName secret prot sessions ξ σ) π ∧
      π.axioms ⊆ σ.nfApplySet zero (knowledgeAt prot.initKnowledge ξ i) := by
  induction i using Nat.strong_induction_on generalizing t with
  | ind i ih =>
    rcases Derivation.exists_normal_derivation hder with ⟨π, hπn, hπax⟩
    exact thm_rustur_step hprot hrun hi
      (fun j hj u hu => ih j hj (le_trans (le_of_lt hj) hi) hu) π hπn hπax

end TypedProofs

/-! ### Counterexample to literal Lemma `lem:sigmax-in-sigmaTp` when `0 ∉ X₀` -/

section LiteralSigmaxCounterexample

private theorem apply_idSub {V : Type u} {N : Type v} {K : Type w}
    (σ : Subst V N K) (h : ∀ x, σ.toFun x = .var x) (t : Term V N K) : σ.apply t = t := by
  suffices hm : ∀ n (t : Term V N K), t.treeSize ≤ n → σ.apply t = t from hm t.treeSize t le_rfl
  intro n
  induction n with
  | zero => intro t ht; exact absurd (Term.treeSize_pos t) (by omega)
  | succ n ih =>
    intro t ht
    cases t with
    | var x => rw [Subst.apply_var, h x]
    | name _ => simp
    | pk _ => simp
    | pair u v =>
      simp only [Term.treeSize_pair] at ht
      rw [Subst.apply_pair, ih u (by omega), ih v (by omega)]
    | senc u v =>
      simp only [Term.treeSize_senc] at ht
      rw [Subst.apply_senc, ih u (by omega), ih v (by omega)]
    | aenc u k =>
      simp only [Term.treeSize_aenc] at ht
      rw [Subst.apply_aenc, ih u (by omega)]
    | xor ts =>
      rw [Subst.apply_xor]
      congr 1
      have hl : ∀ l : List (Term V N K), (∀ w ∈ l, w.treeSize ≤ n) → l.map σ.apply = l := by
        intro l hlt
        induction l with
        | nil => rfl
        | cons a as iha =>
          simp only [List.map_cons, ih a (hlt a List.mem_cons_self),
            iha (fun w hw => hlt w (List.mem_cons_of_mem a hw))]
      exact hl ts (fun w hw => by have := Term.treeSize_lt_xor hw; omega)

/-- **Counterexample to literal Lemma `lem:sigmax-in-sigmaTp`** (`main.tex:596–598`) when
`0 ∉ X₀`: with `X₀ = {a, secret}` (`a = 2`, `secret = 1`, `zero = 0`), role
`R = (∅, [(x, x), (y, x ⊕ y)])`, and `σ(x) = σ(y) = a`, we have `0 ∈ st(nf(X₂σ))` (since
`nf((x ⊕ y)σ) = nf(a ⊕ a) = 0`), yet `0` is untyped (`0 ∉ nf(Dσ) = {a, secret}`) and
`0 ∉ st(nf(r_k σ)) = {a}` for every `k < 2`. -/
theorem counterexample_lem_sigmax_in_sigmaTp_literal :
    ∃ (prot : Protocol ℕ ℕ ℕ) (sessions : Fin 1 → Session ℕ ℕ ℕ)
      (ξ : List (Term ℕ ℕ ℕ × Term ℕ ℕ ℕ)) (σ : Subst ℕ ℕ ℕ),
      prot.WellFormed 0 (Function.Embedding.refl ℕ) ∧
      IsAttackOfSessions 0 (Function.Embedding.refl ℕ) 1 prot sessions ξ σ ∧
      Term.name 0 ∈ Term.subtermsSet (Function.Embedding.refl ℕ)
        (σ.nfApplySet 0 (knowledgeAt prot.initKnowledge ξ 2)) ∧
      ¬ IsTyped 0 (typedSet 0 (Function.Embedding.refl ℕ) 1 prot sessions ξ σ) (.name 0) ∧
      ∀ j < 2, ∀ hj : j < ξ.length,
        Term.name 0 ∉ Term.subterms (Function.Embedding.refl ℕ)
          (Term.nf 0 (σ.apply (ξ[j]).1)) := by
  let a : Term ℕ ℕ ℕ := .name 2
  let sec : Term ℕ ℕ ℕ := .name 1
  let vx : Term ℕ ℕ ℕ := .var 0
  let vy : Term ℕ ℕ ℕ := .var 1
  let xy : Term ℕ ℕ ℕ := Term.nf 0 (.xor [vx, vy])
  have hxy_norm : Term.IsNormalized 0 xy := Term.isNormalized_nf 0 _
  have hxy_sf : Term.stdFactors 0 xy = {vx, vy} := by
    rw [Term.stdFactors_nf_xor, Term.nfXorSet_cons, Term.nfXorSet_cons, Term.nfXorSet_nil,
      Term.nf_var, Term.nf_var,
      Term.stdFactors_of_standard_ne_zero (t := vx) trivial (by simp [vx]),
      Term.stdFactors_of_standard_ne_zero (t := vy) trivial (by simp [vy])]
    ext u
    by_cases h1 : u = vx <;> by_cases h2 : u = vy
    · exact absurd (h1.symm.trans h2) (by simp [vx, vy])
    · simp [Finset.mem_symmDiff, h1, vx, vy]
    · simp [Finset.mem_symmDiff, h2, vx, vy]
    · simp [Finset.mem_symmDiff, h1, h2]
  have hxy_ns : ¬ xy.IsStandard := by
    intro hstd
    by_cases h0 : xy = .name 0
    · have hsf : Term.stdFactors 0 xy = ∅ := by rw [h0, Term.stdFactors_name_zero]
      have hm : vx ∈ Term.stdFactors 0 xy := by rw [hxy_sf]; exact Finset.mem_insert_self _ _
      rw [hsf] at hm; exact Finset.notMem_empty _ hm
    · have hsf := Term.stdFactors_of_standard_ne_zero hstd h0
      rw [hxy_sf] at hsf
      have hx : vx = xy := Finset.mem_singleton.mp (hsf ▸ Finset.mem_insert_self _ _)
      have hy : vy = xy :=
        Finset.mem_singleton.mp (hsf ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact absurd (hx.trans hy.symm) (by simp [vx, vy])
  have hxy_vars : xy.vars ⊆ {0, 1} := by
    refine (Term.vars_nf_subset 0 _).trans ?_
    simp [Term.vars_xor_cons, Term.vars_xor_nil, vx, vy]
  let role : Role ℕ ℕ ℕ := { initTerms := ∅, steps := [(vx, vx), (vy, xy)] }
  let prot : Protocol ℕ ℕ ℕ := { initKnowledge := {a, sec}, roles := [role] }
  let idSub : Subst ℕ ℕ ℕ := { dom := ∅, toFun := Term.var, map_notMem := fun _ _ => rfl }
  let ses : Session ℕ ℕ ℕ := { role := role, honSubst := idSub }
  let sessions : Fin 1 → Session ℕ ℕ ℕ := fun _ => ses
  let ξ : List (Term ℕ ℕ ℕ × Term ℕ ℕ ℕ) := [(vx, vx), (vy, xy)]
  let σ : Subst ℕ ℕ ℕ :=
    { dom := {0, 1}
      toFun := fun x => if x ∈ ({0, 1} : Finset ℕ) then a else .var x
      map_notMem := fun _ hx => by simp [hx] }
  have hprot : prot.WellFormed 0 (Function.Embedding.refl ℕ) := by
    refine ⟨?_, ?_⟩
    · intro t ht
      simp only [prot, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ⟨Term.isGround_name 2, Term.isNormalized_name 0 2⟩
      · exact ⟨Term.isGround_name 1, Term.isNormalized_name 0 1⟩
    · intro r hr
      simp only [prot, List.mem_singleton] at hr; subst hr
      refine ⟨by simp [role], ?_, ?_, ?_⟩
      · intro p hp
        simp only [role, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨Term.isNormalized_var 0 0, Term.isNormalized_var 0 0⟩
        · exact ⟨Term.isNormalized_var 0 1, hxy_norm⟩
      · intro x hx
        rcases Term.mem_varsSet.mp hx with ⟨_, hm, _⟩
        exact False.elim (Finset.notMem_empty _ hm)
      · intro j hj
        have hj2 : j = 0 ∨ j = 1 := by simp [role] at hj; omega
        rcases hj2 with rfl | rfl
        · exact Derivation.derives_of_mem (Finset.mem_union_right _
            (mem_receivesUpTo.mpr ⟨0, le_rfl, by simp [role], rfl⟩)) (Term.isNormalized_var 0 0)
        · let ps : DerivList 0 (Function.Embedding.refl ℕ) [vx, vy] :=
            .cons (.ax (Term.isNormalized_var 0 0)) (.cons (.ax (Term.isNormalized_var 0 1)) .nil)
          refine ⟨.xor ps rfl, ?_⟩
          intro w hw
          simp only [Derivation.axioms_xor, Derivation.axiomsList_cons, Derivation.axiomsList_nil,
            Derivation.axioms_ax, Finset.union_empty, Finset.mem_union,
            Finset.mem_singleton, ps] at hw
          apply Finset.mem_union_right
          rcases hw with rfl | rfl
          · exact mem_receivesUpTo.mpr ⟨0, by omega, by simp [role], rfl⟩
          · exact mem_receivesUpTo.mpr ⟨1, le_rfl, by simp [role], rfl⟩
  have hidSub_apply : ∀ t : Term ℕ ℕ ℕ, idSub.apply t = t :=
    apply_idSub idSub (fun _ => rfl)
  have hinst : ses.instSteps = ξ := by
    rw [Session.instSteps_eq]
    simp [ses, role, hidSub_apply, ξ]
  have hag_empty : role.agVars = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rcases (Role.mem_agVars_iff role x).mp hx with ⟨j, hj, hxs, hxnot⟩
    have hj2 : j = 0 ∨ j = 1 := by simp [role] at hj; omega
    rcases hj2 with rfl | rfl
    · exact hxnot (Term.mem_varsSet.mpr
        ⟨vx, mem_receivesUpTo.mpr ⟨0, le_rfl, by simp [role], rfl⟩, hxs⟩)
    · have hx01 := hxy_vars hxs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx01
      rcases hx01 with rfl | rfl
      · exact hxnot (Term.mem_varsSet.mpr
          ⟨vx, mem_receivesUpTo.mpr ⟨0, by omega, by simp [role], rfl⟩, by simp [vx]⟩)
      · exact hxnot (Term.mem_varsSet.mpr
          ⟨vy, mem_receivesUpTo.mpr ⟨1, le_rfl, by simp [role], rfl⟩, by simp [vy]⟩)
  have hxy_sigma : Term.nf 0 (σ.apply xy) = .name 0 := by
    change Term.nf 0 (σ.apply (Term.nf 0 (.xor [vx, vy]))) = .name 0
    rw [Subst.nf_apply_nf_xor, Term.nf_eq_zero_iff, Term.stdFactors_nf_xor]
    have h0 : σ.apply vx = a := by simp [σ, vx]
    have h1 : σ.apply vy = a := by simp [σ, vy]
    simp only [List.map_cons, List.map_nil, h0, h1, Term.nf_name, Term.nfXorSet_cons,
      Term.nfXorSet_nil, a]
    ext u; simp
  have hσ_dom : σ.dom = Term.varsSet (stepTerms ξ) := by
    ext x
    simp only [σ, Finset.mem_insert, Finset.mem_singleton, Term.mem_varsSet]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨vx, mem_stepTerms.mpr ⟨(vx, vx), List.mem_cons_self, Or.inl rfl⟩, by simp [vx]⟩
      · exact ⟨vy, mem_stepTerms.mpr ⟨(vy, xy),
          List.mem_cons_of_mem _ List.mem_cons_self, Or.inl rfl⟩, by simp [vy]⟩
    · rintro ⟨w, hw, hxw⟩
      rcases mem_stepTerms.mp hw with ⟨p, hp, rfl | rfl⟩
      · simp only [ξ, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp only [vx, Term.vars_var, Finset.mem_singleton] at hxw
          exact Or.inl hxw
        · simp only [vy, Term.vars_var, Finset.mem_singleton] at hxw
          exact Or.inr hxw
      · simp only [ξ, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp only [vx, Term.vars_var, Finset.mem_singleton] at hxw
          exact Or.inl hxw
        · simpa using hxy_vars hxw
  have hrun : IsRunOfSessions 0 (Function.Embedding.refl ℕ) prot sessions ξ σ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hσ_dom, ?_⟩
    · intro i
      refine ⟨by simp [sessions, ses, prot], ?_, ?_, ?_⟩
      · intro x hx; rw [hag_empty] at hx; exact absurd hx (Finset.notMem_empty x)
      · intro x _; exact ⟨x, rfl⟩
      · intro p hp
        rw [show (sessions i).instSteps = ξ from hinst] at hp
        simp only [ξ, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨Term.isNormalized_var 0 0, Term.isNormalized_var 0 0⟩
        · exact ⟨Term.isNormalized_var 0 1, hxy_norm⟩
    · intro i j hij; exact absurd (Subsingleton.elim i j) hij
    · refine ⟨[(0, (vx, vx)), (0, (vy, xy))], rfl, fun i => ?_⟩
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      dsimp only
      rw [show (sessions 0).instSteps = ξ from hinst]
      simp [ξ]
    · intro x hx
      have hfx : σ.toFun x = a := by simp [σ, hx]
      rw [hfx]; exact Term.isNormalized_name 0 2
    · intro x hx
      have hfx : σ.toFun x = a := by simp [σ, hx]
      rw [hfx]; exact Term.isGround_name 2
    · intro j hj
      have hj2 : j = 0 ∨ j = 1 := by simp [ξ] at hj; omega
      have ha_mem : a ∈ σ.nfApplySet 0 (knowledgeAt prot.initKnowledge ξ j) :=
        Subst.mem_nfApplySet.mpr ⟨a, mem_knowledgeAt.mpr
          (Or.inl (Finset.mem_insert_self a _)), by simp [a]⟩
      rcases hj2 with rfl | rfl
      · have h1 : Term.nf 0 (σ.apply (ξ[0]).1) = a := by simp [ξ, vx, σ, a]
        rw [h1]
        exact Derivation.derives_of_mem ha_mem (Term.isNormalized_name 0 2)
      · have h1 : Term.nf 0 (σ.apply (ξ[1]).1) = a := by simp [ξ, vy, σ, a]
        rw [h1]
        exact Derivation.derives_of_mem ha_mem (Term.isNormalized_name 0 2)
  have hatk : IsAttackOfSessions 0 (Function.Embedding.refl ℕ) 1 prot sessions ξ σ := by
    refine ⟨hrun, ?_⟩
    have hsec : sec ∈ σ.nfApplySet 0 (knowledgeAt prot.initKnowledge ξ ξ.length) :=
      Subst.mem_nfApplySet.mpr ⟨sec, mem_knowledgeAt.mpr
        (Or.inl (Finset.mem_insert_of_mem (Finset.mem_singleton_self sec))), by simp [sec]⟩
    exact Derivation.derives_of_mem hsec (Term.isNormalized_name 0 1)
  refine ⟨prot, sessions, ξ, σ, hprot, hatk, ?_, ?_, ?_⟩
  · refine Term.mem_subtermsSet.mpr ⟨.name 0, ?_, Term.self_mem_subterms _ _⟩
    refine Subst.mem_nfApplySet.mpr ⟨xy, ?_, hxy_sigma⟩
    exact mem_knowledgeAt.mpr (Or.inr ⟨(vy, xy), by simp [ξ], rfl⟩)
  · intro hty
    rcases mem_typedSet.mp hty.2.2 with ⟨w, hwD, hw0⟩
    rcases mem_stdNonVarSet.mp hwD with ⟨hwC, hwstd, hwnv⟩
    rcases mem_constSet.mp hwC with ⟨u, hu, hwu⟩
    have hu_cases : u = a ∨ u = sec ∨ u = vx ∨ u = vy ∨ u = xy := by
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_singleton, prot, sessions, ses, Session.mem_instInit, role,
        Finset.notMem_empty, false_and, exists_false, or_false, Finset.mem_insert,
        mem_stepTerms, ξ, List.mem_cons, List.not_mem_nil] at hu
      rcases hu with ((h | ⟨p, rfl | rfl, rfl | rfl⟩) | rfl) <;> tauto
    rcases hu_cases with rfl | rfl | rfl | rfl | rfl
    · simp only [a, Term.subterms_name, Finset.mem_singleton] at hwu; subst hwu; simp at hw0
    · simp only [sec, Term.subterms_name, Finset.mem_singleton] at hwu; subst hwu; simp at hw0
    · simp only [vx, Term.subterms_var, Finset.mem_singleton] at hwu; subst hwu; exact hwnv trivial
    · simp only [vy, Term.subterms_var, Finset.mem_singleton] at hwu; subst hwu; exact hwnv trivial
    · cases hxy_eq : xy with
      | var _ | name _ | pk _ | pair _ _ | senc _ _ | aenc _ _ =>
        exact absurd (hxy_eq ▸ trivial) hxy_ns
      | xor ls =>
        rw [hxy_eq, Term.subterms_xor_eq, Finset.mem_insert, Finset.mem_biUnion] at hwu
        rcases hwu with rfl | ⟨f, hf, hwf⟩
        · exact absurd hwstd (by simp)
        · rw [Multiset.mem_toFinset] at hf
          have hxy_nz : xy ≠ .name 0 := fun h => hxy_ns (by rw [h]; trivial)
          have hfm : f ∈ Term.stdFactors 0 xy := by
            rw [← Term.mem_factors_iff_mem_stdFactors hxy_norm hxy_nz, hxy_eq]
            exact hf
          rw [hxy_sf, Finset.mem_insert, Finset.mem_singleton] at hfm
          rcases hfm with rfl | rfl
          · simp only [vx, Term.subterms_var, Finset.mem_singleton] at hwf
            subst hwf; exact hwnv trivial
          · simp only [vy, Term.subterms_var, Finset.mem_singleton] at hwf
            subst hwf; exact hwnv trivial
  · intro j hj2 _
    have hj_cases : j = 0 ∨ j = 1 := by omega
    rcases hj_cases with rfl | rfl
    · have h1 : Term.nf 0 (σ.apply (ξ[0]).1) = a := by simp [ξ, vx, σ, a]
      rw [h1]; simp [a]
    · have h1 : Term.nf 0 (σ.apply (ξ[1]).1) = a := by simp [ξ, vy, σ, a]
      rw [h1]; simp [a]

end LiteralSigmaxCounterexample

end Papers.arxiv_2506_24072
