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

public import Papers.arxiv_2506_24072.Derivations

/-!
# Observation `obs:lrxor`, the Subterm Property, Subproofs, and Substitution of Derivations

This module formalizes Observation `obs:lrxor` (`main.tex:398–423`), Theorem (Subterm property,
`main.tex:425–448`), subproof extraction (`exists_minimal_subproof`), and Lemma
`lem:nfintsub-derive` (`main.tex:572–583`) of R Ramanujam, Vaishnavi Sundararajan, and S P Suresh,
*Protocol insecurity with finitely many sessions and XOR* (`arXiv:2506.24072`). It also includes
compiling counterexamples showing why literal Definition 2 (`IsNormalLiteral`) fails Observation
`obs:lrxor` and the destructor clause of the Subterm property on the XOR identity `0`.

## Main results

* `Papers.arxiv_2506_24072.Derivation.obs_lrxor`: Observation `obs:lrxor` (`main.tex:398–408`).
* `Papers.arxiv_2506_24072.Derivation.subterm_property`: Theorem (Subterm property,
  `main.tex:425–427`).
* `Papers.arxiv_2506_24072.Derivation.exists_minimal_subproof`: minimal subproof extraction.
* `Papers.arxiv_2506_24072.Derivation.substDeriv`: Lemma `lem:nfintsub-derive`
  (`main.tex:572–583`).
* `Papers.arxiv_2506_24072.counterexample_obs_lrxor_2a_literal`,
  `Papers.arxiv_2506_24072.counterexample_obs_lrxor_2b_literal`,
  `Papers.arxiv_2506_24072.counterexample_subterm_property_literal`: compiling counterexamples
  under `IsNormalLiteral`.
-/

public section

namespace Papers.arxiv_2506_24072

universe u v w

section SubtermProperty
variable {V : Type u} {N : Type v} {K : Type w}
variable [LinearOrder V] [LinearOrder N] [LinearOrder K]

namespace Derivation

variable {zero : N} {keyToName : K ↪ N}

/-! ### Observation `obs:lrxor` (`main.tex:398–423`) -/

private theorem mem_nfXorSet_exists {ts : List (Term V N K)} {v : Term V N K}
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

private theorem not_mem_nfXorSet_of_mem_exists_other {ts : List (Term V N K)} {u v : Term V N K}
    (hnd : ts.Nodup) (hu : u ∈ ts) (hvu : v ∈ Term.stdFactors zero (Term.nf zero u))
    (hnot : v ∉ Term.nfXorSet zero ts) :
    ∃ w ∈ ts, w ≠ u ∧ v ∈ Term.stdFactors zero (Term.nf zero w) := by
  induction ts with
  | nil => cases hu
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [Term.nfXorSet_cons, Finset.mem_symmDiff] at hnot
    rcases List.mem_cons.mp hu with rfl | has
    · have hmem_as : v ∈ Term.nfXorSet zero as := by
        by_contra h
        exact hnot (Or.inl ⟨hvu, h⟩)
      rcases mem_nfXorSet_exists hmem_as with ⟨w, hw, hvw⟩
      exact ⟨w, List.mem_cons_of_mem u hw, fun h => hnd.1 (h ▸ hw), hvw⟩
    · by_cases hva : v ∈ Term.stdFactors zero (Term.nf zero a)
      · exact ⟨a, List.mem_cons_self, fun h => hnd.1 (h ▸ has), hva⟩
      · have hnot_as : v ∉ Term.nfXorSet zero as := by
          intro h
          exact hnot (Or.inr ⟨h, hva⟩)
        rcases ih hnd.2 has hnot_as with ⟨w, hw, hwu, hvw⟩
        exact ⟨w, List.mem_cons_of_mem a hw, hwu, hvw⟩

/-- **Observation `obs:lrxor`** (`main.tex:398–408`), for repaired normal proofs:
if `π = xor ps ht` is normal with immediate subproofs `ps` having conclusions `ts` and conclusion
`t`, then:
1. Every non-standard premise `tᵢ` is derived by a destructor other than `xor`.
2. Every standard premise `tᵢ` satisfies:
   - (a) if `π` is a destructor (`xor_d`, so `t` is standard and `≠ 0`), then `tᵢ` is a factor of
     some non-standard `tⱼ ∈ ts`, and `t` is also a factor of some non-standard `tⱼ ∈ ts`;
   - (b) if `π` is a constructor (`xor_c`), then `tᵢ` is either a factor of `t` or a factor of some
     non-standard `tⱼ ∈ ts`. -/
theorem obs_lrxor {ts : List (Term V N K)} {t : Term V N K}
    (ps : DerivList zero keyToName ts) (ht : t = Term.nf zero (.xor ts))
    (hnorm : IsNormal (Derivation.xor ps ht)) :
    (∀ u (hu : u ∈ ts), ¬ u.IsStandard →
      (getByMem ps hu).IsDestructor ∧ (getByMem ps hu).lastRule ≠ .xor) ∧
    (∀ u ∈ ts, u.IsStandard →
      (IsDestructor (Derivation.xor ps ht) →
        (∃ w ∈ ts, ¬ w.IsStandard ∧ u ∈ w.factors) ∧
        (∃ w ∈ ts, ¬ w.IsStandard ∧ t ∈ w.factors)) ∧
      (IsConstructor (Derivation.xor ps ht) →
        u ∈ t.factors ∨ ∃ w ∈ ts, ¬ w.IsStandard ∧ u ∈ w.factors)) := by
  obtain ⟨hnd, htnmem, hnoxor, h0nmem, h0nil, _⟩ := hnorm
  have hallNorm : ∀ u ∈ ts, Term.IsNormalized zero u := fun u hu =>
    isNormalized_conc (getByMem ps hu)
  have h1 : ∀ u (hu : u ∈ ts), ¬ u.IsStandard →
      (getByMem ps hu).IsDestructor ∧ (getByMem ps hu).lastRule ≠ .xor := by
    intro u hu hns
    have hnx : (getByMem ps hu).lastRule ≠ .xor := getByMem_prop ps hu hnoxor
    refine ⟨?_, hnx⟩
    intro hc
    cases hπ : getByMem ps hu with
    | pk _ | pair _ _ | senc _ _ | aenc _ _ => exact hns (by simp)
    | xor _ _ => rw [hπ] at hnx; exact hnx rfl
    | ax _ | splitL _ | splitR _ | sdec _ _ | adec _ _ =>
      rw [hπ] at hc; simp at hc
  refine ⟨h1, ?_⟩
  intro u hu hustd
  have hunz : u ≠ .name zero := fun h => h0nmem (h ▸ hu)
  have hunorm : Term.IsNormalized zero u := hallNorm u hu
  have husf : u ∈ Term.stdFactors zero (Term.nf zero u) := by
    rw [hunorm.nf_eq, Term.stdFactors_of_standard_ne_zero hustd hunz]
    exact Finset.mem_singleton_self u
  have hfac_of_other : ∀ {v w : Term V N K},
      w ∈ ts → w ≠ v → v.IsStandard → v ≠ .name zero →
      v ∈ Term.stdFactors zero (Term.nf zero w) → ¬ w.IsStandard ∧ v ∈ w.factors := by
    intro v w hw hne hvstd hvnz hvw
    have hwnorm : Term.IsNormalized zero w := hallNorm w hw
    rw [hwnorm.nf_eq] at hvw
    have hwnz : w ≠ .name zero := fun h => h0nmem (h ▸ hw)
    have hwns : ¬ w.IsStandard := by
      intro hwstd
      rw [Term.stdFactors_of_standard_ne_zero hwstd hwnz, Finset.mem_singleton] at hvw
      exact hne hvw.symm
    exact ⟨hwns, (Term.mem_factors_iff_mem_stdFactors hwnorm hwnz).mpr hvw⟩
  constructor
  · intro hdest
    have htstd : t.IsStandard ∧ t ≠ .name zero := by
      rw [isDestructor_iff_not_isConstructor, isConstructor_xor_iff, not_or, Classical.not_not]
        at hdest
      exact hdest
    have htsf : Term.stdFactors zero t = Term.nfXorSet zero ts := by
      rw [ht, Term.stdFactors_nf_xor]
    have hunot : u ∉ Term.nfXorSet zero ts := by
      rw [← htsf, Term.stdFactors_of_standard_ne_zero htstd.1 htstd.2, Finset.mem_singleton]
      intro heq; subst heq; exact htnmem hu
    rcases not_mem_nfXorSet_of_mem_exists_other hnd hu husf hunot with ⟨w₁, hw₁, hw₁ne, huw₁⟩
    have hpart1 : ∃ w ∈ ts, ¬ w.IsStandard ∧ u ∈ w.factors :=
      ⟨w₁, hw₁, hfac_of_other hw₁ hw₁ne hustd hunz huw₁⟩
    have htmem : t ∈ Term.nfXorSet zero ts := by
      rw [← htsf, Term.stdFactors_of_standard_ne_zero htstd.1 htstd.2]
      exact Finset.mem_singleton_self t
    rcases mem_nfXorSet_exists htmem with ⟨w₂, hw₂, htw₂⟩
    have hw₂ne : w₂ ≠ t := fun h => htnmem (h ▸ hw₂)
    have hpart2 : ∃ w ∈ ts, ¬ w.IsStandard ∧ t ∈ w.factors :=
      ⟨w₂, hw₂, hfac_of_other hw₂ hw₂ne htstd.1 htstd.2 htw₂⟩
    exact ⟨hpart1, hpart2⟩
  · intro hcons
    by_cases ht0 : t = .name zero
    · rw [h0nil ht0] at hu; cases hu
    · have htsf : Term.stdFactors zero t = Term.nfXorSet zero ts := by
        rw [ht, Term.stdFactors_nf_xor]
      by_cases hmem : u ∈ Term.nfXorSet zero ts
      · left
        rw [← htsf] at hmem
        exact (Term.mem_factors_iff_mem_stdFactors (isNormalized_conc (.xor ps ht)) ht0).mpr hmem
      · right
        rcases not_mem_nfXorSet_of_mem_exists_other hnd hu husf hmem with ⟨w, hw, hwne, huw⟩
        exact ⟨w, hw, hfac_of_other hw hwne hustd hunz huw⟩

/-! ### Theorem (Subterm property, `main.tex:425–448`) -/

mutual
  private theorem subterm_property_aux :
      {t : Term V N K} → (π : Derivation zero keyToName t) → π.IsNormal →
        (π.terms ⊆ Term.subtermsSet keyToName (insert t π.axioms)) ∧
        (π.IsDestructor → π.terms ⊆ Term.subtermsSet keyToName π.axioms)
    | t, .ax _, _ => by
      refine ⟨?_, fun _ => ?_⟩
      · simp only [terms_ax, axioms_ax]
        exact (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self t _)).trans
          (Term.subset_subtermsSet keyToName _)
      · simp only [terms_ax, axioms_ax]
        exact Term.subset_subtermsSet keyToName {t}
    | u, .splitL (t₂ := v) π, ⟨hnc, hπn⟩ => by
      have ih := (subterm_property_aux π hπn).2 hnc
      have hpair_mem : Term.pair u v ∈ Term.subtermsSet keyToName π.axioms :=
        ih (conc_mem_terms π)
      have hu_mem : u ∈ Term.subtermsSet keyToName π.axioms :=
        Term.mem_subtermsSet_trans hpair_mem (by
          rw [Term.subterms_pair]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Term.self_mem_subterms _ _)))
      have hsub : (Derivation.splitL π).terms ⊆
          Term.subtermsSet keyToName (Derivation.splitL π).axioms := by
        rw [terms_splitL, axioms_splitL]
        exact Finset.insert_subset hu_mem ih
      exact ⟨hsub.trans (Term.subtermsSet_mono (Finset.subset_insert _ _)), fun _ => hsub⟩
    | v, .splitR (t₁ := u) π, ⟨hnc, hπn⟩ => by
      have ih := (subterm_property_aux π hπn).2 hnc
      have hpair_mem : Term.pair u v ∈ Term.subtermsSet keyToName π.axioms :=
        ih (conc_mem_terms π)
      have hv_mem : v ∈ Term.subtermsSet keyToName π.axioms :=
        Term.mem_subtermsSet_trans hpair_mem (by
          rw [Term.subterms_pair]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Term.self_mem_subterms _ _)))
      have hsub : (Derivation.splitR π).terms ⊆
          Term.subtermsSet keyToName (Derivation.splitR π).axioms := by
        rw [terms_splitR, axioms_splitR]
        exact Finset.insert_subset hv_mem ih
      exact ⟨hsub.trans (Term.subtermsSet_mono (Finset.subset_insert _ _)), fun _ => hsub⟩
    | u, .sdec (v := v) π₁ π₂, ⟨hnc, h₁n, h₂n⟩ => by
      have ih₁ := (subterm_property_aux π₁ h₁n).2 hnc
      have ih₂ := (subterm_property_aux π₂ h₂n).1
      have hsenc_mem : Term.senc u v ∈ Term.subtermsSet keyToName π₁.axioms :=
        ih₁ (conc_mem_terms π₁)
      have hu_mem : u ∈ Term.subtermsSet keyToName π₁.axioms :=
        Term.mem_subtermsSet_trans hsenc_mem (by
          rw [Term.subterms_senc]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Term.self_mem_subterms _ _)))
      have hv_mem : v ∈ Term.subtermsSet keyToName π₁.axioms :=
        Term.mem_subtermsSet_trans hsenc_mem (by
          rw [Term.subterms_senc]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Term.self_mem_subterms _ _)))
      have hsub : (Derivation.sdec π₁ π₂).terms ⊆
          Term.subtermsSet keyToName (Derivation.sdec π₁ π₂).axioms := by
        rw [terms_sdec, axioms_sdec, Term.subtermsSet_union]
        refine Finset.insert_subset (Finset.mem_union_left _ hu_mem) (Finset.union_subset ?_ ?_)
        · exact ih₁.trans Finset.subset_union_left
        · refine ih₂.trans ?_
          rw [Term.subtermsSet_insert]
          refine Finset.union_subset ?_ Finset.subset_union_right
          intro w hw
          exact Finset.mem_union_left _ (Term.mem_subtermsSet_trans hv_mem hw)
      exact ⟨hsub.trans (Term.subtermsSet_mono (Finset.subset_insert _ _)), fun _ => hsub⟩
    | u, .adec (k := k) π₁ π₂, ⟨hnc, h₁n, h₂n⟩ => by
      have ih₁ := (subterm_property_aux π₁ h₁n).2 hnc
      have ih₂ := (subterm_property_aux π₂ h₂n).1
      have haenc_mem : Term.aenc u k ∈ Term.subtermsSet keyToName π₁.axioms :=
        ih₁ (conc_mem_terms π₁)
      have hu_mem : u ∈ Term.subtermsSet keyToName π₁.axioms :=
        Term.mem_subtermsSet_trans haenc_mem (by simp [Term.subterms_aenc, Term.self_mem_subterms])
      have hk_mem : Term.name (keyToName k) ∈ Term.subtermsSet keyToName π₁.axioms :=
        Term.mem_subtermsSet_trans haenc_mem (by simp [Term.subterms_aenc])
      have hsub : (Derivation.adec π₁ π₂).terms ⊆
          Term.subtermsSet keyToName (Derivation.adec π₁ π₂).axioms := by
        rw [terms_adec, axioms_adec, Term.subtermsSet_union]
        refine Finset.insert_subset (Finset.mem_union_left _ hu_mem) (Finset.union_subset ?_ ?_)
        · exact ih₁.trans Finset.subset_union_left
        · refine ih₂.trans ?_
          rw [Term.subtermsSet_insert]
          refine Finset.union_subset ?_ Finset.subset_union_right
          intro w hw
          exact Finset.mem_union_left _ (Term.mem_subtermsSet_trans hk_mem hw)
      exact ⟨hsub.trans (Term.subtermsSet_mono (Finset.subset_insert _ _)), fun _ => hsub⟩
    | .pk k, .pk π, hπn => by
      have ih := (subterm_property_aux π hπn).1
      refine ⟨?_, fun hd => absurd trivial hd⟩
      rw [terms_pk, axioms_pk, Term.subtermsSet_insert]
      refine Finset.insert_subset (Finset.mem_union_left _ (Term.self_mem_subterms _ _)) ?_
      refine ih.trans ?_
      rw [Term.subtermsSet_insert]
      refine Finset.union_subset ?_ Finset.subset_union_right
      intro w hw
      exact Finset.mem_union_left _ (Term.mem_subterms_trans (by simp [Term.subterms_pk]) hw)
    | .pair u v, .pair π₁ π₂, ⟨h₁n, h₂n⟩ => by
      have ih₁ := (subterm_property_aux π₁ h₁n).1
      have ih₂ := (subterm_property_aux π₂ h₂n).1
      refine ⟨?_, fun hd => absurd trivial hd⟩
      rw [terms_pair, axioms_pair, Term.subtermsSet_insert, Term.subtermsSet_union]
      refine Finset.insert_subset (Finset.mem_union_left _ (Term.self_mem_subterms _ _))
        (Finset.union_subset ?_ ?_)
      · refine ih₁.trans ?_
        rw [Term.subtermsSet_insert]
        refine Finset.union_subset ?_
          (Finset.subset_union_left.trans Finset.subset_union_right)
        intro w hw
        exact Finset.mem_union_left _ (by
          rw [Term.subterms_pair]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hw))
      · refine ih₂.trans ?_
        rw [Term.subtermsSet_insert]
        refine Finset.union_subset ?_
          (Finset.subset_union_right.trans Finset.subset_union_right)
        intro w hw
        exact Finset.mem_union_left _ (by
          rw [Term.subterms_pair]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hw))
    | .senc u v, .senc π₁ π₂, ⟨h₁n, h₂n⟩ => by
      have ih₁ := (subterm_property_aux π₁ h₁n).1
      have ih₂ := (subterm_property_aux π₂ h₂n).1
      refine ⟨?_, fun hd => absurd trivial hd⟩
      rw [terms_senc, axioms_senc, Term.subtermsSet_insert, Term.subtermsSet_union]
      refine Finset.insert_subset (Finset.mem_union_left _ (Term.self_mem_subterms _ _))
        (Finset.union_subset ?_ ?_)
      · refine ih₁.trans ?_
        rw [Term.subtermsSet_insert]
        refine Finset.union_subset ?_
          (Finset.subset_union_left.trans Finset.subset_union_right)
        intro w hw
        exact Finset.mem_union_left _ (by
          rw [Term.subterms_senc]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hw))
      · refine ih₂.trans ?_
        rw [Term.subtermsSet_insert]
        refine Finset.union_subset ?_
          (Finset.subset_union_right.trans Finset.subset_union_right)
        intro w hw
        exact Finset.mem_union_left _ (by
          rw [Term.subterms_senc]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hw))
    | .aenc u k, .aenc π₁ π₂, ⟨h₁n, h₂n⟩ => by
      have ih₁ := (subterm_property_aux π₁ h₁n).1
      have ih₂ := (subterm_property_aux π₂ h₂n).1
      refine ⟨?_, fun hd => absurd trivial hd⟩
      rw [terms_aenc, axioms_aenc, Term.subtermsSet_insert, Term.subtermsSet_union]
      refine Finset.insert_subset (Finset.mem_union_left _ (Term.self_mem_subterms _ _))
        (Finset.union_subset ?_ ?_)
      · refine ih₁.trans ?_
        rw [Term.subtermsSet_insert]
        refine Finset.union_subset ?_
          (Finset.subset_union_left.trans Finset.subset_union_right)
        intro w hw
        exact Finset.mem_union_left _ (by simp [Term.subterms_aenc, hw])
      · refine ih₂.trans ?_
        rw [Term.subtermsSet_insert]
        refine Finset.union_subset ?_
          (Finset.subset_union_right.trans Finset.subset_union_right)
        intro w hw
        exact Finset.mem_union_left _
          (Term.mem_subterms_trans (by simp [Term.subterms_aenc]) hw)
    | t, .xor (ts := ts) ps ht, hnorm => by
      have hobs := obs_lrxor ps ht hnorm
      have hnormList : IsNormalList ps := hnorm.2.2.2.2.2
      have hns_mem : ∀ w ∈ ts, ¬ w.IsStandard →
          w ∈ Term.subtermsSet keyToName (axiomsList ps) := by
        intro w hw hwns
        have hwd : (getByMem ps hw).IsDestructor := (hobs.1 w hw hwns).1
        have hsub := (subterm_property_list_getByMem ps hnormList w hw).2 hwd
        exact (Term.subtermsSet_mono (getByMem_axioms_subset ps hw)) (hsub (conc_mem_terms _))
      have hdest_case : IsDestructor (Derivation.xor ps ht) →
          (Derivation.xor ps ht).terms ⊆
            Term.subtermsSet keyToName (Derivation.xor ps ht).axioms := by
        intro hd
        rw [terms_xor, axioms_xor]
        have hstdS : ∀ u ∈ ts, u.IsStandard →
            u ∈ Term.subtermsSet keyToName (axiomsList ps) := by
          intro u hu hustd
          rcases ((hobs.2 u hu hustd).1 hd).1 with ⟨w, hw, hwns, huw⟩
          exact Term.mem_subtermsSet_trans (hns_mem w hw hwns) (Term.factor_mem_subterms huw)
        have ht_mem : t ∈ Term.subtermsSet keyToName (axiomsList ps) := by
          by_cases hts : ts = []
          · subst hts
            exfalso; apply hd; simp [IsConstructor, lastRule, ht]
          · obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil ts hts
            by_cases hustd : u.IsStandard
            · rcases ((hobs.2 u hu hustd).1 hd).2 with ⟨w, hw, hwns, htw⟩
              exact Term.mem_subtermsSet_trans (hns_mem w hw hwns) (Term.factor_mem_subterms htw)
            · have htstd : t.IsStandard ∧ t ≠ .name zero := by
                simp only [IsDestructor, IsConstructor, lastRule, not_or, Classical.not_not] at hd
                exact hd
              have htmem : t ∈ Term.nfXorSet zero ts := by
                rw [← Term.stdFactors_nf_xor, ← ht,
                  Term.stdFactors_of_standard_ne_zero htstd.1 htstd.2]
                exact Finset.mem_singleton_self t
              rcases mem_nfXorSet_exists htmem with ⟨w, hw, htw⟩
              have hwnorm := isNormalized_conc (getByMem ps hw)
              have hwnz : w ≠ .name zero := fun h => hnorm.2.2.2.1 (h ▸ hw)
              have hwns : ¬ w.IsStandard := by
                intro hwstd
                rw [hwnorm.nf_eq, Term.stdFactors_of_standard_ne_zero hwstd hwnz,
                  Finset.mem_singleton] at htw
                exact hnorm.2.1 (htw ▸ hw)
              have htfac : t ∈ w.factors := by
                rw [hwnorm.nf_eq] at htw
                exact (Term.mem_factors_iff_mem_stdFactors hwnorm hwnz).mpr htw
              exact Term.mem_subtermsSet_trans (hns_mem w hw hwns) (Term.factor_mem_subterms htfac)
        exact Finset.insert_subset ht_mem
          (subterm_property_list_sub ps hnormList hnorm.2.2.1 (Finset.Subset.refl _) hstdS)
      refine ⟨?_, hdest_case⟩
      by_cases hd : IsDestructor (Derivation.xor ps ht)
      · exact (hdest_case hd).trans (Term.subtermsSet_mono (Finset.subset_insert _ _))
      · have hc : IsConstructor (Derivation.xor ps ht) := Classical.not_not.mp hd
        rw [terms_xor, axioms_xor]
        refine Finset.insert_subset
          (Term.subset_subtermsSet keyToName _ (Finset.mem_insert_self t _)) ?_
        apply subterm_property_list_sub ps hnormList hnorm.2.2.1 (Finset.subset_insert _ _)
        intro u hu hustd
        rcases (hobs.2 u hu hustd).2 hc with hut | ⟨w, hw, hwns, huw⟩
        · exact Term.mem_subtermsSet.mpr
            ⟨t, Finset.mem_insert_self t _, Term.factor_mem_subterms hut⟩
        · exact Term.subtermsSet_mono (Finset.subset_insert _ _)
            (Term.mem_subtermsSet_trans (hns_mem w hw hwns) (Term.factor_mem_subterms huw))

  private theorem subterm_property_list_getByMem :
      {ls : List (Term V N K)} → (qs : DerivList zero keyToName ls) → IsNormalList qs →
      ∀ u (hu : u ∈ ls),
        ((getByMem qs hu).terms ⊆ Term.subtermsSet keyToName (insert u (getByMem qs hu).axioms)) ∧
        ((getByMem qs hu).IsDestructor →
          (getByMem qs hu).terms ⊆ Term.subtermsSet keyToName (getByMem qs hu).axioms)
    | _, .nil, _, _, hu => absurd hu (by simp)
    | _ :: _, .cons π qs', hqn, u, hu => by
      have hπn := ((isNormalList_cons_iff π qs').mp hqn).1
      have hqn' := ((isNormalList_cons_iff π qs').mp hqn).2
      have hπ := subterm_property_aux π hπn
      have hrest := subterm_property_list_getByMem qs' hqn' u
      unfold getByMem
      split_ifs with heq
      · subst heq; exact hπ
      · exact hrest _

  private theorem subterm_property_list_sub {S : Finset (Term V N K)} :
      {ls : List (Term V N K)} → (qs : DerivList zero keyToName ls) →
      IsNormalList qs → AllNoXor qs → axiomsList qs ⊆ S →
      (∀ u ∈ ls, u.IsStandard → u ∈ Term.subtermsSet keyToName S) →
      termsList qs ⊆ Term.subtermsSet keyToName S
    | _, .nil, _, _, _, _ => by simp
    | a :: _, .cons π qs', hqn, hnxq, haxq, hstdq => by
      have hπn := ((isNormalList_cons_iff π qs').mp hqn).1
      have hqn' := ((isNormalList_cons_iff π qs').mp hqn).2
      rw [termsList_cons]
      rw [axiomsList_cons] at haxq
      refine Finset.union_subset ?_ (subterm_property_list_sub qs' hqn' hnxq.2
        (Finset.subset_union_right.trans haxq)
        (fun u hu => hstdq u (List.mem_cons_of_mem a hu)))
      by_cases ha : a.IsStandard
      · have h1 := (subterm_property_aux π hπn).1
        refine h1.trans ?_
        rw [Term.subtermsSet_insert]
        refine Finset.union_subset ?_
          (Term.subtermsSet_mono (Finset.subset_union_left.trans haxq))
        have haS := hstdq a List.mem_cons_self ha
        intro w hw
        exact Term.mem_subtermsSet_trans haS hw
      · have hd : π.IsDestructor := by
          intro hc
          have hnx1 : π.lastRule ≠ .xor := hnxq.1
          cases π with
          | pk _ | pair _ _ | senc _ _ | aenc _ _ => exact ha (by simp)
          | xor _ _ => exact hnx1 rfl
          | ax _ | splitL _ | splitR _ | sdec _ _ | adec _ _ =>
            simp [IsConstructor, lastRule] at hc
        have h2 := (subterm_property_aux π hπn).2 hd
        exact h2.trans (Term.subtermsSet_mono (Finset.subset_union_left.trans haxq))
end

/-- **Theorem (Subterm property)** (`main.tex:425–427`), for repaired normal proofs:
if `π` is a normal proof with `axioms(π) ⊆ X` and conclusion `t`, then
`terms(π) ⊆ st(X ∪ {t})`, and furthermore if `lr(π)` is a destructor, `terms(π) ⊆ st(X)`. -/
theorem subterm_property {X : Finset (Term V N K)} {t : Term V N K}
    (π : Derivation zero keyToName t) (hnorm : π.IsNormal) (hax : π.axioms ⊆ X) :
    π.terms ⊆ Term.subtermsSet keyToName (insert t X) ∧
      (π.IsDestructor → π.terms ⊆ Term.subtermsSet keyToName X) := by
  obtain ⟨h1, h2⟩ := subterm_property_aux π hnorm
  exact ⟨h1.trans (Term.subtermsSet_mono (Finset.insert_subset_insert t hax)),
    fun hd => (h2 hd).trans (Term.subtermsSet_mono hax)⟩

/-! ### Subproof predicates and minimal-subproof extraction -/

/-- Transport a derivation along an equality of conclusion terms. -/
def castConc {t₁ t₂ : Term V N K} (h : t₁ = t₂) (π : Derivation zero keyToName t₁) :
    Derivation zero keyToName t₂ :=
  h ▸ π

@[simp] theorem axioms_castConc {t₁ t₂ : Term V N K} (h : t₁ = t₂)
    (π : Derivation zero keyToName t₁) : (castConc h π).axioms = π.axioms := by
  subst h; rfl

@[simp] theorem terms_castConc {t₁ t₂ : Term V N K} (h : t₁ = t₂)
    (π : Derivation zero keyToName t₁) : (castConc h π).terms = π.terms := by
  subst h; rfl

@[simp] theorem lastRule_castConc {t₁ t₂ : Term V N K} (h : t₁ = t₂)
    (π : Derivation zero keyToName t₁) : (castConc h π).lastRule = π.lastRule := by
  subst h; rfl

/-- `P` holds for every immediate child conclusion of `π`. -/
@[expose] def ChildrenSat (P : Term V N K → Prop) :
    {t : Term V N K} → Derivation zero keyToName t → Prop
  | _, .ax _ => True
  | _, .splitL (t₁ := u) (t₂ := v) _ | _, .splitR (t₁ := u) (t₂ := v) _ => P (.pair u v)
  | _, .sdec (u := u) (v := v) _ _ => P (.senc u v) ∧ P v
  | _, .adec (u := u) (k := k) _ _ => P (.aenc u k) ∧ P (.name (keyToName k))
  | _, .pk (k := k) _ => P (.name (keyToName k))
  | _, .pair (u := u) (v := v) _ _ | _, .senc (u := u) (v := v) _ _ => P u ∧ P v
  | _, .aenc (u := u) (k := k) _ _ => P u ∧ P (.pk k)
  | _, .xor (ts := ts) _ _ => ∀ u ∈ ts, P u

mutual
  /-- Relation `δ` is a subproof (subtree) of `π` (`main.tex:323`). -/
  inductive IsSubproof :
      {s t : Term V N K} → Derivation zero keyToName s → Derivation zero keyToName t → Prop where
    /-- Reflexivity: every derivation is a subproof of itself. -/
    | refl {t} (π : Derivation zero keyToName t) : IsSubproof π π
    | splitL {s u v} {δ : Derivation zero keyToName s}
        {π : Derivation zero keyToName (.pair u v)} (h : IsSubproof δ π) : IsSubproof δ (.splitL π)
    | splitR {s u v} {δ : Derivation zero keyToName s}
        {π : Derivation zero keyToName (.pair u v)} (h : IsSubproof δ π) : IsSubproof δ (.splitR π)
    | sdec₁ {s u v} {δ : Derivation zero keyToName s}
        {π₁ : Derivation zero keyToName (.senc u v)} (π₂ : Derivation zero keyToName v)
        (h : IsSubproof δ π₁) : IsSubproof δ (.sdec π₁ π₂)
    | sdec₂ {s u v} {δ : Derivation zero keyToName s}
        (π₁ : Derivation zero keyToName (.senc u v)) {π₂ : Derivation zero keyToName v}
        (h : IsSubproof δ π₂) : IsSubproof δ (.sdec π₁ π₂)
    | adec₁ {s u} {k} {δ : Derivation zero keyToName s}
        {π₁ : Derivation zero keyToName (.aenc u k)}
        (π₂ : Derivation zero keyToName (.name (keyToName k)))
        (h : IsSubproof δ π₁) : IsSubproof δ (.adec π₁ π₂)
    | adec₂ {s u} {k} {δ : Derivation zero keyToName s}
        (π₁ : Derivation zero keyToName (.aenc u k))
        {π₂ : Derivation zero keyToName (.name (keyToName k))}
        (h : IsSubproof δ π₂) : IsSubproof δ (.adec π₁ π₂)
    | pk {s} {k} {δ : Derivation zero keyToName s}
        {π : Derivation zero keyToName (.name (keyToName k))} (h : IsSubproof δ π) :
        IsSubproof δ (.pk π)
    | pair₁ {s u v} {δ : Derivation zero keyToName s} {π₁ : Derivation zero keyToName u}
        (π₂ : Derivation zero keyToName v) (h : IsSubproof δ π₁) : IsSubproof δ (.pair π₁ π₂)
    | pair₂ {s u v} {δ : Derivation zero keyToName s} (π₁ : Derivation zero keyToName u)
        {π₂ : Derivation zero keyToName v} (h : IsSubproof δ π₂) : IsSubproof δ (.pair π₁ π₂)
    | senc₁ {s u v} {δ : Derivation zero keyToName s} {π₁ : Derivation zero keyToName u}
        (π₂ : Derivation zero keyToName v) (h : IsSubproof δ π₁) : IsSubproof δ (.senc π₁ π₂)
    | senc₂ {s u v} {δ : Derivation zero keyToName s} (π₁ : Derivation zero keyToName u)
        {π₂ : Derivation zero keyToName v} (h : IsSubproof δ π₂) : IsSubproof δ (.senc π₁ π₂)
    | aenc₁ {s u} {k} {δ : Derivation zero keyToName s} {π₁ : Derivation zero keyToName u}
        (π₂ : Derivation zero keyToName (.pk k)) (h : IsSubproof δ π₁) : IsSubproof δ (.aenc π₁ π₂)
    | aenc₂ {s u} {k} {δ : Derivation zero keyToName s} (π₁ : Derivation zero keyToName u)
        {π₂ : Derivation zero keyToName (.pk k)} (h : IsSubproof δ π₂) : IsSubproof δ (.aenc π₁ π₂)
    | xor {s ts t} {δ : Derivation zero keyToName s} {ps : DerivList zero keyToName ts}
        {ht : t = Term.nf zero (.xor ts)} (h : IsSubproofList δ ps) : IsSubproof δ (.xor ps ht)

  /-- `δ` is a subproof of some element of a `DerivList`. -/
  inductive IsSubproofList :
      {s : Term V N K} → {ts : List (Term V N K)} →
      Derivation zero keyToName s → DerivList zero keyToName ts → Prop where
    /-- Subproof of the head derivation. -/
    | head {s u ts} {δ : Derivation zero keyToName s} {π : Derivation zero keyToName u}
        (ps : DerivList zero keyToName ts) (h : IsSubproof δ π) : IsSubproofList δ (.cons π ps)
    /-- Subproof in the tail list. -/
    | tail {s u ts} {δ : Derivation zero keyToName s} (π : Derivation zero keyToName u)
        {ps : DerivList zero keyToName ts} (h : IsSubproofList δ ps) :
        IsSubproofList δ (.cons π ps)
end

mutual
  theorem IsSubproof.axioms_subset :
      {s t : Term V N K} → {δ : Derivation zero keyToName s} → {π : Derivation zero keyToName t} →
      IsSubproof δ π → δ.axioms ⊆ π.axioms
    | _, _, _, _, .refl _ => Finset.Subset.refl _
    | _, _, _, _, .splitL h => by rw [axioms_splitL]; exact h.axioms_subset
    | _, _, _, _, .splitR h => by rw [axioms_splitR]; exact h.axioms_subset
    | _, _, _, _, .sdec₁ _ h => by
      rw [axioms_sdec]; exact h.axioms_subset.trans Finset.subset_union_left
    | _, _, _, _, .sdec₂ _ h => by
      rw [axioms_sdec]; exact h.axioms_subset.trans Finset.subset_union_right
    | _, _, _, _, .adec₁ _ h => by
      rw [axioms_adec]; exact h.axioms_subset.trans Finset.subset_union_left
    | _, _, _, _, .adec₂ _ h => by
      rw [axioms_adec]; exact h.axioms_subset.trans Finset.subset_union_right
    | _, _, _, _, .pk h => by rw [axioms_pk]; exact h.axioms_subset
    | _, _, _, _, .pair₁ _ h => by
      rw [axioms_pair]; exact h.axioms_subset.trans Finset.subset_union_left
    | _, _, _, _, .pair₂ _ h => by
      rw [axioms_pair]; exact h.axioms_subset.trans Finset.subset_union_right
    | _, _, _, _, .senc₁ _ h => by
      rw [axioms_senc]; exact h.axioms_subset.trans Finset.subset_union_left
    | _, _, _, _, .senc₂ _ h => by
      rw [axioms_senc]; exact h.axioms_subset.trans Finset.subset_union_right
    | _, _, _, _, .aenc₁ _ h => by
      rw [axioms_aenc]; exact h.axioms_subset.trans Finset.subset_union_left
    | _, _, _, _, .aenc₂ _ h => by
      rw [axioms_aenc]; exact h.axioms_subset.trans Finset.subset_union_right
    | _, _, _, _, .xor h => by rw [axioms_xor]; exact h.axioms_subset

  theorem IsSubproofList.axioms_subset :
      {s : Term V N K} → {ts : List (Term V N K)} → {δ : Derivation zero keyToName s} →
      {ps : DerivList zero keyToName ts} → IsSubproofList δ ps → δ.axioms ⊆ axiomsList ps
    | _, _, _, _, .head _ h => by
      rw [axiomsList_cons]; exact h.axioms_subset.trans Finset.subset_union_left
    | _, _, _, _, .tail _ h => by
      rw [axiomsList_cons]; exact h.axioms_subset.trans Finset.subset_union_right
end

mutual
  theorem IsSubproof.conc_mem_terms :
      {s t : Term V N K} → {δ : Derivation zero keyToName s} → {π : Derivation zero keyToName t} →
      IsSubproof δ π → s ∈ π.terms
    | _, _, _, _, .refl _ => conc_mem_terms _
    | _, _, _, _, .splitL h => by rw [terms_splitL]; exact Finset.mem_insert_of_mem h.conc_mem_terms
    | _, _, _, _, .splitR h => by rw [terms_splitR]; exact Finset.mem_insert_of_mem h.conc_mem_terms
    | _, _, _, _, .sdec₁ _ h => by
      rw [terms_sdec]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h.conc_mem_terms)
    | _, _, _, _, .sdec₂ _ h => by
      rw [terms_sdec]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h.conc_mem_terms)
    | _, _, _, _, .adec₁ _ h => by
      rw [terms_adec]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h.conc_mem_terms)
    | _, _, _, _, .adec₂ _ h => by
      rw [terms_adec]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h.conc_mem_terms)
    | _, _, _, _, .pk h => by rw [terms_pk]; exact Finset.mem_insert_of_mem h.conc_mem_terms
    | _, _, _, _, .pair₁ _ h => by
      rw [terms_pair]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h.conc_mem_terms)
    | _, _, _, _, .pair₂ _ h => by
      rw [terms_pair]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h.conc_mem_terms)
    | _, _, _, _, .senc₁ _ h => by
      rw [terms_senc]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h.conc_mem_terms)
    | _, _, _, _, .senc₂ _ h => by
      rw [terms_senc]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h.conc_mem_terms)
    | _, _, _, _, .aenc₁ _ h => by
      rw [terms_aenc]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h.conc_mem_terms)
    | _, _, _, _, .aenc₂ _ h => by
      rw [terms_aenc]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h.conc_mem_terms)
    | _, _, _, _, .xor h => by
      rw [terms_xor]; exact Finset.mem_insert_of_mem h.conc_mem_termsList

  theorem IsSubproofList.conc_mem_termsList :
      {s : Term V N K} → {ts : List (Term V N K)} → {δ : Derivation zero keyToName s} →
      {ps : DerivList zero keyToName ts} → IsSubproofList δ ps → s ∈ termsList ps
    | _, _, _, _, .head _ h => by
      rw [termsList_cons]; exact Finset.mem_union_left _ h.conc_mem_terms
    | _, _, _, _, .tail _ h => by
      rw [termsList_cons]; exact Finset.mem_union_right _ h.conc_mem_termsList
end

mutual
  theorem IsSubproof.isNormal :
      {s t : Term V N K} → {δ : Derivation zero keyToName s} → {π : Derivation zero keyToName t} →
      IsSubproof δ π → π.IsNormal → δ.IsNormal
    | _, _, _, _, .refl _, hn => hn
    | _, _, _, _, .splitL h, hn => h.isNormal hn.2
    | _, _, _, _, .splitR h, hn => h.isNormal hn.2
    | _, _, _, _, .sdec₁ _ h, hn => h.isNormal hn.2.1
    | _, _, _, _, .sdec₂ _ h, hn => h.isNormal hn.2.2
    | _, _, _, _, .adec₁ _ h, hn => h.isNormal hn.2.1
    | _, _, _, _, .adec₂ _ h, hn => h.isNormal hn.2.2
    | _, _, _, _, .pk h, hn => h.isNormal hn
    | _, _, _, _, .pair₁ _ h, hn => h.isNormal hn.1
    | _, _, _, _, .pair₂ _ h, hn => h.isNormal hn.2
    | _, _, _, _, .senc₁ _ h, hn => h.isNormal hn.1
    | _, _, _, _, .senc₂ _ h, hn => h.isNormal hn.2
    | _, _, _, _, .aenc₁ _ h, hn => h.isNormal hn.1
    | _, _, _, _, .aenc₂ _ h, hn => h.isNormal hn.2
    | _, _, _, _, .xor h, hn => h.isNormal hn.2.2.2.2.2

  theorem IsSubproofList.isNormal :
      {s : Term V N K} → {ts : List (Term V N K)} → {δ : Derivation zero keyToName s} →
      {ps : DerivList zero keyToName ts} → IsSubproofList δ ps → IsNormalList ps → δ.IsNormal
    | _, _, _, _, .head _ h, hn => h.isNormal ((isNormalList_cons_iff _ _).mp hn).1
    | _, _, _, _, .tail _ h, hn => h.isNormal ((isNormalList_cons_iff _ _).mp hn).2
end

mutual
  /-- Minimal subproof principle: if `P t` holds for the conclusion of `π`, there exists a subproof
  `δ` of `π` whose conclusion satisfies `P` while none of its immediate premises satisfy `P`. -/
  theorem exists_minimal_subproof (P : Term V N K → Prop) :
      {t : Term V N K} → (π : Derivation zero keyToName t) → P t →
        ∃ s : Term V N K, ∃ δ : Derivation zero keyToName s,
          IsSubproof δ π ∧ P s ∧ ChildrenSat (fun w => ¬ P w) δ
    | t, .ax ht, hP => ⟨t, .ax ht, .refl _, hP, trivial⟩
    | u, .splitL (t₂ := v) π, hP => by
      by_cases h1 : P (.pair u v)
      · rcases exists_minimal_subproof P π h1 with ⟨s, δ, hsub, hPs, hch⟩
        exact ⟨s, δ, .splitL hsub, hPs, hch⟩
      · exact ⟨u, .splitL π, .refl _, hP, h1⟩
    | v, .splitR (t₁ := u) π, hP => by
      by_cases h1 : P (.pair u v)
      · rcases exists_minimal_subproof P π h1 with ⟨s, δ, hsub, hPs, hch⟩
        exact ⟨s, δ, .splitR hsub, hPs, hch⟩
      · exact ⟨v, .splitR π, .refl _, hP, h1⟩
    | u, .sdec (v := v) π₁ π₂, hP => by
      by_cases h1 : P (.senc u v)
      · rcases exists_minimal_subproof P π₁ h1 with ⟨s, δ, hsub, hPs, hch⟩
        exact ⟨s, δ, .sdec₁ π₂ hsub, hPs, hch⟩
      · by_cases h2 : P v
        · rcases exists_minimal_subproof P π₂ h2 with ⟨s, δ, hsub, hPs, hch⟩
          exact ⟨s, δ, .sdec₂ π₁ hsub, hPs, hch⟩
        · exact ⟨u, .sdec π₁ π₂, .refl _, hP, ⟨h1, h2⟩⟩
    | u, .adec (k := k) π₁ π₂, hP => by
      by_cases h1 : P (.aenc u k)
      · rcases exists_minimal_subproof P π₁ h1 with ⟨s, δ, hsub, hPs, hch⟩
        exact ⟨s, δ, .adec₁ π₂ hsub, hPs, hch⟩
      · by_cases h2 : P (.name (keyToName k))
        · rcases exists_minimal_subproof P π₂ h2 with ⟨s, δ, hsub, hPs, hch⟩
          exact ⟨s, δ, .adec₂ π₁ hsub, hPs, hch⟩
        · exact ⟨u, .adec π₁ π₂, .refl _, hP, ⟨h1, h2⟩⟩
    | .pk k, .pk π, hP => by
      by_cases h1 : P (.name (keyToName k))
      · rcases exists_minimal_subproof P π h1 with ⟨s, δ, hsub, hPs, hch⟩
        exact ⟨s, δ, .pk hsub, hPs, hch⟩
      · exact ⟨.pk k, .pk π, .refl _, hP, h1⟩
    | .pair u v, .pair π₁ π₂, hP => by
      by_cases h1 : P u
      · rcases exists_minimal_subproof P π₁ h1 with ⟨s, δ, hsub, hPs, hch⟩
        exact ⟨s, δ, .pair₁ π₂ hsub, hPs, hch⟩
      · by_cases h2 : P v
        · rcases exists_minimal_subproof P π₂ h2 with ⟨s, δ, hsub, hPs, hch⟩
          exact ⟨s, δ, .pair₂ π₁ hsub, hPs, hch⟩
        · exact ⟨.pair u v, .pair π₁ π₂, .refl _, hP, ⟨h1, h2⟩⟩
    | .senc u v, .senc π₁ π₂, hP => by
      by_cases h1 : P u
      · rcases exists_minimal_subproof P π₁ h1 with ⟨s, δ, hsub, hPs, hch⟩
        exact ⟨s, δ, .senc₁ π₂ hsub, hPs, hch⟩
      · by_cases h2 : P v
        · rcases exists_minimal_subproof P π₂ h2 with ⟨s, δ, hsub, hPs, hch⟩
          exact ⟨s, δ, .senc₂ π₁ hsub, hPs, hch⟩
        · exact ⟨.senc u v, .senc π₁ π₂, .refl _, hP, ⟨h1, h2⟩⟩
    | .aenc u k, .aenc π₁ π₂, hP => by
      by_cases h1 : P u
      · rcases exists_minimal_subproof P π₁ h1 with ⟨s, δ, hsub, hPs, hch⟩
        exact ⟨s, δ, .aenc₁ π₂ hsub, hPs, hch⟩
      · by_cases h2 : P (.pk k)
        · rcases exists_minimal_subproof P π₂ h2 with ⟨s, δ, hsub, hPs, hch⟩
          exact ⟨s, δ, .aenc₂ π₁ hsub, hPs, hch⟩
        · exact ⟨.aenc u k, .aenc π₁ π₂, .refl _, hP, ⟨h1, h2⟩⟩
    | t, .xor (ts := ts) ps ht, hP => by
      classical
      by_cases hex : ∃ u ∈ ts, P u
      · rcases exists_minimal_subproofList P ps hex with ⟨s, δ, hsub, hPs, hch⟩
        exact ⟨s, δ, .xor hsub, hPs, hch⟩
      · push Not at hex
        exact ⟨t, .xor ps ht, .refl _, hP, hex⟩

  private theorem exists_minimal_subproofList (P : Term V N K → Prop) :
      {ls : List (Term V N K)} → (qs : DerivList zero keyToName ls) →
      (∃ u ∈ ls, P u) →
        ∃ s : Term V N K, ∃ δ : Derivation zero keyToName s,
          IsSubproofList δ qs ∧ P s ∧ ChildrenSat (fun w => ¬ P w) δ
    | _, .nil, ⟨_, h, _⟩ => absurd h (by simp)
    | a :: as, .cons π qs', hex => by
      by_cases ha : P a
      · rcases exists_minimal_subproof P π ha with ⟨s, δ, hsub, hPs, hch⟩
        exact ⟨s, δ, .head qs' hsub, hPs, hch⟩
      · have hex' : ∃ u ∈ as, P u := by
          rcases hex with ⟨u, hu, hPu⟩
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact absurd hPu ha
          · exact ⟨u, hu', hPu⟩
        rcases exists_minimal_subproofList P qs' hex' with ⟨s, δ, hsub, hPs, hch⟩
        exact ⟨s, δ, .tail π hsub, hPs, hch⟩
end

/-! ### Lemma `lem:nfintsub-derive` (`main.tex:572–583`) -/

mutual
  /-- **Lemma `lem:nfintsub-derive`** (`main.tex:572–583`): translating a proof `π` of `X ⊢ t` by
  replacing every node label `(s, r)` with `(nf(sσ), r)` yields a valid proof `π'` of
  `nf(Xσ) ⊢ nf(tσ)`. -/
  def substDeriv (σ : Subst V N K) :
      {t : Term V N K} → Derivation zero keyToName t →
      Derivation zero keyToName (Term.nf zero (σ.apply t))
    | t, .ax _ => .ax (Term.isNormalized_nf zero (σ.apply t))
    | _, .splitL π =>
      .splitL (castConc (by rw [Subst.apply_pair, Term.nf_pair]) (substDeriv σ π))
    | _, .splitR π =>
      .splitR (castConc (by rw [Subst.apply_pair, Term.nf_pair]) (substDeriv σ π))
    | _, .sdec π₁ π₂ =>
      .sdec (castConc (by rw [Subst.apply_senc, Term.nf_senc]) (substDeriv σ π₁))
        (substDeriv σ π₂)
    | _, .adec π₁ π₂ =>
      .adec (castConc (by rw [Subst.apply_aenc, Term.nf_aenc]) (substDeriv σ π₁))
        (castConc (by rw [Subst.apply_name, Term.nf_name]) (substDeriv σ π₂))
    | _, .pk π =>
      castConc (by rw [Subst.apply_pk, Term.nf_pk])
        (.pk (castConc (by rw [Subst.apply_name, Term.nf_name]) (substDeriv σ π)))
    | _, .pair π₁ π₂ =>
      castConc (by rw [Subst.apply_pair, Term.nf_pair])
        (.pair (substDeriv σ π₁) (substDeriv σ π₂))
    | _, .senc π₁ π₂ =>
      castConc (by rw [Subst.apply_senc, Term.nf_senc])
        (.senc (substDeriv σ π₁) (substDeriv σ π₂))
    | _, .aenc π₁ π₂ =>
      castConc (by rw [Subst.apply_aenc, Term.nf_aenc])
        (.aenc (substDeriv σ π₁)
          (castConc (by rw [Subst.apply_pk, Term.nf_pk]) (substDeriv σ π₂)))
    | _, .xor (ts := ts) ps ht =>
      .xor (substDerivList σ ps) (by rw [ht]; exact Subst.nf_apply_nf_xor zero σ ts)

  /-- Elementwise `substDeriv` on a `DerivList`. -/
  def substDerivList (σ : Subst V N K) :
      {ts : List (Term V N K)} → DerivList zero keyToName ts →
      DerivList zero keyToName (ts.map (fun s => Term.nf zero (σ.apply s)))
    | _, .nil => .nil
    | _, .cons π ps => .cons (substDeriv σ π) (substDerivList σ ps)
end

theorem lastRule_substDeriv (σ : Subst V N K) {t : Term V N K}
    (π : Derivation zero keyToName t) : (substDeriv σ π).lastRule = π.lastRule := by
  cases π <;> simp only [substDeriv, lastRule_castConc] <;> rfl

mutual
  /-- `axioms(substDeriv σ π) = nf(axioms(π)σ)`. -/
  theorem axioms_substDeriv (σ : Subst V N K) :
      {t : Term V N K} → (π : Derivation zero keyToName t) →
      (substDeriv σ π).axioms = π.axioms.image (fun s => Term.nf zero (σ.apply s))
    | _, .ax _ => by simp [substDeriv]
    | _, .splitL π => by simp [substDeriv, axioms_substDeriv σ π]
    | _, .splitR π => by simp [substDeriv, axioms_substDeriv σ π]
    | _, .sdec π₁ π₂ => by
      simp [substDeriv, axioms_substDeriv σ π₁, axioms_substDeriv σ π₂, Finset.image_union]
    | _, .adec π₁ π₂ => by
      simp [substDeriv, axioms_substDeriv σ π₁, axioms_substDeriv σ π₂, Finset.image_union]
    | _, .pk π => by simp [substDeriv, axioms_substDeriv σ π]
    | _, .pair π₁ π₂ => by
      simp [substDeriv, axioms_substDeriv σ π₁, axioms_substDeriv σ π₂, Finset.image_union]
    | _, .senc π₁ π₂ => by
      simp [substDeriv, axioms_substDeriv σ π₁, axioms_substDeriv σ π₂, Finset.image_union]
    | _, .aenc π₁ π₂ => by
      simp [substDeriv, axioms_substDeriv σ π₁, axioms_substDeriv σ π₂, Finset.image_union]
    | _, .xor ps _ => by simp [substDeriv, axiomsList_substDerivList σ ps]

  /-- `axiomsList(substDerivList σ ps) = nf(axiomsList(ps)σ)`. -/
  theorem axiomsList_substDerivList (σ : Subst V N K) :
      {ts : List (Term V N K)} → (ps : DerivList zero keyToName ts) →
      axiomsList (substDerivList σ ps) =
        (axiomsList ps).image (fun s => Term.nf zero (σ.apply s))
    | _, .nil => by simp [substDerivList]
    | _, .cons π ps => by
      simp [substDerivList, axioms_substDeriv σ π, axiomsList_substDerivList σ ps,
        Finset.image_union]
end

mutual
  /-- `terms(substDeriv σ π) = nf(terms(π)σ)`. -/
  theorem terms_substDeriv (σ : Subst V N K) :
      {t : Term V N K} → (π : Derivation zero keyToName t) →
      (substDeriv σ π).terms = π.terms.image (fun s => Term.nf zero (σ.apply s))
    | _, .ax _ => by simp [substDeriv]
    | _, .splitL π => by simp [substDeriv, terms_substDeriv σ π, Finset.image_insert]
    | _, .splitR π => by simp [substDeriv, terms_substDeriv σ π, Finset.image_insert]
    | _, .sdec π₁ π₂ => by
      simp [substDeriv, terms_substDeriv σ π₁, terms_substDeriv σ π₂,
        Finset.image_insert, Finset.image_union]
    | _, .adec π₁ π₂ => by
      simp [substDeriv, terms_substDeriv σ π₁, terms_substDeriv σ π₂,
        Finset.image_insert, Finset.image_union]
    | _, .pk π => by
      simp [substDeriv, terms_substDeriv σ π, Finset.image_insert, Subst.apply_pk, Term.nf_pk]
    | _, .pair π₁ π₂ => by
      simp [substDeriv, terms_substDeriv σ π₁, terms_substDeriv σ π₂,
        Finset.image_insert, Finset.image_union, Subst.apply_pair, Term.nf_pair]
    | _, .senc π₁ π₂ => by
      simp [substDeriv, terms_substDeriv σ π₁, terms_substDeriv σ π₂,
        Finset.image_insert, Finset.image_union, Subst.apply_senc, Term.nf_senc]
    | _, .aenc π₁ π₂ => by
      simp [substDeriv, terms_substDeriv σ π₁, terms_substDeriv σ π₂,
        Finset.image_insert, Finset.image_union, Subst.apply_aenc, Term.nf_aenc]
    | _, .xor ps _ => by
      simp [substDeriv, termsList_substDerivList σ ps, Finset.image_insert]

  /-- `termsList(substDerivList σ ps) = nf(termsList(ps)σ)`. -/
  theorem termsList_substDerivList (σ : Subst V N K) :
      {ts : List (Term V N K)} → (ps : DerivList zero keyToName ts) →
      termsList (substDerivList σ ps) =
        (termsList ps).image (fun s => Term.nf zero (σ.apply s))
    | _, .nil => by simp [substDerivList]
    | _, .cons π ps => by
      simp [substDerivList, terms_substDeriv σ π, termsList_substDerivList σ ps,
        Finset.image_union]
end

private theorem isSubproof_of_castConc {s a b : Term V N K} {δ : Derivation zero keyToName s}
    (heq : a = b) (γ : Derivation zero keyToName a) (h : IsSubproof δ (castConc heq γ)) :
    IsSubproof δ γ := by
  subst heq; exact h

private theorem isSubproof_ax_inv {s t : Term V N K} {δ : Derivation zero keyToName s}
    {ht : Term.IsNormalized zero t} (h : IsSubproof δ (.ax ht)) :
    s = t ∧ δ.lastRule = .ax := by
  cases h; exact ⟨rfl, rfl⟩

private theorem isSubproof_splitL_inv {s u v : Term V N K} {δ : Derivation zero keyToName s}
    {π : Derivation zero keyToName (.pair u v)} (h : IsSubproof δ (.splitL π)) :
    (s = u ∧ δ.lastRule = .splitL) ∨ IsSubproof δ π := by
  cases h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | splitL h1 => exact Or.inr h1

private theorem isSubproof_splitR_inv {s u v : Term V N K} {δ : Derivation zero keyToName s}
    {π : Derivation zero keyToName (.pair u v)} (h : IsSubproof δ (.splitR π)) :
    (s = v ∧ δ.lastRule = .splitR) ∨ IsSubproof δ π := by
  cases h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | splitR h1 => exact Or.inr h1

private theorem isSubproof_sdec_inv {s u v : Term V N K} {δ : Derivation zero keyToName s}
    {π₁ : Derivation zero keyToName (.senc u v)} {π₂ : Derivation zero keyToName v}
    (h : IsSubproof δ (.sdec π₁ π₂)) :
    (s = u ∧ δ.lastRule = .sdec) ∨ IsSubproof δ π₁ ∨ IsSubproof δ π₂ := by
  cases h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | sdec₁ _ h1 => exact Or.inr (Or.inl h1)
  | sdec₂ _ h2 => exact Or.inr (Or.inr h2)

private theorem isSubproof_adec_inv {s u : Term V N K} {k : K} {δ : Derivation zero keyToName s}
    {π₁ : Derivation zero keyToName (.aenc u k)}
    {π₂ : Derivation zero keyToName (.name (keyToName k))}
    (h : IsSubproof δ (.adec π₁ π₂)) :
    (s = u ∧ δ.lastRule = .adec) ∨ IsSubproof δ π₁ ∨ IsSubproof δ π₂ := by
  cases h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | adec₁ _ h1 => exact Or.inr (Or.inl h1)
  | adec₂ _ h2 => exact Or.inr (Or.inr h2)

private theorem isSubproof_xor_inv {s t : Term V N K} {ts : List (Term V N K)}
    {δ : Derivation zero keyToName s} {ps : DerivList zero keyToName ts}
    {ht : t = Term.nf zero (.xor ts)} (h : IsSubproof δ (.xor ps ht)) :
    (s = t ∧ δ.lastRule = .xor) ∨ IsSubproofList δ ps := by
  cases h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | xor h1 => exact Or.inr h1

mutual
  /-- Every subproof `δ'` of `substDeriv σ π` arises as the translation of some subproof `δ` of `π`
  with the same last rule (`main.tex:591`). -/
  theorem exists_preimage_of_isSubproof_substDeriv (σ : Subst V N K) :
      {t s' : Term V N K} → (π : Derivation zero keyToName t) →
        (δ' : Derivation zero keyToName s') →
        IsSubproof δ' (substDeriv σ π) →
        ∃ s : Term V N K, ∃ δ : Derivation zero keyToName s,
          IsSubproof δ π ∧ s' = Term.nf zero (σ.apply s) ∧ δ'.lastRule = δ.lastRule
    | t, _, .ax ht, _, hsub => by
      obtain ⟨rfl, hlr⟩ := isSubproof_ax_inv hsub
      exact ⟨t, .ax ht, .refl _, rfl, hlr⟩
    | _, _, .splitL π₁, δ', hsub => by
      rcases isSubproof_splitL_inv hsub with ⟨rfl, hlr⟩ | h1
      · exact ⟨_, .splitL π₁, .refl _, rfl, hlr⟩
      · rcases exists_preimage_of_isSubproof_substDeriv σ π₁ δ' (isSubproof_of_castConc _ _ h1) with
          ⟨s, δ, hs, heq, hlr⟩
        exact ⟨s, δ, .splitL hs, heq, hlr⟩
    | _, _, .splitR π₁, δ', hsub => by
      rcases isSubproof_splitR_inv hsub with ⟨rfl, hlr⟩ | h1
      · exact ⟨_, .splitR π₁, .refl _, rfl, hlr⟩
      · rcases exists_preimage_of_isSubproof_substDeriv σ π₁ δ' (isSubproof_of_castConc _ _ h1) with
          ⟨s, δ, hs, heq, hlr⟩
        exact ⟨s, δ, .splitR hs, heq, hlr⟩
    | _, _, .sdec π₁ π₂, δ', hsub => by
      rcases isSubproof_sdec_inv hsub with ⟨rfl, hlr⟩ | h1 | h2
      · exact ⟨_, .sdec π₁ π₂, .refl _, rfl, hlr⟩
      · rcases exists_preimage_of_isSubproof_substDeriv σ π₁ δ' (isSubproof_of_castConc _ _ h1) with
          ⟨s, δ, hs, heq, hlr⟩
        exact ⟨s, δ, .sdec₁ π₂ hs, heq, hlr⟩
      · rcases exists_preimage_of_isSubproof_substDeriv σ π₂ δ' h2 with ⟨s, δ, hs, heq, hlr⟩
        exact ⟨s, δ, .sdec₂ π₁ hs, heq, hlr⟩
    | _, _, .adec π₁ π₂, δ', hsub => by
      rcases isSubproof_adec_inv hsub with ⟨rfl, hlr⟩ | h1 | h2
      · exact ⟨_, .adec π₁ π₂, .refl _, rfl, hlr⟩
      · rcases exists_preimage_of_isSubproof_substDeriv σ π₁ δ' (isSubproof_of_castConc _ _ h1) with
          ⟨s, δ, hs, heq, hlr⟩
        exact ⟨s, δ, .adec₁ π₂ hs, heq, hlr⟩
      · rcases exists_preimage_of_isSubproof_substDeriv σ π₂ δ' (isSubproof_of_castConc _ _ h2) with
          ⟨s, δ, hs, heq, hlr⟩
        exact ⟨s, δ, .adec₂ π₁ hs, heq, hlr⟩
    | _, _, .pk π₁, δ', hsub => by
      cases isSubproof_of_castConc _ _ hsub with
      | refl => exact ⟨_, .pk π₁, .refl _, by simp [Subst.apply_pk, Term.nf_pk], rfl⟩
      | pk h1 =>
        rcases exists_preimage_of_isSubproof_substDeriv σ π₁ δ' (isSubproof_of_castConc _ _ h1) with
          ⟨s, δ, hs, heq, hlr⟩
        exact ⟨s, δ, .pk hs, heq, hlr⟩
    | _, _, .pair π₁ π₂, δ', hsub => by
      cases isSubproof_of_castConc _ _ hsub with
      | refl => exact ⟨_, .pair π₁ π₂, .refl _, by simp [Subst.apply_pair, Term.nf_pair], rfl⟩
      | pair₁ _ h1 =>
        rcases exists_preimage_of_isSubproof_substDeriv σ π₁ δ' h1 with ⟨s, δ, hs, heq, hlr⟩
        exact ⟨s, δ, .pair₁ π₂ hs, heq, hlr⟩
      | pair₂ _ h2 =>
        rcases exists_preimage_of_isSubproof_substDeriv σ π₂ δ' h2 with ⟨s, δ, hs, heq, hlr⟩
        exact ⟨s, δ, .pair₂ π₁ hs, heq, hlr⟩
    | _, _, .senc π₁ π₂, δ', hsub => by
      cases isSubproof_of_castConc _ _ hsub with
      | refl => exact ⟨_, .senc π₁ π₂, .refl _, by simp [Subst.apply_senc, Term.nf_senc], rfl⟩
      | senc₁ _ h1 =>
        rcases exists_preimage_of_isSubproof_substDeriv σ π₁ δ' h1 with ⟨s, δ, hs, heq, hlr⟩
        exact ⟨s, δ, .senc₁ π₂ hs, heq, hlr⟩
      | senc₂ _ h2 =>
        rcases exists_preimage_of_isSubproof_substDeriv σ π₂ δ' h2 with ⟨s, δ, hs, heq, hlr⟩
        exact ⟨s, δ, .senc₂ π₁ hs, heq, hlr⟩
    | _, _, .aenc π₁ π₂, δ', hsub => by
      cases isSubproof_of_castConc _ _ hsub with
      | refl => exact ⟨_, .aenc π₁ π₂, .refl _, by simp [Subst.apply_aenc, Term.nf_aenc], rfl⟩
      | aenc₁ _ h1 =>
        rcases exists_preimage_of_isSubproof_substDeriv σ π₁ δ' h1 with ⟨s, δ, hs, heq, hlr⟩
        exact ⟨s, δ, .aenc₁ π₂ hs, heq, hlr⟩
      | aenc₂ _ h2 =>
        rcases exists_preimage_of_isSubproof_substDeriv σ π₂ δ' (isSubproof_of_castConc _ _ h2) with
          ⟨s, δ, hs, heq, hlr⟩
        exact ⟨s, δ, .aenc₂ π₁ hs, heq, hlr⟩
    | _, _, .xor ps ht, δ', hsub => by
      rcases isSubproof_xor_inv hsub with ⟨rfl, hlr⟩ | hlist
      · exact ⟨_, .xor ps ht, .refl _, rfl, hlr⟩
      · rcases exists_preimage_of_isSubproofList_substDeriv σ ps δ' hlist with
          ⟨s, δ, hs, heq, hlr⟩
        exact ⟨s, δ, .xor hs, heq, hlr⟩

  private theorem exists_preimage_of_isSubproofList_substDeriv (σ : Subst V N K) :
      {ls : List (Term V N K)} → {s' : Term V N K} → (qs : DerivList zero keyToName ls) →
      (δ' : Derivation zero keyToName s') →
      IsSubproofList δ' (substDerivList σ qs) →
      ∃ s : Term V N K, ∃ δ : Derivation zero keyToName s,
        IsSubproofList δ qs ∧ s' = Term.nf zero (σ.apply s) ∧ δ'.lastRule = δ.lastRule
    | _, _, .nil, _, hsp => by cases hsp
    | _, _, .cons γ qs', δ', hsp => by
      cases hsp with
      | head _ h1 =>
        rcases exists_preimage_of_isSubproof_substDeriv σ γ δ' h1 with ⟨s, δ, hs, heq, hlr⟩
        exact ⟨s, δ, .head qs' hs, heq, hlr⟩
      | tail _ h2 =>
        rcases exists_preimage_of_isSubproofList_substDeriv σ qs' δ' h2 with ⟨s, δ, hs, heq, hlr⟩
        exact ⟨s, δ, .tail γ hs, heq, hlr⟩
end

end Derivation

end SubtermProperty

/-! ### Counterexamples for literal Definition 2 (`IsNormalLiteral`, `main.tex:328–427`) -/

section LiteralNormalCounterexamples

private theorem ab_stdFactors :
    Term.stdFactors (V := ℕ) (K := ℕ) 0
      (Term.nf (V := ℕ) (K := ℕ) 0 (.xor [.name 2, .name 3])) = {.name 2, .name 3} := by
  rw [Term.stdFactors_nf_xor, Term.nfXorSet_cons, Term.nfXorSet_cons, Term.nfXorSet_nil,
    Term.nf_name, Term.nf_name,
    Term.stdFactors_of_standard_ne_zero (t := Term.name (V := ℕ) (K := ℕ) 2) trivial (by simp),
    Term.stdFactors_of_standard_ne_zero (t := Term.name (V := ℕ) (K := ℕ) 3) trivial (by simp)]
  ext u
  by_cases h2 : u = .name 2 <;> by_cases h3 : u = .name 3
  · exact absurd (h2.symm.trans h3) (by simp)
  · simp [Finset.mem_symmDiff, h2]
  · simp [Finset.mem_symmDiff, h3]
  · simp [Finset.mem_symmDiff, h2, h3]

private theorem ab_not_isStandard :
    ¬ (Term.nf (V := ℕ) (K := ℕ) 0 (.xor [.name 2, .name 3])).IsStandard := by
  set ab := Term.nf (V := ℕ) (K := ℕ) 0 (.xor [.name 2, .name 3])
  intro hstd
  by_cases h0 : ab = .name 0
  · have hsf : Term.stdFactors 0 ab = ∅ := by rw [h0, Term.stdFactors_name_zero]
    have hmem : Term.name (V := ℕ) (K := ℕ) 2 ∈ Term.stdFactors 0 ab := by
      rw [ab_stdFactors]; exact Finset.mem_insert_self _ _
    rw [hsf] at hmem
    exact Finset.notMem_empty _ hmem
  · have hsf := Term.stdFactors_of_standard_ne_zero hstd h0
    rw [ab_stdFactors] at hsf
    have h2 : Term.name (V := ℕ) (K := ℕ) 2 = ab :=
      Finset.mem_singleton.mp (hsf ▸ Finset.mem_insert_self _ _)
    have h3 : Term.name (V := ℕ) (K := ℕ) 3 = ab :=
      Finset.mem_singleton.mp (hsf ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact absurd (h2.trans h3.symm) (by simp)

private theorem zero_notMem_ab_factors :
    Term.name (V := ℕ) (K := ℕ) 0 ∉
      (Term.nf (V := ℕ) (K := ℕ) 0 (.xor [.name 2, .name 3])).factors := by
  set ab := Term.nf (V := ℕ) (K := ℕ) 0 (.xor [.name 2, .name 3])
  have hab_ne0 : ab ≠ .name 0 := fun h =>
    ab_not_isStandard (by change ab.IsStandard; rw [h]; trivial)
  rw [Term.mem_factors_iff_mem_stdFactors (Term.isNormalized_nf 0 _) hab_ne0, ab_stdFactors]
  simp

private theorem zero_notMem_ab_subterms :
    Term.name (V := ℕ) (K := ℕ) 0 ∉
      Term.subterms (Function.Embedding.refl ℕ)
        (Term.nf (V := ℕ) (K := ℕ) 0 (.xor [.name 2, .name 3])) := by
  set ab := Term.nf (V := ℕ) (K := ℕ) 0 (.xor [.name 2, .name 3]) with hab_def
  have hns : ¬ ab.IsStandard := ab_not_isStandard
  have hab_ne0 : ab ≠ .name 0 := fun h => hns (h ▸ trivial)
  cases hab_eq : ab with
  | var _ | name _ | pk _ | pair _ _ | senc _ _ | aenc _ _ =>
    exact absurd (hab_eq ▸ trivial) hns
  | xor ls =>
    rw [Term.subterms_xor_eq]
    intro hmem
    simp only [Finset.mem_insert, Finset.mem_biUnion, Multiset.mem_toFinset] at hmem
    rcases hmem with h1 | ⟨w, hw, h0w⟩
    · exact absurd h1 (by simp)
    · rw [← hab_eq, Term.mem_factors_iff_mem_stdFactors (Term.isNormalized_nf 0 _) hab_ne0,
        ab_stdFactors, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp at h0w

/-- **Counterexample to literal Observation `obs:lrxor` (2a) and literal Subterm property
(`main.tex:398–408, 425–427`)**: under literal Definition 2 (`IsNormalLiteral`) and literal Table 2
classification (`IsDestructorLiteral`), the proof `xor [ax (a ⊕ b), ax a, ax b]` deriving `0` from
`X = {a ⊕ b, a, b}` is literally normal and ends in literal destructor `xor_d`, yet:
1. `0` is not a factor of any non-standard premise (`fac(a ⊕ b) = {a, b}`); and
2. `0 ∈ terms(π)` while `0 ∉ st(X)`. -/
theorem counterexample_obs_lrxor_2a_and_subterm_property_literal :
    ∃ (X : Finset (Term ℕ ℕ ℕ)) (ts : List (Term ℕ ℕ ℕ))
      (ps : DerivList 0 (Function.Embedding.refl ℕ) ts)
      (ht : Term.name 0 = Term.nf 0 (.xor ts)),
      let π := Derivation.xor ps ht
      π.IsNormalLiteral ∧ π.IsDestructorLiteral ∧ π.axioms ⊆ X ∧
        (¬ ∃ w ∈ ts, ¬ w.IsStandard ∧ Term.name 0 ∈ w.factors) ∧
        ¬ (π.terms ⊆ Term.subtermsSet (Function.Embedding.refl ℕ) X) := by
  let a : Term ℕ ℕ ℕ := .name 2
  let b : Term ℕ ℕ ℕ := .name 3
  let ab : Term ℕ ℕ ℕ := Term.nf 0 (.xor [a, b])
  have hab_norm : Term.IsNormalized 0 ab := Term.isNormalized_nf 0 _
  have hab_ns : ¬ ab.IsStandard := ab_not_isStandard
  have hab_ne_a : ab ≠ a := fun h => hab_ns (h ▸ trivial)
  have hab_ne_b : ab ≠ b := fun h => hab_ns (h ▸ trivial)
  have hab_ne_0 : ab ≠ .name 0 := fun h => hab_ns (h ▸ trivial)
  let ps : DerivList 0 (Function.Embedding.refl ℕ) [ab, a, b] :=
    .cons (.ax hab_norm) (.cons (.ax (Term.isNormalized_name 0 2))
      (.cons (.ax (Term.isNormalized_name 0 3)) .nil))
  have ht : Term.name 0 = Term.nf 0 (.xor [ab, a, b]) := by
    symm
    rw [Term.nf_eq_zero_iff, Term.stdFactors_nf_xor]
    simp only [Term.nfXorSet_cons, Term.nfXorSet_nil, hab_norm.nf_eq]
    rw [show Term.stdFactors 0 ab = {a, b} from ab_stdFactors,
      Term.nf_name, Term.nf_name,
      Term.stdFactors_of_standard_ne_zero (t := a) trivial (by simp [a]),
      Term.stdFactors_of_standard_ne_zero (t := b) trivial (by simp [b])]
    ext u
    by_cases ha : u = a <;> by_cases hb : u = b
    · exact absurd (ha.symm.trans hb) (by simp [a, b])
    · simp [Finset.mem_symmDiff, ha, a, b]
    · simp [Finset.mem_symmDiff, hb, a, b]
    · simp [Finset.mem_symmDiff, ha, hb]
  refine ⟨{ab, a, b}, [ab, a, b], ps, ht, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp [hab_ne_a, hab_ne_b, a, b]
    · simp [hab_ne_0.symm, a, b]
    · simp [Derivation.allNoXor_cons_iff, ps]
    · simp [Derivation.IsNormalLiteralList, Derivation.IsNormalLiteral, ps]
  · rw [Derivation.isDestructorLiteral_iff_not_isConstructorLiteral,
      Derivation.isConstructorLiteral_xor_iff]
    simp
  · intro u hu
    simp only [Derivation.axioms_xor, Derivation.axiomsList_cons, Derivation.axiomsList_nil,
      Derivation.axioms_ax, Finset.union_empty, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_insert, ps] at hu ⊢
    tauto
  · rintro ⟨w, hw, hwns, h0⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact zero_notMem_ab_factors h0
    · exact hwns trivial
    · exact hwns trivial
  · intro hsub
    have h0mem : Term.name 0 ∈ (Derivation.xor ps ht).terms := Derivation.conc_mem_terms _
    have h0st := hsub h0mem
    rw [Term.mem_subtermsSet] at h0st
    rcases h0st with ⟨u, huX, h0u⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at huX
    rcases huX with rfl | rfl | rfl
    · exact zero_notMem_ab_subterms h0u
    · simp [a] at h0u
    · simp [b] at h0u

/-- **Counterexample to literal Observation `obs:lrxor` (2b) (`main.tex:398–408`)**: under literal
Definition 2 (`IsNormalLiteral`), the proof `xor [ax 0, ax a, ax b]` deriving `a ⊕ b` from
`X = {0, a, b}` is literally normal and ends in `xor_c`, yet the standard premise `0` is neither
a factor of `a ⊕ b` nor a factor of any non-standard premise. -/
theorem counterexample_obs_lrxor_2b_literal :
    ∃ (ts : List (Term ℕ ℕ ℕ)) (t : Term ℕ ℕ ℕ)
      (ps : DerivList 0 (Function.Embedding.refl ℕ) ts)
      (ht : t = Term.nf 0 (.xor ts)),
      let π := Derivation.xor ps ht
      π.IsNormalLiteral ∧ π.IsConstructorLiteral ∧
        Term.name 0 ∈ ts ∧ (Term.name (V := ℕ) (K := ℕ) 0).IsStandard ∧
        Term.name 0 ∉ t.factors ∧
        ¬ ∃ w ∈ ts, ¬ w.IsStandard ∧ Term.name 0 ∈ w.factors := by
  let a : Term ℕ ℕ ℕ := .name 2
  let b : Term ℕ ℕ ℕ := .name 3
  let ab : Term ℕ ℕ ℕ := Term.nf 0 (.xor [a, b])
  have hab_ns : ¬ ab.IsStandard := ab_not_isStandard
  have hab_ne_0 : ab ≠ .name 0 := fun h => hab_ns (h ▸ trivial)
  have hab_ne_a : ab ≠ a := fun h => hab_ns (h ▸ trivial)
  have hab_ne_b : ab ≠ b := fun h => hab_ns (h ▸ trivial)
  let ps : DerivList 0 (Function.Embedding.refl ℕ) [.name 0, a, b] :=
    .cons (.ax (Term.isNormalized_name 0 0)) (.cons (.ax (Term.isNormalized_name 0 2))
      (.cons (.ax (Term.isNormalized_name 0 3)) .nil))
  have ht : ab = Term.nf 0 (.xor [.name 0, a, b]) := by
    change Term.nf 0 (.xor [a, b]) = Term.nf 0 (.xor [.name 0, a, b])
    rw [Term.nf_eq_iff_stdFactors_eq, Term.stdFactors_nf_xor, Term.stdFactors_nf_xor]
    conv_rhs => rw [Term.nfXorSet_cons, Term.nf_name, Term.stdFactors_name_zero]
    change Term.nfXorSet 0 [a, b] = symmDiff ⊥ (Term.nfXorSet 0 [a, b])
    exact (bot_symmDiff _).symm
  refine ⟨[.name 0, a, b], ab, ps, ht, ?_, ?_, List.mem_cons_self, trivial, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp [a, b]
    · simp [hab_ne_0, hab_ne_a, hab_ne_b]
    · simp [Derivation.allNoXor_cons_iff, ps]
    · simp [Derivation.IsNormalLiteralList, Derivation.IsNormalLiteral, ps]
  · rw [Derivation.isConstructorLiteral_xor_iff]
    exact hab_ns
  · exact zero_notMem_ab_factors
  · rintro ⟨w, hw, hwns, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> exact hwns trivial

end LiteralNormalCounterexamples

end Papers.arxiv_2506_24072
