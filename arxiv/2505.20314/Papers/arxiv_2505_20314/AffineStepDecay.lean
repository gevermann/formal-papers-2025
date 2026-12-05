module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Augusto Rizzi Salvadori, "$Δ$-Nets:
   Interaction-Based System for Optimal Parallel $λ$-Reduction", arXiv:2505.20314,
   https://arxiv.org/abs/2505.20314. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20314.AffineStepEra

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# $\Delta A$-Nets: Preservation Under Fan Decay and All Five $\Delta A$-Rules

This module proves structural `AffNet` preservation under fan decay (`fanDecay`, Figure 5 of
Salvadori) and assembles all five $\Delta A$-rules (`fanAnn`, `fanEra`, `eraAnn`, `fanDecay`,
`fvarEra`) into the unified preservation theorem `affRootedNet_of_deltaAStepWith`.

## Main results

- `affNet_of_fanDecay`: `AffNet` preservation under `fanDecay` (both `dead app` and dead `abs`
  orientations).
- `affRootedNet_of_deltaAStepWith`: unified 5-rule preservation of `AffRootedNet` and `LiveNoEra`
  with exact `liveTerm` simulation (`DirectBeta` for `fanAnn` on a live redex, equality otherwise).
-/

public section

namespace Papers.arxiv_2505_20314

open Cslib
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

universe u

/-! ### Rule 5: Fan Decay (`fanDecay`) on `AffNet` -/

private theorem affNet_peel_zero_era {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env : List Port} {T : AffTerm Var} {e : ℕ}
    (h : AffNet N V entry env T)
    (hm : N.mate entry = (e, 0)) (hke : N.kind e = .eraser)
    (heV : e ∈ V) (hcnt0 : countBVarAff 0 T = 0)
    (henv_out : ∀ p ∈ env, p.1 ∉ V) :
    ∃ ds : List (AffTerm Var),
      (∀ d ∈ ds, countBVarAff 0 d = 0) ∧
      (∀ k, countBVarAff k (wrapDeads .era ds) = countBVarAff k T) ∧
      AffNet N V entry env (wrapDeads .era ds) := by
  induction h with
  | bvar hget hme =>
    rw [hm] at hme; exact False.elim (henv_out _ (hme ▸ List.mem_of_getElem? hget) heV)
  | fvar _ hkf hme =>
    rw [hm] at hme; have := (Prod.mk.inj hme).1; subst this; rw [hkf] at hke; cases hke
  | era => exact ⟨[], by simp, fun _ ↦ rfl, AffNet.era ‹_› ‹_› ‹_›⟩
  | app _ _ hme => rw [hm] at hme; simp at hme
  | abs _ hkf hme =>
    rw [hm] at hme; have := (Prod.mk.inj hme).1; subst this; rw [hkf] at hke; cases hke
  | @dead _ _ _ _ ed VB VA hed hked hedB hedA hdisj hB hA ihB _ =>
    simp only [countBVarAff_dead] at hcnt0
    have heB : e ∈ VB := by
      rcases affNet_top_mate hB with h1 | h2
      · rwa [hm] at h1
      · rw [hm] at h2; exact False.elim (henv_out _ h2 heV)
    obtain ⟨ds, h0s, hcnt_eq, hB'⟩ := ihB hm heB (by omega)
      (fun p hp hpB ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpB)))
    refine ⟨_ :: ds, ?_, fun k ↦ by simp [hcnt_eq k],
      AffNet.dead hed hked hedB hedA hdisj hB' hA⟩
    intro d hd; simp only [List.mem_cons] at hd
    rcases hd with rfl | hd'
    · omega
    · exact h0s d hd'

private theorem affNet_peel_abs_era {Var : Type u} {N : DeltaNet Var}
    {entry : Port} {env : List Port} {f e : ℕ}
    (hm_ent : N.mate entry = (f, 0)) (hm_fe : N.mate (f, 1) = (e, 0))
    (hke : N.kind e = .eraser) :
    ∀ {body : AffTerm Var} {V : Finset ℕ},
      AffNet N V entry env (.abs body) → e ∈ V → (∀ p ∈ env, p.1 ∉ V) →
      ∃ (d : AffTerm Var) (ds : List (AffTerm Var)),
        countBVarAff 0 d = 1 ∧
        (∀ k, countBVarAff k (wrapDeads (.abs (.dead .era d)) ds) = countBVarAff k (.abs body)) ∧
        AffNet N V entry env (wrapDeads (.abs (.dead .era d)) ds) := by
  intro body
  induction body with
  | bvar _ =>
    intro V h heV henv_out
    cases h with
    | abs _ _ hme _ _ hB =>
      have hf : _ = f := (Prod.mk.inj (hme.symm.trans hm_ent)).1; subst hf
      cases hB with
      | bvar hget hm1 =>
        rw [hm_fe] at hm1
        have hmem := hm1 ▸ List.mem_of_getElem? hget
        simp only [List.mem_cons] at hmem
        rcases hmem with h1 | h1
        · simp at h1
        · exact False.elim (henv_out _ h1 heV)
  | fvar _ =>
    intro V h _ _
    cases h with
    | abs _ _ hme _ _ hB =>
      have hf : _ = f := (Prod.mk.inj (hme.symm.trans hm_ent)).1; subst hf
      cases hB with
      | fvar _ hkv hm1 =>
        rw [hm_fe] at hm1; have := (Prod.mk.inj hm1).1; subst this; rw [hkv] at hke; cases hke
  | era =>
    intro V h _ _
    cases h with | abs _ _ _ _ hcnt _ => simp at hcnt
  | app _ _ =>
    intro V h _ _
    cases h with
    | abs _ _ hme _ _ hB =>
      have hf : _ = f := (Prod.mk.inj (hme.symm.trans hm_ent)).1; subst hf
      cases hB with | app _ _ hm1 => rw [hm_fe] at hm1; simp at hm1
  | abs _ =>
    intro V h _ _
    cases h with
    | abs _ _ hme _ _ hB =>
      have hf : _ = f := (Prod.mk.inj (hme.symm.trans hm_ent)).1; subst hf
      cases hB with
      | abs _ hkv hm1 =>
        rw [hm_fe] at hm1; have := (Prod.mk.inj hm1).1; subst this; rw [hkv] at hke; cases hke
  | dead bd' ag ihbd _ =>
    intro V h heV henv_out
    cases h with
    | @abs _ _ _ f₀ VB hf₀ hkf₀ hme₀ hfB₀ hcnt₀ hB =>
      have hf : f₀ = f := (Prod.mk.inj (hme₀.symm.trans hm_ent)).1; subst f₀
      simp only [countBVarAff_dead] at hcnt₀
      cases hB with
      | @dead _ _ _ _ ed VB' VA hed hked hedB hedA hdisj hB' hA' =>
        have he_in_B' : e ∈ VB' := by
          rcases affNet_top_mate hB' with h1 | h2
          · rwa [hm_fe] at h1
          · rw [hm_fe] at h2; simp only [List.mem_cons] at h2
            rcases h2 with h2 | h2
            · simp at h2
            · exact False.elim (henv_out _ h2 heV)
        by_cases hag0 : countBVarAff 0 ag = 0
        · have hfB' : f ∉ VB' := fun h ↦
            hfB₀ (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
          have hAbs1 : AffNet N (insert f VB') entry env (.abs bd') :=
            AffNet.abs hf₀ hkf₀ hme₀ hfB' (by omega) hB'
          obtain ⟨d, ds, hcnt_d, hcnt_eq, h1'⟩ := ihbd hAbs1
            (Finset.mem_insert_of_mem he_in_B')
            (fun p hp hp1 ↦ by
              rcases Finset.mem_insert.1 hp1 with rfl | hpB'
              · exact henv_out p hp (Finset.mem_insert_self _ _)
              · exact henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_union_left _ hpB'))))
          have hAg1 : AffNet N VA (ed, 0) env (dbSubstAff 0 .era ag) :=
            affNet_drop_unused (pre := []) (suf := env) hA' hag0
              (fun p hp hpA ↦ by
                simp only [List.nil_append, List.mem_cons] at hp
                rcases hp with rfl | hp'
                · exact hfB₀ (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpA))
                · exact henv_out p hp' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_union_right _ hpA))))
              (fun w hw ↦ affNet_subset_nodes hA' hw) (fun _ _ ↦ rfl) rfl (fun _ _ _ _ _ ↦ rfl)
          have hSet : insert f (insert ed (VB' ∪ VA)) = insert ed (insert f VB' ∪ VA) := by
            ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
          refine ⟨d, dbSubstAff 0 .era ag :: ds, hcnt_d, fun k ↦ ?_, ?_⟩
          · simp [hcnt_eq k, countBVarAff_dbSubstAff_ge ag .era 0 k (Nat.zero_le k), hag0]
          · rw [hSet]
            have hed_ne_f : ed ≠ f := fun h ↦ hfB₀ (by rw [h]; exact Finset.mem_insert_self _ _)
            exact AffNet.dead hed hked (by simp [hed_ne_f, hedB]) hedA
              (Finset.disjoint_insert_left.2
                ⟨fun h ↦ hfB₀ (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)), hdisj⟩)
              h1' hAg1
        · have hbd0 : countBVarAff 0 bd' = 0 := by omega
          have hag1 : countBVarAff 0 ag = 1 := by omega
          have henvB' : ∀ p ∈ (f, 2) :: env, p.1 ∉ VB' := by
            intro p hp hpB; simp only [List.mem_cons] at hp
            rcases hp with rfl | hp'
            · exact hfB₀ (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpB))
            · exact henv_out p hp' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_left _ hpB)))
          obtain ⟨ds₀, h0s, hcnt_eq, hpeel⟩ :=
            affNet_peel_zero_era hB' hm_fe hke he_in_B' hbd0 henvB'
          have hdead_w := AffNet.dead hed hked hedB hedA hdisj hpeel hA'
          have hcomm := affNet_wrapDeads_comm_head_inv hdead_w
          have hcnt_w : countBVarAff 0 (wrapDeads (.dead .era ag) ds₀) = 1 := by
            rw [countBVarAff_wrapDeads]
            have hsum0 : (ds₀.map (countBVarAff 0)).sum = 0 := by
              have h0m : ∀ x ∈ ds₀.map (countBVarAff 0), x = 0 := by
                intro x hx; obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hx; exact h0s d' hd'
              clear hcnt_eq hpeel hdead_w hcomm
              induction ds₀ with
              | nil => rfl
              | cons a tl ih =>
                simp only [List.map_cons, List.sum_cons]
                rw [h0m _ List.mem_cons_self, ih (fun y hy ↦ h0s y (List.mem_cons_of_mem _ hy))
                  (fun y hy ↦ h0m y (List.mem_cons_of_mem _ hy))]
            simp [hag1, hsum0]
          have habs_w := AffNet.abs hf₀ hkf₀ hme₀ hfB₀ hcnt_w hcomm
          have hfin := affNet_float_abs_deads_zero h0s habs_w henv_out
          refine ⟨ag, ds₀.map (dbSubstAff 0 .era), hag1, fun k ↦ ?_, hfin⟩
          simp only [countBVarAff_wrapDeads, countBVarAff_abs, countBVarAff_dead, countBVarAff_era]
          have hmap_eq : ((ds₀.map (dbSubstAff 0 .era)).map (countBVarAff k)).sum =
              (ds₀.map (countBVarAff (k + 1))).sum := by
            clear hcnt_eq hpeel hdead_w hcomm hcnt_w habs_w hfin
            induction ds₀ with
            | nil => rfl
            | cons d' tl ih =>
              simp only [List.map_cons, List.sum_cons,
                countBVarAff_dbSubstAff_ge d' .era 0 k (Nat.zero_le k),
                h0s d' List.mem_cons_self, zero_mul, add_zero]
              rw [ih (fun y hy ↦ h0s y (List.mem_cons_of_mem _ hy))]
          have hck := hcnt_eq (k + 1)
          simp only [countBVarAff_wrapDeads, countBVarAff_era] at hck
          rw [hmap_eq]; omega

private theorem affNet_abs_fanDecay_head {Var : Type u} {N : DeltaNet Var}
    {V VB : Finset ℕ} {entry : Port} {env : List Port} {body : AffTerm Var} {f e base : ℕ}
    (hf : f ∈ N.nodes) (hkf : N.kind f = .fan) (hmf : N.mate entry = (f, 0))
    (hfB : f ∉ VB) (hcnt : countBVarAff 0 body = 1)
    (hB : AffNet N VB (f, 1) ((f, 2) :: env) body)
    (hV : V = insert f VB)
    (he : e ∈ N.nodes) (hne : f ≠ e) (hke : N.kind e = .eraser) (hm_fe : N.mate (f, 1) = (e, 0))
    (hb0 : base ∉ N.nodes) (hb1 : base + 1 ∉ N.nodes)
    (hvs : ValidSpec N (fanDecaySpec f e base))
    (heV : e ∈ V) (he_in : entry.1 ∈ N.nodes) (he_out : entry.1 ∉ V)
    (henv_out : ∀ p ∈ env, p.1 ∉ V) :
    ∃ T' : AffTerm Var,
      (∀ k, countBVarAff k T' = countBVarAff k (.abs body)) ∧
      (LiveNoEra (.abs body) → LiveNoEra T' ∧ liveTerm T' = liveTerm (.abs body)) ∧
      AffNet (applySpec N (fanDecaySpec f e base) hvs)
        ((V \ {f, e}) ∪ {base, base + 1}) entry env T' := by
  subst hV
  let N' := applySpec N (fanDecaySpec f e base) hvs
  obtain ⟨hnodes, _, hkb0, hkb1, hkind, _, _, hm_other⟩ :=
    applySpec_fan_split_erasers (i_unw := 1) (i₀ := 0) (i₁ := 2) hvs hne (by omega)
      (by omega) hb0 hb1 rfl rfl rfl rfl rfl rfl
  have hadd_fresh : ∀ v ∈ ({base, base + 1} : Finset ℕ), v ∉ N.nodes := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have heB : e ∈ VB := (Finset.mem_insert.1 heV).resolve_left hne.symm
  have hnot_live : ¬ LiveNoEra (.abs body) := fun hl ↦
    not_liveNoEra_of_era_entry hB hm_fe hke heB (fun p hp hpB ↦ by
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact hfB hpB
      · exact henv_out p hp' (Finset.mem_insert_of_mem hpB)) hl
  obtain ⟨d, ds, hcnt_d, hcnt_eq, hpeel⟩ :=
    affNet_peel_abs_era hmf hm_fe hke (AffNet.abs hf hkf hmf hfB hcnt hB) heV henv_out
  have hlift := affNet_wrapDeads_lift (N' := N') (S_rem := {f, e}) (S_add := {base, base + 1})
    (head := .abs (.dead .era d)) (head' := .dead .era (dbSubstAff 0 .era d))
    hnodes hkind hadd_fresh hpeel henv_out (fun {W} hWsub hW ↦ by
      cases hW with
      | @abs _ _ _ f₀ VB₀ hf₀ hkf₀ hmf₀ hfB₀ _ hB₀ =>
        have hf0 : f₀ = f := (Prod.mk.inj (hmf₀.symm.trans hmf)).1; subst f₀
        cases hB₀ with
        | @dead _ _ _ _ ed VE₀ VD hed hked hedE hedD hdisj₀ hE₀ hD₀ =>
          cases hE₀ with
          | @era _ _ e₀ he₀ hke₀ hme₀ =>
            have he0 : e₀ = e := (Prod.mk.inj (hme₀.symm.trans hm_fe)).1; subst e₀
            have hed_ne_f : ed ≠ f := fun h ↦ hfB₀ (by rw [← h]; exact Finset.mem_insert_self ed _)
            have hed_ne_e : ed ≠ e :=
              fun h ↦ hedE (by rw [← h]; exact Finset.mem_singleton_self ed)
            have hfD : f ∉ VD :=
              fun h ↦ hfB₀ (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
            have heD : e ∉ VD := Finset.disjoint_left.1 hdisj₀ (Finset.mem_singleton_self e)
            have hb0_not_D : base ∉ VD := fun h ↦ hb0 (affNet_subset_nodes hD₀ h)
            have hb1_not_D : base + 1 ∉ VD := fun h ↦ hb1 (affNet_subset_nodes hD₀ h)
            have hed_ne_b0 : ed ≠ base := fun h ↦ hb0 (h ▸ hed)
            have hed_ne_b1 : ed ≠ base + 1 := fun h ↦ hb1 (h ▸ hed)
            have hsub_rem : ({f, e} : Finset ℕ) ⊆ insert f (insert ed ({e} ∪ VD)) := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with hx | hx
              · rw [hx]; exact Finset.mem_insert_self f _
              · rw [hx]
                exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_union_left _ (Finset.mem_singleton_self e)))
            have hSet0 : (insert f (insert ed ({e} ∪ VD)) \ {f, e}) ∪ {base, base + 1} =
                insert ed ({base} ∪ (VD ∪ {base + 1})) := by
              ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
                Finset.mem_singleton, not_or]
              constructor
              · rintro (⟨rfl | rfl | rfl | h1, h1', h2'⟩ | rfl | rfl)
                · exact absurd rfl h1'
                · exact Or.inl rfl
                · exact absurd rfl h2'
                · exact Or.inr (Or.inr (Or.inl h1))
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inr rfl))
              · rintro (rfl | rfl | (h1 | rfl))
                · exact Or.inl ⟨Or.inr (Or.inl rfl), hed_ne_f, hed_ne_e⟩
                · exact Or.inr (Or.inl rfl)
                · exact Or.inl ⟨Or.inr (Or.inr (Or.inr h1)), fun h ↦ hfD (h ▸ h1),
                    fun h ↦ heD (h ▸ h1)⟩
                · exact Or.inr (Or.inr rfl)
            have hout_fe : ∀ x : Port, x.1 ∈ N.nodes → x.1 ∉ ({f, e} : Finset ℕ) →
                (N.mate x).1 ∉ ({f, e} : Finset ℕ) → N'.mate x = N.mate x := fun x hxN hx hmx ↦
              (hm_other x hxN (fun h ↦ hx (by rw [h]; exact Finset.mem_insert_self f _))
                (fun h ↦ hx (by
                  rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self e)))).2.2
                (fun h ↦ hmx (by rw [h]; exact Finset.mem_insert_self f _))
                (fun h ↦ hmx (by
                  rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self e)))
            have hb0_in : base ∈ N'.nodes := by rw [hnodes]; simp
            have hb1_in : base + 1 ∈ N'.nodes := by rw [hnodes]; simp
            have hed_sdiff : ed ∈ N.nodes \ {f, e} :=
              Finset.mem_sdiff.2 ⟨hed, by simp [hed_ne_f, hed_ne_e]⟩
            have hed_in : ed ∈ N'.nodes := by rw [hnodes]; exact Finset.mem_union_left _ hed_sdiff
            have hm'_ent : N'.mate entry = (base, 0) :=
              (hm_other entry he_in
                (fun h ↦ he_out (by rw [h]; exact Finset.mem_insert_self f _))
                (fun h ↦ he_out (by rw [h]; exact heV))).1 hmf
            obtain ⟨q, hq, hmq⟩ := affNet_bvar_port hD₀ hcnt_d rfl
            have hq_in : q.1 ∈ N.nodes ∧ q.1 ≠ f ∧ q.1 ≠ e := by
              rcases hq with rfl | hqD
              · exact ⟨hed, hed_ne_f, hed_ne_e⟩
              · exact ⟨affNet_subset_nodes hD₀ hqD, fun h ↦ hfD (h ▸ hqD), fun h ↦ heD (h ▸ hqD)⟩
            have hm'_q : N'.mate q = (base + 1, 0) :=
              (hm_other q hq_in.1 hq_in.2.1 hq_in.2.2).2.1 hmq
            have harg : AffNet N' {base + 1} (if (ed, 0) = q then (ed, 0) else q) env .era := by
              split_ifs with hqe
              · rw [hqe]; exact AffNet.era hb1_in hkb1 hm'_q
              · exact AffNet.era hb1_in hkb1 hm'_q
            have hD' : AffNet N' (VD ∪ {base + 1}) (ed, 0) env (dbSubstAff 0 .era d) :=
              affNet_subst_var (env_pre := []) (e_old := (ed, 0)) (e_new := (ed, 0))
                (p_var := q) (p_bind := (f, 2)) hD₀ hcnt_d hmq harg
                (Finset.disjoint_singleton_right.2 hb1_not_D)
                (fun w hw ↦ by
                  rw [hnodes]; exact Finset.mem_union_left _ (Finset.mem_sdiff.2
                    ⟨affNet_subset_nodes hD₀ hw, by
                      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                      exact ⟨fun h ↦ hfD (h ▸ hw), fun h ↦ heD (h ▸ hw)⟩⟩))
                (fun w hw ↦ hkind w (Finset.mem_sdiff.2 ⟨affNet_subset_nodes hD₀ hw, by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨fun h ↦ hfD (h ▸ hw), fun h ↦ heD (h ▸ hw)⟩⟩))
                (fun hne_edq ↦ by
                  refine (hm_other (ed, 0) hed hed_ne_f hed_ne_e).2.2 ?_ ?_
                  · rcases affNet_top_mate hD₀ with h1 | h2
                    · exact fun h ↦ hfD (h ▸ h1)
                    · simp only [List.mem_cons] at h2
                      rcases h2 with h2 | h2
                      · exact False.elim (hne_edq (by
                          have := congrArg N.mate (h2.trans hmq.symm)
                          rwa [N.mate_involutive, N.mate_involutive] at this))
                      · exact fun h ↦ henv_out _ h2 (by rw [h]; exact Finset.mem_insert_self f _)
                  · rcases affNet_top_mate hD₀ with h1 | h2
                    · exact fun h ↦ heD (h ▸ h1)
                    · simp only [List.mem_cons] at h2
                      rcases h2 with h2 | h2
                      · rw [h2]; exact hne
                      · exact fun h ↦ henv_out _ h2 (by rw [h]; exact heV))
                (fun w hw j hj hne_ed hne_q ↦ by
                  have hwf : w ≠ f := fun h ↦ hfD (h ▸ hw)
                  have hwe : w ≠ e := fun h ↦ heD (h ▸ hw)
                  refine (hm_other (w, j) (affNet_subset_nodes hD₀ hw) hwf hwe).2.2 ?_ ?_
                  · rcases affNet_mate_mem hD₀ (p := (w, j)) hw hj with h1 | h2 | h3
                    · rw [h1]; exact hed_ne_f
                    · exact fun h ↦ hfD (h ▸ h2)
                    · simp only [List.mem_cons] at h3
                      rcases h3 with h3 | h3
                      · exact False.elim (hne_q (by
                          have := congrArg N.mate (h3.trans hmq.symm)
                          rwa [N.mate_involutive, N.mate_involutive] at this))
                      · exact fun h ↦ henv_out _ h3 (by rw [h]; exact Finset.mem_insert_self f _)
                  · rcases affNet_mate_mem hD₀ (p := (w, j)) hw hj with h1 | h2 | h3
                    · rw [h1]; exact hed_ne_e
                    · exact fun h ↦ heD (h ▸ h2)
                    · simp only [List.mem_cons] at h3
                      rcases h3 with h3 | h3
                      · rw [h3]; exact hne
                      · exact fun h ↦ henv_out _ h3 (by rw [h]; exact heV))
                hedD
                (fun p hp hpD ↦ by
                  simp only [List.nil_append, List.mem_cons] at hp
                  rcases hp with rfl | hp'
                  · exact hfD hpD
                  · exact henv_out p hp' (hWsub (Finset.mem_insert_of_mem
                      (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpD)))))
            refine ⟨fun x hxN hxW hmxW ↦
              hout_fe x hxN (fun h ↦ hxW (hsub_rem h)) (fun h ↦ hmxW (hsub_rem h)),
              hsub_rem, ?_⟩
            rw [hSet0]
            exact AffNet.dead hed_in (by rw [hkind ed hed_sdiff, hked])
              (by simp [hed_ne_b0]) (by simp [hedD, hed_ne_b1])
              (Finset.disjoint_singleton_left.2 (by simp [hb0_not_D]))
              (AffNet.era hb0_in hkb0 hm'_ent) hD')
  obtain ⟨_, _, _, _, htr⟩ := hlift
  refine ⟨wrapDeads (.dead .era (dbSubstAff 0 .era d)) ds, fun k ↦ ?_,
    fun hl ↦ False.elim (hnot_live hl), htr⟩
  rw [← hcnt_eq k]
  simp [countBVarAff_wrapDeads, countBVarAff_dbSubstAff_ge d .era 0 k (Nat.zero_le k), hcnt_d]

private theorem affNet_dead_fanDecay_head {Var : Type u} {N : DeltaNet Var}
    {V VB VA : Finset ℕ} {entry : Port} {env : List Port} {body arg : AffTerm Var}
    {f e base : ℕ}
    (he : e ∈ N.nodes) (hke : N.kind e = .eraser)
    (heB : e ∉ VB) (heA : e ∉ VA) (hdisj : Disjoint VB VA)
    (hB : AffNet N VB entry env body) (hA : AffNet N VA (e, 0) env arg)
    (hV : V = insert e (VB ∪ VA))
    (hf : f ∈ N.nodes) (hne : f ≠ e) (hkf : N.kind f = .fan) (hm_fe : N.mate (f, 1) = (e, 0))
    (hb0 : base ∉ N.nodes) (hb1 : base + 1 ∉ N.nodes)
    (hvs : ValidSpec N (fanDecaySpec f e base))
    (he_in : entry.1 ∈ N.nodes) (he_out : entry.1 ∉ V)
    (henv_out : ∀ p ∈ env, p.1 ∉ V) (henv_p2 : ∀ p ∈ env, p.2 = 2) :
    ∃ T' : AffTerm Var,
      (∀ k, countBVarAff k T' = countBVarAff k (.dead body arg)) ∧
      (LiveNoEra (.dead body arg) → LiveNoEra T' ∧ liveTerm T' = liveTerm (.dead body arg)) ∧
      AffNet (applySpec N (fanDecaySpec f e base) hvs)
        ((V \ {f, e}) ∪ {base, base + 1}) entry env T' := by
  subst hV
  let N' := applySpec N (fanDecaySpec f e base) hvs
  obtain ⟨hnodes, _, hkb0, hkb1, hkind, hmb0, hmb1, hm_other⟩ :=
    applySpec_fan_split_erasers (i_unw := 1) (i₀ := 0) (i₁ := 2) hvs hne (by omega)
      (by omega) hb0 hb1 rfl rfl rfl rfl rfl rfl
  have hadd_fresh : ∀ v ∈ ({base, base + 1} : Finset ℕ), v ∉ N.nodes := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have hmef : N.mate (e, 0) = (f, 1) := by rw [← hm_fe, N.mate_involutive]
  obtain ⟨head, ds, hne_dead, rfl⟩ := affNet_peel_deads hA
  obtain ⟨_, _, h0⟩ := affNet_wrapDeads_head hA
  have hhead_app : ∃ M R, head = .app M R := by
    cases h0 with
    | bvar hget hmf1 =>
      rw [hmef] at hmf1
      have h2 := henv_p2 _ (List.mem_of_getElem? hget)
      rw [← hmf1] at h2; simp at h2
    | fvar _ _ hmf1 => rw [hmef] at hmf1; simp at hmf1
    | era _ _ hmf1 => rw [hmef] at hmf1; simp at hmf1
    | app => exact ⟨_, _, rfl⟩
    | abs _ _ hmf1 => rw [hmef] at hmf1; simp at hmf1
    | dead => exact False.elim (hne_dead _ _ rfl)
  obtain ⟨M, R, rfl⟩ := hhead_app
  have hlift := affNet_dead_arg_deads_lift (N' := N') (S_rem := {f, e}) (S_add := {base, base + 1})
    (head := .app M R) (head' := .dead (.dead body M) R)
    hnodes hkind hadd_fresh he hke heB hB heA hdisj hA henv_out (fun {VA₀} hVA0_sub hA0 ↦ by
      cases hA0 with
      | @app _ _ _ _ f₀ VM₀ VR₀ hf₀ hkf₀ hmf₀ hfM₀ hfR₀ hdisjMR hM₀ hR₀ =>
        have hf0 : f₀ = f := (Prod.mk.inj (hmf₀.symm.trans hmef)).1; subst f₀
        have hfA : f ∈ VA := hVA0_sub (Finset.mem_insert_self f _)
        have hfB : f ∉ VB := Finset.disjoint_right.1 hdisj hfA
        have heM₀ : e ∉ VM₀ := fun h ↦
          heA (hVA0_sub (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))
        have heR₀ : e ∉ VR₀ := fun h ↦
          heA (hVA0_sub (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))
        have hdisjBM : Disjoint VB VM₀ := Finset.disjoint_of_subset_right
          (fun x hx ↦ hVA0_sub (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))) hdisj
        have hdisjBR : Disjoint VB VR₀ := Finset.disjoint_of_subset_right
          (fun x hx ↦ hVA0_sub (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx))) hdisj
        have hb0_not_B : base ∉ VB := fun h ↦ hb0 (affNet_subset_nodes hB h)
        have hb1_not_B : base + 1 ∉ VB := fun h ↦ hb1 (affNet_subset_nodes hB h)
        have hb0_not_M : base ∉ VM₀ := fun h ↦ hb0 (affNet_subset_nodes hM₀ h)
        have hb1_not_M : base + 1 ∉ VM₀ := fun h ↦ hb1 (affNet_subset_nodes hM₀ h)
        have hb0_not_R : base ∉ VR₀ := fun h ↦ hb0 (affNet_subset_nodes hR₀ h)
        have hb1_not_R : base + 1 ∉ VR₀ := fun h ↦ hb1 (affNet_subset_nodes hR₀ h)
        have hsub_rem : ({f, e} : Finset ℕ) ⊆ insert e (VB ∪ insert f (VM₀ ∪ VR₀)) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx | hx
          · rw [hx]
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_insert_self f _))
          · rw [hx]; exact Finset.mem_insert_self e _
        have hSet0 : (insert e (VB ∪ insert f (VM₀ ∪ VR₀)) \ {f, e}) ∪ {base, base + 1} =
            insert (base + 1) (insert base (VB ∪ VM₀) ∪ VR₀) := by
          ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
            Finset.mem_singleton, not_or]
          constructor
          · rintro (⟨rfl | h1 | (rfl | h2 | h3), h1', h2'⟩ | rfl | rfl)
            · exact absurd rfl h2'
            · exact Or.inr (Or.inl (Or.inr (Or.inl h1)))
            · exact absurd rfl h1'
            · exact Or.inr (Or.inl (Or.inr (Or.inr h2)))
            · exact Or.inr (Or.inr h3)
            · exact Or.inr (Or.inl (Or.inl rfl))
            · exact Or.inl rfl
          · rintro (rfl | (rfl | h1 | h2) | h3)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl ⟨Or.inr (Or.inl h1), fun h ↦ hfB (h ▸ h1), fun h ↦ heB (h ▸ h1)⟩
            · exact Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl h2))), fun h ↦ hfM₀ (h ▸ h2),
                fun h ↦ heM₀ (h ▸ h2)⟩
            · exact Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr h3))), fun h ↦ hfR₀ (h ▸ h3),
                fun h ↦ heR₀ (h ▸ h3)⟩
        have hout_fe : ∀ x : Port, x.1 ∈ N.nodes → x.1 ∉ ({f, e} : Finset ℕ) →
            (N.mate x).1 ∉ ({f, e} : Finset ℕ) → N'.mate x = N.mate x := fun x hxN hx hmx ↦
          (hm_other x hxN (fun h ↦ hx (by rw [h]; exact Finset.mem_insert_self f _))
            (fun h ↦ hx (by
              rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self e)))).2.2
            (fun h ↦ hmx (by rw [h]; exact Finset.mem_insert_self f _))
            (fun h ↦ hmx (by
              rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self e)))
        have hB' : AffNet N' VB entry env body :=
          affNet_reentry_out (V_act := {f, e}) (S_rem := {f, e}) (S_add := {base, base + 1}) hB
            (fun p hp hpB ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpB)))
            hnodes (Finset.Subset.refl _) hkind hout_fe
            (by rw [Finset.disjoint_right]; intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption)
            he_in (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h ↦ he_out (by
                  rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hfA)),
                fun h ↦ he_out (by rw [h]; exact Finset.mem_insert_self e _)⟩)
            (fun p hp hx ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with h1 | h1
              · exact henv_out p hp (by
                  rw [h1]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hfA))
              · exact henv_out p hp (by rw [h1]; exact Finset.mem_insert_self e _))
        have hmf0_ne_f2 : N.mate (f, 0) ≠ (f, 2) := by
          intro h; rcases affNet_top_mate hM₀ with h1 | h2
          · rw [h] at h1; exact hfM₀ h1
          · rw [h] at h2
            exact henv_out _ h2 (Finset.mem_insert_of_mem (Finset.mem_union_right _ hfA))
        have hmf2_ne_f0 : N.mate (f, 2) ≠ (f, 0) := by
          intro h; rcases affNet_top_mate hR₀ with h1 | h2
          · rw [h] at h1; exact hfR₀ h1
          · rw [h] at h2
            exact henv_out _ h2 (Finset.mem_insert_of_mem (Finset.mem_union_right _ hfA))
        have hM' : AffNet N' VM₀ (base, 0) env M := by
          refine affNet_reentry hM₀
            (fun p hp hpM ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _
              (hVA0_sub (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpM))))))
            (fun w hw ↦ by
              rw [hnodes]; exact Finset.mem_union_left _ (Finset.mem_sdiff.2
                ⟨affNet_subset_nodes hM₀ hw, by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨fun h ↦ hfM₀ (h ▸ hw), fun h ↦ heM₀ (h ▸ hw)⟩⟩))
            (fun w hw ↦ hkind w (Finset.mem_sdiff.2 ⟨affNet_subset_nodes hM₀ hw, by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h ↦ hfM₀ (h ▸ hw), fun h ↦ heM₀ (h ▸ hw)⟩⟩))
            (by rw [hmb0]; simp only [hmf0_ne_f2, ↓reduceIte])
            (fun w hw j hj hne0 ↦ by
              refine (hm_other (w, j) (affNet_subset_nodes hM₀ hw)
                (fun h ↦ hfM₀ (h ▸ hw)) (fun h ↦ heM₀ (h ▸ hw))).2.2 ?_ ?_
              · rcases affNet_mate_mem hM₀ (p := (w, j)) hw hj with h1 | h2 | h3
                · exact False.elim (hne0 (by rw [← h1, N.mate_involutive]))
                · exact fun h ↦ hfM₀ (h ▸ h2)
                · exact fun h ↦ henv_out _ h3 (by
                    rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hfA))
              · rcases affNet_mate_mem hM₀ (p := (w, j)) hw hj with h1 | h2 | h3
                · rw [h1]; exact hne
                · exact fun h ↦ heM₀ (h ▸ h2)
                · exact fun h ↦ henv_out _ h3 (by rw [h]; exact Finset.mem_insert_self e _))
        have hR' : AffNet N' VR₀ (base + 1, 0) env R := by
          refine affNet_reentry hR₀
            (fun p hp hpR ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _
              (hVA0_sub (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpR))))))
            (fun w hw ↦ by
              rw [hnodes]; exact Finset.mem_union_left _ (Finset.mem_sdiff.2
                ⟨affNet_subset_nodes hR₀ hw, by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨fun h ↦ hfR₀ (h ▸ hw), fun h ↦ heR₀ (h ▸ hw)⟩⟩))
            (fun w hw ↦ hkind w (Finset.mem_sdiff.2 ⟨affNet_subset_nodes hR₀ hw, by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h ↦ hfR₀ (h ▸ hw), fun h ↦ heR₀ (h ▸ hw)⟩⟩))
            (by rw [hmb1]; simp only [hmf2_ne_f0, ↓reduceIte])
            (fun w hw j hj hne2 ↦ by
              refine (hm_other (w, j) (affNet_subset_nodes hR₀ hw)
                (fun h ↦ hfR₀ (h ▸ hw)) (fun h ↦ heR₀ (h ▸ hw))).2.2 ?_ ?_
              · rcases affNet_mate_mem hR₀ (p := (w, j)) hw hj with h1 | h2 | h3
                · exact False.elim (hne2 (by rw [← h1, N.mate_involutive]))
                · exact fun h ↦ hfR₀ (h ▸ h2)
                · exact fun h ↦ henv_out _ h3 (by
                    rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hfA))
              · rcases affNet_mate_mem hR₀ (p := (w, j)) hw hj with h1 | h2 | h3
                · rw [h1]; exact hne
                · exact fun h ↦ heR₀ (h ▸ h2)
                · exact fun h ↦ henv_out _ h3 (by rw [h]; exact Finset.mem_insert_self e _))
        have hb0_in : base ∈ N'.nodes := by rw [hnodes]; simp
        have hb1_in : base + 1 ∈ N'.nodes := by rw [hnodes]; simp
        refine ⟨hsub_rem, fun x hxN hxW hmxW ↦
          hout_fe x hxN (fun h ↦ hxW (hsub_rem h)) (fun h ↦ hmxW (hsub_rem h)), ?_⟩
        rw [hSet0]
        exact AffNet.dead hb1_in hkb1 (by simp [hb1_not_B, hb1_not_M]) hb1_not_R
          (Finset.disjoint_insert_left.2 ⟨hb0_not_R,
            Finset.disjoint_union_left.2 ⟨hdisjBR, hdisjMR⟩⟩)
          (AffNet.dead hb0_in hkb0 hb0_not_B hb0_not_M hdisjBM hB' hM') hR')
  obtain ⟨_, _, _, _, htr⟩ := hlift
  refine ⟨wrapDeads (.dead (.dead body M) R) ds, fun k ↦ ?_, fun hl ↦ ?_, htr⟩
  · simp [countBVarAff_wrapDeads]; omega
  · exact ⟨(liveNoEra_wrapDeads _ ds).2 hl, liveTerm_wrapDeads _ ds⟩

/-- Preservation of `AffNet` under fan decay (`fanDecaySpec f e base`), keeping `liveTerm`
invariant when `LiveNoEra T`. -/
theorem affNet_of_fanDecay {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env : List Port} {T : AffTerm Var} {f e base : ℕ}
    (h : AffNet N V entry env T)
    (hf : f ∈ N.nodes) (he : e ∈ N.nodes) (hne : f ≠ e)
    (hkf : N.kind f = .fan) (hke : N.kind e = .eraser) (hm_fe : N.mate (f, 1) = (e, 0))
    (hb0 : base ∉ N.nodes) (hb1 : base + 1 ∉ N.nodes)
    (hvs : ValidSpec N (fanDecaySpec f e base))
    (hfV : f ∈ V) (heV : e ∈ V)
    (he_in : entry.1 ∈ N.nodes) (he_out : entry.1 ∉ V)
    (henv_out : ∀ p ∈ env, p.1 ∉ V) (henv_p2 : ∀ p ∈ env, p.2 = 2) :
    ∃ T' : AffTerm Var,
      (∀ k, countBVarAff k T' = countBVarAff k T) ∧
      (LiveNoEra T → LiveNoEra T' ∧ liveTerm T' = liveTerm T) ∧
      AffNet (applySpec N (fanDecaySpec f e base) hvs)
        ((V \ {f, e}) ∪ {base, base + 1}) entry env T' := by
  let N' := applySpec N (fanDecaySpec f e base) hvs
  obtain ⟨hnodes, _, _, _, hkind, _, _, hm_other⟩ :=
    applySpec_fan_split_erasers (i_unw := 1) (i₀ := 0) (i₁ := 2) hvs hne (by omega)
      (by omega) hb0 hb1 rfl rfl rfl rfl rfl rfl
  have hout_fe : ∀ x : Port, x.1 ∈ N.nodes → x.1 ∉ ({f, e} : Finset ℕ) →
      (N.mate x).1 ∉ ({f, e} : Finset ℕ) → N'.mate x = N.mate x := fun x hxN hx hmx ↦
    (hm_other x hxN (fun h ↦ hx (by rw [h]; exact Finset.mem_insert_self f _))
      (fun h ↦ hx (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self e)))).2.2
      (fun h ↦ hmx (by rw [h]; exact Finset.mem_insert_self f _))
      (fun h ↦ hmx (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self e)))
  have hdisj_add : ∀ W : Finset ℕ, W ⊆ N.nodes → Disjoint W ({base, base + 1} : Finset ℕ) := by
    intro W hW; rw [Finset.disjoint_right]; intro x hx hxW
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hb0 (hW hxW)
    · exact hb1 (hW hxW)
  induction h with
  | bvar => cases hfV
  | fvar _ hk => rw [Finset.mem_singleton.1 hfV, hk] at hkf; cases hkf
  | era _ hk => rw [Finset.mem_singleton.1 hfV, hk] at hkf; cases hkf
  | @abs entry env body v VB hv hk hm hvB hcnt hB ihB =>
    by_cases hfv : f = v
    · subst hfv
      exact affNet_abs_fanDecay_head hv hk hm hvB hcnt hB rfl he hne hke hm_fe hb0 hb1 hvs
        heV he_in he_out henv_out
    · have hev : e ≠ v := by intro h; subst h; rw [hk] at hke; cases hke
      have hfB : f ∈ VB := (Finset.mem_insert.1 hfV).resolve_left hfv
      have heB : e ∈ VB := (Finset.mem_insert.1 heV).resolve_left hev
      obtain ⟨bd', hcnt', hlive', hB'⟩ := ihB hfB heB hv hvB
        (fun p hp hpB ↦ by
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact hvB hpB
          · exact henv_out p hp' (Finset.mem_insert_of_mem hpB))
        (fun p hp ↦ by
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · rfl
          · exact henv_p2 p hp')
      have hv_sdiff : v ∈ N.nodes \ {f, e} :=
        Finset.mem_sdiff.2 ⟨hv, by simp [Ne.symm hfv, Ne.symm hev]⟩
      have hv_N' : v ∈ N'.nodes := by rw [hnodes]; exact Finset.mem_union_left _ hv_sdiff
      have hv_not_add : v ∉ ({base, base + 1} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ hb0 (h ▸ hv), fun h ↦ hb1 (h ▸ hv)⟩
      refine ⟨.abs bd', fun k ↦ hcnt' (k + 1),
        fun hl ↦ ⟨(hlive' hl).1, by simp [(hlive' hl).2]⟩, ?_⟩
      rw [insert_sdiff_union_of_not_mem hfv hev hv_not_add]
      exact AffNet.abs hv_N' (by rw [hkind v hv_sdiff, hk])
        ((hout_fe entry he_in
          (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h ↦ he_out (h ▸ hfV), fun h ↦ he_out (h ▸ heV)⟩)
          (by rw [hm]; simp [Ne.symm hfv, Ne.symm hev])).trans hm)
        (Finset.notMem_union.2 ⟨fun h ↦ hvB (Finset.mem_sdiff.1 h).1, hv_not_add⟩)
        (by rw [hcnt' 0, hcnt]) hB'
  | @app entry env M Nterm v VM VN hvn hk hm hvM hvN hdisj hM hN ihM ihN =>
    have hfv : f ≠ v := by
      intro h; subst h
      have h1 : N.mate (f, 1) = entry := by rw [← hm, N.mate_involutive]
      rw [hm_fe] at h1
      exact he_out (by rw [← congrArg Prod.fst h1]; exact heV)
    have hev : e ≠ v := by intro h; subst h; rw [hk] at hke; cases hke
    have hfU : f ∈ VM ∨ f ∈ VN := Finset.mem_union.1 ((Finset.mem_insert.1 hfV).resolve_left hfv)
    rcases hfU with hfM | hfN
    · have heM : e ∈ VM := by
        rcases affNet_mate_mem hM (p := (f, 1)) hfM (by simp [hkf]) with
          h1 | h2 | h3
        · rw [hm_fe] at h1; exact absurd (Prod.mk.inj h1).1 hev
        · rwa [hm_fe] at h2
        · rw [hm_fe] at h3; exact absurd heV (henv_out _ h3)
      obtain ⟨M', hcnt', hlive', hM'⟩ := ihM hfM heM hvn hvM
        (fun p hp hpM ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpM)))
        henv_p2
      have hv_sdiff : v ∈ N.nodes \ {f, e} :=
        Finset.mem_sdiff.2 ⟨hvn, by simp [Ne.symm hfv, Ne.symm hev]⟩
      have hv_N' : v ∈ N'.nodes := by rw [hnodes]; exact Finset.mem_union_left _ hv_sdiff
      have hv_not_add : v ∉ ({base, base + 1} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ hb0 (h ▸ hvn), fun h ↦ hb1 (h ▸ hvn)⟩
      have hN' : AffNet N' VN (v, 2) env Nterm :=
        affNet_reentry_out (V_act := {f, e}) (S_rem := {f, e}) (S_add := {base, base + 1}) hN
          (fun p hp hpN ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpN)))
          hnodes (Finset.Subset.refl _) hkind hout_fe
          (by rw [Finset.disjoint_right]; intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Finset.disjoint_left.1 hdisj hfM
              · exact Finset.disjoint_left.1 hdisj heM)
          hvn (by simp [Ne.symm hfv, Ne.symm hev])
          (fun p hp hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with h1 | h1
            · exact henv_out p hp (h1 ▸ hfV)
            · exact henv_out p hp (h1 ▸ heV))
      refine ⟨.app M' Nterm, fun k ↦ by simp [hcnt' k],
        fun hl ↦ ⟨⟨(hlive' hl.1).1, hl.2⟩, by simp [(hlive' hl.1).2]⟩, ?_⟩
      rw [insert_union_left_sdiff_union hfv hev hfM heM hdisj]
      exact AffNet.app hv_N' (by rw [hkind v hv_sdiff, hk])
        ((hout_fe entry he_in
          (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h ↦ he_out (h ▸ hfV), fun h ↦ he_out (h ▸ heV)⟩)
          (by rw [hm]; simp [Ne.symm hfv, Ne.symm hev])).trans hm)
        (Finset.notMem_union.2 ⟨fun h ↦ hvM (Finset.mem_sdiff.1 h).1, hv_not_add⟩) hvN
        (Finset.disjoint_union_left.2 ⟨Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj,
          (hdisj_add VN (affNet_subset_nodes hN)).symm⟩) hM' hN'
    · have heN : e ∈ VN := by
        rcases affNet_mate_mem hN (p := (f, 1)) hfN (by simp [hkf]) with
          h1 | h2 | h3
        · rw [hm_fe] at h1; simp at h1
        · rwa [hm_fe] at h2
        · rw [hm_fe] at h3; exact absurd heV (henv_out _ h3)
      obtain ⟨Nterm', hcnt', hlive', hN'⟩ := ihN hfN heN hvn hvN
        (fun p hp hpN ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpN)))
        henv_p2
      have hv_sdiff : v ∈ N.nodes \ {f, e} :=
        Finset.mem_sdiff.2 ⟨hvn, by simp [Ne.symm hfv, Ne.symm hev]⟩
      have hv_N' : v ∈ N'.nodes := by rw [hnodes]; exact Finset.mem_union_left _ hv_sdiff
      have hv_not_add : v ∉ ({base, base + 1} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ hb0 (h ▸ hvn), fun h ↦ hb1 (h ▸ hvn)⟩
      have hM' : AffNet N' VM (v, 0) env M :=
        affNet_reentry_out (V_act := {f, e}) (S_rem := {f, e}) (S_add := {base, base + 1}) hM
          (fun p hp hpM ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpM)))
          hnodes (Finset.Subset.refl _) hkind hout_fe
          (by rw [Finset.disjoint_right]; intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Finset.disjoint_right.1 hdisj hfN
              · exact Finset.disjoint_right.1 hdisj heN)
          hvn (by simp [Ne.symm hfv, Ne.symm hev])
          (fun p hp hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with h1 | h1
            · exact henv_out p hp (h1 ▸ hfV)
            · exact henv_out p hp (h1 ▸ heV))
      refine ⟨.app M Nterm', fun k ↦ by simp [hcnt' k],
        fun hl ↦ ⟨⟨hl.1, (hlive' hl.2).1⟩, by simp [(hlive' hl.2).2]⟩, ?_⟩
      rw [insert_union_right_sdiff_union hfv hev hfN heN hdisj]
      exact AffNet.app hv_N' (by rw [hkind v hv_sdiff, hk])
        ((hout_fe entry he_in
          (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h ↦ he_out (h ▸ hfV), fun h ↦ he_out (h ▸ heV)⟩)
          (by rw [hm]; simp [Ne.symm hfv, Ne.symm hev])).trans hm)
        hvM (Finset.notMem_union.2 ⟨fun h ↦ hvN (Finset.mem_sdiff.1 h).1, hv_not_add⟩)
        (Finset.disjoint_union_right.2 ⟨Finset.disjoint_of_subset_right Finset.sdiff_subset hdisj,
          hdisj_add VM (affNet_subset_nodes hM)⟩) hM' hN'
  | @dead entry env body arg ed VB VA hed hk hedB hedA hdisj hB hA ihB ihA =>
    have hfe : f ≠ ed := by intro h; subst h; rw [hk] at hkf; cases hkf
    by_cases hee : e = ed
    · subst hee
      exact affNet_dead_fanDecay_head hed hk hedB hedA hdisj hB hA rfl hf hne hkf hm_fe hb0 hb1
        hvs he_in he_out henv_out henv_p2
    · have hfU : f ∈ VB ∨ f ∈ VA := Finset.mem_union.1 ((Finset.mem_insert.1 hfV).resolve_left hfe)
      rcases hfU with hfB | hfA
      · have heB : e ∈ VB := by
          rcases affNet_mate_mem hB (p := (f, 1)) hfB (by simp [hkf]) with
            h1 | h2 | h3
          · rw [hm_fe] at h1
            exact absurd (by rw [← congrArg Prod.fst h1]; exact heV) he_out
          · rwa [hm_fe] at h2
          · rw [hm_fe] at h3; exact absurd heV (henv_out _ h3)
        obtain ⟨bd', hcnt', hlive', hB'⟩ := ihB hfB heB he_in
          (fun h ↦ he_out (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))
          (fun p hp hpB ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpB)))
          henv_p2
        have hed_sdiff : ed ∈ N.nodes \ {f, e} :=
          Finset.mem_sdiff.2 ⟨hed, by simp [Ne.symm hfe, Ne.symm hee]⟩
        have hed_N' : ed ∈ N'.nodes := by rw [hnodes]; exact Finset.mem_union_left _ hed_sdiff
        have hed_not_add : ed ∉ ({base, base + 1} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ hb0 (h ▸ hed), fun h ↦ hb1 (h ▸ hed)⟩
        have hA' : AffNet N' VA (ed, 0) env arg :=
          affNet_reentry_out (V_act := {f, e}) (S_rem := {f, e}) (S_add := {base, base + 1}) hA
            (fun p hp hpA ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpA)))
            hnodes (Finset.Subset.refl _) hkind hout_fe
            (by rw [Finset.disjoint_right]; intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact Finset.disjoint_left.1 hdisj hfB
                · exact Finset.disjoint_left.1 hdisj heB)
            hed (by simp [Ne.symm hfe, Ne.symm hee])
            (fun p hp hx ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with h1 | h1
              · exact henv_out p hp (h1 ▸ hfV)
              · exact henv_out p hp (h1 ▸ heV))
        refine ⟨.dead bd' arg, fun k ↦ by simp [hcnt' k], hlive', ?_⟩
        rw [insert_union_left_sdiff_union hfe hee hfB heB hdisj]
        exact AffNet.dead hed_N' (by rw [hkind ed hed_sdiff, hk])
          (Finset.notMem_union.2 ⟨fun h ↦ hedB (Finset.mem_sdiff.1 h).1, hed_not_add⟩) hedA
          (Finset.disjoint_union_left.2 ⟨Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj,
            (hdisj_add VA (affNet_subset_nodes hA)).symm⟩) hB' hA'
      · have heA : e ∈ VA := by
          rcases affNet_mate_mem hA (p := (f, 1)) hfA (by simp [hkf]) with
            h1 | h2 | h3
          · rw [hm_fe] at h1; exact absurd (Prod.mk.inj h1).1 hee
          · rwa [hm_fe] at h2
          · rw [hm_fe] at h3; exact absurd heV (henv_out _ h3)
        obtain ⟨arg', hcnt', _, hA'⟩ := ihA hfA heA hed hedA
          (fun p hp hpA ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpA)))
          henv_p2
        have hed_sdiff : ed ∈ N.nodes \ {f, e} :=
          Finset.mem_sdiff.2 ⟨hed, by simp [Ne.symm hfe, Ne.symm hee]⟩
        have hed_N' : ed ∈ N'.nodes := by rw [hnodes]; exact Finset.mem_union_left _ hed_sdiff
        have hed_not_add : ed ∉ ({base, base + 1} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ hb0 (h ▸ hed), fun h ↦ hb1 (h ▸ hed)⟩
        have hB' : AffNet N' VB entry env body :=
          affNet_reentry_out (V_act := {f, e}) (S_rem := {f, e}) (S_add := {base, base + 1}) hB
            (fun p hp hpB ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpB)))
            hnodes (Finset.Subset.refl _) hkind hout_fe
            (by rw [Finset.disjoint_right]; intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact Finset.disjoint_right.1 hdisj hfA
                · exact Finset.disjoint_right.1 hdisj heA)
            he_in (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h ↦ he_out (h ▸ hfV), fun h ↦ he_out (h ▸ heV)⟩)
            (fun p hp hx ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with h1 | h1
              · exact henv_out p hp (h1 ▸ hfV)
              · exact henv_out p hp (h1 ▸ heV))
        refine ⟨.dead body arg', fun k ↦ by simp [hcnt' k], fun hl ↦ ⟨hl, rfl⟩, ?_⟩
        rw [insert_union_right_sdiff_union hfe hee hfA heA hdisj]
        exact AffNet.dead hed_N' (by rw [hkind ed hed_sdiff, hk]) hedB
          (Finset.notMem_union.2 ⟨fun h ↦ hedA (Finset.mem_sdiff.1 h).1, hed_not_add⟩)
          (Finset.disjoint_union_right.2 ⟨Finset.disjoint_of_subset_right Finset.sdiff_subset hdisj,
            hdisj_add VB (affNet_subset_nodes hB)⟩) hB' hA'

/-! ### Unified Five-Rule Preservation Theorem on `AffRootedNet` -/

/-- Every single $\Delta A$-step preserves `AffRootedNet` and `LiveNoEra`: `fanAnn` advances
`liveTerm` by at most one `DirectBeta` step, while all four pure-canonicalization rules preserve
`liveTerm` verbatim. -/
theorem affRootedNet_of_deltaAStepWith {Var : Type u} {rk : DeltaARuleKind}
    {N N' : DeltaNet Var} {T : AffTerm Var}
    (h : AffRootedNet N T) (hlive : LiveNoEra T) (hstep : DeltaAStepWith rk N N') :
    ∃ T' : AffTerm Var,
      AffRootedNet N' T' ∧ LiveNoEra T' ∧
      ((rk = .fanAnn ∧ DirectBeta (liveTerm T) (liveTerm T')) ∨ liveTerm T' = liveTerm T) := by
  obtain ⟨r, V, hr, hkr, hrV, hnodes, hloops, hnet⟩ := h
  obtain ⟨_, hbody⟩ := hstep
  have memV_of_ne_root : ∀ x ∈ N.nodes, N.kind x ≠ .root → x ∈ V := fun x hx hkx ↦ by
    rw [hnodes] at hx
    rcases Finset.mem_insert.1 hx with rfl | hV
    · exact False.elim (hkx hkr)
    · exact hV
  cases rk with
  | fanAnn =>
    obtain ⟨a, b, hap, hka, hkb, rfl⟩ := hbody
    have haV := memV_of_ne_root a hap.1 (by simp [hka])
    have hbV := memV_of_ne_root b hap.2.1 (by simp [hkb])
    have hvs := validSpec_annSpec (n := 2) hap (by simp [hka]) (by simp [hkb])
    obtain ⟨T', _, hlive', hnodes', hloops', hkind', _, hnet'⟩ :=
      affNet_of_annSpec_activePair hnet hap hka hkb hvs haV hbV hr hrV (by simp) (by simp)
    obtain ⟨hl', hdb_or_eq⟩ := hlive' hlive
    have hra : a ≠ r := fun h ↦ hrV (h ▸ haV)
    have hrb : b ≠ r := fun h ↦ hrV (h ▸ hbV)
    have hr' : r ∈ (applySpec N (annSpec a b 2) hvs).nodes := by
      rw [hnodes']; exact Finset.mem_sdiff.2 ⟨hr, by simp [Ne.symm hra, Ne.symm hrb]⟩
    refine ⟨T', ⟨r, V \ {a, b}, hr', by rw [hkind' r hr', hkr],
      fun h ↦ hrV (Finset.mem_sdiff.1 h).1, ?_, hloops'.trans hloops, hnet'⟩, hl', ?_⟩
    · have hSet := insert_sdiff_union_of_not_mem (W := V) (S := ∅) hra hrb (Finset.notMem_empty _)
      simp only [Finset.union_empty] at hSet; rw [hnodes', hnodes, hSet]
    · rcases hdb_or_eq with hdb | heq
      · exact Or.inl ⟨rfl, hdb⟩
      · exact Or.inr heq
  | fanEra =>
    obtain ⟨f, e, base, hap, hkf, hke, hfresh, rfl⟩ := hbody
    have hfV := memV_of_ne_root f hap.1 (by simp [hkf])
    have heV := memV_of_ne_root e hap.2.1 (by simp [hke])
    have hb0 : base ∉ N.nodes := by simpa using hfresh 0 (by omega)
    have hb1 : base + 1 ∉ N.nodes := hfresh 1 (by omega)
    have hvs := validSpec_bipartiteCommSpec (n₁ := 2) (n₂ := 0) (base := base)
      (kB := fun _ ↦ .eraser) (kA := fun _ ↦ .fan) hap (by simpa using hfresh)
      (by simp [hkf]) (by simp [hke])
      (fun _ _ ↦ rfl) (fun _ h ↦ by omega)
    let sp := bipartiteCommSpec (Var := Var) f e base 2 0 (fun _ ↦ .eraser) (fun _ ↦ .fan)
    have hadd_eq : sp.addedNodes = [(base, .eraser), (base + 1, .eraser)] := by
      simp [sp, List.range_succ]
    have hbmap_eq : sp.boundaryMap = [((f, 1), (base, 0)), ((f, 2), (base + 1, 0))] := by
      simp [sp, List.range_succ]
    have hint_eq : sp.internalWires = [] := by simp [sp]
    obtain ⟨hnodes', hloops', _, _, hkind', _, _, _⟩ :=
      applySpec_fan_split_erasers (i_unw := 0) (i₀ := 1) (i₁ := 2) hvs hap.2.2.1 (by omega)
        (by omega) hb0 hb1 rfl rfl rfl hadd_eq hbmap_eq hint_eq
    obtain ⟨T', _, hlive', hnet'⟩ :=
      affNet_of_fanEra hnet hap hkf hke hb0 hb1 hvs hfV heV hr hrV (by simp) (by simp)
    obtain ⟨hl', hlt'⟩ := hlive' hlive
    have hrf : f ≠ r := fun h ↦ hrV (h ▸ hfV)
    have hre : e ≠ r := fun h ↦ hrV (h ▸ heV)
    have hr_not_add : r ∉ ({base, base + 1} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hb0 (h ▸ hr), fun h ↦ hb1 (h ▸ hr)⟩
    have hr_sdiff : r ∈ N.nodes \ {f, e} :=
      Finset.mem_sdiff.2 ⟨hr, by simp [Ne.symm hrf, Ne.symm hre]⟩
    have hr' : r ∈ (applySpec N sp hvs).nodes := by
      rw [hnodes']; exact Finset.mem_union_left _ hr_sdiff
    refine ⟨T', ⟨r, (V \ {f, e}) ∪ {base, base + 1}, hr', by rw [hkind' r hr_sdiff, hkr],
      Finset.notMem_union.2 ⟨fun h ↦ hrV (Finset.mem_sdiff.1 h).1, hr_not_add⟩, ?_,
      hloops'.trans hloops, hnet'⟩, hl', Or.inr hlt'⟩
    rw [hnodes', hnodes, insert_sdiff_union_of_not_mem hrf hre hr_not_add]
  | eraAnn =>
    obtain ⟨a, b, hap, hka, hkb, rfl⟩ := hbody
    have haV := memV_of_ne_root a hap.1 (by simp [hka])
    have hbV := memV_of_ne_root b hap.2.1 (by simp [hkb])
    have hvs := validSpec_annSpec (n := 0) hap (by simp [hka]) (by simp [hkb])
    obtain ⟨hnodes', hloops', hkind', hmate'⟩ :=
      applySpec_unwire_only hvs rfl rfl (by simp) rfl rfl rfl
    obtain ⟨T', _, hlive', hlt', hnet'⟩ := affNet_of_unwire_leaf hnet hvs hap.2.2.1 hap.2.2.2.2.2
      (Or.inl hka) (Or.inl hkb) hnodes' hkind' hmate' haV hbV hr hrV (by simp) (by simp)
    have hra : a ≠ r := fun h ↦ hrV (h ▸ haV)
    have hrb : b ≠ r := fun h ↦ hrV (h ▸ hbV)
    have hr' : r ∈ (applySpec N (annSpec a b 0) hvs).nodes := by
      rw [hnodes']; exact Finset.mem_sdiff.2 ⟨hr, by simp [Ne.symm hra, Ne.symm hrb]⟩
    refine ⟨T', ⟨r, V \ {a, b}, hr', by rw [hkind' r, hkr],
      fun h ↦ hrV (Finset.mem_sdiff.1 h).1, ?_, hloops'.trans hloops, hnet'⟩, hlive' hlive,
      Or.inr hlt'⟩
    have hSet := insert_sdiff_union_of_not_mem (W := V) (S := ∅) hra hrb (Finset.notMem_empty _)
    simp only [Finset.union_empty] at hSet; rw [hnodes', hnodes, hSet]
  | fanDecay =>
    obtain ⟨f, e, base, hf, he, hne, hkf, hke, hm_fe, hb0, hb1, rfl⟩ := hbody
    have hfV := memV_of_ne_root f hf (by simp [hkf])
    have heV := memV_of_ne_root e he (by simp [hke])
    have hvs := validSpec_fanDecaySpec hf he hne hkf hke hm_fe hb0 hb1
    obtain ⟨hnodes', hloops', _, _, hkind', _, _, _⟩ :=
      applySpec_fan_split_erasers (i_unw := 1) (i₀ := 0) (i₁ := 2) hvs hne (by omega)
        (by omega) hb0 hb1 rfl rfl rfl rfl rfl rfl
    obtain ⟨T', _, hlive', hnet'⟩ :=
      affNet_of_fanDecay hnet hf he hne hkf hke hm_fe hb0 hb1 hvs hfV heV hr hrV (by simp) (by simp)
    obtain ⟨hl', hlt'⟩ := hlive' hlive
    have hrf : f ≠ r := fun h ↦ hrV (h ▸ hfV)
    have hre : e ≠ r := fun h ↦ hrV (h ▸ heV)
    have hr_not_add : r ∉ ({base, base + 1} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hb0 (h ▸ hr), fun h ↦ hb1 (h ▸ hr)⟩
    have hr_sdiff : r ∈ N.nodes \ {f, e} :=
      Finset.mem_sdiff.2 ⟨hr, by simp [Ne.symm hrf, Ne.symm hre]⟩
    have hr' : r ∈ (applySpec N (fanDecaySpec f e base) hvs).nodes := by
      rw [hnodes']; exact Finset.mem_union_left _ hr_sdiff
    refine ⟨T', ⟨r, (V \ {f, e}) ∪ {base, base + 1}, hr', by rw [hkind' r hr_sdiff, hkr],
      Finset.notMem_union.2 ⟨fun h ↦ hrV (Finset.mem_sdiff.1 h).1, hr_not_add⟩, ?_,
      hloops'.trans hloops, hnet'⟩, hl', Or.inr hlt'⟩
    rw [hnodes', hnodes, insert_sdiff_union_of_not_mem hrf hre hr_not_add]
  | fvarEra =>
    obtain ⟨fv, e, x, hfv, he, hne, hkfv, hke, hm_fve, rfl⟩ := hbody
    have hfvV := memV_of_ne_root fv hfv (by simp [hkfv])
    have heV := memV_of_ne_root e he (by simp [hke])
    have hvs := validSpec_fvarEraSpec hfv he hne hkfv hke hm_fve
    obtain ⟨hnodes', hloops', hkind', hmate'⟩ :=
      applySpec_unwire_only hvs rfl rfl rfl rfl rfl rfl
    obtain ⟨T', _, hlive', hlt', hnet'⟩ := affNet_of_unwire_leaf hnet hvs hne hm_fve
      (Or.inr ⟨x, hkfv⟩) (Or.inl hke) hnodes' hkind' hmate' hfvV heV hr hrV (by simp) (by simp)
    have hrfv : fv ≠ r := fun h ↦ hrV (h ▸ hfvV)
    have hre : e ≠ r := fun h ↦ hrV (h ▸ heV)
    have hr' : r ∈ (applySpec N (fvarEraSpec fv e) hvs).nodes := by
      rw [hnodes']; exact Finset.mem_sdiff.2 ⟨hr, by simp [Ne.symm hrfv, Ne.symm hre]⟩
    refine ⟨T', ⟨r, V \ {fv, e}, hr', by rw [hkind' r, hkr],
      fun h ↦ hrV (Finset.mem_sdiff.1 h).1, ?_, hloops'.trans hloops, hnet'⟩, hlive' hlive,
      Or.inr hlt'⟩
    have hSet := insert_sdiff_union_of_not_mem (W := V) (S := ∅) hrfv hre (Finset.notMem_empty _)
    simp only [Finset.union_empty] at hSet; rw [hnodes', hnodes, hSet]

end Papers.arxiv_2505_20314

end
