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

public import Papers.arxiv_2505_20314.AffineStep

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# $\Delta A$-Nets: Preservation Under Erasure Rules (`eraAnn`, `fvarEra`, `fanEra`)

This module proves structural `AffNet` preservation under the three erasure rules of $\Delta A$-Nets
(Figure 5 of Salvadori): eraser–eraser annihilation (`eraAnn`), free-variable erasure (`fvarEra`),
and fan–eraser erasure (`fanEra`).

## Main results

- `insert_sdiff_union_of_not_mem`, `insert_union_left_sdiff_union`,
  `insert_union_right_sdiff_union`: finite-set rewrite lemmas for replacing `{a, b}` by `S`.
- `not_liveNoEra_of_era_entry`: an `AffNet` whose entry directly meets an internal eraser cannot
  satisfy `LiveNoEra`.
- `affNet_of_unwire_leaf`: unified `AffNet` preservation under `eraAnn` and `fvarEra`.
- `affNet_of_fanEra`: `AffNet` preservation under `fanEra` (both live-dead `abs` and dead `app`
  orientations).
-/

public section

namespace Papers.arxiv_2505_20314

open Cslib
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

universe u

/-! ### Set-Algebra Helpers for Replacing `{a, b}` by `S` Inside Trees -/

/-- Commute inserting an untouched node `v` with replacing `{a, b}` by `S`. -/
theorem insert_sdiff_union_of_not_mem {v a b : ℕ} {W S : Finset ℕ}
    (hav : a ≠ v) (hbv : b ≠ v) (hvS : v ∉ S) :
    (insert v W \ {a, b}) ∪ S = insert v ((W \ {a, b}) ∪ S) := by
  ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
    not_or]
  constructor
  · rintro (⟨rfl | h1, hna, hnb⟩ | hs)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨h1, hna, hnb⟩)
    · exact Or.inr (Or.inr hs)
  · rintro (rfl | ⟨h1, hna, hnb⟩ | hs)
    · exact Or.inl ⟨Or.inl rfl, Ne.symm hav, Ne.symm hbv⟩
    · exact Or.inl ⟨Or.inr h1, hna, hnb⟩
    · exact Or.inr hs

/-- Push replacing `{a, b} ⊆ W₁` by `S` into the left component of `insert v (W₁ ∪ W₂)`. -/
theorem insert_union_left_sdiff_union {v a b : ℕ} {W₁ W₂ S : Finset ℕ}
    (hav : a ≠ v) (hbv : b ≠ v) (ha : a ∈ W₁) (hb : b ∈ W₁) (hdisj : Disjoint W₁ W₂) :
    (insert v (W₁ ∪ W₂) \ {a, b}) ∪ S = insert v (((W₁ \ {a, b}) ∪ S) ∪ W₂) := by
  ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
    not_or]
  constructor
  · rintro (⟨rfl | h1 | h2, hna, hnb⟩ | hs)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Or.inl ⟨h1, hna, hnb⟩))
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl (Or.inr hs))
  · rintro (rfl | (⟨h1, hna, hnb⟩ | hs) | h2)
    · exact Or.inl ⟨Or.inl rfl, Ne.symm hav, Ne.symm hbv⟩
    · exact Or.inl ⟨Or.inr (Or.inl h1), hna, hnb⟩
    · exact Or.inr hs
    · exact Or.inl ⟨Or.inr (Or.inr h2), fun h ↦ Finset.disjoint_left.1 hdisj (h ▸ ha) h2,
        fun h ↦ Finset.disjoint_left.1 hdisj (h ▸ hb) h2⟩

/-- Push replacing `{a, b} ⊆ W₂` by `S` into the right component of `insert v (W₁ ∪ W₂)`. -/
theorem insert_union_right_sdiff_union {v a b : ℕ} {W₁ W₂ S : Finset ℕ}
    (hav : a ≠ v) (hbv : b ≠ v) (ha : a ∈ W₂) (hb : b ∈ W₂) (hdisj : Disjoint W₁ W₂) :
    (insert v (W₁ ∪ W₂) \ {a, b}) ∪ S = insert v (W₁ ∪ ((W₂ \ {a, b}) ∪ S)) := by
  ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
    not_or]
  constructor
  · rintro (⟨rfl | h1 | h2, hna, hnb⟩ | hs)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h2, hna, hnb⟩))
    · exact Or.inr (Or.inr (Or.inr hs))
  · rintro (rfl | h1 | (⟨h2, hna, hnb⟩ | hs))
    · exact Or.inl ⟨Or.inl rfl, Ne.symm hav, Ne.symm hbv⟩
    · exact Or.inl ⟨Or.inr (Or.inl h1), fun h ↦ Finset.disjoint_left.1 hdisj h1 (h ▸ ha),
        fun h ↦ Finset.disjoint_left.1 hdisj h1 (h ▸ hb)⟩
    · exact Or.inl ⟨Or.inr (Or.inr h2), hna, hnb⟩
    · exact Or.inr hs

/-- If the entry port of an `AffNet` meets an internal eraser `e ∈ V`, then `T` is not
`LiveNoEra`. -/
theorem not_liveNoEra_of_era_entry {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env : List Port} {T : AffTerm Var} {e : ℕ}
    (h : AffNet N V entry env T) (hm : N.mate entry = (e, 0))
    (hke : N.kind e = .eraser) (heV : e ∈ V) (henv_out : ∀ p ∈ env, p.1 ∉ V) :
    ¬ LiveNoEra T := by
  induction h with
  | bvar hget hme =>
    rw [hm] at hme; exact False.elim (henv_out _ (hme ▸ List.mem_of_getElem? hget) heV)
  | fvar _ hkf hme =>
    rw [hm] at hme; have := (Prod.mk.inj hme).1; subst this; rw [hkf] at hke; cases hke
  | era => exact fun hl ↦ hl
  | app _ _ hme => rw [hm] at hme; simp at hme
  | abs _ hkf hme =>
    rw [hm] at hme; have := (Prod.mk.inj hme).1; subst this; rw [hkf] at hke; cases hke
  | @dead _ _ _ _ _ VB _ _ _ _ _ _ hB _ ihB _ =>
    have heB : e ∈ VB := by
      rcases affNet_top_mate hB with h1 | h2
      · rwa [hm] at h1
      · rw [hm] at h2; exact False.elim (henv_out _ h2 heV)
    exact ihB hm heB
      (fun p hp hpB ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpB)))

/-! ### Rules 2 & 3: Unified `eraAnn` and `fvarEra` Preservation -/

private theorem affNet_dead_unwire_head {Var : Type u} {N : DeltaNet Var}
    {sp : LocalSpec Var} {V VB VA : Finset ℕ} {entry : Port} {env : List Port}
    {body arg : AffTerm Var} {ed c a b : ℕ}
    (hed : ed ∈ N.nodes) (hke : N.kind ed = .eraser)
    (hedB : ed ∉ VB) (hedA : ed ∉ VA) (hdisj : Disjoint VB VA)
    (hB : AffNet N VB entry env body) (hA : AffNet N VA (ed, 0) env arg)
    (hV : V = insert ed (VB ∪ VA)) (hpair : ({a, b} : Finset ℕ) = {ed, c})
    (hvs : ValidSpec N sp)
    (hnodes : (applySpec N sp hvs).nodes = N.nodes \ {a, b})
    (hkind : ∀ v, (applySpec N sp hvs).kind v = N.kind v)
    (hmate : ∀ x : Port, x ≠ (a, 0) → x ≠ (b, 0) →
      (applySpec N sp hvs).mate x = N.mate x)
    (hm_edc : N.mate (ed, 0) = (c, 0))
    (hkc : N.kind c = .eraser ∨ ∃ x, N.kind c = .fvar x)
    (he_out : entry.1 ∉ V) (henv_out : ∀ p ∈ env, p.1 ∉ V) (henv_p2 : ∀ p ∈ env, p.2 = 2) :
    ∃ T' : AffTerm Var,
      (∀ k, countBVarAff k T' = countBVarAff k (.dead body arg)) ∧
      (LiveNoEra (.dead body arg) → LiveNoEra T') ∧
      liveTerm T' = liveTerm (.dead body arg) ∧
      AffNet (applySpec N sp hvs) (V \ {a, b}) entry env T' := by
  subst hV
  let N' := applySpec N sp hvs
  have hm_out : ∀ x : Port, x.1 ∉ ({a, b} : Finset ℕ) → N'.mate x = N.mate x := fun x hx ↦
    hmate x (fun h ↦ hx (by rw [h]; exact Finset.mem_insert_self a _))
      (fun h ↦ hx (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
  obtain ⟨head, ds, hne_dead, rfl⟩ := affNet_peel_deads hA
  obtain ⟨_, _, h0⟩ := affNet_wrapDeads_head hA
  have hhead_leaf : head = .era ∨ ∃ x, head = .fvar x := by
    cases h0 with
    | bvar hget hmc0 =>
      rw [hm_edc] at hmc0
      have h2 := henv_p2 _ (List.mem_of_getElem? hget)
      rw [← hmc0] at h2; simp at h2
    | fvar => exact Or.inr ⟨_, rfl⟩
    | era => exact Or.inl rfl
    | app _ _ hmc0 => rw [hm_edc] at hmc0; simp at hmc0
    | abs _ hk hmc0 =>
      rw [hm_edc] at hmc0
      have hv := (Prod.mk.inj hmc0).1; subst hv
      rcases hkc with h1 | ⟨x, h1⟩ <;> (rw [hk] at h1; cases h1)
    | dead => exact False.elim (hne_dead _ _ rfl)
  have hlift := affNet_dead_arg_deads_lift (N' := N') (S_rem := {a, b}) (S_add := ∅)
    (head := head) (head' := body)
    (by simpa [Finset.union_empty] using hnodes) (fun v _ ↦ hkind v) (by simp)
    hed hke hedB hB hedA hdisj hA henv_out (fun {VA₀} hVA0_sub hA0 ↦ by
      have hVA0_eq : VA₀ = {c} := by
        rcases hhead_leaf with rfl | ⟨x, rfl⟩
        · cases hA0 with
          | era _ _ hmc =>
            have : _ = c := (Prod.mk.inj (hmc.symm.trans hm_edc)).1; subst this; rfl
        · cases hA0 with
          | fvar _ _ hmc =>
            have : _ = c := (Prod.mk.inj (hmc.symm.trans hm_edc)).1; subst this; rfl
      subst hVA0_eq
      have hcA : c ∈ VA := hVA0_sub (Finset.mem_singleton_self c)
      have hcB : c ∉ VB := Finset.disjoint_right.1 hdisj hcA
      have hsub_rem : ({a, b} : Finset ℕ) ⊆ insert ed (VB ∪ {c}) := by
        rw [hpair]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx
        · rw [hx]; exact Finset.mem_insert_self ed _
        · rw [hx]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_singleton_self c))
      have hSet0 : (insert ed (VB ∪ {c}) \ {a, b}) ∪ ∅ = VB := by
        rw [Finset.union_empty, hpair]
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union,
          Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨rfl | h1 | rfl, h1', h2'⟩
          · exact absurd rfl h1'
          · exact h1
          · exact absurd rfl h2'
        · intro hx
          exact ⟨Or.inr (Or.inl hx), fun h ↦ hedB (h ▸ hx), fun h ↦ hcB (h ▸ hx)⟩
      refine ⟨hsub_rem, fun x _ hx _ ↦ hm_out x (fun h ↦ hx (hsub_rem h)), ?_⟩
      rw [hSet0]
      refine affNet_reentry hB
        (fun p hp hpB ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpB)))
        (fun w hw ↦ by
          rw [hnodes, hpair]; exact Finset.mem_sdiff.2 ⟨affNet_subset_nodes hB hw, by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ hedB (h ▸ hw), fun h ↦ hcB (h ▸ hw)⟩⟩)
        (fun w _ ↦ hkind w)
        (hm_out entry (fun h ↦ he_out (by
          rw [hpair] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h1 | h1
          · rw [h1]; exact Finset.mem_insert_self ed _
          · rw [h1]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hcA))))
        (fun w hw j _ _ ↦ hm_out (w, j) (by
          rw [hpair]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ hedB (h ▸ hw), fun h ↦ hcB (h ▸ hw)⟩)))
  obtain ⟨_, _, _, _, htr⟩ := hlift
  refine ⟨wrapDeads body ds, fun k ↦ ?_, fun hl ↦ (liveNoEra_wrapDeads body ds).2 hl,
    liveTerm_wrapDeads body ds, by simpa [Finset.union_empty] using htr⟩
  simp only [countBVarAff_dead, countBVarAff_wrapDeads]
  rcases hhead_leaf with rfl | ⟨x, rfl⟩ <;> simp

/-- Unified `AffNet` preservation under eraser–eraser annihilation (`eraAnn`) and free-variable
erasure (`fvarEra`), keeping `liveTerm` invariant. -/
theorem affNet_of_unwire_leaf {Var : Type u} {N : DeltaNet Var} {sp : LocalSpec Var}
    {V : Finset ℕ} {entry : Port} {env : List Port} {T : AffTerm Var} {a b : ℕ}
    (h : AffNet N V entry env T)
    (hvs : ValidSpec N sp) (hab : a ≠ b) (hmab : N.mate (a, 0) = (b, 0))
    (hka : N.kind a = .eraser ∨ ∃ x, N.kind a = .fvar x)
    (hkb : N.kind b = .eraser ∨ ∃ x, N.kind b = .fvar x)
    (hnodes : (applySpec N sp hvs).nodes = N.nodes \ {a, b})
    (hkind : ∀ v, (applySpec N sp hvs).kind v = N.kind v)
    (hmate : ∀ x : Port, x ≠ (a, 0) → x ≠ (b, 0) →
      (applySpec N sp hvs).mate x = N.mate x)
    (haV : a ∈ V) (hbV : b ∈ V)
    (he_in : entry.1 ∈ N.nodes) (he_out : entry.1 ∉ V)
    (henv_out : ∀ p ∈ env, p.1 ∉ V) (henv_p2 : ∀ p ∈ env, p.2 = 2) :
    ∃ T' : AffTerm Var,
      (∀ k, countBVarAff k T' = countBVarAff k T) ∧
      (LiveNoEra T → LiveNoEra T') ∧
      liveTerm T' = liveTerm T ∧
      AffNet (applySpec N sp hvs) (V \ {a, b}) entry env T' := by
  let N' := applySpec N sp hvs
  have hm_out : ∀ x : Port, x.1 ∉ ({a, b} : Finset ℕ) → N'.mate x = N.mate x := fun x hx ↦
    hmate x (fun h ↦ hx (by rw [h]; exact Finset.mem_insert_self a _))
      (fun h ↦ hx (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
  have hka_np : 0 < (N.kind a).numPorts := by
    rcases hka with hk | ⟨x, hk⟩ <;> simp [hk]
  induction h with
  | bvar => cases haV
  | fvar => exact absurd ((Finset.mem_singleton.1 haV).trans (Finset.mem_singleton.1 hbV).symm) hab
  | era => exact absurd ((Finset.mem_singleton.1 haV).trans (Finset.mem_singleton.1 hbV).symm) hab
  | @abs entry env body v VB hv hk hm hvB hcnt hB ihB =>
    have hav : a ≠ v := by
      intro h; subst h; rcases hka with h1 | ⟨x, h1⟩ <;> (rw [hk] at h1; cases h1)
    have hbv : b ≠ v := by
      intro h; subst h; rcases hkb with h1 | ⟨x, h1⟩ <;> (rw [hk] at h1; cases h1)
    have haB : a ∈ VB := (Finset.mem_insert.1 haV).resolve_left hav
    have hbB : b ∈ VB := (Finset.mem_insert.1 hbV).resolve_left hbv
    obtain ⟨bd', hcnt', hlive', hlt', hB'⟩ := ihB haB hbB hv hvB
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
    have hv_N' : v ∈ N'.nodes := by
      rw [hnodes]; exact Finset.mem_sdiff.2 ⟨hv, by simp [Ne.symm hav, Ne.symm hbv]⟩
    refine ⟨.abs bd', fun k ↦ hcnt' (k + 1), hlive', by simp [hlt'], ?_⟩
    have hSet := insert_sdiff_union_of_not_mem (W := VB) (S := ∅) hav hbv (Finset.notMem_empty _)
    simp only [Finset.union_empty] at hSet; rw [hSet]
    exact AffNet.abs hv_N' (by rw [hkind v, hk])
      ((hm_out entry (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ he_out (h ▸ haV), fun h ↦ he_out (h ▸ hbV)⟩)).trans hm)
      (fun h ↦ hvB (Finset.mem_sdiff.1 h).1) (by rw [hcnt' 0, hcnt]) hB'
  | @app entry env M Nterm v VM VN hvn hk hm hvM hvN hdisj hM hN ihM ihN =>
    have hav : a ≠ v := by
      intro h; subst h; rcases hka with h1 | ⟨x, h1⟩ <;> (rw [hk] at h1; cases h1)
    have hbv : b ≠ v := by
      intro h; subst h; rcases hkb with h1 | ⟨x, h1⟩ <;> (rw [hk] at h1; cases h1)
    have haU : a ∈ VM ∨ a ∈ VN := Finset.mem_union.1 ((Finset.mem_insert.1 haV).resolve_left hav)
    rcases haU with haM | haN
    · have hbM : b ∈ VM := by
        rcases affNet_mate_mem hM (p := (a, 0)) haM hka_np with h1 | h2 | h3
        · rw [hmab] at h1; exact absurd (Prod.mk.inj h1).1 hbv
        · rwa [hmab] at h2
        · rw [hmab] at h3; exact absurd hbV (henv_out _ h3)
      obtain ⟨M', hcnt', hlive', hlt', hM'⟩ := ihM haM hbM hvn hvM
        (fun p hp hpM ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpM)))
        henv_p2
      have hv_N' : v ∈ N'.nodes := by
        rw [hnodes]; exact Finset.mem_sdiff.2 ⟨hvn, by simp [Ne.symm hav, Ne.symm hbv]⟩
      have hN' : AffNet N' VN (v, 2) env Nterm :=
        affNet_reentry_out (V_act := {a, b}) (S_rem := {a, b}) (S_add := ∅) hN
          (fun p hp hpN ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpN)))
          (by simpa [Finset.union_empty] using hnodes) (Finset.Subset.refl _)
          (fun w _ ↦ hkind w) (fun x _ hx _ ↦ hm_out x hx)
          (by rw [Finset.disjoint_right]; intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Finset.disjoint_left.1 hdisj haM
              · exact Finset.disjoint_left.1 hdisj hbM)
          hvn (by simp [Ne.symm hav, Ne.symm hbv])
          (fun p hp hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with h1 | h1
            · exact henv_out p hp (h1 ▸ haV)
            · exact henv_out p hp (h1 ▸ hbV))
      refine ⟨.app M' Nterm, fun k ↦ by simp [hcnt' k],
        fun hl ↦ ⟨hlive' hl.1, hl.2⟩, by simp [hlt'], ?_⟩
      have hSet := insert_union_left_sdiff_union (S := ∅) hav hbv haM hbM hdisj
      simp only [Finset.union_empty] at hSet; rw [hSet]
      exact AffNet.app hv_N' (by rw [hkind v, hk])
        ((hm_out entry (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ he_out (h ▸ haV), fun h ↦ he_out (h ▸ hbV)⟩)).trans hm)
        (fun h ↦ hvM (Finset.mem_sdiff.1 h).1) hvN
        (Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj) hM' hN'
    · have hbN : b ∈ VN := by
        rcases affNet_mate_mem hN (p := (a, 0)) haN hka_np with h1 | h2 | h3
        · rw [hmab] at h1; simp at h1
        · rwa [hmab] at h2
        · rw [hmab] at h3; exact absurd hbV (henv_out _ h3)
      obtain ⟨Nterm', hcnt', hlive', hlt', hN'⟩ := ihN haN hbN hvn hvN
        (fun p hp hpN ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpN)))
        henv_p2
      have hv_N' : v ∈ N'.nodes := by
        rw [hnodes]; exact Finset.mem_sdiff.2 ⟨hvn, by simp [Ne.symm hav, Ne.symm hbv]⟩
      have hM' : AffNet N' VM (v, 0) env M :=
        affNet_reentry_out (V_act := {a, b}) (S_rem := {a, b}) (S_add := ∅) hM
          (fun p hp hpM ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpM)))
          (by simpa [Finset.union_empty] using hnodes) (Finset.Subset.refl _)
          (fun w _ ↦ hkind w) (fun x _ hx _ ↦ hm_out x hx)
          (by rw [Finset.disjoint_right]; intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Finset.disjoint_right.1 hdisj haN
              · exact Finset.disjoint_right.1 hdisj hbN)
          hvn (by simp [Ne.symm hav, Ne.symm hbv])
          (fun p hp hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with h1 | h1
            · exact henv_out p hp (h1 ▸ haV)
            · exact henv_out p hp (h1 ▸ hbV))
      refine ⟨.app M Nterm', fun k ↦ by simp [hcnt' k],
        fun hl ↦ ⟨hl.1, hlive' hl.2⟩, by simp [hlt'], ?_⟩
      have hSet := insert_union_right_sdiff_union (S := ∅) hav hbv haN hbN hdisj
      simp only [Finset.union_empty] at hSet; rw [hSet]
      exact AffNet.app hv_N' (by rw [hkind v, hk])
        ((hm_out entry (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ he_out (h ▸ haV), fun h ↦ he_out (h ▸ hbV)⟩)).trans hm)
        hvM (fun h ↦ hvN (Finset.mem_sdiff.1 h).1)
        (Finset.disjoint_of_subset_right Finset.sdiff_subset hdisj) hM' hN'
  | @dead entry env body arg ed VB VA hed hk hedB hedA hdisj hB hA ihB ihA =>
    by_cases hae : a = ed
    · subst hae
      exact affNet_dead_unwire_head hed hk hedB hedA hdisj hB hA rfl rfl hvs hnodes hkind
        hmate hmab hkb he_out henv_out henv_p2
    · by_cases hbe : b = ed
      · subst hbe
        have hmba : N.mate (b, 0) = (a, 0) := by rw [← hmab, N.mate_involutive]
        exact affNet_dead_unwire_head hed hk hedB hedA hdisj hB hA rfl (Finset.pair_comm a b)
          hvs hnodes hkind hmate hmba hka he_out henv_out henv_p2
      · have haU : a ∈ VB ∨ a ∈ VA :=
          Finset.mem_union.1 ((Finset.mem_insert.1 haV).resolve_left hae)
        rcases haU with haB | haA
        · have hbB : b ∈ VB := by
            rcases affNet_mate_mem hB (p := (a, 0)) haB hka_np with h1 | h2 | h3
            · rw [hmab] at h1
              exact absurd (by rw [← congrArg Prod.fst h1]; exact hbV) he_out
            · rwa [hmab] at h2
            · rw [hmab] at h3; exact absurd hbV (henv_out _ h3)
          obtain ⟨bd', hcnt', hlive', hlt', hB'⟩ := ihB haB hbB he_in
            (fun h ↦ he_out (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))
            (fun p hp hpB ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpB)))
            henv_p2
          have hed_N' : ed ∈ N'.nodes := by
            rw [hnodes]; exact Finset.mem_sdiff.2 ⟨hed, by simp [Ne.symm hae, Ne.symm hbe]⟩
          have hA' : AffNet N' VA (ed, 0) env arg :=
            affNet_reentry_out (V_act := {a, b}) (S_rem := {a, b}) (S_add := ∅) hA
              (fun p hp hpA ↦
                henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpA)))
              (by simpa [Finset.union_empty] using hnodes) (Finset.Subset.refl _)
              (fun w _ ↦ hkind w) (fun x _ hx _ ↦ hm_out x hx)
              (by rw [Finset.disjoint_right]; intro x hx
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl
                  · exact Finset.disjoint_left.1 hdisj haB
                  · exact Finset.disjoint_left.1 hdisj hbB)
              hed (by simp [Ne.symm hae, Ne.symm hbe])
              (fun p hp hx ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with h1 | h1
                · exact henv_out p hp (h1 ▸ haV)
                · exact henv_out p hp (h1 ▸ hbV))
          refine ⟨.dead bd' arg, fun k ↦ by simp [hcnt' k], hlive', hlt', ?_⟩
          have hSet := insert_union_left_sdiff_union (S := ∅) hae hbe haB hbB hdisj
          simp only [Finset.union_empty] at hSet; rw [hSet]
          exact AffNet.dead hed_N' (by rw [hkind ed, hk])
            (fun h ↦ hedB (Finset.mem_sdiff.1 h).1) hedA
            (Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj) hB' hA'
        · have hbA : b ∈ VA := by
            rcases affNet_mate_mem hA (p := (a, 0)) haA hka_np with h1 | h2 | h3
            · rw [hmab] at h1; exact absurd (Prod.mk.inj h1).1 hbe
            · rwa [hmab] at h2
            · rw [hmab] at h3; exact absurd hbV (henv_out _ h3)
          obtain ⟨arg', hcnt', _, _, hA'⟩ := ihA haA hbA hed hedA
            (fun p hp hpA ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpA)))
            henv_p2
          have hed_N' : ed ∈ N'.nodes := by
            rw [hnodes]; exact Finset.mem_sdiff.2 ⟨hed, by simp [Ne.symm hae, Ne.symm hbe]⟩
          have hB' : AffNet N' VB entry env body :=
            affNet_reentry_out (V_act := {a, b}) (S_rem := {a, b}) (S_add := ∅) hB
              (fun p hp hpB ↦
                henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpB)))
              (by simpa [Finset.union_empty] using hnodes) (Finset.Subset.refl _)
              (fun w _ ↦ hkind w) (fun x _ hx _ ↦ hm_out x hx)
              (by rw [Finset.disjoint_right]; intro x hx
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl
                  · exact Finset.disjoint_right.1 hdisj haA
                  · exact Finset.disjoint_right.1 hdisj hbA)
              he_in (by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h ↦ he_out (h ▸ haV), fun h ↦ he_out (h ▸ hbV)⟩)
              (fun p hp hx ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with h1 | h1
                · exact henv_out p hp (h1 ▸ haV)
                · exact henv_out p hp (h1 ▸ hbV))
          refine ⟨.dead body arg', fun k ↦ by simp [hcnt' k], id, rfl, ?_⟩
          have hSet := insert_union_right_sdiff_union (S := ∅) hae hbe haA hbA hdisj
          simp only [Finset.union_empty] at hSet; rw [hSet]
          exact AffNet.dead hed_N' (by rw [hkind ed, hk]) hedB
            (fun h ↦ hedA (Finset.mem_sdiff.1 h).1)
            (Finset.disjoint_of_subset_right Finset.sdiff_subset hdisj) hB' hA'

/-! ### Rule 4: Fan–Eraser Erasure (`fanEra`) on `AffNet` -/

private theorem fanEra_spec_props {Var : Type u} {N : DeltaNet Var} {f e base : ℕ}
    (hap : IsActivePair N f e) (hb0 : base ∉ N.nodes) (hb1 : base + 1 ∉ N.nodes)
    (hvs : ValidSpec N (bipartiteCommSpec f e base 2 0 (fun _ ↦ .eraser) (fun _ ↦ .fan))) :
    let N' := applySpec N (bipartiteCommSpec f e base 2 0 (fun _ ↦ .eraser) (fun _ ↦ .fan)) hvs
    N'.nodes = (N.nodes \ {f, e}) ∪ {base, base + 1} ∧ N'.loops = N.loops ∧
    N'.kind base = .eraser ∧ N'.kind (base + 1) = .eraser ∧
    (∀ v ∈ N.nodes \ {f, e}, N'.kind v = N.kind v) ∧
    N'.mate (base, 0) = (if N.mate (f, 1) = (f, 2) then (base + 1, 0) else N.mate (f, 1)) ∧
    N'.mate (base + 1, 0) = (if N.mate (f, 2) = (f, 1) then (base, 0) else N.mate (f, 2)) ∧
    (∀ x : Port, x.1 ∈ N.nodes → x.1 ≠ f → x.1 ≠ e →
      (N.mate x = (f, 1) → N'.mate x = (base, 0)) ∧
      (N.mate x = (f, 2) → N'.mate x = (base + 1, 0)) ∧
      ((N.mate x).1 ≠ f → (N.mate x).1 ≠ e → N'.mate x = N.mate x)) := by
  have hadd_eq : (bipartiteCommSpec (Var := Var) f e base 2 0 (fun _ ↦ .eraser)
      (fun _ ↦ .fan)).addedNodes = [(base, .eraser), (base + 1, .eraser)] := by
    simp [List.range_succ]
  have hbmap_eq : (bipartiteCommSpec (Var := Var) f e base 2 0 (fun _ ↦ .eraser)
      (fun _ ↦ .fan)).boundaryMap = [((f, 1), (base, 0)), ((f, 2), (base + 1, 0))] := by
    simp [List.range_succ]
  have hint_eq : (bipartiteCommSpec (Var := Var) f e base 2 0 (fun _ ↦ .eraser)
      (fun _ ↦ .fan)).internalWires = [] := by simp
  exact applySpec_fan_split_erasers (i_unw := 0) (i₀ := 1) (i₁ := 2) hvs hap.2.2.1 (by omega)
    (by omega) hb0 hb1 rfl rfl rfl hadd_eq hbmap_eq hint_eq

private theorem affNet_app_fanEra_head {Var : Type u} {N : DeltaNet Var}
    {V VM VN : Finset ℕ} {entry : Port} {env : List Port} {M Nterm : AffTerm Var}
    {f e base : ℕ}
    (hf : f ∈ N.nodes) (hkf : N.kind f = .fan) (hmf : N.mate entry = (f, 1))
    (hfM : f ∉ VM) (hfN : f ∉ VN) (hdisj : Disjoint VM VN)
    (hM : AffNet N VM (f, 0) env M) (hN : AffNet N VN (f, 2) env Nterm)
    (hV : V = insert f (VM ∪ VN))
    (hap : IsActivePair N f e) (hke : N.kind e = .eraser)
    (hb0 : base ∉ N.nodes) (hb1 : base + 1 ∉ N.nodes)
    (hvs : ValidSpec N (bipartiteCommSpec f e base 2 0 (fun _ ↦ .eraser) (fun _ ↦ .fan)))
    (he_in : entry.1 ∈ N.nodes) (he_out : entry.1 ∉ V)
    (henv_out : ∀ p ∈ env, p.1 ∉ V) (henv_p2 : ∀ p ∈ env, p.2 = 2) :
    ∃ T' : AffTerm Var,
      (∀ k, countBVarAff k T' = countBVarAff k (.app M Nterm)) ∧
      (LiveNoEra (.app M Nterm) → LiveNoEra T' ∧ liveTerm T' = liveTerm (.app M Nterm)) ∧
      AffNet (applySpec N (bipartiteCommSpec f e base 2 0 (fun _ ↦ .eraser) (fun _ ↦ .fan)) hvs)
        ((V \ {f, e}) ∪ {base, base + 1}) entry env T' := by
  subst hV
  let N' := applySpec N (bipartiteCommSpec f e base 2 0 (fun _ ↦ .eraser) (fun _ ↦ .fan)) hvs
  obtain ⟨hnodes, _, hkb0, hkb1, hkind, _, hmb1, hm_other⟩ := fanEra_spec_props hap hb0 hb1 hvs
  have hadd_fresh : ∀ v ∈ ({base, base + 1} : Finset ℕ), v ∉ N.nodes := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have heM : e ∈ VM := by
    rcases affNet_top_mate hM with h1 | h2
    · rwa [hap.2.2.2.2.2] at h1
    · rw [hap.2.2.2.2.2] at h2; have h2p := henv_p2 _ h2; simp at h2p
  have hnot_live : ¬ LiveNoEra (.app M Nterm) := fun hl ↦
    not_liveNoEra_of_era_entry hM hap.2.2.2.2.2 hke heM
      (fun p hp hpM ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpM))) hl.1
  obtain ⟨head, ds, hne_dead, rfl⟩ := affNet_peel_deads hM
  obtain ⟨_, _, h0⟩ := affNet_wrapDeads_head hM
  have hhead_era : head = .era := by
    cases h0 with
    | bvar hget hme0 =>
      rw [hap.2.2.2.2.2] at hme0
      have h2 := henv_p2 _ (List.mem_of_getElem? hget)
      rw [← hme0] at h2; simp at h2
    | fvar _ hkv hme0 =>
      rw [hap.2.2.2.2.2] at hme0; have := (Prod.mk.inj hme0).1; subst this; rw [hkv] at hke
      cases hke
    | era => rfl
    | app _ _ hme0 => rw [hap.2.2.2.2.2] at hme0; simp at hme0
    | abs _ hkv hme0 =>
      rw [hap.2.2.2.2.2] at hme0; have := (Prod.mk.inj hme0).1; subst this; rw [hkv] at hke
      cases hke
    | dead => exact False.elim (hne_dead _ _ rfl)
  subst hhead_era
  have hfl : AffNet N (insert f (VM ∪ VN)) entry env (wrapDeads (.app .era Nterm) ds) :=
    affNet_float_app_left_deads (AffNet.app hf hkf hmf hfM hfN hdisj hM hN)
  have hlift := affNet_wrapDeads_lift (N' := N') (S_rem := {f, e}) (S_add := {base, base + 1})
    (head := .app .era Nterm) (head' := .dead .era Nterm)
    hnodes hkind hadd_fresh hfl henv_out (fun {W} hWsub hW ↦ by
      cases hW with
      | @app _ _ _ _ f₀ VM₀ VN₀ hf₀ hk₀ hm₀ hfM₀ hfN₀ hdisj₀ hM₀ hN₀ =>
        have hf0 : f₀ = f := (Prod.mk.inj (hm₀.symm.trans hmf)).1
        subst f₀
        cases hM₀ with
        | @era _ _ e₀ he₀ hke₀ hme₀ =>
          have he0 : e₀ = e := (Prod.mk.inj (hme₀.symm.trans hap.2.2.2.2.2)).1
          subst e₀
          have hsub_rem : ({f, e} : Finset ℕ) ⊆ insert f ({e} ∪ VN₀) := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hx | hx
            · rw [hx]; exact Finset.mem_insert_self f _
            · rw [hx]
              exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_singleton_self e))
          have heN₀ : e ∉ VN₀ := Finset.disjoint_left.1 hdisj₀ (Finset.mem_singleton_self e)
          have hb0_not_N₀ : base ∉ VN₀ := fun h ↦ hb0 (affNet_subset_nodes hN₀ h)
          have hb1_not_N₀ : base + 1 ∉ VN₀ := fun h ↦ hb1 (affNet_subset_nodes hN₀ h)
          have hSet0 : (insert f ({e} ∪ VN₀) \ {f, e}) ∪ {base, base + 1} =
              insert (base + 1) ({base} ∪ VN₀) := by
            ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
              Finset.mem_singleton, not_or]
            constructor
            · rintro (⟨rfl | rfl | h1, h1', h2'⟩ | rfl | rfl)
              · exact absurd rfl h1'
              · exact absurd rfl h2'
              · exact Or.inr (Or.inr h1)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
            · rintro (rfl | rfl | h1)
              · exact Or.inr (Or.inr rfl)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl ⟨Or.inr (Or.inr h1), fun h ↦ hfN₀ (h ▸ h1), fun h ↦ heN₀ (h ▸ h1)⟩
          have hent_ne_f : entry.1 ≠ f :=
            fun h ↦ he_out (by rw [h]; exact Finset.mem_insert_self f _)
          have hent_ne_e : entry.1 ≠ e :=
            fun h ↦ he_out (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ heM))
          have hm'_ent : N'.mate entry = (base, 0) :=
            (hm_other entry he_in hent_ne_f hent_ne_e).1 hmf
          have hmf2_ne_f1 : N.mate (f, 2) ≠ (f, 1) := by
            intro h; have := congrArg N.mate (h.trans hmf.symm)
            rw [N.mate_involutive, N.mate_involutive] at this
            exact hent_ne_f (congrArg Prod.fst this).symm
          have hm'_b1 : N'.mate (base + 1, 0) = N.mate (f, 2) := by
            rw [hmb1]; simp only [hmf2_ne_f1, ↓reduceIte]
          have hN₀' : AffNet N' VN₀ (base + 1, 0) env Nterm := by
            refine affNet_reentry hN₀
              (fun p hp hpN ↦ henv_out p hp (hWsub (Finset.mem_insert_of_mem
                (Finset.mem_union_right _ hpN))))
              (fun w hw ↦ by
                rw [hnodes]; exact Finset.mem_union_left _ (Finset.mem_sdiff.2
                  ⟨affNet_subset_nodes hN₀ hw, by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨fun h ↦ hfN₀ (h ▸ hw), fun h ↦ heN₀ (h ▸ hw)⟩⟩))
              (fun w hw ↦ hkind w (Finset.mem_sdiff.2 ⟨affNet_subset_nodes hN₀ hw, by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h ↦ hfN₀ (h ▸ hw), fun h ↦ heN₀ (h ▸ hw)⟩⟩))
              hm'_b1 (fun w hw j hj hne ↦ by
                have hwf : w ≠ f := fun h ↦ hfN₀ (h ▸ hw)
                have hwe : w ≠ e := fun h ↦ heN₀ (h ▸ hw)
                refine (hm_other (w, j) (affNet_subset_nodes hN₀ hw) hwf hwe).2.2 ?_ ?_
                · rcases affNet_mate_mem hN₀ (p := (w, j)) hw hj with h1 | h2 | h3
                  · exact False.elim (hne (by rw [← h1, N.mate_involutive]))
                  · exact fun h ↦ hfN₀ (h ▸ h2)
                  · exact fun h ↦ henv_out _ h3 (by rw [h]; exact Finset.mem_insert_self f _)
                · rcases affNet_mate_mem hN₀ (p := (w, j)) hw hj with h1 | h2 | h3
                  · rw [h1]; exact hap.2.2.1
                  · exact fun h ↦ heN₀ (h ▸ h2)
                  · exact fun h ↦ henv_out _ h3
                      (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ heM)))
          have hout_w : ∀ x : Port, x.1 ∈ N.nodes → x.1 ∉ insert f ({e} ∪ VN₀) →
              (N.mate x).1 ∉ insert f ({e} ∪ VN₀) → N'.mate x = N.mate x := fun x hxN hxW hmxW ↦
            (hm_other x hxN
              (fun h ↦ hxW (hsub_rem (by rw [h]; exact Finset.mem_insert_self f _)))
              (fun h ↦ hxW (hsub_rem (by
                rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self e))))).2.2
              (fun h ↦ hmxW (hsub_rem (by rw [h]; exact Finset.mem_insert_self f _)))
              (fun h ↦ hmxW (hsub_rem (by
                rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self e))))
          refine ⟨hout_w, hsub_rem, ?_⟩
          rw [hSet0]
          have hb0_in : base ∈ N'.nodes := by rw [hnodes]; simp
          have hb1_in : base + 1 ∈ N'.nodes := by rw [hnodes]; simp
          exact AffNet.dead hb1_in hkb1 (by simp) hb1_not_N₀
            (Finset.disjoint_singleton_left.2 hb0_not_N₀)
            (AffNet.era hb0_in hkb0 hm'_ent) hN₀')
  obtain ⟨_, _, _, _, htr⟩ := hlift
  refine ⟨wrapDeads (.dead .era Nterm) ds, fun k ↦ ?_, fun hl ↦ False.elim (hnot_live hl), htr⟩
  simp [countBVarAff_wrapDeads]; omega

private theorem affNet_dead_fanEra_head {Var : Type u} {N : DeltaNet Var}
    {V VB VA : Finset ℕ} {entry : Port} {env : List Port} {body arg : AffTerm Var}
    {f e base : ℕ}
    (he : e ∈ N.nodes) (hke : N.kind e = .eraser)
    (heB : e ∉ VB) (heA : e ∉ VA) (hdisj : Disjoint VB VA)
    (hB : AffNet N VB entry env body) (hA : AffNet N VA (e, 0) env arg)
    (hV : V = insert e (VB ∪ VA))
    (hap : IsActivePair N f e) (hkf : N.kind f = .fan)
    (hb0 : base ∉ N.nodes) (hb1 : base + 1 ∉ N.nodes)
    (hvs : ValidSpec N (bipartiteCommSpec f e base 2 0 (fun _ ↦ .eraser) (fun _ ↦ .fan)))
    (he_in : entry.1 ∈ N.nodes) (he_out : entry.1 ∉ V)
    (henv_out : ∀ p ∈ env, p.1 ∉ V) (henv_p2 : ∀ p ∈ env, p.2 = 2) :
    ∃ T' : AffTerm Var,
      (∀ k, countBVarAff k T' = countBVarAff k (.dead body arg)) ∧
      (LiveNoEra (.dead body arg) → LiveNoEra T' ∧ liveTerm T' = liveTerm (.dead body arg)) ∧
      AffNet (applySpec N (bipartiteCommSpec f e base 2 0 (fun _ ↦ .eraser) (fun _ ↦ .fan)) hvs)
        ((V \ {f, e}) ∪ {base, base + 1}) entry env T' := by
  subst hV
  let N' := applySpec N (bipartiteCommSpec f e base 2 0 (fun _ ↦ .eraser) (fun _ ↦ .fan)) hvs
  obtain ⟨hnodes, _, hkb0, hkb1, hkind, hmb0, _, hm_other⟩ := fanEra_spec_props hap hb0 hb1 hvs
  have hadd_fresh : ∀ v ∈ ({base, base + 1} : Finset ℕ), v ∉ N.nodes := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have hmef : N.mate (e, 0) = (f, 0) := by rw [← hap.2.2.2.2.2, N.mate_involutive]
  obtain ⟨head, ds, hne_dead, rfl⟩ := affNet_peel_deads hA
  obtain ⟨_, _, h0⟩ := affNet_wrapDeads_head hA
  have hhead_abs : ∃ sub, head = .abs sub ∧ countBVarAff 0 sub = 1 := by
    cases h0 with
    | bvar hget hmf0 =>
      rw [hmef] at hmf0
      have h2 := henv_p2 _ (List.mem_of_getElem? hget)
      rw [← hmf0] at h2; simp at h2
    | fvar _ hkv hmf0 =>
      rw [hmef] at hmf0; have := (Prod.mk.inj hmf0).1; subst this; rw [hkv] at hkf; cases hkf
    | era _ hkv hmf0 =>
      rw [hmef] at hmf0; have := (Prod.mk.inj hmf0).1; subst this; rw [hkv] at hkf; cases hkf
    | app _ _ hmf0 => rw [hmef] at hmf0; simp at hmf0
    | abs _ _ _ _ hcnt _ => exact ⟨_, rfl, hcnt⟩
    | dead => exact False.elim (hne_dead _ _ rfl)
  obtain ⟨sub, rfl, hcnt0⟩ := hhead_abs
  have hlift := affNet_dead_arg_deads_lift (N' := N') (S_rem := {f, e}) (S_add := {base, base + 1})
    (head := .abs sub) (head' := .dead body (dbSubstAff 0 .era sub))
    hnodes hkind hadd_fresh he hke heB hB heA hdisj hA henv_out (fun {VA₀} hVA0_sub hA0 ↦ by
      cases hA0 with
      | @abs _ _ _ f₀ VS₀ hf₀ hkf₀ hmf₀ hfS₀ hcntS₀ hS₀ =>
        have hf0 : f₀ = f := (Prod.mk.inj (hmf₀.symm.trans hmef)).1
        subst f₀
        have hfA : f ∈ VA := hVA0_sub (Finset.mem_insert_self f _)
        have hfB : f ∉ VB := Finset.disjoint_right.1 hdisj hfA
        have heS₀ : e ∉ VS₀ := fun h ↦ heA (hVA0_sub (Finset.mem_insert_of_mem h))
        have hdisjBS : Disjoint VB VS₀ :=
          Finset.disjoint_of_subset_right (fun x hx ↦ hVA0_sub (Finset.mem_insert_of_mem hx)) hdisj
        have hsub_rem : ({f, e} : Finset ℕ) ⊆ insert e (VB ∪ insert f VS₀) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx | hx
          · rw [hx]
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_insert_self f _))
          · rw [hx]; exact Finset.mem_insert_self e _
        have hb0_not_B : base ∉ VB := fun h ↦ hb0 (affNet_subset_nodes hB h)
        have hb1_not_B : base + 1 ∉ VB := fun h ↦ hb1 (affNet_subset_nodes hB h)
        have hb0_not_S : base ∉ VS₀ := fun h ↦ hb0 (affNet_subset_nodes hS₀ h)
        have hb1_not_S : base + 1 ∉ VS₀ := fun h ↦ hb1 (affNet_subset_nodes hS₀ h)
        have hSet0 : (insert e (VB ∪ insert f VS₀) \ {f, e}) ∪ {base, base + 1} =
            insert base (VB ∪ (VS₀ ∪ {base + 1})) := by
          ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
            Finset.mem_singleton, not_or]
          constructor
          · rintro (⟨rfl | h1 | (rfl | h2), h1', h2'⟩ | rfl | rfl)
            · exact absurd rfl h2'
            · exact Or.inr (Or.inl h1)
            · exact absurd rfl h1'
            · exact Or.inr (Or.inr (Or.inl h2))
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr rfl))
          · rintro (rfl | h1 | (h2 | rfl))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl ⟨Or.inr (Or.inl h1), fun h ↦ hfB (h ▸ h1), fun h ↦ heB (h ▸ h1)⟩
            · exact Or.inl ⟨Or.inr (Or.inr (Or.inr h2)), fun h ↦ hfS₀ (h ▸ h2),
                fun h ↦ heS₀ (h ▸ h2)⟩
            · exact Or.inr (Or.inr rfl)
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
        obtain ⟨q, hq, hmq⟩ := affNet_bvar_port hS₀ hcntS₀ rfl
        have hb0_in : base ∈ N'.nodes := by rw [hnodes]; simp
        have hb1_in : base + 1 ∈ N'.nodes := by rw [hnodes]; simp
        have harg : AffNet N' {base + 1} (if (f, 1) = q then (base, 0) else q) env .era := by
          split_ifs with hq1
          · subst hq1
            refine AffNet.era hb1_in hkb1 ?_
            rw [hmb0]; simp only [hmq, ↓reduceIte]
          · have hqS : q.1 ∈ VS₀ := hq.resolve_left (Ne.symm hq1)
            refine AffNet.era hb1_in hkb1 ?_
            exact (hm_other q (affNet_subset_nodes hS₀ hqS)
              (fun h ↦ hfS₀ (h ▸ hqS)) (fun h ↦ heS₀ (h ▸ hqS))).2.1 hmq
        have hS' : AffNet N' (VS₀ ∪ {base + 1}) (base, 0) env (dbSubstAff 0 .era sub) :=
          affNet_subst_var (env_pre := []) (e_old := (f, 1)) (e_new := (base, 0))
            (p_var := q) (p_bind := (f, 2)) hS₀ hcntS₀ hmq harg
            (Finset.disjoint_singleton_right.2 hb1_not_S)
            (fun w hw ↦ by
              rw [hnodes]; exact Finset.mem_union_left _ (Finset.mem_sdiff.2
                ⟨affNet_subset_nodes hS₀ hw, by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨fun h ↦ hfS₀ (h ▸ hw), fun h ↦ heS₀ (h ▸ hw)⟩⟩))
            (fun w hw ↦ hkind w (Finset.mem_sdiff.2 ⟨affNet_subset_nodes hS₀ hw, by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h ↦ hfS₀ (h ▸ hw), fun h ↦ heS₀ (h ▸ hw)⟩⟩))
            (fun hne ↦ by
              have hmf1_ne : N.mate (f, 1) ≠ (f, 2) := fun h ↦
                hne (by have := congrArg N.mate (h.trans hmq.symm)
                        rwa [N.mate_involutive, N.mate_involutive] at this)
              rw [hmb0]; simp only [hmf1_ne, ↓reduceIte])
            (fun w hw j hj hne1 hneq ↦ by
              have hwf : w ≠ f := fun h ↦ hfS₀ (h ▸ hw)
              have hwe : w ≠ e := fun h ↦ heS₀ (h ▸ hw)
              refine (hm_other (w, j) (affNet_subset_nodes hS₀ hw) hwf hwe).2.2 ?_ ?_
              · rcases affNet_mate_mem hS₀ (p := (w, j)) hw hj with h1 | h2 | h3
                · exact False.elim (hne1 (by rw [← h1, N.mate_involutive]))
                · exact fun h ↦ hfS₀ (h ▸ h2)
                · simp only [List.mem_cons] at h3
                  rcases h3 with h3 | h3
                  · exact False.elim (hneq (by
                      have := congrArg N.mate (h3.trans hmq.symm)
                      rwa [N.mate_involutive, N.mate_involutive] at this))
                  · exact fun h ↦ henv_out _ h3 (by
                      rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hfA))
              · rcases affNet_mate_mem hS₀ (p := (w, j)) hw hj with h1 | h2 | h3
                · rw [h1]; exact hap.2.2.1
                · exact fun h ↦ heS₀ (h ▸ h2)
                · simp only [List.mem_cons] at h3
                  rcases h3 with h3 | h3
                  · rw [h3]; exact hap.2.2.1
                  · exact fun h ↦ henv_out _ h3 (by rw [h]; exact Finset.mem_insert_self e _))
            hfS₀
            (fun p hp hpS ↦ by
              simp only [List.nil_append, List.mem_cons] at hp
              rcases hp with rfl | hp'
              · exact hfS₀ hpS
              · exact henv_out p hp' (Finset.mem_insert_of_mem (Finset.mem_union_right _
                  (hVA0_sub (Finset.mem_insert_of_mem hpS)))))
        refine ⟨hsub_rem, fun x hxN hxW hmxW ↦
          hout_fe x hxN (fun h ↦ hxW (hsub_rem h)) (fun h ↦ hmxW (hsub_rem h)), ?_⟩
        rw [hSet0]
        exact AffNet.dead hb0_in hkb0 hb0_not_B (by simp [hb0_not_S])
          (Finset.disjoint_union_right.2 ⟨hdisjBS, Finset.disjoint_singleton_right.2 hb1_not_B⟩)
          hB' hS')
  obtain ⟨_, _, _, _, htr⟩ := hlift
  refine ⟨wrapDeads (.dead body (dbSubstAff 0 .era sub)) ds, fun k ↦ ?_, fun hl ↦ ?_, htr⟩
  · simp [countBVarAff_wrapDeads,
      countBVarAff_dbSubstAff_ge sub .era 0 k (Nat.zero_le k), hcnt0]
    omega
  · exact ⟨(liveNoEra_wrapDeads _ ds).2 hl, liveTerm_wrapDeads _ ds⟩

/-- Preservation of `AffNet` under fan–eraser erasure (`fanEra`), keeping `liveTerm` invariant
when `LiveNoEra T`. -/
theorem affNet_of_fanEra {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env : List Port} {T : AffTerm Var} {f e base : ℕ}
    (h : AffNet N V entry env T)
    (hap : IsActivePair N f e) (hkf : N.kind f = .fan) (hke : N.kind e = .eraser)
    (hb0 : base ∉ N.nodes) (hb1 : base + 1 ∉ N.nodes)
    (hvs : ValidSpec N (bipartiteCommSpec f e base 2 0 (fun _ ↦ .eraser) (fun _ ↦ .fan)))
    (hfV : f ∈ V) (heV : e ∈ V)
    (he_in : entry.1 ∈ N.nodes) (he_out : entry.1 ∉ V)
    (henv_out : ∀ p ∈ env, p.1 ∉ V) (henv_p2 : ∀ p ∈ env, p.2 = 2) :
    ∃ T' : AffTerm Var,
      (∀ k, countBVarAff k T' = countBVarAff k T) ∧
      (LiveNoEra T → LiveNoEra T' ∧ liveTerm T' = liveTerm T) ∧
      AffNet (applySpec N (bipartiteCommSpec f e base 2 0 (fun _ ↦ .eraser) (fun _ ↦ .fan)) hvs)
        ((V \ {f, e}) ∪ {base, base + 1}) entry env T' := by
  let N' := applySpec N (bipartiteCommSpec f e base 2 0 (fun _ ↦ .eraser) (fun _ ↦ .fan)) hvs
  obtain ⟨hnodes, _, _, _, hkind, _, _, hm_other⟩ := fanEra_spec_props hap hb0 hb1 hvs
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
    have hfv : f ≠ v := by
      intro h; subst h
      have h0 : N.mate (f, 0) = entry := by rw [← hm, N.mate_involutive]
      rw [hap.2.2.2.2.2] at h0
      exact he_out (by rw [← congrArg Prod.fst h0]; exact heV)
    have hev : e ≠ v := by intro h; subst h; rw [hk] at hke; cases hke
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
    by_cases hfv : f = v
    · subst hfv
      exact affNet_app_fanEra_head hvn hk hm hvM hvN hdisj hM hN rfl hap hke hb0 hb1 hvs
        he_in he_out henv_out henv_p2
    · have hev : e ≠ v := by intro h; subst h; rw [hk] at hke; cases hke
      have hfU : f ∈ VM ∨ f ∈ VN := Finset.mem_union.1 ((Finset.mem_insert.1 hfV).resolve_left hfv)
      rcases hfU with hfM | hfN
      · have heM : e ∈ VM := by
          rcases affNet_mate_mem hM (p := (f, 0)) hfM (by simp [hkf]) with
            h1 | h2 | h3
          · rw [hap.2.2.2.2.2] at h1; exact absurd (Prod.mk.inj h1).1 hev
          · rwa [hap.2.2.2.2.2] at h2
          · rw [hap.2.2.2.2.2] at h3; exact absurd heV (henv_out _ h3)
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
          rcases affNet_mate_mem hN (p := (f, 0)) hfN (by simp [hkf]) with
            h1 | h2 | h3
          · rw [hap.2.2.2.2.2] at h1; simp at h1
          · rwa [hap.2.2.2.2.2] at h2
          · rw [hap.2.2.2.2.2] at h3; exact absurd heV (henv_out _ h3)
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
      exact affNet_dead_fanEra_head hed hk hedB hedA hdisj hB hA rfl hap hkf hb0 hb1 hvs
        he_in he_out henv_out henv_p2
    · have hfU : f ∈ VB ∨ f ∈ VA := Finset.mem_union.1 ((Finset.mem_insert.1 hfV).resolve_left hfe)
      rcases hfU with hfB | hfA
      · have heB : e ∈ VB := by
          rcases affNet_mate_mem hB (p := (f, 0)) hfB (by simp [hkf]) with
            h1 | h2 | h3
          · rw [hap.2.2.2.2.2] at h1
            exact absurd (by rw [← congrArg Prod.fst h1]; exact heV) he_out
          · rwa [hap.2.2.2.2.2] at h2
          · rw [hap.2.2.2.2.2] at h3; exact absurd heV (henv_out _ h3)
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
          rcases affNet_mate_mem hA (p := (f, 0)) hfA (by simp [hkf]) with
            h1 | h2 | h3
          · rw [hap.2.2.2.2.2] at h1; exact absurd (Prod.mk.inj h1).1 hee
          · rwa [hap.2.2.2.2.2] at h2
          · rw [hap.2.2.2.2.2] at h3; exact absurd heV (henv_out _ h3)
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

end Papers.arxiv_2505_20314

end
