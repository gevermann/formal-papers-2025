module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Adams, Jean-Philippe Bernardy,
   Lorenzo Perticone, Jeremy Pope, "A Graded Modal Type Theory for Pulse Schedules",
   arXiv:2510.03130, https://arxiv.org/abs/2510.03130. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03130.SemanticsBase
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Grade Uniqueness on Non-Unit-Like Variables

This module develops `CtxUnitRel` combinators (append, concatenation, shift, splitting, and
variable-renaming helpers) and proves `Deriv.nonUnit_grade_unique`: any two typing derivations of
the same term under contexts with the same variable types automatically agree on the grades of all
non-unit-like variables.

## Main results

- `ctxUnitRel_append`, `ctxUnitRel_concatCtx`, `ctxUnitRel_of_shift`, `ctxUnitRel_split_left`,
  `ctxUnitRel_split_right`, `ctxUnitRel_split_concat`, `ctxUnitRel_of_cons`: structural combinators
  for `CtxUnitRel`.
- `Deriv.nonUnit_grade_unique`: uniqueness of grades on non-unit-like variables across derivations.
-/

public section

namespace Papers.arxiv_2510_03130

universe u

variable {chip : QuantumChip.{u}}

/-! ### `CtxSameTypes` and `CtxUnitRel` combinators -/

lemma ctxSameTypes_of_perm {Γ Δ : Ctx chip} (hp : Γ.Perm Δ) :
    HasType.CtxSameTypes Γ Δ :=
  fun _ _ ↦ exists_congr fun _ ↦ hp.mem_iff

lemma ctxSameTypes_trans {Γ Δ Θ : Ctx chip}
    (h₁ : HasType.CtxSameTypes Γ Δ) (h₂ : HasType.CtxSameTypes Δ Θ) :
    HasType.CtxSameTypes Γ Θ :=
  fun x A ↦ (h₁ x A).trans (h₂ x A)

lemma ctxSameTypes_split_left {Γ₁ Δ₁ Γ₂ Δ₂ : Ctx chip} {d₁ d₂ : ℤ}
    (hsame : HasType.CtxSameTypes (shiftCtx d₁ Γ₁ ++ Δ₁) (shiftCtx d₂ Γ₂ ++ Δ₂))
    (hv₁ : CtxValid (shiftCtx d₁ Γ₁ ++ Δ₁)) (hv₂ : CtxValid (shiftCtx d₂ Γ₂ ++ Δ₂))
    (hfv : ctxVarSet Γ₁ = ctxVarSet Γ₂) : HasType.CtxSameTypes Γ₁ Γ₂ := by
  intro v T
  constructor
  · rintro ⟨d, hd⟩
    have hv_in : v ∈ ctxVars (shiftCtx d₂ Γ₂) := by
      rw [ctxVars_shiftCtx, ← mem_ctxVarSet_iff, ← hfv, mem_ctxVarSet_iff]
      exact List.mem_map.mpr ⟨(v, d, T), hd, rfl⟩
    have hmem1 : (v, d₁ + d, T) ∈ shiftCtx d₁ Γ₁ ++ Δ₁ :=
      List.mem_append_left _ (List.mem_map.mpr ⟨(v, d, T), hd, rfl⟩)
    rcases (hsame v T).mp ⟨d₁ + d, hmem1⟩ with ⟨d', hd'⟩
    rcases List.mem_append.mp hd' with hL | hR
    · rcases List.mem_map.mp hL with ⟨⟨v', e', T'⟩, hm, heq⟩
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, _, rfl⟩
      exact ⟨e', hm⟩
    · exact False.elim ((ctxValid_append_iff.mp hv₂).2.2 v hv_in
        (List.mem_map.mpr ⟨(v, d', T), hR, rfl⟩))
  · rintro ⟨d, hd⟩
    have hv_in : v ∈ ctxVars (shiftCtx d₁ Γ₁) := by
      rw [ctxVars_shiftCtx, ← mem_ctxVarSet_iff, hfv, mem_ctxVarSet_iff]
      exact List.mem_map.mpr ⟨(v, d, T), hd, rfl⟩
    have hmem2 : (v, d₂ + d, T) ∈ shiftCtx d₂ Γ₂ ++ Δ₂ :=
      List.mem_append_left _ (List.mem_map.mpr ⟨(v, d, T), hd, rfl⟩)
    rcases (hsame v T).mpr ⟨d₂ + d, hmem2⟩ with ⟨d', hd'⟩
    rcases List.mem_append.mp hd' with hL | hR
    · rcases List.mem_map.mp hL with ⟨⟨v', e', T'⟩, hm, heq⟩
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, _, rfl⟩
      exact ⟨e', hm⟩
    · exact False.elim ((ctxValid_append_iff.mp hv₁).2.2 v hv_in
        (List.mem_map.mpr ⟨(v, d', T), hR, rfl⟩))

lemma ctxSameTypes_split_right {Γ₁ Δ₁ Γ₂ Δ₂ : Ctx chip} {d₁ d₂ : ℤ}
    (hsame : HasType.CtxSameTypes (shiftCtx d₁ Γ₁ ++ Δ₁) (shiftCtx d₂ Γ₂ ++ Δ₂))
    (hv₁ : CtxValid (shiftCtx d₁ Γ₁ ++ Δ₁)) (hv₂ : CtxValid (shiftCtx d₂ Γ₂ ++ Δ₂))
    (hfv : ctxVarSet Δ₁ = ctxVarSet Δ₂) : HasType.CtxSameTypes Δ₁ Δ₂ := by
  intro v T
  constructor
  · rintro ⟨d, hd⟩
    have hv_in : v ∈ ctxVars Δ₂ := by
      rw [← mem_ctxVarSet_iff, ← hfv, mem_ctxVarSet_iff]
      exact List.mem_map.mpr ⟨(v, d, T), hd, rfl⟩
    rcases (hsame v T).mp ⟨d, List.mem_append_right _ hd⟩ with ⟨d', hd'⟩
    rcases List.mem_append.mp hd' with hL | hR
    · exact False.elim ((ctxValid_append_iff.mp hv₂).2.2 v
        (List.mem_map.mpr ⟨(v, d', T), hL, rfl⟩) hv_in)
    · exact ⟨d', hR⟩
  · rintro ⟨d, hd⟩
    have hv_in : v ∈ ctxVars Δ₁ := by
      rw [← mem_ctxVarSet_iff, hfv, mem_ctxVarSet_iff]
      exact List.mem_map.mpr ⟨(v, d, T), hd, rfl⟩
    rcases (hsame v T).mpr ⟨d, List.mem_append_right _ hd⟩ with ⟨d', hd'⟩
    rcases List.mem_append.mp hd' with hL | hR
    · exact False.elim ((ctxValid_append_iff.mp hv₁).2.2 v
        (List.mem_map.mpr ⟨(v, d', T), hL, rfl⟩) hv_in)
    · exact ⟨d', hR⟩

private lemma ctxSameTypes_of_shift {d : ℤ} {Γ₁ Γ₂ : Ctx chip}
    (h : HasType.CtxSameTypes (shiftCtx d Γ₁) (shiftCtx d Γ₂)) :
    HasType.CtxSameTypes Γ₁ Γ₂ := by
  intro v T
  constructor
  · rintro ⟨c, hc⟩
    rcases (h v T).mp ⟨d + c, List.mem_map.mpr ⟨(v, c, T), hc, rfl⟩⟩ with ⟨c', hc'⟩
    rcases List.mem_map.mp hc' with ⟨⟨v', c'', T'⟩, hm, heq⟩
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, _, rfl⟩
    exact ⟨c'', hm⟩
  · rintro ⟨c, hc⟩
    rcases (h v T).mpr ⟨d + c, List.mem_map.mpr ⟨(v, c, T), hc, rfl⟩⟩ with ⟨c', hc'⟩
    rcases List.mem_map.mp hc' with ⟨⟨v', c'', T'⟩, hm, heq⟩
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, _, rfl⟩
    exact ⟨c'', hm⟩

private lemma ctxValid_concatCtx_disjoint {n : ℕ} {Γs : Fin n → Ctx chip}
    (hv : CtxValid (concatCtx Γs)) {i j : Fin n} (hij : i ≠ j) {v : Var}
    (hi : v ∈ ctxVars (Γs i)) (hj : v ∈ ctxVars (Γs j)) : False := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [concatCtx_succ] at hv
    rcases ctxValid_append_iff.mp hv with ⟨_, hvRest, hdisj⟩
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact hij rfl
      | succ j =>
        rcases List.mem_map.mp hj with ⟨e, he, rfl⟩
        exact hdisj e.1 hi (List.mem_map.mpr ⟨e, mem_concatCtx_iff.mpr ⟨j, he⟩, rfl⟩)
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        rcases List.mem_map.mp hi with ⟨e, he, rfl⟩
        exact hdisj e.1 hj (List.mem_map.mpr ⟨e, mem_concatCtx_iff.mpr ⟨i, he⟩, rfl⟩)
      | succ j =>
        exact ih hvRest (fun h ↦ hij (congrArg Fin.succ h)) hi hj

private lemma ctxSameTypes_split_concat {n : ℕ} {Γs₁ Γs₂ : Fin n → Ctx chip} {d : ℤ}
    (hsame : HasType.CtxSameTypes (concatCtx fun i ↦ shiftCtx d (Γs₁ i))
      (concatCtx fun i ↦ shiftCtx d (Γs₂ i)))
    (hv₁ : CtxValid (concatCtx fun i ↦ shiftCtx d (Γs₁ i)))
    (hv₂ : CtxValid (concatCtx fun i ↦ shiftCtx d (Γs₂ i)))
    (hfv : ∀ i, ctxVarSet (Γs₁ i) = ctxVarSet (Γs₂ i)) (i : Fin n) :
    HasType.CtxSameTypes (Γs₁ i) (Γs₂ i) := by
  intro v T
  constructor
  · rintro ⟨c, hc⟩
    have hm1 : (v, d + c, T) ∈ concatCtx fun j ↦ shiftCtx d (Γs₁ j) :=
      mem_concatCtx_iff.mpr ⟨i, List.mem_map.mpr ⟨(v, c, T), hc, rfl⟩⟩
    rcases (hsame v T).mp ⟨d + c, hm1⟩ with ⟨c', hc'⟩
    rcases mem_concatCtx_iff.mp hc' with ⟨j, hj⟩
    have hv_in : v ∈ ctxVars (shiftCtx d (Γs₂ i)) := by
      rw [ctxVars_shiftCtx, ← mem_ctxVarSet_iff, ← hfv i, mem_ctxVarSet_iff]
      exact List.mem_map.mpr ⟨(v, c, T), hc, rfl⟩
    have hij : i = j := by
      by_contra hne
      exact ctxValid_concatCtx_disjoint hv₂ hne hv_in
        (List.mem_map.mpr ⟨(v, c', T), hj, rfl⟩)
    subst hij
    rcases List.mem_map.mp hj with ⟨⟨v', c'', T'⟩, hm, heq⟩
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, _, rfl⟩
    exact ⟨c'', hm⟩
  · rintro ⟨c, hc⟩
    have hm2 : (v, d + c, T) ∈ concatCtx fun j ↦ shiftCtx d (Γs₂ j) :=
      mem_concatCtx_iff.mpr ⟨i, List.mem_map.mpr ⟨(v, c, T), hc, rfl⟩⟩
    rcases (hsame v T).mpr ⟨d + c, hm2⟩ with ⟨c', hc'⟩
    rcases mem_concatCtx_iff.mp hc' with ⟨j, hj⟩
    have hv_in : v ∈ ctxVars (shiftCtx d (Γs₁ i)) := by
      rw [ctxVars_shiftCtx, ← mem_ctxVarSet_iff, hfv i, mem_ctxVarSet_iff]
      exact List.mem_map.mpr ⟨(v, c, T), hc, rfl⟩
    have hij : i = j := by
      by_contra hne
      exact ctxValid_concatCtx_disjoint hv₁ hne hv_in
        (List.mem_map.mpr ⟨(v, c', T), hj, rfl⟩)
    subst hij
    rcases List.mem_map.mp hj with ⟨⟨v', c'', T'⟩, hm, heq⟩
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, _, rfl⟩
    exact ⟨c'', hm⟩

lemma ctxUnitRel_append {Γ₁ Δ₁ Γ₂ Δ₂ : Ctx chip}
    (hΓ : CtxUnitRel Γ₁ Γ₂) (hΔ : CtxUnitRel Δ₁ Δ₂)
    (hv₂ : CtxValid (Γ₂ ++ Δ₂)) :
    CtxUnitRel (Γ₁ ++ Δ₁) (Γ₂ ++ Δ₂) := by
  refine ⟨fun x ↦ ?_, fun x c₁ c₂ A₁ A₂ h₁ h₂ ↦ ?_⟩
  · constructor
    · rintro ⟨c, A, hm⟩
      rcases List.mem_append.mp hm with hL | hR
      · rcases (hΓ.1 x).mp ⟨c, A, hL⟩ with ⟨c', A', hm'⟩
        exact ⟨c', A', List.mem_append_left _ hm'⟩
      · rcases (hΔ.1 x).mp ⟨c, A, hR⟩ with ⟨c', A', hm'⟩
        exact ⟨c', A', List.mem_append_right _ hm'⟩
    · rintro ⟨c, A, hm⟩
      rcases List.mem_append.mp hm with hL | hR
      · rcases (hΓ.1 x).mpr ⟨c, A, hL⟩ with ⟨c', A', hm'⟩
        exact ⟨c', A', List.mem_append_left _ hm'⟩
      · rcases (hΔ.1 x).mpr ⟨c, A, hR⟩ with ⟨c', A', hm'⟩
        exact ⟨c', A', List.mem_append_right _ hm'⟩
  · rcases List.mem_append.mp h₁ with h1L | h1R <;>
      rcases List.mem_append.mp h₂ with h2L | h2R
    · exact hΓ.2 x c₁ c₂ A₁ A₂ h1L h2L
    · rcases (hΓ.1 x).mp ⟨c₁, A₁, h1L⟩ with ⟨c', A', hm'⟩
      exact False.elim ((ctxValid_append_iff.mp hv₂).2.2 x
        (List.mem_map.mpr ⟨(x, c', A'), hm', rfl⟩)
        (List.mem_map.mpr ⟨(x, c₂, A₂), h2R, rfl⟩))
    · rcases (hΔ.1 x).mp ⟨c₁, A₁, h1R⟩ with ⟨c', A', hm'⟩
      exact False.elim ((ctxValid_append_iff.mp hv₂).2.2 x
        (List.mem_map.mpr ⟨(x, c₂, A₂), h2L, rfl⟩)
        (List.mem_map.mpr ⟨(x, c', A'), hm', rfl⟩))
    · exact hΔ.2 x c₁ c₂ A₁ A₂ h1R h2R

lemma ctxUnitRel_concatCtx :
    ∀ {n : ℕ} {Γs₁ Γs₂ : Fin n → Ctx chip},
      (∀ i, CtxUnitRel (Γs₁ i) (Γs₂ i)) →
      CtxValid (concatCtx Γs₂) →
      CtxUnitRel (concatCtx Γs₁) (concatCtx Γs₂)
  | 0, _, _, _, hv₂ => ctxUnitRel_refl [] hv₂
  | _ + 1, Γs₁, Γs₂, hrs, hv₂ => by
    rw [concatCtx_succ Γs₂] at hv₂
    rw [concatCtx_succ Γs₁, concatCtx_succ Γs₂]
    exact ctxUnitRel_append (hrs 0)
      (ctxUnitRel_concatCtx (fun i ↦ hrs i.succ) (ctxValid_append_iff.mp hv₂).2.1) hv₂

lemma ctxUnitRel_of_shift {d : ℤ} {Γ₁ Γ₂ : Ctx chip}
    (h : CtxUnitRel (shiftCtx d Γ₁) (shiftCtx d Γ₂)) : CtxUnitRel Γ₁ Γ₂ := by
  refine ⟨fun x ↦ ?_, fun x c₁ c₂ A₁ A₂ h₁ h₂ ↦ ?_⟩
  · constructor
    · rintro ⟨c, A, hm⟩
      rcases (h.1 x).mp ⟨d + c, A, List.mem_map.mpr ⟨(x, c, A), hm, rfl⟩⟩ with ⟨c', A', hm'⟩
      rcases List.mem_map.mp hm' with ⟨⟨y, c'', B⟩, hm'', heq⟩
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, _, rfl⟩
      exact ⟨c'', B, hm''⟩
    · rintro ⟨c, A, hm⟩
      rcases (h.1 x).mpr ⟨d + c, A, List.mem_map.mpr ⟨(x, c, A), hm, rfl⟩⟩ with ⟨c', A', hm'⟩
      rcases List.mem_map.mp hm' with ⟨⟨y, c'', B⟩, hm'', heq⟩
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, _, rfl⟩
      exact ⟨c'', B, hm''⟩
  · have ⟨hA, hc⟩ := h.2 x (d + c₁) (d + c₂) A₁ A₂
      (List.mem_map.mpr ⟨(x, c₁, A₁), h₁, rfl⟩)
      (List.mem_map.mpr ⟨(x, c₂, A₂), h₂, rfl⟩)
    exact ⟨hA, fun hnu ↦ add_left_cancel (hc hnu)⟩

lemma ctxUnitRel_split_left {Γ₁ Δ₁ Γ₂ Δ₂ : Ctx chip}
    (h : CtxUnitRel (Γ₁ ++ Δ₁) (Γ₂ ++ Δ₂))
    (hv₁ : CtxValid (Γ₁ ++ Δ₁)) (hv₂ : CtxValid (Γ₂ ++ Δ₂))
    (hfv : ctxVarSet Γ₁ = ctxVarSet Γ₂) : CtxUnitRel Γ₁ Γ₂ := by
  refine ⟨fun x ↦ ?_, fun x c₁ c₂ A₁ A₂ h₁ h₂ ↦
    h.2 x c₁ c₂ A₁ A₂ (List.mem_append_left _ h₁) (List.mem_append_left _ h₂)⟩
  constructor
  · rintro ⟨c, A, hm⟩
    have hx2 : x ∈ ctxVars Γ₂ := by
      rw [← mem_ctxVarSet_iff, ← hfv, mem_ctxVarSet_iff]
      exact List.mem_map.mpr ⟨(x, c, A), hm, rfl⟩
    rcases (h.1 x).mp ⟨c, A, List.mem_append_left _ hm⟩ with ⟨c', A', hm'⟩
    rcases List.mem_append.mp hm' with hL | hR
    · exact ⟨c', A', hL⟩
    · exact False.elim ((ctxValid_append_iff.mp hv₂).2.2 x hx2
        (List.mem_map.mpr ⟨(x, c', A'), hR, rfl⟩))
  · rintro ⟨c, A, hm⟩
    have hx1 : x ∈ ctxVars Γ₁ := by
      rw [← mem_ctxVarSet_iff, hfv, mem_ctxVarSet_iff]
      exact List.mem_map.mpr ⟨(x, c, A), hm, rfl⟩
    rcases (h.1 x).mpr ⟨c, A, List.mem_append_left _ hm⟩ with ⟨c', A', hm'⟩
    rcases List.mem_append.mp hm' with hL | hR
    · exact ⟨c', A', hL⟩
    · exact False.elim ((ctxValid_append_iff.mp hv₁).2.2 x hx1
        (List.mem_map.mpr ⟨(x, c', A'), hR, rfl⟩))

lemma ctxUnitRel_split_right {Γ₁ Δ₁ Γ₂ Δ₂ : Ctx chip}
    (h : CtxUnitRel (Γ₁ ++ Δ₁) (Γ₂ ++ Δ₂))
    (hv₁ : CtxValid (Γ₁ ++ Δ₁)) (hv₂ : CtxValid (Γ₂ ++ Δ₂))
    (hfv : ctxVarSet Δ₁ = ctxVarSet Δ₂) : CtxUnitRel Δ₁ Δ₂ := by
  refine ⟨fun x ↦ ?_, fun x c₁ c₂ A₁ A₂ h₁ h₂ ↦
    h.2 x c₁ c₂ A₁ A₂ (List.mem_append_right _ h₁) (List.mem_append_right _ h₂)⟩
  constructor
  · rintro ⟨c, A, hm⟩
    have hx2 : x ∈ ctxVars Δ₂ := by
      rw [← mem_ctxVarSet_iff, ← hfv, mem_ctxVarSet_iff]
      exact List.mem_map.mpr ⟨(x, c, A), hm, rfl⟩
    rcases (h.1 x).mp ⟨c, A, List.mem_append_right _ hm⟩ with ⟨c', A', hm'⟩
    rcases List.mem_append.mp hm' with hL | hR
    · exact False.elim ((ctxValid_append_iff.mp hv₂).2.2 x
        (List.mem_map.mpr ⟨(x, c', A'), hL, rfl⟩) hx2)
    · exact ⟨c', A', hR⟩
  · rintro ⟨c, A, hm⟩
    have hx1 : x ∈ ctxVars Δ₁ := by
      rw [← mem_ctxVarSet_iff, hfv, mem_ctxVarSet_iff]
      exact List.mem_map.mpr ⟨(x, c, A), hm, rfl⟩
    rcases (h.1 x).mpr ⟨c, A, List.mem_append_right _ hm⟩ with ⟨c', A', hm'⟩
    rcases List.mem_append.mp hm' with hL | hR
    · exact False.elim ((ctxValid_append_iff.mp hv₁).2.2 x
        (List.mem_map.mpr ⟨(x, c', A'), hL, rfl⟩) hx1)
    · exact ⟨c', A', hR⟩

lemma ctxUnitRel_split_concat {n : ℕ} {Γs₁ Γs₂ : Fin n → Ctx chip}
    (h : CtxUnitRel (concatCtx Γs₁) (concatCtx Γs₂))
    (hv₁ : CtxValid (concatCtx Γs₁)) (hv₂ : CtxValid (concatCtx Γs₂))
    (hfv : ∀ i, ctxVarSet (Γs₁ i) = ctxVarSet (Γs₂ i)) (i : Fin n) :
    CtxUnitRel (Γs₁ i) (Γs₂ i) := by
  refine ⟨fun x ↦ ?_, fun x c₁ c₂ A₁ A₂ h₁ h₂ ↦
    h.2 x c₁ c₂ A₁ A₂ (mem_concatCtx_iff.mpr ⟨i, h₁⟩) (mem_concatCtx_iff.mpr ⟨i, h₂⟩)⟩
  constructor
  · rintro ⟨c, A, hm⟩
    have hx2 : x ∈ ctxVars (Γs₂ i) := by
      rw [← mem_ctxVarSet_iff, ← hfv i, mem_ctxVarSet_iff]
      exact List.mem_map.mpr ⟨(x, c, A), hm, rfl⟩
    rcases (h.1 x).mp ⟨c, A, mem_concatCtx_iff.mpr ⟨i, hm⟩⟩ with ⟨c', A', hm'⟩
    rcases mem_concatCtx_iff.mp hm' with ⟨j, hj⟩
    have hij : i = j := by
      by_contra hne
      exact ctxValid_concatCtx_disjoint hv₂ hne hx2 (List.mem_map.mpr ⟨(x, c', A'), hj, rfl⟩)
    subst hij
    exact ⟨c', A', hj⟩
  · rintro ⟨c, A, hm⟩
    have hx1 : x ∈ ctxVars (Γs₁ i) := by
      rw [← mem_ctxVarSet_iff, hfv i, mem_ctxVarSet_iff]
      exact List.mem_map.mpr ⟨(x, c, A), hm, rfl⟩
    rcases (h.1 x).mpr ⟨c, A, mem_concatCtx_iff.mpr ⟨i, hm⟩⟩ with ⟨c', A', hm'⟩
    rcases mem_concatCtx_iff.mp hm' with ⟨j, hj⟩
    have hij : i = j := by
      by_contra hne
      exact ctxValid_concatCtx_disjoint hv₁ hne hx1 (List.mem_map.mpr ⟨(x, c', A'), hj, rfl⟩)
    subst hij
    exact ⟨c', A', hj⟩

lemma ctxUnitRel_of_cons {x : Var} {c₁ c₂ : ℤ} {A : Ty chip} {Δ₁ Δ₂ : Ctx chip}
    (h : CtxUnitRel ((x, c₁, A) :: Δ₁) ((x, c₂, A) :: Δ₂))
    (hx₁ : x ∉ ctxVars Δ₁) (hx₂ : x ∉ ctxVars Δ₂) :
    CtxUnitRel Δ₁ Δ₂ := by
  refine ⟨fun v ↦ ?_, fun v k₁ k₂ B₁ B₂ h₁ h₂ ↦
    h.2 v k₁ k₂ B₁ B₂ (List.mem_cons_of_mem _ h₁) (List.mem_cons_of_mem _ h₂)⟩
  constructor
  · rintro ⟨k, B, hm⟩
    have hvx : v ≠ x := fun hEq ↦ hx₁ (hEq ▸ List.mem_map.mpr ⟨(v, k, B), hm, rfl⟩)
    rcases (h.1 v).mp ⟨k, B, List.mem_cons_of_mem _ hm⟩ with ⟨k', B', hm'⟩
    rcases List.mem_cons.mp hm' with hHead | hTail
    · exact False.elim (hvx (Prod.mk.inj hHead).1)
    · exact ⟨k', B', hTail⟩
  · rintro ⟨k, B, hm⟩
    have hvx : v ≠ x := fun hEq ↦ hx₂ (hEq ▸ List.mem_map.mpr ⟨(v, k, B), hm, rfl⟩)
    rcases (h.1 v).mpr ⟨k, B, List.mem_cons_of_mem _ hm⟩ with ⟨k', B', hm'⟩
    rcases List.mem_cons.mp hm' with hHead | hTail
    · exact False.elim (hvx (Prod.mk.inj hHead).1)
    · exact ⟨k', B', hTail⟩

lemma fvSet_eq_ctxVarSet_letPair {Δ : Ctx chip} {t : Term chip} {A B C : Ty chip}
    {d : ℤ} {x y : Var} (hx : x ∉ Term.fvSet t) (hy : y ∉ Term.fvSet t)
    (hxΔ : x ∉ ctxVars Δ) (hyΔ : y ∉ ctxVars Δ)
    (Dt : Deriv chip ((x, d, A) :: (y, d, B) :: Δ) (Term.open2 t (.fvar x) (.fvar y)) C) :
    Term.fvSet t = ctxVarSet Δ := by
  ext v
  have hm : v ∈ Term.fvSet (Term.open2 t (.fvar x) (.fvar y)) ↔
      v ∈ ctxVarSet ((x, d, A) :: (y, d, B) :: Δ) := by
    rw [Dt.fvSet_eq_ctxVarSet]
  by_cases hvx : v = x
  · subst hvx; simp [hx, hxΔ]
  · by_cases hvy : v = y
    · subst hvy; simp [hy, hyΔ]
    · simp only [← Term.mem_fvMultiset_iff, Term.open2_eq, Term.fvMultiset_openRec_fvar,
        Multiset.mem_add, Multiset.mem_replicate, mem_ctxVarSet_iff, ctxVars_cons,
        List.mem_cons, hvx, hvy, false_or, and_false, or_false] at hm ⊢
      exact hm

lemma fvSet_eq_ctxVarSet_letBox {Δ : Ctx chip} {t : Term chip} {A B : Ty chip}
    {e : ℤ} {x : Var} (hx : x ∉ Term.fvSet t) (hxΔ : x ∉ ctxVars Δ)
    (Dt : Deriv chip ((x, e, A) :: Δ) (Term.open1 t (.fvar x)) B) :
    Term.fvSet t = ctxVarSet Δ := by
  ext v
  have hm : v ∈ Term.fvSet (Term.open1 t (.fvar x)) ↔ v ∈ ctxVarSet ((x, e, A) :: Δ) := by
    rw [Dt.fvSet_eq_ctxVarSet]
  by_cases hvx : v = x
  · subst hvx; simp [hx, hxΔ]
  · simp only [← Term.mem_fvMultiset_iff, Term.open1_eq, Term.fvMultiset_openRec_fvar,
      Multiset.mem_add, Multiset.mem_replicate, mem_ctxVarSet_iff, ctxVars_cons,
      List.mem_cons, hvx, false_or, and_false, or_false] at hm ⊢
    exact hm

lemma mkPairPerm {t : Term chip} {Δ : Ctx chip} {x₁ y₁ x₂ y₂ : Var}
    (hxy₁ : x₁ ≠ y₁) (hxy₂ : x₂ ≠ y₂)
    (hx₁ : x₁ ∉ Term.fvSet t) (hy₁ : y₁ ∉ Term.fvSet t)
    (hx₂ : x₂ ∉ Term.fvSet t) (hy₂ : y₂ ∉ Term.fvSet t)
    (hx₁Δ : x₁ ∉ ctxVars Δ) (hy₁Δ : y₁ ∉ ctxVars Δ)
    (hx₂Δ : x₂ ∉ ctxVars Δ) (hy₂Δ : y₂ ∉ ctxVars Δ) :
    ∃ σ : Equiv.Perm Var,
      σ x₂ = x₁ ∧ σ y₂ = y₁ ∧ Term.rename σ t = t ∧ renameCtx σ Δ = Δ := by
  let avoid : Finset Var := Term.fvSet t ∪ ctxVarSet Δ ∪ {x₁, y₁, x₂, y₂}
  let w₁ : Var := freshVar avoid
  have hw₁ : w₁ ∉ avoid := freshVar_notMem avoid
  let w₂ : Var := freshVar (insert w₁ avoid)
  have hw₂ : w₂ ∉ insert w₁ avoid := freshVar_notMem (insert w₁ avoid)
  have hw12 : w₁ ≠ w₂ := fun h ↦ hw₂ (by simp [h])
  let σ₁ : Equiv.Perm Var := (Equiv.swap x₂ w₁).trans (Equiv.swap y₂ w₂)
  let σ₂ : Equiv.Perm Var := (Equiv.swap w₁ x₁).trans (Equiv.swap w₂ y₁)
  let σ : Equiv.Perm Var := σ₁.trans σ₂
  have hσ_x₂ : σ x₂ = x₁ := by
    have hw₁_ne_y₂ : w₁ ≠ y₂ := fun h ↦ hw₁ (by simp [avoid, h])
    have hx₁_ne_w₂ : x₁ ≠ w₂ := fun h ↦ hw₂ (by simp [avoid, h])
    simp [σ, σ₁, σ₂, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hw₁_ne_y₂ hw12,
      Equiv.swap_apply_of_ne_of_ne hx₁_ne_w₂ hxy₁]
  have hσ_y₂ : σ y₂ = y₁ := by
    have hy₂_ne_w₁ : y₂ ≠ w₁ := fun h ↦ hw₁ (by simp [avoid, h])
    have hw₂_ne_x₁ : w₂ ≠ x₁ := fun h ↦ hw₂ (by simp [avoid, h])
    simp [σ, σ₁, σ₂, Equiv.swap_apply_of_ne_of_ne hxy₂.symm hy₂_ne_w₁, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hw12.symm hw₂_ne_x₁]
  have hσ_fix : ∀ v, v ∉ ({x₁, y₁, x₂, y₂, w₁, w₂} : Finset Var) → σ v = v := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    rcases hv with ⟨h1, h2, h3, h4, h5, h6⟩
    simp [σ, σ₁, σ₂, Equiv.swap_apply_of_ne_of_ne h3 h5, Equiv.swap_apply_of_ne_of_ne h4 h6,
      Equiv.swap_apply_of_ne_of_ne h5 h1, Equiv.swap_apply_of_ne_of_ne h6 h2]
  have hσ_t : Term.rename σ t = t := by
    apply Term.rename_eq_self
    intro v hv
    apply hσ_fix
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ hx₁ (h ▸ hv), fun h ↦ hy₁ (h ▸ hv), fun h ↦ hx₂ (h ▸ hv),
      fun h ↦ hy₂ (h ▸ hv), fun h ↦ hw₁ (by simp [avoid, h ▸ hv]),
      fun h ↦ hw₂ (by simp [avoid, h ▸ hv])⟩
  have hσ_Δ : renameCtx σ Δ = Δ := by
    apply renameCtx_eq_self
    intro v hv
    apply hσ_fix
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ hx₁Δ (h ▸ hv), fun h ↦ hy₁Δ (h ▸ hv), fun h ↦ hx₂Δ (h ▸ hv),
      fun h ↦ hy₂Δ (h ▸ hv), fun h ↦ hw₁ (by simp [avoid, h ▸ hv]),
      fun h ↦ hw₂ (by simp [avoid, h ▸ hv])⟩
  exact ⟨σ, hσ_x₂, hσ_y₂, hσ_t, hσ_Δ⟩

/-! ### `Deriv.nonUnit_grade_unique` -/

private lemma ctxSameTypes_shift_pair {Γ₁ Γ₂ : Ctx chip} (d₁ d₂ : ℤ)
    (hsame : HasType.CtxSameTypes Γ₁ Γ₂) :
    HasType.CtxSameTypes (shiftCtx d₁ Γ₁) (shiftCtx d₂ Γ₂) := by
  intro v T
  constructor
  · rintro ⟨c, hc⟩
    rcases List.mem_map.mp hc with ⟨⟨v', c', T'⟩, hm, heq⟩
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    rcases (hsame v' T').mp ⟨c', hm⟩ with ⟨c'', hm''⟩
    exact ⟨d₂ + c'', List.mem_map.mpr ⟨(v', c'', T'), hm'', rfl⟩⟩
  · rintro ⟨c, hc⟩
    rcases List.mem_map.mp hc with ⟨⟨v', c', T'⟩, hm, heq⟩
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    rcases (hsame v' T').mpr ⟨c', hm⟩ with ⟨c'', hm''⟩
    exact ⟨d₁ + c'', List.mem_map.mpr ⟨(v', c'', T'), hm'', rfl⟩⟩

private lemma nonUnit_grade_unique_aux :
    ∀ n : ℕ, ∀ {Γ₁ Γ₂ : Ctx chip} {t : Term chip} {A₁ A₂ : Ty chip}
      (D₁ : Deriv chip Γ₁ t A₁) (D₂ : Deriv chip Γ₂ t A₂),
      D₁.size + D₂.size ≤ n → HasType.CtxSameTypes Γ₁ Γ₂ → CtxUnitRel Γ₁ Γ₂
  | 0, _, _, _, _, _, D₁, _, hsz, _ => by
    have : 1 ≤ D₁.size := by cases D₁ <;> simp
    omega
  | n + 1, _, _, _, _, _, D₁, D₂, hsz, hsame =>
    match D₁, D₂ with
    | @Deriv.exchange _ Γ₁a Γ₁b x y d e A B _ _ D₁', D₂ => by
      have hp : (Γ₁a ++ (y, e, B) :: (x, d, A) :: Γ₁b).Perm
          (Γ₁a ++ (x, d, A) :: (y, e, B) :: Γ₁b) :=
        (List.Perm.swap (x, d, A) (y, e, B) Γ₁b).append_left Γ₁a
      have hsame' := ctxSameTypes_trans (ctxSameTypes_of_perm hp.symm) hsame
      have hrec := nonUnit_grade_unique_aux n D₁' D₂ (by simp at hsz; omega) hsame'
      exact ctxUnitRel_trans (ctxUnitRel_of_perm hp (Deriv.exchange D₁').ctxValid) hrec
    | D₁, @Deriv.exchange _ Γ₂a Γ₂b x y d e A B _ _ D₂' => by
      have hp : (Γ₂a ++ (y, e, B) :: (x, d, A) :: Γ₂b).Perm
          (Γ₂a ++ (x, d, A) :: (y, e, B) :: Γ₂b) :=
        (List.Perm.swap (x, d, A) (y, e, B) Γ₂b).append_left Γ₂a
      have hsame' := ctxSameTypes_trans hsame (ctxSameTypes_of_perm hp)
      have hrec := nonUnit_grade_unique_aux n D₁ D₂' (by simp at hsz; omega) hsame'
      exact ctxUnitRel_trans hrec (ctxUnitRel_of_perm hp.symm D₂'.ctxValid)
    | .var x A₁, .var _ A₂ => by
      have hA : A₁ = A₂ := HasType.type_unique ⟨Deriv.var x A₁⟩ ⟨Deriv.var x A₂⟩ hsame
      subst hA
      exact ctxUnitRel_refl [(x, 0, A₁)] (Deriv.var x A₁).ctxValid
    | .unit, .unit => ctxUnitRel_refl [] Deriv.unit.ctxValid
    | @Deriv.letUnit _ Γ₁ Δ₁ _ _ _ d₁ Ds₁ Dt₁ hv₁,
      @Deriv.letUnit _ Γ₂ Δ₂ _ _ _ d₂ Ds₂ Dt₂ hv₂ => by
      have hfv_s : ctxVarSet Γ₁ = ctxVarSet Γ₂ := by
        rw [← Ds₁.fvSet_eq_ctxVarSet, Ds₂.fvSet_eq_ctxVarSet]
      have hfv_t : ctxVarSet Δ₁ = ctxVarSet Δ₂ := by
        rw [← Dt₁.fvSet_eq_ctxVarSet, Dt₂.fvSet_eq_ctxVarSet]
      have hsame_s := ctxSameTypes_split_left hsame hv₁ hv₂ hfv_s
      have hsame_t := ctxSameTypes_split_right hsame hv₁ hv₂ hfv_t
      have hr_t := nonUnit_grade_unique_aux n Dt₁ Dt₂ (by simp at hsz; omega) hsame_t
      have hShU : ∀ entry ∈ shiftCtx d₁ Γ₁, IsUnitLike entry.2.2 := fun entry he ↦ by
        rcases List.mem_map.mp he with ⟨⟨v, c, T⟩, hm, rfl⟩
        exact Ds₁.ctxUnitLike isUnitLike_unit (v, c, T) hm
      have hr_s := ctxUnitRel_unitLike (ctxValid_append_iff.mp hv₁).1
        (ctxSameTypes_shift_pair d₁ d₂ hsame_s) hShU
      exact ctxUnitRel_append hr_s hr_t hv₂
    | .gate g Γs₁ _ Ds₁ hv₁, .gate _ Γs₂ _ Ds₂ hv₂ => by
      have hfv : ∀ i, ctxVarSet (Γs₁ i) = ctxVarSet (Γs₂ i) := fun i ↦ by
        rw [← (Ds₁ i).fvSet_eq_ctxVarSet, (Ds₂ i).fvSet_eq_ctxVarSet]
      apply ctxUnitRel_concatCtx _ hv₂
      intro i
      have hsame_i := ctxSameTypes_split_concat hsame hv₁ hv₂ hfv i
      have hle1 : (Ds₁ i).size ≤ ∑ j, (Ds₁ j).size :=
        Finset.single_le_sum (f := fun j ↦ (Ds₁ j).size) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
      have hle2 : (Ds₂ i).size ≤ ∑ j, (Ds₂ j).size :=
        Finset.single_le_sum (f := fun j ↦ (Ds₂ j).size) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
      have hrec := nonUnit_grade_unique_aux n (Ds₁ i) (Ds₂ i)
        (by simp at hsz; omega) hsame_i
      exact ctxUnitRel_shift (-(chip.duration g : ℤ)) hrec
    | @Deriv.pair _ Γ₁ Δ₁ _ _ _ _ Ds₁ Dt₁ hv₁, @Deriv.pair _ Γ₂ Δ₂ _ _ _ _ Ds₂ Dt₂ hv₂ => by
      have hfv_s : ctxVarSet Γ₁ = ctxVarSet Γ₂ := by
        rw [← Ds₁.fvSet_eq_ctxVarSet, Ds₂.fvSet_eq_ctxVarSet]
      have hfv_t : ctxVarSet Δ₁ = ctxVarSet Δ₂ := by
        rw [← Dt₁.fvSet_eq_ctxVarSet, Dt₂.fvSet_eq_ctxVarSet]
      have hsame0 : HasType.CtxSameTypes (shiftCtx 0 Γ₁ ++ Δ₁) (shiftCtx 0 Γ₂ ++ Δ₂) := by
        simpa [shiftCtx_zero] using hsame
      have hv1' : CtxValid (shiftCtx 0 Γ₁ ++ Δ₁) := by simpa [shiftCtx_zero] using hv₁
      have hv2' : CtxValid (shiftCtx 0 Γ₂ ++ Δ₂) := by simpa [shiftCtx_zero] using hv₂
      have hsame_s := ctxSameTypes_split_left hsame0 hv1' hv2' hfv_s
      have hsame_t := ctxSameTypes_split_right hsame0 hv1' hv2' hfv_t
      exact ctxUnitRel_append
        (nonUnit_grade_unique_aux n Ds₁ Ds₂ (by simp at hsz; omega) hsame_s)
        (nonUnit_grade_unique_aux n Dt₁ Dt₂ (by simp at hsz; omega) hsame_t)
        hv₂
    | @Deriv.letPair _ Γ₁ Δ₁ _ t A₁' B₁' _ d₁ x₁ y₁ hxy₁ hx₁ hy₁ hxΔ₁ hyΔ₁ Ds₁ Dt₁ hv₁,
      @Deriv.letPair _ Γ₂ Δ₂ _ _ A₂' B₂' _ d₂ x₂ y₂ hxy₂ hx₂ hy₂ hxΔ₂ hyΔ₂ Ds₂ Dt₂ hv₂ => by
      have hfv_s : ctxVarSet Γ₁ = ctxVarSet Γ₂ := by
        rw [← Ds₁.fvSet_eq_ctxVarSet, Ds₂.fvSet_eq_ctxVarSet]
      have hfv_t : ctxVarSet Δ₁ = ctxVarSet Δ₂ := by
        rw [← fvSet_eq_ctxVarSet_letPair hx₁ hy₁ hxΔ₁ hyΔ₁ Dt₁,
          fvSet_eq_ctxVarSet_letPair hx₂ hy₂ hxΔ₂ hyΔ₂ Dt₂]
      have hsame_s := ctxSameTypes_split_left hsame hv₁ hv₂ hfv_s
      have hsame_t := ctxSameTypes_split_right hsame hv₁ hv₂ hfv_t
      have hAB : Ty.tensor A₁' B₁' = Ty.tensor A₂' B₂' :=
        HasType.type_unique ⟨Ds₁⟩ ⟨Ds₂⟩ hsame_s
      injection hAB with hAeq hBeq; subst hAeq; subst hBeq
      have hx₁Δ₂ : x₁ ∉ ctxVars Δ₂ := by
        rw [← mem_ctxVarSet_iff, ← hfv_t, mem_ctxVarSet_iff]; exact hxΔ₁
      have hy₁Δ₂ : y₁ ∉ ctxVars Δ₂ := by
        rw [← mem_ctxVarSet_iff, ← hfv_t, mem_ctxVarSet_iff]; exact hyΔ₁
      rcases mkPairPerm hxy₁ hxy₂ hx₁ hy₁ hx₂ hy₂ hx₁Δ₂ hy₁Δ₂ hxΔ₂ hyΔ₂ with
        ⟨σ, hσx, hσy, hσt, hσΔ⟩
      have hCtx2 : renameCtx σ ((x₂, d₂, A₁') :: (y₂, d₂, B₁') :: Δ₂) =
          (x₁, d₂, A₁') :: (y₁, d₂, B₁') :: Δ₂ := by
        rw [renameCtx_cons, renameCtx_cons, hσx, hσy, hσΔ]
      have hTerm2 : Term.rename σ (Term.open2 t (.fvar x₂) (.fvar y₂)) =
          Term.open2 t (.fvar x₁) (.fvar y₁) := by
        simpa [hσt, hσx, hσy] using Term.rename_open2 σ t (.fvar x₂) (.fvar y₂)
      let Dt₂' : Deriv chip ((x₁, d₂, A₁') :: (y₁, d₂, B₁') :: Δ₂)
          (Term.open2 t (.fvar x₁) (.fvar y₁)) _ :=
        castDeriv hCtx2 hTerm2 (renameDeriv σ Dt₂)
      have hsame_dt : HasType.CtxSameTypes ((x₁, d₁, A₁') :: (y₁, d₁, B₁') :: Δ₁)
          ((x₁, d₂, A₁') :: (y₁, d₂, B₁') :: Δ₂) := by
        intro v T
        by_cases hvx : v = x₁
        · subst hvx
          have h1 : ∀ d', (v, d', T) ∉ Δ₁ := fun d' hm ↦
            hxΔ₁ (List.mem_map.mpr ⟨(v, d', T), hm, rfl⟩)
          have h2 : ∀ d', (v, d', T) ∉ Δ₂ := fun d' hm ↦
            hx₁Δ₂ (List.mem_map.mpr ⟨(v, d', T), hm, rfl⟩)
          simp [h1, h2, hxy₁]
        · by_cases hvy : v = y₁
          · subst hvy
            have h1 : ∀ d', (v, d', T) ∉ Δ₁ := fun d' hm ↦
              hyΔ₁ (List.mem_map.mpr ⟨(v, d', T), hm, rfl⟩)
            have h2 : ∀ d', (v, d', T) ∉ Δ₂ := fun d' hm ↦
              hy₁Δ₂ (List.mem_map.mpr ⟨(v, d', T), hm, rfl⟩)
            simp [h1, h2, Ne.symm hxy₁]
          · simpa [List.mem_cons, hvx, hvy] using hsame_t v T
      have hsz' : Dt₁.size + Dt₂'.size ≤ n := by
        have hEqSz : Dt₂'.size = Dt₂.size :=
          (size_castDeriv hCtx2 hTerm2 (renameDeriv σ Dt₂)).trans (size_renameDeriv σ Dt₂)
        simp at hsz; omega
      have hr_dt := nonUnit_grade_unique_aux n Dt₁ Dt₂' hsz' hsame_dt
      have hr_t : CtxUnitRel Δ₁ Δ₂ :=
        ctxUnitRel_of_cons
          (ctxUnitRel_of_cons hr_dt (by simp [ctxVars_cons, hxy₁, hxΔ₁])
            (by simp [ctxVars_cons, hxy₁, hx₁Δ₂]))
          hyΔ₁ hy₁Δ₂
      by_cases hU : IsUnitLike (Ty.tensor A₁' B₁')
      · have hShU : ∀ entry ∈ shiftCtx d₁ Γ₁, IsUnitLike entry.2.2 := fun entry he ↦ by
          rcases List.mem_map.mp he with ⟨⟨v, c, T⟩, hm, rfl⟩
          exact Ds₁.ctxUnitLike hU (v, c, T) hm
        exact ctxUnitRel_append (ctxUnitRel_unitLike (ctxValid_append_iff.mp hv₁).1
          (ctxSameTypes_shift_pair d₁ d₂ hsame_s) hShU) hr_t hv₂
      · have hd : d₁ = d₂ := by
          rw [isUnitLike_tensor_iff, not_and_or] at hU
          rcases hU with hA | hB
          · exact (hr_dt.2 x₁ d₁ d₂ A₁' A₁' List.mem_cons_self List.mem_cons_self).2 hA
          · exact (hr_dt.2 y₁ d₁ d₂ B₁' B₁'
              (List.mem_cons_of_mem _ List.mem_cons_self)
              (List.mem_cons_of_mem _ List.mem_cons_self)).2 hB
        subst hd
        have hr_s := nonUnit_grade_unique_aux n Ds₁ Ds₂
          (by simp at hsz; omega) hsame_s
        exact ctxUnitRel_append (ctxUnitRel_shift d₁ hr_s) hr_t hv₂
    | @Deriv.box _ _ _ _ d Dt₁, @Deriv.box _ _ _ _ _ Dt₂ => by
      have hsame' := ctxSameTypes_of_shift hsame
      exact ctxUnitRel_shift d
        (nonUnit_grade_unique_aux n Dt₁ Dt₂ (by simp at hsz; omega) hsame')
    | @Deriv.letBox _ Γ₁ Δ₁ _ t A₁' _ d e₁ x₁ hx₁ hxΔ₁ Ds₁ Dt₁ hv₁,
      @Deriv.letBox _ Γ₂ Δ₂ _ _ A₂' _ _ e₂ x₂ hx₂ hxΔ₂ Ds₂ Dt₂ hv₂ => by
      have hfv_s : ctxVarSet Γ₁ = ctxVarSet Γ₂ := by
        rw [← Ds₁.fvSet_eq_ctxVarSet, Ds₂.fvSet_eq_ctxVarSet]
      have hfv_t : ctxVarSet Δ₁ = ctxVarSet Δ₂ := by
        rw [← fvSet_eq_ctxVarSet_letBox hx₁ hxΔ₁ Dt₁,
          fvSet_eq_ctxVarSet_letBox hx₂ hxΔ₂ Dt₂]
      have hsame_s := ctxSameTypes_split_left hsame hv₁ hv₂ hfv_s
      have hsame_t := ctxSameTypes_split_right hsame hv₁ hv₂ hfv_t
      have hBox : Ty.box d A₁' = Ty.box d A₂' := HasType.type_unique ⟨Ds₁⟩ ⟨Ds₂⟩ hsame_s
      injection hBox with _ hAeq; subst hAeq
      have hx₁Δ₂ : x₁ ∉ ctxVars Δ₂ := by
        rw [← mem_ctxVarSet_iff, ← hfv_t, mem_ctxVarSet_iff]; exact hxΔ₁
      let σ : Equiv.Perm Var := Equiv.swap x₂ x₁
      have hσt : Term.rename σ t = t := Term.rename_eq_self fun v hv ↦
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx₂ (h ▸ hv)) (fun h ↦ hx₁ (h ▸ hv))
      have hσΔ : renameCtx σ Δ₂ = Δ₂ := renameCtx_eq_self fun v hv ↦
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ hxΔ₂ (h ▸ hv)) (fun h ↦ hx₁Δ₂ (h ▸ hv))
      have hCtx2 : renameCtx σ ((x₂, e₂, A₁') :: Δ₂) = (x₁, e₂, A₁') :: Δ₂ := by
        rw [renameCtx_cons, Equiv.swap_apply_left, hσΔ]
      have hTerm2 : Term.rename σ (Term.open1 t (.fvar x₂)) = Term.open1 t (.fvar x₁) := by
        simpa [hσt, σ, Equiv.swap_apply_left] using
          Term.rename_open1 σ t (.fvar x₂)
      let Dt₂' : Deriv chip ((x₁, e₂, A₁') :: Δ₂) (Term.open1 t (.fvar x₁)) _ :=
        castDeriv hCtx2 hTerm2 (renameDeriv σ Dt₂)
      have hsame_dt : HasType.CtxSameTypes ((x₁, e₁, A₁') :: Δ₁) ((x₁, e₂, A₁') :: Δ₂) := by
        intro v T
        by_cases hvx : v = x₁
        · subst hvx
          have h1 : ∀ g', (v, g', T) ∉ Δ₁ := fun g' hm ↦
            hxΔ₁ (List.mem_map.mpr ⟨(v, g', T), hm, rfl⟩)
          have h2 : ∀ g', (v, g', T) ∉ Δ₂ := fun g' hm ↦
            hx₁Δ₂ (List.mem_map.mpr ⟨(v, g', T), hm, rfl⟩)
          simp [h1, h2]
        · simpa [List.mem_cons, hvx] using hsame_t v T
      have hsz' : Dt₁.size + Dt₂'.size ≤ n := by
        have hEqSz : Dt₂'.size = Dt₂.size :=
          (size_castDeriv hCtx2 hTerm2 (renameDeriv σ Dt₂)).trans (size_renameDeriv σ Dt₂)
        simp at hsz; omega
      have hr_dt := nonUnit_grade_unique_aux n Dt₁ Dt₂' hsz' hsame_dt
      have hr_t : CtxUnitRel Δ₁ Δ₂ := ctxUnitRel_of_cons hr_dt hxΔ₁ hx₁Δ₂
      by_cases hU : IsUnitLike A₁'
      · have hBoxU : IsUnitLike (.box d A₁') := isUnitLike_box_iff.mpr hU
        have hShU : ∀ entry ∈ shiftCtx (e₁ - d) Γ₁, IsUnitLike entry.2.2 := fun entry he ↦ by
          rcases List.mem_map.mp he with ⟨⟨v, c, T⟩, hm, rfl⟩
          exact Ds₁.ctxUnitLike hBoxU (v, c, T) hm
        exact ctxUnitRel_append (ctxUnitRel_unitLike (ctxValid_append_iff.mp hv₁).1
          (ctxSameTypes_shift_pair (e₁ - d) (e₂ - d) hsame_s) hShU) hr_t hv₂
      · have he : e₁ = e₂ :=
          (hr_dt.2 x₁ e₁ e₂ A₁' A₁' List.mem_cons_self List.mem_cons_self).2 hU
        subst he
        have hr_s := nonUnit_grade_unique_aux n Ds₁ Ds₂
          (by simp at hsz; omega) hsame_s
        exact ctxUnitRel_append (ctxUnitRel_shift (e₁ - d) hr_s) hr_t hv₂

/-- Any two typing derivations of the same term under contexts with the same variable types
automatically agree on the grades of all non-unit-like variables. -/
theorem Deriv.nonUnit_grade_unique {Γ₁ Γ₂ : Ctx chip} {t : Term chip} {A₁ A₂ : Ty chip}
    (D₁ : Deriv chip Γ₁ t A₁) (D₂ : Deriv chip Γ₂ t A₂)
    (hsame : HasType.CtxSameTypes Γ₁ Γ₂) : CtxUnitRel Γ₁ Γ₂ :=
  nonUnit_grade_unique_aux (D₁.size + D₂.size) D₁ D₂ le_rfl hsame

end Papers.arxiv_2510_03130
