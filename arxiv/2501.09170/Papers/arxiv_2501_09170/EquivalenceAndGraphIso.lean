module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linda Green, Yadunand Sreelesh, Saanvi
   Arora, "Enumeration formulas for (3, 6)-fullerenes", arXiv:2501.09170 (v3),
   https://arxiv.org/abs/2501.09170, DOI: https://doi.org/10.61091/ars167-01. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09170.GridAutomorphisms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 2.1 (Signature Equivalence) and Section 8 (Graph Isomorphism Equivalence)

Formalizes Theorem 2.1 (`main.tex:182-186`) and Section 8 graph isomorphism equivalence
(`main.tex:597-610`) of `arXiv:2501.09170v3`: `orientedTrihexIso_iff_sigEquiv`,
`OrientedTrihexClass`, `trihexEquivOrientedTrihexClass`, `IsGodseyeSig`, `SameSideAtEdge`, and
`sig_graphIso_imp_sigEquiv_or_mirror`. Standard Lean axioms only.
-/

public section
namespace Papers.arxiv_2501_09170
open scoped Papers.arxiv_2501_09170

private lemma exists_trihexRep (sig : Signature) (x : TrihexVertex sig) :
    ∃ v : HexGridVertex, trihexVertexMk sig v = x := Quotient.inductionOn x fun v => ⟨v, rfl⟩
private lemma hexNbr_translate (w : HexCoord) (k : Fin 3) (z : HexGridVertex) :
    hexNbr k (hexTranslateGraphIso w z) = hexTranslateGraphIso w (hexNbr k z) := by
  have hn := hexTranslateGraphIso_nbr w z
  fin_cases k <;> [exact hn.1.symm; exact hn.2.1.symm; exact hn.2.2.symm]
private lemma trihexNbr_involutive (sig : Signature) (i : Fin 3) (x : TrihexVertex sig) :
    trihexNbr sig i (trihexNbr sig i x) = x := by
  obtain ⟨⟨⟨u, k⟩, b⟩, rfl⟩ := exists_trihexRep sig x; rw [trihexNbr_mk, trihexNbr_mk]
  congr 1; fin_cases i <;> cases b <;> ext <;>
    simp only [hexNbr_mk_zero, hexNbr_mk_one, hexNbr_mk_two, hexNbr0_false, hexNbr0_true,
      hexNbr1_false, hexNbr1_true, hexNbr2_false, hexNbr2_true] <;> omega
private lemma trihexVertexMk_eq_iff (sig : Signature) (x y : HexGridVertex) :
    trihexVertexMk sig x = trihexVertexMk sig y ↔ ∃ w ∈ specialLattice sig,
      x = ((y.1.1 + 2 * w.1, y.1.2 + 2 * w.2), y.2) ∨
      x = ((2 * w.1 - y.1.1, 2 * w.2 - y.1.2 - 1), !y.2) := by
  have hht : ∀ w v, ((hexHalfTurn (0, 0)).trans (hexTranslate (2 * w.1, 2 * w.2)))
      (hexVertexPoint v) = hexHalfTurn w (hexVertexPoint v) := fun w v => by
    ext r; fin_cases r <;> simp [hexTranslate_apply, hexHalfTurn_apply] <;> ring
  refine ⟨fun h => ?_, ?_⟩
  · rcases Quotient.exact h with ⟨g, hg⟩
    have hp : hexVertexPoint x = g.1 (hexVertexPoint y) := by
      change g • y = x at hg; rw [← hg, smul_hexGridVertex_def, hexVertexPoint_actHexGridVertex]
    rcases (mem_orbifoldGroup_iff sig g.1).mp g.2 with ⟨w, hw, h1 | h2⟩
    · rw [h1, hexTranslate_hexVertexPoint] at hp
      exact ⟨w, hw, Or.inl (hexVertexPoint_injective hp)⟩
    · rw [h2, hht, hexHalfTurn_hexVertexPoint] at hp
      exact ⟨w, hw, Or.inr (hexVertexPoint_injective hp)⟩
  · rintro ⟨w, hw, rfl | rfl⟩
    · exact Quotient.sound ⟨⟨_, (mem_orbifoldGroup_iff sig _).mpr ⟨w, hw, Or.inl rfl⟩⟩,
        hexVertexPoint_injective
          (by dsimp; rw [hexVertexPoint_actHexGridVertex, hexTranslate_hexVertexPoint])⟩
    · exact Quotient.sound ⟨⟨_, (mem_orbifoldGroup_iff sig _).mpr ⟨w, hw, Or.inr rfl⟩⟩,
        hexVertexPoint_injective
          (by dsimp; rw [hexVertexPoint_actHexGridVertex, hht, hexHalfTurn_hexVertexPoint])⟩
private lemma trihexNbr_inj (sig : Signature) (x : TrihexVertex sig) {i₁ i₂ : Fin 3}
    (h : trihexNbr sig i₁ x = trihexNbr sig i₂ x) : i₁ = i₂ := by
  obtain ⟨⟨⟨u, k⟩, b⟩, rfl⟩ := exists_trihexRep sig x
  rw [trihexNbr_mk, trihexNbr_mk, trihexVertexMk_eq_iff] at h; rcases h with ⟨w, _, h1 | h2⟩
  · fin_cases i₁ <;> fin_cases i₂ <;> cases b <;>
      simp only [hexNbr_mk_zero, hexNbr_mk_one, hexNbr_mk_two, hexNbr0_false, hexNbr0_true,
        hexNbr1_false, hexNbr1_true, hexNbr2_false, hexNbr2_true, Prod.ext_iff] at h1 <;>
      first | rfl | omega
  · have hb := congrArg Prod.snd h2
    fin_cases i₁ <;> fin_cases i₂ <;> cases b <;>
      simp only [hexNbr_mk_zero, hexNbr_mk_one, hexNbr_mk_two, hexNbr0_false, hexNbr0_true,
        hexNbr1_false, hexNbr1_true, hexNbr2_false, hexNbr2_true,
        Bool.not_false, Bool.not_true] at hb <;>
      cases hb
private lemma trihexVertexMk_halfTurn_eq_iff (sig : Signature) (w : HexCoord) (v : HexGridVertex) :
    trihexVertexMk sig ((2 * w.1 - v.1.1, 2 * w.2 - v.1.2 - 1), !v.2) =
      trihexVertexMk sig v ↔ w ∈ specialLattice sig := by
  rw [trihexVertexMk_eq_iff]; refine ⟨fun ⟨w', hw', h⟩ => ?_, fun hw => ⟨w, hw, Or.inr rfl⟩⟩
  rcases h with h1 | h2
  · have hb := congrArg Prod.snd h1; cases v.2 <;> simp at hb
  · have h1 := congrArg (fun z : HexGridVertex => z.1.1) h2
    have h2' := congrArg (fun z : HexGridVertex => z.1.2) h2
    dsimp at h1 h2'; rwa [show w = w' from Prod.ext (by omega) (by omega)]
private lemma exists_false_rep (sig : Signature) (x : TrihexVertex sig) :
    ∃ c : HexCoord, x = trihexVertexMk sig (c, false) := by
  obtain ⟨⟨c, b⟩, rfl⟩ := exists_trihexRep sig x; cases b
  · exact ⟨c, rfl⟩
  · refine ⟨(-c.1, -c.2 - 1), ?_⟩
    have h := (trihexVertexMk_halfTurn_eq_iff sig (0, 0) ((-c.1, -c.2 - 1), false)).mpr (zero_mem _)
    rwa [show ((2 * (0 : ℤ) - -c.1, 2 * (0 : ℤ) - (-c.2 - 1) - 1), !false) = (c, true) by
      ext <;> simp] at h
private lemma hexGrid_all_of_step (P : HexGridVertex → Prop) (h0 : P ((0, 0), false))
    (hs0 : ∀ v, P v → P (hexNbr0 v)) (hs1 : ∀ v, P v → P (hexNbr1 v))
    (hs2 : ∀ v, P v → P (hexNbr2 v)) : ∀ v : HexGridVertex, P v := by
  have hu : ∀ u : ℤ, P ((u, 0), false) := fun u => Int.induction_on (motive := fun u =>
      P ((u, 0), false)) u h0 (fun m ih => (by simp : hexNbr0 (hexNbr2 ((m, 0), false)) =
      (((m : ℤ) + 1, 0), false)) ▸ hs0 _ (hs2 _ ih)) (fun m ih => (by simp : hexNbr2 (hexNbr0
      ((-m, 0), false)) = ((-(m : ℤ) - 1, 0), false)) ▸ hs2 _ (hs0 _ ih))
  have huk : ∀ k u : ℤ, P ((u, k), false) := fun k => Int.induction_on (motive := fun k =>
      ∀ u : ℤ, P ((u, k), false)) k hu (fun m ih u => (by simp : hexNbr1 (hexNbr0
      ((u + 1, m), false)) = ((u, (m : ℤ) + 1), false)) ▸ hs1 _ (hs0 _ (ih _))) (fun m ih u =>
      (by simp : hexNbr0 (hexNbr1 ((u - 1, -m), false)) = ((u, -(m : ℤ) - 1), false)) ▸
      hs0 _ (hs1 _ (ih _)))
  rintro ⟨⟨u, k⟩, b⟩; cases b with | false => exact huk k u | true => exact hs0 _ (huk k u)

/-! ### Part 1: Theorem 2.1 — Equivalent Trihexes iff Equivalent Signatures -/

/-- Graph isomorphism `trihexGraph sig₁ ≃g trihexGraph sig₂` preserving counterclockwise order. -/
@[expose] def IsOrientationPreservingTrihexIso (sig₁ sig₂ : Signature)
    (e : trihexGraph sig₁ ≃g trihexGraph sig₂) : Prop :=
  ∀ x : TrihexVertex sig₁,
    IsCyclicShift3 (e (trihexNbr0 sig₁ x), e (trihexNbr1 sig₁ x), e (trihexNbr2 sig₁ x))
      (trihexNbr0 sig₂ (e x), trihexNbr1 sig₂ (e x), trihexNbr2 sig₂ (e x))

/-- Graph isomorphism `trihexGraph sig₁ ≃g trihexGraph sig₂` reversing cyclic order. -/
@[expose] def IsOrientationReversingTrihexIso (sig₁ sig₂ : Signature)
    (e : trihexGraph sig₁ ≃g trihexGraph sig₂) : Prop :=
  ∀ x : TrihexVertex sig₁,
    IsCyclicShift3 (e (trihexNbr0 sig₁ x), e (trihexNbr2 sig₁ x), e (trihexNbr1 sig₁ x))
      (trihexNbr0 sig₂ (e x), trihexNbr1 sig₂ (e x), trihexNbr2 sig₂ (e x))

private lemma trihexGraphIsoMirror_nbr (sig : Signature) (x : TrihexVertex sig) :
    trihexGraphIsoMirror sig (trihexNbr sig 0 x) =
      trihexNbr (mirrorSig sig) 0 (trihexGraphIsoMirror sig x) ∧
    trihexGraphIsoMirror sig (trihexNbr sig 1 x) =
      trihexNbr (mirrorSig sig) 2 (trihexGraphIsoMirror sig x) ∧
    trihexGraphIsoMirror sig (trihexNbr sig 2 x) =
      trihexNbr (mirrorSig sig) 1 (trihexGraphIsoMirror sig x) := by
  obtain ⟨⟨⟨u, k⟩, b⟩, rfl⟩ := exists_trihexRep sig x
  have hm := trihexGraphIsoMirror_eq_of sig hexReflectVerticalGraphIso
    (fun v => by rw [hexReflectVerticalGraphIso_apply, hexReflectVertical_hexVertexPoint])
  have hn : hexReflectVerticalGraphIso (hexNbr0 ((u, k), b)) =
      hexNbr0 (hexReflectVerticalGraphIso ((u, k), b)) ∧ hexReflectVerticalGraphIso
      (hexNbr1 ((u, k), b)) = hexNbr2 (hexReflectVerticalGraphIso ((u, k), b)) ∧
      hexReflectVerticalGraphIso (hexNbr2 ((u, k), b)) =
      hexNbr1 (hexReflectVerticalGraphIso ((u, k), b)) := by
    cases b <;> refine ⟨?_, ?_, ?_⟩ <;>
      (ext <;> simp only [hexReflectVerticalGraphIso_apply, hexNbr0_apply, hexNbr1_apply,
        hexNbr2_apply, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] <;> omega)
  rw [trihexNbr_mk, trihexNbr_mk, trihexNbr_mk, hexNbr_zero, hexNbr_one, hexNbr_two,
    hm, hm, hm, hm, hn.1, hn.2.1, hn.2.2, ← trihexNbr0_mk, ← trihexNbr1_mk, ← trihexNbr2_mk]
  exact ⟨rfl, rfl, rfl⟩

/-- `trihexGraphIsoOfSigEquiv h` is orientation-preserving. -/
theorem trihexGraphIsoOfSigEquiv_orientationPreserving {sig₁ sig₂ : Signature}
    (h : SigEquiv sig₁ sig₂) :
    IsOrientationPreservingTrihexIso sig₁ sig₂ (trihexGraphIsoOfSigEquiv h) := by
  by_cases h0 : sig₂ = sig₁
  · subst h0; intro x; rw [trihexGraphIsoOfSigEquiv_self]; exact Or.inl rfl
  · by_cases h1 : sig₂ = rot1 sig₁
    · subst h1; intro x; obtain ⟨v, rfl⟩ := exists_trihexRep sig₁ x
      have hr := trihexGraphIsoRot1_eq_of sig₁ hexRot60GraphIso.symm fun u => hexRot60.injective
        (by rw [hexRot60.apply_symm_apply, hexRot60_hexVertexPoint_graphIso,
          hexRot60GraphIso.apply_symm_apply])
      rw [trihexGraphIsoOfSigEquiv_rot1 h h0, trihexNbr0_mk, trihexNbr1_mk, trihexNbr2_mk,
        hr, hr, hr, hr]
      have hn := hexRot60GraphIso_nbr (hexRot60GraphIso.symm v)
      simp only [RelIso.apply_symm_apply] at hn
      have hs : ∀ {a b}, hexRot60GraphIso a = b → a = hexRot60GraphIso.symm b :=
        fun he => hexRot60GraphIso.injective
          (he.trans (hexRot60GraphIso.apply_symm_apply _).symm)
      rw [← hs hn.2.2, ← hs hn.1, ← hs hn.2.1, ← trihexNbr0_mk, ← trihexNbr1_mk, ← trihexNbr2_mk]
      exact Or.inr (Or.inr rfl)
    · have h2 : sig₂ = rot2 sig₁ := by rcases h with h' | h' | h' <;> simp_all
      subst h2; intro x; obtain ⟨v, rfl⟩ := exists_trihexRep sig₁ x
      have hr := trihexGraphIsoRot2_eq_of sig₁ hexRot60GraphIso hexRot60_hexVertexPoint_graphIso
      rw [trihexGraphIsoOfSigEquiv_rot2 h h0 h1, trihexNbr0_mk, trihexNbr1_mk, trihexNbr2_mk,
        hr, hr, hr, hr]
      have hn := hexRot60GraphIso_nbr v
      rw [hn.1, hn.2.1, hn.2.2, ← trihexNbr0_mk, ← trihexNbr1_mk, ← trihexNbr2_mk]
      exact Or.inr (Or.inl rfl)

/-- `trihexGraphIsoMirror sig` is orientation-reversing. -/
theorem trihexGraphIsoMirror_orientationReversing (sig : Signature) :
    IsOrientationReversingTrihexIso sig (mirrorSig sig) (trihexGraphIsoMirror sig) := fun x => by
  have hm := trihexGraphIsoMirror_nbr sig x
  change IsCyclicShift3 (trihexGraphIsoMirror sig (trihexNbr sig 0 x),
    trihexGraphIsoMirror sig (trihexNbr sig 2 x), trihexGraphIsoMirror sig (trihexNbr sig 1 x)) _
  rw [hm.1, hm.2.1, hm.2.2]; exact Or.inl rfl

private def StepFin3 {sig₁ sig₂ : Signature} (e : trihexGraph sig₁ ≃g trihexGraph sig₂)
    (s j : Fin 3) (x : TrihexVertex sig₁) : Prop :=
  ∀ i : Fin 3, e (trihexNbr sig₁ i x) = trihexNbr sig₂ (s * i - j) (e x)
private def stepCoord (j : Fin 3) (c : HexCoord) : HexCoord :=
  match j with | 0 => c | 1 => (c.1, c.2 + 1) | 2 => (c.1 + 1, c.2)
private lemma exists_stepP_of_iso {sig₁ sig₂ : Signature} (e : trihexGraph sig₁ ≃g trihexGraph sig₂)
    (he : IsOrientationPreservingTrihexIso sig₁ sig₂ e) (x : TrihexVertex sig₁) :
    ∃ j : Fin 3, StepFin3 e 1 j x := by
  rcases he x with h | h | h <;> simp only [Prod.mk.injEq] at h
  · exact ⟨0, fun i => by fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2]⟩
  · exact ⟨2, fun i => by fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2]⟩
  · exact ⟨1, fun i => by fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2]⟩
private lemma stepP_iso_propagate {sig₁ sig₂ : Signature} (e : trihexGraph sig₁ ≃g trihexGraph sig₂)
    (he : IsOrientationPreservingTrihexIso sig₁ sig₂ e) (j k : Fin 3) (x : TrihexVertex sig₁)
    (hx : StepFin3 e 1 j x) : StepFin3 e 1 j (trihexNbr sig₁ k x) := by
  obtain ⟨j', hj'⟩ := exists_stepP_of_iso e he (trihexNbr sig₁ k x)
  have hk := hj' k; rw [trihexNbr_involutive, hx k] at hk
  have hk2 := congrArg (trihexNbr sig₂ (1 * k - j')) hk; rw [trihexNbr_involutive] at hk2
  rwa [← (sub_right_inj.mp (trihexNbr_inj sig₂ (e x) hk2) : j' = j)]
private lemma lift_iso_branch {sig₁ sig₂ : Signature} (e : trihexGraph sig₁ ≃g trihexGraph sig₂)
    (j : Fin 3) (hg : ∀ v, StepFin3 e 1 j (trihexVertexMk sig₁ v))
    (φ : hexGridGraph ≃g hexGridGraph) (t : Plane ≃ᵢ Plane) (f g : HexCoord → HexCoord)
    (hw0 : e (trihexVertexMk sig₁ ((0, 0), false)) = trihexVertexMk sig₂ (φ ((0, 0), false)))
    (hφ : ∀ k v, φ (hexNbr k v) = hexNbr (1 * k - j) (φ v))
    (ht : ∀ c, t (hexCenter c) = hexCenter (f c)) (hfg : ∀ c, f (g c) = c)
    (hstep : ∀ c, ∃ c', φ (c, false) = (c', false) ∧ stepCoord j c' = f c) :
    (∀ v, e (trihexVertexMk sig₁ v) = trihexVertexMk sig₂ (φ v)) ∧ t '' (hexCenter ''
      (specialLattice sig₁ : Set HexCoord)) =
        hexCenter '' (specialLattice sig₂ : Set HexCoord) := by
  have hlift : ∀ v, e (trihexVertexMk sig₁ v) = trihexVertexMk sig₂ (φ v) :=
    hexGrid_all_of_step _ hw0
    (fun v hv => by rw [← hexNbr_zero, ← trihexNbr_mk, hg v 0, hv, trihexNbr_mk, hφ 0 v])
    (fun v hv => by rw [← hexNbr_one, ← trihexNbr_mk, hg v 1, hv, trihexNbr_mk, hφ 1 v])
    (fun v hv => by rw [← hexNbr_two, ← trihexNbr_mk, hg v 2, hv, trihexNbr_mk, hφ 2 v])
  have hst : ∀ (k : Fin 3) (d : HexCoord), hexNbr (1 * 1 - k) (hexNbr (1 * 2 - k) (hexNbr
      (1 * 0 - k) (d, false))) =
      ((2 * (stepCoord k d).1 - d.1, 2 * (stepCoord k d).2 - d.2 - 1), !false) := fun k d => by
    fin_cases k
    · change hexNbr 1 (hexNbr 2 (hexNbr 0 _)) = _
      ext <;> simp only [hexNbr_zero, hexNbr_one, hexNbr_two, hexNbr0_false, hexNbr2_true,
        hexNbr1_false, stepCoord, Bool.not_false] <;> omega
    · change hexNbr 0 (hexNbr 1 (hexNbr 2 _)) = _
      ext <;> simp only [hexNbr_zero, hexNbr_one, hexNbr_two, hexNbr2_false, hexNbr1_true,
        hexNbr0_false, stepCoord, Bool.not_false] <;> omega
    · change hexNbr 2 (hexNbr 0 (hexNbr 1 _)) = _
      ext <;> simp only [hexNbr_zero, hexNbr_one, hexNbr_two, hexNbr1_false, hexNbr0_true,
        hexNbr2_false, stepCoord, Bool.not_false] <;> omega
  have hiff : ∀ c, c ∈ specialLattice sig₁ ↔ f c ∈ specialLattice sig₂ := fun c => by
    obtain ⟨c', hφc, hfc⟩ := hstep c
    have hg_q : ∀ x, StepFin3 e 1 j x := fun x => by
      obtain ⟨v, rfl⟩ := exists_trihexRep sig₁ x; exact hg v
    have hcyc : c ∈ specialLattice sig₁ ↔ trihexNbr sig₁ 1 (trihexNbr sig₁ 2
        (trihexNbr sig₁ 0 (trihexVertexMk sig₁ (c, false)))) = trihexVertexMk sig₁ (c, false) := by
      rw [trihexNbr_mk, trihexNbr_mk, trihexNbr_mk,
        show hexNbr 1 (hexNbr 2 (hexNbr 0 (c, false))) = _ from hst 0 c]
      exact (trihexVertexMk_halfTurn_eq_iff sig₁ c (c, false)).symm
    rw [hcyc, ← e.injective.eq_iff, hg_q _ 1, hg_q _ 2, hg_q _ 0, hlift, hφc, trihexNbr_mk,
      trihexNbr_mk, trihexNbr_mk, hst j c', hfc]
    exact trihexVertexMk_halfTurn_eq_iff sig₂ (f c) (c', false)
  refine ⟨hlift, ?_⟩; ext x; simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩; exact ⟨f c, (hiff c).mp hc, (ht c).symm⟩
  · rintro ⟨c', hc', rfl⟩
    exact ⟨hexCenter (g c'), ⟨g c', (hiff (g c')).mpr ((hfg c').symm ▸ hc'), rfl⟩,
      by rw [ht, hfg]⟩

/-- Orientation-preserving isomorphism `trihexGraph sig₁ ≃g trihexGraph sig₂` lifts to the grid
and induces an isometry taking `specialLattice sig₁` centers onto `specialLattice sig₂` centers. -/
lemma lift_orientation_preserving_iso (sig₁ sig₂ : Signature)
    (e : trihexGraph sig₁ ≃g trihexGraph sig₂) (he : IsOrientationPreservingTrihexIso sig₁ sig₂ e) :
    ∃ (j : Fin 3) (w : HexCoord),
      let φ : hexGridGraph ≃g hexGridGraph := match j with
        | 0 => hexTranslateGraphIso w
        | 1 => hexRot120GraphIso.trans (hexTranslateGraphIso (w.1, w.2 + 1))
        | 2 => hexRot120GraphIso.symm.trans (hexTranslateGraphIso (w.1 + 1, w.2))
      (∀ v : HexGridVertex, e (trihexVertexMk sig₁ v) = trihexVertexMk sig₂ (φ v)) ∧
      (let t : Plane ≃ᵢ Plane := match j with
        | 0 => hexTranslate w | 1 => hexRot120.trans (hexTranslate (w.1, w.2 + 1))
        | 2 => hexRot120.symm.trans (hexTranslate (w.1 + 1, w.2))
      t '' (hexCenter '' (specialLattice sig₁ : Set HexCoord)) =
        hexCenter '' (specialLattice sig₂ : Set HexCoord)) := by
  obtain ⟨w, hw⟩ := exists_false_rep sig₂ (e (trihexVertexMk sig₁ ((0, 0), false)))
  obtain ⟨j, hj0⟩ := exists_stepP_of_iso e he (trihexVertexMk sig₁ ((0, 0), false))
  have hg : ∀ v, StepFin3 e 1 j (trihexVertexMk sig₁ v) := hexGrid_all_of_step _ hj0
    (fun v hv => by simpa [trihexNbr_mk, hexNbr_zero] using stepP_iso_propagate e he j 0 _ hv)
    (fun v hv => by simpa [trihexNbr_mk, hexNbr_one] using stepP_iso_propagate e he j 1 _ hv)
    (fun v hv => by simpa [trihexNbr_mk, hexNbr_two] using stepP_iso_propagate e he j 2 _ hv)
  fin_cases j
  · exact ⟨0, w, lift_iso_branch e 0 hg (hexTranslateGraphIso w) (hexTranslate w)
      (fun c => (c.1 + w.1, c.2 + w.2)) (fun c => (c.1 - w.1, c.2 - w.2))
      (by rw [hexTranslateGraphIso_apply]; convert hw using 2; ext <;> simp)
      (fun k v => by rw [one_mul, sub_zero, hexNbr_translate]) (hexTranslate_hexCenter w)
      (fun c => Prod.ext (by simp) (by simp))
      (fun c => ⟨(c.1 + w.1, c.2 + w.2), by rw [hexTranslateGraphIso_apply], rfl⟩)⟩
  · let φ := hexRot120GraphIso.trans (hexTranslateGraphIso (w.1, w.2 + 1))
    have hφc : ∀ c, φ (c, false) = ((c.2 + w.1, -c.1 - c.2 + w.2), false) := fun c => by
      simp [φ]; omega
    refine ⟨1, w, lift_iso_branch e 1 hg φ (hexRot120.trans (hexTranslate (w.1, w.2 + 1)))
      (fun c => (c.2 + w.1, -c.1 - c.2 + w.2 + 1))
      (fun c => (-c.1 - c.2 + w.1 + w.2 + 1, c.1 - w.1))
      (by rw [hφc]; convert hw using 2; ext <;> simp)
      (fun k v => by
        dsimp only [φ]
        rw [RelIso.trans_apply, RelIso.trans_apply, hexNbr_translate]; congr 1
        fin_cases k <;> [exact (hexRot120GraphIso_nbr v).1;
          exact (hexRot120GraphIso_nbr v).2.1; exact (hexRot120GraphIso_nbr v).2.2])
      (fun c => by rw [IsometryEquiv.trans_apply, hexRot120_hexCenter, hexTranslate_hexCenter]
                   congr 1; apply Prod.ext <;> omega)
      (fun c => by apply Prod.ext <;> omega) (fun c => ⟨_, hφc c, rfl⟩)⟩
  · let φ := hexRot120GraphIso.symm.trans (hexTranslateGraphIso (w.1 + 1, w.2))
    have hφc : ∀ c, φ (c, false) = ((-c.1 - c.2 + w.1, c.1 + w.2), false) := fun c => by
      simp [φ]; omega
    refine ⟨2, w, lift_iso_branch e 2 hg φ (hexRot120.symm.trans (hexTranslate (w.1 + 1, w.2)))
      (fun c => (-c.1 - c.2 + w.1 + 1, c.1 + w.2))
      (fun c => (c.2 - w.2, -c.1 - c.2 + w.1 + w.2 + 1))
      (by rw [hφc]; convert hw using 2; ext <;> simp)
      (fun k v => by
        dsimp only [φ]
        rw [RelIso.trans_apply, RelIso.trans_apply, hexNbr_translate]; congr 1
        fin_cases k <;> [exact (hexRot120GraphIso_symm_nbr v).1;
          exact (hexRot120GraphIso_symm_nbr v).2.1;
          exact (hexRot120GraphIso_symm_nbr v).2.2])
      (fun c => by rw [IsometryEquiv.trans_apply, hexRot120_symm_hexCenter, hexTranslate_hexCenter]
                   congr 1; apply Prod.ext <;> omega)
      (fun c => by apply Prod.ext <;> omega) (fun c => ⟨_, hφc c, rfl⟩)⟩

/-- An orientation-preserving isomorphism `trihexGraph sig₁ ≃g trihexGraph sig₂` forces
`SigEquiv`. -/
theorem sigEquiv_of_orientationPreservingTrihexIso {sig₁ sig₂ : Signature}
    (e : trihexGraph sig₁ ≃g trihexGraph sig₂) (he : IsOrientationPreservingTrihexIso sig₁ sig₂ e) :
    SigEquiv sig₁ sig₂ := by
  obtain ⟨j, w, -, ht⟩ := lift_orientation_preserving_iso sig₁ sig₂ e he
  have step : ∀ (r : Plane ≃ᵢ Plane) (w' : HexCoord) (s' : Signature),
      (r.trans (hexTranslate w')) '' (hexCenter '' (specialLattice sig₁ : Set HexCoord)) =
        hexCenter '' (specialLattice sig₂ : Set HexCoord) → r '' (hexCenter ''
        (specialLattice sig₁ : Set HexCoord)) = hexCenter '' (specialLattice s' : Set HexCoord) →
      r (hexCenter (0, 0)) = hexCenter (0, 0) → sig₂ = s' := fun r w' s' ht' hr hr0 => by
    have hm : hexCenter w' ∈ hexCenter '' (specialLattice sig₂ : Set HexCoord) := by
      have h0 : (r.trans (hexTranslate w')) (hexCenter (0, 0)) ∈
          hexCenter '' (specialLattice sig₂ : Set HexCoord) := by
        rw [← ht']
        exact ⟨hexCenter (0, 0), ⟨(0, 0), zero_mem _, rfl⟩, rfl⟩
      rwa [IsometryEquiv.trans_apply, hr0, hexTranslate_hexCenter, zero_add, zero_add] at h0
    rcases hm with ⟨c, hc, hcw⟩
    have h1 : hexTranslate w' '' (r '' (hexCenter '' (specialLattice sig₁ : Set HexCoord))) =
        hexCenter '' (specialLattice sig₂ : Set HexCoord) := by rw [← Set.image_comp]; exact ht'
    exact specialLattice_eq_of_image_eq
      (((isometry_symm_image_eq (hexTranslate w') _ _ h1).symm.trans
        (isometry_symm_image_eq (hexTranslate w') _ _ (hexTranslate_specialLattice_image_eq sig₂
          (hexCenter_injective hcw ▸ hc)))).symm.trans hr)
  fin_cases j <;> dsimp only at ht
  · exact Or.inl (step (.refl Plane) w sig₁
      (by rw [show (IsometryEquiv.refl Plane).trans (hexTranslate w) = hexTranslate w from
        IsometryEquiv.ext fun _ => rfl]; exact ht) (Set.image_id _) rfl)
  · exact Or.inr (Or.inl (step hexRot120 (w.1, w.2 + 1) (rot1 sig₁) ht
      (hexRot120_specialLattice sig₁) (by rw [hexRot120_hexCenter]; rfl)))
  · exact Or.inr (Or.inr (step hexRot120.symm (w.1 + 1, w.2) (rot2 sig₁) ht
      (hexRot120_symm_specialLattice sig₁) (by rw [hexRot120_symm_hexCenter]; rfl)))

/-- Two trihex quotient graphs admit an orientation-preserving graph isomorphism if and only if
their signatures are equivalent. -/
theorem orientedTrihexIso_iff_sigEquiv (sig₁ sig₂ : Signature) :
    (∃ e : trihexGraph sig₁ ≃g trihexGraph sig₂,
      IsOrientationPreservingTrihexIso sig₁ sig₂ e) ↔ SigEquiv sig₁ sig₂ :=
  ⟨fun ⟨e, he⟩ => sigEquiv_of_orientationPreservingTrihexIso e he,
   fun h => ⟨trihexGraphIsoOfSigEquiv h, trihexGraphIsoOfSigEquiv_orientationPreserving h⟩⟩

/-- Equivalence relation of admitting an orientation-preserving trihex graph isomorphism. -/
@[expose] def OrientedTrihexRel (sig₁ sig₂ : Signature) : Prop :=
  ∃ e : trihexGraph sig₁ ≃g trihexGraph sig₂, IsOrientationPreservingTrihexIso sig₁ sig₂ e

/-- `OrientedTrihexRel` is an equivalence relation on `Signature`. -/
theorem orientedTrihexRel_equivalence : Equivalence OrientedTrihexRel where
  refl s := (orientedTrihexIso_iff_sigEquiv s s).mpr (sigEquiv_refl s)
  symm h := (orientedTrihexIso_iff_sigEquiv _ _).mpr
    (sigEquiv_symm ((orientedTrihexIso_iff_sigEquiv _ _).mp h))
  trans h1 h2 := (orientedTrihexIso_iff_sigEquiv _ _).mpr (sigEquiv_trans
    ((orientedTrihexIso_iff_sigEquiv _ _).mp h1) ((orientedTrihexIso_iff_sigEquiv _ _).mp h2))

/-- Oriented isomorphism classes of trihex quotient graphs. -/
@[expose] def OrientedTrihexClass : Type :=
  Quotient ⟨OrientedTrihexRel, orientedTrihexRel_equivalence⟩

/-- Bijection between `Trihex` and oriented isomorphism classes `OrientedTrihexClass`. -/
@[expose] noncomputable def trihexEquivOrientedTrihexClass : Trihex ≃ OrientedTrihexClass where
  toFun := Quotient.lift (Quotient.mk ⟨OrientedTrihexRel, orientedTrihexRel_equivalence⟩)
    fun _ _ h => Quotient.sound ((orientedTrihexIso_iff_sigEquiv _ _).mpr h)
  invFun := Quotient.lift (Quotient.mk ⟨SigEquiv, sigEquiv_equivalence⟩)
    fun _ _ h => Quotient.sound ((orientedTrihexIso_iff_sigEquiv _ _).mp h)
  left_inv x := Quotient.inductionOn x fun _ => rfl
  right_inv x := Quotient.inductionOn x fun _ => rfl
@[simp] theorem trihexEquivOrientedTrihexClass_apply (sig : Signature) :
    trihexEquivOrientedTrihexClass (trihexOfSig sig) =
      Quotient.mk ⟨OrientedTrihexRel, orientedTrihexRel_equivalence⟩ sig := rfl
@[simp] theorem trihexEquivOrientedTrihexClass_symm_apply (sig : Signature) :
    trihexEquivOrientedTrihexClass.symm
      (Quotient.mk ⟨OrientedTrihexRel, orientedTrihexRel_equivalence⟩ sig) = trihexOfSig sig := rfl

/-! ### Part 2: Section 8 — Godseye Classification and Graph Isomorphism Equivalence -/

/-- A signature represents a godseye trihex (`s = 0` in one of its three orientations). -/
@[expose] def IsGodseyeSig (sig : Signature) : Prop :=
  ∃ b : ℕ, SigEquiv sig ⟨0, b, 0, Nat.zero_le 0⟩

private lemma sig_eq_godseye_of_zero_one_mem {sig : Signature}
    (h : (0, 1) ∈ specialLattice sig) : sig = ⟨0, sig.b, 0, Nat.zero_le 0⟩ := by
  rcases (mem_specialLattice_iff sig (0, 1)).mp h with ⟨m₁, m₂, hme⟩
  have h1 : (0 : ℤ) = m₂ * ((sig.b : ℤ) + 1) := congrArg Prod.fst hme
  have h2 : (1 : ℤ) = m₁ * ((sig.s : ℤ) + 1) + m₂ * (sig.f : ℤ) := congrArg Prod.snd hme
  rw [(mul_eq_zero.mp h1.symm).resolve_right (by omega), zero_mul, add_zero] at h2
  have hs0 : sig.s = 0 := by rcases le_or_gt m₁ 0 with hm | hm <;> nlinarith
  exact Signature.ext hs0 rfl (by have := sig.hf; dsimp; omega)
private lemma specialLattice_unit_three_cases {sig : Signature}
    (h : ∃ c ∈ specialLattice sig, c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2 = 1) :
    (0, 1) ∈ specialLattice sig ∨ (1, 0) ∈ specialLattice sig ∨ (1, -1) ∈ specialLattice sig := by
  rcases h with ⟨⟨a, b⟩, hc, hq⟩; have hn : (-a, -b) ∈ specialLattice sig := neg_mem hc
  have ha : a = -1 ∨ a = 0 ∨ a = 1 := by
    have : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith [sq_nonneg (2 * b + a)],
      by nlinarith [sq_nonneg (2 * b + a)]⟩; omega
  have hb : b = -1 ∨ b = 0 ∨ b = 1 := by
    have : -1 ≤ b ∧ b ≤ 1 := ⟨by nlinarith [sq_nonneg (2 * a + b)],
      by nlinarith [sq_nonneg (2 * a + b)]⟩; omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact Or.inl hc | exact Or.inl (by simpa using hn) | exact Or.inr (Or.inl hc) |
      exact Or.inr (Or.inl (by simpa using hn)) | exact Or.inr (Or.inr hc) |
      exact Or.inr (Or.inr (by simpa using hn)) | (exfalso; norm_num at hq)

/-- A signature is a godseye iff `specialLattice sig` contains a unit vector `u² + uv + v² = 1`. -/
theorem isGodseyeSig_iff_exists_unit_special (sig : Signature) :
    IsGodseyeSig sig ↔ ∃ c ∈ specialLattice sig, c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2 = 1 := by
  have h01 : ∀ b, (0, 1) ∈ specialLattice ⟨0, b, 0, Nat.zero_le 0⟩ :=
    fun b => (mem_specialLattice_iff _ _).mpr ⟨1, 0, by simp⟩
  have hrot : ∀ {r : Plane ≃ᵢ Plane} {s₁ s₂} (c : HexCoord), r '' (hexCenter '' (specialLattice s₁ :
      Set HexCoord)) = hexCenter '' (specialLattice s₂ : Set HexCoord) →
      r (hexCenter c) = hexCenter (0, 1) → (c ∈ specialLattice s₁ ↔ (0, 1) ∈ specialLattice s₂) :=
    fun {r s₁ s₂} c him hr => ⟨fun hc => by
        rcases (him ▸ ⟨hexCenter c, ⟨c, hc, rfl⟩, hr⟩ : hexCenter (0, 1) ∈ hexCenter ''
          (specialLattice s₂ : Set HexCoord)) with ⟨_, hc', he⟩
        exact hexCenter_injective he ▸ hc',
      fun h => by
        rcases (him.symm ▸ ⟨(0, 1), h, rfl⟩ : hexCenter (0, 1) ∈ r '' (hexCenter ''
          (specialLattice s₁ : Set HexCoord))) with ⟨_, ⟨d, hd, rfl⟩, he⟩
        exact hexCenter_injective (r.injective (he.trans hr.symm)) ▸ hd⟩
  constructor
  · rintro ⟨b, rfl | h1 | h2⟩
    · exact ⟨(0, 1), h01 b, by norm_num⟩
    · exact ⟨(-1, 0), (hrot (-1, 0) (hexRot120_specialLattice sig)
        (by rw [hexRot120_hexCenter]; rfl)).mpr (h1 ▸ h01 b), by norm_num⟩
    · exact ⟨(1, -1), (hrot (1, -1) (hexRot120_symm_specialLattice sig)
        (by rw [hexRot120_symm_hexCenter]; simp)).mpr (h2 ▸ h01 b), by norm_num⟩
  · intro h; rcases specialLattice_unit_three_cases h with h01' | h10 | h1m1
    · exact ⟨sig.b, Or.inl (sig_eq_godseye_of_zero_one_mem h01').symm⟩
    · exact ⟨(rot1 sig).b, Or.inr (Or.inl (sig_eq_godseye_of_zero_one_mem ((hrot (-1, 0)
        (hexRot120_specialLattice sig) (by rw [hexRot120_hexCenter]; rfl)).mp
        (by simpa using neg_mem h10))).symm)⟩
    · exact ⟨(rot2 sig).b, Or.inr (Or.inr (sig_eq_godseye_of_zero_one_mem ((hrot (1, -1)
        (hexRot120_symm_specialLattice sig) (by rw [hexRot120_symm_hexCenter]; simp)).mp
        h1m1)).symm)⟩

/-- Any two godseye signatures with the same vertex count are equivalent. -/
theorem sigEquiv_of_isGodseyeSig {sig₁ sig₂ : Signature} (h₁ : IsGodseyeSig sig₁)
    (h₂ : IsGodseyeSig sig₂) (hv : verticesCount sig₁ = verticesCount sig₂) :
    SigEquiv sig₁ sig₂ := by
  obtain ⟨b₁, hb₁⟩ := h₁; obtain ⟨b₂, hb₂⟩ := h₂
  have v_eq : ∀ s₁ s₂, SigEquiv s₁ s₂ → verticesCount s₁ = verticesCount s₂ := by
    rintro s₁ s₂ (rfl | rfl | rfl) <;>
      [rfl; exact (verticesCount_rot1 s₁).symm; exact (verticesCount_rot2 s₁).symm]
  have h4 : 4 * (0 + 1) * (b₁ + 1) = 4 * (0 + 1) * (b₂ + 1) :=
    (v_eq _ _ hb₁).symm.trans (hv.trans (v_eq _ _ hb₂))
  have hb : b₁ = b₂ := by omega
  subst hb; exact sigEquiv_trans hb₁ (sigEquiv_symm hb₂)

private lemma hexGridGraph_adj_iff_exists_hexNbr (v v' : HexGridVertex) :
    hexGridGraph.Adj v v' ↔ ∃ i : Fin 3, v' = hexNbr i v := by
  rw [hexGridGraph_adj_iff]; rcases v with ⟨⟨u, k⟩, b⟩; rcases v' with ⟨⟨u', k'⟩, b'⟩; constructor
  · rintro (⟨hb, hb', h⟩ | ⟨hb, hb', h⟩) <;> subst hb hb' <;> rcases h with h | h | h <;>
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;>
      first | exact ⟨0, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨1, rfl⟩
  · rintro ⟨i, hi⟩; rw [hi]
    fin_cases i <;> cases b <;>
      simp only [hexNbr_mk_zero, hexNbr_mk_one, hexNbr_mk_two, hexNbr0_false, hexNbr0_true,
        hexNbr1_false, hexNbr1_true, hexNbr2_false, hexNbr2_true] <;> simp
private lemma exists_hexGrid_adj_of_trihex_adj (sig : Signature) (v : HexGridVertex)
    {y : TrihexVertex sig} (h : (trihexGraph sig).Adj (trihexVertexMk sig v) y) :
    ∃ v' : HexGridVertex, hexGridGraph.Adj v v' ∧ trihexVertexMk sig v' = y := by
  obtain ⟨u, rfl⟩ := exists_trihexRep sig y; rcases h with ⟨x', y', hx', hy', hadj⟩
  rcases Quotient.exact hx' with ⟨g₁, hg₁⟩; rcases Quotient.exact hy' with ⟨g₂, hg₂⟩
  dsimp only at hg₁ hg₂; refine ⟨(g₁⁻¹ * g₂) • u, ?_, Quotient.sound ⟨g₁⁻¹ * g₂, rfl⟩⟩
  have hsmul (g : orbifoldGroup sig) (a b) : hexGridGraph.Adj (g • a) (g • b) ↔
      hexGridGraph.Adj a b := by
    change ‖hexVertexPoint (g • a) - hexVertexPoint (g • b)‖ = 1 ↔
      ‖hexVertexPoint a - hexVertexPoint b‖ = 1
    simp only [smul_hexGridVertex_def, hexVertexPoint_actHexGridVertex, ← dist_eq_norm,
      g.1.dist_eq]
  rw [← hsmul g₁, smul_smul, mul_inv_cancel_left, hg₁, hg₂]; exact hadj

/-- Adjacency in `trihexGraph sig` holds iff `y` is one of `trihexNbr0`, `trihexNbr1`, or
`trihexNbr2`. -/
theorem trihexGraph_adj_iff (sig : Signature) (x y : TrihexVertex sig) :
    (trihexGraph sig).Adj x y ↔
      y = trihexNbr0 sig x ∨ y = trihexNbr1 sig x ∨ y = trihexNbr2 sig x := by
  obtain ⟨v, rfl⟩ := exists_trihexRep sig x; constructor
  · intro h; obtain ⟨v', hv', rfl⟩ := exists_hexGrid_adj_of_trihex_adj sig v h
    obtain ⟨i, rfl⟩ := (hexGridGraph_adj_iff_exists_hexNbr v v').mp hv'
    fin_cases i <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
  · rintro (rfl | rfl | rfl) <;> first
      | exact ⟨v, hexNbr 0 v, rfl, rfl, (hexGridGraph_adj_iff_exists_hexNbr v _).mpr ⟨0, rfl⟩⟩
      | exact ⟨v, hexNbr 1 v, rfl, rfl, (hexGridGraph_adj_iff_exists_hexNbr v _).mpr ⟨1, rfl⟩⟩
      | exact ⟨v, hexNbr 2 v, rfl, rfl, (hexGridGraph_adj_iff_exists_hexNbr v _).mpr ⟨2, rfl⟩⟩

private lemma trihexGraph_adj_nbr_self (sig : Signature) (x : TrihexVertex sig) (i : Fin 3) :
    (trihexGraph sig).Adj x (trihexNbr sig i x) := by
  rw [trihexGraph_adj_iff]
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
private lemma trihexGraph_adj_nbr_pair (sig : Signature) (c d : HexCoord) {i j : Fin 3}
    (hi : (hexNbr i (c, false)).2 = true) (hj : (hexNbr j (c, false)).2 = true)
    (h1 : ∀ w, let p := (2 * w.1 - (hexNbr j (c, false)).1.1,
      2 * w.2 - (hexNbr j (c, false)).1.2 - 1); let u := (hexNbr i (c, false)).1
      (p = u ∨ p = (u.1 - 1, u.2) ∨ p = (u.1 - 1, u.2 + 1)) ↔ w = d) :
    (trihexGraph sig).Adj (trihexNbr sig i (trihexVertexMk sig (c, false)))
      (trihexNbr sig j (trihexVertexMk sig (c, false))) ↔ d ∈ specialLattice sig := by
  rw [trihexNbr_mk, trihexNbr_mk]; set v₁ := hexNbr i (c, false); set v₂ := hexNbr j (c, false)
  constructor
  · intro h; obtain ⟨v', hv', heq⟩ := exists_hexGrid_adj_of_trihex_adj sig v₁ h
    rcases (trihexVertexMk_eq_iff sig v' v₂).mp heq with ⟨w, hw, rfl | rfl⟩ <;>
      rw [hexGridGraph_adj_iff, hi, hj] at hv'
    · simp at hv'
    · rcases hv' with ⟨hF, _⟩ | ⟨_, _, h'⟩ <;> [simp at hF; exact (h1 w).mp h' ▸ hw]
  · intro hd; refine ⟨v₁, ((2 * d.1 - v₂.1.1, 2 * d.2 - v₂.1.2 - 1), !v₂.2), rfl,
      (trihexVertexMk_halfTurn_eq_iff sig d v₂).mpr hd, ?_⟩
    rw [hexGridGraph_adj_iff, hi, hj]; exact Or.inr ⟨rfl, rfl, (h1 d).mpr rfl⟩

/-- Adjacency of neighbors `0` and `1` of `(c, false)` characterizes `c ∈ specialLattice sig`. -/
theorem trihexGraph_adj_nbr0_nbr1_iff (sig : Signature) (c : HexCoord) :
    (trihexGraph sig).Adj (trihexNbr0 sig (trihexVertexMk sig (c, false)))
      (trihexNbr1 sig (trihexVertexMk sig (c, false))) ↔ c ∈ specialLattice sig :=
  trihexGraph_adj_nbr_pair sig c c rfl rfl fun w => by
    simp only [hexNbr_zero, hexNbr_one, hexNbr0_false, hexNbr1_false, Prod.ext_iff]
    exact ⟨by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega,
      fun ⟨h1, h2⟩ => Or.inr (Or.inl ⟨by omega, by omega⟩)⟩

/-- Adjacency of neighbors `0` and `2` of `(c, false)` characterizes
`(c.1, c.2 + 1) ∈ specialLattice sig`. -/
theorem trihexGraph_adj_nbr0_nbr2_iff (sig : Signature) (c : HexCoord) :
    (trihexGraph sig).Adj (trihexNbr0 sig (trihexVertexMk sig (c, false)))
      (trihexNbr2 sig (trihexVertexMk sig (c, false))) ↔ (c.1, c.2 + 1) ∈ specialLattice sig :=
  trihexGraph_adj_nbr_pair sig c (c.1, c.2 + 1) rfl rfl fun w => by
    simp only [hexNbr_zero, hexNbr_two, hexNbr0_false, hexNbr2_false, Prod.ext_iff]
    exact ⟨by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega,
      fun ⟨h1, h2⟩ => Or.inr (Or.inr ⟨by omega, by omega⟩)⟩

/-- Adjacency of neighbors `1` and `2` of `(c, false)` characterizes
`(c.1 + 1, c.2) ∈ specialLattice sig`. -/
theorem trihexGraph_adj_nbr1_nbr2_iff (sig : Signature) (c : HexCoord) :
    (trihexGraph sig).Adj (trihexNbr1 sig (trihexVertexMk sig (c, false)))
      (trihexNbr2 sig (trihexVertexMk sig (c, false))) ↔ (c.1 + 1, c.2) ∈ specialLattice sig :=
  trihexGraph_adj_nbr_pair sig c (c.1 + 1, c.2) rfl rfl fun w => by
    simp only [hexNbr_one, hexNbr_two, hexNbr1_false, hexNbr2_false, Prod.ext_iff]
    exact ⟨by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega,
      fun ⟨h1, h2⟩ => Or.inl ⟨by omega, by omega⟩⟩

/-- Graph-theoretic characterization of godseye signatures via a 2-path among neighbors. -/
theorem isGodseyeSig_iff_exists_wedge (sig : Signature) :
    IsGodseyeSig sig ↔ ∃ x a b c : TrihexVertex sig,
      (trihexGraph sig).Adj x a ∧ (trihexGraph sig).Adj x b ∧ (trihexGraph sig).Adj x c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ (trihexGraph sig).Adj a b ∧ (trihexGraph sig).Adj b c := by
  constructor
  · intro hg
    have hne : ∀ (x : TrihexVertex sig) {i j : Fin 3}, i ≠ j →
        trihexNbr sig i x ≠ trihexNbr sig j x := fun x {i j} hij h => hij (trihexNbr_inj sig x h)
    have hadj := trihexGraph_adj_nbr_self sig
    rcases specialLattice_unit_three_cases ((isGodseyeSig_iff_exists_unit_special sig).mp hg) with
      h01 | h10 | h1m1
    · exact ⟨_, _, _, _, hadj _ 1, hadj _ 0, hadj _ 2, hne _ (by decide), hne _ (by decide),
        hne _ (by decide), ((trihexGraph_adj_nbr0_nbr1_iff sig (0, 0)).mpr (zero_mem _)).symm,
        (trihexGraph_adj_nbr0_nbr2_iff sig (0, 0)).mpr h01⟩
    · exact ⟨_, _, _, _, hadj _ 0, hadj _ 1, hadj _ 2, hne _ (by decide), hne _ (by decide),
        hne _ (by decide), (trihexGraph_adj_nbr0_nbr1_iff sig (0, 0)).mpr (zero_mem _),
        (trihexGraph_adj_nbr1_nbr2_iff sig (0, 0)).mpr h10⟩
    · exact ⟨_, _, _, _, hadj _ 0, hadj _ 2, hadj _ 1, hne _ (by decide), hne _ (by decide),
        hne _ (by decide), (trihexGraph_adj_nbr0_nbr2_iff sig (0, -1)).mpr
          (by convert zero_mem (specialLattice sig) using 1; ext <;> simp),
        ((trihexGraph_adj_nbr1_nbr2_iff sig (0, -1)).mpr
          (by convert h1m1 using 1; ext <;> simp)).symm⟩
  · rintro ⟨x, a, b, c, hxa, hxb, hxc, hab, hbc, hac, hadj_ab, hadj_bc⟩
    obtain ⟨d, rfl⟩ := exists_false_rep sig x; rw [trihexGraph_adj_iff] at hxa hxb hxc
    let n0 := trihexNbr0 sig (trihexVertexMk sig (d, false))
    let n1 := trihexNbr1 sig (trihexVertexMk sig (d, false))
    let n2 := trihexNbr2 sig (trihexVertexMk sig (d, false))
    have hcases : ((trihexGraph sig).Adj n0 n1 ∧ (trihexGraph sig).Adj n0 n2) ∨
        ((trihexGraph sig).Adj n0 n1 ∧ (trihexGraph sig).Adj n1 n2) ∨
        ((trihexGraph sig).Adj n0 n2 ∧ (trihexGraph sig).Adj n1 n2) := by
      rcases hxb with rfl | rfl | rfl <;> rcases hxa with rfl | rfl | rfl <;>
        rcases hxc with rfl | rfl | rfl <;> first
          | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hac
          | exact Or.inl ⟨hadj_ab.symm, hadj_bc⟩ | exact Or.inl ⟨hadj_bc, hadj_ab.symm⟩
          | exact Or.inr (Or.inl ⟨hadj_ab, hadj_bc⟩)
          | exact Or.inr (Or.inl ⟨hadj_bc.symm, hadj_ab.symm⟩)
          | exact Or.inr (Or.inr ⟨hadj_ab, hadj_bc.symm⟩)
          | exact Or.inr (Or.inr ⟨hadj_bc.symm, hadj_ab⟩)
    rw [isGodseyeSig_iff_exists_unit_special]; rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [trihexGraph_adj_nbr0_nbr1_iff] at h1; rw [trihexGraph_adj_nbr0_nbr2_iff] at h2
      exact ⟨(0, 1), by convert sub_mem h2 h1 using 1; ext <;> simp, by norm_num⟩
    · rw [trihexGraph_adj_nbr0_nbr1_iff] at h1; rw [trihexGraph_adj_nbr1_nbr2_iff] at h2
      exact ⟨(1, 0), by convert sub_mem h2 h1 using 1; ext <;> simp, by norm_num⟩
    · rw [trihexGraph_adj_nbr0_nbr2_iff] at h1; rw [trihexGraph_adj_nbr1_nbr2_iff] at h2
      exact ⟨(1, -1), by convert sub_mem h2 h1 using 1; ext <;> simp, by norm_num⟩

private lemma isGodseyeSig_iff_of_graphIso {sig₁ sig₂ : Signature}
    (e : trihexGraph sig₁ ≃g trihexGraph sig₂) : IsGodseyeSig sig₁ ↔ IsGodseyeSig sig₂ := by
  have fwd : ∀ {s₁ s₂ : Signature}, (trihexGraph s₁ ≃g trihexGraph s₂) →
      IsGodseyeSig s₁ → IsGodseyeSig s₂ := fun f hs₁ => by
    obtain ⟨x, a, b, c, h1, h2, h3, h4, h5, h6, h7, h8⟩ := (isGodseyeSig_iff_exists_wedge _).mp hs₁
    exact (isGodseyeSig_iff_exists_wedge _).mpr ⟨f x, f a, f b, f c, f.map_rel_iff.mpr h1,
      f.map_rel_iff.mpr h2, f.map_rel_iff.mpr h3, f.injective.ne h4, f.injective.ne h5,
      f.injective.ne h6, f.map_rel_iff.mpr h7, f.map_rel_iff.mpr h8⟩
  exact ⟨fwd e, fwd e.symm⟩
private lemma hexGrid_two_step_diff {a b c : HexGridVertex}
    (hab : hexGridGraph.Adj a b) (hbc : hexGridGraph.Adj b c) :
    c.2 = a.2 ∧ |c.1.1 - a.1.1| ≤ 1 ∧ |c.1.2 - a.1.2| ≤ 1 ∧
      |c.1.1 + c.1.2 - (a.1.1 + a.1.2)| ≤ 1 := by
  obtain ⟨i, rfl⟩ := (hexGridGraph_adj_iff_exists_hexNbr a b).mp hab
  obtain ⟨j, rfl⟩ := (hexGridGraph_adj_iff_exists_hexNbr (hexNbr i a) c).mp hbc
  have h0 : ∀ (bt : Bool) (u v : Fin 3), let z := hexNbr v (hexNbr u ((0, 0), bt))
      z.2 = bt ∧ |z.1.1| ≤ 1 ∧ |z.1.2| ≤ 1 ∧ |z.1.1 + z.1.2| ≤ 1 := by decide
  rcases a with ⟨w₀, bt⟩; have hT : (w₀, bt) = hexTranslateGraphIso w₀ ((0, 0), bt) := by
    rw [hexTranslateGraphIso_apply]; ext <;> simp
  rw [hT, hexNbr_translate, hexNbr_translate, hexTranslateGraphIso_apply,
    hexTranslateGraphIso_apply]
  rcases h0 bt i j with ⟨hb, h1, h2, h3⟩; dsimp only
  have e1 : (hexNbr j (hexNbr i ((0, 0), bt))).1.1 + w₀.1 - (0 + w₀.1) =
      (hexNbr j (hexNbr i ((0, 0), bt))).1.1 := by ring
  have e2 : (hexNbr j (hexNbr i ((0, 0), bt))).1.2 + w₀.2 - (0 + w₀.2) =
      (hexNbr j (hexNbr i ((0, 0), bt))).1.2 := by ring
  have e3 : (hexNbr j (hexNbr i ((0, 0), bt))).1.1 + w₀.1 +
      ((hexNbr j (hexNbr i ((0, 0), bt))).1.2 + w₀.2) - (0 + w₀.1 + (0 + w₀.2)) =
      (hexNbr j (hexNbr i ((0, 0), bt))).1.1 + (hexNbr j (hexNbr i ((0, 0), bt))).1.2 := by ring
  rw [e1, e2, e3]; exact ⟨hb, h1, h2, h3⟩
private lemma hexGrid_six_walk_closed_of_not_godseye {sig : Signature} (hng : ¬ IsGodseyeSig sig)
    {v₀ v₁ v₂ v₃ v₄ v₅ v₆ : HexGridVertex} (h01 : hexGridGraph.Adj v₀ v₁)
    (h12 : hexGridGraph.Adj v₁ v₂) (h23 : hexGridGraph.Adj v₂ v₃)
    (h34 : hexGridGraph.Adj v₃ v₄) (h45 : hexGridGraph.Adj v₄ v₅)
    (h56 : hexGridGraph.Adj v₅ v₆) (hmkeq : trihexVertexMk sig v₆ = trihexVertexMk sig v₀) :
    v₆ = v₀ := by
  obtain ⟨hb02, ha1, ha2, ha3⟩ := hexGrid_two_step_diff h01 h12
  obtain ⟨hb24, hb1, hb2, hb3⟩ := hexGrid_two_step_diff h23 h34
  obtain ⟨hb46, hc1, hc2, hc3⟩ := hexGrid_two_step_diff h45 h56
  rcases (trihexVertexMk_eq_iff sig v₆ v₀).mp hmkeq with ⟨⟨w1, w2⟩, hw, h1 | h2⟩
  · by_cases hw0 : (w1, w2) = (0, 0)
    · rw [h1, hw0]; ext <;> simp
    exfalso; have hx : v₆.1.1 = v₀.1.1 + 2 * w1 := congrArg (fun z : HexGridVertex => z.1.1) h1
    have hy : v₆.1.2 = v₀.1.2 + 2 * w2 := congrArg (fun z : HexGridVertex => z.1.2) h1
    have hq1 : w1 ^ 2 + w1 * w2 + w2 ^ 2 = 1 := by
      rcases abs_le.mp ha1 with ⟨_, _⟩; rcases abs_le.mp ha2 with ⟨_, _⟩
      rcases abs_le.mp ha3 with ⟨_, _⟩; rcases abs_le.mp hb1 with ⟨_, _⟩
      rcases abs_le.mp hb2 with ⟨_, _⟩; rcases abs_le.mp hb3 with ⟨_, _⟩
      rcases abs_le.mp hc1 with ⟨_, _⟩; rcases abs_le.mp hc2 with ⟨_, _⟩
      rcases abs_le.mp hc3 with ⟨_, _⟩
      have hbw : -1 ≤ w1 ∧ w1 ≤ 1 ∧ -1 ≤ w2 ∧ w2 ≤ 1 ∧ -1 ≤ w1 + w2 ∧ w1 + w2 ≤ 1 := by
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      rcases (by omega : w1 = -1 ∨ w1 = 0 ∨ w1 = 1) with rfl | rfl | rfl <;>
        rcases (by omega : w2 = -1 ∨ w2 = 0 ∨ w2 = 1) with rfl | rfl | rfl <;>
        first | exact absurd rfl hw0 | (exfalso; omega) | norm_num
    exact hng ((isGodseyeSig_iff_exists_unit_special sig).mpr ⟨(w1, w2), hw, hq1⟩)
  · exfalso; have hbf :=
    congrArg Prod.snd h2; rw [hb46, hb24, hb02] at hbf; cases v₀.2 <;> simp at hbf
private lemma hexGrid_two_step_mk_ne (sig : Signature) {a m b : HexGridVertex}
    (ham : hexGridGraph.Adj a m) (hmb : hexGridGraph.Adj m b) (hne : a ≠ b) :
    trihexVertexMk sig a ≠ trihexVertexMk sig b := fun h => by
  obtain ⟨hb, h1, h2, -⟩ := hexGrid_two_step_diff ham hmb
  rcases (trihexVertexMk_eq_iff sig b a).mp h.symm with ⟨w, _, e1 | e2⟩
  · have hx := congrArg (fun z : HexGridVertex => z.1.1) e1
    have hy := congrArg (fun z : HexGridVertex => z.1.2) e1
    rcases abs_le.mp h1 with ⟨_, _⟩; rcases abs_le.mp h2 with ⟨_, _⟩
    have hw0 : w = (0, 0) := Prod.ext (by dsimp at hx; omega) (by dsimp at hy; omega)
    subst hw0; exact hne (by rw [e1]; ext <;> simp)
  · have hbf := congrArg Prod.snd e2; rw [hb] at hbf; cases a.2 <;> simp at hbf

/-- Purely graph-theoretic predicate expressing that neighbors `a` of `x` and `b` of `y` lie on the
same side of `(x, y)` (either equal or joined by a length-3 path avoiding `x, y`). -/
@[expose] def SameSideAtEdge {V : Type*} (G : SimpleGraph V) (x y a b : V) : Prop :=
  G.Adj x y ∧ G.Adj x a ∧ G.Adj y b ∧ a ≠ y ∧ b ≠ x ∧
  (a = b ∨ ∃ p₁ p₂ : V, p₁ ≠ x ∧ p₁ ≠ y ∧ p₁ ≠ a ∧ p₁ ≠ b ∧
    p₂ ≠ x ∧ p₂ ≠ y ∧ p₂ ≠ a ∧ p₂ ≠ b ∧ G.Adj a p₁ ∧ G.Adj p₁ p₂ ∧ G.Adj p₂ b)

private lemma sameSideAtEdge_map {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) {x y a b : V₁} (h : SameSideAtEdge G₁ x y a b) :
    SameSideAtEdge G₂ (e x) (e y) (e a) (e b) := by
  rcases h with ⟨h1, h2, h3, h4, h5, rfl | ⟨p₁, p₂, q1, q2, q3, q4, q5, q6, q7, q8, qa, qb, qc⟩⟩
  · exact ⟨e.map_rel_iff.mpr h1, e.map_rel_iff.mpr h2, e.map_rel_iff.mpr h3, e.injective.ne h4,
      e.injective.ne h5, Or.inl rfl⟩
  · exact ⟨e.map_rel_iff.mpr h1, e.map_rel_iff.mpr h2, e.map_rel_iff.mpr h3, e.injective.ne h4,
      e.injective.ne h5, Or.inr ⟨e p₁, e p₂, e.injective.ne q1, e.injective.ne q2,
      e.injective.ne q3, e.injective.ne q4, e.injective.ne q5, e.injective.ne q6,
      e.injective.ne q7, e.injective.ne q8, e.map_rel_iff.mpr qa, e.map_rel_iff.mpr qb,
      e.map_rel_iff.mpr qc⟩⟩
private lemma hexGridGraph_no_short_bypass (v v₄ v₅ : HexGridVertex) {i i₁ : Fin 3}
    (hi : i₁ ≠ i) (hv₄ : hexGridGraph.Adj (hexNbr i₁ v) v₄)
    (hv₅ : hexGridGraph.Adj v₅ (hexNbr i₁ (hexNbr i v))) (h₄₅ : hexGridGraph.Adj v₄ v₅)
    (hne₄ : v₄ ≠ v) (hne₅ : v₅ ≠ hexNbr i v) : False := by
  have horig : ∀ (b : Bool) (u u₁ k₁ k₂ : Fin 3), u₁ ≠ u →
      hexNbr k₁ (hexNbr u₁ ((0, 0), b)) ≠ ((0, 0), b) →
      hexNbr k₂ (hexNbr u₁ (hexNbr u ((0, 0), b))) ≠ hexNbr u ((0, 0), b) →
      ¬ hexGridGraph.Adj (hexNbr k₁ (hexNbr u₁ ((0, 0), b)))
        (hexNbr k₂ (hexNbr u₁ (hexNbr u ((0, 0), b)))) := fun b u u₁ k₁ k₂ hu h4 h5 hadj => by
    rw [hexGridGraph_adj_iff] at hadj; revert hu h4 h5 hadj; revert b u u₁ k₁ k₂; decide
  rcases v with ⟨w₀, b⟩; let T := hexTranslateGraphIso (-w₀.1, -w₀.2)
  have hT0 : T (w₀, b) = ((0, 0), b) := by rw [hexTranslateGraphIso_apply]; ext <;> simp
  have hv₄' : hexGridGraph.Adj (hexNbr i₁ ((0, 0), b)) (T v₄) := by
    rw [← hT0, hexNbr_translate]; exact T.map_rel_iff.mpr hv₄
  have hv₅' : hexGridGraph.Adj (T v₅) (hexNbr i₁ (hexNbr i ((0, 0), b))) := by
    rw [← hT0, hexNbr_translate, hexNbr_translate]; exact T.map_rel_iff.mpr hv₅
  obtain ⟨k₁, hk₁⟩ := (hexGridGraph_adj_iff_exists_hexNbr _ _).mp hv₄'
  obtain ⟨k₂, hk₂⟩ := (hexGridGraph_adj_iff_exists_hexNbr _ _).mp hv₅'.symm
  exact horig b i i₁ k₁ k₂ hi (by rw [← hk₁, ← hT0]; exact T.injective.ne hne₄)
    (by rw [← hk₂, ← hT0, hexNbr_translate]; exact T.injective.ne hne₅)
    (by rw [← hk₁, ← hk₂]; exact T.map_rel_iff.mpr h₄₅)
private lemma hexGrid_hexagon_data (v : HexGridVertex) {i i₁ j₁ : Fin 3}
    (hi₁ : i₁ ≠ i) (hj₁ : j₁ ≠ i) (hne : i₁ ≠ j₁) :
    let v₁ := hexNbr i v; let v₂ := hexNbr j₁ v₁; let v₃ := hexNbr i₁ v
    let v₄ := hexNbr j₁ v₃; let v₅ := hexNbr i v₄
    hexNbr i₁ v₅ = v₂ ∧ v₄ ≠ v ∧ v₄ ≠ v₂ ∧ v₅ ≠ v₁ ∧ v₅ ≠ v₃ ∧ ∃ c_hex : HexCoord,
      v₂ = ((2 * c_hex.1 - v₃.1.1, 2 * c_hex.2 - v₃.1.2 - 1), !v₃.2) ∧
      v₄ = ((2 * c_hex.1 - v₁.1.1, 2 * c_hex.2 - v₁.1.2 - 1), !v₁.2) ∧
      v₅ = ((2 * c_hex.1 - v.1.1, 2 * c_hex.2 - v.1.2 - 1), !v.2) := by
  have horig : ∀ (b : Bool) (u u₁ w₁ : Fin 3), u₁ ≠ u → w₁ ≠ u → u₁ ≠ w₁ →
      let z₁ := hexNbr u ((0, 0), b); let z₂ := hexNbr w₁ z₁; let z₃ := hexNbr u₁ ((0, 0), b)
      let z₄ := hexNbr w₁ z₃; let z₅ := hexNbr u z₄
      let c₀ : HexCoord := ((z₂.1.1 + z₃.1.1) / 2, (z₂.1.2 + z₃.1.2 + 1) / 2)
      hexNbr u₁ z₅ = z₂ ∧ z₄ ≠ ((0, 0), b) ∧ z₄ ≠ z₂ ∧ z₅ ≠ z₁ ∧ z₅ ≠ z₃ ∧
        z₂ = ((2 * c₀.1 - z₃.1.1, 2 * c₀.2 - z₃.1.2 - 1), !z₃.2) ∧
        z₄ = ((2 * c₀.1 - z₁.1.1, 2 * c₀.2 - z₁.1.2 - 1), !z₁.2) ∧
        z₅ = ((2 * c₀.1 - ((0, 0), b).1.1, 2 * c₀.2 - ((0, 0), b).1.2 - 1), !((0, 0), b).2) := by
    decide
  dsimp only; rcases v with ⟨w₀, b⟩
  obtain ⟨hc, h40, h42, h51, h53, h2, h4, h5⟩ := horig b i i₁ j₁ hi₁ hj₁ hne
  have hTv : hexTranslateGraphIso w₀ ((0, 0), b) = (w₀, b) := by
    rw [hexTranslateGraphIso_apply]; ext <;> simp
  have htr : ∀ (c : HexCoord) (u z : HexGridVertex),
      u = ((2 * c.1 - z.1.1, 2 * c.2 - z.1.2 - 1), !z.2) → hexTranslateGraphIso w₀ u =
      ((2 * (c.1 + w₀.1) - (hexTranslateGraphIso w₀ z).1.1,
        2 * (c.2 + w₀.2) - (hexTranslateGraphIso w₀ z).1.2 - 1),
        !(hexTranslateGraphIso w₀ z).2) :=
    fun c u z h => by
      rw [h, hexTranslateGraphIso_apply, hexTranslateGraphIso_apply]; ext <;> dsimp <;> omega
  set c₀ : HexCoord := (((hexNbr j₁ (hexNbr i ((0, 0), b))).1.1 +
    (hexNbr i₁ ((0, 0), b)).1.1) / 2, ((hexNbr j₁ (hexNbr i ((0, 0), b))).1.2 +
    (hexNbr i₁ ((0, 0), b)).1.2 + 1) / 2)
  simp only [← hTv, hexNbr_translate]
  refine ⟨congrArg _ hc, (hexTranslateGraphIso w₀).injective.ne h40,
    (hexTranslateGraphIso w₀).injective.ne h42, (hexTranslateGraphIso w₀).injective.ne h51,
    (hexTranslateGraphIso w₀).injective.ne h53, (c₀.1 + w₀.1, c₀.2 + w₀.2), htr c₀ _ _ h2,
    htr c₀ _ _ h4, ?_⟩
  have h := htr c₀ _ ((0, 0), b) h5; rw [hTv] at h; exact h
private lemma sameSideAtEdge_iff_ne (sig : Signature) (hng : ¬ IsGodseyeSig sig)
    (x : TrihexVertex sig) {i i₁ j₁ : Fin 3} (hi₁ : i₁ ≠ i) (hj₁ : j₁ ≠ i) :
    SameSideAtEdge (trihexGraph sig) x (trihexNbr sig i x) (trihexNbr sig i₁ x)
      (trihexNbr sig j₁ (trihexNbr sig i x)) ↔ i₁ ≠ j₁ := by
  obtain ⟨v, rfl⟩ := exists_trihexRep sig x; constructor
  · rintro ⟨_, _, _, _, _, heq | ⟨p₁, p₂, hp₁x, hp₁y, _, _, hp₂x, hp₂y, _, _, hap₁, hp₁₂, hp₂b⟩⟩
    · intro hsame; subst hsame
      rw [trihexNbr_mk, trihexNbr_mk, trihexNbr_mk, trihexVertexMk_eq_iff] at heq
      rcases v with ⟨⟨u, k⟩, b⟩; rcases heq with ⟨w, _, h1 | h2⟩
      · have hb := congrArg Prod.snd h1
        cases b <;> fin_cases i <;> fin_cases i₁ <;>
          simp only [hexNbr_mk_zero, hexNbr_mk_one, hexNbr_mk_two, hexNbr0_false, hexNbr0_true,
            hexNbr1_false, hexNbr1_true, hexNbr2_false, hexNbr2_true] at hb <;>
          cases hb
      · cases b <;> fin_cases i <;> fin_cases i₁ <;>
          simp only [hexNbr_mk_zero, hexNbr_mk_one, hexNbr_mk_two, hexNbr0_false, hexNbr0_true,
            hexNbr1_false, hexNbr1_true, hexNbr2_false, hexNbr2_true, Prod.ext_iff] at h2 <;>
          first | exact absurd rfl hi₁ | omega
    · intro hsame; subst hsame; rw [trihexNbr_mk] at hap₁
      obtain ⟨v₄, hv₄, rfl⟩ := exists_hexGrid_adj_of_trihex_adj sig (hexNbr i₁ v) hap₁
      obtain ⟨v₅, hv₅, rfl⟩ := exists_hexGrid_adj_of_trihex_adj sig v₄ hp₁₂
      obtain ⟨v₆, hv₆, hmk₆⟩ := exists_hexGrid_adj_of_trihex_adj sig v₅ hp₂b
      have hv₆_eq : v₆ = hexNbr i₁ (hexNbr i v) := hexGrid_six_walk_closed_of_not_godseye hng
        ((hexGridGraph_adj_iff_exists_hexNbr _ _).mpr ⟨i₁, rfl⟩).symm
        ((hexGridGraph_adj_iff_exists_hexNbr _ _).mpr ⟨i, rfl⟩).symm
        ((hexGridGraph_adj_iff_exists_hexNbr _ _).mpr ⟨i₁, rfl⟩) hv₄ hv₅ hv₆
        (by rw [hmk₆, trihexNbr_mk, trihexNbr_mk])
      exact hexGridGraph_no_short_bypass v v₄ v₅ hi₁ hv₄ (hv₆_eq ▸ hv₆) hv₅
        (fun h => hp₁x (by rw [h])) (fun h => hp₂y (by rw [trihexNbr_mk, h]))
  · intro hne; let mk := trihexVertexMk sig; set x' := mk v; set y' := trihexNbr sig i x'
    set a' := trihexNbr sig i₁ x'; set b' := trihexNbr sig j₁ y'
    refine ⟨trihexGraph_adj_nbr_self sig x' i, trihexGraph_adj_nbr_self sig x' i₁,
      trihexGraph_adj_nbr_self sig y' j₁, fun h => hi₁ (trihexNbr_inj sig x' h),
      fun h => hj₁ (trihexNbr_inj sig y' (h.trans (trihexNbr_involutive sig i x').symm)), ?_⟩
    by_cases hab : a' = b'; · exact Or.inl hab
    right; set v₁ := hexNbr i v; set v₂ := hexNbr j₁ v₁; set v₃ := hexNbr i₁ v
    set v₄ := hexNbr j₁ v₃; set v₅ := hexNbr i v₄
    obtain ⟨hclose, hne40, hne42, hne51, hne53, c_hex, hc2', hc4', hc5'⟩ :=
      hexGrid_hexagon_data v hi₁ hj₁ hne
    have hy' : y' = mk v₁ := trihexNbr_mk sig i v; have ha' : a' = mk v₃ := trihexNbr_mk sig i₁ v
    have hb' : b' = mk v₂ := by dsimp only [b', y', x']; rw [trihexNbr_mk, trihexNbr_mk]
    have hc_not : c_hex ∉ specialLattice sig := fun hmem => hab (by
      rw [ha', hb']; dsimp only [v₂]; rw [hc2']
      exact ((trihexVertexMk_halfTurn_eq_iff sig c_hex v₃).mpr hmem).symm)
    have hadj : ∀ u k, hexGridGraph.Adj u (hexNbr k u) :=
      fun u k => (hexGridGraph_adj_iff_exists_hexNbr u _).mpr ⟨k, rfl⟩
    have gadj : ∀ u k, (trihexGraph sig).Adj (mk u) (mk (hexNbr k u)) :=
      fun u k => ⟨u, hexNbr k u, rfl, rfl, hadj u k⟩
    have hp1a : (trihexGraph sig).Adj a' (mk v₄) := ha'.symm ▸ gadj v₃ j₁
    have h52 : hexGridGraph.Adj v₅ v₂ := by dsimp only [v₂]; rw [← hclose]; exact hadj v₅ i₁
    have hp2b : (trihexGraph sig).Adj (mk v₅) b' := hb'.symm ▸ ⟨v₅, v₂, rfl, rfl, h52⟩
    refine ⟨mk v₄, mk v₅, hexGrid_two_step_mk_ne sig (hadj v₃ j₁).symm (hadj v i₁).symm hne40,
      fun h => hc_not ((trihexVertexMk_halfTurn_eq_iff sig c_hex v₁).mp
        (by dsimp only [v₄] at h; rw [← hc4']; exact h.trans hy')),
      (trihexGraph sig).ne_of_adj hp1a.symm,
      hb'.symm ▸ hexGrid_two_step_mk_ne sig (hadj v₄ i) h52 hne42,
      fun h => hc_not ((trihexVertexMk_halfTurn_eq_iff sig c_hex v).mp
        (by dsimp only [v₅] at h; rw [← hc5']; exact h)),
      hy'.symm ▸ hexGrid_two_step_mk_ne sig h52 (hadj v₁ j₁).symm hne51,
      ha'.symm ▸ hexGrid_two_step_mk_ne sig (hadj v₄ i).symm (hadj v₃ j₁).symm hne53,
      (trihexGraph sig).ne_of_adj hp2b, hp1a, gadj v₄ i, hp2b⟩
private lemma exists_stepFin3 (sig₁ sig₂ : Signature) (e : trihexGraph sig₁ ≃g trihexGraph sig₂)
    (x : TrihexVertex sig₁) : ∃ s j : Fin 3, (s = 1 ∨ s = 2) ∧ StepFin3 e s j x := by
  have hmem (i : Fin 3) : ∃ k : Fin 3, e (trihexNbr sig₁ i x) = trihexNbr sig₂ k (e x) := by
    have hadj := e.map_rel_iff.mpr (trihexGraph_adj_nbr_self sig₁ x i)
    rw [trihexGraph_adj_iff] at hadj; rcases hadj with h | h | h <;>
      [exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩]
  obtain ⟨k0, hk0⟩ := hmem 0; obtain ⟨k1, hk1⟩ := hmem 1; obtain ⟨k2, hk2⟩ := hmem 2
  have hne : ∀ {a b ka kb : Fin 3}, a ≠ b → e (trihexNbr sig₁ a x) = trihexNbr sig₂ ka (e x) →
      e (trihexNbr sig₁ b x) = trihexNbr sig₂ kb (e x) → ka ≠ kb :=
    fun hab ha hb h => hab (trihexNbr_inj sig₁ x (e.injective (ha.trans (h ▸ hb.symm))))
  have haff : ∀ {a b c : Fin 3}, a ≠ b → a ≠ c → b ≠ c → ((b - a) = 1 ∨ (b - a) = 2) ∧
      (b - a) * 0 - (-a) = a ∧ (b - a) * 1 - (-a) = b ∧ (b - a) * 2 - (-a) = c := by
    intro a b c h01 h02 h12; fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12 | decide
  obtain ⟨hs, h0, h1, h2⟩ := haff (hne (by decide) hk0 hk1)
    (hne (by decide) hk0 hk2) (hne (by decide) hk1 hk2)
  refine ⟨k1 - k0, -k0, hs, fun i => ?_⟩
  fin_cases i <;> [exact hk0.trans (congrArg (fun k => trihexNbr sig₂ k (e x)) h0.symm);
    exact hk1.trans (congrArg (fun k => trihexNbr sig₂ k (e x)) h1.symm);
    exact hk2.trans (congrArg (fun k => trihexNbr sig₂ k (e x)) h2.symm)]
private lemma stepFin3_propagate {sig₁ sig₂ : Signature} (hng₁ : ¬ IsGodseyeSig sig₁)
    (e : trihexGraph sig₁ ≃g trihexGraph sig₂) (s j k : Fin 3) (hs : s = 1 ∨ s = 2)
    (x : TrihexVertex sig₁) (hx : StepFin3 e s j x) : StepFin3 e s j (trihexNbr sig₁ k x) := by
  have hng₂ : ¬ IsGodseyeSig sig₂ := fun h2 => hng₁ ((isGodseyeSig_iff_of_graphIso e).mpr h2)
  set y := trihexNbr sig₁ k x; obtain ⟨s', j', -, hy⟩ := exists_stepFin3 sig₁ sig₂ e y; intro i
  by_cases hik : i = k
  · subst hik; rw [trihexNbr_involutive, ← trihexNbr_involutive sig₂ (s * i - j) (e x), ← hx i]
  · have hns1 : ¬ SameSideAtEdge (trihexGraph sig₁) x y
        (trihexNbr sig₁ i x) (trihexNbr sig₁ i y) := by
      rw [sameSideAtEdge_iff_ne sig₁ hng₁ x hik hik]; exact not_not.mpr rfl
    have hns2 : ¬ SameSideAtEdge (trihexGraph sig₂) (e x) (e y) (e (trihexNbr sig₁ i x))
        (e (trihexNbr sig₁ i y)) := fun h => hns1
      (by simpa only [RelIso.symm_apply_apply] using sameSideAtEdge_map e.symm h)
    have hmk : s * i - j ≠ s * k - j := by
      rcases hs with rfl | rfl <;> fin_cases i <;> fin_cases k <;> fin_cases j <;>
        (try exact absurd rfl hik) <;> decide
    have hmk' : s' * i - j' ≠ s * k - j := fun heq => e.injective.ne
      (fun h => hik (trihexNbr_inj sig₁ y (h.trans (trihexNbr_involutive sig₁ k x).symm)))
      (by rw [hy i, heq, hx k, trihexNbr_involutive])
    rw [hx i, hy i, hx k, sameSideAtEdge_iff_ne sig₂ hng₂ (e x) hmk hmk'] at hns2
    have heq : s * i - j = s' * i - j' := by by_contra hne; exact hns2 hne
    rw [hy i, ← heq]

/-- Graph isomorphism equivalence: if `trihexGraph sig₁` and `trihexGraph sig₂` are isomorphic
as graphs, then `sig₂` is equivalent either to `sig₁` or to `mirrorSig sig₁`. -/
theorem sig_graphIso_imp_sigEquiv_or_mirror (sig₁ sig₂ : Signature)
    (h : Nonempty (trihexGraph sig₁ ≃g trihexGraph sig₂)) :
    SigEquiv sig₁ sig₂ ∨ SigEquiv (mirrorSig sig₁) sig₂ := by
  obtain ⟨e⟩ := h
  by_cases hg : IsGodseyeSig sig₁
  · have hv : verticesCount sig₁ = verticesCount sig₂ := by
      rw [← trihexVertex_card sig₁, ← trihexVertex_card sig₂]; exact Nat.card_congr e.toEquiv
    exact Or.inl (sigEquiv_of_isGodseyeSig hg ((isGodseyeSig_iff_of_graphIso e).mp hg) hv)
  · obtain ⟨s, j, hs, hx0⟩ := exists_stepFin3 sig₁ sig₂ e (trihexVertexMk sig₁ ((0, 0), false))
    have hall : ∀ v : HexGridVertex, StepFin3 e s j (trihexVertexMk sig₁ v) :=
      hexGrid_all_of_step _ hx0
        (fun v hv => by
          simpa [trihexNbr_mk, hexNbr_zero] using stepFin3_propagate hg e s j 0 hs _ hv)
        (fun v hv => by
          simpa [trihexNbr_mk, hexNbr_one] using stepFin3_propagate hg e s j 1 hs _ hv)
        (fun v hv => by
          simpa [trihexNbr_mk, hexNbr_two] using stepFin3_propagate hg e s j 2 hs _ hv)
    have hall_q : ∀ x : TrihexVertex sig₁, StepFin3 e s j x := fun x => by
      obtain ⟨v, rfl⟩ := exists_trihexRep sig₁ x; exact hall v
    rcases hs with rfl | rfl
    · refine Or.inl (sigEquiv_of_orientationPreservingTrihexIso e fun x => ?_)
      change IsCyclicShift3 (e (trihexNbr sig₁ 0 x), e (trihexNbr sig₁ 1 x),
        e (trihexNbr sig₁ 2 x)) _
      rw [hall_q x 0, hall_q x 1, hall_q x 2]
      fin_cases j <;> [exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl)]
    · let m := trihexGraphIsoMirror sig₁
      refine Or.inr (sigEquiv_of_orientationPreservingTrihexIso (m.symm.trans e) fun x' => ?_)
      set x := m.symm x'; have hx' : m x = x' := m.apply_symm_apply x'
      have hmn := trihexGraphIsoMirror_nbr sig₁ x
      change IsCyclicShift3 (e (m.symm (trihexNbr (mirrorSig sig₁) 0 x')),
        e (m.symm (trihexNbr (mirrorSig sig₁) 1 x')),
        e (m.symm (trihexNbr (mirrorSig sig₁) 2 x'))) _
      rw [(RelIso.symm_apply_eq _).mpr (hx' ▸ hmn.1.symm),
        (RelIso.symm_apply_eq _).mpr (hx' ▸ hmn.2.2.symm),
        (RelIso.symm_apply_eq _).mpr (hx' ▸ hmn.2.1.symm), hall_q x 0, hall_q x 2, hall_q x 1]
      fin_cases j <;> [exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl)]

end Papers.arxiv_2501_09170
end
