module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "On algebras of conjugacy
   classes of symmetric groups with respect to Young subgroups", arXiv:2509.07148 (v1),
   https://arxiv.org/abs/2509.07148. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07148.ColoredSurfaces

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Arbitrary Chamber Labelings and Eq. `\eqref{eq:1}`

This module complements `Papers.«arxiv-2509.07148».ColoredSurfaces` by formalizing arbitrary
(not necessarily color-preserving) `{1, ..., N}` chamber labelings of colored checker triangulated
surfaces from Section 8 of Yury A. Neretin, *On algebras of conjugacy classes of symmetric groups
with respect to Young subgroups* (`arXiv:2509.07148v1`).

## Main declarations

- `ArbLabeledColoredSurface`, `ArbLabeledColoredSurfaceQuot`,
  `ArbLabeledColoredSurfaceWithProfile`: arbitrarily `{1, ..., N}`-labeled colored checker
  triangulated surfaces (`\wh\kop_{\{m_j\}}[\lambda,\mu,\nu]`).
- `tripleEquivArbLabeledColoredSurface`: canonical encoding as triples `(u, v, col')` on
  `Fin (∑ j, m j)` with `colorMult col' = m`.
- `card_arbLabeled_fiber_mul_autCard`: fiber orbit-stabilizer identity with full symmetric group
  order `(∑ j, m j)!`.
- `eq1_card_arbLabeledSurfaceWithProfile`: Eq. `\eqref{eq:1}` verbatim with factor `N!`.
- `card_arbLabeled_mul_youngSubgroup`: exact multinomial ratio
  `#\wh\kop^{\mathrm{arb}} * (#Y) = N! * #\wh\kop^{\mathrm{col}}` comparing arbitrary and
  color-preserving labelings.

## Source correspondence

- Section 8, Eq. `\eqref{eq:1}`: `eq1_card_arbLabeledSurfaceWithProfile`.
- Comparison with Observation 4 (`\label{obs:last-correspondence}`):
  `card_arbLabeled_mul_youngSubgroup`.
-/

@[expose] public section

namespace Papers.arxiv_2509_07148

open Equiv Equiv.Perm Finset

section ArbLabeled

variable {ι : Type*}

/-- A colored checker surface with multiplicities `m` equipped with an arbitrary (not necessarily
color-preserving) chamber labeling `Chamber ≃ Fin (∑ j, m j)`. -/
structure ArbLabeledColoredSurface [Fintype ι] [DecidableEq ι] (m : ι → ℕ) where
  /-- The underlying chamber-colored checker surface. -/
  colored : ColoredCheckerSurface ι
  /-- Prescribed chamber color multiplicities. -/
  colorMult_eq : colorMult colored.chamberColor = m
  /-- Arbitrary enumeration of the `N = ∑ j, m j` chambers by `Fin (∑ j, m j)`. -/
  label : colored.surface.Chamber ≃ Fin (∑ j : ι, m j)

namespace ArbLabeledColoredSurface

/-- A label-preserving colored-surface isomorphism between two arbitrarily labeled surfaces. -/
@[ext]
structure LabeledIso [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (L₁ L₂ : ArbLabeledColoredSurface m) : Type where
  /-- Isomorphism of the underlying colored surfaces. -/
  toIso : L₁.colored.Iso L₂.colored
  /-- Compatibility with chamber labelings. -/
  map_label : ∀ c, L₂.label (toIso.toIso.toEquiv c) = L₁.label c

/-- Setoid of label-preserving isomorphism on `ArbLabeledColoredSurface m`. -/
def setoid [Fintype ι] [DecidableEq ι] (m : ι → ℕ) :
    Setoid (ArbLabeledColoredSurface m) where
  r L₁ L₂ := Nonempty (L₁.LabeledIso L₂)
  iseqv :=
    ⟨fun L => ⟨⟨ColoredCheckerSurface.Iso.refl L.colored, fun _ => rfl⟩⟩,
      fun ⟨f⟩ => ⟨⟨f.toIso.symm, fun c => by
        have h := f.map_label (f.toIso.toIso.toEquiv.symm c)
        simpa only [ColoredCheckerSurface.Iso.symm_toIso, CheckerSurface.Iso.symm_toEquiv,
          Equiv.apply_symm_apply] using h.symm⟩⟩,
      fun ⟨f⟩ ⟨g⟩ => ⟨⟨f.toIso.trans g.toIso, fun c => by
        simp [g.map_label, f.map_label]⟩⟩⟩

/-- Canonical triple `(u, v, col')` on `Fin (∑ j, m j)` encoding an arbitrarily labeled surface. -/
def toTriple [Fintype ι] [DecidableEq ι] {m : ι → ℕ} (L : ArbLabeledColoredSurface m) :
    Equiv.Perm (Fin (∑ j : ι, m j)) × Equiv.Perm (Fin (∑ j : ι, m j)) ×
      { col : Fin (∑ j : ι, m j) → ι // colorMult col = m } :=
  (L.label.permCongr L.colored.surface.nearGluing,
   L.label.permCongr L.colored.surface.midGluing,
   ⟨fun i => L.colored.chamberColor (L.label.symm i), by
     have h : colorMult (fun i => L.colored.chamberColor (L.label.symm i)) =
         colorMult L.colored.chamberColor := by
       funext j
       rw [colorMult_def, colorMult_def]
       refine Finset.card_bij (fun i _ => L.label.symm i) ?_ ?_ ?_
       · intro i hi
         simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi
       · intro i₁ _ i₂ _ h
         exact L.label.symm.injective h
       · intro c hc
         simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
         exact ⟨L.label c, by simp [hc], L.label.symm_apply_apply c⟩
     exact h.trans L.colorMult_eq⟩)

/-- Canonical arbitrarily labeled surface constructed from `(u, v, col')` on `Fin (∑ j, m j)`. -/
def ofTriple [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (t : Equiv.Perm (Fin (∑ j : ι, m j)) × Equiv.Perm (Fin (∑ j : ι, m j)) ×
      { col : Fin (∑ j : ι, m j) → ι // colorMult col = m }) :
    ArbLabeledColoredSurface m where
  colored :=
    { surface :=
        { Chamber := Fin (∑ j : ι, m j)
          nearGluing := t.1
          midGluing := t.2.1 }
      chamberColor := t.2.2.1 }
  colorMult_eq := t.2.2.2
  label := Equiv.refl _

end ArbLabeledColoredSurface

/-- Isomorphism classes of arbitrarily labeled colored checker surfaces (`\wh\kop_{\{m_j\}}`). -/
abbrev ArbLabeledColoredSurfaceQuot [Fintype ι] [DecidableEq ι] (m : ι → ℕ) :=
  Quotient (ArbLabeledColoredSurface.setoid m)

/-- Canonical bijection between `ArbLabeledColoredSurfaceQuot m` and triples `(u, v, col')` on
`Fin (∑ j, m j)` with `colorMult col' = m`. -/
def tripleEquivArbLabeledColoredSurface [Fintype ι] [DecidableEq ι] (m : ι → ℕ) :
    (Equiv.Perm (Fin (∑ j : ι, m j)) × Equiv.Perm (Fin (∑ j : ι, m j)) ×
      { col : Fin (∑ j : ι, m j) → ι // colorMult col = m }) ≃
      ArbLabeledColoredSurfaceQuot m where
  toFun t := Quotient.mk _ (ArbLabeledColoredSurface.ofTriple t)
  invFun := Quotient.lift ArbLabeledColoredSurface.toTriple fun L₁ L₂ ⟨f⟩ => by
    refine Prod.ext ?_ (Prod.ext ?_ (Subtype.ext (funext fun i => ?_)))
    · ext i
      have h1 : f.toIso.toIso.toEquiv (L₁.label.symm i) = L₂.label.symm i := by
        apply L₂.label.injective
        rw [f.map_label, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have h2 : L₁.label (L₁.colored.surface.nearGluing (L₁.label.symm i)) =
          L₂.label (L₂.colored.surface.nearGluing (L₂.label.symm i)) := by
        rw [← f.map_label, f.toIso.toIso.map_nearGluing, h1]
      exact congrArg Fin.val h2
    · ext i
      have h1 : f.toIso.toIso.toEquiv (L₁.label.symm i) = L₂.label.symm i := by
        apply L₂.label.injective
        rw [f.map_label, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have h2 : L₁.label (L₁.colored.surface.midGluing (L₁.label.symm i)) =
          L₂.label (L₂.colored.surface.midGluing (L₂.label.symm i)) := by
        rw [← f.map_label, f.toIso.toIso.map_midGluing, h1]
      exact congrArg Fin.val h2
    · have h1 : f.toIso.toIso.toEquiv (L₁.label.symm i) = L₂.label.symm i := by
        apply L₂.label.injective
        rw [f.map_label, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      change L₁.colored.chamberColor (L₁.label.symm i) = L₂.colored.chamberColor (L₂.label.symm i)
      rw [← f.toIso.map_chamberColor, h1]
  left_inv t := by
    rcases t with ⟨u, v, ⟨col, hcol⟩⟩
    rfl
  right_inv q := Quotient.inductionOn q fun L => Quotient.sound ⟨{
    toIso :=
      { toIso :=
          { toEquiv := L.label.symm
            map_nearGluing := fun i => by
              change L.label.symm (L.label (L.colored.surface.nearGluing (L.label.symm i))) =
                L.colored.surface.nearGluing (L.label.symm i)
              simp
            map_midGluing := fun i => by
              change L.label.symm (L.label (L.colored.surface.midGluing (L.label.symm i))) =
                L.colored.surface.midGluing (L.label.symm i)
              simp }
        map_chamberColor := fun _ => rfl }
    map_label := fun i => L.label.apply_symm_apply i }⟩

noncomputable instance instFintypeArbLabeledColoredSurfaceQuot [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) : Fintype (ArbLabeledColoredSurfaceQuot m) :=
  Fintype.ofEquiv _ (tripleEquivArbLabeledColoredSurface m)

/-- Forgetful map from arbitrarily labeled colored surfaces to unlabeled colored surfaces. -/
def ArbLabeledColoredSurfaceQuot.toUnlabeled [Fintype ι] [DecidableEq ι] (m : ι → ℕ) :
    ArbLabeledColoredSurfaceQuot m → UnlabeledColoredSurface m :=
  Quotient.map (fun L => ⟨L.colored, L.colorMult_eq⟩) fun _ _ ⟨f⟩ => ⟨f.toIso⟩

/-- Arbitrarily labeled colored checker surfaces with prescribed neck mess profile `(lam, mu, nu)`.
-/
abbrev ArbLabeledColoredSurfaceWithProfile [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
    (lam mu nu : NeckMessClass ι) :=
  { L : ArbLabeledColoredSurfaceQuot m //
      (ArbLabeledColoredSurfaceQuot.toUnlabeled m L).nearIRFarUVClass = lam ∧
      (ArbLabeledColoredSurfaceQuot.toUnlabeled m L).midIRFarUVClass = mu ∧
      (ArbLabeledColoredSurfaceQuot.toUnlabeled m L).nearIRMidIRPlusClass = nu }

noncomputable instance instFintypeArbLabeledColoredSurfaceWithProfile [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (lam mu nu : NeckMessClass ι) :
    Fintype (ArbLabeledColoredSurfaceWithProfile m lam mu nu) := by
  classical
  infer_instance

/-- Forgetful map from `ArbLabeledColoredSurfaceWithProfile` to `ColoredSurfaceWithProfile`. -/
def ArbLabeledColoredSurfaceWithProfile.toUnlabeled [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
    (lam mu nu : NeckMessClass ι) (L : ArbLabeledColoredSurfaceWithProfile m lam mu nu) :
    ColoredSurfaceWithProfile m lam mu nu :=
  ⟨ArbLabeledColoredSurfaceQuot.toUnlabeled m L.1, L.2⟩

private def tripleSymStab {N : ℕ} (u v : Equiv.Perm (Fin N)) (col : Fin N → ι) :
    Subgroup (Equiv.Perm (Fin N)) where
  carrier := {σ | σ * u * σ⁻¹ = u ∧ σ * v * σ⁻¹ = v ∧ ∀ i, col (σ i) = col i}
  mul_mem' {σ₁ σ₂} h₁ h₂ := by
    refine ⟨?_, ?_, fun i => by rw [Equiv.Perm.mul_apply, h₁.2.2, h₂.2.2]⟩
    · calc
        σ₁ * σ₂ * u * (σ₁ * σ₂)⁻¹
          = σ₁ * (σ₂ * u * σ₂⁻¹) * σ₁⁻¹ := by group
        _ = σ₁ * u * σ₁⁻¹ := by rw [h₂.1]
        _ = u := h₁.1
    · calc
        σ₁ * σ₂ * v * (σ₁ * σ₂)⁻¹
          = σ₁ * (σ₂ * v * σ₂⁻¹) * σ₁⁻¹ := by group
        _ = σ₁ * v * σ₁⁻¹ := by rw [h₂.2.1]
        _ = v := h₁.2.1
  one_mem' := ⟨by simp, by simp, fun _ => rfl⟩
  inv_mem' {σ} h := by
    refine ⟨?_, ?_, fun i => ?_⟩
    · calc
        σ⁻¹ * u * (σ⁻¹)⁻¹ = σ⁻¹ * (σ * u * σ⁻¹) * σ := by rw [h.1]; simp
        _ = u := by group
    · calc
        σ⁻¹ * v * (σ⁻¹)⁻¹ = σ⁻¹ * (σ * v * σ⁻¹) * σ := by rw [h.2.1]; simp
        _ = v := by group
    · have hc := h.2.2 (σ⁻¹ i)
      simpa using hc.symm

/-- Fiber orbit-stabilizer identity for arbitrary `{1, ..., N}` labelings: the number of
arbitrarily labeled surfaces mapping to `H°` multiplied by `#Aut(H°)` equals `(∑ j, m j)!`. -/
theorem card_arbLabeled_fiber_mul_autCard [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
    (H₀ : UnlabeledColoredSurface m) :
    #{L : ArbLabeledColoredSurfaceQuot m | ArbLabeledColoredSurfaceQuot.toUnlabeled m L = H₀} *
        H₀.autCard =
      (∑ j : ι, m j).factorial := by
  classical
  refine Quotient.inductionOn H₀ fun ⟨H, hm⟩ => ?_
  have hcardH : Fintype.card H.surface.Chamber = ∑ j : ι, m j := by
    rw [← sum_colorMult H.chamberColor, hm]
  let e₀ : H.surface.Chamber ≃ Fin (∑ j : ι, m j) := Fintype.equivFinOfCardEq hcardH
  let L₀ : ArbLabeledColoredSurface m := ⟨H, hm, e₀⟩
  let t₀ := L₀.toTriple
  let u₀ := t₀.1
  let v₀ := t₀.2.1
  let col₀ := t₀.2.2.1
  have hH₀ : UnlabeledColoredSurface.mk H hm =
      ArbLabeledColoredSurfaceQuot.toUnlabeled m (tripleEquivArbLabeledColoredSurface m t₀) := by
    change UnlabeledColoredSurface.mk H hm =
      UnlabeledColoredSurface.mk (ArbLabeledColoredSurface.ofTriple t₀).colored
        (ArbLabeledColoredSurface.ofTriple t₀).colorMult_eq
    rw [UnlabeledColoredSurface.mk_eq_mk_iff]
    exact ⟨{
      toIso :=
        { toEquiv := e₀
          map_nearGluing := fun c => by
            change e₀ (H.surface.nearGluing c) =
              e₀ (H.surface.nearGluing (e₀.symm (e₀ c)))
            simp
          map_midGluing := fun c => by
            change e₀ (H.surface.midGluing c) =
              e₀ (H.surface.midGluing (e₀.symm (e₀ c)))
            simp }
      map_chamberColor := fun c => by
        change H.chamberColor (e₀.symm (e₀ c)) = H.chamberColor c
        simp }⟩
  have haut : (UnlabeledColoredSurface.mk H hm).autCard =
      Nat.card (tripleSymStab u₀ v₀ col₀) := by
    rw [UnlabeledColoredSurface.autCard_mk]
    let isoStab : ColoredCheckerSurface.Aut H ≃* tripleSymStab u₀ v₀ col₀ :=
      { toFun := fun f =>
          ⟨e₀.permCongr f.toIso.toEquiv,
            ⟨by
              rw [mul_inv_eq_iff_eq_mul]
              ext i
              simp only [Equiv.Perm.mul_apply, u₀, t₀, L₀, ArbLabeledColoredSurface.toTriple,
                Equiv.permCongr_apply, Equiv.symm_apply_apply]
              rw [f.toIso.map_nearGluing],
             by
              rw [mul_inv_eq_iff_eq_mul]
              ext i
              simp only [Equiv.Perm.mul_apply, v₀, t₀, L₀, ArbLabeledColoredSurface.toTriple,
                Equiv.permCongr_apply, Equiv.symm_apply_apply]
              rw [f.toIso.map_midGluing],
             fun i => by
              change H.chamberColor (e₀.symm (e₀ (f.toIso.toEquiv (e₀.symm i)))) =
                H.chamberColor (e₀.symm i)
              rw [e₀.symm_apply_apply, f.map_chamberColor]⟩⟩
        invFun := fun σ =>
          { toIso :=
              { toEquiv := e₀.symm.permCongr (σ : Equiv.Perm _)
                map_nearGluing := fun c => by
                  apply e₀.injective
                  have hu : (σ : Equiv.Perm _) * u₀ = u₀ * (σ : Equiv.Perm _) := by
                    rw [← mul_inv_eq_iff_eq_mul]; exact σ.2.1
                  simpa [u₀, t₀, L₀, ArbLabeledColoredSurface.toTriple] using
                    DFunLike.congr_fun hu (e₀ c)
                map_midGluing := fun c => by
                  apply e₀.injective
                  have hv : (σ : Equiv.Perm _) * v₀ = v₀ * (σ : Equiv.Perm _) := by
                    rw [← mul_inv_eq_iff_eq_mul]; exact σ.2.2.1
                  simpa [v₀, t₀, L₀, ArbLabeledColoredSurface.toTriple] using
                    DFunLike.congr_fun hv (e₀ c) }
            map_chamberColor := fun c => by
              have hc := σ.2.2.2 (e₀ c)
              simpa [col₀, t₀, L₀, ArbLabeledColoredSurface.toTriple] using hc }
        left_inv := fun f => ColoredCheckerSurface.Iso.ext (CheckerSurface.Iso.ext
          (Equiv.ext fun c => by
            change e₀.symm (e₀ (f.toIso.toEquiv (e₀.symm (e₀ c)))) = f.toIso.toEquiv c
            simp))
        right_inv := fun σ => Subtype.ext (Equiv.ext fun i => by
          change e₀ (e₀.symm ((σ : Equiv.Perm _) (e₀ (e₀.symm i)))) = (σ : Equiv.Perm _) i
          simp)
        map_mul' := fun f g => Subtype.ext (Equiv.ext fun i => by
          change e₀ (f.toIso.toEquiv (g.toIso.toEquiv (e₀.symm i))) =
            e₀ (f.toIso.toEquiv (e₀.symm (e₀ (g.toIso.toEquiv (e₀.symm i)))))
          simp) }
    exact Nat.card_congr isoStab.toEquiv
  change #{L : ArbLabeledColoredSurfaceQuot m |
      ArbLabeledColoredSurfaceQuot.toUnlabeled m L = UnlabeledColoredSurface.mk H hm} *
      (UnlabeledColoredSurface.mk H hm).autCard = _
  rw [haut]
  let e := tripleEquivArbLabeledColoredSurface m
  have hcolAct : ∀ σ : Equiv.Perm (Fin (∑ j : ι, m j)),
      colorMult (fun i => col₀ (σ⁻¹ i)) = m := fun σ => by
    have h : colorMult (fun i => col₀ (σ⁻¹ i)) = colorMult col₀ := by
      funext j
      rw [colorMult_def, colorMult_def]
      refine Finset.card_bij (fun i _ => σ⁻¹ i) ?_ ?_ ?_
      · intro i hi
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi
      · intro i₁ _ i₂ _ h
        exact σ⁻¹.injective h
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨σ i, by simp [hi], by simp⟩
    exact h.trans t₀.2.2.2
  let actTriple : Equiv.Perm (Fin (∑ j : ι, m j)) →
      Equiv.Perm (Fin (∑ j : ι, m j)) × Equiv.Perm (Fin (∑ j : ι, m j)) ×
        { col : Fin (∑ j : ι, m j) → ι // colorMult col = m } :=
    fun σ => (σ * u₀ * σ⁻¹, σ * v₀ * σ⁻¹, ⟨fun i => col₀ (σ⁻¹ i), hcolAct σ⟩)
  let fiberEquiv : Equiv.Perm (Fin (∑ j : ι, m j)) ⧸ tripleSymStab u₀ v₀ col₀ ≃
      { L : ArbLabeledColoredSurfaceQuot m //
          ArbLabeledColoredSurfaceQuot.toUnlabeled m L = UnlabeledColoredSurface.mk H hm } :=
    Equiv.ofBijective
      (Quotient.lift
        (fun σ : Equiv.Perm (Fin (∑ j : ι, m j)) =>
          ⟨e (actTriple σ), by
            rw [hH₀]
            change UnlabeledColoredSurface.mk
                (ArbLabeledColoredSurface.ofTriple (actTriple σ)).colored _ =
              UnlabeledColoredSurface.mk
                (ArbLabeledColoredSurface.ofTriple t₀).colored _
            rw [UnlabeledColoredSurface.mk_eq_mk_iff]
            exact ⟨{
              toIso :=
                { toEquiv := (σ.symm : Fin (∑ j : ι, m j) ≃ Fin (∑ j : ι, m j))
                  map_nearGluing := fun i => by
                    change σ.symm (σ (u₀ (σ.symm i))) = u₀ (σ.symm i)
                    exact σ.symm_apply_apply _
                  map_midGluing := fun i => by
                    change σ.symm (σ (v₀ (σ.symm i))) = v₀ (σ.symm i)
                    exact σ.symm_apply_apply _ }
              map_chamberColor := fun _ => rfl }⟩⟩)
        fun σ₁ σ₂ hσ => Subtype.ext <| congrArg e <| by
          have hmem := QuotientGroup.leftRel_apply.mp hσ
          have h1 : σ₁⁻¹ * σ₂ * u₀ * (σ₂⁻¹ * σ₁) = u₀ := by
            simpa [tripleSymStab, mul_inv_rev] using hmem.1
          have h2 : σ₁⁻¹ * σ₂ * v₀ * (σ₂⁻¹ * σ₁) = v₀ := by
            simpa [tripleSymStab, mul_inv_rev] using hmem.2.1
          have h3 : ∀ i, col₀ ((σ₁⁻¹ * σ₂) i) = col₀ i := hmem.2.2
          refine Prod.ext (Equiv.ext fun i => ?_)
            (Prod.ext (Equiv.ext fun i => ?_) (Subtype.ext (funext fun i => ?_)))
          · calc
              (σ₁ * u₀ * σ₁⁻¹) i
                = (σ₁ * (σ₁⁻¹ * σ₂ * u₀ * (σ₂⁻¹ * σ₁)) * σ₁⁻¹) i := by rw [h1]
              _ = (σ₂ * u₀ * σ₂⁻¹) i := by group
          · calc
              (σ₁ * v₀ * σ₁⁻¹) i
                = (σ₁ * (σ₁⁻¹ * σ₂ * v₀ * (σ₂⁻¹ * σ₁)) * σ₁⁻¹) i := by rw [h2]
              _ = (σ₂ * v₀ * σ₂⁻¹) i := by group
          · dsimp only [actTriple]
            have hc := h3 (σ₂⁻¹ i)
            simpa using hc)
      ⟨fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun σ₁ σ₂ heq => by
        have ht := e.injective (congrArg Subtype.val heq)
        have hu : σ₁ * u₀ * σ₁⁻¹ = σ₂ * u₀ * σ₂⁻¹ := congrArg Prod.fst ht
        have hv : σ₁ * v₀ * σ₁⁻¹ = σ₂ * v₀ * σ₂⁻¹ := congrArg (fun p => p.2.1) ht
        have hcol : (fun i => col₀ (σ₁⁻¹ i)) = (fun i => col₀ (σ₂⁻¹ i)) :=
          congrArg (fun p => p.2.2.1) ht
        refine Quotient.sound (QuotientGroup.leftRel_apply.mpr ⟨?_, ?_, fun i => ?_⟩)
        · rw [mul_inv_rev, inv_inv]
          calc
            σ₁⁻¹ * σ₂ * u₀ * (σ₂⁻¹ * σ₁) = σ₁⁻¹ * (σ₂ * u₀ * σ₂⁻¹) * σ₁ := by group
            _ = σ₁⁻¹ * (σ₁ * u₀ * σ₁⁻¹) * σ₁ := by rw [← hu]
            _ = u₀ := by group
        · rw [mul_inv_rev, inv_inv]
          calc
            σ₁⁻¹ * σ₂ * v₀ * (σ₂⁻¹ * σ₁) = σ₁⁻¹ * (σ₂ * v₀ * σ₂⁻¹) * σ₁ := by group
            _ = σ₁⁻¹ * (σ₁ * v₀ * σ₁⁻¹) * σ₁ := by rw [← hv]
            _ = v₀ := by group
        · have hc := congrFun hcol (σ₂ i)
          simpa using hc,
      fun ⟨L, hL⟩ => by
        obtain ⟨t, rfl⟩ := e.surjective L
        rw [hH₀] at hL
        change UnlabeledColoredSurface.mk (ArbLabeledColoredSurface.ofTriple t).colored _ =
          UnlabeledColoredSurface.mk (ArbLabeledColoredSurface.ofTriple t₀).colored _ at hL
        obtain ⟨f⟩ := (UnlabeledColoredSurface.mk_eq_mk_iff _ _ _ _).mp hL
        let fe : Equiv.Perm (Fin (∑ j : ι, m j)) := f.toIso.toEquiv
        refine ⟨Quotient.mk _ fe.symm, Subtype.ext (congrArg e ?_)⟩
        refine Prod.ext (Equiv.ext fun i => ?_)
          (Prod.ext (Equiv.ext fun i => ?_) (Subtype.ext (funext fun i => ?_)))
        · change fe.symm (u₀ (fe i)) = t.1 i
          apply fe.injective
          rw [fe.apply_symm_apply]
          exact (f.toIso.map_nearGluing i).symm
        · change fe.symm (v₀ (fe i)) = t.2.1 i
          apply fe.injective
          rw [fe.apply_symm_apply]
          exact (f.toIso.map_midGluing i).symm
        · exact f.map_chamberColor i⟩
  have hcard : #{L : ArbLabeledColoredSurfaceQuot m |
      ArbLabeledColoredSurfaceQuot.toUnlabeled m L = UnlabeledColoredSurface.mk H hm} =
      Nat.card (Equiv.Perm (Fin (∑ j : ι, m j)) ⧸ tripleSymStab u₀ v₀ col₀) := by
    rw [Nat.card_congr fiberEquiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard, ← Subgroup.card_eq_card_quotient_mul_card_subgroup, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

/-- **Eq. `\eqref{eq:1}`** (Section 8 of Neretin, `arXiv:2509.07148v1`, verbatim for arbitrary
`{1, ..., N}` chamber labelings):
`#\wh\kop_{\{m_j\}}[\lambda,\mu,\nu] = N! ∑_{H° ∈ \kop_{\{m_j\}}[\lambda,\mu,\nu]} 1 / #Aut(H°)`
in any field `K` of characteristic `0`. -/
theorem eq1_card_arbLabeledSurfaceWithProfile (K : Type*) [Field K] [CharZero K]
    [Fintype ι] [DecidableEq ι] (m : ι → ℕ) (lam mu nu : NeckMessClass ι) :
    (Fintype.card (ArbLabeledColoredSurfaceWithProfile m lam mu nu) : K) =
      ((∑ j : ι, m j).factorial : K) *
        ∑ H : ColoredSurfaceWithProfile m lam mu nu, ((H.1.autCard : K))⁻¹ := by
  classical
  have hpart : Fintype.card (ArbLabeledColoredSurfaceWithProfile m lam mu nu) =
      ∑ H : ColoredSurfaceWithProfile m lam mu nu,
        #{L : ArbLabeledColoredSurfaceWithProfile m lam mu nu |
          ArbLabeledColoredSurfaceWithProfile.toUnlabeled m lam mu nu L = H} := by
    simpa only [Finset.card_univ] using
      Finset.card_eq_sum_card_fiberwise
        (f := ArbLabeledColoredSurfaceWithProfile.toUnlabeled m lam mu nu)
        (s := (Finset.univ : Finset (ArbLabeledColoredSurfaceWithProfile m lam mu nu)))
        (t := (Finset.univ : Finset (ColoredSurfaceWithProfile m lam mu nu)))
        (fun _ _ => Finset.mem_univ _)
  rw [hpart, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  have hfib : #{L : ArbLabeledColoredSurfaceWithProfile m lam mu nu |
      ArbLabeledColoredSurfaceWithProfile.toUnlabeled m lam mu nu L = H} =
      #{L : ArbLabeledColoredSurfaceQuot m |
        ArbLabeledColoredSurfaceQuot.toUnlabeled m L = H.1} := by
    refine Finset.card_bij (fun L _ => L.1) ?_ ?_ ?_
    · intro L hL
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL ⊢
      exact congrArg Subtype.val hL
    · intro L₁ _ L₂ _ h
      exact Subtype.ext h
    · intro L hL
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL
      have hprof : (ArbLabeledColoredSurfaceQuot.toUnlabeled m L).nearIRFarUVClass = lam ∧
          (ArbLabeledColoredSurfaceQuot.toUnlabeled m L).midIRFarUVClass = mu ∧
          (ArbLabeledColoredSurfaceQuot.toUnlabeled m L).nearIRMidIRPlusClass = nu := by
        rw [hL]
        exact H.2
      exact ⟨⟨L, hprof⟩,
        by simp [ArbLabeledColoredSurfaceWithProfile.toUnlabeled, Subtype.ext_iff, hL], rfl⟩
  rw [hfib]
  have hmul := congrArg (Nat.cast (R := K)) (card_arbLabeled_fiber_mul_autCard m H.1)
  rw [Nat.cast_mul] at hmul
  have hne : (H.1.autCard : K) ≠ 0 := Nat.cast_ne_zero.mpr H.1.autCard_pos.ne'
  rw [eq_mul_inv_iff_mul_eq₀ hne]
  exact hmul

/-- Exact multinomial ratio relating arbitrary `{1, ..., N}` labelings and color-preserving
labelings: `#\wh\kop^{\mathrm{arb}} * (#Y) = N! * #\wh\kop^{\mathrm{col}}`. -/
theorem card_arbLabeled_mul_youngSubgroup {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype ι] [DecidableEq ι] (color : Ω → ι) (lam mu nu : NeckMessClass ι) :
    Fintype.card (ArbLabeledColoredSurfaceWithProfile (colorMult color) lam mu nu) *
        Nat.card (youngSubgroup color) =
      (Fintype.card Ω).factorial *
        Fintype.card (ColorLabeledSurfaceWithProfile color lam mu nu) := by
  have hq : ((Fintype.card (ArbLabeledColoredSurfaceWithProfile (colorMult color) lam mu nu) *
      Nat.card (youngSubgroup color) : ℕ) : ℚ) =
      (((Fintype.card Ω).factorial *
        Fintype.card (ColorLabeledSurfaceWithProfile color lam mu nu) : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_mul,
      eq1_card_arbLabeledSurfaceWithProfile ℚ (colorMult color) lam mu nu,
      card_colorLabeledSurfaceWithProfile_eq_sum ℚ color lam mu nu, sum_colorMult color]
    ring
  exact Nat.cast_injective hq

end ArbLabeled

end Papers.arxiv_2509_07148
