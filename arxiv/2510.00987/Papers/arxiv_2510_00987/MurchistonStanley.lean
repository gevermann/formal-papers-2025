module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Arrieta, "Joins of closed sublocales
   are not always a coframe", arXiv:2510.00987, https://arxiv.org/abs/2510.00987, DOI:
   https://doi.org/10.1007/s11083-025-09725-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Order.BooleanAlgebra.Sikorski
public import PaperLib.Order.Frame.ClosedJoin
public import PaperLib.Order.Frame.Regular
public import PaperLib.Order.Frame.Subframe

/-!
# The Murchiston–Stanley / Paseka–Šmarda Frame Construction $K(L)$

This module formalizes the frame construction $K(L) := \{(a, b) \in L \times B_L \mid a \le b\}$
from Section 3.1 of Igor Arrieta, *Joins of closed sublocales are not always a coframe*
(`arXiv:2510.00987v2`, `joinscoframe.tex`), where $B_L$ is the
Booleanization `Heyting.Regular L` (canonically order-isomorphic to `Sublocale.booleanization`).

We prove that $K(L)$ is a subframe of $L \times B_L$ closed under arbitrary meets (giving exact
componentwise formulas for `⊥`, `⊤`, `⊓`, `⊔`, `sSup`, `iSup`, `sInf`, and `iInf`), establish
transport along frame order isomorphisms (`murchistonStanleyCongr`), and prove that
`MurchistonStanley L` fails to be subfit for every nontrivial frame `L` (in particular yielding
non-subfitness of $K(\Omega(\mathbb{R}))$ as used in the Corollary of Section 3.1).

## Main declarations

- `Papers.arxiv_2510_00987.murchistonStanleySet`,
  `Papers.arxiv_2510_00987.isSubframe_murchistonStanleySet`,
  `Papers.arxiv_2510_00987.murchistonStanleySubframe`,
  `Papers.arxiv_2510_00987.sInf_mem_murchistonStanleySet`: the carrier subset
  $\{(a, b) \in L \times B_L \mid a \le b\}$, its subframe closure, and its closure under
  arbitrary meets in $L \times B_L$.
- `Papers.arxiv_2510_00987.MurchistonStanley`,
  `Papers.arxiv_2510_00987.MurchistonStanley.instCompleteLattice`,
  `Papers.arxiv_2510_00987.MurchistonStanley.instFrame`,
  `Papers.arxiv_2510_00987.MurchistonStanley.toSubframeOrderIso`,
  `Papers.arxiv_2510_00987.MurchistonStanley.orderIsoSublocaleBooleanization`: bundled frame
  $K(L)$ with complete componentwise lattice API and order isomorphisms onto the concrete subframe
  of $L \times B_L$ and its `Sublocale.booleanization` presentation.
- `Papers.arxiv_2510_00987.regularCongr`,
  `Papers.arxiv_2510_00987.murchistonStanleyCongr`: order-isomorphism transport of
  `Heyting.Regular` and `MurchistonStanley`.
- `Papers.arxiv_2510_00987.not_isSubfitFrame_murchistonStanley`: for every nontrivial frame
  `L`, `MurchistonStanley L` is not subfit.

## Source correspondence

- `joinscoframe.tex` (`sec:sec3`, Section 3.1):
  - Construction $K(L) := \{(a, b) \in L \times B_L \mid a \le b\}$ as a subframe of $L \times B_L$
    closed under arbitrary meets: `murchistonStanleySet`, `isSubframe_murchistonStanleySet`,
    `sInf_mem_murchistonStanleySet`, `MurchistonStanley`, `MurchistonStanley.instFrame`.
  - Non-subfitness of $K(L)$ (and hence $K(\Omega(\mathbb{R}))$, cf. Corollary in Section 3.1):
    `not_isSubfitFrame_murchistonStanley`.
-/

@[expose] public section

namespace Papers.arxiv_2510_00987

section SubframeSet

/-- The subset `{(a, b) ∈ L × B_L | a ≤ b}` inside `L × Heyting.Regular L`. -/
def murchistonStanleySet (L : Type*) [Order.Frame L] : Set (L × Heyting.Regular L) :=
  {p | p.1 ≤ (p.2 : L)}

/-- Definitional formula for `murchistonStanleySet`. -/
theorem murchistonStanleySet_def (L : Type*) [Order.Frame L] :
    murchistonStanleySet L = {p : L × Heyting.Regular L | p.1 ≤ (p.2 : L)} := rfl

/-- Membership characterization for `murchistonStanleySet`. -/
@[simp, grind =]
theorem mem_murchistonStanleySet_iff {L : Type*} [Order.Frame L]
    {p : L × Heyting.Regular L} :
    p ∈ murchistonStanleySet L ↔ p.1 ≤ (p.2 : L) := Iff.rfl

/-- `murchistonStanleySet L` is a subframe of `L × Heyting.Regular L`. -/
theorem isSubframe_murchistonStanleySet (L : Type*) [Order.Frame L] :
    Order.IsSubframe (murchistonStanleySet L) := by
  refine ⟨le_top, fun a b ha hb ↦ ?_, fun U hU ↦ ?_⟩
  · change a.1 ⊓ b.1 ≤ ((a.2 ⊓ b.2 : Heyting.Regular L) : L)
    rw [Heyting.Regular.coe_inf]
    exact inf_le_inf ha hb
  · change sSup (Prod.fst '' U) ≤ ((sSup (Prod.snd '' U) : Heyting.Regular L) : L)
    refine sSup_le ?_
    rintro _ ⟨p, hpU, rfl⟩
    exact (hU hpU).trans (Heyting.Regular.coe_le_coe.mpr (le_sSup ⟨p, hpU, rfl⟩))

/-- `murchistonStanleySet L` is closed under arbitrary meets in `L × Heyting.Regular L`. -/
theorem sInf_mem_murchistonStanleySet {L : Type*} [Order.Frame L]
    {U : Set (L × Heyting.Regular L)} (hU : U ⊆ murchistonStanleySet L) :
    sInf U ∈ murchistonStanleySet L := by
  change sInf (Prod.fst '' U) ≤ ((sInf (Prod.snd '' U) : Heyting.Regular L) : L)
  rw [Heyting.Regular.coe_sInf]
  refine le_sInf ?_
  rintro _ ⟨_, ⟨p, hpU, rfl⟩, rfl⟩
  exact (sInf_le (s := Prod.fst '' U) ⟨p, hpU, rfl⟩).trans (hU hpU)

/-- `murchistonStanleySet L` bundled as a `Subframe (L × Heyting.Regular L)`. -/
def murchistonStanleySubframe (L : Type*) [Order.Frame L] : Subframe (L × Heyting.Regular L) :=
  Subframe.ofSet (murchistonStanleySet L) (isSubframe_murchistonStanleySet L)

/-- Definitional formula for `murchistonStanleySubframe`. -/
theorem murchistonStanleySubframe_def (L : Type*) [Order.Frame L] :
    murchistonStanleySubframe L =
      Subframe.ofSet (murchistonStanleySet L) (isSubframe_murchistonStanleySet L) := rfl

@[simp, norm_cast, grind =]
theorem coe_murchistonStanleySubframe (L : Type*) [Order.Frame L] :
    (murchistonStanleySubframe L : Set (L × Heyting.Regular L)) = murchistonStanleySet L := rfl

end SubframeSet

/-- The Murchiston–Stanley / Paseka–Šmarda frame `K(L) := {(a, b) ∈ L × B_L | a ≤ b}`. -/
@[ext]
structure MurchistonStanley (L : Type*) [Order.Frame L] where
  /-- First coordinate in the frame `L`. -/
  fst : L
  /-- Second coordinate in the Booleanization `Heyting.Regular L`. -/
  snd : Heyting.Regular L
  /-- Inclusion compatibility `fst ≤ (snd : L)`. -/
  fst_le_snd : fst ≤ (snd : L)

namespace MurchistonStanley

section CompleteLatticeAndFrame

variable {L : Type*} [Order.Frame L]

/-- Partial order on `MurchistonStanley L` induced componentwise from `L × Heyting.Regular L`. -/
instance instPartialOrder : PartialOrder (MurchistonStanley L) where
  le p q := p.fst ≤ q.fst ∧ p.snd ≤ q.snd
  le_refl p := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ := MurchistonStanley.ext (h₁.1.antisymm h₂.1) (h₁.2.antisymm h₂.2)

/-- Componentwise characterization of `≤` in `MurchistonStanley L`. -/
@[simp, grind =]
theorem le_iff {p q : MurchistonStanley L} : p ≤ q ↔ p.fst ≤ q.fst ∧ p.snd ≤ q.snd := Iff.rfl

/-- Canonical embedding `MurchistonStanley L → L × Heyting.Regular L`. -/
def toProd (p : MurchistonStanley L) : L × Heyting.Regular L := (p.fst, p.snd)

/-- Definitional formula for `MurchistonStanley.toProd`. -/
theorem toProd_def (p : MurchistonStanley L) : p.toProd = (p.fst, p.snd) := rfl

@[simp, grind =]
theorem toProd_fst (p : MurchistonStanley L) : p.toProd.1 = p.fst := rfl

@[simp, grind =]
theorem toProd_snd (p : MurchistonStanley L) : p.toProd.2 = p.snd := rfl

/-- `MurchistonStanley.toProd` is injective. -/
theorem toProd_injective :
    Function.Injective (toProd : MurchistonStanley L → L × Heyting.Regular L) :=
  fun _ _ h ↦ MurchistonStanley.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- `toProd` reflects and preserves order. -/
@[simp, grind =]
theorem toProd_le_toProd {p q : MurchistonStanley L} : p.toProd ≤ q.toProd ↔ p ≤ q := Iff.rfl

/-- Bottom element `(⊥, ⊥)` of `MurchistonStanley L`. -/
instance instBot : Bot (MurchistonStanley L) where
  bot := ⟨⊥, ⊥, bot_le⟩

/-- Top element `(⊤, ⊤)` of `MurchistonStanley L`. -/
instance instTop : Top (MurchistonStanley L) where
  top := ⟨⊤, ⊤, le_top⟩

/-- Binary meet in `MurchistonStanley L` computed componentwise. -/
instance instMin : Min (MurchistonStanley L) where
  min p q := ⟨p.fst ⊓ q.fst, p.snd ⊓ q.snd, by
    rw [Heyting.Regular.coe_inf]
    exact inf_le_inf p.fst_le_snd q.fst_le_snd⟩

/-- Binary join in `MurchistonStanley L` computed componentwise in `L × Heyting.Regular L`. -/
instance instMax : Max (MurchistonStanley L) where
  max p q := ⟨p.fst ⊔ q.fst, p.snd ⊔ q.snd, by
    refine sup_le ?_ ?_
    · exact p.fst_le_snd.trans (Heyting.Regular.coe_le_coe.mpr le_sup_left)
    · exact q.fst_le_snd.trans (Heyting.Regular.coe_le_coe.mpr le_sup_right)⟩

/-- Arbitrary join in `MurchistonStanley L` computed componentwise in `L × Heyting.Regular L`. -/
instance instSupSet : SupSet (MurchistonStanley L) where
  sSup S := ⟨sSup (fst '' S), sSup (snd '' S), sSup_le <| by
    rintro _ ⟨p, hpS, rfl⟩
    exact p.fst_le_snd.trans (Heyting.Regular.coe_le_coe.mpr (le_sSup ⟨p, hpS, rfl⟩))⟩

/-- Arbitrary meet in `MurchistonStanley L` computed componentwise in `L × Heyting.Regular L`. -/
instance instInfSet : InfSet (MurchistonStanley L) where
  sInf S := ⟨sInf (fst '' S), sInf (snd '' S), by
    rw [Heyting.Regular.coe_sInf]
    refine le_sInf ?_
    rintro _ ⟨_, ⟨p, hpS, rfl⟩, rfl⟩
    exact (sInf_le (s := fst '' S) ⟨p, hpS, rfl⟩).trans p.fst_le_snd⟩

@[simp, grind =] theorem bot_fst : (⊥ : MurchistonStanley L).fst = ⊥ := rfl
@[simp, grind =] theorem bot_snd : (⊥ : MurchistonStanley L).snd = ⊥ := rfl
@[simp, grind =] theorem top_fst : (⊤ : MurchistonStanley L).fst = ⊤ := rfl
@[simp, grind =] theorem top_snd : (⊤ : MurchistonStanley L).snd = ⊤ := rfl
@[simp, grind =] theorem inf_fst (p q : MurchistonStanley L) : (p ⊓ q).fst = p.fst ⊓ q.fst := rfl
@[simp, grind =] theorem inf_snd (p q : MurchistonStanley L) : (p ⊓ q).snd = p.snd ⊓ q.snd := rfl
@[simp, grind =] theorem sup_fst (p q : MurchistonStanley L) : (p ⊔ q).fst = p.fst ⊔ q.fst := rfl
@[simp, grind =] theorem sup_snd (p q : MurchistonStanley L) : (p ⊔ q).snd = p.snd ⊔ q.snd := rfl
@[simp, grind =] theorem sSup_fst (S : Set (MurchistonStanley L)) :
    (sSup S).fst = sSup (fst '' S) := rfl
@[simp, grind =] theorem sSup_snd (S : Set (MurchistonStanley L)) :
    (sSup S).snd = sSup (snd '' S) := rfl
@[simp, grind =] theorem sInf_fst (S : Set (MurchistonStanley L)) :
    (sInf S).fst = sInf (fst '' S) := rfl
@[simp, grind =] theorem sInf_snd (S : Set (MurchistonStanley L)) :
    (sInf S).snd = sInf (snd '' S) := rfl

/-- Complete lattice structure on `MurchistonStanley L`. -/
instance instCompleteLattice : CompleteLattice (MurchistonStanley L) where
  bot := ⊥
  bot_le _ := ⟨bot_le, bot_le⟩
  top := ⊤
  le_top _ := ⟨le_top, le_top⟩
  inf := (· ⊓ ·)
  inf_le_left _ _ := ⟨inf_le_left, inf_le_left⟩
  inf_le_right _ _ := ⟨inf_le_right, inf_le_right⟩
  le_inf _ _ _ hp hq := ⟨le_inf hp.1 hq.1, le_inf hp.2 hq.2⟩
  sup := (· ⊔ ·)
  le_sup_left _ _ := ⟨le_sup_left, le_sup_left⟩
  le_sup_right _ _ := ⟨le_sup_right, le_sup_right⟩
  sup_le _ _ _ hp hq := ⟨sup_le hp.1 hq.1, sup_le hp.2 hq.2⟩
  sSup := sSup
  isLUB_sSup S :=
    ⟨fun p hp ↦ ⟨le_sSup ⟨p, hp, rfl⟩, le_sSup ⟨p, hp, rfl⟩⟩,
     fun q hq ↦ ⟨sSup_le <| by rintro _ ⟨p, hp, rfl⟩; exact (hq hp).1,
       sSup_le <| by rintro _ ⟨p, hp, rfl⟩; exact (hq hp).2⟩⟩
  sInf := sInf
  isGLB_sInf S :=
    ⟨fun p hp ↦ ⟨sInf_le ⟨p, hp, rfl⟩, sInf_le ⟨p, hp, rfl⟩⟩,
     fun q hq ↦ ⟨le_sInf <| by rintro _ ⟨p, hp, rfl⟩; exact (hq hp).1,
       le_sInf <| by rintro _ ⟨p, hp, rfl⟩; exact (hq hp).2⟩⟩

@[simp, grind =]
theorem iSup_fst {ι : Sort*} (f : ι → MurchistonStanley L) :
    (⨆ i, f i).fst = ⨆ i, (f i).fst := by
  rw [iSup, sSup_fst, ← Set.range_comp, iSup]; rfl

@[simp, grind =]
theorem iSup_snd {ι : Sort*} (f : ι → MurchistonStanley L) :
    (⨆ i, f i).snd = ⨆ i, (f i).snd := by
  rw [iSup, sSup_snd, ← Set.range_comp, iSup]; rfl

@[simp, grind =]
theorem iInf_fst {ι : Sort*} (f : ι → MurchistonStanley L) :
    (⨅ i, f i).fst = ⨅ i, (f i).fst := by
  rw [iInf, sInf_fst, ← Set.range_comp, iInf]; rfl

@[simp, grind =]
theorem iInf_snd {ι : Sort*} (f : ι → MurchistonStanley L) :
    (⨅ i, f i).snd = ⨅ i, (f i).snd := by
  rw [iInf, sInf_snd, ← Set.range_comp, iInf]; rfl

/-- `MurchistonStanley L` is a frame (inheriting finite-meet/arbitrary-join distributivity
componentwise from `L` and `Heyting.Regular L`). -/
instance instFrame : Order.Frame (MurchistonStanley L) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun a S ↦ by
        refine ⟨?_, ?_⟩
        · rw [inf_fst, sSup_fst, inf_sSup_eq]
          simp only [iSup_fst, inf_fst]
          refine iSup₂_le ?_
          rintro _ ⟨b, hb, rfl⟩
          exact le_iSup₂ (f := fun b (_ : b ∈ S) ↦ a.fst ⊓ b.fst) b hb
        · rw [inf_snd, sSup_snd, inf_sSup_eq]
          simp only [iSup_snd, inf_snd]
          refine iSup₂_le ?_
          rintro _ ⟨b, hb, rfl⟩
          exact le_iSup₂ (f := fun b (_ : b ∈ S) ↦ a.snd ⊓ b.snd) b hb }

/-- Inhabited instance on `MurchistonStanley L` via `⊥`. -/
instance instInhabited : Inhabited (MurchistonStanley L) := ⟨⊥⟩

/-- Whenever `L` is nontrivial, `MurchistonStanley L` is nontrivial. -/
instance instNontrivial [Nontrivial L] : Nontrivial (MurchistonStanley L) :=
  ⟨⟨⊥, ⊤, fun h ↦ bot_ne_top (congrArg fst h)⟩⟩

/-- The canonical embedding `MurchistonStanley L → L × Heyting.Regular L` as a frame
homomorphism. -/
def toProdFrameHom : FrameHom (MurchistonStanley L) (L × Heyting.Regular L) where
  toFun := toProd
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sSup' S := by
    ext
    · change sSup (fst '' S) = sSup (Prod.fst '' (toProd '' S))
      rw [← Set.image_comp]
      rfl
    · change sSup (snd '' S) = sSup (Prod.snd '' (toProd '' S))
      rw [← Set.image_comp]
      rfl

/-- Order isomorphism identifying `MurchistonStanley L` with the concrete subframe
`murchistonStanleySubframe L` of `L × Heyting.Regular L`. -/
def toSubframeOrderIso : MurchistonStanley L ≃o murchistonStanleySubframe L where
  toFun p := ⟨p.toProd, p.fst_le_snd⟩
  invFun q := ⟨q.1.1, q.1.2, q.2⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem toSubframeOrderIso_apply (p : MurchistonStanley L) :
    ((toSubframeOrderIso p : murchistonStanleySubframe L) : L × Heyting.Regular L) = p.toProd := rfl

@[simp, grind =]
theorem toSubframeOrderIso_symm_apply (q : murchistonStanleySubframe L) :
    toSubframeOrderIso.symm q = ⟨q.1.1, q.1.2, q.2⟩ := rfl

/-- Order isomorphism identifying `MurchistonStanley L` with pairs
`(a, b) ∈ L × Sublocale.booleanization` satisfying `a ≤ b`. -/
def orderIsoSublocaleBooleanization :
    MurchistonStanley L ≃o
      {q : L × (Sublocale.booleanization : Sublocale L) // q.1 ≤ (q.2 : L)} where
  toFun p := ⟨(p.fst, Sublocale.booleanizationOrderIsoRegular.symm p.snd), p.fst_le_snd⟩
  invFun q := ⟨q.1.1, Sublocale.booleanizationOrderIsoRegular q.1.2, q.2⟩
  left_inv p := MurchistonStanley.ext rfl
    (Sublocale.booleanizationOrderIsoRegular.apply_symm_apply p.snd)
  right_inv q := Subtype.ext (Prod.ext rfl
    (Sublocale.booleanizationOrderIsoRegular.symm_apply_apply q.1.2))
  map_rel_iff' := fun {_ _} ↦
    and_congr Iff.rfl Sublocale.booleanizationOrderIsoRegular.symm.map_rel_iff

end CompleteLatticeAndFrame

end MurchistonStanley

section OrderIsoTransfer

variable {L M : Type*} [Order.Frame L] [Order.Frame M]

/-- An order isomorphism `e : L ≃o M` between frames restricts to an order isomorphism
`Heyting.Regular L ≃o Heyting.Regular M` on Booleanizations. -/
def regularCongr (e : L ≃o M) : Heyting.Regular L ≃o Heyting.Regular M where
  toFun r := ⟨e r.1, by
    rw [Heyting.IsRegular, ← himp_bot, ← himp_bot, ← e.map_bot, ← OrderIso.map_himp,
      ← OrderIso.map_himp, himp_bot, himp_bot, r.2.eq]⟩
  invFun s := ⟨e.symm s.1, by
    rw [Heyting.IsRegular, ← himp_bot, ← himp_bot, ← e.symm.map_bot, ← OrderIso.map_himp,
      ← OrderIso.map_himp, himp_bot, himp_bot, s.2.eq]⟩
  left_inv r := Heyting.Regular.coe_injective (e.symm_apply_apply r.1)
  right_inv s := Heyting.Regular.coe_injective (e.apply_symm_apply s.1)
  map_rel_iff' {r₁ r₂} := e.map_rel_iff

@[simp, norm_cast, grind =]
theorem coe_regularCongr_apply (e : L ≃o M) (r : Heyting.Regular L) :
    ((regularCongr e r : Heyting.Regular M) : M) = e (r : L) := rfl

@[simp, norm_cast, grind =]
theorem coe_regularCongr_symm_apply (e : L ≃o M) (s : Heyting.Regular M) :
    (((regularCongr e).symm s : Heyting.Regular L) : L) = e.symm (s : M) := rfl

/-- An order isomorphism `e : L ≃o M` induces an order isomorphism
`MurchistonStanley L ≃o MurchistonStanley M`. -/
def murchistonStanleyCongr (e : L ≃o M) : MurchistonStanley L ≃o MurchistonStanley M where
  toFun p := ⟨e p.fst, regularCongr e p.snd, e.monotone p.fst_le_snd⟩
  invFun q := ⟨e.symm q.fst, (regularCongr e).symm q.snd, e.symm.monotone q.fst_le_snd⟩
  left_inv p := MurchistonStanley.ext (e.symm_apply_apply p.fst) (by simp)
  right_inv q := MurchistonStanley.ext (e.apply_symm_apply q.fst) (by simp)
  map_rel_iff' {p₁ p₂} := by
    simp [MurchistonStanley.le_iff, e.le_iff_le]

@[simp, grind =]
theorem murchistonStanleyCongr_apply_fst (e : L ≃o M) (p : MurchistonStanley L) :
    (murchistonStanleyCongr e p).fst = e p.fst := rfl

@[simp, grind =]
theorem murchistonStanleyCongr_apply_snd (e : L ≃o M) (p : MurchistonStanley L) :
    (murchistonStanleyCongr e p).snd = regularCongr e p.snd := rfl

end OrderIsoTransfer

section NonSubfitness

/-- For every nontrivial frame `L`, `MurchistonStanley L` is not subfit: taking `a = (⊥, ⊤)` and
`b = (⊥, ⊥)`, we have `a ≰ b`, yet any `c = (u, v) ∈ K(L)` with `a ⊔ c = ⊤` satisfies `u = ⊤`,
hence `v = ⊤` and `b ⊔ c = ⊤`. -/
theorem not_isSubfitFrame_murchistonStanley (L : Type*) [Order.Frame L] [Nontrivial L] :
    ¬ Order.IsSubfitFrame (MurchistonStanley L) := by
  intro hsub
  let a : MurchistonStanley L := ⟨⊥, ⊤, bot_le⟩
  let b : MurchistonStanley L := ⟨⊥, ⊥, bot_le⟩
  have hle : a ≤ b := hsub.le_of_forall_sup_eq_top fun c hac ↦ by
    have hfst_top : c.fst = ⊤ := by
      have h1 := congrArg MurchistonStanley.fst hac
      simpa [a] using h1
    have hsnd_top : c.snd = ⊤ := Heyting.Regular.coe_injective <| by
      refine top_unique ?_
      rw [← hfst_top]
      exact c.fst_le_snd
    ext
    · simp [b, hfst_top]
    · simp [b, hsnd_top]
  have hcoe : ((⊤ : Heyting.Regular L) : L) ≤ ((⊥ : Heyting.Regular L) : L) :=
    Heyting.Regular.coe_le_coe.mpr hle.2
  rw [Heyting.Regular.coe_top, Heyting.Regular.coe_bot] at hcoe
  exact bot_ne_top (top_unique hcoe)

end NonSubfitness

end Papers.arxiv_2510_00987
