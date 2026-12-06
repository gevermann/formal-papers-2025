module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Reizi Higuchi,
   "Existence Theorem for Cumulative Universe Towers and Its Applications",
   arXiv:2506.21653 (GF1__1_.tex), https://arxiv.org/abs/2506.21653v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2506_21653.Defs
public import Papers.arxiv_2506_21653.ZFCFiniteFormers
public import Papers.arxiv_2506_21653.ZFCDependentAndWTypes
public import Papers.arxiv_2506_21653.IRCodeSyntaxAndRank

/-!
# Inductive-Recursive Universe Closure, Set-Model Adequacy, and Finite (Co)limit Codes

This module establishes von Neumann containment and cardinality bounds for well-formed IR codes
below any strongly inaccessible cardinal `κ` (`IRCode.card_val_lt_of_rank_lt`,
`IRCode.rank_lt_ord`, `IRCode.mem_irUniverse`), proves closure of `irUniverse` under `Π`, `Σ`,
`Id`, and `Quot`, formalizes the minimality/initiality of `(IsIRCode true false, irEl)`
(`isIRCode_least_pair`, `lem:closure-id`) and set-model adequacy (`isIRUniverse_irUniverse`,
`isIRUniverse_vonNeumann`, `isIRUniverse_vonNeumann_univ`, `lem:set-adequacy`), constructs primitive
finite limit and colimit codes (`IRCode.unit`, `IRCode.prod`, `IRCode.eqCode`, `IRCode.zeroCode`,
`IRCode.boolCode`, `IRCode.coprodCode`, `IRCode.coeqCode`), and gives counterexamples to the
unshifted and outer-successor rank formulas.
-/

public section

universe u

namespace Papers.arxiv_2506_21653

open ZFSet

/-! ### 1. Rank closure and von Neumann containment -/

section RankAndClosure

private lemma taggedPair_mem_vonNeumann_ord {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    {a : Ordinal.{u}} (ha : a < Ordinal.omega0) {x : ZFSet.{u}} (hx : x ∈ V_ κ.ord) :
    ZFSet.pair a.toZFSet x ∈ V_ κ.ord := by
  have _ := hκ.isGrothendieckUniverse_vonNeumann_ord
  refine IsGrothendieckUniverse.kuratowskiPair_mem ?_ hx
  rw [mem_vonNeumann, Ordinal.rank_toZFSet]
  have hω : Ordinal.omega0.{u} < κ.ord := by
    rw [← Cardinal.ord_aleph0, Cardinal.ord_lt_ord]; exact hκ.aleph0_lt
  exact ha.trans hω

private lemma rank_lt_of_max_add_one {a b c : Ordinal.{u}} (h : max (a + 1) b < c) : a < c :=
  (Order.lt_add_one_iff.2 le_rfl).trans ((le_max_left _ _).trans_lt h)

private lemma rank_iSup_lt_of_max_add_one {ι : Type*} [Small.{u} ι] {a c : Ordinal.{u}}
    {f : ι → Ordinal.{u}} (h : max a (⨆ i, f i + 1) < c) (i : ι) : f i < c :=
  ((Order.lt_add_one_iff.2 le_rfl).trans_le (Ordinal.le_iSup (fun j ↦ f j + 1) i)).trans
    ((le_max_right _ _).trans_lt h)

/-- Every code `c` with `c.rank < κ.ord` has both its decoded set `c.el` and its syntactic code
`c.1` inside `V_ κ.ord`. -/
theorem irCode_el_and_val_mem_vonNeumann_of_rank_lt {hasId hasZeroQuot : Bool}
    {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) {c : IRCode.{u} hasId hasZeroQuot}
    (hc : c.rank < κ.ord) : c.el ∈ V_ κ.ord ∧ c.1 ∈ V_ κ.ord := by
  have _ := hκ.isGrothendieckUniverse_vonNeumann_ord
  have hne : (V_ κ.ord).Nonempty :=
    ⟨∅, vonNeumann_zero ▸ vonNeumann_mem_of_lt hκ.isRegular.ord_pos⟩
  have h0 : (∅ : ZFSet.{u}) ∈ V_ κ.ord := IsGrothendieckUniverse.empty_mem_of_nonempty hne
  induction c using IRCode.ind with
  | hstar =>
    rw [IRCode.el_star]
    exact ⟨zfStar_mem_of_isGrothendieckUniverse hne,
      taggedPair_mem_vonNeumann_ord hκ Ordinal.omega0_pos h0⟩
  | hnat =>
    rw [IRCode.el_nat]
    exact ⟨zfNat_mem_vonNeumann_ord hκ,
      taggedPair_mem_vonNeumann_ord hκ Ordinal.one_lt_omega0 h0⟩
  | hzero _ =>
    rw [IRCode.el_zero]
    exact ⟨zfEmpty_mem_of_isGrothendieckUniverse hne,
      taggedPair_mem_vonNeumann_ord hκ (by exact_mod_cast Ordinal.natCast_lt_omega0 2) h0⟩
  | hpi u B ihu ihB =>
    rw [IRCode.rank_pi] at hc
    have hu := ihu (rank_lt_of_max_add_one hc)
    have hB' := fun a ↦ ihB a (rank_iSup_lt_of_max_add_one hc a)
    exact ⟨IRCode.el_pi u B ▸ zfPi_mem_of_isGrothendieckUniverse hu.1 _ fun a ↦ (hB' a).1,
      taggedPair_mem_vonNeumann_ord hκ (by exact_mod_cast Ordinal.natCast_lt_omega0 3)
        (IsGrothendieckUniverse.kuratowskiPair_mem hu.2
          (zfGraph_mem_of_isGrothendieckUniverse hu.1 _ fun a ↦ (hB' a).2))⟩
  | hsigma u B ihu ihB =>
    rw [IRCode.rank_sigma] at hc
    have hu := ihu (rank_lt_of_max_add_one hc)
    have hB' := fun a ↦ ihB a (rank_iSup_lt_of_max_add_one hc a)
    exact ⟨IRCode.el_sigma u B ▸ zfSigma_mem_of_isGrothendieckUniverse hu.1 _ fun a ↦ (hB' a).1,
      taggedPair_mem_vonNeumann_ord hκ (by exact_mod_cast Ordinal.natCast_lt_omega0 4)
        (IsGrothendieckUniverse.kuratowskiPair_mem hu.2
          (zfGraph_mem_of_isGrothendieckUniverse hu.1 _ fun a ↦ (hB' a).2))⟩
  | hid h u hs ht ihu =>
    rw [IRCode.rank_id] at hc
    have hu := ihu ((Order.lt_add_one_iff.2 le_rfl).trans hc)
    exact ⟨IRCode.el_id h u hs ht ▸ zfId_mem_of_isGrothendieckUniverse hne _ _ _,
      taggedPair_mem_vonNeumann_ord hκ (by exact_mod_cast Ordinal.natCast_lt_omega0 5)
        (IsGrothendieckUniverse.kuratowskiPair_mem hu.2
          (IsGrothendieckUniverse.kuratowskiPair_mem
            ((isTransitive_vonNeumann κ.ord).mem_trans hs hu.1)
            ((isTransitive_vonNeumann κ.ord).mem_trans ht hu.1)))⟩
  | hquot h u R ihu ihR =>
    rw [IRCode.rank_quot] at hc
    have hu := ihu (rank_lt_of_max_add_one hc)
    have hR' := fun p ↦ ihR p (rank_iSup_lt_of_max_add_one hc p)
    exact ⟨IRCode.el_quot h u R ▸ zfQuot_mem_of_isGrothendieckUniverse hu.1 _,
      taggedPair_mem_vonNeumann_ord hκ (by exact_mod_cast Ordinal.natCast_lt_omega0 6)
        (IsGrothendieckUniverse.kuratowskiPair_mem hu.2
          (zfGraphPair_mem_of_isGrothendieckUniverse hu.1 hu.1 _ fun p ↦ (hR' p).2))⟩

/-- Any code `c` with `c.rank < κ.ord` decodes to a set `c.el ∈ V_ κ.ord`. -/
theorem irCode_el_mem_vonNeumann_of_rank_lt {hasId hasZeroQuot : Bool}
    {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) {c : IRCode.{u} hasId hasZeroQuot}
    (hc : c.rank < κ.ord) : c.el ∈ V_ κ.ord :=
  (irCode_el_and_val_mem_vonNeumann_of_rank_lt hκ hc).1

/-- Any code `c` with `c.rank < κ.ord` has underlying ZFC set `c.1 ∈ V_ κ.ord`. -/
theorem irCode_val_mem_vonNeumann_of_rank_lt {hasId hasZeroQuot : Bool}
    {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) {c : IRCode.{u} hasId hasZeroQuot}
    (hc : c.rank < κ.ord) : c.1 ∈ V_ κ.ord :=
  (irCode_el_and_val_mem_vonNeumann_of_rank_lt hκ hc).2

/-- For any strongly inaccessible cardinal `κ`, `u.1 ∈ V_ κ.ord` if and only if `u.rank < κ.ord`,
combining `IRCode.rank_le_zfset_rank` with `irCode_val_mem_vonNeumann_of_rank_lt`. -/
theorem IRCode.val_mem_vonNeumann_iff_rank_lt {hasId hasZeroQuot : Bool} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) {u : IRCode.{u} hasId hasZeroQuot} :
    u.1 ∈ V_ κ.ord ↔ u.rank < κ.ord :=
  ⟨fun hu ↦ (IRCode.rank_le_zfset_rank u).trans_lt (mem_vonNeumann.1 hu),
    irCode_val_mem_vonNeumann_of_rank_lt hκ⟩

/-- Pre-fact (`GF1__1_.tex`): every code `u` with `u.rank < κ.ord` has underlying ZFC set
cardinality `u.1.card < κ`. -/
theorem IRCode.card_val_lt_of_rank_lt {hasId hasZeroQuot : Bool} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) {u : IRCode.{u} hasId hasZeroQuot} (hu : u.rank < κ.ord) :
    u.1.card < κ := by
  have hmem : u.1 ∈ ZFSet.hereditarilyLt κ := by
    rw [hκ.hereditarilyLt_eq_vonNeumann_ord]
    exact irCode_val_mem_vonNeumann_of_rank_lt hκ hu
  exact card_lt_of_mem_hereditarilyLt hmem

private lemma card_el_lt_of_rank_lt {hasId hasZeroQuot : Bool} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) {u : IRCode.{u} hasId hasZeroQuot} (hu : u.rank < κ.ord) :
    u.el.card < κ := by
  have hmem : u.el ∈ ZFSet.hereditarilyLt κ := by
    rw [hκ.hereditarilyLt_eq_vonNeumann_ord]
    exact irCode_el_mem_vonNeumann_of_rank_lt hκ hu
  exact card_lt_of_mem_hereditarilyLt hmem

private lemma iSup_add_one_lt_ord_of_el {hasId hasZeroQuot : Bool} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) {u : IRCode.{u} hasId hasZeroQuot} (hu : u.rank < κ.ord)
    {B : u.el → IRCode.{u} hasId hasZeroQuot} (hB : ∀ a, (B a).rank < κ.ord) :
    (⨆ a : u.el, (B a).rank + 1) < κ.ord := by
  have hlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ.aleph0_lt.le
  rw [← (equivShrink.{u} u.el).symm.iSup_comp (g := fun a : u.el ↦ (B a).rank + 1)]
  refine Ordinal.iSup_lt_of_lt_cof ?_ fun s ↦ hlim.add_one_lt (hB _)
  rw [hκ.isRegular.cof_ord]; exact card_el_lt_of_rank_lt hκ hu

/-- Rank closure for `Π` codes below an inaccessible cardinal `κ` (`lem:rank-closure`). -/
theorem rank_pi_lt {hasId hasZeroQuot : Bool} {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    {u : IRCode.{u} hasId hasZeroQuot} (hu : u.rank < κ.ord)
    {B : u.el → IRCode.{u} hasId hasZeroQuot} (hB : ∀ a, (B a).rank < κ.ord) :
    (IRCode.pi u B).rank < κ.ord :=
  (IRCode.rank_pi u B).trans_lt (max_lt
    ((Cardinal.isSuccLimit_ord hκ.aleph0_lt.le).add_one_lt hu)
    (iSup_add_one_lt_ord_of_el hκ hu hB))

/-- Rank closure for `Σ` codes below an inaccessible cardinal `κ` (`lem:rank-closure`). -/
theorem rank_sigma_lt {hasId hasZeroQuot : Bool} {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    {u : IRCode.{u} hasId hasZeroQuot} (hu : u.rank < κ.ord)
    {B : u.el → IRCode.{u} hasId hasZeroQuot} (hB : ∀ a, (B a).rank < κ.ord) :
    (IRCode.sigma u B).rank < κ.ord :=
  (IRCode.rank_sigma u B).trans_lt (max_lt
    ((Cardinal.isSuccLimit_ord hκ.aleph0_lt.le).add_one_lt hu)
    (iSup_add_one_lt_ord_of_el hκ hu hB))

/-- Closure of `irUniverse` under dependent products `Π` (`lem:closure-pi-sigma`). -/
theorem pi_mem_irUniverse {hasId hasZeroQuot : Bool} {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    {u : IRCode.{u} hasId hasZeroQuot} (hu : u ∈ irUniverse hasId hasZeroQuot κ)
    {B : u.el → IRCode.{u} hasId hasZeroQuot} (hB : ∀ a, B a ∈ irUniverse hasId hasZeroQuot κ) :
    IRCode.pi u B ∈ irUniverse hasId hasZeroQuot κ :=
  (mem_irUniverse_iff_rank_lt hκ).2 (rank_pi_lt hκ ((mem_irUniverse_iff_rank_lt hκ).1 hu)
    fun a ↦ (mem_irUniverse_iff_rank_lt hκ).1 (hB a))

/-- Closure of `irUniverse` under dependent sums `Σ` (`lem:closure-pi-sigma`). -/
theorem sigma_mem_irUniverse {hasId hasZeroQuot : Bool} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) {u : IRCode.{u} hasId hasZeroQuot}
    (hu : u ∈ irUniverse hasId hasZeroQuot κ) {B : u.el → IRCode.{u} hasId hasZeroQuot}
    (hB : ∀ a, B a ∈ irUniverse hasId hasZeroQuot κ) :
    IRCode.sigma u B ∈ irUniverse hasId hasZeroQuot κ :=
  (mem_irUniverse_iff_rank_lt hκ).2 (rank_sigma_lt hκ ((mem_irUniverse_iff_rank_lt hκ).1 hu)
    fun a ↦ (mem_irUniverse_iff_rank_lt hκ).1 (hB a))

/-- Closure of `irUniverse` under identity types `Id` (`lem:closure-id`). -/
theorem id_mem_irUniverse {hasId hasZeroQuot : Bool} {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    (h : hasId = true) {u : IRCode.{u} hasId hasZeroQuot} (hu : u ∈ irUniverse hasId hasZeroQuot κ)
    {s t : ZFSet.{u}} (hs : s ∈ u.el) (ht : t ∈ u.el) :
    IRCode.id h u hs ht ∈ irUniverse hasId hasZeroQuot κ := by
  rw [mem_irUniverse_iff_rank_lt hκ, IRCode.rank_id]
  exact (Cardinal.isSuccLimit_ord hκ.aleph0_lt.le).add_one_lt ((mem_irUniverse_iff_rank_lt hκ).1 hu)

/-- Sharp rank bound for quotient codes (`lem:rank`):
`(IRCode.quot h u R).rank ≤ max u.rank (⨆ p, (R p).rank) + Ordinal.omega0`. -/
theorem rank_quot_le {hasId hasZeroQuot : Bool} (h : hasZeroQuot = true)
    (u : IRCode.{u} hasId hasZeroQuot) (R : u.el × u.el → IRCode.{u} hasId hasZeroQuot) :
    (IRCode.quot h u R).rank ≤ max u.rank (⨆ p : u.el × u.el, (R p).rank) + Ordinal.omega0 := by
  let m : Ordinal.{u} := max u.rank (⨆ p : u.el × u.el, (R p).rank)
  have hle1 : (IRCode.quot h u R).rank ≤ m + 1 := by
    rw [IRCode.rank_quot]
    exact max_le (add_le_add_left (le_max_left _ _) 1) (Ordinal.iSup_le fun p ↦
      add_le_add_left ((Ordinal.le_iSup (fun q ↦ (R q).rank) p).trans (le_max_right _ _)) 1)
  exact hle1.trans (add_le_add_right (Order.one_le_iff_pos.2 Ordinal.omega0_pos) m)

/-- Rank closure for quotient codes below an inaccessible cardinal `κ` (`lem:rank`). -/
theorem rank_quot_lt {hasId hasZeroQuot : Bool} {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    (h : hasZeroQuot = true) {u : IRCode.{u} hasId hasZeroQuot} (hu : u.rank < κ.ord)
    {R : u.el × u.el → IRCode.{u} hasId hasZeroQuot} (hR : ∀ p, (R p).rank < κ.ord) :
    (IRCode.quot h u R).rank < κ.ord := by
  have hsup : (⨆ p : u.el × u.el, (R p).rank) < κ.ord := by
    rw [← (equivShrink.{u} (u.el × u.el)).symm.iSup_comp (g := fun p ↦ (R p).rank)]
    refine Ordinal.iSup_lt_of_lt_cof ?_ fun s ↦ hR _
    rw [hκ.isRegular.cof_ord]
    have hcard_prod : Cardinal.mk (Shrink.{u} (u.el × u.el)) = u.el.card * u.el.card :=
      Cardinal.lift_injective.{u + 1, u} (by
        rw [← Cardinal.mk_uLift,
          Cardinal.mk_congr ((equivShrink.{u} (u.el × u.el)).trans Equiv.ulift.symm).symm,
          Cardinal.mk_prod, cardinalMk_coe_sort, Cardinal.lift_id, Cardinal.lift_mul])
    rw [hcard_prod]
    exact Cardinal.mul_lt_of_lt hκ.isRegular.aleph0_le
      (card_el_lt_of_rank_lt hκ hu) (card_el_lt_of_rank_lt hκ hu)
  have hsum_lt : max u.rank (⨆ p : u.el × u.el, (R p).rank) + Ordinal.omega0 < κ.ord := by
    rw [Cardinal.lt_ord, Ordinal.card_add, Ordinal.card_omega0]
    exact Cardinal.add_lt_of_lt hκ.aleph0_lt.le
      (Cardinal.lt_ord.1 (max_lt hu hsup)) hκ.aleph0_lt
  exact (rank_quot_le h u R).trans_lt hsum_lt

/-- Every well-formed code `c : IRCode hasId hasZeroQuot` has syntactic rank strictly below
`κ.ord` for every strongly inaccessible cardinal `κ`. -/
theorem IRCode.rank_lt_ord {hasId hasZeroQuot : Bool} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (c : IRCode.{u} hasId hasZeroQuot) : c.rank < κ.ord := by
  induction c using IRCode.ind with
  | hstar => exact IRCode.rank_star ▸ hκ.isRegular.ord_pos
  | hnat => exact IRCode.rank_nat ▸ hκ.isRegular.ord_pos
  | hzero h => exact IRCode.rank_zero h ▸ hκ.isRegular.ord_pos
  | hpi _ _ ihu ihB => exact rank_pi_lt hκ ihu ihB
  | hsigma _ _ ihu ihB => exact rank_sigma_lt hκ ihu ihB
  | hid _ _ _ _ ihu =>
    rw [IRCode.rank_id]
    exact (Cardinal.isSuccLimit_ord hκ.aleph0_lt.le).add_one_lt ihu
  | hquot h _ _ ihu ihR => exact rank_quot_lt hκ h ihu ihR

/-- Every well-formed code `c : IRCode hasId hasZeroQuot` belongs to
`irUniverse hasId hasZeroQuot κ` for every strongly inaccessible cardinal `κ`. -/
theorem IRCode.mem_irUniverse {hasId hasZeroQuot : Bool} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (c : IRCode.{u} hasId hasZeroQuot) :
    c ∈ irUniverse hasId hasZeroQuot κ :=
  (mem_irUniverse_iff_rank_lt hκ).2 (c.rank_lt_ord hκ)

end RankAndClosure

/-! ### 2. Minimality of `(IsIRCode true false, irEl)` and set-model adequacy -/

section SetAdequacy

private lemma zfGraph_transport {A₁ A₂ : ZFSet.{u}} (hA : A₁ = A₂) (B : A₂ → ZFSet.{u}) :
    zfGraph (fun a : A₁ ↦ B ⟨a.1, hA ▸ a.2⟩) = zfGraph B := by
  subst hA; rfl

private lemma zfPi_congr {A₁ A₂ : ZFSet.{u}} (hA : A₁ = A₂)
    {B₁ : A₁ → ZFSet.{u}} {B₂ : A₂ → ZFSet.{u}}
    (hB : ∀ x (h₁ : x ∈ A₁) (h₂ : x ∈ A₂), B₁ ⟨x, h₁⟩ = B₂ ⟨x, h₂⟩) :
    zfPi A₁ B₁ = zfPi A₂ B₂ := by
  subst hA; congr 1; funext a; exact hB a.1 a.2 a.2

private lemma zfSigma_congr {A₁ A₂ : ZFSet.{u}} (hA : A₁ = A₂)
    {B₁ : A₁ → ZFSet.{u}} {B₂ : A₂ → ZFSet.{u}}
    (hB : ∀ x (h₁ : x ∈ A₁) (h₂ : x ∈ A₂), B₁ ⟨x, h₁⟩ = B₂ ⟨x, h₂⟩) :
    zfSigma A₁ B₁ = zfSigma A₂ B₂ := by
  subst hA; congr 1; funext a; exact hB a.1 a.2 a.2

/-- Minimality / initiality of `(IsIRCode true false, irEl)` (`lem:closure-id`): for any pair
`(C, D)` closed under `irStarCode`, `irNatCode`, `irPiCode`, `irSigmaCode`, and `irIdCode`
together with their decoding equations, every `c` satisfying `IsIRCode true false c` belongs to
`C` and satisfies `D c = irEl c`. -/
theorem isIRCode_least_pair (C : Set ZFSet.{u}) (D : ZFSet.{u} → ZFSet.{u})
    (hstar : irStarCode ∈ C) (hDstar : D irStarCode = zfStar)
    (hnat : irNatCode ∈ C) (hDnat : D irNatCode = zfNat)
    (hpi : ∀ u ∈ C, ∀ B : D u → ZFSet.{u}, (∀ a, B a ∈ C) → irPiCode u (zfGraph B) ∈ C)
    (hDpi : ∀ u ∈ C, ∀ B : D u → ZFSet.{u}, (∀ a, B a ∈ C) →
      D (irPiCode u (zfGraph B)) = zfPi (D u) (D ∘ B))
    (hsigma : ∀ u ∈ C, ∀ B : D u → ZFSet.{u}, (∀ a, B a ∈ C) → irSigmaCode u (zfGraph B) ∈ C)
    (hDsigma : ∀ u ∈ C, ∀ B : D u → ZFSet.{u}, (∀ a, B a ∈ C) →
      D (irSigmaCode u (zfGraph B)) = zfSigma (D u) (D ∘ B))
    (hid : ∀ u ∈ C, ∀ s ∈ D u, ∀ t ∈ D u, irIdCode u s t ∈ C)
    (hDid : ∀ u ∈ C, ∀ s ∈ D u, ∀ t ∈ D u, D (irIdCode u s t) = zfId (D u) s t)
    {c : ZFSet.{u}} (hc : IsIRCode.{u} true false c) :
    c ∈ C ∧ D c = irEl c := by
  induction hc with
  | star => exact ⟨hstar, hDstar.trans irEl_irStarCode.symm⟩
  | nat => exact ⟨hnat, hDnat.trans irEl_irNatCode.symm⟩
  | zero h => exact (Bool.false_ne_true h).elim
  | @pi u _ B _ ihu ihB =>
    obtain ⟨huC, hDu⟩ := ihu
    let B' : D u → ZFSet.{u} := fun a ↦ B ⟨a.1, hDu ▸ a.2⟩
    have hB'C : ∀ a : D u, B' a ∈ C := fun a ↦ (ihB ⟨a.1, hDu ▸ a.2⟩).1
    have hgraph : zfGraph B' = zfGraph B := zfGraph_transport hDu B
    refine ⟨hgraph ▸ hpi u huC B' hB'C, ?_⟩
    calc D (irPiCode u (zfGraph B)) = D (irPiCode u (zfGraph B')) := by rw [hgraph]
      _ = zfPi (D u) (D ∘ B') := hDpi u huC B' hB'C
      _ = zfPi (irEl u) fun a ↦ irEl (B a) := zfPi_congr hDu fun x _ h₂ ↦ (ihB ⟨x, h₂⟩).2
      _ = irEl (irPiCode u (zfGraph B)) := (irEl_irPiCode_zfGraph u B).symm
  | @sigma u _ B _ ihu ihB =>
    obtain ⟨huC, hDu⟩ := ihu
    let B' : D u → ZFSet.{u} := fun a ↦ B ⟨a.1, hDu ▸ a.2⟩
    have hB'C : ∀ a : D u, B' a ∈ C := fun a ↦ (ihB ⟨a.1, hDu ▸ a.2⟩).1
    have hgraph : zfGraph B' = zfGraph B := zfGraph_transport hDu B
    refine ⟨hgraph ▸ hsigma u huC B' hB'C, ?_⟩
    calc D (irSigmaCode u (zfGraph B)) = D (irSigmaCode u (zfGraph B')) := by rw [hgraph]
      _ = zfSigma (D u) (D ∘ B') := hDsigma u huC B' hB'C
      _ = zfSigma (irEl u) fun a ↦ irEl (B a) := zfSigma_congr hDu fun x _ h₂ ↦ (ihB ⟨x, h₂⟩).2
      _ = irEl (irSigmaCode u (zfGraph B)) := (irEl_irSigmaCode_zfGraph u B).symm
  | @id _ u _ s t hs ht ihu =>
    obtain ⟨huC, hDu⟩ := ihu
    refine ⟨hid u huC s (hDu ▸ hs) t (hDu ▸ ht), ?_⟩
    rw [hDid u huC s (hDu ▸ hs) t (hDu ▸ ht), hDu, irEl_irIdCode]
  | quot h => exact (Bool.false_ne_true h).elim

/-- The inductive-recursive code universe below any inaccessible cardinal `κ` satisfies
`IsIRUniverse` inside `V_ κ.ord` with decoding `irEl`. -/
theorem isIRUniverse_irUniverse {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    IsIRUniverse (V_ κ.ord)
      { c : ZFSet.{u} | IsIRCode.{u} true false c ∧ irRawRank c < κ.ord } irEl where
  decode_subset := by
    rintro _ ⟨c, ⟨hc, hrank⟩, rfl⟩
    exact irCode_el_mem_vonNeumann_of_rank_lt hκ (c := (⟨c, hc⟩ : IRCode.{u} true false)) hrank
  has_star := ⟨irStarCode, ⟨IsIRCode.star,
    by simp only [irRawRank_irStarCode, hκ.isRegular.ord_pos]⟩, irEl_irStarCode⟩
  has_nat := ⟨irNatCode, ⟨IsIRCode.nat,
    by simp only [irRawRank_irNatCode, hκ.isRegular.ord_pos]⟩, irEl_irNatCode⟩
  has_pi u hu B hB :=
    let u' : IRCode.{u} true false := ⟨u, hu.1⟩
    let B' : u'.el → IRCode.{u} true false := fun a ↦ ⟨B a, (hB a).1⟩
    ⟨(IRCode.pi u' B').1,
      ⟨(IRCode.pi u' B').2, rank_pi_lt hκ (u := u') hu.2 fun a ↦ (hB a).2⟩,
      IRCode.el_pi u' B'⟩
  has_sigma u hu B hB :=
    let u' : IRCode.{u} true false := ⟨u, hu.1⟩
    let B' : u'.el → IRCode.{u} true false := fun a ↦ ⟨B a, (hB a).1⟩
    ⟨(IRCode.sigma u' B').1,
      ⟨(IRCode.sigma u' B').2, rank_sigma_lt hκ (u := u') hu.2 fun a ↦ (hB a).2⟩,
      IRCode.el_sigma u' B'⟩
  has_id u hu s hs t ht :=
    let u' : IRCode.{u} true false := ⟨u, hu.1⟩
    ⟨(IRCode.id rfl u' hs ht).1,
      ⟨(IRCode.id rfl u' hs ht).2,
        (IRCode.rank_id rfl u' hs ht).trans_lt
          ((Cardinal.isSuccLimit_ord hκ.aleph0_lt.le).add_one_lt hu.2)⟩,
      IRCode.el_id rfl u' hs ht⟩

/-- Set-model adequacy (`lem:set-adequacy`): `(V_ κ.ord, id)` realizes an inductive-recursive
universe for every strongly inaccessible cardinal `κ`. -/
theorem isIRUniverse_vonNeumann {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    IsIRUniverse (V_ κ.ord) (V_ κ.ord : Set ZFSet.{u}) _root_.id := by
  have _ := hκ.isGrothendieckUniverse_vonNeumann_ord
  have hne : (V_ κ.ord).Nonempty :=
    ⟨∅, vonNeumann_zero ▸ vonNeumann_mem_of_lt hκ.isRegular.ord_pos⟩
  exact
    { decode_subset := by rw [Set.image_id]
      has_star := ⟨zfStar, zfStar_mem_of_isGrothendieckUniverse hne, rfl⟩
      has_nat := ⟨zfNat, zfNat_mem_vonNeumann_ord hκ, rfl⟩
      has_pi := fun u hu B hB ↦ ⟨zfPi u B, zfPi_mem_of_isGrothendieckUniverse hu B hB, rfl⟩
      has_sigma := fun u hu B hB ↦ ⟨zfSigma u B, zfSigma_mem_of_isGrothendieckUniverse hu B hB, rfl⟩
      has_id := fun u _ s _ t _ ↦ ⟨zfId u s t, zfId_mem_of_isGrothendieckUniverse hne u s t, rfl⟩ }

/-- Unconditional concrete witness of `IsIRUniverse` at `V_ Ordinal.univ.{0, 1}` (`ZFSet.{1}`). -/
theorem isIRUniverse_vonNeumann_univ :
    IsIRUniverse (V_ Ordinal.univ.{0, 1}) (V_ Ordinal.univ.{0, 1} : Set ZFSet.{1}) _root_.id :=
  Cardinal.ord_univ.{0, 1} ▸ isIRUniverse_vonNeumann Cardinal.IsInaccessible.univ.{0, 1}

end SetAdequacy

/-! ### 3. Primitive finite limit and colimit codes -/

section FiniteLimitsAndColimits

namespace IRCode

/-- Terminal object code `unit := star`. -/
noncomputable def unit {hasId hasZeroQuot : Bool} : IRCode.{u} hasId hasZeroQuot := star

/-- Decoding of `IRCode.unit` is `zfStar`. -/
@[simp] theorem el_unit {hasId hasZeroQuot : Bool} :
    (unit : IRCode.{u} hasId hasZeroQuot).el = zfStar := el_star

/-- `IRCode.unit` belongs to `irUniverse`. -/
theorem unit_mem_irUniverse {hasId hasZeroQuot : Bool} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) :
    (unit : IRCode.{u} hasId hasZeroQuot) ∈ irUniverse hasId hasZeroQuot κ :=
  (mem_irUniverse_iff_rank_lt hκ).2 (rank_star ▸ hκ.isRegular.ord_pos)

/-- Binary product code `prod A B := sigma A (fun _ ↦ B)`. -/
noncomputable def prod {hasId hasZeroQuot : Bool} (A B : IRCode.{u} hasId hasZeroQuot) :
    IRCode.{u} hasId hasZeroQuot := sigma A fun _ ↦ B

/-- Decoding of `IRCode.prod A B` equals `ZFSet.prod A.el B.el` (`lem:closure-finite`). -/
theorem el_prod_eq_zfProd {hasId hasZeroQuot : Bool} (A B : IRCode.{u} hasId hasZeroQuot) :
    (prod A B).el = ZFSet.prod A.el B.el := by
  rw [prod, el_sigma]; ext z; rw [mem_zfSigma_iff, mem_prod]
  exact ⟨fun ⟨a, w, hw, hz⟩ ↦ ⟨a.1, a.2, w, hw, hz⟩,
    fun ⟨a, ha, w, hw, hz⟩ ↦ ⟨⟨a, ha⟩, w, hw, hz⟩⟩

/-- Closure of `irUniverse` under binary products (`lem:closure-finite`). -/
theorem prod_mem_irUniverse {hasId hasZeroQuot : Bool} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) {A B : IRCode.{u} hasId hasZeroQuot}
    (hA : A ∈ irUniverse hasId hasZeroQuot κ) (hB : B ∈ irUniverse hasId hasZeroQuot κ) :
    prod A B ∈ irUniverse hasId hasZeroQuot κ := sigma_mem_irUniverse hκ hA fun _ ↦ hB

/-- Equalizer code `eqCode A B f g := sigma A (fun a ↦ id B (f a).2 (g a).2)`. -/
noncomputable def eqCode {hasZeroQuot : Bool} (A B : IRCode.{u} true hasZeroQuot)
    (f g : A.el → B.el) : IRCode.{u} true hasZeroQuot :=
  sigma A fun a ↦ id rfl B (f a).2 (g a).2

/-- Closure of `irUniverse` under equalizers (`lem:closure-finite`). -/
theorem eqCode_mem_irUniverse {hasZeroQuot : Bool} {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    {A B : IRCode.{u} true hasZeroQuot} (hA : A ∈ irUniverse true hasZeroQuot κ)
    (hB : B ∈ irUniverse true hasZeroQuot κ) (f g : A.el → B.el) :
    eqCode A B f g ∈ irUniverse true hasZeroQuot κ :=
  sigma_mem_irUniverse hκ hA fun a ↦ id_mem_irUniverse hκ rfl hB (f a).2 (g a).2

/-- Decoding of `IRCode.eqCode A B f g` as a dependent sum of identity types. -/
theorem el_eqCode_eq {hasZeroQuot : Bool} (A B : IRCode.{u} true hasZeroQuot)
    (f g : A.el → B.el) :
    (eqCode A B f g).el = zfSigma A.el fun a ↦ zfId B.el (f a).1 (g a).1 := by
  rw [eqCode, el_sigma]; simp_rw [el_id]

/-- Canonical bijection `(IRCode.eqCode A B f g).el ≃ zfEqualizer A.el B.el f g`
(`lem:closure-finite`). -/
noncomputable def elEqCodeEquiv {hasZeroQuot : Bool} (A B : IRCode.{u} true hasZeroQuot)
    (f g : A.el → B.el) : (eqCode A B f g).el ≃ zfEqualizer A.el B.el f g :=
  let e1 : (eqCode A B f g).el ≃ zfSigma A.el fun a ↦ zfId B.el (f a).1 (g a).1 :=
    Equiv.subtypeEquivRight fun _ ↦ by rw [el_eqCode_eq]
  let e2 : (Σ a : A.el, zfId B.el (f a).1 (g a).1) ≃ { a : A.el // f a = g a } :=
    { toFun := fun q ↦ ⟨q.1, Subtype.ext (mem_zfId_iff.1 q.2.2).2.2.2⟩
      invFun := fun a ↦ ⟨a.1, ⟨∅, mem_zfId_iff.2
        ⟨rfl, (f a.1).2, (g a.1).2, congrArg Subtype.val a.2⟩⟩⟩
      left_inv := fun ⟨a, ⟨w, hw⟩⟩ ↦ by obtain rfl : w = ∅ := (mem_zfId_iff.1 hw).1; rfl
      right_inv := fun _ ↦ rfl }
  (e1.trans (zfSigmaEquiv A.el _)).trans (e2.trans (zfEqualizerEquiv A.el B.el f g).symm)

/-- Initial object code `zeroCode := zero rfl` (`lem:init`). -/
noncomputable def zeroCode {hasId : Bool} : IRCode.{u} hasId true := zero rfl

/-- Decoding of `IRCode.zeroCode` is `zfEmpty`. -/
@[simp] theorem el_zeroCode {hasId : Bool} : (zeroCode : IRCode.{u} hasId true).el = zfEmpty :=
  el_zero rfl

/-- `IRCode.zeroCode` belongs to `irUniverse` (`lem:init`). -/
theorem zeroCode_mem_irUniverse {hasId : Bool} {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    (zeroCode : IRCode.{u} hasId true) ∈ irUniverse hasId true κ :=
  (mem_irUniverse_iff_rank_lt hκ).2 (rank_zero rfl ▸ hκ.isRegular.ord_pos)

/-- Fiber code family over `nat` selecting `star` on `0` and `1` and `zeroCode` elsewhere. -/
noncomputable def boolFiber {hasId : Bool} (x : (nat : IRCode.{u} hasId true).el) :
    IRCode.{u} hasId true :=
  @ite _ (x.1 = (0 : Ordinal.{u}).toZFSet ∨ x.1 = (1 : Ordinal.{u}).toZFSet)
    (Classical.dec _) star zeroCode

/-- Two-element boolean code `boolCode` constructed from `nat`, `star`, and `zeroCode`. -/
noncomputable def boolCode {hasId : Bool} : IRCode.{u} hasId true := sigma nat boolFiber

private lemma boolCode_mem_irUniverse {hasId : Bool} {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    (boolCode : IRCode.{u} hasId true) ∈ irUniverse hasId true κ := by
  refine sigma_mem_irUniverse hκ
    ((mem_irUniverse_iff_rank_lt hκ).2 (rank_nat ▸ hκ.isRegular.ord_pos)) fun x ↦ ?_
  rw [mem_irUniverse_iff_rank_lt hκ]
  dsimp only [boolFiber]
  split_ifs
  · exact rank_star ▸ hκ.isRegular.ord_pos
  · exact rank_zero rfl ▸ hκ.isRegular.ord_pos

/-- Membership characterization for the decoded set of `IRCode.boolCode`. -/
theorem mem_el_boolCode_iff {hasId : Bool} {z : ZFSet.{u}} :
    z ∈ (boolCode : IRCode.{u} hasId true).el ↔
      z = ZFSet.pair (0 : Ordinal.{u}).toZFSet ∅ ∨
        z = ZFSet.pair (1 : Ordinal.{u}).toZFSet ∅ := by
  rw [boolCode, el_sigma, mem_zfSigma_iff]
  constructor
  · rintro ⟨x, w, hw, rfl⟩
    dsimp only [boolFiber] at hw
    split_ifs at hw with hx
    · rw [el_star, mem_zfStar_iff] at hw; subst hw
      rcases hx with hx0 | hx1
      · exact Or.inl (by rw [hx0])
      · exact Or.inr (by rw [hx1])
    · simp only [el_zeroCode, mem_zfEmpty_iff] at hw
  · rintro (rfl | rfl)
    · refine ⟨⟨(0 : Ordinal.{u}).toZFSet,
          el_nat ▸ mem_zfNat_iff.2 ⟨0, by rw [Nat.cast_zero]⟩⟩, ∅, ?_, rfl⟩
      dsimp only [boolFiber]
      split_ifs with h <;> [rw [el_star, mem_zfStar_iff]; exact (h (Or.inl rfl)).elim]
    · refine ⟨⟨(1 : Ordinal.{u}).toZFSet,
          el_nat ▸ mem_zfNat_iff.2 ⟨1, by rw [Nat.cast_one]⟩⟩, ∅, ?_, rfl⟩
      dsimp only [boolFiber]
      split_ifs with h <;> [rw [el_star, mem_zfStar_iff]; exact (h (Or.inr rfl)).elim]

/-- Fiber code family over `boolCode` selecting `A` on the `0`-tag and `B` otherwise. -/
noncomputable def coprodFiber {hasId : Bool} (A B : IRCode.{u} hasId true)
    (t : ZFSet.{u}) : IRCode.{u} hasId true :=
  @ite _ (t = ZFSet.pair (0 : Ordinal.{u}).toZFSet ∅) (Classical.dec _) A B

/-- Value of `coprodFiber A B` on the left coproduct tag. -/
theorem coprodFiber_zero {hasId : Bool} (A B : IRCode.{u} hasId true) :
    coprodFiber A B (ZFSet.pair (0 : Ordinal.{u}).toZFSet ∅) = A := by
  dsimp only [coprodFiber]; split_ifs with h <;> [rfl; exact (h rfl).elim]

/-- Distinctness of the left and right coproduct tags in `boolCode.el`. -/
theorem coprod_tag_ne :
    ZFSet.pair ((0 : Ordinal.{u}).toZFSet) ∅ ≠ ZFSet.pair ((1 : Ordinal.{u}).toZFSet) ∅ :=
  fun hp ↦ Ordinal.toZFSet_injective.ne (by exact_mod_cast (by decide : 0 ≠ 1)) (pair_inj.1 hp).1

/-- Value of `coprodFiber A B` on the right coproduct tag. -/
theorem coprodFiber_one {hasId : Bool} (A B : IRCode.{u} hasId true) :
    coprodFiber A B (ZFSet.pair (1 : Ordinal.{u}).toZFSet ∅) = B := by
  dsimp only [coprodFiber]; split_ifs with h <;> [exact (coprod_tag_ne h.symm).elim; rfl]

/-- Binary coproduct code `coprodCode A B` (`lem:sum`). -/
noncomputable def coprodCode {hasId : Bool} (A B : IRCode.{u} hasId true) :
    IRCode.{u} hasId true :=
  sigma boolCode fun t ↦ coprodFiber A B t.1

/-- Closure of `irUniverse` under binary coproducts (`lem:sum`). -/
theorem coprodCode_mem_irUniverse {hasId : Bool} {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    {A B : IRCode.{u} hasId true} (hA : A ∈ irUniverse hasId true κ)
    (hB : B ∈ irUniverse hasId true κ) :
    coprodCode A B ∈ irUniverse hasId true κ := by
  refine sigma_mem_irUniverse hκ (boolCode_mem_irUniverse hκ) fun t ↦ ?_
  rw [coprodFiber]; split_ifs <;> assumption

/-- Decoding of `IRCode.coprodCode A B` as a dependent sum over `boolCode.el`. -/
theorem el_coprodCode_eq {hasId : Bool} (A B : IRCode.{u} hasId true) :
    (coprodCode A B).el = zfSigma (boolCode (hasId := hasId)).el fun t ↦
      (coprodFiber A B t.1).el := by
  rw [coprodCode, el_sigma]

/-- Canonical bijection `(IRCode.coprodCode A B).el ≃ A.el ⊕ B.el` (`lem:sum`). -/
noncomputable def elCoprodCodeEquiv {hasId : Bool} (A B : IRCode.{u} hasId true) :
    (coprodCode A B).el ≃ A.el ⊕ B.el :=
  let e1 : (coprodCode A B).el ≃
      zfSigma (boolCode (hasId := hasId)).el fun t ↦ (coprodFiber A B t.1).el :=
    Equiv.subtypeEquivRight fun _ ↦ by rw [el_coprodCode_eq]
  let e2 : (Σ t : (boolCode (hasId := hasId)).el, (coprodFiber A B t.1).el) ≃ A.el ⊕ B.el :=
    { toFun := fun ⟨⟨t, ht⟩, ⟨v, hv⟩⟩ ↦
        @dite _ (t = ZFSet.pair (0 : Ordinal.{u}).toZFSet ∅) (Classical.dec _)
          (fun h0 ↦ Sum.inl ⟨v, by dsimp only at hv; rwa [h0, coprodFiber_zero] at hv⟩)
          (fun h0 ↦
            have h1 : t = ZFSet.pair (1 : Ordinal.{u}).toZFSet ∅ :=
              (mem_el_boolCode_iff.1 ht).resolve_left h0
            Sum.inr ⟨v, by dsimp only at hv; rwa [h1, coprodFiber_one] at hv⟩)
      invFun := fun
        | Sum.inl a => ⟨⟨ZFSet.pair (0 : Ordinal.{u}).toZFSet ∅,
            mem_el_boolCode_iff.2 (Or.inl rfl)⟩, ⟨a.1, (coprodFiber_zero A B).symm ▸ a.2⟩⟩
        | Sum.inr b => ⟨⟨ZFSet.pair (1 : Ordinal.{u}).toZFSet ∅,
            mem_el_boolCode_iff.2 (Or.inr rfl)⟩, ⟨b.1, (coprodFiber_one A B).symm ▸ b.2⟩⟩
      left_inv := fun ⟨⟨t, ht⟩, ⟨v, hv⟩⟩ ↦ by
        rcases mem_el_boolCode_iff.1 ht with rfl | rfl <;> dsimp only
        · split_ifs with h <;> [rfl; exact (h rfl).elim]
        · split_ifs with h <;> [exact (coprod_tag_ne h.symm).elim; rfl]
      right_inv := fun
        | Sum.inl a => by dsimp only; split_ifs with h <;> [rfl; exact (h rfl).elim]
        | Sum.inr b => by
          dsimp only; split_ifs with h <;> [exact (coprod_tag_ne h.symm).elim; rfl] }
  (e1.trans (zfSigmaEquiv (boolCode (hasId := hasId)).el _)).trans e2

/-- Relation code `coeqRelCode R S p q (s₁, s₂) := Σ r : R, Id_S(p r, s₁) × Id_S(q r, s₂)`
encoding the generating coequalizer relation in `IRCode true true`. -/
noncomputable def coeqRelCode (R S : IRCode.{u} true true) (p q : R.el → S.el)
    (s : S.el × S.el) : IRCode.{u} true true :=
  sigma R fun r ↦ prod (id rfl S (p r).2 s.1.2) (id rfl S (q r).2 s.2.2)

/-- Coequalizer code `coeqCode R S p q` built with `quot`, `sigma`, `prod`, and `id`
(`lem:coeq`). -/
noncomputable def coeqCode (R S : IRCode.{u} true true) (p q : R.el → S.el) :
    IRCode.{u} true true := quot rfl S (coeqRelCode R S p q)

/-- Closure of `irUniverse` under coequalizers (`lem:coeq`). -/
theorem coeqCode_mem_irUniverse {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    {R S : IRCode.{u} true true} (hR : R ∈ irUniverse true true κ)
    (hS : S ∈ irUniverse true true κ) (p q : R.el → S.el) :
    coeqCode R S p q ∈ irUniverse true true κ := by
  rw [mem_irUniverse_iff_rank_lt hκ, coeqCode]
  refine rank_quot_lt hκ rfl ((mem_irUniverse_iff_rank_lt hκ).1 hS) fun ⟨s₁, s₂⟩ ↦ ?_
  refine rank_sigma_lt hκ ((mem_irUniverse_iff_rank_lt hκ).1 hR) fun r ↦ ?_
  exact (mem_irUniverse_iff_rank_lt hκ).1 (prod_mem_irUniverse hκ
    (id_mem_irUniverse hκ rfl hS (p r).2 s₁.2) (id_mem_irUniverse hκ rfl hS (q r).2 s₂.2))

private lemma coeqRelCode_nonempty_iff (R S : IRCode.{u} true true) (p q : R.el → S.el)
    (s₁ s₂ : S.el) :
    ((coeqRelCode R S p q (s₁, s₂)).el).Nonempty ↔ ∃ r : R.el, p r = s₁ ∧ q r = s₂ := by
  rw [coeqRelCode, el_sigma]
  constructor
  · rintro ⟨_, hz⟩
    obtain ⟨r, w, hw, _⟩ := mem_zfSigma_iff.1 hz
    rw [el_prod_eq_zfProd, el_id, el_id, mem_prod] at hw
    obtain ⟨_, h1, _, h2, _⟩ := hw
    exact ⟨r, Subtype.ext (mem_zfId_iff.1 h1).2.2.2, Subtype.ext (mem_zfId_iff.1 h2).2.2.2⟩
  · rintro ⟨r, rfl, rfl⟩
    refine ⟨ZFSet.pair r.1 (ZFSet.pair ∅ ∅), pair_mem_zfSigma_iff.2 ⟨r.2, ?_⟩⟩
    rw [el_prod_eq_zfProd, el_id, el_id]
    exact pair_mem_prod.2 ⟨mem_zfId_iff.2 ⟨rfl, (p r).2, (p r).2, rfl⟩,
      mem_zfId_iff.2 ⟨rfl, (q r).2, (q r).2, rfl⟩⟩

/-- Decoding of `IRCode.coeqCode R S p q` equals `zfCoequalizer R.el S.el p q`. -/
theorem el_coeqCode_eq (R S : IRCode.{u} true true) (p q : R.el → S.el) :
    (coeqCode R S p q).el = zfCoequalizer R.el S.el p q := by
  rw [coeqCode, el_quot, zfCoequalizer_def]
  congr 1; funext s₁ s₂; exact propext (coeqRelCode_nonempty_iff R S p q s₁ s₂)

/-- Canonical bijection `(IRCode.coeqCode R S p q).el ≃ Quot fun s₁ s₂ ↦ ∃ r, p r = s₁ ∧ q r = s₂`
(`lem:coeq`). -/
noncomputable def elCoeqCodeEquiv (R S : IRCode.{u} true true) (p q : R.el → S.el) :
    (coeqCode R S p q).el ≃ Quot fun s₁ s₂ : S.el ↦ ∃ r : R.el, p r = s₁ ∧ q r = s₂ :=
  (Equiv.subtypeEquivRight fun _ ↦ by rw [el_coeqCode_eq]).trans (zfCoequalizerEquiv R.el S.el p q)

end IRCode

end FiniteLimitsAndColimits

/-! ### 4. Counterexamples for unshifted and outer-successor syntactic rank formulas -/

section RankCounterexamples

/-- Unshifted syntactic rank matching the omitted `+ 1` formula in Lemma 0.5 and Lemma 0.6
(`GF1__1_.tex:240–244,340–347`): `max (rk u) (⨆ a, rk (B a))` on `Π`/`Σ`/`Quot` and `0` on base
codes. -/
noncomputable def irUnshiftedRank : ZFSet.{u} → Ordinal.{u} :=
  irRankAux _root_.id _root_.id fun _ ↦ 0

/-- Evaluation of `irUnshiftedRank` on `irStarCode`. -/
@[simp] theorem irUnshiftedRank_irStarCode : irUnshiftedRank.{u} irStarCode.{u} = 0 :=
  irRankAux_irStarCode _ _ _
/-- Evaluation of `irUnshiftedRank` on `irNatCode`. -/
@[simp] theorem irUnshiftedRank_irNatCode : irUnshiftedRank.{u} irNatCode.{u} = 0 :=
  irRankAux_irNatCode _ _ _
/-- Evaluation of `irUnshiftedRank` on `irPiCode u g`. -/
@[simp] theorem irUnshiftedRank_irPiCode (u g : ZFSet.{u}) :
    irUnshiftedRank (irPiCode u g) =
      max (irUnshiftedRank u) (⨆ a : irEl u, irUnshiftedRank (zfApply g a.1)) :=
  irRankAux_irPiCode _ _ _ u g
/-- Evaluation of `irUnshiftedRank` on `irSigmaCode u g`. -/
@[simp] theorem irUnshiftedRank_irSigmaCode (u g : ZFSet.{u}) :
    irUnshiftedRank (irSigmaCode u g) =
      max (irUnshiftedRank u) (⨆ a : irEl u, irUnshiftedRank (zfApply g a.1)) :=
  irRankAux_irSigmaCode _ _ _ u g

/-- Outer-successor syntactic rank `max (rk u) (⨆ a, rk (B a)) + 1` on `Π`/`Σ`/`Quot`. -/
noncomputable def irOuterSuccRank : ZFSet.{u} → Ordinal.{u} :=
  irRankAux _root_.id (· + 1) (· + 1)

/-- Evaluation of `irOuterSuccRank` on `irStarCode`. -/
@[simp] theorem irOuterSuccRank_irStarCode : irOuterSuccRank.{u} irStarCode.{u} = 0 :=
  irRankAux_irStarCode _ _ _
/-- Evaluation of `irOuterSuccRank` on `irNatCode`. -/
@[simp] theorem irOuterSuccRank_irNatCode : irOuterSuccRank.{u} irNatCode.{u} = 0 :=
  irRankAux_irNatCode _ _ _
/-- Evaluation of `irOuterSuccRank` on `irPiCode u g`. -/
@[simp] theorem irOuterSuccRank_irPiCode (u g : ZFSet.{u}) :
    irOuterSuccRank (irPiCode u g) =
      max (irOuterSuccRank u) (⨆ a : irEl u, irOuterSuccRank (zfApply g a.1)) + 1 :=
  irRankAux_irPiCode _ _ _ u g
/-- Evaluation of `irOuterSuccRank` on `irSigmaCode u g`. -/
@[simp] theorem irOuterSuccRank_irSigmaCode (u g : ZFSet.{u}) :
    irOuterSuccRank (irSigmaCode u g) =
      max (irOuterSuccRank u) (⨆ a : irEl u, irOuterSuccRank (zfApply g a.1)) + 1 :=
  irRankAux_irSigmaCode _ _ _ u g

private lemma irUnshiftedRank_iSup_zfGraph {hasId hasZeroQuot : Bool}
    (u : IRCode.{u} hasId hasZeroQuot) (B : u.el → IRCode.{u} hasId hasZeroQuot)
    (ihB : ∀ a, irUnshiftedRank (B a).1 = 0) :
    (⨆ a : irEl u.1, irUnshiftedRank (zfApply (zfGraph fun x : u.el ↦ (B x).1) a.1)) = 0 := by
  have hfun : (fun a : irEl u.1 ↦
      irUnshiftedRank (zfApply (zfGraph fun x : u.el ↦ (B x).1) a.1)) = fun _ ↦ 0 :=
    funext fun a ↦ (congrArg irUnshiftedRank (zfApply_zfGraph (fun x ↦ (B x).1) a)).trans (ihB a)
  rw [hfun, Ordinal.iSup_eq_zero_iff.2 fun _ ↦ rfl]

/-- The unshifted rank collapses to `0` on every `IRCode false false` code. -/
theorem irUnshiftedRank_eq_zero (c : IRCode.{u} false false) : irUnshiftedRank c.1 = 0 := by
  induction c using IRCode.ind with
  | hstar => exact irUnshiftedRank_irStarCode
  | hnat => exact irUnshiftedRank_irNatCode
  | hzero h => exact (Bool.false_ne_true h).elim
  | hpi u B ihu ihB =>
    change irUnshiftedRank (irPiCode u.1 (zfGraph fun a ↦ (B a).1)) = 0
    rw [irUnshiftedRank_irPiCode, ihu, irUnshiftedRank_iSup_zfGraph u B ihB, max_self]
  | hsigma u B ihu ihB =>
    change irUnshiftedRank (irSigmaCode u.1 (zfGraph fun a ↦ (B a).1)) = 0
    rw [irUnshiftedRank_irSigmaCode, ihu, irUnshiftedRank_iSup_zfGraph u B ihB, max_self]
  | hid h => exact (Bool.false_ne_true h).elim
  | hquot h => exact (Bool.false_ne_true h).elim

/-- Counterexample witnessing `0 ≠ 1` between `irUnshiftedRank` and `IRCode.genRank` on
`Π * (λ_. *)`. -/
theorem irUnshiftedRank_pi_star_ne_genRank :
    let c : IRCode.{u} false false := IRCode.pi IRCode.star fun _ ↦ IRCode.star
    irUnshiftedRank c.1 ≠ c.genRank := by
  intro c
  have h0 : irUnshiftedRank c.1 = 0 := irUnshiftedRank_eq_zero c
  have hgen : c.genRank = 1 := by
    rw [IRCode.genRank_eq_rank]
    dsimp only [c]
    rw [IRCode.rank_pi, IRCode.rank_star, zero_add]
    have hne : Nonempty (IRCode.star : IRCode.{u} false false).el :=
      ⟨⟨∅, IRCode.el_star ▸ mem_zfStar_iff.2 rfl⟩⟩
    rw [ciSup_const, max_self]
  rw [h0, hgen]; exact zero_ne_one

/-- Inductive `ℕ`-indexed tower inside `IRCode false false` of syntactic rank `n`. -/
noncomputable def irStarTower : ℕ → IRCode.{u} false false
  | 0 => IRCode.star
  | n + 1 => IRCode.pi (irStarTower n) fun _ ↦ IRCode.star

private lemma irStarTower_rank (n : ℕ) : (irStarTower.{u} n).rank = (n : Ordinal.{u}) := by
  induction n with
  | zero => exact IRCode.rank_star
  | succ n ih =>
    rw [irStarTower, IRCode.rank_pi, ih, IRCode.rank_star, zero_add, Nat.cast_add_one]
    exact max_eq_left (Ordinal.iSup_le fun _ ↦ le_add_of_nonneg_left zero_le)

private lemma irOuterSuccRank_irStarTower (n : ℕ) :
    irOuterSuccRank (irStarTower.{u} n).1 = (n : Ordinal.{u}) := by
  induction n with
  | zero => exact irOuterSuccRank_irStarCode
  | succ n ih =>
    let B : (irStarTower.{u} n).el → IRCode.{u} false false := fun _ ↦ IRCode.star
    change irOuterSuccRank (irPiCode (irStarTower.{u} n).1 (zfGraph fun a ↦ (B a).1)) = _
    rw [irOuterSuccRank_irPiCode, ih, show (fun a : irEl (irStarTower.{u} n).1 ↦
        irOuterSuccRank (zfApply (zfGraph fun x ↦ (B x).1) a.1)) = fun _ ↦ 0 from funext fun a ↦
      (congrArg irOuterSuccRank (zfApply_zfGraph (fun x ↦ (B x).1) a)).trans
        irOuterSuccRank_irStarCode,
      Ordinal.iSup_eq_zero_iff.2 fun _ ↦ rfl, max_eq_left zero_le, Nat.cast_add_one]

/-- Natural number index extracted from a ZFC finite ordinal `n.toZFSet ∈ zfNat`. -/
noncomputable def irNatIndex (x : ZFSet.{u}) : ℕ :=
  @dite _ (∃ n : ℕ, (n : Ordinal.{u}).toZFSet = x) (Classical.dec _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

private lemma irNatIndex_toZFSet (n : ℕ) : irNatIndex ((n : Ordinal.{u}).toZFSet) = n := by
  dsimp only [irNatIndex]
  split_ifs with h
  · exact Nat.cast_injective (Ordinal.toZFSet_injective h.choose_spec)
  · exact (h ⟨n, rfl⟩).elim

private lemma iSup_nat_el_add_eq_omega0 (k : ℕ) :
    (⨆ x : (IRCode.nat : IRCode.{u} false false).el,
      ((irNatIndex x.1 : Ordinal.{u}) + (k : Ordinal.{u}))) = Ordinal.omega0 := by
  refine le_antisymm (Ordinal.iSup_le fun x ↦
      by exact_mod_cast (Ordinal.natCast_lt_omega0 (irNatIndex x.1 + k)).le)
    (Ordinal.omega0_le.2 fun n ↦ ?_)
  have hx : (n : Ordinal.{u}).toZFSet ∈ (IRCode.nat : IRCode.{u} false false).el :=
    IRCode.el_nat ▸ mem_zfNat_iff.2 ⟨n, rfl⟩
  refine (le_self_add : (n : Ordinal.{u}) ≤ (n : Ordinal.{u}) + (k : Ordinal.{u})).trans
    ((Ordinal.le_iSup (fun y : (IRCode.nat : IRCode.{u} false false).el ↦
      ((irNatIndex y.1 : Ordinal.{u}) + (k : Ordinal.{u}))) ⟨_, hx⟩).trans_eq' ?_)
  rw [irNatIndex_toZFSet]

/-- Counterexample witnessing `ω + 1 ≠ ω` between `irOuterSuccRank` and `IRCode.genRank` on an
`ℕ`-indexed tower inside `IRCode false false`. -/
theorem irOuterSuccRank_pi_nat_ne_genRank :
    let c : IRCode.{u} false false := IRCode.pi IRCode.nat fun x ↦ irStarTower (irNatIndex x.1)
    irOuterSuccRank c.1 ≠ c.genRank := by
  intro c
  have hsup0 : (⨆ x : (IRCode.nat : IRCode.{u} false false).el,
      (irNatIndex x.1 : Ordinal.{u})) = Ordinal.omega0 := by
    simpa only [Nat.cast_zero, add_zero] using iSup_nat_el_add_eq_omega0.{u} 0
  have hsup1 : (⨆ x : (IRCode.nat : IRCode.{u} false false).el,
      ((irNatIndex x.1 : Ordinal.{u}) + 1)) = Ordinal.omega0 := by
    simpa only [Nat.cast_one] using iSup_nat_el_add_eq_omega0.{u} 1
  have houter : irOuterSuccRank c.1 = Ordinal.omega0 + 1 := by
    let B : (IRCode.nat : IRCode.{u} false false).el → IRCode.{u} false false :=
      fun x ↦ irStarTower (irNatIndex x.1)
    have hfun : (fun a : irEl (IRCode.nat : IRCode.{u} false false).1 ↦
        irOuterSuccRank (zfApply (zfGraph fun x ↦ (B x).1) a.1)) =
        fun a : (IRCode.nat : IRCode.{u} false false).el ↦ (irNatIndex a.1 : Ordinal.{u}) :=
      funext fun a ↦ (congrArg irOuterSuccRank (zfApply_zfGraph (fun x ↦ (B x).1) a)).trans
        (irOuterSuccRank_irStarTower _)
    have hnat0 : irOuterSuccRank (IRCode.nat : IRCode.{u} false false).1 = 0 :=
      irOuterSuccRank_irNatCode
    change irOuterSuccRank (irPiCode (IRCode.nat : IRCode.{u} false false).1
      (zfGraph fun x ↦ (B x).1)) = _
    rw [irOuterSuccRank_irPiCode, hnat0, hfun]
    exact congrArg (· + 1) ((congrArg (max 0) hsup0).trans (max_eq_right zero_le))
  have hgen : c.genRank = Ordinal.omega0 := by
    rw [IRCode.genRank_eq_rank]; dsimp only [c]
    rw [IRCode.rank_pi, IRCode.rank_nat, zero_add]
    simp_rw [irStarTower_rank]
    rw [hsup1, max_eq_right (Order.one_le_iff_pos.2 Ordinal.omega0_pos)]
  rw [houter, hgen]; exact (Order.lt_add_one_iff.2 le_rfl).ne'

end RankCounterexamples

end Papers.arxiv_2506_21653

end
