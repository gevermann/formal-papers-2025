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

/-!
# Dependent Products, Dependent Sums, Identity Types, and W-Types (`arXiv:2506.21653`)

ZFC set-theoretic API for dependent products (`zfPi`), dependent sums (`zfSigma`), identity types
(`zfId`), h-propositions (`IsHProp`), and well-founded trees (`zfW`), including canonical
bijections, Grothendieck universe and inaccessible cardinal closure, rank-bound counterexamples
for Lemma 0.22 (`GF1__1_.tex:1456–1463`, Eq. (3)), and initial-algebra induction and equivalence
with `WType`.
-/

public section

universe u

namespace Papers.arxiv_2506_21653

open ZFSet

/-! ### 1. Dependent Products `zfPi` and Dependent Sums `zfSigma` -/

section PiAndSigma

/-- Unfolding equation for `zfPi`. -/
theorem zfPi_def (A : ZFSet.{u}) (B : A → ZFSet.{u}) :
    zfPi A B = (ZFSet.funs A (⋃ a : A, B a)).sep fun f ↦
      ∀ a : A, ∀ w, ZFSet.pair a.1 w ∈ f → w ∈ B a := rfl

/-- Unfolding equation for `zfSigma`. -/
theorem zfSigma_def (A : ZFSet.{u}) (B : A → ZFSet.{u}) :
    zfSigma A B = ⋃ a : A, ZFSet.prod {a.1} (B a) := rfl

/-- Membership characterization for `zfPi`. -/
@[simp, grind =]
theorem mem_zfPi_iff {A : ZFSet.{u}} {B : A → ZFSet.{u}} {f : ZFSet.{u}} :
    f ∈ zfPi A B ↔
      IsFunc A (⋃ a : A, B a) f ∧ ∀ a : A, ∀ w, ZFSet.pair a.1 w ∈ f → w ∈ B a := by
  rw [zfPi_def, mem_sep, mem_funs]

/-- Membership characterization for `zfSigma`. -/
@[simp, grind =]
theorem mem_zfSigma_iff {A : ZFSet.{u}} {B : A → ZFSet.{u}} {z : ZFSet.{u}} :
    z ∈ zfSigma A B ↔ ∃ a : A, ∃ w ∈ B a, z = ZFSet.pair a.1 w := by
  rw [zfSigma_def, mem_iUnion]
  simp only [mem_prod, mem_singleton, exists_eq_left]

/-- Ordered-pair membership characterization for `zfSigma`. -/
theorem pair_mem_zfSigma_iff {A : ZFSet.{u}} {B : A → ZFSet.{u}} {x w : ZFSet.{u}} :
    ZFSet.pair x w ∈ zfSigma A B ↔ ∃ hx : x ∈ A, w ∈ B ⟨x, hx⟩ := by
  rw [mem_zfSigma_iff]
  constructor
  · rintro ⟨a, y, hy, hpeq⟩
    obtain ⟨hxa, hwy⟩ := pair_inj.1 hpeq
    subst hxa; subst hwy
    exact ⟨a.2, hy⟩
  · rintro ⟨hx, hw⟩
    exact ⟨⟨x, hx⟩, w, hw, rfl⟩

/-- Alternative membership characterization for `zfPi` as single-valued subsets of `zfSigma`. -/
theorem mem_zfPi_iff_subset_zfSigma {A : ZFSet.{u}} {B : A → ZFSet.{u}} {f : ZFSet.{u}} :
    f ∈ zfPi A B ↔ f ⊆ zfSigma A B ∧ ∀ a : A, ∃! w, ZFSet.pair a.1 w ∈ f := by
  rw [mem_zfPi_iff]
  constructor
  · rintro ⟨⟨hsub, huniq⟩, hmem⟩
    refine ⟨fun z hz ↦ ?_, fun a ↦ huniq a.1 a.2⟩
    obtain ⟨x, hx, w, _, rfl⟩ := mem_prod.1 (hsub hz)
    exact pair_mem_zfSigma_iff.2 ⟨hx, hmem ⟨x, hx⟩ w hz⟩
  · rintro ⟨hsub, huniq⟩
    refine ⟨⟨fun z hz ↦ ?_, fun x hx ↦ huniq ⟨x, hx⟩⟩, fun a w hw ↦
      (pair_mem_zfSigma_iff.1 (hsub hw)).2⟩
    obtain ⟨a, w, hw, rfl⟩ := mem_zfSigma_iff.1 (hsub hz)
    exact pair_mem_prod.2 ⟨a.2, mem_iUnion.2 ⟨a, hw⟩⟩

/-- A function graph `zfGraph f` belongs to `zfPi A B` if and only if `∀ a : A, f a ∈ B a`. -/
theorem zfGraph_mem_zfPi_iff {A : ZFSet.{u}} {B : A → ZFSet.{u}} {f : A → ZFSet.{u}} :
    zfGraph f ∈ zfPi A B ↔ ∀ a : A, f a ∈ B a := by
  rw [mem_zfPi_iff, zfGraph_isFunc]
  constructor
  · rintro ⟨_, hmem⟩ a
    exact hmem a (f a) (mem_zfGraph_iff.2 ⟨a, rfl⟩)
  · intro hf
    refine ⟨fun a ↦ mem_iUnion.2 ⟨a, hf a⟩, fun a w hw ↦ ?_⟩
    obtain ⟨a', ha'⟩ := mem_zfGraph_iff.1 hw
    obtain ⟨ha_eq, hw_eq⟩ := pair_inj.1 ha'
    obtain rfl : a' = a := Subtype.ext ha_eq
    exact hw_eq ▸ hf a'

/-- Canonical bijection between `zfPi A B` and the dependent product `(a : A) → B a`. -/
noncomputable def zfPiEquiv (A : ZFSet.{u}) (B : A → ZFSet.{u}) :
    zfPi A B ≃ ((a : A) → B a) where
  toFun f a := ⟨zfApply f.1 a.1, by
    have hf := mem_zfPi_iff.1 f.2
    obtain ⟨w, hw, _⟩ := hf.1.2 a.1 a.2
    exact hf.2 a _ (pair_zfApply_mem_of_exists ⟨w, hw⟩)⟩
  invFun g := ⟨zfGraph fun a ↦ (g a).1, zfGraph_mem_zfPi_iff.2 fun a ↦ (g a).2⟩
  left_inv f := Subtype.ext (zfGraph_zfApply_eq (mem_zfPi_iff.1 f.2).1)
  right_inv g := funext fun a ↦ Subtype.ext (zfApply_zfGraph (fun x ↦ (g x).1) a)

/-- Forward evaluation of `zfPiEquiv` via internal application `zfApply`. -/
@[simp]
theorem zfPiEquiv_apply (A : ZFSet.{u}) (B : A → ZFSet.{u}) (f : zfPi A B) (a : A) :
    (zfPiEquiv A B f a : ZFSet.{u}) = zfApply f.1 a.1 := by rfl

/-- Inverse evaluation of `zfPiEquiv` as a ZFC function graph `zfGraph`. -/
@[simp]
theorem zfPiEquiv_symm_apply (A : ZFSet.{u}) (B : A → ZFSet.{u}) (g : (a : A) → B a) :
    ((zfPiEquiv A B).symm g : ZFSet.{u}) = zfGraph fun a ↦ (g a).1 := by rfl

private lemma sigma_zfset_ext {A : ZFSet.{u}} {B : A → ZFSet.{u}} {x y : Σ a : A, B a}
    (h1 : x.1 = y.1) (h2 : (x.2 : ZFSet.{u}) = (y.2 : ZFSet.{u})) : x = y := by
  rcases x with ⟨a₁, ⟨b₁, hb₁⟩⟩; rcases y with ⟨a₂, ⟨b₂, hb₂⟩⟩
  dsimp only at h1 h2; subst h1; subst h2; rfl

/-- Canonical bijection between `zfSigma A B` and the dependent sum `Σ a : A, B a`. -/
noncomputable def zfSigmaEquiv (A : ZFSet.{u}) (B : A → ZFSet.{u}) :
    zfSigma A B ≃ Σ a : A, B a where
  toFun p :=
    let h := mem_zfSigma_iff.1 p.2
    ⟨h.choose, ⟨h.choose_spec.choose, h.choose_spec.choose_spec.1⟩⟩
  invFun q := ⟨ZFSet.pair q.1.1 q.2.1, pair_mem_zfSigma_iff.2 ⟨q.1.2, q.2.2⟩⟩
  left_inv p := Subtype.ext (mem_zfSigma_iff.1 p.2).choose_spec.choose_spec.2.symm
  right_inv q := by
    obtain ⟨ha, hb⟩ := pair_inj.1
      (mem_zfSigma_iff.1 (pair_mem_zfSigma_iff.2 ⟨q.1.2, q.2.2⟩ :
        ZFSet.pair q.1.1 q.2.1 ∈ zfSigma A B)).choose_spec.choose_spec.2.symm
    exact sigma_zfset_ext (Subtype.ext ha) hb

/-- Inverse evaluation of `zfSigmaEquiv` as a Kuratowski ordered pair. -/
@[simp]
theorem zfSigmaEquiv_symm_apply (A : ZFSet.{u}) (B : A → ZFSet.{u}) (q : Σ a : A, B a) :
    ((zfSigmaEquiv A B).symm q : ZFSet.{u}) = ZFSet.pair q.1.1 q.2.1 := by rfl

/-- Forward evaluation of `zfSigmaEquiv` on an ordered pair. -/
@[simp]
theorem zfSigmaEquiv_apply (A : ZFSet.{u}) (B : A → ZFSet.{u}) (a : A) (b : B a)
    {h : ZFSet.pair a.1 b.1 ∈ zfSigma A B} :
    zfSigmaEquiv A B ⟨ZFSet.pair a.1 b.1, h⟩ = ⟨a, b⟩ :=
  ((zfSigmaEquiv A B).eq_symm_apply).1 (Subtype.ext (zfSigmaEquiv_symm_apply A B ⟨a, b⟩).symm)

/-- Recovering `p.1` from `zfSigmaEquiv A B p`. -/
theorem pair_zfSigmaEquiv_apply (A : ZFSet.{u}) (B : A → ZFSet.{u}) (p : zfSigma A B) :
    ZFSet.pair (zfSigmaEquiv A B p).1.1 (zfSigmaEquiv A B p).2.1 = p.1 := by
  rw [← zfSigmaEquiv_symm_apply, Equiv.symm_apply_apply]

/-- Every Grothendieck universe containing `A` and all fibers `B a` contains `zfPi A B`. -/
theorem zfPi_mem_of_isGrothendieckUniverse {U : ZFSet.{u}} [IsGrothendieckUniverse U]
    {A : ZFSet.{u}} (hA : A ∈ U) (B : A → ZFSet.{u}) (hB : ∀ a : A, B a ∈ U) :
    zfPi A B ∈ U :=
  zfPi_def A B ▸ IsGrothendieckUniverse.sep_mem _
    (IsGrothendieckUniverse.funs_mem hA (IsGrothendieckUniverse.iUnion_subtype_mem hA B hB))

/-- Every Grothendieck universe containing `A` and all fibers `B a` contains `zfSigma A B`. -/
theorem zfSigma_mem_of_isGrothendieckUniverse {U : ZFSet.{u}} [IsGrothendieckUniverse U]
    {A : ZFSet.{u}} (hA : A ∈ U) (B : A → ZFSet.{u}) (hB : ∀ a : A, B a ∈ U) :
    zfSigma A B ∈ U :=
  zfSigma_def A B ▸ IsGrothendieckUniverse.iUnion_subtype_mem hA _ fun a ↦
    IsGrothendieckUniverse.prod_mem
      (IsGrothendieckUniverse.singleton_mem (IsGrothendieckUniverse.isTransitive.mem_trans a.2 hA))
      (hB a)

/-- Cardinality bound for dependent products `zfPi A B`. -/
theorem card_zfPi_le (A : ZFSet.{u}) (B : A → ZFSet.{u}) :
    (zfPi A B).card ≤ (⨆ a : A, (B a).card) ^ A.card := by
  let e : zfPi A B ≃
      ULift.{u + 1, u} ((s : Shrink.{u} A) → Shrink.{u} (B ((equivShrink.{u} A).symm s))) :=
    (zfPiEquiv A B).trans
      (((Equiv.piCongrLeft (fun a : A ↦ B a) (equivShrink.{u} A).symm).symm.trans
        (Equiv.piCongrRight fun s ↦ equivShrink.{u} (B ((equivShrink.{u} A).symm s)))).trans
        Equiv.ulift.symm)
  have hmk : Cardinal.lift.{u + 1, u} (zfPi A B).card =
      Cardinal.lift.{u + 1, u}
        (Cardinal.prod fun s : Shrink.{u} A ↦ (B ((equivShrink.{u} A).symm s)).card) := by
    rw [← cardinalMk_coe_sort, Cardinal.mk_congr e, Cardinal.mk_uLift, Cardinal.mk_pi]
    simp only [card]
  have hle : (zfPi A B).card ≤
      Cardinal.prod fun s : Shrink.{u} A ↦ (B ((equivShrink.{u} A).symm s)).card :=
    (Cardinal.lift_injective.{u + 1, u} hmk).le
  refine hle.trans ((Cardinal.prod_le_prod
    (fun s : Shrink.{u} A ↦ (B ((equivShrink.{u} A).symm s)).card)
    (fun _ ↦ ⨆ a : A, (B a).card)
    fun s ↦ le_ciSup (f := fun a : A ↦ (B a).card) Cardinal.bddAbove_of_small _).trans_eq ?_)
  rw [Cardinal.prod_const']; rfl

/-- Cardinality bound for dependent sums `zfSigma A B`. -/
theorem card_zfSigma_le (A : ZFSet.{u}) (B : A → ZFSet.{u}) :
    (zfSigma A B).card ≤ A.card * ⨆ a : A, (B a).card := by
  let S : Type u := Σ s : Shrink.{u} A, Shrink.{u} (B ((equivShrink.{u} A).symm s))
  let σ : (Σ a : A, B a) ≃ S :=
    (Equiv.sigmaCongrLeft (equivShrink.{u} A).symm).symm.trans
      (Equiv.sigmaCongrRight fun s ↦ equivShrink.{u} (B ((equivShrink.{u} A).symm s)))
  let e : zfSigma A B ≃ ULift.{u + 1, u} S :=
    (zfSigmaEquiv A B).trans (σ.trans Equiv.ulift.symm)
  have hmk : Cardinal.lift.{u + 1, u} (zfSigma A B).card =
      Cardinal.lift.{u + 1, u}
        (Cardinal.sum fun s : Shrink.{u} A ↦ (B ((equivShrink.{u} A).symm s)).card) := by
    rw [← cardinalMk_coe_sort, Cardinal.mk_congr e, Cardinal.mk_uLift, Cardinal.mk_sigma]
    simp only [card]
  have hle : (zfSigma A B).card ≤
      Cardinal.sum fun s : Shrink.{u} A ↦ (B ((equivShrink.{u} A).symm s)).card :=
    (Cardinal.lift_injective.{u + 1, u} hmk).le
  refine hle.trans ((Cardinal.sum_le_sum
    (fun s : Shrink.{u} A ↦ (B ((equivShrink.{u} A).symm s)).card)
    (fun _ ↦ ⨆ a : A, (B a).card)
    fun s ↦ le_ciSup (f := fun a : A ↦ (B a).card) Cardinal.bddAbove_of_small _).trans_eq ?_)
  rw [Cardinal.sum_const']; rfl

private lemma rank_zfSigma_le_add_two (A : ZFSet.{u}) (B : A → ZFSet.{u}) :
    (zfSigma A B).rank ≤ max A.rank (⨆ a : A, (B a).rank) + 2 := by
  let m : Ordinal.{u} := max A.rank (⨆ a : A, (B a).rank)
  rw [rank_le_iff]
  intro z hz
  obtain ⟨a, w, hw, rfl⟩ := mem_zfSigma_iff.1 hz
  have ha : a.1.rank < m := (rank_lt_of_mem a.2).trans_le (le_max_left _ _)
  have hw_lt : w.rank < m :=
    (rank_lt_of_mem hw).trans_le ((Ordinal.le_iSup (fun x : A ↦ (B x).rank) a).trans
      (le_max_right _ _))
  exact (rank_pair_le_of_lt ha hw_lt).trans_lt
    ((add_lt_add_iff_left m).2 (mod_cast (by decide : 1 < 2)))

/-- Sharp rank bound for dependent sums `zfSigma A B`. -/
theorem rank_zfSigma_le (A : ZFSet.{u}) (B : A → ZFSet.{u}) :
    (zfSigma A B).rank ≤ max A.rank (⨆ a : A, (B a).rank) + Ordinal.omega0 := by
  refine (rank_zfSigma_le_add_two A B).trans ?_
  gcongr; exact (Ordinal.natCast_lt_omega0 2).le

/-- Sharp rank bound for dependent products `zfPi A B`. -/
theorem rank_zfPi_le (A : ZFSet.{u}) (B : A → ZFSet.{u}) :
    (zfPi A B).rank ≤ max A.rank (⨆ a : A, (B a).rank) + Ordinal.omega0 := by
  let m : Ordinal.{u} := max A.rank (⨆ a : A, (B a).rank)
  have hle3 : (zfPi A B).rank ≤ m + 3 := by
    rw [rank_le_iff]
    intro f hf
    have hf_le : f.rank ≤ m + 2 :=
      (rank_mono (mem_zfPi_iff_subset_zfSigma.1 hf).1).trans (rank_zfSigma_le_add_two A B)
    exact hf_le.trans_lt ((add_lt_add_iff_left m).2 (mod_cast (by decide : 2 < 3)))
  refine hle3.trans ?_
  gcongr; exact (Ordinal.natCast_lt_omega0 3).le

private lemma vonNeumann_ord_eq_hereditarilyLt {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    (V_ κ.ord : ZFSet.{u}) = H_ κ :=
  hκ.hereditarilyLt_eq_vonNeumann_ord.symm

/-- Cardinal closure of `zfPi` inside `V_ κ.ord` for any strongly inaccessible cardinal `κ`. -/
theorem card_zfPi_lt_of_isInaccessible {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    {A : ZFSet.{u}} (hA : A ∈ V_ κ.ord) (B : A → ZFSet.{u}) (hB : ∀ a : A, B a ∈ V_ κ.ord) :
    (zfPi A B).card < κ := by
  let _ := hκ.isGrothendieckUniverse_vonNeumann_ord
  exact card_lt_of_mem_hereditarilyLt
    (vonNeumann_ord_eq_hereditarilyLt hκ ▸ zfPi_mem_of_isGrothendieckUniverse hA B hB)

/-- Cardinal closure of `zfSigma` inside `V_ κ.ord` for any strongly inaccessible cardinal `κ`. -/
theorem card_zfSigma_lt_of_isInaccessible {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    {A : ZFSet.{u}} (hA : A ∈ V_ κ.ord) (B : A → ZFSet.{u}) (hB : ∀ a : A, B a ∈ V_ κ.ord) :
    (zfSigma A B).card < κ := by
  let _ := hκ.isGrothendieckUniverse_vonNeumann_ord
  exact card_lt_of_mem_hereditarilyLt
    (vonNeumann_ord_eq_hereditarilyLt hκ ▸ zfSigma_mem_of_isGrothendieckUniverse hA B hB)

private lemma max_rank_iSup_add_omega0_lt_ord {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    {A : ZFSet.{u}} (hA : A ∈ V_ κ.ord) (B : A → ZFSet.{u}) (hB : ∀ a : A, B a ∈ V_ κ.ord) :
    max A.rank (⨆ a : A, (B a).rank) + Ordinal.omega0 < κ.ord := by
  have hA_rank : A.rank < κ.ord := mem_vonNeumann.1 hA
  have hA_card : A.card < κ :=
    card_lt_of_mem_hereditarilyLt (vonNeumann_ord_eq_hereditarilyLt hκ ▸ hA)
  have hsup : (⨆ a : A, (B a).rank) < κ.ord := by
    rw [← (equivShrink.{u} A).symm.iSup_comp (g := fun a : A ↦ (B a).rank)]
    refine Ordinal.iSup_lt_of_lt_cof ?_ fun s ↦ mem_vonNeumann.1 (hB _)
    rw [hκ.isRegular.cof_ord]
    exact hA_card
  rw [Cardinal.lt_ord, Ordinal.card_add, Ordinal.card_omega0]
  exact Cardinal.add_lt_of_lt hκ.aleph0_lt.le (Cardinal.lt_ord.1 (max_lt hA_rank hsup))
    hκ.aleph0_lt

/-- Repaired ordinal rank closure of `zfPi` inside `V_ κ.ord` (`lem:set-closure` (A)). -/
theorem rank_zfPi_lt_of_isInaccessible {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    {A : ZFSet.{u}} (hA : A ∈ V_ κ.ord) (B : A → ZFSet.{u}) (hB : ∀ a : A, B a ∈ V_ κ.ord) :
    (zfPi A B).rank < κ.ord :=
  (rank_zfPi_le A B).trans_lt (max_rank_iSup_add_omega0_lt_ord hκ hA B hB)

/-- Repaired ordinal rank closure of `zfSigma` inside `V_ κ.ord` (`lem:set-closure` (A)). -/
theorem rank_zfSigma_lt_of_isInaccessible {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    {A : ZFSet.{u}} (hA : A ∈ V_ κ.ord) (B : A → ZFSet.{u}) (hB : ∀ a : A, B a ∈ V_ κ.ord) :
    (zfSigma A B).rank < κ.ord :=
  (rank_zfSigma_le A B).trans_lt (max_rank_iSup_add_omega0_lt_ord hκ hA B hB)

/-- For `A = V_ (ω + ω)` and `B _ := zfStar`, the supremum of fiber ranks is `1`. -/
theorem iSup_rank_const_zfStar_of_omega0_add_omega0 :
    (⨆ _ : (V_ (Ordinal.omega0.{u} + Ordinal.omega0.{u}) : ZFSet.{u}),
      zfStar.{u}.rank) = 1 := by
  have hne : Nonempty (V_ (Ordinal.omega0.{u} + Ordinal.omega0.{u}) : ZFSet.{u}) :=
    ⟨⟨∅, mem_vonNeumann.2 (by rw [rank_empty]; exact Ordinal.omega0_pos.trans_le le_self_add)⟩⟩
  rw [rank_zfStar, ciSup_const]

/-- For every strongly inaccessible cardinal `κ`, `V_ (ω + ω) ∈ V_ κ.ord`. -/
theorem vonNeumann_omega0_add_omega0_mem_of_isInaccessible {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) : V_ (Ordinal.omega0.{u} + Ordinal.omega0.{u}) ∈ V_ κ.ord := by
  rw [mem_vonNeumann, rank_vonNeumann, Cardinal.lt_ord, Ordinal.card_add, Ordinal.card_omega0,
    Cardinal.aleph0_add_aleph0]
  exact hκ.aleph0_lt

private lemma omega0_mem_vonNeumann_omega0_add_omega0 :
    ZFSet.omega.{u} ∈ V_ (Ordinal.omega0.{u} + Ordinal.omega0.{u}) := by
  rw [mem_vonNeumann, rank_omega]
  exact lt_add_of_pos_right Ordinal.omega0.{u} Ordinal.omega0_pos

/-- Counterexample to omitting `A.rank` from the `zfSigma` rank bound in any inaccessible stage
`V_ κ.ord`. -/
theorem rank_zfSigma_gt_iSup_add_omega0 {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    let A : ZFSet.{u} := V_ (Ordinal.omega0.{u} + Ordinal.omega0.{u})
    let B : A → ZFSet.{u} := fun _ ↦ zfStar.{u}
    A ∈ V_ κ.ord ∧ (∀ a : A, B a ∈ V_ κ.ord) ∧ (⨆ a : A, (B a).rank) = 1 ∧
      (⨆ a : A, (B a).rank) + Ordinal.omega0.{u} < (zfSigma A B).rank := by
  intro A B
  have hB : ∀ a : A, B a ∈ V_ κ.ord := fun _ ↦
    @zfStar_mem_of_isGrothendieckUniverse (V_ κ.ord) hκ.isGrothendieckUniverse_vonNeumann_ord
      ⟨ZFSet.omega, hκ.omega_mem_vonNeumann_ord⟩
  have hsup : (⨆ a : A, (B a).rank) = 1 := iSup_rank_const_zfStar_of_omega0_add_omega0
  refine ⟨vonNeumann_omega0_add_omega0_mem_of_isInaccessible hκ, hB, hsup, ?_⟩
  rw [hsup, Ordinal.one_add_omega0]
  have hpair : ZFSet.pair ZFSet.omega.{u} ∅ ∈ zfSigma A B :=
    pair_mem_zfSigma_iff.2 ⟨omega0_mem_vonNeumann_omega0_add_omega0, mem_zfStar_iff.2 rfl⟩
  have h0 : ZFSet.omega.{u} ∈ ({ZFSet.omega.{u}} : ZFSet.{u}) := mem_singleton.2 rfl
  have h1 : ({ZFSet.omega.{u}} : ZFSet.{u}) ∈ ZFSet.pair ZFSet.omega.{u} ∅ :=
    mem_pair.2 (Or.inl rfl)
  exact rank_omega.symm.trans_lt
    (((rank_lt_of_mem h0).trans (rank_lt_of_mem h1)).trans (rank_lt_of_mem hpair))

/-- Counterexample to omitting `A.rank` from the `zfPi` rank bound in any inaccessible stage
`V_ κ.ord`. -/
theorem rank_zfPi_gt_iSup_add_omega0 {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    let A : ZFSet.{u} := V_ (Ordinal.omega0.{u} + Ordinal.omega0.{u})
    let B : A → ZFSet.{u} := fun _ ↦ zfStar.{u}
    A ∈ V_ κ.ord ∧ (∀ a : A, B a ∈ V_ κ.ord) ∧ (⨆ a : A, (B a).rank) = 1 ∧
      (⨆ a : A, (B a).rank) + Ordinal.omega0.{u} < (zfPi A B).rank := by
  intro A B
  have hB : ∀ a : A, B a ∈ V_ κ.ord := fun _ ↦
    @zfStar_mem_of_isGrothendieckUniverse (V_ κ.ord) hκ.isGrothendieckUniverse_vonNeumann_ord
      ⟨ZFSet.omega, hκ.omega_mem_vonNeumann_ord⟩
  have hsup : (⨆ a : A, (B a).rank) = 1 := iSup_rank_const_zfStar_of_omega0_add_omega0
  refine ⟨vonNeumann_omega0_add_omega0_mem_of_isInaccessible hκ, hB, hsup, ?_⟩
  rw [hsup, Ordinal.one_add_omega0]
  let g : A → ZFSet.{u} := fun _ ↦ ∅
  have hg_mem : zfGraph g ∈ zfPi A B := zfGraph_mem_zfPi_iff.2 fun _ ↦ mem_zfStar_iff.2 rfl
  have hp : ZFSet.pair ZFSet.omega.{u} ∅ ∈ zfGraph g :=
    mem_zfGraph_iff.2 ⟨⟨ZFSet.omega.{u}, omega0_mem_vonNeumann_omega0_add_omega0⟩, rfl⟩
  have h0 : ZFSet.omega.{u} ∈ ({ZFSet.omega.{u}} : ZFSet.{u}) := mem_singleton.2 rfl
  have h1 : ({ZFSet.omega.{u}} : ZFSet.{u}) ∈ ZFSet.pair ZFSet.omega.{u} ∅ :=
    mem_pair.2 (Or.inl rfl)
  exact rank_omega.symm.trans_lt
    ((((rank_lt_of_mem h0).trans (rank_lt_of_mem h1)).trans (rank_lt_of_mem hp)).trans
      (rank_lt_of_mem hg_mem))

/-- Concrete counterexample witness in `ZFSet.{1}` inside `V_ (Cardinal.univ.{0, 1}).ord`:
`A = V_ (ω + ω)` and `B _ = zfStar` violate the unamended rank bound for both `zfSigma` and
`zfPi`. -/
theorem exists_rank_zfSigma_and_zfPi_gt_iSup_add_omega0_univ :
    ∃ (A : ZFSet.{1}) (B : A → ZFSet.{1}),
      A ∈ V_ (Cardinal.univ.{0, 1}).ord ∧ (∀ a : A, B a ∈ V_ (Cardinal.univ.{0, 1}).ord) ∧
      (⨆ a : A, (B a).rank) = 1 ∧
      (⨆ a : A, (B a).rank) + Ordinal.omega0.{1} < (zfSigma A B).rank ∧
      (⨆ a : A, (B a).rank) + Ordinal.omega0.{1} < (zfPi A B).rank := by
  have hsig := rank_zfSigma_gt_iSup_add_omega0 Cardinal.IsInaccessible.univ.{0, 1}
  have hpi := rank_zfPi_gt_iSup_add_omega0 Cardinal.IsInaccessible.univ.{0, 1}
  exact ⟨V_ (Ordinal.omega0.{1} + Ordinal.omega0.{1}), fun _ ↦ zfStar.{1},
    hsig.1, hsig.2.1, hsig.2.2.1, hsig.2.2.2, hpi.2.2.2⟩

end PiAndSigma

/-! ### 2. Identity Types `zfId` and h-Propositions `IsHProp` -/

section IdAndHProp

/-- Unfolding equation for `zfId`. -/
theorem zfId_def (u s t : ZFSet.{u}) :
    zfId u s t = ({∅} : ZFSet.{u}).sep fun _ ↦ s ∈ u ∧ t ∈ u ∧ s = t := rfl

/-- Membership characterization for `zfId`. -/
@[simp, grind =]
theorem mem_zfId_iff {u s t x : ZFSet.{u}} :
    x ∈ zfId u s t ↔ x = ∅ ∧ s ∈ u ∧ t ∈ u ∧ s = t := by rw [zfId_def, mem_sep, mem_singleton]

/-- When `s ∈ u` and `s = t`, `zfId u s t` equals `zfStar`. -/
theorem zfId_eq_zfStar_of_eq {u s t : ZFSet.{u}} (hs : s ∈ u) (hst : s = t) :
    zfId u s t = zfStar.{u} := by subst hst; ext x; simp [hs]

/-- When `s ≠ t`, `zfId u s t` is empty. -/
theorem zfId_eq_empty_of_ne {u s t : ZFSet.{u}} (hst : s ≠ t) : zfId u s t = ∅ := by
  ext x; simp [hst]

/-- Canonical bijection `zfId u s t ≃ PLift (s = t)` whenever `s ∈ u` and `t ∈ u`. -/
def zfIdEquiv {u s t : ZFSet.{u}} (hs : s ∈ u) (ht : t ∈ u) :
    zfId u s t ≃ PLift (s = t) where
  toFun x := ⟨(mem_zfId_iff.1 x.2).2.2.2⟩
  invFun h := ⟨∅, mem_zfId_iff.2 ⟨rfl, hs, ht, h.down⟩⟩
  left_inv x := Subtype.ext (mem_zfId_iff.1 x.2).1.symm
  right_inv h := by cases h; rfl

/-- Forward evaluation of `zfIdEquiv`. -/
@[simp]
theorem zfIdEquiv_apply {u s t : ZFSet.{u}} (hs : s ∈ u) (ht : t ∈ u) (x : zfId u s t) :
    zfIdEquiv hs ht x = ⟨(mem_zfId_iff.1 x.2).2.2.2⟩ := by rfl

/-- Inverse evaluation of `zfIdEquiv` coerced to `ZFSet`. -/
@[simp]
theorem zfIdEquiv_symm_apply {u s t : ZFSet.{u}} (hs : s ∈ u) (ht : t ∈ u) (h : PLift (s = t)) :
    ((zfIdEquiv hs ht).symm h : ZFSet.{u}) = ∅ := by rfl

/-- Every identity set `zfId u s t` has cardinality at most `1`. -/
theorem card_zfId_le_one (u s t : ZFSet.{u}) : (zfId u s t).card ≤ 1 :=
  zfId_def u s t ▸ (card_mono sep_subset).trans_eq card_singleton

/-- Every identity set `zfId u s t` has ordinal rank at most `1`. -/
theorem rank_zfId_le_one (u s t : ZFSet.{u}) : (zfId u s t).rank ≤ 1 :=
  zfId_def u s t ▸ (rank_mono sep_subset).trans_eq
    (by rw [rank_singleton, rank_empty, Order.succ_eq_add_one, zero_add])

/-- Every nonempty Grothendieck universe contains `zfId u s t` for all `u s t : ZFSet.{u}`. -/
theorem zfId_mem_of_isGrothendieckUniverse {U : ZFSet.{u}} [IsGrothendieckUniverse U]
    (hU : U.Nonempty) (u s t : ZFSet.{u}) : zfId u s t ∈ U :=
  zfId_def u s t ▸ IsGrothendieckUniverse.sep_mem _
    (IsGrothendieckUniverse.singleton_mem (IsGrothendieckUniverse.empty_mem_of_nonempty hU))

/-- Unfolding equation for `IsHProp`. -/
theorem isHProp_def (P : ZFSet.{u}) : IsHProp P = ∀ x ∈ P, ∀ y ∈ P, x = y := rfl

/-- Definitional equivalence for `IsHProp`. -/
@[grind =]
theorem isHProp_iff {P : ZFSet.{u}} : IsHProp P ↔ ∀ x ∈ P, ∀ y ∈ P, x = y := Iff.rfl

/-- Every identity set `zfId u s t` is an h-proposition. -/
theorem isHProp_zfId (u s t : ZFSet.{u}) : IsHProp (zfId u s t) := fun _ hx _ hy ↦
  (mem_zfId_iff.1 hx).1.trans (mem_zfId_iff.1 hy).1.symm

/-- `IsHProp P` holds if and only if `P` is a `Subsingleton` as a type. -/
theorem isHProp_iff_subsingleton {P : ZFSet.{u}} : IsHProp P ↔ Subsingleton P := by
  rw [isHProp_iff, subsingleton_iff]
  exact ⟨fun h x y ↦ Subtype.ext (h x.1 x.2 y.1 y.2),
    fun h x hx y hy ↦ congrArg Subtype.val (h ⟨x, hx⟩ ⟨y, hy⟩)⟩

/-- `IsHProp P` holds if and only if any two elements of `P` have an inhabited `zfId P x y`. -/
theorem isHProp_iff_zfId {P : ZFSet.{u}} :
    IsHProp P ↔ ∀ x ∈ P, ∀ y ∈ P, (zfId P x y).Nonempty := by
  rw [isHProp_iff]
  exact ⟨fun h x hx y hy ↦ ⟨∅, mem_zfId_iff.2 ⟨rfl, hx, hy, h x hx y hy⟩⟩,
    fun h x hx y hy ↦ let ⟨_, hw⟩ := h x hx y hy; (mem_zfId_iff.1 hw).2.2.2⟩

end IdAndHProp

/-! ### 3. Well-Founded Trees `zfW` -/

section WTypes

/-- Unfolding equation for `zfWStep`. -/
theorem zfWStep_def (A : ZFSet.{u}) (B : A → ZFSet.{u}) (X : ZFSet.{u}) :
    zfWStep A B X = ⋃ a : A, ZFSet.prod {a.1} (ZFSet.funs (B a) X) := rfl

/-- Membership characterization for `zfWStep`. -/
@[simp, grind =]
theorem mem_zfWStep_iff {A : ZFSet.{u}} {B : A → ZFSet.{u}} {X z : ZFSet.{u}} :
    z ∈ zfWStep A B X ↔ ∃ a : A, ∃ f ∈ ZFSet.funs (B a) X, z = ZFSet.pair a.1 f := by
  rw [zfWStep_def, mem_iUnion]; simp only [mem_prod, mem_singleton, exists_eq_left]

private lemma funs_mono_right {C X Y : ZFSet.{u}} (h : X ⊆ Y) :
    ZFSet.funs C X ⊆ ZFSet.funs C Y := fun _ hf ↦ by
  rw [mem_funs] at hf ⊢
  refine ⟨fun p hp ↦ ?_, hf.2⟩
  obtain ⟨c, hc, x, hx, rfl⟩ := mem_prod.1 (hf.1 hp)
  exact pair_mem_prod.2 ⟨hc, h hx⟩

/-- Monotonicity of `zfWStep` in its set argument. -/
@[gcongr]
theorem zfWStep_mono {A : ZFSet.{u}} {B : A → ZFSet.{u}} {X Y : ZFSet.{u}} (h : X ⊆ Y) :
    zfWStep A B X ⊆ zfWStep A B Y := fun _ hz ↦ by
  obtain ⟨a, f, hf, rfl⟩ := mem_zfWStep_iff.1 hz
  exact mem_zfWStep_iff.2 ⟨a, f, funs_mono_right h hf, rfl⟩

/-- Membership characterization for `zfWStage`. -/
@[simp, grind =]
theorem mem_zfWStage_iff {A : ZFSet.{u}} {B : A → ZFSet.{u}} {α : Ordinal.{u}} {x : ZFSet.{u}} :
    x ∈ zfWStage A B α ↔ ∃ β < α, x ∈ zfWStep A B (zfWStage A B β) := by
  rw [zfWStage_def, mem_iUnion]
  exact ⟨fun ⟨⟨β, hβ⟩, hx⟩ ↦ ⟨β, hβ, hx⟩, fun ⟨β, hβ, hx⟩ ↦ ⟨⟨β, hβ⟩, hx⟩⟩

/-- Monotonicity of `zfWStage` with respect to the ordinal stage `α`. -/
@[gcongr]
theorem zfWStage_mono {A : ZFSet.{u}} {B : A → ZFSet.{u}} {α₁ α₂ : Ordinal.{u}}
    (h : α₁ ≤ α₂) : zfWStage A B α₁ ⊆ zfWStage A B α₂ := fun _ hx ↦ by
  obtain ⟨β, hβ, hxβ⟩ := mem_zfWStage_iff.1 hx
  exact mem_zfWStage_iff.2 ⟨β, hβ.trans_le h, hxβ⟩

/-- Successor stage identity `zfWStage A B (α + 1) = zfWStep A B (zfWStage A B α)`. -/
theorem zfWStage_add_one (A : ZFSet.{u}) (B : A → ZFSet.{u}) (α : Ordinal.{u}) :
    zfWStage A B (α + 1) = zfWStep A B (zfWStage A B α) := by
  ext x; rw [mem_zfWStage_iff]
  exact ⟨fun ⟨_, hβ, hx⟩ ↦ zfWStep_mono (zfWStage_mono (Order.lt_add_one_iff.1 hβ)) hx,
    fun hx ↦ ⟨α, Order.lt_add_one_iff.2 le_rfl, hx⟩⟩

/-- Unfolding equation for `zfWClosureOrd`. -/
theorem zfWClosureOrd_def (A : ZFSet.{u}) (B : A → ZFSet.{u}) :
    zfWClosureOrd A B = (Order.succ ((⨆ a : A, (B a).card) ⊔ Cardinal.aleph0)).ord := rfl

/-- Unfolding equation for `zfW`. -/
theorem zfW_def (A : ZFSet.{u}) (B : A → ZFSet.{u}) :
    zfW A B = zfWStage A B (zfWClosureOrd A B) := rfl

/-- Fixed-point equation `zfW A B = zfWStep A B (zfW A B)`. -/
theorem zfW_eq_zfWStep (A : ZFSet.{u}) (B : A → ZFSet.{u}) :
    zfW A B = zfWStep A B (zfW A B) := by
  let μ : Cardinal.{u} := (⨆ a : A, (B a).card) ⊔ Cardinal.aleph0
  let κ : Cardinal.{u} := Order.succ μ
  let θ : Ordinal.{u} := zfWClosureOrd A B
  have hθ_eq : θ = κ.ord := zfWClosureOrd_def A B
  have hκ_reg : κ.IsRegular := Cardinal.isRegular_succ le_sup_right
  have hθ_lim : Order.IsSuccLimit θ := hθ_eq ▸ Cardinal.isSuccLimit_ord hκ_reg.aleph0_le
  have hθ_cof : θ.cof = κ := hθ_eq ▸ hκ_reg.cof_ord
  refine subset_antisymm ?_ ?_
  · intro z hz
    obtain ⟨β, hβ, hzβ⟩ := mem_zfWStage_iff.1 hz
    exact zfWStep_mono (zfWStage_mono hβ.le) hzβ
  · intro z hz
    obtain ⟨a, f, hf, rfl⟩ := mem_zfWStep_iff.1 hz
    have hfa := mem_funs.1 hf
    have hchoice : ∀ b : B a, ∃ β < θ, zfApply f b.1 ∈ zfWStep A B (zfWStage A B β) := by
      intro b
      obtain ⟨w, hw, _⟩ := hfa.2 b.1 b.2
      exact mem_zfWStage_iff.1 ((pair_mem_prod.1 (hfa.1 (pair_zfApply_mem_of_exists ⟨w, hw⟩))).2)
    choose β hβ_lt hβ_mem using hchoice
    let γ : Ordinal.{u} := ⨆ s : Shrink.{u} (B a), β ((equivShrink.{u} (B a)).symm s)
    have hBa_lt : (B a).card < θ.cof := by
      rw [hθ_cof]
      exact ((le_ciSup Cardinal.bddAbove_of_small a).trans le_sup_left).trans_lt (Order.lt_succ μ)
    have hγ1_lt : γ + 1 < θ := hθ_lim.add_one_lt (Ordinal.iSup_lt_of_lt_cof hBa_lt fun s ↦ hβ_lt _)
    have hf_sub : f ∈ ZFSet.funs (B a) (zfWStage A B (γ + 1)) := by
      rw [mem_funs]
      refine ⟨fun p hp ↦ ?_, hfa.2⟩
      obtain ⟨b0, hb0, w, _, rfl⟩ := mem_prod.1 (hfa.1 hp)
      let b : B a := ⟨b0, hb0⟩
      obtain ⟨w₀, hw₀, huniq⟩ := hfa.2 b0 hb0
      have hweq : w = zfApply f b0 := (huniq w hp).trans (zfApply_eq_of_unique hw₀ huniq).symm
      have hβ_le : β b ≤ γ := by
        calc β b = β ((equivShrink.{u} (B a)).symm (equivShrink.{u} (B a) b)) := by
              rw [Equiv.symm_apply_apply]
          _ ≤ γ := Ordinal.le_iSup
              (fun s : Shrink.{u} (B a) ↦ β ((equivShrink.{u} (B a)).symm s)) _
      have hmem_γ1 : zfApply f b0 ∈ zfWStage A B (γ + 1) := by
        rw [zfWStage_add_one]
        exact zfWStep_mono (zfWStage_mono hβ_le) (hβ_mem b)
      exact pair_mem_prod.2 ⟨hb0, hweq ▸ hmem_γ1⟩
    rw [zfW_def]
    exact mem_zfWStage_iff.2 ⟨γ + 1, hγ1_lt, mem_zfWStep_iff.2 ⟨a, f, hf_sub, rfl⟩⟩

/-- Membership characterization for `zfW`. -/
theorem mem_zfW_iff {A : ZFSet.{u}} {B : A → ZFSet.{u}} {z : ZFSet.{u}} :
    z ∈ zfW A B ↔ ∃ a : A, ∃ f ∈ ZFSet.funs (B a) (zfW A B), z = ZFSet.pair a.1 f := by
  rw [← mem_zfWStep_iff, ← zfW_eq_zfWStep]

/-- Every stage `zfWStage A B α` is contained in `zfW A B`. -/
theorem zfWStage_subset_zfW (A : ZFSet.{u}) (B : A → ZFSet.{u}) (α : Ordinal.{u}) :
    zfWStage A B α ⊆ zfW A B := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro z hz
    obtain ⟨β, hβ, hzβ⟩ := mem_zfWStage_iff.1 hz
    rw [zfW_eq_zfWStep]
    exact zfWStep_mono (ih β hβ) hzβ

/-- Stabilization of `zfWStage`: for every `α ≥ zfWClosureOrd A B`, `zfWStage A B α = zfW A B`. -/
theorem zfWStage_eq_zfW_of_le {A : ZFSet.{u}} {B : A → ZFSet.{u}} {α : Ordinal.{u}}
    (hα : zfWClosureOrd A B ≤ α) : zfWStage A B α = zfW A B :=
  subset_antisymm (zfWStage_subset_zfW A B α) (zfWStage_mono hα)

private lemma zfW_sigma_ext {A : ZFSet.{u}} {B : A → ZFSet.{u}}
    {p q : Σ a : A, (B a → zfW A B)} (h1 : p.1 = q.1)
    (h2 : zfGraph (fun b ↦ (p.2 b).1) = zfGraph (fun b ↦ (q.2 b).1)) : p = q := by
  rcases p with ⟨a₁, g₁⟩; rcases q with ⟨a₂, g₂⟩
  dsimp only at h1 h2; subst h1
  refine congrArg (Sigma.mk a₁) (funext fun b ↦ Subtype.ext ?_)
  calc (g₁ b).1 = zfApply (zfGraph fun x ↦ (g₁ x).1) b.1 :=
        (zfApply_zfGraph (fun x ↦ (g₁ x).1) b).symm
    _ = zfApply (zfGraph fun x ↦ (g₂ x).1) b.1 := by rw [h2]
    _ = (g₂ b).1 := zfApply_zfGraph (fun x ↦ (g₂ x).1) b

/-- Auxiliary identity for the left inverse of `zfWEquiv`. -/
theorem pair_zfWToFun_aux {A : ZFSet.{u}} {B : A → ZFSet.{u}} (x : zfW A B) :
    let h := mem_zfW_iff.1 x.2
    ZFSet.pair h.choose.1 (zfGraph fun b ↦
      (((zfFuncEquiv (B h.choose) (zfW A B)).symm
        ⟨h.choose_spec.choose, h.choose_spec.choose_spec.1⟩) b).1) = x.1 := by
  let h := mem_zfW_iff.1 x.2
  have hr := congrArg Subtype.val ((zfFuncEquiv (B h.choose) (zfW A B)).apply_symm_apply
    ⟨h.choose_spec.choose, h.choose_spec.choose_spec.1⟩)
  rw [zfFuncEquiv_apply] at hr
  change ZFSet.pair h.choose.1 (zfGraph fun b ↦ ((zfFuncEquiv (B h.choose) (zfW A B)).symm
    ⟨h.choose_spec.choose, h.choose_spec.choose_spec.1⟩ b).1) = x.1
  rw [hr, ← h.choose_spec.choose_spec.2]

/-- Canonical bijection `zfW A B ≃ Σ a : A, (B a → zfW A B)`. -/
noncomputable def zfWEquiv (A : ZFSet.{u}) (B : A → ZFSet.{u}) :
    zfW A B ≃ Σ a : A, (B a → zfW A B) where
  toFun x :=
    let h := mem_zfW_iff.1 x.2
    ⟨h.choose, (zfFuncEquiv (B h.choose) (zfW A B)).symm
      ⟨h.choose_spec.choose, h.choose_spec.choose_spec.1⟩⟩
  invFun p := ⟨ZFSet.pair p.1.1 (zfGraph fun b ↦ (p.2 b).1),
    mem_zfW_iff.2 ⟨p.1, zfGraph fun b ↦ (p.2 b).1,
      mem_funs.2 ((zfGraph_isFunc _).2 fun b ↦ (p.2 b).2), rfl⟩⟩
  left_inv x := Subtype.ext (pair_zfWToFun_aux x)
  right_inv p := by
    let y : zfW A B := ⟨ZFSet.pair p.1.1 (zfGraph fun b ↦ (p.2 b).1),
      mem_zfW_iff.2 ⟨p.1, zfGraph fun b ↦ (p.2 b).1,
        mem_funs.2 ((zfGraph_isFunc _).2 fun b ↦ (p.2 b).2), rfl⟩⟩
    obtain ⟨h1, h2⟩ := pair_inj.1 (pair_zfWToFun_aux y)
    exact zfW_sigma_ext (Subtype.ext h1) h2

/-- Inverse evaluation of `zfWEquiv` as a labeled branching pair. -/
@[simp]
theorem zfWEquiv_symm_apply (A : ZFSet.{u}) (B : A → ZFSet.{u})
    (p : Σ a : A, (B a → zfW A B)) :
    ((zfWEquiv A B).symm p : ZFSet.{u}) = ZFSet.pair p.1.1 (zfGraph fun b ↦ (p.2 b).1) := by rfl

/-- Forward evaluation of `zfWEquiv` on a labeled branching pair. -/
@[simp]
theorem zfWEquiv_apply (A : ZFSet.{u}) (B : A → ZFSet.{u}) (a : A) (f : B a → zfW A B)
    {h : ZFSet.pair a.1 (zfGraph fun b ↦ (f b).1) ∈ zfW A B} :
    zfWEquiv A B ⟨ZFSet.pair a.1 (zfGraph fun b ↦ (f b).1), h⟩ = ⟨a, f⟩ :=
  ((zfWEquiv A B).eq_symm_apply).1 (Subtype.ext (zfWEquiv_symm_apply A B ⟨a, f⟩).symm)

/-- Recovering `x.1` from `zfWEquiv A B x`. -/
theorem pair_zfWEquiv_apply (A : ZFSet.{u}) (B : A → ZFSet.{u}) (x : zfW A B) :
    ZFSet.pair (zfWEquiv A B x).1.1 (zfGraph fun b ↦ ((zfWEquiv A B x).2 b).1) = x.1 := by
  rw [← zfWEquiv_symm_apply, Equiv.symm_apply_apply]

/-- Every Grothendieck universe containing `ZFSet.omega`, `A`, and all fibers `B a` contains
`zfW A B`. -/
theorem zfW_mem_of_isGrothendieckUniverse {U : ZFSet.{u}} [IsGrothendieckUniverse U]
    (hω : ZFSet.omega.{u} ∈ U) {A : ZFSet.{u}} (hA : A ∈ U) (B : A → ZFSet.{u})
    (hB : ∀ a : A, B a ∈ U) : zfW A B ∈ U := by
  have hstep : ∀ X ∈ U, zfWStep A B X ∈ U := fun X hX ↦ zfWStep_def A B X ▸
    IsGrothendieckUniverse.iUnion_subtype_mem hA _ fun a ↦
      IsGrothendieckUniverse.prod_mem (IsGrothendieckUniverse.singleton_mem
        (IsGrothendieckUniverse.isTransitive.mem_trans a.2 hA))
        (IsGrothendieckUniverse.funs_mem (hB a) hX)
  have hstage : ∀ α : Ordinal.{u}, α < U.rank → zfWStage A B α ∈ U := fun α ↦ by
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro hα
      have hα_mem : α.toZFSet ∈ U := by
        rw [IsGrothendieckUniverse.eq_vonNeumann_rank (U := U), mem_vonNeumann,
          Ordinal.rank_toZFSet]
        exact hα
      have h_eq : zfWStage A B α = ⋃ x : α.toZFSet, zfWStep A B (zfWStage A B x.1.rank) := by
        ext z; rw [mem_zfWStage_iff, mem_iUnion]
        exact ⟨fun ⟨β, hβ, hz⟩ ↦ ⟨⟨β.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.2 hβ⟩,
            by rwa [Ordinal.rank_toZFSet]⟩,
          fun ⟨⟨x, hx⟩, hz⟩ ↦
            let ⟨β, hβ, hbx⟩ := Ordinal.mem_toZFSet_iff.1 hx
            have hxr : (⟨x, hx⟩ : α.toZFSet).1.rank = β := by
              change x.rank = β
              rw [← hbx, Ordinal.rank_toZFSet]
            ⟨β, hβ, hxr ▸ hz⟩⟩
      rw [h_eq]
      refine IsGrothendieckUniverse.iUnion_subtype_mem hα_mem _ fun x ↦ ?_
      obtain ⟨β, hβ, hx_eq⟩ := Ordinal.mem_toZFSet_iff.1 x.2
      have hrank : x.1.rank < α := by rw [← hx_eq, Ordinal.rank_toZFSet]; exact hβ
      exact hstep _ (ih x.1.rank hrank (hrank.trans hα))
  have hκ : U.card.IsInaccessible := IsGrothendieckUniverse.isInaccessible_card_of_omega_mem hω
  have hU_eq : U = V_ U.card.ord := IsGrothendieckUniverse.eq_vonNeumann_ord_card_of_omega_mem hω
  have hU_rank : U.rank = U.card.ord := by conv_lhs => rw [hU_eq]; rw [rank_vonNeumann]
  have hU_H : U = H_ U.card :=
    IsGrothendieckUniverse.eq_hereditarilyLt_card_of_nonempty ⟨ZFSet.omega, hω⟩
  have hsup_lt : (⨆ a : A, (B a).card) < U.card := by
    rw [← (equivShrink.{u} A).symm.iSup_comp (g := fun a : A ↦ (B a).card)]
    refine Cardinal.iSup_lt_of_lt_cof_ord ?_ fun s ↦ card_lt_of_mem_hereditarilyLt (hU_H ▸ hB _)
    rw [hκ.isRegular.cof_ord]
    exact card_lt_of_mem_hereditarilyLt (hU_H ▸ hA)
  have hsucc_lt : Order.succ ((⨆ a : A, (B a).card) ⊔ Cardinal.aleph0) < U.card :=
    (Order.succ_le_of_lt (Cardinal.cantor _)).trans_lt
      (hκ.isStrongPrelimit (sup_lt_iff.2 ⟨hsup_lt, hκ.aleph0_lt⟩))
  rw [zfW_def]
  exact hstage _ (by rw [zfWClosureOrd_def, hU_rank, Cardinal.ord_lt_ord]; exact hsucc_lt)

/-- Initial-algebra structural induction on `zfW A B` proved by transfinite induction over the
cumulative stages `zfWStage A B α`. -/
theorem zfW_ind {A : ZFSet.{u}} {B : A → ZFSet.{u}} {P : zfW A B → Prop}
    (ih : ∀ (a : A) (f : B a → zfW A B), (∀ b : B a, P (f b)) →
      P ((zfWEquiv A B).symm ⟨a, f⟩)) (x : zfW A B) : P x := by
  have hstage : ∀ (α : Ordinal.{u}) (z : ZFSet.{u}) (hz : z ∈ zfWStage A B α),
      P ⟨z, zfWStage_subset_zfW A B α hz⟩ := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ind_α =>
      intro z hz
      obtain ⟨β, hβ, hzβ⟩ := mem_zfWStage_iff.1 hz
      obtain ⟨a, g, hg, rfl⟩ := mem_zfWStep_iff.1 hzβ
      let g' := (zfFuncEquiv (B a) (zfWStage A B β)).symm ⟨g, hg⟩
      let f : B a → zfW A B := fun b ↦ ⟨(g' b).1, zfWStage_subset_zfW A B β (g' b).2⟩
      have hgraph : zfGraph (fun b ↦ (f b).1) = g := by
        simp only [f, g', zfFuncEquiv_symm_apply]
        exact zfGraph_zfApply_eq (mem_funs.1 hg)
      have heq : (zfWEquiv A B).symm ⟨a, f⟩ =
          ⟨ZFSet.pair a.1 g, zfWStage_subset_zfW A B α hz⟩ :=
        Subtype.ext (by rw [zfWEquiv_symm_apply, hgraph])
      exact heq ▸ ih a f fun b ↦ ind_α β hβ (g' b).1 (g' b).2
  exact hstage (zfWClosureOrd A B) x.1 x.2

/-- Strict rank decrease from a tree node in `zfW A B` to each child subtree. -/
theorem rank_zfW_sub_lt {A : ZFSet.{u}} {B : A → ZFSet.{u}}
    (x : zfW A B) (b : B (zfWEquiv A B x).1) :
    ((zfWEquiv A B x).2 b).1.rank < x.1.rank := by
  let p := zfWEquiv A B x
  have h1 : (p.2 b).1.rank < (ZFSet.pair b.1 (p.2 b).1).rank :=
    (rank_lt_of_mem (mem_pair.2 (Or.inr rfl))).trans (rank_lt_of_mem (mem_pair.2 (Or.inr rfl)))
  have h2 : (ZFSet.pair b.1 (p.2 b).1).rank < (zfGraph fun b' ↦ (p.2 b').1).rank :=
    rank_lt_of_mem (mem_zfGraph_iff.2 ⟨b, rfl⟩)
  have h3 : (zfGraph fun b' ↦ (p.2 b').1).rank < x.1.rank := by
    rw [← pair_zfWEquiv_apply A B x]
    exact (rank_lt_of_mem (mem_pair.2 (Or.inr rfl))).trans
      (rank_lt_of_mem (mem_pair.2 (Or.inr rfl)))
  exact (h1.trans h2).trans h3

/-- Well-founded unfolding map `zfW A B → WType (fun a : A ↦ B a)`. -/
noncomputable def zfWToWType {A : ZFSet.{u}} {B : A → ZFSet.{u}} :
    zfW A B → WType (fun a : A ↦ B a) :=
  WellFounded.fix (InvImage.wf (fun x : zfW A B ↦ x.1.rank) wellFounded_lt) fun x rec ↦
    let p := zfWEquiv A B x
    WType.mk p.1 fun b ↦ rec (p.2 b) (rank_zfW_sub_lt x b)

/-- Inductive embedding `WType (fun a : A ↦ B a) → zfW A B`. -/
noncomputable def wTypeToZFW {A : ZFSet.{u}} {B : A → ZFSet.{u}} :
    WType (fun a : A ↦ B a) → zfW A B
  | .mk a f => (zfWEquiv A B).symm ⟨a, fun b ↦ wTypeToZFW (f b)⟩

private theorem zfWToWType_symm {A : ZFSet.{u}} {B : A → ZFSet.{u}}
    (a : A) (f : B a → zfW A B) :
    zfWToWType ((zfWEquiv A B).symm ⟨a, f⟩) = WType.mk a fun b ↦ zfWToWType (f b) := by
  rw [zfWToWType, WellFounded.fix_eq]
  dsimp only
  generalize_proofs hlt
  have heq : zfWEquiv A B ((zfWEquiv A B).symm ⟨a, f⟩) = ⟨a, f⟩ :=
    (zfWEquiv A B).apply_symm_apply ⟨a, f⟩
  rcases hq : zfWEquiv A B ((zfWEquiv A B).symm ⟨a, f⟩) with ⟨a', f'⟩
  rw [hq] at heq
  obtain ⟨rfl, hf⟩ := Sigma.mk.inj heq
  cases eq_of_heq hf
  rfl

/-- Canonical bijection `zfW A B ≃ WType (fun a : A ↦ B a)` identifying `zfW A B` with the
initial algebra of the polynomial functor `X ↦ Σ a : A, (B a → X)`. -/
noncomputable def zfWEquivWType (A : ZFSet.{u}) (B : A → ZFSet.{u}) :
    zfW A B ≃ WType (fun a : A ↦ B a) where
  toFun := zfWToWType
  invFun := wTypeToZFW
  left_inv x := by
    induction x using zfW_ind with
    | ih a f ih =>
      rw [zfWToWType_symm, wTypeToZFW]
      simp only [ih]
  right_inv w := by
    induction w with
    | mk a f ih =>
      simp only [wTypeToZFW, zfWToWType_symm, ih]

/-- Inverse evaluation of `zfWEquivWType` on a `WType.mk` tree constructor. -/
@[simp]
theorem zfWEquivWType_symm_mk (A : ZFSet.{u}) (B : A → ZFSet.{u})
    (a : A) (f : B a → WType (fun a : A ↦ B a)) :
    (zfWEquivWType A B).symm (WType.mk a f) =
      (zfWEquiv A B).symm ⟨a, fun b ↦ (zfWEquivWType A B).symm (f b)⟩ := by rfl

end WTypes

end Papers.arxiv_2506_21653

end
