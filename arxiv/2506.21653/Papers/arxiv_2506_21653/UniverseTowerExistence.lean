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
public import Papers.arxiv_2506_21653.IRUniverseAndClosure
public import Papers.arxiv_2506_21653.ZFSetCategory
public import Papers.arxiv_2506_21653.UniverseSubcategories
public import Papers.arxiv_2506_21653.IRCategoriesAndCumulativity
public import Papers.arxiv_2506_21653.PropositionalResizing

/-!
# Existence Theorem for Cumulative Universe Towers and Benchmarks (`arXiv:2506.21653`)

Set-model closure (`lem:set-closure`), the main Existence Theorem for Cumulative Universe Towers
(`thm:universe-tower-existence`), its unconditional ZFC propositional-resizing companion, and
unconditional non-vacuity benchmarks in `ZFSet.{1}` and `ZFSet.{2}` using `Cardinal.univ`.
-/

public section

universe u

namespace Papers.arxiv_2506_21653

open ZFSet CategoryTheory Limits

/-! ### 1. Set-closure lemma and Existence Theorem (`lem:set-closure`,
`thm:universe-tower-existence`) -/

section ExistenceTheorem

/-- Closure of `V_{κ.ord}` under basic type formers, pullbacks, pushouts, and finite (co)limits
for any strongly inaccessible cardinal `κ` (`lem:set-closure` (A)–(C)). -/
theorem set_closure_vonNeumann_ord {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    (∀ (A : ZFSet.{u}) (_ : A ∈ V_ κ.ord) (B : A → ZFSet.{u}),
        (∀ a : A, B a ∈ V_ κ.ord) →
          zfPi A B ∈ V_ κ.ord ∧ zfSigma A B ∈ V_ κ.ord ∧
            (zfPi A B).rank < κ.ord ∧ (zfSigma A B).rank < κ.ord) ∧
      (∀ (u : ZFSet.{u}), u ∈ V_ κ.ord → ∀ s ∈ u, ∀ t ∈ u, zfId u s t ∈ V_ κ.ord) ∧
      (∀ (A B : ZFSet.{u}), A ∈ V_ κ.ord → B ∈ V_ κ.ord → ∀ (f g : A → B),
        ZFSet.prod A B ∈ V_ κ.ord ∧ zfEqualizer A B f g ∈ V_ κ.ord ∧
          zfGraph (fun a ↦ (f a).1) ∈ V_ κ.ord) ∧
      (∀ (A B C : ZFSet.{u}), A ∈ V_ κ.ord → B ∈ V_ κ.ord → C ∈ V_ κ.ord →
        ∀ (f : A → C) (g : B → C), zfPullback A B C f g ∈ V_ κ.ord) ∧
      (∀ (A B : ZFSet.{u}), A ∈ V_ κ.ord → B ∈ V_ κ.ord → zfCoprod A B ∈ V_ κ.ord) ∧
      (∀ (R S : ZFSet.{u}), R ∈ V_ κ.ord → S ∈ V_ κ.ord → ∀ (p q : R → S),
        zfCoequalizer R S p q ∈ V_ κ.ord) ∧
      (∀ (R A B : ZFSet.{u}), R ∈ V_ κ.ord → A ∈ V_ κ.ord → B ∈ V_ κ.ord →
        ∀ (f : R → A) (g : R → B), zfPushout R A B f g ∈ V_ κ.ord) ∧
      HasFiniteLimits (UniverseSetCat (V_ κ.ord)) ∧
      HasFiniteColimits (UniverseSetCat (V_ κ.ord)) := by
  have : IsGrothendieckUniverse (V_ κ.ord) := hκ.isGrothendieckUniverse_vonNeumann_ord
  have hne : (V_ κ.ord).Nonempty := ⟨ZFSet.omega, hκ.omega_mem_vonNeumann_ord⟩
  refine ⟨fun A hA B hB ↦
      ⟨zfPi_mem_of_isGrothendieckUniverse hA B hB,
        zfSigma_mem_of_isGrothendieckUniverse hA B hB,
        rank_zfPi_lt_of_isInaccessible hκ hA B hB,
        rank_zfSigma_lt_of_isInaccessible hκ hA B hB⟩,
    fun u _ s _ t _ ↦ zfId_mem_of_isGrothendieckUniverse hne u s t,
    fun A B hA hB f g ↦
      ⟨zfProd_mem_of_isGrothendieckUniverse hA hB,
        zfEqualizer_mem_of_isGrothendieckUniverse hA f g,
        zfGraph_mem_of_isGrothendieckUniverse hA _ fun a ↦
          IsGrothendieckUniverse.isTransitive.mem_trans (f a).2 hB⟩,
    fun A B _ hA hB _ f g ↦ zfPullback_mem_of_isGrothendieckUniverse hA hB f g,
    fun A B hA hB ↦ zfCoprod_mem_of_isGrothendieckUniverse hA hB,
    fun R S _ hS p q ↦ zfCoequalizer_mem_of_isGrothendieckUniverse hS p q,
    fun R A B _ hA hB f g ↦ zfPushout_mem_of_isGrothendieckUniverse hA hB f g,
    hasFiniteLimits_universeSetCat hne,
    hasFiniteColimits_universeSetCat hne⟩

/-- **Existence Theorem for Cumulative Universe Towers** (`thm:universe-tower-existence`):
for any strictly increasing sequence `κ : ℕ → Cardinal.{u}` of strongly inaccessible cardinals,
(1) the tower `(universeTowerAt κ i)_{i : ℕ}` is cumulative (`IsCumulative κ hκ_mono`);
(2) every level `i` satisfies set-model adequacy (`IsIRUniverse`), IR `Π`/`Σ`/`Id` rank and code
closure with decoding correctness, `lem:set-closure` (A)–(C) (including pullbacks and pushouts),
and finite completeness/cocompleteness for both `UniverseSetCat (universeTowerAt κ i)` and
`IRSetCat`;
(3) for every `i : ℕ` and propositional resizing witness `hres : PropResizingAt κ i`, both the
resizing adjunction `propResFunctor hres ⊣ propInclusion hκ_mono i` and its canonical normalized
left adjoint fixing level-`0` propositions exist. -/
theorem universe_tower_existence (κ : ℕ → Cardinal.{u}) (hκ_mono : StrictMono κ)
    (hκ_inacc : ∀ j, (κ j).IsInaccessible) :
    IsCumulative κ hκ_mono ∧
      (∀ i : ℕ,
        IsIRUniverse (universeTowerAt κ i) (universeTowerAt κ i : Set ZFSet.{u}) _root_.id ∧
        (∀ {hasId hasZeroQuot : Bool} {u : IRCode.{u} hasId hasZeroQuot}
            {B : u.el → IRCode.{u} hasId hasZeroQuot},
          u ∈ irUniverse hasId hasZeroQuot (κ i) →
          (∀ a, B a ∈ irUniverse hasId hasZeroQuot (κ i)) →
          IRCode.pi u B ∈ irUniverse hasId hasZeroQuot (κ i) ∧
            IRCode.sigma u B ∈ irUniverse hasId hasZeroQuot (κ i) ∧
            (IRCode.pi u B).rank < (κ i).ord ∧
            (IRCode.sigma u B).rank < (κ i).ord ∧
            (IRCode.pi u B).el = zfPi u.el (fun a ↦ (B a).el) ∧
            (IRCode.sigma u B).el = zfSigma u.el (fun a ↦ (B a).el)) ∧
        (∀ {hasZeroQuot : Bool} {u : IRCode.{u} true hasZeroQuot} {s t : ZFSet.{u}}
            (hs : s ∈ u.el) (ht : t ∈ u.el),
          u ∈ irUniverse true hasZeroQuot (κ i) →
          IRCode.id rfl u hs ht ∈ irUniverse true hasZeroQuot (κ i) ∧
            (IRCode.id rfl u hs ht).el = zfId u.el s t) ∧
        (∀ (A : ZFSet.{u}), A ∈ universeTowerAt κ i → ∀ B : A → ZFSet.{u},
          (∀ a : A, B a ∈ universeTowerAt κ i) →
          zfPi A B ∈ universeTowerAt κ i ∧ zfSigma A B ∈ universeTowerAt κ i ∧
            (zfPi A B).rank < (κ i).ord ∧ (zfSigma A B).rank < (κ i).ord) ∧
        (∀ (u : ZFSet.{u}), u ∈ universeTowerAt κ i → ∀ s ∈ u, ∀ t ∈ u,
          zfId u s t ∈ universeTowerAt κ i) ∧
        (∀ (A B : ZFSet.{u}), A ∈ universeTowerAt κ i → B ∈ universeTowerAt κ i →
          ∀ (f g : A → B),
          ZFSet.prod A B ∈ universeTowerAt κ i ∧
            zfEqualizer A B f g ∈ universeTowerAt κ i ∧
            zfGraph (fun a ↦ (f a).1) ∈ universeTowerAt κ i ∧
            zfCoprod A B ∈ universeTowerAt κ i) ∧
        (∀ (A B C : ZFSet.{u}), A ∈ universeTowerAt κ i → B ∈ universeTowerAt κ i →
          C ∈ universeTowerAt κ i → ∀ (f : A → C) (g : B → C),
          zfPullback A B C f g ∈ universeTowerAt κ i) ∧
        (∀ (R S : ZFSet.{u}), R ∈ universeTowerAt κ i → S ∈ universeTowerAt κ i →
          ∀ (p q : R → S), zfCoequalizer R S p q ∈ universeTowerAt κ i) ∧
        (∀ (R A B : ZFSet.{u}), R ∈ universeTowerAt κ i → A ∈ universeTowerAt κ i →
          B ∈ universeTowerAt κ i → ∀ (f : R → A) (g : R → B),
          zfPushout R A B f g ∈ universeTowerAt κ i) ∧
        HasFiniteLimits (UniverseSetCat (universeTowerAt κ i)) ∧
        HasFiniteColimits (UniverseSetCat (universeTowerAt κ i)) ∧
        HasFiniteLimits (IRSetCat true false (κ i)) ∧
        HasFiniteColimits (IRSetCat true true (κ i))) ∧
      (∀ {i : ℕ} (hres : PropResizingAt κ i),
        Nonempty (propResFunctor hres ⊣ propInclusion hκ_mono i) ∧
          Nonempty (propResChoiceFunctor (normalizedPropResAt hκ_mono hres) ⊣
            propInclusion hκ_mono i)) := by
  refine ⟨isCumulative_universeTower κ hκ_mono hκ_inacc, fun i ↦ ?_,
    fun hres ↦ ⟨⟨propResAdjunction hκ_mono hres⟩,
      ⟨propResChoiceAdjunction hκ_mono (normalizedPropResAt hκ_mono hres)⟩⟩⟩
  have hκi := hκ_inacc i
  obtain ⟨hpi_sig, hid, hfin_lim_sets, hpb, hcoprod, hcoeq, hpo, hlimU, hcolimU⟩ :=
    set_closure_vonNeumann_ord hκi
  refine ⟨isIRUniverse_vonNeumann hκi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlimU, hcolimU,
    hasFiniteLimits_irSetCat hκi, hasFiniteColimits_irSetCat hκi⟩
  · intro hasId hasZeroQuot u B hu hB
    exact ⟨pi_mem_irUniverse hκi hu hB, sigma_mem_irUniverse hκi hu hB,
      rank_pi_lt hκi ((mem_irUniverse_iff_rank_lt hκi).1 hu)
        (fun a ↦ (mem_irUniverse_iff_rank_lt hκi).1 (hB a)),
      rank_sigma_lt hκi ((mem_irUniverse_iff_rank_lt hκi).1 hu)
        (fun a ↦ (mem_irUniverse_iff_rank_lt hκi).1 (hB a)),
      IRCode.el_pi u B, IRCode.el_sigma u B⟩
  · intro hasZeroQuot u s t hs ht hu
    exact ⟨id_mem_irUniverse hκi rfl hu hs ht, IRCode.el_id rfl u hs ht⟩
  · exact fun A hA B hB ↦ hpi_sig A hA B hB
  · exact fun u hu s hs t ht ↦ hid u hu s hs t ht
  · intro A B hA hB f g
    obtain ⟨hprod, heq, hgraph⟩ := hfin_lim_sets A B hA hB f g
    exact ⟨hprod, heq, hgraph, hcoprod A B hA hB⟩
  · exact fun A B C hA hB hC f g ↦ hpb A B C hA hB hC f g
  · exact fun R S hR hS p q ↦ hcoeq R S hR hS p q
  · exact fun R A B hR hA hB f g ↦ hpo R A B hR hA hB f g

/-- Unconditional resizing companion to `universe_tower_existence`: using
`propResizingAt_of_isInaccessible`, every level `i` satisfies `PropResizingAt κ i` and admits
the resizing adjunction `propResFunctor hres ⊣ propInclusion hκ_mono i`. -/
theorem universe_tower_existence_unconditional_resizing (κ : ℕ → Cardinal.{u})
    (hκ_mono : StrictMono κ) (hκ_inacc : ∀ j, (κ j).IsInaccessible) (i : ℕ) :
    PropResizingAt κ i ∧
      ∃ hres : PropResizingAt κ i,
        Nonempty (propResFunctor hres ⊣ propInclusion hκ_mono i) := by
  have hres : PropResizingAt κ i := propResizingAt_of_isInaccessible (hκ_inacc 0) i
  exact ⟨hres, hres, ⟨propResAdjunction hκ_mono hres⟩⟩

end ExistenceTheorem

/-! ### 2. Unconditional non-vacuity benchmarks in `ZFSet.{1}` and `ZFSet.{2}` -/

section Benchmark

/-- Strict inequality `Cardinal.univ.{0, 2} < Cardinal.univ.{1, 2}` proved unconditionally in
Lean's type theory. -/
theorem cardinal_univ_zero_two_lt_one_two : Cardinal.univ.{0, 2} < Cardinal.univ.{1, 2} := by
  rw [← Cardinal.lift_univ.{0, 1, 2}]
  exact Cardinal.lift_lt_univ.{1} Cardinal.univ.{0, 1}

/-- Concrete base universe `V_{univ.{0, 2}.ord}` in `ZFSet.{2}`. -/
noncomputable def twoStepUniv0 : ZFSet.{2} :=
  V_ (Cardinal.univ.{0, 2}).ord

/-- Unfolding equation for `twoStepUniv0`. -/
theorem twoStepUniv0_def : twoStepUniv0 = V_ (Cardinal.univ.{0, 2}).ord := by
  rfl

/-- Concrete second-level universe `V_{univ.{1, 2}.ord}` in `ZFSet.{2}`. -/
noncomputable def twoStepUniv1 : ZFSet.{2} :=
  V_ (Cardinal.univ.{1, 2}).ord

/-- Unfolding equation for `twoStepUniv1`. -/
theorem twoStepUniv1_def : twoStepUniv1 = V_ (Cardinal.univ.{1, 2}).ord := by
  rfl

private lemma isGrothendieckUniverse_twoStepUniv0 : IsGrothendieckUniverse twoStepUniv0 :=
  twoStepUniv0_def ▸ Cardinal.IsInaccessible.univ.{0, 2}.isGrothendieckUniverse_vonNeumann_ord

private lemma isGrothendieckUniverse_twoStepUniv1 : IsGrothendieckUniverse twoStepUniv1 :=
  twoStepUniv1_def ▸ Cardinal.IsInaccessible.univ.{1, 2}.isGrothendieckUniverse_vonNeumann_ord

private lemma nonempty_twoStepUniv0 : twoStepUniv0.Nonempty :=
  ⟨ZFSet.omega.{2}, twoStepUniv0_def ▸ Cardinal.IsInaccessible.univ.{0, 2}.omega_mem_vonNeumann_ord⟩

private lemma nonempty_twoStepUniv1 : twoStepUniv1.Nonempty :=
  ⟨ZFSet.omega.{2}, twoStepUniv1_def ▸ Cardinal.IsInaccessible.univ.{1, 2}.omega_mem_vonNeumann_ord⟩

/-- `twoStepUniv0` is contained in `twoStepUniv1`. -/
theorem twoStepUniv0_subset_twoStepUniv1 : twoStepUniv0 ⊆ twoStepUniv1 := fun _ hx ↦ by
  rw [twoStepUniv1_def, mem_vonNeumann]
  rw [twoStepUniv0_def, mem_vonNeumann] at hx
  exact hx.trans (Cardinal.ord_lt_ord.2 cardinal_univ_zero_two_lt_one_two)

/-- `twoStepUniv0` is a genuine element of `twoStepUniv1`. -/
theorem twoStepUniv0_mem_twoStepUniv1 : twoStepUniv0 ∈ twoStepUniv1 := by
  rw [twoStepUniv1_def, mem_vonNeumann, twoStepUniv0_def, rank_vonNeumann, Cardinal.ord_lt_ord]
  exact cardinal_univ_zero_two_lt_one_two

/-- `twoStepUniv0 ⊂ twoStepUniv1` holds unconditionally in `ZFSet.{2}`. -/
theorem twoStepUniv0_ssubset_twoStepUniv1 : twoStepUniv0 ⊂ twoStepUniv1 :=
  ⟨twoStepUniv0_subset_twoStepUniv1, fun hsub ↦
    mem_irrefl _ (hsub twoStepUniv0_mem_twoStepUniv1)⟩

/-- Unconditional preservation of finite limits and finite colimits by the two-step lift functor
`UniverseSetCat.liftFunctor twoStepUniv0_subset_twoStepUniv1` in `ZFSet.{2}`. -/
theorem twoStepUniv_liftFunctor_preserves_finite :
    PreservesFiniteLimits (UniverseSetCat.liftFunctor twoStepUniv0_subset_twoStepUniv1) ∧
      PreservesFiniteColimits (UniverseSetCat.liftFunctor twoStepUniv0_subset_twoStepUniv1) := by
  have : IsGrothendieckUniverse twoStepUniv0 := isGrothendieckUniverse_twoStepUniv0
  have : IsGrothendieckUniverse twoStepUniv1 := isGrothendieckUniverse_twoStepUniv1
  exact ⟨UniverseSetCat.preservesFiniteLimits_liftFunctor
      nonempty_twoStepUniv0 nonempty_twoStepUniv1 twoStepUniv0_subset_twoStepUniv1,
    UniverseSetCat.preservesFiniteColimits_liftFunctor
      nonempty_twoStepUniv0 nonempty_twoStepUniv1 twoStepUniv0_subset_twoStepUniv1⟩

/-- Unconditional instantiation of `cor:lift-pi` on `A = zfNat.{2}`, `B _ = zfNat.{2}` across
`twoStepUniv0 ⊂ twoStepUniv1`, including `UniverseSetCat.liftFunctor` equality and `Nontrivial`
carrier. -/
theorem twoStepUniv_lift_pi_zfNat :
    zfNat.{2} ∈ twoStepUniv0 ∧
      zfPi zfNat.{2} (fun _ ↦ zfNat.{2}) ∈ twoStepUniv0 ∧
      zfPi zfNat.{2} (fun _ ↦ zfNat.{2}) ∈ twoStepUniv1 ∧
      (∀ (hnat : zfNat.{2} ∈ twoStepUniv0)
          (hpi : zfPi zfNat.{2} (fun _ ↦ zfNat.{2}) ∈ twoStepUniv0),
        ((UniverseSetCat.liftFunctor twoStepUniv0_subset_twoStepUniv1).obj
            ⟨⟨zfPi zfNat.{2} (fun _ ↦ zfNat.{2})⟩, universeSetProp_iff.2 hpi⟩).obj.val =
          zfPi ((UniverseSetCat.liftFunctor twoStepUniv0_subset_twoStepUniv1).obj
              ⟨⟨zfNat.{2}⟩, universeSetProp_iff.2 hnat⟩).obj.val
            (fun _ ↦ ((UniverseSetCat.liftFunctor twoStepUniv0_subset_twoStepUniv1).obj
              ⟨⟨zfNat.{2}⟩, universeSetProp_iff.2 hnat⟩).obj.val)) ∧
      Nontrivial (zfPi zfNat.{2} (fun _ ↦ zfNat.{2})) := by
  have hnat : zfNat.{2} ∈ twoStepUniv0 :=
    twoStepUniv0_def ▸ zfNat_mem_vonNeumann_ord Cardinal.IsInaccessible.univ.{0, 2}
  have : IsGrothendieckUniverse twoStepUniv0 := isGrothendieckUniverse_twoStepUniv0
  have hpi0 : zfPi zfNat.{2} (fun _ ↦ zfNat.{2}) ∈ twoStepUniv0 :=
    zfPi_mem_of_isGrothendieckUniverse hnat _ fun _ ↦ hnat
  have hpi1 : zfPi zfNat.{2} (fun _ ↦ zfNat.{2}) ∈ twoStepUniv1 :=
    twoStepUniv0_subset_twoStepUniv1 hpi0
  have h0_mem : (0 : Ordinal.{2}).toZFSet ∈ zfNat.{2} := mem_zfNat_iff.2 ⟨0, by simp⟩
  have h1_mem : (1 : Ordinal.{2}).toZFSet ∈ zfNat.{2} := mem_zfNat_iff.2 ⟨1, by simp⟩
  let f0 : zfPi zfNat.{2} (fun _ ↦ zfNat.{2}) :=
    ⟨zfGraph (fun _ : zfNat.{2} ↦ (0 : Ordinal.{2}).toZFSet),
      zfGraph_mem_zfPi_iff.2 fun _ ↦ h0_mem⟩
  let f1 : zfPi zfNat.{2} (fun _ ↦ zfNat.{2}) :=
    ⟨zfGraph (fun _ : zfNat.{2} ↦ (1 : Ordinal.{2}).toZFSet),
      zfGraph_mem_zfPi_iff.2 fun _ ↦ h1_mem⟩
  have hne : f0 ≠ f1 := fun h ↦ by
    have hev := congrArg (fun g : zfPi zfNat.{2} (fun _ ↦ zfNat.{2}) ↦
      zfApply g.1 (0 : Ordinal.{2}).toZFSet) h
    change zfApply (zfGraph (fun _ : zfNat.{2} ↦ (0 : Ordinal.{2}).toZFSet))
        (0 : Ordinal.{2}).toZFSet =
      zfApply (zfGraph (fun _ : zfNat.{2} ↦ (1 : Ordinal.{2}).toZFSet))
        (0 : Ordinal.{2}).toZFSet at hev
    rw [zfApply_zfGraph (a := ⟨(0 : Ordinal.{2}).toZFSet, h0_mem⟩),
      zfApply_zfGraph (a := ⟨(0 : Ordinal.{2}).toZFSet, h0_mem⟩)] at hev
    have hord := Ordinal.toZFSet_injective hev
    exact zero_ne_one hord
  exact ⟨hnat, hpi0, hpi1, fun _ _ ↦ rfl, ⟨⟨f0, f1, hne⟩⟩⟩

/-- Concrete non-degenerate propositional resizing witness in `ZFSet.{2}`:
`P := ({twoStepUniv0} : ZFSet.{2})` lies strictly in `twoStepUniv1 \ twoStepUniv0`, is an
h-proposition, and is equivalent to `zfStar.{2} ∈ twoStepUniv0`. -/
theorem twoStepUniv_concrete_prop_resizing :
    let P : ZFSet.{2} := {twoStepUniv0}
    P ∈ twoStepUniv1 ∧ P ∉ twoStepUniv0 ∧ IsHProp P ∧
      zfStar.{2} ∈ twoStepUniv0 ∧ IsHProp zfStar.{2} ∧ Nonempty (P ≃ zfStar.{2}) := by
  intro P
  have : IsGrothendieckUniverse twoStepUniv0 := isGrothendieckUniverse_twoStepUniv0
  have : IsGrothendieckUniverse twoStepUniv1 := isGrothendieckUniverse_twoStepUniv1
  have hP1 : P ∈ twoStepUniv1 :=
    IsGrothendieckUniverse.singleton_mem twoStepUniv0_mem_twoStepUniv1
  have hP0 : P ∉ twoStepUniv0 := fun hmem ↦
    mem_irrefl _ (IsGrothendieckUniverse.isTransitive.mem_trans (mem_singleton.2 rfl) hmem)
  have hHP : IsHProp P := by
    rw [isHProp_iff]
    intro x hx y hy
    rw [mem_singleton] at hx hy
    exact hx.trans hy.symm
  have hStar0 : zfStar.{2} ∈ twoStepUniv0 :=
    zfStar_mem_of_isGrothendieckUniverse nonempty_twoStepUniv0
  have hHStar : IsHProp zfStar.{2} := by
    rw [isHProp_iff]
    intro x hx y hy
    rw [mem_zfStar_iff] at hx hy
    exact hx.trans hy.symm
  refine ⟨hP1, hP0, hHP, hStar0, hHStar, ⟨?_⟩⟩
  exact
    { toFun := fun _ ↦ ⟨∅, mem_zfStar_iff.2 rfl⟩
      invFun := fun _ ↦ ⟨twoStepUniv0, mem_singleton.2 rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (mem_singleton.1 hx).symm
      right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (mem_zfStar_iff.1 hy).symm }

/-- Unconditional single-universe non-vacuity witness in `ZFSet.{1}` at `Cardinal.univ.{0, 1}`:
both the syntactic IR universe and the set model `V_{univ.{0, 1}}` satisfy `IsIRUniverse`, finite
completeness, and finite cocompleteness. -/
theorem univ_zero_one_ir_and_set_closure :
    IsIRUniverse (V_ (Cardinal.univ.{0, 1}).ord)
        (V_ (Cardinal.univ.{0, 1}).ord : Set ZFSet.{1}) _root_.id ∧
      HasFiniteLimits (UniverseSetCat (V_ (Cardinal.univ.{0, 1}).ord)) ∧
      HasFiniteColimits (UniverseSetCat (V_ (Cardinal.univ.{0, 1}).ord)) ∧
      HasFiniteLimits (IRSetCat true false Cardinal.univ.{0, 1}) ∧
      HasFiniteColimits (IRSetCat true true Cardinal.univ.{0, 1}) := by
  have hκ := Cardinal.IsInaccessible.univ.{0, 1}
  obtain ⟨_, _, _, _, _, _, _, hlimU, hcolimU⟩ := set_closure_vonNeumann_ord hκ
  exact ⟨isIRUniverse_vonNeumann hκ, hlimU, hcolimU,
    hasFiniteLimits_irSetCat hκ, hasFiniteColimits_irSetCat hκ⟩

end Benchmark

end Papers.arxiv_2506_21653

end
