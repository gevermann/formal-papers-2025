module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Stokes, "On DR-semigroups satisfying
   the ample conditions", arXiv:2504.20397, https://arxiv.org/abs/2504.20397. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Iso
public import Papers.arxiv_2504_20397.AmplePartialCategory

/-!
# The ESN-Style Theorem for Ample DR-Semigroups and Ample Partial Categories

Section 4.4 of Tim Stokes, *On DR-semigroups satisfying the ample conditions*
(`arXiv:2504.20397`): the pseudoproduct `⊗` on an ample partial category `C`, the derived ample
DR-semigroup `S(C)` (Theorem 4.9), mutual inversion `S(C(S)) = S` and `C(S(C)) = C`
(Theorem 4.10), ample functors and preservation of largest pairs and pseudoproducts
(Proposition 4.11), and the isomorphism of categories between ample DR-semigroups and ample
partial categories (Theorem 4.12).

## Main declarations

- `AmplePartialCategory.pseudoproduct`, `AmplePartialCategory.pseudoproduct_assoc`,
  `AmplePartialCategory.toDRSemigroup`, `AmplePartialCategory.isAmple_toDRSemigroup`,
  `AmplePartialCategory.toDRSemigroup_leR_iff`.
- `AmplePartialCategory.toDRSemigroup_derivedAmplePartialCategory`,
  `AmplePartialCategory.catTraceComp?_toDRSemigroup_eq`,
  `AmplePartialCategory.derivedAmplePartialCategory_toDRSemigroup`.
- `AmpleFunctor`, `AmpleFunctor.id`, `AmpleFunctor.comp`, `AmpleFunctor.map_largestPair`,
  `AmpleFunctor.isGreatest_map_largestPair`, `AmpleFunctor.map_pseudoproduct`.
- `AmpleDRSemigroup`, `AmplePartialCat`, `DRHom.toAmpleFunctor`, `AmpleFunctor.toDRHom`,
  `toAmplePartialCatFunctor`, `toAmpleDRSemigroupFunctor`, `comp_inv_eq_id`, `inv_comp_eq_id`,
  `catIso`.

## Source correspondence

- `DRampleRev.tex` Section 4.4:
  - Pseudoproduct `⊗` and `S(C)` (Theorem 4.9): `AmplePartialCategory.pseudoproduct`,
    `AmplePartialCategory.pseudoproduct_assoc`, `AmplePartialCategory.toDRSemigroup`,
    `AmplePartialCategory.isAmple_toDRSemigroup`.
  - Mutual inversion (Theorem 4.10):
    `AmplePartialCategory.toDRSemigroup_derivedAmplePartialCategory`,
    `AmplePartialCategory.derivedAmplePartialCategory_toDRSemigroup`.
  - Ample functors and Proposition 4.11: `AmpleFunctor`, `AmpleFunctor.map_largestPair`,
    `AmpleFunctor.isGreatest_map_largestPair`, `AmpleFunctor.map_pseudoproduct`.
  - Category isomorphism (Theorem 4.12): `AmpleDRSemigroup`, `AmplePartialCat`,
    `toAmplePartialCatFunctor`, `toAmpleDRSemigroupFunctor`, `comp_inv_eq_id`, `inv_comp_eq_id`,
    `catIso`.
-/

public section

namespace Papers.arxiv_2504_20397

universe u v w

/-! ### Pseudoproduct `⊗` and `S(C)` (Theorem 4.9) -/

namespace AmplePartialCategory

section Pseudoproduct

variable {C : Type u} (A : AmplePartialCategory C)

/-- The *pseudoproduct* `x ⊗ y = x' ∘ y'` on an ample partial category `A`, where
`(x', y') = A.largestPair x y` are the largest `x' ≤ x, y' ≤ y` with `x' ∘ y'` defined. -/
noncomputable def pseudoproduct (x y : C) : C :=
  (A.comp? (A.largestPair x y).1 (A.largestPair x y).2).get (A.largestPair_comp x y)

lemma pseudoproduct_def (x y : C) :
    A.pseudoproduct x y =
      (A.comp? (A.largestPair x y).1 (A.largestPair x y).2).get (A.largestPair_comp x y) := by
  rfl

/-- The partial composition of the largest pair `(x', y') = A.largestPair x y` equals the
pseudoproduct `A.pseudoproduct x y`. -/
@[simp]
theorem comp?_largestPair_eq_some (x y : C) :
    A.comp? (A.largestPair x y).1 (A.largestPair x y).2 = some (A.pseudoproduct x y) :=
  (Option.some_get (A.largestPair_comp x y)).symm

/-- If the partial composition of `A.largestPair x y` equals `some z`, then
`A.pseudoproduct x y = z`. -/
theorem pseudoproduct_eq_of_comp?_eq_some {x y z : C}
    (h : A.comp? (A.largestPair x y).1 (A.largestPair x y).2 = some z) :
    A.pseudoproduct x y = z :=
  Option.some.inj ((A.comp?_largestPair_eq_some x y).symm.trans h)

/-- If `(x', y')` is the componentwise largest pair below `(x, y)` with `x' ∘ y' = some w`, then
`A.pseudoproduct x y = w`. -/
theorem pseudoproduct_eq_comp?_of_max {x y x' y' w : C} (hx' : A.le x' x) (hy' : A.le y' y)
    (hcomp : A.comp? x' y' = some w)
    (hmax : ∀ {x₁ y₁ : C}, A.le x₁ x → A.le y₁ y → (A.comp? x₁ y₁).isSome →
      A.le x₁ x' ∧ A.le y₁ y') :
    A.pseudoproduct x y = w := by
  have hpair := A.largestPair_eq_of_max hx' hy' (by simp [hcomp]) hmax
  refine A.pseudoproduct_eq_of_comp?_eq_some ?_
  rw [hpair]; exact hcomp

/-- Whenever `x ∘ y = some w` is defined in `A`, the pseudoproduct agrees with `w`. -/
theorem comp?_eq_some_imp_pseudoproduct_eq {x y w : C} (h : A.comp? x y = some w) :
    A.pseudoproduct x y = w :=
  A.pseudoproduct_eq_comp?_of_max (A.le_refl x) (A.le_refl y) h
    fun hx₁ hy₁ _ ↦ ⟨hx₁, hy₁⟩

/-- Left identity law for the pseudoproduct: `D(x) ⊗ x = x`. -/
@[simp]
theorem pseudoproduct_dom_self (x : C) : A.pseudoproduct (A.dom x) x = x :=
  A.comp?_eq_some_imp_pseudoproduct_eq (A.toPartialCategory.dom_comp? x)

/-- Right identity law for the pseudoproduct: `x ⊗ R(x) = x`. -/
@[simp]
theorem pseudoproduct_self_ran (x : C) : A.pseudoproduct x (A.ran x) = x :=
  A.comp?_eq_some_imp_pseudoproduct_eq (A.toPartialCategory.comp?_ran x)

/-- The domain of a pseudoproduct equals the domain of the left factor of `A.largestPair x y`. -/
theorem dom_pseudoproduct (x y : C) :
    A.dom (A.pseudoproduct x y) = A.dom (A.largestPair x y).1 :=
  A.toPartialCategory.dom_eq_of_comp?_eq_some (A.comp?_largestPair_eq_some x y)

/-- The range of a pseudoproduct equals the range of the right factor of `A.largestPair x y`. -/
theorem ran_pseudoproduct (x y : C) :
    A.ran (A.pseudoproduct x y) = A.ran (A.largestPair x y).2 :=
  A.toPartialCategory.ran_eq_of_comp?_eq_some (A.comp?_largestPair_eq_some x y)

/-- The domain of `x ⊗ y` is bounded above by `D(x)` in `A`. -/
theorem dom_pseudoproduct_le (x y : C) :
    A.le (A.dom (A.pseudoproduct x y)) (A.dom x) := by
  rw [A.dom_pseudoproduct x y]
  exact A.dom_mono (A.largestPair_left_le x y)

/-- The range of `x ⊗ y` is bounded above by `R(y)` in `A`. -/
theorem ran_pseudoproduct_le (x y : C) :
    A.le (A.ran (A.pseudoproduct x y)) (A.ran y) := by
  rw [A.ran_pseudoproduct x y]
  exact A.ran_mono (A.largestPair_right_le x y)

/-- On projections `e, f ∈ D(C)`, `e ⊗ f` equals the first component of `A.largestPair e f`. -/
theorem pseudoproduct_of_mem_projections {e f : C}
    (he : e ∈ A.projections) (hf : f ∈ A.projections) :
    A.pseudoproduct e f = (A.largestPair e f).1 := by
  have he' : (A.largestPair e f).1 ∈ A.toPartialCategory.projections := by
    rw [← A.projections_def]
    exact A.mem_projections_of_le (A.largestPair_left_le e f) he
  have hcomp : A.comp? (A.largestPair e f).1 (A.largestPair e f).2 =
      some (A.largestPair e f).1 := by
    rw [← A.largestPair_left_eq_right_of_mem_projections he hf]
    exact A.toPartialCategory.comp?_self_of_mem_projections he'
  exact A.pseudoproduct_eq_of_comp?_eq_some hcomp

/-- On projections `e, f ∈ D(C)`, `e ⊗ f` is the meet `e ⊓ f` in `A.projSemilatticeInf`. -/
theorem pseudoproduct_projections_eq_inf (e f : A.projections) :
    A.pseudoproduct e.1 f.1 = (@Min.min A.projections A.projSemilatticeInf.toMin e f).1 := by
  rw [A.pseudoproduct_of_mem_projections e.2 f.2, A.projSemilatticeInf_inf_coe]

/-- On projections `e, f ∈ D(C)`, `e ≤ f` if and only if `e ⊗ f = e` and `f ⊗ e = e`. -/
theorem le_iff_pseudoproduct_eq_of_mem_projections {e f : C}
    (he : e ∈ A.projections) (hf : f ∈ A.projections) :
    A.le e f ↔ A.pseudoproduct e f = e ∧ A.pseudoproduct f e = e := by
  let e' : A.projections := ⟨e, he⟩
  let f' : A.projections := ⟨f, hf⟩
  have h1 : A.pseudoproduct e f = (@Min.min A.projections A.projSemilatticeInf.toMin e' f').1 :=
    A.pseudoproduct_projections_eq_inf e' f'
  have h2 : A.pseudoproduct f e = (@Min.min A.projections A.projSemilatticeInf.toMin f' e').1 :=
    A.pseudoproduct_projections_eq_inf f' e'
  rw [← A.projSemilatticeInf_le_iff (e := e') (f := f')]
  constructor
  · intro hle
    have hinfL : @Min.min A.projections A.projSemilatticeInf.toMin e' f' = e' :=
      @inf_of_le_left A.projections A.projSemilatticeInf e' f' hle
    have hinfR : @Min.min A.projections A.projSemilatticeInf.toMin f' e' = e' :=
      @inf_of_le_right A.projections A.projSemilatticeInf f' e' hle
    exact ⟨h1.trans (congrArg Subtype.val hinfL), h2.trans (congrArg Subtype.val hinfR)⟩
  · rintro ⟨hl, _⟩
    have hle : @LE.le A.projections A.projSemilatticeInf.toLE
        (@Min.min A.projections A.projSemilatticeInf.toMin e' f') f' :=
      @inf_le_right A.projections A.projSemilatticeInf e' f'
    rw [A.projSemilatticeInf_le_iff] at hle ⊢
    rwa [← h1, hl] at hle

private lemma triple_dom_ran_max {s t s'' t'' s₁ t₁ st₁ st₂ : C}
    (hs₁ : A.le s₁ s) (ht₁ : A.le t₁ t)
    (hs'' : A.le s'' s) (ht'' : A.le t'' t)
    (hcomp₁ : A.comp? s₁ t₁ = some st₁) (hcomp₂ : A.comp? s'' t'' = some st₂)
    (hst : A.le st₁ st₂) :
    A.le s₁ s'' ∧ A.le t₁ t'' :=
  ⟨A.le_of_le_of_dom_le hs₁ hs'' (by
    rw [← A.toPartialCategory.dom_eq_of_comp?_eq_some hcomp₁,
      ← A.toPartialCategory.dom_eq_of_comp?_eq_some hcomp₂]; exact A.dom_mono hst),
   A.le_of_le_of_ran_le ht₁ ht'' (by
    rw [← A.toPartialCategory.ran_eq_of_comp?_eq_some hcomp₁,
      ← A.toPartialCategory.ran_eq_of_comp?_eq_some hcomp₂]; exact A.ran_mono hst)⟩

private lemma pseudoproduct_left_triple_witness (s t u : C) :
    ∃ s'' t'' u' : C, A.le s'' s ∧ A.le t'' t ∧ A.le u' u ∧
      (A.comp? s'' t'').bind (A.comp? · u') =
        some (A.pseudoproduct (A.pseudoproduct s t) u) ∧
      ∀ {s₁ t₁ u₁ : C}, A.le s₁ s → A.le t₁ t → A.le u₁ u →
        ((A.comp? s₁ t₁).bind (A.comp? · u₁)).isSome →
          A.le s₁ s'' ∧ A.le t₁ t'' ∧ A.le u₁ u' := by
  let s' := (A.largestPair s t).1; let t' := (A.largestPair s t).2
  let st := A.pseudoproduct s t
  have hs' := A.largestPair_left_le s t; have ht' := A.largestPair_right_le s t
  have hst := A.comp?_largestPair_eq_some s t
  let st' := (A.largestPair st u).1; let u' := (A.largestPair st u).2
  have hst' := A.largestPair_left_le st u; have hu' := A.largestPair_right_le st u
  have hwL := A.comp?_largestPair_eq_some st u
  rcases A.exists_comp_of_le_comp hst hst' with ⟨s'', t'', hs''_le, ht''_le, hst''⟩
  have hs'' := A.le_trans _ _ _ hs''_le hs'; have ht'' := A.le_trans _ _ _ ht''_le ht'
  refine ⟨s'', t'', u', hs'', ht'', hu', by rw [hst'', Option.bind_some, hwL], ?_⟩
  intro s₁ t₁ u₁ hs₁ ht₁ hu₁ hbind
  rcases Option.isSome_iff_exists.mp hbind with ⟨v, hv⟩
  rcases Option.bind_eq_some_iff.mp hv with ⟨st₁, hst₁, hstu₁⟩
  have hpair1 := A.largestPair_max hs₁ ht₁ (by simp [hst₁])
  have hst₁_le : A.le st₁ st := A.comp_mono hpair1.1 hpair1.2 hst₁ hst
  have hpair2 := A.largestPair_max hst₁_le hu₁ (by simp [hstu₁])
  have h12 := A.triple_dom_ran_max hs₁ ht₁ hs'' ht'' hst₁ hst'' hpair2.1
  exact ⟨h12.1, h12.2, hpair2.2⟩

private lemma pseudoproduct_right_triple_witness (s t u : C) :
    ∃ s'' t'' u'' : C, A.le s'' s ∧ A.le t'' t ∧ A.le u'' u ∧
      (A.comp? s'' t'').bind (A.comp? · u'') =
        some (A.pseudoproduct s (A.pseudoproduct t u)) ∧
      ∀ {s₁ t₁ u₁ : C}, A.le s₁ s → A.le t₁ t → A.le u₁ u →
        ((A.comp? s₁ t₁).bind (A.comp? · u₁)).isSome →
          A.le s₁ s'' ∧ A.le t₁ t'' ∧ A.le u₁ u'' := by
  let t' := (A.largestPair t u).1; let u' := (A.largestPair t u).2
  let tu := A.pseudoproduct t u
  have ht' := A.largestPair_left_le t u; have hu' := A.largestPair_right_le t u
  have htu := A.comp?_largestPair_eq_some t u
  let s'' := (A.largestPair s tu).1; let tu' := (A.largestPair s tu).2
  have hs'' := A.largestPair_left_le s tu; have htu' := A.largestPair_right_le s tu
  have hwR := A.comp?_largestPair_eq_some s tu
  rcases A.exists_comp_of_le_comp htu htu' with ⟨t'', u'', ht''_le, hu''_le, htu''⟩
  have ht'' := A.le_trans _ _ _ ht''_le ht'; have hu'' := A.le_trans _ _ _ hu''_le hu'
  have hbindR : (A.comp? s'' t'').bind (A.comp? · u'') = some (A.pseudoproduct s tu) := by
    rw [← A.toPartialCategory.comp?_assoc, htu'', Option.bind_some, hwR]
  refine ⟨s'', t'', u'', hs'', ht'', hu'', hbindR, ?_⟩
  intro s₁ t₁ u₁ hs₁ ht₁ hu₁ hbind
  rw [← A.toPartialCategory.comp?_assoc] at hbind
  rcases Option.isSome_iff_exists.mp hbind with ⟨v, hv⟩
  rcases Option.bind_eq_some_iff.mp hv with ⟨tu₁, htu₁, hstu₁⟩
  have hpair1 := A.largestPair_max ht₁ hu₁ (by simp [htu₁])
  have htu₁_le : A.le tu₁ tu := A.comp_mono hpair1.1 hpair1.2 htu₁ htu
  have hpair2 := A.largestPair_max hs₁ htu₁_le (by simp [hstu₁])
  have h23 := A.triple_dom_ran_max ht₁ hu₁ ht'' hu'' htu₁ htu'' hpair2.2
  exact ⟨hpair2.1, h23.1, h23.2⟩

/-- Associativity of the pseudoproduct `⊗` on an ample partial category. -/
theorem pseudoproduct_assoc (s t u : C) :
    A.pseudoproduct (A.pseudoproduct s t) u = A.pseudoproduct s (A.pseudoproduct t u) := by
  rcases A.pseudoproduct_left_triple_witness s t u with
    ⟨sL, tL, uL, hsL, htL, huL, hbindL, hmaxL⟩
  rcases A.pseudoproduct_right_triple_witness s t u with
    ⟨sR, tR, uR, hsR, htR, huR, hbindR, hmaxR⟩
  have hLR := hmaxR hsL htL huL (by simp [hbindL])
  have hRL := hmaxL hsR htR huR (by simp [hbindR])
  have hs := A.le_antisymm _ _ hLR.1 hRL.1
  have ht := A.le_antisymm _ _ hLR.2.1 hRL.2.1
  have hu := A.le_antisymm _ _ hLR.2.2 hRL.2.2
  subst hs ht hu; exact Option.some.inj (hbindL.symm.trans hbindR)

/-- The derived DR-semigroup `S(C) = (C, ⊗, D, R)` of an ample partial category `C`. -/
@[instance_reducible]
noncomputable def toDRSemigroup : DRSemigroup C where
  mul := A.pseudoproduct
  mul_assoc := A.pseudoproduct_assoc
  dom := A.dom
  ran := A.ran
  dom_mul := A.pseudoproduct_dom_self
  mul_ran := A.pseudoproduct_self_ran
  ran_dom := A.toPartialCategory.ran_dom
  dom_ran := A.toPartialCategory.dom_ran
  dom_mul_dom_mul x y := ((A.le_iff_pseudoproduct_eq_of_mem_projections
    (A.dom_mem_projections _) (A.dom_mem_projections _)).mp (A.dom_pseudoproduct_le x y)).2
  dom_mul_mul_dom x y := ((A.le_iff_pseudoproduct_eq_of_mem_projections
    (A.dom_mem_projections _) (A.dom_mem_projections _)).mp (A.dom_pseudoproduct_le x y)).1
  ran_mul_ran_mul x y := ((A.le_iff_pseudoproduct_eq_of_mem_projections
    (A.ran_mem_projections _) (A.ran_mem_projections _)).mp (A.ran_pseudoproduct_le x y)).2
  ran_mul_mul_ran x y := ((A.le_iff_pseudoproduct_eq_of_mem_projections
    (A.ran_mem_projections _) (A.ran_mem_projections _)).mp (A.ran_pseudoproduct_le x y)).1

lemma toDRSemigroup_mul_def :
    @HMul.hMul C C C (@instHMul C A.toDRSemigroup.toMul) = A.pseudoproduct := by rfl

@[simp] lemma toDRSemigroup_mul (x y : C) :
    @HMul.hMul C C C (@instHMul C A.toDRSemigroup.toMul) x y = A.pseudoproduct x y := by rfl

lemma toDRSemigroup_dom_def : @DRSemigroup.dom C A.toDRSemigroup = A.dom := by rfl

@[simp] lemma toDRSemigroup_dom (x : C) : @DRSemigroup.dom C A.toDRSemigroup x = A.dom x := by rfl

lemma toDRSemigroup_ran_def : @DRSemigroup.ran C A.toDRSemigroup = A.ran := by rfl

@[simp] lemma toDRSemigroup_ran (x : C) : @DRSemigroup.ran C A.toDRSemigroup x = A.ran x := by rfl

/-- The projections of the derived DR-semigroup `S(C)` coincide with `D(C)`. -/
@[simp] theorem toDRSemigroup_projections :
    @DRSemigroup.projections C A.toDRSemigroup = A.projections := by
  ext e; let _ := A.toDRSemigroup
  rw [DRSemigroup.mem_projections_iff, mem_projections_iff]; rfl

/-- The natural projection order `ProjLE` in `S(C)` coincides with `A.le` restricted to
projections `D(C)`. -/
theorem toDRSemigroup_projLE_iff {e f : C} :
    @DRSemigroup.ProjLE C A.toDRSemigroup e f ↔
      e ∈ A.projections ∧ f ∈ A.projections ∧ A.le e f := by
  let _ := A.toDRSemigroup; rw [DRSemigroup.projLE_def]
  constructor
  · rintro ⟨he, hf, h1, h2⟩
    have he' : e ∈ A.projections := A.toDRSemigroup_projections ▸ he
    have hf' : f ∈ A.projections := A.toDRSemigroup_projections ▸ hf
    exact ⟨he', hf',
      (A.le_iff_pseudoproduct_eq_of_mem_projections he' hf').mpr ⟨h1.symm, h2.symm⟩⟩
  · rintro ⟨he, hf, hle⟩
    have hpe := (A.le_iff_pseudoproduct_eq_of_mem_projections he hf).mp hle
    exact ⟨A.toDRSemigroup_projections.symm ▸ he, A.toDRSemigroup_projections.symm ▸ hf,
      hpe.1.symm, hpe.2.symm⟩

private lemma pseudoproduct_proj_right (x : C) {e : C} (he : e ∈ A.projections) :
    A.pseudoproduct x e = (A.largestPair x e).1 := by
  have he' : (A.largestPair x e).2 ∈ A.projections :=
    A.mem_projections_of_le (A.largestPair_right_le x e) he
  have hr : A.ran (A.largestPair x e).1 = (A.largestPair x e).2 := by
    rw [← A.dom_eq_self_of_mem_projections he']
    exact A.toPartialCategory.ran_eq_dom_of_comp (A.largestPair_comp x e)
  refine A.pseudoproduct_eq_of_comp?_eq_some ?_
  rw [← hr]; exact A.toPartialCategory.comp?_ran _

private lemma pseudoproduct_proj_left {e : C} (x : C) (he : e ∈ A.projections) :
    A.pseudoproduct e x = (A.largestPair e x).2 := by
  have he' : (A.largestPair e x).1 ∈ A.projections :=
    A.mem_projections_of_le (A.largestPair_left_le e x) he
  have hd : A.dom (A.largestPair e x).2 = (A.largestPair e x).1 := by
    rw [← A.ran_eq_self_of_mem_projections he']
    exact (A.toPartialCategory.ran_eq_dom_of_comp (A.largestPair_comp e x)).symm
  refine A.pseudoproduct_eq_of_comp?_eq_some ?_
  rw [← hd]; exact A.toPartialCategory.dom_comp? _

/-- `S(C)` satisfies the ample conditions for any ample partial category `C`. -/
theorem isAmple_toDRSemigroup : @DRSemigroup.IsAmple C A.toDRSemigroup := by
  let _ := A.toDRSemigroup
  rw [DRSemigroup.isAmple_iff, DRSemigroup.isLeftAmple_iff, DRSemigroup.isRightAmple_iff]
  refine ⟨fun x e he ↦ ?_, fun x e he ↦ ?_⟩
  · have hxe := A.pseudoproduct_proj_right x (A.toDRSemigroup_projections ▸ he)
    let x' := (A.largestPair x e).1; have hx' : A.le x' x := A.largestPair_left_le x e
    change A.pseudoproduct x e = A.pseudoproduct (A.dom (A.pseudoproduct x e)) x
    rw [hxe, A.pseudoproduct_proj_left x (A.dom_mem_projections _)]
    have hx''_le : A.le (A.largestPair (A.dom x') x).2 x' := by
      refine A.le_of_le_of_dom_le (A.largestPair_right_le _ _) hx' ?_
      have hf : (A.largestPair (A.dom x') x).1 ∈ A.projections :=
        A.mem_projections_of_le (A.largestPair_left_le _ _) (A.dom_mem_projections _)
      rw [← A.toPartialCategory.ran_eq_dom_of_comp (A.largestPair_comp _ _),
        A.ran_eq_self_of_mem_projections hf]
      exact A.largestPair_left_le _ _
    have hcomp : (A.comp? (A.dom x') x').isSome := by simp [A.toPartialCategory.dom_comp? x']
    exact A.le_antisymm _ _ (A.largestPair_max (A.le_refl (A.dom x')) hx' hcomp).2 hx''_le
  · have hex := A.pseudoproduct_proj_left x (A.toDRSemigroup_projections ▸ he)
    let x' := (A.largestPair e x).2; have hx' : A.le x' x := A.largestPair_right_le e x
    change A.pseudoproduct e x = A.pseudoproduct x (A.ran (A.pseudoproduct e x))
    rw [hex, A.pseudoproduct_proj_right x (A.ran_mem_projections _)]
    have hx''_le : A.le (A.largestPair x (A.ran x')).1 x' := by
      refine A.le_of_le_of_ran_le (A.largestPair_left_le _ _) hx' ?_
      have hf : (A.largestPair x (A.ran x')).2 ∈ A.projections :=
        A.mem_projections_of_le (A.largestPair_right_le _ _) (A.ran_mem_projections _)
      rw [A.toPartialCategory.ran_eq_dom_of_comp (A.largestPair_comp _ _),
        A.dom_eq_self_of_mem_projections hf]
      exact A.largestPair_right_le _ _
    have hcomp : (A.comp? x' (A.ran x')).isSome := by simp [A.toPartialCategory.comp?_ran x']
    exact A.le_antisymm _ _ (A.largestPair_max hx' (A.le_refl (A.ran x')) hcomp).1 hx''_le

/-- In `S(C)`, the right natural order `≤_r` (hence standard order) agrees with `A.le`. -/
theorem toDRSemigroup_leR_iff {s t : C} :
    @DRSemigroup.leR C A.toDRSemigroup s t ↔ A.le s t := by
  let _ := A.toDRSemigroup
  let e := (A.largestPair (A.dom s) t).1; let t' := (A.largestPair (A.dom s) t).2
  have he_mem : e ∈ A.projections :=
    A.mem_projections_of_le (A.largestPair_left_le _ _) (A.dom_mem_projections s)
  have hd_t' : A.dom t' = e := by
    rw [← A.ran_eq_self_of_mem_projections he_mem]
    exact (A.toPartialCategory.ran_eq_dom_of_comp (A.largestPair_comp _ _)).symm
  have hdt_eq : A.pseudoproduct (A.dom s) t = t' :=
    A.pseudoproduct_proj_left t (A.dom_mem_projections s)
  have ht'_le : A.le t' t := A.largestPair_right_le (A.dom s) t
  rw [DRSemigroup.leR_iff]
  constructor
  · intro hle; have hmul : s = A.pseudoproduct (A.dom s) t := hle.2; rwa [hmul, hdt_eq]
  · intro hst
    have hdom_le : A.le (A.dom s) (A.dom t) := A.dom_mono hst
    have hpair := A.largestPair_max (A.le_refl (A.dom s)) hst
      (by simp [A.toPartialCategory.dom_comp? s])
    have he_eq : e = A.dom s := A.le_antisymm _ _ (A.largestPair_left_le _ _) hpair.1
    have ht'_eq : t' = s :=
      A.eq_of_le_of_le_of_dom_or_ran ht'_le hst (Or.inl (hd_t'.trans he_eq))
    exact ⟨A.toDRSemigroup_projLE_iff.mpr
        ⟨A.dom_mem_projections s, A.dom_mem_projections t, hdom_le⟩,
      by change s = A.pseudoproduct (A.dom s) t; rw [hdt_eq, ht'_eq]⟩

end Pseudoproduct

/-! ### Mutual Inversion: `S(C(S)) = S` and `C(S(C)) = C` (Theorem 4.10) -/

private lemma drSemigroup_ext {S : Type u} {D₁ D₂ : DRSemigroup S}
    (hmul : ∀ x y : S, @HMul.hMul S S S (@instHMul S D₁.toMul) x y =
      @HMul.hMul S S S (@instHMul S D₂.toMul) x y)
    (hdom : ∀ x : S, @DRSemigroup.dom S D₁ x = @DRSemigroup.dom S D₂ x)
    (hran : ∀ x : S, @DRSemigroup.ran S D₁ x = @DRSemigroup.ran S D₂ x) :
    D₁ = D₂ := by
  have hS : ∀ {S₁ S₂ : Semigroup S},
      (∀ x y, @HMul.hMul S S S (@instHMul S S₁.toMul) x y =
        @HMul.hMul S S S (@instHMul S S₂.toMul) x y) → S₁ = S₂ := by
    intro S₁ S₂ h; cases S₁; cases S₂; congr 1
    rename_i M₁ _ M₂ _; cases M₁; cases M₂; congr 1; funext x y; exact h x y
  cases D₁; cases D₂; congr 1
  · exact hS hmul
  · funext x; exact hdom x
  · funext x; exact hran x

/-- Reconstructing the DR-semigroup from the derived ample partial category recovers `S`:
`S(C(S)) = S` for every DR-semigroup `S` satisfying the ample conditions. -/
theorem toDRSemigroup_derivedAmplePartialCategory (S : Type u) [instS : DRSemigroup S]
    (h : DRSemigroup.IsAmple S) :
    (derivedAmplePartialCategory S h).toDRSemigroup = instS := by
  refine drSemigroup_ext (fun x y ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_)
  · change (derivedAmplePartialCategory S h).pseudoproduct x y = x * y
    refine (derivedAmplePartialCategory S h).pseudoproduct_eq_of_comp?_eq_some ?_
    rw [derivedAmplePartialCategory_largestPair, derivedAmplePartialCategory_comp?]
    exact h.catTraceComp?_dom_mul_mul_ran x y
  · rw [toDRSemigroup_dom, derivedAmplePartialCategory_dom]
  · rw [toDRSemigroup_ran, derivedAmplePartialCategory_ran]

/-- The `(cat, trace)`-product on the derived DR-semigroup `S(C)` coincides with the original
partial composition of `C`. -/
theorem catTraceComp?_toDRSemigroup_eq {C : Type u} (A : AmplePartialCategory C) (s t : C) :
    @DRSemigroup.catTraceComp? C A.toDRSemigroup s t = A.comp? s t := by
  let _ := A.toDRSemigroup; ext w
  rw [DRSemigroup.catTraceComp?_eq_some_iff, DRSemigroup.catRel_iff, DRSemigroup.traceRel_iff]
  simp only [toDRSemigroup_ran, toDRSemigroup_dom, toDRSemigroup_mul]
  constructor
  · rintro ⟨_, ⟨hd, hr⟩, rfl⟩
    let s' := (A.largestPair s t).1; let t' := (A.largestPair s t).2
    have hcomp : A.comp? s' t' = some (A.pseudoproduct s t) := A.comp?_largestPair_eq_some s t
    have hds : A.dom s' = A.dom s := by
      rw [← A.toPartialCategory.dom_eq_of_comp?_eq_some hcomp]; exact hd
    have hrt : A.ran t' = A.ran t := by
      rw [← A.toPartialCategory.ran_eq_of_comp?_eq_some hcomp]; exact hr
    have hs'_eq : s' = s := A.eq_of_le_of_dom_eq (A.largestPair_left_le s t) hds
    have ht'_eq : t' = t := A.eq_of_le_of_ran_eq (A.largestPair_right_le s t) hrt
    rwa [hs'_eq, ht'_eq] at hcomp
  · intro hcomp
    have hmul : A.pseudoproduct s t = w := A.comp?_eq_some_imp_pseudoproduct_eq hcomp
    have hcat : A.ran s = A.dom t := A.toPartialCategory.ran_eq_dom_of_comp (by simp [hcomp])
    have hd : A.dom (A.pseudoproduct s t) = A.dom s := by
      rw [hmul]; exact A.toPartialCategory.dom_eq_of_comp?_eq_some hcomp
    have hr : A.ran (A.pseudoproduct s t) = A.ran t := by
      rw [hmul]; exact A.toPartialCategory.ran_eq_of_comp?_eq_some hcomp
    exact ⟨hcat, ⟨hd, hr⟩, hmul⟩

/-- Reconstructing the ample partial category from `S(C)` recovers `C`: `C(S(C)) = C` for
every ample partial category `C`. -/
theorem derivedAmplePartialCategory_toDRSemigroup (C : Type u) (A : AmplePartialCategory C) :
    @derivedAmplePartialCategory C A.toDRSemigroup A.isAmple_toDRSemigroup = A := by
  let _ := A.toDRSemigroup
  let A' := @derivedAmplePartialCategory C A.toDRSemigroup A.isAmple_toDRSemigroup
  have hle : ∀ s t : C, A'.le s t ↔ A.le s t := fun s t ↦
    (derivedAmplePartialCategory_le A.isAmple_toDRSemigroup s t).trans A.toDRSemigroup_leR_iff
  apply AmplePartialCategory.ext
  · funext s t; change A'.comp? s t = A.comp? s t
    rw [derivedAmplePartialCategory_comp?]; exact catTraceComp?_toDRSemigroup_eq A s t
  · funext x; exact derivedAmplePartialCategory_dom A.isAmple_toDRSemigroup x
  · funext x; exact derivedAmplePartialCategory_ran A.isAmple_toDRSemigroup x
  · funext s t; exact propext (hle s t)
  · funext s t; exact propext (by rw [A'.lt_iff_le_not_ge, A.lt_iff_le_not_ge, hle s t, hle t s])

end AmplePartialCategory

/-! ### Ample Functors and Proposition 4.11 -/

/-- A morphism of ample partial categories (*ample functor*): a functor preserving `∘`, `D`, `R`,
the partial order `≤`, and matching terms. -/
@[ext] structure AmpleFunctor {C₁ : Type u} {C₂ : Type v}
    (A₁ : AmplePartialCategory C₁) (A₂ : AmplePartialCategory C₂) where
  /-- Underlying function. -/
  toFun : C₁ → C₂
  /-- Preservation of partial composition `∘`. -/
  map_comp?' : ∀ {x y z : C₁},
    A₁.comp? x y = some z → A₂.comp? (toFun x) (toFun y) = some (toFun z)
  /-- Preservation of domain `D`. -/
  map_dom' : ∀ x : C₁, toFun (A₁.dom x) = A₂.dom (toFun x)
  /-- Preservation of range `R`. -/
  map_ran' : ∀ x : C₁, toFun (A₁.ran x) = A₂.ran (toFun x)
  /-- Monotonicity with respect to `≤`. -/
  map_le' : ∀ {x y : C₁}, A₁.le x y → A₂.le (toFun x) (toFun y)
  /-- Preservation of matching terms. -/
  map_matchingTerm' : ∀ x y : C₁,
    toFun (A₁.matchingTerm x y) = A₂.matchingTerm (toFun x) (toFun y)

namespace AmpleFunctor

section Apply

variable {C₁ : Type u} {C₂ : Type v}
variable {A₁ : AmplePartialCategory C₁} {A₂ : AmplePartialCategory C₂}

/-- Coercion of an ample functor to a function. -/
instance instCoeFun : CoeFun (AmpleFunctor A₁ A₂) (fun _ ↦ C₁ → C₂) where
  coe f := f.toFun

@[simp] lemma mk_apply (f : C₁ → C₂) (hc hd hr hl hm) (x : C₁) :
    (AmpleFunctor.mk f hc hd hr hl hm : AmpleFunctor A₁ A₂) x = f x := by rfl

@[simp] lemma map_comp? (f : AmpleFunctor A₁ A₂) {x y z : C₁} (h : A₁.comp? x y = some z) :
    A₂.comp? (f x) (f y) = some (f z) := f.map_comp?' h

lemma map_comp (f : AmpleFunctor A₁ A₂) {x y : C₁} (h : (A₁.comp? x y).isSome) :
    (A₂.comp? (f x) (f y)).isSome := by
  rcases Option.isSome_iff_exists.mp h with ⟨z, hz⟩; simp [f.map_comp? hz]

@[simp] lemma map_dom (f : AmpleFunctor A₁ A₂) (x : C₁) : f (A₁.dom x) = A₂.dom (f x) :=
  f.map_dom' x

@[simp] lemma map_ran (f : AmpleFunctor A₁ A₂) (x : C₁) : f (A₁.ran x) = A₂.ran (f x) :=
  f.map_ran' x

lemma map_le (f : AmpleFunctor A₁ A₂) {x y : C₁} (h : A₁.le x y) :
    A₂.le (f x) (f y) := f.map_le' h

@[simp] lemma map_matchingTerm (f : AmpleFunctor A₁ A₂) (x y : C₁) :
    f (A₁.matchingTerm x y) = A₂.matchingTerm (f x) (f y) := f.map_matchingTerm' x y

/-- An ample functor preserves the componentwise largest composable pairs
`(x', y') = A₁.largestPair s t`. -/
theorem map_largestPair (f : AmpleFunctor A₁ A₂) (s t : C₁) :
    f (A₁.largestPair s t).1 = (A₂.largestPair (f s) (f t)).1 ∧
      f (A₁.largestPair s t).2 = (A₂.largestPair (f s) (f t)).2 := by
  let s' := (A₁.largestPair s t).1; let t' := (A₁.largestPair s t).2
  let g := f (A₁.matchingTerm s t)
  have hg_eq : g = A₂.matchingTerm (f s) (f t) := f.map_matchingTerm s t
  have hu : A₂.corestrict? (f s) g = some (A₂.largestPair (f s) (f t)).1 := by
    rw [hg_eq]; exact A₂.matchingTerm_corestrict? (f s) (f t)
  have hv : A₂.restrict? g (f t) = some (A₂.largestPair (f s) (f t)).2 := by
    rw [hg_eq]; exact A₂.matchingTerm_restrict? (f s) (f t)
  rcases A₂.corestrict?_eq_some_iff.mp hu with ⟨hu_le, hu_ran⟩
  rcases A₂.restrict?_eq_some_iff.mp hv with ⟨hv_le, hv_dom⟩
  have hfs'_le := f.map_le (A₁.largestPair_left_le s t)
  have hfs'_ran : A₂.ran (f s') = g := by
    rw [← f.map_ran s']
    change f (A₁.ran (A₁.largestPair s t).1) = f (A₁.matchingTerm s t)
    rw [A₁.matchingTerm_def s t]
  have hft'_le := f.map_le (A₁.largestPair_right_le s t)
  have hft'_dom : A₂.dom (f t') = g := by
    rw [← f.map_dom t', ← A₁.matchingTerm_eq_dom s t]
  exact ⟨A₂.atMostOne_corestrict hfs'_le hfs'_ran hu_le hu_ran,
    A₂.atMostOne_restrict hft'_le hft'_dom hv_le hv_dom⟩

/-- If `s' ≤ s` and `t' ≤ t` are the largest sub-elements such that `s' ∘ t'` exists, then
`f s' ≤ f s` and `f t' ≤ f t` are the largest sub-elements such that `f s' ∘ f t'` exists. -/
theorem isGreatest_map_largestPair (f : AmpleFunctor A₁ A₂) {s t s' t' : C₁}
    (hs' : A₁.le s' s) (ht' : A₁.le t' t) (hcomp : (A₁.comp? s' t').isSome)
    (hmax : ∀ {x₁ y₁ : C₁}, A₁.le x₁ s → A₁.le y₁ t → (A₁.comp? x₁ y₁).isSome →
      A₁.le x₁ s' ∧ A₁.le y₁ t') :
    A₂.le (f s') (f s) ∧ A₂.le (f t') (f t) ∧ (A₂.comp? (f s') (f t')).isSome ∧
      ∀ {u₁ v₁ : C₂}, A₂.le u₁ (f s) → A₂.le v₁ (f t) → (A₂.comp? u₁ v₁).isSome →
        A₂.le u₁ (f s') ∧ A₂.le v₁ (f t') := by
  have hpair := A₁.largestPair_eq_of_max hs' ht' hcomp hmax
  have hmap := f.map_largestPair s t
  rw [hpair] at hmap
  refine ⟨f.map_le hs', f.map_le ht', f.map_comp hcomp, fun hu₁ hv₁ huv₁ ↦ ?_⟩
  rw [hmap.1, hmap.2]; exact A₂.largestPair_max hu₁ hv₁ huv₁

/-- Every ample functor preserves the pseudoproduct `⊗`. -/
@[simp] theorem map_pseudoproduct (f : AmpleFunctor A₁ A₂) (s t : C₁) :
    f (A₁.pseudoproduct s t) = A₂.pseudoproduct (f s) (f t) := by
  have hcomp : A₂.comp? (f (A₁.largestPair s t).1) (f (A₁.largestPair s t).2) =
      some (f (A₁.pseudoproduct s t)) := f.map_comp? (A₁.comp?_largestPair_eq_some s t)
  have hmap := f.map_largestPair s t
  rw [hmap.1, hmap.2] at hcomp
  exact (A₂.pseudoproduct_eq_of_comp?_eq_some hcomp).symm

end Apply

/-- Identity ample functor on `A`. -/
def id {C : Type u} (A : AmplePartialCategory C) : AmpleFunctor A A where
  toFun x := x
  map_comp?' h := h
  map_dom' _ := rfl
  map_ran' _ := rfl
  map_le' h := h
  map_matchingTerm' _ _ := rfl

@[simp] lemma id_apply {C : Type u} (A : AmplePartialCategory C) (x : C) :
    AmpleFunctor.id A x = x := by rfl

/-- Composition of ample functors (`g ∘ f`). -/
def comp {C₁ : Type u} {C₂ : Type v} {C₃ : Type w}
    {A₁ : AmplePartialCategory C₁} {A₂ : AmplePartialCategory C₂}
    {A₃ : AmplePartialCategory C₃}
    (g : AmpleFunctor A₂ A₃) (f : AmpleFunctor A₁ A₂) : AmpleFunctor A₁ A₃ where
  toFun x := g (f x)
  map_comp?' h := g.map_comp? (f.map_comp? h)
  map_dom' x := by simp
  map_ran' x := by simp
  map_le' h := g.map_le (f.map_le h)
  map_matchingTerm' x y := by simp

@[simp] lemma comp_apply {C₁ : Type u} {C₂ : Type v} {C₃ : Type w}
    {A₁ : AmplePartialCategory C₁} {A₂ : AmplePartialCategory C₂}
    {A₃ : AmplePartialCategory C₃}
    (g : AmpleFunctor A₂ A₃) (f : AmpleFunctor A₁ A₂) (x : C₁) :
    g.comp f x = g (f x) := by rfl

@[simp] lemma id_comp {C₁ : Type u} {C₂ : Type v}
    {A₁ : AmplePartialCategory C₁} {A₂ : AmplePartialCategory C₂}
    (f : AmpleFunctor A₁ A₂) : (AmpleFunctor.id A₂).comp f = f := by ext x; rfl

@[simp] lemma comp_id {C₁ : Type u} {C₂ : Type v}
    {A₁ : AmplePartialCategory C₁} {A₂ : AmplePartialCategory C₂}
    (f : AmpleFunctor A₁ A₂) : f.comp (AmpleFunctor.id A₁) = f := by ext x; rfl

lemma comp_assoc {C₁ : Type u} {C₂ : Type v} {C₃ : Type w} {C₄ : Type*}
    {A₁ : AmplePartialCategory C₁} {A₂ : AmplePartialCategory C₂}
    {A₃ : AmplePartialCategory C₃} {A₄ : AmplePartialCategory C₄}
    (h : AmpleFunctor A₃ A₄) (g : AmpleFunctor A₂ A₃) (f : AmpleFunctor A₁ A₂) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext x; rfl

end AmpleFunctor

/-! ### Category Isomorphism (Theorem 4.12) -/

section CategoryIsomorphism

open CategoryTheory

/-- Bundled ample DR-semigroup: a type `S : Type u` equipped with a DR-semigroup structure
satisfying the ample conditions. -/
structure AmpleDRSemigroup : Type (u + 1) where
  /-- Underlying set. -/
  carrier : Type u
  /-- DR-semigroup structure. -/
  str : DRSemigroup carrier
  /-- Proof of the ample conditions. -/
  isAmple : @DRSemigroup.IsAmple carrier str

namespace AmpleDRSemigroup

/-- Package `(S, [DRSemigroup S], IsAmple S)` as an `AmpleDRSemigroup`. -/
def of (S : Type u) [instS : DRSemigroup S] (h : DRSemigroup.IsAmple S) : AmpleDRSemigroup.{u} :=
  ⟨S, instS, h⟩

@[simp]
lemma of_carrier (S : Type u) [instS : DRSemigroup S] (h : DRSemigroup.IsAmple S) :
    (of S h).carrier = S := by rfl

/-- Category structure on `AmpleDRSemigroup` with morphisms `DRHom`. -/
instance instCategory : Category.{u, u + 1} AmpleDRSemigroup.{u} where
  Hom S T := @DRHom S.carrier T.carrier S.str T.str
  id S := @DRHom.id S.carrier S.str
  comp {S T U} f g := @DRHom.comp _ _ _ S.str T.str U.str g f
  id_comp {S T} f := @DRHom.comp_id S.carrier T.carrier S.str T.str f
  comp_id {S T} f := @DRHom.id_comp S.carrier T.carrier S.str T.str f
  assoc {S T U V} f g h := (@DRHom.comp_assoc _ _ _ _ S.str T.str U.str V.str h g f).symm

/-- View a categorical morphism `S ⟶ T` in `AmpleDRSemigroup` as a `DRHom`. -/
def homToDRHom {S T : AmpleDRSemigroup.{u}} (f : S ⟶ T) :
    @DRHom S.carrier T.carrier S.str T.str := f

/-- View a `DRHom` between carriers of `AmpleDRSemigroup` objects as a categorical morphism. -/
def drHomToHom {S T : AmpleDRSemigroup.{u}} (f : @DRHom S.carrier T.carrier S.str T.str) :
    S ⟶ T := f

@[simp] lemma drHomToHom_homToDRHom {S T : AmpleDRSemigroup.{u}} (f : S ⟶ T) :
    drHomToHom (homToDRHom f) = f := by rfl

@[simp] lemma homToDRHom_drHomToHom {S T : AmpleDRSemigroup.{u}}
    (f : @DRHom S.carrier T.carrier S.str T.str) :
    homToDRHom (drHomToHom f) = f := by rfl

lemma hom_ext {S T : AmpleDRSemigroup.{u}} {f g : S ⟶ T}
    (h : ∀ x : S.carrier, homToDRHom f x = homToDRHom g x) : f = g :=
  @DRHom.ext S.carrier T.carrier S.str T.str f g (funext h)

@[simp] lemma homToDRHom_id (S : AmpleDRSemigroup.{u}) :
    homToDRHom (𝟙 S) = @DRHom.id S.carrier S.str := by rfl

@[simp] lemma homToDRHom_comp {S T U : AmpleDRSemigroup.{u}} (f : S ⟶ T) (g : T ⟶ U) :
    homToDRHom (f ≫ g) =
      @DRHom.comp _ _ _ S.str T.str U.str (homToDRHom g) (homToDRHom f) := by rfl

end AmpleDRSemigroup

/-- Bundled ample partial category: a type `C : Type u` equipped with an `AmplePartialCategory`
structure. -/
structure AmplePartialCat : Type (u + 1) where
  /-- Underlying set. -/
  carrier : Type u
  /-- Ample partial category structure. -/
  str : AmplePartialCategory carrier

namespace AmplePartialCat

/-- Package `(C, A)` as an `AmplePartialCat`. -/
def of (C : Type u) (A : AmplePartialCategory C) : AmplePartialCat.{u} := ⟨C, A⟩

@[simp] lemma of_carrier (C : Type u) (A : AmplePartialCategory C) :
    (of C A).carrier = C := by rfl

/-- Category structure on `AmplePartialCat` with morphisms `AmpleFunctor`. -/
instance instCategory : Category.{u, u + 1} AmplePartialCat.{u} where
  Hom C₁ C₂ := AmpleFunctor C₁.str C₂.str
  id C₁ := AmpleFunctor.id C₁.str
  comp f g := AmpleFunctor.comp g f
  id_comp f := AmpleFunctor.comp_id f
  comp_id f := AmpleFunctor.id_comp f
  assoc f g h := (AmpleFunctor.comp_assoc h g f).symm

/-- View a categorical morphism `C₁ ⟶ C₂` in `AmplePartialCat` as an `AmpleFunctor`. -/
def homToAmpleFunctor {C₁ C₂ : AmplePartialCat.{u}} (f : C₁ ⟶ C₂) :
    AmpleFunctor C₁.str C₂.str := f

/-- View an `AmpleFunctor` as a categorical morphism in `AmplePartialCat`. -/
def ampleFunctorToHom {C₁ C₂ : AmplePartialCat.{u}} (f : AmpleFunctor C₁.str C₂.str) :
    C₁ ⟶ C₂ := f

@[simp] lemma ampleFunctorToHom_homToAmpleFunctor {C₁ C₂ : AmplePartialCat.{u}} (f : C₁ ⟶ C₂) :
    ampleFunctorToHom (homToAmpleFunctor f) = f := by rfl

@[simp] lemma homToAmpleFunctor_ampleFunctorToHom {C₁ C₂ : AmplePartialCat.{u}}
    (f : AmpleFunctor C₁.str C₂.str) :
    homToAmpleFunctor (ampleFunctorToHom f) = f := by rfl

lemma hom_ext {C₁ C₂ : AmplePartialCat.{u}} {f g : C₁ ⟶ C₂}
    (h : ∀ x : C₁.carrier, homToAmpleFunctor f x = homToAmpleFunctor g x) : f = g :=
  AmpleFunctor.ext (funext h)

@[simp] lemma homToAmpleFunctor_id (C₁ : AmplePartialCat.{u}) :
    homToAmpleFunctor (𝟙 C₁) = AmpleFunctor.id C₁.str := by rfl

@[simp] lemma homToAmpleFunctor_comp {C₁ C₂ C₃ : AmplePartialCat.{u}}
    (f : C₁ ⟶ C₂) (g : C₂ ⟶ C₃) :
    homToAmpleFunctor (f ≫ g) = (homToAmpleFunctor g).comp (homToAmpleFunctor f) := by rfl

end AmplePartialCat

/-- Every DR-semigroup homomorphism between ample DR-semigroups induces an `AmpleFunctor`
between their derived ample partial categories `C(S) → C(T)` with the same underlying map. -/
noncomputable def DRHom.toAmpleFunctor {S : Type u} {T : Type v}
    [DRSemigroup S] [DRSemigroup T]
    (hS : DRSemigroup.IsAmple S) (hT : DRSemigroup.IsAmple T)
    (f : DRHom S T) :
    AmpleFunctor (AmplePartialCategory.derivedAmplePartialCategory S hS)
      (AmplePartialCategory.derivedAmplePartialCategory T hT) where
  toFun := f
  map_comp?' {x y z} hcomp := by
    rw [AmplePartialCategory.derivedAmplePartialCategory_comp?,
      DRSemigroup.catTraceComp?_eq_some_iff, DRSemigroup.catRel_iff,
      DRSemigroup.traceRel_iff] at hcomp ⊢
    rcases hcomp with ⟨hcat, ⟨hd, hr⟩, rfl⟩
    refine ⟨?_, ⟨?_, ?_⟩, (f.map_mul x y).symm⟩
    · rw [← f.map_ran, ← f.map_dom, hcat]
    · rw [← f.map_mul, ← f.map_dom, ← f.map_dom, hd]
    · rw [← f.map_mul, ← f.map_ran, ← f.map_ran, hr]
  map_dom' x := by simp only [AmplePartialCategory.derivedAmplePartialCategory_dom, f.map_dom]
  map_ran' x := by simp only [AmplePartialCategory.derivedAmplePartialCategory_ran, f.map_ran]
  map_le' {x y} hxy := by
    rw [AmplePartialCategory.derivedAmplePartialCategory_le] at hxy ⊢; exact f.map_leR hxy
  map_matchingTerm' x y := by
    simp only [AmplePartialCategory.derivedAmplePartialCategory_matchingTerm,
      f.map_ran, f.map_mul, f.map_dom]

@[simp] lemma DRHom.toAmpleFunctor_apply {S : Type u} {T : Type v}
    [DRSemigroup S] [DRSemigroup T]
    (hS : DRSemigroup.IsAmple S) (hT : DRSemigroup.IsAmple T)
    (f : DRHom S T) (x : S) : f.toAmpleFunctor hS hT x = f x := by rfl

/-- Every `AmpleFunctor` between ample partial categories induces a `DRHom` between their
derived ample DR-semigroups `S(C₁) → S(C₂)` with the same underlying map. -/
noncomputable def AmpleFunctor.toDRHom {C₁ : Type u} {C₂ : Type v}
    {A₁ : AmplePartialCategory C₁} {A₂ : AmplePartialCategory C₂}
    (g : AmpleFunctor A₁ A₂) :
    @DRHom C₁ C₂ A₁.toDRSemigroup A₂.toDRSemigroup :=
  let _ := A₁.toDRSemigroup; let _ := A₂.toDRSemigroup
  { toFun := g
    map_mul' := fun x y ↦ by
      simp only [AmplePartialCategory.toDRSemigroup_mul, g.map_pseudoproduct]
    map_dom' := fun x ↦ by simp only [AmplePartialCategory.toDRSemigroup_dom, g.map_dom]
    map_ran' := fun x ↦ by simp only [AmplePartialCategory.toDRSemigroup_ran, g.map_ran] }

@[simp] lemma AmpleFunctor.toDRHom_apply {C₁ : Type u} {C₂ : Type v}
    {A₁ : AmplePartialCategory C₁} {A₂ : AmplePartialCategory C₂}
    (g : AmpleFunctor A₁ A₂) (x : C₁) : g.toDRHom x = g x := by rfl

/-- The functor `S ↦ C(S)` from ample DR-semigroups to ample partial categories. -/
noncomputable def toAmplePartialCatFunctor :
    AmpleDRSemigroup.{u} ⥤ AmplePartialCat.{u} where
  obj S :=
    ⟨S.carrier, @AmplePartialCategory.derivedAmplePartialCategory S.carrier S.str S.isAmple⟩
  map {S T} f :=
    let _ := S.str; let _ := T.str
    @AmplePartialCat.ampleFunctorToHom
      ⟨S.carrier, @AmplePartialCategory.derivedAmplePartialCategory S.carrier S.str S.isAmple⟩
      ⟨T.carrier, @AmplePartialCategory.derivedAmplePartialCategory T.carrier T.str T.isAmple⟩
      ((AmpleDRSemigroup.homToDRHom f).toAmpleFunctor S.isAmple T.isAmple)
  map_id S := by
    let _ := S.str; apply AmplePartialCat.hom_ext; intro x
    rw [AmplePartialCat.homToAmpleFunctor_ampleFunctorToHom, DRHom.toAmpleFunctor_apply,
      AmpleDRSemigroup.homToDRHom_id, DRHom.id_apply, AmplePartialCat.homToAmpleFunctor_id,
      AmpleFunctor.id_apply]
  map_comp {S T U} f g := by
    let _ := S.str; let _ := T.str; let _ := U.str; apply AmplePartialCat.hom_ext; intro x
    rw [AmplePartialCat.homToAmpleFunctor_ampleFunctorToHom, DRHom.toAmpleFunctor_apply,
      AmpleDRSemigroup.homToDRHom_comp, DRHom.comp_apply, AmplePartialCat.homToAmpleFunctor_comp,
      AmpleFunctor.comp_apply, AmplePartialCat.homToAmpleFunctor_ampleFunctorToHom,
      AmplePartialCat.homToAmpleFunctor_ampleFunctorToHom, DRHom.toAmpleFunctor_apply,
      DRHom.toAmpleFunctor_apply]

lemma toAmplePartialCatFunctor_obj (S : AmpleDRSemigroup.{u}) :
    toAmplePartialCatFunctor.obj S =
      ⟨S.carrier, @AmplePartialCategory.derivedAmplePartialCategory S.carrier S.str S.isAmple⟩ :=
  by rfl

@[simp] lemma toAmplePartialCatFunctor_obj_carrier (S : AmpleDRSemigroup.{u}) :
    (toAmplePartialCatFunctor.obj S).carrier = S.carrier := by rfl

lemma toAmplePartialCatFunctor_map_heq {S T : AmpleDRSemigroup.{u}} (f : S ⟶ T) :
    let _ := S.str; let _ := T.str
    toAmplePartialCatFunctor.map f ≍
      @AmplePartialCat.ampleFunctorToHom
        ⟨S.carrier, @AmplePartialCategory.derivedAmplePartialCategory S.carrier S.str S.isAmple⟩
        ⟨T.carrier, @AmplePartialCategory.derivedAmplePartialCategory T.carrier T.str T.isAmple⟩
        ((AmpleDRSemigroup.homToDRHom f).toAmpleFunctor S.isAmple T.isAmple) :=
  HEq.rfl

/-- The functor `C ↦ S(C)` from ample partial categories to ample DR-semigroups. -/
noncomputable def toAmpleDRSemigroupFunctor :
    AmplePartialCat.{u} ⥤ AmpleDRSemigroup.{u} where
  obj C := ⟨C.carrier, C.str.toDRSemigroup, C.str.isAmple_toDRSemigroup⟩
  map {C₁ C₂} g :=
    @AmpleDRSemigroup.drHomToHom
      ⟨C₁.carrier, C₁.str.toDRSemigroup, C₁.str.isAmple_toDRSemigroup⟩
      ⟨C₂.carrier, C₂.str.toDRSemigroup, C₂.str.isAmple_toDRSemigroup⟩
      (AmplePartialCat.homToAmpleFunctor g).toDRHom
  map_id C := by
    apply AmpleDRSemigroup.hom_ext; intro x
    rw [AmpleDRSemigroup.homToDRHom_drHomToHom, AmpleFunctor.toDRHom_apply,
      AmplePartialCat.homToAmpleFunctor_id, AmpleFunctor.id_apply,
      AmpleDRSemigroup.homToDRHom_id, @DRHom.id_apply C.carrier C.str.toDRSemigroup x]
  map_comp {C₁ C₂ C₃} f g := by
    apply AmpleDRSemigroup.hom_ext; intro x
    rw [AmpleDRSemigroup.homToDRHom_drHomToHom, AmpleFunctor.toDRHom_apply,
      AmplePartialCat.homToAmpleFunctor_comp, AmpleFunctor.comp_apply,
      AmpleDRSemigroup.homToDRHom_comp,
      @DRHom.comp_apply _ _ _ C₁.str.toDRSemigroup C₂.str.toDRSemigroup C₃.str.toDRSemigroup,
      AmpleDRSemigroup.homToDRHom_drHomToHom, AmpleDRSemigroup.homToDRHom_drHomToHom,
      AmpleFunctor.toDRHom_apply, AmpleFunctor.toDRHom_apply]

lemma toAmpleDRSemigroupFunctor_obj (C : AmplePartialCat.{u}) :
    toAmpleDRSemigroupFunctor.obj C =
      ⟨C.carrier, C.str.toDRSemigroup, C.str.isAmple_toDRSemigroup⟩ := by rfl

@[simp] lemma toAmpleDRSemigroupFunctor_obj_carrier (C : AmplePartialCat.{u}) :
    (toAmpleDRSemigroupFunctor.obj C).carrier = C.carrier := by rfl

lemma toAmpleDRSemigroupFunctor_map_heq {C₁ C₂ : AmplePartialCat.{u}} (g : C₁ ⟶ C₂) :
    toAmpleDRSemigroupFunctor.map g ≍
      @AmpleDRSemigroup.drHomToHom
        ⟨C₁.carrier, C₁.str.toDRSemigroup, C₁.str.isAmple_toDRSemigroup⟩
        ⟨C₂.carrier, C₂.str.toDRSemigroup, C₂.str.isAmple_toDRSemigroup⟩
        (AmplePartialCat.homToAmpleFunctor g).toDRHom :=
  HEq.rfl

private lemma functor_map_heq_congr {𝒜 ℬ : Type*} [Category 𝒜] [Category ℬ]
    (F : 𝒜 ⥤ ℬ) {A₁ A₁' A₂ A₂' : 𝒜} (h₁ : A₁ = A₁') (h₂ : A₂ = A₂')
    {u : A₁ ⟶ A₂} {v : A₁' ⟶ A₂'} (huv : u ≍ v) :
    F.map u ≍ F.map v := by
  subst h₁ h₂; cases eq_of_heq huv; rfl

private lemma drHom_heq_of_eq {X₁ X₂ : Type u}
    {E₁ E₁' : DRSemigroup X₁} {E₂ E₂' : DRSemigroup X₂}
    {ha₁ : @DRSemigroup.IsAmple X₁ E₁} {ha₁' : @DRSemigroup.IsAmple X₁ E₁'}
    {ha₂ : @DRSemigroup.IsAmple X₂ E₂} {ha₂' : @DRSemigroup.IsAmple X₂ E₂'}
    (p₁ : E₁ = E₁') (p₂ : E₂ = E₂')
    (u : (⟨X₁, E₁, ha₁⟩ : AmpleDRSemigroup.{u}) ⟶ ⟨X₂, E₂, ha₂⟩)
    (v : (⟨X₁, E₁', ha₁'⟩ : AmpleDRSemigroup.{u}) ⟶ ⟨X₂, E₂', ha₂'⟩)
    (huv : ∀ x : X₁, AmpleDRSemigroup.homToDRHom u x = AmpleDRSemigroup.homToDRHom v x) :
    u ≍ v := by
  subst p₁ p₂; exact heq_of_eq (AmpleDRSemigroup.hom_ext huv)

private lemma ampleFunctor_heq_of_eq {Y₁ Y₂ : Type u}
    {B₁ B₁' : AmplePartialCategory Y₁} {B₂ B₂' : AmplePartialCategory Y₂}
    (p₁ : B₁ = B₁') (p₂ : B₂ = B₂')
    (u : (⟨Y₁, B₁⟩ : AmplePartialCat.{u}) ⟶ ⟨Y₂, B₂⟩)
    (v : (⟨Y₁, B₁'⟩ : AmplePartialCat.{u}) ⟶ ⟨Y₂, B₂'⟩)
    (huv : ∀ x : Y₁,
      AmplePartialCat.homToAmpleFunctor u x = AmplePartialCat.homToAmpleFunctor v x) :
    u ≍ v := by
  subst p₁ p₂; exact heq_of_eq (AmplePartialCat.hom_ext huv)

private lemma drHom_heq_comp_toAmple {S T : AmpleDRSemigroup.{u}} (f : S ⟶ T) :
    (toAmplePartialCatFunctor ⋙ toAmpleDRSemigroupFunctor).map f ≍ f := by
  cases S with | mk C₁ D₁ h₁ => cases T with | mk C₂ D₂ h₂ =>
    let A₁ := @AmplePartialCategory.derivedAmplePartialCategory C₁ D₁ h₁
    let A₂ := @AmplePartialCategory.derivedAmplePartialCategory C₂ D₂ h₂
    let v : (⟨C₁, A₁⟩ : AmplePartialCat.{u}) ⟶ ⟨C₂, A₂⟩ :=
      @AmplePartialCat.ampleFunctorToHom ⟨C₁, A₁⟩ ⟨C₂, A₂⟩
        (@DRHom.toAmpleFunctor C₁ C₂ D₁ D₂ h₁ h₂ (AmpleDRSemigroup.homToDRHom f))
    have hcomp : toAmpleDRSemigroupFunctor.map (toAmplePartialCatFunctor.map f) ≍
        @AmpleDRSemigroup.drHomToHom ⟨C₁, A₁.toDRSemigroup, A₁.isAmple_toDRSemigroup⟩
          ⟨C₂, A₂.toDRSemigroup, A₂.isAmple_toDRSemigroup⟩
          (@AmplePartialCat.homToAmpleFunctor ⟨C₁, A₁⟩ ⟨C₂, A₂⟩ v).toDRHom :=
      (functor_map_heq_congr toAmpleDRSemigroupFunctor
        (toAmplePartialCatFunctor_obj ⟨C₁, D₁, h₁⟩)
        (toAmplePartialCatFunctor_obj ⟨C₂, D₂, h₂⟩)
        (toAmplePartialCatFunctor_map_heq f)).trans (toAmpleDRSemigroupFunctor_map_heq v)
    have hD₁ : A₁.toDRSemigroup = D₁ :=
      @AmplePartialCategory.toDRSemigroup_derivedAmplePartialCategory C₁ D₁ h₁
    have hD₂ : A₂.toDRSemigroup = D₂ :=
      @AmplePartialCategory.toDRSemigroup_derivedAmplePartialCategory C₂ D₂ h₂
    refine hcomp.trans (drHom_heq_of_eq hD₁ hD₂ _ f fun x ↦ ?_)
    rw [AmpleDRSemigroup.homToDRHom_drHomToHom, AmpleFunctor.toDRHom_apply,
      AmplePartialCat.homToAmpleFunctor_ampleFunctorToHom,
      @DRHom.toAmpleFunctor_apply C₁ C₂ D₁ D₂]

private lemma ampleFunctor_heq_comp_toCat {C₁ C₂ : AmplePartialCat.{u}} (g : C₁ ⟶ C₂) :
    (toAmpleDRSemigroupFunctor ⋙ toAmplePartialCatFunctor).map g ≍ g := by
  cases C₁ with | mk X₁ A₁ => cases C₂ with | mk X₂ A₂ =>
    let D₁ := A₁.toDRSemigroup; let D₂ := A₂.toDRSemigroup
    let h₁ := A₁.isAmple_toDRSemigroup; let h₂ := A₂.isAmple_toDRSemigroup
    let v : (⟨X₁, D₁, h₁⟩ : AmpleDRSemigroup.{u}) ⟶ ⟨X₂, D₂, h₂⟩ :=
      @AmpleDRSemigroup.drHomToHom ⟨X₁, D₁, h₁⟩ ⟨X₂, D₂, h₂⟩
        (@AmplePartialCat.homToAmpleFunctor ⟨X₁, A₁⟩ ⟨X₂, A₂⟩ g).toDRHom
    have hcomp : toAmplePartialCatFunctor.map (toAmpleDRSemigroupFunctor.map g) ≍
        @AmplePartialCat.ampleFunctorToHom
          ⟨X₁, @AmplePartialCategory.derivedAmplePartialCategory X₁ D₁ h₁⟩
          ⟨X₂, @AmplePartialCategory.derivedAmplePartialCategory X₂ D₂ h₂⟩
          (@DRHom.toAmpleFunctor X₁ X₂ D₁ D₂ h₁ h₂
            (@AmpleDRSemigroup.homToDRHom ⟨X₁, D₁, h₁⟩ ⟨X₂, D₂, h₂⟩ v)) :=
      (functor_map_heq_congr toAmplePartialCatFunctor
        (toAmpleDRSemigroupFunctor_obj ⟨X₁, A₁⟩) (toAmpleDRSemigroupFunctor_obj ⟨X₂, A₂⟩)
        (toAmpleDRSemigroupFunctor_map_heq g)).trans (toAmplePartialCatFunctor_map_heq v)
    have hA₁ : @AmplePartialCategory.derivedAmplePartialCategory X₁ D₁ h₁ = A₁ :=
      AmplePartialCategory.derivedAmplePartialCategory_toDRSemigroup X₁ A₁
    have hA₂ : @AmplePartialCategory.derivedAmplePartialCategory X₂ D₂ h₂ = A₂ :=
      AmplePartialCategory.derivedAmplePartialCategory_toDRSemigroup X₂ A₂
    refine hcomp.trans (ampleFunctor_heq_of_eq hA₁ hA₂ _ g fun x ↦ ?_)
    rw [AmplePartialCat.homToAmpleFunctor_ampleFunctorToHom,
      @DRHom.toAmpleFunctor_apply X₁ X₂ D₁ D₂, AmpleDRSemigroup.homToDRHom_drHomToHom,
      AmpleFunctor.toDRHom_apply]

/-- Strict mutual inversion on `AmpleDRSemigroup`: `F ⋙ G = 𝟭 AmpleDRSemigroup`. -/
theorem comp_inv_eq_id :
    toAmplePartialCatFunctor.{u} ⋙ toAmpleDRSemigroupFunctor.{u} =
      Functor.id AmpleDRSemigroup.{u} := by
  refine Functor.hext (fun S ↦ ?_) (fun S T f ↦ ?_)
  · cases S with | mk C str h =>
      have hstr : (@AmplePartialCategory.derivedAmplePartialCategory C str h).toDRSemigroup =
          str :=
        @AmplePartialCategory.toDRSemigroup_derivedAmplePartialCategory C str h
      rw [Functor.comp_obj, toAmplePartialCatFunctor_obj, toAmpleDRSemigroupFunctor_obj,
        Functor.id_obj]
      congr 1
  · rw [Functor.id_map]; exact drHom_heq_comp_toAmple f

/-- Strict mutual inversion on `AmplePartialCat`: `G ⋙ F = 𝟭 AmplePartialCat`. -/
theorem inv_comp_eq_id :
    toAmpleDRSemigroupFunctor.{u} ⋙ toAmplePartialCatFunctor.{u} =
      Functor.id AmplePartialCat.{u} := by
  refine Functor.hext (fun C ↦ ?_) (fun C₁ C₂ g ↦ ?_)
  · cases C with | mk X A =>
      have hA : @AmplePartialCategory.derivedAmplePartialCategory X A.toDRSemigroup
          A.isAmple_toDRSemigroup = A :=
        AmplePartialCategory.derivedAmplePartialCategory_toDRSemigroup X A
      rw [Functor.comp_obj, toAmpleDRSemigroupFunctor_obj, toAmplePartialCatFunctor_obj,
        Functor.id_obj]
      exact congrArg (AmplePartialCat.mk X) hA
  · rw [Functor.id_map]; exact ampleFunctor_heq_comp_toCat g

/-- The category of DR-semigroups satisfying the ample conditions is isomorphic in
`Cat.{u, u + 1}` to the category of ample partial categories. -/
noncomputable def catIso :
    Cat.of AmpleDRSemigroup.{u} ≅ Cat.of AmplePartialCat.{u} where
  hom := Functor.toCatHom toAmplePartialCatFunctor.{u}
  inv := Functor.toCatHom toAmpleDRSemigroupFunctor.{u}
  hom_inv_id := by
    apply Cat.ext; rw [Cat.Hom.comp_toFunctor, Cat.Hom.id_toFunctor]; exact comp_inv_eq_id.{u}
  inv_hom_id := by
    apply Cat.ext; rw [Cat.Hom.comp_toFunctor, Cat.Hom.id_toFunctor]; exact inv_comp_eq_id.{u}

@[simp] lemma catIso_hom_toFunctor :
    catIso.{u}.hom.toFunctor = toAmplePartialCatFunctor.{u} := by rfl

@[simp] lemma catIso_inv_toFunctor :
    catIso.{u}.inv.toFunctor = toAmpleDRSemigroupFunctor.{u} := by rfl

end CategoryIsomorphism

end Papers.arxiv_2504_20397

