module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge A. Guccione, Juan J. Guccione,
   Christian Valqui, "Cohomology of linear cycle sets when the adjoint group is finite abelian",
   arXiv:2506.12341, https://arxiv.org/abs/2506.12341, DOI:
   https://doi.org/10.1016/j.jalgebra.2026.05.001. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LeftBrace.Extension
public import PaperLib.GroupTheory.GroupCohomology.Harrison

/-!
# Cochain Complex and Second Cohomology of Linear Cycle Sets

Truncated normalized cochain diagram, total differentials in degrees $1, 2, 3$, second cohomology
$\mathrm{Ho}^2_{\blackdiamond, \Yleft}(H, I)$, extension bijection $\mathrm{Ho}^2_{\blackdiamond,
\Yleft}(H, I) \simeq \mathrm{Ext}_{\blackdiamond, \Yleft}(H; I)$, and standard symmetric cocycle
reduction for a left brace $H$ and trivial ideal $I$.

## Main declarations

- `pointedThreeCochains`, `pointedRightSymmThreeCochains`, `dv12`, `dh12`, `dhD11`,
  `dhD11PaperRaw`, `dhD21`, `d0221`, `totalDiff₁`, `totalDiff₂`, `totalDiff₂_comp_totalDiff₁`.
- `twoCocycles`, `twoCoboundaries`, `CohomologyH2`, `CohomologyH2.mk`, `CohomologyH2Socle`,
  `isExtensionAction_zero_iff`, `pair_neg_mem_twoCocycles_iff_isCrossedProdCocycle`,
  `twoCocycleOfCrossedProd`, `cohomologyH2EquivExtWithActions`.
- `stdSymmCocycleOn`, `exists_stdSymmCocycleOn_add_coboundary`,
  `exists_cohomologous_stdSymmCocycleOn`, `CohomologyH2.exists_mk_eq_stdSymmCocycleOn`.
- `exists_counterexample_dhD11PaperRaw_not_cocycle`, `exists_nontrivial_cohomologyH2`.

## Source correspondence

From `Coh_Linear_Cycle_Sets_Adjoint_Group_Finite_Abelian_21-09-25.tex`:
- Section 1.4, `[1.23]` (`\label{diagrama1}`, lines 481–522) and Remark 1.3 (lines 523–524):
  `pointedThreeCochains`, `pointedRightSymmThreeCochains`, `dv12`, `dh12`, `dhD11`, `dhD21`,
  `d0221`, `totalDiff₁`, `totalDiff₂`, `totalDiff₂_comp_totalDiff₁`, `twoCocycles`,
  `twoCoboundaries`, `CohomologyH2`, `CohomologyH2Socle`, `isExtensionAction_zero_iff`,
  `pair_neg_mem_twoCocycles_iff_isCrossedProdCocycle`, `cohomologyH2EquivExtWithActions`.
- Section 2.1, and Corollary 2.8
  (`\label{basta tomar combinacion de estandar}`, lines 636–652): `stdSymmCocycleOn`,
  `stdSymmCocycleOn_apply`, `stdSymmCocycleOn_apply_single_of_lt`,
  `stdSymmCocycleOn_apply_single_pred`, `stdSymmCocycleOn_apply_disjoint`,
  `exists_cohomologous_stdSymmCocycleOn`, `CohomologyH2.exists_mk_eq_stdSymmCocycleOn`.

## Formalization notes

- Line 509 (and line 1161) prints $(\partial_{\mathrm{h}}^{11} + D_{01}^{11})(t)(h, l)$ with
  $l \blackdiamond t(h)$ instead of $h \blackdiamond t(h)$ (cf. `[1.21]`).
  The true coboundary is `dhD11`; `dhD11PaperRaw`
  transcribes line 509 literally, and `exists_counterexample_dhD11PaperRaw_not_cocycle` disproves
  the total $2$-cocycle equation for `dhD11PaperRaw` on
  $\mathrm{TrivialLeftBrace}(\mathbb{Z}_2 \times \mathbb{Z}_2)$ and $\mathbb{Z}_2 \times
  \mathbb{Z}_2$.
-/

@[expose] public section

open YangBaxter.CycleSet (sigma)

namespace Papers.arxiv_2506_12341

section NormalizedThreeCochains

variable (H I : Type*) [Zero H] [AddGroup I]

/-- Normalized $3$-cochains $\widehat{C}_N^{21}(H, I)$ vanishing whenever any coordinate is $0$. -/
def pointedThreeCochains : AddSubgroup (H × H × H → I) where
  carrier := {f | ∀ x y, f (0, x, y) = 0 ∧ f (x, 0, y) = 0 ∧ f (x, y, 0) = 0}
  zero_mem' _ _ := ⟨rfl, rfl, rfl⟩
  add_mem' ha hb x y := ⟨by simp [(ha x y).1, (hb x y).1], by simp [(ha x y).2.1, (hb x y).2.1],
    by simp [(ha x y).2.2, (hb x y).2.2]⟩
  neg_mem' ha x y := ⟨by simp [(ha x y).1], by simp [(ha x y).2.1], by simp [(ha x y).2.2]⟩
theorem pointedThreeCochains_def : (pointedThreeCochains H I : Set (H × H × H → I)) =
    {f | ∀ x y, f (0, x, y) = 0 ∧ f (x, 0, y) = 0 ∧ f (x, y, 0) = 0} := rfl

/-- Normalized right-symmetric $3$-cochains $\widehat{C}_N^{12}(H, I)$ with $f(h, l, m) =
f(h, m, l)$. -/
def pointedRightSymmThreeCochains : AddSubgroup (H × H × H → I) where
  carrier := {f | (∀ x y, f (0, x, y) = 0 ∧ f (x, 0, y) = 0 ∧ f (x, y, 0) = 0) ∧
    ∀ h l m, f (h, l, m) = f (h, m, l)}
  zero_mem' := ⟨fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ _ ↦ rfl⟩
  add_mem' ha hb := ⟨(pointedThreeCochains H I).add_mem ha.1 hb.1,
    fun h l m ↦ by simp [ha.2 h l m, hb.2 h l m]⟩
  neg_mem' ha := ⟨(pointedThreeCochains H I).neg_mem ha.1, fun h l m ↦ by simp [ha.2 h l m]⟩
theorem pointedRightSymmThreeCochains_def :
    (pointedRightSymmThreeCochains H I : Set (H × H × H → I)) =
      {f | (∀ x y, f (0, x, y) = 0 ∧ f (x, 0, y) = 0 ∧ f (x, y, 0) = 0) ∧
        ∀ h l m, f (h, l, m) = f (h, m, l)} := rfl
/-- Every normalized right-symmetric $3$-cochain is a normalized $3$-cochain. -/
theorem pointedRightSymmThreeCochains_le_pointedThreeCochains :
    pointedRightSymmThreeCochains H I ≤ pointedThreeCochains H I := fun _ hf ↦ hf.1

variable {H I}

@[simp, grind =]
theorem mem_pointedThreeCochains_iff {f : H × H × H → I} : f ∈ pointedThreeCochains H I ↔
    ∀ x y, f (0, x, y) = 0 ∧ f (x, 0, y) = 0 ∧ f (x, y, 0) = 0 := Iff.rfl
@[simp, grind =]
theorem mem_pointedRightSymmThreeCochains_iff {f : H × H × H → I} :
    f ∈ pointedRightSymmThreeCochains H I ↔
      (∀ x y, f (0, x, y) = 0 ∧ f (x, 0, y) = 0 ∧ f (x, y, 0) = 0) ∧
        ∀ h l m, f (h, l, m) = f (h, m, l) := Iff.rfl
end NormalizedThreeCochains

section VerticalDifferential12

/-- Vertical differential $\partial_{\mathrm{v}}^{12}(f)(h, l, m) =
-f(h, m) + f(h, l + m) - f(h, l)$. -/
def dv12 (H I : Type*) [AddCommMonoid H] [AddCommGroup I] :
    AddGroup.pointedTwoCochains H I →+ pointedRightSymmThreeCochains H I :=
  AddMonoidHom.mk'
    (fun f ↦ ⟨fun p ↦ -f.1 (p.1, p.2.2) + f.1 (p.1, p.2.1 + p.2.2) - f.1 (p.1, p.2.1), by
      have hf := AddGroup.mem_pointedTwoCochains_iff.mp f.2
      exact ⟨fun x y ↦ ⟨by simp [(hf y).1, (hf (x + y)).1, (hf x).1], by simp [(hf x).2],
        by simp [(hf x).2]⟩, fun h l m ↦ by dsimp only; rw [add_comm l m]; abel⟩⟩)
    fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by dsimp only [AddSubgroup.coe_add, Pi.add_apply]; abel
@[simp, grind =]
theorem dv12_apply {H I : Type*} [AddCommMonoid H] [AddCommGroup I]
    (f : AddGroup.pointedTwoCochains H I) (h l m : H) :
    (dv12 H I f : H × H × H → I) (h, l, m) = -f.1 (h, m) + f.1 (h, l + m) - f.1 (h, l) := rfl
end VerticalDifferential12

section ActionComplexCohomology
private lemma sigma_zero_left {A : Type*} [LeftBrace A] (b : A) : sigma (0 : A) b = b := by
  rw [LeftBrace.sigma_apply, ← LeftBrace.one_eq_zero, inv_one, LeftBrace.lambda_one_apply]
private lemma sigma_zero_right {A : Type*} [LeftBrace A] (a : A) : sigma a (0 : A) = 0 := by
  rw [LeftBrace.sigma_apply, map_zero]

/-- Literal unamended expression $t(\sigma_h(l)) - h \blackdiamond t(l) -
(l \blackdiamond t(h)) \Yleft \sigma_h(l)$ with $l \blackdiamond t(h)$. -/
def dhD11PaperRaw {H I : Type*} [YangBaxter.CycleSet H] [AddCommGroup I]
    (bd : H → I → I) (yl : I → H → I) (t : H → I) (h l : H) : I :=
  t (sigma h l) - bd h (t l) - yl (bd l (t h)) (sigma h l)
theorem dhD11PaperRaw_def {H I : Type*} [YangBaxter.CycleSet H] [AddCommGroup I]
    (bd : H → I → I) (yl : I → H → I) (t : H → I) :
    dhD11PaperRaw bd yl t = fun h l ↦ t (sigma h l) - bd h (t l) - yl (bd l (t h)) (sigma h l) :=
  rfl
@[simp, grind =]
theorem dhD11PaperRaw_apply {H I : Type*} [YangBaxter.CycleSet H] [AddCommGroup I]
    (bd : H → I → I) (yl : I → H → I) (t : H → I) (h l : H) :
    dhD11PaperRaw bd yl t h l = t (sigma h l) - bd h (t l) - yl (bd l (t h)) (sigma h l) := rfl

variable {H I : Type*} [LeftBrace H] [AddCommGroup I] {bd : H → I → I} {yl : I → H → I}

/-- Horizontal differential $\partial_{\mathrm{h}}^{12}(\beta)(h, l, m) =
\beta(\sigma_h(l), \sigma_h(m)) - h \blackdiamond \beta(l, m)$. -/
def dh12 (hAct : LeftBrace.IsExtensionAction H I bd yl) :
    AddGroup.pointedSymmTwoCochains H I →+ pointedRightSymmThreeCochains H I :=
  AddMonoidHom.mk'
    (fun β ↦ ⟨fun p ↦ β.1 (sigma p.1 p.2.1, sigma p.1 p.2.2) - bd p.1 (β.1 (p.2.1, p.2.2)), by
      have hβ := AddGroup.mem_pointedSymmTwoCochains_iff.mp β.2
      exact ⟨fun x y ↦ ⟨by dsimp only; rw [sigma_zero_left, sigma_zero_left, hAct.bd_zero_left,
          sub_self],
        by dsimp only; rw [sigma_zero_right, (hβ.1 _).1, (hβ.1 y).1, hAct.bd_zero_right, sub_self],
        by dsimp only; rw [sigma_zero_right, (hβ.1 _).2, (hβ.1 y).2, hAct.bd_zero_right, sub_self]⟩,
        fun h l m ↦ by dsimp only; rw [hβ.2 (sigma h l) (sigma h m), hβ.2 l m]⟩⟩)
    fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by
      dsimp only [AddSubgroup.coe_add, Pi.add_apply]; rw [hAct.bd_add]; abel
@[simp, grind =]
theorem dh12_apply (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (β : AddGroup.pointedSymmTwoCochains H I) (h l m : H) :
    (dh12 hAct β : H × H × H → I) (h, l, m) =
      β.1 (sigma h l, sigma h m) - bd h (β.1 (l, m)) := rfl

/-- Combined $1$-coboundary $(\partial_{\mathrm{h}}^{11} + D_{01}^{11})(t)(h, l) =
t(\sigma_h(l)) - h \blackdiamond t(l) - (h \blackdiamond t(h)) \Yleft \sigma_h(l)$. -/
def dhD11 (hAct : LeftBrace.IsExtensionAction H I bd yl) :
    AddGroup.pointedOneCochains H I →+ AddGroup.pointedTwoCochains H I :=
  AddMonoidHom.mk'
    (fun t ↦ ⟨fun p ↦ t.1 (sigma p.1 p.2) - bd p.1 (t.1 p.2) -
        yl (bd p.1 (t.1 p.1)) (sigma p.1 p.2), by
      have ht := AddGroup.mem_pointedOneCochains_iff.mp t.2
      exact fun x ↦ ⟨by dsimp only; rw [sigma_zero_left, ht, hAct.bd_zero_left, hAct.bd_zero_right,
        hAct.yl_zero_left, sub_self, sub_zero],
        by dsimp only; rw [sigma_zero_right, ht, hAct.bd_zero_right, hAct.yl_zero_right, sub_zero,
          sub_zero]⟩⟩)
    fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by
      dsimp only [AddSubgroup.coe_add, Pi.add_apply]
      rw [hAct.bd_add, hAct.bd_add, hAct.yl_add_left]; abel
@[simp, grind =]
theorem dhD11_apply (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (t : AddGroup.pointedOneCochains H I) (h l : H) : (dhD11 hAct t : H × H → I) (h, l) =
      t.1 (sigma h l) - bd h (t.1 l) - yl (bd h (t.1 h)) (sigma h l) := rfl

/-- Combined $2$-differential $(\partial_{\mathrm{h}}^{21} + D_{11}^{21})(f)(h, l, m)$. -/
def dhD21 (hAct : LeftBrace.IsExtensionAction H I bd yl) :
    AddGroup.pointedTwoCochains H I →+ pointedThreeCochains H I :=
  AddMonoidHom.mk'
    (fun f ↦ ⟨fun p ↦ f.1 (sigma p.1 p.2.1, sigma p.1 p.2.2) - f.1 (p.1 + p.2.1, p.2.2) +
        bd (sigma p.1 p.2.1) (f.1 (p.1, p.2.2)) +
        yl (bd (sigma p.1 p.2.1) (f.1 (p.1, p.2.1))) (sigma (p.1 + p.2.1) p.2.2), by
      have hf := AddGroup.mem_pointedTwoCochains_iff.mp f.2
      exact fun x y ↦ ⟨by dsimp only; rw [sigma_zero_left, sigma_zero_left, zero_add, (hf y).1,
        (hf x).1, hAct.bd_zero_right, hAct.yl_zero_left, sub_self, add_zero, add_zero],
        by dsimp only; rw [sigma_zero_right, add_zero, (hf _).1, (hf x).2, hAct.bd_zero_left,
          hAct.bd_zero_right, hAct.yl_zero_left, zero_sub, neg_add_cancel, add_zero],
        by dsimp only; rw [sigma_zero_right, sigma_zero_right, (hf _).2, (hf (x + y)).2, (hf x).2,
          hAct.bd_zero_right, hAct.yl_zero_right, sub_zero, add_zero, add_zero]⟩⟩)
    fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by
      dsimp only [AddSubgroup.coe_add, Pi.add_apply]
      rw [hAct.bd_add, hAct.bd_add, hAct.yl_add_left]; abel
@[simp, grind =]
theorem dhD21_apply (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (f : AddGroup.pointedTwoCochains H I) (h l m : H) :
    (dhD21 hAct f : H × H × H → I) (h, l, m) =
      f.1 (sigma h l, sigma h m) - f.1 (h + l, m) + bd (sigma h l) (f.1 (h, m)) +
        yl (bd (sigma h l) (f.1 (h, l))) (sigma (h + l) m) := rfl

/-- Diagonal differential $D_{02}^{21}(\beta)(h, l, m) =
((h + l) \blackdiamond \beta(h, l)) \Yleft \sigma_{h + l}(m)$. -/
def d0221 (hAct : LeftBrace.IsExtensionAction H I bd yl) :
    AddGroup.pointedSymmTwoCochains H I →+ pointedThreeCochains H I :=
  AddMonoidHom.mk'
    (fun β ↦ ⟨fun p ↦ yl (bd (p.1 + p.2.1) (β.1 (p.1, p.2.1))) (sigma (p.1 + p.2.1) p.2.2), by
      have hβ := AddGroup.mem_pointedSymmTwoCochains_iff.mp β.2
      exact fun x y ↦ ⟨by dsimp only; rw [(hβ.1 x).1, hAct.bd_zero_right, hAct.yl_zero_left],
        by dsimp only; rw [(hβ.1 x).2, hAct.bd_zero_right, hAct.yl_zero_left],
        by dsimp only; rw [sigma_zero_right, hAct.yl_zero_right]⟩⟩)
    fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by
      dsimp only [AddSubgroup.coe_add, Pi.add_apply]; rw [hAct.bd_add, hAct.yl_add_left]
@[simp, grind =]
theorem d0221_apply (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (β : AddGroup.pointedSymmTwoCochains H I) (h l m : H) :
    (d0221 hAct β : H × H × H → I) (h, l, m) =
      yl (bd (h + l) (β.1 (h, l))) (sigma (h + l) m) := rfl

/-- Total differential in degree $1$: $t \mapsto (\partial_{\mathrm{v}}^{02}(t),
(\partial_{\mathrm{h}}^{11} + D_{01}^{11})(t))$. -/
def totalDiff₁ (hAct : LeftBrace.IsExtensionAction H I bd yl) :
    AddGroup.pointedOneCochains H I →+
      AddGroup.pointedSymmTwoCochains H I × AddGroup.pointedTwoCochains H I :=
  AddMonoidHom.prod (AddGroup.trivialCoboundary₁ToSymm H I) (dhD11 hAct)
theorem totalDiff₁_def (hAct : LeftBrace.IsExtensionAction H I bd yl) :
    totalDiff₁ hAct = AddMonoidHom.prod (AddGroup.trivialCoboundary₁ToSymm H I) (dhD11 hAct) := rfl
@[simp, grind =]
theorem totalDiff₁_apply (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (t : AddGroup.pointedOneCochains H I) :
    totalDiff₁ hAct t = (AddGroup.trivialCoboundary₁ToSymm H I t, dhD11 hAct t) := rfl

/-- Total differential in degree $2$: $(\beta, g) \mapsto (\partial_{\mathrm{v}}^{03}(\beta),
\partial_{\mathrm{h}}^{12}(\beta) + \partial_{\mathrm{v}}^{12}(g), D_{02}^{21}(\beta) +
(\partial_{\mathrm{h}}^{21} + D_{11}^{21})(g))$. -/
def totalDiff₂ (hAct : LeftBrace.IsExtensionAction H I bd yl) :
    AddGroup.pointedSymmTwoCochains H I × AddGroup.pointedTwoCochains H I →+
      AddGroup.harrisonThreeCochains H I × pointedRightSymmThreeCochains H I ×
        pointedThreeCochains H I :=
  AddMonoidHom.prod
    ((AddGroup.harrisonCoboundary₂ H I).comp (AddMonoidHom.fst _ _))
    (AddMonoidHom.prod
      ((dh12 hAct).comp (AddMonoidHom.fst _ _) + (dv12 H I).comp (AddMonoidHom.snd _ _))
      ((d0221 hAct).comp (AddMonoidHom.fst _ _) + (dhD21 hAct).comp (AddMonoidHom.snd _ _)))
@[simp, grind =]
theorem totalDiff₂_apply (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (p : AddGroup.pointedSymmTwoCochains H I × AddGroup.pointedTwoCochains H I) :
    totalDiff₂ hAct p = (AddGroup.harrisonCoboundary₂ H I p.1, dh12 hAct p.1 + dv12 H I p.2,
      d0221 hAct p.1 + dhD21 hAct p.2) := rfl

/-- Bidegree $(1, 2)$ component of $d^2 = 0$. -/
theorem dh12_trivialCoboundary₁ToSymm_add_dv12_dhD11
    (hAct : LeftBrace.IsExtensionAction H I bd yl) (t : AddGroup.pointedOneCochains H I) :
    dh12 hAct (AddGroup.trivialCoboundary₁ToSymm H I t) + dv12 H I (dhD11 hAct t) = 0 := by
  ext ⟨h, l, m⟩
  change (dh12 hAct (AddGroup.trivialCoboundary₁ToSymm H I t) : H × H × H → I) (h, l, m) +
    (dv12 H I (dhD11 hAct t) : H × H × H → I) (h, l, m) = 0
  simp only [dh12_apply, dv12_apply, AddGroup.trivialCoboundary₁ToSymm_apply, dhD11_apply,
    LeftBrace.sigma_add_right, hAct.bd_add, hAct.bd_sub, hAct.yl_add_right]; abel

/-- Bidegree $(2, 1)$ component of $d^2 = 0$. -/
theorem d0221_trivialCoboundary₁ToSymm_add_dhD21_dhD11
    (hAct : LeftBrace.IsExtensionAction H I bd yl) (t : AddGroup.pointedOneCochains H I) :
    d0221 hAct (AddGroup.trivialCoboundary₁ToSymm H I t) + dhD21 hAct (dhD11 hAct t) = 0 := by
  ext ⟨h, l, m⟩
  change (d0221 hAct (AddGroup.trivialCoboundary₁ToSymm H I t) : H × H × H → I) (h, l, m) +
    (dhD21 hAct (dhD11 hAct t) : H × H × H → I) (h, l, m) = 0
  simp only [d0221_apply, dhD21_apply, AddGroup.trivialCoboundary₁ToSymm_apply, dhD11_apply]
  rw [hAct.bd_add (h + l), hAct.bd_sub (h + l), hAct.yl_add_left, hAct.yl_sub_left,
    hAct.bd_add_left h l (t.1 l), hAct.bd_add_left h l (t.1 h), hAct.bd_add_left h l (t.1 m),
    LeftBrace.sigma_add_left h l m, hAct.bd_sub (sigma h l), hAct.bd_sub (sigma h l),
    hAct.bd_sub (sigma h l), hAct.bd_sub (sigma h l), hAct.yl_sub_left, hAct.yl_sub_left,
    hAct.yl_bd_sigma (sigma h l) (sigma h m) (bd h (t.1 h))]; abel

/-- Total cochain-complex identity $d^2 = 0$: `(totalDiff₂ hAct).comp (totalDiff₁ hAct) = 0`. -/
theorem totalDiff₂_comp_totalDiff₁ (hAct : LeftBrace.IsExtensionAction H I bd yl) :
    (totalDiff₂ hAct).comp (totalDiff₁ hAct) = 0 := by
  ext t : 1
  simp only [AddMonoidHom.comp_apply, totalDiff₁_apply, totalDiff₂_apply, AddMonoidHom.zero_apply,
    AddGroup.harrisonCoboundary₂_trivialCoboundary₁ToSymm,
    dh12_trivialCoboundary₁ToSymm_add_dv12_dhD11,
    d0221_trivialCoboundary₁ToSymm_add_dhD21_dhD11]; rfl
/-- Total cochain-complex identity applied to $t$: $d^2(t) = 0$. -/
@[grind =]
theorem totalDiff₂_totalDiff₁ (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (t : AddGroup.pointedOneCochains H I) : totalDiff₂ hAct (totalDiff₁ hAct t) = 0 :=
  DFunLike.congr_fun (totalDiff₂_comp_totalDiff₁ hAct) t

private lemma eq_of_sub_eq {A : Type*} [AddCommGroup A] {a b c d : A} (h : c = d)
    (hab : a - b = d - c) : a = b := sub_eq_zero.mp (hab.trans (sub_eq_zero.mpr h.symm))

/-- Subgroup of normalized total $2$-cocycles $\ker(\mathrm{totalDiff}_2)$. -/
def twoCocycles (hAct : LeftBrace.IsExtensionAction H I bd yl) :
    AddSubgroup (AddGroup.pointedSymmTwoCochains H I × AddGroup.pointedTwoCochains H I) :=
  (totalDiff₂ hAct).ker
theorem twoCocycles_def (hAct : LeftBrace.IsExtensionAction H I bd yl) :
    twoCocycles hAct = (totalDiff₂ hAct).ker := rfl
@[simp, grind =]
theorem mem_twoCocycles_iff {hAct : LeftBrace.IsExtensionAction H I bd yl}
    {p : AddGroup.pointedSymmTwoCochains H I × AddGroup.pointedTwoCochains H I} :
    p ∈ twoCocycles hAct ↔ AddGroup.harrisonCoboundary₂ H I p.1 = 0 ∧
      dh12 hAct p.1 + dv12 H I p.2 = 0 ∧ d0221 hAct p.1 + dhD21 hAct p.2 = 0 := by
  change totalDiff₂ hAct p = 0 ↔ _; rw [totalDiff₂_apply, Prod.ext_iff, Prod.ext_iff]; rfl

/-- Total $2$-cocycle equations for a signed pair $(\beta, -f)$. -/
theorem pair_neg_mem_twoCocycles_iff {hAct : LeftBrace.IsExtensionAction H I bd yl}
    {β : AddGroup.pointedSymmTwoCochains H I} {f : AddGroup.pointedTwoCochains H I} :
    (β, -f) ∈ twoCocycles hAct ↔ AddGroup.harrisonCoboundary₂ H I β = 0 ∧
      dh12 hAct β = dv12 H I f ∧ dhD21 hAct f = d0221 hAct β := by
  rw [mem_twoCocycles_iff, map_neg, map_neg, add_neg_eq_zero, add_neg_eq_zero,
    eq_comm (a := d0221 hAct β)]

/-- Every total $1$-coboundary `totalDiff₁ hAct t` is a total $2$-cocycle. -/
theorem totalDiff₁_mem_twoCocycles (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (t : AddGroup.pointedOneCochains H I) : totalDiff₁ hAct t ∈ twoCocycles hAct :=
  totalDiff₂_totalDiff₁ hAct t

/-- Subgroup of normalized total $2$-coboundaries inside `twoCocycles hAct`. -/
def twoCoboundaries (hAct : LeftBrace.IsExtensionAction H I bd yl) :
    AddSubgroup (twoCocycles hAct) := (totalDiff₁ hAct).range.comap (twoCocycles hAct).subtype
theorem twoCoboundaries_def (hAct : LeftBrace.IsExtensionAction H I bd yl) :
    twoCoboundaries hAct = (totalDiff₁ hAct).range.comap (twoCocycles hAct).subtype := rfl
@[simp, grind =]
theorem mem_twoCoboundaries_iff {hAct : LeftBrace.IsExtensionAction H I bd yl}
    {z : twoCocycles hAct} : z ∈ twoCoboundaries hAct ↔ z.1 ∈ (totalDiff₁ hAct).range := Iff.rfl

/-- Second cohomology group $\mathrm{Ho}^2_{\blackdiamond, \Yleft}(H, I)$. -/
def CohomologyH2 (hAct : LeftBrace.IsExtensionAction H I bd yl) : Type _ :=
  twoCocycles hAct ⧸ twoCoboundaries hAct
theorem cohomologyH2_def (hAct : LeftBrace.IsExtensionAction H I bd yl) :
    CohomologyH2 hAct = (twoCocycles hAct ⧸ twoCoboundaries hAct) := rfl
/-- Additive commutative group structure on `CohomologyH2 hAct`. -/
instance instAddCommGroupCohomologyH2 (hAct : LeftBrace.IsExtensionAction H I bd yl) :
    AddCommGroup (CohomologyH2 hAct) :=
  inferInstanceAs (AddCommGroup (twoCocycles hAct ⧸ twoCoboundaries hAct))
/-- Finiteness of `CohomologyH2 hAct` for finite $H$ and $I$. -/
instance instFiniteCohomologyH2 [Finite H] [Finite I]
    (hAct : LeftBrace.IsExtensionAction H I bd yl) : Finite (CohomologyH2 hAct) :=
  inferInstanceAs (Finite (twoCocycles hAct ⧸ twoCoboundaries hAct))

/-- Canonical quotient homomorphism from `twoCocycles hAct` onto `CohomologyH2 hAct`. -/
def CohomologyH2.mk {hAct : LeftBrace.IsExtensionAction H I bd yl} :
    twoCocycles hAct →+ CohomologyH2 hAct := QuotientAddGroup.mk' (twoCoboundaries hAct)
theorem CohomologyH2.mk_def {hAct : LeftBrace.IsExtensionAction H I bd yl} :
    CohomologyH2.mk (hAct := hAct) = QuotientAddGroup.mk' (twoCoboundaries hAct) := rfl
/-- Surjectivity of `CohomologyH2.mk`. -/
theorem CohomologyH2.mk_surjective {hAct : LeftBrace.IsExtensionAction H I bd yl} :
    Function.Surjective (CohomologyH2.mk (hAct := hAct)) := QuotientAddGroup.mk'_surjective _
@[simp, grind =]
theorem CohomologyH2.mk_eq_zero_iff {hAct : LeftBrace.IsExtensionAction H I bd yl}
    (z : twoCocycles hAct) : CohomologyH2.mk z = 0 ↔ z.1 ∈ (totalDiff₁ hAct).range :=
  QuotientAddGroup.eq_zero_iff z
@[simp, grind =]
theorem CohomologyH2.mk_eq_mk_iff {hAct : LeftBrace.IsExtensionAction H I bd yl}
    (z₁ z₂ : twoCocycles hAct) :
    CohomologyH2.mk z₁ = CohomologyH2.mk z₂ ↔ z₁.1 - z₂.1 ∈ (totalDiff₁ hAct).range := by
  rw [← sub_eq_zero, ← map_sub, CohomologyH2.mk_eq_zero_iff, AddSubgroup.coe_sub]

/-- Socle-extension second cohomology $\mathrm{Ho}^2_{\blackdiamond}(H, I) :=
\mathrm{Ho}^2_{\blackdiamond, 0}(H, I)$. -/
abbrev CohomologyH2Socle (hAct : LeftBrace.IsExtensionAction H I bd 0) : Type _ :=
  CohomologyH2 hAct

/-- Characterization of admissible extension actions when $\Yleft = 0$. -/
theorem isExtensionAction_zero_iff : LeftBrace.IsExtensionAction H I bd 0 ↔
    (∀ l h y, bd (l * h) y = bd h (bd l y)) ∧ (∀ h y z, bd h (y + z) = bd h y + bd h z) ∧
      (∀ y, bd 0 y = y) := by
  rw [LeftBrace.isExtensionAction_iff]
  refine ⟨fun h ↦ h.2.2.1, fun h ↦ ⟨fun _ _ _ ↦ (add_zero 0).symm, fun _ _ _ ↦ (add_zero 0).symm,
    h, fun h' _ _ ↦ ?_⟩⟩
  change (0 : I) = bd h' 0 + 0; rw [add_zero]
  exact (map_zero (AddMonoidHom.mk' (bd h') (h.2.1 h'))).symm

/-- Equivalence between $(\beta, -f) \in \mathrm{twoCocycles}(hAct)$ and
`LeftBrace.IsCrossedProdCocycle` for $(\beta, f)$. -/
theorem pair_neg_mem_twoCocycles_iff_isCrossedProdCocycle
    {hAct : LeftBrace.IsExtensionAction H I bd yl}
    {β : AddGroup.pointedSymmTwoCochains H I} {f : AddGroup.pointedTwoCochains H I} :
    (β, -f) ∈ twoCocycles hAct ↔
      LeftBrace.IsCrossedProdCocycle bd yl (fun h l ↦ β.1 (h, l)) (fun h l ↦ f.1 (h, l)) := by
  have hβ := AddGroup.mem_pointedSymmTwoCochains_iff.mp β.2
  rw [pair_neg_mem_twoCocycles_iff, LeftBrace.isCrossedProdCocycle_iff]
  refine ⟨fun ⟨hv, h12, h21⟩ ↦ ⟨fun h l m ↦
      eq_of_sub_eq ((AddGroup.mem_harrisonTwoCocycles_iff.mp hv) h l m) (by abel),
    ⟨fun h ↦ (hβ.1 h).2, fun h ↦ (hβ.1 h).1⟩, hβ.2, fun h l m ↦ ?_, fun h l m ↦ ?_⟩,
    fun ⟨hassoc, _, _, hadd, hsig⟩ ↦ ⟨AddGroup.mem_harrisonTwoCocycles_iff.mpr fun h l m ↦
      eq_of_sub_eq (hassoc h l m) (by abel), ?_, ?_⟩⟩
  · exact eq_of_sub_eq (congrFun (congrArg Subtype.val h12) (h, l, m))
      (by dsimp only [dh12_apply, dv12_apply]; abel)
  · rw [← LeftBrace.sigma_add_left h l m]
    exact eq_of_sub_eq (congrFun (congrArg Subtype.val h21) (h, l, m))
      (by dsimp only [dhD21_apply, d0221_apply]; abel)
  · ext ⟨h, l, m⟩; change β.1 (sigma h l, sigma h m) - bd h (β.1 (l, m)) =
      -f.1 (h, m) + f.1 (h, l + m) - f.1 (h, l)
    exact eq_of_sub_eq (hadd h l m) (by abel)
  · ext ⟨h, l, m⟩
    change f.1 (sigma h l, sigma h m) - f.1 (h + l, m) + bd (sigma h l) (f.1 (h, m)) +
      yl (bd (sigma h l) (f.1 (h, l))) (sigma (h + l) m) =
      yl (bd (h + l) (β.1 (h, l))) (sigma (h + l) m)
    have hsig' := hsig h l m; rw [← LeftBrace.sigma_add_left h l m] at hsig'
    exact eq_of_sub_eq hsig' (by abel)

/-- Extract `LeftBrace.IsCrossedProdCocycle` for $(\beta, -g)$ from `z : twoCocycles hAct`. -/
theorem isCrossedProdCocycle_of_twoCocycle {hAct : LeftBrace.IsExtensionAction H I bd yl}
    (z : twoCocycles hAct) : LeftBrace.IsCrossedProdCocycle bd yl (fun h l ↦ z.1.1.1 (h, l))
      (fun h l ↦ (-z.1.2).1 (h, l)) :=
  pair_neg_mem_twoCocycles_iff_isCrossedProdCocycle.mp (by simpa only [neg_neg] using z.2)

/-- Package `LeftBrace.IsCrossedProdCocycle` $(\beta, f)$ as $(\beta, -f) \in
\mathrm{twoCocycles}(hAct)$. -/
def twoCocycleOfCrossedProd (hAct : LeftBrace.IsExtensionAction H I bd yl)
    {β f : H → H → I} (hCoc : LeftBrace.IsCrossedProdCocycle bd yl β f) : twoCocycles hAct :=
  ⟨(⟨fun p ↦ β p.1 p.2, AddGroup.mem_pointedSymmTwoCochains_iff.mpr
      ⟨fun x ↦ ⟨hCoc.beta_zero_left x, hCoc.beta_zero_right x⟩, hCoc.beta_comm⟩⟩,
    -⟨fun p ↦ f p.1 p.2, AddGroup.mem_pointedTwoCochains_iff.mpr
      fun x ↦ ⟨hCoc.f_zero_left hAct x, hCoc.f_zero_right hAct x⟩⟩),
    pair_neg_mem_twoCocycles_iff_isCrossedProdCocycle.mpr hCoc⟩
theorem twoCocycleOfCrossedProd_def (hAct : LeftBrace.IsExtensionAction H I bd yl)
    {β f : H → H → I} (hCoc : LeftBrace.IsCrossedProdCocycle bd yl β f) :
    ((twoCocycleOfCrossedProd hAct hCoc).1.1.1, (twoCocycleOfCrossedProd hAct hCoc).1.2.1) =
      (fun p ↦ β p.1 p.2, -(fun p ↦ f p.1 p.2)) := rfl
@[simp, grind =]
theorem twoCocycleOfCrossedProd_fst_apply (hAct : LeftBrace.IsExtensionAction H I bd yl)
    {β f : H → H → I} (hCoc : LeftBrace.IsCrossedProdCocycle bd yl β f) (h l : H) :
    (twoCocycleOfCrossedProd hAct hCoc).1.1.1 (h, l) = β h l := rfl
@[simp, grind =]
theorem twoCocycleOfCrossedProd_snd_apply (hAct : LeftBrace.IsExtensionAction H I bd yl)
    {β f : H → H → I} (hCoc : LeftBrace.IsCrossedProdCocycle bd yl β f) (h l : H) :
    (twoCocycleOfCrossedProd hAct hCoc).1.2.1 (h, l) = -f h l := rfl
end ActionComplexCohomology

section ExtensionBijection
universe u
variable {H I : Type u} [LeftBrace H] [AddCommGroup I] {bd : H → I → I} {yl : I → H → I}

private lemma crossedProd_equiv_iff_sub_mem_range_totalDiff₁
    (hAct : LeftBrace.IsExtensionAction H I bd yl) (z₁ z₂ : twoCocycles hAct) :
    (LeftBrace.CrossedProd.toExtension hAct (isCrossedProdCocycle_of_twoCocycle z₁)).Equiv
        (LeftBrace.CrossedProd.toExtension hAct (isCrossedProdCocycle_of_twoCocycle z₂)) ↔
      z₁.1 - z₂.1 ∈ (totalDiff₁ hAct).range := by
  rw [LeftBrace.crossedProd_equiv_iff]
  refine ⟨fun ⟨φ, hφ0, hβ, hf⟩ ↦ ⟨⟨φ, AddGroup.mem_pointedOneCochains_iff.mpr hφ0⟩,
    Prod.ext (by ext ⟨h, l⟩; change φ l - φ (h + l) + φ h = z₁.1.1.1 (h, l) - z₂.1.1.1 (h, l)
                 rw [← hβ h l]; abel) ?_⟩, fun ⟨t, ht⟩ ↦ ?_⟩
  · ext ⟨h, l⟩; change φ (sigma h l) - bd h (φ l) - yl (bd h (φ h)) (sigma h l) =
      z₁.1.2.1 (h, l) - z₂.1.2.1 (h, l)
    exact eq_of_sub_eq (hf h l).symm (by dsimp only [AddSubgroup.coe_neg, Pi.neg_apply]; abel)
  · refine ⟨t.1, AddGroup.mem_pointedOneCochains_iff.mp t.2, fun h l ↦ ?_, fun h l ↦ ?_⟩
    · have ht1 : t.1 l - t.1 (h + l) + t.1 h = z₁.1.1.1 (h, l) - z₂.1.1.1 (h, l) :=
        congrFun (congrArg Subtype.val (congrArg Prod.fst ht)) (h, l)
      rw [← ht1]; abel
    · exact eq_of_sub_eq (congrFun (congrArg Subtype.val (congrArg Prod.snd ht)) (h, l)).symm
        (by dsimp only [totalDiff₁_apply, dhD11_apply, AddSubgroup.coe_sub, Prod.snd_sub,
          AddSubgroup.coe_neg, Pi.sub_apply, Pi.neg_apply]; abel)

/-- Canonical bijection $\mathrm{Ho}^2_{\blackdiamond, \Yleft}(H, I) \simeq
\mathrm{Ext}_{\blackdiamond, \Yleft}(H; I)$ classifying extensions inducing
$(\blackdiamond, \Yleft)$. -/
noncomputable def cohomologyH2EquivExtWithActions (hAct : LeftBrace.IsExtensionAction H I bd yl) :
    CohomologyH2 hAct ≃ LeftBrace.ExtWithActions H I bd yl :=
  let F : CohomologyH2 hAct → LeftBrace.ExtWithActions H I bd yl := fun c ↦
    Quotient.liftOn' c
      (fun z ↦ LeftBrace.ExtWithActions.mk
        (LeftBrace.CrossedProd.toExtension hAct (isCrossedProdCocycle_of_twoCocycle z))
        (LeftBrace.CrossedProd.toExtension_inducesActions hAct
          (isCrossedProdCocycle_of_twoCocycle z)))
      (by intro z₁ z₂ hrel
          have hmk : CohomologyH2.mk z₁ = CohomologyH2.mk z₂ := Quotient.sound' hrel
          exact LeftBrace.ExtWithActions.mk_eq_mk_iff.mpr
            ((crossedProd_equiv_iff_sub_mem_range_totalDiff₁ hAct z₁ z₂).mpr
              ((CohomologyH2.mk_eq_mk_iff z₁ z₂).mp hmk)))
  Equiv.ofBijective F <| by
    refine ⟨fun c₁ c₂ heq ↦ ?_, LeftBrace.ExtWithActions.ind
      (motive := fun q ↦ ∃ a, F a = q) fun E hInd ↦ ?_⟩
    · obtain ⟨z₁, rfl⟩ := CohomologyH2.mk_surjective c₁
      obtain ⟨z₂, rfl⟩ := CohomologyH2.mk_surjective c₂
      exact (CohomologyH2.mk_eq_mk_iff z₁ z₂).mpr
        ((crossedProd_equiv_iff_sub_mem_range_totalDiff₁ hAct z₁ z₂).mp
          (LeftBrace.ExtWithActions.mk_eq_mk_iff.mp heq))
    · rcases LeftBrace.exists_equiv_crossedProd E hInd with ⟨β, f, hCoc, heqv⟩
      let z := twoCocycleOfCrossedProd hAct hCoc
      refine ⟨CohomologyH2.mk z, LeftBrace.ExtWithActions.mk_eq_mk_iff.mpr ?_⟩
      have hEqExt : LeftBrace.CrossedProd.toExtension hAct (isCrossedProdCocycle_of_twoCocycle z) =
          LeftBrace.CrossedProd.toExtension hInd.isExtensionAction hCoc := by
        have hf : (fun h l ↦ (-z.1.2).1 (h, l)) = f := funext fun h ↦ funext fun l ↦ neg_neg (f h l)
        have hA : hAct = hInd.isExtensionAction := Subsingleton.elim _ _; subst hA; congr
      rw [hEqExt]; exact LeftBrace.Extension.equiv_equivalence.symm heqv
@[simp, grind =]
theorem cohomologyH2EquivExtWithActions_mk (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (z : twoCocycles hAct) : cohomologyH2EquivExtWithActions hAct (CohomologyH2.mk z) =
      LeftBrace.ExtWithActions.mk
        (LeftBrace.CrossedProd.toExtension hAct (isCrossedProdCocycle_of_twoCocycle z))
        (LeftBrace.CrossedProd.toExtension_inducesActions hAct
          (isCrossedProdCocycle_of_twoCocycle z)) := rfl
@[simp, grind =]
theorem cohomologyH2EquivExtWithActions_symm_mk_crossedProd
    (hAct : LeftBrace.IsExtensionAction H I bd yl) {β f : H → H → I}
    (hCoc : LeftBrace.IsCrossedProdCocycle bd yl β f) :
    (cohomologyH2EquivExtWithActions hAct).symm
        (LeftBrace.ExtWithActions.mk (LeftBrace.CrossedProd.toExtension hAct hCoc)
          (LeftBrace.CrossedProd.toExtension_inducesActions hAct hCoc)) =
      CohomologyH2.mk (twoCocycleOfCrossedProd hAct hCoc) := by
  apply (cohomologyH2EquivExtWithActions hAct).injective
  rw [Equiv.apply_symm_apply, cohomologyH2EquivExtWithActions_mk,
    LeftBrace.ExtWithActions.mk_eq_mk_iff]
  let z := twoCocycleOfCrossedProd hAct hCoc
  have hEq : LeftBrace.CrossedProd.toExtension hAct (isCrossedProdCocycle_of_twoCocycle z) =
      LeftBrace.CrossedProd.toExtension hAct hCoc := by
    have hf : (fun h l ↦ (-z.1.2).1 (h, l)) = f := funext fun h ↦ funext fun l ↦ neg_neg (f h l)
    congr
  rw [hEq]; exact LeftBrace.Extension.equiv_equivalence.refl _

end ExtensionBijection

section StdSymmCocycleOn

variable {H I : Type*} [AddCommMonoid H] [AddCommGroup I] {n : ℕ} {d : Fin n → ℕ}

/-- Standard symmetric Harrison $2$-cocycle $\alpha_{\gamma_1, \dots, \gamma_n}$ transported along
$e_{\mathrm{add}} : (\prod_{i : \mathrm{Fin}\,n} \mathbb{Z}/d_i\mathbb{Z}) \simeq_+ H$
($d_i \ge 2$). -/
def stdSymmCocycleOn (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i) :
    (Fin n → I) →+ AddGroup.harrisonTwoCocycles H I :=
  (AddGroup.harrisonTwoCocyclesComap eAdd.symm.toAddMonoidHom).comp (AddGroup.stdSymmCocycle d hd)
theorem stdSymmCocycleOn_def (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i) :
    stdSymmCocycleOn (I := I) eAdd hd =
      (AddGroup.harrisonTwoCocyclesComap eAdd.symm.toAddMonoidHom).comp
        (AddGroup.stdSymmCocycle d hd) := rfl
@[simp, grind =]
theorem stdSymmCocycleOn_apply (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (γ : Fin n → I) (h l : H) : (stdSymmCocycleOn eAdd hd γ).1.1 (h, l) =
      ∑ i : Fin n, if d i ≤ (eAdd.symm h i).val + (eAdd.symm l i).val then γ i else 0 :=
  AddGroup.stdSymmCocycle_apply d hd γ (eAdd.symm h) (eAdd.symm l)

/-- Evaluation of `stdSymmCocycleOn` on two elements supported in cyclic summand $i$. -/
theorem stdSymmCocycleOn_apply_single (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (γ : Fin n → I) (i : Fin n) (a b : ZMod (d i)) :
    (stdSymmCocycleOn eAdd hd γ).1.1
        (eAdd (Pi.single (M := fun j ↦ ZMod (d j)) i a),
          eAdd (Pi.single (M := fun j ↦ ZMod (d j)) i b)) =
      if d i ≤ a.val + b.val then γ i else 0 := by
  change (AddGroup.stdSymmCocycle d hd γ).1.1 (eAdd.symm (eAdd _), eAdd.symm (eAdd _)) = _
  rw [eAdd.symm_apply_apply, eAdd.symm_apply_apply, AddGroup.stdSymmCocycle_apply_single]

/-- `stdSymmCocycleOn` vanishes on `(eAdd (Pi.single i a), eAdd (Pi.single i b))` when
`a.val + b.val < d i`. -/
theorem stdSymmCocycleOn_apply_single_of_lt (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (γ : Fin n → I) (i : Fin n) {a b : ZMod (d i)} (hab : a.val + b.val < d i) :
    (stdSymmCocycleOn eAdd hd γ).1.1
      (eAdd (Pi.single (M := fun j ↦ ZMod (d j)) i a),
        eAdd (Pi.single (M := fun j ↦ ZMod (d j)) i b)) = 0 := by
  rw [stdSymmCocycleOn_apply_single]; simp [not_le.mpr hab]

/-- `stdSymmCocycleOn` evaluates to `γ i` on `(e_i, (d i - 1) • e_i)`. -/
theorem stdSymmCocycleOn_apply_single_pred (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (γ : Fin n → I) (i : Fin n) :
    (stdSymmCocycleOn eAdd hd γ).1.1
      (eAdd (Pi.single (M := fun j ↦ ZMod (d j)) i (1 : ZMod (d i))),
        eAdd (Pi.single (M := fun j ↦ ZMod (d j)) i ((d i - 1 : ℕ) : ZMod (d i)))) = γ i := by
  change (AddGroup.stdSymmCocycle d hd γ).1.1 (eAdd.symm (eAdd _), eAdd.symm (eAdd _)) = γ i
  rw [eAdd.symm_apply_apply, eAdd.symm_apply_apply, AddGroup.stdSymmCocycle_apply_single_pred]

/-- `stdSymmCocycleOn` vanishes on pairs `(h, l)` with disjoint supports across `eAdd.symm`. -/
theorem stdSymmCocycleOn_apply_disjoint (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (γ : Fin n → I) {h l : H}
    (hdisj : ∀ i, eAdd.symm h i = 0 ∨ eAdd.symm l i = 0) :
    (stdSymmCocycleOn eAdd hd γ).1.1 (h, l) = 0 :=
  AddGroup.stdSymmCocycle_apply_disjoint d hd γ hdisj

/-- Every Harrison $2$-cocycle on $H$ differs from `stdSymmCocycleOn eAdd hd γ` by a trivial-action
$1$-coboundary when $e_{\mathrm{add}} : (\prod_i \mathbb{Z}/d_i\mathbb{Z}) \simeq_+ H$ ($d_i \ge
2$). -/
theorem exists_stdSymmCocycleOn_add_coboundary (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (β : AddGroup.harrisonTwoCocycles H I) :
    ∃ (γ : Fin n → I) (t : AddGroup.pointedOneCochains H I),
      β.1 = (stdSymmCocycleOn eAdd hd γ).1 + AddGroup.trivialCoboundary₁ToSymm H I t := by
  let β₀ := AddGroup.harrisonTwoCocyclesComap eAdd.toAddMonoidHom β
  obtain ⟨γ, t₀, ht₀⟩ := AddGroup.exists_stdSymmCocycle_add_coboundary d hd β₀
  refine ⟨γ, ⟨fun x ↦ t₀.1 (eAdd.symm x), by
    rw [AddGroup.mem_pointedOneCochains_iff, map_zero]
    exact AddGroup.mem_pointedOneCochains_iff.mp t₀.2⟩, ?_⟩
  ext ⟨h, l⟩
  have hβ : β₀.1.1 (eAdd.symm h, eAdd.symm l) = β.1.1 (h, l) := by
    change β.1.1 (eAdd (eAdd.symm h), eAdd (eAdd.symm l)) = _
    rw [eAdd.apply_symm_apply, eAdd.apply_symm_apply]
  change β.1.1 (h, l) = (AddGroup.stdSymmCocycle d hd γ).1.1 (eAdd.symm h, eAdd.symm l) +
    (t₀.1 (eAdd.symm l) - t₀.1 (eAdd.symm (h + l)) + t₀.1 (eAdd.symm h))
  rw [← hβ, map_add eAdd.symm h l]
  simpa only [AddSubgroup.coe_add, Pi.add_apply, AddGroup.trivialCoboundary₁ToSymm_apply] using
    congrFun (congrArg Subtype.val ht₀) (eAdd.symm h, eAdd.symm l)

end StdSymmCocycleOn

section StandardCocycleReduction

variable {H I : Type*} [LeftBrace H] [AddCommGroup I] {bd : H → I → I} {yl : I → H → I}

/-- Every total $2$-cocycle $z$ on $H$ with $e_{\mathrm{add}} : (\prod_i \mathbb{Z}/d_i\mathbb{Z})
\simeq_+ H$ ($d_i \ge 2$) is cohomologous to $(\alpha_{\gamma_1, \dots, \gamma_n}, -f)$. -/
theorem exists_cohomologous_stdSymmCocycleOn (hAct : LeftBrace.IsExtensionAction H I bd yl)
    {n : ℕ} {d : Fin n → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (z : twoCocycles hAct) :
    ∃ (γ : Fin n → I) (f : AddGroup.pointedTwoCochains H I)
      (t : AddGroup.pointedOneCochains H I)
      (hcoc : ((stdSymmCocycleOn eAdd hd γ).1, -f) ∈ twoCocycles hAct),
      z.1 = ((stdSymmCocycleOn eAdd hd γ).1, -f) + totalDiff₁ hAct t ∧
        CohomologyH2.mk z = CohomologyH2.mk ⟨((stdSymmCocycleOn eAdd hd γ).1, -f), hcoc⟩ := by
  obtain ⟨γ, t, hβ⟩ := exists_stdSymmCocycleOn_add_coboundary eAdd hd
    ⟨z.1.1, (mem_twoCocycles_iff.mp z.2).1⟩
  let f : AddGroup.pointedTwoCochains H I := dhD11 hAct t - z.1.2
  have hdecomp : z.1 = ((stdSymmCocycleOn eAdd hd γ).1, -f) + totalDiff₁ hAct t :=
    Prod.ext hβ (by change z.1.2 = -(dhD11 hAct t - z.1.2) + dhD11 hAct t; abel)
  have hcoc : ((stdSymmCocycleOn eAdd hd γ).1, -f) ∈ twoCocycles hAct := by
    rw [eq_sub_of_add_eq hdecomp.symm]
    exact (twoCocycles hAct).sub_mem z.2 (totalDiff₁_mem_twoCocycles hAct t)
  exact ⟨γ, f, t, hcoc, hdecomp,
    (CohomologyH2.mk_eq_mk_iff _ _).mpr ⟨t, by rw [hdecomp, add_sub_cancel_left]⟩⟩

/-- Every class in $\mathrm{Ho}^2_{\blackdiamond, \Yleft}(H, I)$ is represented by a total
$2$-cocycle $(\alpha_{\gamma_1, \dots, \gamma_n}, -f)$ when $e_{\mathrm{add}} : (\prod_i
\mathbb{Z}/d_i\mathbb{Z}) \simeq_+ H$ ($d_i \ge 2$). -/
theorem CohomologyH2.exists_mk_eq_stdSymmCocycleOn (hAct : LeftBrace.IsExtensionAction H I bd yl)
    {n : ℕ} {d : Fin n → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (c : CohomologyH2 hAct) :
    ∃ (γ : Fin n → I) (f : AddGroup.pointedTwoCochains H I)
      (hcoc : ((stdSymmCocycleOn eAdd hd γ).1, -f) ∈ twoCocycles hAct),
      c = CohomologyH2.mk ⟨((stdSymmCocycleOn eAdd hd γ).1, -f), hcoc⟩ := by
  obtain ⟨z, rfl⟩ := CohomologyH2.mk_surjective c
  obtain ⟨γ, f, _, hcoc, _, hmk⟩ := exists_cohomologous_stdSymmCocycleOn hAct eAdd hd z
  exact ⟨γ, f, hcoc, hmk⟩

end StandardCocycleReduction

section Witnesses

/-- Counterexample refuting `dhD11PaperRaw` on $H = \mathrm{TrivialLeftBrace}(\mathbb{Z}_2 \times
\mathbb{Z}_2)$ and $I = \mathbb{Z}_2 \times \mathbb{Z}_2$ at $((1, 0), (0, 1), (1, 0))$. -/
theorem exists_counterexample_dhD11PaperRaw_not_cocycle :
    ∃ (bd : TrivialLeftBrace (ZMod 2 × ZMod 2) → (ZMod 2 × ZMod 2) → ZMod 2 × ZMod 2)
      (yl : (ZMod 2 × ZMod 2) → TrivialLeftBrace (ZMod 2 × ZMod 2) → ZMod 2 × ZMod 2)
      (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod 2 × ZMod 2))
        (ZMod 2 × ZMod 2) bd yl)
      (t : AddGroup.pointedOneCochains (TrivialLeftBrace (ZMod 2 × ZMod 2)) (ZMod 2 × ZMod 2))
      (gRaw : AddGroup.pointedTwoCochains (TrivialLeftBrace (ZMod 2 × ZMod 2)) (ZMod 2 × ZMod 2)),
      (∀ h l, gRaw.1 (h, l) = dhD11PaperRaw bd yl t.1 h l) ∧
        (d0221 hAct (AddGroup.trivialCoboundary₁ToSymm _ _ t) + dhD21 hAct gRaw).1
          (TrivialLeftBrace.ofAdd (1, 0), TrivialLeftBrace.ofAdd (0, 1),
            TrivialLeftBrace.ofAdd (1, 0)) ≠ 0 ∧
        (AddGroup.trivialCoboundary₁ToSymm _ _ t, gRaw) ∉ twoCocycles hAct := by
  let V := ZMod 2 × ZMod 2; let H := TrivialLeftBrace V
  let bd : H → V → V := fun h v ↦ if h.toAdd.1 = 0 then v else (v.2, v.1)
  let yl : V → H → V := fun v h ↦ (h.toAdd.1 * v.2, h.toAdd.1 * (v.1 + v.2))
  have htriv : ∀ a b : H, sigma a b = b :=
    (LeftBrace.isTrivial_iff_forall_sigma_eq H).mp TrivialLeftBrace.isTrivial
  have hAct : LeftBrace.IsExtensionAction H V bd yl := by
    rw [LeftBrace.isExtensionAction_iff]
    refine ⟨fun y z ⟨h⟩ ↦ by revert y z h; decide,
      fun y ⟨h⟩ ⟨l⟩ ↦ by
        change ((h + l).1 * y.2, (h + l).1 * (y.1 + y.2)) = _; revert y h l; decide,
      ⟨fun ⟨l⟩ ⟨h⟩ y ↦ by change (if (l + h).1 = 0 then y else _) = _; revert l h y; decide,
        fun ⟨h⟩ y z ↦ by revert h y z; decide, fun _ ↦ rfl⟩,
      fun ⟨h⟩ ⟨l⟩ y ↦ by rw [htriv]; revert h l y; decide⟩
  let t : AddGroup.pointedOneCochains H V := ⟨fun h ↦ h.toAdd, rfl⟩
  let gRaw : AddGroup.pointedTwoCochains H V :=
    ⟨fun p ↦ dhD11PaperRaw bd yl t.1 p.1 p.2, AddGroup.mem_pointedTwoCochains_iff.mpr fun ⟨x⟩ ↦ by
      simp only [dhD11PaperRaw_apply, htriv]; revert x; decide⟩
  have hne : (d0221 hAct (AddGroup.trivialCoboundary₁ToSymm H V t) + dhD21 hAct gRaw).1
      (TrivialLeftBrace.ofAdd (1, 0), TrivialLeftBrace.ofAdd (0, 1),
        TrivialLeftBrace.ofAdd (1, 0)) ≠ 0 := by
    let e₁ : H := TrivialLeftBrace.ofAdd (1, 0); let e₂ : H := TrivialLeftBrace.ofAdd (0, 1)
    change (d0221 hAct (AddGroup.trivialCoboundary₁ToSymm H V t) : H × H × H → V) (e₁, e₂, e₁) +
      (dhD21 hAct gRaw : H × H × H → V) (e₁, e₂, e₁) ≠ 0
    simp only [d0221_apply, dhD21_apply, AddGroup.trivialCoboundary₁ToSymm_apply, htriv]
    change yl (bd (e₁ + e₂) (t.1 e₂ - t.1 (e₁ + e₂) + t.1 e₁)) e₁ +
      (dhD11PaperRaw bd yl t.1 e₂ e₁ - dhD11PaperRaw bd yl t.1 (e₁ + e₂) e₁ +
        bd e₂ (dhD11PaperRaw bd yl t.1 e₁ e₁) + yl (bd e₂ (dhD11PaperRaw bd yl t.1 e₁ e₂)) e₁) ≠ 0
    simp only [dhD11PaperRaw_apply, htriv]; decide
  exact ⟨bd, yl, hAct, t, gRaw, fun _ _ ↦ rfl, hne, fun hmem ↦
    hne (congrFun (congrArg Subtype.val (mem_twoCocycles_iff.mp hmem).2.2) _)⟩

/-- Positive non-vacuity witness: nontrivial carriers $H, I$ with nontrivial `CohomologyH2 hAct`. -/
theorem exists_nontrivial_cohomologyH2 :
    ∃ (H I : Type) (instH : LeftBrace H) (instI : AddCommGroup I)
      (bd : H → I → I) (yl : I → H → I)
      (hAct : @LeftBrace.IsExtensionAction H I instH instI bd yl),
      Nontrivial H ∧ Nontrivial I ∧ Nontrivial (CohomologyH2 hAct) := by
  let H := TrivialLeftBrace (ZMod 2)
  have htriv : ∀ a b : H, sigma a b = b :=
    (LeftBrace.isTrivial_iff_forall_sigma_eq H).mp TrivialLeftBrace.isTrivial
  have hAct : LeftBrace.IsExtensionAction H (ZMod 2) (fun _ y ↦ y) 0 :=
    isExtensionAction_zero_iff.mpr ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩
  let β : AddGroup.pointedSymmTwoCochains H (ZMod 2) :=
    ⟨fun p ↦ p.1.toAdd * p.2.toAdd, AddGroup.mem_pointedSymmTwoCochains_iff.mpr
      ⟨fun ⟨x⟩ ↦ ⟨zero_mul x, mul_zero x⟩, fun x y ↦ mul_comm x.toAdd y.toAdd⟩⟩
  have hcoc : (β, (0 : AddGroup.pointedTwoCochains H (ZMod 2))) ∈ twoCocycles hAct :=
    mem_twoCocycles_iff.mpr ⟨AddGroup.mem_harrisonTwoCocycles_iff.mpr fun ⟨h⟩ ⟨l⟩ ⟨m⟩ ↦ by
        change l * m - (h + l) * m + h * (l + m) - h * l = 0; revert h l m; decide,
      by rw [map_zero, add_zero]; ext ⟨h, l, m⟩
         change β.1 (sigma h l, sigma h m) - β.1 (l, m) = 0; rw [htriv, htriv, sub_self],
      by rw [map_zero, add_zero]; ext ⟨_, _, _⟩; rfl⟩
  refine ⟨H, ZMod 2, inferInstance, inferInstance, fun _ y ↦ y, 0, hAct,
    TrivialLeftBrace.instNontrivial, ⟨⟨0, 1, by decide⟩⟩,
    ⟨⟨CohomologyH2.mk ⟨(β, 0), hcoc⟩, 0, fun h0 ↦ ?_⟩⟩⟩
  rcases (CohomologyH2.mk_eq_zero_iff _).mp h0 with ⟨t, ht⟩
  let e : H := TrivialLeftBrace.ofAdd 1
  have he : (AddGroup.trivialCoboundary₁ToSymm H (ZMod 2) t).1 (e, e) = β.1 (e, e) :=
    congrFun (congrArg Subtype.val (congrArg Prod.fst ht)) (e, e)
  rw [AddGroup.trivialCoboundary₁ToSymm_apply, show e + e = 0 from TrivialLeftBrace.ext (by decide),
    AddGroup.mem_pointedOneCochains_iff.mp t.2] at he
  have hval : t.1 e - 0 + t.1 e = (1 : ZMod 2) := he
  revert hval; generalize t.1 e = x; intro hval; revert x hval; decide

/-- Negative membership witness: on $\mathbb{Z}/3\mathbb{Z}$, some $3$-cochain is not normalized. -/
theorem exists_not_mem_pointedThreeCochains :
    ∃ f : ZMod 3 × ZMod 3 × ZMod 3 → ZMod 3, f ∉ pointedThreeCochains (ZMod 3) (ZMod 3) :=
  ⟨fun _ ↦ 1, fun hf ↦ by
    have h0 : (1 : ZMod 3) = 0 := ((mem_pointedThreeCochains_iff.mp hf) 0 0).1; revert h0; decide⟩

/-- Separation witness: some normalized $3$-cochain on $\mathbb{Z}/3\mathbb{Z}$ is not
right-symmetric. -/
theorem exists_pointedThreeCochain_not_mem_pointedRightSymmThreeCochains :
    ∃ f : ZMod 3 × ZMod 3 × ZMod 3 → ZMod 3,
      f ∈ pointedThreeCochains (ZMod 3) (ZMod 3) ∧
        f ∉ pointedRightSymmThreeCochains (ZMod 3) (ZMod 3) := by
  let f : ZMod 3 × ZMod 3 × ZMod 3 → ZMod 3 :=
    fun p ↦ if p.1 = 1 ∧ p.2.1 = 1 ∧ p.2.2 = 2 then 1 else 0
  refine ⟨f, mem_pointedThreeCochains_iff.mpr fun _ _ ↦ by
    simp [f, show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide], fun hf2 ↦ ?_⟩
  have hsym := (mem_pointedRightSymmThreeCochains_iff.mp hf2).2 1 1 2
  simp [f, show (2 : ZMod 3) ≠ 1 by decide] at hsym

/-- Negative cocycle witness: on nontrivial carriers, some normalized degree-$2$ cochain pair is not
a total $2$-cocycle. -/
theorem exists_not_mem_twoCocycles :
    ∃ (H I : Type) (instH : LeftBrace H) (instI : AddCommGroup I)
      (bd : H → I → I) (yl : I → H → I)
      (hAct : @LeftBrace.IsExtensionAction H I instH instI bd yl)
      (p : AddGroup.pointedSymmTwoCochains H I × AddGroup.pointedTwoCochains H I),
      Nontrivial H ∧ Nontrivial I ∧ p ∉ twoCocycles hAct := by
  obtain ⟨bd, yl, hAct, _, gRaw, _, _, hnot⟩ := exists_counterexample_dhD11PaperRaw_not_cocycle
  exact ⟨_, _, inferInstance, inferInstance, bd, yl, hAct, (_, gRaw),
    TrivialLeftBrace.instNontrivial, inferInstance, hnot⟩

end Witnesses

end Papers.arxiv_2506_12341
