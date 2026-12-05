module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Assalé Adjé, "On the Maximization of Real
   Sequences", arXiv:2506.18409 (v2), https://arxiv.org/abs/2506.18409v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.UnitInterval

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc

/-!
# The Function Space `Ω([0, 1])`, Lattice Structure, and Unit-Interval Inverses

This module formalizes the function space `Ω([0, 1])` of strictly increasing continuous functions
on `[0, 1]`, its lattice operations, unit-interval inverses, finite-family extrema, range
intersections, and inverse comparison properties from Sections 2.2 and 3.3.1 of Assalé Adjé,
*On the Maximization of Real Sequences* (`arXiv:2506.18409v2`).

## Main declarations

* `Papers.arxiv_2506_18409.OmegaUnit` — continuous strictly increasing maps `[0, 1] → ℝ`,
  with endpoint evaluators `atZero`, `atOne`, real-function constructor `ofRealFun`, and `Lattice`
  instance.
* `Papers.arxiv_2506_18409.OmegaUnit.invFun` — unit-interval inverse on `[f(0), f(1)]`, with
  `invFun_mem_Icc`, `apply_invFun`, `invFun_apply`, `invFun_strictMonoOn`, `invFun_le_iff_le`, and
  `le_invFun_iff_le`.
* `Papers.arxiv_2506_18409.imfSet`, `imfPair`, `infFamily`, `supFamily`, `underIndexSet`,
  `overIndexSet` — range intersections, finite-family pointwise extrema, and active index sets.
* `Papers.arxiv_2506_18409.lt_iff_atZero_lt_of_imfPair_eq_empty`,
  `le_iff_invFun_le_of_imfPair_nonempty`, `infFamily_invFun_eq`, `supFamily_invFun_eq` — the
  inverse comparison lemma (`invcompare`).

## Source correspondence

* Space `\Omega([0,1])` and inverse `h^{-1}` on `[h(0), h(1)]` — `OmegaUnit`, `OmegaUnit.invFun`.
* Range intersections `I_{[0,1]}` — `imfSet`, `imfPair`.
* Finite-family extrema `\underline{h}_I`, `\overline{h}_I` and active index sets
  `\underline{I}(y)`, `\overline{I}(z)` — `infFamily`, `supFamily`, `underIndexSet`, `overIndexSet`.
* `invcompare` (1) — `lt_iff_atZero_lt_of_imfPair_eq_empty`,
  `forall_lt_iff_atZero_lt_of_imfPair_eq_empty`.
* `invcompare` (2) — `le_iff_invFun_le_of_imfPair_nonempty`.
* `invcompare` (3) — `infFamily_invFun_eq`, `supFamily_invFun_eq`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_18409

open Set

/-- The space `Ω([0, 1])` of strictly increasing continuous real functions on `[0, 1]`. -/
structure OmegaUnit where
  /-- Underlying function on `[0, 1]`. -/
  toFun : Set.Icc (0 : ℝ) 1 → ℝ
  /-- Strict monotonicity on `[0, 1]`. -/
  strictMono : StrictMono toFun
  /-- Continuity on `[0, 1]`. -/
  continuous : Continuous toFun

namespace OmegaUnit

instance : CoeFun OmegaUnit (fun _ ↦ Set.Icc (0 : ℝ) 1 → ℝ) :=
  ⟨OmegaUnit.toFun⟩

/-- Extensionality for `OmegaUnit` functions. -/
@[ext]
theorem ext {f g : OmegaUnit} (h : ∀ x, f x = g x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

/-- The value of `f ∈ Ω([0, 1])` at `0`. -/
def atZero (f : OmegaUnit) : ℝ :=
  f ⟨0, left_mem_Icc.mpr zero_le_one⟩

/-- Definition lemma for `atZero`. -/
theorem atZero_def (f : OmegaUnit) : f.atZero = f ⟨0, left_mem_Icc.mpr zero_le_one⟩ :=
  rfl

/-- The value of `f ∈ Ω([0, 1])` at `1`. -/
def atOne (f : OmegaUnit) : ℝ :=
  f ⟨1, right_mem_Icc.mpr zero_le_one⟩

/-- Definition lemma for `atOne`. -/
theorem atOne_def (f : OmegaUnit) : f.atOne = f ⟨1, right_mem_Icc.mpr zero_le_one⟩ :=
  rfl

/-- Strict endpoint inequality `f(0) < f(1)` for `f ∈ Ω([0, 1])`. -/
theorem atZero_lt_atOne (f : OmegaUnit) : f.atZero < f.atOne :=
  f.strictMono (Subtype.mk_lt_mk.mpr zero_lt_one)

/-- Non-strict endpoint inequality `f(0) ≤ f(1)` for `f ∈ Ω([0, 1])`. -/
theorem atZero_le_atOne (f : OmegaUnit) : f.atZero ≤ f.atOne :=
  f.atZero_lt_atOne.le

/-- Every value `f x` for `x ∈ [0, 1]` lies in `[f(0), f(1)]`. -/
theorem apply_mem_Icc (f : OmegaUnit) (x : Set.Icc (0 : ℝ) 1) :
    f x ∈ Set.Icc f.atZero f.atOne :=
  ⟨f.strictMono.monotone (Subtype.mk_le_mk.mpr x.2.1),
    f.strictMono.monotone (Subtype.mk_le_mk.mpr x.2.2)⟩

/-- Constructing an element of `Ω([0, 1])` from a real function `ℝ → ℝ` that is strictly
increasing and continuous on `[0, 1]`. -/
def ofRealFun (f : ℝ → ℝ) (hm : StrictMonoOn f (Set.Icc 0 1))
    (hc : ContinuousOn f (Set.Icc 0 1)) : OmegaUnit where
  toFun x := f x.1
  strictMono := fun _ _ hxy ↦ hm (Subtype.coe_prop _) (Subtype.coe_prop _) hxy
  continuous := hc.comp_continuous continuous_subtype_val Subtype.coe_prop

/-- Evaluation lemma for `ofRealFun`. -/
@[simp, grind =]
theorem ofRealFun_apply (f : ℝ → ℝ) (hm : StrictMonoOn f (Set.Icc 0 1))
    (hc : ContinuousOn f (Set.Icc 0 1)) (x : Set.Icc (0 : ℝ) 1) :
    ofRealFun f hm hc x = f x.1 :=
  rfl

/-- Endpoint at `0` for `ofRealFun`. -/
@[simp]
theorem ofRealFun_atZero (f : ℝ → ℝ) (hm : StrictMonoOn f (Set.Icc 0 1))
    (hc : ContinuousOn f (Set.Icc 0 1)) :
    (ofRealFun f hm hc).atZero = f 0 :=
  rfl

/-- Endpoint at `1` for `ofRealFun`. -/
@[simp]
theorem ofRealFun_atOne (f : ℝ → ℝ) (hm : StrictMonoOn f (Set.Icc 0 1))
    (hc : ContinuousOn f (Set.Icc 0 1)) :
    (ofRealFun f hm hc).atOne = f 1 :=
  rfl

instance : PartialOrder OmegaUnit where
  le f g := ∀ x, f x ≤ g x
  le_refl _ _ := le_rfl
  le_trans _ _ _ hfg hgh x := (hfg x).trans (hgh x)
  le_antisymm _ _ hfg hgf := ext fun x ↦ le_antisymm (hfg x) (hgf x)

/-- Pointwise characterization of `≤` on `Ω([0, 1])`. -/
@[simp, grind =]
theorem le_iff {f g : OmegaUnit} : f ≤ g ↔ ∀ x, f x ≤ g x :=
  Iff.rfl

instance : Lattice OmegaUnit where
  inf f g :=
    { toFun := fun x ↦ min (f x) (g x)
      strictMono := fun _ _ hxy ↦
        lt_min ((f.strictMono hxy).trans_le' (min_le_left _ _))
          ((g.strictMono hxy).trans_le' (min_le_right _ _))
      continuous := f.continuous.min g.continuous }
  sup f g :=
    { toFun := fun x ↦ max (f x) (g x)
      strictMono := fun _ _ hxy ↦
        max_lt ((f.strictMono hxy).trans_le (le_max_left _ _))
          ((g.strictMono hxy).trans_le (le_max_right _ _))
      continuous := f.continuous.max g.continuous }
  inf_le_left _ _ _ := min_le_left _ _
  inf_le_right _ _ _ := min_le_right _ _
  le_inf _ _ _ haf hag x := le_min (haf x) (hag x)
  le_sup_left _ _ _ := le_max_left _ _
  le_sup_right _ _ _ := le_max_right _ _
  sup_le _ _ _ haf hag x := max_le (haf x) (hag x)

/-- Pointwise evaluation of `f ⊓ g`. -/
@[simp, grind =]
theorem inf_apply (f g : OmegaUnit) (x : Set.Icc (0 : ℝ) 1) :
    (f ⊓ g) x = min (f x) (g x) :=
  rfl

/-- Pointwise evaluation of `f ⊔ g`. -/
@[simp, grind =]
theorem sup_apply (f g : OmegaUnit) (x : Set.Icc (0 : ℝ) 1) :
    (f ⊔ g) x = max (f x) (g x) :=
  rfl

/-- Value of `f ⊓ g` at `0`. -/
@[simp]
theorem inf_atZero (f g : OmegaUnit) : (f ⊓ g).atZero = min f.atZero g.atZero :=
  rfl

/-- Value of `f ⊓ g` at `1`. -/
@[simp]
theorem inf_atOne (f g : OmegaUnit) : (f ⊓ g).atOne = min f.atOne g.atOne :=
  rfl

/-- Value of `f ⊔ g` at `0`. -/
@[simp]
theorem sup_atZero (f g : OmegaUnit) : (f ⊔ g).atZero = max f.atZero g.atZero :=
  rfl

/-- Value of `f ⊔ g` at `1`. -/
@[simp]
theorem sup_atOne (f g : OmegaUnit) : (f ⊔ g).atOne = max f.atOne g.atOne :=
  rfl

/-- Strict monotonicity yields endpoint comparison `f(0) ≤ g(0)` and `f(1) ≤ g(1)` from `f ≤ g`. -/
theorem atZero_le_of_le {f g : OmegaUnit} (h : f ≤ g) : f.atZero ≤ g.atZero :=
  h _

/-- Endpoint comparison at `1` from `f ≤ g`. -/
theorem atOne_le_of_le {f g : OmegaUnit} (h : f ≤ g) : f.atOne ≤ g.atOne :=
  h _

/-! ### Unit-interval inverse `invFun` -/

/-- The inverse on `[0, 1]` of `f ∈ Ω([0, 1])`, defined for `y ∈ ℝ` as
`sSup {x ∈ [0, 1] | f(x) ≤ y}`. On `[f(0), f(1)]`, this is the true inverse of `f`. -/
noncomputable def invFun (f : OmegaUnit) (y : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, f ⟨x, hx⟩ ≤ y}

/-- Definition lemma for `invFun`. -/
theorem invFun_def (f : OmegaUnit) (y : ℝ) :
    f.invFun y = sSup {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, f ⟨x, hx⟩ ≤ y} :=
  rfl

private theorem invFun_sublevel_nonempty {f : OmegaUnit} {y : ℝ} (hy0 : f.atZero ≤ y) :
    {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, f ⟨x, hx⟩ ≤ y}.Nonempty :=
  ⟨0, left_mem_Icc.mpr zero_le_one, hy0⟩

private theorem invFun_sublevel_bddAbove (f : OmegaUnit) (y : ℝ) :
    BddAbove {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, f ⟨x, hx⟩ ≤ y} :=
  ⟨1, fun _ ⟨hx, _⟩ ↦ hx.2⟩

/-- For `y ∈ [f(0), f(1)]`, `f.invFun y ∈ [0, 1]`. -/
theorem invFun_mem_Icc {f : OmegaUnit} {y : ℝ} (hy : y ∈ Set.Icc f.atZero f.atOne) :
    f.invFun y ∈ Set.Icc (0 : ℝ) 1 := by
  have hne : {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, f ⟨x, hx⟩ ≤ y}.Nonempty :=
    invFun_sublevel_nonempty hy.1
  have hbdd : BddAbove {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, f ⟨x, hx⟩ ≤ y} :=
    invFun_sublevel_bddAbove f y
  refine ⟨le_csSup_of_le hbdd ⟨left_mem_Icc.mpr zero_le_one, hy.1⟩ le_rfl, ?_⟩
  exact csSup_le hne fun _ ⟨hx, _⟩ ↦ hx.2

/-- Surjectivity of `f ∈ Ω([0, 1])` onto `[f(0), f(1)]` via the Intermediate Value Theorem. -/
private theorem exists_apply_eq_of_mem_Icc {f : OmegaUnit} {y : ℝ}
    (hy : y ∈ Set.Icc f.atZero f.atOne) :
    ∃ x : Set.Icc (0 : ℝ) 1, f x = y := by
  let g : ℝ → ℝ := Set.IccExtend (zero_le_one (α := ℝ)) f.toFun
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (continuous_IccExtend_iff.mpr f.continuous).continuousOn
  have hg0 : g 0 = f.atZero := by
    simp [g, atZero_def]
  have hg1 : g 1 = f.atOne := by
    simp [g, atOne_def]
  have hy_img : y ∈ g '' Set.Icc 0 1 := by
    refine intermediate_value_Icc zero_le_one hg_cont ?_
    rwa [hg0, hg1]
  obtain ⟨x, hx, hgx⟩ := hy_img
  refine ⟨⟨x, hx⟩, ?_⟩
  simpa [g, Set.IccExtend_of_mem _ _ hx] using hgx

/-- For `y ∈ [f(0), f(1)]`, `f ⟨f.invFun y, ...⟩ = y`. -/
@[simp]
theorem apply_invFun {f : OmegaUnit} {y : ℝ} (hy : y ∈ Set.Icc f.atZero f.atOne) :
    f ⟨f.invFun y, invFun_mem_Icc hy⟩ = y := by
  obtain ⟨x0, hx0⟩ := exists_apply_eq_of_mem_Icc hy
  have hS_eq :
      sSup {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, f ⟨x, hx⟩ ≤ y} = x0.1 := by
    apply le_antisymm
    · refine csSup_le (invFun_sublevel_nonempty hy.1) ?_
      rintro x ⟨hx, hfx⟩
      have hle : (⟨x, hx⟩ : Set.Icc (0 : ℝ) 1) ≤ x0 := by
        rw [← f.strictMono.le_iff_le, hx0]
        exact hfx
      exact hle
    · exact le_csSup (invFun_sublevel_bddAbove f y) ⟨x0.2, hx0.le⟩
  have hsub : (⟨f.invFun y, invFun_mem_Icc hy⟩ : Set.Icc (0 : ℝ) 1) = x0 :=
    Subtype.ext hS_eq
  rw [hsub, hx0]

/-- Left inverse property: `f.invFun (f x) = x.1` for every `x ∈ [0, 1]`. -/
@[simp]
theorem invFun_apply (f : OmegaUnit) (x : Set.Icc (0 : ℝ) 1) :
    f.invFun (f x) = x.1 := by
  have hy : f x ∈ Set.Icc f.atZero f.atOne := f.apply_mem_Icc x
  have hfx : f ⟨f.invFun (f x), invFun_mem_Icc hy⟩ = f x := apply_invFun hy
  have hinj := f.strictMono.injective hfx
  exact congrArg Subtype.val hinj

/-- Value of `f.invFun` at `f(0)` is `0`. -/
@[simp]
theorem invFun_atZero (f : OmegaUnit) : f.invFun f.atZero = 0 :=
  f.invFun_apply ⟨0, left_mem_Icc.mpr zero_le_one⟩

/-- Value of `f.invFun` at `f(1)` is `1`. -/
@[simp]
theorem invFun_atOne (f : OmegaUnit) : f.invFun f.atOne = 1 :=
  f.invFun_apply ⟨1, right_mem_Icc.mpr zero_le_one⟩

/-- Strict monotonicity of `f.invFun` on `[f(0), f(1)]`. -/
theorem invFun_strictMonoOn (f : OmegaUnit) :
    StrictMonoOn f.invFun (Set.Icc f.atZero f.atOne) := by
  intro y1 hy1 y2 hy2 hlt
  by_contra hnot
  have hle : f.invFun y2 ≤ f.invFun y1 := le_of_not_gt hnot
  have hsub : (⟨f.invFun y2, invFun_mem_Icc hy2⟩ : Set.Icc (0 : ℝ) 1) ≤
      ⟨f.invFun y1, invFun_mem_Icc hy1⟩ := hle
  have hfle : f ⟨f.invFun y2, invFun_mem_Icc hy2⟩ ≤
      f ⟨f.invFun y1, invFun_mem_Icc hy1⟩ := f.strictMono.monotone hsub
  rw [apply_invFun hy2, apply_invFun hy1] at hfle
  exact (lt_of_lt_of_le hlt hfle).false

/-- Positivity of `f.invFun y` when `f(0) < y ≤ f(1)`. -/
theorem invFun_pos_of_gt {f : OmegaUnit} {y : ℝ} (h0 : f.atZero < y) (h1 : y ≤ f.atOne) :
    0 < f.invFun y := by
  have hlt := f.invFun_strictMonoOn
    ⟨le_rfl, f.atZero_le_atOne⟩ ⟨h0.le, h1⟩ h0
  simpa [f.invFun_atZero] using hlt

/-- Strict upper bound `f.invFun y < 1` when `f(0) ≤ y < f(1)`. -/
theorem invFun_lt_one_of_lt {f : OmegaUnit} {y : ℝ} (h0 : f.atZero ≤ y) (h1 : y < f.atOne) :
    f.invFun y < 1 := by
  have hlt := f.invFun_strictMonoOn
    ⟨h0, h1.le⟩ ⟨f.atZero_le_atOne, le_rfl⟩ h1
  simpa [f.invFun_atOne] using hlt

/-- Order characterization: for `y ∈ [f(0), f(1)]` and `x ∈ [0, 1]`,
`f.invFun y ≤ x.1 ↔ y ≤ f x`. -/
theorem invFun_le_iff_le {f : OmegaUnit} {y : ℝ} (hy : y ∈ Set.Icc f.atZero f.atOne)
    {x : Set.Icc (0 : ℝ) 1} : f.invFun y ≤ x.1 ↔ y ≤ f x := by
  have hiff : (⟨f.invFun y, invFun_mem_Icc hy⟩ : Set.Icc (0 : ℝ) 1) ≤ x ↔
      f ⟨f.invFun y, invFun_mem_Icc hy⟩ ≤ f x := f.strictMono.le_iff_le.symm
  rw [apply_invFun hy] at hiff
  exact hiff

/-- Order characterization: for `x ∈ [0, 1]` and `y ∈ [f(0), f(1)]`,
`x.1 ≤ f.invFun y ↔ f x ≤ y`. -/
theorem le_invFun_iff_le {f : OmegaUnit} {y : ℝ} (hy : y ∈ Set.Icc f.atZero f.atOne)
    {x : Set.Icc (0 : ℝ) 1} : x.1 ≤ f.invFun y ↔ f x ≤ y := by
  have hiff : x ≤ (⟨f.invFun y, invFun_mem_Icc hy⟩ : Set.Icc (0 : ℝ) 1) ↔
      f x ≤ f ⟨f.invFun y, invFun_mem_Icc hy⟩ := f.strictMono.le_iff_le.symm
  rw [apply_invFun hy] at hiff
  exact hiff

end OmegaUnit

/-! ### Range intersections, finite-family extrema, and inverse comparison -/

/-- The intersection of the `[0, 1]`-ranges of a family of functions in `Ω([0, 1])`:
`I_{[0, 1]}({h_j : j ∈ J}) = ⋂ j, [h_j(0), h_j(1)]`. -/
def imfSet {ι : Type*} (h : ι → OmegaUnit) : Set ℝ :=
  ⋂ i, Set.Icc (h i).atZero (h i).atOne

/-- Definition lemma for `imfSet`. -/
theorem imfSet_def {ι : Type*} (h : ι → OmegaUnit) :
    imfSet h = ⋂ i, Set.Icc (h i).atZero (h i).atOne :=
  rfl

/-- Membership characterization for `imfSet`. -/
@[simp, grind =]
theorem mem_imfSet_iff {ι : Type*} {h : ι → OmegaUnit} {y : ℝ} :
    y ∈ imfSet h ↔ ∀ i, y ∈ Set.Icc (h i).atZero (h i).atOne :=
  Set.mem_iInter

/-- For a nonempty finite family, `imfSet h = [⨆ i, (h i).atZero, ⨅ i, (h i).atOne]`. -/
theorem imfSet_eq_Icc_of_finite {ι : Type*} [Finite ι] [Nonempty ι] (h : ι → OmegaUnit) :
    imfSet h = Set.Icc (⨆ i, (h i).atZero) (⨅ i, (h i).atOne) := by
  ext y
  rw [mem_imfSet_iff, Set.mem_Icc]
  have hbdd0 : BddAbove (Set.range fun i ↦ (h i).atZero) := (Set.finite_range _).bddAbove
  have hbdd1 : BddBelow (Set.range fun i ↦ (h i).atOne) := (Set.finite_range _).bddBelow
  constructor
  · intro hy
    exact ⟨ciSup_le fun i ↦ (hy i).1, le_ciInf fun i ↦ (hy i).2⟩
  · intro hy i
    exact ⟨(le_ciSup hbdd0 i).trans hy.1, hy.2.trans (ciInf_le hbdd1 i)⟩

/-- Intersection of the `[0, 1]`-ranges of two functions `f, g ∈ Ω([0, 1])`. -/
def imfPair (f g : OmegaUnit) : Set ℝ :=
  Set.Icc f.atZero f.atOne ∩ Set.Icc g.atZero g.atOne

/-- Definition lemma for `imfPair`. -/
theorem imfPair_def (f g : OmegaUnit) :
    imfPair f g = Set.Icc f.atZero f.atOne ∩ Set.Icc g.atZero g.atOne :=
  rfl

/-- Membership characterization for `imfPair`. -/
@[simp, grind =]
theorem mem_imfPair_iff {f g : OmegaUnit} {y : ℝ} :
    y ∈ imfPair f g ↔ y ∈ Set.Icc f.atZero f.atOne ∧ y ∈ Set.Icc g.atZero g.atOne :=
  Iff.rfl

/-- Interval representation `imfPair f g = [max f(0) g(0), min f(1) g(1)]`. -/
theorem imfPair_eq_Icc (f g : OmegaUnit) :
    imfPair f g = Set.Icc (max f.atZero g.atZero) (min f.atOne g.atOne) := by
  ext y
  simp [imfPair, max_le_iff, le_min_iff]
  tauto

/-- Pointwise minimum `h̲_I` of a finite nonempty family `h : ι → Ω([0, 1])`. -/
def infFamily {ι : Type*} [Fintype ι] [Nonempty ι] (h : ι → OmegaUnit) : OmegaUnit where
  toFun x := Finset.univ.inf' Finset.univ_nonempty fun i ↦ h i x
  strictMono := fun x y hxy ↦ by
    rw [Finset.lt_inf'_iff Finset.univ_nonempty]
    intro i _
    exact (Finset.inf'_le (fun j ↦ h j x) (Finset.mem_univ i)).trans_lt ((h i).strictMono hxy)
  continuous := Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦ (h i).continuous

/-- Pointwise evaluation of `infFamily`. -/
@[simp, grind =]
theorem infFamily_apply {ι : Type*} [Fintype ι] [Nonempty ι] (h : ι → OmegaUnit)
    (x : Set.Icc (0 : ℝ) 1) :
    infFamily h x = Finset.univ.inf' Finset.univ_nonempty fun i ↦ h i x :=
  rfl

/-- Value of `infFamily h` at `0`. -/
@[simp]
theorem infFamily_atZero {ι : Type*} [Fintype ι] [Nonempty ι] (h : ι → OmegaUnit) :
    (infFamily h).atZero = Finset.univ.inf' Finset.univ_nonempty fun i ↦ (h i).atZero :=
  rfl

/-- Value of `infFamily h` at `1`. -/
@[simp]
theorem infFamily_atOne {ι : Type*} [Fintype ι] [Nonempty ι] (h : ι → OmegaUnit) :
    (infFamily h).atOne = Finset.univ.inf' Finset.univ_nonempty fun i ↦ (h i).atOne :=
  rfl

/-- Order bound `(infFamily h) ≤ h i` for every member `i`. -/
theorem infFamily_le {ι : Type*} [Fintype ι] [Nonempty ι] (h : ι → OmegaUnit) (i : ι) :
    infFamily h ≤ h i := fun x ↦
  Finset.inf'_le (fun j ↦ h j x) (Finset.mem_univ i)

/-- Pointwise maximum `h̅_I` of a finite nonempty family `h : ι → Ω([0, 1])`. -/
def supFamily {ι : Type*} [Fintype ι] [Nonempty ι] (h : ι → OmegaUnit) : OmegaUnit where
  toFun x := Finset.univ.sup' Finset.univ_nonempty fun i ↦ h i x
  strictMono := fun x y hxy ↦ by
    rw [Finset.sup'_lt_iff Finset.univ_nonempty]
    intro i _
    exact ((h i).strictMono hxy).trans_le (Finset.le_sup' (fun j ↦ h j y) (Finset.mem_univ i))
  continuous := Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ (h i).continuous

/-- Pointwise evaluation of `supFamily`. -/
@[simp, grind =]
theorem supFamily_apply {ι : Type*} [Fintype ι] [Nonempty ι] (h : ι → OmegaUnit)
    (x : Set.Icc (0 : ℝ) 1) :
    supFamily h x = Finset.univ.sup' Finset.univ_nonempty fun i ↦ h i x :=
  rfl

/-- Value of `supFamily h` at `0`. -/
@[simp]
theorem supFamily_atZero {ι : Type*} [Fintype ι] [Nonempty ι] (h : ι → OmegaUnit) :
    (supFamily h).atZero = Finset.univ.sup' Finset.univ_nonempty fun i ↦ (h i).atZero :=
  rfl

/-- Value of `supFamily h` at `1`. -/
@[simp]
theorem supFamily_atOne {ι : Type*} [Fintype ι] [Nonempty ι] (h : ι → OmegaUnit) :
    (supFamily h).atOne = Finset.univ.sup' Finset.univ_nonempty fun i ↦ (h i).atOne :=
  rfl

/-- Order bound `h i ≤ supFamily h` for every member `i`. -/
theorem le_supFamily {ι : Type*} [Fintype ι] [Nonempty ι] (h : ι → OmegaUnit) (i : ι) :
    h i ≤ supFamily h := fun x ↦
  Finset.le_sup' (fun j ↦ h j x) (Finset.mem_univ i)

/-- The active lower-endpoint index set `I̲(y) = {i | h_i(0) ≤ y}`. -/
def underIndexSet {ι : Type*} (h : ι → OmegaUnit) (y : ℝ) : Set ι :=
  {i | (h i).atZero ≤ y}

/-- Definition lemma for `underIndexSet`. -/
theorem underIndexSet_def {ι : Type*} (h : ι → OmegaUnit) (y : ℝ) :
    underIndexSet h y = {i | (h i).atZero ≤ y} :=
  rfl

/-- Membership characterization for `underIndexSet`. -/
@[simp, grind =]
theorem mem_underIndexSet_iff {ι : Type*} {h : ι → OmegaUnit} {y : ℝ} {i : ι} :
    i ∈ underIndexSet h y ↔ (h i).atZero ≤ y :=
  Iff.rfl

/-- The active upper-endpoint index set `I̅(z) = {i | z ≤ h_i(1)}`. -/
def overIndexSet {ι : Type*} (h : ι → OmegaUnit) (z : ℝ) : Set ι :=
  {i | z ≤ (h i).atOne}

/-- Definition lemma for `overIndexSet`. -/
theorem overIndexSet_def {ι : Type*} (h : ι → OmegaUnit) (z : ℝ) :
    overIndexSet h z = {i | z ≤ (h i).atOne} :=
  rfl

/-- Membership characterization for `overIndexSet`. -/
@[simp, grind =]
theorem mem_overIndexSet_iff {ι : Type*} {h : ι → OmegaUnit} {z : ℝ} {i : ι} :
    i ∈ overIndexSet h z ↔ z ≤ (h i).atOne :=
  Iff.rfl

/-- Helper: if `imfPair f g = ∅` and `f(0) < g(0)`, then `f(1) < g(0)`. -/
private theorem atOne_lt_atZero_of_imfPair_eq_empty {f g : OmegaUnit} (hemp : imfPair f g = ∅)
    (h0 : f.atZero < g.atZero) : f.atOne < g.atZero := by
  by_contra hnot
  have hge : g.atZero ≤ f.atOne := le_of_not_gt hnot
  have hmem : g.atZero ∈ imfPair f g :=
    ⟨⟨h0.le, hge⟩, ⟨le_rfl, g.atZero_le_atOne⟩⟩
  rw [hemp] at hmem
  exact hmem

/-- Pointwise strict comparison variant for disjoint ranges:
if `imfPair f g = ∅`, then `(∀ x, f x < g x) ↔ f.atZero < g.atZero`. -/
theorem forall_lt_iff_atZero_lt_of_imfPair_eq_empty {f g : OmegaUnit}
    (hemp : imfPair f g = ∅) :
    (∀ x, f x < g x) ↔ f.atZero < g.atZero := by
  constructor
  · intro h
    exact h ⟨0, left_mem_Icc.mpr zero_le_one⟩
  · intro h0 x
    have h1 : f.atOne < g.atZero := atOne_lt_atZero_of_imfPair_eq_empty hemp h0
    exact (f.apply_mem_Icc x).2.trans_lt (h1.trans_le (g.apply_mem_Icc x).1)

/-- Strict comparison for disjoint ranges:
if `imfPair f g = ∅`, then `f < g ↔ f.atZero < g.atZero`. -/
theorem lt_iff_atZero_lt_of_imfPair_eq_empty {f g : OmegaUnit} (hemp : imfPair f g = ∅) :
    f < g ↔ f.atZero < g.atZero := by
  constructor
  · intro hlt
    have hle : f.atZero ≤ g.atZero := hlt.le _
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hmem : f.atZero ∈ imfPair f g :=
      ⟨⟨le_rfl, f.atZero_le_atOne⟩, ⟨heq.symm.le, heq ▸ g.atZero_le_atOne⟩⟩
    rw [hemp] at hmem
    exact hmem
  · intro h0
    have hpt : ∀ x, f x < g x := (forall_lt_iff_atZero_lt_of_imfPair_eq_empty hemp).mpr h0
    refine lt_of_le_of_ne (fun x ↦ (hpt x).le) fun heq ↦ ?_
    have hlt0 := hpt ⟨0, left_mem_Icc.mpr zero_le_one⟩
    rw [heq] at hlt0
    exact hlt0.false

/-- Order comparison via unit-interval inverses when ranges intersect:
if `imfPair f g` is nonempty, then `f ≤ g ↔ ∀ y ∈ imfPair f g, g.invFun y ≤ f.invFun y`. -/
theorem le_iff_invFun_le_of_imfPair_nonempty {f g : OmegaUnit}
    (hne : (imfPair f g).Nonempty) :
    f ≤ g ↔ ∀ y ∈ imfPair f g, g.invFun y ≤ f.invFun y := by
  constructor
  · intro hle y hy
    obtain ⟨hyf, hyg⟩ := hy
    have hsub : (⟨g.invFun y, OmegaUnit.invFun_mem_Icc hyg⟩ : Set.Icc (0 : ℝ) 1) ≤
        ⟨f.invFun y, OmegaUnit.invFun_mem_Icc hyf⟩ := by
      rw [← f.strictMono.le_iff_le, OmegaUnit.apply_invFun hyf]
      have hfg := hle ⟨g.invFun y, OmegaUnit.invFun_mem_Icc hyg⟩
      rwa [OmegaUnit.apply_invFun hyg] at hfg
    exact hsub
  · intro hinv x
    set z : ℝ := f x
    have hzf : z ∈ Set.Icc f.atZero f.atOne := f.apply_mem_Icc x
    by_cases hzg : z ∈ Set.Icc g.atZero g.atOne
    · have hz_pair : z ∈ imfPair f g := ⟨hzf, hzg⟩
      have hle_inv : g.invFun z ≤ f.invFun z := hinv z hz_pair
      rw [OmegaUnit.invFun_apply f x] at hle_inv
      have hg_mono : g ⟨g.invFun z, OmegaUnit.invFun_mem_Icc hzg⟩ ≤ g x :=
        g.strictMono.monotone hle_inv
      rwa [OmegaUnit.apply_invFun hzg] at hg_mono
    · have hnot_and : z < g.atZero ∨ g.atOne < z := by
        by_contra hnot
        push Not at hnot
        exact hzg ⟨hnot.1, hnot.2⟩
      rcases hnot_and with hlt0 | hlt1
      · exact (hlt0.le).trans (g.apply_mem_Icc x).1
      · obtain ⟨w, hwf, hwg⟩ := hne
        exfalso
        have hg1_in_f : g.atOne ∈ Set.Icc f.atZero f.atOne :=
          ⟨hwf.1.trans hwg.2, hlt1.le.trans hzf.2⟩
        have hg1_in_pair : g.atOne ∈ imfPair f g :=
          ⟨hg1_in_f, ⟨g.atZero_le_atOne, le_rfl⟩⟩
        have hle1 : g.invFun g.atOne ≤ f.invFun g.atOne := hinv g.atOne hg1_in_pair
        rw [g.invFun_atOne] at hle1
        have hfinv_lt : f.invFun g.atOne < x.1 := by
          have hst : (⟨f.invFun g.atOne, OmegaUnit.invFun_mem_Icc hg1_in_f⟩ :
              Set.Icc (0 : ℝ) 1) < x := by
            rw [← f.strictMono.lt_iff_lt, OmegaUnit.apply_invFun hg1_in_f]
            exact hlt1
          exact hst
        exact (lt_of_le_of_lt hle1 (hfinv_lt.trans_le x.2.2)).false

/-- Helper: the active lower-endpoint index Finset is nonempty when `infFamily h atZero ≤ y`. -/
theorem filter_underIndexSet_nonempty {ι : Type*} [Fintype ι] [Nonempty ι]
    (h : ι → OmegaUnit) {y : ℝ} (hy0 : (infFamily h).atZero ≤ y) :
    (Finset.univ.filter fun i ↦ (h i).atZero ≤ y).Nonempty := by
  classical
  obtain ⟨l, _, hl⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i ↦ (h i).atZero
  refine ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, ?_⟩⟩
  rw [← hl]
  exact hy0

/-- Helper: the active upper-endpoint index Finset is nonempty when `z ≤ (supFamily h).atOne`. -/
theorem filter_overIndexSet_nonempty {ι : Type*} [Fintype ι] [Nonempty ι]
    (h : ι → OmegaUnit) {z : ℝ} (hz1 : z ≤ (supFamily h).atOne) :
    (Finset.univ.filter fun i ↦ z ≤ (h i).atOne).Nonempty := by
  classical
  obtain ⟨l, _, hl⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ (h i).atOne
  refine ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, ?_⟩⟩
  rw [← hl]
  exact hz1

/-- Inverse of the pointwise infimum of a finite nonempty family:
for `y ∈ [(infFamily h).atZero, (infFamily h).atOne]`,
`(infFamily h).invFun y` equals the maximum of `(h i).invFun y` over `i` with `(h i).atZero ≤ y`. -/
theorem infFamily_invFun_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (h : ι → OmegaUnit) {y : ℝ}
    (hy : y ∈ Set.Icc (infFamily h).atZero (infFamily h).atOne) :
    (infFamily h).invFun y =
      (Finset.univ.filter fun i ↦ (h i).atZero ≤ y).sup'
        (filter_underIndexSet_nonempty h hy.1) (fun i ↦ (h i).invFun y) := by
  classical
  set S : Finset ι := Finset.univ.filter fun i ↦ (h i).atZero ≤ y
  have hSne : S.Nonempty := filter_underIndexSet_nonempty h hy.1
  set x0 : Set.Icc (0 : ℝ) 1 :=
    ⟨(infFamily h).invFun y, OmegaUnit.invFun_mem_Icc hy⟩
  have hx0_apply : infFamily h x0 = y := OmegaUnit.apply_invFun hy
  obtain ⟨l, _, hl_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i ↦ h i x0
  have hyl : y = h l x0 := hx0_apply.symm.trans (infFamily_apply h x0 ▸ hl_eq)
  have hl_mem : l ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ l, ?_⟩
    rw [hyl]
    exact ((h l).apply_mem_Icc x0).1
  have hl_inv : (h l).invFun y = x0.1 := by
    rw [hyl]
    exact (h l).invFun_apply x0
  have hle_sup : (infFamily h).invFun y ≤ S.sup' hSne fun i ↦ (h i).invFun y := by
    change x0.1 ≤ S.sup' hSne fun i ↦ (h i).invFun y
    rw [← hl_inv]
    exact Finset.le_sup' (fun i ↦ (h i).invFun y) hl_mem
  have hsup_le : S.sup' hSne (fun i ↦ (h i).invFun y) ≤ (infFamily h).invFun y := by
    refine Finset.sup'_le hSne (fun i ↦ (h i).invFun y) fun i hi ↦ ?_
    have hi0 : (h i).atZero ≤ y := (Finset.mem_filter.mp hi).2
    have hi1 : y ≤ (h i).atOne :=
      hy.2.trans (Finset.inf'_le (fun j ↦ (h j).atOne) (Finset.mem_univ i))
    have hyi : y ∈ Set.Icc (h i).atZero (h i).atOne := ⟨hi0, hi1⟩
    have hypair : y ∈ imfPair (infFamily h) (h i) := ⟨hy, hyi⟩
    have hle_ord : infFamily h ≤ h i := infFamily_le h i
    have hpair_ne : (imfPair (infFamily h) (h i)).Nonempty := ⟨y, hypair⟩
    exact (le_iff_invFun_le_of_imfPair_nonempty hpair_ne).mp hle_ord y hypair
  exact le_antisymm hle_sup hsup_le

/-- Inverse of the pointwise supremum of a finite nonempty family:
for `z ∈ [(supFamily h).atZero, (supFamily h).atOne]`,
`(supFamily h).invFun z` equals the minimum of `(h i).invFun z` over `i` with `z ≤ (h i).atOne`. -/
theorem supFamily_invFun_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (h : ι → OmegaUnit) {z : ℝ}
    (hz : z ∈ Set.Icc (supFamily h).atZero (supFamily h).atOne) :
    (supFamily h).invFun z =
      (Finset.univ.filter fun i ↦ z ≤ (h i).atOne).inf'
        (filter_overIndexSet_nonempty h hz.2) (fun i ↦ (h i).invFun z) := by
  classical
  set S : Finset ι := Finset.univ.filter fun i ↦ z ≤ (h i).atOne
  have hSne : S.Nonempty := filter_overIndexSet_nonempty h hz.2
  set x0 : Set.Icc (0 : ℝ) 1 :=
    ⟨(supFamily h).invFun z, OmegaUnit.invFun_mem_Icc hz⟩
  have hx0_apply : supFamily h x0 = z := OmegaUnit.apply_invFun hz
  obtain ⟨l, _, hl_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ h i x0
  have hzl : z = h l x0 := hx0_apply.symm.trans (supFamily_apply h x0 ▸ hl_eq)
  have hl_mem : l ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ l, ?_⟩
    rw [hzl]
    exact ((h l).apply_mem_Icc x0).2
  have hl_inv : (h l).invFun z = x0.1 := by
    rw [hzl]
    exact (h l).invFun_apply x0
  have hinf_le : S.inf' hSne (fun i ↦ (h i).invFun z) ≤ (supFamily h).invFun z := by
    change S.inf' hSne (fun i ↦ (h i).invFun z) ≤ x0.1
    rw [← hl_inv]
    exact Finset.inf'_le (fun i ↦ (h i).invFun z) hl_mem
  have hle_inf : (supFamily h).invFun z ≤ S.inf' hSne (fun i ↦ (h i).invFun z) := by
    refine Finset.le_inf' hSne (fun i ↦ (h i).invFun z) fun i hi ↦ ?_
    have hi1 : z ≤ (h i).atOne := (Finset.mem_filter.mp hi).2
    have hi0 : (h i).atZero ≤ z :=
      (Finset.le_sup' (fun j ↦ (h j).atZero) (Finset.mem_univ i)).trans hz.1
    have hzi : z ∈ Set.Icc (h i).atZero (h i).atOne := ⟨hi0, hi1⟩
    have hzpair : z ∈ imfPair (h i) (supFamily h) := ⟨hzi, hz⟩
    have hle_ord : h i ≤ supFamily h := le_supFamily h i
    have hpair_ne : (imfPair (h i) (supFamily h)).Nonempty := ⟨z, hzpair⟩
    exact (le_iff_invFun_le_of_imfPair_nonempty hpair_ne).mp hle_ord z hzpair
  exact le_antisymm hle_inf hinf_le

end Papers.arxiv_2506_18409
