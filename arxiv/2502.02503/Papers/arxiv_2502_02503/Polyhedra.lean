module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "Near-Feasible Solutions to
   Complex Stable Matching Problems", arXiv:2502.02503, https://arxiv.org/abs/2502.02503.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.Polyhedron.Extreme

/-!
# Weak Preferences, Polyhedra, and Extreme-Point Rank Foundations

Shared foundational definitions and theorems for the formalization of Gergely Csáji's
*Near-Feasible Solutions to Complex Stable Matching Problems* (`arXiv:2502.02503`):

- Weak preference orders (`WeakPref`) and consistent tie-breaking to strict total orders
  (`WeakPref.tieBreakWith`, `WeakPref.exists_strict_refinement`).
- Nonnegative polyhedra `{x | Q *ᵥ x ≤ d ∧ 0 ≤ x}` and Lemma 2 (`lemma:extremepoint`,
  `main.tex:439-442`): at any everywhere strictly positive extreme point, the number of variables
  equals the maximum number of linearly independent tight rows of `Q`.
- Attainment of linear maxima at extreme points of compact subsets of `ι → ℝ`
  (`exists_extremePoint_isMaxOn`), and fractional-support rank bounds for iterative rounding
  (`card_fractional_le_finrank_tightRows`).
-/

public section

namespace Papers.arxiv_2502_02503

open Set Finset Matrix

/-! ## Weak Preference Orders and Tie-Breaking -/

/-- A weak preference order (total preorder) `≽` on a type `α`, modeling agent preferences
that may contain ties (`main.tex:214, 235, 274`). -/
@[ext]
structure WeakPref (α : Type*) where
  /-- Weak preference relation `ge x y`, read `x ≽ y` ("`x` is weakly preferred to `y`"). -/
  ge : α → α → Prop
  /-- Reflexivity: every alternative is weakly preferred to itself. -/
  refl : ∀ x, ge x x
  /-- Transitivity of weak preference. -/
  trans : ∀ {x y z}, ge x y → ge y z → ge x z
  /-- Totality: any two alternatives are comparable. -/
  total : ∀ x y, ge x y ∨ ge y x

namespace WeakPref

variable {α : Type*}

/-- Strict preference `x ≻ y`: `x ≽ y` and not `y ≽ x`. -/
def gt (p : WeakPref α) (x y : α) : Prop :=
  p.ge x y ∧ ¬ p.ge y x

/-- Indifference (tie) `x ~ y`: `x ≽ y` and `y ≽ x`. -/
def tied (p : WeakPref α) (x y : α) : Prop :=
  p.ge x y ∧ p.ge y x

/-- A weak preference order is strict (a linear order) when ties only occur between equal
elements. -/
def IsStrict (p : WeakPref α) : Prop :=
  ∀ x y, p.ge x y → p.ge y x → x = y

theorem isStrict_iff (p : WeakPref α) :
    p.IsStrict ↔ ∀ x y, p.ge x y → p.ge y x → x = y :=
  Iff.rfl

theorem gt_iff (p : WeakPref α) (x y : α) : p.gt x y ↔ p.ge x y ∧ ¬ p.ge y x :=
  Iff.rfl

theorem tied_iff (p : WeakPref α) (x y : α) : p.tied x y ↔ p.ge x y ∧ p.ge y x :=
  Iff.rfl

theorem not_ge_iff_gt (p : WeakPref α) {x y : α} : ¬ p.ge x y ↔ p.gt y x :=
  ⟨fun h => ⟨(p.total x y).resolve_left h, h⟩, fun h => h.2⟩

theorem gt_irrefl (p : WeakPref α) (x : α) : ¬ p.gt x x :=
  fun h => h.2 h.1

theorem gt_asymm (p : WeakPref α) {x y : α} (h : p.gt x y) : ¬ p.gt y x :=
  fun h' => h.2 h'.1

theorem gt_trans (p : WeakPref α) {x y z : α} (hxy : p.gt x y) (hyz : p.gt y z) :
    p.gt x z :=
  ⟨p.trans hxy.1 hyz.1, fun hzx => hxy.2 (p.trans hyz.1 hzx)⟩

theorem gt_of_gt_of_ge (p : WeakPref α) {x y z : α} (hxy : p.gt x y) (hyz : p.ge y z) :
    p.gt x z :=
  ⟨p.trans hxy.1 hyz, fun hzx => hxy.2 (p.trans hyz hzx)⟩

theorem gt_of_ge_of_gt (p : WeakPref α) {x y z : α} (hxy : p.ge x y) (hyz : p.gt y z) :
    p.gt x z :=
  ⟨p.trans hxy hyz.1, fun hzx => hyz.2 (p.trans hzx hxy)⟩

theorem ge_iff_gt_or_eq {p : WeakPref α} (hp : p.IsStrict) {x y : α} :
    p.ge x y ↔ p.gt x y ∨ x = y := by
  constructor
  · intro hxy
    by_cases hyx : p.ge y x
    · exact Or.inr (hp x y hxy hyx)
    · exact Or.inl ⟨hxy, hyx⟩
  · rintro (h | rfl)
    · exact h.1
    · exact p.refl x

theorem IsStrict.gt_iff_ge_and_ne {p : WeakPref α} (hp : p.IsStrict) {x y : α} :
    p.gt x y ↔ p.ge x y ∧ x ≠ y := by
  refine ⟨fun h => ⟨h.1, fun hEq => h.2 (hEq ▸ p.refl y)⟩, fun ⟨hge, hne⟩ => ?_⟩
  exact ⟨hge, fun hyx => hne (hp x y hge hyx)⟩

/-- Break ties in `p` using a numeric ranking `r : α → ℕ`: `x ≽' y` iff `x ≻ y` or (`x ~ y`
and `r y ≤ r x`). -/
def tieBreakWith (p : WeakPref α) (r : α → ℕ) : WeakPref α where
  ge x y := p.gt x y ∨ (p.tied x y ∧ r y ≤ r x)
  refl x := Or.inr ⟨⟨p.refl x, p.refl x⟩, le_rfl⟩
  trans := by
    intro x y z hxy hyz
    rcases hxy with hxy | ⟨⟨h1, h2⟩, hr1⟩
    · rcases hyz with hyz | ⟨⟨h3, _⟩, _⟩
      · exact Or.inl (p.gt_trans hxy hyz)
      · exact Or.inl (p.gt_of_gt_of_ge hxy h3)
    · rcases hyz with hyz | ⟨⟨h3, h4⟩, hr2⟩
      · exact Or.inl (p.gt_of_ge_of_gt h1 hyz)
      · exact Or.inr ⟨⟨p.trans h1 h3, p.trans h4 h2⟩, hr2.trans hr1⟩
  total x y := by
    rcases p.total x y with hxy | hyx
    · by_cases hyx' : p.ge y x
      · rcases le_total (r y) (r x) with hr | hr
        · exact Or.inl (Or.inr ⟨⟨hxy, hyx'⟩, hr⟩)
        · exact Or.inr (Or.inr ⟨⟨hyx', hxy⟩, hr⟩)
      · exact Or.inl (Or.inl ⟨hxy, hyx'⟩)
    · by_cases hxy' : p.ge x y
      · rcases le_total (r y) (r x) with hr | hr
        · exact Or.inl (Or.inr ⟨⟨hxy', hyx⟩, hr⟩)
        · exact Or.inr (Or.inr ⟨⟨hyx, hxy'⟩, hr⟩)
      · exact Or.inr (Or.inl ⟨hyx, hxy'⟩)

theorem tieBreakWith_isStrict (p : WeakPref α) {r : α → ℕ} (hr : Function.Injective r) :
    (p.tieBreakWith r).IsStrict := by
  intro x y hxy hyx
  rcases hxy with hxy | ⟨⟨h1, _⟩, hr1⟩
  · rcases hyx with hyx | ⟨⟨h2, _⟩, _⟩
    · exact absurd hyx (p.gt_asymm hxy)
    · exact absurd h2 hxy.2
  · rcases hyx with hyx | ⟨_, hr2⟩
    · exact absurd h1 hyx.2
    · exact hr (le_antisymm hr2 hr1)

theorem tieBreakWith_gt_of_gt (p : WeakPref α) (r : α → ℕ) {x y : α} (h : p.gt x y) :
    (p.tieBreakWith r).gt x y := by
  refine ⟨Or.inl h, ?_⟩
  rintro (hyx | ⟨⟨hyx, _⟩, _⟩)
  · exact p.gt_asymm h hyx
  · exact h.2 hyx

theorem tieBreakWith_tied_preserves (p q : WeakPref α) (r : α → ℕ) {x y : α}
    (h1 : p.gt x y → q.gt x y) (h2 : p.tied x y → q.tied x y) :
    (p.tieBreakWith r).gt x y → (q.tieBreakWith r).gt x y := by
  rintro ⟨hge, hnot⟩
  rcases hge with hgt | ⟨ht, hle⟩
  · exact q.tieBreakWith_gt_of_gt r (h1 hgt)
  · have hlt : r y < r x := by
      refine lt_of_le_of_ne hle fun heq => hnot ?_
      exact Or.inr ⟨⟨ht.2, ht.1⟩, le_of_eq heq.symm⟩
    refine ⟨Or.inr ⟨h2 ht, hlt.le⟩, ?_⟩
    rintro (hqgt | ⟨_, hle'⟩)
    · exact hqgt.2 (h2 ht).1
    · omega

/-- Every weak preference order on a finite type admits a strict refinement preserving all
strict preferences. -/
theorem exists_strict_refinement [Finite α] (p : WeakPref α) :
    ∃ q : WeakPref α, q.IsStrict ∧ ∀ x y, p.gt x y → q.gt x y := by
  classical
  have := Fintype.ofFinite α
  let e := Fintype.equivFin α
  let r : α → ℕ := fun x => (e x).val
  have hr : Function.Injective r := fun x y h => e.injective (Fin.ext h)
  exact ⟨p.tieBreakWith r, p.tieBreakWith_isStrict hr, fun _ _ => p.tieBreakWith_gt_of_gt r⟩

/-- Pull back a weak preference order along a map `f : β → α`. -/
def comap {β : Type*} (p : WeakPref α) (f : β → α) : WeakPref β where
  ge x y := p.ge (f x) (f y)
  refl x := p.refl (f x)
  trans h1 h2 := p.trans h1 h2
  total x y := p.total (f x) (f y)

@[simp]
theorem comap_ge {β : Type*} (p : WeakPref α) (f : β → α) (x y : β) :
    (p.comap f).ge x y ↔ p.ge (f x) (f y) :=
  Iff.rfl

@[simp]
theorem comap_gt {β : Type*} (p : WeakPref α) (f : β → α) (x y : β) :
    (p.comap f).gt x y ↔ p.gt (f x) (f y) :=
  Iff.rfl

end WeakPref

/-! ## Nonnegative Polyhedra and Extreme-Point Rank Characterization -/

section Polyhedron

variable {m n : Type*} [Fintype n]

/-- The nonnegative polyhedron `{x : n → ℝ | Q *ᵥ x ≤ d ∧ 0 ≤ x}` (`main.tex:202, 299, 441`). -/
def nonnegPolyhedron (Q : Matrix m n ℝ) (d : m → ℝ) : Set (n → ℝ) :=
  {x | Q *ᵥ x ≤ d ∧ 0 ≤ x}

/-- The set of rows of `Q` that are tight at `y`, i.e., `(Q *ᵥ y) i = d i` (`main.tex:204`). -/
def tightRows (Q : Matrix m n ℝ) (d : m → ℝ) (y : n → ℝ) : Set m :=
  {i | (Q *ᵥ y) i = d i}

theorem mem_nonnegPolyhedron_iff {Q : Matrix m n ℝ} {d : m → ℝ} {x : n → ℝ} :
    x ∈ nonnegPolyhedron Q d ↔ Q *ᵥ x ≤ d ∧ 0 ≤ x :=
  Iff.rfl

theorem mem_tightRows_iff {Q : Matrix m n ℝ} {d : m → ℝ} {y : n → ℝ} {i : m} :
    i ∈ tightRows Q d y ↔ (Q *ᵥ y) i = d i :=
  Iff.rfl

private def nonnegPolyhedronDual (Q : Matrix m n ℝ) :
    m ⊕ n → Module.Dual ℝ (n → ℝ)
  | Sum.inl i =>
      { toFun := fun x => -((Q *ᵥ x) i)
        map_add' := fun x y => by simp only [mulVec_add, Pi.add_apply]; ring
        map_smul' := fun r x => by
          simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }
  | Sum.inr j => LinearMap.proj j

private def nonnegPolyhedronRHS (d : m → ℝ) : m ⊕ n → ℝ
  | Sum.inl i => -d i
  | Sum.inr _ => 0

private theorem nonnegPolyhedron_eq_tauCeti (Q : Matrix m n ℝ) (d : m → ℝ) :
    nonnegPolyhedron Q d =
      TauCeti.polyhedron (nonnegPolyhedronDual Q) (nonnegPolyhedronRHS d) := by
  ext x
  simp only [nonnegPolyhedron, Set.mem_ofPred_eq, TauCeti.mem_polyhedron, Sum.forall,
    nonnegPolyhedronDual, nonnegPolyhedronRHS, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.proj_apply, neg_le_neg_iff]
  rfl

/-- Characterization of extreme points of `{x | Q *ᵥ x ≤ d ∧ 0 ≤ x}` via active constraints:
a feasible point `y` is extreme iff no nonzero vector `w` is annihilated by all tight rows of
`Q` and all tight nonnegativity constraints `y j = 0`. -/
theorem mem_extremePoints_nonnegPolyhedron_iff [Finite m] {Q : Matrix m n ℝ} {d : m → ℝ}
    {y : n → ℝ} :
    y ∈ (nonnegPolyhedron Q d).extremePoints ℝ ↔
      y ∈ nonnegPolyhedron Q d ∧
        ∀ w : n → ℝ, (∀ i ∈ tightRows Q d y, (Q *ᵥ w) i = 0) →
          (∀ j, y j = 0 → w j = 0) → w = 0 := by
  rw [nonnegPolyhedron_eq_tauCeti Q d, TauCeti.mem_extremePoints_polyhedron_iff]
  constructor
  · rintro ⟨hy, hker⟩
    refine ⟨hy, fun w hwQ hw0 => hker w ?_⟩
    rintro (i | j) hij
    · simp only [TauCeti.mem_activeSet, nonnegPolyhedronDual, nonnegPolyhedronRHS,
        LinearMap.coe_mk, AddHom.coe_mk, neg_inj] at hij ⊢
      exact neg_eq_zero.2 (hwQ i hij)
    · simp only [TauCeti.mem_activeSet, nonnegPolyhedronDual, nonnegPolyhedronRHS,
        LinearMap.proj_apply] at hij ⊢
      exact hw0 j hij
  · rintro ⟨hy, hker⟩
    refine ⟨hy, fun w hw => hker w (fun i hi => ?_) (fun j hj => ?_)⟩
    · have := hw (Sum.inl i) (by
        simp only [TauCeti.mem_activeSet, nonnegPolyhedronDual, nonnegPolyhedronRHS,
          LinearMap.coe_mk, AddHom.coe_mk, neg_inj]
        exact hi)
      simp only [nonnegPolyhedronDual, LinearMap.coe_mk, AddHom.coe_mk, neg_eq_zero] at this
      exact this
    · exact hw (Sum.inr j) (by
        simp only [TauCeti.mem_activeSet, nonnegPolyhedronDual, nonnegPolyhedronRHS,
          LinearMap.proj_apply]
        exact hj)

/-- **Lemma 2 (`lemma:extremepoint`, `main.tex:439-442`, dimension form)**:
If `y` is an everywhere strictly positive extreme point of `{Q x ≤ d, x ≥ 0}`, then the span
of the tight rows of `Q` has dimension equal to the number of variables `Fintype.card n`. -/
theorem extremePoint_finrank_tightRows_eq_card [Finite m] {Q : Matrix m n ℝ} {d : m → ℝ}
    {y : n → ℝ} (hy : y ∈ (nonnegPolyhedron Q d).extremePoints ℝ) (hpos : ∀ j, 0 < y j) :
    Module.finrank ℝ (Submodule.span ℝ (Q '' tightRows Q d y)) = Fintype.card n := by
  classical
  have hker := (mem_extremePoints_nonnegPolyhedron_iff.1 hy).2
  set W : Submodule ℝ (n → ℝ) := Submodule.span ℝ (Q '' tightRows Q d y)
  have htop : W = ⊤ := by
    let b := Module.finBasis ℝ W
    have hle : Module.finrank ℝ W ≤ Fintype.card n := by
      simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le W
    let L : (n → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ W) → ℝ) :=
      { toFun := fun w k => (b k).1 ⬝ᵥ w
        map_add' := fun u v => funext fun k => dotProduct_add _ u v
        map_smul' := fun r u => funext fun k => dotProduct_smul r _ u }
    have hLinj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      refine hker w (fun i hi => ?_) (fun j hj => absurd hj (hpos j).ne')
      let v : W := ⟨Q i, Submodule.subset_span ⟨i, hi, rfl⟩⟩
      have hrepr : Q i = ∑ k, b.repr v k • (b k).1 := by
        have h1 : (∑ k, b.repr v k • b k : W) = v := b.sum_repr v
        simpa only [v, Submodule.coe_sum, Submodule.coe_smul_of_tower] using
          congrArg Subtype.val h1.symm
      calc
        (Q *ᵥ w) i = Q i ⬝ᵥ w := rfl
        _ = (∑ k, b.repr v k • (b k).1) ⬝ᵥ w := congrArg (· ⬝ᵥ w) hrepr
        _ = ∑ k, b.repr v k * ((b k).1 ⬝ᵥ w) := by
            rw [sum_dotProduct]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [smul_dotProduct, smul_eq_mul]
        _ = 0 := Finset.sum_eq_zero fun k _ => by
            have hk : (b k).1 ⬝ᵥ w = 0 := congrFun hw k
            rw [hk, mul_zero]
    have hge : Fintype.card n ≤ Module.finrank ℝ W := by
      have := LinearMap.finrank_le_finrank_of_injective hLinj
      simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using this
    exact Submodule.eq_top_of_finrank_eq (by
      rw [Module.finrank_fintype_fun_eq_card]
      exact le_antisymm hle hge)
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card]

/-- **Lemma 2 (`lemma:extremepoint`, `main.tex:439-442`, linearly-independent-rows form)**:
At an everywhere strictly positive extreme point `y` of `{Q x ≤ d, x ≥ 0}`, there exists a set
of `Fintype.card n` linearly independent tight rows of `Q`, and no linearly independent set of
tight rows can have cardinality larger than `Fintype.card n`. -/
theorem extremePoint_exists_max_linearIndependent_tightRows [Finite m] {Q : Matrix m n ℝ}
    {d : m → ℝ} {y : n → ℝ} (hy : y ∈ (nonnegPolyhedron Q d).extremePoints ℝ)
    (hpos : ∀ j, 0 < y j) :
    (∃ S : Finset m, (∀ i ∈ S, (Q *ᵥ y) i = d i) ∧
      LinearIndependent ℝ (fun i : S => Q i.1) ∧ S.card = Fintype.card n) ∧
      ∀ S : Finset m, (∀ i ∈ S, (Q *ᵥ y) i = d i) →
        LinearIndependent ℝ (fun i : S => Q i.1) → S.card ≤ Fintype.card n := by
  classical
  have hdim := extremePoint_finrank_tightRows_eq_card hy hpos
  constructor
  · obtain ⟨s, hsSub, hsSpan, hsInd⟩ :=
      exists_linearIndependent ℝ (Q '' tightRows Q d y)
    have hfin : s.Finite := (Set.toFinite (tightRows Q d y)).image Q |>.subset hsSub
    have : Fintype s := hfin.fintype
    have hsCard : Fintype.card s = Fintype.card n := by
      have h1 := finrank_span_eq_card hsInd
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hsSpan, hdim] at h1
      exact h1.symm
    have hchoose : ∀ v : s, ∃ i ∈ tightRows Q d y, Q i = v.1 := fun v => hsSub v.2
    choose idx hidxTight hidxEq using hchoose
    let S : Finset m := Finset.univ.image idx
    have hinj : Function.Injective idx := fun u v huv => by
      apply Subtype.ext
      rw [← hidxEq u, ← hidxEq v, huv]
    have hScard : S.card = Fintype.card n := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hsCard]
    refine ⟨S, ?_, ?_, hScard⟩
    · intro i hi
      rcases Finset.mem_image.1 hi with ⟨v, _, rfl⟩
      exact hidxTight v
    · let e' : s ≃ S :=
        { toFun := fun v => ⟨idx v, Finset.mem_image_of_mem idx (Finset.mem_univ v)⟩
          invFun := fun i => (Finset.mem_image.1 i.2).choose
          left_inv := fun v => hinj (Finset.mem_image.1
            (Finset.mem_image_of_mem idx (Finset.mem_univ v))).choose_spec.2
          right_inv := fun i => Subtype.ext (Finset.mem_image.1 i.2).choose_spec.2 }
      have hcomp : (fun i : S => Q i.1) ∘ e' = fun v : s => v.1 := by
        funext v
        exact hidxEq v
      exact (linearIndependent_equiv' e' hcomp).1 hsInd
  · intro S _ hli
    have h := hli.fintype_card_le_finrank
    simpa only [Fintype.card_coe, Module.finrank_fintype_fun_eq_card] using h

end Polyhedron

/-! ## Compact Polytopes, LP Optimization, and Fractional-Support Rank Bounds -/

section OptimizationAndRounding

variable {ι : Type*} [Fintype ι]

/-- Any continuous linear functional attains its maximum on a nonempty compact set in `ι → ℝ`
at an extreme point of that set. -/
theorem exists_extremePoint_isMaxOn {s : Set (ι → ℝ)} (hscomp : IsCompact s)
    (hsne : s.Nonempty) (c : ι → ℝ) :
    ∃ x ∈ s.extremePoints ℝ, ∀ y ∈ s, c ⬝ᵥ y ≤ c ⬝ᵥ x := by
  let l : (ι → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => c ⬝ᵥ x
        map_add' := fun x y => dotProduct_add c x y
        map_smul' := fun r x => dotProduct_smul r c x }
  have hexp : IsExposed ℝ s {y ∈ s | ∀ z ∈ s, l z ≤ l y} := fun _ => ⟨l, rfl⟩
  obtain ⟨z, hz, hmax⟩ := hscomp.exists_isMaxOn hsne l.continuous.continuousOn
  obtain ⟨x, hx⟩ := (hexp.isCompact hscomp).extremePoints_nonempty ⟨z, hz, hmax⟩
  exact ⟨x, hexp.isExtreme.extremePoints_subset_extremePoints hx, hx.1.2⟩

/-- **Fractional-support rank bound for iterative rounding**:
Let `P ⊆ [0, 1]^ι` be defined by a finite family of linear inequalities `(A *ᵥ x) i ≤ b i`
for `i ∈ R`, linear equalities `(A *ᵥ x) i = b i` for `i ∈ E`, and fixed-variable equalities
`x j = z₀ j` for `j ∈ fixed` (with `z₀ j ∈ {0, 1}`). If `z` is an extreme point of `P`, and `F`
is the set of fractional coordinates `0 < z j < 1`, then no nonzero vector supported on `F` is
annihilated by all tight rows `T := (R ∪ E).filter (fun i => (A *ᵥ z) i = b i)`. In particular,
`F.card ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i : T => fun j : F => A i.1 j.1)))`
and `F.card ≤ T.card`. -/
theorem card_fractional_le_finrank_tightRows {m : Type*} [DecidableEq m]
    (A : Matrix m ι ℝ) (b : m → ℝ) (R E : Finset m) (fixed : Finset ι)
    (z₀ : ι → ℝ) (hfixed : ∀ j ∈ fixed, z₀ j = 0 ∨ z₀ j = 1) {z : ι → ℝ}
    (hz : z ∈ ({x : ι → ℝ | (∀ j, 0 ≤ x j) ∧ (∀ j, x j ≤ 1) ∧
      (∀ i ∈ R, (A *ᵥ x) i ≤ b i) ∧ (∀ i ∈ E, (A *ᵥ x) i = b i) ∧
      (∀ j ∈ fixed, x j = z₀ j)}).extremePoints ℝ) :
    let F : Finset ι := Finset.univ.filter fun j => 0 < z j ∧ z j < 1
    let T : Finset m := (R ∪ E).filter fun i => (A *ᵥ z) i = b i
    (∀ w : F → ℝ, (∀ i ∈ T, ∑ j : F, A i j.1 * w j = 0) → w = 0) ∧
      F.card ≤ Module.finrank ℝ
        (Submodule.span ℝ (Set.range fun i : T => fun j : F => A i.1 j.1)) ∧
      F.card ≤ T.card := by
  classical
  intro F T
  have hzP := hz.1
  rcases hzP with ⟨hz0, hz1, hzR, hzE, hzFix⟩
  have hfixed_not_F : ∀ j ∈ fixed, j ∉ F := by
    intro j hj hjF
    have hj' := (Finset.mem_filter.1 hjF).2
    rw [hzFix j hj] at hj'
    rcases hfixed j hj with h0 | h1 <;> linarith
  -- Step 1: Any `w : F → ℝ` annihilated by all tight rows in `T` must be zero.
  have hker : ∀ w : F → ℝ, (∀ i ∈ T, ∑ j : F, A i j.1 * w j = 0) → w = 0 := by
    intro w hw
    let wExt : ι → ℝ := fun j => if h : j ∈ F then w ⟨j, h⟩ else 0
    have hAw (i : m) : (A *ᵥ wExt) i = ∑ j : F, A i j.1 * w j := by
      simp only [mulVec, dotProduct, wExt]
      rw [← Finset.sum_subset (Finset.subset_univ F) (fun j _ hj => by simp [hj])]
      rw [← Finset.sum_coe_sort F (fun j => A i j * (if h : j ∈ F then w ⟨j, h⟩ else 0))]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [j.2]
    have hAw_zero : ∀ i ∈ T, (A *ᵥ wExt) i = 0 := fun i hi => by rw [hAw, hw i hi]
    let S1 : ℝ := ∑ j : ι, if j ∈ F then |wExt j| / min (z j) (1 - z j) else 0
    let S2 : ℝ := ∑ i ∈ R, if (A *ᵥ z) i < b i then |(A *ᵥ wExt) i| / (b i - (A *ᵥ z) i) else 0
    have hS1 : 0 ≤ S1 := Finset.sum_nonneg fun j _ => by
      split_ifs with hj
      · have hj' := (Finset.mem_filter.1 hj).2
        exact div_nonneg (abs_nonneg _) (le_min hj'.1.le (sub_nonneg.2 hj'.2.le))
      · exact le_rfl
    have hS2 : 0 ≤ S2 := Finset.sum_nonneg fun i _ => by
      split_ifs with hi
      · exact div_nonneg (abs_nonneg _) (sub_nonneg.2 hi.le)
      · exact le_rfl
    let t : ℝ := (1 + S1 + S2)⁻¹
    have htpos : 0 < t := inv_pos.2 (by linarith)
    have hbox (s : ℝ) (hs : |s| ≤ t) (j : ι) : 0 ≤ z j + s * wExt j ∧ z j + s * wExt j ≤ 1 := by
      by_cases hj : j ∈ F
      · have hj' := (Finset.mem_filter.1 hj).2
        set m_j := min (z j) (1 - z j)
        have hmpos : 0 < m_j := lt_min hj'.1 (sub_pos.2 hj'.2)
        have hterm : |wExt j| / m_j ≤ S1 := by
          simpa only [hj, ↓reduceIte] using Finset.single_le_sum (f := fun k =>
            if k ∈ F then |wExt k| / min (z k) (1 - z k) else 0)
            (fun k _ => by
              split_ifs with hk
              · have hk' := (Finset.mem_filter.1 hk).2
                exact div_nonneg (abs_nonneg _) (le_min hk'.1.le (sub_nonneg.2 hk'.2.le))
              · exact le_rfl) (Finset.mem_univ j)
        have hle : t * |wExt j| ≤ m_j := by
          rw [div_le_iff₀ hmpos] at hterm
          have h1 : |wExt j| ≤ (1 + S1 + S2) * m_j := by nlinarith
          simpa only [t, inv_mul_le_iff₀ (show 0 < 1 + S1 + S2 by linarith)] using h1
        have habs : |s * wExt j| ≤ m_j := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans hle
        have hm1 : m_j ≤ z j := min_le_left _ _
        have hm2 : m_j ≤ 1 - z j := min_le_right _ _
        constructor <;> linarith [(abs_le.1 habs).1, (abs_le.1 habs).2]
      · simp [wExt, hj, hz0 j, hz1 j]
    have hmem (s : ℝ) (hs : |s| ≤ t) :
        z + s • wExt ∈ {x : ι → ℝ | (∀ j, 0 ≤ x j) ∧ (∀ j, x j ≤ 1) ∧
          (∀ i ∈ R, (A *ᵥ x) i ≤ b i) ∧ (∀ i ∈ E, (A *ᵥ x) i = b i) ∧
          (∀ j ∈ fixed, x j = z₀ j)} := by
      refine ⟨fun j => (hbox s hs j).1, fun j => (hbox s hs j).2, fun i hiR => ?_, fun i hiE => ?_,
        fun j hj => ?_⟩
      · simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases (hzR i hiR).lt_or_eq with hlt | heq
        · have hgap : 0 < b i - (A *ᵥ z) i := sub_pos.2 hlt
          have hterm : |(A *ᵥ wExt) i| / (b i - (A *ᵥ z) i) ≤ S2 := by
            simpa only [hlt, ↓reduceIte] using Finset.single_le_sum (f := fun k =>
              if (A *ᵥ z) k < b k then |(A *ᵥ wExt) k| / (b k - (A *ᵥ z) k) else 0)
              (fun k _ => by
                split_ifs with hk
                · exact div_nonneg (abs_nonneg _) (sub_nonneg.2 hk.le)
                · exact le_rfl) hiR
          have hle : t * |(A *ᵥ wExt) i| ≤ b i - (A *ᵥ z) i := by
            rw [div_le_iff₀ hgap] at hterm
            have h1 : |(A *ᵥ wExt) i| ≤ (1 + S1 + S2) * (b i - (A *ᵥ z) i) := by nlinarith
            simpa only [t, inv_mul_le_iff₀ (show 0 < 1 + S1 + S2 by linarith)] using h1
          have habs : |s * (A *ᵥ wExt) i| ≤ b i - (A *ᵥ z) i := by
            rw [abs_mul]
            exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans hle
          linarith [(abs_le.1 habs).2]
        · have hiT : i ∈ T := Finset.mem_filter.2 ⟨Finset.mem_union_left E hiR, heq⟩
          rw [hAw_zero i hiT, mul_zero, add_zero, heq]
      · have hiT : i ∈ T := Finset.mem_filter.2 ⟨Finset.mem_union_right R hiE, hzE i hiE⟩
        simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hAw_zero i hiT, mul_zero, add_zero, hzE i hiE]
      · simp [wExt, hfixed_not_F j hj, hzFix j hj]
    have hseg : z ∈ openSegment ℝ (z + t • wExt) (z + (-t) • wExt) :=
      ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, by
        ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
    have heq : z + t • wExt = z :=
      hz.2 (hmem t (abs_of_pos htpos).le) (hmem (-t) (by rw [abs_neg, abs_of_pos htpos])) hseg
    have hwExt0 : wExt = 0 := (smul_eq_zero.1 (add_eq_left.1 heq)).resolve_left htpos.ne'
    ext ⟨j, hj⟩
    have := congrFun hwExt0 j
    simpa [wExt, hj] using this
  -- Step 2: Derive the dimension bound `F.card ≤ finrank W` and `F.card ≤ T.card`.
  set W : Submodule ℝ (F → ℝ) :=
    Submodule.span ℝ (Set.range fun i : T => fun j : F => A i.1 j.1)
  have hfinrank : F.card ≤ Module.finrank ℝ W := by
    let bW := Module.finBasis ℝ W
    let L : (F → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ W) → ℝ) :=
      { toFun := fun w k => (bW k).1 ⬝ᵥ w
        map_add' := fun u v => funext fun k => dotProduct_add _ u v
        map_smul' := fun r u => funext fun k => dotProduct_smul r _ u }
    have hLinj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      refine hker w fun i hi => ?_
      let v : W := ⟨fun j : F => A i j.1, Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩⟩
      have hrepr : (fun j : F => A i j.1) = ∑ k, bW.repr v k • (bW k).1 := by
        have h1 : (∑ k, bW.repr v k • bW k : W) = v := bW.sum_repr v
        simpa only [v, Submodule.coe_sum, Submodule.coe_smul_of_tower] using
          congrArg Subtype.val h1.symm
      calc
        ∑ j : F, A i j.1 * w j = (fun j : F => A i j.1) ⬝ᵥ w := rfl
        _ = (∑ k, bW.repr v k • (bW k).1) ⬝ᵥ w := congrArg (· ⬝ᵥ w) hrepr
        _ = ∑ k, bW.repr v k * ((bW k).1 ⬝ᵥ w) := by
            rw [sum_dotProduct]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [smul_dotProduct, smul_eq_mul]
        _ = 0 := Finset.sum_eq_zero fun k _ => by
            have hk : (bW k).1 ⬝ᵥ w = 0 := congrFun hw k
            rw [hk, mul_zero]
    have h := LinearMap.finrank_le_finrank_of_injective hLinj
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin] using h
  have hleT : Module.finrank ℝ W ≤ T.card := by
    have h := finrank_span_le_card (R := ℝ) (Set.range fun i : T => fun j : F => A i.1 j.1)
    have hcard : (Set.range fun i : T => fun j : F => A i.1 j.1).toFinset.card ≤ T.card := by
      have hsub : (Set.range fun i : T => fun j : F => A i.1 j.1).toFinset =
          Finset.univ.image (fun i : T => fun j : F => A i.1 j.1) := by
        ext v; simp
      rw [hsub]
      exact Finset.card_image_le.trans (by simp)
    exact h.trans (by simpa only [Set.toFinset_card] using hcard)
  exact ⟨hker, hfinrank, hfinrank.trans hleT⟩

/-- Every bounded closed polyhedron contained in `[0, 1]^ι` is compact. -/
theorem isCompact_box_polyhedron {m : Type*} (A : Matrix m ι ℝ) (b : m → ℝ)
    (R E : Finset m) (fixed : Finset ι) (z₀ : ι → ℝ) :
    IsCompact {x : ι → ℝ | (∀ j, 0 ≤ x j) ∧ (∀ j, x j ≤ 1) ∧
      (∀ i ∈ R, (A *ᵥ x) i ≤ b i) ∧ (∀ i ∈ E, (A *ᵥ x) i = b i) ∧
      (∀ j ∈ fixed, x j = z₀ j)} := by
  refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := (1 : ι → ℝ))).of_isClosed_subset ?_
    fun x hx => ⟨hx.1, hx.2.1⟩
  have hcont_mul (i : m) : Continuous (fun x : ι → ℝ => (A *ᵥ x) i) :=
    continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j)
  have h1 : IsClosed {x : ι → ℝ | ∀ j, 0 ≤ x j} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
  have h2 : IsClosed {x : ι → ℝ | ∀ j, x j ≤ 1} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (continuous_apply j) continuous_const
  have h3 : IsClosed {x : ι → ℝ | ∀ i ∈ R, (A *ᵥ x) i ≤ b i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le (hcont_mul i) continuous_const
  have h4 : IsClosed {x : ι → ℝ | ∀ i ∈ E, (A *ᵥ x) i = b i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (hcont_mul i) continuous_const
  have h5 : IsClosed {x : ι → ℝ | ∀ j ∈ fixed, x j = z₀ j} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply j) continuous_const
  simpa only [Set.ofPred_and] using h1.inter (h2.inter (h3.inter (h4.inter h5)))

end OptimizationAndRounding

end Papers.arxiv_2502_02503
