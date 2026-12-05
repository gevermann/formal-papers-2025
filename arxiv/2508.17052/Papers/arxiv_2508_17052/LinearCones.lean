module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Kharitonov, Argam Ohanyan,
   "Topological cones and positively polarizable hyperbolic norms", arXiv:2508.17052,
   https://arxiv.org/abs/2508.17052v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semimodule.Boolean
public import Mathlib.Algebra.Order.Nonneg.Field
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Geometry.Convex.Cone.Pointed

/-!
# Linear Cones and Their Spanned Vector Spaces

This module formalizes the algebraic theory of linear cones over totally ordered fields and their
universal spanned vector spaces from Ethan Kharitonov and Argam Ohanyan, *Topological cones and
positively polarizable hyperbolic norms* (`arXiv:2508.17052v2`).

Over a totally ordered field `K` (`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`) with
nonnegative scalar semifield `Nonneg K`, a linear cone is an additively cancellative commutative
monoid `F` equipped with a `Module (Nonneg K) F` structure, and a proper linear cone additionally
satisfies `IsZeroSumFree F`. We equip the Grothendieck group `Algebra.GrothendieckAddGroup F` with
its canonical `K`-vector space structure, prove existence and uniqueness of the universal span,
verify that `F` embeds as a generating convex cone (salient if and only if `F` is proper), and
identify the Grothendieck span of any generating `PointedCone K V` inside an ambient `K`-vector
space `V` with `V` itself.

## Main declarations

* Totally ordered fields and sign decomposition:
  `LinearCone.isStrictOrderedRing_of_field_axioms`, `LinearCone.ratOrderEmbedding`,
  `LinearCone.nonnegSet`, `LinearCone.nonposSet`, `LinearCone.nonnegSet_union_nonposSet`,
  `LinearCone.nonnegSet_inter_nonposSet`, `LinearCone.add_mem_nonnegSet`,
  `LinearCone.one_mem_nonnegSet_diff_zero`, `LinearCone.mul_mem_nonnegSet_diff_zero`,
  `LinearCone.inv_mem_nonnegSet_diff_zero`, `LinearCone.nonnegDiffZeroCommGroup`.
* Linear cones, properness, and `K₊`-linear maps:
  `LinearCone.zero_smul_of_add_smul`, `LinearCone.smul_zero_of_smul_add`,
  `LinearCone.moduleOfConeAxioms`, `LinearCone.isZeroSumFree_iff_no_negatives`,
  `LinearCone.mkLinearMap`, `LinearCone.map_linearComb_iff`.
* Universal property and uniqueness of spans:
  `LinearCone.IsSpan`, `LinearCone.IsSpan.lift`, `LinearCone.IsSpan.hom_ext`,
  `LinearCone.IsSpan.uniqueLinearEquivUniv`, `LinearCone.IsSpan.uniqueLinearEquiv`,
  `LinearCone.IsSpan.eq_uniqueLinearEquiv`.
* Grothendieck group `K`-vector space structure, universal lift, and cone geometry:
  `LinearCone.instModuleGrothendieckAddGroup`, `LinearCone.toSpan`,
  `LinearCone.toSpan_injective`, `LinearCone.toSpan_sub_eq_toSpan_sub_iff`,
  `LinearCone.exists_toSpan_sub`, `LinearCone.range_toSpan_sub_range_toSpan`,
  `LinearCone.spanLift`, `LinearCone.spanLiftEquiv`, `LinearCone.isSpan_toSpan`,
  `LinearCone.imagePointedCone`, `LinearCone.convex_range_toSpan`,
  `LinearCone.span_range_toSpan`, `LinearCone.isReproducing_imagePointedCone`,
  `LinearCone.eq_zero_of_mem_range_toSpan_of_neg_mem`, `LinearCone.salient_imagePointedCone`,
  `LinearCone.isZeroSumFree_imagePointedCone`,
  `LinearCone.isZeroSumFree_iff_salient_imagePointedCone`.
* Ambient generating pointed cones and orthant benchmark:
  `PointedCone.isZeroSumFree_iff`, `PointedCone.isZeroSumFree_iff_salient`,
  `PointedCone.span_eq_top_iff_sub_eq_univ`, `LinearCone.subconeSpanLinearEquiv`,
  `LinearCone.isSpan_subtype_of_sub_eq_univ`, `LinearCone.positiveOrthant_sub_eq_univ`,
  `LinearCone.positiveOrthantSpanLinearEquiv`, `LinearCone.isZeroSumFree_positiveOrthant`,
  `LinearCone.not_isZeroSumFree_top_pointedCone`.

## Source correspondence

* `Hypnorm.tex` (`\label{Section: linearcones}`, Section 2.1):
  * Definition 2.1 and characteristic-zero observation (`Hypnorm.tex:342-350`):
    `LinearCone.isStrictOrderedRing_of_field_axioms`, `LinearCone.ratOrderEmbedding`.
  * Remark 2.2 (`Hypnorm.tex:352-354`):
    `LinearCone.nonnegSet`, `LinearCone.nonposSet`, `LinearCone.nonnegSet_union_nonposSet`,
    `LinearCone.nonnegSet_inter_nonposSet`, `LinearCone.add_mem_nonnegSet`,
    `LinearCone.one_mem_nonnegSet_diff_zero`, `LinearCone.mul_mem_nonnegSet_diff_zero`,
    `LinearCone.inv_mem_nonnegSet_diff_zero`, `LinearCone.nonnegDiffZeroCommGroup`.
  * Definition 2.3 (`Hypnorm.tex:356-365`, linear cones and properness):
    `LinearCone.zero_smul_of_add_smul`, `LinearCone.smul_zero_of_smul_add`,
    `LinearCone.moduleOfConeAxioms`, `LinearCone.isZeroSumFree_iff_no_negatives`.
  * Definition 2.4 (`Hypnorm.tex:367-372`, `K₊`-linear maps):
    `LinearCone.mkLinearMap`, `LinearCone.map_linearComb_iff`.
  * Definition 2.5 and Lemma 2.6 (`\label{Lemma: Uniqueness of spans}`, `Hypnorm.tex:374-388`):
    `LinearCone.IsSpan`, `LinearCone.IsSpan.uniqueLinearEquiv`,
    `LinearCone.IsSpan.eq_uniqueLinearEquiv`, `LinearCone.IsSpan.uniqueLinearEquivUniv`.
  * Theorem 2.7 (`\label{Theorem: existenceofspans}`, `Hypnorm.tex:390-399`):
    `LinearCone.instModuleGrothendieckAddGroup`, `LinearCone.toSpan`,
    `LinearCone.toSpan_injective`, `LinearCone.toSpan_sub_eq_toSpan_sub_iff`,
    `LinearCone.exists_toSpan_sub`, `LinearCone.range_toSpan_sub_range_toSpan`,
    `LinearCone.spanLift`, `LinearCone.spanLiftEquiv`, `LinearCone.isSpan_toSpan`,
    `LinearCone.imagePointedCone`, `LinearCone.convex_range_toSpan`,
    `LinearCone.span_range_toSpan`, `LinearCone.salient_imagePointedCone`,
    `LinearCone.isZeroSumFree_imagePointedCone`,
    `LinearCone.isZeroSumFree_iff_salient_imagePointedCone`,
    `LinearCone.subconeSpanLinearEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2508_17052

open scoped Papers.arxiv_2508_17052

namespace LinearCone

/-! ### Totally Ordered Fields and Sign Decomposition -/

section OrderedField

/-- A field equipped with a linear order whose addition is translation-invariant and whose
nonnegative elements are closed under multiplication satisfies `IsStrictOrderedRing`. -/
theorem isStrictOrderedRing_of_field_axioms {K : Type*} [Field K] [LinearOrder K]
    (h_add : ∀ μ lam ν : K, μ ≤ lam → μ + ν ≤ lam + ν)
    (h_mul : ∀ lam μ : K, 0 ≤ lam → 0 ≤ μ → 0 ≤ lam * μ) :
    IsStrictOrderedRing K := by
  have h_add_lt : ∀ {a b : K} (c : K), a < b → a + c < b + c := fun {a b} c hab ↦
    lt_of_le_of_ne (h_add a b c hab.le) fun heq ↦ hab.ne (add_right_cancel heq)
  have h_zero_lt_one : (0 : K) < 1 := by
    rcases lt_trichotomy (0 : K) 1 with hpos | hzero | hneg
    · exact hpos
    · exact absurd hzero.symm one_ne_zero
    · have hneg1 : (0 : K) < -1 := by simpa using h_add_lt (-1) hneg
      have h1 : (0 : K) ≤ (-1) * (-1) := h_mul (-1) (-1) hneg1.le hneg1.le
      simp only [neg_mul_neg, mul_one] at h1
      exact absurd h1 (not_le_of_gt hneg)
  have h_mul_lt_left : ∀ (a : K), 0 < a → ∀ ⦃b c : K⦄, b < c → a * b < a * c := by
    intro a ha b c hbc
    have hsub_pos : 0 < c - b := by
      simpa [sub_eq_add_neg] using h_add_lt (-b) hbc
    have hprod_nonneg : 0 ≤ a * (c - b) := h_mul a (c - b) ha.le hsub_pos.le
    have hle : a * b ≤ a * c := by
      have hstep := h_add 0 (a * (c - b)) (a * b) hprod_nonneg
      simpa [mul_sub, sub_add_cancel] using hstep
    exact lt_of_le_of_ne hle fun heq ↦ hbc.ne (mul_left_cancel₀ ha.ne' heq)
  exact
    { add_le_add_left := fun a b hab c ↦ by simpa [add_comm c] using h_add a b c hab
      le_of_add_le_add_left := fun a b c hab ↦ by
        simpa [add_comm (-a), add_neg_cancel_left] using h_add (a + b) (a + c) (-a) hab
      zero_le_one := h_zero_lt_one.le
      exists_pair_ne := ⟨0, 1, zero_ne_one⟩
      mul_lt_mul_of_pos_left := h_mul_lt_left
      mul_lt_mul_of_pos_right := fun a ha b c hbc ↦ by
        simpa [mul_comm] using h_mul_lt_left a ha hbc }

/-- The canonical order-preserving field embedding `ℚ ↪o K` into any totally ordered field `K`,
induced by `Rat.castHom K`. -/
def ratOrderEmbedding (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ℚ ↪o K :=
  OrderEmbedding.ofStrictMono (Rat.castHom K) Rat.cast_strictMono

theorem ratOrderEmbedding_def (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ratOrderEmbedding K = OrderEmbedding.ofStrictMono (Rat.castHom K) Rat.cast_strictMono :=
  rfl

/-- Applying `ratOrderEmbedding K` to `q : ℚ` evaluates to the canonical rational cast `(q : K)`. -/
theorem ratOrderEmbedding_apply (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q : ℚ) : ratOrderEmbedding K q = (q : K) :=
  rfl

@[simp, grind =]
theorem ratOrderEmbedding_zero (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ratOrderEmbedding K 0 = 0 :=
  Rat.cast_zero

@[simp, grind =]
theorem ratOrderEmbedding_one (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ratOrderEmbedding K 1 = 1 :=
  Rat.cast_one

@[simp, grind =]
theorem ratOrderEmbedding_add (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p q : ℚ) : ratOrderEmbedding K (p + q) = ratOrderEmbedding K p + ratOrderEmbedding K q :=
  Rat.cast_add p q

@[simp, grind =]
theorem ratOrderEmbedding_mul (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p q : ℚ) : ratOrderEmbedding K (p * q) = ratOrderEmbedding K p * ratOrderEmbedding K q :=
  Rat.cast_mul p q

@[simp, grind =]
theorem ratOrderEmbedding_neg (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q : ℚ) : ratOrderEmbedding K (-q) = -ratOrderEmbedding K q :=
  Rat.cast_neg q

@[simp, grind =]
theorem ratOrderEmbedding_sub (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p q : ℚ) : ratOrderEmbedding K (p - q) = ratOrderEmbedding K p - ratOrderEmbedding K q :=
  Rat.cast_sub p q

@[simp, grind =]
theorem ratOrderEmbedding_inv (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q : ℚ) : ratOrderEmbedding K q⁻¹ = (ratOrderEmbedding K q)⁻¹ :=
  Rat.cast_inv q

@[simp, grind =]
theorem ratOrderEmbedding_div (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p q : ℚ) : ratOrderEmbedding K (p / q) = ratOrderEmbedding K p / ratOrderEmbedding K q :=
  Rat.cast_div p q

/-- The set `K₊ = {x : K | 0 ≤ x}` of nonnegative elements in a type with zero and `≤`. -/
def nonnegSet (K : Type*) [Zero K] [LE K] : Set K :=
  {x : K | 0 ≤ x}

/-- The set `K₋ = {x : K | x ≤ 0}` of nonpositive elements in a type with zero and `≤`. -/
def nonposSet (K : Type*) [Zero K] [LE K] : Set K :=
  {x : K | x ≤ 0}

theorem nonnegSet_def (K : Type*) [Zero K] [LE K] :
    nonnegSet K = {x : K | 0 ≤ x} :=
  rfl

theorem nonposSet_def (K : Type*) [Zero K] [LE K] :
    nonposSet K = {x : K | x ≤ 0} :=
  rfl

@[simp, grind =]
theorem mem_nonnegSet {K : Type*} [Zero K] [LE K] {x : K} :
    x ∈ nonnegSet K ↔ 0 ≤ x :=
  Iff.rfl

@[simp, grind =]
theorem mem_nonposSet {K : Type*} [Zero K] [LE K] {x : K} :
    x ∈ nonposSet K ↔ x ≤ 0 :=
  Iff.rfl

/-- Every linearly ordered type with `0` is the union of its nonnegative and nonpositive sets. -/
@[simp]
theorem nonnegSet_union_nonposSet (K : Type*) [Zero K] [LinearOrder K] :
    nonnegSet K ∪ nonposSet K = Set.univ := by
  ext x
  simp only [Set.mem_union, mem_nonnegSet, mem_nonposSet, Set.mem_univ, iff_true]
  exact le_total 0 x

/-- In a partial order with `0`, the nonnegative and nonpositive sets meet exclusively at `{0}`. -/
@[simp]
theorem nonnegSet_inter_nonposSet (K : Type*) [Zero K] [PartialOrder K] :
    nonnegSet K ∩ nonposSet K = {0} := by
  ext x
  simp only [Set.mem_inter_iff, mem_nonnegSet, mem_nonposSet, Set.mem_singleton_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₂ h₁, fun h ↦ ⟨h.symm.le, h.le⟩⟩

/-- Nonnegative elements of a totally ordered field are closed under addition. -/
theorem add_mem_nonnegSet {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b : K} (ha : a ∈ nonnegSet K) (hb : b ∈ nonnegSet K) :
    a + b ∈ nonnegSet K :=
  add_nonneg ha hb

/-- Strictly positive elements `K₊ \ {0}` of a totally ordered field are closed under
multiplication. -/
theorem mul_mem_nonnegSet_diff_zero {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b : K} (ha : a ∈ nonnegSet K \ {0}) (hb : b ∈ nonnegSet K \ {0}) :
    a * b ∈ nonnegSet K \ {0} :=
  ⟨mul_nonneg ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩

/-- The multiplicative identity `1` belongs to `K₊ \ {0}` in any totally ordered field `K`. -/
theorem one_mem_nonnegSet_diff_zero {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (1 : K) ∈ nonnegSet K \ {0} :=
  ⟨zero_le_one, one_ne_zero⟩

/-- Strictly positive elements `K₊ \ {0}` of a totally ordered field are closed under taking
multiplicative inverses. -/
theorem inv_mem_nonnegSet_diff_zero {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a : K} (ha : a ∈ nonnegSet K \ {0}) :
    a⁻¹ ∈ nonnegSet K \ {0} :=
  ⟨inv_nonneg.mpr ha.1, inv_ne_zero ha.2⟩

/-- Multiplication equips `K₊ \ {0}` with a commutative group structure in any totally ordered
field `K`. -/
@[instance_reducible]
noncomputable def nonnegDiffZeroCommGroup (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : CommGroup {x : K // x ∈ nonnegSet K \ {0}} where
  mul a b := ⟨a.1 * b.1, mul_mem_nonnegSet_diff_zero a.2 b.2⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one := ⟨1, one_mem_nonnegSet_diff_zero⟩
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv a := ⟨a.1⁻¹, inv_mem_nonnegSet_diff_zero a.2⟩
  div a b := ⟨a.1 / b.1, by
    rw [div_eq_mul_inv]
    exact mul_mem_nonnegSet_diff_zero a.2 (inv_mem_nonnegSet_diff_zero b.2)⟩
  div_eq_mul_inv a b := Subtype.ext (div_eq_mul_inv a.1 b.1)
  inv_mul_cancel a := Subtype.ext (inv_mul_cancel₀ a.2.2)
  mul_comm a b := Subtype.ext (mul_comm a.1 b.1)

end OrderedField

/-! ### Linear Cones, Properness, and `K₊`-Linear Maps -/

section ConeAxioms

/-- In an additively cancellative commutative monoid, right distributivity of scalar addition forces
`0 • v = 0` for every vector `v`. -/
theorem zero_smul_of_add_smul {S F : Type*} [AddMonoid S] [AddCommMonoid F] [IsCancelAdd F]
    [SMul S F] (h_add_smul : ∀ (c d : S) (v : F), (c + d) • v = c • v + d • v) (v : F) :
    (0 : S) • v = 0 :=
  add_left_cancel (a := (0 : S) • v) <| by
    rw [← h_add_smul, add_zero, add_zero]

/-- In an additively cancellative commutative monoid, left distributivity over vector addition
forces `c • 0 = 0` for every scalar `c`. -/
theorem smul_zero_of_smul_add {S F : Type*} [AddCommMonoid F] [IsCancelAdd F] [SMul S F]
    (h_smul_add : ∀ (c : S) (v w : F), c • (v + w) = c • v + c • w) (c : S) :
    c • (0 : F) = 0 :=
  add_left_cancel (a := c • (0 : F)) <| by
    rw [← h_smul_add, add_zero, add_zero]

/-- Assembles a `Module (Nonneg K) F` structure on an additively cancellative commutative monoid `F`
from the four linear-cone axioms `smul_add`, `add_smul`, `mul_smul`, and `one_smul`, deriving
`zero_smul` and `smul_zero` automatically from additive cancellativity. -/
@[instance_reducible]
def moduleOfConeAxioms {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [IsCancelAdd F] [SMul (Nonneg K) F]
    (h_smul_add : ∀ (c : Nonneg K) (v w : F), c • (v + w) = c • v + c • w)
    (h_add_smul : ∀ (c d : Nonneg K) (v : F), (c + d) • v = c • v + d • v)
    (h_mul_smul : ∀ (c d : Nonneg K) (v : F), c • (d • v) = (c * d) • v)
    (h_one_smul : ∀ v : F, (1 : Nonneg K) • v = v) :
    Module (Nonneg K) F where
  smul := (· • ·)
  one_smul := h_one_smul
  mul_smul c d v := (h_mul_smul c d v).symm
  smul_zero := smul_zero_of_smul_add h_smul_add
  smul_add := h_smul_add
  add_smul := h_add_smul
  zero_smul := zero_smul_of_add_smul h_add_smul

@[simp]
theorem moduleOfConeAxioms_smul {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [IsCancelAdd F] [SMul (Nonneg K) F]
    (h_smul_add : ∀ (c : Nonneg K) (v w : F), c • (v + w) = c • v + c • w)
    (h_add_smul : ∀ (c d : Nonneg K) (v : F), (c + d) • v = c • v + d • v)
    (h_mul_smul : ∀ (c d : Nonneg K) (v : F), c • (d • v) = (c * d) • v)
    (h_one_smul : ∀ v : F, (1 : Nonneg K) • v = v) (c : Nonneg K) (v : F) :
    (moduleOfConeAxioms h_smul_add h_add_smul h_mul_smul h_one_smul).smul c v = c • v :=
  rfl

/-- An additive commutative monoid `F` is zero-sum-free (proper / pointed at `0`) if and only if no
nonzero element `v ∈ F \ {0}` admits an additive inverse in `F`. -/
theorem isZeroSumFree_iff_no_negatives {F : Type*} [AddCommMonoid F] :
    IsZeroSumFree F ↔ ∀ v : F, v ≠ 0 → ∀ w : F, v + w ≠ 0 := by
  constructor
  · intro _ v hv w hvw
    exact hv (IsZeroSumFree.eq_zero_of_add_eq_zero_left hvw)
  · intro h
    refine IsZeroSumFree.of_comm fun {v w} hvw ↦ ?_
    by_contra hv
    exact h v hv w hvw

/-- Constructs a `Nonneg K`-linear map `F →ₗ[Nonneg K] W` from the single conical-combination
identity `f (a • v + b • w) = a • f v + b • f w`. -/
def mkLinearMap {K F W : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F] [AddCommMonoid W] [Module (Nonneg K) W]
    (f : F → W)
    (hf : ∀ (a b : Nonneg K) (v w : F), f (a • v + b • w) = a • f v + b • f w) :
    F →ₗ[Nonneg K] W where
  toFun := f
  map_add' v w := by simpa only [one_smul] using hf 1 1 v w
  map_smul' a v := by simpa only [zero_smul, add_zero, RingHom.id_apply] using hf a 0 v 0

theorem mkLinearMap_def {K F W : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F] [AddCommMonoid W] [Module (Nonneg K) W]
    (f : F → W)
    (hf : ∀ (a b : Nonneg K) (v w : F), f (a • v + b • w) = a • f v + b • f w) :
    (mkLinearMap f hf : F → W) = f :=
  rfl

@[simp, grind =]
theorem mkLinearMap_apply {K F W : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F] [AddCommMonoid W] [Module (Nonneg K) W]
    (f : F → W)
    (hf : ∀ (a b : Nonneg K) (v w : F), f (a • v + b • w) = a • f v + b • f w) (v : F) :
    mkLinearMap f hf v = f v :=
  rfl

/-- A map `f : F → W` between `Nonneg K`-modules preserves all two-term conical combinations if and
only if it preserves binary addition and `Nonneg K`-scalar multiplication. -/
theorem map_linearComb_iff {K F W : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F] [AddCommMonoid W] [Module (Nonneg K) W]
    {f : F → W} :
    (∀ (a b : Nonneg K) (v w : F), f (a • v + b • w) = a • f v + b • f w) ↔
      (∀ v w : F, f (v + w) = f v + f w) ∧ (∀ (a : Nonneg K) (v : F), f (a • v) = a • f v) := by
  constructor
  · intro hf
    exact ⟨(mkLinearMap f hf).map_add, (mkLinearMap f hf).map_smul⟩
  · rintro ⟨hadd, hsmul⟩ a b v w
    rw [hadd, hsmul, hsmul]

end ConeAxioms

/-! ### Universal Property and Uniqueness of Spans -/

section UniversalSpan

/-- A `K`-vector space `V` together with a `Nonneg K`-linear map `ι : F →ₗ[Nonneg K] V` is a
*span* of `F` (at target universe `w`) if every `Nonneg K`-linear map `f : F →ₗ[Nonneg K] W` into a
`K`-vector space `W : Type w` extends to a unique `K`-linear map `g : V →ₗ[K] W` along `ι`. -/
def IsSpan.{w} (K : Type*) {F V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F] [AddCommGroup V] [Module K V]
    (ι : F →ₗ[Nonneg K] V) : Prop :=
  ∀ (W : Type w) [AddCommGroup W] [Module K W] (f : F →ₗ[Nonneg K] W),
    ∃! g : V →ₗ[K] W, ∀ x : F, g (ι x) = f x

theorem isSpan_def.{w} (K : Type*) {F V : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommMonoid F] [Module (Nonneg K) F] [AddCommGroup V] [Module K V]
    (ι : F →ₗ[Nonneg K] V) :
    IsSpan.{w} K ι =
      ∀ (W : Type w) [AddCommGroup W] [Module K W] (f : F →ₗ[Nonneg K] W),
        ∃! g : V →ₗ[K] W, ∀ x : F, g (ι x) = f x :=
  rfl

@[simp, grind =]
theorem isSpan_iff.{w} {K F V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F] [AddCommGroup V] [Module K V]
    {ι : F →ₗ[Nonneg K] V} :
    IsSpan.{w} K ι ↔
      ∀ (W : Type w) [AddCommGroup W] [Module K W] (f : F →ₗ[Nonneg K] W),
        ∃! g : V →ₗ[K] W, ∀ x : F, g (ι x) = f x :=
  Iff.rfl

namespace IsSpan

section Lift

variable {K F V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommMonoid F] [Module (Nonneg K) F] [AddCommGroup V] [Module K V]
  {ι : F →ₗ[Nonneg K] V}

/-- The unique `K`-linear extension `V →ₗ[K] W` of `f : F →ₗ[Nonneg K] W` witnessing `IsSpan`. -/
noncomputable def lift.{w} (h : IsSpan.{w} K ι) {W : Type w} [AddCommGroup W] [Module K W]
    (f : F →ₗ[Nonneg K] W) : V →ₗ[K] W :=
  (h W f).choose

theorem lift_def.{w} (h : IsSpan.{w} K ι) {W : Type w} [AddCommGroup W] [Module K W]
    (f : F →ₗ[Nonneg K] W) :
    h.lift f = (h W f).choose :=
  rfl

@[simp, grind =]
theorem lift_apply.{w} (h : IsSpan.{w} K ι) {W : Type w} [AddCommGroup W] [Module K W]
    (f : F →ₗ[Nonneg K] W) (x : F) :
    h.lift f (ι x) = f x :=
  (h W f).choose_spec.1 x

/-- Any `K`-linear map `g : V →ₗ[K] W` satisfying `g (ι x) = f x` for all `x : F` coincides with
`h.lift f`. -/
theorem eq_lift.{w} (h : IsSpan.{w} K ι) {W : Type w} [AddCommGroup W] [Module K W]
    (f : F →ₗ[Nonneg K] W) {g : V →ₗ[K] W} (hg : ∀ x : F, g (ι x) = f x) :
    g = h.lift f :=
  (h W f).choose_spec.2 g hg

/-- Two `K`-linear maps out of a span `V` are equal as soon as they agree on `ι x` for all
`x : F`. -/
theorem hom_ext.{w} (h : IsSpan.{w} K ι) {W : Type w} [AddCommGroup W] [Module K W]
    {g₁ g₂ : V →ₗ[K] W} (heq : ∀ x : F, g₁ (ι x) = g₂ (ι x)) :
    g₁ = g₂ := by
  let f : F →ₗ[Nonneg K] W := (g₂.restrictScalars (Nonneg K)).comp ι
  exact (h.eq_lift f heq).trans (h.eq_lift f fun _ ↦ rfl).symm

end Lift

section Uniqueness

/-- Universe-polymorphic uniqueness of spans: any two spans `(V₁, ι₁)` and `(V₂, ι₂)` of `F` over
`K` are canonically isomorphic via a unique `K`-linear equivalence intertwining `ι₁` and `ι₂`. -/
noncomputable def uniqueLinearEquivUniv.{u₁, u₂} {K F : Type*} {V₁ : Type u₁} {V₂ : Type u₂}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {ι₁ : F →ₗ[Nonneg K] V₁} {ι₂ : F →ₗ[Nonneg K] V₂}
    (h₁₁ : IsSpan.{u₁} K ι₁) (h₁₂ : IsSpan.{u₂} K ι₁)
    (h₂₁ : IsSpan.{u₁} K ι₂) (h₂₂ : IsSpan.{u₂} K ι₂) :
    V₁ ≃ₗ[K] V₂ :=
  LinearEquiv.ofLinearMap (h₁₂.lift ι₂) (h₂₁.lift ι₁)
    (h₂₂.hom_ext fun x ↦ by simp)
    (h₁₁.hom_ext fun x ↦ by simp)

@[simp, grind =]
theorem uniqueLinearEquivUniv_apply_ι.{u₁, u₂} {K F : Type*} {V₁ : Type u₁} {V₂ : Type u₂}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {ι₁ : F →ₗ[Nonneg K] V₁} {ι₂ : F →ₗ[Nonneg K] V₂}
    (h₁₁ : IsSpan.{u₁} K ι₁) (h₁₂ : IsSpan.{u₂} K ι₁)
    (h₂₁ : IsSpan.{u₁} K ι₂) (h₂₂ : IsSpan.{u₂} K ι₂) (x : F) :
    uniqueLinearEquivUniv h₁₁ h₁₂ h₂₁ h₂₂ (ι₁ x) = ι₂ x :=
  h₁₂.lift_apply ι₂ x

/-- Any `K`-linear equivalence `e : V₁ ≃ₗ[K] V₂` intertwining `ι₁` and `ι₂` equals
`uniqueLinearEquivUniv`. -/
theorem eq_uniqueLinearEquivUniv.{u₁, u₂} {K F : Type*} {V₁ : Type u₁} {V₂ : Type u₂}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {ι₁ : F →ₗ[Nonneg K] V₁} {ι₂ : F →ₗ[Nonneg K] V₂}
    (h₁₁ : IsSpan.{u₁} K ι₁) (h₁₂ : IsSpan.{u₂} K ι₁)
    (h₂₁ : IsSpan.{u₁} K ι₂) (h₂₂ : IsSpan.{u₂} K ι₂)
    {e : V₁ ≃ₗ[K] V₂} (he : ∀ x : F, e (ι₁ x) = ι₂ x) :
    e = uniqueLinearEquivUniv h₁₁ h₁₂ h₂₁ h₂₂ :=
  LinearEquiv.toLinearMap_injective (h₁₂.eq_lift ι₂ he)

/-- Uniqueness of spans in a common universe `u`: any two spans `(V₁, ι₁)` and `(V₂, ι₂)` of `F`
are isomorphic as `K`-vector spaces via a unique `K`-linear equivalence intertwining `ι₁` and
`ι₂`. -/
noncomputable def uniqueLinearEquiv.{u} {K F : Type*} {V₁ V₂ : Type u}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {ι₁ : F →ₗ[Nonneg K] V₁} {ι₂ : F →ₗ[Nonneg K] V₂}
    (h₁ : IsSpan.{u} K ι₁) (h₂ : IsSpan.{u} K ι₂) :
    V₁ ≃ₗ[K] V₂ :=
  uniqueLinearEquivUniv h₁ h₁ h₂ h₂

@[simp, grind =]
theorem uniqueLinearEquiv_apply_ι.{u} {K F : Type*} {V₁ V₂ : Type u}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {ι₁ : F →ₗ[Nonneg K] V₁} {ι₂ : F →ₗ[Nonneg K] V₂}
    (h₁ : IsSpan.{u} K ι₁) (h₂ : IsSpan.{u} K ι₂) (x : F) :
    h₁.uniqueLinearEquiv h₂ (ι₁ x) = ι₂ x :=
  h₁.lift_apply ι₂ x

/-- Any `K`-linear equivalence `e : V₁ ≃ₗ[K] V₂` satisfying `e (ι₁ x) = ι₂ x` for all `x : F`
coincides with `h₁.uniqueLinearEquiv h₂`. -/
theorem eq_uniqueLinearEquiv.{u} {K F : Type*} {V₁ V₂ : Type u}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {ι₁ : F →ₗ[Nonneg K] V₁} {ι₂ : F →ₗ[Nonneg K] V₂}
    (h₁ : IsSpan.{u} K ι₁) (h₂ : IsSpan.{u} K ι₂)
    {e : V₁ ≃ₗ[K] V₂} (he : ∀ x : F, e (ι₁ x) = ι₂ x) :
    e = h₁.uniqueLinearEquiv h₂ :=
  eq_uniqueLinearEquivUniv h₁ h₁ h₂ h₂ he

@[simp]
theorem uniqueLinearEquiv_symm.{u} {K F : Type*} {V₁ V₂ : Type u}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {ι₁ : F →ₗ[Nonneg K] V₁} {ι₂ : F →ₗ[Nonneg K] V₂}
    (h₁ : IsSpan.{u} K ι₁) (h₂ : IsSpan.{u} K ι₂) :
    (h₁.uniqueLinearEquiv h₂).symm = h₂.uniqueLinearEquiv h₁ :=
  rfl

end Uniqueness

end IsSpan

end UniversalSpan

/-! ### Existence and Structure of `span(F)` via the Grothendieck Group -/

section GrothendieckSpan

private lemma grothendieck_lift_of {M G : Type*} [AddCommMonoid M] [AddCommGroup G]
    (f : M →+ G) (x : M) :
    Algebra.GrothendieckAddGroup.lift f (Algebra.GrothendieckAddGroup.of x) = f x :=
  DFunLike.congr_fun
    ((Algebra.GrothendieckAddGroup.lift_symm_apply _).symm.trans
      (Algebra.GrothendieckAddGroup.lift.symm_apply_apply f)) x

private lemma grothendieck_hom_ext {M G : Type*} [AddCommMonoid M] [AddCommGroup G]
    {g₁ g₂ : Algebra.GrothendieckAddGroup M →+ G}
    (h : ∀ x : M, g₁ (Algebra.GrothendieckAddGroup.of x) =
      g₂ (Algebra.GrothendieckAddGroup.of x)) :
    g₁ = g₂ :=
  Algebra.GrothendieckAddGroup.lift.symm.injective (AddMonoidHom.ext h)

section ModuleConstruction

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommMonoid F] [Module (Nonneg K) F]

private noncomputable def nonnegSMulHom (c : Nonneg K) :
    Algebra.GrothendieckAddGroup F →+ Algebra.GrothendieckAddGroup F :=
  Algebra.GrothendieckAddGroup.lift
    { toFun := fun x ↦ Algebra.GrothendieckAddGroup.of (c • x)
      map_zero' := by simp
      map_add' := fun x y ↦ by rw [smul_add, map_add] }

private lemma nonnegSMulHom_of (c : Nonneg K) (x : F) :
    nonnegSMulHom c (Algebra.GrothendieckAddGroup.of x) =
      Algebra.GrothendieckAddGroup.of (c • x) :=
  grothendieck_lift_of _ x

private lemma nonnegSMulHom_zero_apply (z : Algebra.GrothendieckAddGroup F) :
    nonnegSMulHom (0 : Nonneg K) z = 0 := by
  have h : nonnegSMulHom (0 : Nonneg K) = (0 : Algebra.GrothendieckAddGroup F →+ _) :=
    grothendieck_hom_ext fun x ↦ by
      rw [nonnegSMulHom_of, zero_smul, map_zero, AddMonoidHom.zero_apply]
  exact DFunLike.congr_fun h z

private lemma nonnegSMulHom_one_apply (z : Algebra.GrothendieckAddGroup F) :
    nonnegSMulHom (1 : Nonneg K) z = z := by
  have h : nonnegSMulHom (1 : Nonneg K) = AddMonoidHom.id (Algebra.GrothendieckAddGroup F) :=
    grothendieck_hom_ext fun x ↦ by
      rw [nonnegSMulHom_of, one_smul, AddMonoidHom.id_apply]
  exact DFunLike.congr_fun h z

private lemma nonnegSMulHom_add_apply (c d : Nonneg K) (z : Algebra.GrothendieckAddGroup F) :
    nonnegSMulHom (c + d) z = nonnegSMulHom c z + nonnegSMulHom d z := by
  have h : nonnegSMulHom (F := F) (c + d) = nonnegSMulHom c + nonnegSMulHom d :=
    grothendieck_hom_ext fun x ↦ by
      rw [nonnegSMulHom_of, add_smul, map_add, AddMonoidHom.add_apply, nonnegSMulHom_of,
        nonnegSMulHom_of]
  exact DFunLike.congr_fun h z

private lemma nonnegSMulHom_mul_apply (c d : Nonneg K) (z : Algebra.GrothendieckAddGroup F) :
    nonnegSMulHom (c * d) z = nonnegSMulHom c (nonnegSMulHom d z) := by
  have h : nonnegSMulHom (F := F) (c * d) = (nonnegSMulHom c).comp (nonnegSMulHom d) :=
    grothendieck_hom_ext fun x ↦ by
      rw [nonnegSMulHom_of, mul_smul, AddMonoidHom.comp_apply, nonnegSMulHom_of,
        nonnegSMulHom_of]
  exact DFunLike.congr_fun h z

private noncomputable def rawSMul (r : K) (z : Algebra.GrothendieckAddGroup F) :
    Algebra.GrothendieckAddGroup F :=
  @dite _ (0 ≤ r) (Classical.propDecidable (0 ≤ r))
    (fun hr ↦ nonnegSMulHom ⟨r, hr⟩ z)
    (fun hr ↦ -nonnegSMulHom ⟨-r, neg_nonneg.mpr (le_of_not_ge hr)⟩ z)

private lemma rawSMul_of_nonneg {r : K} (hr : 0 ≤ r) (z : Algebra.GrothendieckAddGroup F) :
    rawSMul r z = nonnegSMulHom ⟨r, hr⟩ z := by
  unfold rawSMul
  split_ifs
  rfl

private lemma rawSMul_of_neg {r : K} (hr : r < 0) (z : Algebra.GrothendieckAddGroup F) :
    rawSMul r z = -nonnegSMulHom ⟨-r, neg_nonneg.mpr hr.le⟩ z := by
  unfold rawSMul
  split_ifs with h
  · exact absurd hr (not_lt_of_ge h)
  · rfl

private lemma rawSMul_zero_right (r : K) :
    rawSMul r (0 : Algebra.GrothendieckAddGroup F) = 0 := by
  rcases le_or_gt 0 r with hr | hr
  · rw [rawSMul_of_nonneg hr, map_zero]
  · rw [rawSMul_of_neg hr, map_zero, neg_zero]

private lemma rawSMul_add_right (r : K) (z₁ z₂ : Algebra.GrothendieckAddGroup F) :
    rawSMul r (z₁ + z₂) = rawSMul r z₁ + rawSMul r z₂ := by
  rcases le_or_gt 0 r with hr | hr
  · rw [rawSMul_of_nonneg hr, rawSMul_of_nonneg hr, rawSMul_of_nonneg hr, map_add]
  · rw [rawSMul_of_neg hr, rawSMul_of_neg hr, rawSMul_of_neg hr, map_add, neg_add_rev]
    abel

private lemma rawSMul_neg_right (r : K) (z : Algebra.GrothendieckAddGroup F) :
    rawSMul r (-z) = -rawSMul r z := by
  apply eq_neg_of_add_eq_zero_left
  rw [← rawSMul_add_right, neg_add_cancel, rawSMul_zero_right]

private lemma rawSMul_neg_left (r : K) (z : Algebra.GrothendieckAddGroup F) :
    rawSMul (-r) z = -rawSMul r z := by
  rcases lt_trichotomy r 0 with hneg | rfl | hpos
  · rw [rawSMul_of_neg hneg, rawSMul_of_nonneg (neg_nonneg.mpr hneg.le), neg_neg]
  · have h0 : (⟨0, le_rfl⟩ : Nonneg K) = 0 := rfl
    rw [neg_zero, rawSMul_of_nonneg le_rfl, h0, nonnegSMulHom_zero_apply, neg_zero]
  · have hneg' : -r < 0 := neg_lt_zero.mpr hpos
    have hsub : (⟨- -r, neg_nonneg.mpr hneg'.le⟩ : Nonneg K) = ⟨r, hpos.le⟩ :=
      Subtype.ext (neg_neg r)
    rw [rawSMul_of_neg hneg', rawSMul_of_nonneg hpos.le, hsub]

private lemma rawSMul_sub_of_nonneg {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (z : Algebra.GrothendieckAddGroup F) :
    rawSMul (a - b) z = nonnegSMulHom ⟨a, ha⟩ z - nonnegSMulHom ⟨b, hb⟩ z := by
  rcases le_or_gt b a with hba | hab
  · have hsub : 0 ≤ a - b := sub_nonneg.mpr hba
    have hEq_sub : (⟨a - b, hsub⟩ : Nonneg K) + ⟨b, hb⟩ = ⟨a, ha⟩ :=
      Subtype.ext (sub_add_cancel a b)
    rw [rawSMul_of_nonneg hsub, eq_sub_iff_add_eq, ← nonnegSMulHom_add_apply, hEq_sub]
  · have hsub : 0 ≤ b - a := sub_nonneg.mpr hab.le
    have hEq : a - b = -(b - a) := (neg_sub b a).symm
    have hEq_sub : (⟨b - a, hsub⟩ : Nonneg K) + ⟨a, ha⟩ = ⟨b, hb⟩ :=
      Subtype.ext (sub_add_cancel b a)
    rw [hEq, rawSMul_neg_left, rawSMul_of_nonneg hsub, eq_sub_iff_add_eq]
    have hadd : nonnegSMulHom ⟨b - a, hsub⟩ z + nonnegSMulHom ⟨a, ha⟩ z =
        nonnegSMulHom ⟨b, hb⟩ z := by
      rw [← nonnegSMulHom_add_apply, hEq_sub]
    rw [← hadd]
    abel

private lemma rawSMul_add_left (r s : K) (z : Algebra.GrothendieckAddGroup F) :
    rawSMul (r + s) z = rawSMul r z + rawSMul s z := by
  rcases le_or_gt 0 r with hr | hr <;> rcases le_or_gt 0 s with hs | hs
  · rw [rawSMul_of_nonneg (add_nonneg hr hs), rawSMul_of_nonneg hr, rawSMul_of_nonneg hs,
      ← nonnegSMulHom_add_apply]
    rfl
  · have hns : 0 ≤ -s := neg_nonneg.mpr hs.le
    have hEq : r + s = r - (-s) := (sub_neg_eq_add r s).symm
    rw [hEq, rawSMul_sub_of_nonneg hr hns, rawSMul_of_nonneg hr, rawSMul_of_neg hs,
      sub_eq_add_neg]
  · have hnr : 0 ≤ -r := neg_nonneg.mpr hr.le
    have hEq : r + s = s - (-r) := by abel
    rw [hEq, rawSMul_sub_of_nonneg hs hnr, rawSMul_of_neg hr, rawSMul_of_nonneg hs]
    abel
  · have hnr : 0 ≤ -r := neg_nonneg.mpr hr.le
    have hns : 0 ≤ -s := neg_nonneg.mpr hs.le
    have hEq : r + s = -((-r) + (-s)) := by abel
    have hsub_add : (⟨-r + -s, add_nonneg hnr hns⟩ : Nonneg K) = ⟨-r, hnr⟩ + ⟨-s, hns⟩ := rfl
    rw [hEq, rawSMul_neg_left, rawSMul_of_nonneg (add_nonneg hnr hns), hsub_add,
      nonnegSMulHom_add_apply, rawSMul_of_neg hr, rawSMul_of_neg hs]
    abel

private lemma rawSMul_mul_left (r s : K) (z : Algebra.GrothendieckAddGroup F) :
    rawSMul (r * s) z = rawSMul r (rawSMul s z) := by
  rcases le_or_gt 0 r with hr | hr <;> rcases le_or_gt 0 s with hs | hs
  · rw [rawSMul_of_nonneg (mul_nonneg hr hs), rawSMul_of_nonneg hr, rawSMul_of_nonneg hs,
      ← nonnegSMulHom_mul_apply]
    rfl
  · have hns : 0 ≤ -s := neg_nonneg.mpr hs.le
    have hEq : r * s = -(r * (-s)) := by ring
    rw [hEq, rawSMul_neg_left, rawSMul_of_nonneg (mul_nonneg hr hns),
      rawSMul_of_neg hs, rawSMul_neg_right, rawSMul_of_nonneg hr,
      ← nonnegSMulHom_mul_apply ⟨r, hr⟩ ⟨-s, hns⟩ z]
    rfl
  · have hnr : 0 ≤ -r := neg_nonneg.mpr hr.le
    have hEq : r * s = -((-r) * s) := by ring
    rw [hEq, rawSMul_neg_left, rawSMul_of_nonneg (mul_nonneg hnr hs),
      rawSMul_of_nonneg hs, rawSMul_of_neg hr,
      ← nonnegSMulHom_mul_apply ⟨-r, hnr⟩ ⟨s, hs⟩ z]
    rfl
  · have hnr : 0 ≤ -r := neg_nonneg.mpr hr.le
    have hns : 0 ≤ -s := neg_nonneg.mpr hs.le
    have hEq : r * s = (-r) * (-s) := by ring
    rw [hEq, rawSMul_of_nonneg (mul_nonneg hnr hns), rawSMul_of_neg hs,
      rawSMul_neg_right, rawSMul_of_neg hr, neg_neg,
      ← nonnegSMulHom_mul_apply ⟨-r, hnr⟩ ⟨-s, hns⟩ z]
    rfl

/-- Canonical `K`-vector space structure on `Algebra.GrothendieckAddGroup F` for any `Nonneg K`-
module `F` over a totally ordered field `K`, extending the `Nonneg K`-action on `F` by sign
decomposition in `K`. -/
noncomputable scoped instance instModuleGrothendieckAddGroup :
    Module K (Algebra.GrothendieckAddGroup F) where
  smul r z :=
    let nonnegAct (c : Nonneg K) :
        Algebra.GrothendieckAddGroup F →+ Algebra.GrothendieckAddGroup F :=
      Algebra.GrothendieckAddGroup.lift
        { toFun := fun x ↦ Algebra.GrothendieckAddGroup.of (c • x)
          map_zero' := (congrArg Algebra.GrothendieckAddGroup.of (smul_zero c)).trans
            (map_zero Algebra.GrothendieckAddGroup.of)
          map_add' := fun x y ↦ (congrArg Algebra.GrothendieckAddGroup.of (smul_add c x y)).trans
            (map_add Algebra.GrothendieckAddGroup.of (c • x) (c • y)) }
    @dite _ (0 ≤ r) (Classical.propDecidable (0 ≤ r))
      (fun hr ↦ nonnegAct ⟨r, hr⟩ z)
      (fun hr ↦ -nonnegAct ⟨-r, neg_nonneg.mpr (le_of_not_ge hr)⟩ z)
  one_smul z := by
    have h1 : (⟨1, zero_le_one⟩ : Nonneg K) = 1 := rfl
    change rawSMul (1 : K) z = z
    rw [rawSMul_of_nonneg zero_le_one, h1, nonnegSMulHom_one_apply]
  mul_smul r s z := by exact rawSMul_mul_left r s z
  smul_zero r := by exact rawSMul_zero_right r
  smul_add r z₁ z₂ := by exact rawSMul_add_right r z₁ z₂
  add_smul r s z := by exact rawSMul_add_left r s z
  zero_smul z := by
    have h0 : (⟨0, le_rfl⟩ : Nonneg K) = 0 := rfl
    change rawSMul (0 : K) z = 0
    rw [rawSMul_of_nonneg le_rfl, h0, nonnegSMulHom_zero_apply]

private lemma coe_smul_grothendieck_of (c : Nonneg K) (x : F) :
    (c : K) • Algebra.GrothendieckAddGroup.of x = Algebra.GrothendieckAddGroup.of (c • x) := by
  change rawSMul (c : K) (Algebra.GrothendieckAddGroup.of x) = _
  rw [rawSMul_of_nonneg c.2, nonnegSMulHom_of]

end ModuleConstruction

section ToSpan

/-- Canonical `Nonneg K`-linear map from `F` into its Grothendieck vector space
`Algebra.GrothendieckAddGroup F`, wrapping `Algebra.GrothendieckAddGroup.of`. -/
noncomputable def toSpan (K : Type*) {F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F] :
    F →ₗ[Nonneg K] Algebra.GrothendieckAddGroup F where
  toFun := Algebra.GrothendieckAddGroup.of
  map_add' := map_add Algebra.GrothendieckAddGroup.of
  map_smul' c x := by
    simp only [RingHom.id_apply, ← Nonneg.coe_smul]
    exact (coe_smul_grothendieck_of c x).symm

theorem toSpan_def (K : Type*) {F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F] (x : F) :
    toSpan K x = Algebra.GrothendieckAddGroup.of x :=
  rfl

/-- `toSpan K` maps `0` to `0`. -/
theorem toSpan_zero (K : Type*) {F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F] :
    toSpan K (0 : F) = 0 :=
  map_zero (toSpan K)

/-- `toSpan K` preserves addition. -/
theorem toSpan_add (K : Type*) {F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F] (x y : F) :
    toSpan K (x + y) = toSpan K x + toSpan K y :=
  map_add (toSpan K) x y

/-- `toSpan K` intertwines `Nonneg K`-scalar multiplication. -/
theorem toSpan_smul (K : Type*) {F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F] (c : Nonneg K) (x : F) :
    toSpan K (c • x) = c • toSpan K x :=
  map_smul (toSpan K) c x

/-- Acting on `toSpan K x` by the coercion `(c : K)` of `c : Nonneg K` equals `toSpan K (c • x)`. -/
theorem coe_smul_toSpan {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F] (c : Nonneg K) (x : F) :
    (c : K) • toSpan K x = toSpan K (c • x) := by
  rw [Nonneg.coe_smul, map_smul]

/-- Acting on `toSpan K x` by `-(c : K)` for `c : Nonneg K` equals `-toSpan K (c • x)`. -/
theorem neg_coe_smul_toSpan {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F] (c : Nonneg K) (x : F) :
    (-(c : K)) • toSpan K x = -toSpan K (c • x) := by
  rw [neg_smul, coe_smul_toSpan]

/-- Acting on `toSpan K x` by a nonnegative scalar `r : K` equals `toSpan K (⟨r, hr⟩ • x)`. -/
theorem smul_toSpan_of_nonneg {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F] {r : K} (hr : 0 ≤ r) (x : F) :
    r • toSpan K x = toSpan K ((⟨r, hr⟩ : Nonneg K) • x) :=
  coe_smul_toSpan ⟨r, hr⟩ x

/-- Acting on `toSpan K x` by a nonpositive scalar `r : K` equals
`-toSpan K (⟨-r, ...⟩ • x)`. -/
theorem smul_toSpan_of_nonpos {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F] {r : K} (hr : r ≤ 0) (x : F) :
    r • toSpan K x = -toSpan K ((⟨-r, neg_nonneg.mpr hr⟩ : Nonneg K) • x) := by
  have hEq : r = -((⟨-r, neg_nonneg.mpr hr⟩ : Nonneg K) : K) := (neg_neg r).symm
  nth_rw 1 [hEq]
  exact neg_coe_smul_toSpan ⟨-r, neg_nonneg.mpr hr⟩ x

/-- Every element of `Algebra.GrothendieckAddGroup F` is a difference `toSpan K u - toSpan K v` of
two elements in the image of `toSpan K`. -/
theorem exists_toSpan_sub (K : Type*) {F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F] (z : Algebra.GrothendieckAddGroup F) :
    ∃ u v : F, z = toSpan K u - toSpan K v := by
  induction z using AddLocalization.ind with
  | H p =>
    refine ⟨p.1, p.2.1, ?_⟩
    change AddLocalization.mk p.1 p.2 = AddLocalization.mk p.1 0 - AddLocalization.mk p.2.1 0
    rw [Algebra.GrothendieckAddGroup.mk_sub_mk]
    simp

/-- The pointwise difference `Set.range (toSpan K) - Set.range (toSpan K)` equals the entire
Grothendieck vector space `Algebra.GrothendieckAddGroup F`. -/
@[simp]
theorem range_toSpan_sub_range_toSpan (K : Type*) {F : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommMonoid F] [Module (Nonneg K) F] :
    Set.range (toSpan K (F := F)) - Set.range (toSpan K (F := F)) = Set.univ := by
  ext z
  simp only [Set.mem_sub, Set.mem_range, Set.mem_univ, iff_true]
  obtain ⟨u, v, rfl⟩ := exists_toSpan_sub K z
  exact ⟨toSpan K u, ⟨u, rfl⟩, toSpan K v, ⟨v, rfl⟩, rfl⟩

/-- When `F` is additively cancellative, the canonical map `toSpan K : F →ₗ[Nonneg K] _ ` into
`Algebra.GrothendieckAddGroup F` is injective. -/
theorem toSpan_injective (K : Type*) {F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [IsCancelAdd F] [Module (Nonneg K) F] :
    Function.Injective (toSpan K (F := F)) :=
  Algebra.GrothendieckAddGroup.of_injective (M := F)

@[simp]
theorem toSpan_eq_iff {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [IsCancelAdd F] [Module (Nonneg K) F] {u v : F} :
    toSpan K u = toSpan K v ↔ u = v :=
  (toSpan_injective K).eq_iff

@[simp]
theorem toSpan_eq_zero_iff {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [IsCancelAdd F] [Module (Nonneg K) F] {u : F} :
    toSpan K u = 0 ↔ u = 0 := by
  rw [← map_zero (toSpan K), toSpan_eq_iff]

/-- Formal differences in `Algebra.GrothendieckAddGroup F` over an additively cancellative cone `F`
satisfy `toSpan K u₁ - toSpan K v₁ = toSpan K u₂ - toSpan K v₂ ↔ u₁ + v₂ = u₂ + v₁`. -/
theorem toSpan_sub_eq_toSpan_sub_iff {K F : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommMonoid F] [IsCancelAdd F] [Module (Nonneg K) F]
    {u₁ v₁ u₂ v₂ : F} :
    toSpan K u₁ - toSpan K v₁ = toSpan K u₂ - toSpan K v₂ ↔ u₁ + v₂ = u₂ + v₁ := by
  rw [sub_eq_sub_iff_add_eq_add, ← map_add, ← map_add, toSpan_eq_iff]

end ToSpan

/-! ### Universal Extension `spanLift` -/

section SpanLift

variable {K F W : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommMonoid F] [Module (Nonneg K) F] [AddCommGroup W] [Module K W]

/-- Lifts a `Nonneg K`-linear map `f : F →ₗ[Nonneg K] W` into a `K`-vector space `W` to a `K`-linear
map `Algebra.GrothendieckAddGroup F →ₗ[K] W`. -/
noncomputable def spanLift (f : F →ₗ[Nonneg K] W) :
    Algebra.GrothendieckAddGroup F →ₗ[K] W where
  toFun := Algebra.GrothendieckAddGroup.lift f.toAddMonoidHom
  map_add' := map_add (Algebra.GrothendieckAddGroup.lift f.toAddMonoidHom)
  map_smul' r z := by
    let liftHom : Algebra.GrothendieckAddGroup F →+ W :=
      Algebra.GrothendieckAddGroup.lift f.toAddMonoidHom
    have hnonneg : ∀ c : Nonneg K,
        liftHom ((c : K) • z) = (c : K) • liftHom z := fun c ↦ by
      let actG : Algebra.GrothendieckAddGroup F →+ Algebra.GrothendieckAddGroup F :=
        { toFun := fun y ↦ (c : K) • y
          map_zero' := smul_zero (c : K)
          map_add' := smul_add (c : K) }
      let actW : W →+ W :=
        { toFun := fun w ↦ (c : K) • w
          map_zero' := smul_zero (c : K)
          map_add' := smul_add (c : K) }
      have hEq : liftHom.comp actG = actW.comp liftHom := grothendieck_hom_ext fun x ↦ by
        change liftHom ((c : K) • Algebra.GrothendieckAddGroup.of x) =
          (c : K) • liftHom (Algebra.GrothendieckAddGroup.of x)
        rw [coe_smul_grothendieck_of, grothendieck_lift_of, grothendieck_lift_of]
        simp only [LinearMap.toAddMonoidHom_coe, Nonneg.coe_smul, map_smul]
      exact DFunLike.congr_fun hEq z
    simp only [RingHom.id_apply]
    rcases le_or_gt 0 r with hr | hr
    · exact hnonneg ⟨r, hr⟩
    · have hnr : 0 ≤ -r := neg_nonneg.mpr hr.le
      have hneg := hnonneg ⟨-r, hnr⟩
      simp only [neg_smul, map_neg] at hneg
      exact neg_inj.mp hneg

theorem spanLift_def (f : F →ₗ[Nonneg K] W) (z : Algebra.GrothendieckAddGroup F) :
    spanLift f z = Algebra.GrothendieckAddGroup.lift f.toAddMonoidHom z :=
  rfl

@[simp, grind =]
theorem spanLift_toSpan (f : F →ₗ[Nonneg K] W) (x : F) :
    spanLift f (toSpan K x) = f x :=
  grothendieck_lift_of f.toAddMonoidHom x

@[simp]
theorem spanLift_comp_toSpan (f : F →ₗ[Nonneg K] W) :
    ((spanLift f).restrictScalars (Nonneg K)).comp (toSpan K) = f := by
  ext x
  exact spanLift_toSpan f x

/-- Evaluating `spanLift f` on a formal difference `toSpan K u - toSpan K v` gives `f u - f v`. -/
theorem spanLift_sub_toSpan (f : F →ₗ[Nonneg K] W) (u v : F) :
    spanLift f (toSpan K u - toSpan K v) = f u - f v := by
  rw [map_sub, spanLift_toSpan, spanLift_toSpan]

/-- Any `K`-linear map `g : Algebra.GrothendieckAddGroup F →ₗ[K] W` agreeing with `f` along
`toSpan K` equals `spanLift f`. -/
theorem eq_spanLift_of_comp_toSpan {f : F →ₗ[Nonneg K] W}
    {g : Algebra.GrothendieckAddGroup F →ₗ[K] W} (hg : ∀ x : F, g (toSpan K x) = f x) :
    g = spanLift f :=
  LinearMap.toAddMonoidHom_injective <|
    grothendieck_hom_ext fun x ↦ (hg x).trans (spanLift_toSpan f x).symm

/-- Two `K`-linear maps out of `Algebra.GrothendieckAddGroup F` coincide whenever they agree on
`toSpan K x` for all `x : F`. -/
theorem hom_ext_toSpan {g₁ g₂ : Algebra.GrothendieckAddGroup F →ₗ[K] W}
    (h : ∀ x : F, g₁ (toSpan K x) = g₂ (toSpan K x)) :
    g₁ = g₂ :=
  LinearMap.toAddMonoidHom_injective (grothendieck_hom_ext h)

/-- If `f : F →ₗ[Nonneg K] W` is injective, then its extension
`spanLift f : Algebra.GrothendieckAddGroup F →ₗ[K] W` is injective. -/
theorem spanLift_injective_of_injective {f : F →ₗ[Nonneg K] W} (hf : Function.Injective f) :
    Function.Injective (spanLift f) := by
  intro z₁ z₂ hz
  rw [← sub_eq_zero, ← map_sub] at hz
  obtain ⟨u, v, huv⟩ := exists_toSpan_sub K (z₁ - z₂)
  rw [huv, spanLift_sub_toSpan, sub_eq_zero] at hz
  have huv_eq : u = v := hf hz
  rw [← sub_eq_zero, huv, huv_eq, sub_self]

/-- The `Nonneg K`-linear equivalence `(F →ₗ[Nonneg K] W) ≃ₗ[Nonneg K] (_ →ₗ[K] W)` induced by
`spanLift` and restriction along `toSpan K`. -/
noncomputable def spanLiftEquiv :
    (F →ₗ[Nonneg K] W) ≃ₗ[Nonneg K] (Algebra.GrothendieckAddGroup F →ₗ[K] W) where
  toFun := spanLift
  invFun g := (g.restrictScalars (Nonneg K)).comp (toSpan K)
  left_inv f := spanLift_comp_toSpan f
  right_inv g := (eq_spanLift_of_comp_toSpan fun _ ↦ rfl).symm
  map_add' f₁ f₂ := (eq_spanLift_of_comp_toSpan fun x ↦ by simp).symm
  map_smul' c f := (eq_spanLift_of_comp_toSpan fun x ↦ by
    rw [RingHom.id_apply, ← Nonneg.coe_smul, LinearMap.smul_apply, spanLift_toSpan,
      LinearMap.smul_apply, Nonneg.coe_smul]).symm

theorem spanLiftEquiv_def (f : F →ₗ[Nonneg K] W) :
    spanLiftEquiv f = spanLift f :=
  rfl

@[simp, grind =]
theorem spanLiftEquiv_apply (f : F →ₗ[Nonneg K] W) :
    spanLiftEquiv f = spanLift f :=
  rfl

@[simp, grind =]
theorem spanLiftEquiv_symm_apply (g : Algebra.GrothendieckAddGroup F →ₗ[K] W) (x : F) :
    spanLiftEquiv.symm g x = g (toSpan K x) :=
  rfl

end SpanLift

/-- `(Algebra.GrothendieckAddGroup F, toSpan K)` satisfies the universal property `IsSpan.{w}` at
every target universe `w`. -/
theorem isSpan_toSpan.{w} (K : Type*) {F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F] :
    IsSpan.{w} K (toSpan K (F := F)) :=
  fun _ _ _ f ↦ ⟨spanLift f, spanLift_toSpan f, fun _ hg ↦ eq_spanLift_of_comp_toSpan hg⟩

/-! ### Convex / Pointed Cone Image and Preservation of Properness -/

section ImageCone

/-- The image of `F` inside `Algebra.GrothendieckAddGroup F` as a `PointedCone K`. -/
noncomputable def imagePointedCone (K F : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F] :
    PointedCone K (Algebra.GrothendieckAddGroup F) :=
  LinearMap.range (toSpan K (F := F))

theorem imagePointedCone_def (K F : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F] :
    imagePointedCone K F = LinearMap.range (toSpan K (F := F)) :=
  rfl

@[simp]
theorem coe_imagePointedCone (K F : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F] :
    (imagePointedCone K F : Set (Algebra.GrothendieckAddGroup F)) =
      Set.range (toSpan K (F := F)) :=
  LinearMap.coe_range (toSpan K (F := F))

@[simp, grind =]
theorem mem_imagePointedCone {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F] {z : Algebra.GrothendieckAddGroup F} :
    z ∈ imagePointedCone K F ↔ ∃ x : F, toSpan K x = z :=
  LinearMap.mem_range

/-- The image `Set.range (toSpan K)` is a convex subset of `Algebra.GrothendieckAddGroup F`. -/
theorem convex_range_toSpan (K : Type*) {F : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommMonoid F] [Module (Nonneg K) F] :
    Convex K (Set.range (toSpan K (F := F))) := by
  rw [← coe_imagePointedCone]
  exact (imagePointedCone K F).convex

/-- `imagePointedCone K F` is a reproducing convex cone in `Algebra.GrothendieckAddGroup F`. -/
theorem isReproducing_imagePointedCone (K F : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommMonoid F] [Module (Nonneg K) F] :
    (imagePointedCone K F : ConvexCone K (Algebra.GrothendieckAddGroup F)).IsReproducing := by
  change (imagePointedCone K F : Set (Algebra.GrothendieckAddGroup F)) -
      (imagePointedCone K F : Set (Algebra.GrothendieckAddGroup F)) = Set.univ
  rw [coe_imagePointedCone]
  exact range_toSpan_sub_range_toSpan K

/-- The `K`-linear span of `Set.range (toSpan K)` is the entire vector space
`Algebra.GrothendieckAddGroup F`. -/
@[simp]
theorem span_range_toSpan (K : Type*) {F : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommMonoid F] [Module (Nonneg K) F] :
    Submodule.span K (Set.range (toSpan K (F := F))) = ⊤ := by
  rw [← coe_imagePointedCone]
  exact (isReproducing_imagePointedCone K F).span_eq_top

/-- If `F` is an additively cancellative zero-sum-free cone over `K`, then `0` is the only element
`z` with both `z` and `-z` in `Set.range (toSpan K)`. -/
theorem eq_zero_of_mem_range_toSpan_of_neg_mem {K F : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommMonoid F] [IsCancelAdd F] [IsZeroSumFree F]
    [Module (Nonneg K) F] {z : Algebra.GrothendieckAddGroup F}
    (hz : z ∈ Set.range (toSpan K (F := F))) (hnz : -z ∈ Set.range (toSpan K (F := F))) :
    z = 0 := by
  obtain ⟨u, rfl⟩ := hz
  obtain ⟨v, hv⟩ := hnz
  have hsum : toSpan K (u + v) = 0 := by
    rw [map_add, hv, add_neg_cancel]
  have huv : u + v = 0 := toSpan_eq_zero_iff.mp hsum
  have hu : u = 0 := IsZeroSumFree.eq_zero_of_add_eq_zero_left huv
  simp [hu]

/-- If `F` is a proper (`IsZeroSumFree`) cancellative linear cone over `K`, then its image cone
`imagePointedCone K F` in `Algebra.GrothendieckAddGroup F` is salient. -/
theorem salient_imagePointedCone (K F : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [IsCancelAdd F] [IsZeroSumFree F] [Module (Nonneg K) F] :
    (imagePointedCone K F : ConvexCone K (Algebra.GrothendieckAddGroup F)).Salient := by
  intro z hz hne hnz
  have hz' : z ∈ Set.range (toSpan K (F := F)) := by
    simpa [← coe_imagePointedCone] using hz
  have hnz' : -z ∈ Set.range (toSpan K (F := F)) := by
    simpa [← coe_imagePointedCone] using hnz
  exact hne (eq_zero_of_mem_range_toSpan_of_neg_mem hz' hnz')

/-- If `F` is a proper (`IsZeroSumFree`) cancellative linear cone over `K`, then its image cone
`imagePointedCone K F` in `Algebra.GrothendieckAddGroup F` is proper (`IsZeroSumFree`). -/
theorem isZeroSumFree_imagePointedCone (K F : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommMonoid F] [IsCancelAdd F] [IsZeroSumFree F]
    [Module (Nonneg K) F] :
    IsZeroSumFree (imagePointedCone K F) := by
  refine IsZeroSumFree.of_comm fun {a b} hab ↦ Subtype.ext ?_
  have hval : (a : Algebra.GrothendieckAddGroup F) + (b : Algebra.GrothendieckAddGroup F) = 0 :=
    congrArg Subtype.val hab
  have hneg : (b : Algebra.GrothendieckAddGroup F) = -(a : Algebra.GrothendieckAddGroup F) :=
    eq_neg_of_add_eq_zero_right hval
  change (a : Algebra.GrothendieckAddGroup F) = 0
  by_contra hne
  exact salient_imagePointedCone K F a.1 a.2 hne (hneg ▸ b.2)

/-- For an additively cancellative linear cone `F` over `K`, `F` is proper (`IsZeroSumFree F`) if
and only if `imagePointedCone K F` is salient in `Algebra.GrothendieckAddGroup F`. -/
theorem isZeroSumFree_iff_salient_imagePointedCone (K F : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommMonoid F] [IsCancelAdd F] [Module (Nonneg K) F] :
    IsZeroSumFree F ↔
      (imagePointedCone K F : ConvexCone K (Algebra.GrothendieckAddGroup F)).Salient := by
  constructor
  · intro _
    exact salient_imagePointedCone K F
  · intro hsal
    refine IsZeroSumFree.of_comm fun {u v} huv ↦ ?_
    by_contra hu
    have hne : toSpan K u ≠ 0 := mt toSpan_eq_zero_iff.mp hu
    have hmem : toSpan K u ∈ (imagePointedCone K F :
        ConvexCone K (Algebra.GrothendieckAddGroup F)) := by
      simp
    have hneg_mem : -toSpan K u ∈ (imagePointedCone K F :
        ConvexCone K (Algebra.GrothendieckAddGroup F)) := by
      have hneg_eq : -toSpan K u = toSpan K v := by
        rw [neg_eq_iff_add_eq_zero, ← map_add, huv, map_zero]
      rw [hneg_eq]
      simp
    exact hsal (toSpan K u) hmem hne hneg_mem

end ImageCone

end GrothendieckSpan

end LinearCone

/-! ### Generating `PointedCone`s in Ambient Vector Spaces -/

namespace PointedCone

/-- A `PointedCone` in an additive commutative group `V` is zero-sum-free as an additive monoid if
and only if `C ∩ (-C) ⊆ {0}` (`∀ x ∈ C, -x ∈ C → x = 0`). -/
theorem isZeroSumFree_iff {R V : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    [AddCommGroup V] [Module R V] (C : PointedCone R V) :
    IsZeroSumFree C ↔ ∀ x ∈ (C : Set V), -x ∈ (C : Set V) → x = 0 := by
  constructor
  · intro _ x hx hnx
    have hsum : (⟨x, hx⟩ : C) + ⟨-x, hnx⟩ = 0 := Subtype.ext (add_neg_cancel x)
    exact congrArg Subtype.val (IsZeroSumFree.eq_zero_of_add_eq_zero_left hsum)
  · intro h
    refine IsZeroSumFree.of_comm fun {a b} hab ↦ Subtype.ext ?_
    have hval : (a : V) + (b : V) = 0 := congrArg Subtype.val hab
    have hneg : (b : V) = -(a : V) := eq_neg_of_add_eq_zero_right hval
    exact h a.1 a.2 (hneg ▸ b.2)

/-- A `PointedCone` in an additive commutative group `V` is zero-sum-free if and only if it is
salient as a `ConvexCone`. -/
theorem isZeroSumFree_iff_salient {R V : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    [AddCommGroup V] [Module R V] (C : PointedCone R V) :
    IsZeroSumFree C ↔ (C : ConvexCone R V).Salient := by
  rw [isZeroSumFree_iff]
  constructor
  · intro h x hx hne hnx
    exact hne (h x hx hnx)
  · intro h x hx hnx
    by_contra hne
    exact h x hx hne hnx

/-- A `PointedCone K V` over a totally ordered field `K` spans `V` (`Submodule.span K C = ⊤`) if and
only if every vector in `V` is a difference of two elements of `C` (`(C : Set V) - (C : Set V) =
Set.univ`). -/
theorem span_eq_top_iff_sub_eq_univ {K V : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup V] [Module K V] (C : PointedCone K V) :
    Submodule.span K (C : Set V) = ⊤ ↔ (C : Set V) - (C : Set V) = Set.univ := by
  rw [Submodule.eq_top_iff', Set.eq_univ_iff_forall]
  refine forall_congr' fun v ↦ ?_
  rw [PointedCone.mem_span, Set.mem_sub]
  constructor
  · rintro ⟨p, hp, n, hn, rfl⟩
    exact ⟨p, hp, n, hn, rfl⟩
  · rintro ⟨p, hp, n, hn, rfl⟩
    exact ⟨p, hp, n, hn, rfl⟩

end PointedCone

namespace LinearCone

section SubconeSpan

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

/-- For a generating pointed cone `C : PointedCone K V` (`(C : Set V) - (C : Set V) = Set.univ`),
the Grothendieck vector space `Algebra.GrothendieckAddGroup C` is canonically `K`-linearly
isomorphic to the ambient vector space `V` via `spanLift C.subtype`. -/
noncomputable def subconeSpanLinearEquiv (C : PointedCone K V)
    (hgen : (C : Set V) - (C : Set V) = Set.univ) :
    Algebra.GrothendieckAddGroup C ≃ₗ[K] V :=
  LinearEquiv.ofBijective (spanLift C.subtype)
    ⟨spanLift_injective_of_injective C.injective_subtype, fun v ↦ by
      have hv : v ∈ (C : Set V) - (C : Set V) := hgen ▸ Set.mem_univ v
      obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_sub.mp hv
      let xC : C := ⟨x, hx⟩
      let yC : C := ⟨y, hy⟩
      exact ⟨toSpan K xC - toSpan K yC, spanLift_sub_toSpan C.subtype xC yC⟩⟩

theorem toLinearMap_subconeSpanLinearEquiv (C : PointedCone K V)
    (hgen : (C : Set V) - (C : Set V) = Set.univ) :
    (subconeSpanLinearEquiv C hgen).toLinearMap = spanLift C.subtype :=
  rfl

/-- Applying `subconeSpanLinearEquiv C hgen` agrees with `spanLift C.subtype`. -/
theorem subconeSpanLinearEquiv_apply (C : PointedCone K V)
    (hgen : (C : Set V) - (C : Set V) = Set.univ) (z : Algebra.GrothendieckAddGroup C) :
    subconeSpanLinearEquiv C hgen z = spanLift C.subtype z :=
  rfl

@[simp, grind =]
theorem subconeSpanLinearEquiv_toSpan (C : PointedCone K V)
    (hgen : (C : Set V) - (C : Set V) = Set.univ) (x : C) :
    subconeSpanLinearEquiv C hgen (toSpan K x) = (x : V) :=
  spanLift_toSpan C.subtype x

@[simp, grind =]
theorem subconeSpanLinearEquiv_symm_coe (C : PointedCone K V)
    (hgen : (C : Set V) - (C : Set V) = Set.univ) (x : C) :
    (subconeSpanLinearEquiv C hgen).symm (x : V) = toSpan K x :=
  (subconeSpanLinearEquiv C hgen).symm_apply_eq.mpr (subconeSpanLinearEquiv_toSpan C hgen x).symm

/-- For `v ∈ C`, `(subconeSpanLinearEquiv C hgen).symm v` equals `toSpan K ⟨v, hv⟩`. -/
theorem subconeSpanLinearEquiv_symm_apply_of_mem (C : PointedCone K V)
    (hgen : (C : Set V) - (C : Set V) = Set.univ) {v : V} (hv : v ∈ C) :
    (subconeSpanLinearEquiv C hgen).symm v = toSpan K ⟨v, hv⟩ :=
  subconeSpanLinearEquiv_symm_coe C hgen ⟨v, hv⟩

/-- `subconeSpanLinearEquiv C hgen` carries `Set.range (toSpan K)` onto `(C : Set V)`. -/
@[simp]
theorem subconeSpanLinearEquiv_image_range_toSpan (C : PointedCone K V)
    (hgen : (C : Set V) - (C : Set V) = Set.univ) :
    subconeSpanLinearEquiv C hgen '' Set.range (toSpan K) = (C : Set V) := by
  ext v
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [subconeSpanLinearEquiv_toSpan]
    exact x.2
  · intro hv
    let xC : C := ⟨v, hv⟩
    exact ⟨toSpan K xC, ⟨xC, rfl⟩, subconeSpanLinearEquiv_toSpan C hgen xC⟩

/-- Whenever `C : PointedCone K V` satisfies `(C : Set V) - (C : Set V) = Set.univ`, the inclusion
`C.subtype : C →ₗ[Nonneg K] V` makes `V` a universal span of `C` at every target universe `w`. -/
theorem isSpan_subtype_of_sub_eq_univ.{w} (C : PointedCone K V)
    (hgen : (C : Set V) - (C : Set V) = Set.univ) :
    IsSpan.{w} K C.subtype := by
  intro W _ _ f
  let e := subconeSpanLinearEquiv C hgen
  refine ⟨(spanLift f).comp e.symm.toLinearMap, fun x ↦ ?_, fun g hg ↦ ?_⟩
  · simp [e]
  · refine LinearMap.ext fun v ↦ ?_
    obtain ⟨z, rfl⟩ := e.surjective v
    have hcomp : g.comp e.toLinearMap = spanLift f :=
      eq_spanLift_of_comp_toSpan fun x ↦ by simpa [e] using hg x
    simpa [e] using DFunLike.congr_fun hcomp z

end SubconeSpan

/-! ### Canonical Intended-Domain Benchmarks -/

section Benchmarks

/-- The positive orthant cone `PointedCone.positive K (ι → K)` in an arbitrary function space
`ι → K` over a totally ordered field `K` is reproducing (`C - C = Set.univ`). -/
theorem positiveOrthant_sub_eq_univ (K ι : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    (PointedCone.positive K (ι → K) : Set (ι → K)) -
      (PointedCone.positive K (ι → K) : Set (ι → K)) = Set.univ := by
  ext f
  simp only [Set.mem_sub, SetLike.mem_coe, PointedCone.mem_positive, Set.mem_univ, iff_true]
  refine ⟨fun i ↦ max (f i) 0, fun i ↦ le_max_right (f i) 0,
    fun i ↦ max (-f i) 0, fun i ↦ le_max_right (-f i) 0, ?_⟩
  ext i
  simp only [Pi.sub_apply]
  rcases le_total 0 (f i) with hi | hi
  · have hni : -f i ≤ 0 := neg_nonpos.mpr hi
    rw [max_eq_left hi, max_eq_right hni, sub_zero]
  · have hni : 0 ≤ -f i := neg_nonneg.mpr hi
    rw [max_eq_right hi, max_eq_left hni, zero_sub, neg_neg]

/-- The positive orthant cone `PointedCone.positive K (ι → K)` is a proper (`IsZeroSumFree`)
cancellative linear cone over `K`. -/
theorem isZeroSumFree_positiveOrthant (K ι : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    IsZeroSumFree (PointedCone.positive K (ι → K)) := by
  rw [PointedCone.isZeroSumFree_iff]
  intro f hf hnf
  ext i
  exact le_antisymm (neg_nonneg.mp (hnf i)) (hf i)

/-- Canonical `K`-linear equivalence identifying the Grothendieck span of the positive orthant
`PointedCone.positive K (ι → K)` with `ι → K`. -/
noncomputable def positiveOrthantSpanLinearEquiv (K ι : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    Algebra.GrothendieckAddGroup (PointedCone.positive K (ι → K)) ≃ₗ[K] (ι → K) :=
  subconeSpanLinearEquiv (PointedCone.positive K (ι → K)) (positiveOrthant_sub_eq_univ K ι)

@[simp]
theorem positiveOrthantSpanLinearEquiv_toSpan {K ι : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (f : PointedCone.positive K (ι → K)) :
    positiveOrthantSpanLinearEquiv K ι (toSpan K f) = (f : ι → K) :=
  subconeSpanLinearEquiv_toSpan _ _ f

/-- Sharpness witness for properness: the full ambient cone `⊤ : PointedCone K K` over a totally
ordered field `K` is an additively cancellative linear cone that is *not* proper (`¬ IsZeroSumFree`)
because `1` and `-1` sum to `0`. -/
theorem not_isZeroSumFree_top_pointedCone (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    ¬ IsZeroSumFree (⊤ : PointedCone K K) := by
  rw [PointedCone.isZeroSumFree_iff]
  intro h
  exact one_ne_zero (h (1 : K) trivial trivial)

end Benchmarks

end LinearCone

end Papers.arxiv_2508_17052
