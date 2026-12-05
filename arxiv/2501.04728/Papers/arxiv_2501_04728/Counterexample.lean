module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Durea, Elena-Andreea Florea,
   "Sequential cone-compactness does not imply cone-compactness", arXiv:2501.04728,
   https://arxiv.org/abs/2501.04728v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ConeCompactness.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.SetTheory.Cardinal.Continuum

import Mathlib.Analysis.Real.Cardinality

/-!
# Sequential Cone-Compactness Does Not Imply Cone-Compactness

Complete formalization of Marius Durea and Elena-Andreea Florea, *"Sequential cone-compactness does
not imply cone-compactness"* (`arXiv:2501.04728v1`), proved under standard Lean axioms.

In a real normed vector space $X$ with a closed convex cone $C \subseteq X$, topological cone
compactness (Luc, 1989) always implies sequential cone compactness (Durea–Florea, 2024), and the
converse holds whenever $A \subseteq X$ is separable. Durea and Florea construct an explicit
nonseparable subset $A$ of the Banach space $B(\mathbb{R}) = \ell^\infty(\mathbb{R}, \mathbb{R})$ of
bounded real-valued functions on $\mathbb{R}$ with the supremum norm, equipped with the closed
convex pointed salient cone $C = B(\mathbb{R})_+$ of pointwise nonnegative bounded functions, such
that $A$ is stationarily (hence sequentially) $C$-cone-compact yet fails to be $C$-cone-compact.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2501_04728`:

- **Preliminaries in real normed spaces**:
  - `isSeqConeCompact_of_isConeCompact`: $C$-cone-compactness implies sequential
    $C$-cone-compactness for any `ProperCone ℝ X`.
  - `isConeCompact_of_isSeqConeCompact_of_isSeparable`: sequential $C$-cone-compactness on a
    separable subset implies $C$-cone-compactness for any `ProperCone ℝ X`.
  - `isConeCompact_iff_isSeqConeCompact_of_isSeparable`: equivalence of cone compactness and
    sequential cone compactness on separable subsets for any `ProperCone ℝ X`.
- **Ambient Banach space $B(\mathbb{R})$ and nonnegative cone $B(\mathbb{R})_+$**:
  - `memℓp_infty_iff_isBounded_range`: membership in $\ell^\infty(\mathbb{R}, \mathbb{R})$ is
    equivalent to boundedness of `Set.range f`, identifying `lp (fun _ : ℝ ↦ ℝ) ∞` with
    $B(\mathbb{R})$.
  - `nonnegCone`, `nonnegCone_def`, `mem_nonnegCone_iff`, `isClosed_nonnegCone`,
    `convex_nonnegCone`, `zero_mem_nonnegCone`, `eq_zero_of_mem_of_neg_mem_nonnegCone`,
    `salient_nonnegCone`: the closed convex pointed salient cone $B(\mathbb{R})_+$.
- **Negative indicator functions, $A \subseteq B(\mathbb{R})$, cardinality, and non-separability**:
  - `negIndicator`, `negIndicator_def`, `negIndicator_apply`, `negIndicator_apply_of_mem`,
    `negIndicator_apply_of_notMem`, `negIndicator_empty`, `norm_negIndicator_of_nonempty`,
    `negIndicator_injective`, `negIndicator_eq_iff`, `norm_negIndicator_sub_negIndicator_of_ne`.
  - `exampleSet`, `exampleSet_def`, `mem_exampleSet_iff`,
    `mem_exampleSet_iff_exists_negIndicator`, `negIndicator_mem_exampleSet_iff`,
    `card_set_eq_aleph0_iff`.
  - `supportSet`, `supportSet_def`, `mem_supportSet_iff`, `supportSet_negIndicator`,
    `eq_negIndicator_supportSet_of_mem_exampleSet`, `card_supportSet_of_mem_exampleSet`,
    `exampleSet_nonempty`, `isBounded_exampleSet`.
  - `card_exampleSet`, `card_exampleSet_eq_continuum`: `#exampleSet = 2 ^ ℵ₀ = 𝔠`.
  - `norm_sub_eq_one_of_mem_exampleSet`, `pairwise_norm_sub_eq_one_exampleSet`: distinct elements
    of $A$ lie at supremum distance $1$.
  - `not_isSeparable_exampleSet`, `not_separableSpace_exampleSet`,
    `not_separableSpace_lp_infty_real`: non-separability of $A$ and $B(\mathbb{R})$.
- **Failure of countable/finite conic subcovers and of $C$-cone-compactness**:
  - `exampleSet_subset_conic_unitBall_cover`, `not_exists_countable_subcover_conic_unitBall`,
    `not_exists_finite_subcover_conic_unitBall`, `not_exists_fin_subcover_conic_unitBall`,
    `not_isConeCompact_exampleSet`.
- **Stationary and sequential $C$-cone-compactness and headline separation theorems**:
  - `isStationaryConeCompact_exampleSet`, `isSeqConeCompact_exampleSet`.
  - `exampleSet_seqConeCompact_not_coneCompact`: concrete bundled separation theorem on
    `lp (fun _ : ℝ ↦ ℝ) ∞`, `nonnegCone`, and `exampleSet`.
  - `exists_banach_seqConeCompact_not_coneCompact`: existential separation theorem in the class of
    real Banach spaces and closed convex salient proper cones.

## Source correspondence

- **Section 1 (Preliminaries, lines 78–108)**: definitions of cone compactness (`ConeCompactness`
  `IsConeCompact`, citing `[Luc]`) and sequential cone compactness (`ConeCompactness`
  `IsSeqConeCompact`, citing `[DF]`), together with `[DF, Theorem 2.7]`
  (`isSeqConeCompact_of_isConeCompact`) and `[DF, Theorem 2.11]`
  (`isConeCompact_of_isSeqConeCompact_of_isSeparable`,
  `isConeCompact_iff_isSeqConeCompact_of_isSeparable`).
- **Section 2, Example 2.1 (`\label{ex}`, lines 113–171)**:
  - Banach space $X := B(\mathbb{R})$ (`lp (fun _ : ℝ ↦ ℝ) ∞`, `memℓp_infty_iff_isBounded_range`)
    and closed convex pointed cone $C := B(\mathbb{R})_+$ (`nonnegCone`, `salient_nonnegCone`).
  - Subset $A \subseteq B(\mathbb{R})$ (`exampleSet`), level sets $X_f$ (`supportSet`), cardinality
    $2^{\aleph_0}$ (`card_exampleSet`), pairwise norm $1$ (`pairwise_norm_sub_eq_one_exampleSet`),
    and non-separability (`not_isSeparable_exampleSet`).
  - Open conic cover $A \subseteq \bigcup_{f \in A} (U(f, 1) + C)$
    (`exampleSet_subset_conic_unitBall_cover`), non-existence of finite or countable subcovers
    (`not_exists_fin_subcover_conic_unitBall`, `not_exists_finite_subcover_conic_unitBall`,
    `not_exists_countable_subcover_conic_unitBall`), and failure of $C$-cone-compactness
    (`not_isConeCompact_exampleSet`).
  - Sequential $C$-cone-compactness via $X = \bigcup_{n \ge 1} X_{f_n}$ and $g_n = f_n - g \in C$
    (`isStationaryConeCompact_exampleSet`, `isSeqConeCompact_exampleSet`).
- **Section 2, Remark 2.2 (lines 173–180)**: stationary $C$-sequential compactness of $A$
  (`isStationaryConeCompact_exampleSet`, `exampleSet_seqConeCompact_not_coneCompact`,
  `exists_banach_seqConeCompact_not_coneCompact`).

## Formalization Notes

None.
-/

@[expose] public section

open Cardinal Filter PaperLib Set
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2501_04728

/-! ### Preliminaries in Real Normed Vector Spaces -/

/-- In a real normed vector space, every subset that is cone-compact with respect to a closed
convex cone $C$ is sequentially cone-compact with respect to $C$ (Durea–Florea, 2024). -/
theorem isSeqConeCompact_of_isConeCompact {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (C : ProperCone ℝ X) {A : Set X} (hA : ConeCompactness.IsConeCompact (C : Set X) A) :
    ConeCompactness.IsSeqConeCompact (C : Set X) A :=
  ConeCompactness.isSeqConeCompact_of_isConeCompact_properCone C hA

/-- In a real normed vector space, every separable subset that is sequentially cone-compact with
respect to a closed convex cone $C$ is cone-compact with respect to $C$ (Durea–Florea, 2024). -/
theorem isConeCompact_of_isSeqConeCompact_of_isSeparable {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (C : ProperCone ℝ X) {A : Set X}
    (hseq : ConeCompactness.IsSeqConeCompact (C : Set X) A)
    (hsep : TopologicalSpace.IsSeparable A) :
    ConeCompactness.IsConeCompact (C : Set X) A :=
  ConeCompactness.isConeCompact_of_isSeqConeCompact_properCone C hseq hsep

/-- In a real normed vector space, cone compactness and sequential cone compactness with respect to
a closed convex cone $C$ are equivalent on every separable subset (Durea–Florea, 2024). -/
theorem isConeCompact_iff_isSeqConeCompact_of_isSeparable {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (C : ProperCone ℝ X) {A : Set X}
    (hsep : TopologicalSpace.IsSeparable A) :
    ConeCompactness.IsConeCompact (C : Set X) A ↔
      ConeCompactness.IsSeqConeCompact (C : Set X) A :=
  ConeCompactness.isConeCompact_iff_isSeqConeCompact_properCone C hsep

/-! ### The Banach Space $B(\mathbb{R})$ and Closed Convex Salient Cone $B(\mathbb{R})_+$ -/

/-- A function $f : \mathbb{R} \to \mathbb{R}$ belongs to $\ell^\infty(\mathbb{R}, \mathbb{R})$ if
and only if its range is metrically bounded in $\mathbb{R}$, identifying
`lp (fun _ : ℝ ↦ ℝ) ∞` with the Banach space $B(\mathbb{R})$ of bounded real-valued functions on
$\mathbb{R}$. -/
theorem memℓp_infty_iff_isBounded_range {f : ℝ → ℝ} :
    Memℓp f ∞ ↔ Bornology.IsBounded (Set.range f) := by
  rw [memℓp_infty_iff, isBounded_iff_forall_norm_le]
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨M, Set.forall_mem_range.mpr fun x ↦ hM ⟨x, rfl⟩⟩
  · rintro ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hM (f x) ⟨x, rfl⟩

/-- Private helper establishing closedness of the pointwise nonnegative cone in
`lp (fun _ : ℝ ↦ ℝ) ∞`. -/
private theorem isClosed_setOf_forall_nonneg :
    IsClosed {f : lp (fun _ : ℝ ↦ ℝ) ∞ | ∀ x : ℝ, 0 ≤ f x} := by
  have heq : {f : lp (fun _ : ℝ ↦ ℝ) ∞ | ∀ x : ℝ, 0 ≤ f x} =
      ⋂ x : ℝ, (fun f : lp (fun _ : ℝ ↦ ℝ) ∞ ↦ f x) ⁻¹' Set.Ici (0 : ℝ) := by
    ext f
    simp
  rw [heq]
  exact isClosed_iInter fun x ↦
    isClosed_Ici.preimage (lp.lipschitzWith_one_eval ∞ x).continuous

/-- The closed convex pointed salient cone $B(\mathbb{R})_+$ of pointwise nonnegative bounded
functions in $B(\mathbb{R}) = \ell^\infty(\mathbb{R}, \mathbb{R})$. -/
noncomputable def nonnegCone : ProperCone ℝ (lp (fun _ : ℝ ↦ ℝ) ∞) where
  carrier := {f : lp (fun _ : ℝ ↦ ℝ) ∞ | ∀ x : ℝ, 0 ≤ f x}
  add_mem' := by intro _ _ hf hg x; exact add_nonneg (hf x) (hg x)
  zero_mem' := by intro _; exact le_rfl
  smul_mem' := by intro c _ hf x; exact mul_nonneg c.2 (hf x)
  isClosed' := by exact isClosed_setOf_forall_nonneg

/-- Definitional carrier equality for `nonnegCone`. -/
theorem nonnegCone_def :
    (nonnegCone : Set (lp (fun _ : ℝ ↦ ℝ) ∞)) =
      {f : lp (fun _ : ℝ ↦ ℝ) ∞ | ∀ x : ℝ, 0 ≤ f x} :=
  rfl

/-- Pointwise characterization of membership in `nonnegCone`. -/
@[simp, grind =]
theorem mem_nonnegCone_iff {f : lp (fun _ : ℝ ↦ ℝ) ∞} :
    f ∈ nonnegCone ↔ ∀ x : ℝ, 0 ≤ f x :=
  Iff.rfl

/-- The nonnegative cone $B(\mathbb{R})_+$ is topologically closed in $B(\mathbb{R})$. -/
theorem isClosed_nonnegCone : IsClosed (nonnegCone : Set (lp (fun _ : ℝ ↦ ℝ) ∞)) :=
  nonnegCone.isClosed

/-- The nonnegative cone $B(\mathbb{R})_+$ is convex over $\mathbb{R}$. -/
theorem convex_nonnegCone : Convex ℝ (nonnegCone : Set (lp (fun _ : ℝ ↦ ℝ) ∞)) :=
  ProperCone.convex nonnegCone

/-- The zero function belongs to `nonnegCone`. -/
theorem zero_mem_nonnegCone : (0 : lp (fun _ : ℝ ↦ ℝ) ∞) ∈ nonnegCone :=
  zero_mem nonnegCone

/-- Pointed antisymmetry of `nonnegCone`: if both $f$ and $-f$ lie in $B(\mathbb{R})_+$, then
$f = 0$. -/
theorem eq_zero_of_mem_of_neg_mem_nonnegCone {f : lp (fun _ : ℝ ↦ ℝ) ∞}
    (hf : f ∈ nonnegCone) (hneg : -f ∈ nonnegCone) : f = 0 := by
  ext x
  exact le_antisymm (neg_nonneg.mp (hneg x)) (hf x)

/-- The cone $B(\mathbb{R})_+$ is salient (`C ∩ -C = {0}`): no nonzero bounded function belongs to
both `nonnegCone` and `-nonnegCone`. -/
theorem salient_nonnegCone : (nonnegCone : ConvexCone ℝ (lp (fun _ : ℝ ↦ ℝ) ∞)).Salient :=
  fun _ hf hne hneg ↦ hne (eq_zero_of_mem_of_neg_mem_nonnegCone hf hneg)

/-! ### Negative Indicator Functions and the Subset $A \subseteq B(\mathbb{R})$ -/

/-- Private helper showing that every `{0, -1}`-valued indicator function is bounded in supremum
norm. -/
private theorem memℓp_negIndicator (S : Set ℝ) :
    Memℓp (S.indicator fun _ : ℝ ↦ (-1 : ℝ)) ∞ := by
  classical
  refine memℓp_infty ⟨1, ?_⟩
  rintro _ ⟨x, rfl⟩
  change ‖S.indicator (fun _ : ℝ ↦ (-1 : ℝ)) x‖ ≤ 1
  rw [Set.indicator_apply]
  split_ifs <;> norm_num

/-- For $S \subseteq \mathbb{R}$, the bounded function in $B(\mathbb{R})$ taking value $-1$ on $S$
and $0$ on $\mathbb{R} \setminus S$. -/
noncomputable def negIndicator (S : Set ℝ) : lp (fun _ : ℝ ↦ ℝ) ∞ :=
  ⟨S.indicator fun _ : ℝ ↦ (-1 : ℝ), by exact memℓp_negIndicator S⟩

/-- Underlying function characterization of `negIndicator`. -/
theorem negIndicator_def (S : Set ℝ) :
    (negIndicator S : ℝ → ℝ) = S.indicator (fun _ : ℝ ↦ (-1 : ℝ)) :=
  rfl

/-- Pointwise evaluation formula for `negIndicator`. -/
@[simp, grind =]
theorem negIndicator_apply (S : Set ℝ) (x : ℝ) [Decidable (x ∈ S)] :
    negIndicator S x = if x ∈ S then (-1 : ℝ) else 0 :=
  Set.indicator_apply S (fun _ : ℝ ↦ (-1 : ℝ)) x

/-- At any $x \in S$, `negIndicator S x = -1`. -/
theorem negIndicator_apply_of_mem {S : Set ℝ} {x : ℝ} (hx : x ∈ S) :
    negIndicator S x = -1 :=
  Set.indicator_of_mem hx (fun _ : ℝ ↦ (-1 : ℝ))

/-- At any $x \notin S$, `negIndicator S x = 0`. -/
theorem negIndicator_apply_of_notMem {S : Set ℝ} {x : ℝ} (hx : x ∉ S) :
    negIndicator S x = 0 :=
  Set.indicator_of_notMem hx (fun _ : ℝ ↦ (-1 : ℝ))

/-- The negative indicator of the empty set is the zero function in $B(\mathbb{R})$. -/
@[simp]
theorem negIndicator_empty : negIndicator ∅ = 0 := by
  ext x
  exact negIndicator_apply_of_notMem (Set.notMem_empty x)

/-- For every nonempty subset $S \subseteq \mathbb{R}$, `‖negIndicator S‖ = 1`. -/
theorem norm_negIndicator_of_nonempty {S : Set ℝ} (hS : S.Nonempty) :
    ‖negIndicator S‖ = 1 := by
  classical
  refine le_antisymm ?_ ?_
  · refine lp.norm_le_of_forall_le zero_le_one fun x ↦ ?_
    rw [negIndicator_apply]
    split_ifs <;> norm_num
  · obtain ⟨x₀, hx₀⟩ := hS
    have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero (negIndicator S) x₀
    rw [negIndicator_apply_of_mem hx₀] at hle
    simpa using hle

/-- The map `S ↦ negIndicator S` from subsets of $\mathbb{R}$ into $B(\mathbb{R})$ is injective. -/
theorem negIndicator_injective : Function.Injective negIndicator := by
  intro S T hST
  ext x
  constructor <;> intro hx
  · by_contra hxT
    have hval := congrArg (fun f : lp (fun _ : ℝ ↦ ℝ) ∞ ↦ f x) hST
    rw [negIndicator_apply_of_mem hx, negIndicator_apply_of_notMem hxT] at hval
    norm_num at hval
  · by_contra hxS
    have hval := congrArg (fun f : lp (fun _ : ℝ ↦ ℝ) ∞ ↦ f x) hST
    rw [negIndicator_apply_of_notMem hxS, negIndicator_apply_of_mem hx] at hval
    norm_num at hval

/-- Two negative indicator functions in $B(\mathbb{R})$ are equal if and only if their underlying
sets coincide. -/
@[simp]
theorem negIndicator_eq_iff {S T : Set ℝ} :
    negIndicator S = negIndicator T ↔ S = T :=
  negIndicator_injective.eq_iff

/-- For any two distinct subsets $S \ne T$ of $\mathbb{R}$, the supremum norm of
`negIndicator S - negIndicator T` equals $1$. -/
theorem norm_negIndicator_sub_negIndicator_of_ne {S T : Set ℝ} (hST : S ≠ T) :
    ‖negIndicator S - negIndicator T‖ = 1 := by
  classical
  refine le_antisymm ?_ ?_
  · refine lp.norm_le_of_forall_le zero_le_one fun x ↦ ?_
    change ‖negIndicator S x - negIndicator T x‖ ≤ 1
    rw [negIndicator_apply, negIndicator_apply]
    split_ifs <;> norm_num
  · have hex : ∃ x₀ : ℝ, (x₀ ∈ S ∧ x₀ ∉ T) ∨ (x₀ ∉ S ∧ x₀ ∈ T) := by
      by_contra hno
      push Not at hno
      refine hST (Set.ext fun x ↦ ⟨fun hxS ↦ (hno x).1 hxS, fun hxT ↦ ?_⟩)
      by_contra hxS
      exact (hno x).2 hxS hxT
    obtain ⟨x₀, ⟨hxS, hxT⟩ | ⟨hxS, hxT⟩⟩ := hex
    · have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero (negIndicator S - negIndicator T) x₀
      change ‖negIndicator S x₀ - negIndicator T x₀‖ ≤ _ at hle
      rw [negIndicator_apply_of_mem hxS, negIndicator_apply_of_notMem hxT] at hle
      simpa using hle
    · have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero (negIndicator S - negIndicator T) x₀
      change ‖negIndicator S x₀ - negIndicator T x₀‖ ≤ _ at hle
      rw [negIndicator_apply_of_notMem hxS, negIndicator_apply_of_mem hxT] at hle
      simpa using hle

/-- A subset $S \subseteq \mathbb{R}$ has cardinal $\aleph_0$ if and only if $S$ is both countable
and infinite. -/
theorem card_set_eq_aleph0_iff {S : Set ℝ} :
    #S = ℵ₀ ↔ S.Countable ∧ S.Infinite := by
  rw [le_antisymm_iff, Cardinal.le_aleph0_iff_set_countable, Cardinal.aleph0_le_mk_iff,
    Set.infinite_coe_iff]

/-- The Durea–Florea subset $A \subseteq B(\mathbb{R})$ consisting of all bounded functions
$f : \mathbb{R} \to \mathbb{R}$ for which there exists a countably infinite set
$S \subseteq \mathbb{R}$ ($\mathrm{card}\, S = \aleph_0$) such that $f(x) = -1$ on $S$ and
$f(x) = 0$ on $\mathbb{R} \setminus S$. -/
def exampleSet : Set (lp (fun _ : ℝ ↦ ℝ) ∞) :=
  {f : lp (fun _ : ℝ ↦ ℝ) ∞ |
    ∃ S : Set ℝ, #S = ℵ₀ ∧ ∀ x : ℝ, f x = S.indicator (fun _ : ℝ ↦ (-1 : ℝ)) x}

/-- Definitional unfolding of `exampleSet`. -/
theorem exampleSet_def :
    exampleSet =
      {f : lp (fun _ : ℝ ↦ ℝ) ∞ |
        ∃ S : Set ℝ, #S = ℵ₀ ∧ ∀ x : ℝ, f x = S.indicator (fun _ : ℝ ↦ (-1 : ℝ)) x} :=
  rfl

/-- Logical equivalence unfolding membership in `exampleSet` in piecewise form: $f \in A$ if and
only if there exists $S \subseteq \mathbb{R}$ with `#S = ℵ₀` such that $f(x) = -1$ for $x \in S$
and $f(x) = 0$ for $x \notin S$. -/
@[grind =]
theorem mem_exampleSet_iff {f : lp (fun _ : ℝ ↦ ℝ) ∞} :
    f ∈ exampleSet ↔
      ∃ S : Set ℝ, #S = ℵ₀ ∧ (∀ x ∈ S, f x = -1) ∧ (∀ x ∉ S, f x = 0) := by
  rw [exampleSet_def, Set.mem_ofPred_eq]
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hf
    exact ⟨fun x hx ↦ (hf x).trans (Set.indicator_of_mem hx _),
      fun x hx ↦ (hf x).trans (Set.indicator_of_notMem hx _)⟩
  · rintro ⟨hmem, hnot⟩ x
    by_cases hx : x ∈ S
    · rw [hmem x hx, Set.indicator_of_mem hx]
    · rw [hnot x hx, Set.indicator_of_notMem hx]

/-- Private congruence helper evaluating equality in `lp (fun _ : ℝ ↦ ℝ) ∞` at a point. -/
private theorem coeFn_congr {f g : lp (fun _ : ℝ ↦ ℝ) ∞} (h : f = g) (x : ℝ) : f x = g x :=
  congrArg (fun u : lp (fun _ : ℝ ↦ ℝ) ∞ ↦ u x) h

/-- Characterization of `exampleSet` in terms of `negIndicator` over sets of cardinal $\aleph_0$. -/
theorem mem_exampleSet_iff_exists_negIndicator {f : lp (fun _ : ℝ ↦ ℝ) ∞} :
    f ∈ exampleSet ↔ ∃ S : Set ℝ, #S = ℵ₀ ∧ f = negIndicator S := by
  rw [exampleSet_def, Set.mem_ofPred_eq]
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun hf ↦ lp.ext (funext hf), fun h x ↦ coeFn_congr h x⟩

/-- For any $S \subseteq \mathbb{R}$, `negIndicator S ∈ exampleSet` if and only if `#S = ℵ₀`. -/
@[simp, grind =]
theorem negIndicator_mem_exampleSet_iff {S : Set ℝ} :
    negIndicator S ∈ exampleSet ↔ #S = ℵ₀ := by
  rw [mem_exampleSet_iff_exists_negIndicator]
  constructor
  · rintro ⟨T, hT, heq⟩
    rwa [negIndicator_eq_iff.mp heq]
  · intro hS
    exact ⟨S, hS, rfl⟩

/-- The level set $X_f := \{x \in \mathbb{R} \mid f(x) = -1\}$ associated to
$f \in B(\mathbb{R})$. -/
def supportSet (f : lp (fun _ : ℝ ↦ ℝ) ∞) : Set ℝ :=
  {x : ℝ | f x = -1}

/-- Definitional unfolding of `supportSet`. -/
theorem supportSet_def (f : lp (fun _ : ℝ ↦ ℝ) ∞) :
    supportSet f = {x : ℝ | f x = -1} :=
  rfl

/-- Pointwise characterization of membership in `supportSet`. -/
@[simp, grind =]
theorem mem_supportSet_iff {f : lp (fun _ : ℝ ↦ ℝ) ∞} {x : ℝ} :
    x ∈ supportSet f ↔ f x = -1 :=
  Iff.rfl

/-- Recovering $S$ as the $-1$-level set of `negIndicator S`. -/
@[simp]
theorem supportSet_negIndicator (S : Set ℝ) :
    supportSet (negIndicator S) = S := by
  classical
  ext x
  rw [mem_supportSet_iff, negIndicator_apply]
  split_ifs with hx
  · simp [hx]
  · simp [hx]

/-- Every function $f \in A$ equals `negIndicator (supportSet f)`. -/
theorem eq_negIndicator_supportSet_of_mem_exampleSet {f : lp (fun _ : ℝ ↦ ℝ) ∞}
    (hf : f ∈ exampleSet) : f = negIndicator (supportSet f) := by
  rcases mem_exampleSet_iff_exists_negIndicator.mp hf with ⟨S, _, rfl⟩
  rw [supportSet_negIndicator]

/-- For every $f \in A$, the level set $X_f = \mathrm{supportSet}\, f$ has cardinal $\aleph_0$. -/
theorem card_supportSet_of_mem_exampleSet {f : lp (fun _ : ℝ ↦ ℝ) ∞}
    (hf : f ∈ exampleSet) : #(supportSet f) = ℵ₀ := by
  rcases mem_exampleSet_iff_exists_negIndicator.mp hf with ⟨S, hS, rfl⟩
  rwa [supportSet_negIndicator]

/-- The subset $A \subseteq B(\mathbb{R})$ is nonempty (witnessed by $\mathbb{N} \subseteq
\mathbb{R}$). -/
theorem exampleSet_nonempty : exampleSet.Nonempty := by
  refine ⟨negIndicator (Set.range (Nat.cast : ℕ → ℝ)), ?_⟩
  rw [negIndicator_mem_exampleSet_iff, Cardinal.mk_range_eq _ Nat.cast_injective, Cardinal.mk_nat]

/-- Every element of $A$ has supremum norm equal to $1$, so $A$ is metrically bounded in
$B(\mathbb{R})$. -/
theorem isBounded_exampleSet : Bornology.IsBounded exampleSet := by
  refine isBounded_iff_forall_norm_le.mpr ⟨1, fun f hf ↦ ?_⟩
  rcases mem_exampleSet_iff_exists_negIndicator.mp hf with ⟨S, hS, rfl⟩
  have hne : S.Nonempty := (card_set_eq_aleph0_iff.mp hS).2.nonempty
  exact (norm_negIndicator_of_nonempty hne).le

/-! ### Cardinality $2^{\aleph_0}$, Pairwise Distance $1$, and Non-Separability -/

/-- Private family of countably infinite real translates $r + \mathbb{N}$ injecting $\mathbb{R}$
into `exampleSet`. -/
private def shiftNatSet (r : ℝ) : Set ℝ :=
  Set.range fun n : ℕ ↦ r + (n : ℝ)

/-- Each shifted copy $r + \mathbb{N}$ has cardinal $\aleph_0$. -/
private theorem card_shiftNatSet (r : ℝ) : #(shiftNatSet r) = ℵ₀ := by
  have hinj : Function.Injective (fun n : ℕ ↦ r + (n : ℝ)) :=
    fun _ _ h ↦ Nat.cast_injective (add_left_cancel h)
  rw [shiftNatSet, Cardinal.mk_range_eq _ hinj, Cardinal.mk_nat]

/-- The map $r \mapsto r + \mathbb{N}$ is injective because $r$ is the minimum element of
$r + \mathbb{N}$. -/
private theorem shiftNatSet_injective : Function.Injective shiftNatSet := by
  intro r₁ r₂ h
  have hr₁ : r₁ ∈ shiftNatSet r₂ := by
    rw [← h]
    exact ⟨0, by simp⟩
  have hr₂ : r₂ ∈ shiftNatSet r₁ := by
    rw [h]
    exact ⟨0, by simp⟩
  rcases hr₁ with ⟨n₁, hn₁⟩
  rcases hr₂ with ⟨n₂, hn₂⟩
  have h1 : (0 : ℝ) ≤ (n₁ : ℝ) := Nat.cast_nonneg n₁
  have h2 : (0 : ℝ) ≤ (n₂ : ℝ) := Nat.cast_nonneg n₂
  linarith

/-- The subset $A \subseteq B(\mathbb{R})$ has continuum cardinality $\mathfrak{c}$. -/
theorem card_exampleSet_eq_continuum : #exampleSet = 𝔠 := by
  classical
  refine le_antisymm ?_ ?_
  · have hex : ∀ f : exampleSet, Nonempty (ℕ ≃ supportSet f.1) := fun f ↦
      Cardinal.eq.mp (Cardinal.mk_nat.trans (card_supportSet_of_mem_exampleSet f.2).symm)
    let e : ∀ f : exampleSet, ℕ ≃ supportSet f.1 := fun f ↦ Classical.choice (hex f)
    let ψ : exampleSet → (ℕ → ℝ) := fun f n ↦ (e f n).1
    have hrange : ∀ f : exampleSet, Set.range (ψ f) = supportSet f.1 := by
      intro f
      ext x
      constructor
      · rintro ⟨n, rfl⟩
        exact (e f n).2
      · intro hx
        exact ⟨(e f).symm ⟨x, hx⟩, by simp [ψ]⟩
    have hψ_inj : Function.Injective ψ := by
      intro f g hfg
      apply Subtype.ext
      have hsup : supportSet f.1 = supportSet g.1 := by
        rw [← hrange f, ← hrange g, hfg]
      rw [eq_negIndicator_supportSet_of_mem_exampleSet f.2,
        eq_negIndicator_supportSet_of_mem_exampleSet g.2, hsup]
    calc
      #exampleSet ≤ #(ℕ → ℝ) := Cardinal.mk_le_of_injective hψ_inj
      _ = #ℝ ^ #ℕ := (Cardinal.power_def ℝ ℕ).symm
      _ = 𝔠 ^ ℵ₀ := by rw [Cardinal.mk_real, Cardinal.mk_nat]
      _ = 𝔠 := Cardinal.continuum_power_aleph0
  · let φ : ℝ → exampleSet := fun r ↦
      ⟨negIndicator (shiftNatSet r), negIndicator_mem_exampleSet_iff.mpr (card_shiftNatSet r)⟩
    have hφ_inj : Function.Injective φ := fun r₁ r₂ h ↦
      shiftNatSet_injective (negIndicator_injective (congrArg Subtype.val h))
    calc
      𝔠 = #ℝ := Cardinal.mk_real.symm
      _ ≤ #exampleSet := Cardinal.mk_le_of_injective hφ_inj

/-- The subset $A \subseteq B(\mathbb{R})$ has cardinal $2^{\aleph_0}$. -/
theorem card_exampleSet : #exampleSet = 2 ^ ℵ₀ := by
  simpa only [Cardinal.two_power_aleph0] using card_exampleSet_eq_continuum

/-- The norm of the difference of any two distinct elements of $A$ is $1$. -/
theorem norm_sub_eq_one_of_mem_exampleSet {f g : lp (fun _ : ℝ ↦ ℝ) ∞}
    (hf : f ∈ exampleSet) (hg : g ∈ exampleSet) (hfg : f ≠ g) :
    ‖f - g‖ = 1 := by
  have hS : supportSet f ≠ supportSet g := by
    intro h
    apply hfg
    rw [eq_negIndicator_supportSet_of_mem_exampleSet hf,
      eq_negIndicator_supportSet_of_mem_exampleSet hg, h]
  rw [eq_negIndicator_supportSet_of_mem_exampleSet hf,
    eq_negIndicator_supportSet_of_mem_exampleSet hg]
  exact norm_negIndicator_sub_negIndicator_of_ne hS

/-- Pairwise formulation: any two distinct functions in $A$ lie at supremum distance $1$. -/
theorem pairwise_norm_sub_eq_one_exampleSet :
    exampleSet.Pairwise (fun f g ↦ ‖f - g‖ = 1) :=
  fun _ hf _ hg hfg ↦ norm_sub_eq_one_of_mem_exampleSet hf hg hfg

/-- Because $A$ has cardinal $2^{\aleph_0}$ and pairwise distance $1$, $A$ is not separable as a
subset of $B(\mathbb{R})$. -/
theorem not_isSeparable_exampleSet : ¬ TopologicalSpace.IsSeparable exampleSet := by
  classical
  rintro ⟨D, hD_count, hsub⟩
  have hex : ∀ f : exampleSet, ∃ d : D, dist f.1 d.1 < (1 / 2 : ℝ) := by
    intro f
    have hcl : f.1 ∈ closure D := hsub f.2
    obtain ⟨d, hdD, hdist⟩ := Metric.mem_closure_iff.mp hcl (1 / 2) (by norm_num)
    exact ⟨⟨d, hdD⟩, hdist⟩
  choose φ hφ using hex
  have hφ_inj : Function.Injective φ := by
    intro f g hfg
    by_contra hne
    have hval_ne : f.1 ≠ g.1 := fun h ↦ hne (Subtype.ext h)
    have hdist1 : dist f.1 g.1 = 1 := by
      rw [dist_eq_norm]
      exact norm_sub_eq_one_of_mem_exampleSet f.2 g.2 hval_ne
    have htri : dist f.1 g.1 ≤ dist f.1 (φ f).1 + dist (φ g).1 g.1 := by
      simpa only [hfg] using dist_triangle f.1 (φ f).1 g.1
    have hdf : dist f.1 (φ f).1 < (1 / 2 : ℝ) := hφ f
    have hdg : dist (φ g).1 g.1 < (1 / 2 : ℝ) := by
      rw [dist_comm]
      exact hφ g
    linarith
  have hcard_le : #exampleSet ≤ ℵ₀ :=
    (Cardinal.mk_le_of_injective hφ_inj).trans (Cardinal.le_aleph0_iff_set_countable.mpr hD_count)
  rw [card_exampleSet_eq_continuum] at hcard_le
  exact not_lt_of_ge hcard_le Cardinal.aleph0_lt_continuum

/-- As a metric subspace, `exampleSet` is not a separable topological space. -/
theorem not_separableSpace_exampleSet : ¬ TopologicalSpace.SeparableSpace exampleSet :=
  fun h ↦ not_isSeparable_exampleSet (@TopologicalSpace.IsSeparable.of_subtype _ _ exampleSet h)

/-- The ambient Banach space $B(\mathbb{R}) = \ell^\infty(\mathbb{R}, \mathbb{R})$ is not
separable. -/
theorem not_separableSpace_lp_infty_real :
    ¬ TopologicalSpace.SeparableSpace (lp (fun _ : ℝ ↦ ℝ) ∞) :=
  fun h ↦ not_isSeparable_exampleSet
    (@TopologicalSpace.IsSeparable.of_separableSpace _ _ h exampleSet)

/-! ### Conic Open Cover and Failure of Countable/Finite Subcovers & $C$-Cone-Compactness -/

/-- Every $f \in A$ belongs to $U(f, 1) + C$, so $\{U(f, 1) + C\}_{f \in A}$ covers $A$. -/
theorem exampleSet_subset_conic_unitBall_cover :
    exampleSet ⊆
      ⋃ f ∈ exampleSet, (Metric.ball f 1 + (nonnegCone : Set (lp (fun _ : ℝ ↦ ℝ) ∞))) := by
  intro f hf
  rw [Set.mem_iUnion₂]
  exact ⟨f, hf, f, Metric.mem_ball_self zero_lt_one, 0, zero_mem_nonnegCone, add_zero f⟩

/-- Private point-evaluation obstruction: if $x_0 \in Z$, $f_i \in A$ has $x_0 \notin X_{f_i}$, and
$h \in B(\mathbb{R})_+$, then $1 \le |(\mathbf{-1}_Z - f_i - h)(x_0)| \le
\|\mathbf{-1}_Z - f_i - h\|$. -/
private theorem one_le_norm_negIndicator_sub_of_mem_of_notMem {Z : Set ℝ} {x₀ : ℝ}
    {fᵢ h : lp (fun _ : ℝ ↦ ℝ) ∞} (hxZ : x₀ ∈ Z) (hfᵢ : fᵢ ∈ exampleSet)
    (hxfᵢ : x₀ ∉ supportSet fᵢ) (hh : h ∈ nonnegCone) :
    1 ≤ ‖negIndicator Z - fᵢ - h‖ := by
  have hfᵢ_val : fᵢ x₀ = 0 := by
    rw [eq_negIndicator_supportSet_of_mem_exampleSet hfᵢ]
    exact negIndicator_apply_of_notMem hxfᵢ
  have hh_val : 0 ≤ h x₀ := mem_nonnegCone_iff.mp hh x₀
  have heval : 1 ≤ ‖(negIndicator Z - fᵢ - h) x₀‖ := by
    change 1 ≤ ‖negIndicator Z x₀ - fᵢ x₀ - h x₀‖
    rw [negIndicator_apply_of_mem hxZ, hfᵢ_val, sub_zero, Real.norm_eq_abs,
      abs_of_nonpos (by linarith)]
    linarith
  exact heval.trans (lp.norm_apply_le_norm ENNReal.top_ne_zero (negIndicator Z - fᵢ - h) x₀)

/-- No countable subfamily $S \subseteq A$ satisfies
$A \subseteq \bigcup_{f \in S} (U(f, 1) + C)$. -/
theorem not_exists_countable_subcover_conic_unitBall :
    ¬ ∃ S : Set (lp (fun _ : ℝ ↦ ℝ) ∞),
      S ⊆ exampleSet ∧ S.Countable ∧
        exampleSet ⊆
          ⋃ f ∈ S, (Metric.ball f 1 + (nonnegCone : Set (lp (fun _ : ℝ ↦ ℝ) ∞))) := by
  rintro ⟨S, hS_sub, hS_count, hcov⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · obtain ⟨f, hf⟩ := exampleSet_nonempty
    simpa using hcov hf
  · let Y : Set ℝ := ⋃ f ∈ S, supportSet f
    have hY_count : Y.Countable :=
      hS_count.biUnion fun f hf ↦
        (card_set_eq_aleph0_iff.mp (card_supportSet_of_mem_exampleSet (hS_sub hf))).1
    have hY_inf : Y.Infinite :=
      (card_set_eq_aleph0_iff.mp (card_supportSet_of_mem_exampleSet (hS_sub hf₀))).2.mono
        (Set.subset_biUnion_of_mem hf₀)
    have hex_outside : ∃ x₀ : ℝ, x₀ ∉ Y := by
      by_contra hno
      push Not at hno
      have huniv : Y = Set.univ := Set.eq_univ_of_forall hno
      exact Cardinal.not_countable_real (huniv ▸ hY_count)
    obtain ⟨x₀, hx₀⟩ := hex_outside
    let Z : Set ℝ := Y ∪ {x₀}
    have hZ_card : #Z = ℵ₀ :=
      card_set_eq_aleph0_iff.mpr
        ⟨hY_count.union (Set.countable_singleton x₀), hY_inf.mono Set.subset_union_left⟩
    have hfZ : negIndicator Z ∈ exampleSet := negIndicator_mem_exampleSet_iff.mpr hZ_card
    have hmem := hcov hfZ
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨fᵢ, hfᵢS, u, hu_ball, h, hh_cone, huh⟩ := hmem
    have hxfᵢ : x₀ ∉ supportSet fᵢ := fun hx ↦ hx₀ (Set.mem_biUnion hfᵢS hx)
    have hxZ : x₀ ∈ Z := Set.mem_union_right Y (Set.mem_singleton x₀)
    have hge : 1 ≤ ‖negIndicator Z - fᵢ - h‖ :=
      one_le_norm_negIndicator_sub_of_mem_of_notMem hxZ (hS_sub hfᵢS) hxfᵢ hh_cone
    have hu_eq : u = negIndicator Z - h := eq_sub_of_add_eq huh
    have hlt : ‖negIndicator Z - fᵢ - h‖ < 1 := by
      have hdist : ‖u - fᵢ‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hu_ball
      rwa [hu_eq, sub_right_comm] at hdist
    exact not_lt_of_ge hge hlt

/-- No finite subset $F \subseteq A$ satisfies $A \subseteq \bigcup_{f \in F} (U(f, 1) + C)$. -/
theorem not_exists_finite_subcover_conic_unitBall :
    ¬ ∃ F : Finset (lp (fun _ : ℝ ↦ ℝ) ∞),
      (↑F : Set (lp (fun _ : ℝ ↦ ℝ) ∞)) ⊆ exampleSet ∧
        exampleSet ⊆
          ⋃ f ∈ F, (Metric.ball f 1 + (nonnegCone : Set (lp (fun _ : ℝ ↦ ℝ) ∞))) := by
  rintro ⟨F, hF_sub, hF_cov⟩
  exact not_exists_countable_subcover_conic_unitBall
    ⟨↑F, hF_sub, F.countable_toSet, by simpa using hF_cov⟩

/-- Indexed finite-subcover refutation: there do not exist a nonzero natural number $k$ and an
indexed tuple $(f_i)_{i \in \mathrm{Fin}\, k}$ in $A$ such that
$A \subseteq \bigcup_{i = 1}^k (U(f_i, 1) + C)$. -/
theorem not_exists_fin_subcover_conic_unitBall :
    ¬ ∃ k : ℕ, k ≠ 0 ∧ ∃ f : Fin k → lp (fun _ : ℝ ↦ ℝ) ∞,
      (∀ i, f i ∈ exampleSet) ∧
        exampleSet ⊆
          ⋃ i : Fin k, (Metric.ball (f i) 1 + (nonnegCone : Set (lp (fun _ : ℝ ↦ ℝ) ∞))) := by
  rintro ⟨k, hk, f, hf, hcov⟩
  let i₀ : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
  let Y : Set ℝ := ⋃ i : Fin k, supportSet (f i)
  have hY_count : Y.Countable :=
    Set.countable_iUnion fun i ↦
      (card_set_eq_aleph0_iff.mp (card_supportSet_of_mem_exampleSet (hf i))).1
  have hY_inf : Y.Infinite :=
    (card_set_eq_aleph0_iff.mp (card_supportSet_of_mem_exampleSet (hf i₀))).2.mono
      (Set.subset_iUnion (fun i : Fin k ↦ supportSet (f i)) i₀)
  have hex_outside : ∃ x₀ : ℝ, x₀ ∉ Y := by
    by_contra hno
    push Not at hno
    exact Cardinal.not_countable_real (Set.eq_univ_of_forall hno ▸ hY_count)
  obtain ⟨x₀, hx₀⟩ := hex_outside
  let Z : Set ℝ := Y ∪ {x₀}
  have hfZ : negIndicator Z ∈ exampleSet :=
    negIndicator_mem_exampleSet_iff.mpr
      (card_set_eq_aleph0_iff.mpr
        ⟨hY_count.union (Set.countable_singleton x₀), hY_inf.mono Set.subset_union_left⟩)
  obtain ⟨i, u, hu_ball, h, hh_cone, huh⟩ := Set.mem_iUnion.mp (hcov hfZ)
  have hxfᵢ : x₀ ∉ supportSet (f i) := fun hx ↦ hx₀ (Set.mem_iUnion.mpr ⟨i, hx⟩)
  have hxZ : x₀ ∈ Z := Set.mem_union_right Y (Set.mem_singleton x₀)
  have hge : 1 ≤ ‖negIndicator Z - f i - h‖ :=
    one_le_norm_negIndicator_sub_of_mem_of_notMem hxZ (hf i) hxfᵢ hh_cone
  have hlt : ‖negIndicator Z - f i - h‖ < 1 := by
    have hdist : ‖u - f i‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hu_ball
    rwa [eq_sub_of_add_eq huh, sub_right_comm] at hdist
  exact not_lt_of_ge hge hlt

/-- The set $A \subseteq B(\mathbb{R})$ is not $C$-cone-compact with respect to
$C = B(\mathbb{R})_+$. -/
theorem not_isConeCompact_exampleSet :
    ¬ ConeCompactness.IsConeCompact (nonnegCone : Set (lp (fun _ : ℝ ↦ ℝ) ∞)) exampleSet :=
  fun hA ↦ not_exists_finite_subcover_conic_unitBall
    (hA.elim_finite_subcover_image (fun _ _ ↦ Metric.isOpen_ball)
      exampleSet_subset_conic_unitBall_cover)

/-! ### Stationary and Sequential $C$-Cone-Compactness & Headline Separation Theorems -/

/-- Every sequence $(f_n)_{n \in \mathbb{N}}$ in $A$ admits a sequence $(g_n)_{n \in \mathbb{N}}$ in
$C = B(\mathbb{R})_+$ and an element $g \in A$ (specifically $g = \mathbf{-1}_{\bigcup_n X_{f_n}}$
and $g_n = f_n - g$) such that $f_n - g_n = g$ for all $n \in \mathbb{N}$; hence $A$ is stationarily
$C$-cone-compact. -/
theorem isStationaryConeCompact_exampleSet :
    ConeCompactness.IsStationaryConeCompact
      (nonnegCone : Set (lp (fun _ : ℝ ↦ ℝ) ∞)) exampleSet := by
  classical
  refine ConeCompactness.isStationaryConeCompact_iff.mpr fun f hf ↦ ?_
  let X : Set ℝ := ⋃ n : ℕ, supportSet (f n)
  have hX_count : X.Countable :=
    Set.countable_iUnion fun n ↦
      (card_set_eq_aleph0_iff.mp (card_supportSet_of_mem_exampleSet (hf n))).1
  have hX_inf : X.Infinite :=
    (card_set_eq_aleph0_iff.mp (card_supportSet_of_mem_exampleSet (hf 0))).2.mono
      (Set.subset_iUnion (fun n : ℕ ↦ supportSet (f n)) 0)
  have hX_card : #X = ℵ₀ := card_set_eq_aleph0_iff.mpr ⟨hX_count, hX_inf⟩
  let g : lp (fun _ : ℝ ↦ ℝ) ∞ := negIndicator X
  have hg_mem : g ∈ exampleSet := negIndicator_mem_exampleSet_iff.mpr hX_card
  refine ⟨fun n ↦ f n - g, fun n ↦ ?_, g, hg_mem, fun n ↦ sub_sub_cancel (f n) g⟩
  rw [SetLike.mem_coe, mem_nonnegCone_iff]
  intro x
  change 0 ≤ f n x - g x
  have hfn_eq : f n x = negIndicator (supportSet (f n)) x :=
    coeFn_congr (eq_negIndicator_supportSet_of_mem_exampleSet (hf n)) x
  rw [hfn_eq]
  by_cases hxn : x ∈ supportSet (f n)
  · have hxX : x ∈ X := Set.mem_iUnion.mpr ⟨n, hxn⟩
    change 0 ≤ negIndicator (supportSet (f n)) x - negIndicator X x
    rw [negIndicator_apply_of_mem hxn, negIndicator_apply_of_mem hxX, sub_self]
  · change 0 ≤ negIndicator (supportSet (f n)) x - negIndicator X x
    rw [negIndicator_apply_of_notMem hxn, zero_sub, negIndicator_apply]
    split_ifs <;> norm_num

/-- The set $A \subseteq B(\mathbb{R})$ is sequentially $C$-cone-compact with respect to
$C = B(\mathbb{R})_+$. -/
theorem isSeqConeCompact_exampleSet :
    ConeCompactness.IsSeqConeCompact
      (nonnegCone : Set (lp (fun _ : ℝ ↦ ℝ) ∞)) exampleSet :=
  isStationaryConeCompact_exampleSet.isSeqConeCompact

/-- Complete bundled separation theorem on $X = B(\mathbb{R}) = \ell^\infty(\mathbb{R},
\mathbb{R})$, the closed convex salient cone $C = B(\mathbb{R})_+$, and the subset $A =
\mathrm{exampleSet}$: $C$ is salient, $A$ is nonempty of cardinal $2^{\aleph_0}$ with pairwise
supremum distance $1$ (hence nonseparable), and $A$ is stationarily and sequentially
$C$-cone-compact yet not $C$-cone-compact. -/
theorem exampleSet_seqConeCompact_not_coneCompact :
    (nonnegCone : ConvexCone ℝ (lp (fun _ : ℝ ↦ ℝ) ∞)).Salient ∧
      exampleSet.Nonempty ∧
      #exampleSet = 2 ^ ℵ₀ ∧
      exampleSet.Pairwise (fun f g ↦ ‖f - g‖ = 1) ∧
      ¬ TopologicalSpace.IsSeparable exampleSet ∧
      ConeCompactness.IsStationaryConeCompact
        (nonnegCone : Set (lp (fun _ : ℝ ↦ ℝ) ∞)) exampleSet ∧
      ConeCompactness.IsSeqConeCompact
        (nonnegCone : Set (lp (fun _ : ℝ ↦ ℝ) ∞)) exampleSet ∧
      ¬ ConeCompactness.IsConeCompact
        (nonnegCone : Set (lp (fun _ : ℝ ↦ ℝ) ∞)) exampleSet :=
  ⟨salient_nonnegCone, exampleSet_nonempty, card_exampleSet,
    pairwise_norm_sub_eq_one_exampleSet, not_isSeparable_exampleSet,
    isStationaryConeCompact_exampleSet, isSeqConeCompact_exampleSet,
    not_isConeCompact_exampleSet⟩

/-- Existential separation theorem in real Banach spaces: there exist a nonseparable real Banach
space $X$, a closed convex salient proper cone $C \subseteq X$, and a nonempty nonseparable subset
$A \subseteq X$ such that $A$ is stationarily (hence sequentially) $C$-cone-compact, yet $A$ is not
$C$-cone-compact. -/
theorem exists_banach_seqConeCompact_not_coneCompact :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (C : ProperCone ℝ X) (A : Set X),
      ¬ TopologicalSpace.SeparableSpace X ∧
        (C : ConvexCone ℝ X).Salient ∧
        A.Nonempty ∧
        ¬ TopologicalSpace.IsSeparable A ∧
        ConeCompactness.IsStationaryConeCompact (C : Set X) A ∧
        ConeCompactness.IsSeqConeCompact (C : Set X) A ∧
        ¬ ConeCompactness.IsConeCompact (C : Set X) A :=
  ⟨lp (fun _ : ℝ ↦ ℝ) ∞, inferInstance, inferInstance, inferInstance, nonnegCone, exampleSet,
    not_separableSpace_lp_infty_real, salient_nonnegCone, exampleSet_nonempty,
    not_isSeparable_exampleSet, isStationaryConeCompact_exampleSet,
    isSeqConeCompact_exampleSet, not_isConeCompact_exampleSet⟩

end Papers.arxiv_2501_04728
