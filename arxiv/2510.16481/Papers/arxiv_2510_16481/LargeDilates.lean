module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhangi Saraf, Narmada Varadarajan,
   "Integer points in dilates of polytopes", arXiv:2510.16481, https://arxiv.org/abs/2510.16481v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16481.HadamardPolytope
public import PaperLib.Probability.Concentration.BoundedDifferences
public import TauCeti.Probability.Distributions.Uniform.Finite
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Large Dilates of the Hadamard Polytope

Formalization of the probabilistic lower bounds on integer lattice points `|d P_Had ∩ ℤ^n|`
(`n = 2^m`) for medium and large dilates (`main.tex`, lines 200–211
and 367–443):

1. **Discrete hypercubes $H_S[D]$**: coordinatewise nonzero integer cubes
   `discreteHypercubeIntSet` and `discreteHypercube`, pairwise disjointness across distinct
   coordinate supports `S`, exact cardinality `(2 * D) ^ S.card`, and finite-sum reduction to
   `hadamardIntCard`.
2. **Hoeffding inequality & union bound on $H_S[D]$**: uniform product law on
   `S → discreteHypercubeIntSet D`, zero mean of projected vertex inner products by odd symmetry,
   coordinatewise bounded differences `2 * D`, two-sided McDiarmid/Hoeffding concentration, union
   bound over all `2^m` vertices, and `card_hadamardIntPoints_ge_of_hoeffding`.
3. **Theorem 1, Case 3a (medium dilates)**: `thm1_case3a_medium_dilates` (base-2 logarithm) and
   `thm1_case3a_medium_dilates_log` (natural logarithm).
4. **Theorem 1, Case 3b repaired (large dilates)**: `thm1_case3b_repaired_large_dilates_tight`,
   `thm1_case3b_repaired_large_dilates`, and their natural-logarithm counterparts.
5. **Joint non-vacuity witnesses**: explicit concrete witnesses confirming joint satisfiability of
   the hypotheses for both medium and large dilate regimes.

## Main declarations

- `Papers.arxiv_2510_16481.discreteHypercubeIntSet`,
  `Papers.arxiv_2510_16481.discreteHypercube`,
  `Papers.arxiv_2510_16481.discreteHypercubeEquiv`,
  `Papers.arxiv_2510_16481.ncard_discreteHypercube`,
  `Papers.arxiv_2510_16481.pairwiseDisjoint_discreteHypercube`,
  `Papers.arxiv_2510_16481.card_hadamardIntPoints_ge_of_forall_discreteHypercube`
- `Papers.arxiv_2510_16481.hypercubeLinearForm`,
  `Papers.arxiv_2510_16481.integral_hypercubeLinearForm_eq_zero`,
  `Papers.arxiv_2510_16481.hasBoundedDifferences_hypercubeLinearForm`,
  `Papers.arxiv_2510_16481.measureReal_abs_hypercubeLinearForm_gt_le`,
  `Papers.arxiv_2510_16481.card_hadamardIntPoints_ge_of_hoeffding`
- `Papers.arxiv_2510_16481.thm1_case3a_medium_dilates`,
  `Papers.arxiv_2510_16481.thm1_case3a_medium_dilates_log`
- `Papers.arxiv_2510_16481.thm1_case3b_repaired_large_dilates_tight`,
  `Papers.arxiv_2510_16481.thm1_case3b_repaired_large_dilates`,
  `Papers.arxiv_2510_16481.thm1_case3b_repaired_large_dilates_tight_log`,
  `Papers.arxiv_2510_16481.thm1_case3b_repaired_large_dilates_log`

## Source correspondence

`main.tex`, Theorem 1 (lines 200–211) and proof
of Case 3, Case 3a, and Case 3b (lines 367–443).

## Formalization Notes

Two statement discrepancies in `main.tex` are accounted for here:
1. The projected polytope $P_0$ lies in $\mathbb{R}^{2^m - 1}$ (`PuncturedF2 m`), so the coordinate
   subset count is $\binom{2^m - 1}{c}$ rather than $\binom{2^m}{c}$ (`main.tex:386, 407–411`).
2. Hoeffding's inequality for independent coordinates in $[-D, D] \setminus \{0\}$ has variance
   proxy proportional to $c D^2$ rather than $c D$ (`main.tex:400, 404–406, 428–441`); using $D^2$
   gives the repaired Case 3b lower bound $(d^{2\varepsilon / (1 + 2\varepsilon)} / 4)^{2^m}$
   (and the weaker bound $(d^{\varepsilon} / 4)^{2^m}$).
-/

public section

namespace Papers.arxiv_2510_16481

open Set Finset MeasureTheory ProbabilityTheory
open scoped Pointwise InnerProductSpace

/-! ### 1. Discrete hypercubes `H_S[D]` -/

section DiscreteHypercubes

/-- Nonzero integer coordinates `[-D, D] \ {0}` used in each active coordinate of $H_S[D]$. -/
@[nolint defsWithUnderscore]
def discreteHypercubeIntSet (D : ℕ) : Finset ℤ := (Finset.Icc (-(D : ℤ)) (D : ℤ)).erase 0

/-- Definitional unfolding of `discreteHypercubeIntSet`. -/
theorem discreteHypercubeIntSet_def (D : ℕ) :
    discreteHypercubeIntSet D = (Finset.Icc (-(D : ℤ)) (D : ℤ)).erase 0 := by rfl

/-- Membership characterization for `discreteHypercubeIntSet`. -/
@[simp, grind =]
theorem mem_discreteHypercubeIntSet_iff {D : ℕ} {z : ℤ} :
    z ∈ discreteHypercubeIntSet D ↔ z ≠ 0 ∧ -(D : ℤ) ≤ z ∧ z ≤ (D : ℤ) := by
  simp [discreteHypercubeIntSet_def]

/-- Exact cardinality of `discreteHypercubeIntSet D`. -/
@[simp]
theorem card_discreteHypercubeIntSet (D : ℕ) : (discreteHypercubeIntSet D).card = 2 * D := by
  rw [discreteHypercubeIntSet_def, Finset.card_erase_of_mem (by simp [Finset.mem_Icc]),
    Int.card_Icc]; omega

/-- For `1 ≤ D`, `discreteHypercubeIntSet D` is nonempty (it contains `1`). -/
theorem discreteHypercubeIntSet_nonempty {D : ℕ} (hD : 1 ≤ D) :
    (discreteHypercubeIntSet D).Nonempty :=
  ⟨1, mem_discreteHypercubeIntSet_iff.mpr ⟨by norm_num, by omega, by omega⟩⟩

private lemma one_mem_discreteHypercubeIntSet {D : ℕ} (hD : 1 ≤ D) :
    (1 : ℤ) ∈ discreteHypercubeIntSet D :=
  mem_discreteHypercubeIntSet_iff.mpr ⟨by norm_num, by omega, by omega⟩

private lemma sum_discreteHypercubeIntSet_eq_zero (D : ℕ) :
    ∑ z ∈ discreteHypercubeIntSet D, z = 0 := by
  refine Finset.sum_involution (fun z _ ↦ -z) (fun _ _ ↦ add_neg_cancel _)
    ?_ ?_ (fun _ _ ↦ neg_neg _)
  · intro z hz _; have hz0 := (mem_discreteHypercubeIntSet_iff.mp hz).1; omega
  · intro z hz; obtain ⟨h0, h1, h2⟩ := mem_discreteHypercubeIntSet_iff.mp hz
    exact mem_discreteHypercubeIntSet_iff.mpr ⟨neg_ne_zero.mpr h0, by omega, by omega⟩

/-- Discrete hypercube $H_S[D] = ([-D, D] \setminus \{0\})^S \times \{0\}^{\text{compl } S}$ in
`EuclideanSpace ℝ (PuncturedF2 m)`. -/
@[nolint defsWithUnderscore]
def discreteHypercube (m : ℕ) (S : Finset (PuncturedF2 m)) (D : ℕ) :
    Set (EuclideanSpace ℝ (PuncturedF2 m)) :=
  {x | x ∈ intLattice (PuncturedF2 m) ∧
    (∀ a ∈ S, ∃ z ∈ discreteHypercubeIntSet D, x a = (z : ℝ)) ∧ (∀ a ∉ S, x a = 0)}

/-- Definitional unfolding of `discreteHypercube`. -/
theorem discreteHypercube_def (m : ℕ) (S : Finset (PuncturedF2 m)) (D : ℕ) :
    discreteHypercube m S D =
      {x : EuclideanSpace ℝ (PuncturedF2 m) | x ∈ intLattice (PuncturedF2 m) ∧
        (∀ a ∈ S, ∃ z ∈ discreteHypercubeIntSet D, x a = (z : ℝ)) ∧
        (∀ a ∉ S, x a = 0)} := by rfl

/-- Membership characterization for `discreteHypercube`. -/
@[simp, grind =]
theorem mem_discreteHypercube_iff {m : ℕ} {S : Finset (PuncturedF2 m)} {D : ℕ}
    {x : EuclideanSpace ℝ (PuncturedF2 m)} :
    x ∈ discreteHypercube m S D ↔ x ∈ intLattice (PuncturedF2 m) ∧
      (∀ a ∈ S, ∃ z ∈ discreteHypercubeIntSet D, x a = (z : ℝ)) ∧ (∀ a ∉ S, x a = 0) := by
  exact Iff.rfl

/-- Every point in `discreteHypercube m S D` lies in `intLattice (PuncturedF2 m)`. -/
theorem discreteHypercube_subset_intLattice (m : ℕ) (S : Finset (PuncturedF2 m)) (D : ℕ) :
    discreteHypercube m S D ⊆ intLattice (PuncturedF2 m) := fun _ hx ↦ hx.1

/-- Every point `x ∈ discreteHypercube m S D` has coordinate support equal to `S`. -/
theorem coordSupp_eq_of_mem_discreteHypercube {m : ℕ} {S : Finset (PuncturedF2 m)} {D : ℕ}
    {x : EuclideanSpace ℝ (PuncturedF2 m)} (hx : x ∈ discreteHypercube m S D) :
    coordSupp x = (S : Set (PuncturedF2 m)) := by
  ext a; rw [mem_coordSupp_iff, Finset.mem_coe]
  refine ⟨fun hxa ↦ by_contra fun ha ↦ hxa (hx.2.2 a ha), fun ha ↦ ?_⟩
  obtain ⟨z, hz, hxz⟩ := hx.2.1 a ha; rw [hxz]
  exact Int.cast_ne_zero.mpr (mem_discreteHypercubeIntSet_iff.mp hz).1

/-- Distinct coordinate subsets `S₁ ≠ S₂` yield disjoint discrete hypercubes. -/
theorem disjoint_discreteHypercube_of_ne {m D : ℕ} {S₁ S₂ : Finset (PuncturedF2 m)}
    (h : S₁ ≠ S₂) : Disjoint (discreteHypercube m S₁ D) (discreteHypercube m S₂ D) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  exact h (Finset.coe_injective ((coordSupp_eq_of_mem_discreteHypercube hx₁).symm.trans
    (coordSupp_eq_of_mem_discreteHypercube hx₂)))

/-- The family `S ↦ discreteHypercube m S D` is pairwise disjoint over `Finset (PuncturedF2 m)`. -/
theorem pairwiseDisjoint_discreteHypercube (m D : ℕ) :
    (Set.univ : Set (Finset (PuncturedF2 m))).PairwiseDisjoint (fun S ↦ discreteHypercube m S D) :=
  fun _ _ _ _ hne ↦ disjoint_discreteHypercube_of_ne hne

/-- Embedding of `ω : S → discreteHypercubeIntSet D` into `EuclideanSpace ℝ (PuncturedF2 m)`. -/
@[nolint defsWithUnderscore]
def hypercubeVec (m : ℕ) (S : Finset (PuncturedF2 m)) (D : ℕ)
    (ω : S → discreteHypercubeIntSet D) : EuclideanSpace ℝ (PuncturedF2 m) :=
  WithLp.toLp 2 (fun a ↦ if ha : a ∈ S then ((ω ⟨a, ha⟩ : ℤ) : ℝ) else 0)

/-- Coordinate evaluation of `hypercubeVec m S D ω`. -/
@[simp]
theorem hypercubeVec_apply (m : ℕ) (S : Finset (PuncturedF2 m)) (D : ℕ)
    (ω : S → discreteHypercubeIntSet D) (a : PuncturedF2 m) :
    hypercubeVec m S D ω a = if ha : a ∈ S then ((ω ⟨a, ha⟩ : ℤ) : ℝ) else 0 := by rfl

/-- Every `hypercubeVec m S D ω` belongs to `discreteHypercube m S D`. -/
theorem hypercubeVec_mem_discreteHypercube (m : ℕ) (S : Finset (PuncturedF2 m)) (D : ℕ)
    (ω : S → discreteHypercubeIntSet D) : hypercubeVec m S D ω ∈ discreteHypercube m S D := by
  refine mem_discreteHypercube_iff.mpr ⟨fun a ↦ ?_,
    fun a ha ↦ ⟨(ω ⟨a, ha⟩ : ℤ), (ω ⟨a, ha⟩).2, by simp [ha]⟩, fun a ha ↦ by simp [ha]⟩
  by_cases ha : a ∈ S
  · exact ⟨(ω ⟨a, ha⟩ : ℤ), by simp [ha]⟩
  · exact ⟨0, by simp [ha]⟩

/-- `hypercubeVec m S D` is injective on `S → discreteHypercubeIntSet D`. -/
theorem hypercubeVec_injective (m : ℕ) (S : Finset (PuncturedF2 m)) (D : ℕ) :
    Function.Injective (hypercubeVec m S D) := by
  intro ω₁ ω₂ hEq; funext i
  have hc := congrArg (fun x : EuclideanSpace ℝ (PuncturedF2 m) ↦ x i.1) hEq
  simp only [hypercubeVec_apply, i.2, ↓reduceDIte, Int.cast_inj] at hc; exact Subtype.ext hc

/-- Explicit bijection between `S → discreteHypercubeIntSet D` and `discreteHypercube m S D`. -/
@[nolint defsWithUnderscore]
noncomputable def discreteHypercubeEquiv (m : ℕ) (S : Finset (PuncturedF2 m)) (D : ℕ) :
    (S → discreteHypercubeIntSet D) ≃ discreteHypercube m S D where
  toFun ω := ⟨hypercubeVec m S D ω, hypercubeVec_mem_discreteHypercube m S D ω⟩
  invFun x := fun i ↦ ⟨Int.floor (x.1 i.1), by
    obtain ⟨z, hz, hxz⟩ := x.2.2.1 i.1 i.2; rwa [hxz, Int.floor_intCast]⟩
  left_inv ω := by funext i; exact Subtype.ext (by simp [i.2])
  right_inv x := Subtype.ext <| by
    ext a; by_cases ha : a ∈ S
    · obtain ⟨z, _, hxz⟩ := x.2.2.1 a ha; simp [ha, hxz]
    · simp [ha, x.2.2.2 a ha]

/-- Forward evaluation of `discreteHypercubeEquiv`. -/
@[simp]
theorem discreteHypercubeEquiv_apply (m : ℕ) (S : Finset (PuncturedF2 m)) (D : ℕ)
    (ω : S → discreteHypercubeIntSet D) :
    ((discreteHypercubeEquiv m S D ω : EuclideanSpace ℝ (PuncturedF2 m))) =
      hypercubeVec m S D ω := by rfl

/-- `discreteHypercube m S D` is finite for every `m`, `S`, and `D`. -/
theorem finite_discreteHypercube (m : ℕ) (S : Finset (PuncturedF2 m)) (D : ℕ) :
    (discreteHypercube m S D).Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv (S → discreteHypercubeIntSet D)
    (discreteHypercubeEquiv m S D))

/-- Exact cardinality `(discreteHypercube m S D).ncard = (2 * D) ^ S.card`. -/
theorem ncard_discreteHypercube (m : ℕ) (S : Finset (PuncturedF2 m)) (D : ℕ) :
    (discreteHypercube m S D).ncard = (2 * D) ^ S.card := by
  have hcard := Nat.card_congr (discreteHypercubeEquiv m S D)
  rw [Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hcard
  rw [← hcard, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, card_discreteHypercubeIntSet]

private lemma card_puncturedF2 (m : ℕ) : Fintype.card (PuncturedF2 m) = 2 ^ m - 1 := by
  classical
  have hcompl := Fintype.card_subtype_compl (fun a : Fin m → ZMod 2 ↦ a ≠ 0)
  have hzero : Fintype.card {a : Fin m → ZMod 2 // ¬(a ≠ 0)} = 1 := by
    rw [Fintype.card_congr (⟨fun _ ↦ (), fun _ ↦ ⟨0, not_not.mpr rfl⟩,
      fun ⟨a, ha⟩ ↦ Subtype.ext (not_not.mp ha).symm, fun _ ↦ rfl⟩ :
      {a : Fin m → ZMod 2 // ¬(a ≠ 0)} ≃ Unit), Fintype.card_unit]
  have htot : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by simp [ZMod.card]
  change Fintype.card {a : Fin m → ZMod 2 // a ≠ 0} = 2 ^ m - 1; omega

private lemma ncard_biUnion_finset_of_pairwiseDisjoint {α ι : Type*}
    {s : Finset ι} {f : ι → Set α} (hfin : ∀ i ∈ s, (f i).Finite)
    (hdisj : (s : Set ι).PairwiseDisjoint f) : (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hdisj_u : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]; intro i hi
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun hEq ↦ has (hEq ▸ hi))
    rw [show (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i by ext x; simp [Finset.mem_insert],
      Set.ncard_union_eq hdisj_u (hfin a (Finset.mem_insert_self a s))
        (s.finite_toSet.biUnion fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert has, ih (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))
      (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))]

/-- The sum of `|(discreteHypercube m S D) ∩ d P_0|` over all `S` of cardinality `c` is at most
`hadamardIntCard m d`. -/
theorem sum_ncard_discreteHypercube_inter_le_hadamardIntCard (m c D d : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (PuncturedF2 m)).powersetCard c,
        (discreteHypercube m S D ∩ ((d : ℝ) • hadamardProjPolytope m)).ncard ≤
      hadamardIntCard m d := by
  classical
  let ℱ := (Finset.univ : Finset (PuncturedF2 m)).powersetCard c
  have hsub : (⋃ S ∈ ℱ, discreteHypercube m S D ∩ ((d : ℝ) • hadamardProjPolytope m)) ⊆
      hadamardProjIntPoints m d := by
    intro x hx; simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨S, _, hxS, hxP⟩ := hx
    exact (mem_hadamardProjIntPoints_iff).mpr ⟨hxP, discreteHypercube_subset_intLattice m S D hxS⟩
  rw [← ncard_biUnion_finset_of_pairwiseDisjoint
    (fun S _ ↦ (finite_discreteHypercube m S D).inter_of_left _)
    (fun _ _ _ _ hne ↦
      (disjoint_discreteHypercube_of_ne hne).mono Set.inter_subset_left Set.inter_subset_left),
    hadamardIntCard_eq_proj]
  exact Set.ncard_le_ncard hsub (finite_hadamardProjIntPoints m d)

/-- Finite-sum lower bound on `hadamardIntCard m d` from per-`S` half-hypercube intersection
lower bounds. -/
theorem card_hadamardIntPoints_ge_of_forall_discreteHypercube {m c D d : ℕ}
    (h : ∀ S : Finset (PuncturedF2 m), S.card = c → ((2 * (D : ℝ)) ^ c) / 2 ≤
        ((discreteHypercube m S D ∩ ((d : ℝ) • hadamardProjPolytope m)).ncard : ℝ)) :
    (((2 ^ m - 1).choose c : ℝ) * (2 * (D : ℝ)) ^ c) / 2 ≤ (hadamardIntCard m d : ℝ) := by
  classical
  let ℱ := (Finset.univ : Finset (PuncturedF2 m)).powersetCard c
  have hcardℱ : ℱ.card = (2 ^ m - 1).choose c := by
    rw [Finset.card_powersetCard, Finset.card_univ, card_puncturedF2]
  have hsum_le := Finset.sum_le_sum fun S (hS : S ∈ ℱ) ↦ h S (Finset.mem_powersetCard.mp hS).2
  have hsum_rhs : (∑ S ∈ ℱ, ((discreteHypercube m S D ∩
      ((d : ℝ) • hadamardProjPolytope m)).ncard : ℝ)) ≤ (hadamardIntCard m d : ℝ) := by
    exact_mod_cast sum_ncard_discreteHypercube_inter_le_hadamardIntCard m c D d
  have hsum_lhs : (∑ _S ∈ ℱ, ((2 * (D : ℝ)) ^ c) / 2) =
      (((2 ^ m - 1).choose c : ℝ) * (2 * (D : ℝ)) ^ c) / 2 := by
    rw [Finset.sum_const, hcardℱ, nsmul_eq_mul]; ring
  linarith

end DiscreteHypercubes

/-! ### 2. Hoeffding inequality & union bound on `H_S[D]` -/

section HoeffdingOnHypercubes

/-- Linear functional `f_v (ω) = ∑ i : S, hadamardProjVertex m v i.1 * (ω i : ℝ)` on
`S → discreteHypercubeIntSet D`. -/
@[nolint defsWithUnderscore]
def hypercubeLinearForm (m : ℕ) (S : Finset (PuncturedF2 m)) (D : ℕ) (v : Fin m → ZMod 2)
    (ω : S → discreteHypercubeIntSet D) : ℝ :=
  ∑ i : S, hadamardProjVertex m v i.1 * ((ω i : ℤ) : ℝ)

/-- Definitional unfolding of `hypercubeLinearForm`. -/
theorem hypercubeLinearForm_def (m : ℕ) (S : Finset (PuncturedF2 m)) (D : ℕ) (v : Fin m → ZMod 2)
    (ω : S → discreteHypercubeIntSet D) :
    hypercubeLinearForm m S D v ω = ∑ i : S, hadamardProjVertex m v i.1 * ((ω i : ℤ) : ℝ) := by rfl

/-- `hypercubeLinearForm m S D v ω` equals `⟪hypercubeVec m S D ω, hadamardProjVertex m v⟫_ℝ`. -/
theorem hypercubeLinearForm_eq_inner (m : ℕ) (S : Finset (PuncturedF2 m)) (D : ℕ)
    (v : Fin m → ZMod 2) (ω : S → discreteHypercubeIntSet D) :
    hypercubeLinearForm m S D v ω = ⟪hypercubeVec m S D ω, hadamardProjVertex m v⟫_ℝ := by
  classical
  simp only [hypercubeLinearForm_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hsum : (∑ a : PuncturedF2 m, hadamardProjVertex m v a * hypercubeVec m S D ω a) =
      ∑ a ∈ S, hadamardProjVertex m v a * hypercubeVec m S D ω a := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]; intro a _ ha; simp [hypercubeVec_apply, ha]
  rw [hsum, ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [hypercubeVec_apply, i.2]

/-- `hypercubeLinearForm m S D v` is measurable on `S → discreteHypercubeIntSet D`. -/
theorem measurable_hypercubeLinearForm (m : ℕ) (S : Finset (PuncturedF2 m)) (D : ℕ)
    (v : Fin m → ZMod 2) : Measurable (hypercubeLinearForm m S D v) :=
  Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul
    ((measurable_of_finite (fun z : discreteHypercubeIntSet D ↦ ((z : ℤ) : ℝ))).comp
      (measurable_pi_apply i))

/-- For `1 ≤ D`, the expectation of `hypercubeLinearForm m S D v` under the uniform product
measure on `S → discreteHypercubeIntSet D` equals `0`. -/
theorem integral_hypercubeLinearForm_eq_zero {m D : ℕ} (hD : 1 ≤ D)
    (S : Finset (PuncturedF2 m)) (v : Fin m → ZMod 2) :
    ∫ ω, hypercubeLinearForm m S D v ω
      ∂Measure.pi (fun _ : S ↦ uniformOn (Set.univ : Set (discreteHypercubeIntSet D))) = 0 := by
  have hne : Nonempty (discreteHypercubeIntSet D) := ⟨⟨1, one_mem_discreteHypercubeIntSet hD⟩⟩
  let μ : S → Measure (discreteHypercubeIntSet D) :=
    fun _ ↦ uniformOn (Set.univ : Set (discreteHypercubeIntSet D))
  simp_rw [hypercubeLinearForm_def]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul, integral_comp_eval (μ := μ) (i := i)
      (f := fun z : discreteHypercubeIntSet D ↦ ((z : ℤ) : ℝ))
      (measurable_of_finite _).aestronglyMeasurable, TauCeti.Probability.integral_uniformOn_univ]
  have hcoe : (∑ z : discreteHypercubeIntSet D, ((z : ℤ) : ℝ)) =
      ((∑ z ∈ discreteHypercubeIntSet D, z : ℤ) : ℝ) := by
    rw [← Finset.sum_coe_sort (discreteHypercubeIntSet D)]; push_cast; rfl
  rw [hcoe, sum_discreteHypercubeIntSet_eq_zero, Int.cast_zero, smul_zero, mul_zero]

/-- `hypercubeLinearForm m S D v` has bounded differences with coordinate constants `2 * D`. -/
theorem hasBoundedDifferences_hypercubeLinearForm (m : ℕ) (S : Finset (PuncturedF2 m))
    (D : ℕ) (v : Fin m → ZMod 2) :
    HasBoundedDifferences (hypercubeLinearForm m S D v) (fun _ : S ↦ 2 * (D : ℝ)) := by
  classical
  rw [hasBoundedDifferences_iff]; intro i x x' hxx'
  simp only [hypercubeLinearForm_def]
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [← mul_sub, abs_mul, hadamardProjVertex_apply, abs_hadamardEntry, one_mul]
    have habs : ∀ z ∈ discreteHypercubeIntSet D, |(z : ℝ)| ≤ (D : ℝ) := fun z hz ↦ by
      obtain ⟨_, hlo, hhi⟩ := mem_discreteHypercubeIntSet_iff.mp hz
      exact abs_le.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    calc |((x i : ℤ) : ℝ) - ((x' i : ℤ) : ℝ)| ≤ |((x i : ℤ) : ℝ)| + |((x' i : ℤ) : ℝ)| :=
          abs_sub _ _
      _ ≤ (D : ℝ) + (D : ℝ) := add_le_add (habs _ (x i).2) (habs _ (x' i).2)
      _ = 2 * (D : ℝ) := by ring
  · intro j _ hji; rw [hxx' j hji, sub_self]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Exact Hoeffding inequality on `S → discreteHypercubeIntSet D` with variance proxy
`2 * S.card * D ^ 2`. -/
theorem measureReal_abs_hypercubeLinearForm_gt_le {m D : ℕ} (hD : 1 ≤ D)
    (S : Finset (PuncturedF2 m)) (v : Fin m → ZMod 2) (d : ℕ) :
    (Measure.pi (fun _ : S ↦ uniformOn (Set.univ : Set (discreteHypercubeIntSet D)))).real
        {ω | (d : ℝ) < |hypercubeLinearForm m S D v ω|} ≤
      2 * Real.exp (-(d : ℝ) ^ 2 / (2 * (S.card : ℝ) * (D : ℝ) ^ 2)) := by
  have hne : Nonempty (discreteHypercubeIntSet D) := ⟨⟨1, one_mem_discreteHypercubeIntSet hD⟩⟩
  let μ : S → Measure (discreteHypercubeIntSet D) :=
    fun _ ↦ uniformOn (Set.univ : Set (discreteHypercubeIntSet D))
  have hsub : {ω : S → discreteHypercubeIntSet D | (d : ℝ) < |hypercubeLinearForm m S D v ω|} ⊆
      {ω | (d : ℝ) ≤ |hypercubeLinearForm m S D v ω - ∫ y, hypercubeLinearForm m S D v y
        ∂Measure.pi μ|} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq] at hω ⊢
    rw [integral_hypercubeLinearForm_eq_zero hD S v, sub_zero]; exact hω.le
  refine ((measureReal_mono hsub).trans ((hasBoundedDifferences_hypercubeLinearForm m S D
    v).measureReal_abs_sub_integral_ge_le μ (measurable_hypercubeLinearForm m S D v)
    (Nat.cast_nonneg d))).trans_eq ?_
  congr 2; rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  by_cases hS : S.card = 0
  · simp [hS]
  · field_simp [Nat.cast_ne_zero.mpr hS, Nat.cast_ne_zero.mpr (by omega : D ≠ 0)]

/-- Union bound over all `2^m` vertices `v : Fin m → ZMod 2` for `hypercubeVec m S D ω` to exit
`(d : ℝ) • hadamardProjPolytope m`. -/
theorem measureReal_hypercubeVec_notMem_smul_hadamardProjPolytope_le {m D : ℕ} (hD : 1 ≤ D)
    (S : Finset (PuncturedF2 m)) (d : ℕ) :
    (Measure.pi (fun _ : S ↦ uniformOn (Set.univ : Set (discreteHypercubeIntSet D)))).real
        {ω | hypercubeVec m S D ω ∉ (d : ℝ) • hadamardProjPolytope m} ≤
      2 * (2 ^ m : ℝ) * Real.exp (-(d : ℝ) ^ 2 / (2 * (S.card : ℝ) * (D : ℝ) ^ 2)) := by
  have hne : Nonempty (discreteHypercubeIntSet D) := ⟨⟨1, one_mem_discreteHypercubeIntSet hD⟩⟩
  let μ : S → Measure (discreteHypercubeIntSet D) :=
    fun _ ↦ uniformOn (Set.univ : Set (discreteHypercubeIntSet D))
  have hsub : {ω : S → discreteHypercubeIntSet D |
      hypercubeVec m S D ω ∉ (d : ℝ) • hadamardProjPolytope m} ⊆
      ⋃ v : Fin m → ZMod 2, {ω | (d : ℝ) < |hypercubeLinearForm m S D v ω|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, mem_smul_hadamardProjPolytope_iff (Nat.cast_nonneg d), not_forall] at hω
    obtain ⟨v, hv⟩ := hω; rw [Set.mem_iUnion]; refine ⟨v, ?_⟩
    rw [Set.mem_ofPred_eq, hypercubeLinearForm_eq_inner]
    exact (show (d : ℝ) < -⟪hypercubeVec m S D ω, hadamardProjVertex m v⟫_ℝ by linarith).trans_le
      (neg_le_abs _)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m → ZMod 2)))
    fun v _ ↦ measureReal_abs_hypercubeLinearForm_gt_le hD S v d
  calc (Measure.pi μ).real {ω | hypercubeVec m S D ω ∉ (d : ℝ) • hadamardProjPolytope m}
      ≤ (Measure.pi μ).real (⋃ v, {ω | (d : ℝ) < |hypercubeLinearForm m S D v ω|}) :=
        measureReal_mono hsub
    _ ≤ ∑ _v : Fin m → ZMod 2,
          2 * Real.exp (-(d : ℝ) ^ 2 / (2 * (S.card : ℝ) * (D : ℝ) ^ 2)) :=
        (measureReal_iUnion_fintype_le _).trans hsum
    _ = 2 * (2 ^ m : ℝ) * Real.exp (-(d : ℝ) ^ 2 / (2 * (S.card : ℝ) * (D : ℝ) ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ]; simp [ZMod.card, nsmul_eq_mul]; ring

/-- Real probability mass of an event `E` under the uniform product measure on
`S → discreteHypercubeIntSet D` equals `E.ncard / (2 * D) ^ S.card`. -/
theorem measureReal_pi_uniformOn_discreteHypercube {m D : ℕ}
    (S : Finset (PuncturedF2 m)) (E : Set (S → discreteHypercubeIntSet D)) :
    (Measure.pi (fun _ : S ↦ uniformOn (Set.univ : Set (discreteHypercubeIntSet D)))).real E =
      (E.ncard : ℝ) / (2 * (D : ℝ)) ^ S.card := by
  classical
  rw [show Measure.pi (fun _ : S ↦ uniformOn (Set.univ : Set (discreteHypercubeIntSet D))) =
      uniformOn (Set.univ : Set (S → discreteHypercubeIntSet D)) by
        rw [← uniformOn_pi, Set.pi_univ]]
  let Efin : Finset (S → discreteHypercubeIntSet D) := E.toFinite.toFinset
  rw [show E = (Efin : Set (S → discreteHypercubeIntSet D)) by ext ω; simp [Efin],
    Finset.uniformOn_univ_real_finset, Set.ncard_coe_finset]
  congr 1; rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, card_discreteHypercubeIntSet]
  push_cast; rfl

/-- **Hoeffding lower bound on `hadamardIntCard m d`**: if `1 ≤ m`, `c ≤ 2 ^ m - 1`, `1 ≤ D`, and
the union-bound failure probability `2 * 2^m * exp (-d^2 / (2 * c * D^2))` is at most `1 / 2`, then
`((2 ^ m - 1).choose c * (2 * D) ^ c) / 2 ≤ hadamardIntCard m d`. -/
theorem card_hadamardIntPoints_ge_of_hoeffding {m c D d : ℕ} (hm : 1 ≤ m) (hc : c ≤ 2 ^ m - 1)
    (hD : 1 ≤ D)
    (hhoeff : 2 * (2 ^ m : ℝ) * Real.exp (-(d : ℝ) ^ 2 / (2 * (c : ℝ) * (D : ℝ) ^ 2)) ≤ 1 / 2) :
    (((2 ^ m - 1).choose c : ℝ) * (2 * (D : ℝ)) ^ c) / 2 ≤ (hadamardIntCard m d : ℝ) := by
  have hc_pos : c ≠ 0 := by
    intro h0; subst h0
    have h2 : (2 : ℝ) ≤ (2 ^ m : ℝ) := by
      exact_mod_cast (by norm_num : 2 = 2 ^ 1).trans_le (Nat.pow_le_pow_right (by norm_num) hm)
    simp only [Nat.cast_zero, mul_zero, zero_mul, div_zero, Real.exp_zero, mul_one] at hhoeff
    linarith
  have hc_le : c ≤ 2 ^ m - 1 := hc
  refine card_hadamardIntPoints_ge_of_forall_discreteHypercube fun S hS ↦ ?_
  have hne : Nonempty (discreteHypercubeIntSet D) := ⟨⟨1, one_mem_discreteHypercubeIntSet hD⟩⟩
  let μ : S → Measure (discreteHypercubeIntSet D) :=
    fun _ ↦ uniformOn (Set.univ : Set (discreteHypercubeIntSet D))
  let G : Set (S → discreteHypercubeIntSet D) :=
    {ω | hypercubeVec m S D ω ∈ (d : ℝ) • hadamardProjPolytope m}
  have hfail : (Measure.pi μ).real Gᶜ ≤ 1 / 2 :=
    (measureReal_hypercubeVec_notMem_smul_hadamardProjPolytope_le hD S d).trans (by
      simpa [hS] using hhoeff)
  have hcompl_eq : (Measure.pi μ).real Gᶜ = 1 - (Measure.pi μ).real G := by
    simpa using measureReal_compl (s := G) (MeasurableSet.of_discrete) (μ := Measure.pi μ)
  have hGprob : (1 / 2 : ℝ) ≤ (Measure.pi μ).real G := by linarith
  rw [measureReal_pi_uniformOn_discreteHypercube, hS] at hGprob
  have hG_ncard : ((2 * (D : ℝ)) ^ c) / 2 ≤ (G.ncard : ℝ) := by
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < (2 * (D : ℝ)) ^ c)).mp hGprob]
  have himg : hypercubeVec m S D '' G =
      discreteHypercube m S D ∩ ((d : ℝ) • hadamardProjPolytope m) := by
    ext x; constructor
    · rintro ⟨ω, hω, rfl⟩; exact ⟨hypercubeVec_mem_discreteHypercube m S D ω, hω⟩
    · rintro ⟨hxH, hxP⟩
      let ω := (discreteHypercubeEquiv m S D).symm ⟨x, hxH⟩
      have hvec : hypercubeVec m S D ω = x :=
        congrArg Subtype.val ((discreteHypercubeEquiv m S D).apply_symm_apply ⟨x, hxH⟩)
      exact ⟨ω, by simpa [G, hvec] using hxP, hvec⟩
  rwa [← Set.ncard_image_of_injective G (hypercubeVec_injective m S D), himg] at hG_ncard

end HoeffdingOnHypercubes

/-! ### 3. Theorem 1, Case 3a (medium dilates) -/

section Case3a

private lemma pow_div_le_choose_real :
    ∀ {k n : ℕ}, 1 ≤ k → k ≤ n → ((n : ℝ) / (k : ℝ)) ^ k ≤ (n.choose k : ℝ)
  | 0, _, hk, _ => by omega
  | 1, n, _, _ => by simp [Nat.choose_one_right]
  | k + 2, n + 1, _, hkn => by
    have ih := pow_div_le_choose_real (k := k + 1) (n := n) (by omega) (by omega)
    have hmul : ((n : ℝ) + 1) * (n.choose (k + 1) : ℝ) =
        ((n + 1).choose (k + 2) : ℝ) * ((k : ℝ) + 2) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n (k + 1)
    have hchoose_eq : ((n + 1).choose (k + 2) : ℝ) =
        (((n : ℝ) + 1) / ((k : ℝ) + 2)) * (n.choose (k + 1) : ℝ) := by
      field_simp [(by positivity : (0 : ℝ) < (k : ℝ) + 2).ne']; linarith
    have hratio : ((n : ℝ) + 1) / ((k : ℝ) + 2) ≤ (n : ℝ) / ((k : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hkn' : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_succ_le_succ hkn
      nlinarith
    have hpow := pow_le_pow_left₀ (by positivity) hratio (k + 1)
    push_cast at ih ⊢; rw [hchoose_eq, pow_succ']
    exact mul_le_mul_of_nonneg_left (hpow.trans ih) (by positivity)

/-- Every dilate `1 ≤ d` contains at least all `2^m` Hadamard columns, so
`2 ^ m ≤ hadamardIntCard m d`. -/
theorem two_pow_le_hadamardIntCard (m d : ℕ) (hd : 1 ≤ d) : 2 ^ m ≤ hadamardIntCard m d := by
  classical
  let V : Finset (EuclideanSpace ℝ (Fin m → ZMod 2)) := Finset.univ.image (hadamardCol m)
  have hV_sub : (V : Set (EuclideanSpace ℝ (Fin m → ZMod 2))) ⊆ hadamardIntPoints m 1 := by
    rintro v hv; simp only [V, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at hv
    obtain ⟨c, rfl⟩ := hv
    refine (mem_hadamardIntPoints_iff).mpr ⟨by simpa using hadamardCol_mem_hadamardPolytope m c,
      fun a ↦ ?_⟩
    rcases hadamardEntry_eq_one_or_neg_one a c with h | h
    · exact ⟨1, by rw [hadamardCol_apply, h]; norm_num⟩
    · exact ⟨-1, by rw [hadamardCol_apply, h]; norm_num⟩
  calc 2 ^ m = (V : Set (EuclideanSpace ℝ (Fin m → ZMod 2))).ncard := by
        rw [Set.ncard_coe_finset, Finset.card_image_of_injective _
          (linearIndependent_hadamardCol m).injective, Finset.card_univ]; simp [ZMod.card]
    _ ≤ hadamardIntCard m 1 := Set.ncard_le_ncard hV_sub (finite_hadamardIntPoints m 1)
    _ ≤ hadamardIntCard m d := hadamardIntCard_mono m hd

/-- Concrete bound at `m = 1, d = 1`: `hadamardPolytope 1` contains at least `3` integer points. -/
theorem three_le_hadamardIntCard_one : 3 ≤ hadamardIntCard 1 1 := by
  classical
  let h0 := hadamardCol 1 0; let h1 := hadamardCol 1 1
  let e0 : EuclideanSpace ℝ (Fin 1 → ZMod 2) := EuclideanSpace.single 0 1
  have h01 : h0 ≠ h1 := fun hEq ↦ by
    have hc := congrFun ((linearIndependent_hadamardCol 1).injective hEq) 0; simp at hc
  have hne : (fun _ : Fin 1 ↦ (1 : ZMod 2)) ≠ 0 := fun h ↦ by
    have h0' := congrFun h 0; simp at h0'
  have he0_ne0 : e0 ≠ h0 := fun hEq ↦ by
    have hc := congrArg (fun u : EuclideanSpace ℝ (Fin 1 → ZMod 2) ↦ u (fun _ ↦ 1)) hEq
    simp [e0, h0, hne] at hc
  have he0_ne1 : e0 ≠ h1 := fun hEq ↦ by
    have hc := congrArg (fun u : EuclideanSpace ℝ (Fin 1 → ZMod 2) ↦ u (fun _ ↦ 1)) hEq
    simp [e0, h1, hne, show dotProduct (fun _ : Fin 1 ↦ (1 : ZMod 2)) (1 : Fin 1 → ZMod 2) = 1 by
      simp [dotProduct]] at hc
  let S : Finset (EuclideanSpace ℝ (Fin 1 → ZMod 2)) := {e0, h0, h1}
  have hS_sub : (S : Set (EuclideanSpace ℝ (Fin 1 → ZMod 2))) ⊆ hadamardIntPoints 1 1 := by
    intro v hv; simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact single_zero_mem_hadamardIntPoints 1
    · refine (mem_hadamardIntPoints_iff).mpr ⟨?_, fun _ ↦ ⟨1, by simp [h0]⟩⟩
      simpa only [Nat.cast_one, one_smul] using hadamardCol_mem_hadamardPolytope 1 0
    · refine (mem_hadamardIntPoints_iff).mpr ⟨?_, fun a ↦ ?_⟩
      · simpa only [Nat.cast_one, one_smul] using hadamardCol_mem_hadamardPolytope 1 1
      · rcases hadamardEntry_eq_one_or_neg_one a 1 with h | h
        · exact ⟨1, by rw [hadamardCol_apply, h]; norm_num⟩
        · exact ⟨-1, by rw [hadamardCol_apply, h]; norm_num⟩
  calc 3 = (S : Set (EuclideanSpace ℝ (Fin 1 → ZMod 2))).ncard := by
        rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [he0_ne0, he0_ne1]),
          Finset.card_insert_of_notMem (by simp [h01]), Finset.card_singleton]
    _ ≤ hadamardIntCard 1 1 := Set.ncard_le_ncard hS_sub (finite_hadamardIntPoints 1 1)

private lemma logb_two_pow (m : ℕ) : Real.logb 2 (2 ^ m : ℝ) = (m : ℝ) := by
  rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]

private lemma four_mul_two_pow_le_exp_two_mul {m : ℕ} (hm : 2 ≤ m) :
    4 * (2 ^ m : ℝ) ≤ Real.exp (2 * (m : ℝ)) := by
  have hexp2m : (2 : ℝ) ^ (2 * m) ≤ Real.exp (2 * (m : ℝ)) :=
    (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _).trans_eq
      (by rw [← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, mul_one, mul_comm])
  have h4 : (4 : ℝ) ≤ (2 ^ m : ℝ) := by
    exact_mod_cast (by norm_num : 4 = 2 ^ 2).trans_le (Nat.pow_le_pow_right (by norm_num) hm)
  calc 4 * (2 ^ m : ℝ) ≤ (2 ^ m : ℝ) * (2 ^ m : ℝ) := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = (2 : ℝ) ^ (2 * m) := by rw [← pow_add, two_mul]
    _ ≤ Real.exp (2 * (m : ℝ)) := hexp2m

private lemma four_mul_two_pow_le_exp_two_mul_log {m : ℕ} (hm : 2 ≤ m) :
    4 * (2 ^ m : ℝ) ≤ Real.exp (2 * Real.log (2 ^ m)) := by
  rw [show 2 * Real.log (2 ^ m) = Real.log ((2 : ℝ) ^ (2 * m)) by
    rw [Real.log_pow, Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
  have h4 : (4 : ℝ) ≤ (2 ^ m : ℝ) := by
    exact_mod_cast (by norm_num : 4 = 2 ^ 2).trans_le (Nat.pow_le_pow_right (by norm_num) hm)
  calc 4 * (2 ^ m : ℝ) ≤ (2 ^ m : ℝ) * (2 ^ m : ℝ) := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = (2 : ℝ) ^ (2 * m) := by rw [← pow_add, two_mul]

private lemma hoeffding_exp_le_half {m c D d : ℕ} {L : ℝ}
    (hLexp : 4 * (2 ^ m : ℝ) ≤ Real.exp (2 * L))
    (h2L : 2 * L ≤ (d : ℝ) ^ 2 / (2 * (c : ℝ) * (D : ℝ) ^ 2)) :
    2 * (2 ^ m : ℝ) * Real.exp (-(d : ℝ) ^ 2 / (2 * (c : ℝ) * (D : ℝ) ^ 2)) ≤ 1 / 2 := by
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hexp : Real.exp (-(d : ℝ) ^ 2 / (2 * (c : ℝ) * (D : ℝ) ^ 2)) ≤ (4 * (2 ^ m : ℝ))⁻¹ :=
    (Real.exp_le_exp.mpr (by
      have hneg : -(d : ℝ) ^ 2 / (2 * (c : ℝ) * (D : ℝ) ^ 2) =
          -((d : ℝ) ^ 2 / (2 * (c : ℝ) * (D : ℝ) ^ 2)) := by ring
      linarith)).trans ((Real.exp_neg (2 * L)).symm ▸ inv_anti₀ (by positivity) hLexp)
  calc 2 * (2 ^ m : ℝ) * Real.exp (-(d : ℝ) ^ 2 / (2 * (c : ℝ) * (D : ℝ) ^ 2))
      ≤ 2 * (2 ^ m : ℝ) * (4 * (2 ^ m : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 1 / 2 := by field_simp [hpos.ne']; norm_num

private lemma case3a_core {m d : ℕ} {ε L : ℝ} (hm : 5 ≤ m) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hL1 : 1 ≤ L) (hLexp : 4 * (2 ^ m : ℝ) ≤ Real.exp (2 * L))
    (hc_low : m + 1 ≤ 2 * Nat.floor ((d : ℝ) ^ 2 / (4 * L)))
    (hhigh : (d : ℝ) ≤ ((2 ^ m : ℝ) * L) ^ (1 / 2 - ε)) :
    (2 ^ m : ℝ) ^ (ε * (d : ℝ) ^ 2 / (2 * L)) ≤ (hadamardIntCard m d : ℝ) := by
  set n : ℕ := 2 ^ m; set c : ℕ := Nat.floor ((d : ℝ) ^ 2 / (4 * L))
  have hn_cast : (n : ℝ) = (2 ^ m : ℝ) := by simp [n]
  have hn32 : 32 ≤ n := (by norm_num : 32 = 2 ^ 5).trans_le (Nat.pow_le_pow_right (by norm_num) hm)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hc3 : 3 ≤ c := by omega
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hL_pos : 0 < L := by linarith
  have hc_le_div : (c : ℝ) ≤ (d : ℝ) ^ 2 / (4 * L) := Nat.floor_le (by positivity)
  have hd_sq_le : (d : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 - 2 * ε) * L := by
    have hpow2 := Real.rpow_le_rpow (Nat.cast_nonneg d) (by rwa [hn_cast] :
      (d : ℝ) ≤ ((n : ℝ) * L) ^ (1 / 2 - ε)) (by norm_num : (0 : ℝ) ≤ 2)
    rw [Real.rpow_two, ← Real.rpow_mul (by positivity), show (1 / 2 - ε) * 2 = 1 - 2 * ε by ring,
      Real.mul_rpow (by positivity) (by positivity)] at hpow2
    exact hpow2.trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hL1
      (by linarith : 1 - 2 * ε ≤ 1)).trans_eq (Real.rpow_one L)) (by positivity))
  have hc_le_n : (c : ℝ) ≤ (n : ℝ) ^ (1 - 2 * ε) / 4 :=
    hc_le_div.trans ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith))
  have hc_lt_n : c ≤ n - 1 := by
    have hcn4 := hc_le_n.trans (div_le_div_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hn1
      (by linarith : 1 - 2 * ε ≤ 1)).trans_eq (Real.rpow_one (n : ℝ))) (by norm_num))
    have hc_le_sub : (c : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      linarith [show (32 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn32]
    exact_mod_cast hc_le_sub
  have h2L : 2 * L ≤ (d : ℝ) ^ 2 / (2 * (c : ℝ) * (1 : ℕ) ^ 2) := by
    rw [Nat.cast_one, one_pow, mul_one, le_div_iff₀ (by positivity)]
    have hc_mul := (le_div_iff₀ (by positivity)).mp hc_le_div; nlinarith
  have hcard : (((n - 1).choose c : ℝ) * (2 * (1 : ℝ)) ^ c) / 2 ≤ (hadamardIntCard m d : ℝ) := by
    simpa [n] using card_hadamardIntPoints_ge_of_hoeffding (m := m) (c := c) (D := 1) (d := d)
      (by omega) hc_lt_n (by omega) (hoeffding_exp_le_half hLexp h2L)
  have hchoose := pow_div_le_choose_real (by omega : 1 ≤ c) hc_lt_n
  have h31 : (31 / 4 : ℝ) * (n : ℝ) ^ (2 * ε) ≤ 2 * (((n - 1 : ℕ) : ℝ) / (c : ℝ)) := by
    have hn31 : (31 / 32 : ℝ) * (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      linarith [show (32 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn32]
    rw [← mul_div_assoc, le_div_iff₀ hc_pos]
    calc (31 / 4 : ℝ) * (n : ℝ) ^ (2 * ε) * (c : ℝ)
        ≤ (31 / 4 : ℝ) * (n : ℝ) ^ (2 * ε) * ((n : ℝ) ^ (1 - 2 * ε) / 4) :=
          mul_le_mul_of_nonneg_left hc_le_n (by positivity)
      _ = (31 / 16 : ℝ) * (n : ℝ) := by
          rw [show (31 / 4 : ℝ) * (n : ℝ) ^ (2 * ε) * ((n : ℝ) ^ (1 - 2 * ε) / 4) =
            (31 / 16 : ℝ) * ((n : ℝ) ^ (2 * ε) * (n : ℝ) ^ (1 - 2 * ε)) by ring,
            ← Real.rpow_add hn_pos, show 2 * ε + (1 - 2 * ε) = 1 by ring, Real.rpow_one]
      _ ≤ 2 * ((n - 1 : ℕ) : ℝ) := by linarith
  have h31_pow : (n : ℝ) ≤ (31 / 4 : ℝ) ^ c / 2 := by
    have h2m : (n : ℝ) = (2 : ℝ) ^ (m + 1) / 2 := by rw [hn_cast, pow_succ]; ring
    have h2_le := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hc_low).trans
      ((by rw [pow_mul]; norm_num : (2 : ℝ) ^ (2 * c) = (4 : ℝ) ^ c) ▸
        pow_le_pow_left₀ (by norm_num) (by norm_num : (4 : ℝ) ≤ 31 / 4) c)
    linarith
  have hexp_le : ε * (d : ℝ) ^ 2 / (2 * L) ≤ 2 * ε * (c : ℝ) + 1 := by
    have hmul := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one ((d : ℝ) ^ 2 / (4 * L)))
      (by linarith : 0 < 2 * ε)
    have hrew : ε * (d : ℝ) ^ 2 / (2 * L) = 2 * ε * ((d : ℝ) ^ 2 / (4 * L)) := by ring
    linarith
  calc (2 ^ m : ℝ) ^ (ε * (d : ℝ) ^ 2 / (2 * L))
      = (n : ℝ) ^ (ε * (d : ℝ) ^ 2 / (2 * L)) := by rw [hn_cast]
    _ ≤ (n : ℝ) ^ (2 * ε * (c : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
    _ = (n : ℝ) * ((n : ℝ) ^ (2 * ε)) ^ c := by
        rw [Real.rpow_add hn_pos, Real.rpow_one, mul_comm,
          ← Real.rpow_natCast ((n : ℝ) ^ (2 * ε)) c, ← Real.rpow_mul hn_pos.le]
    _ ≤ ((31 / 4 : ℝ) ^ c / 2) * ((n : ℝ) ^ (2 * ε)) ^ c :=
        mul_le_mul_of_nonneg_right h31_pow (by positivity)
    _ = ((31 / 4 : ℝ) * (n : ℝ) ^ (2 * ε)) ^ c / 2 := by rw [mul_pow]; ring
    _ ≤ (2 * (((n - 1 : ℕ) : ℝ) / (c : ℝ))) ^ c / 2 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h31 c) (by norm_num)
    _ = ((((n - 1 : ℕ) : ℝ) / (c : ℝ)) ^ c * (2 * (1 : ℝ)) ^ c) / 2 := by rw [mul_pow]; ring
    _ ≤ (((n - 1).choose c : ℝ) * (2 * (1 : ℝ)) ^ c) / 2 := by gcongr
    _ ≤ (hadamardIntCard m d : ℝ) := hcard

private lemma case3a_vacuous_small {m d : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (hpow : (2 ^ m : ℝ) * (m : ℝ) ≤ (m : ℝ) ^ (3 : ℕ)) (hlow : (m : ℝ) ^ (3 / 2 : ℝ) ≤ (d : ℝ))
    (hhigh : (d : ℝ) ≤ ((2 ^ m : ℝ) * (m : ℝ)) ^ (1 / 2 - ε))
    (hprod : 1 < (2 ^ m : ℝ) * (m : ℝ)) : False := by
  have hlt := Real.rpow_lt_rpow_of_exponent_lt hprod (by linarith : 1 / 2 - ε < 1 / 2)
  have hle : ((2 ^ m : ℝ) * (m : ℝ)) ^ (1 / 2 : ℝ) ≤ (m : ℝ) ^ (3 / 2 : ℝ) := by
    rw [show (m : ℝ) ^ (3 / 2 : ℝ) = ((m : ℝ) ^ (3 : ℕ)) ^ (1 / 2 : ℝ) by
      rw [← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg m)]; norm_num]
    exact Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  linarith

/-- **Theorem 1, Case 3a** (`main.tex:207, 414-423`, base-2 logarithm): for all `1 ≤ m`,
`0 < ε < 1 / 2`, and `d : ℕ` with `(logb 2 (2^m)) ^ (3/2) ≤ d ≤ (2^m * logb 2 (2^m)) ^ (1/2 - ε)`,
`hadamardIntCard m d ≥ (2 ^ m) ^ (ε * d ^ 2 / (2 * logb 2 (2 ^ m)))`. -/
theorem thm1_case3a_medium_dilates {m d : ℕ} {ε : ℝ} (hm : 1 ≤ m) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hlow : (Real.logb 2 (2 ^ m)) ^ (3 / 2 : ℝ) ≤ (d : ℝ))
    (hhigh : (d : ℝ) ≤ ((2 ^ m : ℝ) * Real.logb 2 (2 ^ m)) ^ (1 / 2 - ε)) :
    (2 ^ m : ℝ) ^ (ε * (d : ℝ) ^ 2 / (2 * Real.logb 2 (2 ^ m))) ≤ (hadamardIntCard m d : ℝ) := by
  rw [logb_two_pow m] at hlow hhigh ⊢
  rcases Nat.lt_or_ge m 5 with hm5 | hm5
  · rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl | rfl
    · have hd1 : 1 ≤ d := by exact_mod_cast (by simpa using hlow : (1 : ℝ) ≤ (d : ℝ))
      have hd_lt2 : (d : ℝ) < 2 := by
        have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
          (by linarith : 1 / 2 - ε < 1 / 2)
        have hsq : (2 : ℝ) ^ (1 / 2 : ℝ) < 2 := by
          rw [← Real.sqrt_eq_rpow]; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
        linarith [show (d : ℝ) ≤ (2 : ℝ) ^ (1 / 2 - ε) by simpa using hhigh]
      have hlt2 : d < 2 := by exact_mod_cast hd_lt2
      have hd_eq1 : d = 1 := by omega
      subst hd_eq1
      have hcard3 : (3 : ℝ) ≤ (hadamardIntCard 1 1 : ℝ) := by
        exact_mod_cast three_le_hadamardIntCard_one
      rw [pow_one]
      have hexp := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num; linarith : ε * ((1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℕ) : ℝ)) ≤ 1)).trans_eq
        (Real.rpow_one 2)
      linarith
    · exact (case3a_vacuous_small hε0 (by norm_num) hlow hhigh (by norm_num)).elim
    · exact (case3a_vacuous_small hε0 (by norm_num) hlow hhigh (by norm_num)).elim
    · exact (case3a_vacuous_small hε0 (by norm_num) hlow hhigh (by norm_num)).elim
  · refine case3a_core hm5 hε0 hε1 (by exact_mod_cast (by omega : 1 ≤ m))
      (four_mul_two_pow_le_exp_two_mul (by omega)) ?_ hhigh
    have hd_sq : (m : ℝ) ^ 3 ≤ (d : ℝ) ^ 2 := by
      have hsq := Real.rpow_le_rpow (by positivity) hlow (by norm_num : (0 : ℝ) ≤ 2)
      rw [← Real.rpow_mul (by positivity), show (3 / 2 : ℝ) * 2 = 3 by norm_num, Real.rpow_two]
        at hsq
      simpa [Real.rpow_natCast] using hsq
    have hm_le_div : (m : ℝ) ^ 2 / 4 ≤ (d : ℝ) ^ 2 / (4 * (m : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    have hm5r : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
    have hm_le_floor : m ≤ Nat.floor ((d : ℝ) ^ 2 / (4 * (m : ℝ))) :=
      Nat.le_floor ((by nlinarith : (m : ℝ) ≤ (m : ℝ) ^ 2 / 4).trans hm_le_div)
    omega

private lemma case3a_log_small_m_aux {m d d_lo d_hi : ℕ} {ε L L_lo L_hi : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hL_lo : L_lo < L) (hL_hi : L < L_hi) (hL1 : 1 ≤ L_lo)
    (hd_lo_pos : 1 ≤ d_lo) (hd_lo_sq : ((d_lo - 1 : ℕ) : ℝ) ^ 2 < L_lo ^ 3)
    (hd_hi_sq : (2 ^ m : ℝ) * L_hi < (d_hi + 1 : ℝ) ^ 2)
    (hbase_hi : (2 ^ m : ℝ) * L_hi ≤ 2 * (d_lo : ℝ) ^ 2)
    (hexp_hi : (d_hi : ℝ) ^ 2 ≤ 4 * (m : ℝ) * L_lo)
    (hlow : L ^ (3 / 2 : ℝ) ≤ (d : ℝ)) (hhigh : (d : ℝ) ≤ ((2 ^ m : ℝ) * L) ^ (1 / 2 - ε)) :
    (2 ^ m : ℝ) ^ (ε * (d : ℝ) ^ 2 / (2 * L)) ≤ (hadamardIntCard m d : ℝ) := by
  have hL_pos : 0 < L := by linarith
  have hd_lo_le : d_lo ≤ d := by
    have hsq := Real.rpow_le_rpow (by positivity) hlow (by norm_num : (0 : ℝ) ≤ 2)
    rw [← Real.rpow_mul (by positivity), show (3 / 2 : ℝ) * 2 = (3 : ℕ) by norm_num, Real.rpow_two,
      Real.rpow_natCast] at hsq
    have hL3 := pow_lt_pow_left₀ hL_lo (by linarith) (by norm_num : 3 ≠ 0)
    have hnat : d_lo - 1 < d := by exact_mod_cast (by nlinarith : ((d_lo - 1 : ℕ) : ℝ) < (d : ℝ))
    omega
  have hd_hi_ge : d ≤ d_hi := by
    have hprod_ge1 : 1 ≤ (2 ^ m : ℝ) * L := by
      have h2m1 : (1 : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast Nat.one_le_pow m 2 (by norm_num)
      nlinarith
    have hsq := Real.rpow_le_rpow (Nat.cast_nonneg d) (hhigh.trans
      (Real.rpow_le_rpow_of_exponent_le hprod_ge1 (by linarith : 1 / 2 - ε ≤ 1 / 2)))
      (by norm_num : (0 : ℝ) ≤ 2)
    rw [← Real.rpow_mul (by positivity), Real.rpow_two, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      Real.rpow_one] at hsq
    have h2m_mul := mul_lt_mul_of_pos_left hL_hi (by positivity : (0 : ℝ) < (2 ^ m : ℝ))
    have hnat : d < d_hi + 1 := by exact_mod_cast (by nlinarith : (d : ℝ) < (d_hi + 1 : ℝ))
    omega
  have hd1 : 1 ≤ d := hd_lo_pos.trans hd_lo_le
  have hdsq_le : (d : ℝ) ^ 2 ≤ ((2 ^ m : ℝ) * L) ^ (1 - 2 * ε) := by
    have hsq := Real.rpow_le_rpow (Nat.cast_nonneg d) hhigh (by norm_num : (0 : ℝ) ≤ 2)
    rwa [Real.rpow_two, ← Real.rpow_mul (by positivity),
      show (1 / 2 - ε) * 2 = 1 - 2 * ε by ring] at hsq
  have hpow2e : (2 ^ m : ℝ) ^ (2 * ε) ≤ (2 ^ m : ℝ) * L / (d : ℝ) ^ 2 := by
    refine (Real.rpow_le_rpow (by positivity) (le_mul_of_one_le_right (by positivity)
      (hL1.trans hL_lo.le)) (by linarith : 0 ≤ 2 * ε)).trans ?_
    rw [le_div_iff₀ (pow_pos (by exact_mod_cast hd1 : (0 : ℝ) < d) 2)]
    calc ((2 ^ m : ℝ) * L) ^ (2 * ε) * (d : ℝ) ^ 2
        ≤ ((2 ^ m : ℝ) * L) ^ (2 * ε) * ((2 ^ m : ℝ) * L) ^ (1 - 2 * ε) :=
          mul_le_mul_of_nonneg_left hdsq_le (by positivity)
      _ = (2 ^ m : ℝ) * L := by rw [← Real.rpow_add (by positivity)]; simp
  have hd_lo_sq' : (d_lo : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hd_lo_le 2
  have hd_hi_sq' : (d : ℝ) ^ 2 ≤ (d_hi : ℝ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hd_hi_ge 2
  have hbase : (2 ^ m : ℝ) * L / (d : ℝ) ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by exact_mod_cast Nat.pow_pos (by omega : 0 < d) (n := 2))]; nlinarith
  have hexp : (d : ℝ) ^ 2 / (4 * L) ≤ (m : ℝ) := by rw [div_le_iff₀ (by positivity)]; nlinarith
  calc (2 ^ m : ℝ) ^ (ε * (d : ℝ) ^ 2 / (2 * L))
      = ((2 ^ m : ℝ) ^ (2 * ε)) ^ ((d : ℝ) ^ 2 / (4 * L)) := by
          rw [← Real.rpow_mul (by positivity)]; congr 1; ring
    _ ≤ ((2 ^ m : ℝ) * L / (d : ℝ) ^ 2) ^ ((d : ℝ) ^ 2 / (4 * L)) :=
        Real.rpow_le_rpow (by positivity) hpow2e (by positivity)
    _ ≤ (2 : ℝ) ^ ((d : ℝ) ^ 2 / (4 * L)) :=
        Real.rpow_le_rpow (by positivity) hbase (by positivity)
    _ ≤ (2 : ℝ) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = (2 ^ m : ℝ) := Real.rpow_natCast 2 m
    _ ≤ (hadamardIntCard m d : ℝ) := by exact_mod_cast two_pow_le_hadamardIntCard m d hd1

/-- **Theorem 1, Case 3a** (`main.tex:207, 414-423`, natural logarithm): for all `1 ≤ m`,
`0 < ε < 1 / 2`, and `d : ℕ` with `(log (2^m)) ^ (3/2) ≤ d ≤ (2^m * log (2^m)) ^ (1/2 - ε)`,
`hadamardIntCard m d ≥ (2 ^ m) ^ (ε * d ^ 2 / (2 * log (2 ^ m)))`. -/
theorem thm1_case3a_medium_dilates_log {m d : ℕ} {ε : ℝ} (hm : 1 ≤ m) (hε0 : 0 < ε)
    (hε1 : ε < 1 / 2) (hlow : (Real.log (2 ^ m)) ^ (3 / 2 : ℝ) ≤ (d : ℝ))
    (hhigh : (d : ℝ) ≤ ((2 ^ m : ℝ) * Real.log (2 ^ m)) ^ (1 / 2 - ε)) :
    (2 ^ m : ℝ) ^ (ε * (d : ℝ) ^ 2 / (2 * Real.log (2 ^ m))) ≤ (hadamardIntCard m d : ℝ) := by
  set L : ℝ := Real.log (2 ^ m)
  have hlog2_lo : (0.6931 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6932 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hL_eq : L = (m : ℝ) * Real.log 2 := by simp [L, Real.log_pow]
  rcases Nat.lt_or_ge m 5 with hm5 | hm5
  · rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl | rfl
    · have hL_pos : 0 < L := by rw [hL_eq]; simp only [Nat.cast_one, one_mul]; positivity
      have hd1 : 1 ≤ d := by
        by_contra h0; have hd0r : (d : ℝ) = 0 := by exact_mod_cast (by omega : d = 0)
        linarith [Real.rpow_pos_of_pos hL_pos (3 / 2 : ℝ)]
      have hL_hi : L < 0.6932 := by simpa [hL_eq] using hlog2_hi
      have hd_lt2 : (d : ℝ) < 2 := by
        have h2L : (1 : ℝ) ≤ 2 * L := by rw [hL_eq]; simp only [Nat.cast_one, one_mul]; linarith
        have h1 := Real.rpow_le_rpow_of_exponent_le h2L (by linarith : 1 / 2 - ε ≤ 1 / 2)
        have h2 : ((2 : ℝ) * L) ^ (1 / 2 : ℝ) < 2 := by
          rw [← Real.sqrt_eq_rpow]; exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
        linarith
      have hlt2 : d < 2 := by exact_mod_cast hd_lt2
      have hd_eq1 : d = 1 := by omega
      subst hd_eq1
      have hexp_le : ε * ((1 : ℕ) : ℝ) ^ 2 / (2 * L) ≤ 1 := by
        rw [div_le_one (by linarith)]
        have h1 : (1 : ℝ) < 2 * L := by rw [hL_eq]; simp only [Nat.cast_one, one_mul]; linarith
        norm_num; linarith
      rw [pow_one]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le).trans
        (by rw [Real.rpow_one]; exact_mod_cast two_pow_le_hadamardIntCard 1 1 (by omega))
    · exact case3a_log_small_m_aux (d_lo := 2) (d_hi := 2) (L_lo := 1.3862) (L_hi := 1.3864)
        hε0 hε1 (by rw [hL_eq]; push_cast; linarith) (by rw [hL_eq]; push_cast; linarith)
        (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlow hhigh
    · exact case3a_log_small_m_aux (d_lo := 3) (d_hi := 4) (L_lo := 2.0793) (L_hi := 2.0796)
        hε0 hε1 (by rw [hL_eq]; push_cast; linarith) (by rw [hL_eq]; push_cast; linarith)
        (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlow hhigh
    · exact case3a_log_small_m_aux (d_lo := 5) (d_hi := 6) (L_lo := 2.7724) (L_hi := 2.7728)
        hε0 hε1 (by rw [hL_eq]; push_cast; linarith) (by rw [hL_eq]; push_cast; linarith)
        (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlow hhigh
  · have hm_cast : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
    have hL1 : 1 ≤ L := by rw [hL_eq]; nlinarith
    refine case3a_core hm5 hε0 hε1 hL1 (four_mul_two_pow_le_exp_two_mul_log (by omega)) ?_ hhigh
    have hL_pos : 0 < L := by linarith
    have hd_sq : L ^ 3 ≤ (d : ℝ) ^ 2 := by
      have hsq := Real.rpow_le_rpow (by positivity) hlow (by norm_num : (0 : ℝ) ≤ 2)
      rw [← Real.rpow_mul (by positivity), show (3 / 2 : ℝ) * 2 = 3 by norm_num, Real.rpow_two]
        at hsq
      simpa [Real.rpow_natCast] using hsq
    have hL2_le_div : L ^ 2 / 4 ≤ (d : ℝ) ^ 2 / (4 * L) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    have hfloor_ge : ∀ k : ℕ, (k : ℝ) ≤ L ^ 2 / 4 → k ≤ Nat.floor ((d : ℝ) ^ 2 / (4 * L)) :=
      fun k hk ↦ Nat.le_floor (hk.trans hL2_le_div)
    rcases lt_or_ge m 7 with hm7 | hm7
    · rcases (by omega : m = 5 ∨ m = 6) with rfl | rfl
      · have hL5 : (3.4655 : ℝ) ≤ L := by rw [hL_eq]; push_cast; linarith
        have hc3 := hfloor_ge 3 (by nlinarith); omega
      · have hL6 : (4.1586 : ℝ) ≤ L := by rw [hL_eq]; push_cast; linarith
        have hc4 := hfloor_ge 4 (by nlinarith); omega
    · have hm7r : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm7
      have hL_ge : (0.6931 : ℝ) * (m : ℝ) ≤ L := by rw [hL_eq]; nlinarith
      have hbound : ((m : ℝ) + 3) / 2 ≤ (d : ℝ) ^ 2 / (4 * L) :=
        (by nlinarith : ((m : ℝ) + 3) / 2 ≤ L ^ 2 / 4).trans hL2_le_div
      have hnat_lt : m + 1 < 2 * Nat.floor ((d : ℝ) ^ 2 / (4 * L)) := by
        exact_mod_cast (by linarith [Nat.lt_floor_add_one ((d : ℝ) ^ 2 / (4 * L))] :
          (m : ℝ) + 1 < 2 * (Nat.floor ((d : ℝ) ^ 2 / (4 * L)) : ℝ))
      omega

end Case3a

/-! ### 4. Theorem 1, Case 3b repaired (large dilates) -/

section Case3b

private lemma nat_le_two_pow : ∀ m : ℕ, m ≤ 2 ^ m
  | 0 => by norm_num
  | m + 1 => by
    have ih := nat_le_two_pow m; have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    rw [pow_succ']; omega

private lemma nat_le_two_pow_sub_two : ∀ {m : ℕ}, 3 ≤ m → m ≤ 2 ^ m - 2
  | 0, hm => by omega | 1, hm => by omega | 2, hm => by omega | 3, _ => by norm_num
  | m + 4, _ => by
    have ih := nat_le_two_pow_sub_two (m := m + 3) (by omega)
    have h8 : 8 ≤ 2 ^ (m + 3) :=
      (by norm_num : 8 = 2 ^ 3).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [pow_succ']; omega

private lemma case3b_core {m d : ℕ} {ε L : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hLpos : 0 < L) (hLm : L ≤ (m : ℝ)) (hLexp : 3 ≤ m → 4 * (2 ^ m : ℝ) ≤ Real.exp (2 * L))
    (hlow : ((2 ^ m : ℝ) * L) ^ (1 / 2 + ε) ≤ (d : ℝ)) (hhigh : (d : ℝ) < (2 ^ m : ℝ) * L) :
    ((d : ℝ) ^ (2 * ε / (1 + 2 * ε)) / 4) ^ (2 ^ m) ≤ (hadamardIntCard m d : ℝ) := by
  set α : ℝ := 2 * ε / (1 + 2 * ε)
  have hα_pos : 0 < α := div_pos (by linarith) (by linarith)
  have hα_lt : α < 1 / 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  by_cases hle : (d : ℝ) ^ α / 4 ≤ 1
  · exact ((pow_le_pow_left₀ (by positivity) hle (2 ^ m)).trans_eq (one_pow _)).trans
      (by exact_mod_cast one_le_hadamardIntCard m d)
  · have hgt : 1 < (d : ℝ) ^ α / 4 := lt_of_not_ge hle
    have hd_gt16 : 16 < d := by
      by_contra hle16; have hd16 : d ≤ 16 := by omega
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · simp only [Nat.cast_zero, Real.zero_rpow hα_pos.ne', zero_div] at hgt; linarith
      · have h4 : (d : ℝ) ^ α ≤ 4 :=
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd_pos) hα_lt.le).trans
            ((Real.rpow_le_rpow (by positivity) (by exact_mod_cast hd16 : (d : ℝ) ≤ 16)
              (by norm_num)).trans_eq (by norm_num))
        linarith
    have hm3 : 3 ≤ m := by
      by_contra hm_lt
      have hdm_nat : d < 2 ^ m * m := by
        exact_mod_cast hhigh.trans_le (mul_le_mul_of_nonneg_left hLm (by positivity))
      have hpow_le : 2 ^ m * m ≤ 8 := by
        rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> norm_num
      omega
    set n : ℕ := 2 ^ m; set c : ℕ := 2 ^ m - 1; set D : ℕ := Nat.floor ((d : ℝ) ^ α / 2)
    have hn_cast : (n : ℝ) = (2 ^ m : ℝ) := by simp [n]
    have hn8 : 8 ≤ n := (by norm_num : 8 = 2 ^ 3).trans_le (Nat.pow_le_pow_right (by norm_num) hm3)
    have hD_ge1 : 1 ≤ D := by have hD2 : 2 ≤ D := Nat.le_floor (by linarith); omega
    have hD_le : (D : ℝ) ≤ (d : ℝ) ^ α / 2 := Nat.floor_le (by positivity)
    have hD_lt : (d : ℝ) ^ α / 2 < 2 * (D : ℝ) := by
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge1
      linarith [Nat.lt_floor_add_one ((d : ℝ) ^ α / 2)]
    have hnL_le : (n : ℝ) * L ≤ (d : ℝ) ^ (2 / (1 + 2 * ε)) := by
      have hpow := Real.rpow_le_rpow (by positivity) (by rwa [hn_cast] :
        ((n : ℝ) * L) ^ (1 / 2 + ε) ≤ (d : ℝ)) (by positivity : 0 ≤ 2 / (1 + 2 * ε))
      rw [← Real.rpow_mul (by positivity), show (1 / 2 + ε) * (2 / (1 + 2 * ε)) = 1 by
        field_simp [show (1 + 2 * ε) ≠ 0 by linarith], Real.rpow_one] at hpow
      exact hpow
    have h2L : 2 * L ≤ (d : ℝ) ^ 2 / (2 * (c : ℝ) * (D : ℝ) ^ 2) := by
      have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
      rw [le_div_iff₀ (by positivity)]
      have hDsq : (D : ℝ) ^ 2 ≤ (d : ℝ) ^ (2 * α) / 4 := by
        have hsq := pow_le_pow_left₀ (by positivity) hD_le 2
        rw [div_pow, ← Real.rpow_natCast ((d : ℝ) ^ α) 2, ← Real.rpow_mul (by positivity)] at hsq
        simpa [mul_comm, show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq
      have hc_le_n : (c : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le (2 ^ m) 1
      have hd_mul : (d : ℝ) ^ (2 / (1 + 2 * ε)) * (d : ℝ) ^ (2 * α) = (d : ℝ) ^ 2 := by
        rw [← Real.rpow_add (by positivity), show 2 / (1 + 2 * ε) + 2 * α = 2 by
          simp only [α]; field_simp [show (1 + 2 * ε) ≠ 0 by linarith], Real.rpow_two]
      calc 2 * L * (2 * (c : ℝ) * (D : ℝ) ^ 2)
          ≤ 2 * L * (2 * (n : ℝ) * ((d : ℝ) ^ (2 * α) / 4)) := by gcongr
        _ = ((n : ℝ) * L) * (d : ℝ) ^ (2 * α) := by ring
        _ ≤ (d : ℝ) ^ (2 / (1 + 2 * ε)) * (d : ℝ) ^ (2 * α) :=
            mul_le_mul_of_nonneg_right hnL_le (by positivity)
        _ = (d : ℝ) ^ 2 := hd_mul
    have hcard := card_hadamardIntPoints_ge_of_hoeffding (d := d) (by omega : 1 ≤ m) le_rfl hD_ge1
      (hoeffding_exp_le_half (hLexp hm3) h2L)
    simp only [Nat.choose_self, Nat.cast_one, one_mul] at hcard
    have hd_lt_n2 : (d : ℝ) < (n : ℝ) ^ 2 := by
      have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast nat_le_two_pow m
      calc (d : ℝ) < (n : ℝ) * L := by rwa [hn_cast]
        _ ≤ (n : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_left hLm (by positivity)
        _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hm_le_n (by positivity)
        _ = (n : ℝ) ^ 2 := (sq (n : ℝ)).symm
    have hbase_le : ((d : ℝ) ^ α / 4) ≤ (2 : ℝ) ^ (n - 2) := by
      have hdα_le : (d : ℝ) ^ α / 4 ≤ (n : ℝ) := by
        calc (d : ℝ) ^ α / 4 ≤ (d : ℝ) ^ (1 / 2 : ℝ) / 4 := div_le_div_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ d)) hα_lt.le)
              (by norm_num)
          _ ≤ ((n : ℝ) ^ 2) ^ (1 / 2 : ℝ) / 4 := div_le_div_of_nonneg_right
              (Real.rpow_le_rpow (by positivity) hd_lt_n2.le (by norm_num)) (by norm_num)
          _ = (n : ℝ) / 4 := by
              rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (n : ℝ) := by linarith
      exact hdα_le.trans
        (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (nat_le_two_pow_sub_two hm3))
    have hc_eq : ((2 : ℝ) ^ (n - 2)) * ((d : ℝ) ^ α / 4) ^ (n - 1) ≤
        (2 * (D : ℝ)) ^ (n - 1) / 2 := by
      have hpow_D := pow_le_pow_left₀ (by positivity)
        (by linarith : 2 * ((d : ℝ) ^ α / 4) ≤ 2 * (D : ℝ)) (n - 1)
      have h2_pow : (2 : ℝ) ^ (n - 2) = (2 : ℝ) ^ (n - 1) / 2 := by
        rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]; ring
      calc ((2 : ℝ) ^ (n - 2)) * ((d : ℝ) ^ α / 4) ^ (n - 1)
          = (2 * ((d : ℝ) ^ α / 4)) ^ (n - 1) / 2 := by rw [h2_pow, mul_pow]; ring
        _ ≤ (2 * (D : ℝ)) ^ (n - 1) / 2 := div_le_div_of_nonneg_right hpow_D (by norm_num)
    have htarget : ((d : ℝ) ^ α / 4) ^ n ≤ (2 * (D : ℝ)) ^ (n - 1) / 2 := by
      conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
      exact (mul_le_mul_of_nonneg_right hbase_le (by positivity)).trans hc_eq
    exact htarget.trans (by simpa [c, n] using hcard)

private lemma rpow_eps_div_four_le (m d : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ((d : ℝ) ^ ε / 4) ^ (2 ^ m) ≤ ((d : ℝ) ^ (2 * ε / (1 + 2 * ε)) / 4) ^ (2 ^ m) := by
  refine pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ?_ (by norm_num)) (2 ^ m)
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hα_pos : 0 < 2 * ε / (1 + 2 * ε) := div_pos (by linarith) (by linarith)
    simp [Real.zero_rpow hε0.ne', Real.zero_rpow hα_pos.ne']
  · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd_pos)
      ((le_div_iff₀ (by linarith)).mpr (by nlinarith))

/-- **Theorem 1, Case 3b repaired (tight exponent)** (`main.tex:208, 425-441`, base-2 logarithm):
for all `m, d : ℕ` and `0 < ε < 1 / 2` with
`((2 ^ m : ℝ) * logb 2 (2 ^ m)) ^ (1 / 2 + ε) ≤ d < (2 ^ m : ℝ) * logb 2 (2 ^ m)`,
`((d : ℝ) ^ (2 * ε / (1 + 2 * ε)) / 4) ^ (2 ^ m) ≤ hadamardIntCard m d`. -/
theorem thm1_case3b_repaired_large_dilates_tight {m d : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1 / 2) (hlow : ((2 ^ m : ℝ) * Real.logb 2 (2 ^ m)) ^ (1 / 2 + ε) ≤ (d : ℝ))
    (hhigh : (d : ℝ) < (2 ^ m : ℝ) * Real.logb 2 (2 ^ m)) :
    ((d : ℝ) ^ (2 * ε / (1 + 2 * ε)) / 4) ^ (2 ^ m) ≤ (hadamardIntCard m d : ℝ) := by
  rw [logb_two_pow m] at hlow hhigh
  have hm_pos : 0 < m := by
    by_contra hm0; have h0 : m = 0 := by omega
    subst h0; simp at hhigh; linarith [Nat.cast_nonneg (α := ℝ) d]
  exact case3b_core hε0 hε1 (by positivity) le_rfl
    (fun hm3 ↦ four_mul_two_pow_le_exp_two_mul (by omega)) hlow hhigh

/-- **Theorem 1, Case 3b repaired** (`main.tex:208, 425-441`, base-2 logarithm): for all `m, d : ℕ`
and `0 < ε < 1 / 2` with
`((2 ^ m : ℝ) * logb 2 (2 ^ m)) ^ (1 / 2 + ε) ≤ d < (2 ^ m : ℝ) * logb 2 (2 ^ m)`,
`((d : ℝ) ^ ε / 4) ^ (2 ^ m) ≤ hadamardIntCard m d`. -/
theorem thm1_case3b_repaired_large_dilates {m d : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hlow : ((2 ^ m : ℝ) * Real.logb 2 (2 ^ m)) ^ (1 / 2 + ε) ≤ (d : ℝ))
    (hhigh : (d : ℝ) < (2 ^ m : ℝ) * Real.logb 2 (2 ^ m)) :
    ((d : ℝ) ^ ε / 4) ^ (2 ^ m) ≤ (hadamardIntCard m d : ℝ) :=
  (rpow_eps_div_four_le m d hε0 hε1).trans
    (thm1_case3b_repaired_large_dilates_tight hε0 hε1 hlow hhigh)

/-- **Theorem 1, Case 3b repaired (tight exponent, natural logarithm)** (`main.tex:208, 425-441`):
for all `m, d : ℕ` and `0 < ε < 1 / 2` with
`((2 ^ m : ℝ) * log (2 ^ m)) ^ (1 / 2 + ε) ≤ d < (2 ^ m : ℝ) * log (2 ^ m)`,
`((d : ℝ) ^ (2 * ε / (1 + 2 * ε)) / 4) ^ (2 ^ m) ≤ hadamardIntCard m d`. -/
theorem thm1_case3b_repaired_large_dilates_tight_log {m d : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1 / 2) (hlow : ((2 ^ m : ℝ) * Real.log (2 ^ m)) ^ (1 / 2 + ε) ≤ (d : ℝ))
    (hhigh : (d : ℝ) < (2 ^ m : ℝ) * Real.log (2 ^ m)) :
    ((d : ℝ) ^ (2 * ε / (1 + 2 * ε)) / 4) ^ (2 ^ m) ≤ (hadamardIntCard m d : ℝ) := by
  have hm_pos : 0 < m := by
    by_contra hm0; have h0 : m = 0 := by omega
    subst h0; simp at hhigh; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 ≤ 1 := (lt_trans Real.log_two_lt_d9 (by norm_num)).le
  exact case3b_core hε0 hε1
    (by rw [Real.log_pow]; exact mul_pos (by positivity) hlog2_pos)
    (by rw [Real.log_pow]; exact mul_le_of_le_one_right (by positivity) hlog2_lt1)
    (fun hm3 ↦ four_mul_two_pow_le_exp_two_mul_log (by omega)) hlow hhigh

/-- **Theorem 1, Case 3b repaired (natural logarithm)** (`main.tex:208, 425-441`): for all
`m, d : ℕ` and `0 < ε < 1 / 2` with
`((2 ^ m : ℝ) * log (2 ^ m)) ^ (1 / 2 + ε) ≤ d < (2 ^ m : ℝ) * log (2 ^ m)`,
`((d : ℝ) ^ ε / 4) ^ (2 ^ m) ≤ hadamardIntCard m d`. -/
theorem thm1_case3b_repaired_large_dilates_log {m d : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hlow : ((2 ^ m : ℝ) * Real.log (2 ^ m)) ^ (1 / 2 + ε) ≤ (d : ℝ))
    (hhigh : (d : ℝ) < (2 ^ m : ℝ) * Real.log (2 ^ m)) :
    ((d : ℝ) ^ ε / 4) ^ (2 ^ m) ≤ (hadamardIntCard m d : ℝ) :=
  (rpow_eps_div_four_le m d hε0 hε1).trans
    (thm1_case3b_repaired_large_dilates_tight_log hε0 hε1 hlow hhigh)

end Case3b

/-! ### 5. Joint non-vacuity witnesses -/

section NonVacuityWitnesses

private lemma rpow_three_fifths_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 3 ≤ b ^ 5) :
    a ^ (3 / 5 : ℝ) ≤ b := by
  by_contra hlt
  have h5 := pow_lt_pow_left₀ (lt_of_not_ge hlt) hb (by norm_num : 5 ≠ 0)
  rw [← Real.rpow_natCast (a ^ (3 / 5 : ℝ)) 5, ← Real.rpow_mul ha,
    show (3 / 5 : ℝ) * (5 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast] at h5
  linarith

private lemma le_rpow_two_fifths {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 5 ≤ b ^ 2) :
    a ≤ b ^ (2 / 5 : ℝ) := by
  by_contra hlt
  have h5 := pow_lt_pow_left₀ (lt_of_not_ge hlt) (by positivity) (by norm_num : 5 ≠ 0)
  rw [← Real.rpow_natCast (b ^ (2 / 5 : ℝ)) 5, ← Real.rpow_mul hb,
    show (2 / 5 : ℝ) * (5 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at h5
  linarith

/-- Concrete joint non-vacuity witness for `thm1_case3a_medium_dilates` at `m = 10, d = 32,
ε = 1 / 10`. -/
theorem case3a_witness_hypotheses :
    1 ≤ (10 : ℕ) ∧ (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) < 1 / 2 ∧
      (Real.logb 2 (2 ^ 10)) ^ (3 / 2 : ℝ) ≤ (32 : ℝ) ∧
      (32 : ℝ) ≤ ((2 ^ 10 : ℝ) * Real.logb 2 (2 ^ 10)) ^ (1 / 2 - (1 / 10 : ℝ)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [logb_two_pow 10]
    have h2 : ((10 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ (32 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast ((10 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 10) (3 / 2 : ℝ)]
  · rw [logb_two_pow 10, show (1 / 2 - (1 / 10 : ℝ)) = 2 / 5 by norm_num]
    exact le_rpow_two_fifths (by norm_num) (by norm_num)

/-- Explicit medium-dilate lower bound instantiated at `m = 10, d = 32, ε = 1 / 10`. -/
theorem case3a_witness_bound :
    (2 ^ 10 : ℝ) ^ ((1 / 10 : ℝ) * (32 : ℝ) ^ 2 / (2 * Real.logb 2 (2 ^ 10))) ≤
      (hadamardIntCard 10 32 : ℝ) := by
  obtain ⟨hm, hε0, hε1, hlow, hhigh⟩ := case3a_witness_hypotheses
  exact thm1_case3a_medium_dilates hm hε0 hε1 hlow hhigh

/-- Concrete joint non-vacuity witness for `thm1_case3b_repaired_large_dilates` at `m = 5, d = 50,
ε = 1 / 10`. -/
theorem case3b_witness_hypotheses :
    (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) < 1 / 2 ∧
      ((2 ^ 5 : ℝ) * Real.logb 2 (2 ^ 5)) ^ (1 / 2 + (1 / 10 : ℝ)) ≤ (50 : ℝ) ∧
      (50 : ℝ) < (2 ^ 5 : ℝ) * Real.logb 2 (2 ^ 5) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [logb_two_pow 5, show (1 / 2 + (1 / 10 : ℝ)) = 3 / 5 by norm_num]
    exact rpow_three_fifths_le (by norm_num) (by norm_num) (by norm_num)
  · rw [logb_two_pow 5]; norm_num

/-- Explicit large-dilate lower bound instantiated at `m = 5, d = 50, ε = 1 / 10`. -/
theorem case3b_witness_bound :
    ((50 : ℝ) ^ (1 / 10 : ℝ) / 4) ^ (2 ^ 5) ≤ (hadamardIntCard 5 50 : ℝ) := by
  obtain ⟨hε0, hε1, hlow, hhigh⟩ := case3b_witness_hypotheses
  exact thm1_case3b_repaired_large_dilates hε0 hε1 hlow hhigh

/-- Nontrivial large-dilate witness at `m = 18, d = 2000000, ε = 1 / 10` where `(d ^ ε / 4) > 1`,
showing the Case 3b base exceeds `1`. -/
theorem case3b_nontrivial_witness :
    (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) < 1 / 2 ∧
      ((2 ^ 18 : ℝ) * Real.logb 2 (2 ^ 18)) ^ (1 / 2 + (1 / 10 : ℝ)) ≤ (2000000 : ℝ) ∧
      (2000000 : ℝ) < (2 ^ 18 : ℝ) * Real.logb 2 (2 ^ 18) ∧
      (1 : ℝ) < (2000000 : ℝ) ^ (1 / 10 : ℝ) / 4 ∧
      ((2000000 : ℝ) ^ (1 / 10 : ℝ) / 4) ^ (2 ^ 18) ≤ (hadamardIntCard 18 2000000 : ℝ) := by
  have hlow : ((2 ^ 18 : ℝ) * Real.logb 2 (2 ^ 18)) ^ (1 / 2 + (1 / 10 : ℝ)) ≤ (2000000 : ℝ) := by
    rw [logb_two_pow 18, show (1 / 2 + (1 / 10 : ℝ)) = 3 / 5 by norm_num]
    exact rpow_three_fifths_le (by norm_num) (by norm_num) (by norm_num)
  have hhigh : (2000000 : ℝ) < (2 ^ 18 : ℝ) * Real.logb 2 (2 ^ 18) := by
    rw [logb_two_pow 18]; norm_num
  have hbase : (1 : ℝ) < (2000000 : ℝ) ^ (1 / 10 : ℝ) / 4 := by
    have h4 : (4 : ℝ) < (2000000 : ℝ) ^ (1 / 10 : ℝ) := by
      by_contra hle
      have h10 := pow_le_pow_left₀ (by positivity) (le_of_not_gt hle) 10
      rw [← Real.rpow_natCast ((2000000 : ℝ) ^ (1 / 10 : ℝ)) 10, ← Real.rpow_mul (by norm_num),
        show (1 / 10 : ℝ) * (10 : ℕ) = 1 by norm_num, Real.rpow_one] at h10
      norm_num at h10
    linarith
  exact ⟨by norm_num, by norm_num, hlow, hhigh, hbase,
    thm1_case3b_repaired_large_dilates (by norm_num) (by norm_num) hlow hhigh⟩

end NonVacuityWitnesses

end Papers.arxiv_2510_16481
