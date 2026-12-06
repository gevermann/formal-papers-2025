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

public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Papers.arxiv_2510_16481.HadamardPolytope
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality
import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import Mathlib.Algebra.Field.ZMod

/-!
# Integer Point Characterization and Enumeration for the Hadamard Polytope

Formalization of Proposition 1, its converse bijection with nonempty affine
subspaces of $\mathbb{F}_2^m$, and Corollary 1 from `arXiv:2510.16481`
(`main.tex`, lines 188–308):

1. **Dot-product orthogonal complement**: `dotOrthogonal` specializing `Submodule.euclideanDual`
   over $\mathbb{F}_2^m$, with double-orthogonal involution, dimension formula, and cardinality
   $2^{m - \dim U}$.
2. **Coordinate algebra of integer points**: coordinates of $v \in P_{\mathrm{Had}} \cap
   \mathbb{Z}^n$ lie in $\{-1, 0, 1\}$, satisfy $v(0) = 1$, and obey $v(a + b) = v(a)v(b)$ on
   $\mathrm{supp}(v)$, making $\mathrm{supp}(v)$ a linear subspace `coordSuppSubmodule`.
3. **Proposition 1 (`prop1_integer_points_characterization`)**: every integer point $v \in
   P_{\mathrm{Had}} \cap \mathbb{Z}^n$ has $T(v) = \mathrm{supp}(v)^\perp + b$ for some $b \in
   \mathbb{F}_2^m$ and equals the uniform average of the vertices indexed by $T(v)$.
4. **Converse & bijection (`hadamardIntAffineSubspaceEquiv`)**: uniform vertex averages over
   nonempty affine subspaces (`affineSubspacePoint`) and linear subspaces (`linearSubspacePoint`,
   injective for downstream reuse) yield a canonical bijection between integer points of
   $P_{\mathrm{Had}}$ and nonempty affine subspaces of $\mathbb{F}_2^m$.
5. **Corollary 1 (`cor1_hadamardIntCard_bounds`, `cor1_hadamardIntCard_isTheta`)**: exact
   Gaussian $q$-binomial enumeration $|P_{\mathrm{Had}} \cap \mathbb{Z}^n| = \sum_{k=0}^m
   2^{m-k}\binom{m}{k}_2$, explicit universal two-sided bounds for all $m \in \mathbb{N}$ in both
   `Real.logb 2` and `Real.log` forms, asymptotic $\log |P_{\mathrm{Had}} \cap \mathbb{Z}^n| =
   \Theta((\log n)^2)$, and concrete evaluations at $m = 1$ and $m = 2$.

## Main declarations

- `Papers.arxiv_2510_16481.dotOrthogonal`, `Papers.arxiv_2510_16481.dotOrthogonal_def`,
  `Papers.arxiv_2510_16481.coe_dotOrthogonal`, `Papers.arxiv_2510_16481.mem_dotOrthogonal_iff`,
  `Papers.arxiv_2510_16481.dotOrthogonal_dotOrthogonal`,
  `Papers.arxiv_2510_16481.finrank_dotOrthogonal`,
  `Papers.arxiv_2510_16481.natCard_dotOrthogonal`,
  `Papers.arxiv_2510_16481.card_dotOrthogonal`
- `Papers.arxiv_2510_16481.hadamardInt_coord_mem_neg_one_zero_one`,
  `Papers.arxiv_2510_16481.hadamardInt_coord_zero`,
  `Papers.arxiv_2510_16481.hadamardInt_coord_add_eq_mul`
- `Papers.arxiv_2510_16481.coordSuppSubmodule`,
  `Papers.arxiv_2510_16481.coe_coordSuppSubmodule`,
  `Papers.arxiv_2510_16481.mem_coordSuppSubmodule_iff`
- `Papers.arxiv_2510_16481.prop1_coordSupp_isSubmodule`,
  `Papers.arxiv_2510_16481.prop1_integer_points_characterization`
- `Papers.arxiv_2510_16481.affineSubspacePoint`,
  `Papers.arxiv_2510_16481.affineSubspacePoint_def`,
  `Papers.arxiv_2510_16481.affineSubspacePoint_mem_hadamardIntPoints`,
  `Papers.arxiv_2510_16481.vertexCoeff_affineSubspacePoint`,
  `Papers.arxiv_2510_16481.vertexSupp_affineSubspacePoint`,
  `Papers.arxiv_2510_16481.coordSupp_affineSubspacePoint`,
  `Papers.arxiv_2510_16481.affineSubspacePoint_eq_of_mem_hadamardIntPoints`
- `Papers.arxiv_2510_16481.linearSubspacePoint`,
  `Papers.arxiv_2510_16481.linearSubspacePoint_def`,
  `Papers.arxiv_2510_16481.linearSubspacePoint_mem_hadamardIntPoints`,
  `Papers.arxiv_2510_16481.vertexCoeff_linearSubspacePoint`,
  `Papers.arxiv_2510_16481.vertexSupp_linearSubspacePoint`,
  `Papers.arxiv_2510_16481.coordSupp_linearSubspacePoint`,
  `Papers.arxiv_2510_16481.linearSubspacePoint_injective`,
  `Papers.arxiv_2510_16481.hadamardIntAffineSubspaceEquiv`
- `Papers.arxiv_2510_16481.hadamardIntCard_one_eq_sum_qBinom`,
  `Papers.arxiv_2510_16481.hadamardIntCard_one_le_paper_bound`,
  `Papers.arxiv_2510_16481.le_hadamardIntCard_one`,
  `Papers.arxiv_2510_16481.cor1_hadamardIntCard_bounds`,
  `Papers.arxiv_2510_16481.cor1_hadamardIntCard_isTheta`
- `Papers.arxiv_2510_16481.hadamardIntCard_one_one`,
  `Papers.arxiv_2510_16481.hadamardIntCard_two_one`

## Source correspondence

`main.tex`, Section 2 (lines 188–308): Proposition 1, bijection with affine subspaces
(`main.tex:300`), and Corollary 1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_16481

open Set Finset
open scoped Pointwise InnerProductSpace

private lemma zmod2_eq_zero_or_one' (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private lemma f2_add_eq_zero_iff' {m : ℕ} (a b : Fin m → ZMod 2) : a + b = 0 ↔ a = b := by
  rw [add_eq_zero_iff_eq_neg]; simp [funext_iff, ZMod.neg_eq_self_mod_two]

/-! ### Dot-product orthogonal complement in `Fin m → ZMod 2` -/

section DotOrthogonal

/-- Dot-product orthogonal complement $U^\perp \le \mathbb{F}_2^m$ of a subspace
$U \le \mathbb{F}_2^m$, specialized from `Submodule.euclideanDual`. -/
@[nolint defsWithUnderscore]
def dotOrthogonal {m : ℕ} (U : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    Submodule (ZMod 2) (Fin m → ZMod 2) :=
  Submodule.euclideanDual U

/-- Definitional unfolding of `dotOrthogonal` as `Submodule.euclideanDual`. -/
theorem dotOrthogonal_def {m : ℕ} (U : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    dotOrthogonal U = Submodule.euclideanDual U := by rfl

/-- Set-level characterization of `dotOrthogonal U`. -/
theorem coe_dotOrthogonal {m : ℕ} (U : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    (dotOrthogonal U : Set (Fin m → ZMod 2)) = {c | ∀ a ∈ U, dotProduct a c = 0} := by
  ext c; exact Submodule.mem_euclideanDual

/-- Membership characterization for `dotOrthogonal U`. -/
@[simp, grind =]
theorem mem_dotOrthogonal_iff {m : ℕ} {U : Submodule (ZMod 2) (Fin m → ZMod 2)}
    {c : Fin m → ZMod 2} :
    c ∈ dotOrthogonal U ↔ ∀ a ∈ U, dotProduct a c = 0 :=
  Submodule.mem_euclideanDual

/-- Taking `dotOrthogonal` twice recovers the original subspace `U`. -/
@[simp]
theorem dotOrthogonal_dotOrthogonal {m : ℕ} (U : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    dotOrthogonal (dotOrthogonal U) = U := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Submodule.euclideanDual_euclideanDual U

/-- Dimension of `dotOrthogonal U` in $\mathbb{F}_2^m$:
`Module.finrank (ZMod 2) (dotOrthogonal U) = m - Module.finrank (ZMod 2) U`. -/
theorem finrank_dotOrthogonal {m : ℕ} (U : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    Module.finrank (ZMod 2) (dotOrthogonal U) = m - Module.finrank (ZMod 2) U := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := Submodule.finrank_add_finrank_euclideanDual U
  rw [Fintype.card_fin] at h
  change Module.finrank (ZMod 2) U + Module.finrank (ZMod 2) (dotOrthogonal U) = m at h
  omega

/-- `Nat.card` cardinality of `dotOrthogonal U`:
`Nat.card (dotOrthogonal U) = 2 ^ (m - Module.finrank (ZMod 2) U)`. -/
theorem natCard_dotOrthogonal {m : ℕ} (U : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    Nat.card (dotOrthogonal U) = 2 ^ (m - Module.finrank (ZMod 2) U) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, finrank_dotOrthogonal]

/-- `Fintype.card` cardinality of `dotOrthogonal U`:
`Fintype.card (dotOrthogonal U) = 2 ^ (m - finrank U)`. -/
theorem card_dotOrthogonal {m : ℕ} (U : Submodule (ZMod 2) (Fin m → ZMod 2))
    [Fintype (dotOrthogonal U)] :
    Fintype.card (dotOrthogonal U) = 2 ^ (m - Module.finrank (ZMod 2) U) := by
  rw [← Nat.card_eq_fintype_card, natCard_dotOrthogonal]

end DotOrthogonal

/-! ### Coordinate algebra of integer points in `P_Had` -/

section IntegerCoordinates

/-- Every coordinate of an integer point `v ∈ hadamardIntPoints m 1` lies in `{-1, 0, 1}`. -/
theorem hadamardInt_coord_mem_neg_one_zero_one {m : ℕ}
    {v : EuclideanSpace ℝ (Fin m → ZMod 2)} (hv : v ∈ hadamardIntPoints m 1)
    (a : Fin m → ZMod 2) :
    v a = -1 ∨ v a = 0 ∨ v a = 1 := by
  rw [mem_hadamardIntPoints_iff, Nat.cast_one, one_smul, mem_intLattice_iff] at hv
  have habs : |v a| ≤ 1 := abs_apply_le_of_mem_hadamardPolytope hv.1 a
  obtain ⟨k, hk⟩ := hv.2 a
  rw [hk] at habs
  have hk_int : -1 ≤ k ∧ k ≤ 1 := abs_le.mp (by exact_mod_cast habs)
  rcases (by omega : k = -1 ∨ k = 0 ∨ k = 1) with rfl | rfl | rfl <;> simp [hk]

/-- The `0`-th coordinate of any integer point `v ∈ hadamardIntPoints m 1` equals `1`. -/
theorem hadamardInt_coord_zero {m : ℕ} {v : EuclideanSpace ℝ (Fin m → ZMod 2)}
    (hv : v ∈ hadamardIntPoints m 1) :
    v 0 = 1 := by
  have hv1 : v ∈ (1 : ℝ) • hadamardPolytope m := by simpa using (mem_hadamardIntPoints_iff.mp hv).1
  exact apply_zero_eq_of_mem_smul_hadamardPolytope zero_le_one hv1

private lemma sum_split_two_pred {α : Type*} [Fintype α] (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (f : α → ℝ) :
    ∑ c : α, f c =
      (∑ c ∈ Finset.univ.filter (fun c ↦ p c ∧ q c), f c) +
      (∑ c ∈ Finset.univ.filter (fun c ↦ p c ∧ ¬ q c), f c) +
      (∑ c ∈ Finset.univ.filter (fun c ↦ ¬ p c ∧ q c), f c) +
      (∑ c ∈ Finset.univ.filter (fun c ↦ ¬ p c ∧ ¬ q c), f c) := by
  have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α) p f).symm
  have h2 := (Finset.sum_filter_add_sum_filter_not (Finset.univ.filter p) q f).symm
  have h3 := (Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun c ↦ ¬ p c)) q f).symm
  simp only [Finset.filter_filter] at h2 h3; linarith

private lemma sum_filter_mul_const {α : Type*} (S : Finset α) (t g : α → ℝ) (r : ℝ)
    (hg : ∀ c ∈ S, g c = r) : ∑ c ∈ S, t c * g c = r * ∑ c ∈ S, t c := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c hc ↦ by rw [hg c hc, mul_comm]

/-- Multiplicativity on the coordinate support of an integer point `v ∈ hadamardIntPoints m 1`:
if `v a ≠ 0` and `v b ≠ 0`, then `v (a + b) = v a * v b`. -/
theorem hadamardInt_coord_add_eq_mul {m : ℕ} {v : EuclideanSpace ℝ (Fin m → ZMod 2)}
    (hv : v ∈ hadamardIntPoints m 1) {a b : Fin m → ZMod 2}
    (ha : v a ≠ 0) (hb : v b ≠ 0) :
    v (a + b) = v a * v b := by
  classical
  have hvP : v ∈ hadamardPolytope m := by simpa using (mem_hadamardIntPoints_iff.mp hv).1
  obtain ⟨ht_nn, ht_sum⟩ := mem_hadamardPolytope_iff.mp hvP
  let t := vertexCoeff m v
  let s_ab := ∑ c ∈ Finset.univ.filter (fun c ↦ dotProduct a c = 0 ∧ dotProduct b c = 0), t c
  let s_a := ∑ c ∈ Finset.univ.filter (fun c ↦ dotProduct a c = 0 ∧ dotProduct b c ≠ 0), t c
  let s_b := ∑ c ∈ Finset.univ.filter (fun c ↦ dotProduct a c ≠ 0 ∧ dotProduct b c = 0), t c
  let s_0 := ∑ c ∈ Finset.univ.filter (fun c ↦ dotProduct a c ≠ 0 ∧ dotProduct b c ≠ 0), t c
  have hnn : 0 ≤ s_ab ∧ 0 ≤ s_a ∧ 0 ≤ s_b ∧ 0 ≤ s_0 :=
    ⟨Finset.sum_nonneg fun _ _ ↦ ht_nn _, Finset.sum_nonneg fun _ _ ↦ ht_nn _,
      Finset.sum_nonneg fun _ _ ↦ ht_nn _, Finset.sum_nonneg fun _ _ ↦ ht_nn _⟩
  have hsum_split : s_ab + s_a + s_b + s_0 = 1 :=
    (sum_split_two_pred (fun c ↦ dotProduct a c = 0) (fun c ↦ dotProduct b c = 0) t).symm.trans
      ht_sum
  have hcoord : ∀ x : Fin m → ZMod 2, v x = ∑ c : Fin m → ZMod 2, t c * hadamardEntry x c :=
    fun x ↦ by conv_lhs => rw [eq_sum_vertexCoeff_smul_hadamardCol m v];
               simp [t, WithLp.ofLp_sum, Finset.sum_apply]
  have hva_eq : v a = s_ab + s_a - s_b - s_0 := by
    rw [hcoord a, sum_split_two_pred (fun c ↦ dotProduct a c = 0) (fun c ↦ dotProduct b c = 0),
      sum_filter_mul_const _ t _ 1 (fun c hc ↦ by simp [(Finset.mem_filter.mp hc).2.1]),
      sum_filter_mul_const _ t _ 1 (fun c hc ↦ by simp [(Finset.mem_filter.mp hc).2.1]),
      sum_filter_mul_const _ t _ (-1) (fun c hc ↦ by simp [(Finset.mem_filter.mp hc).2.1]),
      sum_filter_mul_const _ t _ (-1) (fun c hc ↦ by simp [(Finset.mem_filter.mp hc).2.1])]
    change 1 * s_ab + 1 * s_a + (-1) * s_b + (-1) * s_0 = _; ring
  have hvb_eq : v b = s_ab - s_a + s_b - s_0 := by
    rw [hcoord b, sum_split_two_pred (fun c ↦ dotProduct a c = 0) (fun c ↦ dotProduct b c = 0),
      sum_filter_mul_const _ t _ 1 (fun c hc ↦ by simp [(Finset.mem_filter.mp hc).2.2]),
      sum_filter_mul_const _ t _ (-1) (fun c hc ↦ by simp [(Finset.mem_filter.mp hc).2.2]),
      sum_filter_mul_const _ t _ 1 (fun c hc ↦ by simp [(Finset.mem_filter.mp hc).2.2]),
      sum_filter_mul_const _ t _ (-1) (fun c hc ↦ by simp [(Finset.mem_filter.mp hc).2.2])]
    change 1 * s_ab + (-1) * s_a + 1 * s_b + (-1) * s_0 = _; ring
  have hvab_eq : v (a + b) = s_ab - s_a - s_b + s_0 := by
    have he := hadamardEntry_add_left (m := m) a b
    rw [hcoord (a + b),
      sum_split_two_pred (fun c ↦ dotProduct a c = 0) (fun c ↦ dotProduct b c = 0),
      sum_filter_mul_const _ t _ 1 (fun c hc ↦ by rw [he]; simp [(Finset.mem_filter.mp hc).2]),
      sum_filter_mul_const _ t _ (-1) (fun c hc ↦ by rw [he]; simp [(Finset.mem_filter.mp hc).2]),
      sum_filter_mul_const _ t _ (-1) (fun c hc ↦ by rw [he]; simp [(Finset.mem_filter.mp hc).2]),
      sum_filter_mul_const _ t _ 1 (fun c hc ↦ by rw [he]; simp [(Finset.mem_filter.mp hc).2])]
    change 1 * s_ab + (-1) * s_a + (-1) * s_b + 1 * s_0 = _; ring
  have hva_sign : v a = 1 ∨ v a = -1 := by
    rcases hadamardInt_coord_mem_neg_one_zero_one hv a with h | h | h <;>
      [exact Or.inr h; exact absurd h ha; exact Or.inl h]
  have hvb_sign : v b = 1 ∨ v b = -1 := by
    rcases hadamardInt_coord_mem_neg_one_zero_one hv b with h | h | h <;>
      [exact Or.inr h; exact absurd h hb; exact Or.inl h]
  rcases hva_sign with ha1 | ha1 <;> rcases hvb_sign with hb1 | hb1 <;>
    · rw [ha1] at hva_eq; rw [hb1] at hvb_eq; rw [ha1, hb1]
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2]

/-- The coordinate support `coordSupp v` of an integer point `v ∈ hadamardIntPoints m 1`
bundled as a `Submodule (ZMod 2) (Fin m → ZMod 2)`. -/
@[nolint defsWithUnderscore]
def coordSuppSubmodule {m : ℕ} {v : EuclideanSpace ℝ (Fin m → ZMod 2)}
    (hv : v ∈ hadamardIntPoints m 1) : Submodule (ZMod 2) (Fin m → ZMod 2) where
  carrier := coordSupp v
  add_mem' {a b} ha hb := by
    change v a ≠ 0 at ha; change v b ≠ 0 at hb; change v (a + b) ≠ 0
    rw [hadamardInt_coord_add_eq_mul hv ha hb]; exact mul_ne_zero ha hb
  zero_mem' := by change v 0 ≠ 0; rw [hadamardInt_coord_zero hv]; norm_num
  smul_mem' c {a} ha := by
    rcases zmod2_eq_zero_or_one' c with rfl | rfl
    · rw [zero_smul]; change v 0 ≠ 0; rw [hadamardInt_coord_zero hv]; norm_num
    · simpa using ha

/-- Coercing `coordSuppSubmodule hv` to a set yields `coordSupp v`. -/
@[simp, grind =]
theorem coe_coordSuppSubmodule {m : ℕ} {v : EuclideanSpace ℝ (Fin m → ZMod 2)}
    (hv : v ∈ hadamardIntPoints m 1) :
    (coordSuppSubmodule hv : Set (Fin m → ZMod 2)) = coordSupp v := by rfl

/-- Membership characterization for `coordSuppSubmodule hv`. -/
@[simp, grind =]
theorem mem_coordSuppSubmodule_iff {m : ℕ} {v : EuclideanSpace ℝ (Fin m → ZMod 2)}
    (hv : v ∈ hadamardIntPoints m 1) {a : Fin m → ZMod 2} :
    a ∈ coordSuppSubmodule hv ↔ v a ≠ 0 := by exact Iff.rfl

end IntegerCoordinates

/-! ### Proposition 1: characterization of integer points in `P_Had` -/

section Prop1AndConverse

private lemma exists_shift_for_coordSupp {m : ℕ} {v : EuclideanSpace ℝ (Fin m → ZMod 2)}
    (hv : v ∈ hadamardIntPoints m 1) :
    ∃ b : Fin m → ZMod 2, ∀ a ∈ coordSuppSubmodule hv, v a = hadamardEntry a b := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let U := coordSuppSubmodule hv
  have hsign : ∀ a ∈ U, v a = 1 ∨ v a = -1 := fun a ha ↦ by
    rcases hadamardInt_coord_mem_neg_one_zero_one hv a with h | h | h
    · exact Or.inr h
    · exact absurd h ((mem_coordSuppSubmodule_iff hv).mp ha)
    · exact Or.inl h
  let φ : U →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun a ↦ if v a.1 = 1 then 0 else 1
      map_add' := fun a₁ a₂ ↦ by
        have hadd := hadamardInt_coord_add_eq_mul hv
          ((mem_coordSuppSubmodule_iff hv).mp a₁.2) ((mem_coordSuppSubmodule_iff hv).mp a₂.2)
        change (if v (a₁.1 + a₂.1) = 1 then (0 : ZMod 2) else 1) =
          (if v a₁.1 = 1 then (0 : ZMod 2) else 1) + (if v a₂.1 = 1 then (0 : ZMod 2) else 1)
        rcases hsign a₁.1 a₁.2 with ha1 | ha1 <;> rcases hsign a₂.1 a₂.2 with ha2 | ha2
        · rw [hadd, ha1, ha2]; simp
        · rw [hadd, ha1, ha2]; simp
        · rw [hadd, ha1, ha2]; simp
        · rw [hadd, ha1, ha2]; norm_num; exact zmod2_one_add_one.symm
      map_smul' := fun r a ↦ by
        rcases zmod2_eq_zero_or_one' r with rfl | rfl
        · simp [hadamardInt_coord_zero hv]
        · simp }
  obtain ⟨W, hUW⟩ := U.exists_isCompl
  let ψ : (Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2 := φ.comp (U.projectionOnto W hUW)
  refine ⟨fun i ↦ ψ (Pi.single i 1), fun a ha ↦ ?_⟩
  have hψa : ψ a = φ ⟨a, ha⟩ := by
    simp only [ψ, LinearMap.comp_apply]; congr 1; exact U.projectionOnto_apply_left hUW ⟨a, ha⟩
  have hdot : dotProduct a (fun i ↦ ψ (Pi.single i 1)) = ψ a := by
    have ha_sum : a = ∑ i : Fin m, a i • Pi.single i (1 : ZMod 2) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [ha_sum, map_sum]
    simp_rw [map_smul, smul_eq_mul]; rfl
  rw [hadamardEntry_eq_ite, hdot, hψa]
  rcases hsign a ha with ha1 | ha1 <;> simp [φ, ha1]

private lemma sum_hadamardEntry_subspace {m : ℕ} (W : Submodule (ZMod 2) (Fin m → ZMod 2))
    [DecidablePred (· ∈ W)] [DecidablePred (· ∈ dotOrthogonal W)] (a : Fin m → ZMod 2) :
    ∑ x ∈ Finset.univ.filter (· ∈ W), hadamardEntry a x =
      if a ∈ dotOrthogonal W then ((Finset.univ.filter (· ∈ W)).card : ℝ) else 0 := by
  split_ifs with ha
  · have hterm : ∀ x ∈ Finset.univ.filter (· ∈ W), hadamardEntry a x = 1 := fun x hx ↦ by
      rw [hadamardEntry_eq_ite]; simp [dotProduct_comm a x ▸ (mem_dotOrthogonal_iff.mp ha) x
        (Finset.mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  · rw [mem_dotOrthogonal_iff] at ha; push Not at ha
    obtain ⟨x₀, hx₀W, hx₀_dot⟩ := ha
    have hx₀_one : dotProduct a x₀ = 1 := (zmod2_eq_zero_or_one' (dotProduct a x₀)).resolve_left
      (by simpa [dotProduct_comm] using hx₀_dot)
    have hhed : hadamardEntry a x₀ = -1 := by simp [hadamardEntry_eq_ite, hx₀_one]
    have hbij : (∑ x ∈ Finset.univ.filter (· ∈ W), hadamardEntry a x) =
        ∑ x ∈ Finset.univ.filter (· ∈ W), hadamardEntry a (x + x₀) := by
      refine Finset.sum_bij (fun x _ ↦ x + x₀) ?_ (fun _ _ _ _ h ↦ add_right_cancel h) ?_
        (fun x _ ↦ by rw [add_assoc, (f2_add_eq_zero_iff' x₀ x₀).mpr rfl, add_zero])
      · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          W.add_mem (Finset.mem_filter.mp hx).2 hx₀W⟩
      · intro y hy; refine ⟨y + x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          W.add_mem (Finset.mem_filter.mp hy).2 hx₀W⟩, ?_⟩
        rw [add_assoc, (f2_add_eq_zero_iff' x₀ x₀).mpr rfl, add_zero]
    simp_rw [hadamardEntry_add_right, hhed, mul_neg_one, Finset.sum_neg_distrib] at hbij
    linarith

private lemma filter_translate_eq_map {m : ℕ} (W : Submodule (ZMod 2) (Fin m → ZMod 2))
    (b : Fin m → ZMod 2)
    [DecidablePred (· ∈ (fun c ↦ c + b) '' (W : Set (Fin m → ZMod 2)))]
    [DecidablePred (· ∈ W)] :
    Finset.univ.filter (· ∈ (fun c ↦ c + b) '' (W : Set (Fin m → ZMod 2))) =
      (Finset.univ.filter (· ∈ W)).map (Equiv.addRight b).toEmbedding := by
  ext c; simp [Equiv.coe_addRight, SetLike.mem_coe]

private lemma sum_hadamardCol_affine_eq {m : ℕ} (W : Submodule (ZMod 2) (Fin m → ZMod 2))
    (b : Fin m → ZMod 2)
    [DecidablePred (· ∈ (fun c ↦ c + b) '' (W : Set (Fin m → ZMod 2)))]
    [DecidablePred (· ∈ dotOrthogonal W)] :
    let S := Finset.univ.filter (· ∈ (fun c ↦ c + b) '' (W : Set (Fin m → ZMod 2)))
    ∀ a : Fin m → ZMod 2,
      (((S.card : ℝ)⁻¹) • ∑ c ∈ S, hadamardCol m c) a =
        if a ∈ dotOrthogonal W then hadamardEntry a b else 0 := by
  classical
  intro S a
  have hS_ne : S.Nonempty :=
    ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, W.zero_mem, zero_add b⟩⟩⟩
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
  have hS_map : S = (Finset.univ.filter (· ∈ W)).map (Equiv.addRight b).toEmbedding :=
    filter_translate_eq_map W b
  have hcard : S.card = (Finset.univ.filter (· ∈ W)).card := by rw [hS_map, Finset.card_map]
  have hsum : (∑ c ∈ S, hadamardCol m c a) =
      hadamardEntry a b * ∑ x ∈ Finset.univ.filter (· ∈ W), hadamardEntry a x := by
    rw [hS_map, Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only [Equiv.toEmbedding_apply, Equiv.coe_addRight]
    rw [hadamardCol_apply, hadamardEntry_add_right, mul_comm]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [hsum, sum_hadamardEntry_subspace W a, hcard]
  split_ifs
  · have hWf_ne : ((Finset.univ.filter (· ∈ W)).card : ℝ) ≠ 0 := by
      rw [← hcard]; exact hS_pos.ne'
    field_simp [hWf_ne]
  · simp

private lemma affineSubspace_eq_image_translate {m : ℕ}
    (A : AffineSubspace (ZMod 2) (Fin m → ZMod 2)) {b : Fin m → ZMod 2} (hb : b ∈ A) :
    (A : Set (Fin m → ZMod 2)) = (fun c ↦ c + b) '' (A.direction : Set (Fin m → ZMod 2)) := by
  ext c; simp only [SetLike.mem_coe, Set.mem_image]; constructor
  · intro hc
    have hneg : -b = b := funext fun i ↦ ZMod.neg_eq_self_mod_two (b i)
    refine ⟨c + b, ?_, by rw [add_assoc, (f2_add_eq_zero_iff' b b).mpr rfl, add_zero]⟩
    simpa [vsub_eq_sub, sub_eq_add_neg, hneg] using AffineSubspace.vsub_mem_direction hc hb
  · rintro ⟨x, hx, rfl⟩; simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hx hb

/-- **Proposition 1 (`prop1`, Part 1)**: for every integer point `v ∈ hadamardIntPoints m 1`,
its coordinate support `coordSupp v` is the underlying set of a linear subspace of
`Fin m → ZMod 2`. -/
theorem prop1_coordSupp_isSubmodule {m : ℕ} {v : EuclideanSpace ℝ (Fin m → ZMod 2)}
    (hv : v ∈ hadamardIntPoints m 1) :
    ∃ U : Submodule (ZMod 2) (Fin m → ZMod 2), (U : Set (Fin m → ZMod 2)) = coordSupp v :=
  ⟨coordSuppSubmodule hv, coe_coordSuppSubmodule hv⟩

/-- **Proposition 1 (`prop1`, Full Characterization)**: for every integer point
`v ∈ hadamardIntPoints m 1`, there exist a linear subspace `U` with `(U : Set _) = coordSupp v`
and a shift `b : Fin m → ZMod 2` such that `vertexSupp m v = (fun c ↦ c + b) '' (dotOrthogonal U)`
and `v` is the uniform average of the Hadamard columns indexed by `vertexSupp m v`. -/
theorem prop1_integer_points_characterization {m : ℕ}
    {v : EuclideanSpace ℝ (Fin m → ZMod 2)} (hv : v ∈ hadamardIntPoints m 1)
    [DecidablePred (· ∈ vertexSupp m v)] :
    ∃ U : Submodule (ZMod 2) (Fin m → ZMod 2),
      (U : Set (Fin m → ZMod 2)) = coordSupp v ∧
      ∃ b : Fin m → ZMod 2,
        vertexSupp m v = (fun c ↦ c + b) '' (dotOrthogonal U : Set (Fin m → ZMod 2)) ∧
        v = (((Finset.univ.filter (· ∈ vertexSupp m v)).card : ℝ)⁻¹) •
          ∑ c ∈ Finset.univ.filter (· ∈ vertexSupp m v), hadamardCol m c := by
  classical
  let U := coordSuppSubmodule hv
  obtain ⟨b, hb⟩ := exists_shift_for_coordSupp hv
  let S : Finset (Fin m → ZMod 2) :=
    Finset.univ.filter (· ∈ (fun c ↦ c + b) '' (dotOrthogonal U : Set (Fin m → ZMod 2)))
  let v' : EuclideanSpace ℝ (Fin m → ZMod 2) := ((S.card : ℝ)⁻¹) • ∑ c ∈ S, hadamardCol m c
  have hv_eq : v = v' := by
    ext a
    rw [show v' a = _ from sum_hadamardCol_affine_eq (dotOrthogonal U) b a,
      dotOrthogonal_dotOrthogonal]
    by_cases ha : a ∈ U
    · simp [ha, hb a ha]
    · have hzero : v a = 0 := not_not.mp fun hne ↦ ha hne
      simp [ha, hzero]
  have hS_ne : S.Nonempty :=
    ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, (dotOrthogonal U).zero_mem, zero_add b⟩⟩⟩
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
  have hv_sum : v = ∑ c : Fin m → ZMod 2,
      (if c ∈ S then (S.card : ℝ)⁻¹ else 0) • hadamardCol m c := by
    rw [hv_eq]; dsimp only [v']
    rw [Finset.smul_sum]; simp_rw [ite_smul, zero_smul, ← Finset.sum_filter]
    congr 1; ext c; simp [S]
  have hcoeff := vertexCoeff_eq_of_eq_sum hv_sum
  have hsupp : vertexSupp m v = (fun c ↦ c + b) '' (dotOrthogonal U : Set (Fin m → ZMod 2)) := by
    ext c; rw [mem_vertexSupp_iff, hcoeff c]
    by_cases hcS : c ∈ S
    · simp only [hcS, ↓reduceIte, ne_eq, inv_ne_zero hS_pos.ne', not_false_eq_true, true_iff]
      exact (Finset.mem_filter.mp hcS).2
    · simp only [hcS, ↓reduceIte, ne_eq, not_true_eq_false, false_iff]
      exact fun hc ↦ hcS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
  have hfilter : Finset.univ.filter (· ∈ vertexSupp m v) = S := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, hsupp]
  refine ⟨U, coe_coordSuppSubmodule hv, b, hsupp, ?_⟩
  rw [hfilter]; exact hv_eq

/-- Uniform average of the Hadamard columns `hadamardCol m c` over a nonempty affine subspace
`A : AffineSubspace (ZMod 2) (Fin m → ZMod 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def affineSubspacePoint {m : ℕ}
    (A : AffineSubspace (ZMod 2) (Fin m → ZMod 2))
    (_hA : (A : Set (Fin m → ZMod 2)).Nonempty) :
    EuclideanSpace ℝ (Fin m → ZMod 2) := by
  classical
  exact (((Finset.univ.filter (· ∈ A)).card : ℝ)⁻¹) •
    ∑ c ∈ Finset.univ.filter (· ∈ A), hadamardCol m c

/-- Definitional unfolding of `affineSubspacePoint`. -/
theorem affineSubspacePoint_def {m : ℕ}
    (A : AffineSubspace (ZMod 2) (Fin m → ZMod 2))
    (hA : (A : Set (Fin m → ZMod 2)).Nonempty) [DecidablePred (· ∈ A)] :
    affineSubspacePoint A hA =
      (((Finset.univ.filter (· ∈ A)).card : ℝ)⁻¹) •
        ∑ c ∈ Finset.univ.filter (· ∈ A), hadamardCol m c := by
  classical
  simp only [affineSubspacePoint]; rw [Finset.filter_congr_decidable]

private lemma affineSubspacePoint_apply {m : ℕ}
    (A : AffineSubspace (ZMod 2) (Fin m → ZMod 2))
    (hA : (A : Set (Fin m → ZMod 2)).Nonempty) {b : Fin m → ZMod 2} (hb : b ∈ A)
    [DecidablePred (· ∈ dotOrthogonal A.direction)] (a : Fin m → ZMod 2) :
    affineSubspacePoint A hA a =
      if a ∈ dotOrthogonal A.direction then hadamardEntry a b else 0 := by
  classical
  rw [affineSubspacePoint_def]
  have himg := affineSubspace_eq_image_translate A hb
  have hfilt : Finset.univ.filter (· ∈ A) =
      Finset.univ.filter (· ∈ (fun c ↦ c + b) '' (A.direction : Set (Fin m → ZMod 2))) := by
    ext c; simp only [← SetLike.mem_coe, himg]
  rw [hfilt]; exact sum_hadamardCol_affine_eq A.direction b a

private lemma card_filter_mem_affineSubspace {m : ℕ}
    (A : AffineSubspace (ZMod 2) (Fin m → ZMod 2))
    (hA : (A : Set (Fin m → ZMod 2)).Nonempty) [DecidablePred (· ∈ A)] :
    (Finset.univ.filter (· ∈ A)).card = 2 ^ Module.finrank (ZMod 2) A.direction := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : (Finset.univ.filter (· ∈ A)).card = Nat.card A := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard, AffineSubspace.natCard_eq_pow_finrank_direction hA, Nat.card_zmod]

/-- Vertex coefficients of `affineSubspacePoint A hA`: equal to `2 ^ (-dim A)` on `A` and `0` off
`A`. -/
theorem vertexCoeff_affineSubspacePoint {m : ℕ}
    (A : AffineSubspace (ZMod 2) (Fin m → ZMod 2))
    (hA : (A : Set (Fin m → ZMod 2)).Nonempty) (c : Fin m → ZMod 2) [Decidable (c ∈ A)] :
    vertexCoeff m (affineSubspacePoint A hA) c =
      if c ∈ A then ((2 : ℝ) ^ Module.finrank (ZMod 2) A.direction)⁻¹ else 0 := by
  classical
  rw [affineSubspacePoint_def]
  have hsum : ((((Finset.univ.filter (· ∈ A)).card : ℝ)⁻¹) •
      ∑ x ∈ Finset.univ.filter (· ∈ A), hadamardCol m x) =
      ∑ x : Fin m → ZMod 2,
        (if x ∈ A then ((2 : ℝ) ^ Module.finrank (ZMod 2) A.direction)⁻¹ else 0) •
          hadamardCol m x := by
    rw [Finset.smul_sum, card_filter_mem_affineSubspace A hA, Nat.cast_pow, Nat.cast_ofNat]
    simp_rw [ite_smul, zero_smul, ← Finset.sum_filter]
  rw [vertexCoeff_eq_of_eq_sum hsum]; split_ifs <;> simp_all

/-- Membership-case evaluation of `vertexCoeff m (affineSubspacePoint A hA) c`. -/
theorem vertexCoeff_affineSubspacePoint_of_mem {m : ℕ}
    (A : AffineSubspace (ZMod 2) (Fin m → ZMod 2))
    (hA : (A : Set (Fin m → ZMod 2)).Nonempty) {c : Fin m → ZMod 2} (hc : c ∈ A) :
    vertexCoeff m (affineSubspacePoint A hA) c =
      ((2 : ℝ) ^ Module.finrank (ZMod 2) A.direction)⁻¹ := by
  classical
  rw [vertexCoeff_affineSubspacePoint]
  simp [hc]

/-- Non-membership evaluation of `vertexCoeff m (affineSubspacePoint A hA) c`. -/
theorem vertexCoeff_affineSubspacePoint_of_notMem {m : ℕ}
    (A : AffineSubspace (ZMod 2) (Fin m → ZMod 2))
    (hA : (A : Set (Fin m → ZMod 2)).Nonempty) {c : Fin m → ZMod 2} (hc : c ∉ A) :
    vertexCoeff m (affineSubspacePoint A hA) c = 0 := by
  classical
  rw [vertexCoeff_affineSubspacePoint]
  simp [hc]

/-- For every nonempty affine subspace `A`, `affineSubspacePoint A hA` is an integer point in
`hadamardPolytope m`. -/
theorem affineSubspacePoint_mem_hadamardIntPoints {m : ℕ}
    (A : AffineSubspace (ZMod 2) (Fin m → ZMod 2))
    (hA : (A : Set (Fin m → ZMod 2)).Nonempty) :
    affineSubspacePoint A hA ∈ hadamardIntPoints m 1 := by
  classical
  obtain ⟨b, hb⟩ := hA
  refine ⟨?_, fun a ↦ ?_⟩
  · rw [Nat.cast_one, one_smul, mem_hadamardPolytope_iff]
    refine ⟨fun c ↦ ?_, ?_⟩
    · rw [vertexCoeff_affineSubspacePoint A ⟨b, hb⟩ c]; split_ifs <;> positivity
    · simp_rw [vertexCoeff_affineSubspacePoint A ⟨b, hb⟩, ← Finset.sum_filter (p := fun c ↦ c ∈ A)]
      simp only [Finset.sum_const, nsmul_eq_mul, card_filter_mem_affineSubspace A ⟨b, hb⟩,
        Nat.cast_pow, Nat.cast_ofNat]
      exact mul_inv_cancel₀ (by positivity)
  · rw [affineSubspacePoint_apply A ⟨b, hb⟩ hb a]
    split_ifs
    · rcases hadamardEntry_eq_one_or_neg_one a b with h | h
      · exact ⟨1, by rw [h]; norm_num⟩
      · exact ⟨-1, by rw [h]; norm_num⟩
    · exact ⟨0, by norm_num⟩

/-- The vertex support of `affineSubspacePoint A hA` equals `(A : Set (Fin m → ZMod 2))`. -/
@[simp]
theorem vertexSupp_affineSubspacePoint {m : ℕ}
    (A : AffineSubspace (ZMod 2) (Fin m → ZMod 2))
    (hA : (A : Set (Fin m → ZMod 2)).Nonempty) :
    vertexSupp m (affineSubspacePoint A hA) = (A : Set (Fin m → ZMod 2)) := by
  classical
  ext c; rw [mem_vertexSupp_iff, vertexCoeff_affineSubspacePoint A hA c, SetLike.mem_coe]
  by_cases hc : c ∈ A
  · simp [hc, show ((2 : ℝ) ^ Module.finrank (ZMod 2) A.direction)⁻¹ ≠ 0 by positivity]
  · simp [hc]

/-- The coordinate support of `affineSubspacePoint A hA` equals `dotOrthogonal A.direction`. -/
@[simp]
theorem coordSupp_affineSubspacePoint {m : ℕ}
    (A : AffineSubspace (ZMod 2) (Fin m → ZMod 2))
    (hA : (A : Set (Fin m → ZMod 2)).Nonempty) :
    coordSupp (affineSubspacePoint A hA) = (dotOrthogonal A.direction : Set (Fin m → ZMod 2)) := by
  classical
  obtain ⟨b, hb⟩ := hA; ext a
  rw [mem_coordSupp_iff, affineSubspacePoint_apply A ⟨b, hb⟩ hb a, SetLike.mem_coe]
  by_cases ha : a ∈ dotOrthogonal A.direction
  · simp only [ha, ↓reduceIte, ne_eq, iff_true]
    rcases hadamardEntry_eq_one_or_neg_one a b with h | h <;> rw [h] <;> norm_num
  · simp [ha]

/-- Any integer point `v ∈ hadamardIntPoints m 1` equals `affineSubspacePoint A hA` for the affine
subspace `A` whose underlying set is `vertexSupp m v`. -/
theorem affineSubspacePoint_eq_of_mem_hadamardIntPoints {m : ℕ}
    {v : EuclideanSpace ℝ (Fin m → ZMod 2)} (hv : v ∈ hadamardIntPoints m 1)
    {A : AffineSubspace (ZMod 2) (Fin m → ZMod 2)}
    (hA : (A : Set (Fin m → ZMod 2)).Nonempty)
    (hsupp : (A : Set (Fin m → ZMod 2)) = vertexSupp m v) :
    affineSubspacePoint A hA = v := by
  classical
  obtain ⟨U, -, b, hT, hv_eq⟩ := prop1_integer_points_characterization hv
  rw [affineSubspacePoint_def]
  have hfilt : Finset.univ.filter (· ∈ A) = Finset.univ.filter (· ∈ vertexSupp m v) := by
    ext c; simp only [← SetLike.mem_coe, hsupp]
  rw [hfilt]; exact hv_eq.symm

/-- Uniform average of the Hadamard columns `hadamardCol m c` over a linear subspace
`W : Submodule (ZMod 2) (Fin m → ZMod 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def linearSubspacePoint {m : ℕ}
    (W : Submodule (ZMod 2) (Fin m → ZMod 2)) : EuclideanSpace ℝ (Fin m → ZMod 2) :=
  affineSubspacePoint W.toAffineSubspace ⟨0, W.zero_mem⟩

/-- Definitional unfolding of `linearSubspacePoint` via `affineSubspacePoint`. -/
theorem linearSubspacePoint_def {m : ℕ} (W : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    linearSubspacePoint W = affineSubspacePoint W.toAffineSubspace ⟨0, W.zero_mem⟩ := by rfl

/-- For every linear subspace `W`, `linearSubspacePoint W` is an integer point in
`hadamardPolytope m`. -/
theorem linearSubspacePoint_mem_hadamardIntPoints {m : ℕ}
    (W : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    linearSubspacePoint W ∈ hadamardIntPoints m 1 :=
  affineSubspacePoint_mem_hadamardIntPoints W.toAffineSubspace ⟨0, W.zero_mem⟩

/-- Vertex coefficients of `linearSubspacePoint W`: equal to `2 ^ (-dim W)` on `W` and `0` off
`W`. -/
theorem vertexCoeff_linearSubspacePoint {m : ℕ}
    (W : Submodule (ZMod 2) (Fin m → ZMod 2)) (c : Fin m → ZMod 2) [Decidable (c ∈ W)] :
    vertexCoeff m (linearSubspacePoint W) c =
      if c ∈ W then ((2 : ℝ) ^ Module.finrank (ZMod 2) W)⁻¹ else 0 := by
  classical
  have h := vertexCoeff_affineSubspacePoint W.toAffineSubspace ⟨0, W.zero_mem⟩ c
  rw [Submodule.toAffineSubspace_direction] at h
  simp only [Submodule.mem_toAffineSubspace] at h
  rw [linearSubspacePoint_def]; convert h using 2

/-- Membership-case evaluation of `vertexCoeff m (linearSubspacePoint W) c`. -/
theorem vertexCoeff_linearSubspacePoint_of_mem {m : ℕ}
    (W : Submodule (ZMod 2) (Fin m → ZMod 2)) {c : Fin m → ZMod 2} (hc : c ∈ W) :
    vertexCoeff m (linearSubspacePoint W) c = ((2 : ℝ) ^ Module.finrank (ZMod 2) W)⁻¹ := by
  classical
  rw [vertexCoeff_linearSubspacePoint]
  simp [hc]

/-- Non-membership evaluation of `vertexCoeff m (linearSubspacePoint W) c`. -/
theorem vertexCoeff_linearSubspacePoint_of_notMem {m : ℕ}
    (W : Submodule (ZMod 2) (Fin m → ZMod 2)) {c : Fin m → ZMod 2} (hc : c ∉ W) :
    vertexCoeff m (linearSubspacePoint W) c = 0 := by
  classical
  rw [vertexCoeff_linearSubspacePoint]
  simp [hc]

/-- The vertex support of `linearSubspacePoint W` equals `(W : Set (Fin m → ZMod 2))`. -/
@[simp]
theorem vertexSupp_linearSubspacePoint {m : ℕ} (W : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    vertexSupp m (linearSubspacePoint W) = (W : Set (Fin m → ZMod 2)) :=
  (vertexSupp_affineSubspacePoint W.toAffineSubspace ⟨0, W.zero_mem⟩).trans
    (Submodule.coe_toAffineSubspace W)

/-- The coordinate support of `linearSubspacePoint W` equals `dotOrthogonal W`. -/
@[simp]
theorem coordSupp_linearSubspacePoint {m : ℕ} (W : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    coordSupp (linearSubspacePoint W) = (dotOrthogonal W : Set (Fin m → ZMod 2)) := by
  have h := coordSupp_affineSubspacePoint W.toAffineSubspace ⟨0, W.zero_mem⟩
  exact h.trans (by rw [Submodule.toAffineSubspace_direction])

/-- Distinct linear subspaces `W₁, W₂ ≤ (Fin m → ZMod 2)` yield distinct integer points
`linearSubspacePoint W₁ ≠ linearSubspacePoint W₂`. -/
theorem linearSubspacePoint_injective {m : ℕ} :
    Function.Injective (linearSubspacePoint (m := m)) := by
  intro W₁ W₂ hEq
  have hsupp := congrArg (vertexSupp m) hEq
  rw [vertexSupp_linearSubspacePoint, vertexSupp_linearSubspacePoint] at hsupp
  exact SetLike.coe_injective hsupp

/-- For any integer point `v ∈ hadamardIntPoints m 1`, the affine span of `vertexSupp m v`
has underlying set `vertexSupp m v`. -/
theorem affineSpan_vertexSupp_coe {m : ℕ}
    {v : EuclideanSpace ℝ (Fin m → ZMod 2)} (hv : v ∈ hadamardIntPoints m 1) :
    (affineSpan (ZMod 2) (vertexSupp m v) : Set (Fin m → ZMod 2)) = vertexSupp m v := by
  classical
  obtain ⟨U, -, b, hT, -⟩ := prop1_integer_points_characterization hv
  let A : AffineSubspace (ZMod 2) (Fin m → ZMod 2) := AffineSubspace.mk' b (dotOrthogonal U)
  have hA : (A : Set (Fin m → ZMod 2)) = vertexSupp m v := by
    rw [hT, affineSubspace_eq_image_translate A (AffineSubspace.self_mem_mk' b _),
      AffineSubspace.direction_mk']
  rw [← hA]
  exact Set.Subset.antisymm (affineSpan_le.mpr le_rfl) (subset_affineSpan (ZMod 2) _)

/-- For any integer point `v ∈ hadamardIntPoints m 1`, the affine span of `vertexSupp m v`
is nonempty. -/
theorem affineSpan_vertexSupp_nonempty {m : ℕ}
    {v : EuclideanSpace ℝ (Fin m → ZMod 2)} (hv : v ∈ hadamardIntPoints m 1) :
    (affineSpan (ZMod 2) (vertexSupp m v) : Set (Fin m → ZMod 2)).Nonempty := by
  classical
  obtain ⟨U, -, b, hT, -⟩ := prop1_integer_points_characterization hv
  rw [affineSpan_vertexSupp_coe hv, hT]
  exact ⟨b, 0, (dotOrthogonal U).zero_mem, zero_add b⟩

/-- Explicit bijection between integer points `v ∈ hadamardIntPoints m 1` of the Hadamard polytope
and nonempty affine subspaces of `Fin m → ZMod 2`. -/
@[nolint defsWithUnderscore]
noncomputable def hadamardIntAffineSubspaceEquiv (m : ℕ) :
    {v : EuclideanSpace ℝ (Fin m → ZMod 2) // v ∈ hadamardIntPoints m 1} ≃
      {A : AffineSubspace (ZMod 2) (Fin m → ZMod 2) //
        (A : Set (Fin m → ZMod 2)).Nonempty} where
  toFun v := ⟨affineSpan (ZMod 2) (vertexSupp m v.1), affineSpan_vertexSupp_nonempty v.2⟩
  invFun A := ⟨affineSubspacePoint A.1 A.2, affineSubspacePoint_mem_hadamardIntPoints A.1 A.2⟩
  left_inv v := Subtype.ext <|
    affineSubspacePoint_eq_of_mem_hadamardIntPoints v.2
      (affineSpan_vertexSupp_nonempty v.2) (affineSpan_vertexSupp_coe v.2)
  right_inv A := Subtype.ext <| SetLike.coe_injective <| by
    dsimp only
    rw [vertexSupp_affineSubspacePoint]
    exact Set.Subset.antisymm (affineSpan_le.mpr le_rfl) (subset_affineSpan (ZMod 2) _)

/-- Underlying set of the affine subspace associated to `v` by `hadamardIntAffineSubspaceEquiv` is
`vertexSupp m v`. -/
@[simp]
theorem coe_hadamardIntAffineSubspaceEquiv_apply (m : ℕ)
    (v : {v : EuclideanSpace ℝ (Fin m → ZMod 2) // v ∈ hadamardIntPoints m 1}) :
    ((hadamardIntAffineSubspaceEquiv m v : AffineSubspace (ZMod 2) (Fin m → ZMod 2)) :
      Set (Fin m → ZMod 2)) = vertexSupp m v.1 :=
  affineSpan_vertexSupp_coe v.2

/-- Evaluating the inverse of `hadamardIntAffineSubspaceEquiv m` at a nonempty affine subspace
`A` recovers `affineSubspacePoint A.1 A.2`. -/
@[simp]
theorem coe_hadamardIntAffineSubspaceEquiv_symm_apply (m : ℕ)
    (A : {A : AffineSubspace (ZMod 2) (Fin m → ZMod 2) //
      (A : Set (Fin m → ZMod 2)).Nonempty}) :
    ((hadamardIntAffineSubspaceEquiv m).symm A : EuclideanSpace ℝ (Fin m → ZMod 2)) =
      affineSubspacePoint A.1 A.2 := by rfl

end Prop1AndConverse

/-! ### Corollary 1: exact enumeration, explicit bounds, and `Θ((log n)^2)` asymptotics -/

section Corollary1

private noncomputable def affineSubspace_direction_eq_equiv_quotient (m : ℕ)
    (W : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    {A : AffineSubspace (ZMod 2) (Fin m → ZMod 2) //
      (A : Set (Fin m → ZMod 2)).Nonempty ∧ A.direction = W} ≃
      ((Fin m → ZMod 2) ⧸ W) where
  toFun A := Submodule.Quotient.mk A.2.1.some
  invFun q := Quotient.liftOn q
    (fun p ↦ ⟨AffineSubspace.mk' p W, AffineSubspace.mk'_nonempty p W,
      AffineSubspace.direction_mk' p W⟩)
    (fun p₁ p₂ hp ↦ Subtype.ext <| AffineSubspace.ext fun x ↦ by
      simp only [AffineSubspace.mem_mk', vsub_eq_sub]
      have hdiff : p₁ - p₂ ∈ W := (Submodule.quotientRel_def W).mp hp
      exact ⟨fun hx ↦ by simpa [sub_add_sub_cancel] using W.add_mem hx hdiff,
        fun hx ↦ by simpa [sub_add_sub_cancel] using W.add_mem hx (W.neg_mem hdiff)⟩)
  left_inv A := by
    rcases A with ⟨A, hA, rfl⟩
    exact Subtype.ext (AffineSubspace.mk'_eq hA.some_mem)
  right_inv q := by
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective W q
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk p
    rw [Submodule.Quotient.eq]
    have hmem : (AffineSubspace.mk'_nonempty p W).some ∈ AffineSubspace.mk' p W :=
      (AffineSubspace.mk'_nonempty p W).some_mem
    rwa [AffineSubspace.mem_mk', vsub_eq_sub] at hmem

private lemma card_affineSubspace_direction_eq (m : ℕ)
    (W : Submodule (ZMod 2) (Fin m → ZMod 2))
    [DecidablePred fun A : AffineSubspace (ZMod 2) (Fin m → ZMod 2) ↦
      (A : Set (Fin m → ZMod 2)).Nonempty ∧ A.direction = W] :
    (Finset.univ.filter fun A : AffineSubspace (ZMod 2) (Fin m → ZMod 2) ↦
      (A : Set (Fin m → ZMod 2)).Nonempty ∧ A.direction = W).card =
      2 ^ (m - Module.finrank (ZMod 2) W) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Nat.card_congr (affineSubspace_direction_eq_equiv_quotient m W)]
  have hfin : Module.finrank (ZMod 2) ((Fin m → ZMod 2) ⧸ W) +
      Module.finrank (ZMod 2) W = m := by
    have h := Submodule.finrank_quotient_add_finrank W; rwa [Module.finrank_fin_fun] at h
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  congr 1; omega

/-- Exact $q$-binomial enumeration of integer points in the Hadamard polytope:
`hadamardIntCard m 1 = ∑ k ∈ Finset.range (m + 1), 2 ^ (m - k) * qBinom 2 m k`. -/
theorem hadamardIntCard_one_eq_sum_qBinom (m : ℕ) :
    hadamardIntCard m 1 = ∑ k ∈ Finset.range (m + 1), 2 ^ (m - k) * qBinom 2 m k := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [hadamardIntCard_def, ← Nat.card_coe_set_eq, Nat.card_congr (hadamardIntAffineSubspaceEquiv m),
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_card_fiberwise
      (f := fun A : AffineSubspace (ZMod 2) (Fin m → ZMod 2) ↦ A.direction)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  have hfib_eq : ∀ W : Submodule (ZMod 2) (Fin m → ZMod 2),
      ((Finset.univ.filter fun A : AffineSubspace (ZMod 2) (Fin m → ZMod 2) ↦
          (A : Set (Fin m → ZMod 2)).Nonempty).filter (·.direction = W)).card =
        2 ^ (m - Module.finrank (ZMod 2) W) := fun W ↦ by
    rw [← card_affineSubspace_direction_eq m W]; congr 1; ext A; simp [and_comm]
  simp_rw [hfib_eq]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun W : Submodule (ZMod 2) (Fin m → ZMod 2) ↦ Module.finrank (ZMod 2) W)
    (t := Finset.range (m + 1)) (fun W _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      have hle := Submodule.finrank_le W; rwa [Module.finrank_fin_fun] at hle)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : ∑ W ∈ Finset.univ.filter (fun W : Submodule (ZMod 2) (Fin m → ZMod 2) ↦
        Module.finrank (ZMod 2) W = k), 2 ^ (m - Module.finrank (ZMod 2) W) =
      ∑ _W ∈ Finset.univ.filter (fun W : Submodule (ZMod 2) (Fin m → ZMod 2) ↦
        Module.finrank (ZMod 2) W = k), 2 ^ (m - k) :=
    Finset.sum_congr rfl fun W hW ↦ by rw [(Finset.mem_filter.mp hW).2]
  rw [hconst, Finset.sum_const, smul_eq_mul,
    Submodule.card_finrank_eq (F := ZMod 2) (V := Fin m → ZMod 2) k,
    ZMod.card, Module.finrank_fin_fun, mul_comm]

private lemma exp_two_le_sixteen : Real.exp 2 ≤ 16 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul : Real.exp (1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hle : Real.exp (1 / 2 : ℝ) * (1 / 2 : ℝ) ≤ 1 := by
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    linarith
  have h4 : (2 : ℝ) = ((4 : ℕ) : ℝ) * (1 / 2 : ℝ) := by norm_num
  conv_lhs => rw [h4, Real.exp_nat_mul]
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h2 4
  norm_num at hpow ⊢; exact hpow

private lemma mul_sub_le_middle' {m k : ℕ} (hk : k ≤ m) :
    k * (m - k) ≤ (m / 2) * (m - m / 2) := by
  have hm : m / 2 ≤ m := Nat.div_le_self m 2
  have h2m_le : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
  have hm_le : m ≤ 2 * (m / 2) + 1 := by omega
  zify [hk, hm]
  rcases le_or_gt k (m / 2) with hkm | hmk
  · nlinarith [show (0 : ℤ) ≤ (m / 2 : ℕ) - k by omega,
      show (0 : ℤ) ≤ (m : ℤ) - (m / 2 : ℕ) - k by omega]
  · nlinarith [show (0 : ℤ) ≤ (k : ℤ) - (m / 2 : ℕ) by omega,
      show (0 : ℤ) ≤ (k : ℤ) + (m / 2 : ℕ) - m by omega]

/-- Explicit paper upper bound (`main.tex:304`) for all `m : ℕ`:
`hadamardIntCard m 1 ≤ (m + 1) * 2 ^ (m + 4 * m ^ 2)`. -/
theorem hadamardIntCard_one_le_paper_bound (m : ℕ) :
    hadamardIntCard m 1 ≤ (m + 1) * 2 ^ (m + 4 * m ^ 2) := by
  rw [hadamardIntCard_one_eq_sum_qBinom]
  have hterm : ∀ k ∈ Finset.range (m + 1), 2 ^ (m - k) * qBinom 2 m k ≤ 2 ^ (m + 4 * m ^ 2) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hq : qBinom 2 m k ≤ 2 ^ (4 * m ^ 2) := by
      rcases eq_or_ne m 0 with rfl | hm0
      · obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkm; simp
      · exact_mod_cast (by
          have h1 := natCast_qBinom_le_qBinomConst_mul_pow (q := 2) (by decide) hkm
          have h2 : qBinomConst 2 ≤ (2 : ℝ) ^ 4 := by
            have := qBinomConst_two_le_exp_two.trans exp_two_le_sixteen
            norm_num at this ⊢; exact this
          have h3 : (2 : ℝ) ^ (k * (m - k)) ≤ (2 : ℝ) ^ ((m / 2) * (m - m / 2)) :=
            pow_le_pow_right₀ (by norm_num) (mul_sub_le_middle' hkm)
          have hexp : 4 + (m / 2) * (m - m / 2) ≤ 4 * m ^ 2 := by
            rcases Nat.lt_or_ge m 2 with hm1 | hm2
            · obtain rfl : m = 1 := by omega
              norm_num
            · have hmid : (m / 2) * (m - m / 2) ≤ m ^ 2 :=
                (Nat.mul_le_mul (Nat.div_le_self m 2) (Nat.sub_le m _)).trans (sq m).symm.le
              have h4 : 4 ≤ m ^ 2 := by nlinarith
              nlinarith
          calc ((qBinom 2 m k : ℕ) : ℝ) ≤ qBinomConst 2 * (2 : ℝ) ^ (k * (m - k)) := h1
            _ ≤ (2 : ℝ) ^ 4 * (2 : ℝ) ^ ((m / 2) * (m - m / 2)) :=
                mul_le_mul h2 h3 (by positivity) (by positivity)
            _ = (2 : ℝ) ^ (4 + (m / 2) * (m - m / 2)) := (pow_add (2 : ℝ) _ _).symm
            _ ≤ (2 : ℝ) ^ (4 * m ^ 2) := pow_le_pow_right₀ (by norm_num) hexp :
          ((qBinom 2 m k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (4 * m ^ 2))
    calc 2 ^ (m - k) * qBinom 2 m k ≤ 2 ^ m * 2 ^ (4 * m ^ 2) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.sub_le m k)) hq
      _ = 2 ^ (m + 4 * m ^ 2) := (pow_add 2 _ _).symm
  calc ∑ k ∈ Finset.range (m + 1), 2 ^ (m - k) * qBinom 2 m k
      ≤ ∑ _k ∈ Finset.range (m + 1), 2 ^ (m + 4 * m ^ 2) := Finset.sum_le_sum hterm
    _ = (m + 1) * 2 ^ (m + 4 * m ^ 2) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Explicit lower bound for all `m : ℕ`:
`(2 : ℝ) ^ ((m : ℝ) ^ 2 / 4) ≤ (hadamardIntCard m 1 : ℝ)`. -/
theorem le_hadamardIntCard_one (m : ℕ) :
    (2 : ℝ) ^ ((m : ℝ) ^ 2 / 4) ≤ (hadamardIntCard m 1 : ℝ) := by
  have hm_half : m / 2 ≤ m := Nat.div_le_self m 2
  have hnat_exp : m ^ 2 ≤ 4 * ((m / 2 + 1) * (m - m / 2)) := by
    have h2m : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
    have hm2 : m ≤ 2 * (m / 2) + 1 := by omega
    zify [hm_half]
    rcases (by omega : (m : ℤ) - 2 * (m / 2 : ℕ) = 0 ∨ (m : ℤ) - 2 * (m / 2 : ℕ) = 1) with h | h <;>
      nlinarith
  have hexp_real : (m : ℝ) ^ 2 / 4 ≤ (((m / 2 + 1) * (m - m / 2) : ℕ) : ℝ) := by
    have hreal : (m : ℝ) ^ 2 ≤ (4 : ℝ) * (((m / 2 + 1) * (m - m / 2) : ℕ) : ℝ) := by
      exact_mod_cast hnat_exp
    linarith
  have hrpow : (2 : ℝ) ^ ((m : ℝ) ^ 2 / 4) ≤ (2 : ℝ) ^ (((m / 2 + 1) * (m - m / 2) : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_real
  rw [Real.rpow_natCast] at hrpow
  have hmid_mul : (2 : ℝ) ^ ((m / 2 + 1) * (m - m / 2)) =
      (2 : ℝ) ^ (m - m / 2) * (2 : ℝ) ^ ((m / 2) * (m - m / 2)) := by
    rw [add_mul, one_mul, add_comm ((m / 2) * _), pow_add]
  have hq_lb : (2 : ℝ) ^ ((m / 2) * (m - m / 2)) ≤ ((qBinom 2 m (m / 2) : ℕ) : ℝ) :=
    natCast_pow_mul_sub_le_qBinom (q := 2) (by decide) hm_half
  have hsingle : 2 ^ (m - m / 2) * qBinom 2 m (m / 2) ≤ hadamardIntCard m 1 := by
    rw [hadamardIntCard_one_eq_sum_qBinom]
    exact Finset.single_le_sum (f := fun k ↦ 2 ^ (m - k) * qBinom 2 m k)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm_half))
  calc (2 : ℝ) ^ ((m : ℝ) ^ 2 / 4) ≤ (2 : ℝ) ^ ((m / 2 + 1) * (m - m / 2)) := hrpow
    _ = (2 : ℝ) ^ (m - m / 2) * (2 : ℝ) ^ ((m / 2) * (m - m / 2)) := hmid_mul
    _ ≤ (2 : ℝ) ^ (m - m / 2) * ((qBinom 2 m (m / 2) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hq_lb (by positivity)
    _ ≤ (hadamardIntCard m 1 : ℝ) := by exact_mod_cast hsingle

private lemma nat_succ_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih => have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide); rw [pow_succ']; omega

private lemma hadamardIntCard_one_le_two_pow_six_sq (m : ℕ) :
    hadamardIntCard m 1 ≤ 2 ^ (6 * m ^ 2) := by
  have hm_sq : m ≤ m ^ 2 := by
    rcases eq_or_ne m 0 with rfl | _
    · norm_num
    · exact Nat.le_self_pow (by decide : 2 ≠ 0) m
  calc hadamardIntCard m 1 ≤ (m + 1) * 2 ^ (m + 4 * m ^ 2) := hadamardIntCard_one_le_paper_bound m
    _ ≤ 2 ^ m * 2 ^ (m + 4 * m ^ 2) := Nat.mul_le_mul_right _ (nat_succ_le_two_pow m)
    _ = 2 ^ (2 * m + 4 * m ^ 2) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ (6 * m ^ 2) := Nat.pow_le_pow_right (by decide) (by omega)

/-- **Corollary 1 (`cor1`, universal explicit bounds)**: for ALL `m : ℕ` (including `m = 0`),
`hadamardIntCard m 1` satisfies explicit two-sided bounds in both `Real.logb 2` and `Real.log`
forms matching $n^{\Theta(\log n)}$ ($n = 2^m$). -/
theorem cor1_hadamardIntCard_bounds (m : ℕ) :
    ((2 ^ m : ℝ) ^ (Real.logb 2 (2 ^ m) / 4) ≤ (hadamardIntCard m 1 : ℝ) ∧
      (hadamardIntCard m 1 : ℝ) ≤ (2 ^ m : ℝ) ^ (6 * Real.logb 2 (2 ^ m))) ∧
    ((2 ^ m : ℝ) ^ ((1 / (4 * Real.log 2)) * Real.log (2 ^ m)) ≤ (hadamardIntCard m 1 : ℝ) ∧
      (hadamardIntCard m 1 : ℝ) ≤ (2 ^ m : ℝ) ^ ((6 / Real.log 2) * Real.log (2 ^ m))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb : Real.logb 2 ((2 : ℝ) ^ m) = (m : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hlog : Real.log ((2 : ℝ) ^ m) = (m : ℝ) * Real.log 2 := Real.log_pow 2 m
  have hrpow_lb : (2 ^ m : ℝ) ^ (Real.logb 2 (2 ^ m) / 4) = (2 : ℝ) ^ ((m : ℝ) ^ 2 / 4) := by
    rw [hlogb, ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have hrpow_ub : (2 ^ m : ℝ) ^ (6 * Real.logb 2 (2 ^ m)) = ((2 ^ (6 * m ^ 2) : ℕ) : ℝ) := by
    rw [hlogb, ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num)]
    have hexp : (m : ℝ) * (6 * (m : ℝ)) = ((6 * m ^ 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]; norm_cast
  have hcoeff_lb : (1 / (4 * Real.log 2)) * Real.log (2 ^ m) = Real.logb 2 (2 ^ m) / 4 := by
    rw [hlog, hlogb]; field_simp [hlog2_pos.ne']
  have hcoeff_ub : (6 / Real.log 2) * Real.log (2 ^ m) = 6 * Real.logb 2 (2 ^ m) := by
    rw [hlog, hlogb]; field_simp [hlog2_pos.ne']
  have hlb : (2 ^ m : ℝ) ^ (Real.logb 2 (2 ^ m) / 4) ≤ (hadamardIntCard m 1 : ℝ) := by
    rw [hrpow_lb]; exact le_hadamardIntCard_one m
  have hub : (hadamardIntCard m 1 : ℝ) ≤ (2 ^ m : ℝ) ^ (6 * Real.logb 2 (2 ^ m)) := by
    rw [hrpow_ub]; exact_mod_cast hadamardIntCard_one_le_two_pow_six_sq m
  refine ⟨⟨hlb, hub⟩, ?_⟩
  rw [hcoeff_lb, hcoeff_ub]; exact ⟨hlb, hub⟩

/-- **Corollary 1 (`cor1`, Asymptotic $\Theta$)**:
$\log |P_{\mathrm{Had}} \cap \mathbb{Z}^n| = \Theta((\log n)^2)$ as $m \to \infty$ ($n = 2^m$). -/
theorem cor1_hadamardIntCard_isTheta :
    (fun m : ℕ ↦ Real.log (hadamardIntCard m 1 : ℝ)) =Θ[Filter.atTop]
      (fun m : ℕ ↦ (Real.log (2 ^ m : ℝ)) ^ 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_card_nonneg : ∀ m : ℕ, 0 ≤ Real.log (hadamardIntCard m 1 : ℝ) := fun m ↦
    Real.log_nonneg (by exact_mod_cast one_le_hadamardIntCard m 1)
  have hbounds_log : ∀ m : ℕ,
      (1 / (4 * Real.log 2)) * (Real.log (2 ^ m : ℝ)) ^ 2 ≤ Real.log (hadamardIntCard m 1 : ℝ) ∧
      Real.log (hadamardIntCard m 1 : ℝ) ≤ (6 / Real.log 2) * (Real.log (2 ^ m : ℝ)) ^ 2 := by
    intro m
    have hcard_pos : (0 : ℝ) < (hadamardIntCard m 1 : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_hadamardIntCard m 1)
    have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    have hcor := (cor1_hadamardIntCard_bounds m).2
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos h2m_pos _) hcor.1
    have h2 := Real.log_le_log hcard_pos hcor.2
    rw [Real.log_rpow h2m_pos] at h1 h2
    exact ⟨by ring_nf at h1 ⊢; linarith, by ring_nf at h2 ⊢; linarith⟩
  refine ⟨?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound (6 / Real.log 2) ?_
    filter_upwards with m
    rw [Real.norm_of_nonneg (hlog_card_nonneg m), Real.norm_of_nonneg (sq_nonneg _)]
    exact (hbounds_log m).2
  · refine Asymptotics.IsBigO.of_bound (4 * Real.log 2) ?_
    filter_upwards with m
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (hlog_card_nonneg m)]
    calc (Real.log (2 ^ m : ℝ)) ^ 2
        = (4 * Real.log 2) * ((1 / (4 * Real.log 2)) * (Real.log (2 ^ m : ℝ)) ^ 2) := by
          field_simp [hlog2_pos.ne']
      _ ≤ (4 * Real.log 2) * Real.log (hadamardIntCard m 1 : ℝ) :=
          mul_le_mul_of_nonneg_left (hbounds_log m).1 (by positivity)

end Corollary1

/-! ### Concrete non-vacuity witnesses at `m = 1` and `m = 2` -/

section ConcreteWitnesses

/-- Concrete enumeration witness at `m = 1`: `hadamardIntCard 1 1 = 3`
(`2` vertices and their midpoint `(1, 0)`). -/
theorem hadamardIntCard_one_one : hadamardIntCard 1 1 = 3 := by
  rw [hadamardIntCard_one_eq_sum_qBinom, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [qBinom_succ_succ]

/-- Concrete enumeration witness at `m = 2`: `hadamardIntCard 2 1 = 11` (`4` points, `6` lines,
and `1` full plane in `F_2^2`). -/
theorem hadamardIntCard_two_one : hadamardIntCard 2 1 = 11 := by
  rw [hadamardIntCard_one_eq_sum_qBinom, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  norm_num [qBinom_succ_succ]

end ConcreteWitnesses

end Papers.arxiv_2510_16481
