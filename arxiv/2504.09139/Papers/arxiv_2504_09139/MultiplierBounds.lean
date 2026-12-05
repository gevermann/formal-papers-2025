module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Yu. Osipenko, "Exact inequalities and
   optimal recovery by inaccurate information", arXiv:2504.09139,
   https://arxiv.org/abs/2504.09139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.ConjExponents
public import Papers.arxiv_2504_09139.ConvexHull
public import Papers.arxiv_2504_09139.Defs
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Active Simplex Indices, Multiplier Conditions, and Lower Bounds

This module develops the active-index combinatorics, simplex multiplier consistency and norm-bound
conditions, $L_\infty(\mathbb{R}^d)$ regularity deductions, and ball test-function lower bounds
used in the optimal recovery of weighted multiplier operators on $L_p(\mathbb{R}^d)$.

## Main declarations

* `Papers.arxiv_2504_09139.activeObsIndices`, `Papers.arxiv_2504_09139.simplexObsIndices`, and
  `Papers.arxiv_2504_09139.simplexTailIndices`: the active observed index set
  $M = \{j_1, \ldots, j_l\} \cap \{1, \ldots, m\}$ and the partition of `Fin l`.
* `Papers.arxiv_2504_09139.IsMultiplierConsistency`,
  `Papers.arxiv_2504_09139.IsMultiplierBound`,
  `Papers.arxiv_2504_09139.memLp_top_of_isMultiplierBound`, and
  `Papers.arxiv_2504_09139.memLp_top_obs_of_isMultiplierBound`: multiplier consistency and
  norm-bound predicates across $p = 1$, $1 < p < \infty$, and $p = \infty$.
* `Papers.arxiv_2504_09139.le_supTargetNorm_subfamily_weightOp` and
  `Papers.arxiv_2504_09139.le_supTargetNorm_weightOp_exp_neg_upperEnvelope`: lower bound for the
  extremal problem via Euclidean ball indicator test functions.

## Source correspondence

* Section 2 (active observed index set and simplex partition): `activeObsIndices`,
  `simplexObsIndices`, `simplexTailIndices`.
* Section 2 (simplex multiplier consistency and norm bounds): `IsMultiplierConsistency`,
  `IsMultiplierBound`, `isMultiplierBound_one_iff_sup'`, `memLp_top_of_isMultiplierBound`.
* Section 2 (lower bound via ball indicator test functions):
  `le_supTargetNorm_subfamily_weightOp`, `le_supTargetNorm_weightOp_exp_neg_upperEnvelope`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_09139

/-! ### Active Observed Indices and Simplex Partition -/

section ActiveIndices

/-- Active observed index set $M = \{j_1, \ldots, j_l\} \cap \{1, \ldots, m\}$. -/
def activeObsIndices {N m l : ℕ} (hm : m ≤ N) (idx : Fin l ↪ Fin N) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ Fin.castLE hm i ∈ Finset.univ.map idx

/-- Definitional expansion of `activeObsIndices`. -/
theorem activeObsIndices_def {N m l : ℕ} (hm : m ≤ N) (idx : Fin l ↪ Fin N) :
    activeObsIndices hm idx =
      Finset.univ.filter fun i : Fin m ↦ Fin.castLE hm i ∈ Finset.univ.map idx := by rfl

/-- Membership characterization for `activeObsIndices`. -/
@[simp, grind =]
theorem mem_activeObsIndices_iff {N m l : ℕ} {hm : m ≤ N} {idx : Fin l ↪ Fin N} {i : Fin m} :
    i ∈ activeObsIndices hm idx ↔ ∃ s : Fin l, idx s = Fin.castLE hm i := by
  simp [activeObsIndices]

/-- Simplex indices `s : Fin l` falling in the observed block `(idx s).1 < m`. -/
def simplexObsIndices (m : ℕ) {N l : ℕ} (idx : Fin l ↪ Fin N) : Finset (Fin l) :=
  Finset.univ.filter fun s : Fin l ↦ (idx s).1 < m

/-- Definitional expansion of `simplexObsIndices`. -/
theorem simplexObsIndices_def (m : ℕ) {N l : ℕ} (idx : Fin l ↪ Fin N) :
    simplexObsIndices m idx = Finset.univ.filter fun s : Fin l ↦ (idx s).1 < m := by rfl

/-- Membership characterization for `simplexObsIndices`. -/
@[simp, grind =]
theorem mem_simplexObsIndices_iff {m N l : ℕ} {idx : Fin l ↪ Fin N} {s : Fin l} :
    s ∈ simplexObsIndices m idx ↔ (idx s).1 < m := by simp [simplexObsIndices]

/-- Equivalence between `s ∈ simplexObsIndices m idx` and `∃ i : Fin m, Fin.castLE hm i = idx s`.
-/
theorem mem_simplexObsIndices_iff_exists {N m l : ℕ} (hm : m ≤ N) {idx : Fin l ↪ Fin N}
    {s : Fin l} :
    s ∈ simplexObsIndices m idx ↔ ∃ i : Fin m, Fin.castLE hm i = idx s := by
  rw [mem_simplexObsIndices_iff]
  exact ⟨fun hs ↦ ⟨⟨(idx s).1, hs⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩

/-- Simplex indices `s : Fin l` falling in the tail constraint block `m ≤ (idx s).1`. -/
def simplexTailIndices (m : ℕ) {N l : ℕ} (idx : Fin l ↪ Fin N) : Finset (Fin l) :=
  Finset.univ.filter fun s : Fin l ↦ m ≤ (idx s).1

/-- Definitional expansion of `simplexTailIndices`. -/
theorem simplexTailIndices_def (m : ℕ) {N l : ℕ} (idx : Fin l ↪ Fin N) :
    simplexTailIndices m idx = Finset.univ.filter fun s : Fin l ↦ m ≤ (idx s).1 := by rfl

/-- Membership characterization for `simplexTailIndices`. -/
@[simp, grind =]
theorem mem_simplexTailIndices_iff {m N l : ℕ} {idx : Fin l ↪ Fin N} {s : Fin l} :
    s ∈ simplexTailIndices m idx ↔ m ≤ (idx s).1 := by simp [simplexTailIndices]

/-- `simplexObsIndices m idx` and `simplexTailIndices m idx` are disjoint. -/
theorem disjoint_simplexObsIndices_simplexTailIndices (m : ℕ) {N l : ℕ} (idx : Fin l ↪ Fin N) :
    Disjoint (simplexObsIndices m idx) (simplexTailIndices m idx) := by
  rw [Finset.disjoint_left]
  intro s hs₁ hs₂
  rw [mem_simplexObsIndices_iff] at hs₁
  rw [mem_simplexTailIndices_iff] at hs₂
  omega

/-- `simplexObsIndices m idx` and `simplexTailIndices m idx` partition `Fin l`. -/
theorem simplexObsIndices_union_simplexTailIndices (m : ℕ) {N l : ℕ} (idx : Fin l ↪ Fin N) :
    simplexObsIndices m idx ∪ simplexTailIndices m idx = Finset.univ := by
  ext s
  simp only [Finset.mem_union, mem_simplexObsIndices_iff, mem_simplexTailIndices_iff,
    Finset.mem_univ, iff_true]
  exact lt_or_ge (idx s).1 m

/-- Partition of a sum over `Fin l` into observed and tail simplex indices. -/
theorem sum_simplexObsIndices_add_tail {M : Type*} [AddCommMonoid M] (m : ℕ) {N l : ℕ}
    (idx : Fin l ↪ Fin N) (f : Fin l → M) :
    (∑ s ∈ simplexObsIndices m idx, f s) + (∑ s ∈ simplexTailIndices m idx, f s) =
      ∑ s : Fin l, f s := by
  rw [← Finset.sum_union (disjoint_simplexObsIndices_simplexTailIndices m idx),
    simplexObsIndices_union_simplexTailIndices]

/-- `activeObsIndices hm idx` is empty iff every active simplex index satisfies `m ≤ (idx s).1`. -/
theorem activeObsIndices_eq_empty_iff {N m l : ℕ} (hm : m ≤ N) (idx : Fin l ↪ Fin N) :
    activeObsIndices hm idx = ∅ ↔ ∀ s : Fin l, m ≤ (idx s).1 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro hemp s
    by_contra hlt
    push Not at hlt
    exact hemp ⟨(idx s).1, hlt⟩ (mem_activeObsIndices_iff.mpr ⟨s, rfl⟩)
  · intro htail i hi
    obtain ⟨s, hs⟩ := mem_activeObsIndices_iff.mp hi
    exact (htail s).not_gt (hs ▸ i.2)

/-- Reindexing a sum over `activeObsIndices hm idx` to `simplexObsIndices m idx`. -/
theorem sum_activeObsIndices_eq_sum_simplexObsIndices {M : Type*} [AddCommMonoid M] {N m l : ℕ}
    (hm : m ≤ N) (idx : Fin l ↪ Fin N) (g : Fin m → M) (g_simp : Fin l → M)
    (hagree : ∀ (s : Fin l) (i : Fin m), Fin.castLE hm i = idx s → g i = g_simp s) :
    ∑ i ∈ activeObsIndices hm idx, g i = ∑ s ∈ simplexObsIndices m idx, g_simp s := by
  symm
  refine Finset.sum_bij (fun s hs ↦ (⟨(idx s).1, mem_simplexObsIndices_iff.mp hs⟩ : Fin m))
    (fun s _ ↦ mem_activeObsIndices_iff.mpr ⟨s, rfl⟩)
    (fun _ _ _ _ heq ↦ idx.injective (Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq)))
    ?_ (fun s hs ↦ (hagree s ⟨(idx s).1, mem_simplexObsIndices_iff.mp hs⟩ rfl).symm)
  intro i hi
  obtain ⟨s, hs⟩ := mem_activeObsIndices_iff.mp hi
  exact ⟨s, mem_simplexObsIndices_iff.mpr (hs ▸ i.2), Fin.ext (by simp [hs])⟩

end ActiveIndices

/-! ### Simplex Multiplier Consistency and Norm-Bound Conditions -/

section MultiplierConditions

/-- Almost-everywhere simplex multiplier consistency condition
$\sum_{s=1}^l \varphi^{\alpha^{j_s}}(\xi) a_{j_s}(\xi) = \varphi^{\alpha^0}(\xi)$. -/
def IsMultiplierConsistency {k d N l : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin N → Fin k → ℝ) (α₀ : Fin k → ℝ) (idx : Fin l ↪ Fin N)
    (a_simp : Fin l → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ᵐ ξ ∂volume, ∑ s : Fin l, weightProd φ (α (idx s)) ξ * a_simp s ξ = weightProd φ α₀ ξ

/-- Definitional expansion of `IsMultiplierConsistency`. -/
theorem isMultiplierConsistency_def {k d N l : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin N → Fin k → ℝ) (α₀ : Fin k → ℝ) (idx : Fin l ↪ Fin N)
    (a_simp : Fin l → EuclideanSpace ℝ (Fin d) → ℂ) :
    IsMultiplierConsistency φ α α₀ idx a_simp ↔
      ∀ᵐ ξ ∂volume, ∑ s : Fin l, weightProd φ (α (idx s)) ξ * a_simp s ξ = weightProd φ α₀ ξ := by
  rfl

/-- Equivalence characterization of `IsMultiplierConsistency`. -/
@[simp, grind =]
theorem isMultiplierConsistency_iff {k d N l : ℕ} {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ}
    {α : Fin N → Fin k → ℝ} {α₀ : Fin k → ℝ} {idx : Fin l ↪ Fin N}
    {a_simp : Fin l → EuclideanSpace ℝ (Fin d) → ℂ} :
    IsMultiplierConsistency φ α α₀ idx a_simp ↔
      ∀ᵐ ξ ∂volume, ∑ s : Fin l, weightProd φ (α (idx s)) ξ * a_simp s ξ = weightProd φ α₀ ξ := by
  rfl

/-- Almost-everywhere simplex multiplier norm bound across $p = 1$, $1 < p < \infty$, and
$p = \infty$. -/
def IsMultiplierBound (p : ℝ≥0∞) {d N l : ℕ} (δ : Fin N → ℝ) (S₀ : ℝ)
    (idx : Fin l ↪ Fin N) (θ : Fin l → ℝ)
    (a_simp : Fin l → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  if p = 1 then
    ∀ᵐ ξ ∂volume, ∀ s : Fin l, δ (idx s) * ‖a_simp s ξ‖ / θ s ≤ Real.exp (-S₀)
  else if p = ∞ then
    ∀ᵐ ξ ∂volume, ∑ s : Fin l, ‖a_simp s ξ‖ * δ (idx s) ≤ Real.exp (-S₀)
  else
    let p_real := p.toReal
    let p' := p_real.conjExponent
    ∀ᵐ ξ ∂volume,
      ∑ s : Fin l, δ (idx s) ^ p' * ‖a_simp s ξ‖ ^ p' / θ s ^ (p' / p_real) ≤
        Real.exp (-p' * S₀)

/-- Definitional expansion of `IsMultiplierBound`. -/
theorem isMultiplierBound_def (p : ℝ≥0∞) {d N l : ℕ} (δ : Fin N → ℝ) (S₀ : ℝ)
    (idx : Fin l ↪ Fin N) (θ : Fin l → ℝ)
    (a_simp : Fin l → EuclideanSpace ℝ (Fin d) → ℂ) :
    IsMultiplierBound p δ S₀ idx θ a_simp ↔
      if p = 1 then
        ∀ᵐ ξ ∂volume, ∀ s : Fin l, δ (idx s) * ‖a_simp s ξ‖ / θ s ≤ Real.exp (-S₀)
      else if p = ∞ then
        ∀ᵐ ξ ∂volume, ∑ s : Fin l, ‖a_simp s ξ‖ * δ (idx s) ≤ Real.exp (-S₀)
      else
        let p_real := p.toReal
        let p' := p_real.conjExponent
        ∀ᵐ ξ ∂volume,
          ∑ s : Fin l, δ (idx s) ^ p' * ‖a_simp s ξ‖ ^ p' / θ s ^ (p' / p_real) ≤
            Real.exp (-p' * S₀) := by rfl

/-- Characterization of `IsMultiplierBound` at $p = 1$. -/
@[simp, grind =]
theorem isMultiplierBound_one_iff {d N l : ℕ} {δ : Fin N → ℝ} {S₀ : ℝ}
    {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    {a_simp : Fin l → EuclideanSpace ℝ (Fin d) → ℂ} :
    IsMultiplierBound 1 δ S₀ idx θ a_simp ↔
      ∀ᵐ ξ ∂volume, ∀ s : Fin l, δ (idx s) * ‖a_simp s ξ‖ / θ s ≤ Real.exp (-S₀) := by
  simp [IsMultiplierBound]

/-- Equivalence of `IsMultiplierBound 1` with the `Finset.sup'` formulation when $1 \le l$. -/
theorem isMultiplierBound_one_iff_sup' {d N l : ℕ} (hl : 1 ≤ l) (δ : Fin N → ℝ) (S₀ : ℝ)
    (idx : Fin l ↪ Fin N) (θ : Fin l → ℝ)
    (a_simp : Fin l → EuclideanSpace ℝ (Fin d) → ℂ) :
    IsMultiplierBound 1 δ S₀ idx θ a_simp ↔
      ∀ᵐ ξ ∂volume,
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hl⟩⟩)
          (fun s : Fin l ↦ δ (idx s) * ‖a_simp s ξ‖ / θ s) ≤ Real.exp (-S₀) := by
  rw [isMultiplierBound_one_iff]
  exact eventually_congr (Eventually.of_forall fun ξ ↦ by simp [Finset.sup'_le_iff])

/-- Characterization of `IsMultiplierBound` at $p = \infty$. -/
@[simp, grind =]
theorem isMultiplierBound_top_iff {d N l : ℕ} {δ : Fin N → ℝ} {S₀ : ℝ}
    {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    {a_simp : Fin l → EuclideanSpace ℝ (Fin d) → ℂ} :
    IsMultiplierBound ∞ δ S₀ idx θ a_simp ↔
      ∀ᵐ ξ ∂volume, ∑ s : Fin l, ‖a_simp s ξ‖ * δ (idx s) ≤ Real.exp (-S₀) := by
  simp [IsMultiplierBound]

/-- Characterization of `IsMultiplierBound` for $1 < p < \infty$ with Hölder conjugate $q$. -/
theorem isMultiplierBound_of_one_lt_of_lt_top {p : ℝ≥0∞} (hp₁ : 1 < p) (hp_top : p ≠ ∞)
    {q : ℝ} (hpq : p.toReal.HolderConjugate q) {d N l : ℕ} {δ : Fin N → ℝ} {S₀ : ℝ}
    {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    {a_simp : Fin l → EuclideanSpace ℝ (Fin d) → ℂ} :
    IsMultiplierBound p δ S₀ idx θ a_simp ↔
      ∀ᵐ ξ ∂volume,
        ∑ s : Fin l, δ (idx s) ^ q * ‖a_simp s ξ‖ ^ q / θ s ^ (q / p.toReal) ≤
          Real.exp (-q * S₀) := by
  simp only [IsMultiplierBound, hp₁.ne', hp_top, ↓reduceIte, hpq.conjExponent_eq]

/-- Characterization of `IsMultiplierBound` at $p = 2$. -/
@[simp, grind =]
theorem isMultiplierBound_two_iff {d N l : ℕ} {δ : Fin N → ℝ} {S₀ : ℝ}
    {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    {a_simp : Fin l → EuclideanSpace ℝ (Fin d) → ℂ} :
    IsMultiplierBound 2 δ S₀ idx θ a_simp ↔
      ∀ᵐ ξ ∂volume,
        ∑ s : Fin l, δ (idx s) ^ 2 * ‖a_simp s ξ‖ ^ 2 / θ s ≤ Real.exp (-2 * S₀) := by
  have hp2 : ((2 : ℝ≥0∞).toReal).HolderConjugate 2 := by simpa using Real.HolderConjugate.two_two
  rw [isMultiplierBound_of_one_lt_of_lt_top ENNReal.one_lt_two ENNReal.ofNat_ne_top hp2]
  simp

/-- Almost-everywhere uniform real norm bound on `a_simp s` deduced from `IsMultiplierBound`. -/
private lemma ae_norm_le_of_isMultiplierBound {p : ℝ≥0∞} [Fact (1 ≤ p)] {d N l : ℕ}
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {S₀ : ℝ} {idx : Fin l ↪ Fin N}
    {θ : Fin l → ℝ} (hθ : ∀ s, 0 < θ s)
    {a_simp : Fin l → EuclideanSpace ℝ (Fin d) → ℂ}
    (hbound : IsMultiplierBound p δ S₀ idx θ a_simp) (s : Fin l) :
    ∃ C : ℝ, ∀ᵐ ξ ∂volume, ‖a_simp s ξ‖ ≤ C := by
  have hp_ge : 1 ≤ p := Fact.out
  rcases eq_or_lt_of_le hp_ge with rfl | hp_gt
  · refine ⟨Real.exp (-S₀) * θ s / δ (idx s), ?_⟩
    filter_upwards [isMultiplierBound_one_iff.mp hbound] with ξ hξ
    have h1 : ‖a_simp s ξ‖ * δ (idx s) ≤ Real.exp (-S₀) * θ s := by
      linarith [(div_le_iff₀ (hθ s)).mp (hξ s)]
    exact (le_div_iff₀ (hδ (idx s))).mpr h1
  · rcases eq_or_ne p ∞ with rfl | hp_top
    · refine ⟨Real.exp (-S₀) / δ (idx s), ?_⟩
      filter_upwards [isMultiplierBound_top_iff.mp hbound] with ξ hξ
      have hs : ‖a_simp s ξ‖ * δ (idx s) ≤ Real.exp (-S₀) :=
        (Finset.single_le_sum (fun t _ ↦ mul_nonneg (norm_nonneg (a_simp t ξ)) (hδ (idx t)).le)
          (Finset.mem_univ s)).trans hξ
      exact (le_div_iff₀ (hδ (idx s))).mpr hs
    · have hp_real : 1 < p.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp_gt
      let q : ℝ := p.toReal.conjExponent
      have hpq : p.toReal.HolderConjugate q := Real.HolderConjugate.conjExponent hp_real
      have hq_pos : 0 < q := hpq.symm.pos
      let B : ℝ := Real.exp (-q * S₀) * θ s ^ (q / p.toReal) / δ (idx s) ^ q
      refine ⟨B ^ q⁻¹, ?_⟩
      filter_upwards [(isMultiplierBound_of_one_lt_of_lt_top hp_gt hp_top hpq).mp hbound]
        with ξ hξ
      have hterm_nn : ∀ t : Fin l,
          0 ≤ δ (idx t) ^ q * ‖a_simp t ξ‖ ^ q / θ t ^ (q / p.toReal) := fun t ↦
        div_nonneg (mul_nonneg (Real.rpow_nonneg (hδ (idx t)).le _)
          (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg (hθ t).le _)
      have hs := (Finset.single_le_sum (fun t _ ↦ hterm_nn t) (Finset.mem_univ s)).trans hξ
      have hpow_le : ‖a_simp s ξ‖ ^ q ≤ B := by
        have h1 : ‖a_simp s ξ‖ ^ q * δ (idx s) ^ q ≤
            Real.exp (-q * S₀) * θ s ^ (q / p.toReal) := by
          linarith [(div_le_iff₀ (Real.rpow_pos_of_pos (hθ s) _)).mp hs]
        exact (le_div_iff₀ (Real.rpow_pos_of_pos (hδ (idx s)) _)).mpr h1
      have h_eq : (‖a_simp s ξ‖ ^ q) ^ q⁻¹ = ‖a_simp s ξ‖ := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hq_pos.ne', Real.rpow_one]
      rw [← h_eq]
      exact Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow_le (inv_pos.mpr hq_pos).le

/-- Measurable simplex multipliers satisfying `IsMultiplierBound` belong to
$L_\infty(\mathbb{R}^d)$. -/
theorem memLp_top_of_isMultiplierBound {p : ℝ≥0∞} [Fact (1 ≤ p)] {d N l : ℕ}
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {S₀ : ℝ} {idx : Fin l ↪ Fin N}
    {θ : Fin l → ℝ} (hθ : ∀ s, 0 < θ s)
    {a_simp : Fin l → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_meas : ∀ s, AEStronglyMeasurable (a_simp s) volume)
    (hbound : IsMultiplierBound p δ S₀ idx θ a_simp) (s : Fin l) :
    MemLp (a_simp s) ∞ volume := by
  obtain ⟨C, hC⟩ := ae_norm_le_of_isMultiplierBound hδ hθ hbound s
  exact memLp_top_of_bound (ha_meas s) C hC

/-- Observed multipliers agreeing a.e. on `activeObsIndices hm idx` with a family satisfying
`IsMultiplierBound` belong to $L_\infty(\mathbb{R}^d)$. -/
theorem memLp_top_obs_of_isMultiplierBound {p : ℝ≥0∞} [Fact (1 ≤ p)] {d N m l : ℕ}
    {hm : m ≤ N} {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {S₀ : ℝ} {idx : Fin l ↪ Fin N}
    {θ : Fin l → ℝ} (hθ : ∀ s, 0 < θ s)
    {a_simp : Fin l → EuclideanSpace ℝ (Fin d) → ℂ}
    (hbound : IsMultiplierBound p δ S₀ idx θ a_simp)
    {a : Fin m → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_meas : ∀ i ∈ activeObsIndices hm idx, AEStronglyMeasurable (a i) volume)
    (ha_agree : ∀ (s : Fin l) (i : Fin m), Fin.castLE hm i = idx s → a i =ᵐ[volume] a_simp s) :
    ∀ i ∈ activeObsIndices hm idx, MemLp (a i) ∞ volume := by
  intro i hi
  obtain ⟨s, hs⟩ := mem_activeObsIndices_iff.mp hi
  obtain ⟨C, hC⟩ := ae_norm_le_of_isMultiplierBound hδ hθ hbound s
  refine memLp_top_of_bound (ha_meas i hi) C ?_
  filter_upwards [ha_agree s i hs.symm, hC] with ξ hξ_eq hξ_le
  rwa [hξ_eq]

end MultiplierConditions

/-! ### Lower Bound via Ball Indicator Test Functions -/

section LowerBound

private lemma nonneg_of_mem_convexHull_range {k l : ℕ} {β : Fin l → Fin k → ℝ}
    (hβ : ∀ s r, 0 ≤ β s r) {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range β)) :
    ∀ r : Fin k, 0 ≤ α₀ r := by
  obtain ⟨w, hw₀, -, rfl⟩ := mem_convexHull_range_iff.mp hα₀
  intro r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hw₀ s) (hβ s r)

private lemma indicatorConstLp_ball_mem_weightedDomain (p : ℝ≥0∞) {k d N : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    (ξ₀ : EuclideanSpace ℝ (Fin d)) (rad : ℝ) (c : ℂ) :
    indicatorConstLp p (measurableSet_ball (x := ξ₀) (ε := rad))
      (measure_ball_lt_top.ne) c ∈ WeightedDomain p φ α := by
  rw [mem_weightedDomain_iff]
  intro j
  set B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball ξ₀ rad
  set x_lp : LpRd p d :=
    indicatorConstLp p (s := B) measurableSet_ball measure_ball_lt_top.ne c
  by_cases hrad : rad ≤ 0
  · have hB_empty : B = ∅ := Metric.ball_eq_empty.mpr hrad
    refine (MemLp.zero (p := p) (μ := volume)).ae_eq ?_
    filter_upwards [indicatorConstLp_coeFn (p := p) (s := B) (hs := measurableSet_ball)
      (hμs := measure_ball_lt_top.ne) (c := c)] with ξ hξ
    change 0 = weightProd φ (α j) ξ * x_lp ξ
    rw [hξ, hB_empty, Set.indicator_empty]
    simp
  · push Not at hrad
    obtain ⟨ξ_max, _, hmax⟩ := (isCompact_closedBall ξ₀ rad).exists_isMaxOn
      ⟨ξ₀, Metric.mem_closedBall_self hrad.le⟩
      (continuous_weightAbsProd hφ_cont (hα j)).continuousOn
    set M : ℝ := weightAbsProd φ (α j) ξ_max
    have hM_nn : 0 ≤ M := weightAbsProd_nonneg φ (α j) ξ_max
    have hdom : MemLp (B.indicator fun _ : EuclideanSpace ℝ (Fin d) ↦ (M * ‖c‖ : ℝ)) p volume :=
      memLp_indicator_const p measurableSet_ball.nullMeasurableSet (M * ‖c‖)
        (Or.inr measure_ball_lt_top.ne)
    have hmeas_ind : AEStronglyMeasurable
        (B.indicator fun ξ ↦ weightProd φ (α j) ξ * c) volume :=
      ((aestronglyMeasurable_weightProd hφ_cont (α j)).mul_const c).indicator measurableSet_ball
    have hmem_ind : MemLp (B.indicator fun ξ ↦ weightProd φ (α j) ξ * c) p volume := by
      refine hdom.of_le_mul (c := 1) hmeas_ind (Eventually.of_forall fun ξ ↦ ?_)
      rw [one_mul]
      by_cases hξ : ξ ∈ B
      · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, norm_mul, norm_weightProd,
          Real.norm_of_nonneg (mul_nonneg hM_nn (norm_nonneg c))]
        exact mul_le_mul_of_nonneg_right (hmax (Metric.ball_subset_closedBall hξ)) (norm_nonneg c)
      · simp [Set.indicator_of_notMem hξ]
    refine hmem_ind.ae_eq ?_
    filter_upwards [indicatorConstLp_coeFn (p := p) (s := B) (hs := measurableSet_ball)
      (hμs := measure_ball_lt_top.ne) (c := c)] with ξ hξ
    change B.indicator (fun ζ ↦ weightProd φ (α j) ζ * c) ξ = weightProd φ (α j) ξ * x_lp ξ
    rw [hξ]
    by_cases hmem : ξ ∈ B
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero]

private lemma weightAbsProd_eq_exp_neg_sum {k d : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} {ξ₀ : EuclideanSpace ℝ (Fin d)}
    {η : Fin k → ℝ} (hξ₀ : ∀ r : Fin k, ‖φ r ξ₀‖ = Real.exp (-η r)) (β : Fin k → ℝ) :
    weightAbsProd φ β ξ₀ = Real.exp (-(∑ r : Fin k, β r * η r)) := by
  rw [weightAbsProd_def, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [hξ₀ r, ← Real.exp_mul]
  ring_nf

/-- Generalized domain-extension lower bound for any active subfamily `idx : Fin l ↪ Fin N`. -/
theorem le_supTargetNorm_subfamily_weightOp (p : ℝ≥0∞) [Fact (1 ≤ p)] {k d N l : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    (hφ_range : HasFullModulusRange φ) {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (idx : Fin l ↪ Fin N) {d_sub : Fin l → ℝ} (hd_sub : ∀ s, 0 < d_sub s) :
    ENNReal.ofReal (Real.exp (-upperEnvelope (α ∘ idx) d_sub α₀)) ≤
      supTargetNorm (weightTargetOp p hφ_cont hα hα₀) (fun s ↦ weightOp p φ α (idx s)) d_sub := by
  have hp_ge : 1 ≤ p := Fact.out
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp_ge).ne'
  obtain ⟨η, a_hyp, hsupp⟩ := exists_isSupportHyperplane (α ∘ idx) d_sub α₀
  set S₀ : ℝ := upperEnvelope (α ∘ idx) d_sub α₀
  obtain ⟨ξ₀, hξ₀⟩ := exists_eq_exp_neg_of_hasFullModulusRange hφ_range η
  have hα₀_nn : ∀ r, 0 ≤ α₀ r := nonneg_of_mem_convexHull_range hα hα₀
  have h_at_α₀ : weightAbsProd φ α₀ ξ₀ * Real.exp (-a_hyp) = Real.exp (-S₀) := by
    rw [weightAbsProd_eq_exp_neg_sum hξ₀ α₀, ← Real.exp_add]
    dsimp only [S₀]
    rw [hsupp.upperEnvelope_eq]
    ring_nf
  have h_at_idx : ∀ s : Fin l,
      weightAbsProd φ (α (idx s)) ξ₀ * Real.exp (-a_hyp) ≤ d_sub s := by
    intro s
    rw [weightAbsProd_eq_exp_neg_sum hξ₀ (α (idx s)), ← Real.exp_add]
    have hv := hsupp.vertex_le s
    simp only [Function.comp_apply, one_div, Real.log_inv] at hv
    exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log (hd_sub s))
  have h_for_t : ∀ t : ℝ, 0 < t → t < 1 →
      ENNReal.ofReal ((1 - t) * Real.exp (-S₀)) ≤
        supTargetNorm (weightTargetOp p hφ_cont hα hα₀)
          (fun s ↦ weightOp p φ α (idx s)) d_sub := by
    intro t ht₀ ht₁
    set scale : ℝ := (1 - t / 2) * Real.exp (-a_hyp)
    have hscale_pos : 0 < scale := mul_pos (by linarith) (Real.exp_pos _)
    have hU₀ : {ξ | (1 - t) * Real.exp (-S₀) < weightAbsProd φ α₀ ξ * scale} ∈ 𝓝 ξ₀ := by
      refine IsOpen.mem_nhds
        (isOpen_lt continuous_const
          ((continuous_weightAbsProd hφ_cont hα₀_nn).mul continuous_const)) ?_
      change (1 - t) * Real.exp (-S₀) <
        weightAbsProd φ α₀ ξ₀ * ((1 - t / 2) * Real.exp (-a_hyp))
      have heq : weightAbsProd φ α₀ ξ₀ * ((1 - t / 2) * Real.exp (-a_hyp)) =
          (1 - t / 2) * (weightAbsProd φ α₀ ξ₀ * Real.exp (-a_hyp)) := by ring
      rw [heq, h_at_α₀]
      exact mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
    have hUs : ∀ s : Fin l,
        {ξ | weightAbsProd φ (α (idx s)) ξ * scale < d_sub s} ∈ 𝓝 ξ₀ := by
      intro s
      refine IsOpen.mem_nhds
        (isOpen_lt ((continuous_weightAbsProd hφ_cont (hα (idx s))).mul continuous_const)
          continuous_const) ?_
      change weightAbsProd φ (α (idx s)) ξ₀ * ((1 - t / 2) * Real.exp (-a_hyp)) < d_sub s
      have heq : weightAbsProd φ (α (idx s)) ξ₀ * ((1 - t / 2) * Real.exp (-a_hyp)) =
          (1 - t / 2) * (weightAbsProd φ (α (idx s)) ξ₀ * Real.exp (-a_hyp)) := by ring
      rw [heq]
      exact (mul_le_mul_of_nonneg_left (h_at_idx s) (by linarith)).trans_lt
        (by nlinarith [hd_sub s])
    obtain ⟨rad, hrad_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem hU₀ ((Filter.biInter_finset_mem Finset.univ).mpr fun s _ ↦ hUs s))
    set B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball ξ₀ rad
    have hμB_pos : 0 < volume B := Metric.measure_ball_pos volume ξ₀ hrad_pos
    have hμB_lt : volume B < ∞ := measure_ball_lt_top
    set μB : ℝ := volume.real B
    have hμB_real_pos : 0 < μB := ENNReal.toReal_pos hμB_pos.ne' hμB_lt.ne
    set q_inv : ℝ := 1 / p.toReal
    have h_rpow_cancel : μB ^ (-q_inv) * μB ^ q_inv = 1 := by
      rw [← Real.rpow_add hμB_real_pos, neg_add_cancel, Real.rpow_zero]
    set c : ℝ := scale * μB ^ (-q_inv)
    have hc_pos : 0 < c := mul_pos hscale_pos (Real.rpow_pos_of_pos hμB_real_pos _)
    let x_lp : LpRd p d := indicatorConstLp p (s := B) measurableSet_ball hμB_lt.ne (c : ℂ)
    let x : WeightedDomain p φ α :=
      ⟨x_lp, indicatorConstLp_ball_mem_weightedDomain p hφ_cont hα ξ₀ rad (c : ℂ)⟩
    have hx_adm : ∀ s : Fin l, ‖weightOp p φ α (idx s) x‖ ≤ d_sub s := by
      intro s
      set c_s : ℝ := d_sub s * μB ^ (-q_inv)
      have hc_s_pos : 0 < c_s := mul_pos (hd_sub s) (Real.rpow_pos_of_pos hμB_real_pos _)
      let g_s : LpRd p d :=
        indicatorConstLp p (s := B) measurableSet_ball hμB_lt.ne (c_s : ℂ)
      have h_ae : ∀ᵐ ξ ∂volume, ‖(weightOp p φ α (idx s) x : LpRd p d) ξ‖ ≤ ‖g_s ξ‖ := by
        filter_upwards [coeFn_weightOp p φ α (idx s) x,
          indicatorConstLp_coeFn (p := p) (s := B) (hs := measurableSet_ball)
            (hμs := hμB_lt.ne) (c := (c : ℂ)),
          indicatorConstLp_coeFn (p := p) (s := B) (hs := measurableSet_ball)
            (hμs := hμB_lt.ne) (c := (c_s : ℂ))] with ξ hop hx_fn hg_fn
        rw [hop]
        change ‖weightProd φ (α (idx s)) ξ * x_lp ξ‖ ≤ ‖g_s ξ‖
        rw [hx_fn, hg_fn]
        by_cases hξ : ξ ∈ B
        · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, norm_mul, norm_weightProd,
            Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
            Real.norm_of_nonneg hc_s_pos.le]
          have hξ_mem := (hball_sub hξ).2
          simp only [Set.mem_iInter, Finset.mem_univ, forall_true_left, Set.mem_ofPred_eq]
            at hξ_mem
          calc
            weightAbsProd φ (α (idx s)) ξ * (scale * μB ^ (-q_inv))
                = (weightAbsProd φ (α (idx s)) ξ * scale) * μB ^ (-q_inv) := by ring
            _ ≤ d_sub s * μB ^ (-q_inv) :=
                mul_le_mul_of_nonneg_right (hξ_mem s).le (Real.rpow_nonneg hμB_real_pos.le _)
        · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, mul_zero, norm_zero]
      have hnorm_le : ‖weightOp p φ α (idx s) x‖ ≤ ‖g_s‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g_s)
          (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) h_ae)
      have hnorm_gs : ‖g_s‖ = d_sub s := by
        rw [norm_indicatorConstLp' hp_ne_zero hμB_pos.ne', Complex.norm_real,
          Real.norm_of_nonneg hc_s_pos.le]
        change d_sub s * μB ^ (-q_inv) * μB ^ q_inv = d_sub s
        rw [mul_assoc, h_rpow_cancel, mul_one]
      exact hnorm_le.trans_eq hnorm_gs
    have hx_low : (1 - t) * Real.exp (-S₀) ≤ ‖weightTargetOp p hφ_cont hα hα₀ x‖ := by
      set c₀ : ℝ := (1 - t) * Real.exp (-S₀) * μB ^ (-q_inv)
      have hc₀_pos : 0 < c₀ :=
        mul_pos (mul_pos (by linarith) (Real.exp_pos _)) (Real.rpow_pos_of_pos hμB_real_pos _)
      let g₀ : LpRd p d :=
        indicatorConstLp p (s := B) measurableSet_ball hμB_lt.ne (c₀ : ℂ)
      have h_ae : ∀ᵐ ξ ∂volume,
          ‖g₀ ξ‖ ≤ ‖(weightTargetOp p hφ_cont hα hα₀ x : LpRd p d) ξ‖ := by
        filter_upwards [coeFn_weightTargetOp p hφ_cont hα hα₀ x,
          indicatorConstLp_coeFn (p := p) (s := B) (hs := measurableSet_ball)
            (hμs := hμB_lt.ne) (c := (c : ℂ)),
          indicatorConstLp_coeFn (p := p) (s := B) (hs := measurableSet_ball)
            (hμs := hμB_lt.ne) (c := (c₀ : ℂ))] with ξ hop hx_fn hg_fn
        rw [hop]
        change ‖g₀ ξ‖ ≤ ‖weightProd φ α₀ ξ * x_lp ξ‖
        rw [hx_fn, hg_fn]
        by_cases hξ : ξ ∈ B
        · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, norm_mul, norm_weightProd,
            Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
            Real.norm_of_nonneg hc₀_pos.le]
          calc
            (1 - t) * Real.exp (-S₀) * μB ^ (-q_inv)
                ≤ (weightAbsProd φ α₀ ξ * scale) * μB ^ (-q_inv) :=
                mul_le_mul_of_nonneg_right (hball_sub hξ).1.le
                  (Real.rpow_nonneg hμB_real_pos.le _)
            _ = weightAbsProd φ α₀ ξ * (scale * μB ^ (-q_inv)) := by ring
        · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, mul_zero, norm_zero]
      have hnorm_le : ‖g₀‖ ≤ ‖weightTargetOp p hφ_cont hα hα₀ x‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
          (eLpNorm_mono_ae (Lp.aestronglyMeasurable g₀) h_ae)
      have hnorm_g0 : ‖g₀‖ = (1 - t) * Real.exp (-S₀) := by
        rw [norm_indicatorConstLp' hp_ne_zero hμB_pos.ne', Complex.norm_real,
          Real.norm_of_nonneg hc₀_pos.le]
        change (1 - t) * Real.exp (-S₀) * μB ^ (-q_inv) * μB ^ q_inv = (1 - t) * Real.exp (-S₀)
        rw [mul_assoc, h_rpow_cancel, mul_one]
      exact hnorm_g0.symm.trans_le hnorm_le
    exact (ENNReal.ofReal_le_ofReal hx_low).trans
      (le_supTargetNorm_of_le (weightTargetOp p hφ_cont hα hα₀)
        (fun s ↦ weightOp p φ α (idx s)) hx_adm)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set E : ℝ := Real.exp (-S₀)
  have hE_pos : 0 < E := Real.exp_pos _
  set t : ℝ := min (1 / 2) ((ε : ℝ) / E)
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (NNReal.coe_pos.mpr hε) hE_pos)
  have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hE_le : E ≤ (1 - t) * E + (ε : ℝ) := by
    have htE : t * E ≤ (ε : ℝ) :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hE_pos.le).trans_eq
        (div_mul_cancel₀ _ hE_pos.ne')
    linarith
  calc
    ENNReal.ofReal E ≤ ENNReal.ofReal ((1 - t) * E + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hE_le
    _ = ENNReal.ofReal ((1 - t) * E) + ENNReal.ofReal (ε : ℝ) :=
        ENNReal.ofReal_add (mul_nonneg (by linarith) hE_pos.le) ε.coe_nonneg
    _ ≤ supTargetNorm (weightTargetOp p hφ_cont hα hα₀)
          (fun s ↦ weightOp p φ α (idx s)) d_sub + ε := by
        rw [ENNReal.ofReal_coe_nnreal]
        exact add_le_add_left (h_for_t t ht_pos ht_lt) _

/-- Lower bound $e^{-S(\alpha^0)} \le \sup_{\|\Lambda_j x\| \le \delta_j} \|\Lambda_0 x\|$ for
weighted multiplier operators under `HasFullModulusRange`. -/
theorem le_supTargetNorm_weightOp_exp_neg_upperEnvelope (p : ℝ≥0∞) [Fact (1 ≤ p)] {k d N : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    (hφ_range : HasFullModulusRange φ) {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {α₀ : Fin k → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    ENNReal.ofReal (Real.exp (-upperEnvelope α δ α₀)) ≤
      supTargetNorm (weightTargetOp p hφ_cont hα hα₀) (weightOp p φ α) δ :=
  le_supTargetNorm_subfamily_weightOp p hφ_cont hφ_range hα hα₀ (Function.Embedding.refl (Fin N))
    hδ

end LowerBound

end Papers.arxiv_2504_09139
