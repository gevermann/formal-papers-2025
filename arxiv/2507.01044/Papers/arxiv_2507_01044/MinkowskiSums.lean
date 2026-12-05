module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Borkar, Parthe Pandit, "Asymptotic
   convexity of wide and shallow neural networks", arXiv:2507.01044 (v1),
   https://arxiv.org/abs/2507.01044. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.NonconvexEnvelope
public import PaperLib.Combinatorics.Additive.ShapleyFolkman
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.Convex.Caratheodory

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Scaled Minkowski Sums, Truncated Epigraphs, and Theorem III.1

Formalization of the foundational definitions and Theorem III.1 in Section III of Vivek S. Borkar
and Parthe Pandit, *"Asymptotic convexity of wide and shallow neural networks"*
(`arXiv:2507.01044v1`), under standard Lean axioms:

1. **Scaled Minkowski averages**: using the canonical $n$-fold Minkowski sum `Set.sumsetNsmul n A`
   from `PaperLib.Combinatorics.Additive.ShapleyFolkman`, defines the scaled Minkowski average
   `scaledMinkowskiSum A n = (n : ℝ)⁻¹ • Set.sumsetNsmul n A`, with finite-sum membership
   characterizations, compactness preservation, and inclusion in $\mathrm{co}(A)$ and
   $\overline{\mathrm{co}}(A)$.
2. **Epigraphs, truncated epigraphs, and convex minorants**: epigraph $\mathrm{epi}(q)$
   (`epigraphOn`), truncated epigraph $\widetilde{\mathrm{epi}}(q)$ (`truncatedEpigraph`),
   compactness and nonemptiness of $\widetilde{\mathrm{epi}}(q)$, and the convex minorant $q_*$
   (`convexMinorant`, backed by `Convex.convexEnvelopeOf`) with its supremum and greatest-element
   characterizations over convex domains.
3. **Theorem III.1 (Shapley–Folkman–Starr Hausdorff convergence)**: for any bounded (or compact)
   subset $A$ of a finite-dimensional real normed space $E$,
   $d_H(\frac{1}{n} A_n, \overline{\mathrm{co}}(A)) \le \frac{\dim(E)\,\mathrm{diam}(A)}{n}$,
   yielding $O(1/n)$ convergence $\frac{1}{n} A_n \to \overline{\mathrm{co}}(A)$ (`theorem_3_1`).

## Source correspondence

* Section III, lines 146–155: `scaledMinkowskiSum`, `epigraphOn`, `truncatedEpigraph`,
  `isCompact_truncatedEpigraph`, `convexMinorant`, `convexMinorant_eq_sSup`,
  `isGreatest_convexMinorant`.
* Section III, Theorem III.1 (lines 158–160):
  `hausdorffDist_scaledMinkowskiSum_closure_convexHull_le`,
  `isBigO_hausdorffDist_scaledMinkowskiSum_closure_convexHull`,
  `tendsto_hausdorffDist_scaledMinkowskiSum_closure_convexHull`,
  `isCompact_tendsto_hausdorffDist_scaledMinkowskiSum_closure_convexHull`,
  `theorem_3_1`.
-/

public section

namespace Papers.arxiv_2507_01044

open Set Filter Topology Pointwise Bornology

/-! ### 1. Scaled Minkowski Averages via `Set.sumsetNsmul` -/

section MinkowskiSums

/-- The scaled $n$-fold Minkowski average $\frac{1}{n} A_n = n^{-1} \cdot A_n$, built on the
canonical $n$-fold Minkowski sum `Set.sumsetNsmul n A`. -/
noncomputable def scaledMinkowskiSum {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (A : Set E) (n : ℕ) : Set E :=
  (n : ℝ)⁻¹ • Set.sumsetNsmul n A

theorem scaledMinkowskiSum_def {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (A : Set E) (n : ℕ) :
    scaledMinkowskiSum A n = (n : ℝ)⁻¹ • Set.sumsetNsmul n A := by rfl

variable {E : Type*}

/-- If $A$ is empty and $n \ne 0$, then `Set.sumsetNsmul n A` is empty. -/
theorem sumsetNsmul_empty [AddCommMonoid E] {n : ℕ} (hn : n ≠ 0) :
    Set.sumsetNsmul n (∅ : Set E) = ∅ := by
  cases n with
  | zero => contradiction
  | succ m => simp [Set.sumsetNsmul_succ]

/-- The $n$-fold Minkowski sum of a nonempty set is nonempty for every $n \in \mathbb{N}$. -/
theorem sumsetNsmul_nonempty [AddCommMonoid E] {A : Set E} (hA : A.Nonempty) (n : ℕ) :
    (Set.sumsetNsmul n A).Nonempty := by
  induction n with
  | zero => rw [Set.sumsetNsmul_zero]; exact singleton_nonempty 0
  | succ n ih => rw [Set.sumsetNsmul_succ]; exact ih.add hA

/-- Compactness is preserved under $n$-fold Minkowski sums. -/
theorem isCompact_sumsetNsmul [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {A : Set E} (hA : IsCompact A) (n : ℕ) :
    IsCompact (Set.sumsetNsmul n A) := by
  induction n with
  | zero => rw [Set.sumsetNsmul_zero]; exact isCompact_singleton
  | succ n ih => rw [Set.sumsetNsmul_succ]; exact ih.add hA

variable [AddCommGroup E] [Module ℝ E]

@[simp, grind =]
theorem scaledMinkowskiSum_zero (A : Set E) :
    scaledMinkowskiSum A 0 = {0} := by
  simp [scaledMinkowskiSum, Set.sumsetNsmul_zero]

@[simp, grind =]
theorem scaledMinkowskiSum_one (A : Set E) :
    scaledMinkowskiSum A 1 = A := by
  simp [scaledMinkowskiSum]

@[simp, grind =]
theorem scaledMinkowskiSum_empty {n : ℕ} (hn : n ≠ 0) :
    scaledMinkowskiSum (∅ : Set E) n = ∅ := by
  simp [scaledMinkowskiSum, sumsetNsmul_empty hn]

/-- Membership in `scaledMinkowskiSum A n` is equivalent to being the average
$(n : \mathbb{R})^{-1} \bullet \sum_{i : \mathrm{Fin}\, n} f(i)$ of $n$ elements of $A$. -/
theorem mem_scaledMinkowskiSum_iff {A : Set E} {n : ℕ} {x : E} :
    x ∈ scaledMinkowskiSum A n ↔
      ∃ f : Fin n → E, (∀ i, f i ∈ A) ∧ (n : ℝ)⁻¹ • ∑ i, f i = x := by
  rw [scaledMinkowskiSum_def, mem_smul_set]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨f, hfA, rfl⟩ := Set.mem_sumsetNsmul_iff_exists_fin_sum.mp hy
    exact ⟨f, hfA, rfl⟩
  · rintro ⟨f, hfA, rfl⟩
    exact ⟨∑ i, f i, Set.mem_sumsetNsmul_iff_exists_fin_sum.mpr ⟨f, hfA, rfl⟩, rfl⟩

/-- The scaled $n$-fold Minkowski sum of a nonempty set is nonempty for every $n \in \mathbb{N}$. -/
theorem scaledMinkowskiSum_nonempty {A : Set E} (hA : A.Nonempty) (n : ℕ) :
    (scaledMinkowskiSum A n).Nonempty :=
  (sumsetNsmul_nonempty hA n).smul_set

/-- Monotonicity of `scaledMinkowskiSum` with respect to set inclusion. -/
theorem scaledMinkowskiSum_mono {A B : Set E} (hAB : A ⊆ B) (n : ℕ) :
    scaledMinkowskiSum A n ⊆ scaledMinkowskiSum B n :=
  smul_set_mono (Set.sumsetNsmul_mono n hAB)

/-- Compactness is preserved under scaled $n$-fold Minkowski averages. -/
theorem isCompact_scaledMinkowskiSum [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {A : Set E} (hA : IsCompact A) (n : ℕ) :
    IsCompact (scaledMinkowskiSum A n) :=
  (isCompact_sumsetNsmul hA n).smul _

/-- For every $n \ne 0$, the scaled Minkowski average $\frac{1}{n} A_n$ is contained in
$\mathrm{co}(A)$. -/
theorem scaledMinkowskiSum_subset_convexHull {A : Set E} {n : ℕ} (hn : n ≠ 0) :
    scaledMinkowskiSum A n ⊆ convexHull ℝ A := by
  intro x hx
  obtain ⟨f, hfA, rfl⟩ := mem_scaledMinkowskiSum_iff.mp hx
  rw [Finset.smul_sum]
  refine (convex_convexHull ℝ A).sum_mem (t := Finset.univ)
    (w := fun _ : Fin n ↦ (n : ℝ)⁻¹) (z := f)
    (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n)) ?_
    (fun i _ ↦ subset_convexHull ℝ A (hfA i))
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp [mul_inv_cancel₀ hn']

/-- For every $n \ne 0$, the scaled Minkowski average $\frac{1}{n} A_n$ is contained in
$\overline{\mathrm{co}}(A)$. -/
theorem scaledMinkowskiSum_subset_closure_convexHull [TopologicalSpace E]
    {A : Set E} {n : ℕ} (hn : n ≠ 0) :
    scaledMinkowskiSum A n ⊆ closure (convexHull ℝ A) :=
  (scaledMinkowskiSum_subset_convexHull hn).trans subset_closure

/-- If $A$ is convex and $n \ne 0$, then $\frac{1}{n} A_n = A$. -/
theorem scaledMinkowskiSum_eq_self_of_convex {A : Set E} (hA : Convex ℝ A)
    {n : ℕ} (hn : n ≠ 0) :
    scaledMinkowskiSum A n = A := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [scaledMinkowskiSum_def, Convex.sumsetNsmul_eq_smul hA (Or.inl (Nat.pos_of_ne_zero hn))]
  rw [smul_smul, inv_mul_cancel₀ hn', one_smul]

end MinkowskiSums

/-! ### 2. Epigraph, Truncated Epigraph, and Convex Minorant -/

section EpigraphAndMinorant

/-- The epigraph $\mathrm{epi}(q) = \{(x, y) \in E \times \mathbb{R} : x \in G \wedge q(x) \le y\}$
of $q : E \to \mathbb{R}$ over a domain $G \subseteq E$. -/
def epigraphOn {E : Type*} (G : Set E) (q : E → ℝ) : Set (E × ℝ) :=
  {p : E × ℝ | p.1 ∈ G ∧ q p.1 ≤ p.2}

theorem epigraphOn_def {E : Type*} (G : Set E) (q : E → ℝ) :
    epigraphOn G q = {p : E × ℝ | p.1 ∈ G ∧ q p.1 ≤ p.2} := by rfl

@[simp, grind =]
theorem mem_epigraphOn_iff {E : Type*} {G : Set E} {q : E → ℝ} {p : E × ℝ} :
    p ∈ epigraphOn G q ↔ p.1 ∈ G ∧ q p.1 ≤ p.2 := by rfl

/-- The truncated epigraph
$\widetilde{\mathrm{epi}}(q) = \{(\beta, y) \in E \times \mathbb{R} :
\beta \in D \wedge q(\beta) \le y \le M\}$ of $q : E \to \mathbb{R}$ over $D \subseteq E$
truncated at height $M \in \mathbb{R}$. -/
def truncatedEpigraph {E : Type*} (D : Set E) (q : E → ℝ) (M : ℝ) : Set (E × ℝ) :=
  {p : E × ℝ | p.1 ∈ D ∧ q p.1 ≤ p.2 ∧ p.2 ≤ M}

theorem truncatedEpigraph_def {E : Type*} (D : Set E) (q : E → ℝ) (M : ℝ) :
    truncatedEpigraph D q M = {p : E × ℝ | p.1 ∈ D ∧ q p.1 ≤ p.2 ∧ p.2 ≤ M} := by rfl

@[simp, grind =]
theorem mem_truncatedEpigraph_iff {E : Type*} {D : Set E} {q : E → ℝ} {M : ℝ} {p : E × ℝ} :
    p ∈ truncatedEpigraph D q M ↔ p.1 ∈ D ∧ q p.1 ≤ p.2 ∧ p.2 ≤ M := by rfl

theorem truncatedEpigraph_subset_epigraphOn {E : Type*} (D : Set E) (q : E → ℝ) (M : ℝ) :
    truncatedEpigraph D q M ⊆ epigraphOn D q :=
  fun _ hp ↦ ⟨hp.1, hp.2.1⟩

theorem truncatedEpigraph_anti_fun {E : Type*} {D : Set E} {q₁ q₂ : E → ℝ} {M : ℝ}
    (hle : ∀ x ∈ D, q₁ x ≤ q₂ x) :
    truncatedEpigraph D q₂ M ⊆ truncatedEpigraph D q₁ M :=
  fun _ ⟨hx, hq, hM⟩ ↦ ⟨hx, (hle _ hx).trans hq, hM⟩

/-- For compact $D$ and continuous $q$ on $D$, the truncated epigraph $\widetilde{\mathrm{epi}}(q)$
is compact. -/
theorem isCompact_truncatedEpigraph {E : Type*} [TopologicalSpace E]
    {D : Set E} {q : E → ℝ} {M : ℝ} (hD : IsCompact D) (hq : ContinuousOn q D) :
    IsCompact (truncatedEpigraph D q M) := by
  rcases D.eq_empty_or_nonempty with rfl | hD_ne
  · rw [show truncatedEpigraph (∅ : Set E) q M = ∅ by ext; simp]
    exact isCompact_empty
  · obtain ⟨x₀, _, hmin⟩ := hD.exists_isMinOn hD_ne hq
    have : CompactSpace D := isCompact_iff_compactSpace.mp hD
    let K : Set (D × ℝ) :=
      (univ ×ˢ Icc (q x₀) M) ∩ {p : D × ℝ | q p.1.1 ≤ p.2}
    have hK : IsCompact K :=
      (isCompact_univ.prod isCompact_Icc).inter_right
        (isClosed_le ((continuousOn_iff_continuous_domRestrict.mp hq).comp continuous_fst)
          continuous_snd)
    have himg : truncatedEpigraph D q M = (fun p : D × ℝ ↦ (p.1.1, p.2)) '' K := by
      refine Subset.antisymm (fun ⟨x, y⟩ ⟨hx, hqy, hyM⟩ ↦
        ⟨(⟨x, hx⟩, y), ⟨⟨trivial, (hmin hx).trans hqy, hyM⟩, hqy⟩, rfl⟩) ?_
      rintro _ ⟨⟨⟨x, hx⟩, y⟩, ⟨⟨-, _, hyM⟩, hqy⟩, rfl⟩
      exact ⟨hx, hqy, hyM⟩
    rw [himg]
    exact hK.image (continuous_subtype_val.prodMap continuous_id)

theorem nonempty_truncatedEpigraph {E : Type*} {D : Set E} {q : E → ℝ} {M : ℝ}
    (hD : D.Nonempty) (hM : ∀ β ∈ D, q β ≤ M) :
    (truncatedEpigraph D q M).Nonempty := by
  obtain ⟨β, hβ⟩ := hD
  exact ⟨(β, q β), hβ, le_rfl, hM β hβ⟩

theorem convex_epigraphOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {G : Set E} {q : E → ℝ} (hq : ConvexOn ℝ G q) :
    Convex ℝ (epigraphOn G q) :=
  hq.convex_epigraph

theorem convex_truncatedEpigraph {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {D : Set E} {q : E → ℝ} {M : ℝ} (hq : ConvexOn ℝ D q) :
    Convex ℝ (truncatedEpigraph D q M) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  refine ⟨hq.1 hp₁.1 hp₂.1 ha hb hab,
    (hq.2 hp₁.1 hp₂.1 ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left hp₁.2.1 ha) (mul_le_mul_of_nonneg_left hp₂.2.1 hb)),
    ?_⟩
  calc
    a * p₁.2 + b * p₂.2 ≤ a * M + b * M :=
      add_le_add (mul_le_mul_of_nonneg_left hp₁.2.2 ha) (mul_le_mul_of_nonneg_left hp₂.2.2 hb)
    _ = (a + b) * M := by ring
    _ = M := by rw [hab, one_mul]

/-- The convex minorant (convex envelope) $q_*$ of $q : E \to \mathbb{R}$ over $D \subseteq E$,
backed by the canonical `Convex.convexEnvelopeOf` carrier. -/
noncomputable def convexMinorant {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (D : Set E) (q : E → ℝ) (x : E) : ℝ :=
  Convex.convexEnvelopeOf D q x

theorem convexMinorant_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (D : Set E) (q : E → ℝ) (x : E) :
    convexMinorant D q x = Convex.convexEnvelopeOf D q x := by rfl

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem convexMinorant_eq_sSup {D : Set E} (hD : Convex ℝ D) (q : E → ℝ) (x : E) :
    convexMinorant D q x =
      sSup {y : ℝ | ∃ h : E → ℝ, ConvexOn ℝ D h ∧ (∀ z ∈ D, h z ≤ q z) ∧ h x = y} := by
  rw [convexMinorant_def, Convex.convexEnvelopeOf_def]
  congr 1
  ext y
  simp only [mem_ofPred_eq, Convex.isConvexMinorantOf_of_convex hD,
    Convex.isConvexMinorantOn_def, and_assoc]

theorem convexOn_convexMinorant {D : Set E} (hD : Convex ℝ D) {q : E → ℝ}
    (hb : BddBelow (q '' D)) :
    ConvexOn ℝ D (convexMinorant D q) := by
  have h := Convex.convexOn_convexEnvelopeOf (S := D) (f := q) hb
  rwa [hD.convexHull_eq] at h

theorem convexMinorant_le_self {D : Set E} {q : E → ℝ} (hb : BddBelow (q '' D))
    {x : E} (hx : x ∈ D) :
    convexMinorant D q x ≤ q x :=
  Convex.convexEnvelopeOf_le_of_mem hb hx

theorem le_convexMinorant_of_convexOn {D : Set E} (hD : Convex ℝ D) {q h : E → ℝ}
    (hh : ConvexOn ℝ D h) (hle : ∀ z ∈ D, h z ≤ q z) {x : E} (hx : x ∈ D) :
    h x ≤ convexMinorant D q x :=
  Convex.le_convexEnvelopeOf_of_mem
    ((Convex.isConvexMinorantOf_of_convex hD).mpr ⟨hh, hle⟩)
    (subset_convexHull ℝ D hx)

theorem isGreatest_convexMinorant {D : Set E} (hD : Convex ℝ D) {q : E → ℝ}
    (hb : BddBelow (q '' D)) {x : E} (hx : x ∈ D) :
    IsGreatest {y : ℝ | ∃ h : E → ℝ, ConvexOn ℝ D h ∧ (∀ z ∈ D, h z ≤ q z) ∧ h x = y}
      (convexMinorant D q x) :=
  ⟨⟨convexMinorant D q, convexOn_convexMinorant hD hb,
      fun _ hz ↦ convexMinorant_le_self hb hz, rfl⟩,
    fun _ ⟨_, hh, hle, heq⟩ ↦ heq ▸ le_convexMinorant_of_convexOn hD hh hle hx⟩

theorem convexMinorant_eq_self_of_convexOn {D : Set E} {q : E → ℝ}
    (hq : ConvexOn ℝ D q) {x : E} (hx : x ∈ D) :
    convexMinorant D q x = q x := by
  have hEnv : Convex.IsConvexEnvelopeOf D q q :=
    (Convex.isConvexEnvelopeOf_of_convex hq.1).mpr (.of_convexOn hq)
  exact (hEnv.eqOn_convexEnvelopeOf (subset_convexHull ℝ D hx)).symm

end EpigraphAndMinorant

/-! ### 3. Theorem III.1 — Shapley–Folkman–Starr Hausdorff Convergence -/

section ShapleyFolkmanStarr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma sum_nat_cast_smul_mem_sumsetNsmul {A : Set E} :
    ∀ {l : ℕ} (k : Fin l → ℕ) (p : Fin l → E), (∀ j, p j ∈ A) →
      ∑ j : Fin l, (k j : ℝ) • p j ∈ Set.sumsetNsmul (∑ j, k j) A
  | 0, _, _, _ => by simp [Set.sumsetNsmul_zero]
  | l + 1, k, p, hp => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Nat.cast_smul_eq_nsmul ℝ,
      Set.sumsetNsmul_add]
    exact Set.add_mem_add
      (sum_nat_cast_smul_mem_sumsetNsmul (fun j ↦ k j.castSucc) (fun j ↦ p j.castSucc)
        fun j ↦ hp j.castSucc)
      (Set.nsmul_mem_sumsetNsmul (hp (Fin.last l)) (k (Fin.last l)))

private lemma exists_fin_finrank_succ_convexComb_of_mem_convexHull {A : Set E} {x : E}
    (hx : x ∈ convexHull ℝ A) :
    ∃ (w : Fin (Module.finrank ℝ E + 1) → ℝ) (p : Fin (Module.finrank ℝ E + 1) → E),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, p j ∈ A) ∧ ∑ j, w j • p j = x := by
  classical
  obtain ⟨ι, _, z, v, hzA, hz_ind, hv0, hv1, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra h
    simp [not_nonempty_iff.1 h] at hv1
  have hcard : Fintype.card ι ≤ Fintype.card (Fin (Module.finrank ℝ E + 1)) := by
    rw [Fintype.card_fin]
    exact hz_ind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  let w := Function.extend g v 0
  let p := Function.extend g z (fun _ ↦ z i₀)
  refine ⟨w, p, fun j ↦ ?_, ?_, fun j ↦ ?_, ?_⟩
  · by_cases hj : ∃ i, g i = j
    · obtain ⟨i, rfl⟩ := hj
      simpa [w, g.injective.extend_apply] using (hv0 i).le
    · simp [w, Function.extend_apply' _ _ _ hj]
  · rw [← hv1]
    exact (Fintype.sum_of_injective g g.injective v w
      (fun j hj ↦ Function.extend_apply' v (0 : Fin (Module.finrank ℝ E + 1) → ℝ) j hj)
      fun i ↦ (g.injective.extend_apply v 0 i).symm).symm
  · by_cases hj : ∃ i, g i = j
    · obtain ⟨i, rfl⟩ := hj
      simpa [p, g.injective.extend_apply] using hzA (mem_range_self i)
    · simpa [p, Function.extend_apply' _ _ _ hj] using hzA (mem_range_self i₀)
  · exact (Fintype.sum_of_injective g g.injective (fun i ↦ v i • z i)
      (fun j ↦ w j • p j)
      (fun j hj ↦ by simp [w, Function.extend_apply' _ _ _ hj])
      fun i ↦ by simp [w, p, g.injective.extend_apply]).symm

/-- **Quantitative Carathéodory–Starr approximation**: for any bounded set $A \subseteq E$,
$n \ne 0$, and $x \in \mathrm{co}(A)$, there exists $y \in \frac{1}{n} A_n$ with
$\|x - y\| \le \frac{\dim(E)\,\mathrm{diam}(A)}{n}$. -/
theorem exists_mem_scaledMinkowskiSum_dist_le {A : Set E} (hA : IsBounded A)
    {n : ℕ} (hn : n ≠ 0) {x : E} (hx : x ∈ convexHull ℝ A) :
    ∃ y ∈ scaledMinkowskiSum A n,
      dist x y ≤ (Module.finrank ℝ E : ℝ) * Metric.diam A / (n : ℝ) := by
  classical
  let m : ℕ := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  obtain ⟨w, p, hw0, hw1, hpA, rfl⟩ := exists_fin_finrank_succ_convexComb_of_mem_convexHull hx
  let k₀ : Fin m → ℕ := fun j ↦ ⌊(n : ℝ) * w j.castSucc⌋₊
  have hk₀_le (j : Fin m) : (k₀ j : ℝ) ≤ (n : ℝ) * w j.castSucc :=
    Nat.floor_le (mul_nonneg hn_pos.le (hw0 j.castSucc))
  have hk₀_gt (j : Fin m) : (n : ℝ) * w j.castSucc ≤ (k₀ j : ℝ) + 1 :=
    (Nat.lt_floor_add_one ((n : ℝ) * w j.castSucc)).le
  have hsum_k₀_real : (∑ j : Fin m, (k₀ j : ℝ)) ≤ (n : ℝ) := by
    calc
      (∑ j : Fin m, (k₀ j : ℝ)) ≤ ∑ j : Fin m, (n : ℝ) * w j.castSucc :=
        Finset.sum_le_sum fun j _ ↦ hk₀_le j
      _ ≤ (∑ j : Fin m, (n : ℝ) * w j.castSucc) + (n : ℝ) * w (Fin.last m) :=
        le_add_of_nonneg_right (mul_nonneg hn_pos.le (hw0 (Fin.last m)))
      _ = ∑ j : Fin (m + 1), (n : ℝ) * w j :=
        (Fin.sum_univ_castSucc (fun j : Fin (m + 1) ↦ (n : ℝ) * w j)).symm
      _ = (n : ℝ) * ∑ j : Fin (m + 1), w j := (Finset.mul_sum _ _ _).symm
      _ = (n : ℝ) := by rw [hw1, mul_one]
  have hsum_k₀ : ∑ j : Fin m, k₀ j ≤ n := by exact_mod_cast hsum_k₀_real
  let k : Fin (m + 1) → ℕ := Fin.snoc k₀ (n - ∑ j : Fin m, k₀ j)
  have hk_sum : ∑ j : Fin (m + 1), k j = n := by
    rw [Fin.sum_univ_castSucc]
    simp only [k, Fin.snoc_castSucc, Fin.snoc_last]
    exact Nat.add_sub_of_le hsum_k₀
  let y : E := (n : ℝ)⁻¹ • ∑ j : Fin (m + 1), (k j : ℝ) • p j
  have hy_mem : y ∈ scaledMinkowskiSum A n := by
    rw [scaledMinkowskiSum_def]
    refine smul_mem_smul_set ?_
    rw [← hk_sum]
    exact sum_nat_cast_smul_mem_sumsetNsmul k p hpA
  refine ⟨y, hy_mem, ?_⟩
  have hy_eq : y = ∑ j : Fin (m + 1), ((k j : ℝ) / (n : ℝ)) • p j := by
    dsimp only [y]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, inv_mul_eq_div]
  have hlast_coeff :
      w (Fin.last m) - (k (Fin.last m) : ℝ) / (n : ℝ) =
        -∑ j : Fin m, (w j.castSucc - (k j.castSucc : ℝ) / (n : ℝ)) := by
    have htot : ∑ j : Fin (m + 1), (w j - (k j : ℝ) / (n : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, hw1, ← Finset.sum_div, ← Nat.cast_sum, hk_sum,
        div_self hn_pos.ne', sub_self]
    rw [Fin.sum_univ_castSucc] at htot
    linarith
  have hdiff_eq :
      (∑ j : Fin (m + 1), w j • p j) - y =
        ∑ j : Fin m, (w j.castSucc - (k j.castSucc : ℝ) / (n : ℝ)) •
          (p j.castSucc - p (Fin.last m)) := by
    rw [hy_eq, ← Finset.sum_sub_distrib]
    have hsub_smul :
        (∑ j : Fin (m + 1), (w j • p j - ((k j : ℝ) / (n : ℝ)) • p j)) =
          ∑ j : Fin (m + 1), (w j - (k j : ℝ) / (n : ℝ)) • p j :=
      Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
    rw [hsub_smul, Fin.sum_univ_castSucc, hlast_coeff, neg_smul, Finset.sum_smul,
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
  rw [dist_eq_norm, hdiff_eq]
  calc
    ‖∑ j : Fin m, (w j.castSucc - (k j.castSucc : ℝ) / (n : ℝ)) •
        (p j.castSucc - p (Fin.last m))‖
      ≤ ∑ j : Fin m, ‖(w j.castSucc - (k j.castSucc : ℝ) / (n : ℝ)) •
          (p j.castSucc - p (Fin.last m))‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin m, (Metric.diam A / (n : ℝ)) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
      have hcoeff_nn : 0 ≤ w j.castSucc - (k j.castSucc : ℝ) / (n : ℝ) := by
        simp only [k, Fin.snoc_castSucc, sub_nonneg]
        exact (div_le_iff₀ hn_pos).mpr (by linarith [hk₀_le j])
      have hcoeff_le : w j.castSucc - (k j.castSucc : ℝ) / (n : ℝ) ≤ (n : ℝ)⁻¹ := by
        simp only [k, Fin.snoc_castSucc]
        rw [← one_div, sub_le_iff_le_add, ← add_div, le_div_iff₀ hn_pos]
        linarith [hk₀_gt j]
      have hdist_p : ‖p j.castSucc - p (Fin.last m)‖ ≤ Metric.diam A := by
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem hA (hpA j.castSucc) (hpA (Fin.last m))
      rw [abs_of_nonneg hcoeff_nn]
      calc
        (w j.castSucc - (k j.castSucc : ℝ) / (n : ℝ)) * ‖p j.castSucc - p (Fin.last m)‖
          ≤ (n : ℝ)⁻¹ * Metric.diam A :=
            mul_le_mul hcoeff_le hdist_p (norm_nonneg _) (inv_nonneg.mpr hn_pos.le)
        _ = Metric.diam A / (n : ℝ) := by rw [div_eq_inv_mul]
    _ = (m : ℝ) * Metric.diam A / (n : ℝ) := by simp [mul_div_assoc]

/-- **Quantitative Shapley–Folkman–Starr bound on the convex hull**: for any bounded set
$A \subseteq E$ and $n \ne 0$,
$d_H(\frac{1}{n} A_n, \mathrm{co}(A)) \le \frac{\dim(E)\,\mathrm{diam}(A)}{n}$. -/
theorem hausdorffDist_scaledMinkowskiSum_convexHull_le {A : Set E} (hA : IsBounded A)
    {n : ℕ} (hn : n ≠ 0) :
    Metric.hausdorffDist (scaledMinkowskiSum A n) (convexHull ℝ A) ≤
      (Module.finrank ℝ E : ℝ) * Metric.diam A / (n : ℝ) := by
  have hr : 0 ≤ (Module.finrank ℝ E : ℝ) * Metric.diam A / (n : ℝ) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) Metric.diam_nonneg) (Nat.cast_nonneg n)
  refine Metric.hausdorffDist_le_of_mem_dist hr
    (fun x hx ↦ ⟨x, scaledMinkowskiSum_subset_convexHull hn hx, by simpa using hr⟩)
    (fun x hx ↦ ?_)
  obtain ⟨y, hy, hxy⟩ := exists_mem_scaledMinkowskiSum_dist_le hA hn hx
  exact ⟨y, hy, hxy⟩

/-- **Quantitative Shapley–Folkman–Starr Hausdorff bound**: for any bounded (in particular,
compact) set $A \subseteq E$ in a finite-dimensional real normed space and any $n \ne 0$,
$d_H(\frac{1}{n} A_n, \overline{\mathrm{co}}(A)) \le \frac{\dim(E)\,\mathrm{diam}(A)}{n}$. -/
theorem hausdorffDist_scaledMinkowskiSum_closure_convexHull_le {A : Set E} (hA : IsBounded A)
    {n : ℕ} (hn : n ≠ 0) :
    Metric.hausdorffDist (scaledMinkowskiSum A n) (closure (convexHull ℝ A)) ≤
      (Module.finrank ℝ E : ℝ) * Metric.diam A / (n : ℝ) := by
  rw [Metric.hausdorffDist_closure₂]
  exact hausdorffDist_scaledMinkowskiSum_convexHull_le hA hn

/-- **$O(1/n)$ Hausdorff convergence rate for scaled Minkowski sums**: for any bounded (in
particular, compact) set $A \subseteq E$,
$d_H(\frac{1}{n} A_n, \overline{\mathrm{co}}(A)) = O(1/n)$ as $n \to \infty$. -/
theorem isBigO_hausdorffDist_scaledMinkowskiSum_closure_convexHull {A : Set E}
    (hA : IsBounded A) :
    (fun n : ℕ ↦ Metric.hausdorffDist (scaledMinkowskiSum A n) (closure (convexHull ℝ A)))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  refine Asymptotics.IsBigO.of_bound ((Module.finrank ℝ E : ℝ) * Metric.diam A) ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [Real.norm_of_nonneg Metric.hausdorffDist_nonneg,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), ← div_eq_mul_inv]
  exact hausdorffDist_scaledMinkowskiSum_closure_convexHull_le hA hn

/-- **Hausdorff convergence $\frac{1}{n} A_n \to \overline{\mathrm{co}}(A)$**: for any bounded (in
particular, compact) set $A \subseteq E$,
$d_H(\frac{1}{n} A_n, \overline{\mathrm{co}}(A)) \to 0$ as $n \to \infty$. -/
theorem tendsto_hausdorffDist_scaledMinkowskiSum_closure_convexHull {A : Set E}
    (hA : IsBounded A) :
    Tendsto (fun n : ℕ ↦ Metric.hausdorffDist (scaledMinkowskiSum A n) (closure (convexHull ℝ A)))
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.hausdorffDist_nonneg)
    ((eventually_ne_atTop 0).mono fun n hn ↦
      hausdorffDist_scaledMinkowskiSum_closure_convexHull_le hA hn) ?_
  simpa using (tendsto_const_nhds (x := (Module.finrank ℝ E : ℝ) * Metric.diam A)).div_atTop
    tendsto_natCast_atTop_atTop

/-- Compact-set specialization of `tendsto_hausdorffDist_scaledMinkowskiSum_closure_convexHull`
(Theorem III.1). -/
theorem isCompact_tendsto_hausdorffDist_scaledMinkowskiSum_closure_convexHull
    {A : Set E} (hA : IsCompact A) :
    Tendsto (fun n : ℕ ↦ Metric.hausdorffDist (scaledMinkowskiSum A n) (closure (convexHull ℝ A)))
      atTop (𝓝 0) :=
  tendsto_hausdorffDist_scaledMinkowskiSum_closure_convexHull hA.isBounded

/-- **Theorem III.1 (Shapley–Folkman–Starr Hausdorff convergence)**: for any compact set
$A \subseteq E$ in a finite-dimensional real normed space,
$\frac{1}{n} A_n \to \overline{\mathrm{co}}(A)$ in the Hausdorff metric at rate $O(1/n)$ as
$n \to \infty$. -/
theorem theorem_3_1 {A : Set E} (hA : IsCompact A) :
    Tendsto
        (fun n : ℕ ↦ Metric.hausdorffDist (scaledMinkowskiSum A n) (closure (convexHull ℝ A)))
        atTop (𝓝 0) ∧
      (fun n : ℕ ↦ Metric.hausdorffDist (scaledMinkowskiSum A n) (closure (convexHull ℝ A)))
        =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) :=
  ⟨isCompact_tendsto_hausdorffDist_scaledMinkowskiSum_closure_convexHull hA,
    isBigO_hausdorffDist_scaledMinkowskiSum_closure_convexHull hA.isBounded⟩

end ShapleyFolkmanStarr

end Papers.arxiv_2507_01044
