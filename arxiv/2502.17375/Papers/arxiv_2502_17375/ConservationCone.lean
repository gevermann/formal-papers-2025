module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Franco, J. J. L. Velázquez, "The
   adaptation property in non-equilibrium chemical systems", arXiv:2502.17375 (v1),
   https://arxiv.org/abs/2502.17375. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2502_17375.Defs
public import Papers.arxiv_2502_17375.DetailedBalance

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.StdBasis

/-!
# Extreme Rays of the Conservation Cone and $\mathcal{M}$-Connectivity

Develops the polyhedral structure of the nonnegative conservation cone $\mathcal{M}_+$, the
repaired extreme-ray generation and positive-basis theorems for conservative kinetic systems, the
four-species closed counterexample to literal linear independence of extreme rays, and both the
pairwise and graph formulations of $\mathcal{M}$-connectivity from Franco and Velázquez
(`arXiv:2502.17375v1`).

## Main declarations

- `Papers.arxiv_2502_17375.vecSupport`: coordinate support
  $\{i \in \mathrm{Fin}\,N : v_i \neq 0\}$ of $v \in \mathbb{R}^N$.
- `Papers.arxiv_2502_17375.KineticSystem.IsExtremeRayGenerator`,
  `Papers.arxiv_2502_17375.KineticSystem.isExtremeRayGenerator_iff_isFaceOf_hull`,
  `Papers.arxiv_2502_17375.KineticSystem.isExtremeRayGenerator_iff_support_minimal`,
  `Papers.arxiv_2502_17375.KineticSystem.exists_pos_smul_of_same_vecSupport`: extreme ray
  generators of $\mathcal{M}_+$, equivalence with one-dimensional faces, support-minimality
  characterization, and uniqueness up to positive scaling per support.
- `Papers.arxiv_2502_17375.KineticSystem.mem_conservationCone_eq_sum_extremeRays`,
  `Papers.arxiv_2502_17375.KineticSystem.extremeRayGenerators`,
  `Papers.arxiv_2502_17375.KineticSystem.exists_finset_extremeRays_span_conservationCone`,
  `Papers.arxiv_2502_17375.KineticSystem.span_extremeRays_eq_conservationSpace`,
  `Papers.arxiv_2502_17375.KineticSystem.exists_basis_extremeRays_of_isConservative`:
  Minkowski--Weyl decomposition of $\mathcal{M}_+$, canonical $\ell^1$-normalized extreme-ray
  representatives, and existence of an extreme-ray basis of $\mathcal{M}$ for conservative systems.
- `Papers.arxiv_2502_17375.fourSpeciesNonSimplicial`,
  `Papers.arxiv_2502_17375.fourSpeciesNonSimplicial_isClosed`,
  `Papers.arxiv_2502_17375.fourSpeciesNonSimplicial_finrank_conservationSpace`,
  `Papers.arxiv_2502_17375.not_linearIndependent_fourSpeciesExtremeRay`: closed conservative
  four-species network $(1)+(2) \leftrightarrows (3)+(4)$ with $\dim \mathcal{M} = 3$ and four
  linearly dependent extreme rays.
- `Papers.arxiv_2502_17375.KineticSystem.AreMConnected`,
  `Papers.arxiv_2502_17375.KineticSystem.areMConnected_iff_dotProduct_ne_zero`,
  `Papers.arxiv_2502_17375.KineticSystem.IsPairwiseMConnected`,
  `Papers.arxiv_2502_17375.KineticSystem.mConnectivityGraph`,
  `Papers.arxiv_2502_17375.KineticSystem.IsGraphMConnected`,
  `Papers.arxiv_2502_17375.KineticSystem.not_isGraphMConnected_of_conservation_split`,
  `Papers.arxiv_2502_17375.KineticSystem.not_isPairwiseMConnected_of_simplicial_finrank_ge_two`:
  species $\mathcal{M}$-connectivity, non-factorization bridge, and failure of pairwise
  $\mathcal{M}$-connectivity on simplicial cones of dimension at least two.

## Source correspondence

- `main.tex` (`arXiv:2502.17375v1`):
  - Section 1 (lines 256--261): conservation-law factorization negated by `IsGraphMConnected` via
    `not_isGraphMConnected_of_conservation_split`.
  - Section 2.1, Lemma `\label{lem:positivity of the conservation laws}` (lines 361--366):
    `span_extremeRays_eq_conservationSpace`, `exists_basis_extremeRays_of_isConservative`, and
    counterexample `fourSpeciesNonSimplicial`.
  - Section 3.4 (lines 923--933, 1068--1084): `AreMConnected`,
    `areMConnected_iff_dotProduct_ne_zero`, `IsPairwiseMConnected`, `mConnectivityGraph`,
    `IsGraphMConnected`, `not_isGraphMConnected_of_conservation_split`.

## Formalization Notes

- Lemma `\label{lem:positivity of the conservation laws}` (lines 362--365) asserts that the set of
  extreme rays of $\mathcal{M}_+$ is a basis of $\mathcal{M}$; `fourSpeciesNonSimplicial` gives a
  closed conservative four-species network with $\dim \mathcal{M} = 3$ and four extreme rays.
  Repaired in `span_extremeRays_eq_conservationSpace` and
  `exists_basis_extremeRays_of_isConservative`.
- The definition of $\mathcal{M}$-connectivity (lines 929--933) requires every pair $i, j$ to be
  $\mathcal{M}$-connected (`IsPairwiseMConnected`), which is impossible whenever $\mathcal{M}_+$
  is simplicial with $\dim \mathcal{M} \ge 2$
  (`not_isPairwiseMConnected_of_simplicial_finrank_ge_two`), whereas connected
  `mConnectivityGraph` (`IsGraphMConnected`) captures non-factorization and suffices for the
  closed-system non-adaptation argument.
-/

public section

open Finset Set
open scoped Matrix NNReal

namespace Papers.arxiv_2502_17375

/-! ## Coordinate Support of Real Vectors -/

/-- The coordinate support $\{i \in \mathrm{Fin}\,N : v_i \neq 0\}$ of a vector
$v \in \mathbb{R}^N$. -/
noncomputable def vecSupport {N : ℕ} (v : Fin N → ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ v i ≠ 0

theorem vecSupport_def {N : ℕ} (v : Fin N → ℝ) :
    vecSupport v = Finset.univ.filter (fun i ↦ v i ≠ 0) := by rfl

@[simp]
theorem mem_vecSupport {N : ℕ} {v : Fin N → ℝ} {i : Fin N} :
    i ∈ vecSupport v ↔ v i ≠ 0 := by
  simp [vecSupport]

@[simp]
theorem vecSupport_eq_empty {N : ℕ} {v : Fin N → ℝ} :
    vecSupport v = ∅ ↔ v = 0 := by
  constructor
  · intro h
    ext i
    have hi : i ∉ vecSupport v := by simp [h]
    simpa using hi
  · rintro rfl
    ext i
    simp

theorem vecSupport_nonempty_iff {N : ℕ} {v : Fin N → ℝ} :
    (vecSupport v).Nonempty ↔ v ≠ 0 := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, vecSupport_eq_empty]

/-- Nonzero scalar multiplication preserves coordinate support. -/
theorem vecSupport_smul_of_ne_zero {N : ℕ} {c : ℝ} (hc : c ≠ 0) (v : Fin N → ℝ) :
    vecSupport (c • v) = vecSupport v := by
  ext i
  simp [Pi.smul_apply, smul_eq_mul, hc]

/-- A coordinate of a nonnegative vector lies in its support iff it is strictly positive. -/
theorem mem_vecSupport_of_nonneg {N : ℕ} {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) {i : Fin N} :
    i ∈ vecSupport v ↔ 0 < v i := by
  rw [mem_vecSupport]
  exact ⟨fun hne ↦ lt_of_le_of_ne (hv i) hne.symm, ne_of_gt⟩

/-- The support of the sum of two nonnegative vectors is the union of their supports. -/
theorem vecSupport_add_of_nonneg {N : ℕ} {u v : Fin N → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hv : ∀ i, 0 ≤ v i) :
    vecSupport (u + v) = vecSupport u ∪ vecSupport v := by
  have huv : ∀ i, 0 ≤ (u + v) i := fun i ↦ add_nonneg (hu i) (hv i)
  ext i
  rw [Finset.mem_union, mem_vecSupport_of_nonneg huv, mem_vecSupport_of_nonneg hu,
    mem_vecSupport_of_nonneg hv, Pi.add_apply]
  constructor
  · intro hpos
    by_contra h
    push Not at h
    linarith [hu i, hv i]
  · rintro (hui | hvi) <;> linarith [hu i, hv i]

/-! ## Extreme Rays of the Conservation Cone and Positive Bases -/

namespace KineticSystem

variable {N : ℕ} (S : KineticSystem N)

/-- A vector $m \in \mathbb{R}^N$ is an extreme ray generator of the nonnegative conservation cone
$\mathcal{M}_+$ if $m \in \mathcal{M}_+$, $m \neq 0$, and every decomposition $u + v = m$ in
$\mathcal{M}_+$ forces $u$ and $v$ to be nonnegative scalar multiples of $m$. -/
def IsExtremeRayGenerator (m : Fin N → ℝ) : Prop :=
  m ∈ S.conservationCone ∧ m ≠ 0 ∧
    ∀ u v, u ∈ S.conservationCone → v ∈ S.conservationCone → u + v = m →
      (∃ a : ℝ, 0 ≤ a ∧ u = a • m) ∧ (∃ b : ℝ, 0 ≤ b ∧ v = b • m)

theorem isExtremeRayGenerator_def (m : Fin N → ℝ) :
    S.IsExtremeRayGenerator m ↔
      m ∈ S.conservationCone ∧ m ≠ 0 ∧
        ∀ u v, u ∈ S.conservationCone → v ∈ S.conservationCone → u + v = m →
          (∃ a : ℝ, 0 ≤ a ∧ u = a • m) ∧ (∃ b : ℝ, 0 ≤ b ∧ v = b • m) :=
  Iff.rfl

@[simp]
theorem isExtremeRayGenerator_withRate_iff (K' : (Fin N → ℤ) → ℝ)
    (hK' : ∀ R ∈ S.reactions, 0 < K' R) (m : Fin N → ℝ) :
    (S.withRate K' hK').IsExtremeRayGenerator m ↔ S.IsExtremeRayGenerator m := by
  simp only [isExtremeRayGenerator_def, conservationCone_withRate]

/-- Every extreme ray generator belongs to the conservation cone $\mathcal{M}_+$. -/
theorem IsExtremeRayGenerator.mem_conservationCone {S : KineticSystem N} {m : Fin N → ℝ}
    (hm : S.IsExtremeRayGenerator m) : m ∈ S.conservationCone := hm.1

/-- Every extreme ray generator is nonzero. -/
theorem IsExtremeRayGenerator.ne_zero {S : KineticSystem N} {m : Fin N → ℝ}
    (hm : S.IsExtremeRayGenerator m) : m ≠ 0 := hm.2.1

/-- Every extreme ray generator lies in the conservation space $\mathcal{M}$. -/
theorem IsExtremeRayGenerator.mem_conservationSpace {S : KineticSystem N} {m : Fin N → ℝ}
    (hm : S.IsExtremeRayGenerator m) : m ∈ S.conservationSpace :=
  (S.mem_conservationCone_iff.mp hm.1).1

/-- Every coordinate of an extreme ray generator is nonnegative. -/
theorem IsExtremeRayGenerator.nonneg {S : KineticSystem N} {m : Fin N → ℝ}
    (hm : S.IsExtremeRayGenerator m) (i : Fin N) : 0 ≤ m i :=
  (S.mem_conservationCone_iff.mp hm.1).2 i

private lemma smul_mem_conservationCone {S : KineticSystem N} {m : Fin N → ℝ}
    (hm : m ∈ S.conservationCone) {c : ℝ} (hc : 0 ≤ c) :
    c • m ∈ S.conservationCone := by
  rw [mem_conservationCone_iff] at hm ⊢
  exact ⟨S.conservationSpace.smul_mem c hm.1, fun i ↦ mul_nonneg hc (hm.2 i)⟩

/-- Positive scalar multiples of extreme ray generators remain extreme ray generators. -/
theorem IsExtremeRayGenerator.smul_pos {S : KineticSystem N} {m : Fin N → ℝ}
    (hm : S.IsExtremeRayGenerator m) {c : ℝ} (hc : 0 < c) :
    S.IsExtremeRayGenerator (c • m) := by
  refine ⟨smul_mem_conservationCone hm.1 hc.le, smul_ne_zero hc.ne' hm.2.1, ?_⟩
  intro u v hu hv huv
  have hu' : c⁻¹ • u ∈ S.conservationCone :=
    smul_mem_conservationCone hu (inv_nonneg.mpr hc.le)
  have hv' : c⁻¹ • v ∈ S.conservationCone :=
    smul_mem_conservationCone hv (inv_nonneg.mpr hc.le)
  have hsum : c⁻¹ • u + c⁻¹ • v = m := by
    rw [← smul_add, huv, inv_smul_smul₀ hc.ne']
  rcases hm.2.2 _ _ hu' hv' hsum with ⟨⟨a, ha, hua⟩, ⟨b, hb, hvb⟩⟩
  refine ⟨⟨a, ha, ?_⟩, ⟨b, hb, ?_⟩⟩
  · calc
      u = c • (c⁻¹ • u) := (smul_inv_smul₀ hc.ne' u).symm
      _ = c • (a • m) := by rw [hua]
      _ = a • (c • m) := smul_comm c a m
  · calc
      v = c • (c⁻¹ • v) := (smul_inv_smul₀ hc.ne' v).symm
      _ = c • (b • m) := by rw [hvb]
      _ = b • (c • m) := smul_comm c b m

/-- A nonzero vector $m$ is an extreme ray generator of $\mathcal{M}_+$ if and only if the ray
$\mathrm{hull}_{\mathbb{R}_{\ge 0}}\{m\}$ is a face of the pointed cone $\mathcal{M}_+$. -/
theorem isExtremeRayGenerator_iff_isFaceOf_hull {m : Fin N → ℝ} :
    S.IsExtremeRayGenerator m ↔
      m ≠ 0 ∧ (PointedCone.hull ℝ ({m} : Set (Fin N → ℝ))).IsFaceOf S.conservationCone := by
  constructor
  · rintro ⟨hm, hm0, hdecomp⟩
    refine ⟨hm0, PointedCone.IsFaceOf.of_mem_of_add_mem_left ?_ ?_⟩
    · intro y hy
      rw [PointedCone.mem_hull_singleton] at hy
      rcases hy with ⟨r, hr, rfl⟩
      exact smul_mem_conservationCone hm hr
    · intro x y hx hy hxy
      rw [PointedCone.mem_hull_singleton] at hxy ⊢
      rcases hxy with ⟨r, hr, hrxy⟩
      rcases eq_or_lt_of_le hr with rfl | hrpos
      · refine ⟨0, le_rfl, ?_⟩
        rw [zero_smul] at hrxy ⊢
        ext i
        simp only [Pi.zero_apply]
        have hxi := (S.mem_conservationCone_iff.mp hx).2 i
        have hyi := (S.mem_conservationCone_iff.mp hy).2 i
        have hsumi : x i + y i = 0 := by
          simpa [Pi.add_apply, Pi.zero_apply] using congrFun hrxy.symm i
        linarith
      · have hx' : r⁻¹ • x ∈ S.conservationCone :=
          smul_mem_conservationCone hx (inv_nonneg.mpr hrpos.le)
        have hy' : r⁻¹ • y ∈ S.conservationCone :=
          smul_mem_conservationCone hy (inv_nonneg.mpr hrpos.le)
        have hsum : r⁻¹ • x + r⁻¹ • y = m := by
          rw [← smul_add, ← hrxy, inv_smul_smul₀ hrpos.ne']
        rcases (hdecomp _ _ hx' hy' hsum).1 with ⟨a, ha, hxa⟩
        refine ⟨r * a, mul_nonneg hrpos.le ha, ?_⟩
        calc
          (r * a) • m = r • (a • m) := mul_smul r a m
          _ = r • (r⁻¹ • x) := by rw [← hxa]
          _ = x := smul_inv_smul₀ hrpos.ne' x
  · rintro ⟨hm0, hF⟩
    have hm_hull : m ∈ PointedCone.hull ℝ ({m} : Set (Fin N → ℝ)) :=
      PointedCone.subset_hull (Set.mem_singleton m)
    refine ⟨hF.le hm_hull, hm0, ?_⟩
    intro u v hu hv huv
    have huv_mem : u + v ∈ PointedCone.hull ℝ ({m} : Set (Fin N → ℝ)) := huv.symm ▸ hm_hull
    have hu_mem := hF.mem_of_add_mem_left hu hv huv_mem
    have hv_mem := hF.mem_of_add_mem_right hu hv huv_mem
    rw [PointedCone.mem_hull_singleton] at hu_mem hv_mem
    rcases hu_mem with ⟨a, ha, rfl⟩
    rcases hv_mem with ⟨b, hb, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩

/-- Key subtraction step on $\mathcal{M}_+$: whenever $w, x \in \mathcal{M}_+$ satisfy $w \neq 0$
and $\mathrm{supp}\,w \subseteq \mathrm{supp}\,x$, scaling $w$ by the minimum ratio
$x_i / w_i$ over $i \in \mathrm{supp}\,w$ produces $t > 0$ such that $x - t w \in \mathcal{M}_+$
with strictly smaller support than $x$. -/
private lemma exists_pos_sub_mem_conservationCone_ssubset {w x : Fin N → ℝ}
    (hw : w ∈ S.conservationCone) (hw0 : w ≠ 0) (hx : x ∈ S.conservationCone)
    (hsub : vecSupport w ⊆ vecSupport x) :
    ∃ t : ℝ, 0 < t ∧ x - t • w ∈ S.conservationCone ∧
      vecSupport (x - t • w) ⊂ vecSupport x := by
  have hw_space := (S.mem_conservationCone_iff.mp hw).1
  have hw_nn := (S.mem_conservationCone_iff.mp hw).2
  have hx_space := (S.mem_conservationCone_iff.mp hx).1
  have hx_nn := (S.mem_conservationCone_iff.mp hx).2
  have hne : (vecSupport w).Nonempty := vecSupport_nonempty_iff.mpr hw0
  let ratios := (vecSupport w).image fun i ↦ x i / w i
  have hratios : ratios.Nonempty := hne.image _
  let t : ℝ := ratios.min' hratios
  have ht_mem : t ∈ ratios := Finset.min'_mem ratios hratios
  rcases Finset.mem_image.mp ht_mem with ⟨i₁, hi₁, hti₁⟩
  have hwi₁ : 0 < w i₁ := (mem_vecSupport_of_nonneg hw_nn).mp hi₁
  have hxi₁ : 0 < x i₁ := (mem_vecSupport_of_nonneg hx_nn).mp (hsub hi₁)
  have ht_pos : 0 < t := hti₁ ▸ div_pos hxi₁ hwi₁
  have hdiff_nn : ∀ i : Fin N, 0 ≤ (x - t • w) i := by
    intro i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ vecSupport w
    · have hwi : 0 < w i := (mem_vecSupport_of_nonneg hw_nn).mp hi
      have hle : t ≤ x i / w i := Finset.min'_le ratios _ (Finset.mem_image_of_mem _ hi)
      have hmul : t * w i ≤ x i := (le_div_iff₀ hwi).mp hle
      linarith
    · rw [mem_vecSupport, not_not] at hi
      rw [hi, mul_zero, sub_zero]
      exact hx_nn i
  have hdiff_cone : x - t • w ∈ S.conservationCone :=
    S.mem_conservationCone_iff.mpr
      ⟨S.conservationSpace.sub_mem hx_space (S.conservationSpace.smul_mem t hw_space), hdiff_nn⟩
  refine ⟨t, ht_pos, hdiff_cone, ?_⟩
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨i₁, hsub hi₁, ?_⟩
    rw [mem_vecSupport, not_not]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hti₁]
    rw [div_mul_cancel₀ _ hwi₁.ne', sub_self]
  · intro i hi
    rw [mem_vecSupport] at hi ⊢
    intro hxi0
    apply hi
    have hwi0 : w i = 0 := by
      by_contra hwi_ne
      exact hsub (mem_vecSupport.mpr hwi_ne) |> mem_vecSupport.mp <| hxi0
    simp [hxi0, hwi0]

private lemma exists_pos_smul_of_support_minimal {m w : Fin N → ℝ}
    (hm : m ∈ S.conservationCone)
    (hmin : ∀ z ∈ S.conservationCone, z ≠ 0 → vecSupport z ⊆ vecSupport m →
      vecSupport z = vecSupport m)
    (hw : w ∈ S.conservationCone) (hw0 : w ≠ 0) (hsub : vecSupport w ⊆ vecSupport m) :
    ∃ c : ℝ, 0 < c ∧ w = c • m := by
  have heq : vecSupport w = vecSupport m := hmin w hw hw0 hsub
  obtain ⟨t, ht_pos, hdiff_cone, hssub⟩ :=
    S.exists_pos_sub_mem_conservationCone_ssubset hm (by
      intro hm0
      rw [hm0, vecSupport_eq_empty.mpr rfl, Finset.subset_empty, vecSupport_eq_empty] at hsub
      exact hw0 hsub) hw heq.symm.subset
  have hdiff_zero : w - t • m = 0 := by
    by_contra hne
    have hsub' : vecSupport (w - t • m) ⊆ vecSupport m := hssub.subset.trans heq.subset
    have heq' : vecSupport (w - t • m) = vecSupport m := hmin _ hdiff_cone hne hsub'
    exact hssub.ne (heq'.trans heq.symm)
  exact ⟨t, ht_pos, sub_eq_zero.mp hdiff_zero⟩

/-- Support-minimality characterization of extreme rays of $\mathcal{M}_+$: a vector $m$ generates
an extreme ray of $\mathcal{M}_+$ if and only if $m \in \mathcal{M}_+ \setminus \{0\}$ has minimal
coordinate support among nonzero elements of $\mathcal{M}_+$. -/
theorem isExtremeRayGenerator_iff_support_minimal {m : Fin N → ℝ} :
    S.IsExtremeRayGenerator m ↔
      m ∈ S.conservationCone ∧ m ≠ 0 ∧
        ∀ w ∈ S.conservationCone, w ≠ 0 → vecSupport w ⊆ vecSupport m →
          vecSupport w = vecSupport m := by
  constructor
  · rintro ⟨hm, hm0, hdecomp⟩
    refine ⟨hm, hm0, ?_⟩
    intro w hw hw0 hsub
    obtain ⟨t, ht_pos, hdiff_cone, _⟩ :=
      S.exists_pos_sub_mem_conservationCone_ssubset hw hw0 hm hsub
    have htw_cone : t • w ∈ S.conservationCone := smul_mem_conservationCone hw ht_pos.le
    have hsum : t • w + (m - t • w) = m := add_sub_cancel _ _
    rcases (hdecomp _ _ htw_cone hdiff_cone hsum).1 with ⟨a, ha, htw_eq⟩
    have ha_ne : a ≠ 0 := by
      intro ha0
      rw [ha0, zero_smul] at htw_eq
      exact smul_ne_zero ht_pos.ne' hw0 htw_eq
    have hw_eq : w = (t⁻¹ * a) • m := by
      calc
        w = t⁻¹ • (t • w) := (inv_smul_smul₀ ht_pos.ne' w).symm
        _ = t⁻¹ • (a • m) := by rw [htw_eq]
        _ = (t⁻¹ * a) • m := (mul_smul t⁻¹ a m).symm
    rw [hw_eq, vecSupport_smul_of_ne_zero (mul_ne_zero (inv_ne_zero ht_pos.ne') ha_ne)]
  · rintro ⟨hm, hm0, hmin⟩
    refine ⟨hm, hm0, ?_⟩
    intro u v hu hv huv
    have hu_nn := (S.mem_conservationCone_iff.mp hu).2
    have hv_nn := (S.mem_conservationCone_iff.mp hv).2
    have hsupp_union : vecSupport m = vecSupport u ∪ vecSupport v := by
      rw [← huv, vecSupport_add_of_nonneg hu_nn hv_nn]
    have hu_sub : vecSupport u ⊆ vecSupport m := by
      rw [hsupp_union]; exact Finset.subset_union_left
    have hv_sub : vecSupport v ⊆ vecSupport m := by
      rw [hsupp_union]; exact Finset.subset_union_right
    constructor
    · by_cases hu0 : u = 0
      · exact ⟨0, le_rfl, by simp [hu0]⟩
      · obtain ⟨a, ha, rfl⟩ := S.exists_pos_smul_of_support_minimal hm hmin hu hu0 hu_sub
        exact ⟨a, ha.le, rfl⟩
    · by_cases hv0 : v = 0
      · exact ⟨0, le_rfl, by simp [hv0]⟩
      · obtain ⟨b, hb, rfl⟩ := S.exists_pos_smul_of_support_minimal hm hmin hv hv0 hv_sub
        exact ⟨b, hb.le, rfl⟩

/-- Any nonzero conservation law in $\mathcal{M}_+$ whose support is contained in that of an
extreme ray generator $v$ is a positive scalar multiple of $v$. -/
theorem exists_pos_smul_of_vecSupport_subset {u v : Fin N → ℝ}
    (hu : u ∈ S.conservationCone) (hu0 : u ≠ 0) (hv : S.IsExtremeRayGenerator v)
    (hsub : vecSupport u ⊆ vecSupport v) :
    ∃ c : ℝ, 0 < c ∧ u = c • v := by
  rcases S.isExtremeRayGenerator_iff_support_minimal.mp hv with ⟨hv_cone, _, hv_min⟩
  exact S.exists_pos_smul_of_support_minimal hv_cone hv_min hu hu0 hsub

/-- Two extreme ray generators of $\mathcal{M}_+$ with the same coordinate support differ by a
strictly positive scalar factor, so each subset of $\mathrm{Fin}\,N$ supports at most one extreme
ray. -/
theorem exists_pos_smul_of_same_vecSupport {u v : Fin N → ℝ}
    (hu : S.IsExtremeRayGenerator u) (hv : S.IsExtremeRayGenerator v)
    (hsupp : vecSupport u = vecSupport v) :
    ∃ c : ℝ, 0 < c ∧ u = c • v :=
  S.exists_pos_smul_of_vecSupport_subset hu.mem_conservationCone hu.ne_zero hv hsupp.subset

/-- Minkowski--Weyl decomposition for $\mathcal{M}_+$: every $x \in \mathcal{M}_+$ is a finite
nonnegative linear combination of extreme ray generators of $\mathcal{M}_+$. -/
theorem mem_conservationCone_eq_sum_extremeRays {x : Fin N → ℝ} (hx : x ∈ S.conservationCone) :
    ∃ (s : Finset (Fin N → ℝ)) (c : (Fin N → ℝ) → ℝ),
      (∀ m ∈ s, 0 ≤ c m) ∧ (∀ m ∈ s, S.IsExtremeRayGenerator m) ∧
        x = ∑ m ∈ s, c m • m := by
  suffices h : ∀ k : ℕ, ∀ y : Fin N → ℝ, y ∈ S.conservationCone → (vecSupport y).card = k →
      ∃ (s : Finset (Fin N → ℝ)) (c : (Fin N → ℝ) → ℝ),
        (∀ m ∈ s, 0 ≤ c m) ∧ (∀ m ∈ s, S.IsExtremeRayGenerator m) ∧
          y = ∑ m ∈ s, c m • m from
    h (vecSupport x).card x hx rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro y hy hcard
    by_cases hy0 : y = 0
    · exact ⟨∅, fun _ ↦ 0, by simp, by simp, by simp [hy0]⟩
    · by_cases hext : S.IsExtremeRayGenerator y
      · refine ⟨{y}, fun _ ↦ 1, ?_, ?_, ?_⟩
        · intro m _; exact zero_le_one
        · intro m hm; rw [Finset.mem_singleton] at hm; exact hm ▸ hext
        · simp
      · have hnotmin : ¬ ∀ w ∈ S.conservationCone, w ≠ 0 → vecSupport w ⊆ vecSupport y →
            vecSupport w = vecSupport y := by
          intro hmin
          exact hext (S.isExtremeRayGenerator_iff_support_minimal.mpr ⟨hy, hy0, hmin⟩)
        push Not at hnotmin
        rcases hnotmin with ⟨w, hw, hw0, hsub, hne⟩
        obtain ⟨t, ht_pos, hdiff_cone, hdiff_ssub⟩ :=
          S.exists_pos_sub_mem_conservationCone_ssubset hw hw0 hy hsub
        have htw_cone : t • w ∈ S.conservationCone := smul_mem_conservationCone hw ht_pos.le
        have htw_card : (vecSupport (t • w)).card < k := by
          rw [← hcard, vecSupport_smul_of_ne_zero ht_pos.ne']
          exact Finset.card_lt_card (lt_of_le_of_ne hsub hne)
        have hdiff_card : (vecSupport (y - t • w)).card < k := by
          rw [← hcard]
          exact Finset.card_lt_card hdiff_ssub
        obtain ⟨s₁, c₁, hc₁_nn, hc₁_ext, htw_eq⟩ :=
          ih _ htw_card (t • w) htw_cone rfl
        obtain ⟨s₂, c₂, hc₂_nn, hc₂_ext, hdiff_eq⟩ :=
          ih _ hdiff_card (y - t • w) hdiff_cone rfl
        refine ⟨s₁ ∪ s₂,
          fun m ↦ (if m ∈ s₁ then c₁ m else 0) + (if m ∈ s₂ then c₂ m else 0), ?_, ?_, ?_⟩
        · intro m _
          refine add_nonneg ?_ ?_
          · split_ifs with h1
            · exact hc₁_nn m h1
            · exact le_rfl
          · split_ifs with h2
            · exact hc₂_nn m h2
            · exact le_rfl
        · intro m hm
          rcases Finset.mem_union.mp hm with h1 | h2
          · exact hc₁_ext m h1
          · exact hc₂_ext m h2
        · have hsum1 : ∑ m ∈ s₁ ∪ s₂, (if m ∈ s₁ then c₁ m else 0) • m =
              ∑ m ∈ s₁, c₁ m • m := by
            rw [← Finset.sum_subset Finset.subset_union_left]
            · refine Finset.sum_congr rfl fun m hm ↦ by simp [hm]
            · intro m _ hm; simp [hm]
          have hsum2 : ∑ m ∈ s₁ ∪ s₂, (if m ∈ s₂ then c₂ m else 0) • m =
              ∑ m ∈ s₂, c₂ m • m := by
            rw [← Finset.sum_subset Finset.subset_union_right]
            · refine Finset.sum_congr rfl fun m hm ↦ by simp [hm]
            · intro m _ hm; simp [hm]
          calc
            y = t • w + (y - t • w) := (add_sub_cancel _ _).symm
            _ = (∑ m ∈ s₁, c₁ m • m) + ∑ m ∈ s₂, c₂ m • m := by rw [← htw_eq, ← hdiff_eq]
            _ = (∑ m ∈ s₁ ∪ s₂, (if m ∈ s₁ then c₁ m else 0) • m) +
                  ∑ m ∈ s₁ ∪ s₂, (if m ∈ s₂ then c₂ m else 0) • m := by rw [hsum1, hsum2]
            _ = ∑ m ∈ s₁ ∪ s₂,
                  ((if m ∈ s₁ then c₁ m else 0) + (if m ∈ s₂ then c₂ m else 0)) • m := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun m _ ↦ (add_smul _ _ _).symm

private lemma sum_pos_of_mem_conservationCone_ne_zero {w : Fin N → ℝ}
    (hw : w ∈ S.conservationCone) (hw0 : w ≠ 0) :
    0 < ∑ i : Fin N, w i := by
  have hw_nn := (S.mem_conservationCone_iff.mp hw).2
  obtain ⟨i₀, hi₀⟩ := vecSupport_nonempty_iff.mpr hw0
  have hpos : 0 < w i₀ := (mem_vecSupport_of_nonneg hw_nn).mp hi₀
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (fun i _ ↦ hw_nn i) (Finset.mem_univ i₀))

private lemma finite_unitExtremeRaySet :
    ({m : Fin N → ℝ | S.IsExtremeRayGenerator m ∧ ∑ i : Fin N, m i = 1}).Finite := by
  refine Finite.of_injective
    (f := fun m : {m : Fin N → ℝ | S.IsExtremeRayGenerator m ∧ ∑ i : Fin N, m i = 1} ↦
      vecSupport m.1) ?_
  rintro ⟨m₁, hm₁_ext, hm₁_sum⟩ ⟨m₂, hm₂_ext, hm₂_sum⟩ hsupp
  obtain ⟨c, _, hcm⟩ := S.exists_pos_smul_of_same_vecSupport hm₁_ext hm₂_ext hsupp
  have hc1 : c = 1 := by
    have h1 : ∑ i : Fin N, m₁ i = c * ∑ i : Fin N, m₂ i := by
      rw [hcm]
      simp [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hm₁_sum, hm₂_sum, mul_one] at h1
    exact h1.symm
  exact Subtype.ext (show m₁ = m₂ by rw [hcm, hc1, one_smul])

/-- The finite set of $\ell^1$-normalized extreme ray generators
$\{m \in \mathcal{M}_+ : m \text{ generates an extreme ray and } \sum_i m_i = 1\}$, selecting
exactly one canonical generator per extreme ray of $\mathcal{M}_+$. -/
noncomputable def extremeRayGenerators : Finset (Fin N → ℝ) :=
  S.finite_unitExtremeRaySet.toFinset

@[simp]
theorem mem_extremeRayGenerators_iff {m : Fin N → ℝ} :
    m ∈ S.extremeRayGenerators ↔ S.IsExtremeRayGenerator m ∧ ∑ i : Fin N, m i = 1 := by
  simp [extremeRayGenerators]

/-- The number of extreme rays of $\mathcal{M}_+$ is at most $2^N$. -/
theorem card_extremeRayGenerators_le : S.extremeRayGenerators.card ≤ 2 ^ N := by
  have hinj : Set.InjOn vecSupport (S.extremeRayGenerators : Set (Fin N → ℝ)) := by
    intro m₁ hm₁ m₂ hm₂ hsupp
    rw [Finset.mem_coe, mem_extremeRayGenerators_iff] at hm₁ hm₂
    obtain ⟨c, _, hcm⟩ := S.exists_pos_smul_of_same_vecSupport hm₁.1 hm₂.1 hsupp
    have hc1 : c = 1 := by
      have h1 : ∑ i : Fin N, m₁ i = c * ∑ i : Fin N, m₂ i := by
        rw [hcm]
        simp [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [hm₁.2, hm₂.2, mul_one] at h1
      exact h1.symm
    rw [hcm, hc1, one_smul]
  calc
    S.extremeRayGenerators.card
        ≤ (Finset.univ : Finset (Finset (Fin N))).card :=
          Finset.card_le_card_of_injOn vecSupport (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = 2 ^ N := by simp

/-- Every element of `S.extremeRayGenerators` is an extreme ray generator of $\mathcal{M}_+$. -/
theorem isExtremeRayGenerator_of_mem_extremeRayGenerators {m : Fin N → ℝ}
    (hm : m ∈ S.extremeRayGenerators) : S.IsExtremeRayGenerator m :=
  (S.mem_extremeRayGenerators_iff.mp hm).1

/-- Every extreme ray generator $w$ of $\mathcal{M}_+$ is a strictly positive scalar multiple of a
unique representative $m \in S.\mathrm{extremeRayGenerators}$. -/
theorem existsUnique_mem_extremeRayGenerators_pos_smul {w : Fin N → ℝ}
    (hw : S.IsExtremeRayGenerator w) :
    ∃! m : Fin N → ℝ, m ∈ S.extremeRayGenerators ∧ ∃ c : ℝ, 0 < c ∧ w = c • m := by
  have hs : 0 < ∑ i : Fin N, w i :=
    S.sum_pos_of_mem_conservationCone_ne_zero hw.mem_conservationCone hw.ne_zero
  let s := ∑ i : Fin N, w i
  refine ⟨s⁻¹ • w, ⟨?_, s, hs, (smul_inv_smul₀ hs.ne' w).symm⟩, ?_⟩
  · rw [mem_extremeRayGenerators_iff]
    refine ⟨hw.smul_pos (inv_pos.mpr hs), ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hs.ne'
  · rintro m' ⟨hm', c, hc, hwc⟩
    rw [mem_extremeRayGenerators_iff] at hm'
    have hcs : c = s := by
      have h1 : ∑ i : Fin N, w i = c * ∑ i : Fin N, m' i := by
        rw [hwc]
        simp [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [hm'.2, mul_one] at h1
      exact h1.symm
    rw [hcs] at hwc
    rw [hwc, inv_smul_smul₀ hs.ne']

/-- The nonnegative conservation cone $\mathcal{M}_+$ is the pointed conical hull of
`S.extremeRayGenerators`. -/
theorem conservationCone_eq_hull_extremeRayGenerators :
    S.conservationCone = PointedCone.hull ℝ (S.extremeRayGenerators : Set (Fin N → ℝ)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨s, c, hc_nn, hc_ext, rfl⟩ := S.mem_conservationCone_eq_sum_extremeRays hx
    refine Submodule.sum_mem (PointedCone.hull ℝ (S.extremeRayGenerators : Set (Fin N → ℝ))) ?_
    intro w hw
    obtain ⟨m, ⟨hm_mem, a, ha_pos, hwm⟩, _⟩ :=
      S.existsUnique_mem_extremeRayGenerators_pos_smul (hc_ext w hw)
    have hcw : c w • w = (c w * a) • m := by rw [hwm, mul_smul]
    rw [hcw]
    have hca : 0 ≤ c w * a := mul_nonneg (hc_nn w hw) ha_pos.le
    change (⟨c w * a, hca⟩ : ℝ≥0) • m ∈
      PointedCone.hull ℝ (S.extremeRayGenerators : Set (Fin N → ℝ))
    exact Submodule.smul_mem _ _ (PointedCone.subset_hull hm_mem)
  · intro x hx
    rw [PointedCone.mem_hull_set] at hx
    rcases hx with ⟨c, hsupp, hc_nn, rfl⟩
    rw [Finsupp.sum]
    refine Submodule.sum_mem S.conservationCone fun m hm ↦ ?_
    have hmB : m ∈ S.extremeRayGenerators := hsupp hm
    have hm_cone := (S.isExtremeRayGenerator_of_mem_extremeRayGenerators hmB).mem_conservationCone
    exact smul_mem_conservationCone hm_cone (hc_nn m)

/-- Existence of a finite family $B$ of extreme ray generators of $\mathcal{M}_+$ (at most $2^N$
generators, pairwise non-collinear) selecting a unique generator per extreme ray and generating
$\mathcal{M}_+$ as a pointed convex cone. -/
theorem exists_finset_extremeRays_span_conservationCone :
    ∃ B : Finset (Fin N → ℝ),
      B.card ≤ 2 ^ N ∧
      (∀ m ∈ B, S.IsExtremeRayGenerator m) ∧
      (∀ w, S.IsExtremeRayGenerator w →
        ∃! m, m ∈ B ∧ ∃ c : ℝ, 0 < c ∧ w = c • m) ∧
      S.conservationCone = PointedCone.hull ℝ (B : Set (Fin N → ℝ)) :=
  ⟨S.extremeRayGenerators, S.card_extremeRayGenerators_le,
    fun _ hm ↦ S.isExtremeRayGenerator_of_mem_extremeRayGenerators hm,
    fun _ hw ↦ S.existsUnique_mem_extremeRayGenerators_pos_smul hw,
    S.conservationCone_eq_hull_extremeRayGenerators⟩

/-- When the kinetic system is conservative, the linear span of the extreme ray generators of
$\mathcal{M}_+$ equals the full conservation space $\mathcal{M}$. -/
theorem span_extremeRays_eq_conservationSpace (hcons : S.IsConservative) :
    Submodule.span ℝ (S.extremeRayGenerators : Set (Fin N → ℝ)) = S.conservationSpace := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro m hm
    exact (S.isExtremeRayGenerator_of_mem_extremeRayGenerators hm).mem_conservationSpace
  · have hcone_le_span :
        (S.conservationCone : Set (Fin N → ℝ)) ⊆
          Submodule.span ℝ (S.extremeRayGenerators : Set (Fin N → ℝ)) := by
      intro y hy
      rw [S.conservationCone_eq_hull_extremeRayGenerators] at hy
      exact PointedCone.hull_le_span (R := ℝ) (S.extremeRayGenerators : Set (Fin N → ℝ)) hy
    rw [S.isConservative_def] at hcons
    rcases hcons with ⟨m₀, hm₀_space, hm₀_pos⟩
    have hm₀_cone : m₀ ∈ S.conservationCone :=
      S.mem_conservationCone_iff.mpr ⟨hm₀_space, fun i ↦ (hm₀_pos i).le⟩
    have hm₀_span : m₀ ∈ Submodule.span ℝ (S.extremeRayGenerators : Set (Fin N → ℝ)) :=
      hcone_le_span hm₀_cone
    intro x hx
    let C : ℝ := ∑ j : Fin N, |x j| / m₀ j
    have hshift_cone : x + C • m₀ ∈ S.conservationCone := by
      rw [S.mem_conservationCone_iff]
      refine ⟨S.conservationSpace.add_mem hx (S.conservationSpace.smul_mem C hm₀_space), ?_⟩
      intro i
      have hleC : |x i| / m₀ i ≤ C :=
        Finset.single_le_sum (fun j _ ↦ div_nonneg (abs_nonneg _) (hm₀_pos j).le)
          (Finset.mem_univ i)
      have habs : |x i| ≤ C * m₀ i := (div_le_iff₀ (hm₀_pos i)).mp hleC
      have hneg : -|x i| ≤ x i := neg_abs_le (x i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have hshift_span := hcone_le_span hshift_cone
    have hx_eq : x = (x + C • m₀) - C • m₀ := (add_sub_cancel_right x (C • m₀)).symm
    rw [hx_eq]
    exact Submodule.sub_mem _ hshift_span (Submodule.smul_mem _ C hm₀_span)

/-- Every conservative kinetic system admits a basis of its conservation space $\mathcal{M}$
consisting of extreme ray generators of the nonnegative cone $\mathcal{M}_+$. -/
theorem exists_basis_extremeRays_of_isConservative (hcons : S.IsConservative) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ S.conservationSpace)) ℝ S.conservationSpace,
      ∀ k, (b k : Fin N → ℝ) ∈ S.conservationCone ∧
        S.IsExtremeRayGenerator (b k : Fin N → ℝ) := by
  let s : Set S.conservationSpace :=
    {v : S.conservationSpace | (v : Fin N → ℝ) ∈ S.extremeRayGenerators}
  have himage : S.conservationSpace.subtype '' s =
      (S.extremeRayGenerators : Set (Fin N → ℝ)) := by
    ext m
    simp only [Set.mem_image, SetLike.mem_coe, s, Set.mem_ofPred_eq, Submodule.coe_subtype]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hm
      exact ⟨⟨m, (S.isExtremeRayGenerator_of_mem_extremeRayGenerators hm).mem_conservationSpace⟩,
        hm, rfl⟩
  have hspan_top : Submodule.span ℝ s = ⊤ := by
    apply Submodule.map_injective_of_injective S.conservationSpace.injective_subtype
    rw [Submodule.map_span, himage, S.span_extremeRays_eq_conservationSpace hcons,
      Submodule.map_top, Submodule.range_subtype]
  obtain ⟨f, hf_mem, hf_span, hf_li⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq (K := ℝ) (M := S.conservationSpace) (s := s)
  have htop_le : (⊤ : Submodule ℝ S.conservationSpace) ≤ Submodule.span ℝ (Set.range f) := by
    rw [hf_span, hspan_top]
  let b₀ : Module.Basis (Fin (Module.finrank ℝ (Submodule.span ℝ s))) ℝ S.conservationSpace :=
    Module.Basis.mk hf_li htop_le
  have hfin : Module.finrank ℝ (Submodule.span ℝ s) = Module.finrank ℝ S.conservationSpace := by
    rw [hspan_top, finrank_top]
  let b := b₀.reindex (finCongr hfin)
  refine ⟨b, fun k ↦ ?_⟩
  have hbk : b k = f ((finCongr hfin).symm k) := by
    simp [b, b₀, Module.Basis.reindex_apply, Module.Basis.mk_apply]
  have hmem : (b k : Fin N → ℝ) ∈ S.extremeRayGenerators := by
    rw [hbk]
    exact hf_mem _
  have hext := S.isExtremeRayGenerator_of_mem_extremeRayGenerators hmem
  exact ⟨hext.mem_conservationCone, hext⟩

/-! ## $\mathcal{M}$-Connectivity and Conservation Splits -/

/-- Two species $i, j \in \mathrm{Fin}\,N$ are $\mathcal{M}$-connected if there exists an extreme
ray generator $m$ of $\mathcal{M}_+$ with $m_i > 0$ and $m_j > 0$. -/
def AreMConnected (i j : Fin N) : Prop :=
  ∃ m : Fin N → ℝ, S.IsExtremeRayGenerator m ∧ 0 < m i ∧ 0 < m j

theorem areMConnected_def (i j : Fin N) :
    S.AreMConnected i j ↔ ∃ m : Fin N → ℝ, S.IsExtremeRayGenerator m ∧ 0 < m i ∧ 0 < m j :=
  Iff.rfl

/-- $\mathcal{M}$-connectivity is symmetric in the two species. -/
theorem AreMConnected.symm {S : KineticSystem N} {i j : Fin N} (h : S.AreMConnected i j) :
    S.AreMConnected j i := by
  rcases h with ⟨m, hm, hi, hj⟩
  exact ⟨m, hm, hj, hi⟩

/-- Commutativity of `S.AreMConnected`. -/
theorem areMConnected_comm (i j : Fin N) :
    S.AreMConnected i j ↔ S.AreMConnected j i :=
  ⟨AreMConnected.symm, AreMConnected.symm⟩

@[simp]
theorem areMConnected_withRate_iff (K' : (Fin N → ℤ) → ℝ)
    (hK' : ∀ R ∈ S.reactions, 0 < K' R) (i j : Fin N) :
    (S.withRate K' hK').AreMConnected i j ↔ S.AreMConnected i j := by
  simp only [areMConnected_def, isExtremeRayGenerator_withRate_iff]

/-- In a conservative kinetic system, every species is $\mathcal{M}$-connected to itself. -/
theorem IsConservative.areMConnected_self {S : KineticSystem N} (hcons : S.IsConservative)
    (i : Fin N) : S.AreMConnected i i := by
  rw [S.isConservative_def] at hcons
  rcases hcons with ⟨m₀, hm₀_space, hm₀_pos⟩
  have hm₀_cone : m₀ ∈ S.conservationCone :=
    S.mem_conservationCone_iff.mpr ⟨hm₀_space, fun j ↦ (hm₀_pos j).le⟩
  obtain ⟨s, c, hc_nn, hc_ext, hm₀_eq⟩ := S.mem_conservationCone_eq_sum_extremeRays hm₀_cone
  have hpos : 0 < ∑ m ∈ s, c m * m i := by
    have hi := congrFun hm₀_eq i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
    linarith [hm₀_pos i]
  have hex : ∃ m ∈ s, 0 < c m * m i := by
    by_contra h
    push Not at h
    have hle : ∑ m ∈ s, c m * m i ≤ 0 := Finset.sum_nonpos h
    linarith
  rcases hex with ⟨m, hm_s, hm_pos⟩
  have hmi_nn : 0 ≤ m i := (hc_ext m hm_s).nonneg i
  have hmi_pos : 0 < m i := by
    by_contra hle
    push Not at hle
    have hmi0 : m i = 0 := le_antisymm hle hmi_nn
    simp [hmi0] at hm_pos
  exact ⟨m, hc_ext m hm_s, hmi_pos, hmi_pos⟩

/-- For any finite family $m : \iota \to \mathbb{R}^N$ of extreme ray generators covering every
extreme ray of $\mathcal{M}_+$ up to positive scaling, species $i$ and $j$ are
$\mathcal{M}$-connected if and only if $\sum_k m_k(i) m_k(j) \neq 0$. -/
theorem areMConnected_iff_dotProduct_ne_zero {ι : Type*} [Fintype ι] (m : ι → Fin N → ℝ)
    (hm_ext : ∀ k : ι, S.IsExtremeRayGenerator (m k))
    (hm_cov : ∀ w : Fin N → ℝ, S.IsExtremeRayGenerator w →
      ∃ k : ι, ∃ c : ℝ, 0 < c ∧ w = c • m k)
    (i j : Fin N) :
    S.AreMConnected i j ↔ (∑ k : ι, m k i * m k j) ≠ 0 := by
  have hterm_nn : ∀ k : ι, 0 ≤ m k i * m k j :=
    fun k ↦ mul_nonneg ((hm_ext k).nonneg i) ((hm_ext k).nonneg j)
  constructor
  · rintro ⟨w, hw, hwi, hwj⟩
    obtain ⟨k₀, c, hc, rfl⟩ := hm_cov w hw
    have hmki : 0 < m k₀ i := pos_of_mul_pos_right (by simpa using hwi) hc.le
    have hmkj : 0 < m k₀ j := pos_of_mul_pos_right (by simpa using hwj) hc.le
    intro hsum0
    have hk0 : m k₀ i * m k₀ j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nn k).mp hsum0 k₀ (Finset.mem_univ k₀)
    exact (mul_pos hmki hmkj).ne' hk0
  · intro hne
    have hex : ∃ k ∈ (Finset.univ : Finset ι), m k i * m k j ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (Finset.sum_eq_zero h)
    rcases hex with ⟨k, _, hmul_ne⟩
    rcases mul_ne_zero_iff.mp hmul_ne with ⟨hki_ne, hkj_ne⟩
    have hki_pos : 0 < m k i := lt_of_le_of_ne ((hm_ext k).nonneg i) (Ne.symm hki_ne)
    have hkj_pos : 0 < m k j := lt_of_le_of_ne ((hm_ext k).nonneg j) (Ne.symm hkj_ne)
    exact ⟨m k, hm_ext k, hki_pos, hkj_pos⟩

/-- Pairwise $\mathcal{M}$-connectivity: every pair of species $i, j \in \mathrm{Fin}\,N$ lies in
the support of a common extreme ray of $\mathcal{M}_+$. -/
def IsPairwiseMConnected : Prop :=
  ∀ i j : Fin N, S.AreMConnected i j

theorem isPairwiseMConnected_def :
    S.IsPairwiseMConnected ↔ ∀ i j : Fin N, S.AreMConnected i j :=
  Iff.rfl

@[simp]
theorem isPairwiseMConnected_withRate_iff (K' : (Fin N → ℤ) → ℝ)
    (hK' : ∀ R ∈ S.reactions, 0 < K' R) :
    (S.withRate K' hK').IsPairwiseMConnected ↔ S.IsPairwiseMConnected := by
  simp only [isPairwiseMConnected_def, areMConnected_withRate_iff]

/-- The undirected $\mathcal{M}$-connectivity graph on $\mathrm{Fin}\,N$, whose edges join distinct
species $i \neq j$ that are $\mathcal{M}$-connected. -/
def mConnectivityGraph : SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ S.AreMConnected i j
  symm := ⟨fun _ _ ⟨hne, hconn⟩ ↦ ⟨hne.symm, hconn.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem mConnectivityGraph_adj_iff (i j : Fin N) :
    S.mConnectivityGraph.Adj i j ↔ i ≠ j ∧ S.AreMConnected i j := by rfl

@[simp]
theorem mConnectivityGraph_withRate (K' : (Fin N → ℤ) → ℝ)
    (hK' : ∀ R ∈ S.reactions, 0 < K' R) :
    (S.withRate K' hK').mConnectivityGraph = S.mConnectivityGraph := by
  ext i j
  simp

/-- Graph $\mathcal{M}$-connectivity: the $\mathcal{M}$-connectivity graph on $\mathrm{Fin}\,N$ is
connected. -/
def IsGraphMConnected : Prop :=
  S.mConnectivityGraph.Connected

theorem isGraphMConnected_def :
    S.IsGraphMConnected ↔ S.mConnectivityGraph.Connected :=
  Iff.rfl

@[simp]
theorem isGraphMConnected_withRate_iff (K' : (Fin N → ℤ) → ℝ)
    (hK' : ∀ R ∈ S.reactions, 0 < K' R) :
    (S.withRate K' hK').IsGraphMConnected ↔ S.IsGraphMConnected := by
  simp only [isGraphMConnected_def, mConnectivityGraph_withRate]

/-- Pairwise $\mathcal{M}$-connectivity implies graph $\mathcal{M}$-connectivity whenever
$\mathrm{Fin}\,N$ is nonempty. -/
theorem IsPairwiseMConnected.isGraphMConnected {S : KineticSystem N} [Nonempty (Fin N)]
    (h : S.IsPairwiseMConnected) : S.IsGraphMConnected := by
  refine ⟨fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; rfl
  · exact SimpleGraph.Adj.reachable ⟨hij, h i j⟩

private lemma indicator_nonneg_of_nonneg (A : Set (Fin N)) {m : Fin N → ℝ}
    (hm : ∀ k, 0 ≤ m k) (k : Fin N) : 0 ≤ A.indicator m k := by
  by_cases hk : k ∈ A
  · rw [Set.indicator_of_mem hk]
    exact hm k
  · rw [Set.indicator_of_notMem hk]

private lemma not_areMConnected_of_indicator_mem {A : Set (Fin N)}
    (hsplit : ∀ m ∈ S.conservationSpace, A.indicator m ∈ S.conservationSpace)
    {i j : Fin N} (hi : i ∈ A) (hj : j ∈ Aᶜ) :
    ¬ S.AreMConnected i j := by
  rintro ⟨m, hm_ext, hmi, hmj⟩
  have hm_space := hm_ext.mem_conservationSpace
  have hm_nn := hm_ext.nonneg
  let u : Fin N → ℝ := A.indicator m
  let v : Fin N → ℝ := Aᶜ.indicator m
  have huv : u + v = m := Set.indicator_self_add_compl A m
  have hu_space : u ∈ S.conservationSpace := hsplit m hm_space
  have hv_space : v ∈ S.conservationSpace := by
    have hv_eq : v = m - u := eq_sub_of_add_eq' huv
    rw [hv_eq]
    exact S.conservationSpace.sub_mem hm_space hu_space
  have hu_cone : u ∈ S.conservationCone :=
    S.mem_conservationCone_iff.mpr ⟨hu_space, indicator_nonneg_of_nonneg A hm_nn⟩
  have hv_cone : v ∈ S.conservationCone :=
    S.mem_conservationCone_iff.mpr ⟨hv_space, indicator_nonneg_of_nonneg Aᶜ hm_nn⟩
  rcases (hm_ext.2.2 u v hu_cone hv_cone huv).1 with ⟨a, _, hua⟩
  have hui : u i = m i := Set.indicator_of_mem hi m
  have huj : u j = 0 := Set.indicator_of_notMem hj m
  have ha1 : a = 1 := by
    have h1 : m i = a * m i := by
      simpa [u, hui, Pi.smul_apply, smul_eq_mul] using congrFun hua i
    nlinarith
  have hmj0 : m j = 0 := by
    have h2 : (0 : ℝ) = a * m j := by
      simpa [u, huj, Pi.smul_apply, smul_eq_mul] using congrFun hua j
    rw [ha1, one_mul] at h2
    exact h2.symm
  linarith

/-- If a nontrivial subset $A \subset \mathrm{Fin}\,N$ ($A \neq \emptyset$, $A^c \neq \emptyset$)
splits the conservation space in the sense that $\mathbf{1}_A m \in \mathcal{M}$ for every
$m \in \mathcal{M}$, then the kinetic system is not graph $\mathcal{M}$-connected. -/
theorem not_isGraphMConnected_of_conservation_split {A : Set (Fin N)}
    (hA : A.Nonempty) (hAc : Aᶜ.Nonempty)
    (hsplit : ∀ m ∈ S.conservationSpace, A.indicator m ∈ S.conservationSpace) :
    ¬ S.IsGraphMConnected := by
  rcases hA with ⟨i₀, hi₀⟩
  rcases hAc with ⟨j₀, hj₀⟩
  intro hconn
  obtain ⟨p⟩ := hconn.preconnected i₀ j₀
  have hwalk : ∀ {u w : Fin N}, S.mConnectivityGraph.Walk u w → u ∈ A → w ∈ A := by
    intro u w q
    induction q with
    | nil => exact id
    | @cons u v w hadj _ ih =>
      intro hu
      have hv : v ∈ A := by
        by_contra hv_not
        exact S.not_areMConnected_of_indicator_mem hsplit hu hv_not hadj.2
      exact ih hv
  exact hj₀ (hwalk p hi₀)

/-- Under a nontrivial conservation-space split $A \subset \mathrm{Fin}\,N$, pairwise
$\mathcal{M}$-connectivity also fails. -/
theorem not_isPairwiseMConnected_of_conservation_split {A : Set (Fin N)}
    (hA : A.Nonempty) (hAc : Aᶜ.Nonempty)
    (hsplit : ∀ m ∈ S.conservationSpace, A.indicator m ∈ S.conservationSpace) :
    ¬ S.IsPairwiseMConnected := by
  rcases hA with ⟨i₀, hi₀⟩
  rcases hAc with ⟨j₀, hj₀⟩
  have : Nonempty (Fin N) := ⟨i₀⟩
  intro hpw
  exact S.not_isGraphMConnected_of_conservation_split ⟨i₀, hi₀⟩ ⟨j₀, hj₀⟩ hsplit
    hpw.isGraphMConnected

private lemma finsupp_sum_eq_sum_of_support_subset_range {ι : Type*} [Fintype ι]
    {m : ι → Fin N → ℝ} (hinj : Function.Injective m)
    (c : (Fin N → ℝ) →₀ ℝ) (hsupp : (c.support : Set (Fin N → ℝ)) ⊆ Set.range m) :
    c.sum (fun y r ↦ r • y) = ∑ k : ι, c (m k) • m k := by
  classical
  rw [Finsupp.sum]
  have hsub : c.support ⊆ Finset.univ.image m := by
    intro y hy
    rcases hsupp hy with ⟨k, rfl⟩
    exact Finset.mem_image_of_mem m (Finset.mem_univ k)
  rw [Finset.sum_subset hsub]
  · exact Finset.sum_image fun _ _ _ _ h ↦ hinj h
  · intro y _ hy
    rw [Finsupp.notMem_support_iff.mp hy, zero_smul]

/-- For any linearly independent family $m : \iota \to \mathbb{R}^N$ of at least two vectors whose
pointed conical hull equals $\mathcal{M}_+$, pairwise $\mathcal{M}$-connectivity fails: each
generator $m_k$ has a private species $i_k$ where $m_k(i_k) > 0$ and $m_\ell(i_k) = 0$ for all
$\ell \neq k$. -/
theorem not_isPairwiseMConnected_of_linearIndependent_hull {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {m : ι → Fin N → ℝ} (hli : LinearIndependent ℝ m)
    (hcone : S.conservationCone = PointedCone.hull ℝ (Set.range m)) :
    ¬ S.IsPairwiseMConnected := by
  classical
  have hm_cone : ∀ k : ι, m k ∈ S.conservationCone := by
    intro k
    rw [hcone]
    exact PointedCone.subset_hull (Set.mem_range_self k)
  have hm_space : ∀ k : ι, m k ∈ S.conservationSpace :=
    fun k ↦ (S.mem_conservationCone_iff.mp (hm_cone k)).1
  have hm_nn : ∀ k : ι, ∀ i : Fin N, 0 ≤ m k i :=
    fun k ↦ (S.mem_conservationCone_iff.mp (hm_cone k)).2
  have hcov : ∀ w : Fin N → ℝ, S.IsExtremeRayGenerator w →
      ∃ k : ι, ∃ c : ℝ, 0 < c ∧ w = c • m k := by
    intro w hw
    have hw_hull : w ∈ PointedCone.hull ℝ (Set.range m) := hcone ▸ hw.mem_conservationCone
    rw [PointedCone.mem_hull_set] at hw_hull
    rcases hw_hull with ⟨c, hsupp, hc_nn, hcsum⟩
    have hsum_eq : w = ∑ k : ι, c (m k) • m k :=
      hcsum.symm.trans (finsupp_sum_eq_sum_of_support_subset_range hli.injective c hsupp)
    have hex_pos : ∃ k : ι, 0 < c (m k) := by
      by_contra h
      push Not at h
      apply hw.ne_zero
      rw [hsum_eq]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk0 : c (m k) = 0 := le_antisymm (h k) (hc_nn (m k))
      simp [hk0]
    rcases hex_pos with ⟨k₀, hk₀_pos⟩
    let u := c (m k₀) • m k₀
    let v := ∑ k ∈ Finset.univ.erase k₀, c (m k) • m k
    have hu_cone : u ∈ S.conservationCone := smul_mem_conservationCone (hm_cone k₀) hk₀_pos.le
    have hv_cone : v ∈ S.conservationCone :=
      Submodule.sum_mem S.conservationCone fun k _ ↦
        smul_mem_conservationCone (hm_cone k) (hc_nn (m k))
    have huv : u + v = w := by
      rw [hsum_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
    rcases (hw.2.2 u v hu_cone hv_cone huv).1 with ⟨a, ha_nn, hua⟩
    have hu_ne : u ≠ 0 := smul_ne_zero hk₀_pos.ne' (hli.ne_zero k₀)
    have ha_pos : 0 < a := lt_of_le_of_ne ha_nn fun ha0 ↦ hu_ne (by simpa [← ha0] using hua)
    refine ⟨k₀, a⁻¹ * c (m k₀), mul_pos (inv_pos.mpr ha_pos) hk₀_pos, ?_⟩
    calc
      w = a⁻¹ • (a • w) := (inv_smul_smul₀ ha_pos.ne' w).symm
      _ = a⁻¹ • (c (m k₀) • m k₀) := by rw [← hua]
      _ = (a⁻¹ * c (m k₀)) • m k₀ := (mul_smul _ _ _).symm
  have hprivate : ∀ k : ι, ∃ i : Fin N, 0 < m k i ∧ ∀ l : ι, l ≠ k → m l i = 0 := by
    intro k
    let P : Finset (ι × Fin N) :=
      Finset.univ.filter fun p ↦ p.1 ≠ k ∧ 0 < m p.1 p.2 ∧ 0 < m k p.2
    obtain ⟨ε, hε_pos, hε_lt⟩ :
        ∃ ε : ℝ, 0 < ε ∧ ∀ l i, l ≠ k → 0 < m l i → 0 < m k i → ε * m k i < m l i := by
      by_cases hP : P.Nonempty
      · let ratios := P.image fun p ↦ m p.1 p.2 / m k p.2
        have hratios : ratios.Nonempty := hP.image _
        let μ := ratios.min' hratios
        rcases Finset.mem_image.mp (Finset.min'_mem ratios hratios) with ⟨p₀, hp₀, hμp₀⟩
        rw [Finset.mem_filter] at hp₀
        have hμ_pos : 0 < μ := by
          change 0 < ratios.min' hratios
          rw [← hμp₀]
          exact div_pos hp₀.2.2.1 hp₀.2.2.2
        refine ⟨μ / 2, half_pos hμ_pos, ?_⟩
        intro l i hlk hmli hmki
        have hp_mem : (l, i) ∈ P := by simp [P, hlk, hmli, hmki]
        have hμ_le : μ ≤ m l i / m k i :=
          Finset.min'_le ratios _ (Finset.mem_image_of_mem _ hp_mem)
        have hlt : μ / 2 < m l i / m k i := lt_of_lt_of_le (half_lt_self hμ_pos) hμ_le
        exact (lt_div_iff₀ hmki).mp hlt
      · refine ⟨1, zero_lt_one, ?_⟩
        intro l i hlk hmli hmki
        exfalso
        exact hP ⟨(l, i), by simp [P, hlk, hmli, hmki]⟩
    let v : Fin N → ℝ := (∑ l ∈ Finset.univ.erase k, m l) - ε • m k
    have hv_space : v ∈ S.conservationSpace :=
      S.conservationSpace.sub_mem
        (Submodule.sum_mem S.conservationSpace fun l _ ↦ hm_space l)
        (S.conservationSpace.smul_mem ε (hm_space k))
    have hv_not_cone : v ∉ S.conservationCone := by
      intro hv_cone
      rw [hcone, PointedCone.mem_hull_set] at hv_cone
      rcases hv_cone with ⟨c, hsupp, hc_nn, hcsum⟩
      have hv_eq1 : v = ∑ l : ι, c (m l) • m l :=
        hcsum.symm.trans (finsupp_sum_eq_sum_of_support_subset_range hli.injective c hsupp)
      have hv_eq2 : v = ∑ l : ι, (if l = k then -ε else 1) • m l := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        simp only [ite_true, neg_smul, v]
        have herase : ∑ l ∈ Finset.univ.erase k, (if l = k then -ε else 1) • m l =
            ∑ l ∈ Finset.univ.erase k, m l := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          simp [Finset.ne_of_mem_erase hl]
        rw [herase, sub_eq_neg_add]
      have hdiff0 : ∑ l : ι, (c (m l) - if l = k then -ε else 1) • m l = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, ← hv_eq1, ← hv_eq2, sub_self]
      have hck := Fintype.linearIndependent_iff.mp hli _ hdiff0 k
      simp only [ite_true, sub_neg_eq_add] at hck
      linarith [hc_nn (m k)]
    have hex_neg : ∃ i : Fin N, v i < 0 := by
      by_contra h
      push Not at h
      exact hv_not_cone (S.mem_conservationCone_iff.mpr ⟨hv_space, h⟩)
    rcases hex_neg with ⟨i, hvi⟩
    have hsum_lt : ∑ l ∈ Finset.univ.erase k, m l i < ε * m k i := by
      simp only [v, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hvi
      linarith
    have hsum_nn : 0 ≤ ∑ l ∈ Finset.univ.erase k, m l i :=
      Finset.sum_nonneg fun l _ ↦ hm_nn l i
    have hmki_pos : 0 < m k i := pos_of_mul_pos_right (lt_of_le_of_lt hsum_nn hsum_lt) hε_pos.le
    refine ⟨i, hmki_pos, fun l hlk ↦ ?_⟩
    by_contra hmli_ne
    have hmli_pos : 0 < m l i := lt_of_le_of_ne (hm_nn l i) (Ne.symm hmli_ne)
    have hle_sum : m l i ≤ ∑ l' ∈ Finset.univ.erase k, m l' i :=
      Finset.single_le_sum (fun l' _ ↦ hm_nn l' i) (Finset.mem_erase.mpr ⟨hlk, Finset.mem_univ l⟩)
    linarith [hε_lt l i hlk hmli_pos hmki_pos]
  obtain ⟨k₁, k₂, hk₁₂⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  obtain ⟨i₁, hi₁_pos, hi₁_zero⟩ := hprivate k₁
  obtain ⟨i₂, hi₂_pos, hi₂_zero⟩ := hprivate k₂
  intro hpw
  rcases hpw i₁ i₂ with ⟨w, hw, hwi₁, hwi₂⟩
  obtain ⟨k₀, c, hc_pos, rfl⟩ := hcov w hw
  have hk₀_i₁ : 0 < m k₀ i₁ := pos_of_mul_pos_right (by simpa using hwi₁) hc_pos.le
  have hk₀_i₂ : 0 < m k₀ i₂ := pos_of_mul_pos_right (by simpa using hwi₂) hc_pos.le
  have hk₀_eq₁ : k₀ = k₁ := by
    by_contra hne
    linarith [hi₁_zero k₀ hne]
  have hk₀_eq₂ : k₀ = k₂ := by
    by_contra hne
    linarith [hi₂_zero k₀ hne]
  exact hk₁₂ (hk₀_eq₁.symm.trans hk₀_eq₂)

/-- Whenever a conservative kinetic system has linearly independent extreme ray representatives
(i.e. $\mathcal{M}_+$ is simplicial) and $\dim \mathcal{M} \ge 2$, pairwise
$\mathcal{M}$-connectivity is impossible. -/
theorem not_isPairwiseMConnected_of_simplicial_finrank_ge_two (hcons : S.IsConservative)
    (hli : LinearIndepOn ℝ id (S.extremeRayGenerators : Set (Fin N → ℝ)))
    (hdim : 2 ≤ Module.finrank ℝ S.conservationSpace) :
    ¬ S.IsPairwiseMConnected := by
  have hli_sub : LinearIndependent ℝ (fun x : S.extremeRayGenerators ↦ (x : Fin N → ℝ)) :=
    hli.linearIndependent
  have hspan := S.span_extremeRays_eq_conservationSpace hcons
  let f : S.extremeRayGenerators → S.conservationSpace := fun x ↦
    ⟨x.1, (S.isExtremeRayGenerator_of_mem_extremeRayGenerators x.2).mem_conservationSpace⟩
  have hf_li : LinearIndependent ℝ f := by
    have hcomp : S.conservationSpace.subtype ∘ f =
        fun x : S.extremeRayGenerators ↦ (x : Fin N → ℝ) := rfl
    exact LinearIndependent.of_comp S.conservationSpace.subtype (hcomp ▸ hli_sub)
  have hf_top : (⊤ : Submodule ℝ S.conservationSpace) ≤ Submodule.span ℝ (Set.range f) := by
    intro y _
    have hy : (y : Fin N → ℝ) ∈ Submodule.span ℝ (S.extremeRayGenerators : Set (Fin N → ℝ)) :=
      hspan.symm ▸ y.2
    have himg : S.conservationSpace.subtype '' Set.range f =
        (S.extremeRayGenerators : Set (Fin N → ℝ)) := by
      ext m
      simp only [Set.mem_image, Set.mem_range, Finset.mem_coe, Submodule.coe_subtype, f]
      exact ⟨by rintro ⟨_, ⟨⟨m', hm'⟩, rfl⟩, rfl⟩; exact hm',
        fun hm ↦ ⟨⟨m,
          (S.isExtremeRayGenerator_of_mem_extremeRayGenerators hm).mem_conservationSpace⟩,
          ⟨⟨m, hm⟩, rfl⟩, rfl⟩⟩
    rw [← himg, ← Submodule.map_span] at hy
    rcases hy with ⟨z, hz, hzy⟩
    exact S.conservationSpace.injective_subtype hzy ▸ hz
  let b : Module.Basis S.extremeRayGenerators ℝ S.conservationSpace :=
    Module.Basis.mk hf_li hf_top
  have hcard_eq : Fintype.card S.extremeRayGenerators = Module.finrank ℝ S.conservationSpace :=
    (Module.finrank_eq_card_basis b).symm
  have hrange : Set.range (fun x : S.extremeRayGenerators ↦ (x : Fin N → ℝ)) =
      (S.extremeRayGenerators : Set (Fin N → ℝ)) := by
    ext m; simp
  exact S.not_isPairwiseMConnected_of_linearIndependent_hull (hcard_eq ▸ hdim) hli_sub
    (hrange.symm ▸ S.conservationCone_eq_hull_extremeRayGenerators)

end KineticSystem

/-! ## Counterexample to Linear Independence of Extreme Rays -/

private def fourSpeciesForward : Fin 4 → ℤ := ![-1, -1, 1, 1]

private def fourSpeciesBackward : Fin 4 → ℤ := ![1, 1, -1, -1]

private lemma fourSpeciesBackward_eq_neg : fourSpeciesBackward = -fourSpeciesForward := by
  ext i
  fin_cases i <;> rfl

/-- Closed conservative four-species kinetic system $(1)+(2) \leftrightarrows (3)+(4)$ with unit
rates, whose three-dimensional conservation space has a non-simplicial cone $\mathcal{M}_+$
generated by four linearly dependent extreme rays. -/
def fourSpeciesNonSimplicial : KineticSystem 4 where
  reactions := {fourSpeciesForward, fourSpeciesBackward}
  rate := fun _ ↦ 1
  reactions_nonempty := ⟨fourSpeciesForward, by simp⟩
  ne_zero_of_mem := by
    intro R hR h0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hR
    rcases hR with rfl | rfl
    · have h := congrFun h0 0; simp [fourSpeciesForward] at h
    · have h := congrFun h0 0; simp [fourSpeciesBackward] at h
  species_active := by
    intro i
    refine ⟨fourSpeciesForward, by simp, ?_⟩
    fin_cases i <;> simp [fourSpeciesForward]
  rate_pos := fun _ _ ↦ zero_lt_one

/-- Membership in the conservation space of `fourSpeciesNonSimplicial` is equivalent to the
single balance equation $m_0 + m_1 = m_2 + m_3$. -/
theorem mem_fourSpeciesNonSimplicial_conservationSpace_iff {m : Fin 4 → ℝ} :
    m ∈ fourSpeciesNonSimplicial.conservationSpace ↔ m 0 + m 1 = m 2 + m 3 := by
  rw [KineticSystem.mem_conservationSpace_iff]
  constructor
  · intro hm
    have h := hm fourSpeciesForward (by simp [fourSpeciesNonSimplicial])
    simp [dotProduct, Fin.sum_univ_four, fourSpeciesForward] at h
    linarith
  · intro h R hR
    simp only [fourSpeciesNonSimplicial, Finset.mem_insert, Finset.mem_singleton] at hR
    rcases hR with rfl | rfl <;>
    · simp [dotProduct, Fin.sum_univ_four, fourSpeciesForward, fourSpeciesBackward]
      linarith

/-- The four-species system $(1)+(2) \leftrightarrows (3)+(4)$ with unit rates is closed: it
satisfies detailed balance, is conservative via $(1, 1, 1, 1)$, and has nonempty reactant and
product sets in every reaction. -/
theorem fourSpeciesNonSimplicial_isClosed : fourSpeciesNonSimplicial.IsClosed := by
  rw [KineticSystem.isClosed_def]
  have hbi : fourSpeciesNonSimplicial.IsBidirectional := by
    rw [KineticSystem.isBidirectional_def]
    intro R hR
    simp only [fourSpeciesNonSimplicial, Finset.mem_insert, Finset.mem_singleton] at hR ⊢
    rcases hR with rfl | rfl
    · right; exact fourSpeciesBackward_eq_neg.symm
    · left; rw [fourSpeciesBackward_eq_neg, neg_neg]
  refine ⟨?_, ?_, ?_⟩
  · refine fourSpeciesNonSimplicial.satisfiesDetailedBalance_of_isEnergy hbi (E := 0) ?_
    rw [KineticSystem.isEnergy_def]
    intro R _
    simp [KineticSystem.reactionEnergy_def, fourSpeciesNonSimplicial]
  · rw [KineticSystem.isConservative_def]
    refine ⟨![1, 1, 1, 1], ?_, ?_⟩
    · rw [mem_fourSpeciesNonSimplicial_conservationSpace_iff]
      norm_num
    · intro i
      fin_cases i <;> norm_num
  · intro R hR
    simp only [fourSpeciesNonSimplicial, Finset.mem_insert, Finset.mem_singleton] at hR
    rcases hR with rfl | rfl
    · exact ⟨⟨0, by simp [fourSpeciesForward]⟩, ⟨2, by simp [fourSpeciesForward]⟩⟩
    · exact ⟨⟨2, by simp [fourSpeciesBackward]⟩, ⟨0, by simp [fourSpeciesBackward]⟩⟩

/-- The conservation space $\mathcal{M}$ of `fourSpeciesNonSimplicial` has dimension $3$. -/
theorem fourSpeciesNonSimplicial_finrank_conservationSpace :
    Module.finrank ℝ fourSpeciesNonSimplicial.conservationSpace = 3 := by
  let e : (Fin 3 → ℝ) ≃ₗ[ℝ] fourSpeciesNonSimplicial.conservationSpace :=
    { toFun := fun u ↦ ⟨![u 0, u 1, u 2, u 0 + u 1 - u 2], by
        rw [mem_fourSpeciesNonSimplicial_conservationSpace_iff]
        dsimp
        ring⟩
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> dsimp; ring
      map_smul' := fun c u ↦ by
        ext i
        fin_cases i <;> dsimp; ring
      invFun := fun m ↦ ![m.1 0, m.1 1, m.1 2]
      left_inv := fun u ↦ by
        ext i
        fin_cases i <;> rfl
      right_inv := fun m ↦ by
        have hm := mem_fourSpeciesNonSimplicial_conservationSpace_iff.mp m.2
        ext i
        fin_cases i <;> dsimp; linarith }
  rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- The four extreme ray generators $(1,0,1,0)$, $(1,0,0,1)$, $(0,1,1,0)$, $(0,1,0,1)$ of
`fourSpeciesNonSimplicial.conservationCone`. -/
def fourSpeciesExtremeRay : Fin 4 → Fin 4 → ℝ
  | 0 => ![1, 0, 1, 0]
  | 1 => ![1, 0, 0, 1]
  | 2 => ![0, 1, 1, 0]
  | 3 => ![0, 1, 0, 1]

@[simp]
theorem fourSpeciesExtremeRay_zero : fourSpeciesExtremeRay 0 = ![1, 0, 1, 0] := by rfl

@[simp]
theorem fourSpeciesExtremeRay_one : fourSpeciesExtremeRay 1 = ![1, 0, 0, 1] := by rfl

@[simp]
theorem fourSpeciesExtremeRay_two : fourSpeciesExtremeRay 2 = ![0, 1, 1, 0] := by rfl

@[simp]
theorem fourSpeciesExtremeRay_three : fourSpeciesExtremeRay 3 = ![0, 1, 0, 1] := by rfl

private lemma nonzero_left_and_right_of_mem_fourSpecies_cone {w : Fin 4 → ℝ}
    (hw : w ∈ fourSpeciesNonSimplicial.conservationCone) (hw0 : w ≠ 0) :
    (w 0 ≠ 0 ∨ w 1 ≠ 0) ∧ (w 2 ≠ 0 ∨ w 3 ≠ 0) := by
  rcases fourSpeciesNonSimplicial.mem_conservationCone_iff.mp hw with ⟨hspace, hnn⟩
  have hbal := mem_fourSpeciesNonSimplicial_conservationSpace_iff.mp hspace
  have h0 := hnn 0; have h1 := hnn 1; have h2 := hnn 2; have h3 := hnn 3
  constructor
  · by_contra h
    push Not at h
    have hw2 : w 2 = 0 := by linarith
    have hw3 : w 3 = 0 := by linarith
    apply hw0
    ext i; fin_cases i <;> simp [h.1, h.2, hw2, hw3]
  · by_contra h
    push Not at h
    have hw0' : w 0 = 0 := by linarith
    have hw1' : w 1 = 0 := by linarith
    apply hw0
    ext i; fin_cases i <;> simp [hw0', hw1', h.1, h.2]

private lemma isExtremeRayGenerator_pair_of_fourSpecies {i₀ i₁ j₀ j₁ : Fin 4}
    (hi : ({i₀, i₁} : Finset (Fin 4)) = {0, 1})
    (hj : ({j₀, j₁} : Finset (Fin 4)) = {2, 3})
    (v : Fin 4 → ℝ) (hvi₀ : v i₀ = 1) (hvi₁ : v i₁ = 0) (hvj₀ : v j₀ = 1) (hvj₁ : v j₁ = 0) :
    fourSpeciesNonSimplicial.IsExtremeRayGenerator v := by
  have hi01 : ∀ k : Fin 4, k ∈ ({0, 1} : Finset (Fin 4)) ↔ k = i₀ ∨ k = i₁ := by
    intro k; rw [← hi]; simp
  have hj23 : ∀ k : Fin 4, k ∈ ({2, 3} : Finset (Fin 4)) ↔ k = j₀ ∨ k = j₁ := by
    intro k; rw [← hj]; simp
  have hv_sum01 : v 0 + v 1 = 1 := by
    rcases (hi01 0).mp (by simp) with h0 | h0 <;>
    rcases (hi01 1).mp (by simp) with h1 | h1
    · exfalso; exact (by decide : (0 : Fin 4) ≠ 1) (h0.trans h1.symm)
    · rw [h0, h1, hvi₀, hvi₁, add_zero]
    · rw [h0, h1, hvi₁, hvi₀, zero_add]
    · exfalso; exact (by decide : (0 : Fin 4) ≠ 1) (h0.trans h1.symm)
  have hv_sum23 : v 2 + v 3 = 1 := by
    rcases (hj23 2).mp (by simp) with h2 | h2 <;>
    rcases (hj23 3).mp (by simp) with h3 | h3
    · exfalso; exact (by decide : (2 : Fin 4) ≠ 3) (h2.trans h3.symm)
    · rw [h2, h3, hvj₀, hvj₁, add_zero]
    · rw [h2, h3, hvj₁, hvj₀, zero_add]
    · exfalso; exact (by decide : (2 : Fin 4) ≠ 3) (h2.trans h3.symm)
  have hv_vals : ∀ k : Fin 4, v k = 0 ∨ v k = 1 := by
    intro k
    have hk : k ∈ ({0, 1} : Finset (Fin 4)) ∨ k ∈ ({2, 3} : Finset (Fin 4)) := by
      fin_cases k <;> simp
    rcases hk with hk01 | hk23
    · rcases (hi01 k).mp hk01 with rfl | rfl
      · right; exact hvi₀
      · left; exact hvi₁
    · rcases (hj23 k).mp hk23 with rfl | rfl
      · right; exact hvj₀
      · left; exact hvj₁
  rw [KineticSystem.isExtremeRayGenerator_iff_support_minimal]
  refine ⟨?_, ?_, ?_⟩
  · rw [KineticSystem.mem_conservationCone_iff, mem_fourSpeciesNonSimplicial_conservationSpace_iff]
    refine ⟨by linarith, fun k ↦ ?_⟩
    rcases hv_vals k with hk | hk <;> linarith
  · intro hv0
    have := congrFun hv0 i₀
    simp [hvi₀] at this
  · intro w hw hw0 hsub
    rcases nonzero_left_and_right_of_mem_fourSpecies_cone hw hw0 with ⟨h01, h23⟩
    have hwi₁ : w i₁ = 0 := by
      by_contra hne
      have := mem_vecSupport.mp (hsub (mem_vecSupport.mpr hne))
      exact this hvi₁
    have hwj₁ : w j₁ = 0 := by
      by_contra hne
      have := mem_vecSupport.mp (hsub (mem_vecSupport.mpr hne))
      exact this hvj₁
    have hwi₀ : w i₀ ≠ 0 := by
      rcases h01 with h0 | h1
      · rcases (hi01 0).mp (by simp) with rfl | rfl
        · exact h0
        · exact absurd hwi₁ h0
      · rcases (hi01 1).mp (by simp) with rfl | rfl
        · exact h1
        · exact absurd hwi₁ h1
    have hwj₀ : w j₀ ≠ 0 := by
      rcases h23 with h2 | h3
      · rcases (hj23 2).mp (by simp) with rfl | rfl
        · exact h2
        · exact absurd hwj₁ h2
      · rcases (hj23 3).mp (by simp) with rfl | rfl
        · exact h3
        · exact absurd hwj₁ h3
    apply Finset.Subset.antisymm hsub
    intro k hk
    rw [mem_vecSupport] at hk ⊢
    have hk_cases : k ∈ ({0, 1} : Finset (Fin 4)) ∨ k ∈ ({2, 3} : Finset (Fin 4)) := by
      fin_cases k <;> simp
    rcases hk_cases with hk01 | hk23
    · rcases (hi01 k).mp hk01 with rfl | rfl
      · exact hwi₀
      · exact absurd hvi₁ hk
    · rcases (hj23 k).mp hk23 with rfl | rfl
      · exact hwj₀
      · exact absurd hvj₁ hk

/-- Each of the four vectors $(1,0,1,0)$, $(1,0,0,1)$, $(0,1,1,0)$, $(0,1,0,1)$ is an extreme ray
generator of `fourSpeciesNonSimplicial.conservationCone`. -/
theorem fourSpeciesExtremeRay_isExtremeRayGenerator (k : Fin 4) :
    fourSpeciesNonSimplicial.IsExtremeRayGenerator (fourSpeciesExtremeRay k) := by
  fin_cases k
  · exact isExtremeRayGenerator_pair_of_fourSpecies (i₀ := 0) (i₁ := 1) (j₀ := 2) (j₁ := 3)
      rfl rfl _ rfl rfl rfl rfl
  · exact isExtremeRayGenerator_pair_of_fourSpecies (i₀ := 0) (i₁ := 1) (j₀ := 3) (j₁ := 2)
      rfl (by decide) _ rfl rfl rfl rfl
  · exact isExtremeRayGenerator_pair_of_fourSpecies (i₀ := 1) (i₁ := 0) (j₀ := 2) (j₁ := 3)
      (by decide) rfl _ rfl rfl rfl rfl
  · exact isExtremeRayGenerator_pair_of_fourSpecies (i₀ := 1) (i₁ := 0) (j₀ := 3) (j₁ := 2)
      (by decide) (by decide) _ rfl rfl rfl rfl

/-- Distinct members of `fourSpeciesExtremeRay` are not scalar multiples of one another, hence
generate four distinct extreme rays of $\mathcal{M}_+$. -/
theorem fourSpeciesExtremeRay_not_smul {k l : Fin 4} (hkl : k ≠ l) :
    ¬ ∃ c : ℝ, fourSpeciesExtremeRay k = c • fourSpeciesExtremeRay l := by
  rintro ⟨c, hc⟩
  fin_cases k <;> fin_cases l
  · exact hkl rfl
  · have := congrFun hc 2; simp at this
  · have := congrFun hc 0; simp at this
  · have := congrFun hc 0; simp at this
  · have := congrFun hc 3; simp at this
  · exact hkl rfl
  · have := congrFun hc 0; simp at this
  · have := congrFun hc 0; simp at this
  · have := congrFun hc 1; simp at this
  · have := congrFun hc 1; simp at this
  · exact hkl rfl
  · have := congrFun hc 2; simp at this
  · have := congrFun hc 1; simp at this
  · have := congrFun hc 1; simp at this
  · have := congrFun hc 3; simp at this
  · exact hkl rfl

/-- Linear dependence relation $(1,0,1,0) + (0,1,0,1) = (1,0,0,1) + (0,1,1,0)$ among the four
extreme ray generators of `fourSpeciesNonSimplicial`. -/
theorem fourSpeciesExtremeRay_add_eq :
    fourSpeciesExtremeRay 0 + fourSpeciesExtremeRay 3 =
      fourSpeciesExtremeRay 1 + fourSpeciesExtremeRay 2 := by
  ext i
  fin_cases i <;> simp

/-- The four distinct extreme ray generators of `fourSpeciesNonSimplicial.conservationCone` are
linearly dependent over $\mathbb{R}$, refuting the literal claim that extreme rays always form a
linearly independent basis of $\mathcal{M}$. -/
theorem not_linearIndependent_fourSpeciesExtremeRay :
    ¬ LinearIndependent ℝ fourSpeciesExtremeRay := by
  intro hli
  let g : Fin 4 → ℝ := ![1, -1, -1, 1]
  have hcomb : ∑ k : Fin 4, g k • fourSpeciesExtremeRay k = 0 := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_four, g]
  have hg0 := Fintype.linearIndependent_iff.mp hli g hcomb 0
  simp [g] at hg0

/-- The canonical extreme ray representative set of `fourSpeciesNonSimplicial` is not linearly
independent over $\mathbb{R}$. -/
theorem not_linearIndepOn_fourSpeciesNonSimplicial_extremeRayGenerators :
    ¬ LinearIndepOn ℝ id (fourSpeciesNonSimplicial.extremeRayGenerators : Set (Fin 4 → ℝ)) := by
  intro hli
  let m : Fin 4 → Fin 4 → ℝ := fun k ↦ (2 : ℝ)⁻¹ • fourSpeciesExtremeRay k
  have hm_mem : ∀ k : Fin 4, m k ∈ fourSpeciesNonSimplicial.extremeRayGenerators := by
    intro k
    rw [KineticSystem.mem_extremeRayGenerators_iff]
    refine ⟨(fourSpeciesExtremeRay_isExtremeRayGenerator k).smul_pos (by norm_num), ?_⟩
    fin_cases k <;> simp [m, Fin.sum_univ_four] <;> norm_num
  have hm_inj : Function.Injective m := by
    intro k l hkl
    by_contra hne
    apply fourSpeciesExtremeRay_not_smul hne
    refine ⟨1, ?_⟩
    have h2 : (2 : ℝ) • m k = (2 : ℝ) • m l := congrArg ((2 : ℝ) • ·) hkl
    simpa [m, smul_smul] using h2
  have hcard4 : 4 ≤ fourSpeciesNonSimplicial.extremeRayGenerators.card := by
    calc
      4 = (Finset.univ : Finset (Fin 4)).card := by simp
      _ ≤ fourSpeciesNonSimplicial.extremeRayGenerators.card :=
          Finset.card_le_card_of_injOn m (fun k _ ↦ hm_mem k) (fun _ _ _ _ h ↦ hm_inj h)
  have hli_sub : LinearIndependent ℝ
      (fun x : fourSpeciesNonSimplicial.extremeRayGenerators ↦
        (⟨x.1, (fourSpeciesNonSimplicial.isExtremeRayGenerator_of_mem_extremeRayGenerators
          x.2).mem_conservationSpace⟩ : fourSpeciesNonSimplicial.conservationSpace)) := by
    have hsub := hli.linearIndependent
    exact LinearIndependent.of_comp fourSpeciesNonSimplicial.conservationSpace.subtype hsub
  have hle := LinearIndependent.fintype_card_le_finrank hli_sub
  rw [Fintype.card_coe, fourSpeciesNonSimplicial_finrank_conservationSpace] at hle
  omega

end Papers.arxiv_2502_17375
