module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: G. V. R. Babu and Alemayehu G. Negash
(G. N. Alemayehu), "A Common Fixed Point Theorem For Weakly Compatible Mappings Satisfying
Property (E. A)", arXiv:2508.00839 (v1), https://arxiv.org/abs/2508.00839 (Applied Mathematics
E-Notes, 10 (2010), 167-174). Original paper copyright (c) 2010, 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Topology.FixedPoint.PropertyEA
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Common Fixed Points via Property (E.A) and Weak Contractions

Formalization of Section 3 (Main Result) of G. V. R. Babu and Alemayehu G. Negash
(G. N. Alemayehu), *"A Common Fixed Point Theorem For Weakly Compatible Mappings Satisfying
Property (E. A)"*, `arXiv:2508.00839v1` (*Applied Mathematics E-Notes*, 10 (2010), 167–174):
Theorem 3.1, Corollary 3.2, Corollary 3.3, Example 3.5, and Corollary 3.6.

## Main declarations

- `exists_isCoincidencePt_of_hasPropertyEA_isClosed`: coincidence point from property (E.A),
  relative weak contractivity, and closedness of `Set.range f`.
- `existsUnique_commonFixedPt_of_hasPropertyEA_isClosed`: unique common fixed point for a
  weakly compatible, relatively weakly contractive pair with property (E.A) and closed range
  `Set.range f`.
- `existsUnique_commonFixedPt_of_isNoncompatiblePair_isClosed`: specialization to
  noncompatible weakly compatible pairs.
- `existsUnique_commonFixedPt_of_boydWong_hasPropertyEA_isClosed` and
  `existsUnique_commonFixedPt_of_isBoydWongContractiveRel_hasPropertyEA_isClosed`:
  Boyd–Wong relative contraction corollaries.
- `mem_and_isFixedPt_and_unique_of_tendsto_closed` and
  `isFixedPt_and_unique_subspace_of_tendsto`: single-map closed-subset fixed point
  corollaries.
- `NonnegLinftySet`, `NonnegLinfty`, `nonnegLinftyFracMap`,
  `zeroNonnegLinfty`, `isWeaklyContractiveWithRel_nonnegLinftyFracMap`,
  `isCommonFixedPt_nonnegLinftyFracMap_zero`,
  `eq_zero_of_isCommonFixedPt_nonnegLinftyFracMap`,
  `exists_gt_mul_dist_nonnegLinftyFracMap`, and
  `not_contractingWith_nonnegLinftyFracMap`: infinite-dimensional bounded nonnegative
  sequence space $\ell_\infty^+$ and the non-Banach weakly contractive map
  $T(\{x_n\}) = \{x_n / (1 + x_n)\}$.

## Source correspondence

Formalizes `AMEN__090818__Final_version.tex` (`arXiv:2508.00839v1`),
Section 3:
- Theorem 3.1 (lines 311–347): `exists_isCoincidencePt_of_hasPropertyEA_isClosed`,
  `existsUnique_commonFixedPt_of_hasPropertyEA_isClosed`.
- Corollary 3.2 (lines 356–360):
  `existsUnique_commonFixedPt_of_isNoncompatiblePair_isClosed`.
- Corollary 3.3 and Boyd–Wong relative contractions (lines 364–383):
  `existsUnique_commonFixedPt_of_boydWong_hasPropertyEA_isClosed`,
  `existsUnique_commonFixedPt_of_isBoydWongContractiveRel_hasPropertyEA_isClosed`.
  - Example 3.5 (lines 430–470): `NonnegLinftySet`, `NonnegLinfty`,
  `isClosed_nonnegLinftySet`, `dist_nonnegLinfty_eq_ciSup`,
  `nonnegLinftyFracMap`, `zeroNonnegLinfty`,
  `isWeaklyContractiveWithRel_nonnegLinftyFracMap`,
  `hasPropertyEA_id_nonnegLinftyFracMap`,
  `weaklyCompatible_id_nonnegLinftyFracMap`,
  `isClosed_range_id_nonnegLinfty`,
  `isCommonFixedPt_nonnegLinftyFracMap_zero`,
  `eq_zero_of_isCommonFixedPt_nonnegLinftyFracMap`,
  `exists_gt_mul_dist_nonnegLinftyFracMap`,
  `not_contractingWith_nonnegLinftyFracMap`.
- Corollary 3.6 (lines 472–478): `mem_and_isFixedPt_and_unique_of_tendsto_closed`,
  `isFixedPt_and_unique_subspace_of_tendsto`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2508_00839

open Metric

section MainTheorems

open Filter

/-- Under property (E.A), relative weak contractivity of $T$ with respect to $f$, and closedness
of the range $f(X)$, there exists a coincidence point $u \in X$ of $(f, T)$ whose common value
$f(u) = T(u)$ is a common limit of $f(x_n)$ and $T(x_n)$ for a witness sequence $(x_n)$. -/
theorem exists_isCoincidencePt_of_hasPropertyEA_isClosed
    {X : Type*} [MetricSpace X] {T f : X → X}
    (hea : Topology.HasPropertyEA f T)
    (hcontr : IsWeaklyContractiveRel T f)
    (hclosed : IsClosed (Set.range f)) :
    ∃ u : X, Function.IsCoincidencePt f T u ∧
      ∃ x : ℕ → X,
        Tendsto (fun n ↦ f (x n)) atTop (nhds (f u)) ∧
        Tendsto (fun n ↦ T (x n)) atTop (nhds (f u)) := by
  obtain ⟨x, z, hfx, hTx⟩ := Topology.hasPropertyEA_iff.mp hea
  obtain ⟨φ, hφ, hineq⟩ := isWeaklyContractiveRel_iff.mp hcontr
  have hz_mem : z ∈ Set.range f :=
    hclosed.mem_of_tendsto hfx (Eventually.of_forall fun n ↦ ⟨x n, rfl⟩)
  obtain ⟨u, hu_eq⟩ := hz_mem
  have hdist_Tu : Tendsto (fun n ↦ dist (T u) (T (x n))) atTop (nhds (dist (T u) z)) :=
    (continuous_const.dist continuous_id).continuousAt.tendsto.comp hTx
  have hdist_fu : Tendsto (fun n ↦ dist (f u) (f (x n))) atTop (nhds (dist (f u) z)) :=
    (continuous_const.dist continuous_id).continuousAt.tendsto.comp hfx
  have hnndist_fu : Tendsto (fun n ↦ nndist (f u) (f (x n))) atTop (nhds (nndist (f u) z)) := by
    rw [← NNReal.tendsto_coe]
    simpa only [coe_nndist] using hdist_fu
  have hφ_tend : Tendsto (fun n ↦ (φ (nndist (f u) (f (x n))) : ℝ)) atTop
      (nhds (φ (nndist (f u) z) : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp
      (hφ.continuous.continuousAt.tendsto.comp hnndist_fu)
  have hle : dist (T u) z ≤ dist (f u) z - (φ (nndist (f u) z) : ℝ) :=
    le_of_tendsto_of_tendsto hdist_Tu (hdist_fu.sub hφ_tend)
      (Eventually.of_forall fun n ↦ hineq u (x n))
  rw [hu_eq, dist_self, nndist_self, hφ.map_zero, NNReal.coe_zero, sub_zero] at hle
  have hTu : T u = z := dist_eq_zero.mp (le_antisymm hle dist_nonneg)
  refine ⟨u, Function.isCoincidencePt_iff.mpr (hu_eq.trans hTu.symm), x, ?_, ?_⟩
  · simpa only [hu_eq] using hfx
  · simpa only [hu_eq] using hTx

/-- If $(f, T)$ is weakly compatible on a metric space, satisfies property (E.A), $T$ is weakly
contractive relative to $f$, and $f(X)$ is closed, then $f$ and $T$ have a unique common fixed
point in $X$. -/
theorem existsUnique_commonFixedPt_of_hasPropertyEA_isClosed
    {X : Type*} [MetricSpace X] {T f : X → X}
    (hwc : Function.WeaklyCompatible f T)
    (hea : Topology.HasPropertyEA f T)
    (hcontr : IsWeaklyContractiveRel T f)
    (hclosed : IsClosed (Set.range f)) :
    ∃! z : X, Function.IsCommonFixedPt f T z :=
  hcontr.existsUnique_commonFixedPt_of_exists_isCoincidencePt hwc
    (let ⟨u, hu, _⟩ := exists_isCoincidencePt_of_hasPropertyEA_isClosed hea hcontr hclosed
     ⟨u, hu⟩)

/-- If $(f, T)$ is noncompatible and weakly compatible on a metric space, $T$ is weakly contractive
relative to $f$, and $f(X)$ is closed, then $f$ and $T$ have a unique common fixed point in $X$. -/
theorem existsUnique_commonFixedPt_of_isNoncompatiblePair_isClosed
    {X : Type*} [MetricSpace X] {f T : X → X}
    (hnc : IsNoncompatiblePair f T)
    (hwc : Function.WeaklyCompatible f T)
    (hcontr : IsWeaklyContractiveRel T f)
    (hclosed : IsClosed (Set.range f)) :
    ∃! z : X, Function.IsCommonFixedPt f T z :=
  existsUnique_commonFixedPt_of_hasPropertyEA_isClosed hwc hnc.hasPropertyEA hcontr hclosed

/-- If $(f, T)$ is weakly compatible on a metric space satisfying property (E.A), $T$ satisfies a
Boyd–Wong contraction condition relative to $f$ with weak control $\psi$ satisfying
$\psi(t) < t$ for $t > 0$, and $f(X)$ is closed, then $f$ and $T$ have a unique common fixed
point in $X$. -/
theorem existsUnique_commonFixedPt_of_boydWong_hasPropertyEA_isClosed
    {X : Type*} [MetricSpace X] {T f : X → X} {ψ : NNReal → NNReal}
    (hwc : Function.WeaklyCompatible f T)
    (hea : Topology.HasPropertyEA f T)
    (hψ : IsWeakControl ψ)
    (hlt : ∀ t : NNReal, 0 < t → ψ t < t)
    (hcontr : ∀ x y : X, dist (T x) (T y) ≤ (ψ (nndist (f x) (f y)) : ℝ))
    (hclosed : IsClosed (Set.range f)) :
    ∃! z : X, Function.IsCommonFixedPt f T z :=
  existsUnique_commonFixedPt_of_hasPropertyEA_isClosed hwc hea
    (IsBoydWongContractiveWithRel.isWeaklyContractiveWithRel
      (isBoydWongContractiveWithRel_iff.mpr ⟨hψ, hlt, hcontr⟩)).isWeaklyContractiveRel hclosed

/-- Bundled relative Boyd–Wong contraction version of common fixed-point existence and uniqueness
under weak compatibility, property (E.A), and closedness of $f(X)$. -/
theorem existsUnique_commonFixedPt_of_isBoydWongContractiveRel_hasPropertyEA_isClosed
    {X : Type*} [MetricSpace X] {T f : X → X}
    (hwc : Function.WeaklyCompatible f T)
    (hea : Topology.HasPropertyEA f T)
    (hcontr : IsBoydWongContractiveRel T f)
    (hclosed : IsClosed (Set.range f)) :
    ∃! z : X, Function.IsCommonFixedPt f T z :=
  existsUnique_commonFixedPt_of_hasPropertyEA_isClosed hwc hea
    hcontr.isWeaklyContractiveRel hclosed

/-- If $K$ is a closed subset of a metric space $X$, $T : X \to X$ is weakly contractive, and a
sequence $(x_n)$ in $K$ satisfies $T(x_n) \to z$ and $x_n \to z$, then $z \in K$ is the unique
fixed point of $T$ in $K$. -/
theorem mem_and_isFixedPt_and_unique_of_tendsto_closed
    {X : Type*} [MetricSpace X] {K : Set X} (hK : IsClosed K)
    {T : X → X} (hcontr : Metric.IsWeaklyContractive T) {z : X}
    (hseq : ∃ x : ℕ → X, (∀ n, x n ∈ K) ∧
      Tendsto (fun n ↦ T (x n)) atTop (nhds z) ∧
      Tendsto x atTop (nhds z)) :
    z ∈ K ∧ Function.IsFixedPt T z ∧ ∀ w ∈ K, Function.IsFixedPt T w → w = z := by
  obtain ⟨x, hxK, hTx, hx⟩ := hseq
  have hzK : z ∈ K := hK.mem_of_tendsto hx (Eventually.of_forall hxK)
  have hTz : T z = z :=
    tendsto_nhds_unique ((hcontr.continuous.tendsto z).comp hx) hTx
  have huniq : ∀ w ∈ K, Function.IsFixedPt T w → w = z := fun w _ hw ↦
    (isWeaklyContractiveRel_id_iff.mpr hcontr).eq_of_isCommonFixedPt ⟨rfl, hw⟩ ⟨rfl, hTz⟩
  exact ⟨hzK, hTz, huniq⟩

/-- Subspace self-map formulation: if $T : K \to K$ is weakly contractive on a subset $K$ of a
metric space $X$ and a sequence $(x_n)$ in $K$ satisfies $T(x_n) \to z$ and $x_n \to z$, then
$z$ is the unique fixed point of $T$ in $K$. -/
theorem isFixedPt_and_unique_subspace_of_tendsto
    {X : Type*} [MetricSpace X] {K : Set X} {T : K → K}
    (hcontr : Metric.IsWeaklyContractive T) {z : K}
    (hseq : ∃ x : ℕ → K,
      Tendsto (fun n ↦ T (x n)) atTop (nhds z) ∧
      Tendsto x atTop (nhds z)) :
    Function.IsFixedPt T z ∧ ∀ w : K, Function.IsFixedPt T w → w = z := by
  have hea : Topology.HasPropertyEA (id : K → K) T :=
    Topology.hasPropertyEA_iff.mpr (let ⟨x, hTx, hx⟩ := hseq; ⟨x, z, hx, hTx⟩)
  have huniq : ∃! u : K, Function.IsCommonFixedPt id T u :=
    existsUnique_commonFixedPt_of_hasPropertyEA_isClosed
      (Function.weaklyCompatible_id_left T) hea
      (isWeaklyContractiveRel_id_iff.mpr hcontr)
      (by simpa only [Set.range_id] using isClosed_univ)
  obtain ⟨u, _, hu_uniq⟩ := huniq
  obtain ⟨x, hTx, hx⟩ := hseq
  have hTz : T z = z :=
    tendsto_nhds_unique ((hcontr.continuous.tendsto z).comp hx) hTx
  have hzu : z = u := hu_uniq z (Function.isCommonFixedPt_iff.mpr ⟨rfl, hTz⟩)
  refine ⟨hTz, fun w hw ↦ ?_⟩
  have hwu : w = u := hu_uniq w (Function.isCommonFixedPt_iff.mpr ⟨rfl, hw⟩)
  exact hwu.trans hzu.symm

end MainTheorems

section NonnegLinftyExample

/-- The closed cone of bounded nonnegative real sequences inside
$\ell^\infty(\mathbb{N}, \mathbb{R})$. -/
def NonnegLinftySet : Set (lp (fun _ : ℕ ↦ ℝ) ⊤) := { x | ∀ n : ℕ, 0 ≤ x n }

lemma nonnegLinftySet_def :
    NonnegLinftySet = { x : lp (fun _ : ℕ ↦ ℝ) ⊤ | ∀ n : ℕ, 0 ≤ x n } := rfl

@[simp, grind =]
theorem mem_nonnegLinftySet_iff {x : lp (fun _ : ℕ ↦ ℝ) ⊤} :
    x ∈ NonnegLinftySet ↔ ∀ n : ℕ, 0 ≤ x n := Iff.rfl

/-- The metric space of bounded nonnegative real sequences $\ell_\infty^+$. -/
abbrev NonnegLinfty : Type := NonnegLinftySet

/-- The subset `NonnegLinftySet` is closed in $\ell^\infty(\mathbb{N}, \mathbb{R})$. -/
theorem isClosed_nonnegLinftySet : IsClosed NonnegLinftySet := by
  have heq : NonnegLinftySet = ⋂ n : ℕ, (fun x : lp (fun _ : ℕ ↦ ℝ) ⊤ ↦ x n) ⁻¹' Set.Ici 0 := by
    ext x
    simp [mem_nonnegLinftySet_iff]
  rw [heq]
  exact isClosed_iInter fun n ↦
    isClosed_Ici.preimage (lp.lipschitzWith_one_eval ⊤ n).continuous

instance instCompleteSpaceNonnegLinfty : CompleteSpace NonnegLinfty :=
  isClosed_nonnegLinftySet.completeSpace_coe

/-- Pointwise coordinate differences of elements of `NonnegLinfty` are bounded above. -/
theorem bddAbove_abs_sub_nonnegLinfty (x y : NonnegLinfty) :
    BddAbove (Set.range fun n : ℕ ↦ |x.1 n - y.1 n|) :=
  ⟨dist x y, Set.forall_mem_range.mpr fun n ↦ by
    simpa only [Subtype.dist_eq, dist_eq_norm, lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] using
      lp.norm_apply_le_norm ENNReal.top_ne_zero (x.1 - y.1) n⟩

/-- Explicit supremum metric formula $d(x, y) = \sup_{n \in \mathbb{N}} |x_n - y_n|$ on
`NonnegLinfty`. -/
theorem dist_nonnegLinfty_eq_ciSup (x y : NonnegLinfty) :
    dist x y = ⨆ n : ℕ, |(x.1 n) - (y.1 n)| := by
  rw [Subtype.dist_eq, dist_eq_norm, lp.norm_eq_ciSup]
  refine iSup_congr fun n ↦ ?_
  simp only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]

/-- The zero sequence in `NonnegLinfty`. -/
noncomputable def zeroNonnegLinfty : NonnegLinfty := ⟨0, fun _ ↦ le_rfl⟩

@[simp, grind =]
theorem apply_zeroNonnegLinfty (n : ℕ) : zeroNonnegLinfty.1 n = 0 := by
  simp [zeroNonnegLinfty]

/-- If $x \in \ell_\infty^+$, then the sequence $\{x_n / (1 + x_n)\}$ belongs to
$\ell^\infty(\mathbb{N}, \mathbb{R})$. -/
theorem memℓp_nonnegLinftyFrac (x : NonnegLinfty) :
    Memℓp (fun n ↦ x.1 n / (1 + x.1 n)) ⊤ := by
  refine memℓp_infty ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hx : 0 ≤ x.1 n := x.2 n
  have h1 : 0 < 1 + x.1 n := by linarith
  change ‖x.1 n / (1 + x.1 n)‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hx h1.le), div_le_one h1]
  linarith

/-- The nonlinear self-map $T(\{x_n\}) = \{x_n / (1 + x_n)\}$ on `NonnegLinfty`. -/
noncomputable def nonnegLinftyFracMap (x : NonnegLinfty) : NonnegLinfty :=
  ⟨⟨fun n ↦ x.1 n / (1 + x.1 n), memℓp_nonnegLinftyFrac x⟩,
    fun n ↦ div_nonneg (x.2 n) (by linarith [x.2 n])⟩

lemma nonnegLinftyFracMap_def (x : NonnegLinfty) :
    nonnegLinftyFracMap x =
      ⟨⟨fun n ↦ x.1 n / (1 + x.1 n), memℓp_nonnegLinftyFrac x⟩,
        fun n ↦ div_nonneg (x.2 n) (by linarith [x.2 n])⟩ := rfl

@[simp, grind =]
theorem apply_nonnegLinftyFracMap (x : NonnegLinfty) (n : ℕ) :
    (nonnegLinftyFracMap x).1 n = x.1 n / (1 + x.1 n) := rfl

@[simp]
theorem nonnegLinftyFracMap_zero : nonnegLinftyFracMap zeroNonnegLinfty = zeroNonnegLinfty := by
  ext n
  simp

/-- `nonnegLinftyFracMap` is weakly contractive relative to `id` on `NonnegLinfty` with rational
control $\varphi(t) = t^2 / (1 + t)$. -/
theorem isWeaklyContractiveWithRel_nonnegLinftyFracMap :
    IsWeaklyContractiveWithRel (fun t : NNReal ↦ t ^ 2 / (1 + t)) nonnegLinftyFracMap id := by
  refine isWeaklyContractiveWithRel_iff.mpr ⟨isWeakControl_sq_div_one_add, fun x y ↦ ?_⟩
  have hsub_eq : dist (id x) (id y) - ((nndist (id x) (id y) ^ 2 / (1 + nndist (id x) (id y)) :
      NNReal) : ℝ) = dist x y / (1 + dist x y) := by
    have h1 : (0 : ℝ) < 1 + dist x y := by linarith [dist_nonneg (x := x) (y := y)]
    simp only [id_eq, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_add, NNReal.coe_one, coe_nndist]
    field_simp [h1.ne']
    ring
  rw [hsub_eq, dist_nonnegLinfty_eq_ciSup]
  refine ciSup_le fun n ↦ ?_
  simp only [apply_nonnegLinftyFracMap]
  have hx0 : 0 ≤ x.1 n := x.2 n
  have hy0 : 0 ≤ y.1 n := y.2 n
  have hx1 : 0 < 1 + x.1 n := by linarith
  have hy1 : 0 < 1 + y.1 n := by linarith
  have hdiff : |x.1 n / (1 + x.1 n) - y.1 n / (1 + y.1 n)| =
      |x.1 n - y.1 n| / ((1 + x.1 n) * (1 + y.1 n)) := by
    have hident : x.1 n / (1 + x.1 n) - y.1 n / (1 + y.1 n) =
        (x.1 n - y.1 n) / ((1 + x.1 n) * (1 + y.1 n)) := by
      field_simp [hx1.ne', hy1.ne']
      ring
    rw [hident, abs_div, abs_of_pos (mul_pos hx1 hy1)]
  have hcoord_le : |x.1 n - y.1 n| ≤ dist x y := by
    rw [dist_nonnegLinfty_eq_ciSup]
    exact le_ciSup (bddAbove_abs_sub_nonnegLinfty x y) n
  have hprod : 1 + |x.1 n - y.1 n| ≤ (1 + x.1 n) * (1 + y.1 n) := by
    have hab : |x.1 n - y.1 n| ≤ x.1 n + y.1 n := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  have hd0 : 0 ≤ dist x y := dist_nonneg
  have h1d : 0 < 1 + dist x y := by linarith
  have h1c : 0 < 1 + |x.1 n - y.1 n| := by linarith [abs_nonneg (x.1 n - y.1 n)]
  calc
    |x.1 n / (1 + x.1 n) - y.1 n / (1 + y.1 n)|
      = |x.1 n - y.1 n| / ((1 + x.1 n) * (1 + y.1 n)) := hdiff
    _ ≤ |x.1 n - y.1 n| / (1 + |x.1 n - y.1 n|) :=
      div_le_div_of_nonneg_left (abs_nonneg _) h1c hprod
    _ ≤ dist x y / (1 + dist x y) := by
      rw [div_le_div_iff₀ h1c h1d]
      nlinarith

/-- The pair `(id, nonnegLinftyFracMap)` satisfies property (E.A) on `NonnegLinfty`. -/
theorem hasPropertyEA_id_nonnegLinftyFracMap :
    Topology.HasPropertyEA (id : NonnegLinfty → NonnegLinfty) nonnegLinftyFracMap :=
  Topology.hasPropertyEA_iff.mpr
    ⟨fun _ ↦ zeroNonnegLinfty, zeroNonnegLinfty, tendsto_const_nhds,
      by simpa only [nonnegLinftyFracMap_zero] using tendsto_const_nhds⟩

/-- The pair `(id, nonnegLinftyFracMap)` is weakly compatible on `NonnegLinfty`. -/
theorem weaklyCompatible_id_nonnegLinftyFracMap :
    Function.WeaklyCompatible (id : NonnegLinfty → NonnegLinfty) nonnegLinftyFracMap :=
  Function.weaklyCompatible_id_left nonnegLinftyFracMap

/-- The range of `id` on `NonnegLinfty` is closed. -/
theorem isClosed_range_id_nonnegLinfty :
    IsClosed (Set.range (id : NonnegLinfty → NonnegLinfty)) := by
  simpa only [Set.range_id] using isClosed_univ

/-- The zero sequence `zeroNonnegLinfty` is a common fixed point of `id` and
`nonnegLinftyFracMap`. -/
theorem isCommonFixedPt_nonnegLinftyFracMap_zero :
    Function.IsCommonFixedPt (id : NonnegLinfty → NonnegLinfty)
      nonnegLinftyFracMap zeroNonnegLinfty :=
  Function.isCommonFixedPt_iff.mpr ⟨rfl, nonnegLinftyFracMap_zero⟩

/-- Every common fixed point of `id` and `nonnegLinftyFracMap` on `NonnegLinfty` equals
`zeroNonnegLinfty`. -/
theorem eq_zero_of_isCommonFixedPt_nonnegLinftyFracMap {w : NonnegLinfty}
    (hw : Function.IsCommonFixedPt (id : NonnegLinfty → NonnegLinfty) nonnegLinftyFracMap w) :
    w = zeroNonnegLinfty := by
  obtain ⟨z, _, hz_uniq⟩ :=
    existsUnique_commonFixedPt_of_hasPropertyEA_isClosed
      weaklyCompatible_id_nonnegLinftyFracMap
      hasPropertyEA_id_nonnegLinftyFracMap
      isWeaklyContractiveWithRel_nonnegLinftyFracMap.isWeaklyContractiveRel
      isClosed_range_id_nonnegLinfty
  exact (hz_uniq w hw).trans
    (hz_uniq zeroNonnegLinfty isCommonFixedPt_nonnegLinftyFracMap_zero).symm

/-- For every $k \in (0, 1)$, there exists $y \in \ell_\infty^+$ supported at coordinate $0$ such
that $d(T(0), T(y)) > k \cdot d(0, y)$. -/
theorem exists_gt_mul_dist_nonnegLinftyFracMap {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ∃ y : NonnegLinfty,
      k * dist zeroNonnegLinfty y <
        dist (nonnegLinftyFracMap zeroNonnegLinfty) (nonnegLinftyFracMap y) := by
  let t : ℝ := (1 - k) / (2 * k)
  have ht0 : 0 < t := div_pos (sub_pos.mpr hk1) (mul_pos zero_lt_two hk0)
  have hsingle_nonneg : ∀ n : ℕ, 0 ≤ (lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ 0 t) n := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · change 0 ≤ lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ 0 t 0
      rw [lp.single_apply_self]
      exact ht0.le
    · change 0 ≤ lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ 0 t n
      rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) ⊤ 0 t hn]
  let y : NonnegLinfty := ⟨lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ 0 t, hsingle_nonneg⟩
  refine ⟨y, ?_⟩
  have hdist_y : dist zeroNonnegLinfty y = t := by
    have hnorm : ‖lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ 0 t‖ = ‖t‖ :=
      lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := ⊤) (by simp) 0 t
    change dist (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) (lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ 0 t) = t
    rw [dist_zero_left, hnorm, Real.norm_eq_abs, abs_of_pos ht0]
  have hdist_Ty : t / (1 + t) ≤
      dist (nonnegLinftyFracMap zeroNonnegLinfty) (nonnegLinftyFracMap y) := by
    rw [dist_nonnegLinfty_eq_ciSup]
    have h0 := le_ciSup
      (bddAbove_abs_sub_nonnegLinfty (nonnegLinftyFracMap zeroNonnegLinfty)
        (nonnegLinftyFracMap y)) 0
    have h1t : 0 < 1 + t := by linarith
    have h0_eq : |(nonnegLinftyFracMap zeroNonnegLinfty).1 0 - (nonnegLinftyFracMap y).1 0| =
        t / (1 + t) := by
      simp only [nonnegLinftyFracMap_zero, apply_zeroNonnegLinfty, zero_sub, abs_neg,
        apply_nonnegLinftyFracMap]
      change |lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ 0 t 0 /
        (1 + lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ 0 t 0)| = t / (1 + t)
      rw [lp.single_apply_self, abs_of_pos (div_pos ht0 h1t)]
    exact h0_eq ▸ h0
  have h1t : 0 < 1 + t := by linarith
  have hlt_frac : k * t < t / (1 + t) := by
    rw [lt_div_iff₀ h1t]
    have hkt : k * (1 + t) = (1 + k) / 2 := by
      dsimp only [t]
      field_simp [hk0.ne']
      ring
    nlinarith
  rw [hdist_y]
  linarith

/-- `nonnegLinftyFracMap` fails to be a Banach contraction (`ContractingWith k`) on
`NonnegLinfty` for every $k < 1$. -/
theorem not_contractingWith_nonnegLinftyFracMap :
    ∀ k : NNReal, k < 1 → ¬ ContractingWith k nonnegLinftyFracMap := by
  intro k hk hcontr
  by_cases h0 : k = 0
  · obtain ⟨y, hy⟩ := exists_gt_mul_dist_nonnegLinftyFracMap (k := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)
    have hle := hcontr.2.dist_le_mul zeroNonnegLinfty y
    rw [h0] at hle
    simp only [NNReal.coe_zero, zero_mul] at hle
    have hnn : 0 ≤ (1 / 2 : ℝ) * dist zeroNonnegLinfty y :=
      mul_nonneg (by norm_num) dist_nonneg
    linarith
  · have hk0 : (0 : ℝ) < (k : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)
    obtain ⟨y, hy⟩ := exists_gt_mul_dist_nonnegLinftyFracMap hk0 hk
    have hle := hcontr.2.dist_le_mul zeroNonnegLinfty y
    linarith

end NonnegLinftyExample

end Papers.arxiv_2508_00839
