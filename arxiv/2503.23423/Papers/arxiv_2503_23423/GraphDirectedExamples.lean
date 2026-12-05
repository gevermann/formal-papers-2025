module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "Construction of
   graph-directed invariant sets of weak contractions on semi-metric spaces", arXiv:2503.23423,
   https://arxiv.org/abs/2503.23423, DOI: https://doi.org/10.1007/s00010-025-01189-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23423.GraphDirectedInvariantSet
public import Papers.arxiv_2503_23423.SemimetricTransformer

/-!
# Concrete Graph-Directed Invariant Sets on the Unit Interval

This module formalizes the three unit-interval graph-directed examples (`\label{exa:1}`,
`\label{exa:2}`, `\label{exa:3}`, `lines 914–1028`) from Section 4 of Kazuki Okamura,
*Construction of
graph-directed invariant sets of weak contractions on semi-metric spaces* (`arXiv:2503.23423v2`),
working on the canonical compact unit interval `unitInterval` ($[0, 1] \subset \mathbb{R}$) with
central reflection `unitInterval.symm` ($r(x) = 1 - x$) and two-vertex complete directed graphs
($q = 2$, $|E_{i, j}| = 1$).

1. **Affine base-$7$ system on $([0, 1], |x - y|^\alpha)$** (`\label{exa:1}`): for $\alpha > 0$,
   `Dynamics.unitIntervalRpowDist α` is a complete regular normal semimetric inducing the Euclidean
   topology on $[0, 1]$; the maps $x/7$, $(x+2)/7$, $(x+4)/7$, $(x+6)/7$ are
   $7^{-\alpha}$-contractions; the reflection-decoupled Picard sequences `ex1SeqA`, `ex1SeqB`
   satisfy $r(A_n) = B_n$ and agree with $T^n(\{0\}, \{1\})$; the graph-directed attractor
   $(K_1, K_2)$ is independent of $\alpha > 0$, satisfies $r(K_1) = K_2$ and
   $K_1 \cap K_2 = \emptyset$, and strictly sits inside the base-$7$ even-digit Cantor set
   $K = \{\sum_{i \ge 1} a_i 7^{-i} \mid a_i \in \{0, 2, 4, 6\}\}$.
2. **Non-affine Matkowski–Rus weakly contractive system** (`\label{exa:2}`): the rational-quadratic
   system $x/(6x+1)$, $(-x^2+2x+4)/7$, $(x^2+2)/7$, $(6-5x)/(7-6x)$ consists of weak contractions
   with $f_{0,0}$ failing every Banach linear contraction bound $c < 1$, satisfies the same
   reflection-conjugacy orbit and attractor decomposition, has disjoint components $K_1, K_2$, and
   satisfies $K_1 \cup K_2 \subsetneq K$.
3. **Full-interval overlapping non-affine system** (`\label{exa:3}`): the system $x/(x+1)$,
   $(x+1)/2$, $x/2$, $1/(2-x)$ maps $[0, 1]$ onto $[0, 1/2]$ and $[1/2, 1]$ respectively and has
   graph-directed attractor $([0, 1], [0, 1])$ and self-similar attractor $[0, 1]$.

## Main declarations

- `Dynamics.unitIntervalRpowDist`, `Dynamics.isNormalSemimetric_unitIntervalRpowDist`,
  `Dynamics.isRegularSemimetric_unitIntervalRpowDist`,
  `Dynamics.isSemimetricComplete_unitIntervalRpowDist`,
  `Dynamics.semimetricTopology_unitIntervalRpowDist`: power semimetric $|x - y|^\alpha$ on $[0, 1]$.
- `Dynamics.ex1F`, `Dynamics.ex1G`, `Dynamics.ex1Init`, `Dynamics.ex1SeqA`, `Dynamics.ex1SeqB`,
  `Dynamics.ex1K₁`, `Dynamics.ex1K₂`, `Dynamics.ex1FullOp`, `Dynamics.ex1CantorSet`,
  `Dynamics.coe_image_ex1CantorSet_eq_base7Series`, `Dynamics.ex1K₁_union_ex1K₂_ssubset_cantor`:
  affine base-$7$ graph-directed system, reflection symmetry, base-$7$ series formula, and strict
  inclusion $K_1 \cup K_2 \subsetneq K$.
- `Dynamics.ex2Phi`, `Dynamics.ex2F`, `Dynamics.not_exists_banach_ex2F00`, `Dynamics.ex2G`,
  `Dynamics.ex2SeqA`, `Dynamics.ex2SeqB`, `Dynamics.ex2K₁`, `Dynamics.ex2K₂`,
  `Dynamics.ex2FullOp`, `Dynamics.ex2CantorSet`, `Dynamics.ex2K₁_union_ex2K₂_ssubset_cantor`:
  non-affine Matkowski–Rus graph-directed system and strict inclusion $K_1 \cup K_2 \subsetneq K$.
- `Dynamics.ex3Phi`, `Dynamics.ex3F`, `Dynamics.range_ex3F`, `Dynamics.gdAttractor_ex3_eq_univ`,
  `Dynamics.hutchinsonAttractor_ex3_eq_univ`: overlapping non-affine system with attractor $[0, 1]$.

## Source correspondence

- Source file: `gdset-arXiv-v2.tex` (`arXiv:2503.23423v2`)
- `\label{exa:1}`, `\label{eq:ex1-rep}`, and `\label{eq:inv-set-eq-union-ex}` (`lines 914–980`):
  `Dynamics.unitIntervalRpowDist`, `Dynamics.ex1F`, `Dynamics.isGDInvariant_ex1F_iff`,
  `Dynamics.ex1G`, `Dynamics.ex1Init`, `Dynamics.ex1SeqA`, `Dynamics.ex1SeqB`,
  `Dynamics.symm_image_ex1SeqA`, `Dynamics.iterate_gdSetOp_ex1F`, `Dynamics.ex1K₁`,
  `Dynamics.ex1K₂`, `Dynamics.gdAttractor_ex1_eq`, `Dynamics.symm_image_ex1K₁`,
  `Dynamics.ex1FullOp`, `Dynamics.ex1CantorSet`, `Dynamics.coe_image_ex1CantorSet_eq_base7Series`,
  `Dynamics.pairwise_disjoint_range_ex1F`, `Dynamics.disjoint_ex1K₁_ex1K₂`,
  `Dynamics.ex1K₁_union_ex1K₂_ssubset_ex1FullOp`,
  `Dynamics.closure_iUnion_iterate_ex1FullOp_eq_cantor`,
  `Dynamics.ex1K₁_union_ex1K₂_ssubset_cantor`.
- `\label{exa:2}` (`lines 987–1011`): `Dynamics.ex2Phi`, `Dynamics.ex2F`,
  `Dynamics.isSemimetricPhiContraction_ex2F`, `Dynamics.not_exists_banach_ex2F00`, `Dynamics.ex2G`,
  `Dynamics.symm_conj_ex2G`, `Dynamics.ex2SeqA`, `Dynamics.ex2SeqB`, `Dynamics.symm_image_ex2SeqA`,
  `Dynamics.iterate_gdSetOp_ex2F`, `Dynamics.ex2K₁`, `Dynamics.ex2K₂`,
  `Dynamics.gdAttractor_ex2_eq`, `Dynamics.symm_image_ex2K₁`, `Dynamics.ex2K₁_subset`,
  `Dynamics.ex2K₂_subset`, `Dynamics.disjoint_ex2K₁_ex2K₂`, `Dynamics.ex2FullOp`,
  `Dynamics.ex2CantorSet`, `Dynamics.ex2K₁_union_ex2K₂_ssubset_cantor`.
- `\label{exa:3}` (`lines 1015–1024`): `Dynamics.ex3Phi`, `Dynamics.ex3F`,
  `Dynamics.isSemimetricPhiContraction_ex3F`, `Dynamics.range_ex3F`,
  `Dynamics.gdAttractor_ex3_eq_univ`, `Dynamics.hutchinsonAttractor_ex3_eq_univ`.
-/

@[expose] public section

open Filter Set Topology Metric
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2503_23423

namespace Dynamics

/-! ### Power semimetrics and reflection-symmetric $2$-vertex systems on `unitInterval` -/

section UnitIntervalFramework

/-- Power semimetric $d_\alpha(x, y) = |x - y|^\alpha$ on `unitInterval`. -/
noncomputable def unitIntervalRpowDist (α : ℝ) (x y : unitInterval) : ℝ := dist x y ^ α
theorem unitIntervalRpowDist_def (α : ℝ) (x y : unitInterval) :
    unitIntervalRpowDist α x y = dist x y ^ α := rfl
@[simp, grind =] theorem unitIntervalRpowDist_apply (α : ℝ) (x y : unitInterval) :
    unitIntervalRpowDist α x y = dist x y ^ α := rfl

private lemma dist_unitInterval_symm (x y : unitInterval) :
    dist (unitInterval.symm x) (unitInterval.symm y) = dist x y := by
  simp only [Subtype.dist_eq, Real.dist_eq, unitInterval.coe_symm_eq]
  rw [show (1 - (x : ℝ)) - (1 - (y : ℝ)) = -((x : ℝ) - (y : ℝ)) by ring, abs_neg]

/-- `unitInterval.symm` is an isometry for `Dynamics.unitIntervalRpowDist α`. -/
theorem unitIntervalRpowDist_symm (α : ℝ) (x y : unitInterval) :
    unitIntervalRpowDist α (unitInterval.symm x) (unitInterval.symm y) =
      unitIntervalRpowDist α x y := by
  simp [dist_unitInterval_symm]

/-- For every $\alpha > 0$, `unitIntervalRpowDist α` is a normal semimetric on `unitInterval`. -/
theorem isNormalSemimetric_unitIntervalRpowDist {α : ℝ} (hα : 0 < α) :
    Metric.IsNormalSemimetric (unitIntervalRpowDist α) :=
  Metric.isNormalSemimetric_comp_transformer_dist (Metric.isSemimetricTransformer_rpow hα)

/-- For every $\alpha > 0$, `unitIntervalRpowDist α` is a regular semimetric on `unitInterval`. -/
theorem isRegularSemimetric_unitIntervalRpowDist {α : ℝ} (hα : 0 < α) :
    Metric.IsRegularSemimetric (unitIntervalRpowDist α) :=
  Metric.isRegularSemimetric_comp_transformer_dist (Metric.isSemimetricTransformer_rpow hα)

/-- For every $\alpha > 0$, `unitIntervalRpowDist α` is complete on `unitInterval`. -/
theorem isSemimetricComplete_unitIntervalRpowDist {α : ℝ} (hα : 0 < α) :
    Metric.IsSemimetricComplete (unitIntervalRpowDist α) :=
  Metric.isSemimetricComplete_comp_transformer_dist (Metric.isSemimetricTransformer_rpow hα)

/-- For every $\alpha > 0$, `semimetricTopology (unitIntervalRpowDist α)` coincides with the
standard subspace topology on `unitInterval`. -/
theorem semimetricTopology_unitIntervalRpowDist {α : ℝ} (hα : 0 < α) :
    Metric.semimetricTopology (unitIntervalRpowDist α) =
      (inferInstance : TopologicalSpace unitInterval) :=
  (Metric.semimetricTopology_comp_transformer (_root_.Metric.isSemimetric_dist unitInterval)
    (Metric.isSemimetricTransformer_rpow hα)).trans _root_.Metric.semimetricTopology_dist

/-- Every subset of `unitInterval` is bounded with respect to `dist`. -/
theorem isSemimetricBounded_dist_unitInterval (H : Set unitInterval) :
    Metric.IsSemimetricBounded (dist : unitInterval → unitInterval → ℝ) H := by
  refine ⟨0, 2, by norm_num, fun y _ ↦ ?_⟩
  rw [Metric.mem_semimetricBall_iff, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero,
    zero_sub, abs_neg, abs_of_nonneg y.2.1]
  linarith [y.2.2]

/-- Every subset of `unitInterval` is bounded under `unitIntervalRpowDist α` for $\alpha > 0$. -/
theorem isSemimetricBounded_unitIntervalRpowDist {α : ℝ} (hα : 0 < α) (H : Set unitInterval) :
    Metric.IsSemimetricBounded (unitIntervalRpowDist α) H := by
  refine ⟨0, 2, by norm_num, fun y _ ↦ ?_⟩
  rw [Metric.mem_semimetricBall_iff, unitIntervalRpowDist_apply]
  have hd : dist (0 : unitInterval) y ≤ 1 := by
    rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, zero_sub, abs_neg, abs_of_nonneg y.2.1]
    exact y.2.2
  exact (Real.rpow_le_one dist_nonneg hd hα.le).trans_lt (by norm_num)

private lemma gdSetOp_unit_fin2_zero (f : Fin 2 → Fin 2 → unitInterval → unitInterval)
    (H : Fin 2 → Set unitInterval) :
    gdSetOp (E := fun _ _ : Fin 2 ↦ Unit) (fun i j _ ↦ f i j) H 0 =
      f 0 0 '' H 0 ∪ f 0 1 '' H 1 := by
  ext x; simp only [mem_gdSetOp_iff, Unique.exists_iff, Fin.exists_fin_two, Set.mem_union,
    Set.mem_image]

private lemma gdSetOp_unit_fin2_one (f : Fin 2 → Fin 2 → unitInterval → unitInterval)
    (H : Fin 2 → Set unitInterval) :
    gdSetOp (E := fun _ _ : Fin 2 ↦ Unit) (fun i j _ ↦ f i j) H 1 =
      f 1 0 '' H 0 ∪ f 1 1 '' H 1 := by
  ext x; simp only [mem_gdSetOp_iff, Unique.exists_iff, Fin.exists_fin_two, Set.mem_union,
    Set.mem_image]

private lemma isGDInvariant_unit_fin2_iff (f : Fin 2 → Fin 2 → unitInterval → unitInterval)
    (H : Fin 2 → Set unitInterval) :
    IsGDInvariant (E := fun _ _ : Fin 2 ↦ Unit) (fun i j _ ↦ f i j) H ↔
      H 0 = f 0 0 '' H 0 ∪ f 0 1 '' H 1 ∧ H 1 = f 1 0 '' H 0 ∪ f 1 1 '' H 1 := by
  rw [isGDInvariant_iff, funext_iff, Fin.forall_fin_two, gdSetOp_unit_fin2_zero,
    gdSetOp_unit_fin2_one]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0.symm, h1.symm⟩, fun ⟨h0, h1⟩ ↦ ⟨h0.symm, h1.symm⟩⟩

private lemma ifsSetOp_fin2_eq {X : Type*} (h : Fin 2 → X → X) (S : Set X) :
    ifsSetOp h S = h 0 '' S ∪ h 1 '' S := by
  ext x; simp [mem_ifsSetOp_iff, Fin.exists_fin_two]

/-- Initial singleton pair $\mathbf{H}_0 = (\{0\}, \{1\})$ on `unitInterval`. -/
def ex1Init : Fin 2 → Set unitInterval
  | 0 => {0}
  | 1 => {1}
@[simp, grind =] theorem ex1Init_zero : ex1Init 0 = ({0} : Set unitInterval) := rfl
@[simp, grind =] theorem ex1Init_one : ex1Init 1 = ({1} : Set unitInterval) := rfl

private def binaryIterSeq (h₀ h₁ : unitInterval → unitInterval) (x₀ : unitInterval) :
    ℕ → Set unitInterval
  | 0 => {x₀}
  | n + 1 => h₀ '' binaryIterSeq h₀ h₁ x₀ n ∪ h₁ '' binaryIterSeq h₀ h₁ x₀ n

private lemma isGDSubinvariant_ex1Init_of_endpoints
    {f : Fin 2 → Fin 2 → unitInterval → unitInterval} (hf0 : f 0 0 0 = 0) (hf1 : f 1 1 1 = 1) :
    IsGDSubinvariant (E := fun _ _ : Fin 2 ↦ Unit) (fun i j _ ↦ f i j) ex1Init := by
  rw [isGDSubinvariant_iff, Fin.forall_fin_two, gdSetOp_unit_fin2_zero, gdSetOp_unit_fin2_one,
    ex1Init_zero, ex1Init_one]
  exact ⟨Set.singleton_subset_iff.mpr (Or.inl ⟨0, rfl, hf0⟩),
    Set.singleton_subset_iff.mpr (Or.inr ⟨1, rfl, hf1⟩)⟩

private lemma symm_image_binaryIterSeq {g : Fin 2 → Fin 2 → unitInterval → unitInterval}
    (hc0 : unitInterval.symm ∘ g 0 0 ∘ unitInterval.symm = g 1 1)
    (hc1 : unitInterval.symm ∘ g 0 1 ∘ unitInterval.symm = g 1 0) (n : ℕ) :
    unitInterval.symm '' binaryIterSeq (g 0 0) (g 0 1) 0 n =
      binaryIterSeq (g 1 0) (g 1 1) 1 n := by
  induction n with
  | zero => simp [binaryIterSeq]
  | succ k ih =>
    have hA : binaryIterSeq (g 0 0) (g 0 1) 0 k =
        unitInterval.symm '' binaryIterSeq (g 1 0) (g 1 1) 1 k := by
      rw [← ih, Set.image_image]; simp
    simp only [binaryIterSeq, Set.image_union]
    rw [hA, ← Set.image_comp, ← Set.image_comp, ← Set.image_comp, ← Set.image_comp]
    change (unitInterval.symm ∘ g 0 0 ∘ unitInterval.symm) '' _ ∪
        (unitInterval.symm ∘ g 0 1 ∘ unitInterval.symm) '' _ = _
    rw [hc0, hc1, Set.union_comm]

private lemma iterate_gdSetOp_eq_binaryIterSeq (f g : Fin 2 → Fin 2 → unitInterval → unitInterval)
    (hg00 : g 0 0 = f 0 0) (hg01 : g 0 1 = f 0 1 ∘ unitInterval.symm)
    (hg10 : g 1 0 = f 1 0 ∘ unitInterval.symm) (hg11 : g 1 1 = f 1 1)
    (hc0 : unitInterval.symm ∘ g 0 0 ∘ unitInterval.symm = g 1 1)
    (hc1 : unitInterval.symm ∘ g 0 1 ∘ unitInterval.symm = g 1 0) (n : ℕ) :
    ((gdSetOp (E := fun _ _ : Fin 2 ↦ Unit) (fun i j _ ↦ f i j))^[n] ex1Init) 0 =
      binaryIterSeq (g 0 0) (g 0 1) 0 n ∧
    ((gdSetOp (E := fun _ _ : Fin 2 ↦ Unit) (fun i j _ ↦ f i j))^[n] ex1Init) 1 =
      binaryIterSeq (g 1 0) (g 1 1) 1 n := by
  induction n with
  | zero => simp [binaryIterSeq]
  | succ k ih =>
    rw [Function.iterate_succ_apply', gdSetOp_unit_fin2_zero, gdSetOp_unit_fin2_one, ih.1, ih.2]
    have hsym : unitInterval.symm '' binaryIterSeq (g 0 0) (g 0 1) 0 k =
        binaryIterSeq (g 1 0) (g 1 1) 1 k := symm_image_binaryIterSeq hc0 hc1 k
    have hsym' : unitInterval.symm '' binaryIterSeq (g 1 0) (g 1 1) 1 k =
        binaryIterSeq (g 0 0) (g 0 1) 0 k := by rw [← hsym, Set.image_image]; simp
    refine ⟨?_, ?_⟩
    · rw [binaryIterSeq, ← hsym, ← Set.image_comp, ← hg00, ← hg01]
    · rw [binaryIterSeq, ← hsym', ← Set.image_comp, ← hg10, ← hg11]

private lemma symm_image_attractor_and_gdInvariant
    (f g : Fin 2 → Fin 2 → unitInterval → unitInterval) {φ : ℝ → ℝ}
    (hφ : IsRightContComparison φ)
    (hg_con : ∀ i j, Metric.IsSemimetricPhiContraction dist φ (g i j))
    (hg00 : g 0 0 = f 0 0) (hg01 : g 0 1 = f 0 1 ∘ unitInterval.symm)
    (hg10 : g 1 0 = f 1 0 ∘ unitInterval.symm) (hg11 : g 1 1 = f 1 1)
    (hc0 : unitInterval.symm ∘ g 0 0 ∘ unitInterval.symm = g 1 1)
    (hc1 : unitInterval.symm ∘ g 0 1 ∘ unitInterval.symm = g 1 0) :
    let K₁ := hutchinsonSemimetricAttractor (Metric.isNormalSemimetric_dist unitInterval)
      (Metric.isRegularSemimetric_dist unitInterval)
      (Metric.isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance)
      (fun _ : Fin 2 ↦ hφ) (hg_con 0)
    let K₂ := hutchinsonSemimetricAttractor (Metric.isNormalSemimetric_dist unitInterval)
      (Metric.isRegularSemimetric_dist unitInterval)
      (Metric.isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance)
      (fun _ : Fin 2 ↦ hφ) (hg_con 1)
    unitInterval.symm '' K₁ = K₂ ∧
      IsGDInvariant (E := fun _ _ : Fin 2 ↦ Unit) (fun i j _ ↦ f i j) ![K₁, K₂] := by
  intro K₁ K₂
  have hK₁ := hutchinsonSemimetricAttractor_nonempty_and_compact
    (Metric.isNormalSemimetric_dist unitInterval) (Metric.isRegularSemimetric_dist unitInterval)
    (Metric.isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance)
    (fun _ : Fin 2 ↦ hφ) (hg_con 0)
  have hK₁_inv : ifsSetOp (g 0) K₁ = K₁ := ifsSetOp_hutchinsonSemimetricAttractor _ _ _ _ _
  have hK₂_inv : ifsSetOp (g 1) K₂ = K₂ := ifsSetOp_hutchinsonSemimetricAttractor _ _ _ _ _
  have hsym_K₁_cpt : (unitInterval.symm '' K₁).Nonempty ∧
      Metric.IsSemimetricCompact (dist : unitInterval → unitInterval → ℝ)
        (unitInterval.symm '' K₁) := by
    refine ⟨hK₁.1.image _, ?_⟩
    rw [Metric.isSemimetricCompact_iff, _root_.Metric.semimetricTopology_dist]
    have h1 : IsCompact K₁ := by
      have h := hK₁.2
      rwa [Metric.isSemimetricCompact_iff, _root_.Metric.semimetricTopology_dist] at h
    exact h1.image unitInterval.continuous_symm
  have hsym_inv : ifsSetOp (g 1) (unitInterval.symm '' K₁) = unitInterval.symm '' K₁ := by
    rw [ifsSetOp_fin2_eq, ← hc0, ← hc1, ← Set.image_comp, ← Set.image_comp]
    have hid0 : (unitInterval.symm ∘ g 0 0 ∘ unitInterval.symm) ∘ unitInterval.symm =
        unitInterval.symm ∘ g 0 0 := by ext x; simp
    have hid1 : (unitInterval.symm ∘ g 0 1 ∘ unitInterval.symm) ∘ unitInterval.symm =
        unitInterval.symm ∘ g 0 1 := by ext x; simp
    rw [hid0, hid1, Set.image_comp, Set.image_comp, ← Set.image_union, Set.union_comm,
      ← ifsSetOp_fin2_eq, hK₁_inv]
  have hsym_eq : unitInterval.symm '' K₁ = K₂ :=
    eq_hutchinsonSemimetricAttractor_of_compact_invariant _ _ _ (fun _ : Fin 2 ↦ hφ)
      (hg_con 1) hsym_K₁_cpt hsym_inv
  have hsym_eq' : unitInterval.symm '' K₂ = K₁ := by rw [← hsym_eq, Set.image_image]; simp
  refine ⟨hsym_eq, (isGDInvariant_unit_fin2_iff f ![K₁, K₂]).mpr ⟨?_, ?_⟩⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h01 : f 0 1 '' K₂ = g 0 1 '' K₁ := by rw [hg01, Set.image_comp, hsym_eq]
    rw [← hg00, h01, ← ifsSetOp_fin2_eq, hK₁_inv]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h10 : f 1 0 '' K₁ = g 1 0 '' K₂ := by rw [hg10, Set.image_comp, hsym_eq']
    rw [h10, ← hg11, ← ifsSetOp_fin2_eq, hK₂_inv]

private lemma hutchinsonAttractor_subset_of_closed_zero {h : Fin 2 → unitInterval → unitInterval}
    {φ : ℝ → ℝ} (hφ : IsRightContComparison φ)
    (hh : ∀ e, Metric.IsSemimetricPhiContraction dist φ (h e))
    (hh0 : h 0 0 = 0) {C : Set unitInterval} (hC : IsClosed C) (h0C : (0 : unitInterval) ∈ C)
    (hmap0 : ∀ x ∈ C, h 0 x ∈ C) (hmap1 : ∀ x ∈ C, h 1 x ∈ C) :
    hutchinsonSemimetricAttractor (Metric.isNormalSemimetric_dist unitInterval)
      (Metric.isRegularSemimetric_dist unitInterval)
      (Metric.isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance)
      (fun _ : Fin 2 ↦ hφ) hh ⊆ C := by
  have hsub0 : ({0} : Set unitInterval) ⊆ ifsSetOp h {0} :=
    Set.singleton_subset_iff.mpr (mem_ifsSetOp_iff.mpr ⟨0, 0, rfl, hh0⟩)
  rw [hutchinsonSemimetricAttractor_eq_closure_iUnion_of_subinvariant _ _ _
    (fun _ : Fin 2 ↦ hφ) hh ⟨Set.singleton_nonempty 0, isSemimetricBounded_dist_unitInterval _⟩
    hsub0, Metric.semimetricClosure_def, _root_.Metric.semimetricTopology_dist]
  refine closure_minimal (Set.iUnion_subset fun n ↦ ?_) hC
  induction n with
  | zero => exact Set.singleton_subset_iff.mpr h0C
  | succ k ih =>
    rw [Function.iterate_succ_apply', ifsSetOp_fin2_eq]
    exact Set.union_subset (Set.image_subset_iff.mpr fun x hx ↦ hmap0 x (ih hx))
      (Set.image_subset_iff.mpr fun x hx ↦ hmap1 x (ih hx))

private lemma zero_mem_hutchinsonAttractor_of_fix {h : Fin 2 → unitInterval → unitInterval}
    {φ : ℝ → ℝ} (hφ : IsRightContComparison φ)
    (hh : ∀ e, Metric.IsSemimetricPhiContraction dist φ (h e)) (hh0 : h 0 0 = 0) :
    (0 : unitInterval) ∈ hutchinsonSemimetricAttractor
      (Metric.isNormalSemimetric_dist unitInterval)
      (Metric.isRegularSemimetric_dist unitInterval)
      (Metric.isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance)
      (fun _ : Fin 2 ↦ hφ) hh := by
  have hsub0 : ({0} : Set unitInterval) ⊆ ifsSetOp h {0} :=
    Set.singleton_subset_iff.mpr (mem_ifsSetOp_iff.mpr ⟨0, 0, rfl, hh0⟩)
  rw [hutchinsonSemimetricAttractor_eq_closure_iUnion_of_subinvariant _ _ _
    (fun _ : Fin 2 ↦ hφ) hh ⟨Set.singleton_nonempty 0, isSemimetricBounded_dist_unitInterval _⟩
    hsub0]
  exact Metric.subset_semimetricClosure _ _
    (Set.mem_iUnion.mpr ⟨0, Set.mem_singleton 0⟩)

end UnitIntervalFramework

/-! ### Affine base-$7$ graph-directed system on $([0, 1], |x - y|^\alpha)$ -/

section Example1AffineBase7

/-- Affine edge maps $f_{0,0}(x) = x/7$, $f_{0,1}(x) = (x+2)/7$, $f_{1,0}(x) = (x+4)/7$,
$f_{1,1}(x) = (x+6)/7$ on `unitInterval`. -/
noncomputable def ex1F (i j : Fin 2) (x : unitInterval) : unitInterval :=
  ⟨((x : ℝ) + (4 * (i : ℕ) + 2 * (j : ℕ) : ℝ)) / 7, by
    fin_cases i <;> fin_cases j <;> constructor <;> linarith [x.2.1, x.2.2]⟩

@[simp, grind =] theorem coe_ex1F_00 (x : unitInterval) : (ex1F 0 0 x : ℝ) = (x : ℝ) / 7 := by
  simp [ex1F]
@[simp, grind =] theorem coe_ex1F_01 (x : unitInterval) :
    (ex1F 0 1 x : ℝ) = ((x : ℝ) + 2) / 7 := by simp [ex1F]
@[simp, grind =] theorem coe_ex1F_10 (x : unitInterval) :
    (ex1F 1 0 x : ℝ) = ((x : ℝ) + 4) / 7 := by simp [ex1F]
@[simp, grind =] theorem coe_ex1F_11 (x : unitInterval) :
    (ex1F 1 1 x : ℝ) = ((x : ℝ) + 6) / 7 := by simp [ex1F]; ring

private lemma dist_ex1F (i j : Fin 2) (x y : unitInterval) :
    dist (ex1F i j x) (ex1F i j y) = (1 / 7 : ℝ) * dist x y := by
  simp only [Subtype.dist_eq, Real.dist_eq, ex1F]
  rw [show (((x : ℝ) + (4 * (i : ℕ) + 2 * (j : ℕ))) / 7) -
      (((y : ℝ) + (4 * (i : ℕ) + 2 * (j : ℕ))) / 7) = (1 / 7 : ℝ) * ((x : ℝ) - (y : ℝ)) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 7)]

/-- Each `ex1F i j` is a $(1/7)$-contraction with respect to `dist` on `unitInterval`. -/
theorem isContraction_ex1F_dist (i j : Fin 2) :
    Metric.IsSemimetricPhiContraction dist (fun t ↦ (1 / 7 : ℝ) * t) (ex1F i j) :=
  fun x y ↦ (dist_ex1F i j x y).le

/-- For every $\alpha > 0$, $t \mapsto 7^{-\alpha} t$ is a right-continuous comparison function. -/
theorem isRightContComparison_seven_neg_rpow {α : ℝ} (hα : 0 < α) :
    IsRightContComparison (fun t ↦ (7 : ℝ) ^ (-α) * t) :=
  isRightContComparison_const_mul (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα))

/-- Each `ex1F i j` is a $7^{-\alpha}$-contraction with respect to `unitIntervalRpowDist α`. -/
theorem isSemimetricPhiContraction_ex1F (α : ℝ) (i j : Fin 2) :
    Metric.IsSemimetricPhiContraction (unitIntervalRpowDist α) (fun t ↦ (7 : ℝ) ^ (-α) * t)
      (ex1F i j) := fun x y ↦ by
  rw [unitIntervalRpowDist_apply, unitIntervalRpowDist_apply, dist_ex1F,
    Real.mul_rpow (by norm_num) dist_nonneg]
  have h7 : ((1 / 7 : ℝ) ^ α) = (7 : ℝ) ^ (-α) := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
  rw [h7]

/-- Two-component invariance characterization for `Dynamics.ex1F`. -/
theorem isGDInvariant_ex1F_iff (H : Fin 2 → Set unitInterval) :
    IsGDInvariant (E := fun _ _ : Fin 2 ↦ Unit) (fun i j _ ↦ ex1F i j) H ↔
      H 0 = ex1F 0 0 '' H 0 ∪ ex1F 0 1 '' H 1 ∧
      H 1 = ex1F 1 0 '' H 0 ∪ ex1F 1 1 '' H 1 :=
  isGDInvariant_unit_fin2_iff ex1F H

/-- Reflection-decoupled maps $g_{0,0}(x) = x/7$, $g_{0,1}(x) = (3 - x)/7$,
$g_{1,0}(x) = (5 - x)/7$, $g_{1,1}(x) = (x + 6)/7$ on `unitInterval`. -/
noncomputable def ex1G : Fin 2 → Fin 2 → unitInterval → unitInterval
  | 0, 0 => ex1F 0 0
  | 0, 1 => ex1F 0 1 ∘ unitInterval.symm
  | 1, 0 => ex1F 1 0 ∘ unitInterval.symm
  | 1, 1 => ex1F 1 1

@[simp, grind =] theorem coe_ex1G_00 (x : unitInterval) : (ex1G 0 0 x : ℝ) = (x : ℝ) / 7 :=
  coe_ex1F_00 x
@[simp, grind =] theorem coe_ex1G_01 (x : unitInterval) :
    (ex1G 0 1 x : ℝ) = (3 - (x : ℝ)) / 7 := by simp [ex1G]; ring
@[simp, grind =] theorem coe_ex1G_10 (x : unitInterval) :
    (ex1G 1 0 x : ℝ) = (5 - (x : ℝ)) / 7 := by simp [ex1G]; ring
@[simp, grind =] theorem coe_ex1G_11 (x : unitInterval) :
    (ex1G 1 1 x : ℝ) = ((x : ℝ) + 6) / 7 := coe_ex1F_11 x

private lemma symm_conj_ex1G :
    unitInterval.symm ∘ ex1G 0 0 ∘ unitInterval.symm = ex1G 1 1 ∧
      unitInterval.symm ∘ ex1G 0 1 ∘ unitInterval.symm = ex1G 1 0 := by
  constructor <;> { ext x; simp; ring }

/-- Inductive finite sets $A_0 = \{0\}$, $A_{n+1} = g_{0,0}(A_n) \cup g_{0,1}(A_n)$. -/
noncomputable def ex1SeqA : ℕ → Set unitInterval
  | 0 => {0}
  | n + 1 => ex1G 0 0 '' ex1SeqA n ∪ ex1G 0 1 '' ex1SeqA n

/-- Inductive finite sets $B_0 = \{1\}$, $B_{n+1} = g_{1,0}(B_n) \cup g_{1,1}(B_n)$. -/
noncomputable def ex1SeqB : ℕ → Set unitInterval
  | 0 => {1}
  | n + 1 => ex1G 1 0 '' ex1SeqB n ∪ ex1G 1 1 '' ex1SeqB n

private lemma ex1SeqA_eq : ex1SeqA = binaryIterSeq (ex1G 0 0) (ex1G 0 1) 0 := by
  funext n; induction n with | zero => rfl | succ k ih => simp [ex1SeqA, binaryIterSeq, ih]

private lemma ex1SeqB_eq : ex1SeqB = binaryIterSeq (ex1G 1 0) (ex1G 1 1) 1 := by
  funext n; induction n with | zero => rfl | succ k ih => simp [ex1SeqB, binaryIterSeq, ih]

/-- $\mathbf{H}_0 = (\{0\}, \{1\})$ is $T$-subinvariant for `Dynamics.ex1F`. -/
theorem isGDSubinvariant_ex1Init :
    IsGDSubinvariant (E := fun _ _ : Fin 2 ↦ Unit) (fun i j _ ↦ ex1F i j) ex1Init :=
  isGDSubinvariant_ex1Init_of_endpoints (Subtype.ext (by simp [Set.Icc.coe_zero]))
    (Subtype.ext (by simp [Set.Icc.coe_one]; norm_num))

/-- Reflection identity $r(A_n) = B_n$ for all $n \in \mathbb{N}$. -/
theorem symm_image_ex1SeqA (n : ℕ) : unitInterval.symm '' ex1SeqA n = ex1SeqB n := by
  rw [ex1SeqA_eq, ex1SeqB_eq]
  exact symm_image_binaryIterSeq symm_conj_ex1G.1 symm_conj_ex1G.2 n

/-- Exact agreement $T^n(\mathbf{H}_0) = (A_n, B_n)$ for all $n \in \mathbb{N}$. -/
theorem iterate_gdSetOp_ex1F (n : ℕ) :
    ((gdSetOp (E := fun _ _ : Fin 2 ↦ Unit) (fun i j _ ↦ ex1F i j))^[n] ex1Init) 0 =
      ex1SeqA n ∧
    ((gdSetOp (E := fun _ _ : Fin 2 ↦ Unit) (fun i j _ ↦ ex1F i j))^[n] ex1Init) 1 =
      ex1SeqB n := by
  rw [ex1SeqA_eq, ex1SeqB_eq]
  exact iterate_gdSetOp_eq_binaryIterSeq ex1F ex1G rfl rfl rfl rfl
    symm_conj_ex1G.1 symm_conj_ex1G.2 n

/-- Each `ex1G i j` is a $(1/7)$-contraction with respect to `dist` on `unitInterval`. -/
theorem isContraction_ex1G_dist (i j : Fin 2) :
    Metric.IsSemimetricPhiContraction dist (fun t ↦ (1 / 7 : ℝ) * t) (ex1G i j) := fun x y ↦ by
  match i, j with
  | 0, 0 => exact (dist_ex1F 0 0 x y).le
  | 0, 1 => simp only [ex1G, Function.comp_apply, dist_ex1F 0 1, dist_unitInterval_symm, le_rfl]
  | 1, 0 => simp only [ex1G, Function.comp_apply, dist_ex1F 1 0, dist_unitInterval_symm, le_rfl]
  | 1, 1 => exact (dist_ex1F 1 1 x y).le

/-- First component attractor $K_1 = g_{0,0}(K_1) \cup g_{0,1}(K_1)$ on `unitInterval`. -/
noncomputable def ex1K₁ : Set unitInterval :=
  hutchinsonSemimetricAttractor (Metric.isNormalSemimetric_dist unitInterval)
    (Metric.isRegularSemimetric_dist unitInterval)
    (Metric.isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance)
    (fun _ : Fin 2 ↦ isRightContComparison_const_mul (c := 1 / 7) (by norm_num) (by norm_num))
    (isContraction_ex1G_dist 0)

/-- Second component attractor $K_2 = g_{1,0}(K_2) \cup g_{1,1}(K_2)$ on `unitInterval`. -/
noncomputable def ex1K₂ : Set unitInterval :=
  hutchinsonSemimetricAttractor (Metric.isNormalSemimetric_dist unitInterval)
    (Metric.isRegularSemimetric_dist unitInterval)
    (Metric.isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance)
    (fun _ : Fin 2 ↦ isRightContComparison_const_mul (c := 1 / 7) (by norm_num) (by norm_num))
    (isContraction_ex1G_dist 1)

/-- Reflection symmetry $r(K_1) = K_2$ between the decoupled component attractors. -/
theorem symm_image_ex1K₁ : unitInterval.symm '' ex1K₁ = ex1K₂ :=
  (symm_image_attractor_and_gdInvariant ex1F ex1G
    (isRightContComparison_const_mul (c := 1 / 7) (by norm_num) (by norm_num))
    isContraction_ex1G_dist rfl rfl rfl rfl symm_conj_ex1G.1 symm_conj_ex1G.2).1

/-- For every $\alpha > 0$, `![ex1K₁, ex1K₂]` equals the graph-directed attractor of `ex1F` under
`unitIntervalRpowDist α` as well as $\overline{\bigcup_n T^n(\mathbf{H}_0)}$. -/
theorem gdAttractor_ex1_eq {α : ℝ} (hα : 0 < α) :
    let hE : ∀ _ : Fin 2, ∃ _ : Fin 2, Nonempty Unit := fun _ ↦ ⟨0, ⟨()⟩⟩
    ![ex1K₁, ex1K₂] =
      gdAttractor (E := fun _ _ : Fin 2 ↦ Unit) (isNormalSemimetric_unitIntervalRpowDist hα)
        (isRegularSemimetric_unitIntervalRpowDist hα)
        (isSemimetricComplete_unitIntervalRpowDist hα) hE
        (fun _ _ _ ↦ isRightContComparison_seven_neg_rpow hα)
        (fun i j _ ↦ isSemimetricPhiContraction_ex1F α i j) ∧
    ![ex1K₁, ex1K₂] = fun i ↦ closure (⋃ n : ℕ,
      ((gdSetOp (E := fun _ _ : Fin 2 ↦ Unit) (fun i j _ ↦ ex1F i j))^[n] ex1Init) i) := by
  intro hE
  have hinv : IsGDInvariant (E := fun _ _ : Fin 2 ↦ Unit) (fun i j _ ↦ ex1F i j) ![ex1K₁, ex1K₂] :=
    (symm_image_attractor_and_gdInvariant ex1F ex1G
      (isRightContComparison_const_mul (c := 1 / 7) (by norm_num) (by norm_num))
      isContraction_ex1G_dist rfl rfl rfl rfl symm_conj_ex1G.1 symm_conj_ex1G.2).2
  have hK₁ := hutchinsonSemimetricAttractor_nonempty_and_compact
    (Metric.isNormalSemimetric_dist unitInterval) (Metric.isRegularSemimetric_dist unitInterval)
    (Metric.isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance)
    (fun _ : Fin 2 ↦ isRightContComparison_const_mul (c := 1 / 7) (by norm_num) (by norm_num))
    (isContraction_ex1G_dist 0)
  have hK₂ := hutchinsonSemimetricAttractor_nonempty_and_compact
    (Metric.isNormalSemimetric_dist unitInterval) (Metric.isRegularSemimetric_dist unitInterval)
    (Metric.isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance)
    (fun _ : Fin 2 ↦ isRightContComparison_const_mul (c := 1 / 7) (by norm_num) (by norm_num))
    (isContraction_ex1G_dist 1)
  have hcpt : ∀ i : Fin 2, (![ex1K₁, ex1K₂] i).Nonempty ∧
      Metric.IsSemimetricCompact (unitIntervalRpowDist α) (![ex1K₁, ex1K₂] i) := by
    rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Metric.isSemimetricCompact_iff]
    rw [semimetricTopology_unitIntervalRpowDist hα]
    have h1 := hK₁.2; have h2 := hK₂.2
    rw [Metric.isSemimetricCompact_iff, _root_.Metric.semimetricTopology_dist] at h1 h2
    exact ⟨⟨hK₁.1, h1⟩, ⟨hK₂.1, h2⟩⟩
  have heq_attr := eq_gdAttractor_of_compact_gdInvariant
    (isNormalSemimetric_unitIntervalRpowDist hα) (isRegularSemimetric_unitIntervalRpowDist hα)
    (isSemimetricComplete_unitIntervalRpowDist hα) hE
    (fun _ _ _ ↦ isRightContComparison_seven_neg_rpow hα)
    (fun i j _ ↦ isSemimetricPhiContraction_ex1F α i j) hcpt hinv
  have hinit_bdd : ∀ i : Fin 2, (ex1Init i).Nonempty ∧
      Metric.IsSemimetricBounded (unitIntervalRpowDist α) (ex1Init i) := by
    rw [Fin.forall_fin_two]
    exact ⟨⟨Set.singleton_nonempty 0, isSemimetricBounded_unitIntervalRpowDist hα _⟩,
      ⟨Set.singleton_nonempty 1, isSemimetricBounded_unitIntervalRpowDist hα _⟩⟩
  have horb := gdAttractor_eq_closure_iUnion_of_subinvariant
    (isNormalSemimetric_unitIntervalRpowDist hα) (isRegularSemimetric_unitIntervalRpowDist hα)
    (isSemimetricComplete_unitIntervalRpowDist hα) hE
    (fun _ _ _ ↦ isRightContComparison_seven_neg_rpow hα)
    (fun i j _ ↦ isSemimetricPhiContraction_ex1F α i j) hinit_bdd isGDSubinvariant_ex1Init
  refine ⟨heq_attr, heq_attr.trans (horb.trans (funext fun i ↦ ?_))⟩
  rw [Metric.semimetricClosure_def, semimetricTopology_unitIntervalRpowDist hα]

/-- Combined 4-map IFS operator $S(H) = \bigcup_{i, j \in \{0, 1\}} f_{i, j}(H)$ for `ex1F`. -/
noncomputable def ex1FullOp (H : Set unitInterval) : Set unitInterval :=
  ifsSetOp (fun p : Fin 2 × Fin 2 ↦ ex1F p.1 p.2) H

/-- Generalized base-$7$ Cantor set $K = S(K)$ on `unitInterval`. -/
noncomputable def ex1CantorSet : Set unitInterval :=
  hutchinsonSemimetricAttractor (Metric.isNormalSemimetric_dist unitInterval)
    (Metric.isRegularSemimetric_dist unitInterval)
    (Metric.isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance)
    (fun _ : Fin 2 × Fin 2 ↦
      isRightContComparison_const_mul (c := 1 / 7) (by norm_num) (by norm_num))
    (fun p : Fin 2 × Fin 2 ↦ isContraction_ex1F_dist p.1 p.2)

private def evenDigit7 (k : Fin 4) : Fin 7 := ⟨2 * k.1, by omega⟩

private noncomputable def cantorParam (w : ℕ → Fin 4) : unitInterval :=
  ⟨Real.ofDigits (fun n ↦ evenDigit7 (w n)), ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩⟩

private lemma ex1CantorSet_eq_range_cantorParam : ex1CantorSet = Set.range cantorParam := by
  have hcont_val : Continuous (fun w : ℕ → Fin 4 ↦ Real.ofDigits (fun n ↦ evenDigit7 (w n))) :=
    Real.continuous_ofDigits.comp
      (continuous_pi fun n ↦ (continuous_of_discreteTopology (f := evenDigit7)).comp
        (continuous_apply n))
  have hcont : Continuous cantorParam := hcont_val.subtype_mk _
  have hzero_val : (cantorParam (fun _ ↦ 0) : ℝ) = 0 := by
    change Real.ofDigits (fun _ ↦ (0 : Fin 7)) = 0
    exact Real.ofDigits_const_zero
  have hcpt : (Set.range cantorParam).Nonempty ∧
      Metric.IsSemimetricCompact (dist : unitInterval → unitInterval → ℝ)
        (Set.range cantorParam) := by
    refine ⟨⟨0, ⟨fun _ ↦ 0, Subtype.ext hzero_val⟩⟩, ?_⟩
    rw [Metric.isSemimetricCompact_iff, _root_.Metric.semimetricTopology_dist]
    exact isCompact_range hcont
  have hstep : ∀ w : ℕ → Fin 4, (cantorParam w : ℝ) =
      ((cantorParam (fun n ↦ w (n + 1)) : ℝ) + (2 * (w 0).1 : ℝ)) / 7 := fun w ↦ by
    dsimp only [cantorParam]
    rw [Real.ofDigits_eq_sum_add_ofDigits _ 1, Finset.sum_range_one]
    have h0 : (evenDigit7 (w 0) : ℝ) = (2 * (w 0).1 : ℝ) := by simp [evenDigit7]
    simp only [Real.ofDigitsTerm, pow_one, h0]
    ring
  have hinv : ex1FullOp (Set.range cantorParam) = Set.range cantorParam := by
    ext x; simp only [ex1FullOp, mem_ifsSetOp_iff, Set.mem_range, Prod.exists]
    constructor
    · rintro ⟨i, j, _, ⟨w, rfl⟩, rfl⟩
      let c : Fin 4 := ⟨2 * i.1 + j.1, by omega⟩
      let w' : ℕ → Fin 4 := fun n ↦ match n with | 0 => c | m + 1 => w m
      refine ⟨w', Subtype.ext ?_⟩
      rw [hstep w']
      change ((cantorParam w : ℝ) + (2 * (2 * i.1 + j.1 : ℕ) : ℝ)) / 7 =
        ((cantorParam w : ℝ) + (4 * (i : ℕ) + 2 * (j : ℕ) : ℝ)) / 7
      push_cast; ring
    · rintro ⟨w, rfl⟩
      let i : Fin 2 := ⟨(w 0).1 / 2, by omega⟩
      let j : Fin 2 := ⟨(w 0).1 % 2, by omega⟩
      refine ⟨i, j, cantorParam (fun n ↦ w (n + 1)), ⟨_, rfl⟩, Subtype.ext ?_⟩
      rw [hstep w]
      change ((cantorParam (fun n ↦ w (n + 1)) : ℝ) + (4 * ((w 0).1 / 2 : ℕ) +
        2 * ((w 0).1 % 2 : ℕ) : ℝ)) / 7 =
        ((cantorParam (fun n ↦ w (n + 1)) : ℝ) + (2 * (w 0).1 : ℝ)) / 7
      have hdiv : 2 * ((w 0).1 / 2) + (w 0).1 % 2 = (w 0).1 := Nat.div_add_mod (w 0).1 2
      have hmul : 4 * ((w 0).1 / 2) + 2 * ((w 0).1 % 2) = 2 * (w 0).1 := by omega
      exact_mod_cast congrArg (fun m : ℕ ↦ ((cantorParam (fun n ↦ w (n + 1)) : ℝ) + (m : ℝ)) / 7)
        hmul
  exact (eq_hutchinsonSemimetricAttractor_of_compact_invariant _ _ _ _
    (fun p : Fin 2 × Fin 2 ↦ isContraction_ex1F_dist p.1 p.2) hcpt hinv).symm

/-- Base-$7$ series representation
$K = \{\sum_{n=0}^\infty a_n / 7^{n+1} \mid a_n \in \{0, 2, 4, 6\}\}$ of `Dynamics.ex1CantorSet`. -/
theorem coe_image_ex1CantorSet_eq_base7Series :
    (Subtype.val '' ex1CantorSet : Set ℝ) =
      {x : ℝ | ∃ a : ℕ → ℕ, (∀ n, a n ∈ ({0, 2, 4, 6} : Set ℕ)) ∧
        HasSum (fun n : ℕ ↦ (a n : ℝ) / (7 : ℝ) ^ (n + 1)) x} := by
  rw [ex1CantorSet_eq_range_cantorParam]
  ext x
  simp only [Set.mem_image, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    refine ⟨fun n ↦ 2 * (w n).1, fun n ↦ ?_, ?_⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    · have hterm : (fun n : ℕ ↦ ((2 * (w n).1 : ℕ) : ℝ) / (7 : ℝ) ^ (n + 1)) =
          Real.ofDigitsTerm (fun n ↦ evenDigit7 (w n)) :=
        funext fun n ↦ by simp [Real.ofDigitsTerm, evenDigit7, div_eq_mul_inv]
      rw [hterm]
      exact Real.summable_ofDigitsTerm.hasSum
  · rintro ⟨a, ha, hsum⟩
    have ha_cases : ∀ n, a n = 0 ∨ a n = 2 ∨ a n = 4 ∨ a n = 6 := fun n ↦ by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ha n
    have hlt4 : ∀ n, a n / 2 < 4 := fun n ↦ by
      rcases ha_cases n with h | h | h | h <;> omega
    let w : ℕ → Fin 4 := fun n ↦ ⟨a n / 2, hlt4 n⟩
    have ha_eq : ∀ n, 2 * (w n).1 = a n := fun n ↦ by
      dsimp only [w]; rcases ha_cases n with h | h | h | h <;> omega
    refine ⟨cantorParam w, ⟨w, rfl⟩, ?_⟩
    have hterm : Real.ofDigitsTerm (fun n ↦ evenDigit7 (w n)) =
        fun n : ℕ ↦ (a n : ℝ) / (7 : ℝ) ^ (n + 1) :=
      funext fun n ↦ by simp [Real.ofDigitsTerm, evenDigit7, ha_eq n, div_eq_mul_inv]
    have hsum' : HasSum (Real.ofDigitsTerm (fun n ↦ evenDigit7 (w n)))
        (cantorParam w : ℝ) := Real.summable_ofDigitsTerm.hasSum
    rw [hterm] at hsum'
    exact hsum'.unique hsum

/-- Pairwise disjointness of the images $f_{i, j}([0, 1])$ for $(i, j) \in \{0, 1\}^2$. -/
theorem pairwise_disjoint_range_ex1F :
    Pairwise fun p q : Fin 2 × Fin 2 ↦
      Disjoint (Set.range (ex1F p.1 p.2)) (Set.range (ex1F q.1 q.2)) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
  refine Set.disjoint_left.mpr fun _ ⟨x, hxp⟩ ⟨y, hyq⟩ ↦ ?_
  dsimp only at hxp hyq
  have hval : ((x : ℝ) + (4 * (i₁ : ℕ) + 2 * (j₁ : ℕ) : ℝ)) / 7 =
      ((y : ℝ) + (4 * (i₂ : ℕ) + 2 * (j₂ : ℕ) : ℝ)) / 7 :=
    congrArg Subtype.val (hxp.trans hyq.symm)
  have hlin : (x : ℝ) - (y : ℝ) =
      (4 * (i₂ : ℕ) + 2 * (j₂ : ℕ) : ℝ) - (4 * (i₁ : ℕ) + 2 * (j₁ : ℕ) : ℝ) := by linarith
  have hne_nat : 4 * (i₁ : ℕ) + 2 * (j₁ : ℕ) ≠ 4 * (i₂ : ℕ) + 2 * (j₂ : ℕ) := by
    intro heq
    apply hne
    ext <;> dsimp only <;> omega
  have hgap : 2 ≤ |(4 * (i₂ : ℕ) + 2 * (j₂ : ℕ) : ℝ) - (4 * (i₁ : ℕ) + 2 * (j₁ : ℕ) : ℝ)| := by
    rcases lt_or_gt_of_ne hne_nat with hlt | hgt
    · have hle : (4 * (i₁ : ℕ) + 2 * (j₁ : ℕ)) + 2 ≤ 4 * (i₂ : ℕ) + 2 * (j₂ : ℕ) := by omega
      have hle_r : (4 * (i₁ : ℕ) + 2 * (j₁ : ℕ) : ℝ) + 2 ≤
          (4 * (i₂ : ℕ) + 2 * (j₂ : ℕ) : ℝ) := by exact_mod_cast hle
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hle : (4 * (i₂ : ℕ) + 2 * (j₂ : ℕ)) + 2 ≤ 4 * (i₁ : ℕ) + 2 * (j₁ : ℕ) := by omega
      have hle_r : (4 * (i₂ : ℕ) + 2 * (j₂ : ℕ) : ℝ) + 2 ≤
          (4 * (i₁ : ℕ) + 2 * (j₁ : ℕ) : ℝ) := by exact_mod_cast hle
      rw [abs_of_nonpos (by linarith)]; linarith
  rw [← hlin] at hgap
  have habs_le : |(x : ℝ) - (y : ℝ)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩
  linarith

private lemma ex1K₁_refined_subset :
    ex1K₁ ⊆ {x : unitInterval | (x : ℝ) ≤ 3 / 49 ∨ (2 / 7 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 3 / 7)} := by
  have hcl : IsClosed {x : unitInterval |
      (x : ℝ) ≤ 3 / 49 ∨ (2 / 7 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 3 / 7)} :=
    (isClosed_Iic.union (isClosed_Ici.inter isClosed_Iic)).preimage continuous_subtype_val
  refine hutchinsonAttractor_subset_of_closed_zero
    (isRightContComparison_const_mul (c := 1 / 7) (by norm_num) (by norm_num))
    (isContraction_ex1G_dist 0) (Subtype.ext (by simp [Set.Icc.coe_zero]))
    hcl (Or.inl (by rw [Set.Icc.coe_zero]; norm_num))
    (fun x hx ↦ Or.inl ?_) (fun x _ ↦ Or.inr ⟨?_, ?_⟩)
  · simp only [coe_ex1G_00]
    rcases hx with h1 | ⟨_, h2⟩ <;> linarith
  · simp only [coe_ex1G_01]; linarith [x.2.2]
  · simp only [coe_ex1G_01]; linarith [x.2.1]

/-- Component interval bounds $K_1 \subseteq [0, 3/7]$, $K_2 \subseteq [4/7, 1]$, and disjointness
$K_1 \cap K_2 = \emptyset$. -/
theorem disjoint_ex1K₁_ex1K₂ :
    (∀ x ∈ ex1K₁, (x : ℝ) ≤ 3 / 7) ∧ (∀ x ∈ ex1K₂, 4 / 7 ≤ (x : ℝ)) ∧
      Disjoint ex1K₁ ex1K₂ := by
  have h1 : ∀ x ∈ ex1K₁, (x : ℝ) ≤ 3 / 7 := fun x hx ↦ by
    rcases ex1K₁_refined_subset hx with h | ⟨_, h⟩ <;> linarith
  have h2 : ∀ x ∈ ex1K₂, 4 / 7 ≤ (x : ℝ) := by
    rw [← symm_image_ex1K₁]
    rintro _ ⟨x, hx, rfl⟩
    simp only [unitInterval.coe_symm_eq]; linarith [h1 x hx]
  refine ⟨h1, h2, Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [h1 x hx1, h2 x hx2]⟩

/-- Strict inclusion $K_1 \cup K_2 \subsetneq S(K_1 \cup K_2)$. -/
theorem ex1K₁_union_ex1K₂_ssubset_ex1FullOp :
    ex1K₁ ∪ ex1K₂ ⊂ ex1FullOp (ex1K₁ ∪ ex1K₂) := by
  have hinv : IsGDInvariant (E := fun _ _ : Fin 2 ↦ Unit) (fun i j _ ↦ ex1F i j)
      ![ex1K₁, ex1K₂] :=
    (symm_image_attractor_and_gdInvariant ex1F ex1G
      (isRightContComparison_const_mul (c := 1 / 7) (by norm_num) (by norm_num))
      isContraction_ex1G_dist rfl rfl rfl rfl symm_conj_ex1G.1 symm_conj_ex1G.2).2
  obtain ⟨hK₁_eq, hK₂_eq⟩ := (isGDInvariant_ex1F_iff ![ex1K₁, ex1K₂]).mp hinv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hK₁_eq hK₂_eq
  have hsub : ex1K₁ ∪ ex1K₂ ⊆ ex1FullOp (ex1K₁ ∪ ex1K₂) := by
    rintro x (hx1 | hx2)
    · rw [hK₁_eq] at hx1
      rcases hx1 with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact mem_ifsSetOp_iff.mpr ⟨(0, 0), y, Or.inl hy, rfl⟩
      · exact mem_ifsSetOp_iff.mpr ⟨(0, 1), y, Or.inr hy, rfl⟩
    · rw [hK₂_eq] at hx2
      rcases hx2 with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact mem_ifsSetOp_iff.mpr ⟨(1, 0), y, Or.inl hy, rfl⟩
      · exact mem_ifsSetOp_iff.mpr ⟨(1, 1), y, Or.inr hy, rfl⟩
  refine Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ ?_⟩
  have h0K₁ : (0 : unitInterval) ∈ ex1K₁ :=
    zero_mem_hutchinsonAttractor_of_fix
      (isRightContComparison_const_mul (c := 1 / 7) (by norm_num) (by norm_num))
      (isContraction_ex1G_dist 0) (Subtype.ext (by simp [Set.Icc.coe_zero]))
  have h1K₂ : (1 : unitInterval) ∈ ex1K₂ := by
    rw [← symm_image_ex1K₁]; exact ⟨0, h0K₁, by simp⟩
  let pt : unitInterval := ex1F 0 0 1
  have hpt_S : pt ∈ ex1FullOp (ex1K₁ ∪ ex1K₂) :=
    mem_ifsSetOp_iff.mpr ⟨(0, 0), 1, Or.inr h1K₂, rfl⟩
  have hpt_val : (pt : ℝ) = 1 / 7 := by simp [pt, Set.Icc.coe_one]
  rw [← hEq] at hpt_S
  rcases hpt_S with hpt1 | hpt2
  · rcases ex1K₁_refined_subset hpt1 with h | ⟨h, _⟩ <;> linarith
  · linarith [disjoint_ex1K₁_ex1K₂.2.1 pt hpt2]

/-- Approximation $\overline{\bigcup_{n \ge 0} S^n(K_1 \cup K_2)} = K$ of `ex1CantorSet`. -/
theorem closure_iUnion_iterate_ex1FullOp_eq_cantor :
    closure (⋃ n : ℕ, (ex1FullOp^[n]) (ex1K₁ ∪ ex1K₂)) = ex1CantorSet := by
  have h0K₁ : (0 : unitInterval) ∈ ex1K₁ :=
    zero_mem_hutchinsonAttractor_of_fix
      (isRightContComparison_const_mul (c := 1 / 7) (by norm_num) (by norm_num))
      (isContraction_ex1G_dist 0) (Subtype.ext (by simp [Set.Icc.coe_zero]))
  have hne : (ex1K₁ ∪ ex1K₂).Nonempty := ⟨0, Or.inl h0K₁⟩
  have heq := hutchinsonSemimetricAttractor_eq_closure_iUnion_of_subinvariant
    (Metric.isNormalSemimetric_dist unitInterval) (Metric.isRegularSemimetric_dist unitInterval)
    (Metric.isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance)
    (fun _ : Fin 2 × Fin 2 ↦
      isRightContComparison_const_mul (c := 1 / 7) (by norm_num) (by norm_num))
    (fun p : Fin 2 × Fin 2 ↦ isContraction_ex1F_dist p.1 p.2)
    ⟨hne, isSemimetricBounded_dist_unitInterval _⟩ ex1K₁_union_ex1K₂_ssubset_ex1FullOp.subset
  change ex1CantorSet =
    Metric.semimetricClosure dist (⋃ n : ℕ, (ex1FullOp^[n]) (ex1K₁ ∪ ex1K₂)) at heq
  rw [Metric.semimetricClosure_def, _root_.Metric.semimetricTopology_dist] at heq
  exact heq.symm

/-- Strict inclusion $K_1 \cup K_2 \subsetneq K$ in `ex1CantorSet`. -/
theorem ex1K₁_union_ex1K₂_ssubset_cantor : ex1K₁ ∪ ex1K₂ ⊂ ex1CantorSet := by
  rw [← closure_iUnion_iterate_ex1FullOp_eq_cantor]
  refine ex1K₁_union_ex1K₂_ssubset_ex1FullOp.trans_subset ?_
  exact (Set.subset_iUnion (fun n : ℕ ↦ (ex1FullOp^[n]) (ex1K₁ ∪ ex1K₂)) 1).trans subset_closure

end Example1AffineBase7

/-! ### Non-affine Matkowski–Rus weakly contractive system -/

section Example2NonAffineWeak

/-- Right-continuous comparison profile $\phi(t) = \max\bigl(\frac{2}{7}\max(0, t),\, t/(t+1)\bigr)$
for `Dynamics.ex2F`. -/
noncomputable def ex2Phi (t : ℝ) : ℝ := max ((2 / 7 : ℝ) * max 0 t) (ratComparison t)

/-- `Dynamics.ex2Phi` is a right-continuous comparison function. -/
theorem isRightContComparison_ex2Phi : IsRightContComparison ex2Phi := by
  have hlin : IsRightContComparison (fun t : ℝ ↦ (2 / 7 : ℝ) * max 0 t) :=
    ⟨(isComparisonFunction_const_mul (c := 2 / 7) (by norm_num) (by norm_num)).congr
      fun t (ht : 0 ≤ t) ↦ by rw [max_eq_right ht],
      fun _ _ ↦ (continuous_const.mul
        (continuous_const.max continuous_id)).continuousAt.continuousWithinAt⟩
  exact hlin.sup isRightContComparison_ratComparison

/-- Non-affine edge maps $f_{0,0}(x) = x/(6x+1)$, $f_{0,1}(x) = (-x^2+2x+4)/7$,
$f_{1,0}(x) = (x^2+2)/7$, $f_{1,1}(x) = (6-5x)/(7-6x)$ on `unitInterval`. -/
noncomputable def ex2F : Fin 2 → Fin 2 → unitInterval → unitInterval
  | 0, 0, x => ⟨(x : ℝ) / (6 * (x : ℝ) + 1), by
      have hden : 0 < 6 * (x : ℝ) + 1 := by linarith [x.2.1]
      exact ⟨div_nonneg x.2.1 hden.le, (div_le_one hden).mpr (by linarith [x.2.1])⟩⟩
  | 0, 1, x => ⟨(-(x : ℝ) ^ 2 + 2 * (x : ℝ) + 4) / 7, by
      have hsq : 0 ≤ (1 - (x : ℝ)) ^ 2 := sq_nonneg _
      have hsq1 : (1 - (x : ℝ)) ^ 2 ≤ 1 := by nlinarith [x.2.1, x.2.2]
      constructor <;> nlinarith⟩
  | 1, 0, x => ⟨((x : ℝ) ^ 2 + 2) / 7, by
      constructor <;> nlinarith [sq_nonneg (x : ℝ), x.2.1, x.2.2]⟩
  | 1, 1, x => ⟨(6 - 5 * (x : ℝ)) / (7 - 6 * (x : ℝ)), by
      have hden : 0 < 7 - 6 * (x : ℝ) := by linarith [x.2.2]
      exact ⟨div_nonneg (by linarith [x.2.2]) hden.le,
        (div_le_one hden).mpr (by linarith [x.2.2])⟩⟩

private lemma symm_ex2F_00_symm (x : unitInterval) :
    unitInterval.symm (ex2F 0 0 (unitInterval.symm x)) = ex2F 1 1 x := by
  ext
  simp only [ex2F, unitInterval.coe_symm_eq]
  have h1 : 6 * (1 - (x : ℝ)) + 1 = 7 - 6 * (x : ℝ) := by ring
  have hden : 7 - 6 * (x : ℝ) ≠ 0 := by linarith [x.2.2]
  rw [h1, one_sub_div hden]
  congr 1; ring

private lemma dist_ex2F_00_le (x y : unitInterval) :
    dist (ex2F 0 0 x) (ex2F 0 0 y) ≤ ratComparison (dist x y) := by
  have hx0 := x.2.1; have hy0 := y.2.1
  have hdenx : 0 < 6 * (x : ℝ) + 1 := by linarith
  have hdeny : 0 < 6 * (y : ℝ) + 1 := by linarith
  have hdiff : dist (ex2F 0 0 x) (ex2F 0 0 y) =
      |(x : ℝ) - (y : ℝ)| / ((6 * (x : ℝ) + 1) * (6 * (y : ℝ) + 1)) := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |((x : ℝ) / (6 * (x : ℝ) + 1)) - ((y : ℝ) / (6 * (y : ℝ) + 1))| = _
    rw [div_sub_div _ _ hdenx.ne' hdeny.ne', abs_div, abs_of_pos (mul_pos hdenx hdeny)]
    congr 2; ring
  rw [hdiff, ratComparison_apply, Subtype.dist_eq, Real.dist_eq]
  refine div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) ?_
  have habs : |(x : ℝ) - (y : ℝ)| ≤ 6 * (x : ℝ) + 6 * (y : ℝ) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith

/-- Each `ex2F i j` is an `ex2Phi`-contraction on `unitInterval`. -/
theorem isSemimetricPhiContraction_ex2F (i j : Fin 2) :
    Metric.IsSemimetricPhiContraction dist ex2Phi (ex2F i j) := fun x y ↦ by
  match i, j with
  | 0, 0 => exact (dist_ex2F_00_le x y).trans (le_max_right _ _)
  | 0, 1 =>
    have hle : dist (ex2F 0 1 x) (ex2F 0 1 y) ≤ (2 / 7 : ℝ) * dist x y := by
      simp only [Subtype.dist_eq, Real.dist_eq, ex2F]
      rw [show ((-(x : ℝ) ^ 2 + 2 * (x : ℝ) + 4) / 7) -
          ((-(y : ℝ) ^ 2 + 2 * (y : ℝ) + 4) / 7) =
          ((2 - ((x : ℝ) + (y : ℝ))) / 7) * ((x : ℝ) - (y : ℝ)) by ring, abs_mul]
      have hbd : |(2 - ((x : ℝ) + (y : ℝ))) / 7| ≤ 2 / 7 := by
        rw [abs_of_nonneg (by linarith [x.2.2, y.2.2])]
        linarith [x.2.1, y.2.1]
      exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
    exact (hle.trans_eq (by rw [max_eq_right dist_nonneg])).trans (le_max_left _ _)
  | 1, 0 =>
    have hle : dist (ex2F 1 0 x) (ex2F 1 0 y) ≤ (2 / 7 : ℝ) * dist x y := by
      simp only [Subtype.dist_eq, Real.dist_eq, ex2F]
      rw [show (((x : ℝ) ^ 2 + 2) / 7) - (((y : ℝ) ^ 2 + 2) / 7) =
          (((x : ℝ) + (y : ℝ)) / 7) * ((x : ℝ) - (y : ℝ)) by ring, abs_mul]
      have hbd : |((x : ℝ) + (y : ℝ)) / 7| ≤ 2 / 7 := by
        rw [abs_of_nonneg (by linarith [x.2.1, y.2.1])]
        linarith [x.2.2, y.2.2]
      exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
    exact (hle.trans_eq (by rw [max_eq_right dist_nonneg])).trans (le_max_left _ _)
  | 1, 1 =>
    rw [← symm_ex2F_00_symm x, ← symm_ex2F_00_symm y, dist_unitInterval_symm]
    exact ((dist_ex2F_00_le _ _).trans_eq (by rw [dist_unitInterval_symm])).trans (le_max_right _ _)

/-- `ex2F 0 0` ($x \mapsto x/(6x+1)$) is not a Banach $c$-contraction on `[0, 1]` for any $c < 1$.
-/
theorem not_exists_banach_ex2F00 :
    ¬ ∃ c < (1 : ℝ), ∀ x y : unitInterval, dist (ex2F 0 0 x) (ex2F 0 0 y) ≤ c * dist x y := by
  rintro ⟨c, hc1, hle⟩
  have hc_pos : 0 < c := by
    have h1 := hle 1 0
    simp only [Subtype.dist_eq, Real.dist_eq, ex2F, Set.Icc.coe_one, Set.Icc.coe_zero] at h1
    norm_num at h1; linarith
  let t : ℝ := (1 - c) / 12
  have ht0 : 0 < t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have h2 := hle ⟨t, ⟨ht0.le, ht1⟩⟩ 0
  simp only [Subtype.dist_eq, Real.dist_eq, ex2F, Set.Icc.coe_zero, zero_div, sub_zero] at h2
  rw [abs_of_pos (div_pos ht0 (by linarith)), abs_of_pos ht0,
    div_le_iff₀ (by linarith : 0 < 6 * t + 1)] at h2
  have hprod : 1 ≤ c * (6 * t + 1) := by nlinarith
  have hgap : 1 - c * (6 * t + 1) = (1 - c) * (2 - c) / 2 := by dsimp [t]; ring
  nlinarith

/-- Reflection-decoupled maps $g_{0,0} = f_{0,0}$, $g_{0,1} = f_{0,1} \circ r$,
$g_{1,0} = f_{1,0} \circ r$, $g_{1,1} = f_{1,1}$ for `ex2F`. -/
noncomputable def ex2G : Fin 2 → Fin 2 → unitInterval → unitInterval
  | 0, 0 => ex2F 0 0
  | 0, 1 => ex2F 0 1 ∘ unitInterval.symm
  | 1, 0 => ex2F 1 0 ∘ unitInterval.symm
  | 1, 1 => ex2F 1 1

/-- Reflection conjugacy $r \circ g_{0,0} \circ r = g_{1,1}$ and
$r \circ g_{0,1} \circ r = g_{1,0}$ for `ex2G`. -/
theorem symm_conj_ex2G :
    unitInterval.symm ∘ ex2G 0 0 ∘ unitInterval.symm = ex2G 1 1 ∧
      unitInterval.symm ∘ ex2G 0 1 ∘ unitInterval.symm = ex2G 1 0 := by
  refine ⟨funext symm_ex2F_00_symm, funext fun x ↦ ?_⟩
  ext; simp only [ex2G, ex2F, Function.comp_apply, unitInterval.symm_symm,
    unitInterval.coe_symm_eq]
  ring

/-- Each `ex2G i j` is an `ex2Phi`-contraction on `unitInterval`. -/
theorem isContraction_ex2G (i j : Fin 2) :
    Metric.IsSemimetricPhiContraction dist ex2Phi (ex2G i j) := fun x y ↦ by
  match i, j with
  | 0, 0 => exact isSemimetricPhiContraction_ex2F 0 0 x y
  | 0, 1 =>
    simpa only [ex2G, Function.comp_apply, dist_unitInterval_symm] using
      isSemimetricPhiContraction_ex2F 0 1 (unitInterval.symm x) (unitInterval.symm y)
  | 1, 0 =>
    simpa only [ex2G, Function.comp_apply, dist_unitInterval_symm] using
      isSemimetricPhiContraction_ex2F 1 0 (unitInterval.symm x) (unitInterval.symm y)
  | 1, 1 => exact isSemimetricPhiContraction_ex2F 1 1 x y

/-- Inductive finite sets $A_n$ for `Dynamics.ex2G`. -/
noncomputable def ex2SeqA : ℕ → Set unitInterval
  | 0 => {0}
  | n + 1 => ex2G 0 0 '' ex2SeqA n ∪ ex2G 0 1 '' ex2SeqA n

/-- Inductive finite sets $B_n$ for `Dynamics.ex2G`. -/
noncomputable def ex2SeqB : ℕ → Set unitInterval
  | 0 => {1}
  | n + 1 => ex2G 1 0 '' ex2SeqB n ∪ ex2G 1 1 '' ex2SeqB n

private lemma ex2SeqA_eq : ex2SeqA = binaryIterSeq (ex2G 0 0) (ex2G 0 1) 0 := by
  funext n; induction n with | zero => rfl | succ k ih => simp [ex2SeqA, binaryIterSeq, ih]

private lemma ex2SeqB_eq : ex2SeqB = binaryIterSeq (ex2G 1 0) (ex2G 1 1) 1 := by
  funext n; induction n with | zero => rfl | succ k ih => simp [ex2SeqB, binaryIterSeq, ih]

/-- Reflection identity $r(A_n) = B_n$ for `Dynamics.ex2SeqA` and `Dynamics.ex2SeqB`. -/
theorem symm_image_ex2SeqA (n : ℕ) : unitInterval.symm '' ex2SeqA n = ex2SeqB n := by
  rw [ex2SeqA_eq, ex2SeqB_eq]
  exact symm_image_binaryIterSeq symm_conj_ex2G.1 symm_conj_ex2G.2 n

/-- Exact agreement $T^n(\mathbf{H}_0) = (A_n, B_n)$ for `Dynamics.ex2F` and all $n \in \mathbb{N}$.
-/
theorem iterate_gdSetOp_ex2F (n : ℕ) :
    ((gdSetOp (E := fun _ _ : Fin 2 ↦ Unit) (fun i j _ ↦ ex2F i j))^[n] ex1Init) 0 =
      ex2SeqA n ∧
    ((gdSetOp (E := fun _ _ : Fin 2 ↦ Unit) (fun i j _ ↦ ex2F i j))^[n] ex1Init) 1 =
      ex2SeqB n := by
  rw [ex2SeqA_eq, ex2SeqB_eq]
  exact iterate_gdSetOp_eq_binaryIterSeq ex2F ex2G rfl rfl rfl rfl
    symm_conj_ex2G.1 symm_conj_ex2G.2 n

/-- First component attractor $K_1 = g_{0,0}(K_1) \cup g_{0,1}(K_1)$ for `ex2G`. -/
noncomputable def ex2K₁ : Set unitInterval :=
  hutchinsonSemimetricAttractor (Metric.isNormalSemimetric_dist unitInterval)
    (Metric.isRegularSemimetric_dist unitInterval)
    (Metric.isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance)
    (fun _ : Fin 2 ↦ isRightContComparison_ex2Phi) (isContraction_ex2G 0)

/-- Second component attractor $K_2 = g_{1,0}(K_2) \cup g_{1,1}(K_2)$ for `ex2G`. -/
noncomputable def ex2K₂ : Set unitInterval :=
  hutchinsonSemimetricAttractor (Metric.isNormalSemimetric_dist unitInterval)
    (Metric.isRegularSemimetric_dist unitInterval)
    (Metric.isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance)
    (fun _ : Fin 2 ↦ isRightContComparison_ex2Phi) (isContraction_ex2G 1)

/-- Reflection symmetry $r(K_1) = K_2$ for `ex2K₁` and `ex2K₂`. -/
theorem symm_image_ex2K₁ : unitInterval.symm '' ex2K₁ = ex2K₂ :=
  (symm_image_attractor_and_gdInvariant ex2F ex2G isRightContComparison_ex2Phi isContraction_ex2G
    rfl rfl rfl rfl symm_conj_ex2G.1 symm_conj_ex2G.2).1

/-- `![ex2K₁, ex2K₂]` equals `gdAttractor` for `ex2F` and $\overline{\bigcup_n T^n(\mathbf{H}_0)}$.
-/
theorem gdAttractor_ex2_eq :
    let hE : ∀ _ : Fin 2, ∃ _ : Fin 2, Nonempty Unit := fun _ ↦ ⟨0, ⟨()⟩⟩
    ![ex2K₁, ex2K₂] =
      gdAttractor (E := fun _ _ : Fin 2 ↦ Unit) (Metric.isNormalSemimetric_dist unitInterval)
        (Metric.isRegularSemimetric_dist unitInterval)
        (Metric.isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance) hE
        (fun _ _ _ ↦ isRightContComparison_ex2Phi)
        (fun i j _ ↦ isSemimetricPhiContraction_ex2F i j) ∧
    ![ex2K₁, ex2K₂] = fun i ↦ closure (⋃ n : ℕ,
      ((gdSetOp (E := fun _ _ : Fin 2 ↦ Unit) (fun i j _ ↦ ex2F i j))^[n] ex1Init) i) := by
  intro hE
  have hinv := (symm_image_attractor_and_gdInvariant ex2F ex2G isRightContComparison_ex2Phi
    isContraction_ex2G rfl rfl rfl rfl symm_conj_ex2G.1 symm_conj_ex2G.2).2
  have hK₁ := hutchinsonSemimetricAttractor_nonempty_and_compact
    (Metric.isNormalSemimetric_dist unitInterval) (Metric.isRegularSemimetric_dist unitInterval)
    (Metric.isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance)
    (fun _ : Fin 2 ↦ isRightContComparison_ex2Phi) (isContraction_ex2G 0)
  have hK₂ := hutchinsonSemimetricAttractor_nonempty_and_compact
    (Metric.isNormalSemimetric_dist unitInterval) (Metric.isRegularSemimetric_dist unitInterval)
    (Metric.isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance)
    (fun _ : Fin 2 ↦ isRightContComparison_ex2Phi) (isContraction_ex2G 1)
  have hcpt : ∀ i : Fin 2, (![ex2K₁, ex2K₂] i).Nonempty ∧
      Metric.IsSemimetricCompact dist (![ex2K₁, ex2K₂] i) := by
    rw [Fin.forall_fin_two]; exact ⟨hK₁, hK₂⟩
  have heq_attr := eq_gdAttractor_of_compact_gdInvariant
    (Metric.isNormalSemimetric_dist unitInterval) (Metric.isRegularSemimetric_dist unitInterval)
    (Metric.isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance) hE
    (fun _ _ _ ↦ isRightContComparison_ex2Phi)
    (fun i j _ ↦ isSemimetricPhiContraction_ex2F i j) hcpt hinv
  have hsub : IsGDSubinvariant (E := fun _ _ : Fin 2 ↦ Unit) (fun i j _ ↦ ex2F i j) ex1Init :=
    isGDSubinvariant_ex1Init_of_endpoints (Subtype.ext (by simp [ex2F, Set.Icc.coe_zero]))
      (Subtype.ext (by simp [ex2F, Set.Icc.coe_one]; norm_num))
  have hinit_bdd : ∀ i : Fin 2, (ex1Init i).Nonempty ∧
      Metric.IsSemimetricBounded dist (ex1Init i) := by
    rw [Fin.forall_fin_two]
    exact ⟨⟨Set.singleton_nonempty 0, isSemimetricBounded_dist_unitInterval _⟩,
      ⟨Set.singleton_nonempty 1, isSemimetricBounded_dist_unitInterval _⟩⟩
  have horb := gdAttractor_eq_closure_iUnion_of_subinvariant
    (Metric.isNormalSemimetric_dist unitInterval) (Metric.isRegularSemimetric_dist unitInterval)
    (Metric.isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance) hE
    (fun _ _ _ ↦ isRightContComparison_ex2Phi)
    (fun i j _ ↦ isSemimetricPhiContraction_ex2F i j) hinit_bdd hsub
  refine ⟨heq_attr, heq_attr.trans (horb.trans (funext fun i ↦ ?_))⟩
  rw [Metric.semimetricClosure_def, _root_.Metric.semimetricTopology_dist]

private lemma ex2K₁_refined_subset :
    ex2K₁ ⊆ {x : unitInterval | (x : ℝ) ≤ 5 / 37 ∨ (4 / 7 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 5 / 7)} := by
  have hcl : IsClosed {x : unitInterval |
      (x : ℝ) ≤ 5 / 37 ∨ (4 / 7 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 5 / 7)} :=
    (isClosed_Iic.union (isClosed_Ici.inter isClosed_Iic)).preimage continuous_subtype_val
  refine hutchinsonAttractor_subset_of_closed_zero isRightContComparison_ex2Phi
    (isContraction_ex2G 0) (Subtype.ext (by simp [ex2G, ex2F, Set.Icc.coe_zero]))
    hcl (Or.inl (by rw [Set.Icc.coe_zero]; norm_num))
    (fun x hx ↦ Or.inl ?_) (fun x _ ↦ Or.inr ?_)
  · change (x : ℝ) / (6 * (x : ℝ) + 1) ≤ 5 / 37
    have hx_le : (x : ℝ) ≤ 5 / 7 := by rcases hx with h1 | ⟨_, h2⟩ <;> linarith
    rw [div_le_iff₀ (by linarith [x.2.1])]; linarith
  · change 4 / 7 ≤ (-(1 - (x : ℝ)) ^ 2 + 2 * (1 - (x : ℝ)) + 4) / 7 ∧
      (-(1 - (x : ℝ)) ^ 2 + 2 * (1 - (x : ℝ)) + 4) / 7 ≤ 5 / 7
    have hsq0 : 0 ≤ (x : ℝ) ^ 2 := sq_nonneg _
    have hsq1 : (x : ℝ) ^ 2 ≤ 1 := by nlinarith [x.2.1, x.2.2]
    constructor <;> nlinarith

/-- Inclusion $K_1 \subseteq [0, 1/7] \cup [4/7, 5/7]$ for `ex2K₁`. -/
theorem ex2K₁_subset :
    ex2K₁ ⊆ {x : unitInterval | (x : ℝ) ≤ 1 / 7 ∨ (4 / 7 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 5 / 7)} :=
  fun _ hx ↦ (ex2K₁_refined_subset hx).elim (fun h ↦ Or.inl (by linarith)) Or.inr

/-- Inclusion $K_2 \subseteq [2/7, 3/7] \cup [6/7, 1]$ for `ex2K₂`. -/
theorem ex2K₂_subset :
    ex2K₂ ⊆ {x : unitInterval | (2 / 7 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 3 / 7) ∨ 6 / 7 ≤ (x : ℝ)} := by
  rw [← symm_image_ex2K₁]
  rintro _ ⟨x, hx, rfl⟩
  simp only [Set.mem_ofPred_eq, unitInterval.coe_symm_eq]
  rcases ex2K₁_subset hx with h | ⟨h1, h2⟩
  · exact Or.inr (by linarith)
  · exact Or.inl ⟨by linarith, by linarith⟩

/-- Disjointness $K_1 \cap K_2 = \emptyset$ for `ex2K₁` and `ex2K₂`. -/
theorem disjoint_ex2K₁_ex2K₂ : Disjoint ex2K₁ ex2K₂ := by
  refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
  rcases ex2K₁_subset hx1 with h1 | ⟨h1a, h1b⟩ <;>
    rcases ex2K₂_subset hx2 with ⟨h2a, h2b⟩ | h2 <;> linarith

/-- Combined 4-map IFS operator $S(H) = \bigcup_{i, j \in \{0, 1\}} f_{i, j}(H)$ for `ex2F`. -/
noncomputable def ex2FullOp (H : Set unitInterval) : Set unitInterval :=
  ifsSetOp (fun p : Fin 2 × Fin 2 ↦ ex2F p.1 p.2) H

/-- Self-similar attractor $K = S(K)$ of `Dynamics.ex2FullOp` on `unitInterval`. -/
noncomputable def ex2CantorSet : Set unitInterval :=
  hutchinsonSemimetricAttractor (Metric.isNormalSemimetric_dist unitInterval)
    (Metric.isRegularSemimetric_dist unitInterval)
    (Metric.isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance)
    (fun _ : Fin 2 × Fin 2 ↦ isRightContComparison_ex2Phi)
    (fun p : Fin 2 × Fin 2 ↦ isSemimetricPhiContraction_ex2F p.1 p.2)

/-- Strict inclusion $K_1 \cup K_2 \subsetneq K$ in `Dynamics.ex2CantorSet`. -/
theorem ex2K₁_union_ex2K₂_ssubset_cantor : ex2K₁ ∪ ex2K₂ ⊂ ex2CantorSet := by
  have hinv := (symm_image_attractor_and_gdInvariant ex2F ex2G isRightContComparison_ex2Phi
    isContraction_ex2G rfl rfl rfl rfl symm_conj_ex2G.1 symm_conj_ex2G.2).2
  obtain ⟨hK₁_eq, hK₂_eq⟩ := (isGDInvariant_unit_fin2_iff ex2F ![ex2K₁, ex2K₂]).mp hinv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hK₁_eq hK₂_eq
  have hsub_S : ex2K₁ ∪ ex2K₂ ⊆ ex2FullOp (ex2K₁ ∪ ex2K₂) := by
    rintro x (hx1 | hx2)
    · rw [hK₁_eq] at hx1
      rcases hx1 with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact mem_ifsSetOp_iff.mpr ⟨(0, 0), y, Or.inl hy, rfl⟩
      · exact mem_ifsSetOp_iff.mpr ⟨(0, 1), y, Or.inr hy, rfl⟩
    · rw [hK₂_eq] at hx2
      rcases hx2 with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact mem_ifsSetOp_iff.mpr ⟨(1, 0), y, Or.inl hy, rfl⟩
      · exact mem_ifsSetOp_iff.mpr ⟨(1, 1), y, Or.inr hy, rfl⟩
  have h0K₁ : (0 : unitInterval) ∈ ex2K₁ :=
    zero_mem_hutchinsonAttractor_of_fix isRightContComparison_ex2Phi
      (isContraction_ex2G 0) (Subtype.ext (by simp [ex2G, ex2F, Set.Icc.coe_zero]))
  have h1K₂ : (1 : unitInterval) ∈ ex2K₂ := by
    rw [← symm_image_ex2K₁]; exact ⟨0, h0K₁, by simp⟩
  have hcantor_eq : ex2CantorSet = closure (⋃ n : ℕ, (ex2FullOp^[n]) (ex2K₁ ∪ ex2K₂)) := by
    have heq := hutchinsonSemimetricAttractor_eq_closure_iUnion_of_subinvariant
      (Metric.isNormalSemimetric_dist unitInterval) (Metric.isRegularSemimetric_dist unitInterval)
      (Metric.isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance)
      (fun _ : Fin 2 × Fin 2 ↦ isRightContComparison_ex2Phi)
      (fun p : Fin 2 × Fin 2 ↦ isSemimetricPhiContraction_ex2F p.1 p.2)
      ⟨⟨0, Or.inl h0K₁⟩, isSemimetricBounded_dist_unitInterval _⟩ hsub_S
    change ex2CantorSet =
      Metric.semimetricClosure dist (⋃ n : ℕ, (ex2FullOp^[n]) (ex2K₁ ∪ ex2K₂)) at heq
    rw [Metric.semimetricClosure_def, _root_.Metric.semimetricTopology_dist] at heq
    exact heq
  have hsub_K : ex2K₁ ∪ ex2K₂ ⊆ ex2CantorSet := by
    rw [hcantor_eq]
    exact (Set.subset_iUnion (fun n : ℕ ↦ (ex2FullOp^[n]) (ex2K₁ ∪ ex2K₂)) 0).trans subset_closure
  refine Set.ssubset_iff_subset_ne.mpr ⟨hsub_K, fun hEq ↦ ?_⟩
  let pt : unitInterval := ex2F 0 0 1
  have hpt_K : pt ∈ ex2CantorSet := by
    rw [hcantor_eq]
    refine subset_closure (Set.mem_iUnion.mpr ⟨1, ?_⟩)
    exact mem_ifsSetOp_iff.mpr ⟨(0, 0), 1, Or.inr h1K₂, rfl⟩
  have hpt_val : (pt : ℝ) = 1 / 7 := by simp [pt, ex2F, Set.Icc.coe_one]; norm_num
  rw [← hEq] at hpt_K
  rcases hpt_K with hpt1 | hpt2
  · rcases ex2K₁_refined_subset hpt1 with h | ⟨h, _⟩ <;> linarith
  · rcases ex2K₂_subset hpt2 with ⟨h, _⟩ | h <;> linarith

end Example2NonAffineWeak

/-! ### Full-interval overlapping non-affine system -/

section Example3FullInterval

/-- Right-continuous comparison profile $\phi(t) = \max\bigl(\frac{1}{2}\max(0, t),\, t/(t+1)\bigr)$
for `Dynamics.ex3F`. -/
noncomputable def ex3Phi (t : ℝ) : ℝ := max ((1 / 2 : ℝ) * max 0 t) (ratComparison t)

/-- `Dynamics.ex3Phi` is a right-continuous comparison function. -/
theorem isRightContComparison_ex3Phi : IsRightContComparison ex3Phi := by
  have hlin : IsRightContComparison (fun t : ℝ ↦ (1 / 2 : ℝ) * max 0 t) :=
    ⟨(isComparisonFunction_const_mul (c := 1 / 2) (by norm_num) (by norm_num)).congr
      fun t (ht : 0 ≤ t) ↦ by rw [max_eq_right ht],
      fun _ _ ↦ (continuous_const.mul
        (continuous_const.max continuous_id)).continuousAt.continuousWithinAt⟩
  exact hlin.sup isRightContComparison_ratComparison

/-- Overlapping non-affine edge maps $f_{0,0}(x) = x/(x+1)$, $f_{0,1}(x) = (x+1)/2$,
$f_{1,0}(x) = x/2$, $f_{1,1}(x) = 1/(2-x)$ on `unitInterval`. -/
noncomputable def ex3F : Fin 2 → Fin 2 → unitInterval → unitInterval
  | 0, 0, x => ⟨(x : ℝ) / ((x : ℝ) + 1), by
      have hden : 0 < (x : ℝ) + 1 := by linarith [x.2.1]
      exact ⟨div_nonneg x.2.1 hden.le, (div_le_one hden).mpr (by linarith)⟩⟩
  | 0, 1, x => ⟨((x : ℝ) + 1) / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩
  | 1, 0, x => ⟨(x : ℝ) / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩
  | 1, 1, x => ⟨1 / (2 - (x : ℝ)), by
      have hden : 0 < 2 - (x : ℝ) := by linarith [x.2.2]
      exact ⟨div_nonneg zero_le_one hden.le, (div_le_one hden).mpr (by linarith [x.2.2])⟩⟩

private lemma symm_ex3F_00_symm (x : unitInterval) :
    unitInterval.symm (ex3F 0 0 (unitInterval.symm x)) = ex3F 1 1 x := by
  ext
  simp only [ex3F, unitInterval.coe_symm_eq]
  have h1 : 1 - (x : ℝ) + 1 = 2 - (x : ℝ) := by ring
  have hden : 2 - (x : ℝ) ≠ 0 := by linarith [x.2.2]
  rw [h1, one_sub_div hden]
  congr 1; ring

private lemma dist_ex3F_00_le (x y : unitInterval) :
    dist (ex3F 0 0 x) (ex3F 0 0 y) ≤ ratComparison (dist x y) := by
  have hx0 := x.2.1; have hy0 := y.2.1
  have hdenx : 0 < (x : ℝ) + 1 := by linarith
  have hdeny : 0 < (y : ℝ) + 1 := by linarith
  have hdiff : dist (ex3F 0 0 x) (ex3F 0 0 y) =
      |(x : ℝ) - (y : ℝ)| / (((x : ℝ) + 1) * ((y : ℝ) + 1)) := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |((x : ℝ) / ((x : ℝ) + 1)) - ((y : ℝ) / ((y : ℝ) + 1))| = _
    rw [div_sub_div _ _ hdenx.ne' hdeny.ne', abs_div, abs_of_pos (mul_pos hdenx hdeny)]
    congr 2; ring
  rw [hdiff, ratComparison_apply, Subtype.dist_eq, Real.dist_eq]
  refine div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) ?_
  have habs : |(x : ℝ) - (y : ℝ)| ≤ (x : ℝ) + (y : ℝ) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith

/-- Each `ex3F i j` is an `ex3Phi`-contraction on `unitInterval`. -/
theorem isSemimetricPhiContraction_ex3F (i j : Fin 2) :
    Metric.IsSemimetricPhiContraction dist ex3Phi (ex3F i j) := fun x y ↦ by
  match i, j with
  | 0, 0 => exact (dist_ex3F_00_le x y).trans (le_max_right _ _)
  | 0, 1 =>
    have hle : dist (ex3F 0 1 x) (ex3F 0 1 y) ≤ (1 / 2 : ℝ) * dist x y := by
      simp only [Subtype.dist_eq, Real.dist_eq, ex3F]
      rw [show (((x : ℝ) + 1) / 2) - (((y : ℝ) + 1) / 2) = (1 / 2 : ℝ) * ((x : ℝ) - (y : ℝ)) by
        ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact (hle.trans_eq (by rw [max_eq_right dist_nonneg])).trans (le_max_left _ _)
  | 1, 0 =>
    have hle : dist (ex3F 1 0 x) (ex3F 1 0 y) ≤ (1 / 2 : ℝ) * dist x y := by
      simp only [Subtype.dist_eq, Real.dist_eq, ex3F]
      rw [show ((x : ℝ) / 2) - ((y : ℝ) / 2) = (1 / 2 : ℝ) * ((x : ℝ) - (y : ℝ)) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact (hle.trans_eq (by rw [max_eq_right dist_nonneg])).trans (le_max_left _ _)
  | 1, 1 =>
    rw [← symm_ex3F_00_symm x, ← symm_ex3F_00_symm y, dist_unitInterval_symm]
    exact ((dist_ex3F_00_le _ _).trans_eq (by rw [dist_unitInterval_symm])).trans (le_max_right _ _)

/-- Exact range identities $f_{0,0}([0, 1]) = f_{1,0}([0, 1]) = [0, 1/2]$ and
$f_{0,1}([0, 1]) = f_{1,1}([0, 1]) = [1/2, 1]$. -/
theorem range_ex3F :
    Set.range (ex3F 0 0) = {y : unitInterval | (y : ℝ) ≤ 1 / 2} ∧
      Set.range (ex3F 1 0) = {y : unitInterval | (y : ℝ) ≤ 1 / 2} ∧
      Set.range (ex3F 0 1) = {y : unitInterval | 1 / 2 ≤ (y : ℝ)} ∧
      Set.range (ex3F 1 1) = {y : unitInterval | 1 / 2 ≤ (y : ℝ)} := by
  have hr00 : Set.range (ex3F 0 0) = {y : unitInterval | (y : ℝ) ≤ 1 / 2} := by
    ext y; simp only [Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hy ↦ ?_⟩
    · rw [← hx]; change (x : ℝ) / ((x : ℝ) + 1) ≤ 1 / 2
      rw [div_le_iff₀ (by linarith [x.2.1])]; linarith [x.2.2]
    · have hden : 0 < 1 - (y : ℝ) := by linarith
      refine ⟨⟨(y : ℝ) / (1 - (y : ℝ)), ⟨div_nonneg y.2.1 hden.le,
        (div_le_one hden).mpr (by linarith)⟩⟩, Subtype.ext ?_⟩
      change ((y : ℝ) / (1 - (y : ℝ))) / ((y : ℝ) / (1 - (y : ℝ)) + 1) = (y : ℝ)
      field_simp; ring
  have hr10 : Set.range (ex3F 1 0) = {y : unitInterval | (y : ℝ) ≤ 1 / 2} := by
    ext y; simp only [Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hy ↦ ⟨⟨2 * (y : ℝ), ⟨by linarith [y.2.1], by linarith⟩⟩,
      Subtype.ext (by change (2 * (y : ℝ)) / 2 = (y : ℝ); ring)⟩⟩
    rw [← hx]; change (x : ℝ) / 2 ≤ 1 / 2; linarith [x.2.2]
  have hr01 : Set.range (ex3F 0 1) = {y : unitInterval | 1 / 2 ≤ (y : ℝ)} := by
    ext y; simp only [Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hy ↦ ⟨⟨2 * (y : ℝ) - 1, ⟨by linarith, by linarith [y.2.2]⟩⟩,
      Subtype.ext (by change ((2 * (y : ℝ) - 1) + 1) / 2 = (y : ℝ); ring)⟩⟩
    rw [← hx]; change 1 / 2 ≤ ((x : ℝ) + 1) / 2; linarith [x.2.1]
  have hr11 : Set.range (ex3F 1 1) = {y : unitInterval | 1 / 2 ≤ (y : ℝ)} := by
    ext y; simp only [Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hy ↦ ?_⟩
    · rw [← hx, ← symm_ex3F_00_symm, unitInterval.coe_symm_eq]
      have hmem : ex3F 0 0 (unitInterval.symm x) ∈ Set.range (ex3F 0 0) := ⟨_, rfl⟩
      rw [hr00] at hmem; linarith [Set.mem_ofPred_eq.mp hmem]
    · have hy_pos : 0 < (y : ℝ) := by linarith
      refine ⟨⟨2 - 1 / (y : ℝ), ⟨by rw [sub_nonneg, div_le_iff₀ hy_pos]; linarith,
        by have h1 : 1 ≤ 1 / (y : ℝ) := (one_le_div hy_pos).mpr y.2.2; linarith⟩⟩, Subtype.ext ?_⟩
      change 1 / (2 - (2 - 1 / (y : ℝ))) = (y : ℝ)
      field_simp; ring
  exact ⟨hr00, hr10, hr01, hr11⟩

/-- The graph-directed attractor of `Dynamics.ex3F` is $([0, 1], [0, 1])$. -/
theorem gdAttractor_ex3_eq_univ :
    let hE : ∀ _ : Fin 2, ∃ _ : Fin 2, Nonempty Unit := fun _ ↦ ⟨0, ⟨()⟩⟩
    gdAttractor (E := fun _ _ : Fin 2 ↦ Unit) (Metric.isNormalSemimetric_dist unitInterval)
      (Metric.isRegularSemimetric_dist unitInterval)
      (Metric.isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance) hE
      (fun _ _ _ ↦ isRightContComparison_ex3Phi)
      (fun i j _ ↦ isSemimetricPhiContraction_ex3F i j) = fun _ ↦ Set.univ := by
  intro hE
  obtain ⟨hr00, hr10, hr01, hr11⟩ := range_ex3F
  have huniv_half : ({y : unitInterval | (y : ℝ) ≤ 1 / 2} : Set unitInterval) ∪
      {y : unitInterval | 1 / 2 ≤ (y : ℝ)} = Set.univ := by
    ext y; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_total (y : ℝ) (1 / 2)
  have hinv : IsGDInvariant (E := fun _ _ : Fin 2 ↦ Unit) (fun i j _ ↦ ex3F i j)
      (fun _ ↦ Set.univ) := by
    rw [isGDInvariant_unit_fin2_iff]
    simp only [Set.image_univ, hr00, hr10, hr01, hr11, huniv_half, and_self]
  have hcpt : ∀ _ : Fin 2, (Set.univ : Set unitInterval).Nonempty ∧
      Metric.IsSemimetricCompact dist (Set.univ : Set unitInterval) := fun _ ↦ by
    refine ⟨⟨0, trivial⟩, ?_⟩
    rw [Metric.isSemimetricCompact_iff, _root_.Metric.semimetricTopology_dist]
    exact isCompact_univ
  exact (eq_gdAttractor_of_compact_gdInvariant _ _ _ hE
    (fun _ _ _ ↦ isRightContComparison_ex3Phi)
    (fun i j _ ↦ isSemimetricPhiContraction_ex3F i j) hcpt hinv).symm

/-- The self-similar attractor $K = S(K)$ of `Dynamics.ex3F` is $[0, 1]$ (`Set.univ`). -/
theorem hutchinsonAttractor_ex3_eq_univ :
    hutchinsonSemimetricAttractor (Metric.isNormalSemimetric_dist unitInterval)
      (Metric.isRegularSemimetric_dist unitInterval)
      (Metric.isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance)
      (fun _ : Fin 2 × Fin 2 ↦ isRightContComparison_ex3Phi)
      (fun p : Fin 2 × Fin 2 ↦ isSemimetricPhiContraction_ex3F p.1 p.2) = Set.univ := by
  obtain ⟨hr00, _, hr01, _⟩ := range_ex3F
  have hinv : ifsSetOp (fun p : Fin 2 × Fin 2 ↦ ex3F p.1 p.2) Set.univ = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    rcases le_total (y : ℝ) (1 / 2) with hle | hge
    · obtain ⟨x, rfl⟩ : y ∈ Set.range (ex3F 0 0) := hr00.symm ▸ hle
      exact mem_ifsSetOp_iff.mpr ⟨(0, 0), x, trivial, rfl⟩
    · obtain ⟨x, rfl⟩ : y ∈ Set.range (ex3F 0 1) := hr01.symm ▸ hge
      exact mem_ifsSetOp_iff.mpr ⟨(0, 1), x, trivial, rfl⟩
  have hcpt : (Set.univ : Set unitInterval).Nonempty ∧
      Metric.IsSemimetricCompact dist (Set.univ : Set unitInterval) := by
    refine ⟨⟨0, trivial⟩, ?_⟩
    rw [Metric.isSemimetricCompact_iff, _root_.Metric.semimetricTopology_dist]
    exact isCompact_univ
  exact (eq_hutchinsonSemimetricAttractor_of_compact_invariant _ _ _
    (fun _ : Fin 2 × Fin 2 ↦ isRightContComparison_ex3Phi)
    (fun p : Fin 2 × Fin 2 ↦ isSemimetricPhiContraction_ex3F p.1 p.2) hcpt hinv).symm

end Example3FullInterval

end Dynamics

end Papers.arxiv_2503_23423
