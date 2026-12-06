module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Le Digabel, Antoine
   Lesage-Landry, Ludovic Salomon, Christophe Tribes, "Efficient search strategies for
   constrained multiobjective blackbox optimization", arXiv:2504.02986 (v1),
   https://arxiv.org/abs/2504.02986v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_02986.Optimality

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Single-Objective Formulations, Max/Min Lipschitz Preservation, and Distance Scalarization

This module formalizes reference sets, single-objective formulations of constrained multiobjective
optimization problems, preservation of local Lipschitz continuity under finite maxima and minima,
the Euclidean squared-distance single-objective formulation, and the foundational definitions of
the dominance-move formulation from Section 5 of `arXiv:2504.02986v1` under standard Lean axioms.

## Main declarations

- **Reference sets and single-objective formulations**: `IsReferenceSet`,
  `IsSingleObjectiveFormulation`, `not_exists_isSingleObjectiveFormulation_zero`.
- **Finite max/min local Lipschitz preservation**: `isLipschitzNearOn_finset_sup'`,
  `isLipschitzNearOn_finset_inf'`, `IsLipschitzNearOn.sup`, `IsLipschitzNearOn.inf`.
- **Euclidean distance formulation**: `dominanceZone`, `frontier_dominanceZone`,
  `distFormulationPhi`, `distFormulationPsi`, `distFormulationPhi_eq_closedForm`,
  `isSingleObjectiveFormulation_distFormulation`.
- **Dominance-move scalarization definitions**: `domMovePhi1`, `domMovePhi2`, `domMovePhi`,
  `domMovePsi1`, `domMovePsi2`, `domMovePsi`, `domMovePhi_eq_zero_of_mem`.

## Source correspondence

- Section 5 (`main.tex:374–445`):
  - Definition 5.1 (`main.tex:380–389`): `IsReferenceSet`,
    `IsSingleObjectiveFormulation`.
  - Distance formulation $\bar{R}_{\mathbf{r}}$ (`main.tex:393–404`): `dominanceZone`,
    `distFormulationPhi`, `distFormulationPsi`, `distFormulationPhi_eq_closedForm`,
    `isSingleObjectiveFormulation_distFormulation`.
  - Dominance-move formulation $R^{\mathrm{Do}}_Y$ (`main.tex:405–415`): `domMovePhi1`,
    `domMovePhi2`, `domMovePhi`, `domMovePsi1`, `domMovePsi2`, `domMovePsi`.
  - Lemma 5.1 (`main.tex:428–445`): `isLipschitzNearOn_finset_sup'`,
    `isLipschitzNearOn_finset_inf'`.

## Formalization Notes

None in this module (note that $[1 \ldots m]$ requires $m \ge 1$, formalized via `[NeZero m]` with
sharpness at $m = 0$ in `not_exists_isSingleObjectiveFormulation_zero`; see
`DominanceMoveFormulation` for the boundary-jump analysis of Theorem 5.1).
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2504_02986

private lemma ereal_limsup_le_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma eventually_clarkeJahn_mem_inter {n : ℕ}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} {x d : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ 𝓝 x) (hd : d ∈ hypertangentCone Ω x) :
    ∀ᶠ p : EuclideanSpace ℝ (Fin n) × ℝ in 𝓝[Ω] x ×ˢ 𝓝[>] (0 : ℝ),
      p.1 ∈ U ∩ Ω ∧ p.1 + p.2 • d ∈ U ∩ Ω ∧ 0 < p.2 := by
  rw [mem_hypertangentCone_iff] at hd
  obtain ⟨_, ε, hε, hball⟩ := hd
  obtain ⟨r, hr, hU_ball⟩ := Metric.mem_nhds_iff.1 hU
  let τ : ℝ := min ε (r / (2 * (‖d‖ + 1)))
  filter_upwards [prod_mem_prod
    (Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Metric.ball_mem_nhds x (lt_min hε (half_pos hr)))))
    (Ioo_mem_nhdsGT (lt_min hε (div_pos hr (by positivity)) : 0 < τ))]
    with p ⟨⟨hpΩ, hp_ball⟩, ht0, htτ⟩
  have hpdU : p.1 + p.2 • d ∈ U := hU_ball <| Metric.mem_ball.2 <| by
    rw [dist_eq_norm, show p.1 + p.2 • d - x = (p.1 - x) + p.2 • d by abel]
    have hy_lt : ‖p.1 - x‖ < r / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using
        (Metric.mem_ball.1 hp_ball).trans_le (min_le_right _ _)
    have htd_lt : ‖p.2 • d‖ < r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le]
      calc p.2 * ‖d‖ ≤ p.2 * (‖d‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
        _ < (r / (2 * (‖d‖ + 1))) * (‖d‖ + 1) :=
          mul_lt_mul_of_pos_right (htτ.trans_le (min_le_right _ _)) (by positivity)
        _ = r / 2 := by field_simp
    exact (norm_add_le _ _).trans_lt ((add_lt_add hy_lt htd_lt).trans_eq (add_halves r))
  exact ⟨⟨hU_ball (Metric.ball_subset_ball ((min_le_right _ _).trans (half_le_self hr.le)) hp_ball),
    hpΩ⟩, ⟨hpdU, hball p.1 ⟨hpΩ, Metric.ball_subset_ball (min_le_left _ _) hp_ball⟩ d
      (Metric.mem_ball_self hε) p.2 ht0 (htτ.trans_le (min_le_left _ _))⟩, ht0⟩

private lemma clarkeJahnDirDeriv_eq_of_hypertangent_empty {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    {x v : EuclideanSpace ℝ (Fin n)} (hH : hypertangentCone Ω x = ∅) :
    clarkeJahnDirDeriv Ω g₁ x v = clarkeJahnDirDeriv Ω g₂ x v := by
  rw [clarkeJahnDirDeriv_def, clarkeJahnDirDeriv_def, hH, nhdsWithin_empty]
  simp [limUnder]

/-! ### Reference Sets and Single-Objective Formulations -/

section ReferenceSetDefs

variable {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
  (Y : Finset (Fin m → ℝ)) (φ : (Fin m → ℝ) → ℝ)

/-- Finite nonempty reference set $Y \subset \mathbb{R}^m$ of pairwise non-dominated vectors. -/
@[expose, nolint defsWithUnderscore]
def IsReferenceSet : Prop :=
  Y.Nonempty ∧ ∀ r₁ ∈ Y, ∀ r₂ ∈ Y, ¬ ObjDominates r₁ r₂

theorem isReferenceSet_def :
    IsReferenceSet Y = (Y.Nonempty ∧ ∀ r₁ ∈ Y, ∀ r₂ ∈ Y, ¬ ObjDominates r₁ r₂) := rfl

/-- Single-objective formulation $\psi_Y(x) = \varphi(f(x))$ parameterized by a reference set $Y$,
preserving local Lipschitz continuity on $\Omega$ and strict Clarke-Jahn descent directions when
$f(\tilde{x}) < r$ for some $r \in Y$. -/
@[expose, nolint defsWithUnderscore]
def IsSingleObjectiveFormulation : Prop :=
  IsReferenceSet Y ∧
    (∀ xTilde ∈ Ω, IsVecLipschitzNearOn Ω f xTilde →
      IsLipschitzNearOn Ω (fun x ↦ φ (f x)) xTilde) ∧
    (∀ xTilde ∈ Ω, IsVecLipschitzNearOn Ω f xTilde →
      (∃ r ∈ Y, ∀ i, f xTilde i < r i) →
      ∀ d ∈ clarkeTangentCone Ω xTilde,
        (∀ i, clarkeJahnDirDeriv Ω (fun x ↦ f x i) xTilde d < 0) →
        clarkeJahnDirDeriv Ω (fun x ↦ φ (f x)) xTilde d < 0)

theorem isSingleObjectiveFormulation_def :
    IsSingleObjectiveFormulation Ω f Y φ =
      (IsReferenceSet Y ∧
        (∀ xTilde ∈ Ω, IsVecLipschitzNearOn Ω f xTilde →
          IsLipschitzNearOn Ω (fun x ↦ φ (f x)) xTilde) ∧
        (∀ xTilde ∈ Ω, IsVecLipschitzNearOn Ω f xTilde →
          (∃ r ∈ Y, ∀ i, f xTilde i < r i) →
          ∀ d ∈ clarkeTangentCone Ω xTilde,
            (∀ i, clarkeJahnDirDeriv Ω (fun x ↦ f x i) xTilde d < 0) →
            clarkeJahnDirDeriv Ω (fun x ↦ φ (f x)) xTilde d < 0)) := rfl

end ReferenceSetDefs

section ReferenceSetLemmas

variable {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
  {Y : Finset (Fin m → ℝ)} {φ : (Fin m → ℝ) → ℝ}

@[simp, grind =] theorem isReferenceSet_iff :
    IsReferenceSet Y ↔ Y.Nonempty ∧ ∀ r₁ ∈ Y, ∀ r₂ ∈ Y, ¬ ObjDominates r₁ r₂ := Iff.rfl

/-- Characterization of `IsReferenceSet` via pairwise `ObjIncomparable`. -/
theorem isReferenceSet_iff_incomparable :
    IsReferenceSet Y ↔ Y.Nonempty ∧ ∀ r₁ ∈ Y, ∀ r₂ ∈ Y, ObjIncomparable r₁ r₂ := by
  simp only [isReferenceSet_iff, objIncomparable_iff]
  exact and_congr_right fun _ ↦ ⟨fun h r₁ hr₁ r₂ hr₂ ↦ ⟨h r₁ hr₁ r₂ hr₂, h r₂ hr₂ r₁ hr₁⟩,
    fun h r₁ hr₁ r₂ hr₂ ↦ (h r₁ hr₁ r₂ hr₂).1⟩

/-- Every singleton $\{r\}$ in $\mathbb{R}^m$ is a valid reference set. -/
theorem isReferenceSet_singleton (r : Fin m → ℝ) : IsReferenceSet {r} := by
  simp [isReferenceSet_iff]

/-- Every reference set `Y` is nonempty. -/
theorem IsReferenceSet.nonempty (hY : IsReferenceSet Y) : Y.Nonempty := hY.1

/-- Elements of a reference set `Y` do not dominate one another. -/
theorem IsReferenceSet.not_objDominates (hY : IsReferenceSet Y) {r₁ r₂ : Fin m → ℝ}
    (hr₁ : r₁ ∈ Y) (hr₂ : r₂ ∈ Y) : ¬ ObjDominates r₁ r₂ := hY.2 r₁ hr₁ r₂ hr₂

@[simp, grind =] theorem isSingleObjectiveFormulation_iff :
    IsSingleObjectiveFormulation Ω f Y φ ↔
      IsReferenceSet Y ∧
        (∀ xTilde ∈ Ω, IsVecLipschitzNearOn Ω f xTilde →
          IsLipschitzNearOn Ω (fun x ↦ φ (f x)) xTilde) ∧
        (∀ xTilde ∈ Ω, IsVecLipschitzNearOn Ω f xTilde →
          (∃ r ∈ Y, ∀ i, f xTilde i < r i) →
          ∀ d ∈ clarkeTangentCone Ω xTilde,
            (∀ i, clarkeJahnDirDeriv Ω (fun x ↦ f x i) xTilde d < 0) →
            clarkeJahnDirDeriv Ω (fun x ↦ φ (f x)) xTilde d < 0) := Iff.rfl

/-- Sharpness of $m \ge 1$ (`[NeZero m]`): when $m = 0$, no $\varphi : (\mathrm{Fin}\, 0 \to
\mathbb{R}) \to \mathbb{R}$ satisfies `IsSingleObjectiveFormulation` on $\Omega = \mathbb{R}^n$. -/
theorem not_exists_isSingleObjectiveFormulation_zero (n : ℕ) :
    ¬ ∃ φ : (Fin 0 → ℝ) → ℝ,
      IsSingleObjectiveFormulation (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
        (fun _ ↦ Fin.elim0) {Fin.elim0} φ := by
  rintro ⟨φ, -, -, hcond2⟩
  have hLip : IsVecLipschitzNearOn (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (fun _ ↦ Fin.elim0) 0 := isVecLipschitzNearOn_iff.2 fun i ↦ i.elim0
  have h0_cl : (0 : EuclideanSpace ℝ (Fin n)) ∈ clarkeTangentCone Set.univ 0 :=
    zero_mem_clarkeTangentCone_iff.2 (subset_closure (mem_univ 0))
  have h0_H : (0 : EuclideanSpace ℝ (Fin n)) ∈ hypertangentCone Set.univ 0 :=
    mem_hypertangentCone_iff.2 ⟨mem_univ 0, 1, zero_lt_one, fun _ _ _ _ _ _ _ ↦ mem_univ _⟩
  have hconst : (fun x : EuclideanSpace ℝ (Fin n) ↦ φ (Fin.elim0 : Fin 0 → ℝ)) =
      fun _ ↦ φ Fin.elim0 := rfl
  have hLipφ : IsLipschitzNearOn Set.univ
      (fun _ : EuclideanSpace ℝ (Fin n) ↦ φ Fin.elim0) 0 :=
    isLipschitzNearOn_iff.2 ⟨0, le_rfl, Set.univ, Filter.univ_mem, fun _ _ _ _ ↦ by simp⟩
  have hlt := hcond2 0 (mem_univ 0) hLip ⟨Fin.elim0, Finset.mem_singleton_self _, fun i ↦ i.elim0⟩
    0 h0_cl (fun i ↦ i.elim0)
  rw [hconst, clarkeJahnDirDeriv_eq_toReal_of_mem_hypertangentCone hLipφ h0_H] at hlt
  have hne := clarkeJahnFilter_neBot_of_mem_hypertangentCone h0_H
  have hq0 : clarkeJahnQuotient Set.univ
      (fun _ : EuclideanSpace ℝ (Fin n) ↦ φ Fin.elim0) 0 0 = 0 := by
    rw [clarkeJahnQuotient_def]
    simp [sub_self, zero_div]
  rw [hq0] at hlt
  simp at hlt

end ReferenceSetLemmas

/-! ### Local Lipschitz Continuity under Finite Maxima, Minima, and Algebra -/

section LipschitzOperations

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {g g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}

/-- Constant functions are locally Lipschitz near every point on $\Omega$. -/
theorem IsLipschitzNearOn.const (c : ℝ) : IsLipschitzNearOn Ω (fun _ ↦ c) xBar :=
  isLipschitzNearOn_iff.2 ⟨0, le_rfl, Set.univ, Filter.univ_mem, fun _ _ _ _ ↦ by simp⟩

/-- Closure of `IsLipschitzNearOn` under negation. -/
theorem IsLipschitzNearOn.neg (hg : IsLipschitzNearOn Ω g xBar) :
    IsLipschitzNearOn Ω (fun x ↦ -g x) xBar := by
  obtain ⟨K, hK, U, hU, hlip⟩ := isLipschitzNearOn_iff.1 hg
  refine isLipschitzNearOn_iff.2 ⟨K, hK, U, hU, fun y hy z hz ↦ ?_⟩
  rw [neg_sub_neg, norm_sub_rev]
  exact hlip z hz y hy

/-- Closure of `IsLipschitzNearOn` under subtraction. -/
theorem IsLipschitzNearOn.sub (hg₁ : IsLipschitzNearOn Ω g₁ xBar)
    (hg₂ : IsLipschitzNearOn Ω g₂ xBar) :
    IsLipschitzNearOn Ω (fun x ↦ g₁ x - g₂ x) xBar := by
  simpa [sub_eq_add_neg] using hg₁.add hg₂.neg

/-- Congruence of `IsLipschitzNearOn` under local agreement on $V \cap \Omega$ for $V \in
\mathcal{N}(\bar{x})$. -/
theorem IsLipschitzNearOn.congr_nhds (hg₁ : IsLipschitzNearOn Ω g₁ xBar)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : V ∈ 𝓝 xBar)
    (heq : ∀ x ∈ V ∩ Ω, g₂ x = g₁ x) : IsLipschitzNearOn Ω g₂ xBar := by
  obtain ⟨K, hK, U, hU, hlip⟩ := isLipschitzNearOn_iff.1 hg₁
  refine isLipschitzNearOn_iff.2 ⟨K, hK, U ∩ V, Filter.inter_mem hU hV, fun y hy z hz ↦ ?_⟩
  rw [heq y ⟨hy.1.2, hy.2⟩, heq z ⟨hz.1.2, hz.2⟩]
  exact hlip y ⟨hy.1.1, hy.2⟩ z ⟨hz.1.1, hz.2⟩

/-- Closure of `IsLipschitzNearOn` under finite sums. -/
theorem IsLipschitzNearOn.finset_sum {ι : Type*} (I : Finset ι)
    {h : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ∀ i ∈ I, IsLipschitzNearOn Ω (h i) xBar) :
    IsLipschitzNearOn Ω (fun x ↦ ∑ i ∈ I, h i x) xBar := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using IsLipschitzNearOn.const (Ω := Ω) (xBar := xBar) 0
  | @insert a s ha ih =>
      have hsum : (fun x ↦ ∑ i ∈ insert a s, h i x) =
          fun x ↦ h a x + ∑ i ∈ s, h i x := by
        ext x; exact Finset.sum_insert ha
      rw [hsum]
      exact (hh a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hh i (Finset.mem_insert_of_mem hi))

/-- Closure of `IsLipschitzNearOn` under pointwise squaring. -/
theorem IsLipschitzNearOn.sq (hg : IsLipschitzNearOn Ω g xBar) :
    IsLipschitzNearOn Ω (fun x ↦ (g x) ^ 2) xBar := by
  obtain ⟨K, hK, U, hU, hlip⟩ := isLipschitzNearOn_iff.1 hg
  let W : Set (EuclideanSpace ℝ (Fin n)) := U ∩ Metric.ball xBar 1
  have hW : W ∈ 𝓝 xBar := Filter.inter_mem hU (Metric.ball_mem_nhds xBar zero_lt_one)
  by_cases hemp : (W ∩ Ω).Nonempty
  · obtain ⟨y₀, hy₀⟩ := hemp
    let M : ℝ := |g y₀| + 2 * K
    have hM_bound : ∀ y ∈ W ∩ Ω, |g y| ≤ M := fun y hy ↦ by
      have hy_dist : ‖y - y₀‖ ≤ 2 := by
        calc ‖y - y₀‖ = ‖(y - xBar) + (xBar - y₀)‖ := by abel_nf
          _ ≤ ‖y - xBar‖ + ‖xBar - y₀‖ := norm_add_le _ _
          _ ≤ 1 + 1 := add_le_add
              (by simpa [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.1 hy.1.2).le)
              (by simpa [Metric.mem_ball, dist_eq_norm', dist_comm] using
                (Metric.mem_ball.1 hy₀.1.2).le)
          _ = 2 := by norm_num
      calc |g y| = |(g y - g y₀) + g y₀| := by ring_nf
        _ ≤ |g y - g y₀| + |g y₀| := abs_add_le _ _
        _ ≤ K * ‖y - y₀‖ + |g y₀| := add_le_add
            (hlip y ⟨hy.1.1, hy.2⟩ y₀ ⟨hy₀.1.1, hy₀.2⟩) le_rfl
        _ ≤ K * 2 + |g y₀| := add_le_add (mul_le_mul_of_nonneg_left hy_dist hK) le_rfl
        _ = M := by dsimp [M]; ring
    refine isLipschitzNearOn_iff.2 ⟨2 * M * K, by positivity, W, hW, fun y hy z hz ↦ ?_⟩
    calc |(g y) ^ 2 - (g z) ^ 2|
        = |g y + g z| * |g y - g z| := by rw [← abs_mul]; ring_nf
      _ ≤ (|g y| + |g z|) * |g y - g z| :=
          mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)
      _ ≤ (M + M) * (K * ‖y - z‖) := mul_le_mul
          (add_le_add (hM_bound y hy) (hM_bound z hz))
          (hlip y ⟨hy.1.1, hy.2⟩ z ⟨hz.1.1, hz.2⟩) (abs_nonneg _) (by positivity)
      _ = (2 * M * K) * ‖y - z‖ := by ring
  · rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact isLipschitzNearOn_iff.2 ⟨0, le_rfl, W, hW,
      fun y hy ↦ False.elim (Set.notMem_empty y (hemp ▸ hy))⟩

/-- If $(g_i)_{i \in I}$ is a nonempty finite family of functions locally Lipschitz near
$\bar{x}$ on $\Omega$, then $x \mapsto \max_{i \in I} g_i(x)$ is locally Lipschitz near $\bar{x}$
on $\Omega$. -/
theorem isLipschitzNearOn_finset_sup' {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    {h : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ∀ i ∈ I, IsLipschitzNearOn Ω (h i) xBar) :
    IsLipschitzNearOn Ω (fun x ↦ I.sup' hI (fun i ↦ h i x)) xBar := by
  classical
  have hex : ∀ i : ι, ∃ K ≥ (0 : ℝ), ∃ U ∈ 𝓝 xBar,
      i ∈ I → ∀ y ∈ U ∩ Ω, ∀ z ∈ U ∩ Ω, |h i y - h i z| ≤ K * ‖y - z‖ := fun i ↦ by
    by_cases hi : i ∈ I
    · obtain ⟨K, hK, U, hU, hlip⟩ := isLipschitzNearOn_iff.1 (hh i hi)
      exact ⟨K, hK, U, hU, fun _ ↦ hlip⟩
    · exact ⟨0, le_rfl, Set.univ, Filter.univ_mem, fun hmem ↦ False.elim (hi hmem)⟩
  choose K hK U hU hlip using hex
  let Kmax : ℝ := I.sup' hI K
  have ⟨i₀, hi₀⟩ := hI
  have hKmax : 0 ≤ Kmax := (hK i₀).trans (Finset.le_sup' K hi₀)
  let Uall : Set (EuclideanSpace ℝ (Fin n)) := ⋂ i ∈ I, U i
  have hUall : Uall ∈ 𝓝 xBar := (Filter.biInter_finset_mem I).2 fun i _ ↦ hU i
  have hone : ∀ {y z : EuclideanSpace ℝ (Fin n)}, y ∈ Uall ∩ Ω → z ∈ Uall ∩ Ω →
      I.sup' hI (fun i ↦ h i y) - I.sup' hI (fun i ↦ h i z) ≤ Kmax * ‖y - z‖ :=
    fun {y z} hy hz ↦ by
      rw [sub_le_iff_le_add, Finset.sup'_le_iff]
      intro i hi
      have hyi : y ∈ U i ∩ Ω := ⟨(Set.mem_iInter₂.1 hy.1) i hi, hy.2⟩
      have hzi : z ∈ U i ∩ Ω := ⟨(Set.mem_iInter₂.1 hz.1) i hi, hz.2⟩
      have hdiff : h i y - h i z ≤ K i * ‖y - z‖ :=
        (le_abs_self _).trans (hlip i hi y hyi z hzi)
      have hKi : K i * ‖y - z‖ ≤ Kmax * ‖y - z‖ :=
        mul_le_mul_of_nonneg_right (Finset.le_sup' K hi) (norm_nonneg _)
      linarith [Finset.le_sup' (fun j ↦ h j z) hi]
  refine isLipschitzNearOn_iff.2 ⟨Kmax, hKmax, Uall, hUall, fun y hy z hz ↦ ?_⟩
  exact abs_sub_le_iff.2 ⟨hone hy hz, norm_sub_rev y z ▸ hone hz hy⟩

/-- If $(g_i)_{i \in I}$ is a nonempty finite family of functions locally Lipschitz near
$\bar{x}$ on $\Omega$, then $x \mapsto \min_{i \in I} g_i(x)$ is locally Lipschitz near $\bar{x}$
on $\Omega$. -/
theorem isLipschitzNearOn_finset_inf' {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    {h : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ∀ i ∈ I, IsLipschitzNearOn Ω (h i) xBar) :
    IsLipschitzNearOn Ω (fun x ↦ I.inf' hI (fun i ↦ h i x)) xBar := by
  have hneg := isLipschitzNearOn_finset_sup' hI (h := fun i x ↦ -h i x)
    (fun i hi ↦ (hh i hi).neg)
  refine hneg.neg.congr_nhds Filter.univ_mem fun x _ ↦ ?_
  apply le_antisymm
  · rw [le_neg, Finset.sup'_le_iff]
    intro i hi
    rw [neg_le_neg_iff]
    exact Finset.inf'_le (fun j ↦ h j x) hi
  · rw [Finset.le_inf'_iff]
    intro i hi; exact neg_le.1 (Finset.le_sup' (fun j ↦ -h j x) hi)

/-- Pointwise binary maximum preserves `IsLipschitzNearOn`. -/
theorem IsLipschitzNearOn.sup (hg₁ : IsLipschitzNearOn Ω g₁ xBar)
    (hg₂ : IsLipschitzNearOn Ω g₂ xBar) :
    IsLipschitzNearOn Ω (fun x ↦ max (g₁ x) (g₂ x)) xBar := by
  have h2 := isLipschitzNearOn_finset_sup' (I := ({0, 1} : Finset (Fin 2))) (by simp)
    (h := fun i ↦ ![g₁, g₂] i) (fun i _ ↦ by fin_cases i <;> assumption)
  refine h2.congr_nhds Filter.univ_mem fun x _ ↦ ?_
  simp [Finset.sup'_insert, Finset.sup'_singleton]

/-- Pointwise binary minimum preserves `IsLipschitzNearOn`. -/
theorem IsLipschitzNearOn.inf (hg₁ : IsLipschitzNearOn Ω g₁ xBar)
    (hg₂ : IsLipschitzNearOn Ω g₂ xBar) :
    IsLipschitzNearOn Ω (fun x ↦ min (g₁ x) (g₂ x)) xBar := by
  have h2 := isLipschitzNearOn_finset_inf' (I := ({0, 1} : Finset (Fin 2))) (by simp)
    (h := fun i ↦ ![g₁, g₂] i) (fun i _ ↦ by fin_cases i <;> assumption)
  refine h2.congr_nhds Filter.univ_mem fun x _ ↦ ?_
  simp [Finset.inf'_insert, Finset.inf'_singleton]

end LipschitzOperations

/-! ### Single-Objective Distance Formulation -/

section DistanceFormulation

variable {n m : ℕ}

/-- Dominance zone $\mathcal{D}(r) = \{y \in \mathbb{R}^m : y \le_{\mathrm{dom}} r\}$ equipped with
the Euclidean $\ell_2$ metric on $\mathbb{R}^m$. -/
@[expose, nolint defsWithUnderscore]
def dominanceZone (r : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {y | ObjDominates (fun i ↦ y i) r}

theorem dominanceZone_def (r : Fin m → ℝ) :
    dominanceZone r = {y : EuclideanSpace ℝ (Fin m) | ObjDominates (fun i ↦ y i) r} := rfl

@[simp, grind =] theorem mem_dominanceZone_iff {r : Fin m → ℝ} {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ dominanceZone r ↔ ObjDominates (fun i ↦ y i) r := Iff.rfl

/-- Single-objective signed squared-distance scalarization $\bar{\varphi}_r : \mathbb{R}^m \to
\mathbb{R}$ equal to $-\mathrm{dist}^2(\partial \mathcal{D}(r), y)$ on $\mathcal{D}(r)$ and
$+\mathrm{dist}^2(\partial \mathcal{D}(r), y)$ outside $\mathcal{D}(r)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def distFormulationPhi (r y : Fin m → ℝ) : ℝ := by
  classical
  let yL : EuclideanSpace ℝ (Fin m) := (WithLp.equiv 2 (Fin m → ℝ)).symm y
  exact if yL ∈ dominanceZone r then
    -(Metric.infDist yL (frontier (dominanceZone r))) ^ 2
  else
    (Metric.infDist yL (frontier (dominanceZone r))) ^ 2

theorem distFormulationPhi_def (r y : Fin m → ℝ) :
    distFormulationPhi r y = (by
      classical
      let yL : EuclideanSpace ℝ (Fin m) := (WithLp.equiv 2 (Fin m → ℝ)).symm y
      exact if yL ∈ dominanceZone r then
        -(Metric.infDist yL (frontier (dominanceZone r))) ^ 2
      else
        (Metric.infDist yL (frontier (dominanceZone r))) ^ 2) := rfl

/-- Single-objective distance formulation objective $\bar{\psi}_r(x) = \bar{\varphi}_r(f(x))$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def distFormulationPsi (r : Fin m → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  distFormulationPhi r (f x)

theorem distFormulationPsi_def (r : Fin m → ℝ) (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) :
    distFormulationPsi r f = fun x ↦ distFormulationPhi r (f x) := rfl

@[simp, grind =] theorem distFormulationPsi_apply (r : Fin m → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    distFormulationPsi r f x = distFormulationPhi r (f x) := rfl

/-- When $m \ge 1$ (`[NeZero m]`), $\overline{\mathcal{D}(r)} = \{y \in \mathbb{R}^m :
\forall i,\, y_i \le r_i\}$. -/
theorem closure_dominanceZone [NeZero m] (r : Fin m → ℝ) :
    closure (dominanceZone r) = {y : EuclideanSpace ℝ (Fin m) | ∀ i, y i ≤ r i} := by
  have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin m) | ∀ i, y i ≤ r i} := by
    have heq : {y : EuclideanSpace ℝ (Fin m) | ∀ i, y i ≤ r i} =
        ⋂ i : Fin m, {y | y i ≤ r i} := by ext y; simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_le (PiLp.continuous_apply 2 _ i) continuous_const
  refine Subset.antisymm
    (closure_minimal (fun y hy ↦ (objDominates_iff.1 hy).1) hclosed) fun y hy ↦ ?_
  let ones : EuclideanSpace ℝ (Fin m) := (WithLp.equiv 2 (Fin m → ℝ)).symm fun _ ↦ 1
  let step : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let u : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ y - step k • ones
  have hstep : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine mem_closure_iff_seq_limit.2 ⟨u, fun k ↦ ?_, ?_⟩
  · rw [mem_dominanceZone_iff, objDominates_iff]
    have hk : 0 < step k := by dsimp [step]; positivity
    have hlt : ∀ i : Fin m, u k i < r i := fun i ↦ by
      change y i - step k * 1 < r i
      linarith [hy i]
    exact ⟨fun i ↦ (hlt i).le, ⟨0, NeZero.pos m⟩, hlt ⟨0, NeZero.pos m⟩⟩
  · simpa [u] using (tendsto_const_nhds (x := y)).sub (hstep.smul_const ones)

/-- When $m \ge 1$ (`[NeZero m]`), $\mathrm{int}\,\mathcal{D}(r) = \{y \in \mathbb{R}^m :
\forall i,\, y_i < r_i\}$. -/
theorem interior_dominanceZone [NeZero m] (r : Fin m → ℝ) :
    interior (dominanceZone r) = {y : EuclideanSpace ℝ (Fin m) | ∀ i, y i < r i} := by
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin m) | ∀ i, y i < r i} := by
    have heq : {y : EuclideanSpace ℝ (Fin m) | ∀ i, y i < r i} =
        ⋂ i : Fin m, {y | y i < r i} := by ext y; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt (PiLp.continuous_apply 2 _ i) continuous_const
  refine Subset.antisymm (fun y hy i ↦ ?_)
    (interior_maximal (fun y hy ↦ ObjStrictlyDominates.objDominates hy) hopen)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy)
  let z : EuclideanSpace ℝ (Fin m) := y + (ε / 2) • EuclideanSpace.single i (1 : ℝ)
  have hz_ball : z ∈ Metric.ball y ε := by
    have he : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin m))‖ = 1 :=
      EuclideanSpace.orthonormal_single.1 i
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [z, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (half_pos hε).le, he,
      mul_one]
    exact half_lt_self hε
  have hzi : z i ≤ r i := (objDominates_iff.1 (hball hz_ball)).1 i
  have hzv : z i = y i + ε / 2 := by simp [z]
  linarith [half_pos hε]

/-- When $m \ge 1$ (`[NeZero m]`), $\partial \mathcal{D}(r) = \{y \in \mathbb{R}^m :
(\forall i,\, y_i \le r_i) \wedge \exists i,\, y_i = r_i\}$. -/
theorem frontier_dominanceZone [NeZero m] (r : Fin m → ℝ) :
    frontier (dominanceZone r) =
      {y : EuclideanSpace ℝ (Fin m) | (∀ i, y i ≤ r i) ∧ ∃ i, y i = r i} := by
  rw [frontier, closure_dominanceZone, interior_dominanceZone]
  ext y; simp only [Set.mem_sdiff, Set.mem_ofPred_eq]; push Not
  exact and_congr_right fun hle ↦ exists_congr fun i ↦
    ⟨fun hge ↦ le_antisymm (hle i) hge, fun heq ↦ heq.ge⟩

/-- When $m \ge 1$ (`[NeZero m]`), $r \in \partial \mathcal{D}(r)$, so
$\partial \mathcal{D}(r)$ is nonempty. -/
theorem frontier_dominanceZone_nonempty [NeZero m] (r : Fin m → ℝ) :
    (frontier (dominanceZone r)).Nonempty :=
  ⟨(WithLp.equiv 2 (Fin m → ℝ)).symm r, by
    rw [frontier_dominanceZone]
    exact ⟨fun _ ↦ le_rfl, ⟨0, NeZero.pos m⟩, rfl⟩⟩

/-- Euclidean squared distance to $\partial \mathcal{D}(r)$ when $\exists i,\, r_i < y_i$. -/
theorem infDist_sq_frontier_dominanceZone_of_exists_lt [NeZero m] {r y : Fin m → ℝ}
    (h : ∃ i, r i < y i) :
    (Metric.infDist ((WithLp.equiv 2 (Fin m → ℝ)).symm y) (frontier (dominanceZone r))) ^ 2 =
      ∑ i : Fin m, (max 0 (y i - r i)) ^ 2 := by
  let yL : EuclideanSpace ℝ (Fin m) := (WithLp.equiv 2 (Fin m → ℝ)).symm y
  let z₀ : EuclideanSpace ℝ (Fin m) :=
    (WithLp.equiv 2 (Fin m → ℝ)).symm fun i ↦ min (y i) (r i)
  obtain ⟨i₀, hi₀⟩ := h
  have hz₀_mem : z₀ ∈ frontier (dominanceZone r) := by
    rw [frontier_dominanceZone]
    exact ⟨fun i ↦ min_le_right (y i) (r i), i₀, min_eq_right hi₀.le⟩
  have hz₀_sq : dist yL z₀ ^ 2 = ∑ i : Fin m, (max 0 (y i - r i)) ^ 2 := by
    rw [PiLp.dist_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.dist_eq, sq_abs]
    have hsub : yL i - z₀ i = max 0 (y i - r i) := by
      change y i - min (y i) (r i) = max 0 (y i - r i)
      rcases le_total (y i) (r i) with hle | hge
      · rw [min_eq_left hle, sub_self, max_eq_left (sub_nonpos.2 hle)]
      · rw [min_eq_right hge, max_eq_right (sub_nonneg.2 hge)]
    rw [hsub]
  have hsum_nn : 0 ≤ ∑ i : Fin m, (max 0 (y i - r i)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hinf_eq : Metric.infDist yL (frontier (dominanceZone r)) =
      Real.sqrt (∑ i : Fin m, (max 0 (y i - r i)) ^ 2) := by
    apply le_antisymm
    · exact (Metric.infDist_le_dist_of_mem hz₀_mem).trans_eq <| by
        rw [← hz₀_sq, Real.sqrt_sq dist_nonneg]
    · rw [Metric.le_infDist (frontier_dominanceZone_nonempty r)]
      intro z hz
      rw [frontier_dominanceZone] at hz
      rw [← Real.sqrt_sq dist_nonneg]
      refine Real.sqrt_le_sqrt ?_
      rw [PiLp.dist_sq_eq_of_L2]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Real.dist_eq, sq_abs]
      rcases le_or_gt (y i) (r i) with hle | hgt
      · rw [max_eq_left (sub_nonpos.2 hle), zero_pow two_ne_zero]
        exact sq_nonneg _
      · rw [max_eq_right (sub_nonneg.2 hgt.le)]
        have h1 : 0 ≤ y i - r i := sub_nonneg.2 hgt.le
        have h2 : y i - r i ≤ yL i - z i := by
          change y i - r i ≤ y i - z i; linarith [hz.1 i]
        nlinarith
  rw [hinf_eq, Real.sq_sqrt hsum_nn]

/-- Euclidean squared distance to $\partial \mathcal{D}(r)$ when $\forall i,\, y_i \le r_i$. -/
theorem infDist_sq_frontier_dominanceZone_of_forall_le [NeZero m] {r y : Fin m → ℝ}
    (h : ∀ i, y i ≤ r i) :
    (Metric.infDist ((WithLp.equiv 2 (Fin m → ℝ)).symm y) (frontier (dominanceZone r))) ^ 2 =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (r i - y i) ^ 2) := by
  classical
  let yL : EuclideanSpace ℝ (Fin m) := (WithLp.equiv 2 (Fin m → ℝ)).symm y
  obtain ⟨i₀, -, hi₀_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : Fin m ↦ (r i - y i) ^ 2)
  let z₀ : EuclideanSpace ℝ (Fin m) :=
    (WithLp.equiv 2 (Fin m → ℝ)).symm (Function.update y i₀ (r i₀))
  have hz₀_mem : z₀ ∈ frontier (dominanceZone r) := by
    rw [frontier_dominanceZone]
    refine ⟨fun i ↦ ?_, i₀, by change Function.update y i₀ (r i₀) i₀ = r i₀; simp⟩
    change Function.update y i₀ (r i₀) i ≤ r i
    by_cases hi : i = i₀
    · subst hi; simp
    · simp [hi, h i]
  have hz₀_sq : dist yL z₀ ^ 2 = (r i₀ - y i₀) ^ 2 := by
    rw [PiLp.dist_sq_eq_of_L2]
    have hterm : ∀ i : Fin m, dist (yL i) (z₀ i) ^ 2 =
        if i = i₀ then (r i₀ - y i₀) ^ 2 else 0 := fun i ↦ by
      rw [Real.dist_eq, sq_abs]
      change (y i - Function.update y i₀ (r i₀) i) ^ 2 = _
      by_cases hi : i = i₀
      · subst hi; simp; ring
      · simp [hi]
    simp [hterm]
  have hinf_nn : 0 ≤ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (r i - y i) ^ 2) := by
    rw [hi₀_eq]; exact sq_nonneg _
  have hinf_eq : Metric.infDist yL (frontier (dominanceZone r)) =
      Real.sqrt (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (r i - y i) ^ 2)) := by
    apply le_antisymm
    · exact (Metric.infDist_le_dist_of_mem hz₀_mem).trans_eq <| by
        rw [hi₀_eq, ← hz₀_sq, Real.sqrt_sq dist_nonneg]
    · rw [Metric.le_infDist (frontier_dominanceZone_nonempty r)]
      intro z hz
      rw [frontier_dominanceZone] at hz
      obtain ⟨j, hj⟩ := hz.2
      rw [← Real.sqrt_sq dist_nonneg]
      refine Real.sqrt_le_sqrt ?_
      rw [PiLp.dist_sq_eq_of_L2]
      calc Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (r i - y i) ^ 2)
          ≤ (r j - y j) ^ 2 := Finset.inf'_le _ (Finset.mem_univ j)
        _ = dist (yL j) (z j) ^ 2 := by
          rw [Real.dist_eq, sq_abs]; change (r j - y j) ^ 2 = (y j - z j) ^ 2
          rw [hj]; ring
        _ ≤ ∑ i : Fin m, dist (yL i) (z i) ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin m ↦ dist (yL i) (z i) ^ 2)
            (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
  rw [hinf_eq, Real.sq_sqrt hinf_nn]

/-- Exact coordinate closed form for `distFormulationPhi` across all of $\mathbb{R}^m$ when
$m \ge 1$ (`[NeZero m]`):
$\bar{\varphi}_r(y) = \sum_i \max(0, y_i - r_i)^2 - \min_i \max(0, r_i - y_i)^2$. -/
theorem distFormulationPhi_eq_closedForm [NeZero m] (r y : Fin m → ℝ) :
    distFormulationPhi r y =
      (∑ i : Fin m, (max 0 (y i - r i)) ^ 2) -
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (max 0 (r i - y i)) ^ 2) := by
  classical
  let yL : EuclideanSpace ℝ (Fin m) := (WithLp.equiv 2 (Fin m → ℝ)).symm y
  rw [distFormulationPhi_def]
  change (if yL ∈ dominanceZone r then -(Metric.infDist yL (frontier (dominanceZone r))) ^ 2
    else (Metric.infDist yL (frontier (dominanceZone r))) ^ 2) = _
  by_cases hall : ∀ i, y i ≤ r i
  · have hpos_zero : ∑ i : Fin m, (max 0 (y i - r i)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [max_eq_left (sub_nonpos.2 (hall i)), zero_pow two_ne_zero]
    have hinf_max : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (max 0 (r i - y i)) ^ 2) =
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (r i - y i) ^ 2) := by
      refine Finset.inf'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
      rw [max_eq_right (sub_nonneg.2 (hall i))]
    rw [hpos_zero, hinf_max, zero_sub]
    split_ifs with hdom
    · rw [infDist_sq_frontier_dominanceZone_of_forall_le hall]
    · have heq : y = r := by
        ext i; refine le_antisymm (hall i) ?_
        by_contra hlt; push Not at hlt
        exact hdom (mem_dominanceZone_iff.2 ⟨hall, i, hlt⟩)
      subst heq
      rw [infDist_sq_frontier_dominanceZone_of_forall_le hall]
      have h0 : Finset.univ.inf' Finset.univ_nonempty (fun i : Fin m ↦ (y i - y i) ^ 2) = 0 := by
        apply le_antisymm
        · have hle0 := Finset.inf'_le (fun i : Fin m ↦ (y i - y i) ^ 2)
            (Finset.mem_univ ⟨0, NeZero.pos m⟩)
          simpa only [sub_self, zero_pow two_ne_zero] using hle0
        · rw [Finset.le_inf'_iff]; intro i _; simp
      rw [h0, neg_zero]
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hnot_dom : yL ∉ dominanceZone r := fun hdom ↦
      not_le_of_gt hi₀ ((objDominates_iff.1 hdom).1 i₀)
    have hinf_zero : Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ (max 0 (r i - y i)) ^ 2) = 0 := by
      apply le_antisymm
      · calc Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (max 0 (r i - y i)) ^ 2)
            ≤ (max 0 (r i₀ - y i₀)) ^ 2 := Finset.inf'_le _ (Finset.mem_univ i₀)
          _ = 0 := by rw [max_eq_left (sub_nonpos.2 hi₀.le), zero_pow two_ne_zero]
      · rw [Finset.le_inf'_iff]; intro i _; exact sq_nonneg _
    rw [ite_eq_right hnot_dom, infDist_sq_frontier_dominanceZone_of_exists_lt ⟨i₀, hi₀⟩,
      hinf_zero, sub_zero]

/-- For $m \ge 1$ (`[NeZero m]`), the distance formulation $\bar{\psi}_r(x) =
\bar{\varphi}_r(f(x))$ is a single-objective formulation at $\{r\}$. -/
theorem isSingleObjectiveFormulation_distFormulation [NeZero m]
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (r : Fin m → ℝ) :
    IsSingleObjectiveFormulation Ω f {r} (distFormulationPhi r) := by
  refine ⟨isReferenceSet_singleton r, fun xTilde _ hLip ↦ ?_,
    fun xTilde hxTilde hLip hDom d hd hDesc ↦ ?_⟩
  · have hclosed : (fun x ↦ distFormulationPhi r (f x)) =
        fun x ↦ (∑ i : Fin m, (max 0 (f x i - r i)) ^ 2) -
          Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (max 0 (r i - f x i)) ^ 2) := by
      ext x; exact distFormulationPhi_eq_closedForm r (f x)
    rw [hclosed]
    have hA : IsLipschitzNearOn Ω
        (fun x ↦ ∑ i : Fin m, (max 0 (f x i - r i)) ^ 2) xTilde :=
      IsLipschitzNearOn.finset_sum Finset.univ fun i _ ↦
        (IsLipschitzNearOn.const 0 |>.sup ((isVecLipschitzNearOn_iff.1 hLip i).sub
          (IsLipschitzNearOn.const (r i)))).sq
    have hB : IsLipschitzNearOn Ω (fun x ↦ Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ (max 0 (r i - f x i)) ^ 2)) xTilde :=
      isLipschitzNearOn_finset_inf' Finset.univ_nonempty fun i _ ↦
        (IsLipschitzNearOn.const 0 |>.sup ((IsLipschitzNearOn.const (r i)).sub
          (isVecLipschitzNearOn_iff.1 hLip i))).sq
    exact hA.sub hB
  · obtain ⟨r', hr', hlt_r⟩ := hDom
    have hr'_eq : r' = r := Finset.mem_singleton.1 hr'
    subst r'
    by_cases hH : (hypertangentCone Ω xTilde).Nonempty
    · have hv_cl : d ∈ closure (hypertangentCone Ω xTilde) := by
        rwa [closure_hypertangentCone_eq_clarkeTangentCone hH]
      have hψ_lip : IsLipschitzNearOn Ω (fun x ↦ distFormulationPhi r (f x)) xTilde := by
        have hclosed : (fun x ↦ distFormulationPhi r (f x)) =
            fun x ↦ (∑ i : Fin m, (max 0 (f x i - r i)) ^ 2) -
              Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (max 0 (r i - f x i)) ^ 2) := by
          ext x; exact distFormulationPhi_eq_closedForm r (f x)
        rw [hclosed]
        exact (IsLipschitzNearOn.finset_sum Finset.univ fun i _ ↦
          (IsLipschitzNearOn.const 0 |>.sup ((isVecLipschitzNearOn_iff.1 hLip i).sub
            (IsLipschitzNearOn.const (r i)))).sq).sub
          (isLipschitzNearOn_finset_inf' Finset.univ_nonempty fun i _ ↦
            (IsLipschitzNearOn.const 0 |>.sup ((IsLipschitzNearOn.const (r i)).sub
              (isVecLipschitzNearOn_iff.1 hLip i))).sq)
      let c : ℝ := -(Finset.univ.sup' Finset.univ_nonempty
        fun i ↦ clarkeJahnDirDeriv Ω (fun x ↦ f x i) xTilde d) / 2
      have hsup_neg : Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ clarkeJahnDirDeriv Ω (fun x ↦ f x i) xTilde d) < 0 :=
        (Finset.sup'_lt_iff Finset.univ_nonempty).2 fun i _ ↦ hDesc i
      have hc_pos : 0 < c := by dsimp [c]; linarith
      let δ : ℝ := (Finset.univ.inf' Finset.univ_nonempty fun i ↦ r i - f xTilde i) / 2
      have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty fun i ↦ r i - f xTilde i :=
        (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ sub_pos.2 (hlt_r i)
      have hδ_pos : 0 < δ := half_pos hinf_pos
      choose K hK U hU hlip_i using
        fun i ↦ isLipschitzNearOn_iff.1 (isVecLipschitzNearOn_iff.1 hLip i)
      let Kmax : ℝ := Finset.univ.sup' Finset.univ_nonempty K
      have hKmax_nn : 0 ≤ Kmax := (hK ⟨0, NeZero.pos m⟩).trans
        (Finset.le_sup' K (Finset.mem_univ _))
      have hKmax_pos : 0 < Kmax + 1 := by linarith
      let U₀ : Set (EuclideanSpace ℝ (Fin n)) :=
        (⋂ i : Fin m, U i) ∩ Metric.ball xTilde (δ / (Kmax + 1))
      have hU₀ : U₀ ∈ 𝓝 xTilde := Filter.inter_mem
        (Filter.iInter_mem.2 fun i ↦ hU i)
        (Metric.ball_mem_nhds xTilde (div_pos hδ_pos hKmax_pos))
      have hgap : ∀ z ∈ U₀ ∩ Ω, ∀ i : Fin m, δ < r i - f z i := fun z hz i ↦ by
        have hzi : z ∈ U i ∩ Ω := ⟨Set.mem_iInter.1 hz.1.1 i, hz.2⟩
        have hxTi : xTilde ∈ U i ∩ Ω := ⟨mem_of_mem_nhds (hU i), hxTilde⟩
        have hdist : ‖z - xTilde‖ < δ / (Kmax + 1) := by
          simpa [Metric.mem_ball, dist_eq_norm] using hz.1.2
        have habs : |f z i - f xTilde i| < δ := by
          calc |f z i - f xTilde i| ≤ K i * ‖z - xTilde‖ := hlip_i i z hzi xTilde hxTi
            _ ≤ Kmax * ‖z - xTilde‖ := mul_le_mul_of_nonneg_right
                (Finset.le_sup' K (Finset.mem_univ i)) (norm_nonneg _)
            _ ≤ (Kmax + 1) * ‖z - xTilde‖ :=
                mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            _ < (Kmax + 1) * (δ / (Kmax + 1)) := mul_lt_mul_of_pos_left hdist hKmax_pos
            _ = δ := mul_div_cancel₀ δ hKmax_pos.ne'
        have h2δ : 2 * δ ≤ r i - f xTilde i := by
          dsimp [δ]
          have hle := Finset.inf'_le (fun j ↦ r j - f xTilde j) (Finset.mem_univ i)
          linarith
        linarith [(abs_lt.1 habs).2]
      have hψ_loc : ∀ z ∈ U₀ ∩ Ω, distFormulationPhi r (f z) =
          -Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (r i - f z i) ^ 2) := fun z hz ↦ by
        rw [distFormulationPhi_eq_closedForm]
        have hlt_z : ∀ i, f z i < r i := fun i ↦ by linarith [hgap z hz i, hδ_pos]
        have hsum0 : ∑ i : Fin m, (max 0 (f z i - r i)) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rw [max_eq_left (sub_nonpos.2 (hlt_z i).le), zero_pow two_ne_zero]
        have hinf_eq : Finset.univ.inf' Finset.univ_nonempty
            (fun i ↦ (max 0 (r i - f z i)) ^ 2) =
            Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (r i - f z i) ^ 2) :=
          Finset.inf'_congr Finset.univ_nonempty rfl fun i _ ↦ by
            rw [max_eq_right (sub_nonneg.2 (hlt_z i).le)]
        rw [hsum0, hinf_eq, zero_sub]
      have : (𝓝[hypertangentCone Ω xTilde] d).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hv_cl
      have hev_v : ∀ᶠ v in 𝓝[hypertangentCone Ω xTilde] d,
          (clarkeJahnQuotient Ω (fun x ↦ distFormulationPhi r (f x)) xTilde v).toReal ≤
            -(2 * δ * c) := by
        have htend_all : ∀ i : Fin m, ∀ᶠ v in 𝓝[hypertangentCone Ω xTilde] d,
            (clarkeJahnQuotient Ω (fun x ↦ f x i) xTilde v).toReal < -c := fun i ↦ by
          have hlt_c : clarkeJahnDirDeriv Ω (fun x ↦ f x i) xTilde d < -c := by
            dsimp [c]
            have hle := Finset.le_sup'
              (fun j ↦ clarkeJahnDirDeriv Ω (fun x ↦ f x j) xTilde d) (Finset.mem_univ i)
            linarith
          exact (exists_tendsto_clarkeJahnQuotient_of_mem_closure
            (isVecLipschitzNearOn_iff.1 hLip i) hv_cl).eventually (gt_mem_nhds hlt_c)
        filter_upwards [self_mem_nhdsWithin, Filter.eventually_all.2 htend_all] with v hv hv_lt
        have hne_p := clarkeJahnFilter_eq_of_mem_hypertangentCone hv ▸
          clarkeJahnFilter_neBot_of_mem_hypertangentCone hv
        have hev_p_i : ∀ i : Fin m,
            ∀ᶠ p : EuclideanSpace ℝ (Fin n) × ℝ in 𝓝[Ω] xTilde ×ˢ 𝓝[>] (0 : ℝ),
              (f (p.1 + p.2 • v) i - f p.1 i) / p.2 < -c := fun i ↦ by
          have hq_lt : clarkeJahnQuotient Ω (fun x ↦ f x i) xTilde v < ((-c : ℝ) : EReal) := by
            rw [← coe_toReal_clarkeJahnQuotient (isVecLipschitzNearOn_iff.1 hLip i) hv,
              EReal.coe_lt_coe_iff]
            exact hv_lt i
          rw [clarkeJahnQuotient_def, clarkeJahnFilter_eq_of_mem_hypertangentCone hv] at hq_lt
          exact (eventually_lt_of_limsup_lt hq_lt).mono fun _ hp ↦ EReal.coe_lt_coe_iff.1 hp
        have hq_le : clarkeJahnQuotient Ω (fun x ↦ distFormulationPhi r (f x)) xTilde v ≤
            ((-(2 * δ * c) : ℝ) : EReal) := by
          rw [clarkeJahnQuotient_def, clarkeJahnFilter_eq_of_mem_hypertangentCone hv]
          refine @ereal_limsup_le_of_eventually_le _ _ hne_p _ _ ?_
          filter_upwards [eventually_clarkeJahn_mem_inter hU₀ hv,
            Filter.eventually_all.2 hev_p_i] with p ⟨hp₁, hp₂, ht0⟩ hp_dec
          rw [EReal.coe_le_coe_iff, hψ_loc p.1 hp₁, hψ_loc (p.1 + p.2 • v) hp₂, div_le_iff₀ ht0]
          have hinf_step : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (r i - f p.1 i) ^ 2) +
              (2 * δ * c) * p.2 ≤ Finset.univ.inf' Finset.univ_nonempty
                (fun i ↦ (r i - f (p.1 + p.2 • v) i) ^ 2) := by
            rw [Finset.le_inf'_iff]
            intro i _
            have hdec_i : c * p.2 < f p.1 i - f (p.1 + p.2 • v) i := by
              have := (div_lt_iff₀ ht0).1 (hp_dec i); linarith
            have hg₁ := hgap p.1 hp₁ i
            have hg₂ := hgap (p.1 + p.2 • v) hp₂ i
            have hsq : (r i - f (p.1 + p.2 • v) i) ^ 2 - (r i - f p.1 i) ^ 2 =
                ((r i - f (p.1 + p.2 • v) i) + (r i - f p.1 i)) *
                  (f p.1 i - f (p.1 + p.2 • v) i) := by ring
            have hprod : (2 * δ) * (c * p.2) ≤
                ((r i - f (p.1 + p.2 • v) i) + (r i - f p.1 i)) *
                  (f p.1 i - f (p.1 + p.2 • v) i) :=
              mul_le_mul (by linarith) hdec_i.le (by positivity) (by linarith)
            have hle_inf := Finset.inf'_le (fun j ↦ (r j - f p.1 j) ^ 2) (Finset.mem_univ i)
            linarith
          linarith
        exact EReal.coe_le_coe_iff.1
          ((coe_toReal_clarkeJahnQuotient hψ_lip hv).symm ▸ hq_le)
      have hlim_le : clarkeJahnDirDeriv Ω (fun x ↦ distFormulationPhi r (f x)) xTilde d ≤
          -(2 * δ * c) :=
        le_of_tendsto (exists_tendsto_clarkeJahnQuotient_of_mem_closure hψ_lip hv_cl) hev_v
      linarith [mul_pos (mul_pos (zero_lt_two' ℝ) hδ_pos) hc_pos]
    · rw [Set.not_nonempty_iff_eq_empty] at hH
      rw [clarkeJahnDirDeriv_eq_of_hypertangent_empty _ (fun x ↦ f x ⟨0, NeZero.pos m⟩) hH]
      exact hDesc ⟨0, NeZero.pos m⟩

end DistanceFormulation

/-! ### Dominance-Move Scalarization Definitions -/

section DominanceMoveDefs

variable {n m : ℕ} (Y : Finset (Fin m → ℝ)) (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)

/-- First auxiliary dominance-move quantity
$\varphi^{\mathrm{Do},1}_Y(y) = \min_{r \in Y} \sum_{i=1}^m \max\{0, r_i - y_i\}$ (with value $0$
when $Y = \emptyset$). -/
@[expose, nolint defsWithUnderscore]
noncomputable def domMovePhi1 (y : Fin m → ℝ) : ℝ :=
  if hY : Y.Nonempty then Y.inf' hY (fun r ↦ ∑ i : Fin m, max 0 (r i - y i)) else 0

theorem domMovePhi1_def (y : Fin m → ℝ) :
    domMovePhi1 Y y =
      if hY : Y.Nonempty then Y.inf' hY (fun r ↦ ∑ i : Fin m, max 0 (r i - y i)) else 0 := rfl

/-- Second auxiliary dominance-move quantity
$\varphi^{\mathrm{Do},2}_Y(y) = \min_{r \in Y} \sum_{i=1}^m \max\{0, y_i - r_i\}$ (with value $0$
when $Y = \emptyset$). -/
@[expose, nolint defsWithUnderscore]
noncomputable def domMovePhi2 (y : Fin m → ℝ) : ℝ :=
  if hY : Y.Nonempty then Y.inf' hY (fun r ↦ ∑ i : Fin m, max 0 (y i - r i)) else 0

theorem domMovePhi2_def (y : Fin m → ℝ) :
    domMovePhi2 Y y =
      if hY : Y.Nonempty then Y.inf' hY (fun r ↦ ∑ i : Fin m, max 0 (y i - r i)) else 0 := rfl

/-- Dominance-move scalarization $\varphi^{\mathrm{Do}}_Y : \mathbb{R}^m \to \mathbb{R}$ equal to
$-\varphi^{\mathrm{Do},1}_Y(y)$ when no $r \in Y$ dominates $y$, and $\varphi^{\mathrm{Do},2}_Y(y)$
otherwise. -/
@[expose, nolint defsWithUnderscore]
noncomputable def domMovePhi (y : Fin m → ℝ) : ℝ :=
  @ite _ (∃ r ∈ Y, ObjDominates r y) (Classical.propDecidable _)
    (domMovePhi2 Y y) (-domMovePhi1 Y y)

theorem domMovePhi_def (y : Fin m → ℝ) :
    domMovePhi Y y =
      @ite _ (∃ r ∈ Y, ObjDominates r y) (Classical.propDecidable _)
        (domMovePhi2 Y y) (-domMovePhi1 Y y) := rfl

/-- Composite first dominance-move auxiliary function $\psi^{\mathrm{Do},1}_Y(x) =
\varphi^{\mathrm{Do},1}_Y(f(x))$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def domMovePsi1 (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  domMovePhi1 Y (f x)

theorem domMovePsi1_def : domMovePsi1 Y f = fun x ↦ domMovePhi1 Y (f x) := rfl

@[simp, grind =] theorem domMovePsi1_apply (x : EuclideanSpace ℝ (Fin n)) :
    domMovePsi1 Y f x = domMovePhi1 Y (f x) := rfl

/-- Composite second dominance-move auxiliary function $\psi^{\mathrm{Do},2}_Y(x) =
\varphi^{\mathrm{Do},2}_Y(f(x))$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def domMovePsi2 (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  domMovePhi2 Y (f x)

theorem domMovePsi2_def : domMovePsi2 Y f = fun x ↦ domMovePhi2 Y (f x) := rfl

@[simp, grind =] theorem domMovePsi2_apply (x : EuclideanSpace ℝ (Fin n)) :
    domMovePsi2 Y f x = domMovePhi2 Y (f x) := rfl

/-- Dominance-move single-objective formulation function $\psi^{\mathrm{Do}}_Y(x) =
\varphi^{\mathrm{Do}}_Y(f(x))$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def domMovePsi (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  domMovePhi Y (f x)

theorem domMovePsi_def : domMovePsi Y f = fun x ↦ domMovePhi Y (f x) := rfl

@[simp, grind =] theorem domMovePsi_apply (x : EuclideanSpace ℝ (Fin n)) :
    domMovePsi Y f x = domMovePhi Y (f x) := rfl

end DominanceMoveDefs

section DominanceMoveBasicLemmas

variable {m : ℕ} {Y : Finset (Fin m → ℝ)}

@[simp] theorem domMovePhi1_of_nonempty (hY : Y.Nonempty) (y : Fin m → ℝ) :
    domMovePhi1 Y y = Y.inf' hY (fun r ↦ ∑ i : Fin m, max 0 (r i - y i)) :=
  dite_eq_left hY

@[simp] theorem domMovePhi2_of_nonempty (hY : Y.Nonempty) (y : Fin m → ℝ) :
    domMovePhi2 Y y = Y.inf' hY (fun r ↦ ∑ i : Fin m, max 0 (y i - r i)) :=
  dite_eq_left hY

/-- Nonnegativity of `domMovePhi1`. -/
theorem domMovePhi1_nonneg (Y : Finset (Fin m → ℝ)) (y : Fin m → ℝ) : 0 ≤ domMovePhi1 Y y := by
  rw [domMovePhi1_def]
  split_ifs with hY
  · rw [Finset.le_inf'_iff]
    exact fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
  · exact le_rfl

/-- Nonnegativity of `domMovePhi2`. -/
theorem domMovePhi2_nonneg (Y : Finset (Fin m → ℝ)) (y : Fin m → ℝ) : 0 ≤ domMovePhi2 Y y := by
  rw [domMovePhi2_def]
  split_ifs with hY
  · rw [Finset.le_inf'_iff]
    exact fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
  · exact le_rfl

/-- Evaluation of `domMovePhi` when some $r \in Y$ dominates $y$. -/
theorem domMovePhi_of_dominated {y : Fin m → ℝ} (h : ∃ r ∈ Y, ObjDominates r y) :
    domMovePhi Y y = domMovePhi2 Y y :=
  ite_eq_left (h := Classical.propDecidable _) h

/-- Evaluation of `domMovePhi` when no $r \in Y$ dominates $y$. -/
theorem domMovePhi_of_not_dominated {y : Fin m → ℝ} (h : ¬ ∃ r ∈ Y, ObjDominates r y) :
    domMovePhi Y y = -domMovePhi1 Y y :=
  ite_eq_right (h := Classical.propDecidable _) h

/-- At any reference point $r \in Y$ of a reference set $Y$, `domMovePhi Y r = 0`. -/
theorem domMovePhi_eq_zero_of_mem (hY : IsReferenceSet Y) {r : Fin m → ℝ} (hr : r ∈ Y) :
    domMovePhi Y r = 0 := by
  have hndom : ¬ ∃ r' ∈ Y, ObjDominates r' r := fun ⟨r', hr', hdom⟩ ↦
    hY.not_objDominates hr' hr hdom
  rw [domMovePhi_of_not_dominated hndom, domMovePhi1_of_nonempty hY.nonempty]
  suffices Y.inf' hY.nonempty (fun r' ↦ ∑ i : Fin m, max 0 (r' i - r i)) = 0 by rw [this, neg_zero]
  apply le_antisymm
  · have hle0 := Finset.inf'_le (fun r' ↦ ∑ i : Fin m, max 0 (r' i - r i)) hr
    simpa only [sub_self, max_self, Finset.sum_const_zero] using hle0
  · rw [Finset.le_inf'_iff]
    exact fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _

end DominanceMoveBasicLemmas

end Papers.arxiv_2504_02986
