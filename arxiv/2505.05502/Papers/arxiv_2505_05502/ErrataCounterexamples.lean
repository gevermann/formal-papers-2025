module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panagiotis Rousseas, Haejoon Lee, Dimos V.
   Dimarogonas, Dimitra Panagou, "Feasibility Analysis and Constraint Selection in
   Optimization-Based Controllers", arXiv:2505.05502v2, https://arxiv.org/abs/2505.05502v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05502.Defs
public import Papers.arxiv_2505_05502.FeasibilityLP
public import Papers.arxiv_2505_05502.SimplicialCone

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Machine-Checked Counterexamples for Source Discrepancies (`arXiv:2505.05502v2`)

Formalizes explicit counterexamples demonstrating each mathematical discrepancy identified in
Section 3.1 of Panagiotis Rousseas, Haejoon Lee, Dimos V. Dimarogonas, and Dimitra Panagou,
*Feasibility Analysis and Constraint Selection in Optimization-Based Controllers*,
`arXiv:2505.05502v2`, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2505.05502».prop4_empty_interior_of_not_full_col_rank`: counterexample showing
  that without full column rank of $N_A$, $\mathcal{N}_C$ can have empty interior.
- `Papers.«arxiv-2505.05502».prop4_not_salient_of_full_col_rank`: counterexample showing that
  even when $N_A$ is a full-column-rank nullspace basis of $A$, $\mathcal{N}_C$ can fail to be
  salient (pointed) when $\mathcal{N} = \{0\}$.
- `Papers.«arxiv-2505.05502».prop4_interior_wall_counterexample`: counterexample on a 4-ray
  square pyramid cone showing that triangulation cells $C_{I^\ell}$ can have facets inside
  $\mathrm{interior}(\mathcal{N}_C)$ with
  $\mathrm{dist}(B_A, \partial C_{I^\ell}) <
  \mathrm{dist}(B_A, \partial \mathcal{N}_C)$.
- `Papers.«arxiv-2505.05502».prop4_no_minimal_simplicial_rep_counterexample`: counterexample on
  the same 4-ray square pyramid cone showing that **no** 3-ray simplicial subcone yields a
  minimal simplicial representation for
  $B_A = (1/100, 1/50, 1) \in \mathrm{interior}(\mathcal{N}_C)$.
- `Papers.«arxiv-2505.05502».thm2_hatNu_upper_bound_counterexample`: counterexample showing that
  $\widehat{\nu} = \nu^\star - \nu_{\min}\mathbf{1}_k$ in the proof of Theorem 2 violates the
  claimed bound $\|G_I(\nu^\star - \widehat{\nu})\|_2 \le M_I \nu_{\min}$.
- `Papers.arxiv_2505_05502.reducedB_neg_sign_typo_counterexample`: counterexample showing that
  the prose sign typo $B_A = -N_A^\top B$ before Eq. (11) reverses feasibility of Eq. (11).
-/

public section

namespace Papers.arxiv_2505_05502

open scoped Matrix RealInnerProductSpace

section ErrataCounterexamples

/-- **Prop. 4 (`\label{prop:min-simplicial}`) erratum (lack of full column rank)**: for
$c = 1, k = 2$ and $N_A = [1, 0]$, $\mathcal{N}_C$ is a ray in $\mathbb{R}^2$ and has empty
interior (not full-dimensional). -/
theorem prop4_empty_interior_of_not_full_col_rank :
    let N_A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    interior (polarConeN N_A) = ∅ := by
  intro N_A
  have hsub : polarConeN N_A ⊆ {nu : Fin 2 → ℝ | nu 1 = 0} := by
    intro nu hnu
    rw [mem_polarConeN_iff] at hnu
    have hpos : (fun j : Fin 2 ↦ if j = 0 then (0 : ℝ) else 1) ∈ lpNullSet N_A := by
      rw [mem_lpNullSet_iff]
      intro i
      fin_cases i
      simp [N_A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hneg : (fun j : Fin 2 ↦ if j = 0 then (0 : ℝ) else -1) ∈ lpNullSet N_A := by
      rw [mem_lpNullSet_iff]
      intro i
      fin_cases i
      simp [N_A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hp := hnu _ hpos
    have hn := hnu _ hneg
    simp only [dotProduct, Fin.sum_univ_two] at hp hn
    norm_num at hp hn
    exact le_antisymm hp (by linarith)
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hx) hsub)
  let y : Fin 2 → ℝ := Function.update x 1 (x 1 + ε / 2)
  have hy_ball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    fin_cases i
    · simpa [y] using hε
    · change dist (y 1) (x 1) < ε
      simp only [y, Function.update_self, Real.dist_eq, add_sub_cancel_left]
      rw [abs_of_pos (half_pos hε)]
      linarith
  have hy_eq : y 1 = 0 := hball hy_ball
  have hx_eq : x 1 = 0 := hsub (interior_subset hx)
  simp only [y, Function.update_self, hx_eq, zero_add] at hy_eq
  linarith

/-- **Prop. 4 (`\label{prop:min-simplicial}`) erratum (pointedness fails even with full column
rank)**: for $A = [1, 1]$ and its genuine nullspace basis $N_A = [1; -1]$
(`Function.Injective N_A.mulVec` holds), $\mathcal{N} = \{0\}$ and $\mathcal{N}_C = \mathbb{R}$,
which is not salient (pointed). -/
theorem prop4_not_salient_of_full_col_rank :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let N_A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
    IsNullspaceBasis A N_A ∧
      Function.Injective N_A.mulVec ∧
      polarConeN N_A = Set.univ ∧
      ¬ (polarConeNPointedCone N_A : ConvexCone ℝ (Fin 1 → ℝ)).Salient := by
  intro A N_A
  have hinj : Function.Injective N_A.mulVec := fun mu₁ mu₂ h ↦ by
    ext i
    fin_cases i
    have h0 := congrFun h 0
    simp only [N_A, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      ↓reduceIte, one_mul] at h0
    exact h0
  have hnull : IsNullspaceBasis A N_A := by
    rw [isNullspaceBasis_iff]
    refine ⟨?_, hinj⟩
    ext lam
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨mu, rfl⟩
      ext i
      fin_cases i
      simp [A, N_A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · intro hlam
      have h0 := congrFun hlam 0
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A,
        Matrix.of_apply, one_mul, Pi.zero_apply] at h0
      refine ⟨fun _ ↦ lam 0, ?_⟩
      ext i
      fin_cases i
      · simp [N_A, Matrix.mulVec, dotProduct]
      · simp [N_A, Matrix.mulVec, dotProduct]
        linarith
  have hcone_univ : polarConeN N_A = Set.univ := by
    ext nu
    simp only [mem_polarConeN_iff, mem_lpNullSet_iff, Set.mem_univ, iff_true]
    intro mu hmu
    have h0 := hmu 0
    have h1 := hmu 1
    simp [N_A, Matrix.mulVec, dotProduct] at h0 h1
    have hmu0 : mu 0 = 0 := by linarith
    simp [dotProduct, hmu0]
  have hnot_sal : ¬ (polarConeNPointedCone N_A : ConvexCone ℝ (Fin 1 → ℝ)).Salient := by
    intro hsal
    have h1 :
        (fun _ : Fin 1 ↦ (1 : ℝ)) ∈
          (polarConeNPointedCone N_A : ConvexCone ℝ (Fin 1 → ℝ)) := by
      change (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ polarConeNPointedCone N_A
      rw [mem_polarConeNPointedCone_iff, hcone_univ]
      trivial
    have hm1 :
        -(fun _ : Fin 1 ↦ (1 : ℝ)) ∈
          (polarConeNPointedCone N_A : ConvexCone ℝ (Fin 1 → ℝ)) := by
      change -(fun _ : Fin 1 ↦ (1 : ℝ)) ∈ polarConeNPointedCone N_A
      rw [mem_polarConeNPointedCone_iff, hcone_univ]
      trivial
    have hne : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := fun hz ↦ by
      have h := congrFun hz 0
      norm_num at h
    exact hsal (fun _ ↦ 1) h1 hne hm1
  exact ⟨hnull, hinj, hcone_univ, hnot_sal⟩

private noncomputable def pyramidA : Matrix (Fin 1) (Fin 4) ℝ :=
  Matrix.of fun _ j ↦ if (j : ℕ) % 2 = 0 then 1 else -1

private noncomputable def pyramidNA : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if (j : ℕ) = 2 then -1
    else if (i : ℕ) = (j : ℕ) then -1
    else if (i : ℕ) = (j : ℕ) + 2 then 1
    else 0

private lemma pyramid_isNullspaceBasis : IsNullspaceBasis pyramidA pyramidNA := by
  rw [isNullspaceBasis_iff]
  constructor
  · ext lam
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨mu, rfl⟩
      ext i
      fin_cases i
      simp [pyramidA, pyramidNA, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
      ring
    · intro hlam
      have h0 := congrFun hlam 0
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, pyramidA,
        Matrix.of_apply, Pi.zero_apply] at h0
      norm_num at h0
      refine ⟨fun j : Fin 3 ↦
        if j = 0 then (lam 2 - lam 0) / 2
        else if j = 1 then (lam 3 - lam 1) / 2
        else -(lam 0 + lam 2) / 2, ?_⟩
      ext i
      fin_cases i <;>
        · simp [pyramidNA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          linarith
  · intro mu₁ mu₂ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [pyramidNA, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply] at h0 h1 h2
    norm_num at h0 h1 h2
    ext j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

private lemma mem_pyramid_polarConeN_iff (z : Fin 3 → ℝ) :
    z ∈ polarConeN pyramidNA ↔ |z 0| + |z 1| ≤ z 2 := by
  rw [← mem_polarConeNPointedCone_iff, polarConeNPointedCone_def]
  constructor
  · intro hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro y ⟨i, rfl⟩
      fin_cases i <;> simp [pyramidNA]
    · simp
    · intro x y _ _ hx hy
      simp only [Pi.add_apply]
      linarith [abs_add_le (x 0) (y 0), abs_add_le (x 1) (y 1)]
    · intro t x _ hx
      change |t.1 * x 0| + |t.1 * x 1| ≤ t.1 * x 2
      rw [abs_mul, abs_mul, abs_of_nonneg t.2, ← mul_add]
      exact mul_le_mul_of_nonneg_left hx t.2
  · intro hz
    have hrem : 0 ≤ (z 2 - (|z 0| + |z 1|)) / 2 := by linarith
    let c0 := max (z 0) 0 + (z 2 - (|z 0| + |z 1|)) / 2
    let c1 := max (z 1) 0
    let c2 := max (-z 0) 0 + (z 2 - (|z 0| + |z 1|)) / 2
    let c3 := max (-z 1) 0
    have ha0 : max (z 0) 0 + max (-z 0) 0 = |z 0| := by
      rcases le_total (z 0) 0 with h | h <;> simp [abs_of_nonpos, abs_of_nonneg, h]
    have ha1 : max (z 1) 0 + max (-z 1) 0 = |z 1| := by
      rcases le_total (z 1) 0 with h | h <;> simp [abs_of_nonpos, abs_of_nonneg, h]
    have hs0 : max (z 0) 0 - max (-z 0) 0 = z 0 := by
      rcases le_total (z 0) 0 with h | h <;> simp [h]
    have hs1 : max (z 1) 0 - max (-z 1) 0 = z 1 := by
      rcases le_total (z 1) 0 with h | h <;> simp [h]
    have hsum :
        c0 • (-(pyramidNA 0)) + c1 • (-(pyramidNA 1)) +
          c2 • (-(pyramidNA 2)) + c3 • (-(pyramidNA 3)) = z := by
      ext k
      fin_cases k <;>
        · simp [c0, c1, c2, c3, pyramidNA]
          linarith
    rw [← hsum]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact (PointedCone.hull ℝ _).smul_mem (add_nonneg (le_max_right _ _) hrem)
        (PointedCone.subset_hull ⟨0, rfl⟩)
    · exact (PointedCone.hull ℝ _).smul_mem (le_max_right _ _) (PointedCone.subset_hull ⟨1, rfl⟩)
    · exact (PointedCone.hull ℝ _).smul_mem (add_nonneg (le_max_right _ _) hrem)
        (PointedCone.subset_hull ⟨2, rfl⟩)
    · exact (PointedCone.hull ℝ _).smul_mem (le_max_right _ _) (PointedCone.subset_hull ⟨3, rfl⟩)

private lemma mem_interior_pyramid_polarConeN {z : Fin 3 → ℝ} (hz : |z 0| + |z 1| < z 2) :
    z ∈ interior (polarConeN pyramidNA) := by
  let S : Set (Fin 3 → ℝ) := {w | |w 0| + |w 1| < w 2}
  have hS_open : IsOpen S :=
    isOpen_lt ((continuous_abs.comp (continuous_apply 0)).add
      (continuous_abs.comp (continuous_apply 1))) (continuous_apply 2)
  exact interior_maximal (fun w hw ↦ (mem_pyramid_polarConeN_iff w).mpr (le_of_lt hw)) hS_open hz

private lemma pyramid_frontier_dist_ge {B_A : Fin 3 → ℝ} {δ : ℝ}
    (hδ : δ ≤ (B_A 2 - (|B_A 0| + |B_A 1|)) / 3) :
    δ ≤ Metric.infDist (WithLp.toLp 2 B_A) (WithLp.toLp 2 '' frontier (polarConeN pyramidNA)) := by
  have hne : (WithLp.toLp 2 '' frontier (polarConeN pyramidNA)).Nonempty := by
    refine ⟨WithLp.toLp 2 0,
      ⟨0, ⟨subset_closure (zero_mem_polarConeN pyramidNA), fun h0 ↦ ?_⟩, rfl⟩⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    let w : Fin 3 → ℝ := fun i ↦ if i = 2 then -(ε / 2) else 0
    have hw_ball : w ∈ Metric.ball (0 : Fin 3 → ℝ) ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      fin_cases i
      · simpa [w] using hε
      · simpa [w] using hε
      · change dist (w 2) 0 < ε
        simp only [w, ↓reduceIte, Real.dist_eq, sub_zero, abs_neg]
        rw [abs_of_pos (half_pos hε)]
        linarith
    have hw_cone := (mem_pyramid_polarConeN_iff w).mp (hball hw_ball)
    simp only [w] at hw_cone
    norm_num at hw_cone
    linarith
  rw [Metric.le_infDist hne]
  rintro y ⟨w, hw, rfl⟩
  have hw_ge : w 2 ≤ |w 0| + |w 1| := by
    by_contra hlt
    exact hw.2 (mem_interior_pyramid_polarConeN (not_le.mp hlt))
  have hd0 : |w 0 - B_A 0| ≤ dist (WithLp.toLp 2 B_A) (WithLp.toLp 2 w) := by
    rw [dist_eq_norm, norm_sub_rev]
    simpa using PiLp.norm_apply_le (WithLp.toLp 2 w - WithLp.toLp 2 B_A) (0 : Fin 3)
  have hd1 : |w 1 - B_A 1| ≤ dist (WithLp.toLp 2 B_A) (WithLp.toLp 2 w) := by
    rw [dist_eq_norm, norm_sub_rev]
    simpa using PiLp.norm_apply_le (WithLp.toLp 2 w - WithLp.toLp 2 B_A) (1 : Fin 3)
  have hd2 : |w 2 - B_A 2| ≤ dist (WithLp.toLp 2 B_A) (WithLp.toLp 2 w) := by
    rw [dist_eq_norm, norm_sub_rev]
    simpa using PiLp.norm_apply_le (WithLp.toLp 2 w - WithLp.toLp 2 B_A) (2 : Fin 3)
  have ha0 := abs_sub_abs_le_abs_sub (w 0) (B_A 0)
  have ha1 := abs_sub_abs_le_abs_sub (w 1) (B_A 1)
  linarith [neg_le_abs (w 2 - B_A 2)]

/-- **Prop. 4 (`\label{prop:min-simplicial}`) erratum (interior triangulation wall, `main.tex`,
line 478)**: for the 4-ray square pyramid nullspace basis `N_A` of `A = [1, -1, 1, -1]`, the
simplicial cone `G₁` spanned by three extreme rays has an interior wall
`p = (0, 0, 1) ∈ frontier (simplicialConeOfCols G₁) ∩ interior (polarConeN N_A)`, and
`B_A = (0, 1 / 10, 1) ∈ interior (simplicialConeOfCols G₁)` is strictly closer to
`frontier (simplicialConeOfCols G₁)` than to `frontier (polarConeN N_A)`. -/
theorem prop4_interior_wall_counterexample :
    let A : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ j ↦ if (j : ℕ) % 2 = 0 then 1 else -1
    let N_A : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of fun i j ↦
      if (j : ℕ) = 2 then -1 else if (i : ℕ) = (j : ℕ) then -1
      else if (i : ℕ) = (j : ℕ) + 2 then 1 else 0
    let G₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = 2 then 1 else if i = j then 1 else if i = 0 ∧ j = 2 then -1 else 0
    let p : Fin 3 → ℝ := fun i ↦ if i = 2 then 1 else 0
    let B_A : Fin 3 → ℝ := fun i ↦ if i = 1 then 1 / 10 else if i = 2 then 1 else 0
    IsNullspaceBasis A N_A ∧
      (∃ mu : Fin 3 → ℝ, ∀ i, 0 < (N_A *ᵥ mu) i) ∧
      IsUnit G₁.det ∧
      simplicialConeOfCols G₁ ⊆ polarConeN N_A ∧
      p ∈ frontier (simplicialConeOfCols G₁) ∧
      p ≠ 0 ∧
      p ∈ interior (polarConeN N_A) ∧
      B_A ∈ interior (simplicialConeOfCols G₁) ∧
      Metric.infDist (WithLp.toLp 2 B_A) (WithLp.toLp 2 '' frontier (simplicialConeOfCols G₁)) <
        Metric.infDist (WithLp.toLp 2 B_A) (WithLp.toLp 2 '' frontier (polarConeN N_A)) := by
  intro A N_A G₁ p B_A
  change IsNullspaceBasis pyramidA pyramidNA ∧
    (∃ mu : Fin 3 → ℝ, ∀ i, 0 < (pyramidNA *ᵥ mu) i) ∧
    IsUnit G₁.det ∧
    simplicialConeOfCols G₁ ⊆ polarConeN pyramidNA ∧
    p ∈ frontier (simplicialConeOfCols G₁) ∧
    p ≠ 0 ∧
    p ∈ interior (polarConeN pyramidNA) ∧
    B_A ∈ interior (simplicialConeOfCols G₁) ∧
    Metric.infDist (WithLp.toLp 2 B_A) (WithLp.toLp 2 '' frontier (simplicialConeOfCols G₁)) <
      Metric.infDist (WithLp.toLp 2 B_A) (WithLp.toLp 2 '' frontier (polarConeN pyramidNA))
  have hslater : ∃ mu : Fin 3 → ℝ, ∀ i, 0 < (pyramidNA *ᵥ mu) i :=
    ⟨fun j : Fin 3 ↦ if j = 2 then -1 else 0, fun i ↦ by
      fin_cases i <;> simp [pyramidNA, Matrix.mulVec, dotProduct]⟩
  have hdet_val : G₁.det = 2 := by simp [G₁, Matrix.det_fin_three]; norm_num
  have hdet : IsUnit G₁.det := hdet_val ▸ isUnit_iff_ne_zero.mpr (by norm_num)
  have hsub : simplicialConeOfCols G₁ ⊆ polarConeN pyramidNA := by
    intro x hx
    rw [mem_simplicialConeOfCols_iff] at hx
    rcases hx with ⟨lam, hlam, rfl⟩
    rw [mem_pyramid_polarConeN_iff]
    have hm0 : (G₁ *ᵥ lam) 0 = lam 0 - lam 2 := by
      simp [G₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    have hm1 : (G₁ *ᵥ lam) 1 = lam 1 := by
      simp [G₁, Matrix.mulVec, dotProduct]
    have hm2 : (G₁ *ᵥ lam) 2 = lam 0 + lam 1 + lam 2 := by
      simp [G₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hm0, hm1, hm2, abs_of_nonneg (hlam 1)]
    have ha0 : |lam 0 - lam 2| ≤ lam 0 + lam 2 :=
      abs_le.mpr ⟨by linarith [hlam 0], by linarith [hlam 2]⟩
    linarith
  have hp_front : p ∈ frontier (simplicialConeOfCols G₁) := by
    rw [frontier_simplicialConeOfCols hdet]
    refine ⟨fun j : Fin 3 ↦ if j = 1 then 0 else 1 / 2,
      fun j ↦ by fin_cases j <;> norm_num, ⟨1, rfl⟩, ?_⟩
    ext i
    fin_cases i <;> simp [G₁, p, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  have hp_ne : p ≠ 0 := fun h ↦ by
    have h2 := congrFun h 2
    norm_num [p] at h2
  have hp_int : p ∈ interior (polarConeN pyramidNA) :=
    mem_interior_pyramid_polarConeN (by norm_num [p])
  have hBA_int : B_A ∈ interior (simplicialConeOfCols G₁) := by
    rw [interior_simplicialConeOfCols hdet]
    refine ⟨fun j : Fin 3 ↦ if j = 1 then 1 / 10 else 9 / 20,
      fun j ↦ by fin_cases j <;> norm_num, ?_⟩
    ext i
    fin_cases i <;> simp [G₁, B_A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  have hdist_cone :
      Metric.infDist (WithLp.toLp 2 B_A) (WithLp.toLp 2 '' frontier (simplicialConeOfCols G₁)) ≤
        1 / 10 := by
    have hp_mem : WithLp.toLp 2 p ∈ WithLp.toLp 2 '' frontier (simplicialConeOfCols G₁) :=
      ⟨p, hp_front, rfl⟩
    have hle :
        Metric.infDist (WithLp.toLp 2 B_A) (WithLp.toLp 2 '' frontier (simplicialConeOfCols G₁)) ≤
          dist (WithLp.toLp 2 B_A) (WithLp.toLp 2 p) :=
      Metric.infDist_le_dist_of_mem hp_mem
    have hdiff : B_A - p = fun i : Fin 3 ↦ if i = 1 then 1 / 10 else 0 := by
      ext i; fin_cases i <;> simp [B_A, p]
    have hsq :
        ‖WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 1 then (1 / 10 : ℝ) else 0)‖ ^ 2 =
          (1 / 10 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num
    have hnorm : dist (WithLp.toLp 2 B_A) (WithLp.toLp 2 p) = 1 / 10 := by
      rw [dist_eq_norm, ← WithLp.toLp_sub, hdiff]
      exact le_antisymm (le_of_sq_le_sq hsq.le (by norm_num))
        (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))
    exact hle.trans_eq hnorm
  have hdist_polar :
      (3 / 10 : ℝ) ≤
        Metric.infDist (WithLp.toLp 2 B_A) (WithLp.toLp 2 '' frontier (polarConeN pyramidNA)) :=
    pyramid_frontier_dist_ge (by simp [B_A]; norm_num)
  exact ⟨pyramid_isNullspaceBasis, hslater, hdet, hsub, hp_front, hp_ne, hp_int, hBA_int,
    lt_of_le_of_lt hdist_cone (by linarith)⟩

private lemma pyramid_drop_frontier_dist_lt
    {G_I : Matrix (Fin 3) (Fin 3) ℝ} {B_A lam_I : Fin 3 → ℝ} {jDrop : Fin 3}
    (hdet : IsUnit G_I.det) (hpos : ∀ j, 0 < lam_I j) (hBA : G_I *ᵥ lam_I = B_A)
    (hsq : ‖WithLp.toLp 2 (lam_I jDrop • fun i ↦ G_I i jDrop)‖ ^ 2 < (3 / 10 : ℝ) ^ 2) :
    Metric.infDist (WithLp.toLp 2 B_A) (WithLp.toLp 2 '' frontier (simplicialConeOfCols G_I)) <
      3 / 10 := by
  let lamHat : Fin 3 → ℝ := Function.update lam_I jDrop 0
  have hlamHat_mem : G_I *ᵥ lamHat ∈ frontier (simplicialConeOfCols G_I) := by
    rw [frontier_simplicialConeOfCols hdet]
    refine ⟨lamHat, fun j ↦ ?_, ⟨jDrop, by simp [lamHat]⟩, rfl⟩
    by_cases hj : j = jDrop <;> simp [lamHat, hj, (hpos j).le]
  have hdiff : B_A - G_I *ᵥ lamHat = lam_I jDrop • fun i ↦ G_I i jDrop := by
    rw [← hBA, ← Matrix.mulVec_sub]
    have hsub : lam_I - lamHat = Pi.single jDrop (lam_I jDrop) := by
      ext j; by_cases hj : j = jDrop <;> simp [lamHat, hj]
    rw [hsub]
    ext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
  have hnorm_lt : dist (WithLp.toLp 2 B_A) (WithLp.toLp 2 (G_I *ᵥ lamHat)) < 3 / 10 := by
    rw [dist_eq_norm, ← WithLp.toLp_sub, hdiff]
    exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hmem : WithLp.toLp 2 (G_I *ᵥ lamHat) ∈
      WithLp.toLp 2 '' frontier (simplicialConeOfCols G_I) :=
    ⟨G_I *ᵥ lamHat, hlamHat_mem, rfl⟩
  exact (Metric.infDist_le_dist_of_mem hmem).trans_lt hnorm_lt

/-- **Prop. 4 (`\label{prop:min-simplicial}`) erratum (strong global failure of minimal simplicial
representations)**: for the 4-ray square pyramid nullspace basis `N_A` and
`B_A = (1 / 100, 1 / 50, 1) ∈ interior (polarConeN N_A)`, **no** 3-element selection
$\sigma : \mathrm{Fin}\; 3 \to \mathrm{Fin}\; 4$ of extreme rays of `polarConeN N_A` gives an
`IsMinimalSimplicialRep N_A B_A G_I lam_I`. -/
theorem prop4_no_minimal_simplicial_rep_counterexample :
    let N_A : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of fun i j ↦
      if (j : ℕ) = 2 then -1 else if (i : ℕ) = (j : ℕ) then -1
      else if (i : ℕ) = (j : ℕ) + 2 then 1 else 0
    let B_A : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 / 100 else if i = 1 then 1 / 50 else 1
    B_A ∈ interior (polarConeN N_A) ∧
      ∀ (σ : Fin 3 → Fin 4) (lam_I : Fin 3 → ℝ),
        ¬ IsMinimalSimplicialRep N_A B_A (Matrix.of fun i j ↦ -(N_A (σ j) i)) lam_I := by
  intro N_A B_A
  change B_A ∈ interior (polarConeN pyramidNA) ∧
    ∀ (σ : Fin 3 → Fin 4) (lam_I : Fin 3 → ℝ),
      ¬ IsMinimalSimplicialRep pyramidNA B_A (Matrix.of fun i j ↦ -(pyramidNA (σ j) i)) lam_I
  refine ⟨mem_interior_pyramid_polarConeN (by norm_num [B_A]), ?_⟩
  intro σ lam_I hrep
  let G_I : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ -(pyramidNA (σ j) i)
  change IsMinimalSimplicialRep pyramidNA B_A G_I lam_I at hrep
  rcases isMinimalSimplicialRep_iff.mp hrep with ⟨hdet, hpos, hBA, hdist⟩
  have hinj : Function.Injective σ := fun j₁ j₂ heq ↦ by
    by_contra hne
    exact hdet.ne_zero (Matrix.det_zero_of_column_eq hne fun i ↦ by simp [G_I, heq])
  have hcol0_le : ∀ j : Fin 3, σ j ≠ 0 → G_I 0 j ≤ 0 := by
    intro j hj
    rcases hσ : σ j with ⟨v, hv⟩
    interval_cases v
    · exact absurd hσ hj
    · simp [G_I, pyramidNA, hσ]
    · simp [G_I, pyramidNA, hσ]
    · simp [G_I, pyramidNA, hσ]
  have hcol1_le : ∀ j : Fin 3, σ j ≠ 1 → G_I 1 j ≤ 0 := by
    intro j hj
    rcases hσ : σ j with ⟨v, hv⟩
    interval_cases v
    · simp [G_I, pyramidNA, hσ]
    · exact absurd hσ hj
    · simp [G_I, pyramidNA, hσ]
    · simp [G_I, pyramidNA, hσ]
  have hex0 : ∃ j₀ : Fin 3, σ j₀ = 0 := by
    by_contra hnone; push Not at hnone
    have hle : (G_I *ᵥ lam_I) 0 ≤ 0 := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonpos fun j _ ↦
        mul_nonpos_of_nonpos_of_nonneg (hcol0_le j (hnone j)) (hpos j).le
    have heq : (G_I *ᵥ lam_I) 0 = 1 / 100 := by rw [hBA]; simp [B_A]
    linarith
  have hex1 : ∃ j₁ : Fin 3, σ j₁ = 1 := by
    by_contra hnone; push Not at hnone
    have hle : (G_I *ᵥ lam_I) 1 ≤ 0 := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonpos fun j _ ↦
        mul_nonpos_of_nonpos_of_nonneg (hcol1_le j (hnone j)) (hpos j).le
    have heq : (G_I *ᵥ lam_I) 1 = 1 / 50 := by rw [hBA]; simp [B_A]
    linarith
  obtain ⟨j₀, hj₀⟩ := hex0
  obtain ⟨j₁, hj₁⟩ := hex1
  have hj01 : j₀ ≠ j₁ := fun h ↦ absurd (hj₀.symm.trans (h ▸ hj₁)) (by decide)
  have hex2 : ∃ j₂ : Fin 3, j₂ ≠ j₀ ∧ j₂ ≠ j₁ := by
    fin_cases j₀ <;> fin_cases j₁ <;>
      first | contradiction | exact ⟨0, by decide, by decide⟩ |
        exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
  obtain ⟨j₂, hj20, hj21⟩ := hex2
  have hpolar_lb :
      (3 / 10 : ℝ) ≤
        Metric.infDist (WithLp.toLp 2 B_A) (WithLp.toLp 2 '' frontier (polarConeN pyramidNA)) :=
    pyramid_frontier_dist_ge (by simp [B_A]; norm_num)
  have hcone_ub :
      Metric.infDist (WithLp.toLp 2 B_A) (WithLp.toLp 2 '' frontier (simplicialConeOfCols G_I)) <
        3 / 10 := by
    rcases hσ2 : σ j₂ with ⟨v2, hv2⟩
    interval_cases v2
    · exact absurd hσ2 (fun h ↦ hj20 (hinj (h.trans hj₀.symm)))
    · exact absurd hσ2 (fun h ↦ hj21 (hinj (h.trans hj₁.symm)))
    · have hσ2' : σ j₂ = 2 := by ext; simp [hσ2]
      have hsum1 : (G_I *ᵥ lam_I) 1 =
          G_I 1 j₀ * lam_I j₀ + G_I 1 j₁ * lam_I j₁ + G_I 1 j₂ * lam_I j₂ := by
        simp only [Matrix.mulVec, dotProduct]
        fin_cases j₀ <;> fin_cases j₁ <;> fin_cases j₂ <;>
          first | contradiction | (simp only [Fin.sum_univ_three]; dsimp; first | done | ring)
      have hlam1 : lam_I j₁ = 1 / 50 := by
        have h1 : (G_I *ᵥ lam_I) 1 = 1 / 50 := by rw [hBA]; simp [B_A]
        rw [h1] at hsum1
        simp [G_I, pyramidNA, hj₀, hj₁, hσ2'] at hsum1
        linarith
      refine pyramid_drop_frontier_dist_lt (jDrop := j₁) hdet hpos hBA ?_
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [G_I, pyramidNA, hj₁, hlam1]; norm_num
    · have hσ2' : σ j₂ = 3 := by ext; simp [hσ2]
      have hsum0 : (G_I *ᵥ lam_I) 0 =
          G_I 0 j₀ * lam_I j₀ + G_I 0 j₁ * lam_I j₁ + G_I 0 j₂ * lam_I j₂ := by
        simp only [Matrix.mulVec, dotProduct]
        fin_cases j₀ <;> fin_cases j₁ <;> fin_cases j₂ <;>
          first | contradiction | (simp only [Fin.sum_univ_three]; dsimp; first | done | ring)
      have hlam0 : lam_I j₀ = 1 / 100 := by
        have h0 : (G_I *ᵥ lam_I) 0 = 1 / 100 := by rw [hBA]; simp [B_A]
        rw [h0] at hsum0
        simp [G_I, pyramidNA, hj₀, hj₁, hσ2'] at hsum0
        linarith
      refine pyramid_drop_frontier_dist_lt (jDrop := j₀) hdet hpos hBA ?_
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [G_I, pyramidNA, hj₀, hlam0]; norm_num
  linarith

/-- **Thm. 2 (`\label{thm:dist-coeff-simplicial}`) proof erratum (`main.tex`, line 535)**:
defining $\widehat{\nu} = \nu^\star - \nu_{\min}\mathbf{1}_k$ instead of zeroing only coordinate
$j^\star$ gives $\|G_I(\nu^\star - \widehat{\nu})\|_2 > M_I\,\nu_{\min}$ in dimension $k = 2$. -/
theorem thm2_hatNu_upper_bound_counterexample :
    let hk : 0 < 2 := by decide
    let G_I : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 2 else 0
    let nuStar : Fin 2 → ℝ := fun _ ↦ 1
    let nuHat : Fin 2 → ℝ := nuStar - fun _ ↦ nuMin hk nuStar
    IsUnit G_I.det ∧
      maxColNorm hk G_I * nuMin hk nuStar < ‖WithLp.toLp 2 (G_I *ᵥ (nuStar - nuHat))‖ := by
  intro hk G_I nuStar nuHat
  have hdet : IsUnit G_I.det := by
    have hd : G_I.det = 1 := by simp [G_I, Matrix.det_fin_two]
    exact hd ▸ isUnit_one
  have hnuMin : nuMin hk nuStar = 1 := by
    apply le_antisymm (nuMin_le hk nuStar 0)
    obtain ⟨j, hj⟩ := exists_nuMin_eq hk nuStar
    rw [← hj]
  have hcol0 : ‖WithLp.toLp 2 (fun i ↦ G_I i (0 : Fin 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [G_I]
  have hcol1 : ‖WithLp.toLp 2 (fun i ↦ G_I i (1 : Fin 2))‖ ^ 2 = 5 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [G_I]
  have hmaxCol_sq : maxColNorm hk G_I ^ 2 = 5 := by
    have hge : 5 ≤ maxColNorm hk G_I ^ 2 :=
      hcol1 ▸ pow_le_pow_left₀ (norm_nonneg _) (colNorm_le_maxColNorm hk G_I 1) 2
    have hle : maxColNorm hk G_I ≤ Real.sqrt 5 := by
      rw [maxColNorm_def]
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      fin_cases j
      · change ‖WithLp.toLp 2 (fun i ↦ G_I i (0 : Fin 2))‖ ≤ Real.sqrt 5
        have h1 : ‖WithLp.toLp 2 (fun i ↦ G_I i (0 : Fin 2))‖ = 1 :=
          le_antisymm (le_of_sq_le_sq (by linarith) zero_le_one)
            (le_of_sq_le_sq (by linarith) (norm_nonneg _))
        rw [h1, ← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      · change ‖WithLp.toLp 2 (fun i ↦ G_I i (1 : Fin 2))‖ ≤ Real.sqrt 5
        exact le_of_sq_le_sq (by rw [hcol1, Real.sq_sqrt (by norm_num)]) (Real.sqrt_nonneg _)
    have hle_sq : maxColNorm hk G_I ^ 2 ≤ 5 := by
      have hpos : 0 ≤ maxColNorm hk G_I := (norm_nonneg _).trans (colNorm_le_maxColNorm hk G_I 0)
      calc
        maxColNorm hk G_I ^ 2 ≤ Real.sqrt 5 ^ 2 := pow_le_pow_left₀ hpos hle 2
        _ = 5 := Real.sq_sqrt (by norm_num)
    exact le_antisymm hle_sq hge
  have hdiff_sq : ‖WithLp.toLp 2 (G_I *ᵥ (nuStar - nuHat))‖ ^ 2 = 10 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, G_I, Matrix.of_apply]
    simp only [nuHat, Pi.sub_apply, nuStar, hnuMin]
    norm_num
  refine ⟨hdet, ?_⟩
  rw [hnuMin, mul_one]
  exact (sq_lt_sq₀ ((norm_nonneg _).trans (colNorm_le_maxColNorm hk G_I 0))
    (norm_nonneg _)).mp (by linarith)

/-- **Section 3.1 prose sign-typo discrepancy**: in the prose immediately before Eq. (11)
(`B_A = -N_A^T B` vs. Prop. 2's `B_A = N_A^T B`), negating `reducedB N_A B` reverses feasibility:
for `A = [1, -1]`, `N_A = [1; 1]`, `B = [1, 1]`, Eq. (8*) is bounded and `lp3Feasible` holds
for `reducedB N_A B`, whereas `lp3Feasible N_A (-reducedB N_A B)` is false. -/
theorem reducedB_neg_sign_typo_counterexample :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else -1
    let N_A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let B : Fin 2 → ℝ := fun _ ↦ 1
    IsNullspaceBasis A N_A ∧
      IsBoundedLPNull N_A B ∧
      lp3Feasible N_A (reducedB N_A B) ∧
      ¬ lp3Feasible N_A (-reducedB N_A B) := by
  intro A N_A B
  have hN : IsNullspaceBasis A N_A := by
    rw [isNullspaceBasis_iff]
    refine ⟨?_, fun mu₁ mu₂ h ↦ by
      ext i; fin_cases i; simpa [N_A, Matrix.mulVec, dotProduct] using congrFun h 0⟩
    ext lam
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨mu, rfl⟩; ext i; fin_cases i
      simp [A, N_A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · intro hlam
      have h0 := congrFun hlam 0
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A,
        Matrix.of_apply, Pi.zero_apply] at h0
      norm_num at h0
      refine ⟨fun _ ↦ lam 0, ?_⟩
      ext i
      fin_cases i
      · simp [N_A, Matrix.mulVec, dotProduct]
      · simp [N_A, Matrix.mulVec, dotProduct]
        linarith
  have hfeas : lp3Feasible N_A (reducedB N_A B) := by
    rw [lp3Feasible_iff]
    exact ⟨B, (reducedB_def N_A B).symm, fun _ ↦ zero_le_one⟩
  have hbdd : IsBoundedLPNull N_A B := isBoundedLPNull_iff_lp3Feasible.mpr hfeas
  have hnot : ¬ lp3Feasible N_A (-reducedB N_A B) := by
    rw [lp3Feasible_iff]
    rintro ⟨nu, hnu_eq, hnu_nonneg⟩
    have h0 := congrFun hnu_eq 0
    simp only [reducedB_def, N_A, B, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Pi.neg_apply, Fin.sum_univ_two, Matrix.of_apply] at h0
    norm_num at h0
    linarith [hnu_nonneg 0, hnu_nonneg 1]
  exact ⟨hN, hbdd, hfeas, hnot⟩

end ErrataCounterexamples

end Papers.arxiv_2505_05502
