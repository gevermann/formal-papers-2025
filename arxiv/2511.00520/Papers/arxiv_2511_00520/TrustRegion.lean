module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hòa T. Bùi and Alberto De Marchi, "Cutting plane methods with gradient-based heuristics",
arXiv:2511.00520 (v1), https://arxiv.org/abs/2511.00520v1. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2511_00520.ProjectedGradient

/-!
# Linearized Polyhedral Trust-Region Local Heuristic (`arXiv:2511.00520v1`, Appendix B)

Formalization of the polyhedral trust-region (TR) alternative to metric projection in Appendix B
of Hòa T. Bùi and Alberto De Marchi, *Cutting plane methods with gradient-based heuristics*
(`main.tex`, `arXiv:2511.00520v1`):

- **Polyhedral norms and trust-region balls**: `l1Norm` (`‖x‖₁ = ∑ i, |x i|`) and `linftyNorm`
  (`‖x‖_∞`), closed trust-region balls `trBall ν xCenter Δ`, unit separation on `intLattice n`,
  and proofs that both `ℓ₁` and `ℓ_∞` trust-region balls are `TauCeti.IsConvexPolyhedron` (so
  combining a linear-inequality discrete domain with `\eqref{eq:TRiteration}` stays a MILP).
- **Linearized trust-region subproblem (`\eqref{eq:TRiteration}`)**: `trLinearStepSet`, `IsMinOn`
  equivalence, nonemptiness on nonempty finite sets when `ν 0 ≤ Δ`, discrete isolation
  `trLinearStepSet ν A g xCenter Δ = {xCenter}` for `Δ < 1` on `intLattice n`, and linear model
  descent `⟪g, xNext⟫ ≤ ⟪g, xCenter⟫`.
- **Trust-region backtracking, criticality, and finite termination**: `IsTRCritical`, inner
  backtracking stopping predicate `IsTRInnerFirstStop` combining `\eqref{eq:PGsuffdecrease}` and
  strict-descent `\eqref{eq:PGqualityratio}`, finite execution traces `IsTRFiniteSeq` with
  `J < A.ncard`, universal termination across arbitrary TR subproblem tie-breakers
  (`forall_selector_tr_finite_termination`), existence for both `l1Norm` and `linftyNorm` on
  `intLattice n`, sharpness showing `\eqref{eq:PGqualityratio}` alone permits `f xNext = f xPrev`
  in TR without `\eqref{eq:PGsuffdecrease}` or positive model slope, and a `Fin 2` binary witness.

## Main declarations

- `Papers.arxiv_2511_00520.l1Norm`, `Papers.arxiv_2511_00520.linftyNorm`,
  `Papers.arxiv_2511_00520.trBall`,
  `Papers.arxiv_2511_00520.one_le_l1Norm_of_mem_intLattice_ne`,
  `Papers.arxiv_2511_00520.one_le_linftyNorm_of_mem_intLattice_ne`,
  `Papers.arxiv_2511_00520.isConvexPolyhedron_trLInftyBall`,
  `Papers.arxiv_2511_00520.isConvexPolyhedron_trL1Ball`,
  `Papers.arxiv_2511_00520.isConvexPolyhedron_inter_trLInftyBall`,
  `Papers.arxiv_2511_00520.isConvexPolyhedron_inter_trL1Ball`.
- `Papers.arxiv_2511_00520.trLinearStepSet`,
  `Papers.arxiv_2511_00520.mem_trLinearStepSet_iff_isMinOn`,
  `Papers.arxiv_2511_00520.nonempty_trLinearStepSet_of_finite`,
  `Papers.arxiv_2511_00520.trLinearStepSet_eq_singleton_of_intLattice`,
  `Papers.arxiv_2511_00520.inner_le_of_mem_trLinearStepSet`.
- `Papers.arxiv_2511_00520.IsTRCritical`, `Papers.arxiv_2511_00520.IsTRInnerFirstStop`,
  `Papers.arxiv_2511_00520.IsTRFiniteSeq`,
  `Papers.arxiv_2511_00520.forall_selector_tr_finite_termination`,
  `Papers.arxiv_2511_00520.exists_tr_l1_finite_termination`,
  `Papers.arxiv_2511_00520.exists_tr_linfty_finite_termination`,
  `Papers.arxiv_2511_00520.exists_tr_qualityRatio_nondecreasing_witness`,
  `Papers.arxiv_2511_00520.exists_tr_binary_improvement_witness`.

## Source correspondence

- `main.tex` (Appendix B `\label{sec:trust_region}`, lines 572–594).

## Formalization Notes

- Appendix B (`main.tex` line 592) suggests using `\eqref{eq:PGqualityratio}` alone as an
  alternative to `\eqref{eq:PGsuffdecrease}` in linearized trust-region backtracking;
  `exists_tr_qualityRatio_nondecreasing_witness` exhibits a binary convex smooth witness with
  `f xNext = f xPrev`, and `IsTRInnerFirstStop` pairs `\eqref{eq:PGqualityratio}` with strict
  decrease `f xNext < f xPrev`. See `README.md#formalization-notes`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace Papers.arxiv_2511_00520

/-! ### Polyhedral `ℓ₁` and `ℓ_∞` trust-region norms and balls -/

section PolyhedralNorms

/-- Polyhedral `ℓ₁`-norm `∑ i, |x i|` on `EuclideanSpace ℝ (Fin n)`. -/
def l1Norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, |x i|

lemma l1Norm_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    l1Norm x = ∑ i : Fin n, |x i| := rfl

@[simp, grind =]
lemma l1Norm_zero (n : ℕ) : l1Norm (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [l1Norm_def]

/-- Nonnegativity of the `ℓ₁`-norm `l1Norm x`. -/
theorem l1Norm_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Characterization `l1Norm x = 0 ↔ x = 0`. -/
theorem l1Norm_eq_zero_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    l1Norm x = 0 ↔ x = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg (x i)]
  simp only [Finset.mem_univ, forall_true_left, abs_eq_zero]
  exact ⟨fun h ↦ PiLp.ext h, fun h i ↦ by simp [h]⟩

/-- Polyhedral `ℓ_∞`-norm `sup_i |x i|` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def linftyNorm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖(WithLp.equiv 2 (Fin n → ℝ)) x‖

lemma linftyNorm_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    linftyNorm x = ‖(WithLp.equiv 2 (Fin n → ℝ)) x‖ := rfl

@[simp, grind =]
lemma linftyNorm_zero (n : ℕ) : linftyNorm (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [linftyNorm_def]

/-- Nonnegativity of the `ℓ_∞`-norm `linftyNorm x`. -/
theorem linftyNorm_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ linftyNorm x :=
  norm_nonneg _

/-- Coordinatewise bound characterization `linftyNorm x ≤ r ↔ ∀ i, |x i| ≤ r` for `0 ≤ r`. -/
theorem linftyNorm_le_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 ≤ r) :
    linftyNorm x ≤ r ↔ ∀ i : Fin n, |x i| ≤ r := by
  rw [linftyNorm_def, pi_norm_le_iff_of_nonneg hr]
  exact forall_congr' fun i ↦ by rw [Real.norm_eq_abs]; rfl

/-- Characterization `linftyNorm x = 0 ↔ x = 0`. -/
theorem linftyNorm_eq_zero_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    linftyNorm x = 0 ↔ x = 0 := by
  rw [linftyNorm_def, norm_eq_zero]
  exact ⟨fun h ↦ PiLp.ext fun i ↦ congrFun h i, fun h ↦ congrArg (WithLp.equiv 2 (Fin n → ℝ)) h⟩

/-- The `ℓ_∞`-norm is bounded above by the `ℓ₁`-norm. -/
theorem linftyNorm_le_l1Norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    linftyNorm x ≤ l1Norm x := by
  rw [linftyNorm_le_iff (l1Norm_nonneg x), l1Norm_def]
  intro i
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)

/-- Distinct points in `intLattice n` have `linftyNorm (x - y) ≥ 1`. -/
theorem one_le_linftyNorm_of_mem_intLattice_ne {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ intLattice n) (hy : y ∈ intLattice n) (hne : x ≠ y) :
    1 ≤ linftyNorm (x - y) := by
  have hex : ∃ i : Fin n, x i ≠ y i := by
    by_contra hall
    push Not at hall
    exact hne (PiLp.ext hall)
  rcases hex with ⟨i, hi⟩
  rcases hx i with ⟨zx, hzx⟩
  rcases hy i with ⟨zy, hzy⟩
  have hzne : zx ≠ zy := fun heq ↦ hi (by rw [← hzx, ← hzy, heq])
  have hdiff_ge : (1 : ℝ) ≤ |(zx - zy : ℤ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hzne)
  have hcoord : (1 : ℝ) ≤ ‖((WithLp.equiv 2 (Fin n → ℝ)) (x - y)) i‖ := by
    rw [show ((WithLp.equiv 2 (Fin n → ℝ)) (x - y)) i = x i - y i from rfl,
      Real.norm_eq_abs, ← hzx, ← hzy]
    simpa [Int.cast_sub] using hdiff_ge
  exact hcoord.trans (norm_le_pi_norm ((WithLp.equiv 2 (Fin n → ℝ)) (x - y)) i)

/-- Distinct points in `intLattice n` have `l1Norm (x - y) ≥ 1`. -/
theorem one_le_l1Norm_of_mem_intLattice_ne {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ intLattice n) (hy : y ∈ intLattice n) (hne : x ≠ y) :
    1 ≤ l1Norm (x - y) :=
  (one_le_linftyNorm_of_mem_intLattice_ne hx hy hne).trans (linftyNorm_le_l1Norm (x - y))

/-- Closed trust-region ball `{x | ν (x - xCenter) ≤ Δ}` induced by a norm-like functional `ν`.
-/
def trBall {E : Type*} [Sub E] (ν : E → ℝ) (xCenter : E) (Δ : ℝ) : Set E :=
  {x | ν (x - xCenter) ≤ Δ}

lemma trBall_def {E : Type*} [Sub E] (ν : E → ℝ) (xCenter : E) (Δ : ℝ) :
    trBall ν xCenter Δ = {x | ν (x - xCenter) ≤ Δ} := rfl

@[simp, grind =]
lemma mem_trBall_iff {E : Type*} [Sub E] {ν : E → ℝ} {xCenter : E} {Δ : ℝ} {x : E} :
    x ∈ trBall ν xCenter Δ ↔ ν (x - xCenter) ≤ Δ := Iff.rfl

/-- Every center `xCenter` belongs to its own trust-region ball whenever `ν 0 ≤ Δ`. -/
theorem self_mem_trBall {E : Type*} [AddGroup E] {ν : E → ℝ} {xCenter : E} {Δ : ℝ}
    (hν : ν 0 ≤ Δ) :
    xCenter ∈ trBall ν xCenter Δ := by
  simpa [trBall_def] using hν

/-- Every `ℓ_∞` trust-region ball `trBall linftyNorm c Δ` is a convex polyhedron. -/
theorem isConvexPolyhedron_trLInftyBall {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    TauCeti.IsConvexPolyhedron (trBall linftyNorm c Δ) := by
  by_cases hΔ : 0 ≤ Δ
  · let coord : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
        (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
    let g : Fin n × Bool → (EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ) := fun p ↦
      if p.2 then
        (coord p.1).toContinuousAffineMap -
          ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) (c p.1 + Δ)
      else
        (-coord p.1).toContinuousAffineMap -
          ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) (Δ - c p.1)
    have hEq : trBall linftyNorm c Δ = {x | ∀ p : Fin n × Bool, g p x ≤ 0} := by
      ext x
      rw [mem_trBall_iff, linftyNorm_le_iff hΔ]
      simp only [Set.mem_ofPred_eq, Prod.forall, Bool.forall_bool, Bool.false_eq_true, ↓reduceIte,
        ContinuousAffineMap.coe_sub, ContinuousAffineMap.coe_const,
        ContinuousLinearMap.coe_toContinuousAffineMap, Pi.sub_apply, Function.const_apply,
        sub_nonpos, g]
      have hcoord (i : Fin n) : coord i x = x i := rfl
      refine ⟨fun h i ↦ ⟨?_, ?_⟩, fun h i ↦ ?_⟩
      · have hi := (abs_le.mp (h i)).1
        rw [PiLp.sub_apply] at hi
        change -(coord i x) ≤ Δ - c i
        rw [hcoord]
        linarith
      · have hi := (abs_le.mp (h i)).2
        rw [PiLp.sub_apply] at hi
        change coord i x ≤ c i + Δ
        rw [hcoord]
        linarith
      · obtain ⟨h1, h2⟩ := h i
        have hi1 : -(coord i x) ≤ Δ - c i := h1
        have hi2 : coord i x ≤ c i + Δ := h2
        rw [hcoord] at hi1 hi2
        rw [PiLp.sub_apply]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [hEq]
    exact TauCeti.isConvexPolyhedron_setOf_forall g
  · have hEq : trBall linftyNorm c Δ =
        {x : EuclideanSpace ℝ (Fin n) |
          ∀ _ : Fin 1, ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) (1 : ℝ) x ≤ 0} := by
      ext x
      simp only [mem_trBall_iff, Set.mem_ofPred_eq, ContinuousAffineMap.coe_const,
        Function.const_apply, Fin.forall_fin_one]
      constructor
      · intro hx
        exfalso
        exact hΔ ((linftyNorm_nonneg (x - c)).trans hx)
      · intro h1
        linarith
    rw [hEq]
    exact TauCeti.isConvexPolyhedron_setOf_forall _

/-- Every `ℓ₁` trust-region ball `trBall l1Norm c Δ` is a convex polyhedron. -/
theorem isConvexPolyhedron_trL1Ball {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    TauCeti.IsConvexPolyhedron (trBall l1Norm c Δ) := by
  let coord : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  let linFn : (Fin n → Bool) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun σ ↦
    ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) • coord i
  let g : (Fin n → Bool) → (EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ) := fun σ ↦
    (linFn σ).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin n))
        (Δ + ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * c i)
  have hlin_apply (σ : Fin n → Bool) (x : EuclideanSpace ℝ (Fin n)) :
      linFn σ x = ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * x i := by
    rw [show linFn σ x = (∑ i : Fin n, (if σ i then (1 : ℝ) else -1) • coord i) x from rfl,
      sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rfl
  have hEq : trBall l1Norm c Δ = {x | ∀ σ : Fin n → Bool, g σ x ≤ 0} := by
    ext x
    rw [mem_trBall_iff, l1Norm_def]
    simp only [Set.mem_ofPred_eq, ContinuousAffineMap.coe_sub, ContinuousAffineMap.coe_const,
      ContinuousLinearMap.coe_toContinuousAffineMap, Pi.sub_apply, Function.const_apply,
      sub_nonpos, g]
    constructor
    · intro hx σ
      rw [hlin_apply]
      have hx' : ∑ i : Fin n, |x i - c i| ≤ Δ := by
        simpa [PiLp.sub_apply] using hx
      have hterm (i : Fin n) : (if σ i then (1 : ℝ) else -1) * (x i - c i) ≤ |x i - c i| := by
        by_cases hσi : σ i = true
        · simp only [hσi, ↓reduceIte, one_mul]; exact le_abs_self _
        · have hσf : σ i = false := Bool.eq_false_iff.mpr hσi
          simp only [hσf, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
          exact neg_le_abs _
      have hsum : ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * (x i - c i) ≤
          ∑ i : Fin n, |x i - c i| :=
        Finset.sum_le_sum fun i _ ↦ hterm i
      have hsplit : (∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * x i) -
          ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * c i =
          ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * (x i - c i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    · intro hσ
      let σ : Fin n → Bool := fun i ↦ decide (0 ≤ x i - c i)
      have hle := hσ σ
      rw [hlin_apply] at hle
      have hsum_eq : ∑ i : Fin n, |(x - c) i| =
          (∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * x i) -
            ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * c i := by
        simp only [PiLp.sub_apply]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : 0 ≤ x i - c i
        · simp only [σ, decide_eq_true_eq, hi, ↓reduceIte, abs_of_nonneg hi]
          ring
        · have hneg : x i - c i < 0 := lt_of_not_ge hi
          simp only [σ, decide_eq_true_eq, hi, ↓reduceIte, abs_of_neg hneg]
          ring
      linarith
  rw [hEq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Intersecting a convex polyhedron `P` with an `ℓ_∞` trust-region ball remains a convex
polyhedron. -/
theorem isConvexPolyhedron_inter_trLInftyBall {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : TauCeti.IsConvexPolyhedron P) (c : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    TauCeti.IsConvexPolyhedron (P ∩ trBall linftyNorm c Δ) :=
  hP.inter (isConvexPolyhedron_trLInftyBall c Δ)

/-- Intersecting a convex polyhedron `P` with an `ℓ₁` trust-region ball remains a convex
polyhedron. -/
theorem isConvexPolyhedron_inter_trL1Ball {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : TauCeti.IsConvexPolyhedron P) (c : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    TauCeti.IsConvexPolyhedron (P ∩ trBall l1Norm c Δ) :=
  hP.inter (isConvexPolyhedron_trL1Ball c Δ)

end PolyhedralNorms

/-! ### Linearized trust-region subproblem and termination -/

section TrustRegionSubproblemModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linearized trust-region subproblem solution set
`arg min_{x ∈ A, ν (x - xCenter) ≤ Δ} ⟪g, x⟫`. -/
def trLinearStepSet (ν : E → ℝ) (A : Set E) (g xCenter : E) (Δ : ℝ) : Set E :=
  {x | x ∈ A ∩ trBall ν xCenter Δ ∧ ∀ y ∈ A ∩ trBall ν xCenter Δ, ⟪g, x⟫_ℝ ≤ ⟪g, y⟫_ℝ}

lemma trLinearStepSet_def (ν : E → ℝ) (A : Set E) (g xCenter : E) (Δ : ℝ) :
    trLinearStepSet ν A g xCenter Δ =
      {x | x ∈ A ∩ trBall ν xCenter Δ ∧ ∀ y ∈ A ∩ trBall ν xCenter Δ, ⟪g, x⟫_ℝ ≤ ⟪g, y⟫_ℝ} :=
  rfl

@[simp, grind =]
lemma mem_trLinearStepSet_iff {ν : E → ℝ} {A : Set E} {g xCenter : E} {Δ : ℝ} {x : E} :
    x ∈ trLinearStepSet ν A g xCenter Δ ↔
      x ∈ A ∩ trBall ν xCenter Δ ∧ ∀ y ∈ A ∩ trBall ν xCenter Δ, ⟪g, x⟫_ℝ ≤ ⟪g, y⟫_ℝ :=
  Iff.rfl

/-- `IsMinOn` formulation of linearized trust-region subproblem membership. -/
theorem mem_trLinearStepSet_iff_isMinOn {ν : E → ℝ} {A : Set E} {g xCenter : E} {Δ : ℝ}
    {x : E} :
    x ∈ trLinearStepSet ν A g xCenter Δ ↔
      x ∈ A ∩ trBall ν xCenter Δ ∧ IsMinOn (fun w ↦ ⟪g, w⟫_ℝ) (A ∩ trBall ν xCenter Δ) x := by
  rw [mem_trLinearStepSet_iff, isMinOn_iff]

/-- Nonemptiness of the linearized trust-region subproblem on any finite set `A` containing
`xCenter` when `ν 0 ≤ Δ`. -/
theorem nonempty_trLinearStepSet_of_finite {ν : E → ℝ} {A : Set E} (hAfin : A.Finite)
    (g : E) {xCenter : E} (hx : xCenter ∈ A) {Δ : ℝ} (hν : ν 0 ≤ Δ) :
    (trLinearStepSet ν A g xCenter Δ).Nonempty := by
  have hSfin : (A ∩ trBall ν xCenter Δ).Finite := hAfin.subset Set.inter_subset_left
  have hSne : (A ∩ trBall ν xCenter Δ).Nonempty := ⟨xCenter, hx, self_mem_trBall hν⟩
  obtain ⟨xStar, hxStar, hmin⟩ := exists_isMinOn_of_finite (fun w ↦ ⟪g, w⟫_ℝ) hSfin hSne
  exact ⟨xStar, hxStar, fun y hy ↦ hmin hy⟩

/-- Every solution of the linearized trust-region subproblem satisfies `⟪g, xNext⟫ ≤ ⟪g, xCenter⟫`
when `xCenter ∈ A` and `ν 0 ≤ Δ`. -/
theorem inner_le_of_mem_trLinearStepSet {ν : E → ℝ} {A : Set E} {g xCenter xNext : E}
    {Δ : ℝ} (hx : xCenter ∈ A) (hν : ν 0 ≤ Δ) (hmem : xNext ∈ trLinearStepSet ν A g xCenter Δ) :
    ⟪g, xNext⟫_ℝ ≤ ⟪g, xCenter⟫_ℝ :=
  hmem.2 xCenter ⟨hx, self_mem_trBall hν⟩

/-- Discrete trust-region isolation: when distinct points of `A` are separated by `ν ≥ 1` and
`ν 0 ≤ Δ < 1`, the TR feasible set collapses to `{xCenter}`, forcing
`trLinearStepSet ν A g xCenter Δ = {xCenter}`. -/
theorem trLinearStepSet_eq_singleton_of_sep {ν : E → ℝ} {A : Set E}
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ ν (x - y)) (hν₀ : ν 0 = 0)
    (g : E) {xCenter : E} (hx : xCenter ∈ A) {Δ : ℝ} (hΔ₀ : 0 ≤ Δ) (hΔ₁ : Δ < 1) :
    trLinearStepSet ν A g xCenter Δ = {xCenter} := by
  have hball : A ∩ trBall ν xCenter Δ = {xCenter} := by
    ext y
    rw [Set.mem_inter_iff, mem_trBall_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hyA, hyBall⟩ ↦ ?_, fun hy ↦ by subst hy; exact ⟨hx, by simpa [hν₀] using hΔ₀⟩⟩
    by_contra hne
    have h1 := hsep y hyA xCenter hx hne
    linarith
  ext y
  simp only [mem_trLinearStepSet_iff, hball, Set.mem_singleton_iff, forall_eq]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ le_rfl⟩⟩

/-- Discrete trust-region isolation on `intLattice n` for `ℓ₁`, `ℓ_∞`, or Euclidean norm. -/
theorem trLinearStepSet_eq_singleton_of_intLattice {n : ℕ} {ν : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsep : ∀ x ∈ intLattice n, ∀ y ∈ intLattice n, x ≠ y → 1 ≤ ν (x - y)) (hν₀ : ν 0 = 0)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : A ⊆ intLattice n)
    (g xCenter : EuclideanSpace ℝ (Fin n)) (hx : xCenter ∈ A)
    {Δ : ℝ} (hΔ₀ : 0 ≤ Δ) (hΔ₁ : Δ < 1) :
    trLinearStepSet ν A g xCenter Δ = {xCenter} :=
  trLinearStepSet_eq_singleton_of_sep (fun x hxA y hyA hne ↦ hsep x (hA hxA) y (hA hyA) hne)
    hν₀ g hx hΔ₀ hΔ₁

end TrustRegionSubproblemModel

section TrustRegionSubproblem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Trust-region criticality: there exists `Δ > 0` such that `xBar` solves the linearized
trust-region subproblem around itself. -/
def IsTRCritical (ν : E → ℝ) (A : Set E) (f : E → ℝ) (xBar : E) : Prop :=
  ∃ Δ > (0 : ℝ), xBar ∈ trLinearStepSet ν A (gradient f xBar) xBar Δ

lemma isTRCritical_def (ν : E → ℝ) (A : Set E) (f : E → ℝ) (xBar : E) :
    IsTRCritical ν A f xBar =
      (∃ Δ > (0 : ℝ), xBar ∈ trLinearStepSet ν A (gradient f xBar) xBar Δ) := rfl

@[simp, grind =]
lemma isTRCritical_iff {ν : E → ℝ} {A : Set E} {f : E → ℝ} {xBar : E} :
    IsTRCritical ν A f xBar ↔
      ∃ Δ > (0 : ℝ), xBar ∈ trLinearStepSet ν A (gradient f xBar) xBar Δ := Iff.rfl

/-- Feasibility is necessary for trust-region criticality. -/
theorem IsTRCritical.mem {ν : E → ℝ} {A : Set E} {f : E → ℝ} {xBar : E}
    (h : IsTRCritical ν A f xBar) : xBar ∈ A :=
  let ⟨_, _, hx⟩ := h
  hx.1.1

/-- Inner backtracking stopping condition for the linearized trust-region method: trial radius
`pgmTrialStep ΔPrev β k` (`β^k ΔPrev`) yields `xNext ∈ trLinearStepSet` satisfying either
termination (`xNext = xPrev`), `SatisfiesPGSuffDecrease`, or strict descent with
`SatisfiesPGQualityRatio` (`f xNext < f xPrev`), while all earlier trials `i < k` violate them. -/
def IsTRInnerFirstStop (ν : E → ℝ) (A : Set E) (f : E → ℝ) (α β ΔPrev : ℝ)
    (xPrev xNext : E) (k : ℕ) : Prop :=
  xNext ∈ trLinearStepSet ν A (gradient f xPrev) xPrev (pgmTrialStep ΔPrev β k) ∧
    (xNext = xPrev ∨
      SatisfiesPGSuffDecrease f α (pgmTrialStep ΔPrev β k) xPrev xNext ∨
      (SatisfiesPGQualityRatio f α xPrev xNext ∧ f xNext < f xPrev)) ∧
    ∀ i < k, ∃ y ∈ trLinearStepSet ν A (gradient f xPrev) xPrev (pgmTrialStep ΔPrev β i),
      y ≠ xPrev ∧
      ¬ SatisfiesPGSuffDecrease f α (pgmTrialStep ΔPrev β i) xPrev y ∧
      ¬ (SatisfiesPGQualityRatio f α xPrev y ∧ f y < f xPrev)

lemma isTRInnerFirstStop_def (ν : E → ℝ) (A : Set E) (f : E → ℝ) (α β ΔPrev : ℝ)
    (xPrev xNext : E) (k : ℕ) :
    IsTRInnerFirstStop ν A f α β ΔPrev xPrev xNext k =
      (xNext ∈ trLinearStepSet ν A (gradient f xPrev) xPrev (pgmTrialStep ΔPrev β k) ∧
        (xNext = xPrev ∨
          SatisfiesPGSuffDecrease f α (pgmTrialStep ΔPrev β k) xPrev xNext ∨
          (SatisfiesPGQualityRatio f α xPrev xNext ∧ f xNext < f xPrev)) ∧
        ∀ i < k, ∃ y ∈ trLinearStepSet ν A (gradient f xPrev) xPrev (pgmTrialStep ΔPrev β i),
          y ≠ xPrev ∧
          ¬ SatisfiesPGSuffDecrease f α (pgmTrialStep ΔPrev β i) xPrev y ∧
          ¬ (SatisfiesPGQualityRatio f α xPrev y ∧ f y < f xPrev)) := rfl

@[simp, grind =]
lemma isTRInnerFirstStop_iff {ν : E → ℝ} {A : Set E} {f : E → ℝ} {α β ΔPrev : ℝ}
    {xPrev xNext : E} {k : ℕ} :
    IsTRInnerFirstStop ν A f α β ΔPrev xPrev xNext k ↔
      xNext ∈ trLinearStepSet ν A (gradient f xPrev) xPrev (pgmTrialStep ΔPrev β k) ∧
        (xNext = xPrev ∨
          SatisfiesPGSuffDecrease f α (pgmTrialStep ΔPrev β k) xPrev xNext ∨
          (SatisfiesPGQualityRatio f α xPrev xNext ∧ f xNext < f xPrev)) ∧
        ∀ i < k, ∃ y ∈ trLinearStepSet ν A (gradient f xPrev) xPrev (pgmTrialStep ΔPrev β i),
          y ≠ xPrev ∧
          ¬ SatisfiesPGSuffDecrease f α (pgmTrialStep ΔPrev β i) xPrev y ∧
          ¬ (SatisfiesPGQualityRatio f α xPrev y ∧ f y < f xPrev) := Iff.rfl

/-- Any iterate produced by a trust-region inner stopping step remains feasible in `A`. -/
theorem IsTRInnerFirstStop.mem_next {ν : E → ℝ} {A : Set E} {f : E → ℝ} {α β ΔPrev : ℝ}
    {xPrev xNext : E} {k : ℕ} (h : IsTRInnerFirstStop ν A f α β ΔPrev xPrev xNext k) :
    xNext ∈ A :=
  h.1.1.1

/-- If a trust-region inner stopping step moves (`xNext ≠ xPrev`), it strictly decreases `f`. -/
theorem IsTRInnerFirstStop.lt_of_ne {ν : E → ℝ} {A : Set E} {f : E → ℝ} {α β ΔPrev : ℝ}
    {xPrev xNext : E} {k : ℕ} (hα : 0 < α) (hβ : 0 < β) (hΔ : 0 < ΔPrev)
    (h : IsTRInnerFirstStop ν A f α β ΔPrev xPrev xNext k) (hne : xNext ≠ xPrev) :
    f xNext < f xPrev := by
  rcases h.2.1 with heq | hsuff | ⟨_, hlt⟩
  · exact absurd heq hne
  · rw [satisfiesPGSuffDecrease_iff] at hsuff
    have hnorm : 0 < ‖xNext - xPrev‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hΔk : 0 < pgmTrialStep ΔPrev β k := pgmTrialStep_pos hΔ hβ k
    have hdrop : 0 < α * (‖xNext - xPrev‖ ^ 2 / (2 * pgmTrialStep ΔPrev β k)) := by positivity
    linarith
  · exact hlt

/-- Finite outer execution trace of the linearized trust-region algorithm. -/
def IsTRFiniteSeq (ν : E → ℝ) (A : Set E) (f : E → ℝ) (α β Δ₀ : ℝ) (x₀ : E)
    (x : ℕ → E) (Δ : ℕ → ℝ) (J : ℕ) : Prop :=
  x 0 = x₀ ∧ Δ 0 = Δ₀ ∧
    (∀ j < J, ∃ k : ℕ,
      IsTRInnerFirstStop ν A f α β (Δ j) (x j) (x (j + 1)) k ∧
      Δ (j + 1) = pgmTrialStep (Δ j) β k ∧
      x (j + 1) ≠ x j) ∧
    ∃ k : ℕ, IsTRInnerFirstStop ν A f α β (Δ J) (x J) (x J) k

lemma isTRFiniteSeq_def (ν : E → ℝ) (A : Set E) (f : E → ℝ) (α β Δ₀ : ℝ) (x₀ : E)
    (x : ℕ → E) (Δ : ℕ → ℝ) (J : ℕ) :
    IsTRFiniteSeq ν A f α β Δ₀ x₀ x Δ J =
      (x 0 = x₀ ∧ Δ 0 = Δ₀ ∧
        (∀ j < J, ∃ k : ℕ,
          IsTRInnerFirstStop ν A f α β (Δ j) (x j) (x (j + 1)) k ∧
          Δ (j + 1) = pgmTrialStep (Δ j) β k ∧
          x (j + 1) ≠ x j) ∧
        ∃ k : ℕ, IsTRInnerFirstStop ν A f α β (Δ J) (x J) (x J) k) := rfl

@[simp, grind =]
lemma isTRFiniteSeq_iff {ν : E → ℝ} {A : Set E} {f : E → ℝ} {α β Δ₀ : ℝ} {x₀ : E}
    {x : ℕ → E} {Δ : ℕ → ℝ} {J : ℕ} :
    IsTRFiniteSeq ν A f α β Δ₀ x₀ x Δ J ↔
      x 0 = x₀ ∧ Δ 0 = Δ₀ ∧
        (∀ j < J, ∃ k : ℕ,
          IsTRInnerFirstStop ν A f α β (Δ j) (x j) (x (j + 1)) k ∧
          Δ (j + 1) = pgmTrialStep (Δ j) β k ∧
          x (j + 1) ≠ x j) ∧
        ∃ k : ℕ, IsTRInnerFirstStop ν A f α β (Δ J) (x J) (x J) k := Iff.rfl

/-- Every iterate `x j` (`j ≤ J`) in a finite trust-region trace remains feasible in `A`. -/
theorem IsTRFiniteSeq.mem_of_le {ν : E → ℝ} {A : Set E} {f : E → ℝ} {α β Δ₀ : ℝ} {x₀ : E}
    {x : ℕ → E} {Δ : ℕ → ℝ} {J : ℕ} (hx₀ : x₀ ∈ A)
    (hseq : IsTRFiniteSeq ν A f α β Δ₀ x₀ x Δ J) :
    ∀ j ≤ J, x j ∈ A := by
  intro j hj
  induction j with
  | zero => rwa [hseq.1]
  | succ j _ =>
    rcases hseq.2.2.1 j (Nat.lt_of_succ_le hj) with ⟨_, hstop, _, _⟩
    exact hstop.mem_next

/-- Every accepted trust-region radius `Δ j` (`j ≤ J`) is strictly positive. -/
theorem IsTRFiniteSeq.pos_radius_of_le {ν : E → ℝ} {A : Set E} {f : E → ℝ} {α β Δ₀ : ℝ}
    {x₀ : E} {x : ℕ → E} {Δ : ℕ → ℝ} {J : ℕ} (hβ : 0 < β) (hΔ₀ : 0 < Δ₀)
    (hseq : IsTRFiniteSeq ν A f α β Δ₀ x₀ x Δ J) :
    ∀ j ≤ J, 0 < Δ j := by
  intro j hj
  induction j with
  | zero => rwa [hseq.2.1]
  | succ j ih =>
    have hj_lt : j < J := Nat.lt_of_succ_le hj
    rcases hseq.2.2.1 j hj_lt with ⟨_, _, hstep, _⟩
    rw [hstep]
    exact pgmTrialStep_pos (ih hj_lt.le) hβ _

/-- Every non-terminal outer iteration `j < J` in a trust-region trace strictly decreases `f`. -/
theorem IsTRFiniteSeq.strict_decrease_of_lt {ν : E → ℝ} {A : Set E} {f : E → ℝ} {α β Δ₀ : ℝ}
    {x₀ : E} {x : ℕ → E} {Δ : ℕ → ℝ} {J : ℕ} (hα : 0 < α) (hβ : 0 < β) (hΔ₀ : 0 < Δ₀)
    (hseq : IsTRFiniteSeq ν A f α β Δ₀ x₀ x Δ J) {j : ℕ} (hj : j < J) :
    f (x (j + 1)) < f (x j) := by
  rcases hseq.2.2.1 j hj with ⟨_, hstop, _, hne⟩
  exact hstop.lt_of_ne hα hβ (hseq.pos_radius_of_le hβ hΔ₀ j hj.le) hne

/-- Objective values along a finite trust-region trace are antitone (`j₁ ≤ j₂ ≤ J`). -/
theorem IsTRFiniteSeq.antitone_of_le {ν : E → ℝ} {A : Set E} {f : E → ℝ} {α β Δ₀ : ℝ} {x₀ : E}
    {x : ℕ → E} {Δ : ℕ → ℝ} {J : ℕ} (hα : 0 < α) (hβ : 0 < β) (hΔ₀ : 0 < Δ₀)
    (hseq : IsTRFiniteSeq ν A f α β Δ₀ x₀ x Δ J) {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) (h2J : j₂ ≤ J) :
    f (x j₂) ≤ f (x j₁) := by
  induction j₂ with
  | zero =>
    rw [Nat.eq_zero_of_le_zero h12]
  | succ m ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · have hmJ : m < J := Nat.lt_of_succ_le h2J
      exact (hseq.strict_decrease_of_lt hα hβ hΔ₀ hmJ).le.trans
        (ih (Nat.lt_succ_iff.mp hlt) hmJ.le)

/-- Strict objective decrease for `j₁ < j₂ ≤ J` along a finite trust-region trace. -/
theorem IsTRFiniteSeq.strict_decrease_lt_le {ν : E → ℝ} {A : Set E} {f : E → ℝ} {α β Δ₀ : ℝ}
    {x₀ : E} {x : ℕ → E} {Δ : ℕ → ℝ} {J : ℕ} (hα : 0 < α) (hβ : 0 < β) (hΔ₀ : 0 < Δ₀)
    (hseq : IsTRFiniteSeq ν A f α β Δ₀ x₀ x Δ J) {j₁ j₂ : ℕ} (h12 : j₁ < j₂) (h2J : j₂ ≤ J) :
    f (x j₂) < f (x j₁) :=
  (hseq.antitone_of_le hα hβ hΔ₀ (Nat.succ_le_of_lt h12) h2J).trans_lt
    (hseq.strict_decrease_of_lt hα hβ hΔ₀ (Nat.lt_of_lt_of_le h12 h2J))

/-- The terminal trust-region iterate satisfies `f (x J) ≤ f x₀`. -/
theorem IsTRFiniteSeq.le_init {ν : E → ℝ} {A : Set E} {f : E → ℝ} {α β Δ₀ : ℝ} {x₀ : E}
    {x : ℕ → E} {Δ : ℕ → ℝ} {J : ℕ} (hα : 0 < α) (hβ : 0 < β) (hΔ₀ : 0 < Δ₀)
    (hseq : IsTRFiniteSeq ν A f α β Δ₀ x₀ x Δ J) :
    f (x J) ≤ f x₀ := by
  rw [← hseq.1]
  exact hseq.antitone_of_le hα hβ hΔ₀ (Nat.zero_le J) le_rfl

/-- The terminal iterate of any finite trust-region trace is TR-critical for `A`. -/
theorem IsTRFiniteSeq.isTRCritical {ν : E → ℝ} {A : Set E} {f : E → ℝ} {α β Δ₀ : ℝ} {x₀ : E}
    {x : ℕ → E} {Δ : ℕ → ℝ} {J : ℕ} (hβ : 0 < β) (hΔ₀ : 0 < Δ₀)
    (hseq : IsTRFiniteSeq ν A f α β Δ₀ x₀ x Δ J) :
    IsTRCritical ν A f (x J) := by
  rcases hseq.2.2.2 with ⟨k, hstop⟩
  exact ⟨pgmTrialStep (Δ J) β k, pgmTrialStep_pos (hseq.pos_radius_of_le hβ hΔ₀ J le_rfl) hβ k,
    hstop.1⟩

/-- Universal finite termination bound: every finite trust-region trace on a finite set `A` has
`J < A.ncard`. -/
theorem IsTRFiniteSeq.lt_ncard {ν : E → ℝ} {A : Set E} (hAfin : A.Finite) {f : E → ℝ}
    {α β Δ₀ : ℝ} {x₀ : E} {x : ℕ → E} {Δ : ℕ → ℝ} {J : ℕ} (hx₀ : x₀ ∈ A)
    (hα : 0 < α) (hβ : 0 < β) (hΔ₀ : 0 < Δ₀)
    (hseq : IsTRFiniteSeq ν A f α β Δ₀ x₀ x Δ J) :
    J < A.ncard := by
  classical
  let mapIdx : Fin (J + 1) → hAfin.toFinset := fun i ↦
    ⟨x i.1, (hAfin.mem_toFinset).mpr (hseq.mem_of_le hx₀ i.1 (Nat.lt_succ_iff.mp i.2))⟩
  have hinj : Function.Injective mapIdx := fun i₁ i₂ heq ↦ by
    have hval : x i₁.1 = x i₂.1 := congrArg Subtype.val heq
    rcases lt_trichotomy i₁.1 i₂.1 with hlt | heqNat | hgt
    · have hflt := hseq.strict_decrease_lt_le hα hβ hΔ₀ hlt (Nat.lt_succ_iff.mp i₂.2)
      rw [hval] at hflt
      exact absurd hflt (lt_irrefl _)
    · exact Fin.ext heqNat
    · have hflt := hseq.strict_decrease_lt_le hα hβ hΔ₀ hgt (Nat.lt_succ_iff.mp i₁.2)
      rw [hval] at hflt
      exact absurd hflt (lt_irrefl _)
  have hcard : J + 1 ≤ hAfin.toFinset.card := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective mapIdx hinj
  rwa [← Set.ncard_eq_toFinset_card A hAfin] at hcard

private lemma exists_isTRInnerFirstStop_of_selector {ν : E → ℝ} {A : Set E}
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ ν (x - y)) (hν₀ : ν 0 = 0)
    (f : E → ℝ) (α β ΔPrev : ℝ) (hβ : β ∈ Set.Ioo 0 1) (hΔ : 0 < ΔPrev)
    {xPrev : E} (hx : xPrev ∈ A) (trSolve : E → ℝ → E)
    (htr : ∀ r : ℝ, 0 ≤ r → trSolve xPrev r ∈ trLinearStepSet ν A (gradient f xPrev) xPrev r) :
    ∃ k : ℕ, IsTRInnerFirstStop ν A f α β ΔPrev xPrev
      (trSolve xPrev (pgmTrialStep ΔPrev β k)) k := by
  classical
  let y : ℕ → E := fun i ↦ trSolve xPrev (pgmTrialStep ΔPrev β i)
  let P : ℕ → Prop := fun i ↦
    y i = xPrev ∨ SatisfiesPGSuffDecrease f α (pgmTrialStep ΔPrev β i) xPrev (y i) ∨
      (SatisfiesPGQualityRatio f α xPrev (y i) ∧ f (y i) < f xPrev)
  have hex : ∃ k : ℕ, P k := by
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (tendsto_pgmTrialStep_zero ΔPrev hβ.1.le hβ.2)) 1
      one_pos
    have hK_lt : pgmTrialStep ΔPrev β K < 1 := by
      have hd := hK K le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_pos (pgmTrialStep_pos hΔ hβ.1 K)] at hd
    have hset := trLinearStepSet_eq_singleton_of_sep hsep hν₀ (gradient f xPrev) hx
      (pgmTrialStep_pos hΔ hβ.1 K).le hK_lt
    have hyK : y K ∈ ({xPrev} : Set E) := by
      rw [← hset]
      exact htr _ (pgmTrialStep_pos hΔ hβ.1 K).le
    exact ⟨K, Or.inl (Set.mem_singleton_iff.mp hyK)⟩
  let k : ℕ := Nat.find hex
  refine ⟨k, htr _ (pgmTrialStep_pos hΔ hβ.1 k).le, Nat.find_spec hex, fun i hi ↦ ?_⟩
  have hnot := Nat.find_min hex hi
  simp only [P, not_or] at hnot
  exact ⟨y i, htr _ (pgmTrialStep_pos hΔ hβ.1 i).le, hnot.1, hnot.2.1, hnot.2.2⟩

/-- **Universal finite exact termination of the linearized trust-region method** across all TR
subproblem tie-breaking selectors `trSolve`: whenever `A` is finite and `ν`-separated
(`1 ≤ ν (x - y)` for distinct `x, y ∈ A`, `ν 0 = 0`), starting from `x₀ ∈ A` produces a finite
sequence `x 0, ..., x J` in `A` (`J < A.ncard`) with monotonically decreasing objective
`f (x J) ≤ f x₀` and terminal TR criticality. -/
theorem forall_selector_tr_finite_termination (ν : E → ℝ) {A : Set E} (hAfin : A.Finite)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ ν (x - y)) (hν₀ : ν 0 = 0)
    (f : E → ℝ) {x₀ : E} (hx₀ : x₀ ∈ A) {α β Δ₀ : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) (hΔ₀ : 0 < Δ₀)
    (trSolve : E → ℝ → E)
    (htr : ∀ x ∈ A, ∀ r : ℝ, 0 ≤ r → trSolve x r ∈ trLinearStepSet ν A (gradient f x) x r) :
    ∃ (J : ℕ) (x : ℕ → E) (Δ : ℕ → ℝ),
      J < A.ncard ∧
      IsTRFiniteSeq ν A f α β Δ₀ x₀ x Δ J ∧
      (∀ j ≤ J, x j ∈ A) ∧
      (∀ j < J, f (x (j + 1)) < f (x j)) ∧
      IsTRCritical ν A f (x J) ∧
      f (x J) ≤ f x₀ := by
  classical
  have haux : ∀ m : ℕ, ∀ (y₀ : E) (δ₀ : ℝ), y₀ ∈ A → 0 < δ₀ →
      ({y ∈ A | f y < f y₀}).ncard ≤ m →
      ∃ (J : ℕ) (x : ℕ → E) (Δ : ℕ → ℝ), IsTRFiniteSeq ν A f α β δ₀ y₀ x Δ J := by
    intro m
    induction m with
    | zero =>
      intro y₀ δ₀ hy₀ hδ₀ hm0
      obtain ⟨k, hstop⟩ :=
        exists_isTRInnerFirstStop_of_selector hsep hν₀ f α β δ₀ hβ hδ₀ hy₀ trSolve (htr y₀ hy₀)
      let y₁ := trSolve y₀ (pgmTrialStep δ₀ β k)
      have heq : y₁ = y₀ := by
        by_contra hne
        have hlt := hstop.lt_of_ne hα.1 hβ.1 hδ₀ hne
        have hpos : 0 < ({y ∈ A | f y < f y₀}).ncard :=
          (Set.ncard_pos (hAfin.subset (Set.sep_subset A _))).mpr ⟨y₁, hstop.mem_next, hlt⟩
        omega
      have hstop' : IsTRInnerFirstStop ν A f α β δ₀ y₀ y₀ k := by
        have heq' : trSolve y₀ (pgmTrialStep δ₀ β k) = y₀ := heq
        rwa [heq'] at hstop
      refine ⟨0, fun _ ↦ y₀, fun _ ↦ δ₀, rfl, rfl, fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
        ⟨k, hstop'⟩⟩
    | succ m ih =>
      intro y₀ δ₀ hy₀ hδ₀ hle_m
      obtain ⟨k, hstop⟩ :=
        exists_isTRInnerFirstStop_of_selector hsep hν₀ f α β δ₀ hβ hδ₀ hy₀ trSolve (htr y₀ hy₀)
      let y₁ := trSolve y₀ (pgmTrialStep δ₀ β k)
      by_cases heq : y₁ = y₀
      · have hstop' : IsTRInnerFirstStop ν A f α β δ₀ y₀ y₀ k := by
          have heq' : trSolve y₀ (pgmTrialStep δ₀ β k) = y₀ := heq
          rwa [heq'] at hstop
        refine ⟨0, fun _ ↦ y₀, fun _ ↦ δ₀, rfl, rfl, fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
          ⟨k, hstop'⟩⟩
      · have hlt : f y₁ < f y₀ := hstop.lt_of_ne hα.1 hβ.1 hδ₀ heq
        have hss : {y ∈ A | f y < f y₁} ⊂ {y ∈ A | f y < f y₀} := by
          refine ⟨fun y ⟨hyA, hy1⟩ ↦ ⟨hyA, hy1.trans hlt⟩, fun hrev ↦ ?_⟩
          have hy₁_mem : y₁ ∈ {y ∈ A | f y < f y₀} := ⟨hstop.mem_next, hlt⟩
          exact lt_irrefl _ (hrev hy₁_mem).2
        have hcard_lt : ({y ∈ A | f y < f y₁}).ncard < ({y ∈ A | f y < f y₀}).ncard :=
          Set.ncard_lt_ncard hss (hAfin.subset (Set.sep_subset A _))
        obtain ⟨J', x', Δ', hseq'⟩ := ih y₁ (pgmTrialStep δ₀ β k) hstop.mem_next
          (pgmTrialStep_pos hδ₀ hβ.1 k) (by omega)
        let x : ℕ → E := fun j ↦ match j with | 0 => y₀ | j + 1 => x' j
        let Δ : ℕ → ℝ := fun j ↦ match j with | 0 => δ₀ | j + 1 => Δ' j
        refine ⟨J' + 1, x, Δ, rfl, rfl, fun j hj ↦ ?_, ?_⟩
        · cases j with
          | zero => exact ⟨k, by simpa [x, Δ, hseq'.1] using hstop, hseq'.2.1,
              by simpa [x, hseq'.1] using heq⟩
          | succ j' => exact hseq'.2.2.1 j' (Nat.succ_lt_succ_iff.mp hj)
        · exact hseq'.2.2.2
  obtain ⟨J, x, Δ, hseq⟩ := haux ({y ∈ A | f y < f x₀}).ncard x₀ Δ₀ hx₀ hΔ₀ le_rfl
  exact ⟨J, x, Δ, hseq.lt_ncard hAfin hx₀ hα.1 hβ.1 hΔ₀, hseq, hseq.mem_of_le hx₀,
    fun j hj ↦ hseq.strict_decrease_of_lt hα.1 hβ.1 hΔ₀ hj, hseq.isTRCritical hβ.1 hΔ₀,
    hseq.le_init hα.1 hβ.1 hΔ₀⟩

private theorem exists_tr_finite_termination_of_intLattice {n : ℕ}
    (ν : EuclideanSpace ℝ (Fin n) → ℝ)
    (hsep : ∀ x ∈ intLattice n, ∀ y ∈ intLattice n, x ≠ y → 1 ≤ ν (x - y))
    (hν₀ : ν 0 = 0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : A ⊆ intLattice n) (hAcpt : IsCompact A) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ A)
    {α β Δ₀ : ℝ} (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) (hΔ₀ : 0 < Δ₀) :
    ∃ (J : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (Δ : ℕ → ℝ),
      J < A.ncard ∧
      IsTRFiniteSeq ν A f α β Δ₀ x₀ x Δ J ∧
      (∀ j ≤ J, x j ∈ A) ∧
      (∀ j < J, f (x (j + 1)) < f (x j)) ∧
      IsTRCritical ν A f (x J) ∧
      f (x J) ≤ f x₀ := by
  classical
  have hAfin : A.Finite := finite_intLattice_subset_of_isCompact hA hAcpt
  let trSolve : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) := fun x r ↦
    if h : x ∈ A ∧ 0 ≤ r then
      (nonempty_trLinearStepSet_of_finite hAfin (gradient f x) h.1 (hν₀ ▸ h.2)).some
    else x₀
  have htr : ∀ x ∈ A, ∀ r : ℝ, 0 ≤ r →
      trSolve x r ∈ trLinearStepSet ν A (gradient f x) x r := fun x hx r hr ↦ by
    have hmem :=
      (nonempty_trLinearStepSet_of_finite hAfin (gradient f x) hx (hν₀ ▸ hr)).some_mem
    have heq : trSolve x r =
        (nonempty_trLinearStepSet_of_finite hAfin (gradient f x) hx (hν₀ ▸ hr)).some := by
      dsimp only [trSolve]
      split_ifs with h
      · rfl
      · exact absurd ⟨hx, hr⟩ h
    rwa [heq]
  exact forall_selector_tr_finite_termination ν hAfin
    (fun x hx y hy hne ↦ hsep x (hA hx) y (hA hy) hne) hν₀ f hx₀ hα hβ hΔ₀ trSolve htr

/-- Finite exact termination of the linearized `ℓ₁` trust-region method on any compact
integer-lattice subset `A ⊆ ℤⁿ`. -/
theorem exists_tr_l1_finite_termination {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : A ⊆ intLattice n) (hAcpt : IsCompact A) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ A)
    {α β Δ₀ : ℝ} (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) (hΔ₀ : 0 < Δ₀) :
    ∃ (J : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (Δ : ℕ → ℝ),
      J < A.ncard ∧
      IsTRFiniteSeq l1Norm A f α β Δ₀ x₀ x Δ J ∧
      (∀ j ≤ J, x j ∈ A) ∧
      (∀ j < J, f (x (j + 1)) < f (x j)) ∧
      IsTRCritical l1Norm A f (x J) ∧
      f (x J) ≤ f x₀ :=
  exists_tr_finite_termination_of_intLattice l1Norm
    (fun _ hx _ hy ↦ one_le_l1Norm_of_mem_intLattice_ne hx hy)
    (l1Norm_zero n) f hA hAcpt hx₀ hα hβ hΔ₀

/-- Finite exact termination of the linearized `ℓ_∞` trust-region method on any compact
integer-lattice subset `A ⊆ ℤⁿ`. -/
theorem exists_tr_linfty_finite_termination {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : A ⊆ intLattice n) (hAcpt : IsCompact A) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ A)
    {α β Δ₀ : ℝ} (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) (hΔ₀ : 0 < Δ₀) :
    ∃ (J : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (Δ : ℕ → ℝ),
      J < A.ncard ∧
      IsTRFiniteSeq linftyNorm A f α β Δ₀ x₀ x Δ J ∧
      (∀ j ≤ J, x j ∈ A) ∧
      (∀ j < J, f (x (j + 1)) < f (x j)) ∧
      IsTRCritical linftyNorm A f (x J) ∧
      f (x J) ≤ f x₀ :=
  exists_tr_finite_termination_of_intLattice linftyNorm
    (fun _ hx _ hy ↦ one_le_linftyNorm_of_mem_intLattice_ne hx hy)
    (linftyNorm_zero n) f hA hAcpt hx₀ hα hβ hΔ₀

/-- **Sharpness witness for `SatisfiesPGQualityRatio` in trust-region steps**: unlike projected
gradient steps (where `SatisfiesPGQualityRatio` implies `SatisfiesPGSuffDecrease`), a moving TR
step `xNext ≠ xPrev` in `trLinearStepSet` can satisfy `SatisfiesPGQualityRatio` without strict
objective decrease (`f xNext = f xPrev`) when the linear model attains a zero-slope tie
(`⟪∇f(xPrev), xPrev - xNext⟫ = 0`). -/
theorem exists_tr_qualityRatio_nondecreasing_witness :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (xPrev xNext : EuclideanSpace ℝ (Fin 2)),
      A ⊆ binarySet 2 ∧ A.Finite ∧ ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f ∧
      ContDiff ℝ 1 f ∧ xPrev ∈ A ∧ xNext ∈ A ∧ xNext ≠ xPrev ∧
      xNext ∈ trLinearStepSet l1Norm A (gradient f xPrev) xPrev 1 ∧
      SatisfiesPGQualityRatio f (1 / 2) xPrev xNext ∧
      ¬ SatisfiesPGSuffDecrease f (1 / 2) 1 xPrev xNext ∧
      f xNext = f xPrev := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {x₀, e₁}
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (z 0) ^ 2
  have hx₀A : x₀ ∈ A := Or.inl rfl
  have he₁A : e₁ ∈ A := Or.inr rfl
  have hA_bin : A ⊆ binarySet 2 := fun z hz ↦ by
    rcases hz with rfl | rfl <;> exact mem_binarySet_iff.mpr fun i ↦ by
      fin_cases i <;> simp [x₀, e₁]
  have hAfin : A.Finite := (Set.finite_singleton e₁).insert x₀
  have hconv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp [f, smul_eq_mul]
    nlinarith [sq_nonneg (x 0 - y 0), mul_nonneg ha hb]
  let coord : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  have hcont : ContDiff ℝ 1 f := coord.contDiff.pow 2
  have hdiff : Differentiable ℝ f := coord.differentiable.pow 2
  have hgrad0 : gradient f x₀ = 0 := by
    have hderiv0 : HasFDerivAt f (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x₀ := by
      have hp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) coord x₀ := coord.hasFDerivAt
      have hmul : HasFDerivAt f ((2 * x₀ 0) • coord) x₀ := by
        simpa [f, two_mul, add_smul] using hp.pow 2
      refine hmul.congr_fderiv ?_
      ext v
      simp [x₀]
    exact (hasGradientAt_iff_hasFDerivAt.mpr (by simpa using hderiv0)).gradient
  have hl1 : l1Norm (e₁ - x₀) ≤ 1 := by
    rw [l1Norm_def, Fin.sum_univ_two]
    simp [x₀, e₁]
  have htr : e₁ ∈ trLinearStepSet l1Norm A (gradient f x₀) x₀ 1 := by
    refine ⟨⟨he₁A, hl1⟩, fun y _ ↦ ?_⟩
    simp [hgrad0]
  have hne : e₁ ≠ x₀ := fun h ↦ by
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h
    simp [x₀, e₁] at h1
  have hqual : SatisfiesPGQualityRatio f (1 / 2) x₀ e₁ := by
    rw [satisfiesPGQualityRatio_iff, hgrad0, inner_zero_left, mul_zero, sub_zero]
    simp [f, x₀, e₁]
  have hnotsuff : ¬ SatisfiesPGSuffDecrease f (1 / 2) 1 x₀ e₁ := by
    rw [satisfiesPGSuffDecrease_iff]
    have hn : ‖e₁ - x₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [x₀, e₁]
    rw [hn]
    have hfx₀ : f x₀ = 0 := by simp [f, x₀]
    have hfe₁ : f e₁ = 0 := by simp [f, e₁]
    rw [hfx₀, hfe₁]
    norm_num
  exact ⟨A, f, x₀, e₁, hA_bin, hAfin, hconv, hdiff, hcont, hx₀A, he₁A, hne, htr, hqual, hnotsuff,
    by simp [f, x₀, e₁]⟩

/-- **Concrete binary `ℓ₁` trust-region improvement witness** (`Fin 2`): on
`A = {0, e₀} ⊆ {0, 1}²` with `f(x) = (x₀ - 1)²`, starting from `x₀ = 0` (`f(0) = 1`),
the linearized `ℓ₁` TR method with `α = 1/2, β = 1/2, Δ₀ = 1` moves to the global minimizer
`e₀` (`f(e₀) = 0 < 1`) in `J = 1` iteration and terminates as a TR-critical point. -/
theorem exists_tr_binary_improvement_witness :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (x : ℕ → EuclideanSpace ℝ (Fin 2)) (Δ : ℕ → ℝ),
      A ⊆ binarySet 2 ∧ A.Finite ∧ x₀ ∈ A ∧
      ContDiff ℝ 1 f ∧
      IsTRFiniteSeq l1Norm A f (1 / 2) (1 / 2) 1 x₀ x Δ 1 ∧
      IsTRCritical l1Norm A f (x 1) ∧ f (x 1) < f x₀ := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := 0
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {p₀, e₀}
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (z 0 - 1) ^ 2
  have hp₀A : p₀ ∈ A := Or.inl rfl
  have he₀A : e₀ ∈ A := Or.inr rfl
  have hA_bin : A ⊆ binarySet 2 := fun z hz ↦ by
    rcases hz with rfl | rfl <;> exact mem_binarySet_iff.mpr fun i ↦ by
      fin_cases i <;> simp [p₀, e₀]
  have hA_fin : A.Finite := (Set.finite_singleton e₀).insert p₀
  let c₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  have hf_cont : ContDiff ℝ 1 f := (c₀.contDiff.sub contDiff_const).pow 2
  have hgrad (z : EuclideanSpace ℝ (Fin 2)) : gradient f z = (2 * (z 0 - 1)) • e₀ := by
    have hp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 - 1) c₀ z :=
      (c₀.hasFDerivAt.sub (hasFDerivAt_const (1 : ℝ) z)).congr_fderiv (sub_zero c₀)
    have hmul : HasFDerivAt f ((2 * (z 0 - 1)) • c₀) z :=
      (hp.mul hp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by simp [f, sq])
        |>.congr_fderiv (by ext v; simp [two_mul, add_smul])
    have hgradAt : HasGradientAt f ((2 * (z 0 - 1)) • e₀) z := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hmul using 1
      ext v
      simp [c₀, PiLp.inner_apply, e₀]
    exact hgradAt.gradient
  have hgrad_p₀ : gradient f p₀ = (-2 : ℝ) • e₀ := by
    rw [hgrad p₀]
    simp [p₀]
  have hgrad_e₀ : gradient f e₀ = 0 := by
    rw [hgrad e₀]
    simp [e₀]
  have he₀_tr : e₀ ∈ trLinearStepSet l1Norm A (gradient f p₀) p₀ 1 := by
    have hl1 : l1Norm (e₀ - p₀) ≤ 1 := by
      rw [l1Norm_def, Fin.sum_univ_two]
      simp [p₀, e₀]
    refine ⟨⟨he₀A, hl1⟩, fun y hy ↦ ?_⟩
    rw [hgrad_p₀, real_inner_smul_left, real_inner_smul_left]
    have hinn (w : EuclideanSpace ℝ (Fin 2)) : ⟪e₀, w⟫_ℝ = w 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [e₀]
    rw [hinn e₀, hinn y]
    rcases hy.1 with rfl | rfl <;> simp [p₀, e₀]
  have hsuff : SatisfiesPGSuffDecrease f (1 / 2) 1 p₀ e₀ := by
    rw [satisfiesPGSuffDecrease_iff]
    have hnorm : ‖e₀ - p₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [p₀, e₀]
    rw [hnorm]
    simp [f, p₀, e₀]
    norm_num
  have hne : e₀ ≠ p₀ := fun h ↦ by
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    simp [p₀, e₀] at h0
  have he₀_self : e₀ ∈ trLinearStepSet l1Norm A (gradient f e₀) e₀ 1 := by
    refine ⟨⟨he₀A, by simp⟩, fun y _ ↦ ?_⟩
    simp [hgrad_e₀]
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun j ↦ if j = 0 then p₀ else e₀
  let ΔSeq : ℕ → ℝ := fun _ ↦ 1
  have hseq : IsTRFiniteSeq l1Norm A f (1 / 2) (1 / 2) 1 p₀ xSeq ΔSeq 1 := by
    refine ⟨rfl, rfl, fun j hj ↦ ?_, ?_⟩
    · have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      refine ⟨0, ⟨by simpa [xSeq, ΔSeq] using he₀_tr,
        Or.inr (Or.inl (by simpa [xSeq, ΔSeq] using hsuff)),
        fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩, by simp [ΔSeq], by simpa [xSeq] using hne⟩
    · refine ⟨0, by simpa [xSeq, ΔSeq] using he₀_self, Or.inl rfl,
        fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  refine ⟨A, f, p₀, xSeq, ΔSeq, hA_bin, hA_fin, hp₀A, hf_cont, hseq,
    hseq.isTRCritical (by norm_num) one_pos, ?_⟩
  change f e₀ < f p₀
  simp [f, p₀, e₀]

end TrustRegionSubproblem

end Papers.arxiv_2511_00520
