module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Tent, "On universal-homogeneous
   hyperbolic graphs and spaces and their isometry groups", arXiv:2502.14813,
   https://arxiv.org/abs/2502.14813, DOI: https://doi.org/10.1112/blms.70307. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ProjectionComplex.QuasiTree
public import Papers.arxiv_2502_14813.ProjectionSubspaces

/-!
# Projection Complex Axioms and Quasi-Tree of $\delta$-Closed Subspaces

Formalizes the second part of Section 4 of Katrin Tent, *On
universal-homogeneous hyperbolic graphs and spaces and their isometry groups* (`arXiv:2502.14813`),
connecting pairwise disjoint families of $\delta$-closed subsets ($\delta > 0$) to the
Bestvina--Bromberg--Fujiwara projection system `Metric.IsBBFProjection` and metric quasi-tree of
spaces `Metric.QuasiTreeOfSpaces`:

1. **Counterexample at threshold $\delta$ (`counterexample_pc4_at_delta`)**: for every $\delta > 0$,
   a countable Gromov $\delta$-hyperbolic metric space on `Fin 4 ⊕ (ℕ × Fin 3)` admits a pairwise
   disjoint family of $\delta$-closed subsets $(F_i)$ with
   $d_{F_{\mathrm{inr}\,n}}^\pi(F_{\mathrm{inl}\,0}, F_{\mathrm{inl}\,1}) = \frac{6}{5}\delta >
   \delta$ for every $n \in \mathbb{N}$, refuting `(PC 4)` and `Metric.IsBBFProjection δ` at the
   uncalibrated threshold $\delta$.
2. **Repaired projection axioms and BBF quasi-tree (`projection_axioms_repaired`,
   `isBBFProjection_of_deltaClosedFamily`, `deltaClosedQuasiTreeMetricSpace`)**: Behrstock's
   inequality holds with sharp constant $2\delta$ (`behrstock_two_mul_delta`), and at threshold
   $6\delta$ the set of intermediate pieces has size bounded by
   $\lfloor d(F_i, F_k) / \delta \rfloor$ (`finite_projDist_gt_six_mul_delta`,
   `card_le_floor_setDist_div`). Consequently, every pairwise disjoint family of $\delta$-closed
   subsets ($\delta > 0$) satisfies `Metric.IsBBFProjection (6 * δ)`, endowing
   `Metric.QuasiTreeOfSpaces` with a canonical `MetricSpace` structure, witnessed concretely on the
   infinite integer-interval family `intIntervalFamily` in $\mathbb{R}$.

## Main declarations

- `counterexample_pc4_at_delta`
- `behrstock_two_mul_delta`, `finite_projDist_gt_six_mul_delta`, `card_le_floor_setDist_div`,
  `card_toFinset_projDist_gt_six_mul_delta_le`, `projection_axioms_repaired`
- `isBBFProjection_of_deltaClosedFamily`, `deltaClosedQuasiTreeMetricSpace`,
  `deltaClosedQuasiTreeMetricSpace_def`
- `intIntervalFamily`, `isDeltaClosed_intIntervalFamily`, `pairwise_disjoint_intIntervalFamily`,
  `isBBFProjection_intIntervalFamily`

## Source correspondence

- `hyperbolicUrysohn.tex`:
  `\label{prop:projection axioms}` and the introductory Section 4 quasi-tree retrieval claim.

## Formalization Notes

- `\label{prop:projection axioms}` (`hyperbolicUrysohn.tex:570-593`): `(PC 4)` does not hold at
  threshold $\delta$ in Gromov $\delta$-hyperbolic spaces (`counterexample_pc4_at_delta`); the
  repaired Behrstock constant is $2\delta$ and finiteness with bound
  $\le \lfloor d(X, Z) / \delta \rfloor$ holds above $6\delta$ (`projection_axioms_repaired`,
  `isBBFProjection_of_deltaClosedFamily`). See `README.md#formalization-notes`.
-/

@[expose] public section

open Metric Set

namespace Papers.arxiv_2502_14813

/-! ### Infinite Counterexample to `(PC 4)` at Threshold $\delta$ -/

section PC4Counterexample

private def pc4F : Fin 4 ⊕ (ℕ × Fin 3) → ℕ
  | Sum.inl 0 => 0
  | Sum.inl 1 => 3
  | Sum.inl 2 => 13
  | Sum.inl 3 => 16
  | Sum.inr (_, 0) => 5
  | Sum.inr (_, 1) => 8
  | Sum.inr (_, 2) => 11

private def pc4Depth : Fin 4 ⊕ (ℕ × Fin 3) → ℕ
  | Sum.inl 0 => 0
  | Sum.inl 1 => 3
  | Sum.inl 2 => 3
  | Sum.inl 3 => 0
  | Sum.inr (_, 0) => 5
  | Sum.inr (_, 1) => 2
  | Sum.inr (_, 2) => 5

private lemma pc4Depth_le_five (p : Fin 4 ⊕ (ℕ × Fin 3)) : pc4Depth p ≤ 5 := by
  rcases p with i | ⟨_, k⟩
  · fin_cases i <;> decide
  · fin_cases k <;> simp [pc4Depth]

private def pc4Overlap (p q : Fin 4 ⊕ (ℕ × Fin 3)) : ℕ :=
  if p = q then pc4Depth p
  else match p, q with
    | Sum.inr (n, _), Sum.inr (m, _) => if n = m then 2 else 0
    | _, _ => 0

private lemma pc4Overlap_self (p : Fin 4 ⊕ (ℕ × Fin 3)) : pc4Overlap p p = pc4Depth p := by
  simp [pc4Overlap]

private lemma pc4Overlap_comm (p q : Fin 4 ⊕ (ℕ × Fin 3)) : pc4Overlap p q = pc4Overlap q p := by
  by_cases hpq : p = q
  · subst hpq; rfl
  · have hqp : q ≠ p := Ne.symm hpq
    simp only [pc4Overlap, hpq, hqp, ↓reduceIte]
    rcases p with _ | ⟨n, _⟩ <;> rcases q with _ | ⟨m, _⟩ <;> simp [eq_comm]

private lemma pc4Overlap_le_left (p q : Fin 4 ⊕ (ℕ × Fin 3)) : pc4Overlap p q ≤ pc4Depth p := by
  by_cases hpq : p = q
  · subst hpq; simp [pc4Overlap]
  · simp only [pc4Overlap, hpq, ↓reduceIte]
    rcases p with i | ⟨n, k⟩ <;> rcases q with j | ⟨m, l⟩
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · dsimp only
      split_ifs
      · fin_cases k <;> simp [pc4Depth]
      · exact Nat.zero_le _

private lemma min_pc4Overlap_le (p q r : Fin 4 ⊕ (ℕ × Fin 3)) :
    min (pc4Overlap p q) (pc4Overlap q r) ≤ pc4Overlap p r := by
  by_cases hpq : p = q
  · subst hpq; exact min_le_right _ _
  · by_cases hqr : q = r
    · subst hqr; exact min_le_left _ _
    · by_cases hpr : p = r
      · subst hpr; exact (min_le_left _ _).trans ((pc4Overlap_le_left p q).trans_eq
          (pc4Overlap_self p).symm)
      · simp only [pc4Overlap, hpq, hqr, hpr, ↓reduceIte]
        rcases p with _ | ⟨n, _⟩ <;> rcases q with _ | ⟨m, _⟩ <;> rcases r with _ | ⟨l, _⟩ <;> simp
        split_ifs <;> omega

private def pc4TreeNatDist (p q : Fin 4 ⊕ (ℕ × Fin 3)) : ℕ :=
  pc4Depth p + pc4Depth q - 2 * pc4Overlap p q

private lemma pc4TreeNatDist_eq (p q : Fin 4 ⊕ (ℕ × Fin 3)) :
    pc4TreeNatDist p q = pc4Depth p + pc4Depth q - 2 * pc4Overlap p q := rfl

private lemma two_mul_pc4Overlap_le (p q : Fin 4 ⊕ (ℕ × Fin 3)) :
    2 * pc4Overlap p q ≤ pc4Depth p + pc4Depth q := by
  have h1 := pc4Overlap_le_left p q
  have h2 := pc4Overlap_comm p q ▸ pc4Overlap_le_left q p
  omega

private lemma pc4TreeNatDist_self (p : Fin 4 ⊕ (ℕ × Fin 3)) : pc4TreeNatDist p p = 0 := by
  rw [pc4TreeNatDist_eq, pc4Overlap_self]; omega

private lemma pc4TreeNatDist_comm (p q : Fin 4 ⊕ (ℕ × Fin 3)) :
    pc4TreeNatDist p q = pc4TreeNatDist q p := by
  rw [pc4TreeNatDist_eq, pc4TreeNatDist_eq, pc4Overlap_comm, add_comm]

private lemma pc4TreeNatDist_le_ten (p q : Fin 4 ⊕ (ℕ × Fin 3)) : pc4TreeNatDist p q ≤ 10 := by
  have hp := pc4Depth_le_five p; have hq := pc4Depth_le_five q
  rw [pc4TreeNatDist_eq]; omega

private lemma pc4TreeNatDist_triangle (p q r : Fin 4 ⊕ (ℕ × Fin 3)) :
    pc4TreeNatDist p r ≤ pc4TreeNatDist p q + pc4TreeNatDist q r := by
  have h12 := pc4Overlap_le_left p q
  have h21 := pc4Overlap_comm p q ▸ pc4Overlap_le_left q p
  have h23 := pc4Overlap_le_left q r
  have h32 := pc4Overlap_comm q r ▸ pc4Overlap_le_left r q
  have hu := min_pc4Overlap_le p q r
  simp only [pc4TreeNatDist_eq]; omega

private lemma pc4TreeNatDist_four_point (p₁ p₂ p₃ p₄ : Fin 4 ⊕ (ℕ × Fin 3)) :
    pc4TreeNatDist p₁ p₃ + pc4TreeNatDist p₂ p₄ ≤
      max (pc4TreeNatDist p₁ p₂ + pc4TreeNatDist p₃ p₄)
        (pc4TreeNatDist p₁ p₄ + pc4TreeNatDist p₂ p₃) := by
  have h12 := two_mul_pc4Overlap_le p₁ p₂
  have h34 := two_mul_pc4Overlap_le p₃ p₄
  have h14 := two_mul_pc4Overlap_le p₁ p₄
  have h23 := two_mul_pc4Overlap_le p₂ p₃
  have h13 := two_mul_pc4Overlap_le p₁ p₃
  have h24 := two_mul_pc4Overlap_le p₂ p₄
  have hu1 := min_pc4Overlap_le p₁ p₂ p₃
  have hu2 := pc4Overlap_comm p₄ p₃ ▸ min_pc4Overlap_le p₁ p₄ p₃
  have hu3 := pc4Overlap_comm p₂ p₁ ▸ min_pc4Overlap_le p₂ p₁ p₄
  have hu4 := min_pc4Overlap_le p₂ p₃ p₄
  simp only [pc4TreeNatDist_eq]; omega

private def pc4NatDist (p q : Fin 4 ⊕ (ℕ × Fin 3)) : ℕ :=
  max ((pc4F p - pc4F q) + (pc4F q - pc4F p)) (pc4TreeNatDist p q)

private lemma pc4NatDist_self (p : Fin 4 ⊕ (ℕ × Fin 3)) : pc4NatDist p p = 0 := by
  simp [pc4NatDist, pc4TreeNatDist_self]

private lemma pc4NatDist_comm (p q : Fin 4 ⊕ (ℕ × Fin 3)) : pc4NatDist p q = pc4NatDist q p := by
  simp only [pc4NatDist, pc4TreeNatDist_comm, add_comm]

private lemma pc4NatDist_triangle (p q r : Fin 4 ⊕ (ℕ × Fin 3)) :
    pc4NatDist p r ≤ pc4NatDist p q + pc4NatDist q r := by
  have ht := pc4TreeNatDist_triangle p q r
  simp only [pc4NatDist]; omega

private lemma pc4NatDist_eq_zero {p q : Fin 4 ⊕ (ℕ × Fin 3)} (h : pc4NatDist p q = 0) : p = q := by
  have hf : (pc4F p - pc4F q) + (pc4F q - pc4F p) = 0 := by
    have := (le_max_left _ (pc4TreeNatDist p q)).trans h.le; omega
  have ht : pc4TreeNatDist p q = 0 := by
    have := (le_max_right ((pc4F p - pc4F q) + (pc4F q - pc4F p)) _).trans h.le; omega
  have hfeq : pc4F p = pc4F q := by omega
  rcases p with i | ⟨n, k⟩ <;> rcases q with j | ⟨m, l⟩
  · fin_cases i <;> fin_cases j <;> simp [pc4F] at hfeq ⊢
  · fin_cases i <;> fin_cases l <;> simp [pc4F] at hfeq
  · fin_cases k <;> fin_cases j <;> simp [pc4F] at hfeq
  · fin_cases k <;> fin_cases l <;> simp [pc4F] at hfeq
    all_goals
      by_cases hnm : n = m
      · subst hnm; rfl
      · simp [pc4TreeNatDist_eq, pc4Depth, pc4Overlap, hnm] at ht

private structure PC4TreeWrap where
  val : Fin 4 ⊕ (ℕ × Fin 3)

@[instance_reducible]
private noncomputable def pc4TreePseudoMetric {δ : ℝ} (hδ : 0 < δ) :
    PseudoMetricSpace PC4TreeWrap where
  dist p q := (δ / 5) * (pc4TreeNatDist p.val q.val : ℝ)
  dist_self p := by simp [pc4TreeNatDist_self]
  dist_comm p q := by simp only [pc4TreeNatDist_comm]
  dist_triangle p q r := by
    have hR : (pc4TreeNatDist p.val r.val : ℝ) ≤
        (pc4TreeNatDist p.val q.val : ℝ) + (pc4TreeNatDist q.val r.val : ℝ) := by
      exact_mod_cast pc4TreeNatDist_triangle p.val q.val r.val
    have := hδ.le; nlinarith

@[instance_reducible]
private noncomputable def pc4MetricSpace {δ : ℝ} (hδ : 0 < δ) :
    MetricSpace (Fin 4 ⊕ (ℕ × Fin 3)) where
  dist p q := (δ / 5) * (pc4NatDist p q : ℝ)
  dist_self p := by simp [pc4NatDist_self]
  dist_comm p q := by simp only [pc4NatDist_comm]
  dist_triangle p q r := by
    have hR : (pc4NatDist p r : ℝ) ≤ (pc4NatDist p q : ℝ) + (pc4NatDist q r : ℝ) := by
      exact_mod_cast pc4NatDist_triangle p q r
    have := hδ.le; nlinarith
  eq_of_dist_eq_zero {p q} h :=
    pc4NatDist_eq_zero (Nat.cast_eq_zero.mp ((mul_eq_zero.mp h).elim (fun hs ↦ by linarith) id))

private lemma pc4_abs_sub_eq (m n : ℕ) :
    ((m - n + (n - m) : ℕ) : ℝ) = dist (m : ℝ) (n : ℝ) := by
  rw [Real.dist_eq]
  rcases le_total m n with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

private lemma isDeltaHyperbolic_pc4 {δ : ℝ} (hδ : 0 < δ) :
    @Metric.IsDeltaHyperbolic (Fin 4 ⊕ (ℕ × Fin 3)) (pc4MetricSpace hδ).toPseudoMetricSpace δ := by
  let _ : MetricSpace (Fin 4 ⊕ (ℕ × Fin 3)) := pc4MetricSpace hδ
  let _ : PseudoMetricSpace PC4TreeWrap := pc4TreePseudoMetric hδ
  have hs : 0 < δ / 5 := by linarith
  have hT0 : Metric.IsDeltaHyperbolic PC4TreeWrap 0 := by
    rw [Metric.isDeltaHyperbolic_iff_four_point]
    refine ⟨le_rfl, fun p₁ p₂ p₃ p₄ ↦ ?_⟩
    have hR : (pc4TreeNatDist p₁.val p₃.val : ℝ) + (pc4TreeNatDist p₂.val p₄.val : ℝ) ≤
        max ((pc4TreeNatDist p₁.val p₂.val : ℝ) + (pc4TreeNatDist p₃.val p₄.val : ℝ))
          ((pc4TreeNatDist p₁.val p₄.val : ℝ) + (pc4TreeNatDist p₂.val p₃.val : ℝ)) := by
      exact_mod_cast pc4TreeNatDist_four_point p₁.val p₂.val p₃.val p₄.val
    change (δ / 5) * _ + (δ / 5) * _ ≤ max ((δ / 5) * _ + (δ / 5) * _)
      ((δ / 5) * _ + (δ / 5) * _) + 2 * 0
    have hmul := mul_le_mul_of_nonneg_left hR hs.le
    rw [mul_add, mul_max_of_nonneg _ _ hs.le, mul_add, mul_add] at hmul; linarith
  have hProd : Metric.IsDeltaHyperbolic (ℝ × PC4TreeWrap) δ :=
    isDeltaHyperbolic_prod_of_zero_of_dist_le hδ.le Metric.isDeltaHyperbolic_real_zero hT0
      fun p q ↦ by
        have h10 : (pc4TreeNatDist p.val q.val : ℝ) ≤ 10 := by
          exact_mod_cast pc4TreeNatDist_le_ten p.val q.val
        change (δ / 5) * (pc4TreeNatDist p.val q.val : ℝ) ≤ 2 * δ; nlinarith
  have hisom : Isometry (fun p : Fin 4 ⊕ (ℕ × Fin 3) ↦
      (((δ / 5) * (pc4F p : ℝ) : ℝ), (⟨p⟩ : PC4TreeWrap))) :=
    Isometry.of_dist_eq fun p q ↦ by
      rw [Prod.dist_eq]
      have h1 : dist ((δ / 5) * (pc4F p : ℝ)) ((δ / 5) * (pc4F q : ℝ)) =
          (δ / 5) * (((pc4F p - pc4F q) + (pc4F q - pc4F p) : ℕ) : ℝ) := by
        rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hs, ← Real.dist_eq, pc4_abs_sub_eq]
      change max (dist ((δ / 5) * (pc4F p : ℝ)) ((δ / 5) * (pc4F q : ℝ)))
        ((δ / 5) * (pc4TreeNatDist p q : ℝ)) = (δ / 5) * (pc4NatDist p q : ℝ)
      rw [h1, ← mul_max_of_nonneg _ _ hs.le]; simp only [pc4NatDist, Nat.cast_max]
  exact hisom.isDeltaHyperbolic hProd

private lemma pc4NatDist_inl_inl (i j : Fin 4) :
    pc4NatDist (Sum.inl i) (Sum.inl j) =
      ![![0, 3, 13, 16], ![3, 0, 10, 13], ![13, 10, 0, 3], ![16, 13, 3, 0]] i j := by
  fin_cases i <;> fin_cases j <;> decide

private lemma pc4NatDist_inl_inr (i : Fin 4) (n : ℕ) (k : Fin 3) :
    pc4NatDist (Sum.inl i) (Sum.inr (n, k)) =
      ![![5, 8, 11], ![8, 5, 8], ![8, 5, 8], ![11, 8, 5]] i k := by
  fin_cases i <;> fin_cases k <;> simp [pc4NatDist, pc4F, pc4TreeNatDist_eq, pc4Depth, pc4Overlap]

private lemma pc4NatDist_inr_inl (n : ℕ) (k : Fin 3) (i : Fin 4) :
    pc4NatDist (Sum.inr (n, k)) (Sum.inl i) =
      ![![5, 8, 11], ![8, 5, 8], ![8, 5, 8], ![11, 8, 5]] i k := by
  rw [pc4NatDist_comm, pc4NatDist_inl_inr]

private lemma pc4NatDist_inr_inr_eq (n : ℕ) (k l : Fin 3) :
    pc4NatDist (Sum.inr (n, k)) (Sum.inr (n, l)) =
      ![![0, 3, 6], ![3, 0, 3], ![6, 3, 0]] k l := by
  fin_cases k <;> fin_cases l <;> simp [pc4NatDist, pc4F, pc4TreeNatDist_eq, pc4Depth, pc4Overlap]

private lemma pc4NatDist_inr_inr_ne {n m : ℕ} (hnm : n ≠ m) (k l : Fin 3) :
    pc4NatDist (Sum.inr (n, k)) (Sum.inr (m, l)) =
      ![![10, 7, 10], ![7, 4, 7], ![10, 7, 10]] k l := by
  fin_cases k <;> fin_cases l <;>
    simp [pc4NatDist, pc4F, pc4TreeNatDist_eq, pc4Depth, pc4Overlap, hnm]

/-- Infinite counterexample to `(PC 4)` at threshold $\delta$: for every $\delta > 0$, there is a
countable Gromov $\delta$-hyperbolic metric space on `Fin 4 ⊕ (ℕ × Fin 3)` and a pairwise disjoint
family `F : Fin 2 ⊕ ℕ → Set (Fin 4 ⊕ (ℕ × Fin 3))` of $\delta$-closed subsets such that
$d_{F(\mathrm{inr}\,n)}^\pi(F(\mathrm{inl}\,0), F(\mathrm{inl}\,1)) = \frac{6}{5}\delta > \delta$
for every $n \in \mathbb{N}$. Consequently, the set of pieces with projection distance $> \delta$
is infinite and the family fails `Metric.IsBBFProjection δ`. -/
theorem counterexample_pc4_at_delta {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M : MetricSpace (Fin 4 ⊕ (ℕ × Fin 3)))
      (F : Fin 2 ⊕ ℕ → Set (Fin 4 ⊕ (ℕ × Fin 3))),
      @Metric.IsDeltaHyperbolic _ M.toPseudoMetricSpace δ ∧
      Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
      ∃ hF : ∀ i, @IsDeltaClosed _ M.toPseudoMetricSpace δ (F i),
        (∀ n : ℕ, @projDist _ M.toPseudoMetricSpace (F (Sum.inr n))
          (hF (Sum.inr n)).isGated (F (Sum.inl 0)) (F (Sum.inl 1)) = 6 / 5 * δ) ∧
        {i : Fin 2 ⊕ ℕ | i ≠ Sum.inl 0 ∧ i ≠ Sum.inl 1 ∧
          δ < @projDist _ M.toPseudoMetricSpace (F i) (hF i).isGated
            (F (Sum.inl 0)) (F (Sum.inl 1))}.Infinite ∧
        ¬ @Metric.IsBBFProjection (Fin 2 ⊕ ℕ) (fun i ↦ F i)
            (fun i ↦ (@Subtype.metricSpace _ (fun p ↦ p ∈ F i) M).toPseudoMetricSpace) δ
            (fun i j ↦ (Subtype.val : F i → Fin 4 ⊕ (ℕ × Fin 3)) ⁻¹'
              @gateImage _ M.toPseudoMetricSpace (F i) (hF i).isGated (F j)) := by
  let M : MetricSpace (Fin 4 ⊕ (ℕ × Fin 3)) := pc4MetricSpace hδ
  let F : Fin 2 ⊕ ℕ → Set (Fin 4 ⊕ (ℕ × Fin 3))
    | Sum.inl 0 => {Sum.inl 0, Sum.inl 1}
    | Sum.inl 1 => {Sum.inl 2, Sum.inl 3}
    | Sum.inr n => {Sum.inr (n, 0), Sum.inr (n, 1), Sum.inr (n, 2)}
  have hdist_eq : ∀ p q : Fin 4 ⊕ (ℕ × Fin 3), dist p q = (δ / 5) * (pc4NatDist p q : ℝ) :=
    fun _ _ ↦ rfl
  have hdisj : Pairwise (fun i j ↦ Disjoint (F i) (F j)) := by
    intro i j hij; rw [Set.disjoint_left]; intro p hp1 hp2
    rcases i with i | n <;> rcases j with j | m
    · fin_cases i <;> fin_cases j
      · exact hij rfl
      · simp only [F, mem_insert_iff, mem_singleton_iff] at hp1 hp2
        rcases hp1 with rfl | rfl <;> simp at hp2
      · simp only [F, mem_insert_iff, mem_singleton_iff] at hp1 hp2
        rcases hp1 with rfl | rfl <;> simp at hp2
      · exact hij rfl
    · fin_cases i <;> simp only [F, mem_insert_iff, mem_singleton_iff] at hp1 hp2 <;>
        (rcases hp1 with rfl | rfl <;> simp at hp2)
    · fin_cases j <;> simp only [F, mem_insert_iff, mem_singleton_iff] at hp1 hp2 <;>
        (rcases hp2 with rfl | rfl <;> simp at hp1)
    · have hnm : n ≠ m := fun h ↦ hij (congrArg Sum.inr h)
      simp only [F, mem_insert_iff, mem_singleton_iff] at hp1 hp2
      rcases hp1 with rfl | rfl | rfl <;>
        rcases hp2 with h | h | h <;> exact hnm (congrArg Prod.fst (Sum.inr.inj h))
  have hgateX : ∀ p : Fin 4 ⊕ (ℕ × Fin 3),
      IsGate (F (Sum.inl 0)) p
        (match p with
          | Sum.inl 0 | Sum.inr (_, 0) => Sum.inl 0
          | Sum.inl _ | Sum.inr (_, _) => Sum.inl 1) := fun p ↦ by
    refine ⟨?_, fun a ha ↦ ?_⟩
    · rcases p with i | ⟨_, k⟩ <;> [fin_cases i; fin_cases k] <;> simp [F]
    · have ha' : a = Sum.inl 0 ∨ a = Sum.inl 1 := by simpa [F] using ha
      rcases p with i | ⟨n, k⟩
      · rcases ha' with rfl | rfl <;> fin_cases i <;>
          simp only [hdist_eq, Fin.isValue, Fin.zero_eta, Fin.mk_one, pc4NatDist_inl_inl] <;>
          norm_num <;> ring
      · rcases ha' with rfl | rfl <;> fin_cases k <;>
          simp only [hdist_eq, Fin.isValue, Fin.zero_eta, Fin.mk_one, pc4NatDist_inr_inl,
            pc4NatDist_inl_inl] <;> norm_num <;> ring
  have hgateZ : ∀ p : Fin 4 ⊕ (ℕ × Fin 3),
      IsGate (F (Sum.inl 1)) p
        (match p with
          | Sum.inl 3 | Sum.inr (_, 2) => Sum.inl 3
          | Sum.inl _ | Sum.inr (_, _) => Sum.inl 2) := fun p ↦ by
    refine ⟨?_, fun a ha ↦ ?_⟩
    · rcases p with i | ⟨_, k⟩ <;> [fin_cases i; fin_cases k] <;> simp [F]
    · have ha' : a = Sum.inl 2 ∨ a = Sum.inl 3 := by simpa [F] using ha
      rcases p with i | ⟨n, k⟩
      · rcases ha' with rfl | rfl <;> fin_cases i <;>
          simp only [hdist_eq, Fin.isValue, Fin.reduceFinMk, pc4NatDist_inl_inl] <;>
          norm_num <;> ring
      · rcases ha' with rfl | rfl <;> fin_cases k <;>
          simp only [hdist_eq, Fin.isValue, Fin.reduceFinMk, pc4NatDist_inr_inl,
            pc4NatDist_inl_inl] <;> norm_num <;> ring
  have hgateY : ∀ (n : ℕ) (p : Fin 4 ⊕ (ℕ × Fin 3)),
      IsGate (F (Sum.inr n)) p
        (match p with
          | Sum.inl 0 => Sum.inr (n, 0) | Sum.inl 1 => Sum.inr (n, 1)
          | Sum.inl 2 => Sum.inr (n, 1) | Sum.inl 3 => Sum.inr (n, 2)
          | Sum.inr (m, k) => if m = n then Sum.inr (n, k) else Sum.inr (n, 1)) := fun n p ↦ by
    refine ⟨?_, fun a ha ↦ ?_⟩
    · rcases p with i | ⟨m, k⟩
      · fin_cases i <;> simp [F]
      · by_cases hmn : m = n
        · subst hmn; fin_cases k <;> simp [F]
        · simp [F, hmn]
    · have ha' : a = Sum.inr (n, 0) ∨ a = Sum.inr (n, 1) ∨ a = Sum.inr (n, 2) := by
        simpa [F] using ha
      rcases p with i | ⟨m, k⟩
      · rcases ha' with rfl | rfl | rfl <;> fin_cases i <;> dsimp only <;>
          simp only [hdist_eq, pc4NatDist_inl_inr, pc4NatDist_inr_inr_eq] <;> norm_num <;> ring
      · by_cases hmn : m = n
        · subst hmn; simp only [↓reduceIte, dist_self, zero_add]
        · rcases ha' with rfl | rfl | rfl <;> fin_cases k <;> dsimp only <;>
            simp only [hmn, ↓reduceIte, hdist_eq, pc4NatDist_inr_inr_ne hmn,
              pc4NatDist_inr_inr_eq] <;> norm_num <;> ring
  have hF : ∀ i, IsDeltaClosed δ (F i) := fun i ↦ by
    rcases i with i | n
    · fin_cases i
      · refine isDeltaClosed_of_isGated_of_diam_le
          ⟨⟨Sum.inl 0, by simp [F]⟩, fun p ↦ ⟨_, hgateX p⟩⟩ fun a₁ ha₁ a₂ ha₂ ↦ ?_
        rcases (by simpa [F] using ha₁ : a₁ = Sum.inl 0 ∨ a₁ = Sum.inl 1) with rfl | rfl <;>
        rcases (by simpa [F] using ha₂ : a₂ = Sum.inl 0 ∨ a₂ = Sum.inl 1) with rfl | rfl <;>
          simp only [hdist_eq, pc4NatDist_inl_inl] <;> norm_num <;> linarith
      · refine isDeltaClosed_of_isGated_of_diam_le
          ⟨⟨Sum.inl 2, by simp [F]⟩, fun p ↦ ⟨_, hgateZ p⟩⟩ fun a₁ ha₁ a₂ ha₂ ↦ ?_
        rcases (by simpa [F] using ha₁ : a₁ = Sum.inl 2 ∨ a₁ = Sum.inl 3) with rfl | rfl <;>
        rcases (by simpa [F] using ha₂ : a₂ = Sum.inl 2 ∨ a₂ = Sum.inl 3) with rfl | rfl <;>
          simp only [hdist_eq, pc4NatDist_inl_inl] <;> norm_num <;> linarith
    · refine isDeltaClosed_triple_of_gates hδ.le
        ⟨⟨Sum.inr (n, 0), by simp⟩, fun p ↦ ⟨_, hgateY n p⟩⟩
        (by simp only [hdist_eq, pc4NatDist_inr_inr_eq]; norm_num; linarith)
        (by simp only [hdist_eq, pc4NatDist_inr_inr_eq]; norm_num; linarith)
        fun b₁ b₂ hb₁ hb₂ hgb₁ hgb₂ ↦ ?_
      have heq₁ := (hgateY n b₁).unique hgb₁; have heq₂ := (hgateY n b₂).unique hgb₂
      have hb1 : b₁ = Sum.inl 0 := by
        rcases b₁ with j | ⟨m, k⟩
        · fin_cases j <;> simp at heq₁ ⊢
        · by_cases hmn : m = n
          · subst hmn; exfalso; fin_cases k <;> simp at hb₁
          · simp [hmn] at heq₁
      have hb2 : b₂ = Sum.inl 3 := by
        rcases b₂ with j | ⟨m, k⟩
        · fin_cases j <;> simp at heq₂ ⊢
        · by_cases hmn : m = n
          · subst hmn; exfalso; fin_cases k <;> simp at hb₂
          · simp [hmn] at heq₂
      subst hb1; subst hb2
      simp only [hdist_eq, pc4NatDist_inl_inl, pc4NatDist_inl_inr, pc4NatDist_inr_inr_eq,
        pc4NatDist_inr_inl]; norm_num; ring
  have hproj : ∀ n : ℕ, projDist (F (Sum.inr n)) (hF (Sum.inr n)).isGated
      (F (Sum.inl 0)) (F (Sum.inl 1)) = 6 / 5 * δ := fun n ↦ by
    refine projDist_eq_of_mem_le (hF (Sum.inr n)).isGated
      (Or.inl ⟨Sum.inl 0, by simp [F],
        gate_eq_of_isGate (hF (Sum.inr n)).isGated (hgateY n (Sum.inl 0))⟩)
      (Or.inr ⟨Sum.inl 3, by simp [F],
        gate_eq_of_isGate (hF (Sum.inr n)).isGated (hgateY n (Sum.inl 3))⟩)
      (by simp only [hdist_eq, pc4NatDist_inr_inr_eq]; norm_num; ring) fun p hp q hq ↦ ?_
    have hpY : p ∈ F (Sum.inr n) := hp.elim
      (fun h ↦ gateImage_subset _ _ _ h) (fun h ↦ gateImage_subset _ _ _ h)
    have hqY : q ∈ F (Sum.inr n) := hq.elim
      (fun h ↦ gateImage_subset _ _ _ h) (fun h ↦ gateImage_subset _ _ _ h)
    rcases (by simpa [F] using hpY :
      p = Sum.inr (n, 0) ∨ p = Sum.inr (n, 1) ∨ p = Sum.inr (n, 2)) with rfl | rfl | rfl <;>
    rcases (by simpa [F] using hqY :
      q = Sum.inr (n, 0) ∨ q = Sum.inr (n, 1) ∨ q = Sum.inr (n, 2)) with rfl | rfl | rfl <;>
      simp only [hdist_eq, pc4NatDist_inr_inr_eq] <;> norm_num <;> linarith
  have hinf : {i : Fin 2 ⊕ ℕ | i ≠ Sum.inl 0 ∧ i ≠ Sum.inl 1 ∧
      δ < projDist (F i) (hF i).isGated (F (Sum.inl 0)) (F (Sum.inl 1))}.Infinite :=
    Set.infinite_of_injective_forall_mem Sum.inr_injective fun n ↦
      ⟨Sum.inr_ne_inl, Sum.inr_ne_inl, by rw [hproj n]; linarith⟩
  have hnotbbf : ¬ Metric.IsBBFProjection (X := fun i ↦ F i) δ
      (fun i j ↦ (Subtype.val : F i → Fin 4 ⊕ (ℕ × Fin 3)) ⁻¹'
        gateImage (F i) (hF i).isGated (F j)) := fun hbbf ↦ by
    have hfin := hbbf.finite_large_proj (x := Sum.inl 0) (z := Sum.inl 1) (by decide)
    have himg : ∀ i j : Fin 2 ⊕ ℕ,
        (Subtype.val : F i → Fin 4 ⊕ (ℕ × Fin 3)) ''
          ((Subtype.val : F i → Fin 4 ⊕ (ℕ × Fin 3)) ⁻¹'
            gateImage (F i) (hF i).isGated (F j)) =
          gateImage (F i) (hF i).isGated (F j) := fun i j ↦
      image_preimage_eq_iff.mpr <|
        (gateImage_subset (F i) (hF i).isGated (F j)).trans (by rw [Subtype.range_coe])
    have heqset :
        {i : Fin 2 ⊕ ℕ | i ≠ Sum.inl 0 ∧ i ≠ Sum.inl 1 ∧
          δ < projDist (F i) (hF i).isGated (F (Sum.inl 0)) (F (Sum.inl 1))} =
        {y : Fin 2 ⊕ ℕ | y ≠ Sum.inl 0 ∧ y ≠ Sum.inl 1 ∧
          δ < Metric.bbfDist (X := fun i ↦ F i)
            (fun i j ↦ (Subtype.val : F i → Fin 4 ⊕ (ℕ × Fin 3)) ⁻¹'
              gateImage (F i) (hF i).isGated (F j))
            y (Sum.inl 0) (Sum.inl 1)} := by
      ext y
      have hdiam : Metric.bbfDist (X := fun i ↦ F i)
          (fun i j ↦ (Subtype.val : F i → Fin 4 ⊕ (ℕ × Fin 3)) ⁻¹'
            gateImage (F i) (hF i).isGated (F j)) y (Sum.inl 0) (Sum.inl 1) =
          projDist (F y) (hF y).isGated (F (Sum.inl 0)) (F (Sum.inl 1)) := by
        rw [Metric.bbfDist_def, projDist_def,
          ← (Isometry.of_dist_eq (f := (Subtype.val : F y → Fin 4 ⊕ (ℕ × Fin 3)))
            fun _ _ ↦ rfl).diam_image,
          image_union, himg y (Sum.inl 0), himg y (Sum.inl 1)]
      simp only [mem_ofPred_eq, hdiam]
    exact hinf (heqset ▸ hfin)
  exact ⟨M, F, isDeltaHyperbolic_pc4 hδ, hdisj, hF, hproj, hinf, hnotbbf⟩

end PC4Counterexample

/-! ### Repaired Projection Axioms, BBF Projection System, and Quasi-Tree of Spaces -/

section RepairedBBF

variable {X : Type*} [MetricSpace X]

/-- Behrstock's inequality with sharp constant $2\delta$ for any pairwise disjoint family of
$\delta$-closed subsets: for pairwise distinct $i, j, k$,
$\min(d_{F_j}^\pi(F_i, F_k), d_{F_k}^\pi(F_i, F_j)) \le 2\delta$. -/
theorem behrstock_two_mul_delta {ι : Type*} {δ : ℝ} {F : ι → Set X}
    (hF : ∀ i, IsDeltaClosed δ (F i)) (hdisj : Pairwise (fun i j ↦ Disjoint (F i) (F j)))
    {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    min (projDist (F j) (hF j).isGated (F i) (F k))
      (projDist (F k) (hF k).isGated (F i) (F j)) ≤ 2 * δ := by
  by_contra hlt; rw [not_le, lt_min_iff] at hlt
  have h1 := (closedSetsBetween_two_mul_delta (hF i) (hF j) (hF k) (hdisj hij) (hdisj hjk) hlt.1).2
  have h2 := (closedSetsBetween_two_mul_delta (hF i) (hF k) (hF j)
    (hdisj hik) (hdisj hjk.symm) hlt.2).2
  rw [setDist_comm (F k) (F j)] at h2
  linarith [setDist_nonneg (F j) (F k)]

private lemma setDist_gap_of_mem_large_proj {ι : Type*} {δ : ℝ} {F : ι → Set X}
    (hδ : 0 < δ) (hF : ∀ i, IsDeltaClosed δ (F i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (F i) (F j))) {i k j₁ j₂ : ι}
    (hj₁i : j₁ ≠ i) (hj₁k : j₁ ≠ k) (hj₂i : j₂ ≠ i) (hj₂k : j₂ ≠ k) (hne : j₁ ≠ j₂)
    (hgt₁ : 6 * δ < projDist (F j₁) (hF j₁).isGated (F i) (F k))
    (hgt₂ : 6 * δ < projDist (F j₂) (hF j₂).isGated (F i) (F k)) :
    δ < |setDist (F i) (F j₁) - setDist (F i) (F j₂)| := by
  have htri₁ := projDist_le_add (F j₁) (hF j₁).isGated (hF j₂).nonempty
    (isBounded_gateImage (hF j₁) (hF i) (hdisj hj₁i))
    (isBounded_gateImage (hF j₁) (hF k) (hdisj hj₁k))
    (isBounded_gateImage (hF j₁) (hF j₂) (hdisj hne))
  by_cases hcase : 3 * δ < projDist (F j₁) (hF j₁).isGated (F i) (F j₂)
  · have hsep := closedSetsBetween_three_mul_delta (hF i) (hF j₁) (hF j₂)
      (hdisj hj₁i.symm) (hdisj hne) hcase
    have hlt : δ < setDist (F i) (F j₂) - setDist (F i) (F j₁) := by
      linarith [setDist_nonneg (F j₁) (F j₂)]
    rw [abs_sub_comm]; exact hlt.trans_le (le_abs_self _)
  · have hjk : 3 * δ < projDist (F j₁) (hF j₁).isGated (F j₂) (F k) := by linarith
    have hbehr := behrstock_two_mul_delta hF hdisj hj₁k.symm hne hj₂k.symm
    rw [projDist_comm (F j₁) _ (F k) (F j₂), projDist_comm (F j₂) _ (F k) (F j₁)] at hbehr
    have hj₂_le : projDist (F j₂) (hF j₂).isGated (F j₁) (F k) ≤ 2 * δ :=
      (min_le_iff.mp hbehr).elim (fun h ↦ by linarith) id
    have htri₂ := projDist_le_add (F j₂) (hF j₂).isGated (hF j₁).nonempty
      (isBounded_gateImage (hF j₂) (hF i) (hdisj hj₂i))
      (isBounded_gateImage (hF j₂) (hF k) (hdisj hj₂k))
      (isBounded_gateImage (hF j₂) (hF j₁) (hdisj hne.symm))
    have hsep := closedSetsBetween_three_mul_delta (hF i) (hF j₂) (hF j₁)
      (hdisj hj₂i.symm) (hdisj hne.symm) (by linarith)
    have hlt : δ < setDist (F i) (F j₁) - setDist (F i) (F j₂) := by
      linarith [setDist_nonneg (F j₂) (F j₁)]
    exact hlt.trans_le (le_abs_self _)

private lemma exists_inj_fin_large_proj {ι : Type*} {δ : ℝ} {F : ι → Set X}
    (hδ : 0 < δ) (hF : ∀ i, IsDeltaClosed δ (F i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (F i) (F j))) (i k : ι) :
    ∃ f : {j : ι // j ≠ i ∧ j ≠ k ∧ 6 * δ < projDist (F j) (hF j).isGated (F i) (F k)} →
        Fin (Nat.floor (setDist (F i) (F k) / δ)), Function.Injective f := by
  let S := {j : ι | j ≠ i ∧ j ≠ k ∧ 6 * δ < projDist (F j) (hF j).isGated (F i) (F k)}
  let M := Nat.floor (setDist (F i) (F k) / δ)
  have hltM : ∀ j : S, Nat.floor (setDist (F i) (F j.1) / δ) < M := by
    rintro ⟨j, hji, hjk, hgt⟩
    have hsep := closedSetsBetween_three_mul_delta (hF i) (hF j) (hF k)
      (hdisj hji.symm) (hdisj hjk) (by linarith)
    have hdiv : setDist (F i) (F j) / δ + 1 < setDist (F i) (F k) / δ := by
      rw [← div_self hδ.ne', ← add_div, div_lt_div_iff_of_pos_right hδ]
      linarith [setDist_nonneg (F j) (F k)]
    have hfl : (Nat.floor (setDist (F i) (F j) / δ) : ℝ) ≤ setDist (F i) (F j) / δ :=
      Nat.floor_le (div_nonneg (setDist_nonneg _ _) hδ.le)
    have hsucc : ((Nat.floor (setDist (F i) (F j) / δ) + 1 : ℕ) : ℝ) ≤ setDist (F i) (F k) / δ := by
      push_cast; linarith
    exact Nat.lt_of_succ_le (Nat.le_floor hsucc)
  refine ⟨fun j ↦ ⟨Nat.floor (setDist (F i) (F j.1) / δ), hltM j⟩, fun j₁ j₂ heq ↦ ?_⟩
  by_contra hne
  have hval : Nat.floor (setDist (F i) (F j₁.1) / δ) = Nat.floor (setDist (F i) (F j₂.1) / δ) :=
    congrArg Fin.val heq
  have hgap := setDist_gap_of_mem_large_proj hδ hF hdisj j₁.2.1 j₁.2.2.1 j₂.2.1 j₂.2.2.1
    (fun h ↦ hne (Subtype.ext h)) j₁.2.2.2 j₂.2.2.2
  set m := Nat.floor (setDist (F i) (F j₁.1) / δ)
  have h1lo : (m : ℝ) ≤ setDist (F i) (F j₁.1) / δ :=
    Nat.floor_le (div_nonneg (setDist_nonneg _ _) hδ.le)
  have h1hi : setDist (F i) (F j₁.1) / δ < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2lo : (m : ℝ) ≤ setDist (F i) (F j₂.1) / δ := by
    rw [hval]; exact Nat.floor_le (div_nonneg (setDist_nonneg _ _) hδ.le)
  have h2hi : setDist (F i) (F j₂.1) / δ < (m : ℝ) + 1 := by
    rw [hval]; exact Nat.lt_floor_add_one _
  have hm1lo : (m : ℝ) * δ ≤ setDist (F i) (F j₁.1) := (le_div_iff₀ hδ).mp h1lo
  have hm1hi : setDist (F i) (F j₁.1) < ((m : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp h1hi
  have hm2lo : (m : ℝ) * δ ≤ setDist (F i) (F j₂.1) := (le_div_iff₀ hδ).mp h2lo
  have hm2hi : setDist (F i) (F j₂.1) < ((m : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp h2hi
  have habs : |setDist (F i) (F j₁.1) - setDist (F i) (F j₂.1)| < δ :=
    abs_sub_lt_iff.mpr ⟨by nlinarith, by nlinarith⟩
  linarith

/-- Finiteness of the set of $\delta$-closed pieces having projection distance $> 6\delta$
between $F_i$ and $F_k$ ($\delta > 0$). -/
theorem finite_projDist_gt_six_mul_delta {ι : Type*} {δ : ℝ} {F : ι → Set X}
    (hδ : 0 < δ) (hF : ∀ i, IsDeltaClosed δ (F i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (F i) (F j))) (i k : ι) :
    {j : ι | j ≠ i ∧ j ≠ k ∧ 6 * δ < projDist (F j) (hF j).isGated (F i) (F k)}.Finite := by
  obtain ⟨f, hf⟩ := exists_inj_fin_large_proj hδ hF hdisj i k
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf)

/-- Explicit cardinality bound: every finite set of indices $j \notin \{i, k\}$ with
$d_{F_j}^\pi(F_i, F_k) > 6\delta$ has size at most $\lfloor d(F_i, F_k) / \delta \rfloor$. -/
theorem card_le_floor_setDist_div {ι : Type*} {δ : ℝ} {F : ι → Set X}
    (hδ : 0 < δ) (hF : ∀ i, IsDeltaClosed δ (F i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (F i) (F j))) (i k : ι) (T : Finset ι)
    (hT : (T : Set ι) ⊆
      {j : ι | j ≠ i ∧ j ≠ k ∧ 6 * δ < projDist (F j) (hF j).isGated (F i) (F k)}) :
    T.card ≤ Nat.floor (setDist (F i) (F k) / δ) := by
  obtain ⟨f, hf⟩ := exists_inj_fin_large_proj hδ hF hdisj i k
  have hinj : Function.Injective (fun t : T ↦ f ⟨t.1, hT t.2⟩) := fun _ _ h ↦
    Subtype.ext (by simpa only [Subtype.mk.injEq] using hf h)
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective _ hinj

/-- Explicit `toFinset.card` bound $\le \lfloor d(F_i, F_k) / \delta \rfloor$ for the finite set
from `finite_projDist_gt_six_mul_delta`. -/
theorem card_toFinset_projDist_gt_six_mul_delta_le {ι : Type*} {δ : ℝ} {F : ι → Set X}
    (hδ : 0 < δ) (hF : ∀ i, IsDeltaClosed δ (F i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (F i) (F j))) (i k : ι) :
    (finite_projDist_gt_six_mul_delta hδ hF hdisj i k).toFinset.card ≤
      Nat.floor (setDist (F i) (F k) / δ) :=
  card_le_floor_setDist_div hδ hF hdisj i k _ fun _ hx ↦
    (finite_projDist_gt_six_mul_delta hδ hF hdisj i k).mem_toFinset.mp hx

/-- Repaired projection complex axioms for any pairwise disjoint
family $(F_i)_{i \in \iota}$ of $\delta$-closed subsets ($\delta > 0$) of a metric space:
symmetry, triangle inequality, Behrstock's inequality with constant $2\delta$, and finiteness
above $6\delta$ with cardinality bound $\le \lfloor d(F_i, F_k) / \delta \rfloor$. -/
theorem projection_axioms_repaired {ι : Type*} {δ : ℝ} (hδ : 0 < δ)
    {F : ι → Set X} (hF : ∀ i, IsDeltaClosed δ (F i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (F i) (F j))) :
    (∀ i j k : ι,
      projDist (F j) (hF j).isGated (F i) (F k) = projDist (F j) (hF j).isGated (F k) (F i)) ∧
    (∀ ⦃i j k l : ι⦄, j ≠ i → j ≠ k → j ≠ l →
      projDist (F j) (hF j).isGated (F i) (F l) ≤
        projDist (F j) (hF j).isGated (F i) (F k) + projDist (F j) (hF j).isGated (F k) (F l)) ∧
    (∀ ⦃i j k : ι⦄, i ≠ j → j ≠ k → i ≠ k →
      min (projDist (F j) (hF j).isGated (F i) (F k))
        (projDist (F k) (hF k).isGated (F i) (F j)) ≤ 2 * δ) ∧
    (∀ i k : ι,
      {j : ι | j ≠ i ∧ j ≠ k ∧ 6 * δ < projDist (F j) (hF j).isGated (F i) (F k)}.Finite) ∧
    (∀ (i k : ι) (T : Finset ι),
      (T : Set ι) ⊆ {j : ι | j ≠ i ∧ j ≠ k ∧ 6 * δ < projDist (F j) (hF j).isGated (F i) (F k)} →
      T.card ≤ Nat.floor (setDist (F i) (F k) / δ)) :=
  ⟨fun i j k ↦ projDist_comm (F j) (hF j).isGated (F i) (F k),
    fun _ j _ _ hji hjk hjl ↦ projDist_le_add (F j) (hF j).isGated (hF _).nonempty
      (isBounded_gateImage (hF j) (hF _) (hdisj hji))
      (isBounded_gateImage (hF j) (hF _) (hdisj hjl))
      (isBounded_gateImage (hF j) (hF _) (hdisj hjk)),
    fun _ _ _ hij hjk hik ↦ behrstock_two_mul_delta hF hdisj hij hjk hik,
    fun i k ↦ finite_projDist_gt_six_mul_delta hδ hF hdisj i k,
    fun i k T hT ↦ card_le_floor_setDist_div hδ hF hdisj i k T hT⟩

/-- Every pairwise disjoint family $(F_i)_{i \in \iota}$ of $\delta$-closed subsets ($\delta > 0$)
of a metric space forms a Bestvina--Bromberg--Fujiwara projection system with constant $6\delta$
via the subspace gate images $\pi_i(j) = G_{F_i}(F_j) \subseteq F_i$. -/
theorem isBBFProjection_of_deltaClosedFamily {ι : Type*} {δ : ℝ} (hδ : 0 < δ)
    {F : ι → Set X} (hF : ∀ i, IsDeltaClosed δ (F i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (F i) (F j))) :
    Metric.IsBBFProjection (6 * δ) (X := fun i ↦ F i)
      (fun i j ↦ (Subtype.val : F i → X) ⁻¹' gateImage (F i) (hF i).isGated (F j)) := by
  let π : ∀ i : ι, ι → Set (F i) :=
    fun i j ↦ (Subtype.val : F i → X) ⁻¹' gateImage (F i) (hF i).isGated (F j)
  change Metric.IsBBFProjection (6 * δ) π
  have hisom : ∀ i : ι, Isometry (Subtype.val : F i → X) :=
    fun _ ↦ Isometry.of_dist_eq fun _ _ ↦ rfl
  have himg : ∀ i j : ι, (Subtype.val : F i → X) '' π i j = gateImage (F i) (hF i).isGated (F j) :=
    fun i j ↦ image_preimage_eq_iff.mpr <|
      (gateImage_subset (F i) (hF i).isGated (F j)).trans (by rw [Subtype.range_coe])
  have hbbf : ∀ y x z : ι, Metric.bbfDist π y x z = projDist (F y) (hF y).isGated (F x) (F z) := by
    intro y x z
    rw [Metric.bbfDist_def, projDist_def, ← (hisom y).diam_image, image_union, himg, himg]
  rw [Metric.isBBFProjection_iff]
  refine ⟨by linarith, fun i j hij ↦ ?_, fun x y z hxy hyz hxz ↦ ?_, fun x z _ ↦ ?_⟩
  · refine ⟨?_, Metric.isBounded_iff.mpr ⟨δ, fun u hu v hv ↦
        dist_le_delta_of_mem_gateImage (hF i) (hF j) (hdisj hij) hu hv⟩, ?_⟩
    · obtain ⟨a, ha⟩ := gateImage_nonempty (F i) (hF i).isGated (hF j).nonempty
      exact ⟨⟨a, gateImage_subset (F i) (hF i).isGated (F j) ha⟩, ha⟩
    · rw [← (hisom i).diam_image, himg]
      exact (gateImage_diam_le (hF i) (hF j) (hdisj hij)).trans (by linarith)
  · rw [hbbf, hbbf, projDist_comm (F y) _ (F x) (F z), projDist_comm (F x) _ (F y) (F z)]
    exact (behrstock_two_mul_delta hF hdisj hyz.symm hxy.symm hxz.symm).trans (by linarith)
  · simp_rw [hbbf]; exact finite_projDist_gt_six_mul_delta hδ hF hdisj x z

/-- Canonical metric space structure on the Bestvina--Bromberg--Fujiwara quasi-tree of spaces
`Metric.QuasiTreeOfSpaces` associated to a pairwise disjoint family of $\delta$-closed subsets
($\delta > 0$), whenever the threshold projection graph at scale $K$ is connected and $L > 0$. -/
@[instance_reducible]
noncomputable def deltaClosedQuasiTreeMetricSpace {ι : Type*} {δ : ℝ}
    (hδ : 0 < δ) {F : ι → Set X} (hF : ∀ i, IsDeltaClosed δ (F i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (F i) (F j))) {K L : ℝ}
    (hconn : (Metric.projectionGraph (X := fun i ↦ F i)
      (fun i j ↦ (Subtype.val : F i → X) ⁻¹' gateImage (F i) (hF i).isGated (F j)) K).Connected)
    (hL : 0 < L) :
    MetricSpace (Metric.QuasiTreeOfSpaces (X := fun i ↦ F i)
      (fun i j ↦ (Subtype.val : F i → X) ⁻¹' gateImage (F i) (hF i).isGated (F j)) K L) :=
  (isBBFProjection_of_deltaClosedFamily hδ hF hdisj).metricSpaceQuasiTreeOfSpaces hconn hL

/-- Definitional unfolding of `deltaClosedQuasiTreeMetricSpace`. -/
theorem deltaClosedQuasiTreeMetricSpace_def {ι : Type*} {δ : ℝ}
    (hδ : 0 < δ) {F : ι → Set X} (hF : ∀ i, IsDeltaClosed δ (F i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (F i) (F j))) {K L : ℝ}
    (hconn : (Metric.projectionGraph (X := fun i ↦ F i)
      (fun i j ↦ (Subtype.val : F i → X) ⁻¹' gateImage (F i) (hF i).isGated (F j)) K).Connected)
    (hL : 0 < L) :
    deltaClosedQuasiTreeMetricSpace hδ hF hdisj hconn hL =
      (isBBFProjection_of_deltaClosedFamily hδ hF hdisj).metricSpaceQuasiTreeOfSpaces hconn hL :=
  rfl

end RepairedBBF

/-! ### Concrete Infinite-Index BBF Projection Family on $\mathbb{R}$ -/

section RealIntervalWitness

/-- Concrete pairwise disjoint family of closed unit intervals $[3n, 3n + 1] \subseteq \mathbb{R}$
indexed by $\mathbb{Z}$. -/
def intIntervalFamily (n : ℤ) : Set ℝ := Set.Icc (3 * (n : ℝ)) (3 * (n : ℝ) + 1)

lemma intIntervalFamily_def (n : ℤ) :
    intIntervalFamily n = Set.Icc (3 * (n : ℝ)) (3 * (n : ℝ) + 1) := rfl

/-- Each interval in `intIntervalFamily` is $1$-closed in $\mathbb{R}$. -/
lemma isDeltaClosed_intIntervalFamily (n : ℤ) : IsDeltaClosed 1 (intIntervalFamily n) :=
  isDeltaClosed_Icc_real (by linarith) zero_le_one

/-- Distinct intervals in `intIntervalFamily` are disjoint. -/
lemma pairwise_disjoint_intIntervalFamily :
    Pairwise (fun m n : ℤ ↦ Disjoint (intIntervalFamily m) (intIntervalFamily n)) := by
  intro m n hmn; rw [Set.disjoint_left]; intro x hxm hxn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
    linarith [hxm.2, hxn.1]
  · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
    linarith [hxn.2, hxm.1]

/-- `intIntervalFamily` yields a concrete infinite-index BBF projection system with constant $6$ on
$\mathbb{R}$. -/
theorem isBBFProjection_intIntervalFamily :
    Metric.IsBBFProjection (6 * (1 : ℝ)) (X := fun n : ℤ ↦ intIntervalFamily n)
      (fun i j ↦ (Subtype.val : intIntervalFamily i → ℝ) ⁻¹'
        gateImage (intIntervalFamily i) (isDeltaClosed_intIntervalFamily i).isGated
          (intIntervalFamily j)) :=
  isBBFProjection_of_deltaClosedFamily zero_lt_one isDeltaClosed_intIntervalFamily
    pairwise_disjoint_intIntervalFamily

end RealIntervalWitness

end Papers.arxiv_2502_14813
