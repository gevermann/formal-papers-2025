module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Babu G. V. R., Alemayehu Negash, Meaza
   Bogale, "Common Fixed Points of Cq-Commuting Maps via Generalized Gregus-Type Inequalities",
   arXiv:2507.02881 (v1), https://arxiv.org/abs/2507.02881v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02881.GregusFixedPoint
public import Papers.arxiv_2507_02881.InvariantApprox

/-!
# Non-Vacuity Witnesses and Additional Errata Counterexamples

This module establishes unconditional, non-degenerate joint-hypothesis non-vacuity witnesses for
every headline theorem and corollary in Babu, Negash, and Bogale (`arXiv:2507.02881v1`), together
with compiling counterexamples for the literal statements of Corollary 2.4 and Theorems 3.2–3.3.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2507_02881.nonvacuous_tas_telci_fisher_commonFixedPt` and
  `Papers.arxiv_2507_02881.nonvacuous_kameswari_commonFixedPt`: non-degenerate witnesses on
  $\mathbb{R}$ for Theorems 1.3 and 1.5 with four distinct linear contractions.
- `Papers.arxiv_2507_02881.nonvacuous_gregusQuad_of_reciprocallyContinuous`,
  `Papers.arxiv_2507_02881.nonvacuous_gregusMax_of_reciprocallyContinuous`,
  `Papers.arxiv_2507_02881.nonvacuous_gregusQuad_of_weakCompact`,
  `Papers.arxiv_2507_02881.nonvacuous_gregusMax_of_weakCompact`, and
  `Papers.arxiv_2507_02881.nonvacuous_nashine_of_weakCompact`: non-degenerate witnesses on
  $[-1, 1] \subset \mathbb{R}$ with $q = 0$ for Theorem 2.1 and Corollaries 2.2–2.5.
- `Papers.arxiv_2507_02881.stripSet_bestApproximants_nontrivial`,
  `Papers.arxiv_2507_02881.nonvacuous_invariantApprox_of_compact`, and
  `Papers.arxiv_2507_02881.nonvacuous_invariantApprox_of_weakCompact`: non-degenerate witnesses
  on $(\mathbb{R} \times \mathbb{R}, \|\cdot\|_\infty)$ with $E = [1, 2] \times [-1, 1]$ and
  $u = (0, 0)$ for Theorems 3.2 and 3.3.
- `Papers.arxiv_2507_02881.cor2_4_fails_with_cond_iii_instead_of_iv` and
  `Papers.arxiv_2507_02881.invariantApprox_fails_without_AB_frontier`: counterexamples to the
  literal TeX statements of Corollary 2.4 and Theorems 3.2–3.3.
-/

public section

namespace Papers.arxiv_2507_02881

open Filter Function Set Topology

section WeakTopologyHelpers

private lemma continuous_symm_toWeakSpace_real :
    Continuous ((toWeakSpace ℝ ℝ).symm : WeakSpace ℝ ℝ → ℝ) :=
  WeakBilin.eval_continuous (topDualPairing ℝ ℝ).flip (ContinuousLinearMap.id ℝ ℝ)

private lemma tendsto_real_of_tendsto_weak {x : ℕ → ℝ} {z : ℝ}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ ℝ (x n)) atTop (𝓝 (toWeakSpace ℝ ℝ z))) :
    Tendsto x atTop (𝓝 z) := by
  have h := (continuous_symm_toWeakSpace_real.tendsto (toWeakSpace ℝ ℝ z)).comp hx
  simpa using h.congr fun n ↦ (toWeakSpace ℝ ℝ).symm_apply_apply (x n)

private lemma isSeqWeaklyContinuousOn_of_continuous_real {E : Set ℝ} {T : E → E}
    (hT : Continuous T) : IsSeqWeaklyContinuousOn E T := by
  intro x z hxz
  have hsub : Tendsto x atTop (𝓝 z) :=
    tendsto_subtype_rng.mpr (tendsto_real_of_tendsto_weak hxz)
  have hT_lim : Tendsto (fun n ↦ (T (x n)).1) atTop (𝓝 (T z).1) :=
    continuous_subtype_val.continuousAt.tendsto.comp ((hT.tendsto z).comp hsub)
  exact (toWeakSpaceCLM ℝ ℝ).continuous.continuousAt.tendsto.comp hT_lim

private lemma isWeaklyContinuousOn_of_continuous_real {E : Set ℝ} {T : E → E}
    (hT : Continuous T) : IsWeaklyContinuousOn E T := by
  let inv : toWeakSpace ℝ ℝ '' E → E := fun x ↦
    ⟨(toWeakSpace ℝ ℝ).symm x.1, by
      rcases x.2 with ⟨y, hy, hyx⟩
      have hsy : (toWeakSpace ℝ ℝ).symm x.1 = y :=
        (toWeakSpace ℝ ℝ).injective (by simp [← hyx])
      rwa [hsy]⟩
  have hinv_cont : Continuous inv :=
    Continuous.subtype_mk (continuous_symm_toWeakSpace_real.comp continuous_subtype_val) _
  have hcomp : Continuous fun x : toWeakSpace ℝ ℝ '' E ↦ toWeakSpace ℝ ℝ (T (inv x)).1 :=
    (toWeakSpaceCLM ℝ ℝ).continuous.comp (continuous_subtype_val.comp (hT.comp hinv_cont))
  exact Continuous.subtype_mk hcomp _

private lemma isDemiclosedAtOn_of_continuous_real {E : Set ℝ} {f : E → ℝ}
    (hf : Continuous f) (y : ℝ) : IsDemiclosedAtOn E f y := by
  intro x z hxz hfx
  have hsub : Tendsto x atTop (𝓝 z) :=
    tendsto_subtype_rng.mpr (tendsto_real_of_tendsto_weak hxz)
  exact tendsto_nhds_unique ((hf.tendsto z).comp hsub) hfx

private lemma continuous_symm_toWeakSpace_prod :
    Continuous ((toWeakSpace ℝ (ℝ × ℝ)).symm : WeakSpace ℝ (ℝ × ℝ) → ℝ × ℝ) := by
  have h1 : Continuous fun w : WeakSpace ℝ (ℝ × ℝ) ↦
      topDualPairing ℝ (ℝ × ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) w :=
    WeakBilin.eval_continuous (topDualPairing ℝ (ℝ × ℝ)).flip (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have h2 : Continuous fun w : WeakSpace ℝ (ℝ × ℝ) ↦
      topDualPairing ℝ (ℝ × ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) w :=
    WeakBilin.eval_continuous (topDualPairing ℝ (ℝ × ℝ)).flip (ContinuousLinearMap.snd ℝ ℝ ℝ)
  exact h1.prodMk h2

private lemma tendsto_prod_of_tendsto_weak {x : ℕ → ℝ × ℝ} {z : ℝ × ℝ}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ (ℝ × ℝ) (x n)) atTop
      (𝓝 (toWeakSpace ℝ (ℝ × ℝ) z))) :
    Tendsto x atTop (𝓝 z) := by
  have h := (continuous_symm_toWeakSpace_prod.tendsto (toWeakSpace ℝ (ℝ × ℝ) z)).comp hx
  simpa using h.congr fun n ↦ (toWeakSpace ℝ (ℝ × ℝ)).symm_apply_apply (x n)

private lemma isSeqWeaklyContinuousOn_of_continuous_prod {E : Set (ℝ × ℝ)} {T : E → E}
    (hT : Continuous T) : IsSeqWeaklyContinuousOn E T := by
  intro x z hxz
  have hsub : Tendsto x atTop (𝓝 z) :=
    tendsto_subtype_rng.mpr (tendsto_prod_of_tendsto_weak hxz)
  have hT_lim : Tendsto (fun n ↦ (T (x n)).1) atTop (𝓝 (T z).1) :=
    continuous_subtype_val.continuousAt.tendsto.comp ((hT.tendsto z).comp hsub)
  exact (toWeakSpaceCLM ℝ (ℝ × ℝ)).continuous.continuousAt.tendsto.comp hT_lim

private lemma isDemiclosedAtOn_of_continuous_prod {E : Set (ℝ × ℝ)} {f : E → ℝ × ℝ}
    (hf : Continuous f) (y : ℝ × ℝ) : IsDemiclosedAtOn E f y := by
  intro x z hxz hfx
  have hsub : Tendsto x atTop (𝓝 z) :=
    tendsto_subtype_rng.mpr (tendsto_prod_of_tendsto_weak hxz)
  exact tendsto_nhds_unique ((hf.tendsto z).comp hsub) hfx

end WeakTopologyHelpers

section Section1Witnesses

private lemma linear4_satisfiesQuadraticContraction :
    SatisfiesQuadraticContraction
      (fun x : ℝ ↦ x / 4) (fun x : ℝ ↦ x / 6) (fun x : ℝ ↦ x / 2) (fun x : ℝ ↦ x / 3)
      (1 / 4) (1 / 4) (1 / 4) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [Real.dist_eq]
  have hlhs : |x / 4 - y / 6| ^ 2 = (1 / 4 : ℝ) * |x / 2 - y / 3| ^ 2 := by
    rw [show x / 4 - y / 6 = (1 / 2 : ℝ) * (x / 2 - y / 3) by ring, abs_mul,
      abs_of_pos (by norm_num), mul_pow]
    ring
  have hmax : |x / 2 - y / 3| ^ 2 ≤
      max (max (|x / 2 - x / 4| ^ 2) (|y / 3 - y / 6| ^ 2)) (|x / 2 - y / 3| ^ 2) :=
    le_max_right _ _
  have hnonneg :
      0 ≤ (1 / 4 : ℝ) * max (|x / 2 - x / 4| * |x / 2 - y / 6|)
            (|y / 3 - y / 6| * |y / 3 - x / 4|) +
          (1 / 4 : ℝ) * |x / 2 - y / 6| * |y / 3 - x / 4| := by
    positivity
  linarith

/-- Unconditional non-degenerate witness for Theorem 1.3 (`tas_telci_fisher_commonFixedPt`) on
$\mathbb{R}$ with $A(x) = x/4$, $B(x) = x/6$, $S(x) = x/2$, $T(x) = x/3$, and
$(c_1, c_2, c_3) = (1/4, 1/4, 1/4)$. -/
theorem nonvacuous_tas_telci_fisher_commonFixedPt :
    ∃! z : ℝ, z / 4 = z ∧ z / 6 = z ∧ z / 2 = z ∧ z / 3 = z := by
  refine tas_telci_fisher_commonFixedPt (Y := ℝ)
    (A := fun x : ℝ ↦ x / 4) (B := fun x : ℝ ↦ x / 6)
    (S := fun x : ℝ ↦ x / 2) (T := fun x : ℝ ↦ x / 3)
    (c₁ := 1 / 4) (c₂ := 1 / 4) (c₃ := 1 / 4)
    ?_ ?_ linear4_satisfiesQuadraticContraction
    (Commute.metricCompatible fun x ↦ by ring)
    (Commute.metricCompatible fun x ↦ by ring)
    (Or.inl (continuous_id.div_const 4))
  · rintro _ ⟨x, rfl⟩
    exact ⟨3 * x / 4, by ring⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨x / 3, by ring⟩

/-- Unconditional non-degenerate witness for Theorem 1.5 (`kameswari_commonFixedPt`) on
$\mathbb{R}$ with $A(x) = x/4$, $B(x) = x/6$, $S(x) = x/2$, $T(x) = x/3$, and
$(c_1, c_2, c_3) = (1/4, 1/4, 1/4)$. -/
theorem nonvacuous_kameswari_commonFixedPt :
    ∃! z : ℝ, z / 4 = z ∧ z / 6 = z ∧ z / 2 = z ∧ z / 3 = z := by
  refine kameswari_commonFixedPt (Y := ℝ)
    (A := fun x : ℝ ↦ x / 4) (B := fun x : ℝ ↦ x / 6)
    (S := fun x : ℝ ↦ x / 2) (T := fun x : ℝ ↦ x / 3)
    (c₁ := 1 / 4) (c₂ := 1 / 4) (c₃ := 1 / 4)
    ?_ ?_ linear4_satisfiesQuadraticContraction
    (Commute.metricCompatible fun x ↦ by ring).weaklyCompatible
    (Commute.metricCompatible fun x ↦ by ring).weaklyCompatible
    (Or.inl ?_)
  · rintro _ ⟨x, rfl⟩
    exact ⟨3 * x / 4, by ring⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨x / 3, by ring⟩
  · have huniv : range (fun x : ℝ ↦ x / 4) = Set.univ :=
      eq_univ_of_forall fun y ↦ ⟨4 * y, by ring⟩
    rw [huniv]
    exact isComplete_univ

end Section1Witnesses

section Section2Witnesses

private lemma icc_div_mem {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {d : ℝ} (hd : 1 ≤ d) :
    x / d ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Set.mem_Icc] at hx ⊢
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  rw [le_div_iff₀ hd0, div_le_iff₀ hd0]
  constructor <;> nlinarith

private lemma icc_scale_mem {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb0 : 0 < b) :
    a * x / b ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Set.mem_Icc] at hx ⊢
  rw [le_div_iff₀ hb0, div_le_iff₀ hb0]
  constructor <;> nlinarith

private lemma unitIcc_shared_props :
    let E : Set ℝ := Set.Icc (-1 : ℝ) 1
    let q : E := ⟨0, by simp [E]⟩
    let A : E → E := fun x ↦ ⟨x.1 / 4, icc_div_mem x.2 (by norm_num)⟩
    let B : E → E := fun x ↦ ⟨x.1 / 6, icc_div_mem x.2 (by norm_num)⟩
    let S : E → E := fun x ↦ ⟨x.1 / 2, icc_div_mem x.2 (by norm_num)⟩
    let T : E → E := fun x ↦ ⟨x.1 / 3, icc_div_mem x.2 (by norm_num)⟩
    ∃ (hq : StarConvex ℝ q.1 E),
      range A ⊆ range S ∩ range T ∧ range B ⊆ range S ∩ range T ∧
      SatisfiesGregusQuadIneq E q A B S T (1 / 2) (1 / 4) (1 / 2) ∧
      (∀ x y : E, ‖(A x).1 - (B y).1‖ ≤ ‖(S x).1 - (T y).1‖) ∧
      ReciprocallyContinuousOn E A S ∧ ReciprocallyContinuousOn E B T ∧
      IsCqCommutingOn E q hq S A ∧ IsCqCommutingOn E q hq T B ∧
      IsQAffineOn E q S ∧ IsQAffineOn E q T ∧
      IsCompact (range S) ∧
      IsWeaklyContinuousOn E S ∧ IsWeaklyContinuousOn E T ∧
      IsSeqWeaklyContinuousOn E S ∧ IsSeqWeaklyContinuousOn E T ∧
      IsDemiclosedAtOn E (fun x ↦ (S x).1 - (A x).1) 0 ∧
      IsDemiclosedAtOn E (fun x ↦ (T x).1 - (B x).1) 0 ∧
      IsCompact (toWeakSpace ℝ ℝ '' E) ∧
      IsCompact (toWeakSpace ℝ ℝ '' (Subtype.val '' range S)) := by
  intro E q A B S T
  have hq : StarConvex ℝ q.1 E := (convex_Icc (-1 : ℝ) 1).starConvex q.2
  have hA_cont : Continuous A := Continuous.subtype_mk (continuous_subtype_val.div_const 4) _
  have hB_cont : Continuous B := Continuous.subtype_mk (continuous_subtype_val.div_const 6) _
  have hS_cont : Continuous S := Continuous.subtype_mk (continuous_subtype_val.div_const 2) _
  have hT_cont : Continuous T := Continuous.subtype_mk (continuous_subtype_val.div_const 3) _
  have : CompactSpace E := isCompact_iff_compactSpace.mp isCompact_Icc
  refine ⟨hq, ?_, ?_, ?_, ?_,
    Continuous.reciprocallyContinuousOn hA_cont hS_cont,
    Continuous.reciprocallyContinuousOn hB_cont hT_cont,
    Commute.isCqCommutingOn hq fun x ↦ Subtype.ext (by dsimp [S, A]; ring),
    Commute.isCqCommutingOn hq fun x ↦ Subtype.ext (by dsimp [T, B]; ring),
    ⟨hq, fun x l _ _ _ ↦ by dsimp [S, q]; ring⟩,
    ⟨hq, fun x l _ _ _ ↦ by dsimp [T, q]; ring⟩,
    isCompact_range hS_cont,
    isWeaklyContinuousOn_of_continuous_real hS_cont,
    isWeaklyContinuousOn_of_continuous_real hT_cont,
    isSeqWeaklyContinuousOn_of_continuous_real hS_cont,
    isSeqWeaklyContinuousOn_of_continuous_real hT_cont,
    isDemiclosedAtOn_of_continuous_real
      ((continuous_subtype_val.comp hS_cont).sub (continuous_subtype_val.comp hA_cont)) 0,
    isDemiclosedAtOn_of_continuous_real
      ((continuous_subtype_val.comp hT_cont).sub (continuous_subtype_val.comp hB_cont)) 0,
    isCompact_Icc.image (toWeakSpaceCLM ℝ ℝ).continuous,
    ((isCompact_range hS_cont).image continuous_subtype_val).image
      (toWeakSpaceCLM ℝ ℝ).continuous⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨⟨⟨x.1 / 2, icc_div_mem x.2 (by norm_num)⟩, Subtype.ext (by dsimp [S, A]; ring)⟩,
      ⟨⟨3 * x.1 / 4, icc_scale_mem x.2 (by norm_num) (by norm_num) (by norm_num)⟩,
        Subtype.ext (by dsimp [T, A]; ring)⟩⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨⟨⟨x.1 / 3, icc_div_mem x.2 (by norm_num)⟩, Subtype.ext (by dsimp [S, B]; ring)⟩,
      ⟨⟨x.1 / 2, icc_div_mem x.2 (by norm_num)⟩, Subtype.ext (by dsimp [T, B]; ring)⟩⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun x y ↦ ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hlhs : |(A x).1 - (B y).1| ^ 2 = (1 / 4 : ℝ) * |(S x).1 - (T y).1| ^ 2 := by
      dsimp [A, B, S, T]
      rw [show x.1 / 4 - y.1 / 6 = (1 / 2 : ℝ) * (x.1 / 2 - y.1 / 3) by ring, abs_mul,
        abs_of_pos (by norm_num), mul_pow]
      ring
    have hmax : |(S x).1 - (T y).1| ^ 2 ≤
        max (max (Metric.infDist (S x).1 (segment ℝ q.1 (A x).1) ^ 2)
              (Metric.infDist (T y).1 (segment ℝ q.1 (B y).1) ^ 2))
            (|(S x).1 - (T y).1| ^ 2) :=
      le_max_right _ _
    have hnonneg :
        0 ≤ (1 / 4 : ℝ) * max (Metric.infDist (S x).1 (segment ℝ q.1 (A x).1) *
                Metric.infDist (S x).1 (segment ℝ q.1 (B y).1))
              (Metric.infDist (T y).1 (segment ℝ q.1 (B y).1) *
                Metric.infDist (T y).1 (segment ℝ q.1 (A x).1)) +
            (1 / 2 : ℝ) * Metric.infDist (S x).1 (segment ℝ q.1 (B y).1) *
              Metric.infDist (T y).1 (segment ℝ q.1 (A x).1) := by
      have := Metric.infDist_nonneg (x := (S x).1) (s := segment ℝ q.1 (A x).1)
      have := Metric.infDist_nonneg (x := (T y).1) (s := segment ℝ q.1 (B y).1)
      have := Metric.infDist_nonneg (x := (S x).1) (s := segment ℝ q.1 (B y).1)
      have := Metric.infDist_nonneg (x := (T y).1) (s := segment ℝ q.1 (A x).1)
      positivity
    have hsq_nonneg : 0 ≤ |(S x).1 - (T y).1| ^ 2 := sq_nonneg _
    linarith
  · intro x y
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp [A, B, S, T]
    rw [show x.1 / 4 - y.1 / 6 = (1 / 2 : ℝ) * (x.1 / 2 - y.1 / 3) by ring, abs_mul,
      abs_of_pos (by norm_num)]
    linarith [abs_nonneg (x.1 / 2 - y.1 / 3)]

/-- Unconditional non-degenerate witness for Theorem 2.1
(`gregusQuad_commonFixedPt_of_reciprocallyContinuous`) on $E = [-1, 1]$ with $q = 0$,
$A(x) = x/4$, $B(x) = x/6$, $S(x) = x/2$, $T(x) = x/3$, and
$(c_1, c_2, c_3) = (1/2, 1/4, 1/2)$. -/
theorem nonvacuous_gregusQuad_of_reciprocallyContinuous :
    let E : Set ℝ := Set.Icc (-1 : ℝ) 1
    let A : E → E := fun x ↦ ⟨x.1 / 4, by
      rw [Set.mem_Icc]; constructor <;> linarith [x.2.1, x.2.2]⟩
    let B : E → E := fun x ↦ ⟨x.1 / 6, by
      rw [Set.mem_Icc]; constructor <;> linarith [x.2.1, x.2.2]⟩
    let S : E → E := fun x ↦ ⟨x.1 / 2, by
      rw [Set.mem_Icc]; constructor <;> linarith [x.2.1, x.2.2]⟩
    let T : E → E := fun x ↦ ⟨x.1 / 3, by
      rw [Set.mem_Icc]; constructor <;> linarith [x.2.1, x.2.2]⟩
    ∃ z : E, A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
  intro E A B S T
  obtain ⟨hq, hA_sub, hB_sub, hquad, _, hrcAS, hrcBT, hcqSA, hcqTB, hSq, hTq, hcompS, _⟩ :=
    unitIcc_shared_props
  exact gregusQuad_commonFixedPt_of_reciprocallyContinuous hq
    (hA_sub.trans inter_subset_right) (hB_sub.trans inter_subset_left)
    hquad (Or.inl ⟨hrcAS, hrcBT⟩) hcqSA hcqTB hSq hTq (Or.inl hcompS)

/-- Unconditional non-degenerate witness for Corollary 2.2
(`gregusMax_commonFixedPt_of_reciprocallyContinuous`) on $E = [-1, 1]$ with $q = 0$,
$A(x) = x/4$, $B(x) = x/6$, $S(x) = x/2$, and $T(x) = x/3$. -/
theorem nonvacuous_gregusMax_of_reciprocallyContinuous :
    let E : Set ℝ := Set.Icc (-1 : ℝ) 1
    let A : E → E := fun x ↦ ⟨x.1 / 4, by
      rw [Set.mem_Icc]; constructor <;> linarith [x.2.1, x.2.2]⟩
    let B : E → E := fun x ↦ ⟨x.1 / 6, by
      rw [Set.mem_Icc]; constructor <;> linarith [x.2.1, x.2.2]⟩
    let S : E → E := fun x ↦ ⟨x.1 / 2, by
      rw [Set.mem_Icc]; constructor <;> linarith [x.2.1, x.2.2]⟩
    let T : E → E := fun x ↦ ⟨x.1 / 3, by
      rw [Set.mem_Icc]; constructor <;> linarith [x.2.1, x.2.2]⟩
    ∃ z : E, A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
  intro E A B S T
  obtain ⟨hq, hA_sub, hB_sub, _, hmax, hrcAS, hrcBT, hcqSA, hcqTB, hSq, hTq, hcompS, _⟩ :=
    unitIcc_shared_props
  exact gregusMax_commonFixedPt_of_reciprocallyContinuous hq
    (hA_sub.trans inter_subset_right) (hB_sub.trans inter_subset_left)
    (fun x y ↦ (hmax x y).trans (le_max_right _ _))
    (Or.inl ⟨hrcAS, hrcBT⟩) hcqSA hcqTB hSq hTq (Or.inl hcompS)

/-- Unconditional non-degenerate witness for Theorem 2.3
(`gregusQuad_commonFixedPt_of_weakCompact`) on $E = [-1, 1]$ with $q = 0$,
$A(x) = x/4$, $B(x) = x/6$, $S(x) = x/2$, $T(x) = x/3$, and
$(c_1, c_2, c_3) = (1/2, 1/4, 1/2)$. -/
theorem nonvacuous_gregusQuad_of_weakCompact :
    let E : Set ℝ := Set.Icc (-1 : ℝ) 1
    let A : E → E := fun x ↦ ⟨x.1 / 4, by
      rw [Set.mem_Icc]; constructor <;> linarith [x.2.1, x.2.2]⟩
    let B : E → E := fun x ↦ ⟨x.1 / 6, by
      rw [Set.mem_Icc]; constructor <;> linarith [x.2.1, x.2.2]⟩
    let S : E → E := fun x ↦ ⟨x.1 / 2, by
      rw [Set.mem_Icc]; constructor <;> linarith [x.2.1, x.2.2]⟩
    let T : E → E := fun x ↦ ⟨x.1 / 3, by
      rw [Set.mem_Icc]; constructor <;> linarith [x.2.1, x.2.2]⟩
    ∃ z : E, A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
  intro E A B S T
  obtain ⟨hq, hA_sub, hB_sub, hquad, _, _, _, hcqSA, hcqTB, hSq, hTq, _, _, _, hSw, hTw,
    hdSA, hdTB, _, hwS⟩ := unitIcc_shared_props
  exact gregusQuad_commonFixedPt_of_weakCompact hq
    (hA_sub.trans inter_subset_right) (hB_sub.trans inter_subset_left)
    hquad hcqSA hcqTB hSq hTq hSw hTw hdSA hdTB (Or.inl hwS)

/-- Unconditional non-degenerate witness for Corollary 2.4
(`gregusMax_commonFixedPt_of_weakCompact`) on $E = [-1, 1]$ with $q = 0$,
$A(x) = x/4$, $B(x) = x/6$, $S(x) = x/2$, and $T(x) = x/3$. -/
theorem nonvacuous_gregusMax_of_weakCompact :
    let E : Set ℝ := Set.Icc (-1 : ℝ) 1
    let A : E → E := fun x ↦ ⟨x.1 / 4, by
      rw [Set.mem_Icc]; constructor <;> linarith [x.2.1, x.2.2]⟩
    let B : E → E := fun x ↦ ⟨x.1 / 6, by
      rw [Set.mem_Icc]; constructor <;> linarith [x.2.1, x.2.2]⟩
    let S : E → E := fun x ↦ ⟨x.1 / 2, by
      rw [Set.mem_Icc]; constructor <;> linarith [x.2.1, x.2.2]⟩
    let T : E → E := fun x ↦ ⟨x.1 / 3, by
      rw [Set.mem_Icc]; constructor <;> linarith [x.2.1, x.2.2]⟩
    ∃ z : E, A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
  intro E A B S T
  obtain ⟨hq, hA_sub, hB_sub, _, hmax, _, _, hcqSA, hcqTB, hSq, hTq, _, _, _, hSw, hTw,
    hdSA, hdTB, _, hwS⟩ := unitIcc_shared_props
  exact gregusMax_commonFixedPt_of_weakCompact hq
    (hA_sub.trans inter_subset_right) (hB_sub.trans inter_subset_left)
    (fun x y ↦ (hmax x y).trans (le_max_right _ _))
    hcqSA hcqTB hSq hTq hSw hTw hdSA hdTB (Or.inl hwS)

/-- Unconditional non-degenerate witness for Corollary 2.5 (`nashine_commonFixedPt_of_weakCompact`)
on $E = [-1, 1]$ with $q = 0$, $A(x) = x/4$, $B(x) = x/6$, $S(x) = x/2$, and $T(x) = x/3$. -/
theorem nonvacuous_nashine_of_weakCompact :
    let E : Set ℝ := Set.Icc (-1 : ℝ) 1
    let A : E → E := fun x ↦ ⟨x.1 / 4, by
      rw [Set.mem_Icc]; constructor <;> linarith [x.2.1, x.2.2]⟩
    let B : E → E := fun x ↦ ⟨x.1 / 6, by
      rw [Set.mem_Icc]; constructor <;> linarith [x.2.1, x.2.2]⟩
    let S : E → E := fun x ↦ ⟨x.1 / 2, by
      rw [Set.mem_Icc]; constructor <;> linarith [x.2.1, x.2.2]⟩
    let T : E → E := fun x ↦ ⟨x.1 / 3, by
      rw [Set.mem_Icc]; constructor <;> linarith [x.2.1, x.2.2]⟩
    ∃ z : E, A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
  intro E A B S T
  obtain ⟨hq, hA_sub, hB_sub, _, hmax, _, _, _, _, hSq, hTq, _, hSw_top, hTw_top, _, _,
    hdSA, hdTB, hwE, _⟩ := unitIcc_shared_props
  exact nashine_commonFixedPt_of_weakCompact hwE hq
    hSq.apply_starCenter hTq.apply_starCenter
    hSq.isAffineAtOn hTq.isAffineAtOn hSw_top hTw_top
    ⟨hA_sub, fun x ↦ Subtype.ext (by dsimp [A, S]; ring),
      fun x ↦ Subtype.ext (by dsimp [A, T]; ring)⟩
    ⟨hB_sub, fun x ↦ Subtype.ext (by dsimp [B, S]; ring),
      fun x ↦ Subtype.ext (by dsimp [B, T]; ring)⟩
    (fun x y _ ↦ hmax x y) hdSA hdTB

end Section2Witnesses

section Section3Witnesses

private def stripSet : Set (ℝ × ℝ) :=
  {p | 1 ≤ p.1 ∧ p.1 ≤ 2 ∧ |p.2| ≤ 1}

private lemma infDist_origin_stripSet : Metric.infDist ((0 : ℝ), (0 : ℝ)) stripSet = 1 := by
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈ stripSet := by simp [stripSet]
  refine le_antisymm ?_ ((Metric.le_infDist ⟨((1 : ℝ), (0 : ℝ)), h10⟩).mpr fun p hp ↦ ?_)
  · have hle : Metric.infDist ((0 : ℝ), (0 : ℝ)) stripSet ≤
        dist ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) :=
      Metric.infDist_le_dist_of_mem h10
    have hdist : dist ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) = 1 := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      norm_num
    linarith
  · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [zero_sub, abs_neg, le_max_iff]
    left
    exact hp.1.trans (le_abs_self p.1)

private lemma mem_bestApproximants_stripSet_iff {p : ℝ × ℝ} :
    p ∈ bestApproximants stripSet ((0 : ℝ), (0 : ℝ)) ↔ p.1 = 1 ∧ |p.2| ≤ 1 := by
  rw [mem_bestApproximants_iff, infDist_origin_stripSet]
  constructor
  · rintro ⟨⟨hp1, _, hp2⟩, hnorm⟩
    have hmax : max |p.1| |p.2| = 1 := by
      simpa [Prod.norm_def, Real.norm_eq_abs] using hnorm
    have habs1 : |p.1| = p.1 := abs_of_nonneg (by linarith)
    rw [habs1] at hmax
    have hp1_le : p.1 ≤ 1 := hmax ▸ le_max_left p.1 |p.2|
    exact ⟨le_antisymm hp1_le hp1, hp2⟩
  · rintro ⟨hp1, hp2⟩
    refine ⟨⟨by linarith, by linarith, hp2⟩, ?_⟩
    simp [Prod.norm_def, Real.norm_eq_abs, hp1, max_eq_left hp2]

/-- The best-approximant set $P_E(0, 0) = \{1\} \times [-1, 1]$ for $E = [1, 2] \times [-1, 1]$ in
$(\mathbb{R} \times \mathbb{R}, \|\cdot\|_\infty)$ contains distinct points $(1, 1) \neq (1, -1)$
while $(0, 0) \notin E$. -/
theorem stripSet_bestApproximants_nontrivial :
    let E : Set (ℝ × ℝ) := {p | 1 ≤ p.1 ∧ p.1 ≤ 2 ∧ |p.2| ≤ 1}
    ((0 : ℝ), (0 : ℝ)) ∉ E ∧
      ∃ p₁ ∈ bestApproximants E ((0 : ℝ), (0 : ℝ)),
      ∃ p₂ ∈ bestApproximants E ((0 : ℝ), (0 : ℝ)), p₁ ≠ p₂ := by
  intro E
  change ((0 : ℝ), (0 : ℝ)) ∉ stripSet ∧
    ∃ p₁ ∈ bestApproximants stripSet ((0 : ℝ), (0 : ℝ)),
    ∃ p₂ ∈ bestApproximants stripSet ((0 : ℝ), (0 : ℝ)), p₁ ≠ p₂
  refine ⟨fun ⟨h1, _⟩ ↦ by norm_num at h1,
    ((1 : ℝ), (1 : ℝ)), mem_bestApproximants_stripSet_iff.mpr (by norm_num),
    ((1 : ℝ), (-1 : ℝ)), mem_bestApproximants_stripSet_iff.mpr (by norm_num), ?_⟩
  intro h
  have h2 : (1 : ℝ) = -1 := congrArg Prod.snd h
  norm_num at h2

private lemma stripSet_shared_props :
    let P := bestApproximants stripSet ((0 : ℝ), (0 : ℝ))
    let q : P := ⟨((1 : ℝ), (0 : ℝ)), mem_bestApproximants_stripSet_iff.mpr (by norm_num)⟩
    let A : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 / 2)
    let B : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 / 2)
    let S : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, -p.2)
    let T : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, -p.2)
    ∃ (hq : StarConvex ℝ q.1 P) (hSP : MapsTo S P P) (hTP : MapsTo T P P),
      A ((0 : ℝ), (0 : ℝ)) = ((0 : ℝ), (0 : ℝ)) ∧
      B ((0 : ℝ), (0 : ℝ)) = ((0 : ℝ), (0 : ℝ)) ∧
      S ((0 : ℝ), (0 : ℝ)) = ((0 : ℝ), (0 : ℝ)) ∧
      T ((0 : ℝ), (0 : ℝ)) = ((0 : ℝ), (0 : ℝ)) ∧
      MapsTo A (frontier stripSet) stripSet ∧
      MapsTo B (frontier stripSet) stripSet ∧
      S q.1 = q.1 ∧ T q.1 = q.1 ∧
      S '' P = P ∧ T '' P = P ∧
      IsAffineOn P (hSP.restrict S _ _) ∧
      IsAffineOn P (hTP.restrict T _ _) ∧
      IsCompact P ∧
      IsCompact (toWeakSpace ℝ (ℝ × ℝ) '' P) ∧
      (∀ x ∈ P, ‖A x - B ((0 : ℝ), (0 : ℝ))‖ ^ 2 ≤ ‖S x - T ((0 : ℝ), (0 : ℝ))‖ ^ 2) ∧
      (∀ y ∈ P, ‖A ((0 : ℝ), (0 : ℝ)) - B y‖ ^ 2 ≤ ‖S ((0 : ℝ), (0 : ℝ)) - T y‖ ^ 2) ∧
      (∀ x ∈ P, ∀ y ∈ P,
        ‖A x - B y‖ ^ 2 ≤
          (1 / 2 : ℝ) * max (max (Metric.infDist (S x) (segment ℝ q.1 (A x)) ^ 2)
                (Metric.infDist (T y) (segment ℝ q.1 (B y)) ^ 2))
              (‖S x - T y‖ ^ 2) +
            (1 / 4 : ℝ) * max (Metric.infDist (S x) (segment ℝ q.1 (A x)) *
                  Metric.infDist (S x) (segment ℝ q.1 (B y)))
                (Metric.infDist (T y) (segment ℝ q.1 (B y)) *
                  Metric.infDist (T y) (segment ℝ q.1 (A x))) +
            (1 / 2 : ℝ) * Metric.infDist (S x) (segment ℝ q.1 (B y)) *
              Metric.infDist (T y) (segment ℝ q.1 (A x))) ∧
      (∀ (hAP : MapsTo A P P) (hBP : MapsTo B P P),
        ReciprocallyContinuousOn P (hAP.restrict A _ _) (hSP.restrict S _ _) ∧
        ReciprocallyContinuousOn P (hBP.restrict B _ _) (hTP.restrict T _ _)) ∧
      IsSeqWeaklyContinuousOn P (hSP.restrict S _ _) ∧
      IsSeqWeaklyContinuousOn P (hTP.restrict T _ _) ∧
      IsDemiclosedAtOn P (fun x ↦ S x.1 - A x.1) ((0 : ℝ), (0 : ℝ)) ∧
      IsDemiclosedAtOn P (fun x ↦ T x.1 - B x.1) ((0 : ℝ), (0 : ℝ)) ∧
      (∀ (hAP : MapsTo A P P), IsCqCommutingOn P q hq (hSP.restrict S _ _) (hAP.restrict A _ _)) ∧
      (∀ (hBP : MapsTo B P P),
        IsCqCommutingOn P q hq (hTP.restrict T _ _) (hBP.restrict B _ _)) := by
  intro P q A B S T
  have hq : StarConvex ℝ q.1 P := by
    intro p hp a b ha hb hab
    rw [mem_bestApproximants_stripSet_iff] at hp ⊢
    refine ⟨by simp [q, hp.1, hab], ?_⟩
    simp only [q, Prod.smul_snd, Prod.snd_add, smul_eq_mul, mul_zero, zero_add]
    calc |b * p.2| = b * |p.2| := by rw [abs_mul, abs_of_nonneg hb]
      _ ≤ b * 1 := mul_le_mul_of_nonneg_left hp.2 hb
      _ ≤ a + b := by linarith
      _ = 1 := hab
  have hSP : MapsTo S P P := fun p hp ↦ by
    rw [mem_bestApproximants_stripSet_iff] at hp ⊢
    exact ⟨hp.1, by simp [S, hp.2]⟩
  have hS_img : S '' P = P :=
    Subset.antisymm hSP.image_subset fun p hp ↦ ⟨S p, hSP hp, by simp [S]⟩
  have hcomp : IsCompact P := by
    have heq : P = (Set.Icc (1 : ℝ) 1) ×ˢ (Set.Icc (-1 : ℝ) 1) := by
      ext p
      rw [mem_bestApproximants_stripSet_iff, Set.mem_prod, Set.mem_Icc, Set.mem_Icc, abs_le]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1.ge, h1.le⟩, h2⟩, fun ⟨⟨h1, h1'⟩, h2⟩ ↦ ⟨le_antisymm h1' h1, h2⟩⟩
    rw [heq]
    exact isCompact_Icc.prod isCompact_Icc
  have hfront : MapsTo A (frontier stripSet) stripSet := by
    have hcl : IsClosed stripSet := by
      have heq : stripSet = (Set.Icc (1 : ℝ) 2) ×ˢ (Set.Icc (-1 : ℝ) 1) := by
        ext p
        rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
        simp [stripSet, abs_le, and_assoc]
      rw [heq]
      exact isClosed_Icc.prod isClosed_Icc
    intro p hp
    have hpE := hcl.frontier_subset hp
    refine ⟨hpE.1, hpE.2.1, ?_⟩
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hpE.2.2]
  have hA_cont : Continuous A := continuous_fst.prodMk (continuous_snd.div_const 2)
  have hS_cont : Continuous S := continuous_fst.prodMk continuous_snd.neg
  have hS_sub_cont : Continuous (hSP.restrict S P P) :=
    Continuous.subtype_mk (hS_cont.comp continuous_subtype_val) _
  refine ⟨hq, hSP, hSP, by simp [A], by simp [B], by simp [S], by simp [T],
    hfront, hfront, by simp [q, S], by simp [q, T], hS_img, hS_img,
    fun x y l _ _ _ ↦ by ext <;> simp [S]; ring,
    fun x y l _ _ _ ↦ by ext <;> simp [T]; ring,
    hcomp, hcomp.image (toWeakSpaceCLM ℝ (ℝ × ℝ)).continuous,
    ?_, ?_, ?_,
    fun hAP hBP ↦ ⟨
      Continuous.reciprocallyContinuousOn
        (Continuous.subtype_mk (hA_cont.comp continuous_subtype_val) _) hS_sub_cont,
      Continuous.reciprocallyContinuousOn
        (Continuous.subtype_mk (hA_cont.comp continuous_subtype_val) _) hS_sub_cont⟩,
    isSeqWeaklyContinuousOn_of_continuous_prod hS_sub_cont,
    isSeqWeaklyContinuousOn_of_continuous_prod hS_sub_cont,
    isDemiclosedAtOn_of_continuous_prod
      ((hS_cont.comp continuous_subtype_val).sub (hA_cont.comp continuous_subtype_val)) (0, 0),
    isDemiclosedAtOn_of_continuous_prod
      ((hS_cont.comp continuous_subtype_val).sub (hA_cont.comp continuous_subtype_val)) (0, 0),
    fun _ ↦ Commute.isCqCommutingOn hq fun x ↦ by
      apply Subtype.ext; ext <;> simp [S, A, neg_div],
    fun _ ↦ Commute.isCqCommutingOn hq fun x ↦ by
      apply Subtype.ext; ext <;> simp [T, B, neg_div]⟩
  · intro x hx
    rw [mem_bestApproximants_stripSet_iff] at hx
    have h1 : ‖A x - B ((0 : ℝ), (0 : ℝ))‖ = 1 := by
      simp [A, B, Prod.norm_def, Real.norm_eq_abs, hx.1,
        max_eq_left (by linarith [hx.2] : |x.2| / 2 ≤ 1)]
    have h2 : ‖S x - T ((0 : ℝ), (0 : ℝ))‖ = 1 := by
      simp [S, T, Prod.norm_def, Real.norm_eq_abs, hx.1, max_eq_left hx.2]
    rw [h1, h2]
  · intro y hy
    rw [mem_bestApproximants_stripSet_iff] at hy
    have h1 : ‖A ((0 : ℝ), (0 : ℝ)) - B y‖ = 1 := by
      simp [A, B, Prod.norm_def, Real.norm_eq_abs, hy.1,
        max_eq_left (by linarith [hy.2] : |y.2| / 2 ≤ 1)]
    have h2 : ‖S ((0 : ℝ), (0 : ℝ)) - T y‖ = 1 := by
      simp [S, T, Prod.norm_def, Real.norm_eq_abs, hy.1, max_eq_left hy.2]
    rw [h1, h2]
  · intro x hx y hy
    rw [mem_bestApproximants_stripSet_iff] at hx hy
    have hAB : ‖A x - B y‖ = |x.2 - y.2| / 2 := by
      simp only [A, B, Prod.norm_def, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub, hx.1, hy.1,
        sub_self, abs_zero]
      rw [max_eq_right (abs_nonneg _), ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hST : ‖S x - T y‖ = |x.2 - y.2| := by
      simp only [S, T, Prod.norm_def, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub, hx.1, hy.1,
        sub_self, abs_zero]
      rw [max_eq_right (abs_nonneg _), show -x.2 - -y.2 = -(x.2 - y.2) by ring, abs_neg]
    have hlhs : ‖A x - B y‖ ^ 2 = (1 / 4 : ℝ) * ‖S x - T y‖ ^ 2 := by rw [hAB, hST]; ring
    have hmax : ‖S x - T y‖ ^ 2 ≤
        max (max (Metric.infDist (S x) (segment ℝ q.1 (A x)) ^ 2)
              (Metric.infDist (T y) (segment ℝ q.1 (B y)) ^ 2))
            (‖S x - T y‖ ^ 2) :=
      le_max_right _ _
    have hnonneg :
        0 ≤ (1 / 4 : ℝ) * max (Metric.infDist (S x) (segment ℝ q.1 (A x)) *
                Metric.infDist (S x) (segment ℝ q.1 (B y)))
              (Metric.infDist (T y) (segment ℝ q.1 (B y)) *
                Metric.infDist (T y) (segment ℝ q.1 (A x))) +
            (1 / 2 : ℝ) * Metric.infDist (S x) (segment ℝ q.1 (B y)) *
              Metric.infDist (T y) (segment ℝ q.1 (A x)) := by
      have := Metric.infDist_nonneg (x := S x) (s := segment ℝ q.1 (A x))
      have := Metric.infDist_nonneg (x := T y) (s := segment ℝ q.1 (B y))
      have := Metric.infDist_nonneg (x := S x) (s := segment ℝ q.1 (B y))
      have := Metric.infDist_nonneg (x := T y) (s := segment ℝ q.1 (A x))
      positivity
    have hsq_nonneg : 0 ≤ ‖S x - T y‖ ^ 2 := sq_nonneg _
    linarith

/-- Unconditional non-degenerate witness for Theorem 3.2
(`invariantApprox_commonFixedPt_of_compact`) on $X = \mathbb{R} \times \mathbb{R}$ with
$E = [1, 2] \times [-1, 1]$, $u = (0, 0)$, $P_E(u) = \{1\} \times [-1, 1]$, $q = (1, 0)$,
$A(x, y) = B(x, y) = (x, y/2)$, $S(x, y) = T(x, y) = (x, -y)$, and
$(c_1, c_2, c_3) = (1/2, 1/4, 1/2)$. -/
theorem nonvacuous_invariantApprox_of_compact :
    let E : Set (ℝ × ℝ) := {p | 1 ≤ p.1 ∧ p.1 ≤ 2 ∧ |p.2| ≤ 1}
    let u : ℝ × ℝ := (0, 0)
    let A : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 / 2)
    let B : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 / 2)
    let S : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, -p.2)
    let T : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, -p.2)
    ∃ z ∈ bestApproximants E u, A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
  intro E u A B S T
  change ∃ z ∈ bestApproximants stripSet ((0 : ℝ), (0 : ℝ)),
    A z = z ∧ B z = z ∧ S z = z ∧ T z = z
  obtain ⟨hq, hSP, hTP, hAu, hBu, hSu, hTu, hAf, hBf, hSq, hTq, hSi, hTi, hSa, hTa,
    hcomp, _, huR, huL, hP, hrc, _, _, _, _, hcqSA, hcqTB⟩ := stripSet_shared_props
  exact invariantApprox_commonFixedPt_of_compact
    ⟨hAu, hBu, hSu, hTu⟩ hAf hBf hq ⟨hSq, hTq⟩ hSi hTi hSP hTP hSa hTa hcomp
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    huR huL hP (fun hAP hBP ↦ Or.inl (hrc hAP hBP)) hcqSA hcqTB

/-- Unconditional non-degenerate witness for Theorem 3.3
(`invariantApprox_commonFixedPt_of_weakCompact`) on $X = \mathbb{R} \times \mathbb{R}$ with
$E = [1, 2] \times [-1, 1]$, $u = (0, 0)$, $P_E(u) = \{1\} \times [-1, 1]$, $q = (1, 0)$,
$A(x, y) = B(x, y) = (x, y/2)$, $S(x, y) = T(x, y) = (x, -y)$, and
$(c_1, c_2, c_3) = (1/2, 1/4, 1/2)$. -/
theorem nonvacuous_invariantApprox_of_weakCompact :
    let E : Set (ℝ × ℝ) := {p | 1 ≤ p.1 ∧ p.1 ≤ 2 ∧ |p.2| ≤ 1}
    let u : ℝ × ℝ := (0, 0)
    let A : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 / 2)
    let B : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 / 2)
    let S : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, -p.2)
    let T : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, -p.2)
    ∃ z ∈ bestApproximants E u, A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
  intro E u A B S T
  change ∃ z ∈ bestApproximants stripSet ((0 : ℝ), (0 : ℝ)),
    A z = z ∧ B z = z ∧ S z = z ∧ T z = z
  obtain ⟨hq, hSP, hTP, hAu, hBu, hSu, hTu, hAf, hBf, hSq, hTq, hSi, hTi, hSa, hTa,
    _, hwcomp, huR, huL, hP, _, hSw, hTw, hdSA, hdTB, hcqSA, hcqTB⟩ := stripSet_shared_props
  exact invariantApprox_commonFixedPt_of_weakCompact
    ⟨hAu, hBu, hSu, hTu⟩ hAf hBf hq ⟨hSq, hTq⟩ hSi hTi hSP hTP hSa hTa hwcomp
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    huR huL hP hSw hTw hdSA hdTB hcqSA hcqTB

end Section3Witnesses

section ErrataCounterexamples

/-- Counterexample to the literal statement of Corollary 2.4 in `arXiv:2507.02881v1` (line 609,
which cites "(i) and (iii) of Theorem 2.1" instead of "(i) and (iv)"): on $E = [-1, 1]$ with
$q = 0$, $S(x) = T(x) = -x$, and $A(x) = B(x) = 1$, all stated hypotheses hold while
$A, B, S, T$ have no common fixed point in $E$. -/
theorem cor2_4_fails_with_cond_iii_instead_of_iv :
    let E : Set ℝ := Set.Icc (-1 : ℝ) 1
    let q : E := ⟨0, by simp [E]⟩
    let A : E → E := fun _ ↦ ⟨1, by simp [E]⟩
    let B : E → E := fun _ ↦ ⟨1, by simp [E]⟩
    let S : E → E := fun x ↦ ⟨-x.1, by
      rw [Set.mem_Icc]; constructor <;> linarith [x.2.1, x.2.2]⟩
    let T : E → E := fun x ↦ ⟨-x.1, by
      rw [Set.mem_Icc]; constructor <;> linarith [x.2.1, x.2.2]⟩
    StarConvex ℝ q.1 E ∧
      range A ⊆ range T ∧ range B ⊆ range S ∧
      (∀ x y : E,
        ‖(A x).1 - (B y).1‖ ≤
          max (max (Metric.infDist (S x).1 (segment ℝ q.1 (A x).1))
                (Metric.infDist (T y).1 (segment ℝ q.1 (B y).1)))
              ‖(S x).1 - (T y).1‖) ∧
      ((ReciprocallyContinuousOn E A S ∧ ReciprocallyContinuousOn E B T) ∨
        (ReciprocallyContinuousOn E A T ∧ ReciprocallyContinuousOn E B S)) ∧
      IsQAffineOn E q S ∧ IsQAffineOn E q T ∧
      IsSeqWeaklyContinuousOn E S ∧ IsSeqWeaklyContinuousOn E T ∧
      IsDemiclosedAtOn E (fun x ↦ (S x).1 - (A x).1) 0 ∧
      IsDemiclosedAtOn E (fun x ↦ (T x).1 - (B x).1) 0 ∧
      IsCompact (toWeakSpace ℝ ℝ '' (Subtype.val '' range S)) ∧
      ¬ ∃ z : E, A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
  intro E q A B S T
  have hq : StarConvex ℝ q.1 E := (convex_Icc (-1 : ℝ) 1).starConvex q.2
  have hA_cont : Continuous A := continuous_const
  have hS_cont : Continuous S := Continuous.subtype_mk continuous_subtype_val.neg _
  have : CompactSpace E := isCompact_iff_compactSpace.mp isCompact_Icc
  have hwS : IsCompact (toWeakSpace ℝ ℝ '' (Subtype.val '' range S)) :=
    ((isCompact_range hS_cont).image continuous_subtype_val).image
      (toWeakSpaceCLM ℝ ℝ).continuous
  refine ⟨hq, ?_, ?_, ?_,
    Or.inl ⟨Continuous.reciprocallyContinuousOn hA_cont hS_cont,
      Continuous.reciprocallyContinuousOn hA_cont hS_cont⟩,
    ⟨hq, fun x l _ _ _ ↦ by dsimp [S, q]; ring⟩,
    ⟨hq, fun x l _ _ _ ↦ by dsimp [T, q]; ring⟩,
    isSeqWeaklyContinuousOn_of_continuous_real hS_cont,
    isSeqWeaklyContinuousOn_of_continuous_real hS_cont,
    isDemiclosedAtOn_of_continuous_real
      ((continuous_subtype_val.comp hS_cont).sub (continuous_subtype_val.comp hA_cont)) 0,
    isDemiclosedAtOn_of_continuous_real
      ((continuous_subtype_val.comp hS_cont).sub (continuous_subtype_val.comp hA_cont)) 0,
    hwS, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨⟨-1, by simp [E]⟩, Subtype.ext (by dsimp [T, A]; norm_num)⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨⟨-1, by simp [E]⟩, Subtype.ext (by dsimp [S, B]; norm_num)⟩
  · intro x y
    have hlhs : ‖(A x).1 - (B y).1‖ = 0 := by simp [A, B]
    rw [hlhs]
    exact le_trans (norm_nonneg _) (le_max_right _ _)
  · rintro ⟨z, hAz, -, hSz, -⟩
    have h1 : (1 : ℝ) = z.1 := congrArg Subtype.val hAz
    have h2 : -z.1 = z.1 := congrArg Subtype.val hSz
    linarith

private lemma bestApproximants_unitSeg_zero :
    bestApproximants (Set.Icc (1 : ℝ) 2) (0 : ℝ) = {1} := by
  have h1 : (1 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := by norm_num
  have hinf : Metric.infDist (0 : ℝ) (Set.Icc (1 : ℝ) 2) = 1 := by
    refine le_antisymm ?_ ((Metric.le_infDist ⟨1, h1⟩).mpr fun x hx ↦ ?_)
    · have hle : Metric.infDist (0 : ℝ) (Set.Icc (1 : ℝ) 2) ≤ dist (0 : ℝ) 1 :=
        Metric.infDist_le_dist_of_mem h1
      have hdist : dist (0 : ℝ) 1 = 1 := by
        rw [Real.dist_eq]
        norm_num
      linarith
    · rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by linarith [hx.1])]
      exact hx.1
  ext x
  rw [mem_bestApproximants_iff, hinf, Set.mem_singleton_iff, Set.mem_Icc, Real.norm_eq_abs,
    zero_sub, abs_neg]
  exact ⟨fun ⟨⟨hx1, _⟩, habs⟩ ↦ by rwa [abs_of_nonneg (by linarith)] at habs,
    fun h ↦ by subst h; norm_num⟩

/-- Counterexample to the literal statements of Theorems 3.2 and 3.3 in `arXiv:2507.02881v1`
(lines 725–758), which assume $S(\partial E) \subseteq E$ and $T(\partial E) \subseteq E$
instead of $A(\partial E) \subseteq E$ and $B(\partial E) \subseteq E$: on $X = \mathbb{R}$ with
$E = [1, 2]$, $u = 0$, $q = 1 \in P_E(0) = \{1\}$, $S = T = \mathrm{id}$, and $A = B \equiv 0$,
all literal hypotheses hold while $A, B, S, T$ have no common fixed point in $P_E(0)$. -/
theorem invariantApprox_fails_without_AB_frontier :
    let E : Set ℝ := Set.Icc 1 2
    let u : ℝ := 0
    let q : bestApproximants E u := ⟨1, by
      dsimp [E, u]
      rw [bestApproximants_unitSeg_zero]
      exact Set.mem_singleton 1⟩
    let A : ℝ → ℝ := fun _ ↦ 0
    let B : ℝ → ℝ := fun _ ↦ 0
    let S : ℝ → ℝ := id
    let T : ℝ → ℝ := id
    A u = u ∧ B u = u ∧ S u = u ∧ T u = u ∧
      MapsTo S (frontier E) E ∧ MapsTo T (frontier E) E ∧
      StarConvex ℝ (1 : ℝ) (bestApproximants E u) ∧
      S q.1 = q.1 ∧ T q.1 = q.1 ∧
      IsCompact (bestApproximants E u) ∧
      (∃ (hSP : MapsTo S (bestApproximants E u) (bestApproximants E u))
         (hTP : MapsTo T (bestApproximants E u) (bestApproximants E u)),
        S '' bestApproximants E u = bestApproximants E u ∧
        T '' bestApproximants E u = bestApproximants E u ∧
        IsAffineOn (bestApproximants E u) (hSP.restrict S _ _) ∧
        IsAffineOn (bestApproximants E u) (hTP.restrict T _ _)) ∧
      (∀ x ∈ bestApproximants E u, ‖A x - B u‖ ^ 2 ≤ ‖S x - T u‖ ^ 2) ∧
      (∀ y ∈ bestApproximants E u, ‖A u - B y‖ ^ 2 ≤ ‖S u - T y‖ ^ 2) ∧
      (∀ x ∈ bestApproximants E u, ∀ y ∈ bestApproximants E u,
        ‖A x - B y‖ ^ 2 ≤
          1 * max (max (Metric.infDist (S x) (segment ℝ q.1 (A x)) ^ 2)
                (Metric.infDist (T y) (segment ℝ q.1 (B y)) ^ 2))
              (‖S x - T y‖ ^ 2) +
            0 * max (Metric.infDist (S x) (segment ℝ q.1 (A x)) *
                  Metric.infDist (S x) (segment ℝ q.1 (B y)))
                (Metric.infDist (T y) (segment ℝ q.1 (B y)) *
                  Metric.infDist (T y) (segment ℝ q.1 (A x))) +
            0 * Metric.infDist (S x) (segment ℝ q.1 (B y)) *
              Metric.infDist (T y) (segment ℝ q.1 (A x))) ∧
      ¬ ∃ z ∈ bestApproximants E u, A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
  intro E u q A B S T
  have hP : bestApproximants E u = {1} := bestApproximants_unitSeg_zero
  have hSP : MapsTo S (bestApproximants E u) (bestApproximants E u) := fun _ hx ↦ hx
  refine ⟨rfl, rfl, rfl, rfl,
    isClosed_Icc.frontier_subset, isClosed_Icc.frontier_subset,
    by rw [hP]; exact (convex_singleton 1).starConvex (Set.mem_singleton 1),
    rfl, rfl,
    by rw [hP]; exact isCompact_singleton,
    ⟨hSP, hSP, image_id _, image_id _,
      fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩,
    fun x _ ↦ by
      simp only [A, B, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      positivity,
    fun y _ ↦ by
      simp only [A, B, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      positivity,
    fun x _ y _ ↦ ?_,
    ?_⟩
  · have hlhs : ‖A x - B y‖ ^ 2 = 0 := by simp [A, B]
    rw [hlhs]
    have h0 : 0 ≤ max (max (Metric.infDist (S x) (segment ℝ q.1 (A x)) ^ 2)
        (Metric.infDist (T y) (segment ℝ q.1 (B y)) ^ 2)) (‖S x - T y‖ ^ 2) :=
      le_max_of_le_right (sq_nonneg _)
    linarith
  · rintro ⟨z, hzP, hAz, -, -, -⟩
    rw [hP, Set.mem_singleton_iff] at hzP
    dsimp [A] at hAz
    linarith

end ErrataCounterexamples

end Papers.arxiv_2507_02881
