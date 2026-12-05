module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinesha Peiris, Nadezda Sukhorukova, Julien
   Ugon, "KKT-based optimality conditions for neural network approximation", arXiv:2506.17305,
   https://arxiv.org/abs/2506.17305. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17305.Derivatives
public import Papers.arxiv_2506_17305.ConvexGeometry

/-!
# KKT and Convex-Hull Optimality Conditions for Uniform Approximation

Formalization of Section 3.1 of Vinesha Peiris, Nadezda Sukhorukova, and Julien Ugon,
*KKT-based optimality conditions for neural network approximation* (`arXiv:2506.17305v1`):

1. **General uniform-epigraph KKT extraction**: multiplier normalization `∑ i, (λ⁺_i + λ⁻_i) = 1`,
   complementary support on `uniformPosSet r z` and `uniformNegSet r z` (which are disjoint when
   `z > 0`), and directional stationarity.
2. **No-hidden-layer uniform approximation (`\label{eq:KKT1}`–`\label{eq:KKTco1}`)**: KKT vector
   equations, half-sum condition `∑_{i ∈ ℙ} λ_i = ∑_{i ∈ ℕ} λ_i = 1/2` when `σ'` is constant
   non-zero on active points, universal characterization `0 ∈ co({g_i | i ∈ ℙ} ∪ {-g_i | i ∈ ℕ})`,
   and equivalence with `co{g_i | i ∈ ℙ} ∩ co{g_i | i ∈ ℕ} ≠ ∅` under balanced positive/negative
   weights.
3. **One-hidden-layer uniform approximation (`\label{eq:KKTsingle}`–
   `\label{eq:necessary_uniform_single_geom}`)**: KKT vector equations, half-sum conditions when a
   hidden unit has constant non-zero derivative (with non-zero output weight) or constant non-zero
   activation on active points, universal convex-hull characterization, and convex-hull
   intersection necessity/sufficiency.

## Main declarations

- `Papers.arxiv_2506_17305.uniformEpigraphNLP_isKKTPoint_iff`.
- `Papers.arxiv_2506_17305.uniformNoHidden_isKKTPoint_iff`,
  `Papers.arxiv_2506_17305.uniformNoHidden_kkt_half_sum`,
  `Papers.arxiv_2506_17305.uniformNoHidden_kkt_iff_zero_mem_convexHull`,
  `Papers.arxiv_2506_17305.uniformNoHidden_localMin_zero_mem_convexHull`,
  `Papers.arxiv_2506_17305.uniformNoHidden_localMin_convexHull_inter_nonempty`.
- `Papers.arxiv_2506_17305.uniformSingleHidden_isKKTPoint_iff`,
  `Papers.arxiv_2506_17305.uniformSingleHidden_kkt_half_sum_of_const_deriv`,
  `Papers.arxiv_2506_17305.uniformSingleHidden_kkt_half_sum_of_const_act`,
  `Papers.arxiv_2506_17305.uniformSingleHidden_kkt_iff_zero_mem_convexHull`,
  `Papers.arxiv_2506_17305.uniformSingleHidden_localMin_zero_mem_convexHull`,
  `Papers.arxiv_2506_17305.uniformSingleHidden_convexHull_inter_iff`,
  `Papers.arxiv_2506_17305.uniformSingleHidden_localMin_convexHull_inter_nonempty`.

## Source correspondence

- `\label{eq:KKT1}`–`\label{eq:KKT11}`: `uniformNoHidden_isKKTPoint_iff`,
  `uniformNoHidden_kkt_half_sum`.
- `\label{eq:KKTco1}`: `uniformNoHidden_kkt_iff_zero_mem_convexHull`,
  `uniformNoHidden_localMin_convexHull_inter_nonempty`.
- `\label{eq:KKTsingle}`–`\label{eq:KKT11single}`: `uniformSingleHidden_isKKTPoint_iff`,
  `uniformSingleHidden_kkt_half_sum_of_const_deriv`,
  `uniformSingleHidden_kkt_half_sum_of_const_act`.
- `\label{eq:necessary_uniform_single_geom}`: `uniformSingleHidden_kkt_iff_zero_mem_convexHull`,
  `uniformSingleHidden_convexHull_inter_iff`,
  `uniformSingleHidden_localMin_convexHull_inter_nonempty`.

## Formalization notes

In `ArxivCOT.tex` line 282, `∑_{i ∈ ℙ} λ_i = ∑_{i ∈ ℕ} λ_i = 0.5` is deduced from the first row
of `\label{eq:KKT1}`, which requires `σ'(w T_i + w₀)` to take a common non-zero value on
`ℙ ∪ ℕ`; similarly, for one-hidden-layer networks, balanced half-sums follow when a hidden unit
has either a constant non-zero derivative (with non-zero output weight) or a constant non-zero
activation on active points. For general non-constant `σ'`,
`0 ∈ co({g_i | i ∈ ℙ} ∪ {-g_i | i ∈ ℕ})` holds unconditionally while
`co{g_i | i ∈ ℙ} ∩ co{g_i | i ∈ ℕ} ≠ ∅` requires balanced positive and negative multiplier sums.
See `Papers/arxiv_2506_17305/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Filter Set Topology BigOperators
open scoped Pointwise
open NeuralNetwork Optimization

namespace Papers.arxiv_2506_17305

/-! ### 1. General Uniform-Epigraph KKT Characterization -/

/-- A KKT point `(x, z)` of `uniformEpigraphNLP F y` is equivalent to feasibility
`∀ i, |F x i - y i| ≤ z` together with nonnegative multipliers `lamP, lamN` supported on
`uniformPosSet r z` and `uniformNegSet r z`, summing to `1`, and balancing the directional
derivatives `fderiv ℝ (F · i) x`. -/
theorem uniformEpigraphNLP_isKKTPoint_iff {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {N : ℕ} (F : P → Fin N → ℝ) (y : Fin N → ℝ) {x : P} {z : ℝ}
    (hF : ∀ i : Fin N, DifferentiableAt ℝ (fun p ↦ F p i) x) :
    (∃ (μ : Empty → ℝ) (lam : Fin N ⊕ Fin N → ℝ),
      (uniformEpigraphNLP F y).IsKKTPoint (x, z) μ lam) ↔
    (∀ i : Fin N, |F x i - y i| ≤ z) ∧
    ∃ lamP lamN : Fin N → ℝ,
      (∀ i ∈ uniformPosSet (residualVec (F x) y) z, 0 ≤ lamP i) ∧
      (∀ i ∈ uniformNegSet (residualVec (F x) y) z, 0 ≤ lamN i) ∧
      (∑ i ∈ uniformPosSet (residualVec (F x) y) z, lamP i +
        ∑ i ∈ uniformNegSet (residualVec (F x) y) z, lamN i = 1) ∧
      ∀ dx : P,
        ∑ i ∈ uniformPosSet (residualVec (F x) y) z,
          lamP i * fderiv ℝ (fun p ↦ F p i) x dx =
        ∑ i ∈ uniformNegSet (residualVec (F x) y) z,
          lamN i * fderiv ℝ (fun p ↦ F p i) x dx := by
  classical
  let r := residualVec (F x) y
  let Pos := uniformPosSet r z
  let Neg := uniformNegSet r z
  constructor
  · rintro ⟨_, lam, hfeas, hnn, hcomp, hstat⟩
    rw [uniformEpigraphNLP_isFeasible_iff] at hfeas
    refine ⟨hfeas, fun i ↦ lam (Sum.inl i), fun i ↦ lam (Sum.inr i),
      fun i _ ↦ hnn (Sum.inl i), fun i _ ↦ hnn (Sum.inr i), ?_, ?_⟩
    · have hpos_zero : ∀ i, i ∉ Pos → lam (Sum.inl i) = 0 := by
        intro i hi
        rw [mem_uniformPosSet_iff] at hi
        have hlt : r i < z := lt_of_le_of_ne (abs_le.mp (hfeas i)).2 hi
        have hne : z - r i ≠ 0 := by linarith
        exact (mul_eq_zero.mp (hcomp (Sum.inl i))).resolve_right hne
      have hneg_zero : ∀ i, i ∉ Neg → lam (Sum.inr i) = 0 := by
        intro i hi
        rw [mem_uniformNegSet_iff] at hi
        have hlt : -z < r i := lt_of_le_of_ne (abs_le.mp (hfeas i)).1 (Ne.symm hi)
        have hne : z - (y i - F x i) ≠ 0 := by
          simp only [r, residualVec_apply] at hlt; linarith
        exact (mul_eq_zero.mp (hcomp (Sum.inr i))).resolve_right hne
      have hz_dir := ContinuousLinearMap.ext_iff.mp hstat (0, 1)
      simp only [sub_apply, zero_apply, add_apply, FunLike.coe_sum,
        Finset.sum_apply, smul_apply, Fintype.sum_empty, sub_zero, smul_eq_mul,
        Fintype.sum_sum_type] at hz_dir
      have hobj : fderiv ℝ (uniformEpigraphNLP F y).obj (x, z) (0, 1) = 1 := by
        change fderiv ℝ (fun xz : P × ℝ ↦ xz.2) (x, z) (0, 1) = 1
        rw [hasFDerivAt_snd.fderiv]; rfl
      have hinl : ∀ i,
          fderiv ℝ ((uniformEpigraphNLP F y).ineqCon (Sum.inl i)) (x, z) (0, 1) = 1 := by
        intro i
        rw [(hasFDerivAt_uniformInl (hF i).hasFDerivAt).fderiv]; simp
      have hinr : ∀ i,
          fderiv ℝ ((uniformEpigraphNLP F y).ineqCon (Sum.inr i)) (x, z) (0, 1) = 1 := by
        intro i
        rw [(hasFDerivAt_uniformInr (hF i).hasFDerivAt).fderiv]; simp
      simp only [hobj, hinl, hinr, mul_one] at hz_dir
      have hsumP : ∑ i ∈ Pos, lam (Sum.inl i) = ∑ i : Fin N, lam (Sum.inl i) :=
        Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ hpos_zero i hi
      have hsumN : ∑ i ∈ Neg, lam (Sum.inr i) = ∑ i : Fin N, lam (Sum.inr i) :=
        Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ hneg_zero i hi
      rw [hsumP, hsumN]
      linarith
    · intro dx
      have hpos_zero : ∀ i, i ∉ Pos → lam (Sum.inl i) = 0 := by
        intro i hi
        rw [mem_uniformPosSet_iff] at hi
        have hlt : r i < z := lt_of_le_of_ne (abs_le.mp (hfeas i)).2 hi
        exact (mul_eq_zero.mp (hcomp (Sum.inl i))).resolve_right
          (by simp only [uniformEpigraphNLP_ineqCon_inl, r, residualVec_apply] at hlt ⊢; linarith)
      have hneg_zero : ∀ i, i ∉ Neg → lam (Sum.inr i) = 0 := by
        intro i hi
        rw [mem_uniformNegSet_iff] at hi
        have hlt : -z < r i := lt_of_le_of_ne (abs_le.mp (hfeas i)).1 (Ne.symm hi)
        exact (mul_eq_zero.mp (hcomp (Sum.inr i))).resolve_right
          (by simp only [uniformEpigraphNLP_ineqCon_inr, r, residualVec_apply] at hlt ⊢; linarith)
      have hdx_dir := ContinuousLinearMap.ext_iff.mp hstat (dx, 0)
      simp only [sub_apply, zero_apply, add_apply, FunLike.coe_sum,
        Finset.sum_apply, smul_apply, Fintype.sum_empty, sub_zero, smul_eq_mul,
        Fintype.sum_sum_type] at hdx_dir
      have hobj : fderiv ℝ (uniformEpigraphNLP F y).obj (x, z) (dx, 0) = 0 := by
        change fderiv ℝ (fun xz : P × ℝ ↦ xz.2) (x, z) (dx, 0) = 0
        rw [hasFDerivAt_snd.fderiv]; rfl
      have hinl : ∀ i, fderiv ℝ ((uniformEpigraphNLP F y).ineqCon (Sum.inl i)) (x, z) (dx, 0) =
          -fderiv ℝ (fun p ↦ F p i) x dx := by
        intro i
        rw [(hasFDerivAt_uniformInl (hF i).hasFDerivAt).fderiv]; simp
      have hinr : ∀ i, fderiv ℝ ((uniformEpigraphNLP F y).ineqCon (Sum.inr i)) (x, z) (dx, 0) =
          fderiv ℝ (fun p ↦ F p i) x dx := by
        intro i
        rw [(hasFDerivAt_uniformInr (hF i).hasFDerivAt).fderiv]; simp
      simp only [hobj, hinl, hinr, mul_neg, Finset.sum_neg_distrib] at hdx_dir
      have hsumP : ∑ i ∈ Pos, lam (Sum.inl i) * fderiv ℝ (fun p ↦ F p i) x dx =
          ∑ i : Fin N, lam (Sum.inl i) * fderiv ℝ (fun p ↦ F p i) x dx :=
        Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by simp [hpos_zero i hi]
      have hsumN : ∑ i ∈ Neg, lam (Sum.inr i) * fderiv ℝ (fun p ↦ F p i) x dx =
          ∑ i : Fin N, lam (Sum.inr i) * fderiv ℝ (fun p ↦ F p i) x dx :=
        Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by simp [hneg_zero i hi]
      rw [hsumP, hsumN]
      linarith
  · rintro ⟨hfeas, lamP, lamN, hp0, hn0, hsum1, hbal⟩
    let lam : Fin N ⊕ Fin N → ℝ :=
      Sum.elim (fun i ↦ if i ∈ Pos then lamP i else 0) (fun i ↦ if i ∈ Neg then lamN i else 0)
    refine ⟨isEmptyElim, lam, (uniformEpigraphNLP_isFeasible_iff F y _).mpr hfeas, ?_, ?_, ?_⟩
    · rintro (i | i)
      · dsimp [lam]; split_ifs with hi
        · exact hp0 i hi
        · exact le_rfl
      · dsimp [lam]; split_ifs with hi
        · exact hn0 i hi
        · exact le_rfl
    · rintro (i | i)
      · dsimp [lam]; split_ifs with hi
        · rw [mem_uniformPosSet_iff] at hi
          simp only [r, residualVec_apply] at hi ⊢
          rw [hi, sub_self, mul_zero]
        · simp
      · dsimp [lam]; split_ifs with hi
        · rw [mem_uniformNegSet_iff] at hi
          simp only [r, residualVec_apply] at hi ⊢
          rw [show z - (y i - F x i) = 0 by linarith, mul_zero]
        · simp
    · refine ContinuousLinearMap.ext fun ⟨dx, dz⟩ ↦ ?_
      simp only [sub_apply, zero_apply, add_apply, FunLike.coe_sum,
        Finset.sum_apply, smul_apply, Fintype.sum_empty, sub_zero, smul_eq_mul,
        Fintype.sum_sum_type]
      have hobj : fderiv ℝ (uniformEpigraphNLP F y).obj (x, z) (dx, dz) = dz := by
        change fderiv ℝ (fun xz : P × ℝ ↦ xz.2) (x, z) (dx, dz) = dz
        rw [hasFDerivAt_snd.fderiv]; rfl
      have hinl : ∀ i, fderiv ℝ ((uniformEpigraphNLP F y).ineqCon (Sum.inl i)) (x, z) (dx, dz) =
          dz - fderiv ℝ (fun p ↦ F p i) x dx := by
        intro i
        rw [(hasFDerivAt_uniformInl (hF i).hasFDerivAt).fderiv]; simp
      have hinr : ∀ i, fderiv ℝ ((uniformEpigraphNLP F y).ineqCon (Sum.inr i)) (x, z) (dx, dz) =
          dz + fderiv ℝ (fun p ↦ F p i) x dx := by
        intro i
        rw [(hasFDerivAt_uniformInr (hF i).hasFDerivAt).fderiv]; simp
      simp only [hobj, hinl, hinr, lam, Sum.elim_inl, Sum.elim_inr]
      have hP1 : ∑ i : Fin N, (if i ∈ Pos then lamP i else 0) = ∑ i ∈ Pos, lamP i :=
        (Finset.sum_filter _ _).symm.trans (by congr 1; ext i; simp [Pos])
      have hN1 : ∑ i : Fin N, (if i ∈ Neg then lamN i else 0) = ∑ i ∈ Neg, lamN i :=
        (Finset.sum_filter _ _).symm.trans (by congr 1; ext i; simp [Neg])
      have hP2 : ∑ i : Fin N, (if i ∈ Pos then lamP i else 0) * fderiv ℝ (fun p ↦ F p i) x dx =
          ∑ i ∈ Pos, lamP i * fderiv ℝ (fun p ↦ F p i) x dx := by
        simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
      have hN2 : ∑ i : Fin N, (if i ∈ Neg then lamN i else 0) * fderiv ℝ (fun p ↦ F p i) x dx =
          ∑ i ∈ Neg, lamN i * fderiv ℝ (fun p ↦ F p i) x dx := by
        simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
      have hsplit1 : ∑ i : Fin N, (if i ∈ Pos then lamP i else 0) *
          (dz - fderiv ℝ (fun p ↦ F p i) x dx) =
          (∑ i ∈ Pos, lamP i) * dz - ∑ i ∈ Pos, lamP i * fderiv ℝ (fun p ↦ F p i) x dx := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP1, hP2]
      have hsplit2 : ∑ i : Fin N, (if i ∈ Neg then lamN i else 0) *
          (dz + fderiv ℝ (fun p ↦ F p i) x dx) =
          (∑ i ∈ Neg, lamN i) * dz + ∑ i ∈ Neg, lamN i * fderiv ℝ (fun p ↦ F p i) x dx := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hN1, hN2]
      rw [hsplit1, hsplit2]
      have hdz : dz - ((∑ i ∈ Pos, lamP i) + ∑ i ∈ Neg, lamN i) * dz = 0 := by
        rw [hsum1, one_mul, sub_self]
      linarith [hbal dx]

/-! ### 2. No-Hidden-Layer Uniform Optimality (`\label{eq:KKT1}`–`\label{eq:KKTco1}`) -/

/-- Exact KKT stationarity equations (`\label{eq:KKT1}`–`\label{eq:KKT11}`) for no-hidden-layer
uniform approximation. -/
theorem uniformNoHidden_isKKTPoint_iff {d N : ℕ} {σ σ' : ℝ → ℝ}
    (T : Fin N → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) {p : Param0 d} {z : ℝ}
    (hσ : ∀ i : Fin N, HasDerivAt σ (σ' (affineNoHidden p (T i))) (affineNoHidden p (T i))) :
    (∃ (μ : Empty → ℝ) (lam : Fin N ⊕ Fin N → ℝ),
      (uniformNoHiddenNLP σ T f).IsKKTPoint (p, z) μ lam) ↔
    (∀ i : Fin N, |evalNoHidden σ p (T i) - f (T i)| ≤ z) ∧
    ∃ lamP lamN : Fin N → ℝ,
      (∀ i ∈ uniformPosSet (residualVec (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))) z,
        0 ≤ lamP i) ∧
      (∀ i ∈ uniformNegSet (residualVec (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))) z,
        0 ≤ lamN i) ∧
      (∑ i ∈ uniformPosSet (residualVec (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))) z,
          lamP i +
        ∑ i ∈ uniformNegSet (residualVec (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))) z,
          lamN i = 1) ∧
      ∑ i ∈ uniformPosSet (residualVec (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))) z,
        lamP i • featureGradNoHidden σ' p (T i) =
      ∑ i ∈ uniformNegSet (residualVec (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))) z,
        lamN i • featureGradNoHidden σ' p (T i) := by
  rw [uniformNoHiddenNLP_def]
  rw [uniformEpigraphNLP_isKKTPoint_iff _ _ fun i ↦
    (hasFDerivAt_evalNoHidden (hσ i)).differentiableAt]
  refine and_congr_right fun _ ↦ exists₂_congr fun lamP lamN ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hdir
    ext k
    · have h := hdir (Pi.single k 1, 0)
      simp only [fderiv_evalNoHidden_apply (hσ _), Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero] at h
      simpa [Prod.fst_sum, Finset.sum_apply, mul_assoc, mul_left_comm, mul_comm] using h
    · have h := hdir (0, 1)
      simp only [fderiv_evalNoHidden_apply (hσ _), Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        zero_add, mul_one] at h
      simpa [Prod.snd_sum] using h
  · intro hvec dp
    have hb := congr_arg Prod.snd hvec
    simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, featureGradNoHidden_snd] at hb
    have hw : ∀ k : Fin d,
        (∑ i ∈ uniformPosSet (residualVec (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))) z,
          lamP i * (σ' (affineNoHidden p (T i)) * T i k)) =
        (∑ i ∈ uniformNegSet (residualVec (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))) z,
          lamN i * (σ' (affineNoHidden p (T i)) * T i k)) := by
      intro k
      have hk := congr_fun (congr_arg Prod.fst hvec) k
      simpa [Prod.fst_sum, Finset.sum_apply] using hk
    simp only [fderiv_evalNoHidden_apply (hσ _)]
    have hsplit : ∀ (I : Finset (Fin N)) (w : Fin N → ℝ),
        (∑ i ∈ I, w i * (σ' (affineNoHidden p (T i)) * ((∑ k : Fin d, dp.1 k * T i k) + dp.2))) =
        (∑ k : Fin d, dp.1 k * ∑ i ∈ I, w i * (σ' (affineNoHidden p (T i)) * T i k)) +
        dp.2 * ∑ i ∈ I, w i * σ' (affineNoHidden p (T i)) := by
      intro I w
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      · exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit _ lamP, hsplit _ lamN]
    simp_rw [hw, hb]

/-- Half-sum identity (`ArxivCOT.tex` line 282): whenever `σ'(⟨w, T_i⟩ + w₀)` takes a common
non-zero value `c` across `ℙ ∪ ℕ`, the KKT weights satisfy `∑_{i ∈ ℙ} lamP i = 1/2` and
`∑_{i ∈ ℕ} lamN i = 1/2`. -/
theorem uniformNoHidden_kkt_half_sum {d N : ℕ} {σ' : ℝ → ℝ}
    (T : Fin N → (Fin d → ℝ)) (p : Param0 d) (Pos Neg : Finset (Fin N))
    (lamP lamN : Fin N → ℝ) {c : ℝ} (hc : c ≠ 0)
    (hconstP : ∀ i ∈ Pos, σ' (affineNoHidden p (T i)) = c)
    (hconstN : ∀ i ∈ Neg, σ' (affineNoHidden p (T i)) = c)
    (hsum1 : ∑ i ∈ Pos, lamP i + ∑ i ∈ Neg, lamN i = 1)
    (hvec : ∑ i ∈ Pos, lamP i • featureGradNoHidden σ' p (T i) =
      ∑ i ∈ Neg, lamN i • featureGradNoHidden σ' p (T i)) :
    (∑ i ∈ Pos, lamP i = 1 / 2) ∧ (∑ i ∈ Neg, lamN i = 1 / 2) := by
  have hb := congr_arg Prod.snd hvec
  simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, featureGradNoHidden_snd] at hb
  have hP : ∑ i ∈ Pos, lamP i * σ' (affineNoHidden p (T i)) = (∑ i ∈ Pos, lamP i) * c := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hconstP i hi]
  have hN : ∑ i ∈ Neg, lamN i * σ' (affineNoHidden p (T i)) = (∑ i ∈ Neg, lamN i) * c := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hconstN i hi]
  rw [hP, hN] at hb
  have heq : ∑ i ∈ Pos, lamP i = ∑ i ∈ Neg, lamN i := mul_right_cancel₀ hc hb
  exact ⟨by linarith, by linarith⟩

/-- Universal convex-hull characterization of KKT optimality for no-hidden-layer uniform
approximation: for any `z`, KKT holds iff `(p, z)` is feasible and
`0 ∈ convexHull ℝ ((g '' ℙ) ∪ ((-g) '' ℕ))` (when `z > 0`, `ℙ` and `ℕ` are disjoint and match the
strictly positive and negative maximal-deviation points). -/
theorem uniformNoHidden_kkt_iff_zero_mem_convexHull {d N : ℕ} {σ σ' : ℝ → ℝ}
    (T : Fin N → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) {p : Param0 d} {z : ℝ}
    (hσ : ∀ i : Fin N, HasDerivAt σ (σ' (affineNoHidden p (T i))) (affineNoHidden p (T i))) :
    (∃ (μ : Empty → ℝ) (lam : Fin N ⊕ Fin N → ℝ),
      (uniformNoHiddenNLP σ T f).IsKKTPoint (p, z) μ lam) ↔
    (∀ i : Fin N, |evalNoHidden σ p (T i) - f (T i)| ≤ z) ∧
    (0 : Param0 d) ∈ convexHull ℝ
      ((featureGradNoHidden σ' p ∘ T) ''
          (uniformPosSet (residualVec (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))) z :
            Set (Fin N)) ∪
        (fun i ↦ -featureGradNoHidden σ' p (T i)) ''
          (uniformNegSet (residualVec (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))) z :
            Set (Fin N))) := by
  rw [uniformNoHidden_isKKTPoint_iff T f hσ]
  refine and_congr_right fun _ ↦ (zero_mem_convexHull_pos_neg_iff _ _ _).symm

/-- **Main necessary optimality condition (no hidden layer, uniform loss)**: at any local
minimizer `p` of the uniform loss (for any optimal error `z`, where `ℙ` and `ℕ` are disjoint and
match the strictly positive and negative maximal-deviation points when `z > 0`),
`0 ∈ convexHull ℝ ((g '' ℙ) ∪ ((-g) '' ℕ))`. -/
theorem uniformNoHidden_localMin_zero_mem_convexHull {d N : ℕ} [Nonempty (Fin N)]
    {σ σ' : ℝ → ℝ} (T : Fin N → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) {p : Param0 d}
    (hmin : IsLocalMin (fun q ↦ uniformLoss (fun i ↦ evalNoHidden σ q (T i)) (fun i ↦ f (T i))) p)
    (hσ : ∀ i : Fin N, ContDiffAt ℝ 1 σ (affineNoHidden p (T i)))
    (hderiv : ∀ i : Fin N, HasDerivAt σ (σ' (affineNoHidden p (T i))) (affineNoHidden p (T i))) :
    let z := uniformLoss (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))
    let r := residualVec (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))
    (0 : Param0 d) ∈ convexHull ℝ
      ((featureGradNoHidden σ' p ∘ T) '' (uniformPosSet r z : Set (Fin N)) ∪
        (fun i ↦ -featureGradNoHidden σ' p (T i)) '' (uniformNegSet r z : Set (Fin N))) := by
  intro z r
  have hfeas : (uniformNoHiddenNLP σ T f).IsFeasible (p, z) :=
    (uniformEpigraphNLP_isFeasible_iff _ _ _).mpr
      (abs_sub_le_uniformLoss (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i)))
  have hminOn := (uniformNoHidden_isLocalMinOn_iff T f fun i ↦
    (hσ i).continuousAt).mp hmin
  have hIneqC1 : ∀ j : Fin N ⊕ Fin N,
      ContDiffAt ℝ 1 ((uniformNoHiddenNLP σ T f).ineqCon j) (p, z) := by
    rintro (i | i)
    · exact contDiffAt_snd.sub
        ((ContDiffAt.comp (p, z) (g := fun q ↦ evalNoHidden σ q (T i))
            (contDiffAt_evalNoHidden (hσ i)) contDiffAt_fst).sub
          contDiffAt_const)
    · exact contDiffAt_snd.sub
        (contDiffAt_const.sub
          (ContDiffAt.comp (p, z) (g := fun q ↦ evalNoHidden σ q (T i))
            (contDiffAt_evalNoHidden (hσ i)) contDiffAt_fst))
  obtain ⟨μ, lam, hkkt⟩ :=
    (uniformNoHiddenNLP σ T f).exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasMFCQ
      hfeas hminOn ((contDiffAt_snd (p := (p, z))).differentiableAt one_ne_zero)
      (fun i ↦ isEmptyElim i) hIneqC1
      (uniformNoHiddenNLP_hasMFCQ T f z fun i ↦ (hderiv i).differentiableAt)
  exact ((uniformNoHidden_kkt_iff_zero_mem_convexHull T f hderiv).mp ⟨μ, lam, hkkt⟩).2

/-- Convex-hull intersection condition for no-hidden-layer uniform
approximation whenever `σ'` takes a common non-zero value on active points (`z > 0`). -/
theorem uniformNoHidden_localMin_convexHull_inter_nonempty {d N : ℕ} [Nonempty (Fin N)]
    {σ σ' : ℝ → ℝ} (T : Fin N → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) {p : Param0 d}
    (hmin : IsLocalMin (fun q ↦ uniformLoss (fun i ↦ evalNoHidden σ q (T i)) (fun i ↦ f (T i))) p)
    (hσ : ∀ i : Fin N, ContDiffAt ℝ 1 σ (affineNoHidden p (T i)))
    (hderiv : ∀ i : Fin N, HasDerivAt σ (σ' (affineNoHidden p (T i))) (affineNoHidden p (T i)))
    (hz : 0 < uniformLoss (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i)))
    {c : ℝ} (hc : c ≠ 0)
    (hconst : ∀ i : Fin N,
      |evalNoHidden σ p (T i) - f (T i)| =
        uniformLoss (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i)) →
      σ' (affineNoHidden p (T i)) = c) :
    let z := uniformLoss (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))
    let r := residualVec (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))
    ((convexHull ℝ
        ((featureGradNoHidden σ' p ∘ T) '' (uniformPosSet r z : Set (Fin N)))) ∩
     (convexHull ℝ
        ((featureGradNoHidden σ' p ∘ T) '' (uniformNegSet r z : Set (Fin N))))).Nonempty := by
  intro z r
  have h0 : (0 : Param0 d) ∈ convexHull ℝ
      ((featureGradNoHidden σ' p ∘ T) ''
          (uniformPosSet r z : Set (Fin N)) ∪
        (fun i ↦ -featureGradNoHidden σ' p (T i)) ''
          (uniformNegSet r z : Set (Fin N))) :=
    uniformNoHidden_localMin_zero_mem_convexHull T f hmin hσ hderiv
  simp only [Function.comp_apply] at h0
  rw [zero_mem_convexHull_pos_neg_iff (uniformPosSet r z) (uniformNegSet r z)] at h0
  obtain ⟨lamP, lamN, hp0, hn0, hsum1, hvec⟩ := h0
  have hconstP : ∀ i ∈ uniformPosSet r z, σ' (affineNoHidden p (T i)) = c := by
    intro i hi
    rw [mem_uniformPosSet_iff] at hi
    simp only [r, residualVec_apply] at hi
    exact hconst i (by rw [hi, abs_of_pos hz])
  have hconstN : ∀ i ∈ uniformNegSet r z, σ' (affineNoHidden p (T i)) = c := by
    intro i hi
    rw [mem_uniformNegSet_iff] at hi
    simp only [r, residualVec_apply] at hi
    exact hconst i (by rw [hi, abs_neg, abs_of_pos hz])
  obtain ⟨hP_half, hN_half⟩ :=
    uniformNoHidden_kkt_half_sum T p (uniformPosSet r z) (uniformNegSet r z) lamP lamN hc
      hconstP hconstN hsum1 hvec
  let u : Param0 d := ∑ i ∈ uniformPosSet r z, (2 * lamP i) • featureGradNoHidden σ' p (T i)
  refine ⟨u, ?_, ?_⟩
  · rw [mem_convexHull_finset_image_iff]
    refine ⟨fun i ↦ 2 * lamP i, fun i hi ↦ by linarith [hp0 i hi], ?_, rfl⟩
    rw [← Finset.mul_sum, hP_half]; norm_num
  · rw [mem_convexHull_finset_image_iff]
    refine ⟨fun i ↦ 2 * lamN i, fun i hi ↦ by linarith [hn0 i hi], ?_, ?_⟩
    · rw [← Finset.mul_sum, hN_half]; norm_num
    · dsimp [u]
      simp only [mul_smul, ← Finset.smul_sum, hvec]

/-! ### 3. One-Hidden-Layer Uniform Optimality
(`\label{eq:KKTsingle}`–`\label{eq:necessary_uniform_single_geom}`) -/

/-- Exact KKT stationarity equations (`\label{eq:KKTsingle}`–`\label{eq:KKT11single}`) for
one-hidden-layer uniform approximation (valid for all `z`; when `z > 0`, `ℙ` and `ℕ` are disjoint
and match the strictly positive and negative maximal-deviation points). -/
theorem uniformSingleHidden_isKKTPoint_iff {d n N : ℕ} {σ σ' : ℝ → ℝ}
    (T : Fin N → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) {p : Param1 d n} {z : ℝ}
    (hσ : ∀ (i : Fin N) (j : Fin n),
      HasDerivAt σ (σ' (affineHiddenUnit p j (T i))) (affineHiddenUnit p j (T i))) :
    (∃ (μ : Empty → ℝ) (lam : Fin N ⊕ Fin N → ℝ),
      (uniformSingleHiddenNLP σ T f).IsKKTPoint (p, z) μ lam) ↔
    (∀ i : Fin N, |evalSingleHidden σ p (T i) - f (T i)| ≤ z) ∧
    ∃ lamP lamN : Fin N → ℝ,
      (∀ i ∈ uniformPosSet (residualVec (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))) z,
        0 ≤ lamP i) ∧
      (∀ i ∈ uniformNegSet (residualVec (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))) z,
        0 ≤ lamN i) ∧
      (∑ i ∈ uniformPosSet (residualVec (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))) z,
          lamP i +
        ∑ i ∈ uniformNegSet (residualVec (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))) z,
          lamN i = 1) ∧
      ∑ i ∈ uniformPosSet (residualVec (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))) z,
        lamP i • featureGradSingleHidden σ σ' p (T i) =
      ∑ i ∈ uniformNegSet (residualVec (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))) z,
        lamN i • featureGradSingleHidden σ σ' p (T i) := by
  rw [uniformSingleHiddenNLP_def]
  rw [uniformEpigraphNLP_isKKTPoint_iff _ _ fun i ↦
    (hasFDerivAt_evalSingleHidden fun j ↦ hσ i j).differentiableAt]
  refine and_congr_right fun _ ↦ exists₂_congr fun lamP lamN ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hdir
    ext j k
    · have h := hdir ((Pi.single j (Pi.single k 1), 0), 0)
      simp only [fderiv_evalSingleHidden_apply (hσ _), Pi.zero_apply, zero_mul, zero_add,
        add_zero] at h
      have hj : ∀ (i : Fin N) (j' : Fin n),
          (∑ k' : Fin d,
            ((Pi.single j (Pi.single k (1 : ℝ)) : Fin n → Fin d → ℝ) j' k') * T i k') =
            if j' = j then T i k else 0 := by
        intro i j'
        by_cases hjj : j' = j
        · subst hjj; simp [Pi.single_apply]
        · simp [hjj]
      simp only [hj, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
      simpa [Prod.fst_sum, Finset.sum_apply, mul_assoc, mul_left_comm, mul_comm] using h
    · have h := hdir ((0, Pi.single j 1), 0)
      simp only [fderiv_evalSingleHidden_apply (hσ _), Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, zero_add, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
      simpa [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, mul_assoc, mul_left_comm, mul_comm]
        using h
    · have h := hdir ((0, 0), Pi.single j 1)
      simp only [fderiv_evalSingleHidden_apply (hσ _), Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, mul_zero, Pi.single_apply, ite_mul, one_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
      simpa [Prod.snd_sum, Finset.sum_apply, mul_comm] using h
  · intro hvec dp
    let Pos :=
      uniformPosSet (residualVec (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))) z
    let Neg :=
      uniformNegSet (residualVec (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))) z
    have ha : ∀ j : Fin n,
        (∑ i ∈ Pos, lamP i * σ (affineHiddenUnit p j (T i))) =
        (∑ i ∈ Neg, lamN i * σ (affineHiddenUnit p j (T i))) := by
      intro j
      have hj := congr_fun (congr_arg Prod.snd hvec) j
      simpa [Pos, Neg, Prod.snd_sum, Finset.sum_apply] using hj
    have hb : ∀ j : Fin n,
        (∑ i ∈ Pos, lamP i * (p.2 j * σ' (affineHiddenUnit p j (T i)))) =
        (∑ i ∈ Neg, lamN i * (p.2 j * σ' (affineHiddenUnit p j (T i)))) := by
      intro j
      have hj := congr_fun (congr_arg Prod.snd (congr_arg Prod.fst hvec)) j
      simpa [Pos, Neg, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply] using hj
    have hw : ∀ (j : Fin n) (k : Fin d),
        (∑ i ∈ Pos, lamP i * (p.2 j * σ' (affineHiddenUnit p j (T i)) * T i k)) =
        (∑ i ∈ Neg, lamN i * (p.2 j * σ' (affineHiddenUnit p j (T i)) * T i k)) := by
      intro j k
      have hjk := congr_fun (congr_fun (congr_arg Prod.fst (congr_arg Prod.fst hvec)) j) k
      simpa [Pos, Neg, Prod.fst_sum, Finset.sum_apply] using hjk
    simp only [fderiv_evalSingleHidden_apply (hσ _)]
    have hrewrite : ∀ (I : Finset (Fin N)) (w : Fin N → ℝ),
        (∑ i ∈ I, w i * ∑ j : Fin n, (dp.2 j * σ (affineHiddenUnit p j (T i)) +
          p.2 j * σ' (affineHiddenUnit p j (T i)) *
            ((∑ k : Fin d, dp.1.1 j k * T i k) + dp.1.2 j))) =
        (∑ j : Fin n, dp.2 j * ∑ i ∈ I, w i * σ (affineHiddenUnit p j (T i))) +
        (∑ j : Fin n, ∑ k : Fin d, dp.1.1 j k *
          ∑ i ∈ I, w i * (p.2 j * σ' (affineHiddenUnit p j (T i)) * T i k)) +
        (∑ j : Fin n, dp.1.2 j *
          ∑ i ∈ I, w i * (p.2 j * σ' (affineHiddenUnit p j (T i)))) := by
      intro I w
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, add_assoc]
      rw [Finset.sum_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      · rw [Finset.sum_comm]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    change (∑ i ∈ Pos, lamP i * _) = (∑ i ∈ Neg, lamN i * _)
    rw [hrewrite Pos lamP, hrewrite Neg lamN]
    simp_rw [ha, hb, hw]

/-- Universal convex-hull characterization of KKT optimality for one-hidden-layer uniform
approximation: for any `z`, KKT holds iff `(p, z)` is feasible and
`0 ∈ convexHull ℝ ((g '' ℙ) ∪ ((-g) '' ℕ))` (when `z > 0`, `ℙ` and `ℕ` are disjoint and match the
strictly positive and negative maximal-deviation points). -/
theorem uniformSingleHidden_kkt_iff_zero_mem_convexHull {d n N : ℕ} {σ σ' : ℝ → ℝ}
    (T : Fin N → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) {p : Param1 d n} {z : ℝ}
    (hσ : ∀ (i : Fin N) (j : Fin n),
      HasDerivAt σ (σ' (affineHiddenUnit p j (T i))) (affineHiddenUnit p j (T i))) :
    (∃ (μ : Empty → ℝ) (lam : Fin N ⊕ Fin N → ℝ),
      (uniformSingleHiddenNLP σ T f).IsKKTPoint (p, z) μ lam) ↔
    (∀ i : Fin N, |evalSingleHidden σ p (T i) - f (T i)| ≤ z) ∧
    (0 : Param1 d n) ∈ convexHull ℝ
      ((featureGradSingleHidden σ σ' p ∘ T) ''
          (uniformPosSet (residualVec (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))) z :
            Set (Fin N)) ∪
        (fun i ↦ -featureGradSingleHidden σ σ' p (T i)) ''
          (uniformNegSet (residualVec (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))) z :
            Set (Fin N))) := by
  rw [uniformSingleHidden_isKKTPoint_iff T f hσ]
  refine and_congr_right fun _ ↦ (zero_mem_convexHull_pos_neg_iff _ _ _).symm

/-- **Main necessary optimality condition (one hidden layer, uniform loss)**: at any local
minimizer `p` of the uniform loss (for any optimal error `z`, where `ℙ` and `ℕ` are disjoint and
match the strictly positive and negative maximal-deviation points when `z > 0`),
`0 ∈ convexHull ℝ ((g '' ℙ) ∪ ((-g) '' ℕ))`. -/
theorem uniformSingleHidden_localMin_zero_mem_convexHull {d n N : ℕ} [Nonempty (Fin N)]
    {σ σ' : ℝ → ℝ} (T : Fin N → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) {p : Param1 d n}
    (hmin : IsLocalMin
      (fun q ↦ uniformLoss (fun i ↦ evalSingleHidden σ q (T i)) (fun i ↦ f (T i))) p)
    (hσ : ∀ (i : Fin N) (j : Fin n), ContDiffAt ℝ 1 σ (affineHiddenUnit p j (T i)))
    (hderiv : ∀ (i : Fin N) (j : Fin n),
      HasDerivAt σ (σ' (affineHiddenUnit p j (T i))) (affineHiddenUnit p j (T i))) :
    let z := uniformLoss (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))
    let r := residualVec (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))
    (0 : Param1 d n) ∈ convexHull ℝ
      ((featureGradSingleHidden σ σ' p ∘ T) '' (uniformPosSet r z : Set (Fin N)) ∪
        (fun i ↦ -featureGradSingleHidden σ σ' p (T i)) '' (uniformNegSet r z : Set (Fin N))) := by
  intro z r
  have hfeas : (uniformSingleHiddenNLP σ T f).IsFeasible (p, z) :=
    (uniformEpigraphNLP_isFeasible_iff _ _ _).mpr
      (abs_sub_le_uniformLoss (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i)))
  have hminOn := (uniformSingleHidden_isLocalMinOn_iff T f fun i j ↦
    (hσ i j).continuousAt).mp hmin
  have hIneqC1 : ∀ j : Fin N ⊕ Fin N,
      ContDiffAt ℝ 1 ((uniformSingleHiddenNLP σ T f).ineqCon j) (p, z) := by
    rintro (i | i)
    · exact contDiffAt_snd.sub
        ((ContDiffAt.comp (p, z) (g := fun q ↦ evalSingleHidden σ q (T i))
            (contDiffAt_evalSingleHidden (hσ i)) contDiffAt_fst).sub
          contDiffAt_const)
    · exact contDiffAt_snd.sub
        (contDiffAt_const.sub
          (ContDiffAt.comp (p, z) (g := fun q ↦ evalSingleHidden σ q (T i))
            (contDiffAt_evalSingleHidden (hσ i)) contDiffAt_fst))
  obtain ⟨μ, lam, hkkt⟩ :=
    (uniformSingleHiddenNLP σ T f).exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasMFCQ
      hfeas hminOn ((contDiffAt_snd (p := (p, z))).differentiableAt one_ne_zero)
      (fun i ↦ isEmptyElim i) hIneqC1
      (uniformSingleHiddenNLP_hasMFCQ T f z fun i j ↦ (hderiv i j).differentiableAt)
  exact ((uniformSingleHidden_kkt_iff_zero_mem_convexHull T f hderiv).mp ⟨μ, lam, hkkt⟩).2

/-- Convex-hull intersection characterization for
one-hidden-layer uniform approximation: for any `z`, `co{g_i | i ∈ ℙ} ∩ co{g_i | i ∈ ℕ} ≠ ∅`
holds iff there exist nonnegative multipliers on `ℙ` and `ℕ` each summing to `1/2` that balance
the feature gradients (when `z > 0`, `ℙ` and `ℕ` are disjoint and match the strictly positive and
negative maximal-deviation points). -/
theorem uniformSingleHidden_convexHull_inter_iff {d n N : ℕ} {σ σ' : ℝ → ℝ}
    (T : Fin N → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) {p : Param1 d n} {z : ℝ} :
    let r := residualVec (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))
    ((convexHull ℝ
        ((featureGradSingleHidden σ σ' p ∘ T) '' (uniformPosSet r z : Set (Fin N)))) ∩
     (convexHull ℝ
        ((featureGradSingleHidden σ σ' p ∘ T) '' (uniformNegSet r z : Set (Fin N))))).Nonempty ↔
    ∃ lamP lamN : Fin N → ℝ,
      (∀ i ∈ uniformPosSet r z, 0 ≤ lamP i) ∧
      (∀ i ∈ uniformNegSet r z, 0 ≤ lamN i) ∧
      (∑ i ∈ uniformPosSet r z, lamP i = 1 / 2) ∧
      (∑ i ∈ uniformNegSet r z, lamN i = 1 / 2) ∧
      ∑ i ∈ uniformPosSet r z, lamP i • featureGradSingleHidden σ σ' p (T i) =
      ∑ i ∈ uniformNegSet r z, lamN i • featureGradSingleHidden σ σ' p (T i) := by
  intro r
  let g := featureGradSingleHidden σ σ' p ∘ T
  constructor
  · rintro ⟨u, huP, huN⟩
    rw [mem_convexHull_finset_image_iff] at huP huN
    obtain ⟨wP, hwP0, hwP1, rfl⟩ := huP
    obtain ⟨wN, hwN0, hwN1, heq⟩ := huN
    refine ⟨fun i ↦ (1 / 2) * wP i, fun i ↦ (1 / 2) * wN i,
      fun i hi ↦ by linarith [hwP0 i hi], fun i hi ↦ by linarith [hwN0 i hi], ?_, ?_, ?_⟩
    · rw [← Finset.mul_sum, hwP1]; norm_num
    · rw [← Finset.mul_sum, hwN1]; norm_num
    · dsimp only [g, Function.comp_apply] at heq
      simp only [mul_smul, ← Finset.smul_sum, heq]
  · rintro ⟨lamP, lamN, hp0, hn0, hP_half, hN_half, hvec⟩
    refine ⟨∑ i ∈ uniformPosSet r z, (2 * lamP i) • g i, ?_, ?_⟩
    · rw [mem_convexHull_finset_image_iff]
      refine ⟨fun i ↦ 2 * lamP i, fun i hi ↦ by linarith [hp0 i hi], ?_, rfl⟩
      rw [← Finset.mul_sum, hP_half]; norm_num
    · rw [mem_convexHull_finset_image_iff]
      refine ⟨fun i ↦ 2 * lamN i, fun i hi ↦ by linarith [hn0 i hi], ?_, ?_⟩
      · rw [← Finset.mul_sum, hN_half]; norm_num
      · dsimp only [g, Function.comp_apply]
        simp only [mul_smul, ← Finset.smul_sum, hvec]

/-- Half-sum identity for one-hidden-layer uniform approximation from a constant non-zero hidden
activation derivative: if hidden unit `j` has non-zero output weight `p.2 j ≠ 0` and
`σ'(affineHiddenUnit p j (T i)) = c ≠ 0` across `Pos ∪ Neg`, then the KKT weights satisfy
`∑_{i ∈ Pos} lamP i = 1/2` and `∑_{i ∈ Neg} lamN i = 1/2`. -/
theorem uniformSingleHidden_kkt_half_sum_of_const_deriv {d n N : ℕ} {σ σ' : ℝ → ℝ}
    (T : Fin N → (Fin d → ℝ)) (p : Param1 d n) (Pos Neg : Finset (Fin N))
    (lamP lamN : Fin N → ℝ) (j : Fin n) (ha : p.2 j ≠ 0) {c : ℝ} (hc : c ≠ 0)
    (hconstP : ∀ i ∈ Pos, σ' (affineHiddenUnit p j (T i)) = c)
    (hconstN : ∀ i ∈ Neg, σ' (affineHiddenUnit p j (T i)) = c)
    (hsum1 : ∑ i ∈ Pos, lamP i + ∑ i ∈ Neg, lamN i = 1)
    (hvec : ∑ i ∈ Pos, lamP i • featureGradSingleHidden σ σ' p (T i) =
      ∑ i ∈ Neg, lamN i • featureGradSingleHidden σ σ' p (T i)) :
    (∑ i ∈ Pos, lamP i = 1 / 2) ∧ (∑ i ∈ Neg, lamN i = 1 / 2) := by
  have hb := congr_fun (congr_arg Prod.snd (congr_arg Prod.fst hvec)) j
  simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul, featureGradSingleHidden_fst_snd] at hb
  have hP : ∑ i ∈ Pos, lamP i * (p.2 j * σ' (affineHiddenUnit p j (T i))) =
      (∑ i ∈ Pos, lamP i) * (p.2 j * c) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hconstP i hi]
  have hN : ∑ i ∈ Neg, lamN i * (p.2 j * σ' (affineHiddenUnit p j (T i))) =
      (∑ i ∈ Neg, lamN i) * (p.2 j * c) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hconstN i hi]
  rw [hP, hN] at hb
  have heq : ∑ i ∈ Pos, lamP i = ∑ i ∈ Neg, lamN i :=
    mul_right_cancel₀ (mul_ne_zero ha hc) hb
  exact ⟨by linarith, by linarith⟩

/-- Half-sum identity for one-hidden-layer uniform approximation from a constant non-zero hidden
activation value: if hidden unit `j` satisfies `σ(affineHiddenUnit p j (T i)) = c ≠ 0` across
`Pos ∪ Neg`, then the KKT weights satisfy `∑_{i ∈ Pos} lamP i = 1/2` and
`∑_{i ∈ Neg} lamN i = 1/2`. -/
theorem uniformSingleHidden_kkt_half_sum_of_const_act {d n N : ℕ} {σ σ' : ℝ → ℝ}
    (T : Fin N → (Fin d → ℝ)) (p : Param1 d n) (Pos Neg : Finset (Fin N))
    (lamP lamN : Fin N → ℝ) (j : Fin n) {c : ℝ} (hc : c ≠ 0)
    (hconstP : ∀ i ∈ Pos, σ (affineHiddenUnit p j (T i)) = c)
    (hconstN : ∀ i ∈ Neg, σ (affineHiddenUnit p j (T i)) = c)
    (hsum1 : ∑ i ∈ Pos, lamP i + ∑ i ∈ Neg, lamN i = 1)
    (hvec : ∑ i ∈ Pos, lamP i • featureGradSingleHidden σ σ' p (T i) =
      ∑ i ∈ Neg, lamN i • featureGradSingleHidden σ σ' p (T i)) :
    (∑ i ∈ Pos, lamP i = 1 / 2) ∧ (∑ i ∈ Neg, lamN i = 1 / 2) := by
  have ha := congr_fun (congr_arg Prod.snd hvec) j
  simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    featureGradSingleHidden_snd] at ha
  have hP : ∑ i ∈ Pos, lamP i * σ (affineHiddenUnit p j (T i)) = (∑ i ∈ Pos, lamP i) * c := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hconstP i hi]
  have hN : ∑ i ∈ Neg, lamN i * σ (affineHiddenUnit p j (T i)) = (∑ i ∈ Neg, lamN i) * c := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hconstN i hi]
  rw [hP, hN] at ha
  have heq : ∑ i ∈ Pos, lamP i = ∑ i ∈ Neg, lamN i := mul_right_cancel₀ hc ha
  exact ⟨by linarith, by linarith⟩

/-- Convex-hull intersection condition at a local
minimizer `p` of one-hidden-layer uniform approximation with positive optimal error `z > 0`,
whenever some hidden unit has either a constant non-zero activation derivative (with non-zero
output weight) or a constant non-zero activation value across active points. -/
theorem uniformSingleHidden_localMin_convexHull_inter_nonempty {d n N : ℕ} [Nonempty (Fin N)]
    {σ σ' : ℝ → ℝ} (T : Fin N → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) {p : Param1 d n}
    (hmin : IsLocalMin
      (fun q ↦ uniformLoss (fun i ↦ evalSingleHidden σ q (T i)) (fun i ↦ f (T i))) p)
    (hσ : ∀ (i : Fin N) (j : Fin n), ContDiffAt ℝ 1 σ (affineHiddenUnit p j (T i)))
    (hderiv : ∀ (i : Fin N) (j : Fin n),
      HasDerivAt σ (σ' (affineHiddenUnit p j (T i))) (affineHiddenUnit p j (T i)))
    (hz : 0 < uniformLoss (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i)))
    (hconst :
      let z := uniformLoss (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))
      ∃ (j : Fin n) (c : ℝ), c ≠ 0 ∧
        ((p.2 j ≠ 0 ∧ ∀ i : Fin N, |evalSingleHidden σ p (T i) - f (T i)| = z →
            σ' (affineHiddenUnit p j (T i)) = c) ∨
         (∀ i : Fin N, |evalSingleHidden σ p (T i) - f (T i)| = z →
            σ (affineHiddenUnit p j (T i)) = c))) :
    let z := uniformLoss (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))
    let r := residualVec (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))
    ((convexHull ℝ
        ((featureGradSingleHidden σ σ' p ∘ T) '' (uniformPosSet r z : Set (Fin N)))) ∩
     (convexHull ℝ
        ((featureGradSingleHidden σ σ' p ∘ T) '' (uniformNegSet r z : Set (Fin N))))).Nonempty := by
  intro z r
  have h0 : (0 : Param1 d n) ∈ convexHull ℝ
      ((featureGradSingleHidden σ σ' p ∘ T) ''
          (uniformPosSet r z : Set (Fin N)) ∪
        (fun i ↦ -featureGradSingleHidden σ σ' p (T i)) ''
          (uniformNegSet r z : Set (Fin N))) :=
    uniformSingleHidden_localMin_zero_mem_convexHull T f hmin hσ hderiv
  simp only [Function.comp_apply] at h0
  rw [zero_mem_convexHull_pos_neg_iff (uniformPosSet r z) (uniformNegSet r z)] at h0
  obtain ⟨lamP, lamN, hp0, hn0, hsum1, hvec⟩ := h0
  have hactP : ∀ i ∈ uniformPosSet r z, |evalSingleHidden σ p (T i) - f (T i)| = z := by
    intro i hi
    rw [mem_uniformPosSet_iff] at hi
    simp only [r, residualVec_apply] at hi
    rw [hi, abs_of_pos hz]
  have hactN : ∀ i ∈ uniformNegSet r z, |evalSingleHidden σ p (T i) - f (T i)| = z := by
    intro i hi
    rw [mem_uniformNegSet_iff] at hi
    simp only [r, residualVec_apply] at hi
    rw [hi, abs_neg, abs_of_pos hz]
  obtain ⟨j, c, hc, ⟨ha, hcd⟩ | hca⟩ := hconst
  · obtain ⟨hP_half, hN_half⟩ :=
      uniformSingleHidden_kkt_half_sum_of_const_deriv T p (uniformPosSet r z) (uniformNegSet r z)
        lamP lamN j ha hc (fun i hi ↦ hcd i (hactP i hi)) (fun i hi ↦ hcd i (hactN i hi))
        hsum1 hvec
    exact (uniformSingleHidden_convexHull_inter_iff T f).mpr
      ⟨lamP, lamN, hp0, hn0, hP_half, hN_half, hvec⟩
  · obtain ⟨hP_half, hN_half⟩ :=
      uniformSingleHidden_kkt_half_sum_of_const_act T p (uniformPosSet r z) (uniformNegSet r z)
        lamP lamN j hc (fun i hi ↦ hca i (hactP i hi)) (fun i hi ↦ hca i (hactN i hi))
        hsum1 hvec
    exact (uniformSingleHidden_convexHull_inter_iff T f).mpr
      ⟨lamP, lamN, hp0, hn0, hP_half, hN_half, hvec⟩

end Papers.arxiv_2506_17305
