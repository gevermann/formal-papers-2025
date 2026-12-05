module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brandon Bao, Jorge Cortes, Sonia Martinez,
   "Distributed Time-Varying Coverage Control via Singular Perturbations", arXiv:2512.02163,
   https://arxiv.org/abs/2512.02163. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02163.DiscreteTimeConvergence

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Concrete Non-Vacuity Witnesses for Discrete-Time Delaunay Splittings

Concrete spectral-dominance and Delaunay-splitting non-vacuity witnesses accompanying
`DiscreteTimeConvergence` for Brandon Bao, Jorge Cortés, and Sonia Martínez,
*Distributed Time-Varying Coverage Control via Singular Perturbations* (`arXiv:2512.02163`),
under standard Lean axioms:

1. `discreteConvergence_nonvacuity_witness`: $d = 1, n = 2$ non-vacuity witness for
   spectral dominance, `(Af + Ad).PosDef`, `roots_matrix_posDef`, and convergence of
   `hybridDelayedSeq`.
2. `delaunaySplitting_nonvacuity_witness`: $d = 1, n = 3$ collinear Delaunay witness on
   `closedBall (3/2) (3/2)` separating 1-hop and 2-hop Delaunay neighborhoods
   (`N_0 ∩ N_0^2 = ∅`).
3. `delaunaySplitting_triangle_witness_fin2`: $d = 2, n = 3$ triangular Delaunay witness on
   `closedBall 0 2` where every distinct pair is both a 1-hop and a 2-hop neighbor
   (`1 ∈ N_0 ∩ N_0^2`), separating `freshMatrixAc ≠ freshMatrixAf` and
   `delayedMatrixAc ≠ delayedMatrixAf` while verifying spectral dominance and convergence for both
   `twoMinusOneDelayedSeq` and `twoNeighborsDelayedSeq`.

## Main declarations

* `Papers.arxiv_2512_02163.discreteConvergence_nonvacuity_witness`: $d = 1, n = 2$ hybrid
  convergence witness.
* `Papers.arxiv_2512_02163.delaunaySplitting_nonvacuity_witness`: $d = 1, n = 3$ collinear
  Delaunay splitting convergence witness.
* `Papers.arxiv_2512_02163.delaunaySplitting_triangle_witness_fin2`: $d = 2, n = 3$ triangle
  Delaunay splitting convergence witness with overlapping 1-hop and 2-hop neighbors.

## Formalization notes

None.
-/

public section

open Filter Matrix
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2512_02163

private lemma dotProduct_mulVec_eq_inner_toEuclideanLin {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) (x : m → ℝ) :
    star x ⬝ᵥ (M *ᵥ x) = ⟪M.toEuclideanLin (WithLp.toLp 2 x), WithLp.toLp 2 x⟫ := by
  have hlin : M.toEuclideanLin (WithLp.toLp 2 x) = WithLp.toLp 2 (M *ᵥ x) := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    rfl
  rw [hlin]
  simp [PiLp.inner_apply, dotProduct]

/-- Concrete non-vacuity witness ($d = 1, n = 2$) for the spectral dominance condition,
`(Af + Ad).PosDef`, `roots_matrix_posDef`, and convergence of `hybridDelayedSeq` to the unique
equilibrium. -/
theorem discreteConvergence_nonvacuity_witness :
    let Af : JointMatrix 1 2 := Matrix.of fun p q ↦ (!![(2 : ℝ), 0; 0, 2]) p.1 q.1
    let Ad : JointMatrix 1 2 := Matrix.of fun p q ↦ (!![(0 : ℝ), 1; 1, 0]) p.1 q.1
    ∃ (hAf : Af.PosDef) (hAd : Ad.IsSymm),
      let hAdH := isHermitian_iff_isSymm.mpr hAd
      lambdaMin hAf.1 = 2 ∧
      lambdaMax hAdH = 1 ∧
      lambdaMin hAdH = -1 ∧
      max (lambdaMax hAdH) |lambdaMin hAdH| < lambdaMin hAf.1 ∧
      (Af + Ad).PosDef ∧
      (∃ α_star > (0 : ℝ), ∀ δη ∈ Set.Ioo 0 α_star,
        ((1 - δη • Af) ^ 2 - 2 • (δη • Ad)).PosDef) ∧
      (∀ b : JointState 1 2, ∃! u_star : JointState 1 2,
        (Af + Ad).toEuclideanLin u_star + b = 0 ∧
        ∃ α_star > (0 : ℝ), ∀ δη ∈ Set.Ioo 0 α_star,
          Tendsto (hybridDelayedSeq Af Ad b δη 0 0) atTop (𝓝 u_star)) := by
  intro Af Ad
  have hAf_herm : Af.IsHermitian := by
    ext ⟨i, a⟩ ⟨j, b⟩; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [Af]
  have hAd : Ad.IsSymm := by
    ext ⟨i, a⟩ ⟨j, b⟩; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [Ad]
  let hAdH := isHermitian_iff_isSymm.mpr hAd
  have hAf_eig : ∀ k : Fin 2 × Fin 1, hAf_herm.eigenvalues k = 2 := by
    intro k
    have hn : ‖hAf_herm.eigenvectorBasis k‖ ^ 2 = 1 := by
      rw [hAf_herm.eigenvectorBasis.orthonormal.norm_eq_one k, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hn
    have hv : (hAf_herm.eigenvectorBasis k (0, 0)) ^ 2 +
        (hAf_herm.eigenvectorBasis k (1, 0)) ^ 2 = 1 := by
      simpa [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
        Real.norm_eq_abs, sq_abs] using hn
    have heq := hAf_herm.eigenvalues_eq k
    simp only [RCLike.re_to_real] at heq
    have hdot : star (hAf_herm.eigenvectorBasis k).ofLp ⬝ᵥ
        (Af *ᵥ (hAf_herm.eigenvectorBasis k).ofLp) =
        2 * ((hAf_herm.eigenvectorBasis k (0, 0)) ^ 2 +
          (hAf_herm.eigenvectorBasis k (1, 0)) ^ 2) := by
      simp [Af, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
    rw [heq, hdot, hv, mul_one]
  have hAf : Af.PosDef :=
    hAf_herm.posDef_iff_eigenvalues_pos.mpr fun k ↦ by rw [hAf_eig k]; norm_num
  have hlmin_Af : lambdaMin hAf.1 = 2 :=
    le_antisymm ((lambdaMin_le_eigenvalues hAf.1 (0, 0)).trans (hAf_eig (0, 0)).le)
      (le_lambdaMin hAf.1 fun k ↦ (hAf_eig k).ge)
  have hAd_eig : ∀ k : Fin 2 × Fin 1, -1 ≤ hAdH.eigenvalues k ∧ hAdH.eigenvalues k ≤ 1 := by
    intro k; set v := hAdH.eigenvectorBasis k
    have hn : ‖v‖ ^ 2 = 1 := by
      rw [hAdH.eigenvectorBasis.orthonormal.norm_eq_one k, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hn
    have hv : (v (0, 0)) ^ 2 + (v (1, 0)) ^ 2 = 1 := by
      simpa [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
        Real.norm_eq_abs, sq_abs] using hn
    have heq := hAdH.eigenvalues_eq k
    simp only [RCLike.re_to_real] at heq
    have hdot : star v.ofLp ⬝ᵥ (Ad *ᵥ v.ofLp) = 2 * (v (0, 0) * v (1, 0)) := by
      simp [Ad, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
    rw [heq, hdot]
    constructor <;> nlinarith [sq_nonneg (v (0, 0) - v (1, 0)), sq_nonneg (v (0, 0) + v (1, 0))]
  have hlmax_Ad : lambdaMax hAdH = 1 := by
    refine le_antisymm (lambdaMax_le hAdH fun k ↦ (hAd_eig k).2) ?_
    let xp : Fin 2 × Fin 1 → ℝ := fun _ ↦ 1
    have hle := inner_toEuclideanLin_self_le hAdH (WithLp.toLp 2 xp)
    rw [(dotProduct_mulVec_eq_inner_toEuclideanLin Ad xp).symm] at hle
    have h2 : star xp ⬝ᵥ (Ad *ᵥ xp) = 2 := by
      simp [Ad, xp, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num
    have h3 : ‖(WithLp.toLp 2 xp : JointState 1 2)‖ ^ 2 = 2 := by
      simp [xp, EuclideanSpace.norm_sq_eq]
    rw [h2, h3] at hle; linarith
  have hlmin_Ad : lambdaMin hAdH = -1 := by
    refine le_antisymm ?_ (le_lambdaMin hAdH fun k ↦ (hAd_eig k).1)
    let xm : Fin 2 × Fin 1 → ℝ := fun p ↦ if p.1 = 0 then 1 else -1
    have hle := le_inner_toEuclideanLin_self hAdH (WithLp.toLp 2 xm)
    rw [(dotProduct_mulVec_eq_inner_toEuclideanLin Ad xm).symm] at hle
    have h2 : star xm ⬝ᵥ (Ad *ᵥ xm) = -2 := by
      simp [Ad, xm, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num
    have h3 : ‖(WithLp.toLp 2 xm : JointState 1 2)‖ ^ 2 = 2 := by
      simp [xm, EuclideanSpace.norm_sq_eq]
    rw [h2, h3] at hle; linarith
  have hdom : max (lambdaMax hAdH) |lambdaMin hAdH| < lambdaMin hAf.1 := by
    rw [hlmin_Af, hlmax_Ad, hlmin_Ad]; norm_num
  refine ⟨hAf, hAd, hlmin_Af, hlmax_Ad, hlmin_Ad, hdom,
    posDef_add_of_lambdaMin_gt hAf hAd hdom, roots_matrix_posDef hAf hAd, fun b ↦ ?_⟩
  obtain ⟨u_star, hu_eq, hu_uniq⟩ := existsUnique_hybrid_eq_zero hAf hAd hdom b
  obtain ⟨α_star, hα_pos, hconv⟩ := hybridDelayedSeq_zero_init_tendsto hAf hAd hu_eq hdom
  exact ⟨u_star, ⟨hu_eq, α_star, hα_pos, hconv⟩, fun v ⟨hv_eq, _⟩ ↦ hu_uniq v hv_eq⟩

private lemma norm_sub_fin1 (x y : EuclideanSpace ℝ (Fin 1)) : ‖x - y‖ = |x 0 - y 0| := by
  rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma mem_delaunayNeighbors_witness_fin1
    {p : AgentConfig 1 3} {i j : Fin 3} (hij : j ≠ i) (w₀ : ℝ) (hwQ : |w₀ - 3 / 2| ≤ 3 / 2)
    (hwi : ∀ k : Fin 3, k ≠ i → |w₀ - (p i) 0| ≤ |w₀ - (p k) 0|)
    (hwj : ∀ k : Fin 3, k ≠ j → |w₀ - (p j) 0| ≤ |w₀ - (p k) 0|) :
    j ∈ delaunayNeighbors (Metric.closedBall (WithLp.toLp 2 ![3 / 2]) (3 / 2)) p i :=
  mem_delaunayNeighbors_iff.mpr ⟨hij, WithLp.toLp 2 ![w₀],
    mem_voronoiRegion_iff.mpr ⟨by simpa [Metric.mem_closedBall, dist_eq_norm,
      norm_sub_fin1] using hwQ,
      fun k hk ↦ by simpa [norm_sub_fin1] using hwi k hk⟩,
    mem_voronoiRegion_iff.mpr ⟨by simpa [Metric.mem_closedBall, dist_eq_norm,
      norm_sub_fin1] using hwQ,
      fun k hk ↦ by simpa [norm_sub_fin1] using hwj k hk⟩⟩

private lemma rayleigh_fin1 {A : JointMatrix 1 3} (hA : A.IsHermitian) (k : Fin 3 × Fin 1) :
    hA.eigenvalues k =
      star (hA.eigenvectorBasis k).ofLp ⬝ᵥ (A *ᵥ (hA.eigenvectorBasis k).ofLp) ∧
    (hA.eigenvectorBasis k (0, 0)) ^ 2 + (hA.eigenvectorBasis k (1, 0)) ^ 2 +
      (hA.eigenvectorBasis k (2, 0)) ^ 2 = 1 := by
  have heq := hA.eigenvalues_eq k
  simp only [RCLike.re_to_real] at heq
  have hn : ‖hA.eigenvectorBasis k‖ ^ 2 = 1 := by
    rw [hA.eigenvectorBasis.orthonormal.norm_eq_one k, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hn
  exact ⟨heq, by simpa [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_one,
    Real.norm_eq_abs, sq_abs] using hn⟩

private lemma posDef_and_lambdaMin_of_quad_fin1 {A : JointMatrix 1 3} (hA : A.IsHermitian)
    (c : ℝ) (hc : 0 < c)
    (hquad : ∀ x : Fin 3 × Fin 1 → ℝ,
      c * ((x (0, 0)) ^ 2 + (x (1, 0)) ^ 2 + (x (2, 0)) ^ 2) ≤ star x ⬝ᵥ (A *ᵥ x)) :
    ∃ hpd : A.PosDef, c ≤ lambdaMin hpd.1 := by
  have heig : ∀ k, c ≤ hA.eigenvalues k := fun k ↦ by
    obtain ⟨heq, hv⟩ := rayleigh_fin1 hA k
    have hq := hquad (hA.eigenvectorBasis k).ofLp
    rw [hv, mul_one] at hq; linarith
  have hpd : A.PosDef := hA.posDef_iff_eigenvalues_pos.mpr fun k ↦ lt_of_lt_of_le hc (heig k)
  exact ⟨hpd, le_lambdaMin hpd.1 heig⟩

private lemma hybrid_dom_of_quad_fin1 {Af Ad Af_mat : JointMatrix 1 3}
    (hAf_eq : Af = Af_mat)
    (hAd_eq : Ad = Matrix.of fun u v : Fin 3 × Fin 1 ↦
      (!![(0 : ℝ), 0, 1 / 64; 0, 0, 0; 1 / 64, 0, 0]) u.1 v.1)
    (hAf_pd : Af_mat.PosDef) (hAd_actual : Ad.IsSymm)
    (hlmin_f : (12 / 64 : ℝ) ≤ lambdaMin hAf_pd.1) :
    ∃ hAf : Af.PosDef,
      let hAdH := isHermitian_iff_isSymm.mpr hAd_actual
      lambdaMin hAf.1 > max (lambdaMax hAdH) |lambdaMin hAdH| := by
  subst hAf_eq hAd_eq
  refine ⟨hAf_pd, ?_⟩
  set hAdH := isHermitian_iff_isSymm.mpr hAd_actual
  have hAd_eig : ∀ k : Fin 3 × Fin 1,
      (-1 / 64 : ℝ) ≤ hAdH.eigenvalues k ∧ hAdH.eigenvalues k ≤ 1 / 64 := fun k ↦ by
    obtain ⟨heq, hv⟩ := rayleigh_fin1 hAdH k
    set x := (hAdH.eigenvectorBasis k).ofLp
    have hdot : star x ⬝ᵥ ((Matrix.of fun u v : Fin 3 × Fin 1 ↦
        (!![(0 : ℝ), 0, 1 / 64; 0, 0, 0; 1 / 64, 0, 0]) u.1 v.1) *ᵥ x) =
        (2 / 64 : ℝ) * (x (0, 0) * x (2, 0)) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_three]; ring
    rw [heq, hdot]
    constructor <;> nlinarith [hv, sq_nonneg (x (0, 0) - x (2, 0)),
      sq_nonneg (x (0, 0) + x (2, 0)), sq_nonneg (x (1, 0))]
  have hlmax_d : lambdaMax hAdH ≤ 1 / 64 := lambdaMax_le hAdH fun k ↦ (hAd_eig k).2
  have hlmin_d : (-1 / 64 : ℝ) ≤ lambdaMin hAdH := le_lambdaMin hAdH fun k ↦ (hAd_eig k).1
  have hle : lambdaMin hAdH ≤ lambdaMax hAdH := lambdaMin_le_lambdaMax hAdH
  have habs : |lambdaMin hAdH| ≤ 1 / 64 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith [max_le hlmax_d habs]

/-- Concrete 3-agent 1D non-vacuity witness (`d = 1, n = 3`) on `Q = closedBall (3/2) (3/2)`
(`[0, 3]`) with agents at `1/2, 3/2, 5/2` and tridiagonal 1-hop Jacobian `Jp`: verifies
Delaunay 1-hop and strict 2-hop neighbor structure, `IsDelaunaySparseJacobian`, nonsingularity
of `1 - Jp`, non-vanishing delayed matrices `delayedMatrixAc` and `delayedMatrixAf`, positive
definiteness and spectral dominance of `freshMatrixAc` and `freshMatrixAf`, and convergence of
both `twoMinusOneDelayedSeq` and `twoNeighborsDelayedSeq` for every `r : JointState 1 3`. -/
theorem delaunaySplitting_nonvacuity_witness :
    let Q : Set (EuclideanSpace ℝ (Fin 1)) :=
      Metric.closedBall (WithLp.toLp 2 ![3 / 2]) (3 / 2)
    let p : AgentConfig 1 3 :=
      ![WithLp.toLp 2 ![1 / 2], WithLp.toLp 2 ![3 / 2], WithLp.toLp 2 ![5 / 2]]
    let J₀ : Matrix (Fin 3) (Fin 3) ℝ :=
      !![1 / 8, 1 / 8, 0; 1 / 8, 2 / 8, 1 / 8; 0, 1 / 8, 1 / 8]
    let Jp : JointMatrix 1 3 := Matrix.of fun u v ↦ J₀ u.1 v.1
    Function.Injective p ∧ (∀ i : Fin 3, p i ∈ Q) ∧
      0 ∈ delaunayNeighbors Q p 1 ∧ 2 ∈ delaunayNeighbors Q p 1 ∧
      2 ∈ delaunayTwoHopNeighbors Q p 0 ∧ 2 ∉ delaunayNeighbors Q p 0 ∧
      IsDelaunaySparseJacobian Q p Jp ∧ IsUnit (1 - Jp).det ∧
      delayedMatrixAc Q p Jp ≠ 0 ∧ delayedMatrixAf Q p Jp ≠ 0 ∧
      (∃ (hAcf : (freshMatrixAc Q p Jp).PosDef) (hAff : (freshMatrixAf Q p Jp).PosDef),
        let hAcdH := isHermitian_iff_isSymm.mpr (isSymm_delayedMatrixAc Q p Jp)
        let hAfdH := isHermitian_iff_isSymm.mpr (isSymm_delayedMatrixAf Q p Jp)
        lambdaMin hAcf.1 > max (lambdaMax hAcdH) |lambdaMin hAcdH| ∧
        lambdaMin hAff.1 > max (lambdaMax hAfdH) |lambdaMin hAfdH|) ∧
      (∀ r : JointState 1 3,
        (∃ α_star > (0 : ℝ), ∀ δη ∈ Set.Ioo 0 α_star,
          Tendsto (twoMinusOneDelayedSeq (freshMatrixAc Q p Jp) (delayedMatrixAc Q p Jp)
            (-(1 - Jp)ᵀ.toEuclideanLin r) δη 0 0) atTop (𝓝 ((1 - Jp)⁻¹.toEuclideanLin r))) ∧
        (∃ α_star > (0 : ℝ), ∀ δη ∈ Set.Ioo 0 α_star,
          Tendsto (twoNeighborsDelayedSeq (freshMatrixAf Q p Jp) (delayedMatrixAf Q p Jp)
            (-(1 - Jp)ᵀ.toEuclideanLin r) δη 0 0) atTop (𝓝 ((1 - Jp)⁻¹.toEuclideanLin r)))) := by
  intro Q p J₀ Jp
  have hp_inj : Function.Injective p := fun i j hij ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hij
    fin_cases i <;> fin_cases j <;> simp [p] at h0 ⊢ <;> norm_num at h0
  have hp_mem : ∀ i : Fin 3, p i ∈ Q := fun i ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_fin1]
    fin_cases i <;> simp [p] <;> norm_num
  have h01 : (0 : Fin 3) ∈ delaunayNeighbors Q p 1 := mem_delaunayNeighbors_witness_fin1
    (by decide) 1 (by norm_num) (fun k hk ↦ by fin_cases k <;> simp [p] at hk ⊢ <;> norm_num)
    (fun k hk ↦ by fin_cases k <;> simp [p] at hk ⊢ <;> norm_num)
  have h21 : (2 : Fin 3) ∈ delaunayNeighbors Q p 1 := mem_delaunayNeighbors_witness_fin1
    (by decide) 2 (by norm_num) (fun k hk ↦ by fin_cases k <;> simp [p] at hk ⊢ <;> norm_num)
    (fun k hk ↦ by fin_cases k <;> simp [p] at hk ⊢ <;> norm_num)
  have h20_two : (2 : Fin 3) ∈ delaunayTwoHopNeighbors Q p 0 := mem_delaunayTwoHopNeighbors_iff.mpr
    ⟨by decide, 1, delaunayNeighbors_symm.mp h01, delaunayNeighbors_symm.mp h21⟩
  have h20_not : (2 : Fin 3) ∉ delaunayNeighbors Q p 0 := fun hmem ↦ by
    rcases (mem_delaunayNeighbors_iff.mp hmem).2 with ⟨q, hq0, hq2⟩
    have h01_le := (mem_voronoiRegion_iff.mp hq0).2 1 (by decide)
    have h21_le := (mem_voronoiRegion_iff.mp hq2).2 1 (by decide)
    rw [norm_sub_fin1, norm_sub_fin1] at h01_le h21_le
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h01_le h21_le
    nlinarith [sq_le_sq.mpr h01_le, sq_le_sq.mpr h21_le, sq_abs (q 0 - 1 / 2),
      sq_abs (q 0 - 3 / 2), sq_abs (q 0 - 5 / 2)]
  have h02_not : (0 : Fin 3) ∉ delaunayNeighbors Q p 2 :=
    fun h ↦ h20_not (delaunayNeighbors_symm.mp h)
  have hN0 : delaunayNeighbors Q p 0 = {1} := by
    ext j; fin_cases j <;> simp [delaunayNeighbors_symm.mp h01, h20_not]
  have hN1 : delaunayNeighbors Q p 1 = {0, 2} := by ext j; fin_cases j <;> simp [h01, h21]
  have hN2 : delaunayNeighbors Q p 2 = {1} := by
    ext j; fin_cases j <;> simp [delaunayNeighbors_symm.mp h21, h02_not]
  have hN2_disj : ∀ i : Fin 3,
      Disjoint (delaunayNeighbors Q p i) (delaunayTwoHopNeighbors Q p i) := fun i ↦
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      fin_cases i <;> fin_cases j <;> simp [mem_delaunayTwoHopNeighbors_iff, hN0, hN1,
        hN2] at hj1 hj2
  have hJp : IsDelaunaySparseJacobian Q p Jp := by
    rw [isDelaunaySparseJacobian_def]; intro i j hij hj; ext a b; fin_cases a; fin_cases b
    fin_cases i <;> fin_cases j <;> simp [hN0, hN1, hN2] at hij hj <;> simp [Jp, J₀]
  have hM_herm : (1 - Jp).IsHermitian := by
    ext ⟨i, a⟩ ⟨j, b⟩; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [Jp, J₀]
  obtain ⟨hM_pd, _⟩ := posDef_and_lambdaMin_of_quad_fin1 hM_herm (4 / 8) (by norm_num) fun x ↦ by
    have hdot : star x ⬝ᵥ ((1 - Jp) *ᵥ x) = (6 / 8 : ℝ) * (x (0, 0)) ^ 2 +
        (4 / 8 : ℝ) * (x (1, 0)) ^ 2 + (6 / 8 : ℝ) * (x (2, 0)) ^ 2 +
        (1 / 8 : ℝ) * (x (0, 0) - x (1, 0)) ^ 2 + (1 / 8 : ℝ) * (x (1, 0) - x (2, 0)) ^ 2 := by
      simp [Jp, J₀, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_three]; ring
    rw [hdot]; nlinarith [sq_nonneg (x (0, 0)), sq_nonneg (x (2, 0)),
      sq_nonneg (x (0, 0) - x (1, 0)), sq_nonneg (x (1, 0) - x (2, 0))]
  have hM_unit : IsUnit (1 - Jp).det := (Matrix.isUnit_iff_isUnit_det (1 - Jp)).mp hM_pd.isUnit
  let Af₀ : Matrix (Fin 3) (Fin 3) ℝ :=
    !![50 / 64, -13 / 64, 0; -13 / 64, 38 / 64, -13 / 64; 0, -13 / 64, 50 / 64]
  let Ad₀ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1 / 64; 0, 0, 0; 1 / 64, 0, 0]
  let Af_mat : JointMatrix 1 3 := Matrix.of fun u v ↦ Af₀ u.1 v.1
  let Ad_mat : JointMatrix 1 3 := Matrix.of fun u v ↦ Ad₀ u.1 v.1
  have hAf_eq_Ac : freshMatrixAf Q p Jp = freshMatrixAc Q p Jp := ext_blockMat fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rw [blockMat_freshMatrixAf_diag, blockMat_freshMatrixAc_diag]
    · rw [blockMat_freshMatrixAf_of_ne Q p Jp hij, blockMat_freshMatrixAc_of_ne Q p Jp hij,
        (hN2_disj i).sdiff_eq_left]
      split_ifs with h1 h2 <;> try rfl
      exact absurd (Finset.mem_inter.mp h2).1 h1
  have hAd_eq_Ac : delayedMatrixAf Q p Jp = delayedMatrixAc Q p Jp := ext_blockMat fun i j ↦ by
    rw [blockMat_delayedMatrixAf, blockMat_delayedMatrixAc, (hN2_disj i).symm.sdiff_eq_left]
  have hAf_f : freshMatrixAf Q p Jp = Af_mat := ext_blockMat fun i j ↦ by
    ext a b; fin_cases a; fin_cases b; by_cases hij : i = j
    · subst hij; rw [blockMat_freshMatrixAf_diag, blockEntries_normalMatrix_diag hJp]
      fin_cases i <;> simp [Af_mat, Af₀, Jp, J₀, hN0, hN1, hN2, Matrix.mul_apply] <;> norm_num
    · rw [blockMat_freshMatrixAf_of_ne Q p Jp hij]
      fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
        simp [Af_mat, Af₀, Jp, J₀, hN0, hN1, hN2, Matrix.mul_apply] <;> norm_num
  have hAf_d : delayedMatrixAf Q p Jp = Ad_mat := ext_blockMat fun i j ↦ by
    ext a b; fin_cases a; fin_cases b; rw [blockMat_delayedMatrixAf]
    fin_cases i <;> fin_cases j <;> simp [Ad_mat, Ad₀, Jp, J₀, mem_delaunayTwoHopNeighbors_iff,
      hN0, hN1, hN2, Matrix.mul_apply] <;> norm_num
  have hAd_ne : Ad_mat ≠ 0 := fun h0 ↦ by
    have h02 := congrArg (fun M : JointMatrix 1 3 ↦ M (0, 0) (2, 0)) h0
    simp [Ad_mat, Ad₀] at h02
  have hAf_mat_herm : Af_mat.IsHermitian := by
    ext ⟨i, a⟩ ⟨j, b⟩; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [Af_mat,
      Af₀]
  obtain ⟨hAf_mat_pd, hlmin_f⟩ :=
    posDef_and_lambdaMin_of_quad_fin1 hAf_mat_herm (12 / 64) (by norm_num) fun x ↦ by
      have hdot : star x ⬝ᵥ (Af_mat *ᵥ x) = (12 / 64 : ℝ) * ((x (0, 0)) ^ 2 + (x (1, 0)) ^ 2 +
          (x (2, 0)) ^ 2) + (25 / 64 : ℝ) * (x (0, 0)) ^ 2 + (25 / 64 : ℝ) * (x (2, 0)) ^ 2 +
          (13 / 64 : ℝ) * (x (0, 0) - x (1, 0)) ^ 2 +
          (13 / 64 : ℝ) * (x (1, 0) - x (2, 0)) ^ 2 := by
        simp [Af_mat, Af₀, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
          Fin.sum_univ_three]; ring
      rw [hdot]; nlinarith [sq_nonneg (x (0, 0)), sq_nonneg (x (2, 0)),
        sq_nonneg (x (0, 0) - x (1, 0)), sq_nonneg (x (1, 0) - x (2, 0))]
  obtain ⟨hAcf, hdom_c⟩ := hybrid_dom_of_quad_fin1 (hAf_eq_Ac.symm.trans hAf_f)
    (hAd_eq_Ac.symm.trans hAf_d) hAf_mat_pd (isSymm_delayedMatrixAc Q p Jp) hlmin_f
  obtain ⟨hAff, hdom_f⟩ := hybrid_dom_of_quad_fin1 hAf_f hAf_d hAf_mat_pd
    (isSymm_delayedMatrixAf Q p Jp) hlmin_f
  exact ⟨hp_inj, hp_mem, h01, h21, h20_two, h20_not, hJp, hM_unit,
    (hAd_eq_Ac.symm.trans hAf_d) ▸ hAd_ne, hAf_d ▸ hAd_ne, ⟨hAcf, hAff, hdom_c, hdom_f⟩,
    fun r ↦ ⟨twoMinusOneDelayedSeq_delaunay_tendsto hJp hM_unit hAcf hdom_c r,
      twoNeighborsDelayedSeq_delaunay_tendsto hJp hM_unit hAff hdom_f r⟩⟩

private lemma norm_sq_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

private def blockScalarMat32 (diag offDiag : ℝ) : JointMatrix 2 3 :=
  Matrix.of fun u v ↦ (if u.1 = v.1 then diag else offDiag) * (if u.2 = v.2 then 1 else 0)

private lemma blockMat_blockScalarMat32 (diag offDiag : ℝ) (i j : Fin 3) :
    blockMat (blockScalarMat32 diag offDiag) i j =
      (if i = j then diag else offDiag) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext a b
  by_cases hij : i = j <;> by_cases hab : a = b <;>
    simp [blockScalarMat32, hij, hab]

private lemma isHermitian_blockScalarMat32 (diag offDiag : ℝ) :
    (blockScalarMat32 diag offDiag).IsHermitian := by
  ext u v
  simp only [conjTranspose_apply, star_trivial, blockScalarMat32, Matrix.of_apply]
  by_cases h1 : u.1 = v.1 <;> by_cases h2 : u.2 = v.2
  · simp [h1, h2]
  · have h2' : v.2 ≠ u.2 := Ne.symm h2
    simp [h1, h2, h2']
  · have h1' : v.1 ≠ u.1 := Ne.symm h1
    simp [h1, h1', h2]
  · have h1' : v.1 ≠ u.1 := Ne.symm h1
    have h2' : v.2 ≠ u.2 := Ne.symm h2
    simp [h1, h1', h2, h2']

private lemma quad_blockScalarMat32_diff (d o : ℝ) (x : Fin 3 × Fin 2 → ℝ) :
    star x ⬝ᵥ (blockScalarMat32 d o *ᵥ x) =
      (d + 2 * o) * (∑ u : Fin 3 × Fin 2, (x u) ^ 2) -
        o * ∑ a : Fin 2, ((x (0, a) - x (1, a)) ^ 2 + (x (0, a) - x (2, a)) ^ 2 +
          (x (1, a) - x (2, a)) ^ 2) := by
  simp [blockScalarMat32, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_three,
    Fin.sum_univ_two]
  ring

private lemma quad_blockScalarMat32_sum (d o : ℝ) (x : Fin 3 × Fin 2 → ℝ) :
    star x ⬝ᵥ (blockScalarMat32 d o *ᵥ x) =
      (d - 2 * o) * (∑ u : Fin 3 × Fin 2, (x u) ^ 2) +
        o * ∑ a : Fin 2, ((x (0, a) + x (1, a)) ^ 2 + (x (0, a) + x (2, a)) ^ 2 +
          (x (1, a) + x (2, a)) ^ 2) := by
  simp [blockScalarMat32, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_three,
    Fin.sum_univ_two]
  ring

private lemma le_quad_of_nonpos_blockScalarMat32 {d o : ℝ} (ho : o ≤ 0)
    (x : Fin 3 × Fin 2 → ℝ) :
    (d + 2 * o) * (∑ u : Fin 3 × Fin 2, (x u) ^ 2) ≤
      star x ⬝ᵥ (blockScalarMat32 d o *ᵥ x) := by
  have hdiff : 0 ≤ ∑ a : Fin 2, ((x (0, a) - x (1, a)) ^ 2 + (x (0, a) - x (2, a)) ^ 2 +
      (x (1, a) - x (2, a)) ^ 2) := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hmul : 0 ≤ -o * ∑ a : Fin 2, ((x (0, a) - x (1, a)) ^ 2 + (x (0, a) - x (2, a)) ^ 2 +
      (x (1, a) - x (2, a)) ^ 2) := mul_nonneg (neg_nonneg.mpr ho) hdiff
  rw [quad_blockScalarMat32_diff]
  linarith

private lemma quad_le_of_nonneg_blockScalarMat32 {d o : ℝ} (ho : 0 ≤ o)
    (x : Fin 3 × Fin 2 → ℝ) :
    star x ⬝ᵥ (blockScalarMat32 d o *ᵥ x) ≤
      (d + 2 * o) * (∑ u : Fin 3 × Fin 2, (x u) ^ 2) := by
  have hdiff : 0 ≤ ∑ a : Fin 2, ((x (0, a) - x (1, a)) ^ 2 + (x (0, a) - x (2, a)) ^ 2 +
      (x (1, a) - x (2, a)) ^ 2) := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hmul : 0 ≤ o * ∑ a : Fin 2, ((x (0, a) - x (1, a)) ^ 2 + (x (0, a) - x (2, a)) ^ 2 +
      (x (1, a) - x (2, a)) ^ 2) := mul_nonneg ho hdiff
  rw [quad_blockScalarMat32_diff]
  linarith

private lemma le_quad_of_nonneg_blockScalarMat32 {d o : ℝ} (ho : 0 ≤ o)
    (x : Fin 3 × Fin 2 → ℝ) :
    (d - 2 * o) * (∑ u : Fin 3 × Fin 2, (x u) ^ 2) ≤
      star x ⬝ᵥ (blockScalarMat32 d o *ᵥ x) := by
  have hsum : 0 ≤ ∑ a : Fin 2, ((x (0, a) + x (1, a)) ^ 2 + (x (0, a) + x (2, a)) ^ 2 +
      (x (1, a) + x (2, a)) ^ 2) := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hmul : 0 ≤ o * ∑ a : Fin 2, ((x (0, a) + x (1, a)) ^ 2 + (x (0, a) + x (2, a)) ^ 2 +
      (x (1, a) + x (2, a)) ^ 2) := mul_nonneg ho hsum
  rw [quad_blockScalarMat32_sum]
  linarith

private lemma rayleigh_fin2 {A : JointMatrix 2 3} (hA : A.IsHermitian) (k : Fin 3 × Fin 2) :
    hA.eigenvalues k =
      star (hA.eigenvectorBasis k).ofLp ⬝ᵥ (A *ᵥ (hA.eigenvectorBasis k).ofLp) ∧
    (∑ u : Fin 3 × Fin 2, ((hA.eigenvectorBasis k) u) ^ 2) = 1 := by
  have heq := hA.eigenvalues_eq k
  simp only [RCLike.re_to_real] at heq
  have hn : ‖hA.eigenvectorBasis k‖ ^ 2 = 1 := by
    rw [hA.eigenvectorBasis.orthonormal.norm_eq_one k, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hn
  exact ⟨heq, by simpa [Real.norm_eq_abs, sq_abs] using hn⟩

private lemma posDef_and_lambdaMin_of_blockScalarMat32 {d o : ℝ} (ho : o ≤ 0) (hc : 0 < d + 2 * o) :
    ∃ hpd : (blockScalarMat32 d o).PosDef, d + 2 * o ≤ lambdaMin hpd.1 := by
  have hA : (blockScalarMat32 d o).IsHermitian := isHermitian_blockScalarMat32 d o
  have heig : ∀ k, d + 2 * o ≤ hA.eigenvalues k := fun k ↦ by
    obtain ⟨heq, hv⟩ := rayleigh_fin2 hA k
    have hq := le_quad_of_nonpos_blockScalarMat32 (d := d) ho (hA.eigenvectorBasis k).ofLp
    rw [hv, mul_one] at hq
    linarith
  have hpd : (blockScalarMat32 d o).PosDef :=
    hA.posDef_iff_eigenvalues_pos.mpr fun k ↦ lt_of_lt_of_le hc (heig k)
  exact ⟨hpd, le_lambdaMin hpd.1 heig⟩

private lemma posDef_and_dom_of_eq_blockScalar_zero {Af : JointMatrix 2 3} {Ad : JointMatrix 2 3}
    {df of_ : ℝ} (hof : of_ ≤ 0) (hc : 0 < df + 2 * of_)
    (hAf_eq : Af = blockScalarMat32 df of_) (hAd_eq : Ad = 0)
    (hAd_sym : Ad.IsSymm) :
    ∃ hAf : Af.PosDef,
      let hAdH := isHermitian_iff_isSymm.mpr hAd_sym
      lambdaMin hAf.1 > max (lambdaMax hAdH) |lambdaMin hAdH| := by
  subst hAf_eq hAd_eq
  obtain ⟨hAf, hlmin⟩ := posDef_and_lambdaMin_of_blockScalarMat32 hof hc
  refine ⟨hAf, ?_⟩
  set hAdH := isHermitian_iff_isSymm.mpr hAd_sym
  have heig0 : ∀ k : Fin 3 × Fin 2, hAdH.eigenvalues k = 0 := fun k ↦ by
    obtain ⟨heq, _⟩ := rayleigh_fin2 hAdH k
    simpa using heq
  have hlmax_d : lambdaMax hAdH ≤ 0 := lambdaMax_le hAdH fun k ↦ (heig0 k).le
  have hlmin_d : 0 ≤ lambdaMin hAdH := le_lambdaMin hAdH fun k ↦ (heig0 k).ge
  have hle : lambdaMin hAdH ≤ lambdaMax hAdH := lambdaMin_le_lambdaMax hAdH
  have habs : |lambdaMin hAdH| ≤ 0 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith [max_le hlmax_d habs]

private lemma posDef_and_dom_of_eq_blockScalar {Af Ad : JointMatrix 2 3}
    {df of_ od : ℝ} (hof : of_ ≤ 0) (hod : 0 ≤ od) (hdom : 2 * od < df + 2 * of_)
    (hAf_eq : Af = blockScalarMat32 df of_) (hAd_eq : Ad = blockScalarMat32 0 od)
    (hAd_sym : Ad.IsSymm) :
    ∃ hAf : Af.PosDef,
      let hAdH := isHermitian_iff_isSymm.mpr hAd_sym
      lambdaMin hAf.1 > max (lambdaMax hAdH) |lambdaMin hAdH| := by
  have hc : 0 < df + 2 * of_ := by linarith
  subst hAf_eq hAd_eq
  obtain ⟨hAf, hlmin⟩ := posDef_and_lambdaMin_of_blockScalarMat32 hof hc
  refine ⟨hAf, ?_⟩
  set hAdH := isHermitian_iff_isSymm.mpr hAd_sym
  have hAd_eig : ∀ k : Fin 3 × Fin 2,
      -(2 * od) ≤ hAdH.eigenvalues k ∧ hAdH.eigenvalues k ≤ 2 * od := fun k ↦ by
    obtain ⟨heq, hv⟩ := rayleigh_fin2 hAdH k
    have hlo := le_quad_of_nonneg_blockScalarMat32 (d := 0) hod (hAdH.eigenvectorBasis k).ofLp
    have hhi := quad_le_of_nonneg_blockScalarMat32 (d := 0) hod (hAdH.eigenvectorBasis k).ofLp
    rw [hv, mul_one, zero_sub] at hlo
    rw [hv, mul_one, zero_add] at hhi
    exact ⟨heq ▸ hlo, heq ▸ hhi⟩
  have hlmax_d : lambdaMax hAdH ≤ 2 * od := lambdaMax_le hAdH fun k ↦ (hAd_eig k).2
  have hlmin_d : -(2 * od) ≤ lambdaMin hAdH := le_lambdaMin hAdH fun k ↦ (hAd_eig k).1
  have hle : lambdaMin hAdH ≤ lambdaMax hAdH := lambdaMin_le_lambdaMax hAdH
  have habs : |lambdaMin hAdH| ≤ 2 * od := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith [max_le hlmax_d habs]

/-- Concrete 3-agent 2D triangular non-vacuity witness (`d = 2, n = 3`) on `Q = closedBall 0 2`
with agents at `(-1, 0), (1, 0), (0, 1)` and block-scalar 1-hop Jacobian
`Jp = (1/16) I_2` in every `2 × 2` block: the origin `(0, 0) ∈ Q` is equidistant (`1`) from all
three agents, so every distinct pair is both a 1-hop and a 2-hop Delaunay neighbor
(`1 ∈ N_0 ∩ N_0^2`), separating `freshMatrixAc ≠ freshMatrixAf` and
`delayedMatrixAc ≠ delayedMatrixAf` with `delayedMatrixAf ≠ 0`, while proving spectral
dominance and convergence of both `twoMinusOneDelayedSeq` and `twoNeighborsDelayedSeq` for
every `r : JointState 2 3`. -/
theorem delaunaySplitting_triangle_witness_fin2 :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
    let p : AgentConfig 2 3 :=
      ![WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    let Jp : JointMatrix 2 3 :=
      Matrix.of fun u v ↦ (1 / 16 : ℝ) * (if u.2 = v.2 then 1 else 0)
    Function.Injective p ∧ (∀ i : Fin 3, p i ∈ Q) ∧
      1 ∈ delaunayNeighbors Q p 0 ∩ delaunayTwoHopNeighbors Q p 0 ∧
      IsDelaunaySparseJacobian Q p Jp ∧ IsUnit (1 - Jp).det ∧
      freshMatrixAc Q p Jp ≠ freshMatrixAf Q p Jp ∧
      delayedMatrixAc Q p Jp ≠ delayedMatrixAf Q p Jp ∧
      delayedMatrixAf Q p Jp ≠ 0 ∧
      (∃ (hAcf : (freshMatrixAc Q p Jp).PosDef) (hAff : (freshMatrixAf Q p Jp).PosDef),
        let hAcdH := isHermitian_iff_isSymm.mpr (isSymm_delayedMatrixAc Q p Jp)
        let hAfdH := isHermitian_iff_isSymm.mpr (isSymm_delayedMatrixAf Q p Jp)
        lambdaMin hAcf.1 > max (lambdaMax hAcdH) |lambdaMin hAcdH| ∧
        lambdaMin hAff.1 > max (lambdaMax hAfdH) |lambdaMin hAfdH|) ∧
      (∀ r : JointState 2 3,
        (∃ α_star > (0 : ℝ), ∀ δη ∈ Set.Ioo 0 α_star,
          Tendsto (twoMinusOneDelayedSeq (freshMatrixAc Q p Jp) (delayedMatrixAc Q p Jp)
            (-(1 - Jp)ᵀ.toEuclideanLin r) δη 0 0) atTop (𝓝 ((1 - Jp)⁻¹.toEuclideanLin r))) ∧
        (∃ α_star > (0 : ℝ), ∀ δη ∈ Set.Ioo 0 α_star,
          Tendsto (twoNeighborsDelayedSeq (freshMatrixAf Q p Jp) (delayedMatrixAf Q p Jp)
            (-(1 - Jp)ᵀ.toEuclideanLin r) δη 0 0) atTop (𝓝 ((1 - Jp)⁻¹.toEuclideanLin r)))) := by
  intro Q p Jp
  have hp_inj : Function.Injective p := fun i j hij ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    have h0' : (![-1, 1, 0] : Fin 3 → ℝ) i = ![-1, 1, 0] j := by
      have hi : p i 0 = (![-1, 1, 0] : Fin 3 → ℝ) i := by fin_cases i <;> simp [p]
      have hj : p j 0 = (![-1, 1, 0] : Fin 3 → ℝ) j := by fin_cases j <;> simp [p]
      rw [← hi, ← hj, h0]
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h0'
  have hdist0 : ∀ k : Fin 3, ‖(0 : EuclideanSpace ℝ (Fin 2)) - p k‖ = 1 := fun k ↦ by
    have hsq : ‖(0 : EuclideanSpace ℝ (Fin 2)) - p k‖ ^ 2 = 1 := by
      rw [norm_sq_fin2]
      fin_cases k <;> simp [p]
    nlinarith [norm_nonneg ((0 : EuclideanSpace ℝ (Fin 2)) - p k)]
  have hp_mem : ∀ i : Fin 3, p i ∈ Q := fun i ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hnorm : ‖p i - 0‖ = 1 := by
      rw [norm_sub_rev]
      exact hdist0 i
    rw [hnorm]
    norm_num
  have h0_voronoi : ∀ k : Fin 3, (0 : EuclideanSpace ℝ (Fin 2)) ∈ voronoiRegion Q p k :=
    fun k ↦ mem_voronoiRegion_iff.mpr ⟨Metric.mem_closedBall_self (by norm_num),
      fun j _ ↦ by rw [hdist0 k, hdist0 j]⟩
  have hN_iff : ∀ i j : Fin 3, j ∈ delaunayNeighbors Q p i ↔ j ≠ i := fun i j ↦
    ⟨fun h ↦ (mem_delaunayNeighbors_iff.mp h).1,
      fun h ↦ mem_delaunayNeighbors_iff.mpr ⟨h, 0, h0_voronoi i, h0_voronoi j⟩⟩
  have hN_erase : ∀ i : Fin 3, delaunayNeighbors Q p i = Finset.univ.erase i := fun i ↦ by
    ext j
    simp [hN_iff i j]
  have hN2_iff : ∀ i j : Fin 3, j ∈ delaunayTwoHopNeighbors Q p i ↔ j ≠ i := fun i j ↦ by
    refine ⟨fun h ↦ (mem_delaunayTwoHopNeighbors_iff.mp h).1, fun h ↦ ?_⟩
    rw [mem_delaunayTwoHopNeighbors_iff]
    refine ⟨h, ?_⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl h
    · exact ⟨2, by simp [hN_iff], by simp [hN_iff]⟩
    · exact ⟨1, by simp [hN_iff], by simp [hN_iff]⟩
    · exact ⟨2, by simp [hN_iff], by simp [hN_iff]⟩
    · exact absurd rfl h
    · exact ⟨0, by simp [hN_iff], by simp [hN_iff]⟩
    · exact ⟨1, by simp [hN_iff], by simp [hN_iff]⟩
    · exact ⟨0, by simp [hN_iff], by simp [hN_iff]⟩
    · exact absurd rfl h
  have hN2_erase : ∀ i : Fin 3, delaunayTwoHopNeighbors Q p i = Finset.univ.erase i := fun i ↦ by
    ext j
    simp [hN2_iff i j]
  have h10_inter : (1 : Fin 3) ∈ delaunayNeighbors Q p 0 ∩ delaunayTwoHopNeighbors Q p 0 :=
    Finset.mem_inter.mpr ⟨(hN_iff 0 1).mpr (by decide), (hN2_iff 0 1).mpr (by decide)⟩
  have hJp : IsDelaunaySparseJacobian Q p Jp := by
    rw [isDelaunaySparseJacobian_def]
    intro i j hij hj
    exact absurd ((hN_iff i j).mpr hij.symm) hj
  have hM_eq : (1 - Jp) = blockScalarMat32 (15 / 16) (-1 / 16) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j <;> by_cases hab : a = b <;>
      simp [Jp, blockScalarMat32, hij, hab] <;> norm_num
  have hM_unit : IsUnit (1 - Jp).det := by
    obtain ⟨hM_pd, _⟩ := posDef_and_lambdaMin_of_blockScalarMat32 (d := 15 / 16) (o := -1 / 16)
      (by norm_num) (by norm_num)
    rw [hM_eq]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hM_pd.isUnit
  have hblock_Jp : ∀ i j : Fin 3,
      blockMat Jp i j = (1 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun i j ↦ by
    ext a b
    by_cases hab : a = b <;> simp [Jp, hab]
  have h1sub : (1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 16 : ℝ) • 1 = (15 / 16 : ℝ) • 1 := by
    ext a b
    by_cases hab : a = b <;> simp [hab]; norm_num
  have hsmul_mul : ∀ x y : ℝ,
      (x • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (y • 1) = (x * y) • 1 := fun x y ↦ by
    rw [smul_mul_smul_comm, mul_one]
  have hcard_erase : ∀ i : Fin 3, (Finset.univ.erase i).card = 2 := fun i ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hcard_inter : ∀ i j : Fin 3, i ≠ j →
      (Finset.univ.erase i ∩ Finset.univ.erase j).card = 1 := by
    decide
  have hsum1 : ∀ s : Finset (Fin 3), s.card = 1 →
      ∑ _ ∈ s, ((1 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ * ((1 / 16 : ℝ) • 1) =
        (1 / 256 : ℝ) • 1 := fun s hs ↦ by
    rw [Finset.sum_const, hs, one_smul, Matrix.transpose_smul, Matrix.transpose_one, hsmul_mul]
    norm_num
  have hAc_f : freshMatrixAc Q p Jp = blockScalarMat32 (227 / 256) (-29 / 256) :=
    ext_blockMat fun i j ↦ by
      rw [blockMat_blockScalarMat32]
      by_cases hij : i = j
      · subst hij
        rw [blockMat_freshMatrixAc_diag, blockEntries_normalMatrix_diag hJp, hN_erase]
        simp only [hblock_Jp, h1sub, Matrix.transpose_smul, Matrix.transpose_one, hsmul_mul,
          ↓reduceIte]
        rw [Finset.sum_const, hcard_erase, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← add_smul]
        norm_num
      · have hj_sdiff : j ∉ delaunayNeighbors Q p i \ delaunayTwoHopNeighbors Q p i := by
          simp [hN_erase, hN2_erase]
        have hj_inter : j ∈ delaunayNeighbors Q p i ∩ delaunayTwoHopNeighbors Q p i := by
          simp [hN_erase, hN2_erase, Ne.symm hij]
        rw [blockMat_freshMatrixAc_of_ne Q p Jp hij]
        simp only [hj_sdiff, hj_inter, ↓reduceIte]
        rw [hN_erase, hN_erase]
        simp only [hblock_Jp, h1sub, Matrix.transpose_smul, Matrix.transpose_one, hsmul_mul,
          hij, ↓reduceIte]
        rw [Finset.sum_const, hcard_inter i j hij, one_smul, ← add_smul, ← neg_smul, ← add_smul]
        norm_num
  have hAc_d : delayedMatrixAc Q p Jp = 0 := ext_blockMat fun i j ↦ by
    rw [blockMat_delayedMatrixAc, hN2_erase, hN_erase, sdiff_self]
    simp
  have hAf_f : freshMatrixAf Q p Jp = blockScalarMat32 (227 / 256) (-30 / 256) :=
    ext_blockMat fun i j ↦ by
      rw [blockMat_blockScalarMat32]
      by_cases hij : i = j
      · subst hij
        rw [blockMat_freshMatrixAf_diag, blockEntries_normalMatrix_diag hJp, hN_erase]
        simp only [hblock_Jp, h1sub, Matrix.transpose_smul, Matrix.transpose_one, hsmul_mul,
          ↓reduceIte]
        rw [Finset.sum_const, hcard_erase, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← add_smul]
        norm_num
      · have hj_mem : j ∈ delaunayNeighbors Q p i := (hN_iff i j).mpr (Ne.symm hij)
        rw [blockMat_freshMatrixAf_of_ne Q p Jp hij]
        simp only [hj_mem, ↓reduceIte, hblock_Jp, h1sub, Matrix.transpose_smul,
          Matrix.transpose_one,
          hsmul_mul, hij]
        rw [← add_smul, ← neg_smul]
        norm_num
  have hAf_d : delayedMatrixAf Q p Jp = blockScalarMat32 0 (1 / 256) :=
    ext_blockMat fun i j ↦ by
      rw [blockMat_blockScalarMat32, blockMat_delayedMatrixAf]
      by_cases hij : i = j
      · subst hij
        have hi_not : i ∉ delaunayTwoHopNeighbors Q p i :=
          not_mem_delaunayTwoHopNeighbors_self Q p i
        simp only [hi_not, ↓reduceIte, zero_smul]
      · have hj2 : j ∈ delaunayTwoHopNeighbors Q p i := (hN2_iff i j).mpr (Ne.symm hij)
        simp only [hj2, hij, ↓reduceIte, hN_erase, hblock_Jp, hsum1 _ (hcard_inter i j hij)]
  have hAf_d_ne : delayedMatrixAf Q p Jp ≠ 0 := fun h0 ↦ by
    have h01 := congrArg (fun M : JointMatrix 2 3 ↦ M (0, 0) (1, 0)) h0
    rw [hAf_d] at h01
    simp [blockScalarMat32] at h01
  have hAc_ne_Af : freshMatrixAc Q p Jp ≠ freshMatrixAf Q p Jp := fun heq ↦ by
    have h01 := congrArg (fun M : JointMatrix 2 3 ↦ M (0, 0) (1, 0)) heq
    rw [hAc_f, hAf_f] at h01
    simp [blockScalarMat32] at h01
  have hAd_ne_Af : delayedMatrixAc Q p Jp ≠ delayedMatrixAf Q p Jp := fun heq ↦ by
    rw [hAc_d] at heq
    exact hAf_d_ne heq.symm
  obtain ⟨hAcf, hdom_c⟩ := posDef_and_dom_of_eq_blockScalar_zero (df := 227 / 256) (of_ :=
    -29 / 256)
    (by norm_num) (by norm_num) hAc_f hAc_d (isSymm_delayedMatrixAc Q p Jp)
  obtain ⟨hAff, hdom_f⟩ := posDef_and_dom_of_eq_blockScalar (df := 227 / 256) (of_ := -30 / 256)
    (od := 1 / 256) (by norm_num) (by norm_num) (by norm_num) hAf_f hAf_d
    (isSymm_delayedMatrixAf Q p Jp)
  exact ⟨hp_inj, hp_mem, h10_inter, hJp, hM_unit, hAc_ne_Af, hAd_ne_Af, hAf_d_ne,
    ⟨hAcf, hAff, hdom_c, hdom_f⟩,
    fun r ↦ ⟨twoMinusOneDelayedSeq_delaunay_tendsto hJp hM_unit hAcf hdom_c r,
      twoNeighborsDelayedSeq_delaunay_tendsto hJp hM_unit hAff hdom_f r⟩⟩

end Papers.arxiv_2512_02163
