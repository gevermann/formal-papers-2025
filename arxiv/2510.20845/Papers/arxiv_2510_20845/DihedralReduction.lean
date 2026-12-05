module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Arnold Bruna, "Schur-Convex
   Curvature on Dihedral Exponential Families and the Golden-Ratio Stationary Point",
   arXiv:2510.20845 (v1), https://arxiv.org/abs/2510.20845. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2510_20845.SchurCurvature

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dihedral Decoupling, Projector Bridge, `D_12` Lock-In, and Circulant Embedding

Formalizes: (1) `D_N`-equivariant decoupling on `O = span {1}` and `B = 1⊥` plus the `P_B`
projector trace and vanishing equivalences (Section 2, Lemma 4.4); (2) `D_12` lock-in at
`(N, m_ρ^2) = (12, 2)` (Section 5, Appendices A–C, G); (3) dense-subset strong convergence
`tendsto_of_bdd_of_dense` over `[NontriviallyNormedField 𝕜]` (Appendix D.2); and (4) circulant
Fourier-multiplier embedding `U_N`, lifted operators `T_N = U_N L_N U_N†`, density in
`L^2_0(S^1)`, strong convergence `T_N → T`, and rational closure `I_m(q_⋆) = α I_1(q_⋆) + β`
(Appendices D.1 & D.2).
-/

public section

namespace Papers.arxiv_2510_20845

open Matrix Filter
open scoped BigOperators InnerProductSpace Topology ZMod

/-! ### 1. Dihedral Invariant-Subspace Decoupling and `bandProjector` Bridge (Section 2) -/

/-- Every element of `DihedralGroup N` fixes constant vectors on `ZMod N`. -/
@[simp]
theorem dihedralVecAction_const (N : ℕ) (g : DihedralGroup N) (c : ℝ) :
    dihedralVecAction N g (fun _ ↦ c) = fun _ ↦ c := by cases g <;> rfl

/-- Any `D_N`-equivariant matrix maps the constant vector `1` to a scalar multiple of `1`. -/
theorem isDihedralEquivariantMatrix_mulVec_const
    {N : ℕ} [NeZero N] {M : Matrix (ZMod N) (ZMod N) ℝ} (hM : IsDihedralEquivariantMatrix N M) :
    ∃ c : ℝ, M *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ c := by
  refine ⟨(M *ᵥ (fun _ ↦ (1 : ℝ))) 0, funext fun k ↦ ?_⟩
  have hrot := congr_fun (hM (DihedralGroup.r k) (fun _ ↦ (1 : ℝ))) 0
  rw [dihedralVecAction_const] at hrot
  change (M *ᵥ (fun _ ↦ (1 : ℝ))) 0 = (M *ᵥ (fun _ ↦ (1 : ℝ))) (0 + k) at hrot
  simpa using hrot.symm

/-- Any symmetric `D_N`-equivariant matrix preserves `B = {v | ∑ k, v k = 0}`. -/
theorem isDihedralEquivariantMatrix_preserves_zeroSum
    {N : ℕ} [NeZero N] {M : Matrix (ZMod N) (ZMod N) ℝ}
    (hM : IsDihedralEquivariantMatrix N M) (hMsym : M.IsSymm)
    {v : ZMod N → ℝ} (hv : ∑ k : ZMod N, v k = 0) :
    ∑ k : ZMod N, (M *ᵥ v) k = 0 := by
  obtain ⟨c, hc⟩ := isDihedralEquivariantMatrix_mulVec_const hM
  have hdot : (fun _ : ZMod N ↦ (1 : ℝ)) ⬝ᵥ (M *ᵥ v) = (M *ᵥ (fun _ ↦ (1 : ℝ))) ⬝ᵥ v := by
    calc (fun _ : ZMod N ↦ (1 : ℝ)) ⬝ᵥ (M *ᵥ v)
        = (Mᵀ *ᵥ (fun _ : ZMod N ↦ (1 : ℝ))) ⬝ᵥ v := by
            simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum,
              Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (M *ᵥ (fun _ : ZMod N ↦ (1 : ℝ))) ⬝ᵥ v := by rw [hMsym.eq]
  have hsum_eq : ∑ k : ZMod N, (M *ᵥ v) k = (fun _ : ZMod N ↦ (1 : ℝ)) ⬝ᵥ (M *ᵥ v) := by
    simp [dotProduct]
  rw [hsum_eq, hdot, hc]; simp only [dotProduct, ← Finset.mul_sum, hv, mul_zero]

/-- Off-diagonal inner product `⟨c · 1, M v⟩ = 0` for symmetric `D_N`-equivariant `M`, `v ∈ B`. -/
theorem isDihedralEquivariantMatrix_orth_dotProduct
    {N : ℕ} [NeZero N] {M : Matrix (ZMod N) (ZMod N) ℝ}
    (hM : IsDihedralEquivariantMatrix N M) (hMsym : M.IsSymm)
    {v : ZMod N → ℝ} (hv : ∑ k : ZMod N, v k = 0) (c : ℝ) :
    (fun _ : ZMod N ↦ c) ⬝ᵥ (M *ᵥ v) = 0 := by
  simp only [dotProduct, ← Finset.mul_sum,
    isDihedralEquivariantMatrix_preserves_zeroSum hM hMsym hv, mul_zero]

/-- Symmetry of the band orthogonal projector `P_B = I - (1 / N) 1 1ᵀ`. -/
theorem bandProjector_isSymm (N : ℕ) : (bandProjector N).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, bandProjector_apply, Matrix.one_apply, eq_comm]

private lemma bandProjector_mulVec_apply (N : ℕ) [NeZero N] (v : ZMod N → ℝ) (i : ZMod N) :
    (bandProjector N *ᵥ v) i = v i - (∑ j : ZMod N, v j) / (N : ℝ) := by
  simp only [Matrix.mulVec, dotProduct, bandProjector_apply, Matrix.one_apply, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, ← Finset.mul_sum]; ring

/-- `Matrix.toEuclideanLin (bandProjector N)` maps every vector into `bandSubspace N`. -/
theorem toEuclideanLin_bandProjector_mem_bandSubspace
    (N : ℕ) [NeZero N] (v : EuclideanSpace ℝ (ZMod N)) :
    Matrix.toEuclideanLin (bandProjector N) v ∈ bandSubspace N := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [mem_bandSubspace_iff_sum_zero]
  have hsum : ∑ i : ZMod N, (bandProjector N *ᵥ v.ofLp) i =
      ∑ i : ZMod N, (v.ofLp i - (∑ j : ZMod N, v.ofLp j) / (N : ℝ)) :=
    Finset.sum_congr rfl fun i _ ↦ bandProjector_mulVec_apply N v.ofLp i
  change ∑ i : ZMod N, (bandProjector N *ᵥ v.ofLp) i = 0
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp [hN]; ring

/-- A vector `v` lies in `bandSubspace N` iff `bandProjector N *ᵥ v.ofLp = v.ofLp`. -/
theorem mem_bandSubspace_iff_bandProjector_mulVec
    {N : ℕ} [NeZero N] (v : EuclideanSpace ℝ (ZMod N)) :
    v ∈ bandSubspace N ↔ bandProjector N *ᵥ v.ofLp = v.ofLp := by
  constructor
  · intro hv; rw [mem_bandSubspace_iff_sum_zero] at hv; ext i
    have hv' : ∑ j : ZMod N, v.ofLp j = 0 := hv
    rw [bandProjector_mulVec_apply, hv', zero_div, sub_zero]
  · intro hv; have hmem := toEuclideanLin_bandProjector_mem_bandSubspace N v
    have heq : Matrix.toEuclideanLin (bandProjector N) v = v := by ext i; exact congr_fun hv i
    rwa [heq] at hmem

/-- A vector `v` lies in `bandSubspace N` iff `Matrix.toEuclideanLin (bandProjector N) v = v`. -/
theorem mem_bandSubspace_iff_toEuclideanLin_bandProjector
    {N : ℕ} [NeZero N] (v : EuclideanSpace ℝ (ZMod N)) :
    v ∈ bandSubspace N ↔ Matrix.toEuclideanLin (bandProjector N) v = v := by
  rw [mem_bandSubspace_iff_bandProjector_mulVec]
  exact ⟨fun h ↦ by ext i; exact congr_fun h i,
    fun h ↦ funext fun i ↦ congr_fun (congrArg WithLp.ofLp h) i⟩

/-- Idempotence `P_B * P_B = P_B` for `1 ≤ N`. -/
theorem bandProjector_mul_bandProjector (N : ℕ) [NeZero N] :
    bandProjector N * bandProjector N = bandProjector N := by
  ext i j; let ej : EuclideanSpace ℝ (ZMod N) := EuclideanSpace.single j (1 : ℝ)
  have hfix := (mem_bandSubspace_iff_bandProjector_mulVec _).mp
    (toEuclideanLin_bandProjector_mem_bandSubspace N ej)
  have hcol : ((bandProjector N * bandProjector N) *ᵥ ej.ofLp) i =
      (bandProjector N *ᵥ ej.ofLp) i := by rw [← Matrix.mulVec_mulVec]; exact congr_fun hfix i
  simpa [ej, EuclideanSpace.single, Matrix.mulVec, dotProduct] using hcol

private lemma inner_toEuclideanLin_real {N : ℕ} [NeZero N]
    (A : Matrix (ZMod N) (ZMod N) ℝ) (u v : EuclideanSpace ℝ (ZMod N)) :
    ⟪u, Matrix.toEuclideanLin A v⟫_ℝ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl

private lemma toEuclideanLin_bandProjector_single_expand (N : ℕ) [NeZero N] (x : ZMod N) :
    let b := stdOrthonormalBasis ℝ (bandSubspace N)
    Matrix.toEuclideanLin (bandProjector N) (EuclideanSpace.single x (1 : ℝ)) =
      ∑ i, (b i : EuclideanSpace ℝ (ZMod N)) x • (b i : EuclideanSpace ℝ (ZMod N)) := by
  intro b
  let px : bandSubspace N := ⟨Matrix.toEuclideanLin (bandProjector N) (EuclideanSpace.single x 1),
    toEuclideanLin_bandProjector_mem_bandSubspace N _⟩
  have hrepr : Matrix.toEuclideanLin (bandProjector N) (EuclideanSpace.single x (1 : ℝ)) =
      ∑ i, ⟪b i, px⟫_ℝ • (b i : EuclideanSpace ℝ (ZMod N)) := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using
      (congrArg Subtype.val (b.sum_repr' px)).symm
  rw [hrepr]; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
  have hbi := (mem_bandSubspace_iff_bandProjector_mulVec _).mp (b i).2
  rw [Submodule.coe_inner, inner_toEuclideanLin_real, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, (bandProjector_isSymm N).eq, hbi]
  simp [EuclideanSpace.single, dotProduct]

private lemma bandProjector_mul_entry_eq_sum
    (N : ℕ) [NeZero N] (H : Matrix (ZMod N) (ZMod N) ℝ) (a c : ZMod N) :
    (bandProjector N * H * bandProjector N) a c =
      ∑ i, ∑ j, ((stdOrthonormalBasis ℝ (bandSubspace N) i : EuclideanSpace ℝ (ZMod N)) a *
        (stdOrthonormalBasis ℝ (bandSubspace N) j : EuclideanSpace ℝ (ZMod N)) c) *
        dihedralBlockBB N H i j := by
  have h12 : (bandProjector N * H * bandProjector N) a c =
      ⟪Matrix.toEuclideanLin (bandProjector N) (EuclideanSpace.single a 1), Matrix.toEuclideanLin H
        (Matrix.toEuclideanLin (bandProjector N) (EuclideanSpace.single c 1))⟫_ℝ := by
    have hmul : (bandProjector N * H * bandProjector N) *ᵥ (EuclideanSpace.single c (1 : ℝ)).ofLp =
        bandProjector N *ᵥ (H *ᵥ (bandProjector N *ᵥ (EuclideanSpace.single c (1 : ℝ)).ofLp)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hlhs : (bandProjector N * H * bandProjector N) a c = (EuclideanSpace.single a (1 : ℝ)).ofLp
        ⬝ᵥ ((bandProjector N * H * bandProjector N) *ᵥ (EuclideanSpace.single c (1 : ℝ)).ofLp) := by
      simp [EuclideanSpace.single, dotProduct, Matrix.mulVec]
    rw [hlhs, hmul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (bandProjector_isSymm N).eq]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
  rw [h12, toEuclideanLin_bandProjector_single_expand N a,
    toEuclideanLin_bandProjector_single_expand N c, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, map_smul, inner_smul_right, RCLike.conj_to_real]
  simp only [dihedralBlockBB_apply]; ring

/-- Exact trace bridge `(dihedralBlockBB N H).trace = (P_B H P_B).trace` (Section 2, Lem. 4.4).
-/
theorem trace_dihedralBlockBB_eq_trace_bandProjector_mul
    (N : ℕ) [NeZero N] (H : Matrix (ZMod N) (ZMod N) ℝ) :
    (dihedralBlockBB N H).trace = (bandProjector N * H * bandProjector N).trace := by
  simp only [Matrix.trace, Matrix.diag, bandProjector_mul_entry_eq_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
  have horth : ∀ j, (∑ x : ZMod N,
      ((stdOrthonormalBasis ℝ (bandSubspace N) i : EuclideanSpace ℝ (ZMod N)) x *
        (stdOrthonormalBasis ℝ (bandSubspace N) j : EuclideanSpace ℝ (ZMod N)) x) *
        dihedralBlockBB N H i j) = if i = j then dihedralBlockBB N H i j else 0 := fun j ↦ by
    rw [← Finset.sum_mul]
    have hin : ⟪(stdOrthonormalBasis ℝ (bandSubspace N) i : EuclideanSpace ℝ (ZMod N)),
        (stdOrthonormalBasis ℝ (bandSubspace N) j : EuclideanSpace ℝ (ZMod N))⟫_ℝ =
        if i = j then 1 else 0 := by
      simpa [Submodule.coe_inner] using
        orthonormal_iff_ite.mp (stdOrthonormalBasis ℝ (bandSubspace N)).orthonormal i j
    have hdot : (∑ x : ZMod N, (stdOrthonormalBasis ℝ (bandSubspace N) i :
        EuclideanSpace ℝ (ZMod N)) x * (stdOrthonormalBasis ℝ (bandSubspace N) j :
        EuclideanSpace ℝ (ZMod N)) x) = if i = j then 1 else 0 := by
      rw [← hin, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
    rw [hdot]; split_ifs <;> simp
  simp_rw [horth]; simp

/-- Exact vanishing bridge linking `dihedralBlockBB N M = 0` to `P_B M P_B = 0` (`main.tex:313`).
-/
theorem dihedralBlockBB_eq_zero_iff_bandProjector_mul
    (N : ℕ) [NeZero N] (M : Matrix (ZMod N) (ZMod N) ℝ) :
    dihedralBlockBB N M = 0 ↔ bandProjector N * M * bandProjector N = 0 := by
  constructor
  · intro hBB; ext a c; rw [bandProjector_mul_entry_eq_sum, hBB]; simp
  · intro hPMP; let b := stdOrthonormalBasis ℝ (bandSubspace N); ext i j
    have h0 : ⟪(b i : EuclideanSpace ℝ (ZMod N)), Matrix.toEuclideanLin
        (bandProjector N * M * bandProjector N) (b j : EuclideanSpace ℝ (ZMod N))⟫_ℝ = 0 := by
      rw [hPMP]; simp
    have hmul : (bandProjector N * M * bandProjector N) *ᵥ (b j : EuclideanSpace ℝ (ZMod N)).ofLp =
        bandProjector N *ᵥ (M *ᵥ (bandProjector N *ᵥ (b j : EuclideanSpace ℝ (ZMod N)).ofLp)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [inner_toEuclideanLin_real, hmul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (bandProjector_isSymm N).eq, (mem_bandSubspace_iff_bandProjector_mulVec _).mp (b i).2,
      (mem_bandSubspace_iff_bandProjector_mulVec _).mp (b j).2] at h0
    simpa [inner_toEuclideanLin_real, dihedralBlockBB_apply] using h0

/-- Non-vanishing equivalence `dihedralBlockBB N M ≠ 0 ↔ P_B M P_B ≠ 0` (`main.tex:313`). -/
theorem dihedralBlockBB_ne_zero_iff_bandProjector_mul
    (N : ℕ) [NeZero N] (M : Matrix (ZMod N) (ZMod N) ℝ) :
    dihedralBlockBB N M ≠ 0 ↔ bandProjector N * M * bandProjector N ≠ 0 :=
  not_congr (dihedralBlockBB_eq_zero_iff_bandProjector_mul N M)

/-- **Lemma 4.4 (`main.tex:313` phrasing)**: strict convexity of `dihedralSchurCurvature` under
`P_B C_{s₀} P_B ≠ 0` for some nonzero frequency `s₀ ∈ S`. -/
theorem dihedralSchurCurvature_strictConvexOn_of_bandProjector
    (N : ℕ) [NeZero N] (hN : 2 ≤ N)
    (C₀ : Matrix (ZMod N) (ZMod N) ℝ) (S : Finset ℤ) (C : ℤ → Matrix (ZMod N) (ZMod N) ℝ)
    (hC₀ : C₀.PosSemidef ∧ IsDihedralEquivariantMatrix N C₀)
    (hC : ∀ s ∈ S, (C s).PosSemidef ∧ IsDihedralEquivariantMatrix N (C s))
    (hOO : ∀ θ, (dihedralBlockOO N (psdExpSum C₀ S C θ)).PosDef)
    (hs₀ : ∃ s₀ ∈ S, s₀ ≠ 0 ∧ bandProjector N * C s₀ * bandProjector N ≠ 0) :
    StrictConvexOn ℝ Set.univ (fun θ ↦ dihedralSchurCurvature N (psdExpSum C₀ S C θ)) := by
  rcases hs₀ with ⟨s₀, hs₀_mem, hs₀_ne, hPB⟩
  exact dihedralSchurCurvature_strictConvexOn N hN C₀ S C hC₀ hC hOO
    ⟨s₀, hs₀_mem, hs₀_ne, (dihedralBlockBB_ne_zero_iff_bandProjector_mul N (C s₀)).mpr hPB⟩

/-! ### 2. `D_12` Lock-In Specialization (Section 5, Appendices A–C, F) -/

/-- **Proposition 5.1 (`N = 12, m_ρ^2 = 2`)**: `θ_⋆ = ln(φ^(-2))` is a stationary point of
`F_red` whenever `B Λ(12) + (2A - 2B - 4) I_1(q_⋆) = 0`. -/
theorem reducedFunctional_twelve_stationary_at_thetaStar {A B : ℝ}
    (hAB : B * threeCycleLambda 12 + (2 * A - 2 * B - 4) * foldedMoment 12 1 goldenLockIn = 0) :
    deriv (reducedFunctional 12 2 (fun t ↦ quadraticFoldedLaw 12 A B (Real.exp t))) thetaStar =
      0 := by
  have hAB' : B * threeCycleLambda 12 +
      (2 * A - 2 * B - 8 / (2 : ℝ)) * foldedMoment 12 1 goldenLockIn = 0 := by
    norm_num at hAB ⊢; exact hAB
  exact reducedFunctional_stationary_at_thetaStar (N := 12) (mRhoSq := 2) (by decide)
    (by norm_num) hAB'

/-- **Theorem 5.2 (`N = 12, m_ρ^2 = 2`)**: uniqueness of `θ_⋆` on `(thetaMin, thetaMax)` when
`F'_red` is strictly increasing there. -/
theorem reducedFunctional_twelve_unique_on_Ioo {A B thetaMin thetaMax : ℝ}
    (hAB : B * threeCycleLambda 12 + (2 * A - 2 * B - 4) * foldedMoment 12 1 goldenLockIn = 0)
    (hstar : thetaStar ∈ Set.Ioo thetaMin thetaMax)
    (hmono : StrictMonoOn
      (deriv (reducedFunctional 12 2 (fun t ↦ quadraticFoldedLaw 12 A B (Real.exp t))))
      (Set.Ioo thetaMin thetaMax))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo thetaMin thetaMax)
    (hz : deriv (reducedFunctional 12 2 (fun t ↦ quadraticFoldedLaw 12 A B (Real.exp t))) θ = 0) :
    θ = thetaStar :=
  reducedFunctional_stationary_unique (N := 12) (mRhoSq := 2) (by decide) (by norm_num) _
    hmono hθ hstar hz (reducedFunctional_twelve_stationary_at_thetaStar hAB)

/-! ### 3. Dense-Subset Strong Operator Convergence Criterion (Appendix D.2) -/

/-- **Appendix D.2 (Strong convergence criterion)**: uniform boundedness `‖T_n‖ ≤ M` plus
pointwise convergence on a dense subset `D ⊆ E` implies strong convergence `T_n x → L x`. -/
theorem tendsto_of_bdd_of_dense {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : ℕ → E →L[𝕜] F) (L : E →L[𝕜] F) {M : ℝ} (_hM : 0 ≤ M) (hbdd : ∀ n, ‖T n‖ ≤ M)
    {D : Set E} (hdense : Dense D)
    (hpt : ∀ y ∈ D, Tendsto (fun n ↦ T n y) atTop (nhds (L y))) (x : E) :
    Tendsto (fun n ↦ T n x) atTop (nhds (L x)) := by
  rw [Metric.tendsto_atTop]; intro ε hε; set C : ℝ := M + ‖L‖ + 1
  have hC : 0 < C := by have hL : 0 ≤ ‖L‖ := norm_nonneg L; linarith
  obtain ⟨y, hyD, hyx⟩ := Metric.mem_closure_iff.mp (hdense x) (ε / (2 * C)) (by positivity)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hpt y hyD) (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have h1 : dist (T n x) (T n y) ≤ M * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact (T n).le_of_opNorm_le (hbdd n) (x - y)
  have h2 : dist (T n y) (L y) < ε / 2 := hN₀ n hn
  have h3 : dist (L y) (L x) ≤ ‖L‖ * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_sub_rev x y]
    exact L.le_of_opNorm_le le_rfl (y - x)
  have htri : dist (T n x) (L x) ≤ dist (T n x) (T n y) + dist (T n y) (L y) + dist (L y) (L x) :=
    by linarith [dist_triangle (T n x) (T n y) (L x), dist_triangle (T n y) (L y) (L x)]
  have hbound : (M + ‖L‖) * dist x y < ε / 2 := by
    have hlt : (M + ‖L‖) * dist x y < C * (ε / (2 * C)) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by simp [C]) dist_nonneg)
        (mul_lt_mul_of_pos_left hyx hC)
    have hsimp : C * (ε / (2 * C)) = ε / 2 := by field_simp [hC.ne']
    linarith
  linarith

/-! ### 4. Circulant Fourier-Multiplier Embedding and Convergence (Appendices D.1 & D.2) -/

section CirculantEmbedding

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The Hilbert space `L^2(S^1)` with normalized Haar measure on `AddCircle (2 * π)`. -/
abbrev L2Circle : Type :=
  MeasureTheory.Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)

private noncomputable abbrev eMode (k : ℤ) : L2Circle :=
  @fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 inferInstance k

/-- The mean-zero Hilbert subspace `L^2_0(S^1) = (span {e_0})ᗮ ⊆ L^2(S^1)`. -/
noncomputable def L2ZeroCircle : Submodule ℂ L2Circle :=
  (Submodule.span ℂ { @fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 inferInstance 0 })ᗮ

theorem L2ZeroCircle_def : L2ZeroCircle = (Submodule.span ℂ
    { @fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 inferInstance 0 })ᗮ := by rfl

private lemma fourierCoeff_eq_inner_eMode (f : L2Circle) (k : ℤ) :
    fourierCoeff f k = ⟪eMode k, f⟫_ℂ := by
  have h1 := @fourierBasis_repr (2 * Real.pi) ⟨Real.two_pi_pos⟩ f k
  have h2 := (@fourierBasis (2 * Real.pi) ⟨Real.two_pi_pos⟩).repr_apply_apply f k
  rw [coe_fourierBasis] at h2; exact h1.symm.trans h2

private lemma inner_eMode_eq_ite (m k : ℤ) : ⟪eMode m, eMode k⟫_ℂ = if m = k then 1 else 0 :=
  orthonormal_iff_ite.mp (@orthonormal_fourier (2 * Real.pi) ⟨Real.two_pi_pos⟩) m k

/-- Membership in `L2ZeroCircle` is equivalent to vanishing `0`-th Fourier coefficient. -/
theorem mem_L2ZeroCircle_iff (f : L2Circle) : f ∈ L2ZeroCircle ↔ fourierCoeff f 0 = 0 := by
  rw [L2ZeroCircle_def, Submodule.mem_orthogonal_singleton_iff_inner_right,
    fourierCoeff_eq_inner_eMode]

/-- Every nonzero Fourier mode `fourierLp 2 k` (`k ≠ 0`) lies in `L2ZeroCircle`. -/
theorem fourierLp_mem_L2ZeroCircle {k : ℤ} (hk : k ≠ 0) :
    @fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 inferInstance k ∈ L2ZeroCircle := by
  rw [L2ZeroCircle_def, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_eMode_eq_ite]
  simp [hk.symm]

/-- Band-limited nonzero integer frequencies `0 < |k| ≤ N / 2 - 1`. -/
def trigBandFreqs (N : ℕ) : Finset ℤ :=
  (Finset.Icc (-((N : ℤ) / 2 - 1)) ((N : ℤ) / 2 - 1)).erase 0

theorem trigBandFreqs_def (N : ℕ) :
    trigBandFreqs N = (Finset.Icc (-((N : ℤ) / 2 - 1)) ((N : ℤ) / 2 - 1)).erase 0 := by rfl

@[simp]
theorem mem_trigBandFreqs_iff (N : ℕ) (k : ℤ) :
    k ∈ trigBandFreqs N ↔ k ≠ 0 ∧ -((N : ℤ) / 2 - 1) ≤ k ∧ k ≤ (N : ℤ) / 2 - 1 := by
  simp only [trigBandFreqs_def, Finset.mem_erase, Finset.mem_Icc, ne_eq]

/-- For `N ≥ 2 * |k| + 2` and `k ≠ 0`, `k` lies in `trigBandFreqs N`. -/
theorem mem_trigBandFreqs_of_le {N : ℕ} {k : ℤ} (hk : k ≠ 0) (hN : 2 * k.natAbs + 2 ≤ N) :
    k ∈ trigBandFreqs N := by rw [mem_trigBandFreqs_iff]; refine ⟨hk, ?_, ?_⟩ <;> omega

/-- The projection `ℤ → ZMod N` is injective on `trigBandFreqs N`. -/
theorem trigBandFreqs_injOn (N : ℕ) : Set.InjOn (fun k : ℤ ↦ (k : ZMod N)) (trigBandFreqs N) := by
  intro k₁ hk₁ k₂ hk₂ heq
  rcases (mem_trigBandFreqs_iff N k₁).mp (Finset.mem_coe.mp hk₁) with ⟨_, h1l, h1u⟩
  rcases (mem_trigBandFreqs_iff N k₂).mp (Finset.mem_coe.mp hk₂) with ⟨_, h2l, h2u⟩
  have hlt : -(N : ℤ) < k₂ - k₁ ∧ k₂ - k₁ < (N : ℤ) := by omega
  rcases (ZMod.intCast_eq_intCast_iff_dvd_sub k₁ k₂ N).mp heq with ⟨q, hq⟩
  have hq0 : q = 0 := by
    rcases lt_trichotomy q 0 with hqn | rfl | hqp
    · exfalso; nlinarith
    · rfl
    · exfalso; nlinarith
  rw [hq0, mul_zero] at hq; omega

/-- Finite-dimensional band subspace `E_N = span {fourierLp 2 k | k ∈ trigBandFreqs N}`. -/
noncomputable def bandTrigSubspace (N : ℕ) : Submodule ℂ L2Circle :=
  Submodule.span ℂ ((fun k : ℤ ↦ eMode k) '' (trigBandFreqs N : Set ℤ))

theorem bandTrigSubspace_def (N : ℕ) : bandTrigSubspace N = Submodule.span ℂ
    ((fun k : ℤ ↦ @fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 inferInstance k) ''
      (trigBandFreqs N : Set ℤ)) := by rfl

theorem fourierLp_mem_bandTrigSubspace {N : ℕ} {k : ℤ} (hk : k ∈ trigBandFreqs N) :
    @fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 inferInstance k ∈ bandTrigSubspace N :=
  Submodule.subset_span ⟨k, hk, rfl⟩

/-- Every nonzero mode `fourierLp 2 k` lies in `bandTrigSubspace N` once `N ≥ 2 * |k| + 2`. -/
theorem fourierLp_mem_bandTrigSubspace_of_le {N : ℕ} {k : ℤ} (hk : k ≠ 0)
    (hN : 2 * k.natAbs + 2 ≤ N) :
    @fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 inferInstance k ∈ bandTrigSubspace N :=
  fourierLp_mem_bandTrigSubspace (mem_trigBandFreqs_of_le hk hN)

/-- `bandTrigSubspace N` is contained in `L2ZeroCircle`. -/
theorem bandTrigSubspace_le_L2ZeroCircle (N : ℕ) : bandTrigSubspace N ≤ L2ZeroCircle := by
  rw [bandTrigSubspace_def, Submodule.span_le]
  rintro _ ⟨k, hk, rfl⟩; exact fourierLp_mem_L2ZeroCircle ((mem_trigBandFreqs_iff N k).mp hk).1

/-- Circulant linear operator `L_N` on `EuclideanSpace ℂ (ZMod N)` induced by `a : ZMod N → ℂ`. -/
noncomputable def circulantCLM (N : ℕ) [NeZero N] (a : ZMod N → ℂ) :
    EuclideanSpace ℂ (ZMod N) →L[ℂ] EuclideanSpace ℂ (ZMod N) :=
  (Matrix.toEuclideanLin (Matrix.circulant a)).toContinuousLinearMap

theorem circulantCLM_def (N : ℕ) [NeZero N] (a : ZMod N → ℂ) :
    circulantCLM N a = (Matrix.toEuclideanLin (Matrix.circulant a)).toContinuousLinearMap := by rfl

@[simp]
theorem circulantCLM_apply (N : ℕ) [NeZero N] (a : ZMod N → ℂ) (v : EuclideanSpace ℂ (ZMod N)) :
    circulantCLM N a v = WithLp.toLp 2 (Matrix.circulant a *ᵥ WithLp.ofLp v) := by rfl

/-- `ZMod.unitaryDFT N` diagonalizes `circulantCLM N a` with multiplier `𝓕 a`. -/
theorem unitaryDFT_circulantCLM (N : ℕ) [NeZero N] (a : ZMod N → ℂ)
    (v : EuclideanSpace ℂ (ZMod N)) (k : ZMod N) :
    ZMod.unitaryDFT N (circulantCLM N a v) k = 𝓕 a k * ZMod.unitaryDFT N v k := by
  have hconv : Matrix.circulant a *ᵥ WithLp.ofLp v = ZMod.cyclicConv a (WithLp.ofLp v) := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply, ZMod.cyclicConv_apply]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans
      (Equiv.sum_comp (Equiv.subLeft i) (fun t ↦ a t * WithLp.ofLp v (i - t)))
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
  rw [ZMod.unitaryDFT_apply, circulantCLM_apply, WithLp.ofLp_toLp, hconv, ZMod.dft_cyclicConv_apply,
    ZMod.unitaryDFT_apply]; ring

/-- Unitary circulant embedding `U_N : EuclideanSpace ℂ (ZMod N) →L[ℂ] L2Circle`. -/
noncomputable def circulantLiftEmbedding (N : ℕ) [NeZero N] :
    EuclideanSpace ℂ (ZMod N) →L[ℂ] L2Circle :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ∑ k ∈ trigBandFreqs N, ZMod.unitaryDFT N v (k : ZMod N) • eMode k
      map_add' := fun u v ↦ by simp only [map_add, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [smul_smul] }

theorem circulantLiftEmbedding_def (N : ℕ) [NeZero N] (v : EuclideanSpace ℂ (ZMod N)) :
    circulantLiftEmbedding N v = ∑ k ∈ trigBandFreqs N, ZMod.unitaryDFT N v (k : ZMod N) •
      @fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 inferInstance k := by rfl

@[simp]
theorem circulantLiftEmbedding_apply (N : ℕ) [NeZero N] (v : EuclideanSpace ℂ (ZMod N)) :
    circulantLiftEmbedding N v = ∑ k ∈ trigBandFreqs N, ZMod.unitaryDFT N v (k : ZMod N) •
      @fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 inferInstance k := by rfl

theorem circulantLiftEmbedding_mem_bandTrigSubspace (N : ℕ) [NeZero N]
    (v : EuclideanSpace ℂ (ZMod N)) : circulantLiftEmbedding N v ∈ bandTrigSubspace N := by
  rw [circulantLiftEmbedding_apply]
  exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ (fourierLp_mem_bandTrigSubspace hk)

/-- Explicit formula for the Hilbert-space adjoint `(circulantLiftEmbedding N).adjoint`. -/
theorem circulantLiftEmbedding_adjoint_apply (N : ℕ) [NeZero N] (f : L2Circle) :
    (circulantLiftEmbedding N).adjoint f = (ZMod.unitaryDFT N).symm
      (∑ k ∈ trigBandFreqs N, fourierCoeff f k • EuclideanSpace.single (k : ZMod N) (1 : ℂ)) := by
  refine ext_inner_left ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, circulantLiftEmbedding_apply, sum_inner]
  have hL : ∑ k ∈ trigBandFreqs N, ⟪ZMod.unitaryDFT N v (k : ZMod N) • eMode k, f⟫_ℂ =
      ∑ k ∈ trigBandFreqs N, (starRingEnd ℂ) (ZMod.unitaryDFT N v (k : ZMod N)) *
        fourierCoeff f k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_left, fourierCoeff_eq_inner_eMode]
  have hR : ⟪v, (ZMod.unitaryDFT N).symm (∑ k ∈ trigBandFreqs N,
        fourierCoeff f k • EuclideanSpace.single (k : ZMod N) (1 : ℂ))⟫_ℂ =
      ∑ k ∈ trigBandFreqs N, (starRingEnd ℂ) (ZMod.unitaryDFT N v (k : ZMod N)) *
        fourierCoeff f k := by
    conv_lhs => rw [← (ZMod.unitaryDFT N).symm_apply_apply v]
    rw [LinearIsometryEquiv.inner_map_map, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, EuclideanSpace.inner_single_right]; simp only [one_mul, mul_comm]
  exact hL.trans hR.symm

/-- Active DFT subspace of `EuclideanSpace ℂ (ZMod N)` supported on `trigBandFreqs N`. -/
noncomputable def activeDFTSubspace (N : ℕ) [NeZero N] : Submodule ℂ (EuclideanSpace ℂ (ZMod N)) :=
  (Submodule.span ℂ
    ((fun k : ℤ ↦ EuclideanSpace.single (k : ZMod N) (1 : ℂ)) '' (trigBandFreqs N : Set ℤ))).map
      (ZMod.unitaryDFT N).symm.toLinearMap

theorem activeDFTSubspace_def (N : ℕ) [NeZero N] :
    activeDFTSubspace N = (Submodule.span ℂ ((fun k : ℤ ↦ EuclideanSpace.single (k : ZMod N)
      (1 : ℂ)) '' (trigBandFreqs N : Set ℤ))).map (ZMod.unitaryDFT N).symm.toLinearMap := by rfl

private lemma norm_sq_sum_eMode (s : Finset ℤ) (c : ℤ → ℂ) :
    ‖∑ k ∈ s, c k • eMode k‖ ^ 2 = ∑ k ∈ s, ‖c k‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
  have hterm : ∀ k ∈ s, ⟪c k • eMode k, ∑ m ∈ s, c m • eMode m⟫_ℂ = ((‖c k‖ ^ 2 : ℝ) : ℂ) :=
    fun k hk ↦ by
      rw [inner_sum]
      have hinner : ∀ m ∈ s, ⟪c k • eMode k, c m • eMode m⟫_ℂ =
          if m = k then ((‖c k‖ ^ 2 : ℝ) : ℂ) else 0 := fun m _ ↦ by
        rw [inner_smul_left, inner_smul_right, inner_eMode_eq_ite]
        by_cases hmk : m = k
        · subst hmk; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
          exact (Complex.conj_mul' (c m)).trans (by push_cast; rfl)
        · simp [Ne.symm hmk, hmk]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hk h]
  rw [Finset.sum_congr rfl hterm, RCLike.re_to_complex, Complex.re_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Complex.ofReal_re _

/-- `circulantLiftEmbedding N` restricts to a linear isometry on `activeDFTSubspace N`. -/
theorem norm_circulantLiftEmbedding_eq_of_mem (N : ℕ) [NeZero N]
    {v : EuclideanSpace ℂ (ZMod N)} (hv : v ∈ activeDFTSubspace N) :
    ‖circulantLiftEmbedding N v‖ = ‖v‖ := by
  rw [activeDFTSubspace_def, Submodule.mem_map] at hv; rcases hv with ⟨w, hw, rfl⟩
  have hsupp : ∀ j : ZMod N, j ∉ (fun k : ℤ ↦ (k : ZMod N)) '' (trigBandFreqs N : Set ℤ) →
      w j = 0 := fun j hj ↦ by
    induction hw using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨k, hk, rfl⟩
                  simp [EuclideanSpace.single, show j ≠
                    (k : ZMod N) from fun h ↦ hj ⟨k, hk, h.symm⟩]
    | zero => simp | add x y _ _ hx hy => simp [hx, hy] | smul a x _ hx => simp [hx]
  have hw_norm : ‖w‖ ^ 2 = ∑ k ∈ trigBandFreqs N, ‖w (k : ZMod N)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ k ∈ trigBandFreqs N, ‖w (k : ZMod N)‖ ^ 2 =
        ∑ j ∈ (trigBandFreqs N).image (fun k : ℤ ↦ (k : ZMod N)), ‖w j‖ ^ 2 :=
      (Finset.sum_image (f := fun j : ZMod N ↦ ‖w j‖ ^ 2)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ trigBandFreqs_injOn N hk₁ hk₂ heq)).symm
    rw [hsum]; exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
      simp [hsupp j (by simpa using hj)]).symm
  have hsq : ‖circulantLiftEmbedding N ((ZMod.unitaryDFT N).symm w)‖ ^ 2 =
      ‖(ZMod.unitaryDFT N).symm w‖ ^ 2 := by
    rw [circulantLiftEmbedding_apply, norm_sq_sum_eMode]
    simp only [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map, hw_norm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma band_sum_single_eval (N : ℕ) (c : ℤ → ℂ) {m : ℤ}
    (hm : m ∈ trigBandFreqs N) :
    (∑ k ∈ trigBandFreqs N, c k • EuclideanSpace.single (k : ZMod N) (1 : ℂ)) (m : ZMod N) =
      c m := by
  change (WithLp.ofLp (∑ k ∈ trigBandFreqs N,
    c k • EuclideanSpace.single (k : ZMod N) (1 : ℂ))) (m : ZMod N) = c m
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single m]
  · simp [EuclideanSpace.single]
  · intro k hk hkm; simp [EuclideanSpace.single, show (m : ZMod N) ≠ (k : ZMod N) from
      fun heq ↦ hkm (trigBandFreqs_injOn N hk hm heq.symm)]
  · intro hm'; exact absurd hm hm'

private lemma sum_fourierCoeff_eMode_eq (N : ℕ) {f : L2Circle} (hf : f ∈ bandTrigSubspace N) :
    ∑ k ∈ trigBandFreqs N, fourierCoeff f k • eMode k = f := by
  rw [bandTrigSubspace_def] at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨k, hk, rfl⟩
    have hfc : ∀ m : ℤ, fourierCoeff (eMode k) m = if m = k then 1 else 0 := fun m ↦ by
      rw [fourierCoeff_eq_inner_eMode, inner_eMode_eq_ite]
    rw [Finset.sum_eq_single k]
    · rw [hfc k, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_smul]
    · intro m _ hmk; rw [hfc m, ite_eq_right_iff.mpr fun h ↦ absurd h hmk, zero_smul]
    · intro hk'; exact absurd hk hk'
  | zero =>
    have h0 : ∀ m : ℤ, fourierCoeff ((0 : L2Circle) : AddCircle (2 * Real.pi) → ℂ) m = 0 :=
      fun m ↦ by rw [fourierCoeff_eq_inner_eMode, inner_zero_right]
    simp_rw [h0, zero_smul, Finset.sum_const_zero]
  | add x y _ _ ihx ihy =>
    have hcoeff : ∀ k : ℤ, fourierCoeff (x + y : L2Circle) k =
        fourierCoeff x k + fourierCoeff y k := fun k ↦ by
      simp only [fourierCoeff_eq_inner_eMode, inner_add_right]
    simp_rw [hcoeff, add_smul, Finset.sum_add_distrib]; rw [ihx, ihy]
  | smul c x _ ihx =>
    have hcoeff : ∀ k : ℤ, fourierCoeff (c • x : L2Circle) k = c * fourierCoeff x k := fun k ↦ by
      simp only [fourierCoeff_eq_inner_eMode, inner_smul_right]
    simp_rw [hcoeff, mul_smul, ← Finset.smul_sum]; rw [ihx]

/-- The range of `circulantLiftEmbedding N` equals `bandTrigSubspace N`. -/
theorem range_circulantLiftEmbedding (N : ℕ) [NeZero N] :
    Set.range (circulantLiftEmbedding N) = (bandTrigSubspace N : Set L2Circle) := by
  ext f; constructor
  · rintro ⟨v, rfl⟩; exact circulantLiftEmbedding_mem_bandTrigSubspace N v
  · intro hf
    let w : EuclideanSpace ℂ (ZMod N) :=
      ∑ k ∈ trigBandFreqs N, fourierCoeff f k • EuclideanSpace.single (k : ZMod N) (1 : ℂ)
    refine ⟨(ZMod.unitaryDFT N).symm w, ?_⟩; rw [circulantLiftEmbedding_apply]
    have hw : ∀ k ∈ trigBandFreqs N,
        ZMod.unitaryDFT N ((ZMod.unitaryDFT N).symm w) (k : ZMod N) = fourierCoeff f k :=
      fun k hk ↦ by rw [(ZMod.unitaryDFT N).apply_symm_apply]; exact band_sum_single_eval N _ hk
    exact (Finset.sum_congr rfl fun k hk ↦ by rw [hw k hk]).trans (sum_fourierCoeff_eMode_eq N hf)

/-- Lifted circulant operator `T_N = U_N L_N U_N†` on `L2Circle`. -/
noncomputable def liftedCirculantOp (N : ℕ) [NeZero N] (a : ZMod N → ℂ) : L2Circle →L[ℂ] L2Circle :=
  circulantLiftEmbedding N ∘L circulantCLM N a ∘L (circulantLiftEmbedding N).adjoint

theorem liftedCirculantOp_def (N : ℕ) [NeZero N] (a : ZMod N → ℂ) : liftedCirculantOp N a =
    circulantLiftEmbedding N ∘L circulantCLM N a ∘L (circulantLiftEmbedding N).adjoint := by rfl

@[simp]
theorem liftedCirculantOp_apply (N : ℕ) [NeZero N] (a : ZMod N → ℂ) (f : L2Circle) :
    liftedCirculantOp N a f =
      circulantLiftEmbedding N (circulantCLM N a ((circulantLiftEmbedding N).adjoint f)) := by rfl

theorem liftedCirculantOp_mem_bandTrigSubspace (N : ℕ) [NeZero N] (a : ZMod N → ℂ)
    (f : L2Circle) : liftedCirculantOp N a f ∈ bandTrigSubspace N :=
  circulantLiftEmbedding_mem_bandTrigSubspace N _

theorem liftedCirculantOp_mem_L2ZeroCircle (N : ℕ) [NeZero N] (a : ZMod N → ℂ) (f : L2Circle) :
    liftedCirculantOp N a f ∈ L2ZeroCircle :=
  bandTrigSubspace_le_L2ZeroCircle N (liftedCirculantOp_mem_bandTrigSubspace N a f)

private lemma liftedCirculantOp_eq_sum (N : ℕ) [NeZero N] (a : ZMod N → ℂ) (f : L2Circle) :
    liftedCirculantOp N a f =
      ∑ k ∈ trigBandFreqs N, (𝓕 a (k : ZMod N) * fourierCoeff f k) • eMode k := by
  rw [liftedCirculantOp_apply, circulantLiftEmbedding_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; congr 1
  rw [unitaryDFT_circulantCLM, circulantLiftEmbedding_adjoint_apply,
    (ZMod.unitaryDFT N).apply_symm_apply, band_sum_single_eval N _ hk]

/-- Fourier coefficients of `T_N f` match the discrete symbol
`m_N(k) = if k ∈ trigBandFreqs N then 𝓕 a (k : ZMod N) else 0`. -/
theorem fourierCoeff_liftedCirculantOp (N : ℕ) [NeZero N] (a : ZMod N → ℂ)
    (f : L2Circle) (k : ℤ) : fourierCoeff (liftedCirculantOp N a f) k =
      (if k ∈ trigBandFreqs N then 𝓕 a (k : ZMod N) else 0) * fourierCoeff f k := by
  rw [fourierCoeff_eq_inner_eMode, liftedCirculantOp_eq_sum, inner_sum]
  have hterm : ∀ m ∈ trigBandFreqs N, ⟪eMode k, (𝓕 a (m : ZMod N) * fourierCoeff f m) • eMode m⟫_ℂ =
      if m = k then 𝓕 a (m : ZMod N) * fourierCoeff f m else 0 := fun m _ ↦ by
    rw [inner_smul_right, inner_eMode_eq_ite]; by_cases hmk : m = k
    · subst hmk; simp
    · simp [Ne.symm hmk, hmk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; split_ifs with hk <;> simp

/-- Action of `T_N = U_N L_N U_N†` on Fourier basis modes `fourierLp 2 k`. -/
theorem liftedCirculantOp_fourierLp (N : ℕ) [NeZero N] (a : ZMod N → ℂ) (k : ℤ) :
    liftedCirculantOp N a (@fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 inferInstance k) =
      (if k ∈ trigBandFreqs N then 𝓕 a (k : ZMod N) else 0) •
        @fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 inferInstance k := by
  rw [liftedCirculantOp_eq_sum]
  have hfc : ∀ m ∈ trigBandFreqs N, (𝓕 a (m : ZMod N) * fourierCoeff (eMode k) m) • eMode m =
      if m = k then 𝓕 a (k : ZMod N) • eMode k else 0 := fun m _ ↦ by
    rw [fourierCoeff_eq_inner_eMode, inner_eMode_eq_ite]; by_cases hmk : m = k
    · subst hmk; simp
    · simp [hmk]
  rw [Finset.sum_congr rfl hfc, Finset.sum_ite_eq']; split_ifs with hk <;> simp

private lemma norm_sq_L2Circle (f : L2Circle) : ‖f‖ ^ 2 = ∑' k : ℤ, ‖fourierCoeff f k‖ ^ 2 := by
  have htsum := @tsum_sq_fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ f
  have hre : ‖f‖ ^ 2 = RCLike.re ⟪f, f⟫_ℂ := norm_sq_eq_re_inner (𝕜 := ℂ) f
  rw [MeasureTheory.L2.inner_def] at hre
  have hpt : ∀ a : AddCircle (2 * Real.pi), ⟪f a, f a⟫_ℂ = ((‖f a‖ ^ 2 : ℝ) : ℂ) := fun a ↦
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f a)).trans (by push_cast; rfl)
  have hint : ∫ a : AddCircle (2 * Real.pi), ⟪f a, f a⟫_ℂ ∂AddCircle.haarAddCircle =
      ((∫ a : AddCircle (2 * Real.pi), ‖f a‖ ^ 2 ∂AddCircle.haarAddCircle : ℝ) : ℂ) := by
    simp_rw [hpt]; exact integral_ofReal
  rw [hint, RCLike.re_to_complex, Complex.ofReal_re] at hre; exact hre.trans htsum.symm

/-- Operator norm bound `‖liftedCirculantOp N a‖ ≤ M` from the band symbol bound `‖𝓕 a k‖ ≤ M`.
-/
theorem norm_liftedCirculantOp_le (N : ℕ) [NeZero N] (a : ZMod N → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ k ∈ trigBandFreqs N, ‖𝓕 a (k : ZMod N)‖ ≤ M) : ‖liftedCirculantOp N a‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun f ↦ ?_
  have hsq : ‖liftedCirculantOp N a f‖ ^ 2 ≤ (M * ‖f‖) ^ 2 := by
    rw [liftedCirculantOp_eq_sum, norm_sq_sum_eMode]
    calc ∑ k ∈ trigBandFreqs N, ‖𝓕 a (k : ZMod N) * fourierCoeff f k‖ ^ 2
        = ∑ k ∈ trigBandFreqs N, ‖𝓕 a (k : ZMod N)‖ ^ 2 * ‖fourierCoeff f k‖ ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul, mul_pow]
      _ ≤ ∑ k ∈ trigBandFreqs N, M ^ 2 * ‖fourierCoeff f k‖ ^ 2 :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (ha k hk) 2) (sq_nonneg _)
      _ = M ^ 2 * ∑ k ∈ trigBandFreqs N, ‖fourierCoeff f k‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ M ^ 2 * ∑' k : ℤ, ‖fourierCoeff f k‖ ^ 2 := mul_le_mul_of_nonneg_left
          ((@hasSum_sq_fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ f).summable.sum_le_tsum
            (trigBandFreqs N) (fun _ _ ↦ sq_nonneg _)) (sq_nonneg M)
      _ = (M * ‖f‖) ^ 2 := by rw [← norm_sq_L2Circle f]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp hsq

/-- Restriction of `liftedCirculantOp N a` to `L2ZeroCircle →L[ℂ] L2ZeroCircle`. -/
noncomputable def liftedCirculantOpZero (N : ℕ) [NeZero N] (a : ZMod N → ℂ) :
    L2ZeroCircle →L[ℂ] L2ZeroCircle :=
  ((liftedCirculantOp N a).comp L2ZeroCircle.subtypeL).codRestrict L2ZeroCircle
    (fun f ↦ liftedCirculantOp_mem_L2ZeroCircle N a f)

theorem liftedCirculantOpZero_def (N : ℕ) [NeZero N] (a : ZMod N → ℂ) :
    liftedCirculantOpZero N a = ((liftedCirculantOp N a).comp L2ZeroCircle.subtypeL).codRestrict
      L2ZeroCircle (fun f ↦ liftedCirculantOp_mem_L2ZeroCircle N a f) := by rfl

@[simp]
theorem coe_liftedCirculantOpZero_apply (N : ℕ) [NeZero N] (a : ZMod N → ℂ) (f : L2ZeroCircle) :
    (liftedCirculantOpZero N a f : L2Circle) = liftedCirculantOp N a (f : L2Circle) := by rfl

theorem norm_liftedCirculantOpZero_le (N : ℕ) [NeZero N] (a : ZMod N → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ k ∈ trigBandFreqs N, ‖𝓕 a (k : ZMod N)‖ ≤ M) : ‖liftedCirculantOpZero N a‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun f ↦ ?_
  change ‖liftedCirculantOp N a (f : L2Circle)‖ ≤ M * ‖(f : L2Circle)‖
  exact (liftedCirculantOp N a).le_of_opNorm_le (norm_liftedCirculantOp_le N a hM ha) f

/-- Submodule of zero-mean trigonometric polynomials in `L^2_0(S^1)`. -/
noncomputable def zeroMeanTrigPolySubmodule : Submodule ℂ L2ZeroCircle :=
  Submodule.span ℂ { x : L2ZeroCircle | ∃ k : ℤ, k ≠ 0 ∧ (x : L2Circle) = eMode k }

theorem zeroMeanTrigPolySubmodule_def :
    zeroMeanTrigPolySubmodule = Submodule.span ℂ { x : L2ZeroCircle | ∃ k : ℤ, k ≠ 0 ∧
      (x : L2Circle) = @fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 inferInstance k } := by rfl

/-- Zero-mean trigonometric polynomials are dense in `L^2_0(S^1)` (Appendix D.2). -/
theorem dense_zeroMeanTrigPolySubmodule : Dense (zeroMeanTrigPolySubmodule : Set L2ZeroCircle) := by
  have hclosed : IsClosed (L2ZeroCircle : Set L2Circle) := Submodule.isClosed_orthogonal _
  have : CompleteSpace L2ZeroCircle := hclosed.completeSpace_coe
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    eq_bot_iff]
  intro f hf; rw [Submodule.mem_orthogonal] at hf
  have hzero : ∀ k : ℤ, fourierCoeff (f : L2Circle) k = 0 := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; exact (mem_L2ZeroCircle_iff (f : L2Circle)).mp f.2
    · rw [fourierCoeff_eq_inner_eMode]
      have hinner := hf ⟨eMode k, fourierLp_mem_L2ZeroCircle hk⟩ (Submodule.subset_span ⟨k, hk,
        rfl⟩)
      rwa [Submodule.coe_inner] at hinner
  have hnorm : ‖(f : L2Circle)‖ ^ 2 = 0 := by
    rw [norm_sq_L2Circle]; simp_rw [hzero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), tsum_zero]
  rw [Submodule.mem_bot]; exact Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

/-- **Appendix D.2 (Strong convergence via embedding)**: if `T_N` (`liftedCirculantOpZero`) are
uniformly bounded and `𝓕 (a_N) k → m(k)` for each `k ≠ 0`, then `T_N f → T f` in `L^2_0(S^1)`. -/
theorem tendsto_liftedCirculantOp_of_bdd
    (a : ∀ N : ℕ, ZMod N → ℂ) (m : ℤ → ℂ) (T : L2ZeroCircle →L[ℂ] L2ZeroCircle)
    (hT : ∀ (k : ℤ) (hk : k ≠ 0),
      T ⟨@fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 inferInstance k,
          fourierLp_mem_L2ZeroCircle hk⟩ = m k • ⟨@fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2
            inferInstance k, fourierLp_mem_L2ZeroCircle hk⟩)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ (N : ℕ) [NeZero N], ‖liftedCirculantOpZero N (a N)‖ ≤ M)
    (hconv : ∀ k : ℤ, k ≠ 0 →
      Tendsto (fun n : ℕ ↦ 𝓕 (a (n + 1)) (k : ZMod (n + 1))) atTop (nhds (m k)))
    (f : L2ZeroCircle) :
    Tendsto (fun n : ℕ ↦ liftedCirculantOpZero (n + 1) (a (n + 1)) f) atTop (nhds (T f)) := by
  refine tendsto_of_bdd_of_dense (fun n ↦ liftedCirculantOpZero (n + 1) (a (n + 1))) T hM
    (fun n ↦ hbdd (n + 1)) dense_zeroMeanTrigPolySubmodule ?_ f
  intro y hy; rw [zeroMeanTrigPolySubmodule_def] at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨k, hk, hxk⟩
    have hx_eq : x = ⟨eMode k, fourierLp_mem_L2ZeroCircle hk⟩ := Subtype.ext hxk
    subst hx_eq
    have hev : ∀ᶠ n : ℕ in atTop,
        liftedCirculantOpZero (n + 1) (a (n + 1)) ⟨eMode k, fourierLp_mem_L2ZeroCircle hk⟩ =
          𝓕 (a (n + 1)) (k : ZMod (n + 1)) • ⟨eMode k, fourierLp_mem_L2ZeroCircle hk⟩ := by
      rw [Filter.eventually_atTop]; refine ⟨2 * k.natAbs + 1, fun n hn ↦ ?_⟩
      have hmem : k ∈ trigBandFreqs (n + 1) := mem_trigBandFreqs_of_le hk (by omega)
      ext1; simp only [coe_liftedCirculantOpZero_apply, Submodule.coe_smul]
      rw [liftedCirculantOp_fourierLp, ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
    rw [hT k hk]; exact ((hconv k hk).smul_const _).congr' (hev.mono fun n hn ↦ hn.symm)
  | zero => simp
  | add x z _ _ ihx ihz => simp only [map_add]; exact ihx.add ihz
  | smul c x _ ihx => simp only [map_smul]; exact ihx.const_smul c

/-- Strong convergence corollary from a uniform band-symbol bound `‖𝓕 (a_N) k‖ ≤ M`. -/
theorem tendsto_liftedCirculantOp_of_symbol_bdd
    (a : ∀ N : ℕ, ZMod N → ℂ) (m : ℤ → ℂ) (T : L2ZeroCircle →L[ℂ] L2ZeroCircle)
    (hT : ∀ (k : ℤ) (hk : k ≠ 0),
      T ⟨@fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 inferInstance k,
          fourierLp_mem_L2ZeroCircle hk⟩ = m k • ⟨@fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2
            inferInstance k, fourierLp_mem_L2ZeroCircle hk⟩)
    {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ (N : ℕ) [NeZero N], ∀ k ∈ trigBandFreqs N, ‖𝓕 (a N) (k : ZMod N)‖ ≤ M)
    (hconv : ∀ k : ℤ, k ≠ 0 →
      Tendsto (fun n : ℕ ↦ 𝓕 (a (n + 1)) (k : ZMod (n + 1))) atTop (nhds (m k)))
    (f : L2ZeroCircle) :
    Tendsto (fun n : ℕ ↦ liftedCirculantOpZero (n + 1) (a (n + 1)) f) atTop (nhds (T f)) :=
  tendsto_liftedCirculantOp_of_bdd a m T hT hM
    (fun N _ ↦ norm_liftedCirculantOpZero_le N (a N) hM (hbdd N)) hconv f

end CirculantEmbedding

/-- **Appendix D.2 closure**: for `N ≥ 2` and every `m : ℕ`, `I_m(q_⋆)` is an affine rational
linear combination `α I_1(q_⋆) + β` (`α, β ∈ ℚ`). -/
theorem foldedMoment_at_goldenLockIn_eq_rat_linear_in_moment_one {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    ∃ α β : ℚ, foldedMoment N m goldenLockIn =
      (α : ℝ) * foldedMoment N 1 goldenLockIn + (β : ℝ) := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨u₁, v₁, hI1⟩ := foldedMoment_at_goldenLockIn_mem_sqrtFive hN1 1
  obtain ⟨uₘ, vₘ, hIm⟩ := foldedMoment_at_goldenLockIn_mem_sqrtFive hN1 m
  have hv₁ : v₁ ≠ 0 := by
    intro hv0; have hrat : foldedMoment N 1 goldenLockIn = (u₁ : ℝ) := by
      rw [hI1, hv0, Rat.cast_zero, zero_mul, add_zero]
    exact Rat.not_irrational u₁ (hrat ▸ foldedMoment_one_at_goldenLockIn_irrational hN)
  refine ⟨vₘ / v₁, uₘ - vₘ * u₁ / v₁, ?_⟩
  rw [hIm, hI1]; push_cast; field_simp [Rat.cast_ne_zero.mpr hv₁]; ring

end Papers.arxiv_2510_20845
