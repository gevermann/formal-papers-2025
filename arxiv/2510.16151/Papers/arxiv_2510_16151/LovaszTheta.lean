module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Cristina Dalfó, Miquel Àngel
   Fiol, "The Shannon Capacity of Graph Powers", arXiv:2510.16151v1,
   https://arxiv.org/abs/2510.16151, DOI: https://doi.org/10.1109/tit.2025.3628011. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.TridiagonalSpectrum
public import PaperLib.Combinatorics.AssociationScheme.LovaszTheta
public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.Combinatorics.SpectralGraph.PowerInertia
public import PaperLib.Combinatorics.SpectralGraph.ShannonCapacity
public import PaperLib.Combinatorics.SpectralGraph.SpectralProjection
public import PaperLib.Combinatorics.SpectralGraph.StronglyRegular
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2510_16151.Defs

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import PaperLib.Combinatorics.SpectralGraph.ThreeEigenvalues
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Lovász Theta Function, Ratio-Type Bounds, Cycles, and Strongly Regular Graphs

Formalization of the Lovász $\vartheta$-function results from Abiad–Dalfó–Fiol
(`arXiv:2510.16151v1`):

1. **Lovász primal SDP characterization** via `Matrix.IsHermitian.maxEigenvalue` over
   `LovaszPrimalSet G` (and the spectral-radius upper bound `Matrix.IsHermitian.spectralRadius`).
2. **Ratio-type upper bound on $\vartheta(G^k)$** for regular $k$-partially walk-regular graphs
   and $k$-minor feasible polynomials via `primalMinorMatrix`.
3. **Lovász–Hoffman ratio bound** on regular graphs, proved both from
   `SimpleGraph.lovaszTheta_le_hoffman_ratio` and via the $1$-minor polynomial `minorPolyOne`.
4. **Exact cycle graph evaluations** $\vartheta(C_n)$ for odd cycles $n \ge 3$ and even cycles
   $n \ge 4$ (together with $\alpha(C_n) = \Theta(C_n) = n/2$ in the even case).
5. **Combined capacity sandwich** $\alpha_k(G) \le \Theta(G^k) \le \vartheta(G^k) \le \tr(f(A))$.
6. **Strongly regular graph equality** $\vartheta(G) = H_1$ via explicit spectral projection
   combination.
-/

public section

open scoped Finset Matrix Polynomial InnerProductSpace
open SimpleGraph (cycleGraph)

namespace Papers.arxiv_2510_16151

/-! ### 1. Matrix Helpers and Primal Lovász SDP Characterization -/

section PrimalSDP

private lemma posSemidef_trace_mul_nonneg {V : Type*} [Fintype V]
    {M B : Matrix V V ℝ} (hM : M.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (M * B).trace := by
  classical
  let U : Matrix V V ℝ := (hB.isHermitian.eigenvectorUnitary : Matrix V V ℝ)
  have hB_eq : B = U * Matrix.diagonal hB.isHermitian.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hB.isHermitian.spectral_theorem
  rw [hB_eq, ← Matrix.mul_assoc M, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hU_psd : (Uᴴ * M * U).PosSemidef := hM.conjTranspose_mul_mul_same U
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg hU_psd.diag_nonneg (hB.eigenvalues_nonneg i)

private lemma maxEigenvalue_le_iff_posSemidef {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) {μ : ℝ} :
    hA.maxEigenvalue ≤ μ ↔ (μ • (1 : Matrix V V ℝ) - A).PosSemidef := by
  constructor
  · intro hμ
    have hM_herm : (μ • (1 : Matrix V V ℝ) - A).IsHermitian :=
      (Matrix.isHermitian_one.smul (IsSelfAdjoint.all μ)).sub hA
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun x ↦ ?_
    have hray := hA.dotProduct_le_maxEigenvalue_mul x
    have hmul : hA.maxEigenvalue * (x ⬝ᵥ x) ≤ μ * (x ⬝ᵥ x) :=
      mul_le_mul_of_nonneg_right hμ (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith
  · intro hpsd
    let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let i₀ : V := e ⟨0, Fintype.card_pos⟩
    let v : EuclideanSpace ℝ V := hA.eigenvectorBasis i₀
    let x : V → ℝ := ⇑v
    have hv_eig : A *ᵥ x = hA.eigenvalues i₀ • x := hA.mulVec_eigenvectorBasis i₀
    have hi₀_eq : hA.eigenvalues i₀ = hA.maxEigenvalue := by
      rw [Matrix.IsHermitian.maxEigenvalue_def]
      exact hA.eigenvalues_apply_equivOfCardEq ⟨0, Fintype.card_pos⟩
    have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i₀
    have hxx : x ⬝ᵥ x = 1 := by
      have hsq : ‖v‖ ^ 2 = x ⬝ᵥ x := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [x, dotProduct, sq]
      rw [← hsq, hv_norm, one_pow]
    have hquad := hpsd.dotProduct_mulVec_nonneg x
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hv_eig, hi₀_eq, hxx, mul_one] at hquad
    linarith

/-- Weak duality for the primal Lovász formulation: for every matrix `A ∈ LovaszPrimalSet G`,
`G.lovaszTheta ≤ hA.maxEigenvalue`. -/
theorem lovaszTheta_le_maxEigenvalue {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {A : Matrix V V ℝ} (hA_mem : A ∈ LovaszPrimalSet G)
    (hA : A.IsHermitian) :
    G.lovaszTheta ≤ hA.maxEigenvalue := by
  have hA_spec := (mem_lovaszPrimalSet_iff.mp hA_mem).2
  have hM_psd : (hA.maxEigenvalue • (1 : Matrix V V ℝ) - A).PosSemidef :=
    (maxEigenvalue_le_iff_posSemidef hA).mp le_rfl
  rw [SimpleGraph.lovaszTheta_le_iff]
  rintro B ⟨hB_psd, hB_tr, hB_adj⟩
  have htr_nn : 0 ≤ ((hA.maxEigenvalue • (1 : Matrix V V ℝ) - A) * B).trace :=
    posSemidef_trace_mul_nonneg hM_psd hB_psd
  have hAB_tr : (A * B).trace = ∑ u : V, ∑ v : V, B u v := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    have hterm : ∀ u v : V, A u v * B v u = B v u := fun u v ↦ by
      by_cases hadj : G.Adj u v
      · rw [hB_adj v u hadj.symm, mul_zero]
      · rw [hA_spec.2 u v hadj, one_mul]
    simp_rw [hterm]
    exact Finset.sum_comm
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, hB_tr, mul_one, hAB_tr] at htr_nn
  linarith

/-- Spectral-radius corollary of weak primal Lovász duality: `G.lovaszTheta ≤ hA.spectralRadius`
for every `A ∈ LovaszPrimalSet G`. -/
theorem lovaszTheta_le_spectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} {A : Matrix V V ℝ} (hA_mem : A ∈ LovaszPrimalSet G)
    (hA : A.IsHermitian) :
    G.lovaszTheta ≤ hA.spectralRadius :=
  (lovaszTheta_le_maxEigenvalue hA_mem hA).trans hA.maxEigenvalue_le_spectralRadius

/-- Strong primal Lovász attainment: there exists `A ∈ LovaszPrimalSet G` whose largest
eigenvalue equals `G.lovaszTheta`. -/
theorem exists_mem_lovaszPrimalSet_maxEigenvalue_eq {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) :
    ∃ A ∈ LovaszPrimalSet G, ∃ hA : A.IsHermitian, hA.maxEigenvalue = G.lovaszTheta := by
  obtain ⟨C, hC_psd, hC_diag, hC_off, hCJ⟩ := G.exists_dual_certificate_eq_lovaszTheta
  let J : Matrix V V ℝ := Matrix.of (fun _ _ : V ↦ (1 : ℝ))
  let A : Matrix V V ℝ := J - C + G.lovaszTheta • (1 : Matrix V V ℝ)
  have hJ_symm : J.IsSymm := Matrix.IsSymm.ext fun _ _ ↦ rfl
  have hA_herm : A.IsHermitian :=
    (hJ_symm.isHermitian.sub hC_psd.isHermitian).add
      (Matrix.isHermitian_one.smul (IsSelfAdjoint.all G.lovaszTheta))
  have hA_symm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA_herm
  have hA_mem : A ∈ LovaszPrimalSet G := by
    rw [mem_lovaszPrimalSet_iff]
    refine ⟨hA_symm, fun u ↦ ?_, fun u v hnadj ↦ ?_⟩
    · simp only [A, J, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, hC_diag u]
      ring
    · by_cases huv : u = v
      · subst huv
        simp only [A, J, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one, hC_diag u]
        ring
      · simp only [A, J, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply,
          Matrix.one_apply_ne huv, smul_eq_mul, mul_zero, add_zero, hC_off u v huv hnadj,
          sub_zero]
  have hle : hA_herm.maxEigenvalue ≤ G.lovaszTheta := by
    rw [maxEigenvalue_le_iff_posSemidef hA_herm]
    have heq : G.lovaszTheta • (1 : Matrix V V ℝ) - A = C - J := by
      ext u v
      simp only [A, Matrix.sub_apply, Matrix.add_apply]
      ring
    rwa [heq]
  exact ⟨A, hA_mem, hA_herm, le_antisymm hle (lovaszTheta_le_maxEigenvalue hA_mem hA_herm)⟩

/-- Primal Lovász SDP characterization: `G.lovaszTheta` is the infimum of `hA.maxEigenvalue`
over all `A ∈ LovaszPrimalSet G`. -/
theorem lovaszTheta_eq_sInf_maxEigenvalue {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) :
    G.lovaszTheta =
      sInf { μ : ℝ | ∃ A ∈ LovaszPrimalSet G, ∃ hA : A.IsHermitian, hA.maxEigenvalue = μ } := by
  let S : Set ℝ :=
    { μ : ℝ | ∃ A ∈ LovaszPrimalSet G, ∃ hA : A.IsHermitian, hA.maxEigenvalue = μ }
  obtain ⟨A₀, hA₀_mem, hA₀_herm, hA₀_eq⟩ := exists_mem_lovaszPrimalSet_maxEigenvalue_eq G
  have hmem : G.lovaszTheta ∈ S := ⟨A₀, hA₀_mem, hA₀_herm, hA₀_eq⟩
  have hbdd : BddBelow S := ⟨G.lovaszTheta, by
    rintro _ ⟨A, hA_mem, hA_herm, rfl⟩
    exact lovaszTheta_le_maxEigenvalue hA_mem hA_herm⟩
  refine le_antisymm ?_ (csInf_le hbdd hmem)
  refine le_csInf ⟨G.lovaszTheta, hmem⟩ ?_
  rintro _ ⟨A, hA_mem, hA_herm, rfl⟩
  exact lovaszTheta_le_maxEigenvalue hA_mem hA_herm

end PrimalSDP

/-! ### 2. Ratio-Type Upper Bound on `ϑ(G^k)` via `k`-Minor Polynomials -/

section RatioUpperBoundLovaszTheta

private lemma pow_mulVec_of_eigenvector {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) {v : V → ℝ} {μ : ℝ} (hv : M *ᵥ v = μ • v) (m : ℕ) :
    (M ^ m) *ᵥ v = μ ^ m • v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul, pow_succ']

private lemma aeval_mulVec_of_eigenvector {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) {v : V → ℝ} {μ : ℝ} (hv : M *ᵥ v = μ • v) (p : ℝ[X]) :
    Polynomial.aeval M p *ᵥ v = p.eval μ • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Matrix.add_mulVec, Polynomial.eval_add, add_smul, hp, hq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mulVec, pow_mulVec_of_eigenvector M hv, smul_smul,
      Polynomial.eval_monomial]

private lemma spectralProj_posSemidef {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) :
    (G.spectralProj θ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (G.spectralProj_isHermitian θ) fun x ↦ ?_
  have hidem : G.spectralProj θ *ᵥ (G.spectralProj θ *ᵥ x) = G.spectralProj θ *ᵥ x := by
    rw [Matrix.mulVec_mulVec, G.spectralProj_mul_self θ]
  have hsym : (G.spectralProj θ)ᵀ = G.spectralProj θ := G.spectralProj_transpose θ
  have hquad : x ⬝ᵥ (G.spectralProj θ *ᵥ x) =
      (G.spectralProj θ *ᵥ x) ⬝ᵥ (G.spectralProj θ *ᵥ x) := by
    calc x ⬝ᵥ (G.spectralProj θ *ᵥ x)
        = x ⬝ᵥ (G.spectralProj θ *ᵥ (G.spectralProj θ *ᵥ x)) := by rw [hidem]
      _ = (G.spectralProj θ)ᵀ *ᵥ x ⬝ᵥ (G.spectralProj θ *ᵥ x) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = (G.spectralProj θ *ᵥ x) ⬝ᵥ (G.spectralProj θ *ᵥ x) := by rw [hsym]
  simp only [star_trivial, hquad]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

private lemma aeval_adjMatrix_posSemidef_of_isMinorPolyFeasible {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {f : ℝ[X]}
    (hf : IsMinorPolyFeasible G k f) :
    (Polynomial.aeval (G.adjMatrix ℝ) f).PosSemidef := by
  rw [G.aeval_eq_sum_eval_smul_spectralProj f]
  refine Finset.sum_induction _ (fun M : Matrix V V ℝ ↦ M.PosSemidef)
    (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun θ hθ ↦ ?_
  rw [← distinctEigenvalueFinset_def] at hθ
  obtain ⟨i, rfl⟩ := mem_distinctEigenvalueFinset_iff_exists.mp hθ
  exact (spectralProj_posSemidef G (distinctEigenvalues G i)).smul (hf.eval_nonneg i)

/-- The primal Lovász SDP matrix constructed from a polynomial `f`:
`J - n • f(A_G) + tr(f(A_G)) • 1`. -/
@[nolint defsWithUnderscore]
noncomputable def primalMinorMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℝ[X]) : Matrix V V ℝ :=
  Matrix.of (fun _ _ : V ↦ (1 : ℝ)) -
    (Fintype.card V : ℝ) • Polynomial.aeval (G.adjMatrix ℝ) f +
    minorPolyTrace G f • (1 : Matrix V V ℝ)

/-- Definitional expansion of `primalMinorMatrix`. -/
theorem primalMinorMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℝ[X]) :
    primalMinorMatrix G f =
      Matrix.of (fun _ _ : V ↦ (1 : ℝ)) -
        (Fintype.card V : ℝ) • Polynomial.aeval (G.adjMatrix ℝ) f +
        minorPolyTrace G f • (1 : Matrix V V ℝ) := by
  rfl

/-- Entrywise evaluation of `primalMinorMatrix`. -/
@[simp]
theorem primalMinorMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℝ[X]) (u v : V) :
    primalMinorMatrix G f u v =
      1 - (Fintype.card V : ℝ) * (Polynomial.aeval (G.adjMatrix ℝ) f) u v +
        minorPolyTrace G f * (1 : Matrix V V ℝ) u v := by
  simp [primalMinorMatrix_def]

/-- `primalMinorMatrix G f` is Hermitian. -/
theorem primalMinorMatrix_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℝ[X]) :
    (primalMinorMatrix G f).IsHermitian := by
  rw [primalMinorMatrix_def]
  have hJ : (Matrix.of (fun _ _ : V ↦ (1 : ℝ))).IsHermitian :=
    (Matrix.IsSymm.ext fun _ _ ↦ rfl).isHermitian
  have hf : (Polynomial.aeval (G.adjMatrix ℝ) f).IsHermitian :=
    G.isHermitian_adjMatrix_real.aeval f
  exact (hJ.sub (hf.smul (IsSelfAdjoint.all _))).add
    (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))

/-- `primalMinorMatrix G f` is symmetric. -/
theorem primalMinorMatrix_isSymm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℝ[X]) :
    (primalMinorMatrix G f).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (primalMinorMatrix_isHermitian G f)

/-- For a `k`-partially walk-regular graph `G` and a `k`-minor feasible polynomial `f`,
`primalMinorMatrix G f` belongs to `LovaszPrimalSet (G.graphPower k)`. -/
theorem primalMinorMatrix_mem_lovaszPrimalSet {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hpwr : G.IsPartiallyWalkRegular k)
    {f : ℝ[X]} (hf : IsMinorPolyFeasible G k f) :
    primalMinorMatrix G f ∈ LovaszPrimalSet (G.graphPower k) := by
  rw [mem_lovaszPrimalSet_iff]
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdiag : ∀ u : V, primalMinorMatrix G f u u = 1 := fun u ↦ by
    have hval := hpwr.aeval_apply_diag_eq_sum_eval_div hf.natDegree_le u
    rw [← G.trace_aeval_adjMatrix_eq_sum_eval_adjEigenvalues f, ← minorPolyTrace_def] at hval
    rw [primalMinorMatrix_apply, hval, mul_div_cancel₀ _ hn_ne, Matrix.one_apply_eq, mul_one]
    ring
  refine ⟨primalMinorMatrix_isSymm G f, hdiag, fun u v hnadj ↦ ?_⟩
  by_cases huv : u = v
  · subst huv
    exact hdiag u
  · have hlt : (k : ℕ∞) < G.edist u v := by
      rw [SimpleGraph.graphPower_adj, not_and, not_le] at hnadj
      exact hnadj huv
    have hzero : (Polynomial.aeval (G.adjMatrix ℝ) f) u v = 0 :=
      SimpleGraph.aeval_adjMatrix_apply_eq_zero_of_lt_edist hf.natDegree_le hlt
    rw [primalMinorMatrix_apply, hzero, mul_zero, sub_zero, Matrix.one_apply_ne huv, mul_zero,
      add_zero]

/-- On a nonempty `δ`-regular graph `G`, any `k`-minor feasible polynomial `f` yields
`(primalMinorMatrix_isHermitian G f).maxEigenvalue = minorPolyTrace G f`. -/
theorem maxEigenvalue_primalMinorMatrix {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k δ : ℕ} (hreg : G.IsRegularOfDegree δ)
    {f : ℝ[X]} (hf : IsMinorPolyFeasible G k f) :
    (primalMinorMatrix_isHermitian G f).maxEigenvalue = minorPolyTrace G f := by
  let A : Matrix V V ℝ := primalMinorMatrix G f
  have hA := primalMinorMatrix_isHermitian G f
  let ones : V → ℝ := Function.const V (1 : ℝ)
  have hG1 : G.adjMatrix ℝ *ᵥ ones = (δ : ℝ) • ones := by
    ext v
    simpa [ones] using G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)
  have hf_eval : f.eval (δ : ℝ) = 1 := by
    rw [← distinctEigenvalues_zero_eq_degree hreg]
    exact hf.eval_zero
  have hf1 : Polynomial.aeval (G.adjMatrix ℝ) f *ᵥ ones = ones := by
    rw [aeval_mulVec_of_eigenvector (G.adjMatrix ℝ) hG1 f, hf_eval, one_smul]
  have hJ1 : Matrix.of (fun _ _ : V ↦ (1 : ℝ)) *ᵥ ones = (Fintype.card V : ℝ) • ones := by
    ext v
    simp [ones, Matrix.mulVec, dotProduct]
  have hA1 : A *ᵥ ones = minorPolyTrace G f • ones := by
    rw [show A = Matrix.of (fun _ _ : V ↦ (1 : ℝ)) -
        (Fintype.card V : ℝ) • Polynomial.aeval (G.adjMatrix ℝ) f +
        minorPolyTrace G f • (1 : Matrix V V ℝ) from primalMinorMatrix_def G f]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hJ1, hf1]
    ext v
    simp [ones]
  have hge : minorPolyTrace G f ≤ hA.maxEigenvalue := by
    have hray := hA.dotProduct_le_maxEigenvalue_mul ones
    rw [hA1, dotProduct_smul, smul_eq_mul] at hray
    have hpos : 0 < ones ⬝ᵥ ones := by
      simp [ones, dotProduct, Fintype.card_pos]
    exact le_of_mul_le_mul_right hray hpos
  have hle : hA.maxEigenvalue ≤ minorPolyTrace G f := by
    rw [maxEigenvalue_le_iff_posSemidef hA]
    let M : Matrix V V ℝ := (Fintype.card V : ℝ) • Polynomial.aeval (G.adjMatrix ℝ) f -
      Matrix.of (fun _ _ : V ↦ (1 : ℝ))
    have heq : minorPolyTrace G f • (1 : Matrix V V ℝ) - A = M := by
      ext u v
      simp only [A, M, primalMinorMatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul]
      ring
    rw [heq]
    have hM_herm : M.IsHermitian :=
      ((G.isHermitian_adjMatrix_real.aeval f).smul (IsSelfAdjoint.all _)).sub
        ((Matrix.IsSymm.ext fun _ _ ↦ rfl).isHermitian)
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun x ↦ ?_
    let n : ℝ := Fintype.card V
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    have hn_ne : n ≠ 0 := hn_pos.ne'
    let c : ℝ := (∑ u : V, x u) / n
    let y : V → ℝ := fun u ↦ x u - c
    have hy_sum : (∑ u : V, y u) = 0 := by
      simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [c, n]
      field_simp [hn_ne]
      ring
    have hx_eq : x = y + c • ones := funext fun u ↦ by simp [y, ones]
    let F : Matrix V V ℝ := Polynomial.aeval (G.adjMatrix ℝ) f
    have hF_herm : F.IsHermitian := G.isHermitian_adjMatrix_real.aeval f
    have hF_psd : F.PosSemidef := aeval_adjMatrix_posSemidef_of_isMinorPolyFeasible hf
    have h1y : ones ⬝ᵥ y = 0 := by
      simp [ones, dotProduct, hy_sum]
    have hFy1 : y ⬝ᵥ (F *ᵥ ones) = 0 := by
      rw [hf1, dotProduct_comm, h1y]
    have hF1y : ones ⬝ᵥ (F *ᵥ y) = 0 := by
      have hcomm := hF_herm.star_dotProduct_mulVec_comm ones y
      simp only [star_trivial] at hcomm
      rw [hcomm, hFy1]
    have hF11 : ones ⬝ᵥ (F *ᵥ ones) = n := by
      rw [hf1]
      simp [ones, dotProduct, n]
    have hFx : x ⬝ᵥ (F *ᵥ x) = y ⬝ᵥ (F *ᵥ y) + c ^ 2 * n := by
      rw [hx_eq, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        add_dotProduct, dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, hFy1, hF1y, hF11]
      simp [smul_eq_mul]
      ring
    have hJx : x ⬝ᵥ (Matrix.of (fun _ _ : V ↦ (1 : ℝ)) *ᵥ x) = c ^ 2 * n ^ 2 := by
      have hsum : (∑ u : V, x u) = c * n := (div_mul_cancel₀ _ hn_ne).symm
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, ← Finset.sum_mul, hsum]
      ring
    have hM_quad : star x ⬝ᵥ (M *ᵥ x) = n * (y ⬝ᵥ (F *ᵥ y)) := by
      change star x ⬝ᵥ ((n • F - Matrix.of (fun _ _ : V ↦ (1 : ℝ))) *ᵥ x) =
        n * (y ⬝ᵥ (F *ᵥ y))
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, hFx, hJx]
      ring
    rw [hM_quad]
    exact mul_nonneg hn_pos.le (by simpa using hF_psd.dotProduct_mulVec_nonneg y)
  exact le_antisymm hle hge

/-- **Ratio-type upper bound on the Lovász theta number of graph powers**: for a nonempty
`δ`-regular `k`-partially walk-regular graph `G` and any `k`-minor feasible polynomial `f`,
`(G.graphPower k).lovaszTheta ≤ minorPolyTrace G f`. -/
theorem lovaszTheta_graphPower_le_minorPolyTrace {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {k δ : ℕ}
    (hreg : G.IsRegularOfDegree δ) (hpwr : G.IsPartiallyWalkRegular k) {f : ℝ[X]}
    (hf : IsMinorPolyFeasible G k f) :
    (G.graphPower k).lovaszTheta ≤ minorPolyTrace G f := by
  have hmem := primalMinorMatrix_mem_lovaszPrimalSet hpwr hf
  have hmax := maxEigenvalue_primalMinorMatrix hreg hf
  exact (lovaszTheta_le_maxEigenvalue hmem (primalMinorMatrix_isHermitian G f)).trans_eq hmax

end RatioUpperBoundLovaszTheta

/-! ### 3. Lovász–Hoffman Ratio Bound -/

section LovaszHoffman

/-- On a nonempty `δ`-regular graph with `1 ≤ δ`, the normalized `1`-minor polynomial
`(x - θ_d) / (δ - θ_d)` is feasible in Eq. (2) for `k = 1`. -/
theorem minorPolyOne_isMinorPolyFeasible {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℕ} (hreg : G.IsRegularOfDegree δ)
    (hδ : 1 ≤ δ) :
    let last : Fin (numDistinctEigenvalues G) :=
      ⟨numDistinctEigenvalues G - 1, Nat.sub_lt (one_le_numDistinctEigenvalues G) one_pos⟩
    IsMinorPolyFeasible G 1 (minorPolyOne (δ : ℝ) (distinctEigenvalues G last)) := by
  intro last
  let θd : ℝ := distinctEigenvalues G last
  have hθd_eq : θd = G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ :=
    distinctEigenvalues_last_eq_min G
  have hθd_lt : θd < 0 := by
    rw [hθd_eq, G.adjEigenvalues_def]
    exact G.eigenvalues₀_last_adjMatrix_lt_zero hreg hδ
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr hδ
  have hdenom_pos : 0 < (δ : ℝ) - θd := by linarith
  rw [isMinorPolyFeasible_def]
  refine ⟨natDegree_minorPolyOne_le _ _, ?_, fun i ↦ ?_⟩
  · rw [eval_minorPolyOne, distinctEigenvalues_zero_eq_degree hreg, div_self hdenom_pos.ne']
  · rw [eval_minorPolyOne]
    have hle : i ≤ last := Nat.le_sub_one_of_lt i.isLt
    have hθ_ge : θd ≤ distinctEigenvalues G i := (distinctEigenvalues_strictAnti G).antitone hle
    exact div_nonneg (sub_nonneg.mpr hθ_ge) hdenom_pos.le

/-- On a nonempty graph, the minor-polynomial trace of `minorPolyOne` equals
`hoffmanRatioBound (Fintype.card V) δ θ_d`. -/
theorem minorPolyTrace_minorPolyOne {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ) :
    let last : Fin (numDistinctEigenvalues G) :=
      ⟨numDistinctEigenvalues G - 1, Nat.sub_lt (one_le_numDistinctEigenvalues G) one_pos⟩
    minorPolyTrace G (minorPolyOne (δ : ℝ) (distinctEigenvalues G last)) =
      hoffmanRatioBound (Fintype.card V) δ (distinctEigenvalues G last) := by
  intro last
  set θd : ℝ := distinctEigenvalues G last
  rw [minorPolyTrace_eq_sum]
  simp_rw [eval_minorPolyOne, div_eq_inv_mul, ← mul_assoc, mul_comm _ ((δ : ℝ) - θd)⁻¹,
    mul_assoc, ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_eigenvalueMultiplicity_mul_eq_zero, ← Nat.cast_sum, sum_eigenvalueMultiplicity_eq_card]
  rw [hoffmanRatioBound_def]
  ring

/-- **Lovász–Hoffman ratio bound** via `SimpleGraph.lovaszTheta_le_hoffman_ratio`: on any nonempty
`δ`-regular graph (`1 ≤ δ`), `G.lovaszTheta ≤ hoffmanRatioBound (Fintype.card V) δ θ_d`. -/
theorem lovaszTheta_le_hoffmanRatioBound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℕ} (hreg : G.IsRegularOfDegree δ)
    (hδ : 1 ≤ δ) :
    let last : Fin (numDistinctEigenvalues G) :=
      ⟨numDistinctEigenvalues G - 1, Nat.sub_lt (one_le_numDistinctEigenvalues G) one_pos⟩
    G.lovaszTheta ≤ hoffmanRatioBound (Fintype.card V) δ (distinctEigenvalues G last) := by
  intro last
  have h := G.lovaszTheta_le_hoffman_ratio hreg hδ
  dsimp only at h
  have hθd : distinctEigenvalues G last =
      G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ :=
    distinctEigenvalues_last_eq_min G
  rw [G.adjEigenvalues_def] at hθd
  rw [hoffmanRatioBound_def, hθd]
  exact h.trans_eq (by ring)

/-- **Lovász–Hoffman ratio bound** deduced via the `k = 1` case of the ratio-type bound for
`lovaszTheta`. -/
theorem lovaszTheta_le_hoffmanRatioBound_of_minorPolyOne {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℕ} (hreg : G.IsRegularOfDegree δ)
    (hδ : 1 ≤ δ) :
    let last : Fin (numDistinctEigenvalues G) :=
      ⟨numDistinctEigenvalues G - 1, Nat.sub_lt (one_le_numDistinctEigenvalues G) one_pos⟩
    G.lovaszTheta ≤ hoffmanRatioBound (Fintype.card V) δ (distinctEigenvalues G last) := by
  intro last
  have h1 := lovaszTheta_graphPower_le_minorPolyTrace hreg G.isPartiallyWalkRegular_one
    (minorPolyOne_isMinorPolyFeasible hreg hδ)
  rw [SimpleGraph.graphPower_one, minorPolyTrace_minorPolyOne G δ] at h1
  exact h1

end LovaszHoffman

/-! ### 4. Exact Cycle Graph Evaluations (`C_n`, Odd and Even) -/

section CycleGraphs

/-- The least adjacency eigenvalue of an even cycle `cycleGraph n` (`4 ≤ n`, `Even n`) is `-2`. -/
theorem adjEigenvalues_last_cycleGraph_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (cycleGraph n).adjEigenvalues
      ⟨Fintype.card (Fin n) - 1, by rw [Fintype.card_fin]; omega⟩ = -2 := by
  have _ : NeZero n := ⟨by omega⟩
  let last : Fin (Fintype.card (Fin n)) :=
    ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  have hn3 : 3 ≤ n := by omega
  have hneg2_mem : (-2 : ℝ) ∈ ((cycleGraph n).adjMatrix ℝ).charpoly.roots := by
    rw [SimpleGraph.mem_roots_charpoly_cycleGraph_iff hn3 (-2)]
    obtain ⟨m, hm⟩ := heven
    have h2m : n = 2 * m := by omega
    refine ⟨m, by omega, ?_⟩
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [h2m, show 2 * Real.pi * (m : ℝ) / ((2 * m : ℕ) : ℝ) = Real.pi by
      push_cast; field_simp [hm_ne], Real.cos_pi]
    ring
  have hle : (cycleGraph n).adjEigenvalues last ≤ -2 := by
    rw [(cycleGraph n).roots_charpoly_adjMatrix_real, Multiset.mem_map] at hneg2_mem
    obtain ⟨i, _, hi⟩ := hneg2_mem
    rw [← hi]
    exact (cycleGraph n).adjEigenvalues_antitone (Nat.le_sub_one_of_lt i.isLt)
  have hge : -2 ≤ (cycleGraph n).adjEigenvalues last := by
    have hmem :
        (cycleGraph n).adjEigenvalues last ∈ ((cycleGraph n).adjMatrix ℝ).charpoly.roots :=
      (cycleGraph n).roots_charpoly_adjMatrix_real ▸
        Multiset.mem_map.mpr ⟨last, Finset.mem_univ last, rfl⟩
    rw [SimpleGraph.mem_roots_charpoly_cycleGraph_iff hn3] at hmem
    obtain ⟨j, _, hj⟩ := hmem
    rw [← hj]
    linarith [Real.neg_one_le_cos (2 * Real.pi * (j : ℝ) / (n : ℝ))]
  exact le_antisymm hle hge

/-- For an even cycle `cycleGraph n` (`4 ≤ n`, `Even n`), the independence number is `n / 2`. -/
theorem indepNum_cycleGraph_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (cycleGraph n).indepNum = n / 2 := by
  have _ : NeZero n := ⟨by omega⟩
  have hn3 : 3 ≤ n := by omega
  have hreg : (cycleGraph n).IsRegularOfDegree 2 := SimpleGraph.isRegularOfDegree_cycleGraph hn3
  have hub_real : ((cycleGraph n).indepNum : ℝ) ≤ (n : ℝ) / 2 := by
    have h := (cycleGraph n).indepNum_le_hoffman_ratio hreg (by decide)
    dsimp only at h
    have heig : ((cycleGraph n).isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = -2 := by
      rw [← (cycleGraph n).adjEigenvalues_def]
      exact adjEigenvalues_last_cycleGraph_even hn heven
    rw [heig, Fintype.card_fin] at h
    linarith
  obtain ⟨m, hm⟩ := heven
  have h2m : n = 2 * m := by omega
  have hhalf : n / 2 = m := by omega
  have hub : (cycleGraph n).indepNum ≤ n / 2 := by
    have hcast : ((cycleGraph n).indepNum : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by
      calc ((cycleGraph n).indepNum : ℝ) ≤ (n : ℝ) / 2 := hub_real
        _ = ((n / 2 : ℕ) : ℝ) := by
            rw [hhalf, h2m]
            push_cast
            ring
    exact_mod_cast hcast
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ Even v.val
  have hS_indep : (cycleGraph n).IsIndepSet (S : Set (Fin n)) := by
    intro u hu v hv _hne hadj
    simp only [S, Finset.coe_filter, Finset.mem_univ, true_and] at hu hv
    rw [SimpleGraph.cycleGraph_adj'] at hadj
    have not_odd_diff : ∀ a b : Fin n, Even a.val → Even b.val → (a - b).val ≠ 1 := by
      intro a b ⟨ka, hka⟩ ⟨kb, hkb⟩ hdiff
      rw [Fin.val_sub] at hdiff
      have hev : Even ((n - b.val + a.val) % n) := by
        have hsum_eq : n - b.val + a.val = 2 * (m - kb + ka) := by omega
        rw [hsum_eq, h2m, Nat.mul_mod_mul_left]
        exact ⟨(m - kb + ka) % m, by omega⟩
      rw [hdiff] at hev
      exact Nat.not_even_one hev
    rcases hadj with h1 | h1
    · exact not_odd_diff u v hu hv h1
    · exact not_odd_diff v u hv hu h1
  have hS_card : S.card = n / 2 := by
    rw [hhalf, ← Fintype.card_fin m, ← Finset.card_univ]
    refine (Finset.card_bij (fun (i : Fin m) _ ↦ (⟨2 * i.val, by omega⟩ : Fin n))
      (fun i _ ↦ ?_) (fun a _ b _ hab ↦ ?_) (fun v hv ↦ ?_)).symm
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i.val, by omega⟩
    · simp only [Fin.ext_iff] at hab ⊢
      omega
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨k, hk⟩ := hv
      refine ⟨⟨k, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  exact le_antisymm hub (hS_card ▸ hS_indep.card_le_indepNum)

/-- For an even cycle `cycleGraph n` (`4 ≤ n`, `Even n`), `(cycleGraph n).lovaszTheta = n / 2`. -/
theorem lovaszTheta_cycleGraph_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (cycleGraph n).lovaszTheta = (n : ℝ) / 2 := by
  have _ : NeZero n := ⟨by omega⟩
  have hn3 : 3 ≤ n := by omega
  have hreg : (cycleGraph n).IsRegularOfDegree 2 := SimpleGraph.isRegularOfDegree_cycleGraph hn3
  have hub : (cycleGraph n).lovaszTheta ≤ (n : ℝ) / 2 := by
    have h := (cycleGraph n).lovaszTheta_le_hoffman_ratio hreg (by decide)
    dsimp only at h
    have heig : ((cycleGraph n).isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = -2 := by
      rw [← (cycleGraph n).adjEigenvalues_def]
      exact adjEigenvalues_last_cycleGraph_even hn heven
    rw [heig, Fintype.card_fin] at h
    linarith
  have hlb : (n : ℝ) / 2 ≤ (cycleGraph n).lovaszTheta := by
    have h1 := (cycleGraph n).indepNum_le_lovaszTheta
    rw [indepNum_cycleGraph_even hn heven] at h1
    obtain ⟨m, hm⟩ := heven
    have hcast : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
      have h2m : n = 2 * m := by omega
      have hhalf : n / 2 = m := by omega
      rw [hhalf, h2m]; push_cast; ring
    linarith
  exact le_antisymm hub hlb

/-- For an even cycle `cycleGraph n` (`4 ≤ n`, `Even n`),
`(cycleGraph n).shannonCapacity = n / 2`. -/
theorem shannonCapacity_cycleGraph_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (cycleGraph n).shannonCapacity = (n : ℝ) / 2 := by
  have hlo : (n : ℝ) / 2 ≤ (cycleGraph n).shannonCapacity := by
    have h1 := (cycleGraph n).indepNum_le_shannonCapacity
    rw [indepNum_cycleGraph_even hn heven] at h1
    obtain ⟨m, hm⟩ := heven
    have hcast : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
      have h2m : n = 2 * m := by omega
      have hhalf : n / 2 = m := by omega
      rw [hhalf, h2m]; push_cast; ring
    linarith
  have hhi : (cycleGraph n).shannonCapacity ≤ (n : ℝ) / 2 :=
    (cycleGraph n).shannonCapacity_le_lovaszTheta.trans_eq (lovaszTheta_cycleGraph_even hn heven)
  exact le_antisymm hhi hlo

/-- The least adjacency eigenvalue of an odd cycle `cycleGraph n` (`3 ≤ n`, `Odd n`) is
`-2 * Real.cos (Real.pi / n)`. -/
theorem adjEigenvalues_last_cycleGraph_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (cycleGraph n).adjEigenvalues
      ⟨Fintype.card (Fin n) - 1, by rw [Fintype.card_fin]; omega⟩ =
        -2 * Real.cos (Real.pi / (n : ℝ)) := by
  have _ : NeZero n := ⟨by omega⟩
  let last : Fin (Fintype.card (Fin n)) :=
    ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  let j : ℕ := (n - 1) / 2
  have h2j : 2 * j + 1 = n := by
    obtain ⟨m, hm⟩ := hodd
    dsimp [j]; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hangle : 2 * Real.pi * (j : ℝ) / (n : ℝ) = Real.pi - Real.pi / (n : ℝ) := by
    have hn_eq : (n : ℝ) = 2 * (j : ℝ) + 1 := by exact_mod_cast h2j.symm
    field_simp [hn_pos.ne']
    nlinarith [hn_eq]
  have hcos_eq : 2 * Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ)) =
      -2 * Real.cos (Real.pi / (n : ℝ)) := by
    rw [hangle, Real.cos_pi_sub]
    ring
  have hroot_mem : -2 * Real.cos (Real.pi / (n : ℝ)) ∈
      ((cycleGraph n).adjMatrix ℝ).charpoly.roots := by
    rw [SimpleGraph.mem_roots_charpoly_cycleGraph_iff hn]
    exact ⟨j, by omega, hcos_eq⟩
  have hle : (cycleGraph n).adjEigenvalues last ≤ -2 * Real.cos (Real.pi / (n : ℝ)) := by
    rw [(cycleGraph n).roots_charpoly_adjMatrix_real, Multiset.mem_map] at hroot_mem
    obtain ⟨i, _, hi⟩ := hroot_mem
    rw [← hi]
    exact (cycleGraph n).adjEigenvalues_antitone (Nat.le_sub_one_of_lt i.isLt)
  have hge : -2 * Real.cos (Real.pi / (n : ℝ)) ≤ (cycleGraph n).adjEigenvalues last := by
    have hmem :
        (cycleGraph n).adjEigenvalues last ∈ ((cycleGraph n).adjMatrix ℝ).charpoly.roots :=
      (cycleGraph n).roots_charpoly_adjMatrix_real ▸
        Multiset.mem_map.mpr ⟨last, Finset.mem_univ last, rfl⟩
    rw [SimpleGraph.mem_roots_charpoly_cycleGraph_iff hn] at hmem
    obtain ⟨k, hk, hkeq⟩ := hmem
    have hkj : k ≤ j := by omega
    have hkjR : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hkj
    have hαk : 2 * Real.pi * (k : ℝ) / (n : ℝ) ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, (div_le_iff₀ hn_pos).mpr ?_⟩
      have : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
      nlinarith [Real.pi_pos]
    have hαj : 2 * Real.pi * (j : ℝ) / (n : ℝ) ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, (div_le_iff₀ hn_pos).mpr ?_⟩
      have : (2 : ℝ) * (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * j ≤ n)
      nlinarith [Real.pi_pos]
    have hanti := Real.strictAntiOn_cos.antitoneOn hαk hαj
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkjR (by positivity)) hn_pos.le)
    rw [← hkeq]
    linarith [hcos_eq]
  exact le_antisymm hle hge

private lemma cos_cycleAngle_sub_eq_of_fin_sub_eq_one {n j : ℕ} (hn : 3 ≤ n)
    {u v : Fin n} (huv : (u - v).val = 1) :
    Real.cos (2 * Real.pi * (j : ℝ) * (u.val : ℝ) / (n : ℝ) -
        2 * Real.pi * (j : ℝ) * (v.val : ℝ) / (n : ℝ)) =
      Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Fin.val_sub] at huv
  have hcases : (u.val : ℝ) - (v.val : ℝ) = 1 ∨ (u.val : ℝ) - (v.val : ℝ) = 1 - (n : ℝ) := by
    by_cases hvu : v.val ≤ u.val
    · left
      have hmod : (n - v.val + u.val) % n = u.val - v.val := by
        rw [show n - v.val + u.val = (u.val - v.val) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at huv
      have : (u.val : ℝ) = (v.val : ℝ) + 1 := by exact_mod_cast (by omega : u.val = v.val + 1)
      linarith
    · right
      have hmod : (n - v.val + u.val) % n = n - v.val + u.val :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod] at huv
      have hv_le : v.val ≤ n := v.isLt.le
      have hnat_eq : (n - v.val : ℕ) + u.val = 1 := huv
      have hreal_eq : ((n - v.val : ℕ) : ℝ) + (u.val : ℝ) = 1 := by exact_mod_cast hnat_eq
      rw [Nat.cast_sub hv_le] at hreal_eq
      linarith
  rcases hcases with h1 | h1n
  · have harg : 2 * Real.pi * (j : ℝ) * (u.val : ℝ) / (n : ℝ) -
        2 * Real.pi * (j : ℝ) * (v.val : ℝ) / (n : ℝ) =
        2 * Real.pi * (j : ℝ) / (n : ℝ) := by
      have hfact : 2 * Real.pi * (j : ℝ) * (u.val : ℝ) / (n : ℝ) -
          2 * Real.pi * (j : ℝ) * (v.val : ℝ) / (n : ℝ) =
          (2 * Real.pi * (j : ℝ) / (n : ℝ)) * ((u.val : ℝ) - (v.val : ℝ)) := by ring
      rw [hfact, h1, mul_one]
    rw [harg]
  · have harg : 2 * Real.pi * (j : ℝ) * (u.val : ℝ) / (n : ℝ) -
        2 * Real.pi * (j : ℝ) * (v.val : ℝ) / (n : ℝ) =
        2 * Real.pi * (j : ℝ) / (n : ℝ) + ((-j : ℤ) : ℝ) * (2 * Real.pi) := by
      have hfact : 2 * Real.pi * (j : ℝ) * (u.val : ℝ) / (n : ℝ) -
          2 * Real.pi * (j : ℝ) * (v.val : ℝ) / (n : ℝ) =
          (2 * Real.pi * (j : ℝ) / (n : ℝ)) * ((u.val : ℝ) - (v.val : ℝ)) := by ring
      rw [hfact, h1n]
      push_cast
      field_simp [hn_pos.ne']
      ring
    rw [harg, Real.cos_add_int_mul_two_pi]

/-- Exact Lovász $\vartheta$-number of an odd cycle `cycleGraph n` (`3 ≤ n`, `Odd n`):
`(n : ℝ) * Real.cos (Real.pi / n) / (1 + Real.cos (Real.pi / n))`. -/
theorem lovaszTheta_cycleGraph_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (cycleGraph n).lovaszTheta =
      (n : ℝ) * Real.cos (Real.pi / (n : ℝ)) / (1 + Real.cos (Real.pi / (n : ℝ))) := by
  have _ : NeZero n := ⟨by omega⟩
  have hreg : (cycleGraph n).IsRegularOfDegree 2 := SimpleGraph.isRegularOfDegree_cycleGraph hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < Real.cos (Real.pi / (n : ℝ)) := by
    refine Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos Real.pi_pos hn_pos, Real.pi_pos], ?_⟩
    rw [div_lt_div_iff₀ hn_pos zero_lt_two]
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have h1c_pos : 0 < 1 + Real.cos (Real.pi / (n : ℝ)) := by linarith
  have hub : (cycleGraph n).lovaszTheta ≤
      (n : ℝ) * Real.cos (Real.pi / (n : ℝ)) / (1 + Real.cos (Real.pi / (n : ℝ))) := by
    have h := (cycleGraph n).lovaszTheta_le_hoffman_ratio hreg (by decide)
    dsimp only at h
    have heig : ((cycleGraph n).isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ =
          -2 * Real.cos (Real.pi / (n : ℝ)) := by
      rw [← (cycleGraph n).adjEigenvalues_def]
      exact adjEigenvalues_last_cycleGraph_odd hn hodd
    rw [heig, Fintype.card_fin] at h
    have heq : -(n : ℝ) * (-2 * Real.cos (Real.pi / (n : ℝ))) /
        ((2 : ℝ) - (-2 * Real.cos (Real.pi / (n : ℝ)))) =
        (n : ℝ) * Real.cos (Real.pi / (n : ℝ)) / (1 + Real.cos (Real.pi / (n : ℝ))) := by
      field_simp [h1c_pos.ne']
      ring
    exact h.trans_eq heq
  let j : ℕ := (n - 1) / 2
  have h2j : 2 * j + 1 = n := by
    obtain ⟨m, hm⟩ := hodd
    dsimp [j]; omega
  let c : ℝ := Real.cos (Real.pi / (n : ℝ))
  have h1c_ne : 1 + c ≠ 0 := h1c_pos.ne'
  let a : ℝ := Real.sqrt (c / ((n : ℝ) * (1 + c)))
  let b : ℝ := Real.sqrt (1 / ((n : ℝ) * (1 + c)))
  have ha2 : a ^ 2 = c / ((n : ℝ) * (1 + c)) :=
    Real.sq_sqrt (div_nonneg hc_pos.le (mul_nonneg hn_pos.le h1c_pos.le))
  have hb2 : b ^ 2 = 1 / ((n : ℝ) * (1 + c)) :=
    Real.sq_sqrt (div_nonneg zero_le_one (mul_nonneg hn_pos.le h1c_pos.le))
  let w : Fin n → EuclideanSpace ℝ (Fin 3) := fun u ↦
    WithLp.toLp 2 ![a, b * SimpleGraph.cycleCosVec n j u, b * SimpleGraph.cycleSinVec n j u]
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.gram ℝ w
  have hB_apply : ∀ u v : Fin n, B u v =
      a ^ 2 + b ^ 2 * (SimpleGraph.cycleCosVec n j u * SimpleGraph.cycleCosVec n j v +
        SimpleGraph.cycleSinVec n j u * SimpleGraph.cycleSinVec n j v) := by
    intro u v
    simp only [B, Matrix.gram_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, w,
      Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hB_cos : ∀ u v : Fin n, B u v =
      a ^ 2 + b ^ 2 * Real.cos (2 * Real.pi * (j : ℝ) * (u.val : ℝ) / (n : ℝ) -
        2 * Real.pi * (j : ℝ) * (v.val : ℝ) / (n : ℝ)) := by
    intro u v
    have hc := Real.cos_sub (2 * Real.pi * (j : ℝ) * (u.val : ℝ) / (n : ℝ))
      (2 * Real.pi * (j : ℝ) * (v.val : ℝ) / (n : ℝ))
    rw [hB_apply, SimpleGraph.cycleCosVec_apply, SimpleGraph.cycleCosVec_apply,
      SimpleGraph.cycleSinVec_apply, SimpleGraph.cycleSinVec_apply, hc]
  have hB_mem : B ∈ (cycleGraph n).lovaszThetaSet := by
    rw [SimpleGraph.mem_lovaszThetaSet_iff]
    refine ⟨Matrix.posSemidef_gram ℝ w, ?_, fun u v hadj ↦ ?_⟩
    · simp only [Matrix.trace, Matrix.diag_apply, hB_cos, sub_self, Real.cos_zero, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ha2, hb2]
      field_simp [hn_pos.ne', h1c_ne]
      ring
    · have hcos_j : Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ)) = -c := by
        have hangle : 2 * Real.pi * (j : ℝ) / (n : ℝ) = Real.pi - Real.pi / (n : ℝ) := by
          have hn_eq : (n : ℝ) = 2 * (j : ℝ) + 1 := by exact_mod_cast h2j.symm
          field_simp [hn_pos.ne']
          nlinarith [hn_eq]
        rw [hangle, Real.cos_pi_sub]
      rw [SimpleGraph.cycleGraph_adj'] at hadj
      have hcos_uv : Real.cos (2 * Real.pi * (j : ℝ) * (u.val : ℝ) / (n : ℝ) -
          2 * Real.pi * (j : ℝ) * (v.val : ℝ) / (n : ℝ)) = -c := by
        rcases hadj with h1 | h1
        · rw [cos_cycleAngle_sub_eq_of_fin_sub_eq_one hn h1, hcos_j]
        · rw [← Real.cos_neg, neg_sub, cos_cycleAngle_sub_eq_of_fin_sub_eq_one hn h1, hcos_j]
      rw [hB_cos, hcos_uv, ha2, hb2]
      field_simp [hn_pos.ne', h1c_ne]
      ring
  have hcos_sum : ∑ u : Fin n, SimpleGraph.cycleCosVec n j u = 0 := by
    have hj_pos : j ≠ 0 := by dsimp [j]; omega
    have hdot := SimpleGraph.dotProduct_cycleCosVec (n := n) (by omega) (j := 0) (k := j)
      (by omega) (by omega)
    simp only [SimpleGraph.cycleCosVec_zero, dotProduct, one_mul, hj_pos.symm, ↓reduceIte] at hdot
    exact hdot
  have hsin_sum : ∑ u : Fin n, SimpleGraph.cycleSinVec n j u = 0 := by
    have hdot := SimpleGraph.dotProduct_cycleCosVec_cycleSinVec (n := n) (by omega) 0 j
    simp only [SimpleGraph.cycleCosVec_zero, dotProduct, one_mul] at hdot
    exact hdot
  have hB_sum : ∑ u : Fin n, ∑ v : Fin n, B u v =
      (n : ℝ) * Real.cos (Real.pi / (n : ℝ)) / (1 + Real.cos (Real.pi / (n : ℝ))) := by
    simp_rw [hB_apply, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, hcos_sum, hsin_sum, mul_zero, Finset.sum_const_zero, add_zero, mul_zero,
      add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ha2]
    dsimp [c]
    field_simp [hn_pos.ne', h1c_pos.ne']
  exact le_antisymm hub (hB_sum ▸ SimpleGraph.sum_le_lovaszTheta hB_mem)

end CycleGraphs

/-! ### 5. Combined Capacity Sandwich Corollary Eq. (11) -/

section CapacitySandwich

/-- Combined sandwich for `k`-partially walk-regular regular graphs:
`α_k(G) ≤ Θ(G^k) ≤ ϑ(G^k) ≤ tr(f(A))` for every `k`-minor feasible polynomial `f`. -/
theorem distIndepNum_le_shannonCapacity_le_lovaszTheta_le_minorPolyTrace {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {k δ : ℕ}
    (hreg : G.IsRegularOfDegree δ) (hpwr : G.IsPartiallyWalkRegular k) {f : ℝ[X]}
    (hf : IsMinorPolyFeasible G k f) :
    (G.distIndepNum k : ℝ) ≤ (G.graphPower k).shannonCapacity ∧
      (G.graphPower k).shannonCapacity ≤ (G.graphPower k).lovaszTheta ∧
      (G.graphPower k).lovaszTheta ≤ minorPolyTrace G f := by
  refine ⟨?_, (G.graphPower k).shannonCapacity_le_lovaszTheta,
    lovaszTheta_graphPower_le_minorPolyTrace hreg hpwr hf⟩
  rw [SimpleGraph.distIndepNum_def]
  exact (G.graphPower k).indepNum_le_shannonCapacity

end CapacitySandwich

/-! ### 6. Lovász–Hoffman Equality for Strongly Regular Graphs -/

section StronglyRegularEquality

/-- **Schrijver / Lovász equality for strongly regular graphs**: for any strongly regular graph
`G.IsSRGWith n k ℓ μ` with `0 < μ` and `k + 1 < n`,
`G.lovaszTheta = hoffmanRatioBound n k (srgEigNeg k ℓ μ)`. -/
theorem isSRGWith_lovaszTheta_eq_hoffmanRatio {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) :
    G.lovaszTheta = hoffmanRatioBound n k (SimpleGraph.srgEigNeg k ℓ μ) := by
  classical
  have _ : Nonempty V := (hG.connected hμ hkn).nonempty
  have hreg : G.IsRegularOfDegree k := fun v ↦ hG.regular v
  have hk_pos : 0 < k := hG.k_pos hμ hkn
  have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard : Fintype.card V = n := hG.card
  let s : ℝ := SimpleGraph.srgEigNeg k ℓ μ
  have hthree := hG.hasThreeEigenvalues hμ hkn
  have hs_mem : s ∈ G.spectrumMultiset := hthree.mem_θ₂
  have hlast_eq : G.adjEigenvalues
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = s := by
    let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    have hle : G.adjEigenvalues last ≤ s := by
      rw [G.spectrumMultiset_eq_map_adjEigenvalues, Multiset.mem_map] at hs_mem
      obtain ⟨i, _, hi⟩ := hs_mem
      rw [← hi]
      exact G.adjEigenvalues_antitone (Nat.le_sub_one_of_lt i.isLt)
    have hge : s ≤ G.adjEigenvalues last := by
      have hmem : G.adjEigenvalues last ∈ G.spectrumMultiset :=
        G.spectrumMultiset_eq_map_adjEigenvalues ▸
          Multiset.mem_map.mpr ⟨last, Finset.mem_univ last, rfl⟩
      rcases hthree.mem_spectrum_imp _ hmem with h0 | h1 | h2
      · rw [h0]; exact (hthree.lt_left.trans hthree.lt_right).le
      · rw [h1]; exact hthree.lt_left.le
      · rw [h2]
    exact le_antisymm hle hge
  have hs_neg : s < 0 := by
    rw [← hlast_eq, G.adjEigenvalues_def]
    exact G.eigenvalues₀_last_adjMatrix_lt_zero hreg hk_pos
  have hns_pos : 0 < -s := neg_pos.mpr hs_neg
  have hks_pos : 0 < (k : ℝ) - s := by linarith
  have hub : G.lovaszTheta ≤ hoffmanRatioBound n k s := by
    have h := G.lovaszTheta_le_hoffman_ratio hreg hk_pos
    dsimp only at h
    have heig : (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = s := by
      rw [← G.adjEigenvalues_def]
      exact hlast_eq
    rw [heig, hcard] at h
    rw [hoffmanRatioBound_def]
    exact h.trans_eq (by ring)
  let ms : ℕ := G.eigenvalueMultiplicity s
  have hms_pos : 0 < ms := hthree.eigenvalueMultiplicity_θ₂_pos
  have hms_posR : (0 : ℝ) < (ms : ℝ) := Nat.cast_pos.mpr hms_pos
  let α : ℝ := (-s) / ((k : ℝ) - s)
  let β : ℝ := (k : ℝ) / ((ms : ℝ) * ((k : ℝ) - s))
  let Ek : Matrix V V ℝ := G.spectralProj (k : ℝ)
  let Es : Matrix V V ℝ := G.spectralProj s
  let B : Matrix V V ℝ := α • Ek + β • Es
  have hEk_eq : Ek = (1 / (n : ℝ)) • Matrix.of (fun _ _ : V ↦ (1 : ℝ)) :=
    hG.spectralProj_k hμ hkn
  have hEk_tr : Ek.trace = 1 := by
    dsimp [Ek]
    rw [G.trace_spectralProj_eq_count_roots (k : ℝ), ← G.spectrumMultiset_def,
      G.count_spectrumMultiset_eq_eigenvalueMultiplicity, hG.eigenvalueMultiplicity_k hμ hkn,
      Nat.cast_one]
  have hEs_tr : Es.trace = (ms : ℝ) := by
    dsimp [Es, ms]
    rw [G.trace_spectralProj_eq_count_roots s, ← G.spectrumMultiset_def,
      G.count_spectrumMultiset_eq_eigenvalueMultiplicity]
  have hB_mem : B ∈ G.lovaszThetaSet := by
    rw [SimpleGraph.mem_lovaszThetaSet_iff]
    refine ⟨?_, ?_, fun u v hadj ↦ ?_⟩
    · refine ((spectralProj_posSemidef G (k : ℝ)).smul ?_).add
        ((spectralProj_posSemidef G s).smul ?_)
      · exact div_nonneg hns_pos.le hks_pos.le
      · exact div_nonneg hk_posR.le (mul_nonneg hms_posR.le hks_pos.le)
    · simp only [B, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hEk_tr, hEs_tr, α, β]
      field_simp [hms_posR.ne', hks_pos.ne']
      ring
    · have hEk_uv : Ek u v = 1 / (n : ℝ) := by simp [hEk_eq]
      have hEs_uv : Es u v = ((ms : ℝ) / (n : ℝ)) * (s / (k : ℝ)) :=
        hG.spectralProj_apply_of_adj hμ hkn (Or.inr rfl) hadj
      simp only [B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hEk_uv, hEs_uv, α, β]
      field_simp [hk_posR.ne', hn_posR.ne', hms_posR.ne', hks_pos.ne']
      ring
  have hEk_sum : ∑ u : V, ∑ v : V, Ek u v = (n : ℝ) := by
    simp only [hEk_eq, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, hcard, nsmul_eq_mul]
    field_simp [hn_posR.ne']
  have hEs_sum : ∑ u : V, ∑ v : V, Es u v = 0 := by
    have hks_ne : (k : ℝ) ≠ s := (hthree.lt_left.trans hthree.lt_right).ne'
    have hmul : Ek * Es = 0 := G.spectralProj_mul_spectralProj_of_ne hks_ne
    rw [hEk_eq, Matrix.smul_mul] at hmul
    have hJEs : Matrix.of (fun _ _ : V ↦ (1 : ℝ)) * Es = 0 :=
      (smul_eq_zero.mp hmul).resolve_left (one_div_ne_zero hn_posR.ne')
    have hcol : ∀ v : V, ∑ u : V, Es u v = 0 := fun v ↦ by
      obtain ⟨u₀⟩ := ‹Nonempty V›
      have h0 := congrArg (fun M : Matrix V V ℝ ↦ M u₀ v) hJEs
      simpa [Matrix.mul_apply] using h0
    have hcomm : (∑ u : V, ∑ v : V, Es u v) = ∑ v : V, ∑ u : V, Es u v := Finset.sum_comm
    rw [hcomm]
    exact Finset.sum_eq_zero fun v _ ↦ hcol v
  have hB_sum : ∑ u : V, ∑ v : V, B u v = hoffmanRatioBound n k s := by
    simp only [B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hEk_sum, hEs_sum, mul_zero, add_zero, α, hoffmanRatioBound_def]
    ring
  exact le_antisymm hub (hB_sum ▸ SimpleGraph.sum_le_lovaszTheta hB_mem)

end StronglyRegularEquality

end Papers.arxiv_2510_16151
