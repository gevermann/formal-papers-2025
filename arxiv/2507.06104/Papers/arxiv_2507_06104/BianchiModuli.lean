module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bruno, Gabriele Peluso, "Moduli
   space of spin connections on three-dimensional homogeneous spaces", arXiv:2507.06104 (v1),
   https://arxiv.org/abs/2507.06104. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2507_06104.PolarConeQuotient
public import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
/-!
# Bianchi Moduli Stratification and Global $\mathbb{R}^6$ Homeomorphism
Formalizes the rank and discriminant filtrations, the global cone-gluing homeomorphism
$M(3, \mathbb{R}) / \mathrm{SO}(3) \simeqₜ \mathrm{Sym}_0(\mathbb{R}^3) \times \mathbb{R}$, the
stratum-preserving isomorphism, the sign-erratum counterexample on $\mathrm{min}(A)$, and the
homeomorphism to $\mathbb{R}^6$ under standard Lean axioms.
## Main declarations
* `tracelessSymmSubmodule3`, `tracelessSymmCLE`, `finrank_tracelessSymmSubmodule3`,
  `tracelessSymmProdRealCLE`, `minEigenvalue3`, `quotientRank`, `moduliStratum`,
  `paperMinCoeff`, `charPolySecondCoeff`.
* `symStratum`, `posConeChartEquiv`, `negConeChartEquiv`, `bianchiChartLift`,
  `bianchiModuliHomeomorph`, `bianchiModuliHomeomorph_image_stratum`,
  `bianchiModuliHomeomorphFin6`, `bianchiModuliChartedSpace`,
  `contractibleSpace_matrixQuotientSO3`.
## Source correspondence
`arXiv:2507.06104v1`, Section 3 (`paper.tex`, lines 291–365).
In `paper.tex` lines 296 and 303, $\mathrm{min}(A) = \frac{1}{2}(\mathrm{tr}(A^2) -$
$(\mathrm{tr} A)^2)$ has the opposite sign to the second characteristic-polynomial coefficient
used in lines 347 and 350; see `paperMinCoeff_stratum_one_eq_zero_iff`,
`exists_rank_one_posSemidef_not_paperMinCoeff_eq`, and `Papers/arxiv_2507_06104/README.md`.
-/
public section
noncomputable section
namespace Papers.arxiv_2507_06104
open Matrix Polynomial
open scoped MatrixOrder RealInnerProductSpace Topology

private abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ
private abbrev O3 := Matrix.orthogonalGroup (Fin 3) ℝ

/-! ### 1. Traceless symmetric $3 \times 3$ matrices and minimum eigenvalue -/

/-- The $5$-dimensional subspace $\mathrm{Sym}_0(\mathbb{R}^3)$ of traceless symmetric
$3 \times 3$ real matrices. -/
def tracelessSymmSubmodule3 : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {A | A.IsSymm ∧ A.trace = 0}
  zero_mem' := ⟨isSymm_zero, trace_zero _ _⟩
  add_mem' {A B} hA hB := ⟨hA.1.add hB.1, by rw [trace_add, hA.2, hB.2, add_zero]⟩
  smul_mem' c {A} hA := ⟨hA.1.smul c, by rw [trace_smul, hA.2, smul_zero]⟩

@[simp, grind =] theorem mem_tracelessSymmSubmodule3_iff {A : Matrix (Fin 3) (Fin 3) ℝ} :
    A ∈ tracelessSymmSubmodule3 ↔ A.IsSymm ∧ A.trace = 0 := Iff.rfl

theorem tracelessSymmSubmodule3.isSymm (A : tracelessSymmSubmodule3) : A.1.IsSymm :=
  (mem_tracelessSymmSubmodule3_iff.mp A.2).1

theorem tracelessSymmSubmodule3.trace_eq_zero (A : tracelessSymmSubmodule3) : A.1.trace = 0 :=
  (mem_tracelessSymmSubmodule3_iff.mp A.2).2

private lemma continuous_tracelessSymm_val :
    Continuous (fun A : tracelessSymmSubmodule3 ↦ (A : M3)) :=
  continuous_subtype_val

private def mkTraceless3 (v : Fin 5 → ℝ) : M3 :=
  !![v 0, v 2, v 3; v 2, v 1, v 4; v 3, v 4, -v 0 - v 1]

private lemma mkTraceless3_mem (v : Fin 5 → ℝ) : mkTraceless3 v ∈ tracelessSymmSubmodule3 := by
  refine mem_tracelessSymmSubmodule3_iff.mpr ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · simp [mkTraceless3, trace, Fin.sum_univ_three]

/-- Explicit continuous linear equivalence
$\mathrm{Sym}_0(\mathbb{R}^3) \simeq_L \mathbb{R}^5$. -/
def tracelessSymmCLE : tracelessSymmSubmodule3 ≃L[ℝ] EuclideanSpace ℝ (Fin 5) where
  toFun A := WithLp.toLp 2 ![A.1 0 0, A.1 1 1, A.1 0 1, A.1 0 2, A.1 1 2]
  map_add' A B := by ext i; fin_cases i <;> simp
  map_smul' c A := by ext i; fin_cases i <;> simp
  invFun v := ⟨mkTraceless3 v.ofLp, mkTraceless3_mem v.ofLp⟩
  left_inv A := Subtype.ext <| by
    have hsym := tracelessSymmSubmodule3.isSymm A
    have htr : A.1 0 0 + A.1 1 1 + A.1 2 2 = 0 := by
      simpa [trace, Fin.sum_univ_three] using tracelessSymmSubmodule3.trace_eq_zero A
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mkTraceless3, ← hsym.apply 0 1, ← hsym.apply 0 2, ← hsym.apply 1 2]
    linarith
  right_inv v := by ext i; fin_cases i <;> simp [mkTraceless3]
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    have he (a b : Fin 3) : Continuous fun A : tracelessSymmSubmodule3 ↦ A.1 a b :=
      continuous_tracelessSymm_val.matrix_elem a b
    fin_cases i <;> exact he _ _
  continuous_invFun := by
    have hv (k : Fin 5) : Continuous fun v : EuclideanSpace ℝ (Fin 5) ↦ v.ofLp k :=
      (continuous_apply k).comp (PiLp.continuous_ofLp 2 _)
    refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
    fin_cases i <;> fin_cases j <;> simp only [mkTraceless3] <;>
      first | exact hv _ | exact (hv 0).neg.sub (hv 1)

/-- Explicit continuous linear equivalence $(\mathrm{Sym}_0(\mathbb{R}^3) \times \mathbb{R})
\simeq_L \mathbb{R}^6$. -/
def tracelessSymmProdRealCLE :
    (tracelessSymmSubmodule3 × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 6) where
  toFun p := WithLp.toLp 2 ![p.1.1 0 0, p.1.1 1 1, p.1.1 0 1, p.1.1 0 2, p.1.1 1 2, p.2]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  invFun v := (⟨mkTraceless3 (fun k ↦ v.ofLp k.castSucc), mkTraceless3_mem _⟩, v.ofLp 5)
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) rfl
    have hsym := tracelessSymmSubmodule3.isSymm p.1
    have htr : p.1.1 0 0 + p.1.1 1 1 + p.1.1 2 2 = 0 := by
      simpa [trace, Fin.sum_univ_three] using tracelessSymmSubmodule3.trace_eq_zero p.1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mkTraceless3, ← hsym.apply 0 1, ← hsym.apply 0 2, ← hsym.apply 1 2]
    linarith
  right_inv v := by ext i; fin_cases i <;> simp [mkTraceless3]
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    have hf : Continuous fun p : tracelessSymmSubmodule3 × ℝ ↦ p.1 := continuous_fst
    have he (a b : Fin 3) : Continuous fun p : tracelessSymmSubmodule3 × ℝ ↦ p.1.1 a b :=
      (continuous_tracelessSymm_val.comp hf).matrix_elem a b
    fin_cases i <;> first | exact he _ _ | exact continuous_snd
  continuous_invFun := by
    have hv (k : Fin 6) : Continuous fun v : EuclideanSpace ℝ (Fin 6) ↦ v.ofLp k :=
      (continuous_apply k).comp (PiLp.continuous_ofLp 2 _)
    refine Continuous.prodMk (Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _) (hv 5)
    fin_cases i <;> fin_cases j <;> simp only [mkTraceless3] <;>
      first | exact hv _ | exact (hv 0).neg.sub (hv 1)

/-- The space $\mathrm{Sym}_0(\mathbb{R}^3)$ has real dimension $5$. -/
theorem finrank_tracelessSymmSubmodule3 : Module.finrank ℝ tracelessSymmSubmodule3 = 5 := by
  have h6 : Module.finrank ℝ (tracelessSymmSubmodule3 × ℝ) = 6 := by
    rw [tracelessSymmProdRealCLE.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have hfin : Module.Finite ℝ (tracelessSymmSubmodule3 × ℝ) :=
    Module.Finite.equiv tracelessSymmProdRealCLE.symm.toLinearEquiv
  have hf1 : Module.Finite ℝ tracelessSymmSubmodule3 :=
    Module.Finite.of_surjective (LinearMap.fst ℝ tracelessSymmSubmodule3 ℝ) Prod.fst_surjective
  rw [Module.finrank_prod] at h6; simp at h6; omega

/-- The smallest eigenvalue of a symmetric $3 \times 3$ real matrix. -/
def minEigenvalue3 (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsSymm) : ℝ :=
  (isHermitian_iff_isSymm.mpr hA).eigenvalues₀ ⟨2, by decide⟩

theorem minEigenvalue3_def (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsSymm) :
    minEigenvalue3 A hA = (isHermitian_iff_isSymm.mpr hA).eigenvalues₀ ⟨2, by decide⟩ := by rfl

private def eig3 (A : M3) (hA : A.IsSymm) (k : Fin 3) : ℝ :=
  (isHermitian_iff_isSymm.mpr hA).eigenvalues₀ (finCongr (Fintype.card_fin 3).symm k)

private lemma eig3_two (A : M3) (hA : A.IsSymm) : eig3 A hA 2 = minEigenvalue3 A hA := by
  rfl

private lemma eig3_antitone {A : M3} (hA : A.IsSymm) : Antitone (eig3 A hA) :=
  fun _ _ hij ↦ (isHermitian_iff_isSymm.mpr hA).eigenvalues₀_antitone hij

private lemma eig3_equiv (A : M3) (hA : A.IsSymm) :
    ∃ e : Fin 3 ≃ Fin 3, ∀ k : Fin 3,
      (isHermitian_iff_isSymm.mpr hA).eigenvalues (e k) = eig3 A hA k := by
  let hH := isHermitian_iff_isSymm.mpr hA
  let e₀ := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))
  let c := finCongr (Fintype.card_fin 3).symm
  exact ⟨c.trans e₀, fun k ↦ hH.eigenvalues_apply_equivOfCardEq (c k)⟩

private lemma trace_eq_sum_eig3 {A : M3} (hA : A.IsSymm) :
    A.trace = eig3 A hA 0 + eig3 A hA 1 + eig3 A hA 2 := by
  obtain ⟨e, he⟩ := eig3_equiv A hA
  rw [(isHermitian_iff_isSymm.mpr hA).trace_eq_sum_eigenvalues, ← e.sum_comp]
  simp [he, Fin.sum_univ_three]

private lemma det_eq_prod_eig3 {A : M3} (hA : A.IsSymm) :
    A.det = eig3 A hA 0 * eig3 A hA 1 * eig3 A hA 2 := by
  obtain ⟨e, he⟩ := eig3_equiv A hA
  rw [(isHermitian_iff_isSymm.mpr hA).det_eq_prod_eigenvalues, ← e.prod_comp]
  simp [he, Fin.prod_univ_three, mul_assoc]

private lemma trace_sq_eq_sum_sq_eig3 {A : M3} (hA : A.IsSymm) :
    (A ^ 2).trace = (eig3 A hA 0) ^ 2 + (eig3 A hA 1) ^ 2 + (eig3 A hA 2) ^ 2 := by
  let hH := isHermitian_iff_isSymm.mpr hA; let V : O3 := hH.eigenvectorUnitary
  have hspec : A = V.1 * diagonal hH.eigenvalues * (V⁻¹ : O3).1 := by
    simpa [V, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hinv : (V⁻¹ : O3).1 * V.1 = 1 := congrArg (·.1) (inv_mul_cancel V)
  have hA2 : A ^ 2 = V.1 * diagonal (fun i ↦ (hH.eigenvalues i) ^ 2) * (V⁻¹ : O3).1 := by
    calc A ^ 2 = A * A := sq A
      _ = (V.1 * diagonal hH.eigenvalues * (V⁻¹ : O3).1) *
            (V.1 * diagonal hH.eigenvalues * (V⁻¹ : O3).1) := by conv_lhs => rw [hspec]
      _ = V.1 * diagonal hH.eigenvalues * ((V⁻¹ : O3).1 * V.1) *
            diagonal hH.eigenvalues * (V⁻¹ : O3).1 := by simp only [Matrix.mul_assoc]
      _ = V.1 * (diagonal hH.eigenvalues * diagonal hH.eigenvalues) * (V⁻¹ : O3).1 := by
            rw [hinv, Matrix.mul_one, Matrix.mul_assoc V.1]
      _ = _ := by rw [diagonal_mul_diagonal]; simp only [sq]
  obtain ⟨e, he⟩ := eig3_equiv A hA
  rw [hA2, trace_mul_cycle, hinv, Matrix.one_mul, trace_diagonal, ← e.sum_comp]
  simp [he, Fin.sum_univ_three]

private lemma eig3_smul_one (c : ℝ) (k : Fin 3) :
    eig3 (c • (1 : M3)) ((isSymm_one : (1 : M3).IsSymm).smul c) k = c := by
  let hH := isHermitian_iff_isSymm.mpr ((isSymm_one : (1 : M3).IsSymm).smul c)
  have hall : ∀ i : Fin 3, hH.eigenvalues i = c := fun i ↦ by
    have hv := hH.mulVec_eigenvectorBasis i
    have hne : (hH.eigenvectorBasis i : Fin 3 → ℝ) ≠ 0 := by
      intro h0; have hn := hH.eigenvectorBasis.orthonormal.1 i
      have h0' : hH.eigenvectorBasis i = 0 := by ext j; exact congrFun h0 j
      rw [h0', norm_zero] at hn; norm_num at hn
    have hsm : (c • (1 : M3)) *ᵥ (hH.eigenvectorBasis i) = c • (hH.eigenvectorBasis i) := by
      rw [smul_mulVec, one_mulVec]
    rw [hsm] at hv; obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    exact mul_right_cancel₀ hj (by simpa [mul_comm] using (congrFun hv j).symm)
  obtain ⟨e, he⟩ := eig3_equiv (c • (1 : M3)) ((isSymm_one : (1 : M3).IsSymm).smul c)
  rw [← he k, hall]

private lemma eig3_add_smul_one {A : M3} (hA : A.IsSymm) (c : ℝ) (k : Fin 3) :
    eig3 (A + c • 1) (hA.add ((isSymm_one : (1 : M3).IsSymm).smul c)) k = eig3 A hA k + c := by
  let hHA := isHermitian_iff_isSymm.mpr hA
  let hHc := isHermitian_iff_isSymm.mpr ((isSymm_one : (1 : M3).IsSymm).smul c)
  let kc := finCongr (Fintype.card_fin 3).symm k
  have hk1 : (kc : ℕ) + (⟨0, by decide⟩ : Fin (Fintype.card (Fin 3))) ≤ kc := by simp
  have hk2 : (kc : ℕ) + Fintype.card (Fin 3) ≤
      kc + (⟨2, by decide⟩ : Fin (Fintype.card (Fin 3))) + 1 := by
    have hlt : (kc : ℕ) < Fintype.card (Fin 3) := kc.isLt
    simp only [Fintype.card_fin] at hlt ⊢; omega
  have hle1 := hHA.eigenvalues₀_add_le hHc hk1
  have hle2 := hHA.le_eigenvalues₀_add hHc hk2
  have hc0 : hHc.eigenvalues₀ ⟨0, by decide⟩ = c := eig3_smul_one c 0
  have hc2 : hHc.eigenvalues₀ ⟨2, by decide⟩ = c := eig3_smul_one c 2
  rw [hc0] at hle1; rw [hc2] at hle2
  exact le_antisymm hle1 hle2

private lemma posSemidef_iff_minEigenvalue3_nonneg {A : M3} (hA : A.IsSymm) :
    A.PosSemidef ↔ 0 ≤ minEigenvalue3 A hA := by
  let hH := isHermitian_iff_isSymm.mpr hA
  refine ⟨fun hP ↦ hP.eigenvalues₀_nonneg _,
    fun hmin ↦ hH.posSemidef_iff_eigenvalues_nonneg.mpr ?_⟩
  obtain ⟨e, he⟩ := eig3_equiv A hA; intro i
  obtain ⟨k, rfl⟩ := e.surjective i; change 0 ≤ hH.eigenvalues (e k); rw [he]
  exact hmin.trans (eig3_antitone hA (Fin.le_last k))

/-- For $A \in \mathrm{Sym}_0(\mathbb{R}^3)$, the minimum eigenvalue $\mu_A$ is non-positive. -/
theorem minEigenvalue3_nonpos_of_trace_eq_zero (A : tracelessSymmSubmodule3) :
    minEigenvalue3 A.1 (tracelessSymmSubmodule3.isSymm A) ≤ 0 := by
  have htr := trace_eq_sum_eig3 (tracelessSymmSubmodule3.isSymm A)
  rw [tracelessSymmSubmodule3.trace_eq_zero A] at htr
  have h1 := eig3_antitone (tracelessSymmSubmodule3.isSymm A) (show (1 : Fin 3) ≤ 2 by decide)
  have h0 := eig3_antitone (tracelessSymmSubmodule3.isSymm A) (show (0 : Fin 3) ≤ 1 by decide)
  rw [← eig3_two]; linarith

/-- The minimum eigenvalue of a positive semidefinite $3 \times 3$ matrix is non-negative. -/
theorem minEigenvalue3_nonneg_of_posSemidef {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : P.PosSemidef) :
    0 ≤ minEigenvalue3 P (isHermitian_iff_isSymm.mp hP.isHermitian) :=
  hP.eigenvalues₀_nonneg _

/-- Continuity of the minimum eigenvalue on symmetric $3 \times 3$ matrices. -/
theorem continuous_minEigenvalue3_symm :
    Continuous (fun A : {A : Matrix (Fin 3) (Fin 3) ℝ // A.IsSymm} ↦ minEigenvalue3 A.1 A.2) := by
  have hcont : Continuous (fun A : {A : M3 // A.IsHermitian} ↦
      A.2.eigenvalues₀ ⟨2, by decide⟩) :=
    (continuous_apply (⟨2, by decide⟩ : Fin (Fintype.card (Fin 3)))).comp
      (Matrix.continuous_eigenvalues₀ (n := Fin 3) (𝕜 := ℝ))
  exact hcont.comp (Continuous.subtype_mk continuous_subtype_val _)

/-- Continuity of the minimum eigenvalue on $\mathrm{Sym}_0(\mathbb{R}^3)$. -/
theorem continuous_minEigenvalue3_traceless :
    Continuous (fun A : tracelessSymmSubmodule3 ↦
      minEigenvalue3 A.1 (tracelessSymmSubmodule3.isSymm A)) :=
  continuous_minEigenvalue3_symm.comp
    (Continuous.subtype_mk continuous_tracelessSymm_val tracelessSymmSubmodule3.isSymm)

/-! ### 2. Rank/discriminant filtrations and $\mathrm{min}(A)$ sign erratum -/

/-- Matrix rank descended to $M(3, \mathbb{R}) / \mathrm{SO}(3)$. -/
def quotientRank : MatrixQuotientSO3 → ℕ :=
  Quotient.lift Matrix.rank fun _ _ ⟨O, h⟩ ↦ h ▸ rank_smul_specialOrthogonal O _

theorem quotientRank_def (q : MatrixQuotientSO3) :
    quotientRank q = Quotient.lift Matrix.rank
      (fun _ b h ↦ by obtain ⟨O, rfl⟩ := h; exact rank_smul_specialOrthogonal O b) q := by
  rfl

@[simp] theorem quotientRank_mk (M : Matrix (Fin 3) (Fin 3) ℝ) :
    quotientRank ⟦M⟧ = M.rank := by rfl

/-- The rank filtration
$M_n = \{[P] \in M(3, \mathbb{R}) / \mathrm{SO}(3) \mid \mathrm{rk}(P) \le n\}$. -/
def moduliStratum (n : ℕ) : Set MatrixQuotientSO3 := {q | quotientRank q ≤ n}

theorem moduliStratum_def (n : ℕ) : moduliStratum n = {q | quotientRank q ≤ n} := by rfl

@[simp, grind =] theorem mem_moduliStratum_iff {n : ℕ} {q : MatrixQuotientSO3} :
    q ∈ moduliStratum n ↔ quotientRank q ≤ n := Iff.rfl

theorem moduliStratum_mono {m n : ℕ} (h : m ≤ n) : moduliStratum m ⊆ moduliStratum n :=
  fun _ hq ↦ hq.trans h

/-- Literal signed second invariant $\frac{1}{2}(\mathrm{tr}(A^2) - (\mathrm{tr} A)^2)$ on
$3 \times 3$ real matrices. -/
def paperMinCoeff (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ((A ^ 2).trace - A.trace ^ 2) / 2

theorem paperMinCoeff_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    paperMinCoeff A = ((A ^ 2).trace - A.trace ^ 2) / 2 := by rfl

/-- Second characteristic-polynomial coefficient
$\frac{1}{2}((\mathrm{tr} A)^2 - \mathrm{tr}(A^2))$. -/
def charPolySecondCoeff (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := (A.trace ^ 2 - (A ^ 2).trace) / 2

theorem charPolySecondCoeff_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    charPolySecondCoeff A = (A.trace ^ 2 - (A ^ 2).trace) / 2 := by rfl

/-- `charPolySecondCoeff A` equals the linear coefficient of $\det(X I_3 - A)$. -/
theorem charPolySecondCoeff_eq_coeff_charpoly (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.charpoly.coeff 1 = charPolySecondCoeff A := by
  rw [Matrix.charpoly, Matrix.charmatrix, det_fin_three, charPolySecondCoeff_def]
  simp [sq, trace, Fin.sum_univ_three, Matrix.mul_apply, sub_eq_add_neg, add_mul, mul_add]
  ring

/-- For symmetric $A$, `charPolySecondCoeff A` is the second elementary symmetric polynomial
of its eigenvalues. -/
theorem charPolySecondCoeff_eq_esymm2_eigenvalues {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    let hH := isHermitian_iff_isSymm.mpr hA
    charPolySecondCoeff A = hH.eigenvalues 0 * hH.eigenvalues 1 +
      hH.eigenvalues 1 * hH.eigenvalues 2 + hH.eigenvalues 2 * hH.eigenvalues 0 := by
  intro hH
  have htr : A.trace = hH.eigenvalues 0 + hH.eigenvalues 1 + hH.eigenvalues 2 := by
    simpa [Fin.sum_univ_three] using hH.trace_eq_sum_eigenvalues
  obtain ⟨e, he⟩ := eig3_equiv A hA
  have hsq : (A ^ 2).trace =
      (hH.eigenvalues 0) ^ 2 + (hH.eigenvalues 1) ^ 2 + (hH.eigenvalues 2) ^ 2 := by
    have hs : ∑ i : Fin 3, (hH.eigenvalues i) ^ 2 = ∑ k : Fin 3, (eig3 A hA k) ^ 2 := by
      rw [← e.sum_comp (fun i ↦ (hH.eigenvalues i) ^ 2)]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [he k]
    simp only [Fin.sum_univ_three] at hs
    linarith [trace_sq_eq_sum_sq_eig3 hA]
  rw [charPolySecondCoeff_def, htr, hsq]; ring

private lemma charPolySecondCoeff_eq_esymm2_eig3 {A : M3} (hA : A.IsSymm) :
    charPolySecondCoeff A = eig3 A hA 0 * eig3 A hA 1 +
      eig3 A hA 1 * eig3 A hA 2 + eig3 A hA 2 * eig3 A hA 0 := by
  rw [charPolySecondCoeff_def, trace_eq_sum_eig3 hA, trace_sq_eq_sum_sq_eig3 hA]; ring

/-- With the literal sign of `paperMinCoeff`, $27(\det A)^2 = -4(\mathrm{min}(A))^3$ on
$\mathrm{Sym}_0(\mathbb{R}^3)$ collapses to $A = 0$ (see `README.md`). -/
theorem paperMinCoeff_stratum_one_eq_zero_iff (A : tracelessSymmSubmodule3) :
    27 * A.1.det ^ 2 = -4 * (paperMinCoeff A.1) ^ 3 ↔ A = 0 := by
  refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ by subst h; simp [paperMinCoeff_def]⟩
  have hsum : (A.1 ^ 2).trace = ∑ i : Fin 3, ∑ j : Fin 3, (A.1 i j) ^ 2 := by
    simp only [sq, trace, diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(tracelessSymmSubmodule3.isSymm A).apply i j]
  have hnn : 0 ≤ (A.1 ^ 2).trace :=
    hsum ▸ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hp : paperMinCoeff A.1 = (A.1 ^ 2).trace / 2 := by
    simp [paperMinCoeff_def, tracelessSymmSubmodule3.trace_eq_zero A]
  have h0 : (A.1 ^ 2).trace = 0 := by
    have hd : 0 ≤ A.1.det ^ 2 := sq_nonneg _
    have hc : 0 ≤ (paperMinCoeff A.1) ^ 3 := by rw [hp]; positivity
    have hp0 : (paperMinCoeff A.1) ^ 3 = 0 := by linarith
    have hp1 : paperMinCoeff A.1 = 0 := pow_eq_zero_iff (by decide : 3 ≠ 0) |>.mp hp0
    linarith
  have h0' := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    fun (_ : Fin 3) _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp (hsum ▸ h0)
  ext i j
  have hij := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    (h0' i (Finset.mem_univ i)) j (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp hij

/-- Explicit rank-$1$ positive semidefinite matrix $P = \mathrm{diag}(3, 0, 0)$ whose traceless
part violates the literal `paperMinCoeff` relation while satisfying `charPolySecondCoeff` (see
`README.md`). -/
theorem exists_rank_one_posSemidef_not_paperMinCoeff_eq :
    ∃ P ∈ posSemidefCone3, P.rank = 1 ∧
      let A := P - (P.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      A ∈ tracelessSymmSubmodule3 ∧
        27 * A.det ^ 2 ≠ -4 * (paperMinCoeff A) ^ 3 ∧
        27 * A.det ^ 2 = -4 * (charPolySecondCoeff A) ^ 3 := by
  let P : M3 := diagonal ![3, 0, 0]
  have hP : P ∈ posSemidefCone3 :=
    mem_posSemidefCone3_iff.mpr (PosSemidef.diagonal fun i : Fin 3 ↦ by fin_cases i <;> norm_num)
  have hrank : P.rank = 1 := by
    rw [rank_diagonal, Fintype.card_subtype]
    have hf : (Finset.univ.filter fun i : Fin 3 ↦ (![3, 0, 0] : Fin 3 → ℝ) i ≠ 0) = {0} := by
      ext i; fin_cases i <;> simp
    rw [hf, Finset.card_singleton]
  refine ⟨P, hP, hrank, ?_⟩
  have hAeq : P - (P.trace / 3) • (1 : M3) = diagonal ![2, -1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, trace, Fin.sum_univ_three, diagonal];
      norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hAeq, mem_tracelessSymmSubmodule3_iff]
    exact ⟨isSymm_diagonal _, by simp [trace, Fin.sum_univ_three]; norm_num⟩
  · rw [hAeq]
    simp only [paperMinCoeff_def, sq, diagonal_mul_diagonal, det_diagonal,
      Fin.prod_univ_three, trace, Fin.sum_univ_three]
    norm_num
  · rw [hAeq]
    simp only [charPolySecondCoeff_def, sq, diagonal_mul_diagonal, det_diagonal,
      Fin.prod_univ_three, trace, Fin.sum_univ_three]
    norm_num

/-- Repaired algebraic filtration $S_0 \subseteq S_1 \subseteq S_2 \subseteq S_3$ on
$\mathrm{Sym}_0(\mathbb{R}^3) \times \mathbb{R}$. -/
def symStratum : Fin 4 → Set (tracelessSymmSubmodule3 × ℝ)
  | 0 => {p | p.2 = 0 ∧ p.1 = 0}
  | 1 => {p | p.2 = 0 ∧ 0 ≤ p.1.1.det ∧
            27 * p.1.1.det ^ 2 = -4 * (charPolySecondCoeff p.1.1) ^ 3}
  | 2 => {p | p.2 = 0}
  | 3 => Set.univ

@[simp] theorem symStratum_zero :
    symStratum 0 = {p : tracelessSymmSubmodule3 × ℝ | p.2 = 0 ∧ p.1 = 0} := by rfl
@[simp] theorem symStratum_one : symStratum 1 = {p : tracelessSymmSubmodule3 × ℝ |
    p.2 = 0 ∧ 0 ≤ p.1.1.det ∧ 27 * p.1.1.det ^ 2 = -4 * (charPolySecondCoeff p.1.1) ^ 3} := by rfl
@[simp] theorem symStratum_two :
    symStratum 2 = {p : tracelessSymmSubmodule3 × ℝ | p.2 = 0} := by rfl
@[simp] theorem symStratum_three : symStratum 3 = Set.univ := by rfl

theorem symStratum_zero_subset_one : symStratum 0 ⊆ symStratum 1 := by
  rintro ⟨A, r⟩ ⟨rfl, rfl⟩; simp [charPolySecondCoeff_def]

theorem symStratum_one_subset_two : symStratum 1 ⊆ symStratum 2 := fun _ hp ↦ hp.1

theorem symStratum_two_subset_three : symStratum 2 ⊆ symStratum 3 := fun _ _ ↦ trivial

private lemma discriminant_traceless_eq (A : tracelessSymmSubmodule3) :
    27 * A.1.det ^ 2 + 4 * (charPolySecondCoeff A.1) ^ 3 =
      -((eig3 A.1 (tracelessSymmSubmodule3.isSymm A) 0 -
          eig3 A.1 (tracelessSymmSubmodule3.isSymm A) 1) *
        (eig3 A.1 (tracelessSymmSubmodule3.isSymm A) 1 -
          eig3 A.1 (tracelessSymmSubmodule3.isSymm A) 2) *
        (eig3 A.1 (tracelessSymmSubmodule3.isSymm A) 2 -
          eig3 A.1 (tracelessSymmSubmodule3.isSymm A) 0)) ^ 2 := by
  have hsym := tracelessSymmSubmodule3.isSymm A
  have htr := trace_eq_sum_eig3 hsym; rw [tracelessSymmSubmodule3.trace_eq_zero A] at htr
  rw [det_eq_prod_eig3 hsym, charPolySecondCoeff_eq_esymm2_eig3 hsym]
  have h2 : eig3 A.1 hsym 2 = -eig3 A.1 hsym 0 - eig3 A.1 hsym 1 := by linarith
  rw [h2]; ring

/-- Sextic eigenvalue-ratio equation with double roots $1, -2, -1/2$. -/
theorem sextic_eigenvalue_ratio_eq_zero_iff (t : ℝ) :
    4 * t ^ 6 + 12 * t ^ 5 - 3 * t ^ 4 - 26 * t ^ 3 - 3 * t ^ 2 + 12 * t + 4 = 0 ↔
      t = 1 ∨ t = -2 ∨ t = -1 / 2 := by
  have hfac : 4 * t ^ 6 + 12 * t ^ 5 - 3 * t ^ 4 - 26 * t ^ 3 - 3 * t ^ 2 + 12 * t + 4 =
      ((t - 1) * (t + 2) * (2 * t + 1)) ^ 2 := by ring
  rw [hfac, sq_eq_zero_iff, mul_eq_zero, mul_eq_zero]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim (fun h0 ↦ Or.inl (by linarith))
    fun h0 ↦ Or.inr (Or.inl (by linarith))) fun h0 ↦ Or.inr (Or.inr (by linarith)),
    fun h ↦ h.elim (fun h0 ↦ by rw [h0]; norm_num) fun h1 ↦ h1.elim
      (fun h0 ↦ by rw [h0]; norm_num) fun h0 ↦ by rw [h0]; norm_num⟩

/-- Every $(A, \lambda) \in S_1$ has sorted eigenvalues $(2\mu, -\mu, -\mu)$ with $\mu \ge 0$. -/
theorem symStratum_one_eigenvalues_eq {p : tracelessSymmSubmodule3 × ℝ} (hp : p ∈ symStratum 1) :
    ∃ μ : ℝ, 0 ≤ μ ∧
      (isHermitian_iff_isSymm.mpr (tracelessSymmSubmodule3.isSymm p.1)).eigenvalues₀
        ⟨0, by decide⟩ = 2 * μ ∧
      (isHermitian_iff_isSymm.mpr (tracelessSymmSubmodule3.isSymm p.1)).eigenvalues₀
        ⟨1, by decide⟩ = -μ ∧
      (isHermitian_iff_isSymm.mpr (tracelessSymmSubmodule3.isSymm p.1)).eigenvalues₀
        ⟨2, by decide⟩ = -μ := by
  rcases hp with ⟨_, hdet_nn, heq⟩
  have hsym := tracelessSymmSubmodule3.isSymm p.1
  have hdisc : 27 * p.1.1.det ^ 2 + 4 * (charPolySecondCoeff p.1.1) ^ 3 = 0 := by linarith
  rw [discriminant_traceless_eq p.1, neg_eq_zero, sq_eq_zero_iff,
    mul_eq_zero, mul_eq_zero] at hdisc
  set μ₀ := eig3 p.1.1 hsym 0
  set μ₁ := eig3 p.1.1 hsym 1
  set μ₂ := eig3 p.1.1 hsym 2
  have htr : μ₀ + μ₁ + μ₂ = 0 := by
    rw [← trace_eq_sum_eig3 hsym, tracelessSymmSubmodule3.trace_eq_zero p.1]
  have h21 : μ₂ ≤ μ₁ := eig3_antitone hsym (by decide : (1 : Fin 3) ≤ 2)
  have h10 : μ₁ ≤ μ₀ := eig3_antitone hsym (by decide : (0 : Fin 3) ≤ 1)
  have hdet : μ₀ * μ₁ * μ₂ = p.1.1.det := (det_eq_prod_eig3 hsym).symm
  rcases hdisc with (h01 | h12) | h20
  · have hμ01 : μ₀ = μ₁ := sub_eq_zero.mp h01
    have hμ2 : μ₂ = -2 * μ₀ := by linarith
    have hμ0_nn : 0 ≤ μ₀ := by linarith
    have hdet' : -2 * μ₀ ^ 3 = p.1.1.det := by rw [← hdet, ← hμ01, hμ2]; ring
    have hμ0_np : μ₀ ^ 3 ≤ 0 := by linarith
    have hμ0 : μ₀ = 0 :=
      (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp (le_antisymm hμ0_np (pow_nonneg hμ0_nn 3))
    refine ⟨0, le_rfl, ?_, ?_, ?_⟩
    · change μ₀ = 2 * 0; linarith
    · change μ₁ = -0; linarith
    · change μ₂ = -0; linarith
  · have hμ12 : μ₁ = μ₂ := sub_eq_zero.mp h12
    refine ⟨-μ₂, by linarith, ?_, ?_, ?_⟩
    · change μ₀ = 2 * (-μ₂); linarith
    · change μ₁ = -(-μ₂); linarith
    · change μ₂ = -(-μ₂); ring
  · have h20' : μ₂ = μ₀ := sub_eq_zero.mp h20
    refine ⟨0, le_rfl, ?_, ?_, ?_⟩
    · change μ₀ = 2 * 0; linarith
    · change μ₁ = -0; linarith
    · change μ₂ = -0; linarith

/-- The defining polynomial $27(\det A)^2 + 4(\mathrm{min}(A))^3$ of $S_1$ is smooth on
$\mathrm{Sym}_0(\mathbb{R}^3)$ and its Fréchet derivative vanishes identically on $S_1$. -/
theorem fderiv_discriminant_eq_zero_on_symStratum_one
    {p : tracelessSymmSubmodule3 × ℝ} (hp : p ∈ symStratum 1) :
    fderiv ℝ (fun A : tracelessSymmSubmodule3 ↦
      27 * A.1.det ^ 2 + 4 * (charPolySecondCoeff A.1) ^ 3) p.1 = 0 := by
  let e := tracelessSymmCLE
  let F : tracelessSymmSubmodule3 → ℝ :=
    fun A ↦ 27 * A.1.det ^ 2 + 4 * (charPolySecondCoeff A.1) ^ 3
  let G : EuclideanSpace ℝ (Fin 5) → ℝ := F ∘ e.symm
  have hentry (i j : Fin 3) :
      Differentiable ℝ (fun v : EuclideanSpace ℝ (Fin 5) ↦ (e.symm v).1 i j) := by
    have hmk (k : Fin 5) :
        Differentiable ℝ (fun v : EuclideanSpace ℝ (Fin 5) ↦ v.ofLp k) := by
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 5) k).differentiable
    fin_cases i <;> fin_cases j <;>
      change Differentiable ℝ
        (fun v : EuclideanSpace ℝ (Fin 5) ↦ mkTraceless3 (WithLp.ofLp v) _ _) <;>
      dsimp only [mkTraceless3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_fin_one] <;>
      first | exact hmk _ | exact (hmk 0).neg.sub (hmk 1)
  have hGdiff : Differentiable ℝ G := by
    have hdet : Differentiable ℝ (fun v : EuclideanSpace ℝ (Fin 5) ↦ (e.symm v).1.det) := by
      simp only [det_fin_three]; fun_prop
    have htr : Differentiable ℝ (fun v : EuclideanSpace ℝ (Fin 5) ↦ (e.symm v).1.trace) := by
      simp only [trace, diag_apply, Fin.sum_univ_three]; fun_prop
    have hsq : Differentiable ℝ
        (fun v : EuclideanSpace ℝ (Fin 5) ↦ ((e.symm v).1 ^ 2).trace) := by
      simp only [sq, trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_three]; fun_prop
    have hc2 : Differentiable ℝ
        (fun v : EuclideanSpace ℝ (Fin 5) ↦ charPolySecondCoeff (e.symm v).1) := by
      simp only [charPolySecondCoeff_def, div_eq_mul_inv]
      exact Differentiable.mul_const (Differentiable.sub (htr.pow 2) hsq) 2⁻¹
    dsimp [G, F]
    exact Differentiable.add
      (Differentiable.const_mul (hdet.pow 2) 27) (Differentiable.const_mul (hc2.pow 3) 4)
  have hp0 : F p.1 = 0 := by dsimp [F]; linarith [hp.2.2]
  have hGmax : IsLocalMax G (e p.1) := Filter.Eventually.of_forall fun v ↦ by
    dsimp [G]; rw [e.symm_apply_apply, hp0]; dsimp [F]; rw [discriminant_traceless_eq (e.symm v)]
    have hs := tracelessSymmSubmodule3.isSymm (e.symm v)
    linarith [sq_nonneg
      ((eig3 (e.symm v).1 hs 0 - eig3 (e.symm v).1 hs 1) *
        (eig3 (e.symm v).1 hs 1 - eig3 (e.symm v).1 hs 2) *
        (eig3 (e.symm v).1 hs 2 - eig3 (e.symm v).1 hs 0))]
  have hG0 : HasFDerivAt G (0 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ) (e p.1) := by
    simpa [hGmax.fderiv_eq_zero] using (hGdiff (e p.1)).hasFDerivAt
  have hGo : (fun v ↦ G v - G (e p.1)) =o[ℝ; 𝓝 (e p.1)] (fun v ↦ v - e p.1) := by
    simpa using hG0.isLittleO.isLittleOTVS
  have hFo : (fun A ↦ F A - F p.1) =o[ℝ; 𝓝 p.1] (fun A ↦ e (A - p.1)) := by
    simpa [G, Function.comp_def, map_sub] using hGo.comp_tendsto e.continuousAt.tendsto
  have hF0 : HasFDerivAt F (0 : tracelessSymmSubmodule3 →L[ℝ] ℝ) p.1 :=
    hasFDerivAt_iff_isLittleOTVS.mpr <| by
      simpa using hFo.trans_isBigOTVS
        (e : tracelessSymmSubmodule3 →L[ℝ] EuclideanSpace ℝ (Fin 5)).isBigOTVS_comp
  exact hF0.fderiv

/-! ### 3. Cone charts $\phi_+$, $\phi_-$, boundary gluing, and global homeomorphism $\phi$ -/

private def tracelessProj (P : M3) (hP : P.IsSymm) : tracelessSymmSubmodule3 :=
  ⟨P - (P.trace / 3) • 1, mem_tracelessSymmSubmodule3_iff.mpr ⟨hP.sub (isSymm_one.smul _), by
    rw [trace_sub, trace_smul, trace_one, Fintype.card_fin]; norm_num⟩⟩

private lemma isSymm_posCone {P : M3} (hP : P ∈ posSemidefCone3) : P.IsSymm :=
  isHermitian_iff_isSymm.mp (mem_posSemidefCone3_iff.mp hP).isHermitian

private lemma isSymm_negCone {P : M3} (hP : P ∈ negSemidefCone3) : P.IsSymm := by
  have h := isHermitian_iff_isSymm.mp (mem_negSemidefCone3_iff.mp hP).isHermitian
  ext i j; simpa using congrArg Neg.neg (congrFun (congrFun h i) j)

private def negToPos (P : negSemidefCone3) : posSemidefCone3 :=
  ⟨-P.1, mem_posSemidefCone3_iff.mpr (mem_negSemidefCone3_iff.mp P.2)⟩

/-- Global cone bijection $\phi_+ : \mathcal{C}_+ \simeq \mathrm{Sym}_0(\mathbb{R}^3) \times
\mathbb{R}_{\ge 0}$. -/
def posConeChartEquiv :
    posSemidefCone3 ≃ (tracelessSymmSubmodule3 × {r : ℝ // 0 ≤ r}) where
  toFun P := (tracelessProj P.1 (isSymm_posCone P.2),
    ⟨minEigenvalue3 P.1 (isSymm_posCone P.2),
      minEigenvalue3_nonneg_of_posSemidef (mem_posSemidefCone3_iff.mp P.2)⟩)
  invFun p := ⟨p.1.1 + (p.2.1 - minEigenvalue3 p.1.1 (tracelessSymmSubmodule3.isSymm p.1)) • 1, by
    have hsym := (tracelessSymmSubmodule3.isSymm p.1).add
      ((isSymm_one : (1 : M3).IsSymm).smul
        (p.2.1 - minEigenvalue3 p.1.1 (tracelessSymmSubmodule3.isSymm p.1)))
    rw [mem_posSemidefCone3_iff, posSemidef_iff_minEigenvalue3_nonneg hsym,
      ← eig3_two, eig3_add_smul_one (tracelessSymmSubmodule3.isSymm p.1), eig3_two]
    linarith [p.2.2]⟩
  left_inv P := Subtype.ext <| by
    dsimp only
    have hμ : minEigenvalue3 (tracelessProj P.1 (isSymm_posCone P.2)).1
        (tracelessSymmSubmodule3.isSymm (tracelessProj P.1 (isSymm_posCone P.2))) =
        minEigenvalue3 P.1 (isSymm_posCone P.2) - P.1.trace / 3 := by
      have hsub : P.1 - (P.1.trace / 3) • (1 : M3) = P.1 + (-(P.1.trace / 3)) • 1 := by
        rw [neg_smul, sub_eq_add_neg]
      simpa [tracelessProj, ← eig3_two, hsub, sub_eq_add_neg] using
        eig3_add_smul_one (isSymm_posCone P.2) (-(P.1.trace / 3)) 2
    rw [hμ]; dsimp [tracelessProj]; rw [sub_sub_cancel, sub_add_cancel]
  right_inv p := by
    ext1
    · apply Subtype.ext; dsimp [tracelessProj]
      rw [trace_add, tracelessSymmSubmodule3.trace_eq_zero p.1, zero_add,
        trace_smul, trace_one, Fintype.card_fin]
      have h3 : ((p.2.1 - minEigenvalue3 p.1.1 (tracelessSymmSubmodule3.isSymm p.1)) •
          (3 : ℝ)) / 3 =
          p.2.1 - minEigenvalue3 p.1.1 (tracelessSymmSubmodule3.isSymm p.1) := by
        simp [smul_eq_mul]
      rw [Nat.cast_ofNat, h3, add_sub_cancel_right]
    · apply Subtype.ext; dsimp
      simpa [← eig3_two] using eig3_add_smul_one (tracelessSymmSubmodule3.isSymm p.1)
        (p.2.1 - minEigenvalue3 p.1.1 (tracelessSymmSubmodule3.isSymm p.1)) 2

/-- Global cone bijection $\phi_- : \mathcal{C}_- \simeq \mathrm{Sym}_0(\mathbb{R}^3) \times
\mathbb{R}_{\le 0}$. -/
def negConeChartEquiv :
    negSemidefCone3 ≃ (tracelessSymmSubmodule3 × {r : ℝ // r ≤ 0}) where
  toFun P :=
    let p := posConeChartEquiv (negToPos P)
    (p.1, ⟨-p.2.1, neg_nonpos.mpr p.2.2⟩)
  invFun p :=
    let P := posConeChartEquiv.symm (p.1, ⟨-p.2.1, neg_nonneg.mpr p.2.2⟩)
    ⟨-P.1, mem_negSemidefCone3_iff.mpr (by rw [neg_neg]; exact mem_posSemidefCone3_iff.mp P.2)⟩
  left_inv P := by
    refine Subtype.ext ?_
    dsimp only
    have hsimp :
        ((posConeChartEquiv (negToPos P)).1,
          (⟨-(-(posConeChartEquiv (negToPos P)).2.1),
            neg_nonneg.mpr (neg_nonpos.mpr (posConeChartEquiv (negToPos P)).2.2)⟩ :
              {r : ℝ // 0 ≤ r})) = posConeChartEquiv (negToPos P) :=
      Prod.ext rfl (Subtype.ext (neg_neg _))
    rw [hsimp]
    simp [negToPos, neg_neg]
  right_inv p := by
    let p' : tracelessSymmSubmodule3 × {r : ℝ // 0 ≤ r} := (p.1, ⟨-p.2.1, neg_nonneg.mpr p.2.2⟩)
    let P := posConeChartEquiv.symm p'
    have hPpos : (-(-P.1)).PosSemidef := by
      rw [neg_neg]; exact mem_posSemidefCone3_iff.mp P.2
    have hQP : negToPos ⟨-P.1, mem_negSemidefCone3_iff.mpr hPpos⟩ = P := Subtype.ext (neg_neg P.1)
    change (let q := posConeChartEquiv (negToPos ⟨-P.1, mem_negSemidefCone3_iff.mpr hPpos⟩)
      (q.1, ⟨-q.2.1, neg_nonpos.mpr q.2.2⟩)) = p
    rw [hQP, show posConeChartEquiv P = p' from posConeChartEquiv.apply_symm_apply p']
    ext1
    · rfl
    · apply Subtype.ext; dsimp [p']; ring

@[simp] theorem negConeChartEquiv_apply_fst (P : negSemidefCone3) :
    (negConeChartEquiv P).1.1 = -P.1 + (P.1.trace / 3) • 1 := by
  change -P.1 - ((-P.1).trace / 3) • (1 : M3) = -P.1 + (P.1.trace / 3) • 1
  rw [trace_neg, neg_div, neg_smul, sub_neg_eq_add]

@[simp] theorem negConeChartEquiv_apply_snd (P : negSemidefCone3) :
    (negConeChartEquiv P).2.1 =
      -minEigenvalue3 (-P.1)
        (isHermitian_iff_isSymm.mp (mem_negSemidefCone3_iff.mp P.2).isHermitian) := by
  rfl

@[simp] theorem negConeChartEquiv_symm_apply
    (p : tracelessSymmSubmodule3 × {r : ℝ // r ≤ 0}) :
    (negConeChartEquiv.symm p).1 =
      -p.1.1 + (p.2.1 + minEigenvalue3 p.1.1 (tracelessSymmSubmodule3.isSymm p.1)) • 1 := by
  change -(p.1.1 + (-p.2.1 - minEigenvalue3 p.1.1
    (tracelessSymmSubmodule3.isSymm p.1)) • (1 : M3)) = _
  rw [neg_add, ← neg_smul]; congr 2; ring

private lemma minEigenvalue3_eq_zero_of_posCone_det_zero {P : M3} (hP : P ∈ posSemidefCone3)
    (hdet : P.det = 0) : minEigenvalue3 P (isSymm_posCone hP) = 0 := by
  have hp := det_eq_prod_eig3 (isSymm_posCone hP); rw [hdet] at hp
  have hnn (k : Fin 3) : 0 ≤ eig3 P (isSymm_posCone hP) k :=
    (mem_posSemidefCone3_iff.mp hP).eigenvalues₀_nonneg _
  have hle (k : Fin 3) : eig3 P (isSymm_posCone hP) 2 ≤ eig3 P (isSymm_posCone hP) k :=
    eig3_antitone (isSymm_posCone hP) (Fin.le_last k)
  rw [← eig3_two]
  rcases mul_eq_zero.mp (eq_comm.mp hp) with h01 | h2
  · rcases mul_eq_zero.mp h01 with h0 | h1
    · linarith [hnn 2, hle 0]
    · linarith [hnn 2, hle 1]
  · exact h2

/-- Boundary gluing compatibility $\phi_-(-P) = \phi_+(P)$ on $\partial \mathcal{C}_+$
($\det P = 0$). -/
theorem negConeChart_neg_eq_posConeChart_of_det_eq_zero {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : P ∈ posSemidefCone3) (hdet : P.det = 0) :
    let Q : negSemidefCone3 := ⟨-P,
      mem_negSemidefCone3_iff.mpr (by rw [neg_neg]; exact mem_posSemidefCone3_iff.mp hP)⟩
    (negConeChartEquiv Q).1 = (posConeChartEquiv ⟨P, hP⟩).1 ∧
      (negConeChartEquiv Q).2.1 = (posConeChartEquiv ⟨P, hP⟩).2.1 ∧
      (posConeChartEquiv ⟨P, hP⟩).2.1 = 0 := by
  intro Q
  have h0 := minEigenvalue3_eq_zero_of_posCone_det_zero hP hdet
  refine ⟨Subtype.ext ?_, ?_, h0⟩
  · rw [negConeChartEquiv_apply_fst]
    change -Q.1 + (Q.1.trace / 3) • 1 = P - (P.trace / 3) • 1
    dsimp [Q]; rw [trace_neg, neg_neg, neg_div, neg_smul, ← sub_eq_add_neg]
  · rw [negConeChartEquiv_apply_snd]
    dsimp [posConeChartEquiv]
    have hmin : minEigenvalue3 (-Q.1)
        (isHermitian_iff_isSymm.mp (mem_negSemidefCone3_iff.mp Q.2).isHermitian) =
        minEigenvalue3 P (isSymm_posCone hP) := by congr 1; exact neg_neg P
    rw [hmin, h0, neg_zero]

/-- Continuity of the positive semidefinite polar factor $M \mapsto \sqrt{M^{\mathsf{T}} M}$. -/
theorem continuous_posSqrtMulSelf : Continuous posSqrtMulSelf := by
  rw [continuous_iff_continuousAt]; intro M₀
  let normSq (A : M3) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2
  have hns_cont : Continuous normSq :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (continuous_id.matrix_elem i j).pow 2
  have hmul_cont : Continuous (fun A : M3 ↦ A * A) := continuous_id.matrix_mul continuous_id
  have htmul_cont : Continuous (fun M : M3 ↦ Mᵀ * M) :=
    continuous_id.matrix_transpose.matrix_mul continuous_id
  let R : ℝ := normSq M₀ + 1
  have hR1 : 1 ≤ R := by
    have h0 : 0 ≤ normSq M₀ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  let K : Set M3 := Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-R) R
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmem : ∀ᶠ M in 𝓝 M₀, posSqrtMulSelf M ∈ K := by
    have hlt : ∀ᶠ M in 𝓝 M₀, normSq M < R :=
      (isOpen_lt hns_cont continuous_const).mem_nhds (by dsimp [R]; linarith)
    filter_upwards [hlt] with M hM i _ j _
    have hPeq : normSq (posSqrtMulSelf M) = normSq M := by
      have hsym := isSymm_posSqrtMulSelf M
      calc normSq (posSqrtMulSelf M)
          = (posSqrtMulSelf M * posSqrtMulSelf M).trace := by
              simp only [normSq, trace, diag_apply, Matrix.mul_apply]
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
              rw [hsym.apply b a, sq]
        _ = (Mᵀ * M).trace := by rw [posSqrtMulSelf_mul_self]
        _ = normSq M := by
              simp only [normSq, trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]
              exact Finset.sum_comm
    have hij : (posSqrtMulSelf M i j) ^ 2 ≤ normSq (posSqrtMulSelf M) :=
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i))
    have hle : (posSqrtMulSelf M i j) ^ 2 ≤ R ^ 2 := by nlinarith
    exact abs_le_of_sq_le_sq' hle (by linarith)
  refine hK.tendsto_nhds_of_unique_mapClusterPt hmem fun Q _ hcl ↦ ?_
  let F := 𝓝 Q ⊓ Filter.map posSqrtMulSelf (𝓝 M₀)
  have hF : F.NeBot := hcl.neBot
  have hFQ : Filter.Tendsto id F (𝓝 Q) := Filter.tendsto_id.mono_left inf_le_left
  have hQpos : Q.PosSemidef := isClosed_setOfPred_posSemidef.mem_of_tendsto hFQ
    (Filter.mem_inf_of_right
      (Filter.eventually_map.mpr (Filter.Eventually.of_forall posSemidef_posSqrtMulSelf)))
  have hFsq1 : Filter.Tendsto (fun A : M3 ↦ A * A) F (𝓝 (Q * Q)) :=
    hmul_cont.continuousAt.tendsto.comp hFQ
  have hFsq2 : Filter.Tendsto (fun A : M3 ↦ A * A) F (𝓝 (M₀ᵀ * M₀)) := by
    refine Filter.Tendsto.mono_left ?_ inf_le_right
    rw [Filter.tendsto_map'_iff]
    simpa [Function.comp_def, posSqrtMulSelf_mul_self] using htmul_cont.continuousAt.tendsto
  exact posSqrtMulSelf_unique hQpos (tendsto_nhds_unique hFsq1 hFsq2)

/-- Continuous composite chart lift $\phi \circ \pi : M(3, \mathbb{R}) \to
\mathrm{Sym}_0(\mathbb{R}^3) \times \mathbb{R}$. -/
def bianchiChartLift (M : Matrix (Fin 3) (Fin 3) ℝ) :
    tracelessSymmSubmodule3 × ℝ :=
  (tracelessProj (posSqrtMulSelf M) (isSymm_posSqrtMulSelf M),
    Real.sign M.det * minEigenvalue3 (posSqrtMulSelf M) (isSymm_posSqrtMulSelf M))

theorem bianchiChartLift_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    bianchiChartLift M =
      (⟨posSqrtMulSelf M - ((posSqrtMulSelf M).trace / 3) • 1,
          mem_tracelessSymmSubmodule3_iff.mpr
            ⟨(isSymm_posSqrtMulSelf M).sub (isSymm_one.smul _),
              by rw [trace_sub, trace_smul, trace_one, Fintype.card_fin]; norm_num⟩⟩,
        Real.sign M.det * minEigenvalue3 (posSqrtMulSelf M) (isSymm_posSqrtMulSelf M)) := by rfl

@[simp] theorem bianchiChartLift_smul (O : specialOrthogonalGroup (Fin 3) ℝ)
    (M : Matrix (Fin 3) (Fin 3) ℝ) : bianchiChartLift (O • M) = bianchiChartLift M := by
  have hOdet : (O : M3).det = 1 := O.2.2
  have hdet : (O • M).det = M.det := by
    rw [specialOrthogonalGroup_smul_matrix, det_mul, hOdet, one_mul]
  simp [bianchiChartLift_def, hdet]

/-- Continuity of `bianchiChartLift` across the singular locus $\det M = 0$. -/
theorem continuous_bianchiChartLift : Continuous bianchiChartLift := by
  have htr_cont : Continuous (fun A : M3 ↦ A.trace) := continuous_id.matrix_trace
  have hdet_cont : Continuous (fun M : M3 ↦ M.det) := continuous_id.matrix_det
  have h1 : Continuous (fun M : M3 ↦ (bianchiChartLift M).1) :=
    Continuous.subtype_mk (continuous_posSqrtMulSelf.sub
      (((htr_cont.comp continuous_posSqrtMulSelf).div_const 3).smul continuous_const)) _
  let g (M : M3) : ℝ := minEigenvalue3 (posSqrtMulSelf M) (isSymm_posSqrtMulSelf M)
  have hg : Continuous g := continuous_minEigenvalue3_symm.comp
    (Continuous.subtype_mk continuous_posSqrtMulSelf isSymm_posSqrtMulSelf)
  have hg0 : ∀ {M : M3}, M.det = 0 → g M = 0 := fun {M} h0 ↦
    minEigenvalue3_eq_zero_of_posCone_det_zero (posSqrtMulSelf_mem_posSemidefCone3 M)
      (by simp [h0])
  have h2eq : (fun M : M3 ↦ (bianchiChartLift M).2) =
      fun M : M3 ↦ if 0 ≤ M.det then g M else -g M := by
    ext M; dsimp [bianchiChartLift]
    rcases lt_trichotomy M.det 0 with hn | hz | hp
    · rw [Real.sign_of_neg hn, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hn)]; ring
    · rw [hz, Real.sign_zero, zero_mul, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      exact (hg0 hz).symm
    · rw [Real.sign_of_pos hp, ite_eq_left_iff.mpr fun h ↦ absurd hp.le h, one_mul]
  have h2 : Continuous (fun M : M3 ↦ (bianchiChartLift M).2) := by
    rw [h2eq]
    exact hg.if_le hg.neg continuous_const hdet_cont fun M h0 ↦ by simp [hg0 h0.symm]
  exact h1.prodMk h2

/-- Global homeomorphism $\phi : M(3, \mathbb{R}) / \mathrm{SO}(3) \simeqₜ
\mathrm{Sym}_0(\mathbb{R}^3) \times \mathbb{R}$. -/
def bianchiModuliHomeomorph :
    MatrixQuotientSO3 ≃ₜ (tracelessSymmSubmodule3 × ℝ) where
  toFun := Quotient.lift bianchiChartLift fun _ _ ⟨O, h⟩ ↦ h ▸ bianchiChartLift_smul O _
  invFun p := if 0 ≤ p.2 then
      ⟦p.1.1 + (p.2 - minEigenvalue3 p.1.1 (tracelessSymmSubmodule3.isSymm p.1)) • 1⟧
    else
      ⟦-p.1.1 + (p.2 + minEigenvalue3 p.1.1 (tracelessSymmSubmodule3.isSymm p.1)) • 1⟧
  left_inv := Quotient.ind fun M ↦ by
    dsimp only; rw [Quotient.lift_mk]
    rcases le_or_gt 0 M.det with hdet | hdet
    · obtain ⟨O, hO, hM⟩ := exists_specialOrthogonal_mul_posSqrtMulSelf hdet
      have hsign : (bianchiChartLift M).2 =
          minEigenvalue3 (posSqrtMulSelf M) (isSymm_posSqrtMulSelf M) := by
        dsimp [bianchiChartLift]
        rcases eq_or_lt_of_le hdet with hz | hp
        · have h0 := minEigenvalue3_eq_zero_of_posCone_det_zero
            (posSqrtMulSelf_mem_posSemidefCone3 M) (by simp [hz])
          rw [h0, mul_zero]
        · rw [Real.sign_of_pos hp, one_mul]
      have hnn : 0 ≤ (bianchiChartLift M).2 := hsign ▸
        minEigenvalue3_nonneg_of_posSemidef (posSemidef_posSqrtMulSelf M)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hnn h]
      have hP := congrArg Subtype.val
        (posConeChartEquiv.left_inv ⟨posSqrtMulSelf M, posSqrtMulSelf_mem_posSemidefCone3 M⟩)
      dsimp [posConeChartEquiv] at hP
      have hlhs : (bianchiChartLift M).1.1 + ((bianchiChartLift M).2 -
          minEigenvalue3 (bianchiChartLift M).1.1
            (tracelessSymmSubmodule3.isSymm (bianchiChartLift M).1)) • (1 : M3) =
          posSqrtMulSelf M := by rw [hsign]; exact hP
      rw [hlhs]; exact Quotient.sound ⟨⟨O, hO⟩⁻¹, by dsimp only; rw [inv_smul_eq_iff]; exact hM⟩
    · obtain ⟨O, hO, hM⟩ := exists_specialOrthogonal_mul_neg_posSqrtMulSelf hdet.le
      have hsign : (bianchiChartLift M).2 =
          -minEigenvalue3 (posSqrtMulSelf M) (isSymm_posSqrtMulSelf M) := by
        dsimp [bianchiChartLift]; rw [Real.sign_of_neg hdet, neg_one_mul]
      rcases eq_or_lt_of_le (minEigenvalue3_nonneg_of_posSemidef (posSemidef_posSqrtMulSelf M))
        with h0 | hpos
      · exfalso
        have hp := det_eq_prod_eig3 (isSymm_posSqrtMulSelf M)
        rw [eig3_two, ← h0, mul_zero, det_posSqrtMulSelf, abs_eq_zero] at hp; linarith
      · have hneg : ¬ (0 ≤ (bianchiChartLift M).2) := by linarith
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg]
        let Qneg : negSemidefCone3 :=
          ⟨-posSqrtMulSelf M, neg_posSqrtMulSelf_mem_negSemidefCone3 M⟩
        have hQ := congrArg Subtype.val (negConeChartEquiv.symm_apply_apply Qneg)
        have hfst : (negConeChartEquiv Qneg).1 = (bianchiChartLift M).1 := Subtype.ext <| by
          rw [negConeChartEquiv_apply_fst]
          dsimp [bianchiChartLift, tracelessProj, Qneg]
          rw [trace_neg, neg_neg, neg_div, sub_eq_add_neg, ← neg_smul]
        have hsnd : (negConeChartEquiv Qneg).2.1 = (bianchiChartLift M).2 := by
          rw [negConeChartEquiv_apply_snd, hsign]
          congr 2; exact neg_neg (posSqrtMulSelf M)
        rw [negConeChartEquiv_symm_apply, hfst, hsnd] at hQ
        have hlhs : -(bianchiChartLift M).1.1 + ((bianchiChartLift M).2 +
            minEigenvalue3 (bianchiChartLift M).1.1
              (tracelessSymmSubmodule3.isSymm (bianchiChartLift M).1)) • (1 : M3) =
            -posSqrtMulSelf M := hQ
        rw [hlhs]; exact Quotient.sound ⟨⟨O, hO⟩⁻¹, by dsimp only; rw [inv_smul_eq_iff]; exact hM⟩
  right_inv p := by
    by_cases hp : 0 ≤ p.2
    · dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h, Quotient.lift_mk]
      let P := posConeChartEquiv.symm (p.1, ⟨p.2, hp⟩)
      have hPval : p.1.1 + (p.2 - minEigenvalue3 p.1.1
          (tracelessSymmSubmodule3.isSymm p.1)) • (1 : M3) = P.1 := rfl
      change bianchiChartLift (p.1.1 + (p.2 - minEigenvalue3 p.1.1
        (tracelessSymmSubmodule3.isSymm p.1)) • (1 : M3)) = p
      rw [hPval]
      have hPeq : posSqrtMulSelf P.1 = P.1 :=
        (posSqrtMulSelf_unique (mem_posSemidefCone3_iff.mp P.2)
          (by rw [(isSymm_posCone P.2).eq])).symm
      have hr := posConeChartEquiv.apply_symm_apply (p.1, ⟨p.2, hp⟩)
      have h1 : tracelessProj P.1 (isSymm_posCone P.2) = p.1 := congrArg Prod.fst hr
      have h2 : minEigenvalue3 P.1 (isSymm_posCone P.2) = p.2 := congrArg (fun x ↦ x.2.1) hr
      refine Prod.ext (Subtype.ext ?_) ?_
      · dsimp [bianchiChartLift, tracelessProj]; rw [hPeq]; exact congrArg Subtype.val h1
      · dsimp [bianchiChartLift]
        have hmin : minEigenvalue3 (posSqrtMulSelf P.1) (isSymm_posSqrtMulSelf P.1) = p.2 := by
          rw [← h2]; congr 1
        rw [hmin]
        rcases eq_or_lt_of_le (mem_posSemidefCone3_iff.mp P.2).det_nonneg with hz | hpos
        · have h0 := minEigenvalue3_eq_zero_of_posCone_det_zero P.2 hz.symm
          rw [← hz, Real.sign_zero, zero_mul, ← h2, h0]
        · change Real.sign P.1.det * p.2 = p.2; rw [Real.sign_of_pos hpos, one_mul]
    · dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp, Quotient.lift_mk]
      have hp_le : p.2 ≤ 0 := le_of_not_ge hp
      let Q := negConeChartEquiv.symm (p.1, ⟨p.2, hp_le⟩)
      have hQval : -p.1.1 + (p.2 + minEigenvalue3 p.1.1
          (tracelessSymmSubmodule3.isSymm p.1)) • (1 : M3) = Q.1 :=
        (negConeChartEquiv_symm_apply (p.1, ⟨p.2, hp_le⟩)).symm
      change bianchiChartLift (-p.1.1 + (p.2 + minEigenvalue3 p.1.1
        (tracelessSymmSubmodule3.isSymm p.1)) • (1 : M3)) = p
      rw [hQval]
      have hQpos : (-Q.1).PosSemidef := mem_negSemidefCone3_iff.mp Q.2
      have hQeq : posSqrtMulSelf Q.1 = -Q.1 := by
        rw [← posSqrtMulSelf_neg]
        exact (posSqrtMulSelf_unique hQpos (by rw [(isSymm_negCone Q.2).neg.eq])).symm
      have hr := negConeChartEquiv.apply_symm_apply (p.1, ⟨p.2, hp_le⟩)
      have h1 := congrArg (fun x ↦ x.1.1) hr
      have h2 : -minEigenvalue3 (-Q.1) (isSymm_posCone (negToPos Q).2) = p.2 :=
        congrArg (fun x ↦ x.2.1) hr
      rw [negConeChartEquiv_apply_fst] at h1
      refine Prod.ext (Subtype.ext ?_) ?_
      · dsimp [bianchiChartLift, tracelessProj]
        rw [hQeq, trace_neg, neg_div, neg_smul, sub_neg_eq_add]; exact h1
      · dsimp [bianchiChartLift]
        have hmin : minEigenvalue3 (posSqrtMulSelf Q.1) (isSymm_posSqrtMulSelf Q.1) = -p.2 := by
          have hm : minEigenvalue3 (posSqrtMulSelf Q.1) (isSymm_posSqrtMulSelf Q.1) =
              minEigenvalue3 (-Q.1) (isSymm_posCone (negToPos Q).2) := by congr 1
          linarith
        have hQdet : Q.1.det < 0 := by
          by_contra hge; push Not at hge
          have hnegQ : (-Q.1).det = -Q.1.det := by simp [det_neg]; ring
          have hdet0 : (-Q.1).det = 0 := le_antisymm (by linarith) hQpos.det_nonneg
          have h0 : minEigenvalue3 (-Q.1) (isSymm_posCone (negToPos Q).2) = 0 :=
            minEigenvalue3_eq_zero_of_posCone_det_zero (negToPos Q).2 hdet0
          linarith
        change Real.sign Q.1.det * minEigenvalue3 (posSqrtMulSelf Q.1) _ = p.2
        rw [Real.sign_of_neg hQdet, hmin]; ring
  continuous_toFun := continuous_bianchiChartLift.quotient_lift _
  continuous_invFun := by
    have hμ : Continuous (fun p : tracelessSymmSubmodule3 × ℝ ↦
        minEigenvalue3 p.1.1 (tracelessSymmSubmodule3.isSymm p.1)) :=
      continuous_minEigenvalue3_traceless.comp continuous_fst
    have hval : Continuous (fun p : tracelessSymmSubmodule3 × ℝ ↦ (p.1 : M3)) :=
      continuous_tracelessSymm_val.comp continuous_fst
    have hf1 : Continuous (fun p : tracelessSymmSubmodule3 × ℝ ↦
        (⟦p.1.1 + (p.2 - minEigenvalue3 p.1.1
          (tracelessSymmSubmodule3.isSymm p.1)) • 1⟧ : MatrixQuotientSO3)) :=
      continuous_quot_mk.comp (hval.add ((continuous_snd.sub hμ).smul continuous_const))
    have hf2 : Continuous (fun p : tracelessSymmSubmodule3 × ℝ ↦
        (⟦-p.1.1 + (p.2 + minEigenvalue3 p.1.1
          (tracelessSymmSubmodule3.isSymm p.1)) • 1⟧ : MatrixQuotientSO3)) :=
      continuous_quot_mk.comp (hval.neg.add ((continuous_snd.add hμ).smul continuous_const))
    refine hf1.if_le hf2 continuous_const continuous_snd fun p hp0 ↦ ?_
    have hPsym' := tracelessSymmSubmodule3.isSymm p.1
    let P : M3 := p.1.1 - minEigenvalue3 p.1.1 hPsym' • 1
    have hPsym : P.IsSymm := hPsym'.sub (isSymm_one.smul _)
    have hPdet : P.det = 0 := by
      have heig : eig3 P hPsym 2 = 0 := by
        have hsub : P = p.1.1 + (-minEigenvalue3 p.1.1 hPsym') • 1 := by
          dsimp [P]; rw [neg_smul, sub_eq_add_neg]
        simpa [hsub, eig3_two] using
          eig3_add_smul_one hPsym' (-minEigenvalue3 p.1.1 hPsym') 2
      rw [det_eq_prod_eig3 hPsym, heig, mul_zero]
    obtain ⟨O, hO⟩ := exists_specialOrthogonal_smul_eq_neg_of_det_eq_zero hPsym hPdet
    have hp1 : p.1.1 + (p.2 - minEigenvalue3 p.1.1 hPsym') • (1 : M3) = P := by
      rw [← hp0]; dsimp [P]; module
    have hp2 : -p.1.1 + (p.2 + minEigenvalue3 p.1.1 hPsym') • (1 : M3) = -P := by
      rw [← hp0]; dsimp [P]; module
    rw [hp1, hp2]; symm; exact Quotient.sound ⟨O, hO⟩

@[simp] theorem bianchiModuliHomeomorph_mk (M : Matrix (Fin 3) (Fin 3) ℝ) :
    bianchiModuliHomeomorph ⟦M⟧ = bianchiChartLift M := by rfl

/-! ### 4. Stratified isomorphism and topological $6$-manifold corollary -/

/-- `bianchiModuliHomeomorph` maps each rank stratum $M_i$ onto the algebraic stratum $S_i$. -/
theorem bianchiModuliHomeomorph_image_stratum (i : Fin 4) :
    bianchiModuliHomeomorph '' moduliStratum i.val = symStratum i := by
  ext p; constructor
  · rintro ⟨q, hq, rfl⟩; refine Quotient.inductionOn q (fun M hM ↦ ?_) hq
    rw [mem_moduliStratum_iff, quotientRank_mk, ← rank_posSqrtMulSelf] at hM
    rw [bianchiModuliHomeomorph_mk]
    let P := posSqrtMulSelf M
    have hP : P ∈ posSemidefCone3 := posSqrtMulSelf_mem_posSemidefCone3 M
    have hPpsd : P.PosSemidef := mem_posSemidefCone3_iff.mp hP
    fin_cases i <;> dsimp
    · simp only [Nat.le_zero] at hM; rw [symStratum_zero]
      have hP0 : P = 0 := by
        have hall := (hPpsd.rank_le_iff_eigenvalues₀_eq_zero 0).mp hM.le
        let hH := hPpsd.isHermitian; let V : O3 := hH.eigenvectorUnitary
        obtain ⟨e, he⟩ := eig3_equiv P (isSymm_posCone hP)
        have hdiag : diagonal hH.eigenvalues = 0 := by
          ext a b; by_cases hab : a = b
          · subst hab; obtain ⟨k, rfl⟩ := e.surjective a
            rw [diagonal_apply_eq]; change hH.eigenvalues (e k) = 0
            rw [he]; exact hall _ (Nat.zero_le _)
          · simp [hab]
        have hspec : P = V.1 * diagonal hH.eigenvalues * (V⁻¹ : O3).1 := by
          simpa [V, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
        rw [hspec, hdiag, Matrix.mul_zero, Matrix.zero_mul]
      have hM0 : M = 0 := posSqrtMulSelf_eq_zero_iff.mp hP0
      subst hM0; refine ⟨?_, Subtype.ext ?_⟩
      · simp [bianchiChartLift_def]
      · simp [bianchiChartLift_def]
    · rw [symStratum_one]
      have he1 : eig3 P (isSymm_posCone hP) 1 = 0 :=
        hPpsd.eigenvalues₀_eq_zero_of_rank_le hM ⟨1, by decide⟩ (by decide)
      have he2 : eig3 P (isSymm_posCone hP) 2 = 0 :=
        hPpsd.eigenvalues₀_eq_zero_of_rank_le hM ⟨2, by decide⟩ (by decide)
      set lam := eig3 P (isSymm_posCone hP) 0
      have hlam : 0 ≤ lam := hPpsd.eigenvalues₀_nonneg _
      have hPtr : P.trace = lam := by
        rw [trace_eq_sum_eig3 (isSymm_posCone hP), he1, he2]; ring
      let A := (bianchiChartLift M).1
      have hAsym : A.1.IsSymm := tracelessSymmSubmodule3.isSymm A
      have hAeig (k : Fin 3) : eig3 A.1 hAsym k = eig3 P (isSymm_posCone hP) k - lam / 3 := by
        have hsub : A.1 = P + (-(lam / 3)) • 1 := by
          dsimp [A, bianchiChartLift, tracelessProj, P]; rw [hPtr, neg_smul, sub_eq_add_neg]
        simpa [hsub, sub_eq_add_neg] using eig3_add_smul_one (isSymm_posCone hP) (-(lam / 3)) k
      have hAdet : A.1.det = 2 * lam ^ 3 / 27 := by
        rw [det_eq_prod_eig3 hAsym, hAeig 0, hAeig 1, hAeig 2, he1, he2]; ring
      have hAc2 : charPolySecondCoeff A.1 = -(lam ^ 2 / 3) := by
        rw [charPolySecondCoeff_eq_esymm2_eig3 hAsym, hAeig 0, hAeig 1, hAeig 2, he1, he2]
        ring
      refine ⟨?_, by rw [hAdet]; positivity, by rw [hAdet, hAc2]; ring⟩
      dsimp [bianchiChartLift]; rw [← eig3_two]; change Real.sign M.det * eig3 P _ 2 = 0
      rw [he2, mul_zero]
    · rw [symStratum_two]
      have he2 : eig3 P (isSymm_posCone hP) 2 = 0 :=
        hPpsd.eigenvalues₀_eq_zero_of_rank_le hM ⟨2, by decide⟩ (by decide)
      dsimp [bianchiChartLift]; rw [← eig3_two]; change Real.sign M.det * eig3 P _ 2 = 0
      rw [he2, mul_zero]
    · exact Set.mem_univ _
  · intro hp
    refine ⟨bianchiModuliHomeomorph.symm p, ?_, bianchiModuliHomeomorph.apply_symm_apply p⟩
    have hsym_p0 : ∀ hp0 : p.2 = 0, bianchiModuliHomeomorph.symm p =
        ⟦p.1.1 + (-minEigenvalue3 p.1.1 (tracelessSymmSubmodule3.isSymm p.1)) • 1⟧ :=
      fun hp0 ↦ by change (if 0 ≤ p.2 then _ else _) = _; rw [hp0]; simp [neg_smul]
    fin_cases i <;> dsimp
    · rcases hp with ⟨hp2, hp1⟩
      rw [hsym_p0 hp2, mem_moduliStratum_iff, quotientRank_mk, hp1]
      have h0 : minEigenvalue3 (0 : tracelessSymmSubmodule3).1
          (tracelessSymmSubmodule3.isSymm 0) = 0 :=
        le_antisymm (minEigenvalue3_nonpos_of_trace_eq_zero 0)
          (minEigenvalue3_nonneg_of_posSemidef PosSemidef.zero)
      change ((0 : M3) + (-minEigenvalue3 _ _) • (1 : M3)).rank ≤ 0
      rw [h0, neg_zero, zero_smul, add_zero, rank_zero]
    · have hp2 : p.2 = 0 := hp.1
      obtain ⟨μ, hμ, he0, he1, he2⟩ := symStratum_one_eigenvalues_eq hp
      rw [hsym_p0 hp2, mem_moduliStratum_iff, quotientRank_mk]
      have hPsym' := tracelessSymmSubmodule3.isSymm p.1
      let P : M3 := p.1.1 + (-minEigenvalue3 p.1.1 hPsym') • 1
      have hPsym : P.IsSymm := hPsym'.add (isSymm_one.smul _)
      have hPpos : P.PosSemidef := by
        rw [posSemidef_iff_minEigenvalue3_nonneg hPsym, ← eig3_two,
          eig3_add_smul_one hPsym', eig3_two]; linarith
      refine (hPpos.rank_le_iff_eigenvalues₀_eq_zero 1).mpr fun k hk ↦ ?_
      have hμ2 : minEigenvalue3 p.1.1 hPsym' = -μ := he2
      have he1' : eig3 p.1.1 hPsym' 1 = -μ := by
        rw [← he1]; dsimp [eig3]; congr 1
      have he2' : eig3 p.1.1 hPsym' 2 = -μ := by
        rw [← he2]; dsimp [eig3]; congr 1
      fin_cases k <;> dsimp at hk ⊢
      · omega
      · have h1 := eig3_add_smul_one hPsym' (-minEigenvalue3 p.1.1 hPsym') 1
        change eig3 P hPsym 1 = 0
        rw [h1, he1', hμ2, neg_neg, neg_add_cancel]
      · have h2 := eig3_add_smul_one hPsym' (-minEigenvalue3 p.1.1 hPsym') 2
        change eig3 P hPsym 2 = 0
        rw [h2, he2', hμ2, neg_neg, neg_add_cancel]
    · have hp2 : p.2 = 0 := hp
      rw [hsym_p0 hp2, mem_moduliStratum_iff, quotientRank_mk]
      have hPsym' := tracelessSymmSubmodule3.isSymm p.1
      let P : M3 := p.1.1 + (-minEigenvalue3 p.1.1 hPsym') • 1
      have hPsym : P.IsSymm := hPsym'.add (isSymm_one.smul _)
      have hPpos : P.PosSemidef := by
        rw [posSemidef_iff_minEigenvalue3_nonneg hPsym, ← eig3_two,
          eig3_add_smul_one hPsym', eig3_two]; linarith
      refine (hPpos.rank_le_iff_eigenvalues₀_eq_zero 2).mpr fun k hk ↦ ?_
      fin_cases k <;> dsimp at hk ⊢
      · omega
      · omega
      · have h2 := eig3_add_smul_one hPsym' (-minEigenvalue3 p.1.1 hPsym') 2
        change eig3 P hPsym 2 = 0
        rw [h2, eig3_two, add_neg_cancel]
    · refine Quotient.inductionOn (bianchiModuliHomeomorph.symm p) fun M ↦ ?_
      rw [mem_moduliStratum_iff, quotientRank_mk]
      simpa using Matrix.rank_le_card_height M

/-- The codimension-$1$ stratum $S_2$ is homeomorphic to $\mathbb{R}^5$ ($5$-dimensional). -/
def symStratum2HomeomorphFin5 : symStratum 2 ≃ₜ EuclideanSpace ℝ (Fin 5) where
  toFun p := tracelessSymmCLE p.1.1
  invFun v := ⟨(tracelessSymmCLE.symm v, 0), rfl⟩
  left_inv p := Subtype.ext (Prod.ext (tracelessSymmCLE.symm_apply_apply _) p.2.symm)
  right_inv v := tracelessSymmCLE.apply_symm_apply v
  continuous_toFun :=
    tracelessSymmCLE.continuous.comp (continuous_fst.comp continuous_subtype_val)
  continuous_invFun :=
    Continuous.subtype_mk (tracelessSymmCLE.symm.continuous.prodMk continuous_const) _

/-- Global homeomorphism $M(3, \mathbb{R}) / \mathrm{SO}(3) \simeqₜ \mathbb{R}^6$. -/
def bianchiModuliHomeomorphFin6 :
    MatrixQuotientSO3 ≃ₜ EuclideanSpace ℝ (Fin 6) :=
  bianchiModuliHomeomorph.trans tracelessSymmProdRealCLE.toHomeomorph

/-- Topological $6$-manifold chart structure on $M(3, \mathbb{R}) / \mathrm{SO}(3)$. -/
@[instance_reducible]
def bianchiModuliChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin 6)) MatrixQuotientSO3 :=
  bianchiModuliHomeomorphFin6.symm.chartedSpace

/-- The Bianchi moduli space $M(3, \mathbb{R}) / \mathrm{SO}(3)$ is a $6$-dimensional
topological manifold. -/
theorem isManifold_matrixQuotientSO3 :
    @IsManifold ℝ _ (EuclideanSpace ℝ (Fin 6)) _ _ (EuclideanSpace ℝ (Fin 6)) _
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 6))) 0 MatrixQuotientSO3 _
      bianchiModuliChartedSpace := by
  let _ := bianchiModuliChartedSpace
  infer_instance

/-- Contractibility of the Bianchi moduli space $M(3, \mathbb{R}) / \mathrm{SO}(3)$. -/
theorem contractibleSpace_matrixQuotientSO3 : ContractibleSpace MatrixQuotientSO3 :=
  bianchiModuliHomeomorphFin6.contractibleSpace

/-- All homotopy groups of the Bianchi moduli space $M(3, \mathbb{R}) / \mathrm{SO}(3)$ are
trivial. -/
theorem subsingleton_homotopyGroup_matrixQuotientSO3 (n : ℕ) (q : MatrixQuotientSO3) :
    Subsingleton (HomotopyGroup (Fin n) MatrixQuotientSO3 q) := by
  let _ : ContractibleSpace MatrixQuotientSO3 := contractibleSpace_matrixQuotientSO3
  let f : C(MatrixQuotientSO3, Unit) := ContinuousMap.const MatrixQuotientSO3 ()
  have hbij := (ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace f).bijective n q
  have hunit : Subsingleton (HomotopyGroup (Fin n) Unit (f q)) :=
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦
      congrArg Quotient.mk'' (GenLoop.ext _ _ fun _ ↦ Subsingleton.elim _ _)⟩
  exact hbij.injective.subsingleton

end Papers.arxiv_2507_06104
