module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bienstock, Matias Villagra,
   "Advanced Cutting-Plane Algorithms for ACOPF", arXiv:2510.21698 (v1),
   https://arxiv.org/abs/2510.21698v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Papers.arxiv_2510_21698.Defs
public import Papers.arxiv_2510_21698.Realification

/-!
# ACOPF Formulations, Schur-Complement LMIs, and SDP Relaxations

Complex and rectangular Alternating Current Optimal Power Flow (`ACOPF-C`, `ACOPF-R`) formulations,
Schur-complement LMI reformulations of apparent-power thermal limits
(`thermalCapacity_iff_posSemidef_arrowSymm`, `branchCapacity_iff_posSemidef_arrowSymm`) and
convex quadratic generator cost epigraphs
(`quadEpigraphMatrix`, `posSemidef_quadEpigraphMatrix_iff`), Hermitian trace-inner-product
measurement matrices $R_{km}, T_{mk}$ (`cosMeasMatrix`, `sinMeasMatrix`), semidefinite
programming relaxations (`SDP-C`, `SDP-R`, `SDP-CR`), rank-one liftings, exact equivalence
between `SDP-C` and `SDP-CR` (`sdpComplexFeasibleEquivSdpCr`, `sdpCrOptVal_eq_sdpComplexOptVal`),
and `EReal`/`ℝ` optimal-value definitions and relaxation bounds from Section II
(`\label{ACOPF-C}`, `pscc2026.tex:451-670`) of
Bienstock and Villagra (`arXiv:2510.21698v1`), formalized under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2510_21698

open scoped ComplexConjugate ComplexOrder Matrix

private lemma posSemidef_vecMulVec_self_star_any {I R : Type*} [CommRing R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] (u : I → R) :
    (Matrix.vecMulVec u (star u)).PosSemidef := by
  refine ⟨by ext i j; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm],
    fun x ↦ ?_⟩
  let z : R := x.sum fun i xi ↦ star xi * u i
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦
      star xi * Matrix.vecMulVec u (star u) i j * xj) = star (star z) * star z := by
    simp only [z, Finsupp.sum, Matrix.vecMulVec_apply, Pi.star_apply, star_sum, star_mul,
      star_star, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  exact star_mul_self_nonneg (star z)

private lemma isHermitian_apply_swap {B : Type*} {X : Matrix B B ℂ} (hX : X.IsHermitian)
    (k m : B) : X m k = conj (X k m) := by
  simpa only [Matrix.conjTranspose_apply, RCLike.star_def] using congrFun (congrFun hX.symm m) k

/-! ### Complex and rectangular ACOPF formulations (`ACOPF-C` and `ACOPF-R`) -/

namespace AcopfNetwork

section Formulations
variable {B E G : Type*}

/-- Feasibility for the complex-voltage ACOPF formulation (`ACOPF-C`) over flow variables `y` and
complex bus voltage phasors `V : B → ℂ`. -/
def IsAcopfComplexFeasible [Fintype E] [Fintype G] (net : AcopfNetwork B E G)
    (y : AcopfFlowVars B E G) (V : B → ℂ) : Prop :=
  net.IsM0Feasible y ∧ (∀ k : B, y.vSq k = ‖V k‖ ^ 2) ∧
  (∀ e : E, ((y.c e : ℝ) : ℂ) =
    (V (net.src e) * conj (V (net.dst e)) + conj (V (net.src e)) * V (net.dst e)) / 2) ∧
  (∀ e : E, ((y.s e : ℝ) : ℂ) =
    (V (net.src e) * conj (V (net.dst e)) - conj (V (net.src e)) * V (net.dst e)) /
      (2 * Complex.I))

lemma isAcopfComplexFeasible_def [Fintype E] [Fintype G] (net : AcopfNetwork B E G)
    (y : AcopfFlowVars B E G) (V : B → ℂ) :
    net.IsAcopfComplexFeasible y V =
      (net.IsM0Feasible y ∧ (∀ k : B, y.vSq k = ‖V k‖ ^ 2) ∧
       (∀ e : E, ((y.c e : ℝ) : ℂ) =
         (V (net.src e) * conj (V (net.dst e)) + conj (V (net.src e)) * V (net.dst e)) / 2) ∧
       (∀ e : E, ((y.s e : ℝ) : ℂ) =
         (V (net.src e) * conj (V (net.dst e)) - conj (V (net.src e)) * V (net.dst e)) /
           (2 * Complex.I))) := rfl

@[simp, grind =]
lemma isAcopfComplexFeasible_iff [Fintype E] [Fintype G] {net : AcopfNetwork B E G}
    {y : AcopfFlowVars B E G} {V : B → ℂ} :
    net.IsAcopfComplexFeasible y V ↔
      net.IsM0Feasible y ∧ (∀ k : B, y.vSq k = ‖V k‖ ^ 2) ∧
      (∀ e : E, ((y.c e : ℝ) : ℂ) =
        (V (net.src e) * conj (V (net.dst e)) + conj (V (net.src e)) * V (net.dst e)) / 2) ∧
      (∀ e : E, ((y.s e : ℝ) : ℂ) =
        (V (net.src e) * conj (V (net.dst e)) - conj (V (net.src e)) * V (net.dst e)) /
          (2 * Complex.I)) := Iff.rfl

/-- Feasibility for the rectangular-coordinate ACOPF formulation (`ACOPF-R`) over flow variables
`y` and real/imaginary bus voltage components `eCoord fCoord : B → ℝ` ($V_k = e_k + j f_k$). -/
def IsAcopfRealFeasible [Fintype E] [Fintype G] (net : AcopfNetwork B E G)
    (y : AcopfFlowVars B E G) (eCoord fCoord : B → ℝ) : Prop :=
  net.IsM0Feasible y ∧ (∀ k : B, y.vSq k = eCoord k ^ 2 + fCoord k ^ 2) ∧
  (∀ e : E, y.c e = eCoord (net.src e) * eCoord (net.dst e) +
    fCoord (net.src e) * fCoord (net.dst e)) ∧
  (∀ e : E, y.s e = eCoord (net.dst e) * fCoord (net.src e) -
    eCoord (net.src e) * fCoord (net.dst e))

lemma isAcopfRealFeasible_def [Fintype E] [Fintype G] (net : AcopfNetwork B E G)
    (y : AcopfFlowVars B E G) (eCoord fCoord : B → ℝ) :
    net.IsAcopfRealFeasible y eCoord fCoord =
      (net.IsM0Feasible y ∧ (∀ k : B, y.vSq k = eCoord k ^ 2 + fCoord k ^ 2) ∧
       (∀ e : E, y.c e = eCoord (net.src e) * eCoord (net.dst e) +
         fCoord (net.src e) * fCoord (net.dst e)) ∧
       (∀ e : E, y.s e = eCoord (net.dst e) * fCoord (net.src e) -
         eCoord (net.src e) * fCoord (net.dst e))) := rfl

@[simp, grind =]
lemma isAcopfRealFeasible_iff [Fintype E] [Fintype G] {net : AcopfNetwork B E G}
    {y : AcopfFlowVars B E G} {eCoord fCoord : B → ℝ} :
    net.IsAcopfRealFeasible y eCoord fCoord ↔
      net.IsM0Feasible y ∧ (∀ k : B, y.vSq k = eCoord k ^ 2 + fCoord k ^ 2) ∧
      (∀ e : E, y.c e = eCoord (net.src e) * eCoord (net.dst e) +
        fCoord (net.src e) * fCoord (net.dst e)) ∧
      (∀ e : E, y.s e = eCoord (net.dst e) * fCoord (net.src e) -
        eCoord (net.src e) * fCoord (net.dst e)) := Iff.rfl

private lemma complex_add_conj_div_two (z : ℂ) : (z + conj z) / 2 = (z.re : ℂ) := by
  apply Complex.ext <;> simp

private lemma complex_sub_conj_div_two_I (z : ℂ) :
    (z - conj z) / (2 * Complex.I) = (z.im : ℂ) := by
  rw [div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
  apply Complex.ext
  · simp
  · simp; ring

/-- Characterization of `IsAcopfComplexFeasible` via real and imaginary parts of $V_k V_m^*$. -/
theorem isAcopfComplexFeasible_iff_re_im [Fintype E] [Fintype G] {net : AcopfNetwork B E G}
    {y : AcopfFlowVars B E G} {V : B → ℂ} :
    net.IsAcopfComplexFeasible y V ↔
      net.IsM0Feasible y ∧ (∀ k : B, y.vSq k = ‖V k‖ ^ 2) ∧
      (∀ e : E, y.c e = (V (net.src e) * conj (V (net.dst e))).re) ∧
      (∀ e : E, y.s e = (V (net.src e) * conj (V (net.dst e))).im) := by
  rw [isAcopfComplexFeasible_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr (forall_congr' fun e ↦ ?_)
    (forall_congr' fun e ↦ ?_)
  · have hconj : conj (V (net.src e) * conj (V (net.dst e))) =
        conj (V (net.src e)) * V (net.dst e) := by simp
    rw [← hconj, complex_add_conj_div_two, Complex.ofReal_inj]
  · have hconj : conj (V (net.src e) * conj (V (net.dst e))) =
        conj (V (net.src e)) * V (net.dst e) := by simp
    rw [← hconj, complex_sub_conj_div_two_I, Complex.ofReal_inj]

/-- Complex-phasor feasibility in `ACOPF-C` is equivalent to rectangular feasibility in `ACOPF-R`
under $e_k = \mathrm{Re}\,V_k$, $f_k = \mathrm{Im}\,V_k$. -/
theorem isAcopfComplexFeasible_iff_isAcopfRealFeasible [Fintype E] [Fintype G]
    {net : AcopfNetwork B E G} {y : AcopfFlowVars B E G} {V : B → ℂ} :
    net.IsAcopfComplexFeasible y V ↔
      net.IsAcopfRealFeasible y (fun k ↦ (V k).re) (fun k ↦ (V k).im) := by
  rw [isAcopfComplexFeasible_iff_re_im, isAcopfRealFeasible_def]
  refine and_congr_right fun _ ↦ and_congr (forall_congr' fun k ↦ ?_)
    (and_congr (forall_congr' fun e ↦ ?_) (forall_congr' fun e ↦ ?_))
  · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring_nf
  · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring_nf
  · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring_nf

/-- Rectangular feasibility in `ACOPF-R` is equivalent to complex-phasor feasibility in `ACOPF-C`
under $V_k = e_k + j f_k$. -/
theorem isAcopfRealFeasible_iff_isAcopfComplexFeasible [Fintype E] [Fintype G]
    {net : AcopfNetwork B E G} {y : AcopfFlowVars B E G} {eCoord fCoord : B → ℝ} :
    net.IsAcopfRealFeasible y eCoord fCoord ↔
      net.IsAcopfComplexFeasible y (fun k ↦ ⟨eCoord k, fCoord k⟩) := by
  rw [isAcopfComplexFeasible_iff_isAcopfRealFeasible]

/-- Objective-preserving bijection between the feasible sets of `ACOPF-C` and `ACOPF-R`. -/
def acopfComplexFeasibleEquivReal [Fintype E] [Fintype G] (net : AcopfNetwork B E G) :
    {p : AcopfFlowVars B E G × (B → ℂ) // net.IsAcopfComplexFeasible p.1 p.2} ≃
      {p : AcopfFlowVars B E G × (B → ℝ) × (B → ℝ) // net.IsAcopfRealFeasible p.1 p.2.1 p.2.2} where
  toFun p := ⟨(p.1.1, fun k ↦ (p.1.2 k).re, fun k ↦ (p.1.2 k).im),
    isAcopfComplexFeasible_iff_isAcopfRealFeasible.mp p.2⟩
  invFun q := ⟨(q.1.1, fun k ↦ ⟨q.1.2.1 k, q.1.2.2 k⟩),
    isAcopfRealFeasible_iff_isAcopfComplexFeasible.mp q.2⟩
  left_inv p := by ext1; exact Prod.ext rfl (funext fun k ↦ Complex.eta (p.1.2 k))
  right_inv _ := by ext1; exact Prod.ext rfl (Prod.ext rfl rfl)

@[simp, grind =]
lemma fst_acopfComplexFeasibleEquivReal [Fintype E] [Fintype G] (net : AcopfNetwork B E G)
    (p : {p : AcopfFlowVars B E G × (B → ℂ) // net.IsAcopfComplexFeasible p.1 p.2}) :
    (net.acopfComplexFeasibleEquivReal p).1.1 = p.1.1 := rfl

end Formulations
end AcopfNetwork

/-! ### Schur-complement LMI reformulations of thermal capacity and quadratic cost epigraphs -/

/-- Branch apparent-power thermal limit $p^2 + q^2 \le u^2$ ($0 \le u$) is equivalent to positive
semidefiniteness of the $3 \times 3$ symmetric arrow matrix `Matrix.arrowSymm u ![p, q]`. -/
theorem thermalCapacity_iff_posSemidef_arrowSymm {p q u : ℝ} (hu : 0 ≤ u) :
    p ^ 2 + q ^ 2 ≤ u ^ 2 ↔ (Matrix.arrowSymm u (WithLp.toLp 2 ![p, q])).toMatrix.PosSemidef := by
  rw [Matrix.posSemidef_toMatrix_arrowSymm_iff]
  have hnorm_sq : ‖(WithLp.toLp 2 ![p, q] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = p ^ 2 + q ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  rw [← sq_le_sq₀ (norm_nonneg _) hu, hnorm_sq]

/-- For a branch `e` with finite nonnegative thermal capacity `net.uCap e = ENNReal.ofReal u`
(`0 ≤ u`), the `ENNReal` capacity bound on both branch directions is equivalent to positive
semidefiniteness of the two arrow matrices for `(pFrom e, qFrom e)` and `(pTo e, qTo e)`. -/
theorem branchCapacity_iff_posSemidef_arrowSymm {B E G : Type*} (net : AcopfNetwork B E G)
    (y : AcopfFlowVars B E G) (e : E) {u : ℝ} (hu : 0 ≤ u) (hcap : net.uCap e = ENNReal.ofReal u) :
    ENNReal.ofReal (max (y.pFrom e ^ 2 + y.qFrom e ^ 2) (y.pTo e ^ 2 + y.qTo e ^ 2)) ≤
        (net.uCap e) ^ 2 ↔
      (Matrix.arrowSymm u (WithLp.toLp 2 ![y.pFrom e, y.qFrom e])).toMatrix.PosSemidef ∧
        (Matrix.arrowSymm u (WithLp.toLp 2 ![y.pTo e, y.qTo e])).toMatrix.PosSemidef := by
  rw [hcap, ← ENNReal.ofReal_pow hu, ENNReal.ofReal_le_ofReal_iff (sq_nonneg u), max_le_iff,
    thermalCapacity_iff_posSemidef_arrowSymm hu, thermalCapacity_iff_posSemidef_arrowSymm hu]

/-- Symmetric $2 \times 2$ Schur-complement matrix
$\begin{pmatrix} 1 & \sqrt{a}\,p \\ \sqrt{a}\,p & t - b p - d \end{pmatrix}$ encoding the convex
quadratic cost epigraph $a p^2 + b p + d \le t$ for $a \ge 0$. -/
noncomputable def quadEpigraphMatrix (a b d p t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => Real.sqrt a * p | 1, 0 => Real.sqrt a * p | 1, 1 => t - b * p - d

lemma quadEpigraphMatrix_def (a b d p t : ℝ) : quadEpigraphMatrix a b d p t =
    Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => Real.sqrt a * p | 1, 0 => Real.sqrt a * p | 1, 1 => t - b * p - d := rfl

/-- `quadEpigraphMatrix a b d p t` is symmetric for all real parameters. -/
theorem isSymm_quadEpigraphMatrix (a b d p t : ℝ) : (quadEpigraphMatrix a b d p t).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Schur-complement LMI equivalence for convex quadratic generator costs: when `0 ≤ a`,
`a * p ^ 2 + b * p + d ≤ t` holds if and only if `quadEpigraphMatrix a b d p t` is positive
semidefinite. -/
theorem posSemidef_quadEpigraphMatrix_iff {a : ℝ} (ha : 0 ≤ a) (b d p t : ℝ) :
    (quadEpigraphMatrix a b d p t).PosSemidef ↔ a * p ^ 2 + b * p + d ≤ t := by
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  refine ⟨fun h ↦ ?_, fun hle ↦ ?_⟩
  · have hdet : 0 ≤ (quadEpigraphMatrix a b d p t).det := h.det_nonneg
    rw [Matrix.det_fin_two] at hdet
    change 0 ≤ 1 * (t - b * p - d) - (Real.sqrt a * p) * (Real.sqrt a * p) at hdet; nlinarith [hsq]
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_quadEpigraphMatrix a b d p t)) fun x ↦ ?_
    rw [star_trivial]
    have hexp : x ⬝ᵥ (quadEpigraphMatrix a b d p t *ᵥ x) =
        (x 0 + Real.sqrt a * p * x 1) ^ 2 + (t - (a * p ^ 2 + b * p + d)) * x 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
        quadEpigraphMatrix_def, Matrix.of_apply]
      calc x 0 * (1 * x 0 + Real.sqrt a * p * x 1) +
            x 1 * (Real.sqrt a * p * x 0 + (t - b * p - d) * x 1)
          = (x 0 + Real.sqrt a * p * x 1) ^ 2 - Real.sqrt a ^ 2 * p ^ 2 * x 1 ^ 2 +
              (t - b * p - d) * x 1 ^ 2 := by ring
        _ = (x 0 + Real.sqrt a * p * x 1) ^ 2 + (t - (a * p ^ 2 + b * p + d)) * x 1 ^ 2 := by
              rw [hsq]; ring
    rw [hexp]; nlinarith [sq_nonneg (x 0 + Real.sqrt a * p * x 1), sq_nonneg (x 1)]

/-! ### Hermitian trace-inner-product measurement matrices $R_{km}$ and $T_{mk}$ -/

private noncomputable def unitComplexMatrix {B : Type*} (a b : B) : Matrix B B ℂ :=
  let _ := Classical.decEq B; Matrix.of fun i j ↦ if i = a ∧ j = b then 1 else 0

private lemma conjTranspose_unitComplexMatrix {B : Type*} (a b : B) :
    (unitComplexMatrix a b)ᴴ = unitComplexMatrix b a := by
  ext i j; simp only [unitComplexMatrix, Matrix.conjTranspose_apply, Matrix.of_apply]
  split_ifs with h1 h2 h2
  · exact star_one _
  · exfalso; exact h2 ⟨h1.2, h1.1⟩
  · exfalso; exact h1 ⟨h2.2, h2.1⟩
  · exact star_zero _

private lemma trace_unitComplexMatrix_mul {B : Type*} [Fintype B] (a b : B) (X : Matrix B B ℂ) :
    ((unitComplexMatrix a b) * X).trace = X b a := by
  classical
  simp only [unitComplexMatrix, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; simp [hjb]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  · intro i _ hia; simp [hia]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

/-- Hermitian cosine measurement matrix $R_{km} = \frac{1}{2}(E_{km} + E_{mk}) \in \mathbb{C}^{B
\times B}$ satisfying $\langle R_{km}, X \rangle = \mathrm{Re}\,\frac{X_{km} + X_{mk}}{2}$. -/
noncomputable def cosMeasMatrix {B : Type*} (k m : B) : Matrix B B ℂ :=
  let _ := Classical.decEq B
  Matrix.of fun i j ↦
    ((if i = k ∧ j = m then (1 : ℂ) else 0) + (if i = m ∧ j = k then (1 : ℂ) else 0)) / 2

lemma cosMeasMatrix_def {B : Type*} (k m : B) : cosMeasMatrix k m = (let _ := Classical.decEq B
    Matrix.of fun i j ↦
      ((if i = k ∧ j = m then (1 : ℂ) else 0) + (if i = m ∧ j = k then (1 : ℂ) else 0)) / 2) := rfl

private lemma cosMeasMatrix_eq_smul {B : Type*} (k m : B) :
    cosMeasMatrix k m = (1 / 2 : ℂ) • (unitComplexMatrix k m + unitComplexMatrix m k) := by
  ext i j
  simp only [cosMeasMatrix_def, unitComplexMatrix, Matrix.of_apply, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul]; ring

/-- `cosMeasMatrix k m` is Hermitian for every pair of buses `k, m : B`. -/
theorem isHermitian_cosMeasMatrix {B : Type*} (k m : B) : (cosMeasMatrix k m).IsHermitian := by
  rw [Matrix.IsHermitian, cosMeasMatrix_eq_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, conjTranspose_unitComplexMatrix, conjTranspose_unitComplexMatrix,
    add_comm]
  have hstar : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  rw [hstar]

/-- Hermitian sine measurement matrix $T_{ab} = \frac{1}{2j}(E_{ab} - E_{ba}) \in \mathbb{C}^{B
\times B}$, scaled so that $\langle T_{mk}, X \rangle = \mathrm{Re}\,\frac{X_{km} - X_{mk}}{2j}$. -/
noncomputable def sinMeasMatrix {B : Type*} (a b : B) : Matrix B B ℂ :=
  let _ := Classical.decEq B
  Matrix.of fun i j ↦ ((if i = a ∧ j = b then (1 : ℂ) else 0) -
    (if i = b ∧ j = a then (1 : ℂ) else 0)) / (2 * Complex.I)

lemma sinMeasMatrix_def {B : Type*} (a b : B) : sinMeasMatrix a b = (let _ := Classical.decEq B
    Matrix.of fun i j ↦ ((if i = a ∧ j = b then (1 : ℂ) else 0) -
      (if i = b ∧ j = a then (1 : ℂ) else 0)) / (2 * Complex.I)) := rfl

private lemma inv_two_mul_I : (1 / (2 * Complex.I) : ℂ) = -(Complex.I / 2) := by
  rw [div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
  calc (1 : ℂ) = -(Complex.I * Complex.I) := by simp
    _ = -(Complex.I / 2) * (2 * Complex.I) := by ring

private lemma sinMeasMatrix_eq_smul {B : Type*} (a b : B) :
    sinMeasMatrix a b = (-(Complex.I / 2)) • (unitComplexMatrix a b - unitComplexMatrix b a) := by
  ext i j; simp only [sinMeasMatrix_def, unitComplexMatrix, Matrix.of_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul, div_eq_mul_inv]
  have hinv : (2 * Complex.I : ℂ)⁻¹ = -(Complex.I / 2) := by simpa using inv_two_mul_I
  rw [hinv]; ring

/-- `sinMeasMatrix a b` is Hermitian for every pair of buses `a, b : B`. -/
theorem isHermitian_sinMeasMatrix {B : Type*} (a b : B) : (sinMeasMatrix a b).IsHermitian := by
  rw [Matrix.IsHermitian, sinMeasMatrix_eq_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sub, conjTranspose_unitComplexMatrix, conjTranspose_unitComplexMatrix]
  have hstar : star (-(Complex.I / 2) : ℂ) = Complex.I / 2 := by simp [RCLike.star_def]; ring
  rw [hstar]; ext i j; simp; ring

/-- Trace pairing against `cosMeasMatrix k m` extracts `((X k m + X m k) / 2).re`. -/
theorem hermTraceInner_cosMeasMatrix {B : Type*} [Fintype B] (k m : B) (X : Matrix B B ℂ) :
    Matrix.hermTraceInner (cosMeasMatrix k m) X = ((X k m + X m k) / 2).re := by
  have htr : ((cosMeasMatrix k m) * X).trace = (X k m + X m k) / 2 := by
    rw [cosMeasMatrix_eq_smul, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul,
      Matrix.trace_add, trace_unitComplexMatrix_mul, trace_unitComplexMatrix_mul, smul_eq_mul]; ring
  exact (congrArg Complex.re htr :)

/-- Trace pairing against `sinMeasMatrix m k` extracts `((X k m - X m k) / (2 * Complex.I)).re`. -/
theorem hermTraceInner_sinMeasMatrix {B : Type*} [Fintype B] (k m : B) (X : Matrix B B ℂ) :
    Matrix.hermTraceInner (sinMeasMatrix m k) X = ((X k m - X m k) / (2 * Complex.I)).re := by
  have htr : ((sinMeasMatrix m k) * X).trace = (X k m - X m k) / (2 * Complex.I) := by
    rw [sinMeasMatrix_eq_smul, Matrix.smul_mul, Matrix.sub_mul, Matrix.trace_smul,
      Matrix.trace_sub, trace_unitComplexMatrix_mul, trace_unitComplexMatrix_mul, smul_eq_mul,
      ← inv_two_mul_I]; ring
  exact (congrArg Complex.re htr :)

/-! ### SDP relaxations `SDP-C`, `SDP-R`, and `SDP-CR` -/

namespace AcopfNetwork

section SdpRelaxations
variable {B E G : Type*}

/-- Feasibility for the complex semidefinite relaxation (`SDP-C`) over operational variables `y`
and complex matrix variable `X : Matrix B B ℂ`. -/
def IsSdpComplexFeasible [Fintype E] [Fintype G] (net : AcopfNetwork B E G)
    (y : AcopfFlowVars B E G) (X : Matrix B B ℂ) : Prop :=
  net.IsM0Feasible y ∧ (∀ k : B, ((y.vSq k : ℝ) : ℂ) = X k k) ∧
  (∀ e : E, ((y.c e : ℝ) : ℂ) = (X (net.src e) (net.dst e) + X (net.dst e) (net.src e)) / 2) ∧
  (∀ e : E, ((y.s e : ℝ) : ℂ) =
    (X (net.src e) (net.dst e) - X (net.dst e) (net.src e)) / (2 * Complex.I)) ∧ X.PosSemidef

lemma isSdpComplexFeasible_def [Fintype E] [Fintype G] (net : AcopfNetwork B E G)
    (y : AcopfFlowVars B E G) (X : Matrix B B ℂ) :
    net.IsSdpComplexFeasible y X =
      (net.IsM0Feasible y ∧ (∀ k : B, ((y.vSq k : ℝ) : ℂ) = X k k) ∧
       (∀ e : E, ((y.c e : ℝ) : ℂ) =
         (X (net.src e) (net.dst e) + X (net.dst e) (net.src e)) / 2) ∧
       (∀ e : E, ((y.s e : ℝ) : ℂ) =
         (X (net.src e) (net.dst e) - X (net.dst e) (net.src e)) / (2 * Complex.I)) ∧
       X.PosSemidef) := rfl

@[simp, grind =]
lemma isSdpComplexFeasible_iff [Fintype E] [Fintype G] {net : AcopfNetwork B E G}
    {y : AcopfFlowVars B E G} {X : Matrix B B ℂ} :
    net.IsSdpComplexFeasible y X ↔
      net.IsM0Feasible y ∧ (∀ k : B, ((y.vSq k : ℝ) : ℂ) = X k k) ∧
      (∀ e : E, ((y.c e : ℝ) : ℂ) =
        (X (net.src e) (net.dst e) + X (net.dst e) (net.src e)) / 2) ∧
      (∀ e : E, ((y.s e : ℝ) : ℂ) =
        (X (net.src e) (net.dst e) - X (net.dst e) (net.src e)) / (2 * Complex.I)) ∧
      X.PosSemidef := Iff.rfl

/-- Real/imaginary coordinate characterization of `IsSdpComplexFeasible`: since `X.PosSemidef`
implies `X.IsHermitian`, the complex linking equations are equivalent to `y.vSq k = (X k k).re`,
`y.c e = (X (net.src e) (net.dst e)).re`, and `y.s e = (X (net.src e) (net.dst e)).im`. -/
theorem isSdpComplexFeasible_iff_re_im [Fintype E] [Fintype G] {net : AcopfNetwork B E G}
    {y : AcopfFlowVars B E G} {X : Matrix B B ℂ} :
    net.IsSdpComplexFeasible y X ↔
      net.IsM0Feasible y ∧ (∀ k : B, y.vSq k = (X k k).re) ∧
      (∀ e : E, y.c e = (X (net.src e) (net.dst e)).re) ∧
      (∀ e : E, y.s e = (X (net.src e) (net.dst e)).im) ∧ X.PosSemidef := by
  rw [isSdpComplexFeasible_def]
  refine ⟨fun ⟨hM0, hv, hc, hs, hX⟩ ↦ ⟨hM0, fun k ↦ congrArg Complex.re (hv k), fun e ↦ ?_,
      fun e ↦ ?_, hX⟩,
    fun ⟨hM0, hv, hc, hs, hX⟩ ↦ ⟨hM0, fun k ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, hX⟩⟩
  · have hce := hc e
    rwa [isHermitian_apply_swap hX.isHermitian (net.src e) (net.dst e), complex_add_conj_div_two,
      Complex.ofReal_inj] at hce
  · have hse := hs e
    rwa [isHermitian_apply_swap hX.isHermitian (net.src e) (net.dst e),
      complex_sub_conj_div_two_I, Complex.ofReal_inj] at hse
  · rw [hv k]; exact hX.isHermitian.coe_re_apply_self k
  · rw [isHermitian_apply_swap hX.isHermitian (net.src e) (net.dst e), complex_add_conj_div_two,
      hc e]
  · rw [isHermitian_apply_swap hX.isHermitian (net.src e) (net.dst e),
      complex_sub_conj_div_two_I, hs e]

/-- Trace-inner-product characterization of `IsSdpComplexFeasible` via `cosMeasMatrix` ($R_{km}$)
and `sinMeasMatrix` ($T_{mk}$). -/
theorem isSdpComplexFeasible_iff_hermTraceInner [Fintype B] [Fintype E] [Fintype G]
    {net : AcopfNetwork B E G} {y : AcopfFlowVars B E G} {X : Matrix B B ℂ} :
    net.IsSdpComplexFeasible y X ↔
      net.IsM0Feasible y ∧
      (∀ k : B, y.vSq k = Matrix.hermTraceInner (cosMeasMatrix k k) X) ∧
      (∀ e : E, y.c e = Matrix.hermTraceInner (cosMeasMatrix (net.src e) (net.dst e)) X) ∧
      (∀ e : E, y.s e = Matrix.hermTraceInner (sinMeasMatrix (net.dst e) (net.src e)) X) ∧
      X.PosSemidef := by
  rw [isSdpComplexFeasible_iff_re_im]
  have hhalf (z : ℂ) : (z + z) / 2 = z := by ring
  refine ⟨fun ⟨hM0, hv, hc, hs, hX⟩ ↦ ⟨hM0, fun k ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, hX⟩,
    fun ⟨hM0, hv, hc, hs, hX⟩ ↦ ⟨hM0, fun k ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, hX⟩⟩
  · rw [hermTraceInner_cosMeasMatrix, hhalf, hv k]
  · rw [hermTraceInner_cosMeasMatrix,
      isHermitian_apply_swap hX.isHermitian (net.src e) (net.dst e),
      complex_add_conj_div_two, Complex.ofReal_re, hc e]
  · rw [hermTraceInner_sinMeasMatrix,
      isHermitian_apply_swap hX.isHermitian (net.src e) (net.dst e),
      complex_sub_conj_div_two_I, Complex.ofReal_re, hs e]
  · rw [hv k, hermTraceInner_cosMeasMatrix, hhalf]
  · rw [hc e, hermTraceInner_cosMeasMatrix,
      isHermitian_apply_swap hX.isHermitian (net.src e) (net.dst e),
      complex_add_conj_div_two, Complex.ofReal_re]
  · rw [hs e, hermTraceInner_sinMeasMatrix,
      isHermitian_apply_swap hX.isHermitian (net.src e) (net.dst e),
      complex_sub_conj_div_two_I, Complex.ofReal_re]

/-- Feasibility for the real Shor semidefinite relaxation (`SDP-R`) over operational variables `y`
and real block matrix `W : Matrix (B ⊕ B) (B ⊕ B) ℝ`. -/
def IsSdpRealFeasible [Fintype E] [Fintype G] (net : AcopfNetwork B E G)
    (y : AcopfFlowVars B E G) (W : Matrix (B ⊕ B) (B ⊕ B) ℝ) : Prop :=
  net.IsM0Feasible y ∧ (∀ k : B, y.vSq k = W (.inl k) (.inl k) + W (.inr k) (.inr k)) ∧
  (∀ e : E, y.c e = W (.inl (net.src e)) (.inl (net.dst e)) +
    W (.inr (net.src e)) (.inr (net.dst e))) ∧
  (∀ e : E, y.s e = W (.inl (net.dst e)) (.inr (net.src e)) -
    W (.inl (net.src e)) (.inr (net.dst e))) ∧ W.PosSemidef

lemma isSdpRealFeasible_def [Fintype E] [Fintype G] (net : AcopfNetwork B E G)
    (y : AcopfFlowVars B E G) (W : Matrix (B ⊕ B) (B ⊕ B) ℝ) :
    net.IsSdpRealFeasible y W =
      (net.IsM0Feasible y ∧ (∀ k : B, y.vSq k = W (.inl k) (.inl k) + W (.inr k) (.inr k)) ∧
       (∀ e : E, y.c e = W (.inl (net.src e)) (.inl (net.dst e)) +
         W (.inr (net.src e)) (.inr (net.dst e))) ∧
       (∀ e : E, y.s e = W (.inl (net.dst e)) (.inr (net.src e)) -
         W (.inl (net.src e)) (.inr (net.dst e))) ∧ W.PosSemidef) := rfl

@[simp, grind =]
lemma isSdpRealFeasible_iff [Fintype E] [Fintype G] {net : AcopfNetwork B E G}
    {y : AcopfFlowVars B E G} {W : Matrix (B ⊕ B) (B ⊕ B) ℝ} :
    net.IsSdpRealFeasible y W ↔
      net.IsM0Feasible y ∧ (∀ k : B, y.vSq k = W (.inl k) (.inl k) + W (.inr k) (.inr k)) ∧
      (∀ e : E, y.c e = W (.inl (net.src e)) (.inl (net.dst e)) +
        W (.inr (net.src e)) (.inr (net.dst e))) ∧
      (∀ e : E, y.s e = W (.inl (net.dst e)) (.inr (net.src e)) -
        W (.inl (net.src e)) (.inr (net.dst e))) ∧ W.PosSemidef := Iff.rfl

/-- Feasibility for the realified complex semidefinite relaxation (`SDP-CR`) over operational
variables `y` and block-realified real matrix `M : Matrix (B ⊕ B) (B ⊕ B) ℝ`. -/
def IsSdpCrFeasible [Fintype E] [Fintype G] (net : AcopfNetwork B E G)
    (y : AcopfFlowVars B E G) (M : Matrix (B ⊕ B) (B ⊕ B) ℝ) : Prop :=
  net.IsM0Feasible y ∧ IsBlockRealified M ∧ (∀ k : B, y.vSq k = M (.inl k) (.inl k)) ∧
  (∀ e : E, y.c e = M (.inl (net.src e)) (.inl (net.dst e))) ∧
  (∀ e : E, y.s e = M (.inr (net.src e)) (.inl (net.dst e))) ∧ M.PosSemidef

lemma isSdpCrFeasible_def [Fintype E] [Fintype G] (net : AcopfNetwork B E G)
    (y : AcopfFlowVars B E G) (M : Matrix (B ⊕ B) (B ⊕ B) ℝ) :
    net.IsSdpCrFeasible y M =
      (net.IsM0Feasible y ∧ IsBlockRealified M ∧ (∀ k : B, y.vSq k = M (.inl k) (.inl k)) ∧
       (∀ e : E, y.c e = M (.inl (net.src e)) (.inl (net.dst e))) ∧
       (∀ e : E, y.s e = M (.inr (net.src e)) (.inl (net.dst e))) ∧ M.PosSemidef) := rfl

lemma isSdpCrFeasible_iff [Fintype E] [Fintype G] {net : AcopfNetwork B E G}
    {y : AcopfFlowVars B E G} {M : Matrix (B ⊕ B) (B ⊕ B) ℝ} :
    net.IsSdpCrFeasible y M ↔
      net.IsM0Feasible y ∧ IsBlockRealified M ∧ (∀ k : B, y.vSq k = M (.inl k) (.inl k)) ∧
      (∀ e : E, y.c e = M (.inl (net.src e)) (.inl (net.dst e))) ∧
      (∀ e : E, y.s e = M (.inr (net.src e)) (.inl (net.dst e))) ∧ M.PosSemidef := Iff.rfl

/-- Rank-one complex lifting: every `ACOPF-C` feasible solution `(y, V)` lifts to an `SDP-C`
feasible solution `(y, Matrix.vecMulVec V (star V))` with identical flow variables and objective. -/
theorem isSdpComplexFeasible_vecMulVec [Fintype E] [Fintype G] {net : AcopfNetwork B E G}
    {y : AcopfFlowVars B E G} {V : B → ℂ} (h : net.IsAcopfComplexFeasible y V) :
    net.IsSdpComplexFeasible y (Matrix.vecMulVec V (star V)) := by
  obtain ⟨hM0, hv, hc, hs⟩ := isAcopfComplexFeasible_iff_re_im.mp h
  refine isSdpComplexFeasible_iff_re_im.mpr
    ⟨hM0, fun k ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, posSemidef_vecMulVec_self_star_any V⟩
  · rw [hv k, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · rw [hc e, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def]
  · rw [hs e, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def]

/-- Rank-one real Shor lifting: every `ACOPF-R` feasible solution `(y, eCoord, fCoord)` lifts to an
`SDP-R` feasible solution `(y, Matrix.vecMulVec (Sum.elim eCoord fCoord) (Sum.elim eCoord fCoord))`
with identical flow variables and objective. -/
theorem isSdpRealFeasible_vecMulVec [Fintype E] [Fintype G] {net : AcopfNetwork B E G}
    {y : AcopfFlowVars B E G} {eCoord fCoord : B → ℝ}
    (h : net.IsAcopfRealFeasible y eCoord fCoord) :
    net.IsSdpRealFeasible y
      (Matrix.vecMulVec (Sum.elim eCoord fCoord) (Sum.elim eCoord fCoord)) := by
  obtain ⟨hM0, hv, hc, hs⟩ := h
  let w : B ⊕ B → ℝ := Sum.elim eCoord fCoord
  have hpsd : (Matrix.vecMulVec w w).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star_any w
  exact ⟨hM0, fun k ↦ by rw [hv k]; simp [Matrix.vecMulVec_apply, sq],
    fun e ↦ by rw [hc e]; simp [Matrix.vecMulVec_apply],
    fun e ↦ by rw [hs e]; simp [Matrix.vecMulVec_apply], hpsd⟩

/-- `Matrix.realify` maps `SDP-C` feasible matrices to `SDP-CR` feasible matrices:
`(y, X.realify)` is `SDP-CR` feasible if and only if `(y, X)` is `SDP-C` feasible. -/
@[simp]
theorem isSdpCrFeasible_realify_iff [Fintype E] [Fintype G] {net : AcopfNetwork B E G}
    {y : AcopfFlowVars B E G} {X : Matrix B B ℂ} :
    net.IsSdpCrFeasible y X.realify ↔ net.IsSdpComplexFeasible y X := by
  rw [isSdpCrFeasible_def, isSdpComplexFeasible_iff_re_im]
  simp only [isBlockRealified_realify_iff, Matrix.realify_apply_inl_inl,
    Matrix.realify_apply_inr_inl, RCLike.re_to_complex, RCLike.im_to_complex,
    posSemidef_realify_iff]
  exact ⟨fun ⟨hM0, _, hv, hc, hs, hX⟩ ↦ ⟨hM0, hv, hc, hs, hX⟩,
    fun ⟨hM0, hv, hc, hs, hX⟩ ↦ ⟨hM0, hX.isHermitian, hv, hc, hs, hX⟩⟩

/-- Inverse realification maps any `SDP-CR` feasible pair `(y, M)` back to an `SDP-C` feasible pair
`(y, ((realifyHermEquiv B).symm ⟨M, hM⟩).toMatrix)`. -/
theorem isSdpComplexFeasible_of_isSdpCrFeasible [Fintype E] [Fintype G]
    {net : AcopfNetwork B E G} {y : AcopfFlowVars B E G} {M : Matrix (B ⊕ B) (B ⊕ B) ℝ}
    (h : net.IsSdpCrFeasible y M) :
    net.IsSdpComplexFeasible y
      ((realifyHermEquiv B).symm ⟨M, mem_blockRealifiedSubmodule.mpr h.2.1⟩).toMatrix := by
  let Msub : blockRealifiedSubmodule B := ⟨M, mem_blockRealifiedSubmodule.mpr h.2.1⟩
  have hreal : ((realifyHermEquiv B).symm Msub).toMatrix.realify = M := by
    simpa only [coe_realifyHermEquiv_apply] using
      congrArg Subtype.val ((realifyHermEquiv B).apply_symm_apply Msub)
  rwa [← isSdpCrFeasible_realify_iff, hreal]

/-- Exact objective-preserving bijection between the feasible sets of `SDP-C` and `SDP-CR`. -/
noncomputable def sdpComplexFeasibleEquivSdpCr [Fintype E] [Fintype G]
    (net : AcopfNetwork B E G) :
    {p : AcopfFlowVars B E G × Matrix B B ℂ // net.IsSdpComplexFeasible p.1 p.2} ≃
      {p : AcopfFlowVars B E G × Matrix (B ⊕ B) (B ⊕ B) ℝ // net.IsSdpCrFeasible p.1 p.2} where
  toFun p := ⟨(p.1.1, p.1.2.realify), isSdpCrFeasible_realify_iff.mpr p.2⟩
  invFun q := ⟨(q.1.1,
      ((realifyHermEquiv B).symm ⟨q.1.2, mem_blockRealifiedSubmodule.mpr q.2.2.1⟩).toMatrix),
    isSdpComplexFeasible_of_isSdpCrFeasible q.2⟩
  left_inv p := by
    ext1; refine Prod.ext rfl (Matrix.realify_injective ?_)
    let Msub : blockRealifiedSubmodule B := ⟨p.1.2.realify, mem_blockRealifiedSubmodule.mpr
      (isBlockRealified_realify_iff.mpr p.prop.2.2.2.2.isHermitian)⟩
    simpa only [coe_realifyHermEquiv_apply] using
      congrArg Subtype.val ((realifyHermEquiv B).apply_symm_apply Msub)
  right_inv q := by
    ext1; refine Prod.ext rfl ?_
    let Msub : blockRealifiedSubmodule B := ⟨q.1.2, mem_blockRealifiedSubmodule.mpr q.2.2.1⟩
    simpa only [coe_realifyHermEquiv_apply] using
      congrArg Subtype.val ((realifyHermEquiv B).apply_symm_apply Msub)

@[simp, grind =]
lemma fst_sdpComplexFeasibleEquivSdpCr [Fintype E] [Fintype G] (net : AcopfNetwork B E G)
    (p : {p : AcopfFlowVars B E G × Matrix B B ℂ // net.IsSdpComplexFeasible p.1 p.2}) :
    (net.sdpComplexFeasibleEquivSdpCr p).1.1 = p.1.1 := rfl

/-- Optimality predicate for `SDP-C`. -/
def IsSdpComplexOptimal [Fintype E] [Fintype G] (net : AcopfNetwork B E G)
    (y : AcopfFlowVars B E G) (X : Matrix B B ℂ) : Prop :=
  net.IsSdpComplexFeasible y X ∧ ∀ y' X', net.IsSdpComplexFeasible y' X' →
    net.objective y ≤ net.objective y'

lemma isSdpComplexOptimal_def [Fintype E] [Fintype G] (net : AcopfNetwork B E G)
    (y : AcopfFlowVars B E G) (X : Matrix B B ℂ) :
    net.IsSdpComplexOptimal y X =
      (net.IsSdpComplexFeasible y X ∧ ∀ y' X', net.IsSdpComplexFeasible y' X' →
        net.objective y ≤ net.objective y') := rfl

/-- Optimality predicate for `SDP-CR`. -/
def IsSdpCrOptimal [Fintype E] [Fintype G] (net : AcopfNetwork B E G)
    (y : AcopfFlowVars B E G) (M : Matrix (B ⊕ B) (B ⊕ B) ℝ) : Prop :=
  net.IsSdpCrFeasible y M ∧ ∀ y' M', net.IsSdpCrFeasible y' M' →
    net.objective y ≤ net.objective y'

lemma isSdpCrOptimal_def [Fintype E] [Fintype G] (net : AcopfNetwork B E G)
    (y : AcopfFlowVars B E G) (M : Matrix (B ⊕ B) (B ⊕ B) ℝ) :
    net.IsSdpCrOptimal y M =
      (net.IsSdpCrFeasible y M ∧ ∀ y' M', net.IsSdpCrFeasible y' M' →
        net.objective y ≤ net.objective y') := rfl

/-- Optimal solutions of `SDP-C` and `SDP-CR` correspond under `Matrix.realify`. -/
theorem isSdpComplexOptimal_iff_isSdpCrOptimal_realify [Fintype E] [Fintype G]
    {net : AcopfNetwork B E G} {y : AcopfFlowVars B E G} {X : Matrix B B ℂ} :
    net.IsSdpComplexOptimal y X ↔ net.IsSdpCrOptimal y X.realify :=
  ⟨fun ⟨hFeas, hOpt⟩ ↦ ⟨isSdpCrFeasible_realify_iff.mpr hFeas, fun y' _ hM' ↦
    hOpt y' _ (isSdpComplexFeasible_of_isSdpCrFeasible hM')⟩,
   fun ⟨hFeas, hOpt⟩ ↦ ⟨isSdpCrFeasible_realify_iff.mp hFeas, fun y' X' hX' ↦
    hOpt y' X'.realify (isSdpCrFeasible_realify_iff.mpr hX')⟩⟩

/-- Every optimal solution `(y, M)` of `SDP-CR` yields an optimal solution of `SDP-C` via
`realifyHermEquiv.symm`. -/
theorem isSdpComplexOptimal_of_isSdpCrOptimal [Fintype E] [Fintype G]
    {net : AcopfNetwork B E G} {y : AcopfFlowVars B E G} {M : Matrix (B ⊕ B) (B ⊕ B) ℝ}
    (h : net.IsSdpCrOptimal y M) :
    net.IsSdpComplexOptimal y
      ((realifyHermEquiv B).symm ⟨M, mem_blockRealifiedSubmodule.mpr h.1.2.1⟩).toMatrix :=
  ⟨isSdpComplexFeasible_of_isSdpCrFeasible h.1,
   fun y' X' hX' ↦ h.2 y' X'.realify (isSdpCrFeasible_realify_iff.mpr hX')⟩

end SdpRelaxations

/-! ### Optimal values in `EReal` and `ℝ` -/

section OptValHelpers
variable {B E G : Type*} [Fintype G]

/-- `EReal`-valued infimum of `net.objective` over any flow-variable subset `S`. -/
noncomputable def optValOfSet (net : AcopfNetwork B E G) (S : Set (AcopfFlowVars B E G)) : EReal :=
  sInf ((fun r : ℝ ↦ (r : EReal)) '' (net.objective '' S))

lemma optValOfSet_def (net : AcopfNetwork B E G) (S : Set (AcopfFlowVars B E G)) :
    net.optValOfSet S = sInf ((fun r : ℝ ↦ (r : EReal)) '' (net.objective '' S)) := rfl

lemma optValOfSet_anti {net : AcopfNetwork B E G} {S₁ S₂ : Set (AcopfFlowVars B E G)}
    (hsub : S₁ ⊆ S₂) : net.optValOfSet S₂ ≤ net.optValOfSet S₁ :=
  sInf_le_sInf (Set.image_mono (Set.image_mono hsub))

lemma optValOfSet_eq_top_iff {net : AcopfNetwork B E G} {S : Set (AcopfFlowVars B E G)} :
    net.optValOfSet S = ⊤ ↔ S = ∅ := by
  refine ⟨fun htop ↦ Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_,
    fun hemp ↦ by simp [optValOfSet_def, hemp]⟩
  have hle : net.optValOfSet S ≤ (net.objective y : EReal) :=
    sInf_le ⟨net.objective y, ⟨y, hy, rfl⟩, rfl⟩
  rw [htop] at hle; exact (not_le_of_gt (EReal.coe_lt_top (net.objective y))) hle

lemma optValOfSet_ne_bot_of_bddBelow {net : AcopfNetwork B E G} {S : Set (AcopfFlowVars B E G)}
    {b : ℝ} (hb : ∀ y ∈ S, b ≤ net.objective y) : net.optValOfSet S ≠ ⊥ := by
  have hle : (b : EReal) ≤ net.optValOfSet S := by
    refine le_sInf ?_; rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hb y hy)
  intro hbot; rw [hbot] at hle; exact (not_le_of_gt (EReal.bot_lt_coe b)) hle

end OptValHelpers

section OptimalValues
variable {B E G : Type*} [Fintype E] [Fintype G]

/-- Optimal value of `ACOPF-C` in `EReal` (`⊤` when infeasible, `⊥` when unbounded below). -/
noncomputable def acopfComplexOptVal (net : AcopfNetwork B E G) : EReal :=
  net.optValOfSet {y | ∃ V : B → ℂ, net.IsAcopfComplexFeasible y V}

lemma acopfComplexOptVal_def (net : AcopfNetwork B E G) : net.acopfComplexOptVal =
    sInf ((fun r : ℝ ↦ (r : EReal)) ''
      (net.objective '' {y | ∃ V : B → ℂ, net.IsAcopfComplexFeasible y V})) := rfl

/-- Optimal value of `ACOPF-R` in `EReal`. -/
noncomputable def acopfRealOptVal (net : AcopfNetwork B E G) : EReal :=
  net.optValOfSet {y | ∃ eCoord fCoord : B → ℝ, net.IsAcopfRealFeasible y eCoord fCoord}

lemma acopfRealOptVal_def (net : AcopfNetwork B E G) : net.acopfRealOptVal =
    sInf ((fun r : ℝ ↦ (r : EReal)) '' (net.objective ''
      {y | ∃ eCoord fCoord : B → ℝ, net.IsAcopfRealFeasible y eCoord fCoord})) := rfl

/-- Optimal value $z_C$ of `SDP-C` in `EReal`. -/
noncomputable def sdpComplexOptVal (net : AcopfNetwork B E G) : EReal :=
  net.optValOfSet {y | ∃ X : Matrix B B ℂ, net.IsSdpComplexFeasible y X}

lemma sdpComplexOptVal_def (net : AcopfNetwork B E G) : net.sdpComplexOptVal =
    sInf ((fun r : ℝ ↦ (r : EReal)) ''
      (net.objective '' {y | ∃ X : Matrix B B ℂ, net.IsSdpComplexFeasible y X})) := rfl

/-- Optimal value $z_R$ of `SDP-R` in `EReal`. -/
noncomputable def sdpRealOptVal (net : AcopfNetwork B E G) : EReal :=
  net.optValOfSet {y | ∃ W : Matrix (B ⊕ B) (B ⊕ B) ℝ, net.IsSdpRealFeasible y W}

lemma sdpRealOptVal_def (net : AcopfNetwork B E G) : net.sdpRealOptVal =
    sInf ((fun r : ℝ ↦ (r : EReal)) '' (net.objective ''
      {y | ∃ W : Matrix (B ⊕ B) (B ⊕ B) ℝ, net.IsSdpRealFeasible y W})) := rfl

/-- Optimal value of `SDP-CR` in `EReal`. -/
noncomputable def sdpCrOptVal (net : AcopfNetwork B E G) : EReal :=
  net.optValOfSet {y | ∃ M : Matrix (B ⊕ B) (B ⊕ B) ℝ, net.IsSdpCrFeasible y M}

lemma sdpCrOptVal_def (net : AcopfNetwork B E G) : net.sdpCrOptVal =
    sInf ((fun r : ℝ ↦ (r : EReal)) '' (net.objective ''
      {y | ∃ M : Matrix (B ⊕ B) (B ⊕ B) ℝ, net.IsSdpCrFeasible y M})) := rfl

/-- Optimal value of the base operational relaxation $M_0$ in `EReal`. -/
noncomputable def m0OptVal (net : AcopfNetwork B E G) : EReal :=
  net.optValOfSet {y | net.IsM0Feasible y}

lemma m0OptVal_def (net : AcopfNetwork B E G) : net.m0OptVal =
    sInf ((fun r : ℝ ↦ (r : EReal)) '' (net.objective '' {y | net.IsM0Feasible y})) := rfl

/-- Optimal value of the purely linear flow relaxation (`IsLinearFlowFeasible`) in `EReal`. -/
noncomputable def linearFlowOptVal (net : AcopfNetwork B E G) : EReal :=
  net.optValOfSet {y | net.IsLinearFlowFeasible y}

lemma linearFlowOptVal_def (net : AcopfNetwork B E G) : net.linearFlowOptVal =
    sInf ((fun r : ℝ ↦ (r : EReal)) '' (net.objective '' {y | net.IsLinearFlowFeasible y})) :=
  rfl

/-- Real-valued optimal value `sInf` of `SDP-C`. -/
noncomputable def sdpComplexValue (net : AcopfNetwork B E G) : ℝ :=
  sInf (net.objective '' {y | ∃ X : Matrix B B ℂ, net.IsSdpComplexFeasible y X})

lemma sdpComplexValue_def (net : AcopfNetwork B E G) : net.sdpComplexValue =
    sInf (net.objective '' {y | ∃ X : Matrix B B ℂ, net.IsSdpComplexFeasible y X}) := rfl

/-- Real-valued optimal value `sInf` of `SDP-R`. -/
noncomputable def sdpRealValue (net : AcopfNetwork B E G) : ℝ :=
  sInf (net.objective '' {y | ∃ W : Matrix (B ⊕ B) (B ⊕ B) ℝ, net.IsSdpRealFeasible y W})

lemma sdpRealValue_def (net : AcopfNetwork B E G) : net.sdpRealValue =
    sInf (net.objective '' {y | ∃ W : Matrix (B ⊕ B) (B ⊕ B) ℝ, net.IsSdpRealFeasible y W}) := rfl

/-- `SDP-R` has optimal value `⊤` ($+\infty$) if and only if `SDP-R` is infeasible. -/
theorem sdpRealOptVal_eq_top_iff (net : AcopfNetwork B E G) :
    net.sdpRealOptVal = ⊤ ↔ ¬ ∃ y W, net.IsSdpRealFeasible y W := by
  rw [sdpRealOptVal, optValOfSet_eq_top_iff, Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h ⟨y, W, hyW⟩ ↦ h y ⟨W, hyW⟩, fun h y ⟨W, hyW⟩ ↦ h ⟨y, W, hyW⟩⟩

/-- Exact optimal-value equality between `ACOPF-C` and `ACOPF-R`. -/
theorem acopfComplexOptVal_eq_acopfRealOptVal (net : AcopfNetwork B E G) :
    net.acopfComplexOptVal = net.acopfRealOptVal :=
  congrArg net.optValOfSet <| Set.ext fun _ ↦
    ⟨fun ⟨_, hV⟩ ↦ ⟨_, _, isAcopfComplexFeasible_iff_isAcopfRealFeasible.mp hV⟩,
     fun ⟨_, _, hR⟩ ↦ ⟨_, isAcopfRealFeasible_iff_isAcopfComplexFeasible.mp hR⟩⟩

/-- Exact optimal-value equality between `SDP-CR` and `SDP-C`. -/
theorem sdpCrOptVal_eq_sdpComplexOptVal (net : AcopfNetwork B E G) :
    net.sdpCrOptVal = net.sdpComplexOptVal :=
  congrArg net.optValOfSet <| Set.ext fun _ ↦
    ⟨fun ⟨_, hM⟩ ↦ ⟨_, isSdpComplexFeasible_of_isSdpCrFeasible hM⟩,
     fun ⟨X, hX⟩ ↦ ⟨X.realify, isSdpCrFeasible_realify_iff.mpr hX⟩⟩

/-- `SDP-C` relaxes `ACOPF-C`: `net.sdpComplexOptVal ≤ net.acopfComplexOptVal`. -/
theorem sdpComplexOptVal_le_acopfComplexOptVal (net : AcopfNetwork B E G) :
    net.sdpComplexOptVal ≤ net.acopfComplexOptVal :=
  optValOfSet_anti fun _ ⟨V, hV⟩ ↦ ⟨Matrix.vecMulVec V (star V), isSdpComplexFeasible_vecMulVec hV⟩

/-- `SDP-R` relaxes `ACOPF-R`: `net.sdpRealOptVal ≤ net.acopfRealOptVal`. -/
theorem sdpRealOptVal_le_acopfRealOptVal (net : AcopfNetwork B E G) :
    net.sdpRealOptVal ≤ net.acopfRealOptVal :=
  optValOfSet_anti fun _ ⟨_, _, hR⟩ ↦ ⟨_, isSdpRealFeasible_vecMulVec hR⟩

/-- `IsLinearFlowFeasible` relaxes $M_0$: `net.linearFlowOptVal ≤ net.m0OptVal`. -/
theorem linearFlowOptVal_le_m0OptVal (net : AcopfNetwork B E G) :
    net.linearFlowOptVal ≤ net.m0OptVal :=
  optValOfSet_anti fun _ hy ↦ (isM0Feasible_iff.mp hy).1

/-- $M_0$ relaxes `SDP-C`: `net.m0OptVal ≤ net.sdpComplexOptVal`. -/
theorem m0OptVal_le_sdpComplexOptVal (net : AcopfNetwork B E G) :
    net.m0OptVal ≤ net.sdpComplexOptVal := optValOfSet_anti fun _ ⟨_, hX⟩ ↦ hX.1

end OptimalValues
end AcopfNetwork

end Papers.arxiv_2510_21698
