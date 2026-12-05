module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Schadt, "Stable Spectral-Volume
   Methods", arXiv:2502.07055, https://arxiv.org/abs/2502.07055. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.SummationByParts.GaussLobattoSBP
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Spectral-Volume Spatial Grids, Legendre Reconstruction, and Fundamental SV Scheme

Formalization of Sections 1.3–1.5 of Lena Schadt, *Stable Spectral-Volume Methods*
(`arXiv:2502.07055`):

1. **Equidistant Spectral-Volume (SV) partition and Control-Volume (CV) subdivision**
   (`main.tex:189-221`, `\eqref{eq:lintrans}`): partition of $[a, b]$ into $N$ equidistant
   spectral volumes $S_i = [x_{i-1/2}, x_{i+1/2}]$ of width $h = (b - a)/N$, subdivided into $k$
   control volumes $C_{i,j} = [x_{i,j-1/2}, x_{i,j+1/2}]$ via reference nodes
   $-1 = \tilde{x}_{1/2} < \dots < \tilde{x}_{k+1/2} = 1$ (specifically the Gauss–Lobatto nodes
   `NumericalAnalysis.SummationByParts.gllRefNodes k`).
2. **Legendre polynomial reconstruction** (`main.tex:223-328`, `\eqref{eq:310}`–`\eqref{eq:316}`):
   cell-average matrix $\mathbf{M} \in \mathbb{R}^{k \times k}$ with entries
   $M_{j,m} = \tilde{h}_j^{-1} \int_{\tilde{x}_{j-1/2}}^{\tilde{x}_{j+1/2}} L_m(x)\,dx$, proof that
   $\mathbf{M}$ is invertible for any strictly increasing partition of $[-1, 1]$ (via the
   fundamental theorem of calculus on polynomial antiderivatives and degree distinctness of
   `Polynomial.legendre`), boundary evaluation matrix $\mathbf{A}$, reconstruction matrix
   $\mathbf{C} = \mathbf{A} \mathbf{M}^{-1}$, exactness on constants
   ($\mathbf{C}\mathbf{1}_k = \mathbf{1}_{k+1}$), and conservation of the reconstructed
   polynomial.
3. **Fundamental SV scheme and SSP-RK3 time integration** (`main.tex:345-436`,
   `\eqref{eq:LLF}`–`\eqref{eq:Runge}`): analytical flux at interior CV interfaces, periodic
   local Lax–Friedrichs flux `NumericalAnalysis.FiniteVolume.laxFriedrichsFlux` at SV boundaries,
   semidiscrete operator $\mathbf{D}$, exact periodic mass conservation, and 3-stage Shu–Osher
   Runge–Kutta integration `ButcherTableau.shuOsherStages`.

## Main declarations

- `Papers.arxiv_2502_07055`: `svWidth`, `svLeftEdge`, `svRightEdge`, `svCenter`, `cvBoundary`,
  `gllCvBoundary`, `refCvWidth`, `cvWidth`, `cvCellAverage`, `legendreCellAvgMatrix`,
  `legendreEvalMatrix`, `isUnit_legendreCellAvgMatrix_det`, `svReconstructMatrix`,
  `svReconstructPoly`, `svReconstructMatrix_mulVec_const`, `sum_cvWidth_mul_cvCellAverage`,
  `svNumericalFlux`, `svSemiDiscreteOp`, `sum_svSemiDiscreteOp_periodic_eq_zero`,
  `svRK3Step`, `svRK3Step_eq_shuOsherStages`.

## Source correspondence

- `main.tex` (`arXiv:2502.07055`, Sections 1.3–1.5):
  - Section 1.3 (`\eqref{eq:lintrans}`, lines 189–221): `svWidth`, `svLeftEdge`, `svRightEdge`,
    `svCenter`, `cvBoundary`, `gllCvBoundary`, `refCvWidth`, `cvWidth`.
  - Section 1.4 (`\eqref{eq:310}`–`\eqref{eq:316}`, lines 223–328): `cvCellAverage`,
    `legendreCellAvgMatrix`, `legendreEvalMatrix`, `isUnit_legendreCellAvgMatrix_det`,
    `svReconstructMatrix`, `svReconstructPoly`, `svReconstructMatrix_mulVec_const`,
    `sum_cvWidth_mul_cvCellAverage`.
  - Section 1.5 (`\eqref{eq:LLF}`–`\eqref{eq:Runge}`, lines 345–436): `svNumericalFlux`,
    `svSemiDiscreteOp`, `sum_svSemiDiscreteOp_periodic_eq_zero`, `svRK3Step`,
    `svRK3Step_eq_shuOsherStages`.

## Formalization Notes

None in Sections 1.3–1.5.
-/

@[expose] public section

open scoped BigOperators Polynomial
open NumericalAnalysis.FiniteVolume NumericalAnalysis.SummationByParts ButcherTableau

namespace Papers.arxiv_2502_07055

/-! ### 1. Equidistant Spectral-Volume Grid and Control-Volume Subdivision -/

section SpatialGrid

/-- Width $h = (b - a) / N$ of each equidistant spectral volume on $[a, b]$. -/
noncomputable def svWidth (a b : ℝ) (N : ℕ) : ℝ :=
  (b - a) / (N : ℝ)

theorem svWidth_def (a b : ℝ) (N : ℕ) : svWidth a b N = (b - a) / (N : ℝ) := rfl

theorem svWidth_pos {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) : 0 < svWidth a b N :=
  div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)

/-- Left interface $x_{i - 1/2} = a + i h$ of the $i$-th spectral volume ($i \in \mathrm{Fin}\; N$,
0-indexed). -/
noncomputable def svLeftEdge (a b : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  a + (i : ℝ) * svWidth a b N

/-- Right interface $x_{i + 1/2} = a + (i + 1) h$ of the $i$-th spectral volume
($i \in \mathrm{Fin}\; N$, 0-indexed). -/
noncomputable def svRightEdge (a b : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  a + ((i : ℝ) + 1) * svWidth a b N

/-- Center $x_i = (x_{i - 1/2} + x_{i + 1/2}) / 2$ of the $i$-th spectral volume. -/
noncomputable def svCenter (a b : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  (svLeftEdge a b N i + svRightEdge a b N i) / 2

theorem svRightEdge_sub_svLeftEdge (a b : ℝ) (N : ℕ) (i : Fin N) :
    svRightEdge a b N i - svLeftEdge a b N i = svWidth a b N := by
  unfold svRightEdge svLeftEdge; ring

theorem svCenter_eq (a b : ℝ) (N : ℕ) (i : Fin N) :
    svCenter a b N i = svLeftEdge a b N i + svWidth a b N / 2 := by
  unfold svCenter svLeftEdge svRightEdge; ring

/-- Control-volume boundary $x_{i, j+1/2} = x_i + \frac{h \tilde{x}_{j+1/2}}{2}$ inside spectral
volume $S_i$ induced by reference nodes $\tilde{x} : \mathrm{Fin}\;(k + 1) \to \mathbb{R}$
(`\eqref{eq:lintrans}`). -/
noncomputable def cvBoundary (a b : ℝ) (N k : ℕ) (xRef : Fin (k + 1) → ℝ)
    (i : Fin N) (j : Fin (k + 1)) : ℝ :=
  svCenter a b N i + svWidth a b N * xRef j / 2

theorem cvBoundary_def (a b : ℝ) (N k : ℕ) (xRef : Fin (k + 1) → ℝ)
    (i : Fin N) (j : Fin (k + 1)) :
    cvBoundary a b N k xRef i j = svCenter a b N i + svWidth a b N * xRef j / 2 := rfl

/-- Control-volume boundaries induced by the Gauss–Lobatto reference nodes `gllRefNodes k` on
$[-1, 1]$. -/
noncomputable def gllCvBoundary (a b : ℝ) (N k : ℕ) (i : Fin N) (j : Fin (k + 1)) : ℝ :=
  cvBoundary a b N k (gllRefNodes k) i j

theorem gllCvBoundary_zero (a b : ℝ) (N k : ℕ) (i : Fin N) :
    gllCvBoundary a b N k i 0 = svLeftEdge a b N i := by
  unfold gllCvBoundary cvBoundary svCenter svLeftEdge svRightEdge
  rw [gllRefNodes_zero]
  ring

theorem gllCvBoundary_last (a b : ℝ) (N : ℕ) {k : ℕ} (hk : 1 ≤ k) (i : Fin N) :
    gllCvBoundary a b N k i (Fin.last k) = svRightEdge a b N i := by
  unfold gllCvBoundary cvBoundary svCenter svLeftEdge svRightEdge
  rw [gllRefNodes_last hk]
  ring

/-- Reference control-volume width $\tilde{h}_j = \tilde{x}_{j+1/2} - \tilde{x}_{j-1/2}$ on
$[-1, 1]$. -/
def refCvWidth {k : ℕ} (xRef : Fin (k + 1) → ℝ) (j : Fin k) : ℝ :=
  xRef j.succ - xRef j.castSucc

theorem refCvWidth_def {k : ℕ} (xRef : Fin (k + 1) → ℝ) (j : Fin k) :
    refCvWidth xRef j = xRef j.succ - xRef j.castSucc := rfl

theorem refCvWidth_pos {k : ℕ} {xRef : Fin (k + 1) → ℝ} (hx : StrictMono xRef) (j : Fin k) :
    0 < refCvWidth xRef j :=
  sub_pos.mpr (hx Fin.castSucc_lt_succ)

private lemma sum_fin_succ_sub {M : Type*} [AddCommGroup M] :
    ∀ (n : ℕ) (f : Fin (n + 1) → M), ∑ j : Fin n, (f j.succ - f j.castSucc) = f (Fin.last n) - f 0
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have hcongr : ∑ i : Fin n, (f i.castSucc.succ - f i.castSucc.castSucc) =
        ∑ i : Fin n, (f i.succ.castSucc - f i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by congr 1
    rw [hcongr, sum_fin_succ_sub n (fun i ↦ f i.castSucc)]
    simp only [Fin.last, Fin.castSucc_zero, Fin.castSucc_mk, Fin.succ_mk]
    abel

theorem sum_refCvWidth {k : ℕ} (xRef : Fin (k + 1) → ℝ) :
    ∑ j : Fin k, refCvWidth xRef j = xRef (Fin.last k) - xRef 0 :=
  sum_fin_succ_sub k xRef

/-- Physical control-volume width $h_j = x_{i,j+1/2} - x_{i,j-1/2} = \frac{h}{2}\tilde{h}_j$. -/
noncomputable def cvWidth (a b : ℝ) (N k : ℕ) (xRef : Fin (k + 1) → ℝ) (j : Fin k) : ℝ :=
  svWidth a b N * refCvWidth xRef j / 2

theorem cvWidth_def (a b : ℝ) (N k : ℕ) (xRef : Fin (k + 1) → ℝ) (j : Fin k) :
    cvWidth a b N k xRef j = svWidth a b N * refCvWidth xRef j / 2 := rfl

theorem cvWidth_eq_boundary_sub (a b : ℝ) (N k : ℕ) (xRef : Fin (k + 1) → ℝ)
    (i : Fin N) (j : Fin k) :
    cvWidth a b N k xRef j =
      cvBoundary a b N k xRef i j.succ - cvBoundary a b N k xRef i j.castSucc := by
  unfold cvWidth refCvWidth cvBoundary; ring

theorem cvWidth_pos {a b : ℝ} {N k : ℕ} {xRef : Fin (k + 1) → ℝ}
    (hab : a < b) (hN : 0 < N) (hx : StrictMono xRef) (j : Fin k) :
    0 < cvWidth a b N k xRef j :=
  div_pos (mul_pos (svWidth_pos hab hN) (refCvWidth_pos hx j)) two_pos

theorem sum_cvWidth_of_endpoints {a b : ℝ} {N k : ℕ} {xRef : Fin (k + 1) → ℝ}
    (hx0 : xRef 0 = -1) (hxk : xRef (Fin.last k) = 1) :
    ∑ j : Fin k, cvWidth a b N k xRef j = svWidth a b N := by
  simp only [cvWidth_def, ← Finset.sum_div, ← Finset.mul_sum, sum_refCvWidth, hxk, hx0]
  ring

end SpatialGrid

/-! ### 2. Legendre Polynomial Reconstruction -/

section Reconstruction

/-- Control-volume cell average
$\bar{u}_{i,j} = \frac{1}{h_j} \int_{x_{i,j-1/2}}^{x_{i,j+1/2}} u(x)\,dx$. -/
noncomputable def cvCellAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (N k : ℕ) (xRef : Fin (k + 1) → ℝ)
    (u : ℝ → E) (i : Fin N) (j : Fin k) : E :=
  (cvWidth a b N k xRef j)⁻¹ •
    ∫ x in cvBoundary a b N k xRef i j.castSucc..cvBoundary a b N k xRef i j.succ, u x

theorem cvCellAverage_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (N k : ℕ) (xRef : Fin (k + 1) → ℝ)
    (u : ℝ → E) (i : Fin N) (j : Fin k) :
    cvCellAverage a b N k xRef u i j =
      (cvWidth a b N k xRef j)⁻¹ •
        ∫ x in cvBoundary a b N k xRef i j.castSucc..cvBoundary a b N k xRef i j.succ, u x := rfl

/-- Legendre modal cell-average matrix $\mathbf{M} \in \mathbb{R}^{k \times k}$ with entries
$M_{j,m} = \frac{1}{\tilde{h}_j} \int_{\tilde{x}_{j-1/2}}^{\tilde{x}_{j+1/2}} L_m(x)\,dx$. -/
noncomputable def legendreCellAvgMatrix {k : ℕ} (xRef : Fin (k + 1) → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun j m ↦
    (refCvWidth xRef j)⁻¹ * ∫ x in xRef j.castSucc..xRef j.succ, (Polynomial.legendre m.1).eval x

theorem legendreCellAvgMatrix_apply {k : ℕ} (xRef : Fin (k + 1) → ℝ) (j m : Fin k) :
    legendreCellAvgMatrix xRef j m =
      (refCvWidth xRef j)⁻¹ *
        ∫ x in xRef j.castSucc..xRef j.succ, (Polynomial.legendre m.1).eval x := rfl

/-- Legendre boundary evaluation matrix $\mathbf{A} \in \mathbb{R}^{(k + 1) \times k}$ with entries
$A_{j,m} = L_m(\tilde{x}_{j+1/2})$. -/
noncomputable def legendreEvalMatrix {k : ℕ} (xRef : Fin (k + 1) → ℝ) :
    Matrix (Fin (k + 1)) (Fin k) ℝ :=
  Matrix.of fun j m ↦ (Polynomial.legendre m.1).eval (xRef j)

theorem legendreEvalMatrix_apply {k : ℕ} (xRef : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) (m : Fin k) :
    legendreEvalMatrix xRef j m = (Polynomial.legendre m.1).eval (xRef j) := rfl

private noncomputable def polyAntideriv (P : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (P.coeff i / ((i : ℝ) + 1)) * Polynomial.X ^ (i + 1)

private lemma natDegree_polyAntideriv_le (P : ℝ[X]) :
    (polyAntideriv P).natDegree ≤ P.natDegree + 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le
    (Finset.range (P.natDegree + 1)) _ fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  calc (Polynomial.C (P.coeff i / ((i : ℝ) + 1)) * Polynomial.X ^ (i + 1)).natDegree
      ≤ (Polynomial.C (P.coeff i / ((i : ℝ) + 1))).natDegree + (Polynomial.X ^ (i + 1)).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 0 + (i + 1) := by simp [Polynomial.natDegree_C]
    _ ≤ P.natDegree + 1 := by omega

private lemma hasDerivAt_polyAntideriv (P : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun t ↦ (polyAntideriv P).eval t) (P.eval x) x := by
  have hfn : (fun t ↦ (polyAntideriv P).eval t) =
      fun t ↦ ∑ i ∈ Finset.range (P.natDegree + 1),
        (P.coeff i / ((i : ℝ) + 1)) * t ^ (i + 1) := by
    ext t
    change (Polynomial.evalRingHom t) (polyAntideriv P) = _
    simp [polyAntideriv, map_sum]
  rw [hfn, Polynomial.eval_eq_sum_range]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (i + 1)) (((i + 1 : ℕ) : ℝ) * x ^ i) x := by
    simpa using hasDerivAt_pow (i + 1) x
  convert hpow.const_mul (P.coeff i / ((i : ℝ) + 1)) using 1
  have hne : ((i : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hne]

private lemma poly_eq_zero_of_all_subinterval_integrals_zero {k : ℕ} {xRef : Fin (k + 1) → ℝ}
    (hx : StrictMono xRef) {P : ℝ[X]} (hdeg : P.natDegree < k)
    (hint : ∀ j : Fin k, ∫ x in xRef j.castSucc..xRef j.succ, P.eval x = 0) :
    P = 0 := by
  let Q : ℝ[X] := polyAntideriv P
  have hQ_eval : ∀ a c : ℝ, Q.eval c - Q.eval a = ∫ x in a..c, P.eval x := fun a c ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_polyAntideriv P x)
      (P.continuous.intervalIntegrable a c)).symm
  have hQ_roots : ∀ j : Fin (k + 1), Q.eval (xRef j) = Q.eval (xRef 0) := by
    intro j
    rcases j with ⟨jv, hjv⟩
    induction jv with
    | zero => rfl
    | succ m ih =>
      have hm : m < k := Nat.lt_of_succ_lt_succ hjv
      have hstep : Q.eval (xRef ⟨m + 1, hjv⟩) - Q.eval (xRef ⟨m, Nat.lt_succ_of_lt hm⟩) = 0 := by
        rw [hQ_eval]
        exact hint ⟨m, hm⟩
      linarith [ih (Nat.lt_succ_of_lt hm)]
  let R : ℝ[X] := Q - Polynomial.C (Q.eval (xRef 0))
  have hR_root : ∀ j : Fin (k + 1), R.eval (xRef j) = 0 := fun j ↦ by
    simp [R, hQ_roots j]
  have hR_zero : R = 0 := by
    by_contra hRne
    have hRdeg : R.natDegree ≤ k := by
      have hQdeg : Q.natDegree ≤ P.natDegree + 1 := natDegree_polyAntideriv_le P
      have hCdeg : (Polynomial.C (Q.eval (xRef 0))).natDegree = 0 := Polynomial.natDegree_C _
      have hsub := Polynomial.natDegree_sub_le Q (Polynomial.C (Q.eval (xRef 0)))
      rw [hCdeg] at hsub
      exact le_trans hsub (by omega)
    have hsub : Finset.univ.image xRef ⊆ R.roots.toFinset := by
      intro r hr
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
      rw [Multiset.mem_toFinset]
      exact (Polynomial.mem_roots hRne).mpr (hR_root j)
    have hcard : k + 1 ≤ R.natDegree := by
      calc k + 1 = (Finset.univ.image xRef).card := by
            rw [Finset.card_image_of_injective _ hx.injective, Finset.card_fin]
        _ ≤ R.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ R.roots.card := Multiset.toFinset_card_le _
        _ ≤ R.natDegree := Polynomial.card_roots' R
    omega
  have hQ_const : Q = Polynomial.C (Q.eval (xRef 0)) := sub_eq_zero.mp hR_zero
  have hderiv_eq : ∀ x : ℝ, P.eval x = 0 := by
    intro x
    have hd1 := hasDerivAt_polyAntideriv P x
    have hd2 : HasDerivAt (fun _ : ℝ ↦ Q.eval (xRef 0)) 0 x := hasDerivAt_const x _
    have hfn : (fun t ↦ (polyAntideriv P).eval t) = (fun _ : ℝ ↦ Q.eval (xRef 0)) := by
      ext t
      change Q.eval t = Q.eval (xRef 0)
      rw [hQ_const, Polynomial.eval_C, Polynomial.eval_C]
    rw [hfn] at hd1
    exact hd1.unique hd2
  by_contra hPne
  have hsub : (Finset.range (P.natDegree + 1)).image (Nat.cast : ℕ → ℝ) ⊆ P.roots.toFinset := by
    intro r hr
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hr
    rw [Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hPne).mpr (hderiv_eq _)
  have hcard : P.natDegree + 1 ≤ P.natDegree := by
    calc P.natDegree + 1 = ((Finset.range (P.natDegree + 1)).image (Nat.cast : ℕ → ℝ)).card := by
          rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
  omega

private lemma linearIndependent_legendre_fin :
    ∀ (k : ℕ), LinearIndependent ℝ (fun m : Fin k ↦ Polynomial.legendre m.1)
  | 0 => linearIndependent_empty_type
  | k + 1 => by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_castSucc] at hc
    have hlast : c (Fin.last k) = 0 := by
      by_contra hne
      rcases eq_or_ne k 0 with rfl | hk
      · rw [Fin.sum_univ_zero, zero_add, Fin.last_zero] at hc
        exact hne ((smul_eq_zero.mp hc).resolve_right (Polynomial.legendre_ne_zero 0))
      · have hterm : c (Fin.last k) • Polynomial.legendre k =
            - ∑ i : Fin k, c i.castSucc • Polynomial.legendre i.1 :=
          eq_neg_of_add_eq_zero_right hc
        have hdeg_lhs : (c (Fin.last k) • Polynomial.legendre k).natDegree = k := by
          rw [← Polynomial.C_mul', Polynomial.natDegree_C_mul hne, Polynomial.natDegree_legendre]
        have hdeg_rhs : (- ∑ i : Fin k, c i.castSucc • Polynomial.legendre i.1).natDegree < k := by
          rw [Polynomial.natDegree_neg]
          refine lt_of_le_of_lt
            (Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun i _ ↦ ?_)
            (Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.zero_lt_one)
          calc (c i.castSucc • Polynomial.legendre i.1).natDegree
              ≤ (Polynomial.legendre i.1).natDegree := Polynomial.natDegree_smul_le _ _
            _ = i.1 := Polynomial.natDegree_legendre i.1
            _ ≤ k - 1 := by omega
        rw [hterm] at hdeg_lhs
        omega
    have hc_rest : ∑ i : Fin k, c i.castSucc • Polynomial.legendre i.1 = 0 := by
      simpa [hlast] using hc
    have hih := Fintype.linearIndependent_iff.mp (linearIndependent_legendre_fin k)
      (fun i : Fin k ↦ c i.castSucc) hc_rest
    intro i
    refine Fin.lastCases hlast (fun j ↦ hih j) i

private lemma intervalIntegrable_sum_fin :
    ∀ {k : ℕ} (g : Fin k → ℝ → ℝ) (a c : ℝ)
      (_ : ∀ m : Fin k, IntervalIntegrable (g m) MeasureTheory.volume a c),
      IntervalIntegrable (fun x ↦ ∑ m : Fin k, g m x) MeasureTheory.volume a c
  | 0, _, a, c, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact intervalIntegrable_const
  | k + 1, g, a, c, hg => by
    have hfn : (fun x ↦ ∑ m : Fin (k + 1), g m x) =
        fun x ↦ (∑ m : Fin k, g m.castSucc x) + g (Fin.last k) x := by
      ext x; rw [Fin.sum_univ_castSucc]
    rw [hfn]
    exact (intervalIntegrable_sum_fin (fun m ↦ g m.castSucc) a c
      (fun m ↦ hg m.castSucc)).add (hg (Fin.last k))

private lemma intervalIntegral_sum_fin {k : ℕ} (g : Fin k → ℝ → ℝ) (a c : ℝ)
    (hg : ∀ m : Fin k, IntervalIntegrable (g m) MeasureTheory.volume a c) :
    ∫ x in a..c, ∑ m : Fin k, g m x = ∑ m : Fin k, ∫ x in a..c, g m x := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp_rw [Fin.sum_univ_castSucc]
    rw [intervalIntegral.integral_add
      (intervalIntegrable_sum_fin (fun m ↦ g m.castSucc) a c (fun m ↦ hg m.castSucc))
      (hg (Fin.last k)),
      ih (fun m ↦ g m.castSucc) (fun m ↦ hg m.castSucc)]

/-- For any strictly increasing reference partition `xRef`, the Legendre cell-average matrix
`legendreCellAvgMatrix xRef` is nonsingular (`IsUnit det`). -/
theorem isUnit_legendreCellAvgMatrix_det {k : ℕ} {xRef : Fin (k + 1) → ℝ}
    (hx : StrictMono xRef) :
    IsUnit (legendreCellAvgMatrix xRef).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨c, hc_ne, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  by_cases hk : k = 0
  · subst hk; exact hc_ne (funext fun i ↦ Fin.elim0 i)
  let P : ℝ[X] := ∑ m : Fin k, Polynomial.C (c m) * Polynomial.legendre m.1
  have hP_deg : P.natDegree < k := by
    refine lt_of_le_of_lt
      (Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun m _ ↦ ?_)
      (Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.zero_lt_one)
    calc (Polynomial.C (c m) * Polynomial.legendre m.1).natDegree
        ≤ (Polynomial.C (c m)).natDegree + (Polynomial.legendre m.1).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + m.1 := Nat.add_le_add (by simp [Polynomial.natDegree_C])
          (le_of_eq (Polynomial.natDegree_legendre m.1))
      _ ≤ k - 1 := by omega
  have hP_int : ∀ j : Fin k, ∫ x in xRef j.castSucc..xRef j.succ, P.eval x = 0 := by
    intro j
    have hrow : ((legendreCellAvgMatrix xRef).mulVec c) j = 0 := by
      rw [hc]; rfl
    simp only [Matrix.mulVec, dotProduct, legendreCellAvgMatrix_apply] at hrow
    have hne : (refCvWidth xRef j)⁻¹ ≠ 0 := inv_ne_zero (refCvWidth_pos hx j).ne'
    have hsum : ∑ m : Fin k, ∫ x in xRef j.castSucc..xRef j.succ,
        c m * (Polynomial.legendre m.1).eval x = 0 := by
      have hfactor : (refCvWidth xRef j)⁻¹ *
          ∑ m : Fin k, (∫ x in xRef j.castSucc..xRef j.succ,
            (Polynomial.legendre m.1).eval x) * c m = 0 := by
        simpa [Finset.mul_sum, mul_left_comm, mul_comm] using hrow
      have h0 := (mul_eq_zero.mp hfactor).resolve_left hne
      calc ∑ m : Fin k, ∫ x in xRef j.castSucc..xRef j.succ,
            c m * (Polynomial.legendre m.1).eval x
          = ∑ m : Fin k, (∫ x in xRef j.castSucc..xRef j.succ,
              (Polynomial.legendre m.1).eval x) * c m := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [intervalIntegral.integral_const_mul, mul_comm]
        _ = 0 := h0
    have heval : (fun x ↦ P.eval x) =
        fun x ↦ ∑ m : Fin k, c m * (Polynomial.legendre m.1).eval x := by
      ext x
      change (Polynomial.evalRingHom x) P = _
      simp [P, map_sum]
    rw [heval, intervalIntegral_sum_fin]
    · exact hsum
    · intro m
      exact ((Polynomial.legendre m.1).continuous.const_mul (c m)).intervalIntegrable _ _
  have hP_zero : P = 0 := poly_eq_zero_of_all_subinterval_integrals_zero hx hP_deg hP_int
  have hlin := Fintype.linearIndependent_iff.mp (linearIndependent_legendre_fin k) c
    (by simpa [P, Algebra.smul_def] using hP_zero)
  exact hc_ne (funext hlin)

/-- Spectral-volume reconstruction matrix $\mathbf{C} = \mathbf{A} \mathbf{M}^{-1} \in
\mathbb{R}^{(k + 1) \times k}$ mapping CV cell averages to CV boundary values
(`\eqref{eq:316}`). -/
noncomputable def svReconstructMatrix {k : ℕ} (xRef : Fin (k + 1) → ℝ) :
    Matrix (Fin (k + 1)) (Fin k) ℝ :=
  legendreEvalMatrix xRef * (legendreCellAvgMatrix xRef)⁻¹

theorem svReconstructMatrix_def {k : ℕ} (xRef : Fin (k + 1) → ℝ) :
    svReconstructMatrix xRef = legendreEvalMatrix xRef * (legendreCellAvgMatrix xRef)⁻¹ := rfl

/-- Reconstructed boundary values $\mathbf{u}_i = \mathbf{C} \cdot \bar{\mathbf{u}}_i$ at all
$k + 1$ CV interfaces of spectral volume $S_i$. -/
noncomputable def svReconstructValues {k : ℕ} (xRef : Fin (k + 1) → ℝ)
    (uBar : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  (svReconstructMatrix xRef).mulVec uBar

/-- Reconstructed polynomial
$p_i(x) = \sum_{m=0}^{k-1} l_{i,m} L_m\left(\frac{2(x - x_i)}{h}\right)$
with Legendre coefficients $\mathbf{l}_i = \mathbf{M}^{-1} \bar{\mathbf{u}}_i$. -/
noncomputable def svReconstructPoly (a b : ℝ) (N k : ℕ) (xRef : Fin (k + 1) → ℝ)
    (i : Fin N) (uBar : Fin k → ℝ) (x : ℝ) : ℝ :=
  let l := ((legendreCellAvgMatrix xRef)⁻¹).mulVec uBar
  ∑ m : Fin k, l m * (Polynomial.legendre m.1).eval (2 * (x - svCenter a b N i) / svWidth a b N)

theorem legendreCellAvgMatrix_mulVec_single_zero {k : ℕ} (hk : 1 ≤ k)
    {xRef : Fin (k + 1) → ℝ} (hx : StrictMono xRef) :
    (legendreCellAvgMatrix xRef).mulVec (Pi.single ⟨0, hk⟩ 1) = fun _ ↦ 1 := by
  ext j
  simp only [Matrix.mulVec, dotProduct, legendreCellAvgMatrix_apply, Pi.single_apply]
  rw [Finset.sum_eq_single ⟨0, hk⟩]
  · simp only [↓reduceIte, mul_one, Polynomial.legendre_zero, Polynomial.eval_one,
      intervalIntegral.integral_const, smul_eq_mul]
    rw [← refCvWidth_def, inv_mul_cancel₀ (refCvWidth_pos hx j).ne']
  · intro m _ hm
    simp [hm]
  · intro hm
    exact absurd (Finset.mem_univ _) hm

/-- Exactness of spectral-volume reconstruction on constant cell averages:
$\mathbf{C} \mathbf{1}_k = \mathbf{1}_{k+1}$ for every $k \ge 1$ and strictly increasing
reference partition `xRef`. -/
theorem svReconstructMatrix_mulVec_const {k : ℕ} (hk : 1 ≤ k)
    {xRef : Fin (k + 1) → ℝ} (hx : StrictMono xRef) (c : ℝ) :
    (svReconstructMatrix xRef).mulVec (fun _ ↦ c) = fun _ ↦ c := by
  have hM_det : IsUnit (legendreCellAvgMatrix xRef).det := isUnit_legendreCellAvgMatrix_det hx
  have h1 : (legendreCellAvgMatrix xRef).mulVec (Pi.single ⟨0, hk⟩ c) = fun _ ↦ c := by
    have h := congrArg (c • ·) (legendreCellAvgMatrix_mulVec_single_zero hk hx)
    ext j
    have hj := congrFun h j
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.mul_sum, mul_left_comm,
      mul_comm] using hj
  have hinv : ((legendreCellAvgMatrix xRef)⁻¹).mulVec (fun _ ↦ c) = Pi.single ⟨0, hk⟩ c := by
    rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM_det, Matrix.one_mulVec]
  ext j
  rw [svReconstructMatrix_def, ← Matrix.mulVec_mulVec, hinv]
  simp only [Matrix.mulVec, dotProduct, legendreEvalMatrix_apply, Pi.single_apply]
  rw [Finset.sum_eq_single ⟨0, hk⟩]
  · simp [Polynomial.legendre_zero]
  · intro m _ hm; simp [hm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma intervalIntegrable_pts_zero_last (f : ℝ → ℝ) :
    ∀ (m : ℕ) (pts : Fin (m + 1) → ℝ)
      (_ : ∀ j : Fin m, IntervalIntegrable f MeasureTheory.volume (pts j.castSucc) (pts j.succ)),
      IntervalIntegrable f MeasureTheory.volume (pts 0) (pts (Fin.last m))
  | 0, pts, _ => by simp
  | m + 1, pts, hint =>
    (intervalIntegrable_pts_zero_last f m (fun i ↦ pts i.castSucc)
      (fun i ↦ hint i.castSucc)).trans (hint (Fin.last m))

private lemma sum_intervalIntegral_fin (f : ℝ → ℝ) :
    ∀ (n : ℕ) (pts : Fin (n + 1) → ℝ)
      (_ : ∀ j : Fin n, IntervalIntegrable f MeasureTheory.volume (pts j.castSucc) (pts j.succ)),
      ∑ j : Fin n, ∫ x in pts j.castSucc..pts j.succ, f x =
        ∫ x in pts 0..pts (Fin.last n), f x
  | 0, _, _ => by simp
  | n + 1, pts, hint => by
    rw [Fin.sum_univ_castSucc]
    have hcongr : ∑ i : Fin n, ∫ x in pts i.castSucc.castSucc..pts i.castSucc.succ, f x =
        ∑ i : Fin n, ∫ x in pts i.castSucc.castSucc..pts i.succ.castSucc, f x :=
      Finset.sum_congr rfl fun i _ ↦ by congr 1
    rw [hcongr, sum_intervalIntegral_fin f n (fun i ↦ pts i.castSucc) (fun i ↦ hint i.castSucc),
      intervalIntegral.integral_add_adjacent_intervals]
    · rfl
    · exact intervalIntegrable_pts_zero_last f n (fun i ↦ pts i.castSucc)
        (fun i ↦ hint i.castSucc)
    · exact hint (Fin.last n)

/-- Total mass inside spectral volume $S_i$ equals $\sum_{j=1}^k h_j \bar{u}_{i,j}$. -/
theorem sum_cvWidth_mul_cvCellAverage {a b : ℝ} {N k : ℕ} {xRef : Fin (k + 1) → ℝ}
    (hab : a < b) (hN : 0 < N) (hx : StrictMono xRef)
    (hx0 : xRef 0 = -1) (hxk : xRef (Fin.last k) = 1) (i : Fin N)
    {u : ℝ → ℝ} (hu : IntervalIntegrable u MeasureTheory.volume
      (svLeftEdge a b N i) (svRightEdge a b N i)) :
    ∑ j : Fin k, cvWidth a b N k xRef j * cvCellAverage a b N k xRef u i j =
      ∫ x in svLeftEdge a b N i..svRightEdge a b N i, u x := by
  have hterm : ∀ j : Fin k,
      cvWidth a b N k xRef j * cvCellAverage a b N k xRef u i j =
        ∫ x in cvBoundary a b N k xRef i j.castSucc..cvBoundary a b N k xRef i j.succ, u x := by
    intro j
    rw [cvCellAverage_def, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (cvWidth_pos hab hN hx j).ne', one_mul]
  simp_rw [hterm]
  have h0 : cvBoundary a b N k xRef i 0 = svLeftEdge a b N i := by
    unfold cvBoundary svCenter svLeftEdge svRightEdge; rw [hx0]; ring
  have hk : cvBoundary a b N k xRef i (Fin.last k) = svRightEdge a b N i := by
    unfold cvBoundary svCenter svLeftEdge svRightEdge; rw [hxk]; ring
  have hmono : Monotone (cvBoundary a b N k xRef i) := by
    intro p q hpq
    unfold cvBoundary
    have hw := (svWidth_pos hab hN).le
    have hxq := hx.monotone hpq
    nlinarith
  have hint_sub : ∀ j : Fin k,
      IntervalIntegrable u MeasureTheory.volume
        (cvBoundary a b N k xRef i j.castSucc) (cvBoundary a b N k xRef i j.succ) := by
    intro j
    refine hu.mono_set ?_
    rw [Set.uIcc_of_le (hmono (Fin.castSucc_le_succ j)),
      Set.uIcc_of_le (by linarith [svWidth_pos hab hN, svRightEdge_sub_svLeftEdge a b N i])]
    rw [← h0, ← hk]
    exact Set.Icc_subset_Icc (hmono (Fin.zero_le _)) (hmono (Fin.le_last _))
  rw [← h0, ← hk]
  exact sum_intervalIntegral_fin u k (cvBoundary a b N k xRef i) hint_sub

end Reconstruction

/-! ### 3. Fundamental Spectral-Volume Scheme and SSP-RK3 Time Stepping -/

section FundamentalSVScheme

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Periodic left neighbor index in `Fin N` (`[NeZero N]`). -/
def periodicPrev {N : ℕ} [NeZero N] (i : Fin N) : Fin N :=
  ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩

/-- Periodic right neighbor index in `Fin N` (`[NeZero N]`). -/
def periodicNext {N : ℕ} [NeZero N] (i : Fin N) : Fin N :=
  ⟨(i.1 + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩

theorem periodicNext_periodicPrev {N : ℕ} [NeZero N] (i : Fin N) :
    periodicNext (periodicPrev i) = i := by
  ext
  simp only [periodicNext, periodicPrev]
  have hi : i.1 < N := i.2
  have hN : 0 < N := NeZero.pos N
  have h1 : i.1 + N - 1 + 1 = i.1 + N := by omega
  rw [Nat.mod_add_mod, h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem periodicPrev_periodicNext {N : ℕ} [NeZero N] (i : Fin N) :
    periodicPrev (periodicNext i) = i := by
  ext
  simp only [periodicNext, periodicPrev]
  have hi : i.1 < N := i.2
  have hN : 0 < N := NeZero.pos N
  have h1 : (i.1 + 1) % N + N - 1 = (i.1 + 1) % N + (N - 1) := by omega
  rw [h1, Nat.mod_add_mod, show i.1 + 1 + (N - 1) = i.1 + N by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- Numerical flux $f^*_{i, j+1/2}$ at CV interface $j \in \mathrm{Fin}\;(k + 1)$ of spectral volume
$i \in \mathrm{Fin}\; N$ under periodic boundary conditions (`\eqref{eq:fnum}`):
- at $j = 0$ (left SV boundary): local Lax–Friedrichs flux between right boundary of SV
  `periodicPrev i` and left boundary of SV `i`;
- at $j = k$ (right SV boundary): local Lax–Friedrichs flux between right boundary of SV `i` and
  left boundary of SV `periodicNext i`;
- at interior CV interfaces $1 \le j \le k - 1$: analytical flux $f(u_{i, j+1/2})$. -/
noncomputable def svNumericalFlux {N k : ℕ} [NeZero N]
    (f : E → E) (cMax : ℝ) (uBdry : Fin N → Fin (k + 1) → E)
    (i : Fin N) (j : Fin (k + 1)) : E :=
  if j.1 = 0 then
    laxFriedrichsFlux f cMax (uBdry (periodicPrev i) (Fin.last k)) (uBdry i 0)
  else if j.1 = k then
    laxFriedrichsFlux f cMax (uBdry i (Fin.last k)) (uBdry (periodicNext i) 0)
  else
    f (uBdry i j)

theorem svNumericalFlux_zero {N k : ℕ} [NeZero N]
    (f : E → E) (cMax : ℝ) (uBdry : Fin N → Fin (k + 1) → E) (i : Fin N) :
    svNumericalFlux f cMax uBdry i 0 =
      laxFriedrichsFlux f cMax (uBdry (periodicPrev i) (Fin.last k)) (uBdry i 0) := by
  simp [svNumericalFlux]

theorem svNumericalFlux_last {N k : ℕ} [NeZero N] (hk : 1 ≤ k)
    (f : E → E) (cMax : ℝ) (uBdry : Fin N → Fin (k + 1) → E) (i : Fin N) :
    svNumericalFlux f cMax uBdry i (Fin.last k) =
      laxFriedrichsFlux f cMax (uBdry i (Fin.last k)) (uBdry (periodicNext i) 0) := by
  have hne : k ≠ 0 := by omega
  simp [svNumericalFlux, hne]

theorem svNumericalFlux_interior {N k : ℕ} [NeZero N]
    (f : E → E) (cMax : ℝ) (uBdry : Fin N → Fin (k + 1) → E)
    (i : Fin N) (j : Fin (k + 1)) (hj0 : j.1 ≠ 0) (hjk : j.1 ≠ k) :
    svNumericalFlux f cMax uBdry i j = f (uBdry i j) := by
  simp [svNumericalFlux, hj0, hjk]

/-- Interface flux continuity across adjacent spectral volumes under periodic boundary conditions:
$f^*_{i+1, 1/2} = f^*_{i, k+1/2}$. -/
theorem svNumericalFlux_periodicNext_zero {N k : ℕ} [NeZero N] (hk : 1 ≤ k)
    (f : E → E) (cMax : ℝ) (uBdry : Fin N → Fin (k + 1) → E) (i : Fin N) :
    svNumericalFlux f cMax uBdry (periodicNext i) 0 =
      svNumericalFlux f cMax uBdry i (Fin.last k) := by
  rw [svNumericalFlux_zero, svNumericalFlux_last hk, periodicPrev_periodicNext]

/-- Semidiscrete spatial operator
$D_{i,j}(\bar{\mathbf{u}}) = \frac{1}{h_j}\left(f^*_{i, j-1/2} - f^*_{i, j+1/2}\right)$
of the fundamental spectral-volume scheme (`\eqref{eq:semidiscrete2}`). -/
noncomputable def svSemiDiscreteOp {N k : ℕ} [NeZero N]
    (h : Fin k → ℝ) (reconstruct : (Fin k → E) → Fin (k + 1) → E)
    (f : E → E) (cMax : ℝ) (uBar : Fin N → Fin k → E) (i : Fin N) (j : Fin k) : E :=
  let uBdry : Fin N → Fin (k + 1) → E := fun r ↦ reconstruct (uBar r)
  (h j)⁻¹ • (svNumericalFlux f cMax uBdry i j.castSucc - svNumericalFlux f cMax uBdry i j.succ)

theorem svSemiDiscreteOp_def {N k : ℕ} [NeZero N]
    (h : Fin k → ℝ) (reconstruct : (Fin k → E) → Fin (k + 1) → E)
    (f : E → E) (cMax : ℝ) (uBar : Fin N → Fin k → E) (i : Fin N) (j : Fin k) :
    svSemiDiscreteOp h reconstruct f cMax uBar i j =
      (h j)⁻¹ • (svNumericalFlux f cMax (fun r ↦ reconstruct (uBar r)) i j.castSucc -
        svNumericalFlux f cMax (fun r ↦ reconstruct (uBar r)) i j.succ) := rfl

private lemma sum_fin_succ_sub_rev {M : Type*} [AddCommGroup M] :
    ∀ (n : ℕ) (f : Fin (n + 1) → M), ∑ j : Fin n, (f j.castSucc - f j.succ) = f 0 - f (Fin.last n)
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_succ_sub_rev n (fun i ↦ f i.castSucc)
    change ∑ i : Fin n, (f i.castSucc.castSucc - f i.castSucc.succ) =
      f 0 - f (Fin.last n).castSucc at ih
    rw [ih]
    simp only [Fin.last, Fin.castSucc_mk, Fin.succ_mk]
    abel

/-- Total change inside spectral volume $S_i$ reduces to the SV boundary flux difference
$f^*_{i, 1/2} - f^*_{i, k+1/2}$. -/
theorem sum_cvWidth_smul_svSemiDiscreteOp {N k : ℕ} [NeZero N]
    {h : Fin k → ℝ} (hh : ∀ j : Fin k, h j ≠ 0)
    (reconstruct : (Fin k → E) → Fin (k + 1) → E)
    (f : E → E) (cMax : ℝ) (uBar : Fin N → Fin k → E) (i : Fin N) :
    ∑ j : Fin k, h j • svSemiDiscreteOp h reconstruct f cMax uBar i j =
      svNumericalFlux f cMax (fun r ↦ reconstruct (uBar r)) i 0 -
        svNumericalFlux f cMax (fun r ↦ reconstruct (uBar r)) i (Fin.last k) := by
  let uBdry : Fin N → Fin (k + 1) → E := fun r ↦ reconstruct (uBar r)
  have hterm : ∀ j : Fin k,
      h j • svSemiDiscreteOp h reconstruct f cMax uBar i j =
        svNumericalFlux f cMax uBdry i j.castSucc - svNumericalFlux f cMax uBdry i j.succ := by
    intro j
    rw [svSemiDiscreteOp_def, smul_smul, mul_inv_cancel₀ (hh j), one_smul]
  simp_rw [hterm]
  exact sum_fin_succ_sub_rev k (fun j ↦ svNumericalFlux f cMax uBdry i j)

/-- Exact periodic conservation of the fundamental spectral-volume scheme:
$\sum_{i=1}^N \sum_{j=1}^k h_j D_{i,j}(\bar{\mathbf{u}}) = 0$. -/
theorem sum_svSemiDiscreteOp_periodic_eq_zero {N k : ℕ} [NeZero N] (hk : 1 ≤ k)
    {h : Fin k → ℝ} (hh : ∀ j : Fin k, h j ≠ 0)
    (reconstruct : (Fin k → E) → Fin (k + 1) → E)
    (f : E → E) (cMax : ℝ) (uBar : Fin N → Fin k → E) :
    ∑ i : Fin N, ∑ j : Fin k, h j • svSemiDiscreteOp h reconstruct f cMax uBar i j = 0 := by
  let uBdry : Fin N → Fin (k + 1) → E := fun r ↦ reconstruct (uBar r)
  simp_rw [sum_cvWidth_smul_svSemiDiscreteOp hh reconstruct f cMax uBar]
  have hbij : Function.Bijective (periodicNext (N := N)) :=
    ⟨fun a b hab ↦ by
      calc a = periodicPrev (periodicNext a) := (periodicPrev_periodicNext a).symm
        _ = periodicPrev (periodicNext b) := congrArg periodicPrev hab
        _ = b := periodicPrev_periodicNext b,
     fun a ↦ ⟨periodicPrev a, periodicNext_periodicPrev a⟩⟩
  have hshift : ∑ i : Fin N, svNumericalFlux f cMax uBdry i 0 =
      ∑ i : Fin N, svNumericalFlux f cMax uBdry (periodicNext i) 0 :=
    (Fintype.sum_bijective periodicNext hbij
      (fun i ↦ svNumericalFlux f cMax uBdry (periodicNext i) 0)
      (fun i ↦ svNumericalFlux f cMax uBdry i 0) (fun _ ↦ rfl)).symm
  rw [Finset.sum_sub_distrib, hshift]
  simp_rw [svNumericalFlux_periodicNext_zero hk]
  exact sub_self _

/-- One 3-stage, 3rd-order Shu–Osher Runge–Kutta time step (`\eqref{eq:Runge}`) applied to a
semidiscrete operator `D : V → V`. -/
noncomputable def svRK3Step {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : V → V) (dt : ℝ) (u0 : V) : V :=
  let u1 := u0 + dt • D u0
  let u2 := (3 / 4 : ℝ) • u0 + (1 / 4 : ℝ) • (u1 + dt • D u1)
  (1 / 3 : ℝ) • u0 + (2 / 3 : ℝ) • (u2 + dt • D u2)

/-- Strong-stability-preserving (SSP) convex functional bound for the 3-stage, 3rd-order
Shu–Osher Runge–Kutta step `svRK3Step` (`\eqref{eq:Runge}`): if `J : V → ℝ` is convex and forward
Euler `u ↦ u + τ • D u` does not increase `J` for `0 ≤ τ ≤ τFE`, then `J (svRK3Step D dt u0) ≤ J u0`
for `0 ≤ dt ≤ τFE`. -/
theorem svRK3Step_strong_stability {V : Type*} [AddCommGroup V] [Module ℝ V]
    {J : V → ℝ} {D : V → V} {τFE dt : ℝ} (u0 : V) (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τFE, ∀ u : V, J (u + τ • D u) ≤ J u)
    (hdt_nonneg : 0 ≤ dt) (hdt_le : dt ≤ τFE) :
    J (svRK3Step D dt u0) ≤ J u0 := by
  have hdt_mem : dt ∈ Set.Icc 0 τFE := ⟨hdt_nonneg, hdt_le⟩
  let u1 := u0 + dt • D u0
  have hu1 : J u1 ≤ J u0 := hFE dt hdt_mem u0
  let w1 := u1 + dt • D u1
  have hw1 : J w1 ≤ J u0 := (hFE dt hdt_mem u1).trans hu1
  let u2 := (3 / 4 : ℝ) • u0 + (1 / 4 : ℝ) • w1
  have hu2 : J u2 ≤ J u0 := by
    have hconv := hJ.2 (Set.mem_univ u0) (Set.mem_univ w1)
      (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    have hle : (3 / 4 : ℝ) * J u0 + (1 / 4 : ℝ) * J w1 ≤ J u0 := by linarith
    exact hconv.trans hle
  let w2 := u2 + dt • D u2
  have hw2 : J w2 ≤ J u0 := (hFE dt hdt_mem u2).trans hu2
  have hconv3 := hJ.2 (Set.mem_univ u0) (Set.mem_univ w2)
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
  have hle3 : (1 / 3 : ℝ) * J u0 + (2 / 3 : ℝ) * J w2 ≤ J u0 := by linarith
  change J ((1 / 3 : ℝ) • u0 + (2 / 3 : ℝ) • w2) ≤ J u0
  exact hconv3.trans hle3

end FundamentalSVScheme

end Papers.arxiv_2502_07055
