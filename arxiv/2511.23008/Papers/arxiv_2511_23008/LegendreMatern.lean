module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessia Caponera, Vinicius Ferreira, Emilio
   Porcu, "Functional Gaussian Fields on Hyperspheres with their Equivalent Gaussian Measures",
   arXiv:2511.23008, https://arxiv.org/abs/2511.23008. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23008.SphericalField
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Analysis.Spectral.DiagonalFredholm
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries

/-!
# Legendre–Matérn Spherical Gaussian Fields and Fourier-Diagonal Schoenberg Operators

This module formalizes Section 3.4 (Equations (13)–(16) and Proposition 3.5) of Caponera,
Ferreira, and Porcu, *Functional Gaussian Fields on Hyperspheres with their Equivalent Gaussian
Measures*, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.23008».fourierDiagSchoenbergOp`: spectral covariance operator sequence
  $b_l = \sum_{k \in \mathbb{Z}} \gamma_{l,k}\, e_k \otimes e_k$ (Eq. (13)) on a separable real
  Hilbert space $\mathcal{H}$ equipped with an orthonormal basis $\{e_k\}_{k \in \mathbb{Z}}$,
  together with `isStrictlyPositiveSchoenbergOperatorSeq_fourierDiagSchoenbergOp` and
  `operatorTrace_fourierDiagSchoenbergOp` (Eq. (14)).
* `Papers.«arxiv-2511.23008».fourierDiagSchoenbergOp_hilbertSchmidt_equiv_iff`: Hilbert–Schmidt
  equivalence series characterization (Eq. (15)) for Fourier-diagonal covariance operators.
* `Papers.«arxiv-2511.23008».legendreMaternGamma`: Legendre–Matérn spectral weights on
  $\mathbb{S}^2$ (Eq. (16)), trace-class regime characterization for $\nu > 1/2$, and
  non-summability / non-trace-class counterexamples for $0 < \nu \le 1/2$ (including the
  concrete boundary case $\nu = 1/2$, $\alpha = 1$, $\sigma = 1$).
* `Papers.«arxiv-2511.23008».legendreMatern_summable_iff` and
  `Papers.«arxiv-2511.23008».legendreMatern_hilbertSchmidt_equiv_iff`: operator-level Proposition
  3.5, establishing the Hilbert–Schmidt equivalence series condition if and only if
  $\sigma^{(1)} = \sigma^{(2)}$ and $\nu^{(1)} = \nu^{(2)}$ (see `LegendreMaternEquiv` for the
  `MeasureEquiv` conclusions on periodic $L^2([0, 1])$ and $\ell^2(\mathbb{Z}, \mathbb{R})$).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set InnerProductSpace ContinuousLinearMap
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2511_23008

/-! ### Section 1: Symmetric $\mathbb{Z}$-series and Fourier-diagonal Schoenberg operators -/

section FourierDiagonalOperators

private def intZeroPart (g : ℤ → ℝ) (z : ℤ) : ℝ := if z = 0 then g 0 else 0
private def intPosPart (g : ℤ → ℝ) (z : ℤ) : ℝ := if 0 < z then g z else 0
private def intNegPart (g : ℤ → ℝ) (z : ℤ) : ℝ := if z < 0 then g z else 0

private lemma int_eq_parts (g : ℤ → ℝ) (z : ℤ) :
    g z = intZeroPart g z + intPosPart g z + intNegPart g z := by
  dsimp only [intZeroPart, intPosPart, intNegPart]
  split_ifs with h1 h2 h3 <;> first | omega | subst h1; ring | ring

private lemma hasSum_intPosPart {g : ℤ → ℝ}
    (hsumm : Summable (fun k : ℕ ↦ g ((k + 1 : ℕ) : ℤ))) :
    HasSum (intPosPart g) (∑' k : ℕ, g ((k + 1 : ℕ) : ℤ)) := by
  have hcomp : (intPosPart g ∘ fun k : ℕ ↦ ((k + 1 : ℕ) : ℤ)) =
      fun k : ℕ ↦ g ((k + 1 : ℕ) : ℤ) := by
    ext k; dsimp only [Function.comp_apply, intPosPart]; rw [ite_eq_left_iff.mpr (fun h ↦ by omega)]
  refine (Function.Injective.hasSum_iff
    (fun _ _ h ↦ Nat.succ.inj (Int.ofNat.inj h)) ?_).mp (hcomp ▸ hsumm.hasSum)
  intro z hz; refine ite_eq_right_iff.mpr fun hpos ↦ (hz ?_).elim
  cases z with
  | ofNat n => cases n with | zero => simp at hpos | succ k => exact ⟨k, rfl⟩
  | negSucc k => simp at hpos

private lemma hasSum_intNegPart {g : ℤ → ℝ} (hsym : ∀ k : ℤ, g (-k) = g k)
    (hsumm : Summable (fun k : ℕ ↦ g ((k + 1 : ℕ) : ℤ))) :
    HasSum (intNegPart g) (∑' k : ℕ, g ((k + 1 : ℕ) : ℤ)) := by
  have hcomp : (intNegPart g ∘ fun k : ℕ ↦ Int.negSucc k) =
      fun k : ℕ ↦ g ((k + 1 : ℕ) : ℤ) := by
    ext k; dsimp only [Function.comp_apply, intNegPart]
    rw [ite_eq_left_iff.mpr (fun h ↦ by omega), Int.negSucc_eq, hsym]; rfl
  refine (Function.Injective.hasSum_iff
    (fun _ _ h ↦ Int.negSucc.inj h) ?_).mp (hcomp ▸ hsumm.hasSum)
  intro z hz; refine ite_eq_right_iff.mpr fun hneg ↦ (hz ?_).elim
  cases z with
  | ofNat n => exact False.elim (not_lt.mpr (Int.natCast_nonneg n) hneg)
  | negSucc k => exact ⟨k, rfl⟩

private lemma hasSum_int_of_even {g : ℤ → ℝ} (hsym : ∀ k : ℤ, g (-k) = g k)
    (hsumm : Summable (fun k : ℕ ↦ g ((k + 1 : ℕ) : ℤ))) :
    HasSum g (g 0 + 2 * ∑' k : ℕ, g ((k + 1 : ℕ) : ℤ)) := by
  have h0 : HasSum (intZeroPart g) (g 0) :=
    hasSum_single (0 : ℤ) fun _ hz ↦ ite_eq_right_iff.mpr fun h ↦ (hz h).elim
  convert ((h0.add (hasSum_intPosPart hsumm)).add
    (hasSum_intNegPart hsym hsumm)).congr_fun (int_eq_parts g) using 1; ring

private lemma summable_int_iff_of_even {g : ℤ → ℝ} (hsym : ∀ k : ℤ, g (-k) = g k) :
    Summable g ↔ Summable (fun k : ℕ ↦ g ((k + 1 : ℕ) : ℤ)) :=
  ⟨fun hg ↦ hg.comp_injective (fun _ _ h ↦ Nat.succ.inj (Int.ofNat.inj h)),
    fun h ↦ (hasSum_int_of_even hsym h).summable⟩

private lemma tsum_int_eq_of_even {g : ℤ → ℝ} (hsym : ∀ k : ℤ, g (-k) = g k)
    (hsumm : Summable (fun k : ℕ ↦ g ((k + 1 : ℕ) : ℤ))) :
    (∑' k : ℤ, g k) = g 0 + 2 * ∑' k : ℕ, g ((k + 1 : ℕ) : ℤ) :=
  (hasSum_int_of_even hsym hsumm).tsum_eq

private lemma bddAbove_abs_of_summable_nonneg {ι : Type*} {w : ι → ℝ}
    (hnn : ∀ i, 0 ≤ w i) (hsumm : Summable w) : BddAbove (Set.range fun i ↦ |w i|) := by
  refine ⟨∑' i, w i, ?_⟩; rintro _ ⟨i, rfl⟩; dsimp only
  rw [abs_of_nonneg (hnn i)]; exact hsumm.le_tsum i (fun j _ ↦ hnn j)

private lemma bddAbove_abs_sqrt_of_bddAbove {ι : Type*} {w : ι → ℝ}
    (hnn : ∀ i, 0 ≤ w i) (hbdd : BddAbove (Set.range fun i ↦ |w i|)) :
    BddAbove (Set.range fun i ↦ |Real.sqrt (w i)|) := by
  obtain ⟨C, hC⟩ := hbdd; refine ⟨Real.sqrt (max C 0), ?_⟩; rintro _ ⟨i, rfl⟩; dsimp only
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt
    ((by simpa [abs_of_nonneg (hnn i)] using hC ⟨i, rfl⟩ : w i ≤ C).trans (le_max_left C 0))

/-- Canonical orthonormal basis of $\ell^2(\mathbb{Z}, \mathbb{R})$ indexed by $\mathbb{Z}$,
modeling the real Fourier basis $\{1\} \cup \{\sqrt{2}\cos(2\pi k t),
\sqrt{2}\sin(2\pi k t)\}_{k \ge 1}$ of periodic $L^2([0, 1])$. -/
def intL2Basis : HilbertBasis ℤ ℝ (lp (fun _ : ℤ ↦ ℝ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℤ ↦ ℝ) 2))

/-- Definitional unfolding of `intL2Basis`. -/
theorem intL2Basis_def :
    intL2Basis = HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℤ ↦ ℝ) 2)) := by
  unfold intL2Basis; rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma clm_eq_of_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℝ H)
    {S T : H →L[ℝ] H} (h : ∀ i : ι, S (b i) = T (b i)) : S = T := by
  refine ContinuousLinearMap.ext fun u ↦ b.repr.injective ?_
  ext i; rw [b.repr_apply_apply, b.repr_apply_apply]
  have hsum (R : H →L[ℝ] H) : HasSum (fun k : ι ↦ ⟪b i, b.repr u k • R (b k)⟫) ⟪b i, R u⟫ :=
    (((b.hasSum_repr u).mapL R).mapL (innerSL ℝ (b i))).congr_fun fun k ↦ by
      rw [innerSL_apply_apply, map_smul]
  have h1' := hsum S; simp_rw [h] at h1'; exact h1'.unique (hsum T)

omit [CompleteSpace H] in
private lemma diagonalCLM_norm_sq (e : HilbertBasis ℤ ℝ H) (w : ℤ → ℝ)
    (hbdd : BddAbove (Set.range fun k : ℤ ↦ |w k|)) (k : ℤ) :
    ‖e.diagonalCLM w hbdd (e k)‖ ^ 2 = w k ^ 2 := by
  rw [e.diagonalCLM_basis _ hbdd k, norm_smul, Real.norm_eq_abs, e.orthonormal.1 k, mul_one,
    sq_abs]

private lemma diagonalCLM_isHilbertSchmidt_of_summable_sq (e : HilbertBasis ℤ ℝ H)
    (w : ℤ → ℝ) (hbdd : BddAbove (Set.range fun k : ℤ ↦ |w k|))
    (hsumm : Summable (fun k : ℤ ↦ w k ^ 2)) : (e.diagonalCLM w hbdd).IsHilbertSchmidt := by
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ e,
    ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
  exact hsumm.congr fun k ↦ (diagonalCLM_norm_sq e w hbdd k).symm

private lemma diagonalCLM_hilbertSchmidtNorm_sq (e : HilbertBasis ℤ ℝ H)
    (w : ℤ → ℝ) (hbdd : BddAbove (Set.range fun k : ℤ ↦ |w k|))
    (hhs : (e.diagonalCLM w hbdd).IsHilbertSchmidt) :
    (e.diagonalCLM w hbdd).hilbertSchmidtNorm ^ 2 = ∑' k : ℤ, w k ^ 2 := by
  rw [← hhs.tsum_norm_sq_apply e]; exact tsum_congr (diagonalCLM_norm_sq e w hbdd)

/-- Fourier-diagonal spectral covariance operator sequence (Eq. (13)):
$b_l = \sum_{k = -\infty}^{\infty} \gamma_{l,k}\, e_k \otimes e_k$. -/
def fourierDiagSchoenbergOp (e : HilbertBasis ℤ ℝ H) (γ : ℕ → ℤ → ℝ) (l : ℕ) : H →L[ℝ] H :=
  @dite _ (BddAbove (Set.range fun k : ℤ ↦ |γ l k|)) (Classical.propDecidable _)
    (fun hbdd ↦ e.diagonalCLM (γ l) hbdd) (fun _ ↦ 0)

omit [CompleteSpace H] in
/-- Eigenvector action $b_l e_k = \gamma_{l,k} e_k$ of `fourierDiagSchoenbergOp`. -/
theorem fourierDiagSchoenbergOp_apply_basis (e : HilbertBasis ℤ ℝ H) (γ : ℕ → ℤ → ℝ) (l : ℕ)
    (hbdd : BddAbove (Set.range fun k : ℤ ↦ |γ l k|)) (k : ℤ) :
    fourierDiagSchoenbergOp e γ l (e k) = γ l k • e k := by
  rw [fourierDiagSchoenbergOp, dite_eq_left hbdd, e.diagonalCLM_basis]

omit [CompleteSpace H] in
private lemma fourierDiagSchoenbergOp_isPositive (e : HilbertBasis ℤ ℝ H) (γ : ℕ → ℤ → ℝ)
    (l : ℕ) (hnn : ∀ k : ℤ, 0 ≤ γ l k) (hbdd : BddAbove (Set.range fun k : ℤ ↦ |γ l k|)) :
    (fourierDiagSchoenbergOp e γ l).IsPositive := by
  rw [fourierDiagSchoenbergOp, dite_eq_left hbdd, ContinuousLinearMap.isPositive_iff]
  refine ⟨e.isSymmetric_diagonalCLM (γ l) hbdd, fun u ↦ ?_⟩
  rw [e.inner_diagonalCLM_self_eq_tsum (γ l) hbdd u]
  exact tsum_nonneg fun k ↦ mul_nonneg (hnn k) (sq_nonneg _)

private lemma fourierDiagSchoenbergOp_mem_traceClass (e : HilbertBasis ℤ ℝ H) (γ : ℕ → ℤ → ℝ)
    (l : ℕ) (hnn : ∀ k : ℤ, 0 ≤ γ l k) (hsumm : Summable (γ l)) :
    fourierDiagSchoenbergOp e γ l ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
  have hbdd := bddAbove_abs_of_summable_nonneg hnn hsumm
  have hsqrt_bdd := bddAbove_abs_sqrt_of_bddAbove hnn hbdd
  let S : H →L[ℝ] H := e.diagonalCLM (fun k : ℤ ↦ Real.sqrt (γ l k)) hsqrt_bdd
  have hS_hs := diagonalCLM_isHilbertSchmidt_of_summable_sq e _ hsqrt_bdd
    (hsumm.congr fun k ↦ by rw [Real.sq_sqrt (hnn k)])
  rw [show fourierDiagSchoenbergOp e γ l = S ∘L S by
    refine clm_eq_of_hilbertBasis e fun k ↦ ?_; dsimp only [S]
    rw [fourierDiagSchoenbergOp_apply_basis e γ l hbdd k, ContinuousLinearMap.comp_apply,
      e.diagonalCLM_basis, map_smul, e.diagonalCLM_basis, smul_smul, Real.mul_self_sqrt (hnn k)]]
  exact hS_hs.comp_mem_traceClass hS_hs

/-- Exact operator trace formula (Eq. (14)):
$\mathrm{tr}(b_l) = \gamma_{l,0} + 2\sum_{k=1}^\infty \gamma_{l,k}$. -/
theorem operatorTrace_fourierDiagSchoenbergOp (e : HilbertBasis ℤ ℝ H) (γ : ℕ → ℤ → ℝ) (l : ℕ)
    (hsym : ∀ k : ℤ, γ l (-k) = γ l k) (hnn : ∀ k : ℤ, 0 ≤ γ l k)
    (hsumm : Summable (fun k : ℕ ↦ γ l ((k + 1 : ℕ) : ℤ))) :
    (fourierDiagSchoenbergOp e γ l).operatorTrace =
      γ l 0 + 2 * ∑' k : ℕ, γ l ((k + 1 : ℕ) : ℤ) := by
  have hsummZ : Summable (γ l) := (summable_int_iff_of_even hsym).mpr hsumm
  have hbdd := bddAbove_abs_of_summable_nonneg hnn hsummZ
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
    (fourierDiagSchoenbergOp_mem_traceClass e γ l hnn hsummZ) e,
    show (fun k : ℤ ↦ ⟪e k, fourierDiagSchoenbergOp e γ l (e k)⟫) = γ l by
      ext k; rw [fourierDiagSchoenbergOp_apply_basis e γ l hbdd k, inner_smul_right,
        real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow, mul_one],
    tsum_int_eq_of_even hsym hsumm]

/-- Under symmetry, positivity, and the trace-class summability condition Eq. (14),
`fourierDiagSchoenbergOp e γ` is a strictly positive $d$-functional Schoenberg operator
sequence for every $d \ge 1$. -/
theorem isStrictlyPositiveSchoenbergOperatorSeq_fourierDiagSchoenbergOp
    (e : HilbertBasis ℤ ℝ H) {d : ℕ} (_ : 1 ≤ d) {γ : ℕ → ℤ → ℝ}
    (hsym : ∀ l : ℕ, ∀ k : ℤ, γ l (-k) = γ l k)
    (hpos : ∀ l : ℕ, ∀ k : ℤ, 0 < γ l k)
    (hsumm_k : ∀ l : ℕ, Summable (fun k : ℕ ↦ γ l ((k + 1 : ℕ) : ℤ)))
    (hsumm_l : Summable (fun l : ℕ ↦ (sphericalHarmonicDim d l : ℝ) *
      (γ l 0 + 2 * ∑' k : ℕ, γ l ((k + 1 : ℕ) : ℤ)))) :
    IsStrictlyPositiveSchoenbergOperatorSeq d (fourierDiagSchoenbergOp e γ) := by
  have hnn (l : ℕ) (k : ℤ) : 0 ≤ γ l k := (hpos l k).le
  have hbdd (l : ℕ) :=
    bddAbove_abs_of_summable_nonneg (hnn l) ((summable_int_iff_of_even (hsym l)).mpr (hsumm_k l))
  exact
    { isPositive := fun l ↦ fourierDiagSchoenbergOp_isPositive e γ l (hnn l) (hbdd l)
      mem_traceClass := fun l ↦ fourierDiagSchoenbergOp_mem_traceClass e γ l (hnn l)
        ((summable_int_iff_of_even (hsym l)).mpr (hsumm_k l))
      summable_dim_mul_trace := hsumm_l.congr fun l ↦ by
        rw [operatorTrace_fourierDiagSchoenbergOp e γ l (hsym l) (hnn l) (hsumm_k l)]
      ker_eq_bot := fun l ↦ by
        rw [fourierDiagSchoenbergOp, dite_eq_left (hbdd l), Submodule.eq_bot_iff]
        intro u hu; rw [e.mem_ker_diagonalCLM_iff] at hu
        apply e.repr.injective; ext k; simp [hu k (hpos l k).ne'] }

private lemma cfc_sqrt_fourierDiagSchoenbergOp (e : HilbertBasis ℤ ℝ H) {γ : ℕ → ℤ → ℝ}
    (l : ℕ) (hnn : ∀ k : ℤ, 0 ≤ γ l k) (hbdd : BddAbove (Set.range fun k : ℤ ↦ |γ l k|)) :
    CFC.sqrt (fourierDiagSchoenbergOp e γ l) =
      e.diagonalCLM (fun k : ℤ ↦ Real.sqrt (γ l k)) (bddAbove_abs_sqrt_of_bddAbove hnn hbdd) := by
  let hsqrt_bdd := bddAbove_abs_sqrt_of_bddAbove hnn hbdd
  refine CFC.sqrt_unique ?_ ?_
  · refine clm_eq_of_hilbertBasis e fun k ↦ ?_
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      e.diagonalCLM_basis _ hsqrt_bdd k, map_smul, e.diagonalCLM_basis _ hsqrt_bdd k,
      smul_smul, Real.mul_self_sqrt (hnn k), ← fourierDiagSchoenbergOp_apply_basis e γ l hbdd k]
  · rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
    exact ⟨e.isSymmetric_diagonalCLM _ hsqrt_bdd, fun u ↦ by
      rw [e.inner_diagonalCLM_self_eq_tsum _ hsqrt_bdd u]
      exact tsum_nonneg fun k ↦ mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)⟩

/-- Equivalence series identity (Eq. (15)): for symmetric positive weight families $\gamma_1,
\gamma_2$ satisfying Eq. (14), there exists a sequence of self-adjoint Hilbert–Schmidt
perturbations $d_l$ with $\ker(I + d_l) = \{0\}$, $b_l^{(1)} = (b_l^{(2)})^{1/2}(I + d_l)
(b_l^{(2)})^{1/2}$, and $\sum_{l=0}^\infty h(l)\,\|d_l\|_{\mathcal{L}_2(\mathcal{H})}^2 < \infty$
if and only if $\sum_{(l, k) \in \mathbb{N} \times \mathbb{N}} h(l)
(\gamma_1(l, k)/\gamma_2(l, k) - 1)^2 < \infty$. -/
theorem fourierDiagSchoenbergOp_hilbertSchmidt_equiv_iff
    (e : HilbertBasis ℤ ℝ H) {d : ℕ} (hd : 1 ≤ d) {γ₁ γ₂ : ℕ → ℤ → ℝ}
    (hsym₁ : ∀ l : ℕ, ∀ k : ℤ, γ₁ l (-k) = γ₁ l k)
    (hsym₂ : ∀ l : ℕ, ∀ k : ℤ, γ₂ l (-k) = γ₂ l k)
    (hpos₁ : ∀ l : ℕ, ∀ k : ℤ, 0 < γ₁ l k)
    (hpos₂ : ∀ l : ℕ, ∀ k : ℤ, 0 < γ₂ l k)
    (hsumm₁ : ∀ l : ℕ, Summable (fun k : ℕ ↦ γ₁ l ((k + 1 : ℕ) : ℤ)))
    (hsumm₂ : ∀ l : ℕ, Summable (fun k : ℕ ↦ γ₂ l ((k + 1 : ℕ) : ℤ))) :
    (∃ D : ℕ → (H →L[ℝ] H),
      (∀ l : ℕ, IsSelfAdjoint (D l) ∧ (D l).IsHilbertSchmidt ∧
        LinearMap.ker ((1 + D l : H →L[ℝ] H) : H →ₗ[ℝ] H) = ⊥ ∧
        fourierDiagSchoenbergOp e γ₁ l =
          CFC.sqrt (fourierDiagSchoenbergOp e γ₂ l) ∘L (1 + D l) ∘L
            CFC.sqrt (fourierDiagSchoenbergOp e γ₂ l)) ∧
      Summable (fun l : ℕ ↦ (sphericalHarmonicDim d l : ℝ) * (D l).hilbertSchmidtNorm ^ 2)) ↔
    Summable (fun p : ℕ × ℕ ↦
      (sphericalHarmonicDim d p.1 : ℝ) * (γ₁ p.1 (p.2 : ℤ) / γ₂ p.1 (p.2 : ℤ) - 1) ^ 2) := by
  let δ (l : ℕ) (k : ℤ) : ℝ := γ₁ l k / γ₂ l k - 1
  have hδ_sym (l : ℕ) (k : ℤ) : δ l (-k) ^ 2 = δ l k ^ 2 := by
    dsimp only [δ]; rw [hsym₁ l k, hsym₂ l k]
  have hbdd₁ (l : ℕ) := bddAbove_abs_of_summable_nonneg (fun k ↦ (hpos₁ l k).le)
    ((summable_int_iff_of_even (hsym₁ l)).mpr (hsumm₁ l))
  have hbdd₂ (l : ℕ) := bddAbove_abs_of_summable_nonneg (fun k ↦ (hpos₂ l k).le)
    ((summable_int_iff_of_even (hsym₂ l)).mpr (hsumm₂ l))
  let F : ℕ × ℕ → ℝ := fun p ↦ (sphericalHarmonicDim d p.1 : ℝ) * δ p.1 (p.2 : ℤ) ^ 2
  have hF_nn : 0 ≤ F := fun p ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  constructor
  · rintro ⟨D, hD_prop, hD_summ⟩
    have hD_basis (l : ℕ) (k : ℤ) : D l (e k) = δ l k • e k := by
      obtain ⟨_, _, _, hcov⟩ := hD_prop l
      let hsq_bdd := bddAbove_abs_sqrt_of_bddAbove (fun j ↦ (hpos₂ l j).le) (hbdd₂ l)
      have h1 := congrArg (fun T : H →L[ℝ] H ↦ T (e k)) hcov
      rw [fourierDiagSchoenbergOp_apply_basis e γ₁ l (hbdd₁ l) k,
        cfc_sqrt_fourierDiagSchoenbergOp e l (fun j ↦ (hpos₂ l j).le) (hbdd₂ l),
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        e.diagonalCLM_basis, add_apply, one_apply_eq_self, map_add, map_smul,
        e.diagonalCLM_basis, smul_smul, Real.mul_self_sqrt (hpos₂ l k).le] at h1
      have hsq2 : Real.sqrt (γ₂ l k) ≠ 0 := (Real.sqrt_pos.mpr (hpos₂ l k)).ne'
      have hinner_eq (j : ℤ) : ⟪e j, D l (e k)⟫ = if j = k then δ l k else 0 := by
        have h2 := congrArg (fun u : H ↦ ⟪e j, u⟫) h1
        rw [inner_smul_right, inner_add_right, inner_smul_right] at h2
        have hadj : ⟪e j, (e.diagonalCLM (fun m ↦ Real.sqrt (γ₂ l m)) hsq_bdd)
              ((D l) (Real.sqrt (γ₂ l k) • e k))⟫ =
            ⟪(e.diagonalCLM (fun m ↦ Real.sqrt (γ₂ l m)) hsq_bdd) (e j),
              (D l) (Real.sqrt (γ₂ l k) • e k)⟫ := by
          rw [real_inner_comm, e.inner_diagonalCLM_symm, real_inner_comm]
        rw [hadj, e.diagonalCLM_basis, inner_smul_left, RCLike.conj_to_real,
          map_smul, inner_smul_right] at h2
        by_cases hjk : j = k
        · subst hjk; rw [ite_eq_left rfl]
          rw [real_inner_self_eq_norm_sq, e.orthonormal.1 j, one_pow, mul_one, mul_one, ← mul_assoc,
            Real.mul_self_sqrt (hpos₂ l j).le] at h2
          have h3 : γ₂ l j * ⟪e j, D l (e j)⟫ = γ₂ l j * δ l j := by
            dsimp only [δ]
            have : γ₂ l j * (γ₁ l j / γ₂ l j - 1) = γ₁ l j - γ₂ l j := by
              field_simp [(hpos₂ l j).ne']
            linarith
          exact mul_left_cancel₀ (hpos₂ l j).ne' h3
        · rw [ite_eq_right_iff.mpr fun h ↦ (hjk h).elim]
          rw [e.orthonormal.2 hjk, mul_zero, mul_zero, zero_add] at h2
          have hsqj : Real.sqrt (γ₂ l j) ≠ 0 := (Real.sqrt_pos.mpr (hpos₂ l j)).ne'
          exact (mul_eq_zero.mp ((mul_eq_zero.mp h2.symm).resolve_left hsqj)).resolve_left hsq2
      apply e.repr.injective; ext j
      rw [e.repr_apply_apply, e.repr_apply_apply, inner_smul_right, hinner_eq j]
      by_cases hjk : j = k
      · subst hjk
        rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, e.orthonormal.1 j, one_pow, mul_one]
      · simp [hjk, e.orthonormal.2 hjk]
    have hD_hs (l : ℕ) : (D l).IsHilbertSchmidt := (hD_prop l).2.1
    have hD_norm_sq (l : ℕ) (k : ℤ) : ‖D l (e k)‖ ^ 2 = δ l k ^ 2 := by
      rw [hD_basis l k, norm_smul, Real.norm_eq_abs, e.orthonormal.1 k, mul_one, sq_abs]
    have hD_sq (l : ℕ) : (D l).hilbertSchmidtNorm ^ 2 = ∑' k : ℤ, δ l k ^ 2 := by
      rw [← (hD_hs l).tsum_norm_sq_apply e]; exact tsum_congr (hD_norm_sq l)
    have hD_sumZ (l : ℕ) : Summable (fun k : ℤ ↦ δ l k ^ 2) :=
      ((hD_hs l).summable_norm_sq_apply e).congr (hD_norm_sq l)
    have hD_sumN (l : ℕ) : Summable (fun k : ℕ ↦ δ l (k : ℤ) ^ 2) :=
      (summable_nat_add_iff 1).mp ((summable_int_iff_of_even (hδ_sym l)).mp (hD_sumZ l))
    have hle_row (l : ℕ) :
        (∑' k : ℕ, F (l, k)) ≤ (sphericalHarmonicDim d l : ℝ) * (D l).hilbertSchmidtNorm ^ 2 := by
      dsimp only [F]
      rw [tsum_mul_left, hD_sq l, (hD_sumN l).tsum_eq_zero_add,
        tsum_int_eq_of_even (hδ_sym l) ((summable_int_iff_of_even (hδ_sym l)).mp (hD_sumZ l)),
        show δ l ((0 : ℕ) : ℤ) = δ l 0 from rfl]
      have hdim : (0 : ℝ) ≤ (sphericalHarmonicDim d l : ℝ) := Nat.cast_nonneg _
      have htail : 0 ≤ ∑' k : ℕ, δ l ((k + 1 : ℕ) : ℤ) ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
      nlinarith
    refine (summable_prod_of_nonneg hF_nn).mpr
      ⟨fun l ↦ (hD_sumN l).mul_left (sphericalHarmonicDim d l : ℝ), ?_⟩
    exact hD_summ.of_nonneg_of_le (fun l ↦ tsum_nonneg fun k ↦ hF_nn (l, k)) hle_row
  · intro hprod
    have hrow_N (l : ℕ) : Summable (fun k : ℕ ↦ δ l (k : ℤ) ^ 2) := by
      have h1 : Summable (fun k : ℕ ↦ F (l, k)) := ((summable_prod_of_nonneg hF_nn).mp hprod).1 l
      have hdim_pos : (0 : ℝ) < (sphericalHarmonicDim d l : ℝ) := by
        exact_mod_cast one_le_sphericalHarmonicDim hd l
      simpa [F, hdim_pos.ne'] using h1.div_const (sphericalHarmonicDim d l : ℝ)
    have hrow_Z (l : ℕ) : Summable (fun k : ℤ ↦ δ l k ^ 2) :=
      (summable_int_iff_of_even (hδ_sym l)).mpr ((summable_nat_add_iff 1).mpr (hrow_N l))
    have hδ_bdd (l : ℕ) : BddAbove (Set.range fun k : ℤ ↦ |δ l k|) := by
      obtain ⟨C, hC⟩ := bddAbove_abs_of_summable_nonneg (fun _ ↦ sq_nonneg _) (hrow_Z l)
      refine ⟨max C 1, ?_⟩; rintro _ ⟨k, rfl⟩
      have hk : δ l k ^ 2 ≤ max C 1 :=
        (by simpa [abs_of_nonneg (sq_nonneg (δ l k))] using hC ⟨k, rfl⟩ : δ l k ^ 2 ≤ C).trans
          (le_max_left C 1)
      have : 1 ≤ max C 1 := le_max_right C 1; nlinarith [sq_abs (δ l k), abs_nonneg (δ l k)]
    let D (l : ℕ) : H →L[ℝ] H := e.diagonalCLM (δ l) (hδ_bdd l)
    have hD_hs (l : ℕ) := diagonalCLM_isHilbertSchmidt_of_summable_sq e (δ l) (hδ_bdd l) (hrow_Z l)
    have hD_sq (l : ℕ) : (D l).hilbertSchmidtNorm ^ 2 ≤ 2 * ∑' k : ℕ, δ l (k : ℤ) ^ 2 := by
      rw [diagonalCLM_hilbertSchmidtNorm_sq e (δ l) (hδ_bdd l) (hD_hs l),
        tsum_int_eq_of_even (hδ_sym l) ((summable_nat_add_iff 1).mpr (hrow_N l)),
        (hrow_N l).tsum_eq_zero_add, show δ l ((0 : ℕ) : ℤ) = δ l 0 from rfl]
      linarith [sq_nonneg (δ l 0)]
    refine ⟨D, fun l ↦ ⟨e.isSelfAdjoint_diagonalCLM (δ l) (hδ_bdd l), hD_hs l, ?_, ?_⟩, ?_⟩
    · have h1d_bdd : BddAbove (Set.range fun k : ℤ ↦ |1 + δ l k|) := by
        obtain ⟨C, hC⟩ := hδ_bdd l; refine ⟨1 + C, ?_⟩; rintro _ ⟨k, rfl⟩
        exact (abs_add_le 1 (δ l k)).trans (by rw [abs_one]; exact add_le_add_right (hC ⟨k, rfl⟩) 1)
      have h1d_eq : (1 + D l : H →L[ℝ] H) = e.diagonalCLM (fun k : ℤ ↦ 1 + δ l k) h1d_bdd := by
        refine clm_eq_of_hilbertBasis e fun k ↦ ?_; dsimp only [D]
        rw [add_apply, one_apply_eq_self, e.diagonalCLM_basis, e.diagonalCLM_basis,
          add_smul, one_smul]
      rw [h1d_eq, Submodule.eq_bot_iff]; intro u hu; rw [e.mem_ker_diagonalCLM_iff] at hu
      apply e.repr.injective; ext k
      have hne : 1 + δ l k ≠ 0 := by
        dsimp only [δ]; rw [add_sub_cancel]; exact div_ne_zero (hpos₁ l k).ne' (hpos₂ l k).ne'
      simp [hu k hne]
    · rw [cfc_sqrt_fourierDiagSchoenbergOp e l (fun j ↦ (hpos₂ l j).le) (hbdd₂ l)]
      refine clm_eq_of_hilbertBasis e fun k ↦ ?_; dsimp only [D, δ]
      rw [fourierDiagSchoenbergOp_apply_basis e γ₁ l (hbdd₁ l) k,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        e.diagonalCLM_basis, add_apply, one_apply_eq_self, map_add, map_smul,
        e.diagonalCLM_basis, smul_smul, map_smul, e.diagonalCLM_basis, smul_smul,
        map_smul, e.diagonalCLM_basis, smul_smul, ← add_smul,
        Real.mul_self_sqrt (hpos₂ l k).le]
      congr 1; have hpos2 : γ₂ l k ≠ 0 := (hpos₂ l k).ne'
      field_simp [hpos2]; rw [Real.sq_sqrt (hpos₂ l k).le]; ring
    · exact ((((summable_prod_of_nonneg hF_nn).mp hprod).2).mul_left 2 |>.congr fun l ↦ by
        dsimp only [F]; rw [tsum_mul_left]; ring).of_nonneg_of_le
        (fun l ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        (fun l ↦ mul_le_mul_of_nonneg_left (hD_sq l) (Nat.cast_nonneg _))

end FourierDiagonalOperators

/-! ### Section 2: Shell decomposition on $\mathbb{N} \times \mathbb{N}$ -/

section ShellDecomposition

private def maxShell (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Iic (m, m)).filter (fun p ↦ max p.1 p.2 = m)

private lemma mem_maxShell_iff {m : ℕ} {p : ℕ × ℕ} : p ∈ maxShell m ↔ max p.1 p.2 = m := by
  simp only [maxShell, Finset.mem_filter, Finset.mem_Iic, Prod.le_def, and_iff_right_iff_imp]
  intro h; omega

private lemma maxShell_zero : maxShell 0 = {(0, 0)} := by ext ⟨l, k⟩; simp [mem_maxShell_iff]

private lemma maxShell_succ (m : ℕ) :
    maxShell (m + 1) = Finset.Iic (m + 1, m + 1) \ Finset.Iic (m, m) := by
  ext ⟨l, k⟩; simp only [mem_maxShell_iff, Finset.mem_sdiff, Finset.mem_Iic, Prod.le_def]; omega

private lemma card_maxShell (m : ℕ) : (maxShell m).card = 2 * m + 1 := by
  cases m with
  | zero => simp [maxShell_zero]
  | succ m =>
    have hcard (n : ℕ) : (Finset.Iic (n, n)).card = (n + 1) * (n + 1) := by
      rw [show Finset.Iic (n, n) = Finset.Iic n ×ˢ Finset.Iic n by ext ⟨a, b⟩; simp [Prod.le_def],
        Finset.card_product, Nat.card_Iic]
    rw [maxShell_succ,
      Finset.card_sdiff_of_subset (Finset.Iic_subset_Iic.mpr (by simp [Prod.le_def])),
      hcard (m + 1), hcard m]; exact Nat.sub_eq_of_eq_add (by ring)

private lemma le_add_sq_of_mem_maxShell {α : ℝ} (hα : 0 ≤ α) {m : ℕ} {q : ℕ × ℕ}
    (hq : q ∈ maxShell (m + 1)) :
    ((m + 1 : ℕ) : ℝ) ^ 2 ≤ α + (q.2 : ℝ) ^ 2 + (q.1 : ℝ) ^ 2 := by
  rw [mem_maxShell_iff] at hq
  rcases le_total q.1 q.2 with h12 | h21
  · rw [show (q.2 : ℝ) = ((m + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : q.2 = m + 1)]
    nlinarith [sq_nonneg (q.1 : ℝ)]
  · rw [show (q.1 : ℝ) = ((m + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : q.1 = m + 1)]
    nlinarith [sq_nonneg (q.2 : ℝ)]

private lemma sum_maxShell_succ_le_const (g : ℕ × ℕ → ℝ) (m : ℕ) (B : ℝ)
    (hB : 0 ≤ B) (hterm : ∀ q ∈ maxShell (m + 1), g q ≤ B) :
    ∑ q ∈ maxShell (m + 1), g q ≤ 3 * ((m + 1 : ℕ) : ℝ) * B := by
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, card_maxShell, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by push_cast; linarith) hB

private lemma sum_Iic_eq_sum_maxShell (g : ℕ × ℕ → ℝ) (N : ℕ) :
    ∑ p ∈ Finset.Iic (N, N), g p = ∑ m ∈ Finset.Iic N, ∑ p ∈ maxShell m, g p := by
  rw [show Finset.Iic (N, N) = (Finset.Iic N).biUnion maxShell by
        ext p; simp only [Finset.mem_Iic, Prod.le_def, Finset.mem_biUnion, mem_maxShell_iff]
        exact ⟨fun h ↦ ⟨max p.1 p.2, by omega, rfl⟩, fun ⟨m, hm, hmax⟩ ↦ by omega⟩,
    Finset.sum_biUnion]
  intro m₁ _ m₂ _ hne
  exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
    hne ((mem_maxShell_iff.mp hp₁).symm.trans (mem_maxShell_iff.mp hp₂))

private lemma summable_prod_nat_iff_summable_maxShell {g : ℕ × ℕ → ℝ} (hnn : ∀ p, 0 ≤ g p) :
    Summable g ↔ Summable (fun m : ℕ ↦ ∑ p ∈ maxShell m, g p) := by
  refine ⟨fun hg ↦ summable_of_sum_le (c := ∑' p, g p)
      (fun m ↦ Finset.sum_nonneg fun p _ ↦ hnn p) fun F ↦ ?_,
    fun hm ↦ summable_of_sum_le (c := ∑' m, ∑ p ∈ maxShell m, g p) hnn fun F ↦ ?_⟩
  · let N := F.sup id
    calc ∑ m ∈ F, ∑ p ∈ maxShell m, g p
      _ ≤ ∑ m ∈ Finset.Iic N, ∑ p ∈ maxShell m, g p := Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm ↦ Finset.mem_Iic.mpr (Finset.le_sup (f := id) hm))
          fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hnn _
      _ = ∑ p ∈ Finset.Iic (N, N), g p := (sum_Iic_eq_sum_maxShell g N).symm
      _ ≤ ∑' p, g p := hg.sum_le_tsum _ fun _ _ ↦ hnn _
  · let N := F.sup (fun p ↦ max p.1 p.2)
    have hsub : F ⊆ Finset.Iic (N, N) := fun p hp ↦ by
      have := Finset.le_sup (f := fun q : ℕ × ℕ ↦ max q.1 q.2) hp
      simp only [Finset.mem_Iic, Prod.le_def]; omega
    calc ∑ p ∈ F, g p
      _ ≤ ∑ p ∈ Finset.Iic (N, N), g p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hnn _
      _ = ∑ m ∈ Finset.Iic N, ∑ p ∈ maxShell m, g p := sum_Iic_eq_sum_maxShell g N
      _ ≤ ∑' m, ∑ p ∈ maxShell m, g p :=
          hm.sum_le_tsum _ fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hnn _

private def zeroAt (c : ℝ) (m : ℕ) : ℝ := if m = 0 then c else 0

private lemma summable_zeroAt (c : ℝ) : Summable (zeroAt c) :=
  (hasSum_single (0 : ℕ) fun _ hb ↦ ite_eq_right_iff.mpr fun h ↦ (hb h).elim).summable

private lemma rpow_sq_add_sq_nn {α : ℝ} (hα : 0 ≤ α) (p : ℝ) (q : ℕ × ℕ) :
    0 ≤ 1 / (α + (q.2 : ℝ) ^ 2 + (q.1 : ℝ) ^ 2) ^ p :=
  div_nonneg zero_le_one (Real.rpow_nonneg (by positivity) p)

private lemma summable_inv_sq_sum_rpow {α p : ℝ} (hα : 0 < α) (hp : 1 < p) :
    Summable (fun q : ℕ × ℕ ↦ 1 / (α + (q.2 : ℝ) ^ 2 + (q.1 : ℝ) ^ 2) ^ p) := by
  rw [summable_prod_nat_iff_summable_maxShell (rpow_sq_add_sq_nn hα.le p)]
  refine ((summable_zeroAt (α ^ p)⁻¹).add
      (((Real.summable_one_div_nat_rpow (p := 2 * p - 1)).mpr (by linarith)).mul_left 3)
    ).of_nonneg_of_le (fun m ↦ Finset.sum_nonneg fun _ _ ↦ rpow_sq_add_sq_nn hα.le p _)
    fun m ↦ ?_
  cases m with
  | zero => simp [zeroAt, maxShell_zero, Real.zero_rpow (by linarith : 2 * p - 1 ≠ 0)]
  | succ m =>
    let M : ℝ := ((m + 1 : ℕ) : ℝ)
    have hM_pos : 0 < M := by dsimp only [M]; positivity
    have hterm (q : ℕ × ℕ) (hq : q ∈ maxShell (m + 1)) :
        1 / (α + (q.2 : ℝ) ^ 2 + (q.1 : ℝ) ^ 2) ^ p ≤ 1 / M ^ (2 * p) := by
      refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos hM_pos _) ?_
      rw [show M ^ (2 * p) = (M ^ 2) ^ p by
        rw [show (M ^ 2 : ℝ) = M ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hM_pos.le]]
      exact Real.rpow_le_rpow (sq_nonneg M) (le_add_sq_of_mem_maxShell hα.le hq) (by linarith)
    have hstep := (sum_maxShell_succ_le_const _ m (1 / M ^ (2 * p)) (by positivity) hterm).trans_eq
      (by
        have hexp : M ^ (2 * p) = M * M ^ (2 * p - 1) := by
          conv_lhs => rw [show 2 * p = 1 + (2 * p - 1) by ring]
          rw [Real.rpow_add hM_pos, Real.rpow_one]
        change 3 * M * (1 / M ^ (2 * p)) = 3 * (1 / M ^ (2 * p - 1))
        rw [hexp]; field_simp [hM_pos.ne'])
    change _ ≤ zeroAt (α ^ p)⁻¹ (m + 1) + 3 * (1 / M ^ (2 * p - 1))
    dsimp only [zeroAt]; rw [ite_eq_right_iff.mpr (by omega), zero_add]; exact hstep

private lemma not_summable_inv_sq_sum_rpow {α p : ℝ} (hα : 0 < α) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ¬ Summable (fun q : ℕ × ℕ ↦ 1 / (α + (q.2 : ℝ) ^ 2 + (q.1 : ℝ) ^ 2) ^ p) := by
  rw [summable_prod_nat_iff_summable_maxShell (rpow_sq_add_sq_nn hα.le p)]
  intro hsumm
  let c : ℝ := 2 / (α + 2) ^ p
  have hc_pos : 0 < c := div_pos two_pos (Real.rpow_pos_of_pos (by linarith) p)
  have hlow : Summable (fun m : ℕ ↦ c * (1 / (m : ℝ))) := by
    refine hsumm.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    cases m with
    | zero =>
      rw [maxShell_zero, Finset.sum_singleton]; simp only [Nat.cast_zero, div_zero, mul_zero]
      positivity
    | succ m =>
      let M : ℝ := ((m + 1 : ℕ) : ℝ)
      have hM_pos : 0 < M := by dsimp only [M]; positivity
      have hM_ge1 : 1 ≤ M := by dsimp only [M]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
      have hterm (q : ℕ × ℕ) (hq : q ∈ maxShell (m + 1)) :
          1 / ((α + 2) ^ p * M ^ 2) ≤ 1 / (α + (q.2 : ℝ) ^ 2 + (q.1 : ℝ) ^ 2) ^ p := by
        rw [mem_maxShell_iff] at hq
        have hq1 := sq_le_sq₀ (Nat.cast_nonneg _) hM_pos.le |>.mpr
          (by dsimp only [M]; exact_mod_cast (by omega : q.1 ≤ m + 1) : (q.1 : ℝ) ≤ M)
        have hq2 := sq_le_sq₀ (Nat.cast_nonneg _) hM_pos.le |>.mpr
          (by dsimp only [M]; exact_mod_cast (by omega : q.2 ≤ m + 1) : (q.2 : ℝ) ≤ M)
        have hM2 : 1 ≤ M ^ 2 := by nlinarith [hM_ge1]
        refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) p) ?_
        calc (α + (q.2 : ℝ) ^ 2 + (q.1 : ℝ) ^ 2) ^ p
          _ ≤ ((α + 2) * M ^ 2) ^ p := Real.rpow_le_rpow (by positivity) (by nlinarith) hp0.le
          _ = (α + 2) ^ p * M ^ (2 * p) := by
              rw [Real.mul_rpow (by linarith) (sq_nonneg M),
                show (M ^ 2 : ℝ) = M ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hM_pos.le]
          _ ≤ (α + 2) ^ p * M ^ 2 := by
              rw [show (M ^ 2 : ℝ) = M ^ (2 : ℝ) by norm_cast]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith))
                (Real.rpow_nonneg (by linarith) p)
      calc c * (1 / M)
        _ ≤ (2 * M + 1) * (1 / ((α + 2) ^ p * M ^ 2)) := by
            dsimp only [c]; rw [show 2 / (α + 2) ^ p * (1 / M) =
              (2 * M) * (1 / ((α + 2) ^ p * M ^ 2)) by field_simp [hM_pos.ne']]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ∑ _q ∈ maxShell (m + 1), 1 / ((α + 2) ^ p * M ^ 2) := by
            rw [Finset.sum_const, card_maxShell, nsmul_eq_mul]; dsimp only [M]; push_cast; rfl
        _ ≤ ∑ q ∈ maxShell (m + 1), 1 / (α + (q.2 : ℝ) ^ 2 + (q.1 : ℝ) ^ 2) ^ p :=
            Finset.sum_le_sum hterm
  exact Real.not_summable_one_div_natCast (by simpa [hc_pos.ne'] using hlow.div_const c)

end ShellDecomposition

/-! ### Section 3: Legendre–Matérn model on $\mathbb{S}^2$ and Proposition 3.5 -/

section LegendreMaternModel

/-- On $\mathbb{S}^2$ ($d = 2$), the degree-$l$ spherical harmonic dimension is $h(l) = 2l + 1$. -/
theorem sphericalHarmonicDim_two (l : ℕ) : sphericalHarmonicDim 2 l = 2 * l + 1 := by
  simpa using mul_sphericalHarmonicDim_eq (by decide : 2 ≤ 2) l

/-- Legendre–Matérn spectral covariance weights on $\mathbb{S}^2$ (Eq. (16)):
$\gamma_{l,k} = \frac{\sigma^2}{(2l + 1)(\alpha + k^2 + l^2)^{\nu + 1/2}}$. -/
def legendreMaternGamma (α ν σ : ℝ) (l : ℕ) (k : ℤ) : ℝ :=
  σ ^ 2 / ((2 * (l : ℝ) + 1) * (α + (k : ℝ) ^ 2 + (l : ℝ) ^ 2) ^ (ν + 1 / 2))

/-- Definitional unfolding of `legendreMaternGamma`. -/
theorem legendreMaternGamma_def (α ν σ : ℝ) (l : ℕ) (k : ℤ) :
    legendreMaternGamma α ν σ l k =
      σ ^ 2 / ((2 * (l : ℝ) + 1) * (α + (k : ℝ) ^ 2 + (l : ℝ) ^ 2) ^ (ν + 1 / 2)) := by
  unfold legendreMaternGamma; rfl

/-- Reflection symmetry $\gamma_{l,-k} = \gamma_{l,k}$ of `legendreMaternGamma`. -/
theorem legendreMaternGamma_neg (α ν σ : ℝ) (l : ℕ) (k : ℤ) :
    legendreMaternGamma α ν σ l (-k) = legendreMaternGamma α ν σ l k := by
  simp [legendreMaternGamma_def]

/-- Strict positivity $\gamma_{l,k} > 0$ of `legendreMaternGamma` for $\alpha, \sigma > 0$. -/
theorem legendreMaternGamma_pos {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) (ν : ℝ) (l : ℕ) (k : ℤ) :
    0 < legendreMaternGamma α ν σ l k := by
  rw [legendreMaternGamma_def]
  exact div_pos (sq_pos_of_pos hσ)
    (mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _))

private lemma dim_two_mul_legendreMaternGamma (α ν σ : ℝ) (l : ℕ) (k : ℤ) :
    (sphericalHarmonicDim 2 l : ℝ) * legendreMaternGamma α ν σ l k =
      σ ^ 2 / (α + (k : ℝ) ^ 2 + (l : ℝ) ^ 2) ^ (ν + 1 / 2) := by
  rw [sphericalHarmonicDim_two, legendreMaternGamma_def]; push_cast
  have h2l : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
  field_simp [h2l]

private lemma summable_legendreMaternGamma_succ {α ν σ : ℝ} (hα : 0 < α) (hν : 1 / 2 < ν)
    (l : ℕ) : Summable (fun k : ℕ ↦ legendreMaternGamma α ν σ l ((k + 1 : ℕ) : ℤ)) := by
  have hbase : Summable (fun k : ℕ ↦ 1 / (α + (k : ℝ) ^ 2 + (l : ℝ) ^ 2) ^ (ν + 1 / 2)) :=
    ((summable_prod_of_nonneg fun q : ℕ × ℕ ↦
        div_nonneg zero_le_one (Real.rpow_nonneg (by positivity) _)).mp
      (summable_inv_sq_sum_rpow hα (by linarith : 1 < ν + 1 / 2))).1 l
  have hrow : Summable (fun k : ℕ ↦ legendreMaternGamma α ν σ l (k : ℤ)) :=
    (hbase.mul_left (σ ^ 2 / (2 * (l : ℝ) + 1))).congr fun k ↦ by
      rw [legendreMaternGamma_def, Int.cast_natCast]
      have h2l : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
      field_simp [h2l]
  exact (summable_nat_add_iff 1).mpr hrow

/-- **Trace-class regime ($\nu > 1/2$)**: for $\alpha, \sigma > 0$ and $\nu > 1/2$, the
Legendre–Matérn covariance operator sequence is a strictly positive $2$-functional Schoenberg
operator sequence on $\mathbb{S}^2$. -/
theorem isStrictlyPositiveSchoenbergOperatorSeq_legendreMatern
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℤ ℝ H) {α ν σ : ℝ} (hα : 0 < α) (hν : 1 / 2 < ν) (hσ : 0 < σ) :
    IsStrictlyPositiveSchoenbergOperatorSeq 2
      (fourierDiagSchoenbergOp e (legendreMaternGamma α ν σ)) := by
  let F : ℕ × ℕ → ℝ := fun q ↦ σ ^ 2 / (α + (q.2 : ℝ) ^ 2 + (q.1 : ℝ) ^ 2) ^ (ν + 1 / 2)
  have hF_nn : 0 ≤ F := fun q ↦ div_nonneg (sq_nonneg σ) (Real.rpow_nonneg (by positivity) _)
  have h2d : Summable F :=
    ((summable_inv_sq_sum_rpow hα (by linarith : 1 < ν + 1 / 2)).mul_left (σ ^ 2)).congr
      fun q ↦ by dsimp only [F]; ring
  refine isStrictlyPositiveSchoenbergOperatorSeq_fourierDiagSchoenbergOp e
    (by decide : 1 ≤ 2) (legendreMaternGamma_neg α ν σ)
    (legendreMaternGamma_pos hα hσ ν) (summable_legendreMaternGamma_succ hα hν) ?_
  refine ((((summable_prod_of_nonneg hF_nn).mp h2d).2).mul_left 2).of_nonneg_of_le
    (fun l ↦ mul_nonneg (Nat.cast_nonneg _) (add_nonneg (legendreMaternGamma_pos hα hσ ν l 0).le
      (mul_nonneg two_pos.le (tsum_nonneg fun _ ↦ (legendreMaternGamma_pos hα hσ ν l _).le))))
    fun l ↦ ?_
  have hsumN : Summable (fun k : ℕ ↦ legendreMaternGamma α ν σ l (k : ℤ)) :=
    (summable_nat_add_iff 1).mp (summable_legendreMaternGamma_succ hα hν l)
  rw [show (fun k : ℕ ↦ F (l, k)) =
        fun k : ℕ ↦ (sphericalHarmonicDim 2 l : ℝ) * legendreMaternGamma α ν σ l (k : ℤ) by
      ext k; rw [dim_two_mul_legendreMaternGamma, Int.cast_natCast],
    tsum_mul_left, hsumN.tsum_eq_zero_add,
    show legendreMaternGamma α ν σ l ((0 : ℕ) : ℤ) = legendreMaternGamma α ν σ l 0 from rfl]
  nlinarith [(Nat.cast_nonneg (sphericalHarmonicDim 2 l) : (0 : ℝ) ≤ _),
    (legendreMaternGamma_pos hα hσ ν l 0).le]

/-- **Non-summability in the $0 < \nu \le 1/2$ regime**: for $\alpha, \sigma > 0$ and
$0 < \nu \le 1/2$, the trace-class series $\sum_{l,k \ge 0} h(l)\,\gamma_{l,k}$ diverges. -/
theorem not_summable_legendreMatern_of_le_half {α ν σ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 2) :
    ¬ Summable (fun q : ℕ × ℕ ↦
      (sphericalHarmonicDim 2 q.1 : ℝ) * legendreMaternGamma α ν σ q.1 (q.2 : ℤ)) := by
  intro hsumm
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hbase : Summable (fun q : ℕ × ℕ ↦
      1 / (α + (q.2 : ℝ) ^ 2 + (q.1 : ℝ) ^ 2) ^ (ν + 1 / 2)) :=
    (hsumm.div_const (σ ^ 2)).congr fun q ↦ by
      rw [dim_two_mul_legendreMaternGamma, Int.cast_natCast]; field_simp [hσ2.ne']
  exact not_summable_inv_sq_sum_rpow hα (by linarith) (by linarith) hbase

/-- **Non-existence of trace-class Schoenberg operator sequence for $0 < \nu \le 1/2$**:
when $\alpha, \sigma > 0$ and $0 < \nu \le 1/2$, `fourierDiagSchoenbergOp e` applied to
`legendreMaternGamma α ν σ` fails `IsSchoenbergOperatorSeq 2`. -/
theorem not_isSchoenbergOperatorSeq_legendreMatern_of_le_half
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℤ ℝ H) {α ν σ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 2) :
    ¬ IsSchoenbergOperatorSeq 2 (fourierDiagSchoenbergOp e (legendreMaternGamma α ν σ)) := by
  intro hseq
  refine not_summable_legendreMatern_of_le_half hα hσ hν0 hν1 ?_
  simp_rw [sphericalHarmonicDim_two]
  let F : ℕ × ℕ → ℝ := fun q ↦
    ((2 * q.1 + 1 : ℕ) : ℝ) * legendreMaternGamma α ν σ q.1 (q.2 : ℤ)
  have hF_nn : 0 ≤ F := fun q ↦
    mul_nonneg (Nat.cast_nonneg _) (legendreMaternGamma_pos hα hσ ν q.1 _).le
  have htc_tr (l : ℕ) :
      Summable (fun k : ℕ ↦ legendreMaternGamma α ν σ l (k : ℤ)) ∧
      (∑' k : ℕ, F (l, k)) ≤
        ((2 * l + 1 : ℕ) : ℝ) *
          (fourierDiagSchoenbergOp e (legendreMaternGamma α ν σ) l).operatorTrace := by
    have hdiag_sum :=
      ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass (hseq.mem_traceClass l) e
    have hbdd : BddAbove (Set.range fun k : ℤ ↦ |legendreMaternGamma α ν σ l k|) := by
      refine ⟨σ ^ 2 / (α + (l : ℝ) ^ 2) ^ (ν + 1 / 2), ?_⟩
      rintro _ ⟨k, rfl⟩; dsimp only
      rw [abs_of_pos (legendreMaternGamma_pos hα hσ ν l k), legendreMaternGamma_def]
      refine div_le_div_of_nonneg_left (sq_nonneg σ) (Real.rpow_pos_of_pos (by positivity) _) ?_
      have hp : (α + (l : ℝ) ^ 2) ^ (ν + 1 / 2) ≤
          (α + (k : ℝ) ^ 2 + (l : ℝ) ^ 2) ^ (ν + 1 / 2) :=
        Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg (k : ℝ)]) (by linarith)
      nlinarith [Real.rpow_pos_of_pos (by positivity : 0 < α + (l : ℝ) ^ 2) (ν + 1 / 2)]
    have hsumZ : Summable (legendreMaternGamma α ν σ l) :=
      hdiag_sum.congr fun k ↦ by
        rw [fourierDiagSchoenbergOp_apply_basis _ _ _ hbdd k, inner_smul_right,
          real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow, mul_one, Real.norm_eq_abs,
          abs_of_pos (legendreMaternGamma_pos hα hσ ν l k)]
    have hsum_succ : Summable (fun k : ℕ ↦ legendreMaternGamma α ν σ l ((k + 1 : ℕ) : ℤ)) :=
      (summable_int_iff_of_even (legendreMaternGamma_neg α ν σ l)).mp hsumZ
    have hsumN : Summable (fun k : ℕ ↦ legendreMaternGamma α ν σ l (k : ℤ)) :=
      (summable_nat_add_iff 1).mp hsum_succ
    refine ⟨hsumN, ?_⟩; dsimp only [F]
    rw [operatorTrace_fourierDiagSchoenbergOp e _ l (legendreMaternGamma_neg α ν σ l)
      (fun k ↦ (legendreMaternGamma_pos hα hσ ν l k).le) hsum_succ, tsum_mul_left,
      hsumN.tsum_eq_zero_add,
      show legendreMaternGamma α ν σ l ((0 : ℕ) : ℤ) = legendreMaternGamma α ν σ l 0 from rfl]
    nlinarith [(Nat.cast_nonneg (2 * l + 1) : (0 : ℝ) ≤ _),
      (tsum_nonneg fun k : ℕ ↦ (legendreMaternGamma_pos hα hσ ν l ((k + 1 : ℕ) : ℤ)).le :
        (0 : ℝ) ≤ ∑' k : ℕ, legendreMaternGamma α ν σ l ((k + 1 : ℕ) : ℤ))]
  have htr_sum := hseq.summable_dim_mul_trace; simp_rw [sphericalHarmonicDim_two] at htr_sum
  exact (summable_prod_of_nonneg hF_nn).mpr
    ⟨fun l ↦ (htc_tr l).1.mul_left ((2 * l + 1 : ℕ) : ℝ),
      htr_sum.of_nonneg_of_le (fun l ↦ tsum_nonneg fun k ↦ hF_nn (l, k)) fun l ↦ (htc_tr l).2⟩

/-- **Concrete boundary counterexample at $\nu = 1/2$, $\alpha = 1$, $\sigma = 1$**:
the Legendre–Matérn trace series $\sum_{l,k \ge 0} h(l)\,\gamma_{l,k}$ diverges at $\nu = 1/2$. -/
theorem not_summable_legendreMatern_half_counterexample :
    ¬ Summable (fun p : ℕ × ℕ ↦
      (sphericalHarmonicDim 2 p.1 : ℝ) * legendreMaternGamma 1 (1 / 2) 1 p.1 (p.2 : ℤ)) :=
  not_summable_legendreMatern_of_le_half zero_lt_one zero_lt_one (by norm_num) le_rfl

/-- Concrete operator-level boundary counterexample at $\nu = 1/2$, $\alpha = 1$, $\sigma = 1$:
`fourierDiagSchoenbergOp e (legendreMaternGamma 1 (1 / 2) 1)` is not a $2$-functional
Schoenberg operator sequence. -/
theorem not_isSchoenbergOperatorSeq_legendreMatern_half_counterexample
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℤ ℝ H) :
    ¬ IsSchoenbergOperatorSeq 2 (fourierDiagSchoenbergOp e (legendreMaternGamma 1 (1 / 2) 1)) :=
  not_isSchoenbergOperatorSeq_legendreMatern_of_le_half e zero_lt_one zero_lt_one (by norm_num)
    le_rfl

private lemma legendreMaternGamma_div (α₁ ν₁ σ₁ α₂ ν₂ σ₂ : ℝ) (l : ℕ) (k : ℤ)
    (hα₁ : 0 < α₁) (hσ₂ : 0 < σ₂) :
    legendreMaternGamma α₁ ν₁ σ₁ l k / legendreMaternGamma α₂ ν₂ σ₂ l k =
      (σ₁ / σ₂) ^ 2 * ((α₂ + (k : ℝ) ^ 2 + (l : ℝ) ^ 2) ^ (ν₂ + 1 / 2) /
        (α₁ + (k : ℝ) ^ 2 + (l : ℝ) ^ 2) ^ (ν₁ + 1 / 2)) := by
  rw [legendreMaternGamma_def, legendreMaternGamma_def]
  field_simp [(by positivity : (2 * (l : ℝ) + 1) ≠ 0),
    (Real.rpow_pos_of_pos (by positivity : 0 < α₁ + (k : ℝ) ^ 2 + (l : ℝ) ^ 2) _).ne', hσ₂.ne']

private lemma rpow_sub_one_abs_le {p a₁ a₂ : ℝ} (hp : 1 < p) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (l k : ℕ) :
    |((a₂ + (k : ℝ) ^ 2 + (l : ℝ) ^ 2) / (a₁ + (k : ℝ) ^ 2 + (l : ℝ) ^ 2)) ^ p - 1| ≤
      (p * max 1 (a₂ / a₁) ^ (p - 1) * |a₂ - a₁|) / (a₁ + (k : ℝ) ^ 2 + (l : ℝ) ^ 2) := by
  let D : ℝ := a₁ + (k : ℝ) ^ 2 + (l : ℝ) ^ 2; let N : ℝ := a₂ + (k : ℝ) ^ 2 + (l : ℝ) ^ 2
  let u : ℝ := N / D; let M : ℝ := max 1 (a₂ / a₁)
  have hD_pos : 0 < D := by positivity
  have hu_pos : 0 < u := div_pos (by positivity) hD_pos
  have hu_le_M : u ≤ M := by
    rcases le_total a₁ a₂ with h12 | h21
    · refine le_trans ?_ (le_max_right 1 (a₂ / a₁))
      rw [div_le_div_iff₀ hD_pos ha₁]; dsimp only [N, D]
      nlinarith [sq_nonneg (k : ℝ), sq_nonneg (l : ℝ)]
    · exact (div_le_one hD_pos |>.mpr (by dsimp only [N, D]; linarith)).trans (le_max_left 1 _)
  have hderiv_bound {c : ℝ} (hc0 : 0 < c) (hcM : c ≤ M) :
      |p * c ^ (p - 1)| ≤ p * M ^ (p - 1) := by
    rw [abs_of_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hc0 _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc0.le hcM (by linarith)) (by linarith)
  have hmvt : |u ^ p - 1| ≤ (p * M ^ (p - 1)) * |u - 1| := by
    rcases lt_trichotomy u 1 with hlt | heq | hgt
    · obtain ⟨c, ⟨huc, hc1⟩, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ p)
        (fun x ↦ p * x ^ (p - 1)) hlt
        (fun x _ ↦ (Real.continuousAt_rpow_const x p (Or.inr (by linarith))).continuousWithinAt)
        fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (hu_pos.trans hx.1).ne')
      rw [Real.one_rpow, eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
      rw [show u ^ p - 1 = (p * c ^ (p - 1)) * (u - 1) by linarith, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (hderiv_bound (hu_pos.trans huc) (hc1.le.trans (le_max_left 1 _))) (abs_nonneg _)
    · rw [heq]; simp
    · obtain ⟨c, ⟨h1c, hcu⟩, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ p)
        (fun x ↦ p * x ^ (p - 1)) hgt
        (fun x _ ↦ (Real.continuousAt_rpow_const x p (Or.inr (by linarith))).continuousWithinAt)
        fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans hx.1).ne')
      rw [Real.one_rpow, eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hslope
      rw [show u ^ p - 1 = (p * c ^ (p - 1)) * (u - 1) by linarith, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (hderiv_bound (zero_lt_one.trans h1c) (hcu.le.trans hu_le_M)) (abs_nonneg _)
  have hu_sub_one : u - 1 = (a₂ - a₁) / D := by dsimp only [u, N, D]; field_simp [hD_pos.ne']; ring
  exact hmvt.trans_eq (by rw [hu_sub_one, abs_div, abs_of_pos hD_pos]; ring)

/-- **Proposition 3.5 (Equivalence criterion for Legendre–Matérn fields on $\mathbb{S}^2$)**:
for $\alpha^{(j)}, \sigma^{(j)} > 0$ and $\nu^{(j)} > 1/2$ ($j = 1, 2$), the Feldman–Hájek
spectral ratio series
$\sum_{(l, k) \in \mathbb{N} \times \mathbb{N}} h(l)(\gamma_{l,k}^{(1)}/\gamma_{l,k}^{(2)} - 1)^2$
converges if and only if $\sigma^{(1)} = \sigma^{(2)}$ and $\nu^{(1)} = \nu^{(2)}$. -/
theorem legendreMatern_summable_iff {α₁ ν₁ σ₁ α₂ ν₂ σ₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hν₁ : 1 / 2 < ν₁) (hν₂ : 1 / 2 < ν₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    Summable (fun p : ℕ × ℕ ↦
      (sphericalHarmonicDim 2 p.1 : ℝ) *
        (legendreMaternGamma α₁ ν₁ σ₁ p.1 (p.2 : ℤ) /
          legendreMaternGamma α₂ ν₂ σ₂ p.1 (p.2 : ℤ) - 1) ^ 2) ↔
      σ₁ = σ₂ ∧ ν₁ = ν₂ := by
  simp_rw [sphericalHarmonicDim_two]
  constructor
  · intro hsumm
    let G : ℕ × ℕ → ℝ := fun p ↦ ((2 * p.1 + 1 : ℕ) : ℝ) *
      (legendreMaternGamma α₁ ν₁ σ₁ p.1 (p.2 : ℤ) /
        legendreMaternGamma α₂ ν₂ σ₂ p.1 (p.2 : ℤ) - 1) ^ 2
    have hG_nn : 0 ≤ G := fun p ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hdiag : Summable (fun l : ℕ ↦ G (l, 0)) :=
      (((summable_prod_of_nonneg hG_nn).mp hsumm).2).of_nonneg_of_le (fun l ↦ hG_nn (l, 0))
        (fun l ↦ (((summable_prod_of_nonneg hG_nn).mp hsumm).1 l).le_tsum 0 fun _ _ ↦ hG_nn _)
    let r (l : ℕ) : ℝ := legendreMaternGamma α₁ ν₁ σ₁ l 0 / legendreMaternGamma α₂ ν₂ σ₂ l 0
    have hr_sq_tendsto : Tendsto (fun l : ℕ ↦ (r l - 1) ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiag.tendsto_atTop_zero
        (fun _ ↦ sq_nonneg _) fun l ↦ le_mul_of_one_le_left (sq_nonneg _) (by push_cast; linarith)
    have hr_tendsto : Tendsto r atTop (𝓝 1) := by
      have habs : Tendsto (fun l : ℕ ↦ ‖r l - 1‖) atTop (𝓝 0) := by
        have h1 := (Real.continuous_sqrt.tendsto 0).comp hr_sq_tendsto
        rw [Real.sqrt_zero] at h1
        exact h1.congr fun l ↦ by simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
      exact tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr habs)
    have hden_atTop : Tendsto (fun l : ℕ ↦ α₁ + (l : ℝ) ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left atTop α₁
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    have hbase_tendsto :
        Tendsto (fun l : ℕ ↦ (α₂ + (l : ℝ) ^ 2) / (α₁ + (l : ℝ) ^ 2)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun l : ℕ ↦ 1 + (α₂ - α₁) / (α₁ + (l : ℝ) ^ 2)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden_atTop)
      rw [add_zero] at h1; refine h1.congr fun l ↦ ?_
      have hd : α₁ + (l : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [hd]; ring
    have hpow_ratio : Tendsto (fun l : ℕ ↦
        ((α₂ + (l : ℝ) ^ 2) / (α₁ + (l : ℝ) ^ 2)) ^ (ν₂ + 1 / 2)) atTop (𝓝 1) := by
      have h1 := (Real.continuousAt_rpow_const (1 : ℝ) (ν₂ + 1 / 2)
        (Or.inl one_ne_zero)).tendsto.comp hbase_tendsto
      rw [Real.one_rpow] at h1; exact h1.congr fun _ ↦ rfl
    have hpref_tendsto : Tendsto (fun l : ℕ ↦
        (σ₁ / σ₂) ^ 2 * ((α₂ + (l : ℝ) ^ 2) / (α₁ + (l : ℝ) ^ 2)) ^ (ν₂ + 1 / 2))
        atTop (𝓝 ((σ₁ / σ₂) ^ 2)) := by simpa using tendsto_const_nhds.mul hpow_ratio
    have hr_decomp (l : ℕ) :
        r l = ((σ₁ / σ₂) ^ 2 * ((α₂ + (l : ℝ) ^ 2) / (α₁ + (l : ℝ) ^ 2)) ^ (ν₂ + 1 / 2)) *
          (α₁ + (l : ℝ) ^ 2) ^ (ν₂ - ν₁) := by
      dsimp only [r]; rw [legendreMaternGamma_div α₁ ν₁ σ₁ α₂ ν₂ σ₂ l 0 hα₁ hσ₂]
      have h1 : 0 < α₁ + (l : ℝ) ^ 2 := by positivity
      have h2 : 0 < α₂ + (l : ℝ) ^ 2 := by positivity
      have hpow_eq : (α₁ + (l : ℝ) ^ 2) ^ (ν₂ + 1 / 2) =
          (α₁ + (l : ℝ) ^ 2) ^ (ν₁ + 1 / 2) * (α₁ + (l : ℝ) ^ 2) ^ (ν₂ - ν₁) := by
        rw [← Real.rpow_add h1]; congr 1; ring
      simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      rw [Real.div_rpow h2.le h1.le, hpow_eq]; field_simp [(Real.rpow_pos_of_pos h1 _).ne']
    have hν_eq : ν₁ = ν₂ := by
      rcases lt_trichotomy ν₁ ν₂ with hlt | heq | hgt
      · exact False.elim (not_tendsto_nhds_of_tendsto_atTop
          ((Tendsto.pos_mul_atTop (sq_pos_of_pos (div_pos hσ₁ hσ₂)) hpref_tendsto
            ((tendsto_rpow_atTop (sub_pos.mpr hlt)).comp hden_atTop)).congr
              fun l ↦ (hr_decomp l).symm) 1 hr_tendsto)
      · exact heq
      · have hpow_zero : Tendsto (fun l : ℕ ↦ (α₁ + (l : ℝ) ^ 2) ^ (ν₂ - ν₁)) atTop (𝓝 0) :=
          ((tendsto_rpow_neg_atTop (sub_pos.mpr hgt)).comp hden_atTop).congr fun l ↦ by
            dsimp only [Function.comp_apply]; rw [show -(ν₁ - ν₂) = ν₂ - ν₁ by ring]
        exact False.elim (zero_ne_one (tendsto_nhds_unique (by
          simpa [mul_zero] using (hpref_tendsto.mul hpow_zero).congr fun l ↦ (hr_decomp l).symm)
          hr_tendsto))
    subst hν_eq
    have hsq_eq : (σ₁ / σ₂) ^ 2 = 1 := tendsto_nhds_unique
      (hpref_tendsto.congr fun l ↦ by rw [hr_decomp l, sub_self, Real.rpow_zero, mul_one])
      hr_tendsto
    have hdiv_eq : σ₁ / σ₂ = 1 := by have : 0 < σ₁ / σ₂ := div_pos hσ₁ hσ₂; nlinarith
    exact ⟨(div_eq_one_iff_eq hσ₂.ne').mp hdiv_eq, rfl⟩
  · rintro ⟨rfl, rfl⟩
    let p : ℝ := ν₁ + 1 / 2; have hp : 1 < p := by dsimp only [p]; linarith
    let C : ℝ := (p * max 1 (α₂ / α₁) ^ (p - 1) * |α₂ - α₁|) ^ 2
    have hmajor_base : Summable (fun q : ℕ × ℕ ↦
        (2 * (q.1 : ℝ) + 1) / (α₁ + (q.2 : ℝ) ^ 2 + (q.1 : ℝ) ^ 2) ^ 2) := by
      have hnn (q : ℕ × ℕ) :
          0 ≤ (2 * (q.1 : ℝ) + 1) / (α₁ + (q.2 : ℝ) ^ 2 + (q.1 : ℝ) ^ 2) ^ 2 := by positivity
      rw [summable_prod_nat_iff_summable_maxShell hnn]
      refine ((summable_zeroAt (1 / α₁ ^ 2)).add
          ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 9)).of_nonneg_of_le
        (fun m ↦ Finset.sum_nonneg fun _ _ ↦ hnn _) fun m ↦ ?_
      cases m with
      | zero => simp [zeroAt, maxShell_zero]
      | succ m =>
        let M : ℝ := ((m + 1 : ℕ) : ℝ)
        have hM_pos : 0 < M := by dsimp only [M]; positivity
        have hterm (q : ℕ × ℕ) (hq : q ∈ maxShell (m + 1)) :
            (2 * (q.1 : ℝ) + 1) / (α₁ + (q.2 : ℝ) ^ 2 + (q.1 : ℝ) ^ 2) ^ 2 ≤
              (2 * M + 1) / M ^ 4 := by
          have hq1_le : (q.1 : ℝ) ≤ M := by
            rw [mem_maxShell_iff] at hq; dsimp only [M]; exact_mod_cast (by omega : q.1 ≤ m + 1)
          have hden : M ^ 4 ≤ (α₁ + (q.2 : ℝ) ^ 2 + (q.1 : ℝ) ^ 2) ^ 2 := by
            rw [show M ^ 4 = (M ^ 2) ^ 2 by ring]
            exact sq_le_sq₀ (sq_nonneg M) (by positivity) |>.mpr
              (le_add_sq_of_mem_maxShell hα₁.le hq)
          exact div_le_div₀ (by positivity) (by linarith) (pow_pos hM_pos 4) hden
        have hstep :=
          (sum_maxShell_succ_le_const _ m ((2 * M + 1) / M ^ 4) (by positivity) hterm).trans
            (by
              have hM_ge1 : 1 ≤ M := by
                dsimp only [M]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
              have h1 : 3 * M * ((2 * M + 1) / M ^ 4) ≤ 3 * M * ((3 * M) / M ^ 4) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right (by linarith [hM_ge1]) (by positivity))
                  (by positivity)
              exact h1.trans_eq (by
                calc 3 * M * ((3 * M) / M ^ 4) = (9 * M ^ 2) / (M ^ 2 * M ^ 2) := by ring
                  _ = 9 / M ^ 2 := mul_div_mul_right _ _ (pow_ne_zero 2 hM_pos.ne')
                  _ = 9 * (1 / M ^ 2) := by ring))
        change _ ≤ zeroAt (1 / α₁ ^ 2) (m + 1) + 9 * (1 / M ^ 2)
        dsimp only [zeroAt]; rw [ite_eq_right_iff.mpr (by omega), zero_add]; exact hstep
    refine (hmajor_base.mul_left C).of_nonneg_of_le
      (fun q ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) fun q ↦ ?_
    rw [legendreMaternGamma_div α₁ ν₁ σ₁ α₂ ν₁ σ₁ q.1 (q.2 : ℤ) hα₁ hσ₁,
      div_self hσ₁.ne', one_pow, one_mul, Int.cast_natCast,
      ← Real.div_rpow (by positivity : 0 ≤ α₂ + (q.2 : ℝ) ^ 2 + (q.1 : ℝ) ^ 2)
        (by positivity : 0 ≤ α₁ + (q.2 : ℝ) ^ 2 + (q.1 : ℝ) ^ 2)]
    have hsq := sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr
      (rpow_sub_one_abs_le hp hα₁ hα₂ q.1 q.2)
    rw [sq_abs, div_pow] at hsq; push_cast
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring)

/-- **Operator-level Proposition 3.5**: for two Fourier-diagonal Legendre–Matérn covariance
operator sequences on $\mathbb{S}^2$ with parameters $\alpha^{(j)}, \sigma^{(j)} > 0$ and
$\nu^{(j)} > 1/2$, the Hilbert–Schmidt equivalence series
$\sum_{l=0}^\infty h(l)\,\|d_l\|_{\mathcal{L}_2(\mathcal{H})}^2 < \infty$ holds if and only if
$\sigma^{(1)} = \sigma^{(2)}$ and $\nu^{(1)} = \nu^{(2)}$. -/
theorem legendreMatern_hilbertSchmidt_equiv_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℤ ℝ H) {α₁ ν₁ σ₁ α₂ ν₂ σ₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hν₁ : 1 / 2 < ν₁) (hν₂ : 1 / 2 < ν₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    (∃ D : ℕ → (H →L[ℝ] H),
      (∀ l : ℕ, IsSelfAdjoint (D l) ∧ (D l).IsHilbertSchmidt ∧
        LinearMap.ker ((1 + D l : H →L[ℝ] H) : H →ₗ[ℝ] H) = ⊥ ∧
        fourierDiagSchoenbergOp e (legendreMaternGamma α₁ ν₁ σ₁) l =
          CFC.sqrt (fourierDiagSchoenbergOp e (legendreMaternGamma α₂ ν₂ σ₂) l) ∘L (1 + D l) ∘L
            CFC.sqrt (fourierDiagSchoenbergOp e (legendreMaternGamma α₂ ν₂ σ₂) l)) ∧
      Summable (fun l : ℕ ↦ (sphericalHarmonicDim 2 l : ℝ) * (D l).hilbertSchmidtNorm ^ 2)) ↔
      σ₁ = σ₂ ∧ ν₁ = ν₂ := by
  rw [fourierDiagSchoenbergOp_hilbertSchmidt_equiv_iff e (by decide : 1 ≤ 2)
    (legendreMaternGamma_neg α₁ ν₁ σ₁) (legendreMaternGamma_neg α₂ ν₂ σ₂)
    (legendreMaternGamma_pos hα₁ hσ₁ ν₁) (legendreMaternGamma_pos hα₂ hσ₂ ν₂)
    (summable_legendreMaternGamma_succ hα₁ hν₁) (summable_legendreMaternGamma_succ hα₂ hν₂)]
  exact legendreMatern_summable_iff hα₁ hα₂ hν₁ hν₂ hσ₁ hσ₂

end LegendreMaternModel

end Papers.arxiv_2511_23008
