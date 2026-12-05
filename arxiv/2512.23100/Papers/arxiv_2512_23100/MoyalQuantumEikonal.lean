module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joon-Hwi Kim, "Phase Space Formulation of
   S-matrix", arXiv:2512.23100 (v1), https://arxiv.org/abs/2512.23100. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Noncommutative.MoyalDeformation.MultivarExpStar
public import Papers.arxiv_2512_23100.MagnusGraphs
public import Mathlib.Basic.Complex.Basic

import Mathlib.Tactic.FieldSimp
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Moyal Quantum Eikonal: All-Loop Third-Order Expansion and Fuzzification

Formalizes `\Sec{QEMAGNUS.MOYAL}` (`QEMAGNUS.tex:958-2090`) of Joon-Hwi Kim, *Phase Space
Formulation of S-matrix* (`arXiv:2512.23100v1`), under standard Lean axioms:
- Multivariate Moyal star product `moyalStarCoeffsN` and deformed Poisson bracket `\eqref{spbM}`;
- All-order 3-vertex contractions `genTriContract` / `triContract` and multivariate Leibniz
  (bubble-popping) identities with `\eqref{graphical.demo-b1}` and `\eqref{graphical.demo-b2}`;
- All-loop third-order Moyal Magnus expansion (`\eqref{M3}`, `\eqref{M3!}`,
  `\eqref{graphical.ME2}`);
- Discrepancy counterexample and sharp repair for the asymmetric V-graph sum (`\eqref{M3.desc}`);
- `n = 3` fuzzification non-commutativity witness (`\eqref{eq:cd-fuzzification}`).

## Formalization Notes

In `QEMAGNUS.tex:1500-1523` (`arXiv:2512.23100v1`, `\eqref{M3.desc}`), the asymmetric V-graph sums
`MVab` and `MVabr` sum `2 β^{a+b-2} / (12 a! b!)` over ordered odd pairs `a ≠ b`, double-counting
each unordered `{a, b}` by `2` (`m3_desc_asymmetric_v_doublecount_counterexample`: `1/18 ≠ 1/36` at
two loops). Summing `2 / (12 a! b!)` over unordered `a < b` (or `1 / (12 a! b!)` over ordered
`a ≠ b`) restores `1/36` and matches `\eqref{graphical.ME2}`, `\eqref{graphical.fuz3}`, and
`\eqref{M3V!}` (`m3_desc_asymmetric_v_repair`).
-/

public section

open scoped Nat Matrix

namespace Papers.arxiv_2512_23100

/-! ### 1. Multivariate Moyal Star Product and Deformed Poisson Bracket -/

section MoyalBracket

open MvPolynomial FormalStarSeries LinearMap

/-- Moyal bidifferential star-product cochains `exp(i ħ / 2 · ∂_I Π^{IJ} ∂_J)` on
`MvPolynomial (Fin N) ℂ` (`\eqref{starM}`, `\eqref{beta}`). -/
noncomputable def moyalStarCoeffsN {N : ℕ} (Pi : Matrix (Fin N) (Fin N) ℂ) :
    ℕ → MvPolynomial (Fin N) ℂ →ₗ[ℂ] MvPolynomial (Fin N) ℂ →ₗ[ℂ] MvPolynomial (Fin N) ℂ :=
  multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin N)) ((Complex.I / 2 : ℂ) • Pi)

theorem moyalStarCoeffsNN_def {N : ℕ} (Pi : Matrix (Fin N) (Fin N) ℂ) :
    moyalStarCoeffsN Pi =
      multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin N)) ((Complex.I / 2 : ℂ) • Pi) := by rfl

instance instFactIsStarProductCoeffsMoyalN {N : ℕ} (Pi : Matrix (Fin N) (Fin N) ℂ) :
    Fact (IsStarProductCoeffs (moyalStarCoeffsN Pi)) :=
  instFactIsStarProductCoeffsMultivarPDeriv _

private def piProdEquiv (α β : Type*) (m : ℕ) :
    (Fin m → α × β) ≃ (Fin m → α) × (Fin m → β) where
  toFun P := (fun k ↦ (P k).1, fun k ↦ (P k).2)
  invFun p k := (p.1 k, p.2 k)
  left_inv _ := rfl
  right_inv _ := rfl

private def finConsPairEquiv (α : Type*) (m : ℕ) :
    (Fin (m + 1) → α) ≃ α × (Fin m → α) where
  toFun idx := (idx 0, fun r ↦ idx r.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv idx := Fin.cons_self_tail idx
  right_inv p := by ext <;> simp

private theorem pderiv_iterDeriv {N : ℕ} (i : Fin N) :
    ∀ {m : ℕ} (I : Fin m → Fin N) (f : MvPolynomial (Fin N) ℂ),
      pderiv (R := ℂ) i (iterDeriv (pderiv (R := ℂ)) I f) =
        iterDeriv (pderiv (R := ℂ)) I (pderiv (R := ℂ) i f)
  | 0, _, _ => by simp only [iterDeriv_zero_apply]
  | _ + 1, I, f => by
    rw [iterDeriv_succ_apply, iterDeriv_succ_apply]
    change pderiv i (pderiv (I 0) _) = pderiv (I 0) (iterDeriv (pderiv (R := ℂ)) _ (pderiv i f))
    rw [pderiv_comm, pderiv_iterDeriv i (fun k ↦ I k.succ) f]

/-- `k`-fold bidifferential tensor contraction `∂_{I₁…I_k} f · W^{I₁J₁}…W^{I_kJ_k} · ∂_{J₁…J_k} g`
on `MvPolynomial (Fin N) ℂ`. -/
noncomputable def bidiffContract {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) :
    MvPolynomial (Fin N) ℂ →ₗ[ℂ] MvPolynomial (Fin N) ℂ →ₗ[ℂ] MvPolynomial (Fin N) ℂ :=
  LinearMap.mk₂ ℂ
    (fun f g ↦ ∑ idx : Fin k → Fin N × Fin N,
      (∏ r : Fin k, W (idx r).1 (idx r).2) •
        (iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (idx r).1) f *
          iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (idx r).2) g))
    (fun _ _ _ ↦ by simp_rw [map_add, add_mul, smul_add, Finset.sum_add_distrib])
    (fun r _ _ ↦ by
      simp only [map_smul, smul_mul_assoc, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ r _)
    (fun _ _ _ ↦ by simp_rw [map_add, mul_add, smul_add, Finset.sum_add_distrib])
    (fun r _ _ ↦ by
      simp only [map_smul, mul_smul_comm, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ r _)

theorem bidiffContract_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) :
    bidiffContract W k = LinearMap.mk₂ ℂ
      (fun f g ↦ ∑ idx : Fin k → Fin N × Fin N,
        (∏ r : Fin k, W (idx r).1 (idx r).2) •
          (iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (idx r).1) f *
            iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (idx r).2) g))
      (fun _ _ _ ↦ by simp_rw [map_add, add_mul, smul_add, Finset.sum_add_distrib])
      (fun r _ _ ↦ by
        simp only [map_smul, smul_mul_assoc, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ r _)
      (fun _ _ _ ↦ by simp_rw [map_add, mul_add, smul_add, Finset.sum_add_distrib])
      (fun r _ _ ↦ by
        simp only [map_smul, mul_smul_comm, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ r _) := by rfl

@[simp, grind =]
theorem bidiffContract_apply {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (k : ℕ)
    (f g : MvPolynomial (Fin N) ℂ) :
    bidiffContract W k f g = ∑ idx : Fin k → Fin N × Fin N,
      (∏ r : Fin k, W (idx r).1 (idx r).2) •
        (iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (idx r).1) f *
          iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (idx r).2) g) := by rfl

/-- `multivarExpStarCoeffs pderiv W k f g = (k!)⁻¹ • bidiffContract W k f g`. -/
theorem multivarExpStarCoeffs_pderiv_eq {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (k : ℕ)
    (f g : MvPolynomial (Fin N) ℂ) :
    multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin N)) W k f g =
      ((k ! : ℂ)⁻¹) • bidiffContract W k f g := by
  rw [multivarExpStarCoeffs_apply_apply, bidiffContract_apply, eq_ratCast, Rat.cast_inv,
    Rat.cast_natCast]
  congr 1; rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (piProdEquiv (Fin N) (Fin N) k) _ _ fun _ ↦ rfl).symm

/-- `bidiffContract W k f g = (k!) • multivarExpStarCoeffs pderiv W k f g`. -/
theorem bidiffContract_eq_factorial_smul {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (k : ℕ)
    (f g : MvPolynomial (Fin N) ℂ) :
    bidiffContract W k f g =
      (k ! : ℂ) • multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin N)) W k f g := by
  rw [multivarExpStarCoeffs_pderiv_eq, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_smul]

@[grind =]
theorem bidiffContract_zero {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ)
    (f g : MvPolynomial (Fin N) ℂ) : bidiffContract W 0 f g = f * g := by
  rw [bidiffContract_eq_factorial_smul, multivarExpStarCoeffs_zero]; simp

theorem bidiffContract_one {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ)
    (f g : MvPolynomial (Fin N) ℂ) :
    bidiffContract W 1 f g = ∑ i : Fin N, ∑ j : Fin N, W i j • (pderiv i f * pderiv j g) := by
  rw [bidiffContract_eq_factorial_smul, Nat.factorial_one, Nat.cast_one, one_smul,
    multivarExpStarCoeffs_one_apply_apply]

theorem bidiffContract_smul {N : ℕ} (c : ℂ) (W : Matrix (Fin N) (Fin N) ℂ) (k : ℕ)
    (f g : MvPolynomial (Fin N) ℂ) :
    bidiffContract (c • W) k f g = c ^ k • bidiffContract W k f g := by
  simp only [bidiffContract_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_fin, ← smul_smul, ← Finset.smul_sum]

theorem bidiffContract_transpose {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (k : ℕ)
    (f g : MvPolynomial (Fin N) ℂ) : bidiffContract Wᵀ k f g = bidiffContract W k g f := by
  rw [bidiffContract_eq_factorial_smul, bidiffContract_eq_factorial_smul,
    multivarExpStarCoeffs_transpose]

theorem bidiffContract_succ {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (k : ℕ)
    (f g : MvPolynomial (Fin N) ℂ) :
    bidiffContract W (k + 1) f g =
      ∑ i : Fin N, ∑ j : Fin N, W i j • bidiffContract W k (pderiv i f) (pderiv j g) := by
  let e := finConsPairEquiv (Fin N × Fin N) k
  rw [bidiffContract_apply]
  refine (Fintype.sum_equiv e _ (fun p ↦ W p.1.1 p.1.2 •
    ((∏ r : Fin k, W (p.2 r).1 (p.2 r).2) •
      (iterDeriv (pderiv (R := ℂ)) (fun r ↦ (p.2 r).1) (pderiv p.1.1 f) *
        iterDeriv (pderiv (R := ℂ)) (fun r ↦ (p.2 r).2) (pderiv p.1.2 g)))) fun idx ↦ ?_).trans ?_
  · change _ = W (idx 0).1 (idx 0).2 • ((∏ r : Fin k, W (idx r.succ).1 (idx r.succ).2) • _)
    rw [Fin.prod_univ_succ, smul_smul]; congr 1
    simp only [iterDeriv_succ_apply]
    change pderiv (idx 0).1 _ * pderiv (idx 0).2 _ = _
    rw [pderiv_iterDeriv (idx 0).1, pderiv_iterDeriv (idx 0).2]; rfl
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [bidiffContract_apply, Finset.smul_sum]

theorem pderiv_bidiffContract {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) (j : Fin N)
    (f g : MvPolynomial (Fin N) ℂ) :
    pderiv (R := ℂ) j (bidiffContract W k f g) =
      bidiffContract W k (pderiv j f) g + bidiffContract W k f (pderiv j g) := by
  simp only [bidiffContract_apply, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [Derivation.map_smul, pderiv_mul, smul_add, pderiv_iterDeriv, pderiv_iterDeriv]

/-- Odd `ħ^{2k+1}` coefficients of the Moyal deformed Poisson bracket vanish (`\eqref{spbM}`). -/
theorem moyalStar_deformedPoissonBracket_coeff_odd {N : ℕ} {Pi : Matrix (Fin N) (Fin N) ℂ}
    (hPi : Piᵀ = -Pi) (k : ℕ) (f g : MvPolynomial (Fin N) ℂ) :
    (deformedPoissonBracket (moyalStarCoeffsN Pi) (-Complex.I)
        (constLinear (moyalStarCoeffsN Pi) f) (constLinear (moyalStarCoeffsN Pi) g)).coeff
        (2 * k + 1) = 0 := by
  have hskew : ((Complex.I / 2 : ℂ) • Pi)ᵀ = -((Complex.I / 2 : ℂ) • Pi) := by
    rw [Matrix.transpose_smul, hPi, smul_neg]
  have hcomm : (constLinear (moyalStarCoeffsN Pi) f * constLinear (moyalStarCoeffsN Pi) g -
      constLinear (moyalStarCoeffsN Pi) g * constLinear (moyalStarCoeffsN Pi) f).coeff
        (2 * (k + 1)) = 0 :=
    coeff_even_constLinear_commutator_multivarExpStarCoeffs
      (pderiv (R := ℂ) (σ := Fin N)) hskew (k + 1) f g
  rw [← coeff_succ_formalParam_mul (2 * k + 1), formalParam_mul_deformedPoissonBracket,
    FormalStarSeries.coeff_smul, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, hcomm, smul_zero]

/-- Even `ħ^{2k}` coefficients of the Moyal deformed Poisson bracket (`\eqref{spbM}`). -/
theorem moyalStar_deformedPoissonBracket_coeff_even {N : ℕ} {Pi : Matrix (Fin N) (Fin N) ℂ}
    (hPi : Piᵀ = -Pi) (k : ℕ) (f g : MvPolynomial (Fin N) ℂ) :
    (deformedPoissonBracket (moyalStarCoeffsN Pi) (-Complex.I)
        (constLinear (moyalStarCoeffsN Pi) f) (constLinear (moyalStarCoeffsN Pi) g)).coeff (2 * k) =
      ((Complex.I / 2 : ℂ) ^ (2 * k) / ((2 * k + 1)! : ℂ)) •
        bidiffContract Pi (2 * k + 1) f g := by
  have hskew : ((Complex.I / 2 : ℂ) • Pi)ᵀ = -((Complex.I / 2 : ℂ) • Pi) := by
    rw [Matrix.transpose_smul, hPi, smul_neg]
  have hcomm : (constLinear (moyalStarCoeffsN Pi) f * constLinear (moyalStarCoeffsN Pi) g -
      constLinear (moyalStarCoeffsN Pi) g * constLinear (moyalStarCoeffsN Pi) f).coeff
        (2 * k + 1) =
      (2 : ℂ) • multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin N))
        ((Complex.I / 2 : ℂ) • Pi) (2 * k + 1) f g :=
    coeff_odd_constLinear_commutator_multivarExpStarCoeffs
      (pderiv (R := ℂ) (σ := Fin N)) hskew k f g
  rw [← coeff_succ_formalParam_mul (2 * k), formalParam_mul_deformedPoissonBracket,
    FormalStarSeries.coeff_smul, hcomm,
    multivarExpStarCoeffs_pderiv_eq, bidiffContract_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  rw [pow_succ', div_eq_mul_inv]
  linear_combination
    -((Complex.I / 2 : ℂ) ^ (2 * k) * ((2 * k + 1)! : ℂ)⁻¹) * Complex.I_sq

/-- Classical limit `ħ = 0` (`k = 0`) of the Moyal deformed Poisson bracket (`\eqref{spbM}`). -/
theorem moyalStar_deformedPoissonBracket_coeff_zero {N : ℕ} {Pi : Matrix (Fin N) (Fin N) ℂ}
    (hPi : Piᵀ = -Pi) (f g : MvPolynomial (Fin N) ℂ) :
    (deformedPoissonBracket (moyalStarCoeffsN Pi) (-Complex.I)
        (constLinear (moyalStarCoeffsN Pi) f) (constLinear (moyalStarCoeffsN Pi) g)).coeff 0 =
      bidiffContract Pi 1 f g := by
  simpa using moyalStar_deformedPoissonBracket_coeff_even hPi 0 f g

end MoyalBracket

/-! ### 2. Three-Vertex Contractions and All-Order Bubble-Popping (Multivariate Leibniz) -/

section TriContractAndLeibniz

open MvPolynomial LinearMap

/-- Three-vertex tensor contraction with `a` edges `1←2` (`Wa`), `b` edges `2←3` (`Wb`), and `c`
edges `1←3` (`Wc`). -/
noncomputable def genTriContract {N : ℕ} (Wa Wb Wc : Matrix (Fin N) (Fin N) ℂ) (a b c : ℕ)
    (f₁ f₂ f₃ : MvPolynomial (Fin N) ℂ) : MvPolynomial (Fin N) ℂ :=
  ∑ ia : Fin a → Fin N × Fin N, ∑ ib : Fin b → Fin N × Fin N, ∑ ic : Fin c → Fin N × Fin N,
    ((∏ r : Fin a, Wa (ia r).1 (ia r).2) * (∏ r : Fin b, Wb (ib r).1 (ib r).2) *
      (∏ r : Fin c, Wc (ic r).1 (ic r).2)) •
      (iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (ia r).1)
          (iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (ic r).1) f₁) *
        iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (ia r).2)
          (iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (ib r).1) f₂) *
        iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (ib r).2)
          (iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (ic r).2) f₃))

/-- Three-vertex contraction with uniform tensor `W` (`a`: `1←2`, `b`: `2←3`, `c`: `1←3`). -/
noncomputable def triContract {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (a b c : ℕ)
    (f₁ f₂ f₃ : MvPolynomial (Fin N) ℂ) : MvPolynomial (Fin N) ℂ :=
  genTriContract W W W a b c f₁ f₂ f₃

theorem genTriContract_def {N : ℕ} (Wa Wb Wc : Matrix (Fin N) (Fin N) ℂ) (a b c : ℕ)
    (f₁ f₂ f₃ : MvPolynomial (Fin N) ℂ) :
    genTriContract Wa Wb Wc a b c f₁ f₂ f₃ =
      ∑ ia : Fin a → Fin N × Fin N, ∑ ib : Fin b → Fin N × Fin N, ∑ ic : Fin c → Fin N × Fin N,
        ((∏ r : Fin a, Wa (ia r).1 (ia r).2) * (∏ r : Fin b, Wb (ib r).1 (ib r).2) *
          (∏ r : Fin c, Wc (ic r).1 (ic r).2)) •
          (iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (ia r).1)
              (iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (ic r).1) f₁) *
            iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (ia r).2)
              (iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (ib r).1) f₂) *
            iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (ib r).2)
              (iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (ic r).2) f₃)) := by rfl

theorem triContract_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (a b c : ℕ)
    (f₁ f₂ f₃ : MvPolynomial (Fin N) ℂ) :
    triContract W a b c f₁ f₂ f₃ = genTriContract W W W a b c f₁ f₂ f₃ := by rfl

private theorem genTriContract_zero_left {N : ℕ} (Wa Wb Wc : Matrix (Fin N) (Fin N) ℂ)
    (q : ℕ) (f₁ f₂ f₃ : MvPolynomial (Fin N) ℂ) :
    genTriContract Wa Wb Wc 0 q 0 f₁ f₂ f₃ = f₁ * bidiffContract Wb q f₂ f₃ := by
  simp only [genTriContract_def, Fintype.sum_unique, Fin.prod_univ_zero, one_mul, mul_one,
    iterDeriv_zero_apply, bidiffContract_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ib _ ↦ by rw [mul_smul_comm, mul_assoc]

private theorem genTriContract_zero_right {N : ℕ} (Wa Wb Wc : Matrix (Fin N) (Fin N) ℂ)
    (q : ℕ) (f₁ f₂ f₃ : MvPolynomial (Fin N) ℂ) :
    genTriContract Wa Wb Wc q 0 0 f₁ f₂ f₃ = bidiffContract Wa q f₁ f₂ * f₃ := by
  simp only [genTriContract_def, Fintype.sum_unique, Fin.prod_univ_zero, mul_one,
    iterDeriv_zero_apply, bidiffContract_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ia _ ↦ by rw [smul_mul_assoc]

private theorem sum_genTriContract_step_a {N : ℕ} (Wa Wb Wc : Matrix (Fin N) (Fin N) ℂ)
    (a b c : ℕ) (f₁ f₂ f₃ : MvPolynomial (Fin N) ℂ) :
    ∑ i : Fin N, ∑ j : Fin N,
      Wa i j • genTriContract Wa Wb Wc a b c (pderiv i f₁) (pderiv j f₂) f₃ =
        genTriContract Wa Wb Wc (a + 1) b c f₁ f₂ f₃ := by
  let e := finConsPairEquiv (Fin N × Fin N) a
  symm; rw [genTriContract_def]
  refine (Fintype.sum_equiv e _ (fun p ↦ Wa p.1.1 p.1.2 •
    ∑ ib : Fin b → Fin N × Fin N, ∑ ic : Fin c → Fin N × Fin N,
      ((∏ r : Fin a, Wa (p.2 r).1 (p.2 r).2) * (∏ r : Fin b, Wb (ib r).1 (ib r).2) *
        (∏ r : Fin c, Wc (ic r).1 (ic r).2)) •
        (iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (p.2 r).1)
            (iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (ic r).1) (pderiv p.1.1 f₁)) *
          iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (p.2 r).2)
            (iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (ib r).1) (pderiv p.1.2 f₂)) *
          iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (ib r).2)
            (iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (ic r).2) f₃)))
    fun ia ↦ ?_).trans ?_
  · have he : e ia = (ia 0, fun r ↦ ia r.succ) := rfl
    rw [he, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ib _ ↦ ?_; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ic _ ↦ ?_; rw [smul_smul]; congr 1
    · rw [Fin.prod_univ_succ]; ring
    · simp only [iterDeriv_succ_apply, pderiv_iterDeriv]
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only; rw [← Finset.smul_sum, genTriContract_def]

private theorem sum_genTriContract_step_b {N : ℕ} (Wa Wb Wc : Matrix (Fin N) (Fin N) ℂ)
    (a b c : ℕ) (f₁ f₂ f₃ : MvPolynomial (Fin N) ℂ) :
    ∑ i : Fin N, ∑ j : Fin N,
      Wb i j • genTriContract Wa Wb Wc a b c f₁ (pderiv i f₂) (pderiv j f₃) =
        genTriContract Wa Wb Wc a (b + 1) c f₁ f₂ f₃ := by
  let e := finConsPairEquiv (Fin N × Fin N) b
  symm; rw [genTriContract_def, Finset.sum_comm]
  refine (Fintype.sum_equiv e _ (fun p ↦ Wb p.1.1 p.1.2 •
    ∑ ia : Fin a → Fin N × Fin N, ∑ ic : Fin c → Fin N × Fin N,
      ((∏ r : Fin a, Wa (ia r).1 (ia r).2) * (∏ r : Fin b, Wb (p.2 r).1 (p.2 r).2) *
        (∏ r : Fin c, Wc (ic r).1 (ic r).2)) •
        (iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (ia r).1)
            (iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (ic r).1) f₁) *
          iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (ia r).2)
            (iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (p.2 r).1) (pderiv p.1.1 f₂)) *
          iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (p.2 r).2)
            (iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (ic r).2) (pderiv p.1.2 f₃))))
    fun ib ↦ ?_).trans ?_
  · have he : e ib = (ib 0, fun r ↦ ib r.succ) := rfl
    rw [he, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ia _ ↦ ?_; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ic _ ↦ ?_; rw [smul_smul]; congr 1
    · rw [Fin.prod_univ_succ]; ring
    · simp only [iterDeriv_succ_apply, pderiv_iterDeriv]
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only; rw [← Finset.smul_sum, genTriContract_def]; congr 1; rw [Finset.sum_comm]

private theorem sum_genTriContract_step_c {N : ℕ} (Wa Wb Wc : Matrix (Fin N) (Fin N) ℂ)
    (a b c : ℕ) (f₁ f₂ f₃ : MvPolynomial (Fin N) ℂ) :
    ∑ i : Fin N, ∑ j : Fin N,
      Wc i j • genTriContract Wa Wb Wc a b c (pderiv i f₁) f₂ (pderiv j f₃) =
        genTriContract Wa Wb Wc a b (c + 1) f₁ f₂ f₃ := by
  let e := finConsPairEquiv (Fin N × Fin N) c
  symm; rw [genTriContract_def]
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine (Fintype.sum_equiv e _ (fun p ↦ Wc p.1.1 p.1.2 •
    ∑ ia : Fin a → Fin N × Fin N, ∑ ib : Fin b → Fin N × Fin N,
      ((∏ r : Fin a, Wa (ia r).1 (ia r).2) * (∏ r : Fin b, Wb (ib r).1 (ib r).2) *
        (∏ r : Fin c, Wc (p.2 r).1 (p.2 r).2)) •
        (iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (ia r).1)
            (iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (p.2 r).1) (pderiv p.1.1 f₁)) *
          iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (ia r).2)
            (iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (ib r).1) f₂) *
          iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (ib r).2)
            (iterDeriv (pderiv (R := ℂ) (σ := Fin N)) (fun r ↦ (p.2 r).2) (pderiv p.1.2 f₃))))
    fun ic ↦ ?_).trans ?_
  · have he : e ic = (ic 0, fun r ↦ ic r.succ) := rfl
    rw [he, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ia _ ↦ ?_; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ib _ ↦ ?_; rw [smul_smul]; congr 1
    · rw [Fin.prod_univ_succ]; ring
    · simp only [iterDeriv_succ_apply, pderiv_iterDeriv]
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only; rw [← Finset.smul_sum, genTriContract_def]; congr 1
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private theorem sum_range_pascal {α : Type*} [AddCommMonoid α] [Module ℂ α] (p : ℕ)
    (F : ℕ → ℕ → α) :
    (∑ r ∈ Finset.range (p + 1), (p.choose r : ℂ) • F (r + 1) (p - r)) +
      (∑ r ∈ Finset.range (p + 1), (p.choose r : ℂ) • F r (p - r + 1)) =
      ∑ r ∈ Finset.range (p + 2), ((p + 1).choose r : ℂ) • F r (p + 1 - r) := by
  have h1 : (∑ r ∈ Finset.range (p + 1), (p.choose r : ℂ) • F (r + 1) (p - r)) =
      (∑ r ∈ Finset.range p, (p.choose r : ℂ) • F (r + 1) (p - r)) + F (p + 1) 0 := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, Nat.cast_one, one_smul]
  have h2 : (∑ r ∈ Finset.range (p + 1), (p.choose r : ℂ) • F r (p - r + 1)) =
      (∑ r ∈ Finset.range p, (p.choose (r + 1) : ℂ) • F (r + 1) (p - r)) + F 0 (p + 1) := by
    rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_smul]
    congr 1; exact Finset.sum_congr rfl fun r hr ↦ by
      have hrp : r + 1 ≤ p := Finset.mem_range.mp hr
      rw [show p - (r + 1) + 1 = p - r by omega]
  have hmid : (∑ r ∈ Finset.range p, (p.choose r : ℂ) • F (r + 1) (p - r)) +
        (∑ r ∈ Finset.range p, (p.choose (r + 1) : ℂ) • F (r + 1) (p - r)) =
      ∑ r ∈ Finset.range p, ((p + 1).choose (r + 1) : ℂ) • F (r + 1) (p + 1 - (r + 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [← add_smul, ← Nat.cast_add, ← Nat.choose_succ_succ p r, Nat.succ_sub_succ]
  have hrhs : (∑ r ∈ Finset.range (p + 2), ((p + 1).choose r : ℂ) • F r (p + 1 - r)) =
      (∑ r ∈ Finset.range p, ((p + 1).choose (r + 1) : ℂ) • F (r + 1) (p + 1 - (r + 1))) +
        F 0 (p + 1) + F (p + 1) 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.choose_self, Nat.sub_self,
      Nat.cast_one, one_smul]
  rw [h1, h2, hrhs, ← hmid]; ac_rfl

private theorem sum_double_range_comm {N n : ℕ} {α : Type*} [AddCommMonoid α] [Module ℂ α]
    (c : ℕ → ℂ) (F : ℕ → Fin N → Fin N → α) :
    (∑ i : Fin N, ∑ j : Fin N, ∑ r ∈ Finset.range n, c r • F r i j) =
      ∑ r ∈ Finset.range n, c r • ∑ i : Fin N, ∑ j : Fin N, F r i j := by
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.smul_sum]

/-- All-order right-nested multivariate Leibniz (bubble-popping) identity:
`bidiffContract W₁ p f₁ (bidiffContract W₂ q f₂ f₃)` expands into `genTriContract`. -/
theorem genTriContract_bubblePop_right {N : ℕ} (W₁ W₂ : Matrix (Fin N) (Fin N) ℂ) (p q : ℕ)
    (f₁ f₂ f₃ : MvPolynomial (Fin N) ℂ) :
    bidiffContract W₁ p f₁ (bidiffContract W₂ q f₂ f₃) =
      ∑ r ∈ Finset.range (p + 1),
        (p.choose r : ℂ) • genTriContract W₁ W₂ W₁ r q (p - r) f₁ f₂ f₃ := by
  induction p generalizing f₁ f₂ f₃ with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.sub_self,
      Nat.cast_one, one_smul, bidiffContract_zero, genTriContract_zero_left]
  | succ p ih =>
    rw [bidiffContract_succ]
    simp_rw [pderiv_bidiffContract, map_add, ih, smul_add, Finset.sum_add_distrib, Finset.smul_sum,
      smul_comm (W₁ _ _) _]
    rw [sum_double_range_comm (fun r ↦ (p.choose r : ℂ)),
      sum_double_range_comm (fun r ↦ (p.choose r : ℂ))]
    simp_rw [sum_genTriContract_step_a, sum_genTriContract_step_c]
    exact sum_range_pascal p (fun r s ↦ genTriContract W₁ W₂ W₁ r q s f₁ f₂ f₃)

/-- All-order left-nested multivariate Leibniz (bubble-popping) identity:
`bidiffContract W₁ p (bidiffContract W₂ q f₁ f₂) f₃` expands into `genTriContract`. -/
theorem genTriContract_bubblePop_left {N : ℕ} (W₁ W₂ : Matrix (Fin N) (Fin N) ℂ) (p q : ℕ)
    (f₁ f₂ f₃ : MvPolynomial (Fin N) ℂ) :
    bidiffContract W₁ p (bidiffContract W₂ q f₁ f₂) f₃ =
      ∑ r ∈ Finset.range (p + 1),
        (p.choose r : ℂ) • genTriContract W₂ W₁ W₁ q (p - r) r f₁ f₂ f₃ := by
  induction p generalizing f₁ f₂ f₃ with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.sub_self,
      Nat.cast_one, one_smul, bidiffContract_zero, genTriContract_zero_right]
  | succ p ih =>
    rw [bidiffContract_succ]
    simp_rw [pderiv_bidiffContract, map_add, LinearMap.add_apply, ih, smul_add,
      Finset.sum_add_distrib, Finset.smul_sum, smul_comm (W₁ _ _) _]
    rw [sum_double_range_comm (fun r ↦ (p.choose r : ℂ)),
      sum_double_range_comm (fun r ↦ (p.choose r : ℂ))]
    simp_rw [sum_genTriContract_step_c, sum_genTriContract_step_b]
    exact sum_range_pascal p (fun r s ↦ genTriContract W₂ W₁ W₁ q s r f₁ f₂ f₃)

/-- Uniform-tensor right bubble-popping identity. -/
theorem triContract_bubblePop_right {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (p q : ℕ)
    (f₁ f₂ f₃ : MvPolynomial (Fin N) ℂ) :
    bidiffContract W p f₁ (bidiffContract W q f₂ f₃) =
      ∑ r ∈ Finset.range (p + 1), (p.choose r : ℂ) • triContract W r q (p - r) f₁ f₂ f₃ :=
  genTriContract_bubblePop_right W W p q f₁ f₂ f₃

/-- Uniform-tensor left bubble-popping identity. -/
theorem triContract_bubblePop_left {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (p q : ℕ)
    (f₁ f₂ f₃ : MvPolynomial (Fin N) ℂ) :
    bidiffContract W p (bidiffContract W q f₁ f₂) f₃ =
      ∑ r ∈ Finset.range (p + 1), (p.choose r : ℂ) • triContract W q (p - r) r f₁ f₂ f₃ :=
  genTriContract_bubblePop_left W W p q f₁ f₂ f₃

/-- Two-loop demo `\eqref{graphical.demo-b1}` (`p = 1, q = 3`): `L(1, 3) + V(1, 3)` (no triangles).
-/
theorem moyal_bubblePop_demo_b1 {N : ℕ} (Pi : Matrix (Fin N) (Fin N) ℂ)
    (f₁ f₂ f₃ : MvPolynomial (Fin N) ℂ) :
    bidiffContract Pi 1 f₁ (bidiffContract Pi 3 f₂ f₃) =
      triContract Pi 0 3 1 f₁ f₂ f₃ + triContract Pi 1 3 0 f₁ f₂ f₃ := by
  rw [triContract_bubblePop_right, show Finset.range 2 = {0, 1} by decide,
    Finset.sum_pair (by decide)]; simp

/-- Two-loop demo `\eqref{graphical.demo-b2}` (`p = 3, q = 1`):
`V(3, 1) + 3·T(1, 1, 2) + 3·T(2, 1, 1) + L(3, 1)`. -/
theorem moyal_bubblePop_demo_b2 {N : ℕ} (Pi : Matrix (Fin N) (Fin N) ℂ)
    (f₁ f₂ f₃ : MvPolynomial (Fin N) ℂ) :
    bidiffContract Pi 3 f₁ (bidiffContract Pi 1 f₂ f₃) =
      triContract Pi 0 1 3 f₁ f₂ f₃ + (3 : ℂ) • triContract Pi 1 1 2 f₁ f₂ f₃ +
        (3 : ℂ) • triContract Pi 2 1 1 f₁ f₂ f₃ + triContract Pi 3 1 0 f₁ f₂ f₃ := by
  rw [triContract_bubblePop_right, show Finset.range 4 = {0, 1, 2, 3} by decide]
  simp [Finset.sum_insert, Finset.sum_singleton]; ring

end TriContractAndLeibniz

/-! ### 3. All-Loop Third-Order Moyal Magnus Expansion -/

section MoyalMagnusThirdOrder

open MvPolynomial FormalStarSeries LinearMap

/-- Third-order quantum Magnus integrand `(1 / 6) ({V₁, {V₂, V₃}^⋆}^⋆ + {{V₁, V₂}^⋆, V₃}^⋆)` in
`FormalStarSeries c`. -/
noncomputable def thirdOrderMagnusIntegrand {R P : Type*} [CommRing R] [Algebra ℚ R] [CommRing P]
    [Algebra R P] (c : ℕ → P →ₗ[R] P →ₗ[R] P) [Fact (IsStarProductCoeffs c)]
    (κ : R) (V₁ V₂ V₃ : P) : FormalStarSeries c :=
  algebraMap ℚ R (1 / 6 : ℚ) •
    (deformedPoissonBracket c κ (constLinear c V₁)
        (deformedPoissonBracket c κ (constLinear c V₂) (constLinear c V₃)) +
      deformedPoissonBracket c κ
        (deformedPoissonBracket c κ (constLinear c V₁) (constLinear c V₂))
        (constLinear c V₃))

theorem thirdOrderMagnusIntegrand_def {R P : Type*} [CommRing R] [Algebra ℚ R] [CommRing P]
    [Algebra R P] (c : ℕ → P →ₗ[R] P →ₗ[R] P) [Fact (IsStarProductCoeffs c)]
    (κ : R) (V₁ V₂ V₃ : P) :
    thirdOrderMagnusIntegrand c κ V₁ V₂ V₃ =
      algebraMap ℚ R (1 / 6 : ℚ) •
        (deformedPoissonBracket c κ (constLinear c V₁)
            (deformedPoissonBracket c κ (constLinear c V₂) (constLinear c V₃)) +
          deformedPoissonBracket c κ
            (deformedPoissonBracket c κ (constLinear c V₁) (constLinear c V₂))
            (constLinear c V₃)) := by rfl

private theorem coeff_constLinear_mul_constLinear {R P : Type*} [CommRing R]
    [CommRing P] [Algebra R P] (c : ℕ → P →ₗ[R] P →ₗ[R] P)
    (a b : P) (n : ℕ) :
    (constLinear c a * constLinear c b).coeff n = c n a b := by
  rw [FormalStarSeries.coeff_mul, Finset.sum_eq_single (n, 0)]
  · rw [Finset.sum_eq_single (0, 0)]
    · simp
    · rintro ⟨_ | u, v⟩ huv hne
      · rw [Finset.mem_antidiagonal, zero_add] at huv; exact (hne (Prod.ext rfl huv)).elim
      · simp
    · exact fun h ↦ (h (Finset.mem_antidiagonal.mpr rfl)).elim
  · rintro ⟨i, j⟩ hij hne
    refine Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
    rw [Finset.mem_antidiagonal] at hij huv
    by_cases hu : u = 0
    · have hv : v ≠ 0 := by intro hv; apply hne; ext <;> omega
      simp only [coeff_constLinear, hv, ↓reduceIte, map_zero]
    · simp only [coeff_constLinear, hu, ↓reduceIte, map_zero, LinearMap.zero_apply]
  · exact fun h ↦ (h (Finset.mem_antidiagonal.mpr (add_zero n))).elim

private theorem coeff_deformedPoissonBracket_constLinear_left {R P : Type*} [CommRing R]
    [CommRing P] [Algebra R P] (c : ℕ → P →ₗ[R] P →ₗ[R] P) [Fact (IsStarProductCoeffs c)]
    (κ : R) (a : P) (B : FormalStarSeries c) (ℓ : ℕ) :
    (deformedPoissonBracket c κ (constLinear c a) B).coeff ℓ =
      ∑ ms ∈ Finset.antidiagonal ℓ,
        (deformedPoissonBracket c κ (constLinear c a)
          (constLinear c (B.coeff ms.2))).coeff ms.1 := by
  rw [← coeff_succ_formalParam_mul ℓ, formalParam_mul_deformedPoissonBracket,
    FormalStarSeries.coeff_smul, FormalStarSeries.coeff_sub, FormalStarSeries.coeff_mul,
    FormalStarSeries.coeff_mul]
  have hc0 : ∀ x y : P, c 0 x y = x * y := fun x y ↦
    (Fact.out : IsStarProductCoeffs c).coeff_zero_apply x y
  have hterm : ∀ m s : ℕ,
      (deformedPoissonBracket c κ (constLinear c a) (constLinear c (B.coeff s))).coeff m =
        κ • (c (m + 1) a (B.coeff s) - c (m + 1) (B.coeff s) a) := fun m s ↦ by
    rw [← coeff_succ_formalParam_mul m, formalParam_mul_deformedPoissonBracket,
      FormalStarSeries.coeff_smul, FormalStarSeries.coeff_sub,
      coeff_constLinear_mul_constLinear, coeff_constLinear_mul_constLinear]
  simp_rw [hterm, ← Finset.smul_sum]; congr 1
  have h1 : (∑ ij ∈ Finset.antidiagonal (ℓ + 1), ∑ uv ∈ Finset.antidiagonal ij.2,
        c ij.1 ((constLinear c a).coeff uv.1) (B.coeff uv.2)) =
      ∑ ij ∈ Finset.antidiagonal (ℓ + 1), c ij.1 a (B.coeff ij.2) := by
    refine Finset.sum_congr rfl fun ij _ ↦ ?_; rw [Finset.sum_eq_single (0, ij.2)]
    · simp
    · rintro ⟨_ | u, v⟩ huv hne
      · rw [Finset.mem_antidiagonal, zero_add] at huv; exact (hne (Prod.ext rfl huv)).elim
      · simp
    · exact fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (zero_add ij.2))).elim
  have h2 : (∑ ij ∈ Finset.antidiagonal (ℓ + 1), ∑ uv ∈ Finset.antidiagonal ij.2,
        c ij.1 (B.coeff uv.1) ((constLinear c a).coeff uv.2)) =
      ∑ ij ∈ Finset.antidiagonal (ℓ + 1), c ij.1 (B.coeff ij.2) a := by
    refine Finset.sum_congr rfl fun ij _ ↦ ?_; rw [Finset.sum_eq_single (ij.2, 0)]
    · simp
    · rintro ⟨u, _ | v⟩ huv hne
      · rw [Finset.mem_antidiagonal, add_zero] at huv; exact (hne (Prod.ext huv rfl)).elim
      · simp
    · exact fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (add_zero ij.2))).elim
  rw [h1, h2, ← Finset.sum_sub_distrib, Finset.Nat.sum_antidiagonal_succ]
  simp only [hc0, mul_comm a, sub_self, zero_add]

private theorem coeff_deformedPoissonBracket_constLinear_right {R P : Type*} [CommRing R]
    [CommRing P] [Algebra R P] (c : ℕ → P →ₗ[R] P →ₗ[R] P) [Fact (IsStarProductCoeffs c)]
    (κ : R) (A : FormalStarSeries c) (b : P) (ℓ : ℕ) :
    (deformedPoissonBracket c κ A (constLinear c b)).coeff ℓ =
      ∑ ms ∈ Finset.antidiagonal ℓ,
        (deformedPoissonBracket c κ (constLinear c (A.coeff ms.2))
          (constLinear c b)).coeff ms.1 := by
  rw [deformedPoissonBracket_skew, FormalStarSeries.coeff_neg,
    coeff_deformedPoissonBracket_constLinear_left, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ms _ ↦ ?_
  rw [← FormalStarSeries.coeff_neg, ← deformedPoissonBracket_skew]

private theorem sum_antidiagonal_two_mul_even {α : Type*} [AddCommMonoid α] (k : ℕ)
    (F : ℕ → ℕ → α) (hodd : ∀ i s, F (2 * i + 1) s = 0) :
    (∑ ms ∈ Finset.antidiagonal (2 * k), F ms.1 ms.2) =
      ∑ ij ∈ Finset.antidiagonal k, F (2 * ij.1) (2 * ij.2) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal (2 * k)) (fun ms ↦ Even ms.1)]
  have hzero : (∑ ms ∈ (Finset.antidiagonal (2 * k)).filter (fun ms ↦ ¬ Even ms.1),
      F ms.1 ms.2) = 0 := Finset.sum_eq_zero fun ms hms ↦ by
    obtain ⟨i, hi⟩ := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hms).2
    rw [hi]; exact hodd i ms.2
  rw [hzero, add_zero]
  refine Finset.sum_nbij' (fun ms ↦ (ms.1 / 2, ms.2 / 2)) (fun ij ↦ (2 * ij.1, 2 * ij.2))
    (fun ms hms ↦ by
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hms
      obtain ⟨i, hi⟩ := hms.2
      rw [Finset.mem_antidiagonal]; omega)
    (fun ij hij ↦ by
      rw [Finset.mem_antidiagonal] at hij
      rw [Finset.mem_filter, Finset.mem_antidiagonal]; exact ⟨by omega, even_two_mul ij.1⟩)
    (fun ms hms ↦ by
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hms
      obtain ⟨i, hi⟩ := hms.2; ext <;> dsimp <;> omega)
    (fun ij _ ↦ by ext <;> dsimp <;> omega)
    (fun ms hms ↦ by
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hms
      obtain ⟨i, hi⟩ := hms.2
      dsimp only; congr 1 <;> omega)

private theorem moyal_choose_factor {i j r k : ℕ} (hij : i + j = k) (hr : r ≤ 2 * i + 1) :
    (((Complex.I / 2 : ℂ) ^ (2 * i)) / ((2 * i + 1)! : ℂ) *
        ((Complex.I / 2 : ℂ) ^ (2 * j) / ((2 * j + 1)! : ℂ))) *
        ((2 * i + 1).choose r : ℂ) =
      (Complex.I / 2 : ℂ) ^ (2 * k) *
        (((r ! * (2 * j + 1)! * (2 * i + 1 - r)! : ℕ) : ℂ)⁻¹) := by
  have hpow : (Complex.I / 2 : ℂ) ^ (2 * i) * (Complex.I / 2 : ℂ) ^ (2 * j) =
      (Complex.I / 2 : ℂ) ^ (2 * k) := by rw [← pow_add, show 2 * i + 2 * j = 2 * k by omega]
  have hne : ((2 * i + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : ((r ! * (2 * i + 1 - r)! : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  have hc : (((2 * i + 1).choose r : ℂ) * ((r ! * (2 * i + 1 - r)! : ℕ) : ℂ)) =
      ((2 * i + 1)! : ℂ) := by
    have h := Nat.choose_mul_factorial_mul_factorial hr; rw [mul_assoc] at h; exact_mod_cast h
  have hfac : ((2 * i + 1).choose r : ℂ) / ((2 * i + 1)! : ℂ) =
      ((r ! * (2 * i + 1 - r)! : ℕ) : ℂ)⁻¹ := by field_simp; linear_combination hc
  calc (((Complex.I / 2 : ℂ) ^ (2 * i)) / ((2 * i + 1)! : ℂ) *
          ((Complex.I / 2 : ℂ) ^ (2 * j) / ((2 * j + 1)! : ℂ))) *
          ((2 * i + 1).choose r : ℂ)
      = ((Complex.I / 2 : ℂ) ^ (2 * i) * (Complex.I / 2 : ℂ) ^ (2 * j)) *
          (((2 * i + 1).choose r : ℂ) / ((2 * i + 1)! : ℂ)) * ((2 * j + 1)! : ℂ)⁻¹ := by ring
    _ = (Complex.I / 2 : ℂ) ^ (2 * k) *
          (((r ! * (2 * j + 1)! * (2 * i + 1 - r)! : ℕ) : ℂ)⁻¹) := by
        rw [hpow, hfac]; push_cast; ring

private theorem coeff_deformedPoissonBracket_moyal_nested_right {N : ℕ}
    {Pi : Matrix (Fin N) (Fin N) ℂ} (hPi : Piᵀ = -Pi) (f₁ f₂ f₃ : MvPolynomial (Fin N) ℂ) (k : ℕ) :
    (deformedPoissonBracket (moyalStarCoeffsN Pi) (-Complex.I) (constLinear _ f₁)
        (deformedPoissonBracket (moyalStarCoeffsN Pi) (-Complex.I) (constLinear _ f₂)
          (constLinear _ f₃))).coeff (2 * k) =
      (Complex.I / 2 : ℂ) ^ (2 * k) •
        ∑ a ∈ Finset.range (2 * k + 3), ∑ b ∈ Finset.range (2 * k + 3),
          ∑ c ∈ Finset.range (2 * k + 3),
            if a + b + c = 2 * k + 2 ∧ Odd b ∧ Odd (a + c) then
              (((a ! * b ! * c ! : ℕ) : ℂ)⁻¹) • triContract Pi a b c f₁ f₂ f₃
            else 0 := by
  rw [coeff_deformedPoissonBracket_constLinear_left]
  rw [sum_antidiagonal_two_mul_even k (fun m s ↦
      (deformedPoissonBracket (moyalStarCoeffsN Pi) (-Complex.I) (constLinear _ f₁)
        (constLinear _ ((deformedPoissonBracket (moyalStarCoeffsN Pi) (-Complex.I)
          (constLinear _ f₂) (constLinear _ f₃)).coeff s))).coeff m)
    fun i _ ↦ moyalStar_deformedPoissonBracket_coeff_odd hPi i _ _]
  have hterm : ∀ ij ∈ Finset.antidiagonal k,
      (deformedPoissonBracket (moyalStarCoeffsN Pi) (-Complex.I) (constLinear _ f₁)
        (constLinear _ ((deformedPoissonBracket (moyalStarCoeffsN Pi) (-Complex.I)
          (constLinear _ f₂) (constLinear _ f₃)).coeff (2 * ij.2)))).coeff (2 * ij.1) =
      (Complex.I / 2 : ℂ) ^ (2 * k) • ∑ r ∈ Finset.range (2 * ij.1 + 2),
        (((r ! * (2 * ij.2 + 1)! * (2 * ij.1 + 1 - r)! : ℕ) : ℂ)⁻¹) •
          triContract Pi r (2 * ij.2 + 1) (2 * ij.1 + 1 - r) f₁ f₂ f₃ := fun ij hij ↦ by
    rw [Finset.mem_antidiagonal] at hij
    simp only [moyalStar_deformedPoissonBracket_coeff_even hPi, map_smul,
      FormalStarSeries.coeff_smul, triContract_bubblePop_right, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    congr 1
    rw [← moyal_choose_factor hij (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum]; congr 1
  simp only [← Finset.sum_filter, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x ↦ ⟨x.2, 2 * (k - x.1.1) + 1, 2 * x.1.1 + 1 - x.2⟩)
    (fun y ↦ ⟨((y.1 + y.2.2) / 2, y.2.1 / 2), y.1⟩)
    (fun ⟨⟨i, j⟩, r⟩ hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_range, Finset.mem_filter]
        at hx ⊢
      exact ⟨by omega, by omega, by omega, by omega, ⟨j, by omega⟩, ⟨i, by omega⟩⟩)
    (fun ⟨a, b, c⟩ hy ↦ by
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_antidiagonal]
        at hy ⊢
      obtain ⟨_, _, _, hsum, ⟨j, rfl⟩, ⟨i, hi⟩⟩ := hy
      exact ⟨by omega, by omega⟩)
    (fun ⟨⟨i, j⟩, r⟩ hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_range] at hx
      exact Sigma.ext (Prod.ext (by dsimp; omega) (by dsimp; omega)) (heq_of_eq rfl))
    (fun ⟨a, b, c⟩ hy ↦ by
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hy
      obtain ⟨_, _, _, hsum, ⟨j, rfl⟩, ⟨i, hi⟩⟩ := hy
      exact Sigma.ext rfl (heq_of_eq (Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega)))))
    (fun ⟨⟨i, j⟩, r⟩ hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_range] at hx
      dsimp only
      rw [show k - i = j by omega])

private theorem coeff_deformedPoissonBracket_moyal_nested_left {N : ℕ}
    {Pi : Matrix (Fin N) (Fin N) ℂ} (hPi : Piᵀ = -Pi) (f₁ f₂ f₃ : MvPolynomial (Fin N) ℂ) (k : ℕ) :
    (deformedPoissonBracket (moyalStarCoeffsN Pi) (-Complex.I)
        (deformedPoissonBracket (moyalStarCoeffsN Pi) (-Complex.I) (constLinear _ f₁)
          (constLinear _ f₂))
        (constLinear _ f₃)).coeff (2 * k) =
      (Complex.I / 2 : ℂ) ^ (2 * k) •
        ∑ a ∈ Finset.range (2 * k + 3), ∑ b ∈ Finset.range (2 * k + 3),
          ∑ c ∈ Finset.range (2 * k + 3),
            if a + b + c = 2 * k + 2 ∧ Odd a ∧ Odd (b + c) then
              (((a ! * b ! * c ! : ℕ) : ℂ)⁻¹) • triContract Pi a b c f₁ f₂ f₃
            else 0 := by
  rw [coeff_deformedPoissonBracket_constLinear_right]
  rw [sum_antidiagonal_two_mul_even k (fun m s ↦
      (deformedPoissonBracket (moyalStarCoeffsN Pi) (-Complex.I)
        (constLinear _ ((deformedPoissonBracket (moyalStarCoeffsN Pi) (-Complex.I)
          (constLinear _ f₁) (constLinear _ f₂)).coeff s))
        (constLinear _ f₃)).coeff m)
    fun i _ ↦ moyalStar_deformedPoissonBracket_coeff_odd hPi i _ _]
  have hterm : ∀ ij ∈ Finset.antidiagonal k,
      (deformedPoissonBracket (moyalStarCoeffsN Pi) (-Complex.I)
        (constLinear _ ((deformedPoissonBracket (moyalStarCoeffsN Pi) (-Complex.I)
          (constLinear _ f₁) (constLinear _ f₂)).coeff (2 * ij.2)))
        (constLinear _ f₃)).coeff (2 * ij.1) =
      (Complex.I / 2 : ℂ) ^ (2 * k) • ∑ r ∈ Finset.range (2 * ij.1 + 2),
        ((((2 * ij.2 + 1)! * (2 * ij.1 + 1 - r)! * r ! : ℕ) : ℂ)⁻¹) •
          triContract Pi (2 * ij.2 + 1) (2 * ij.1 + 1 - r) r f₁ f₂ f₃ := fun ij hij ↦ by
    rw [Finset.mem_antidiagonal] at hij
    simp only [moyalStar_deformedPoissonBracket_coeff_even hPi, map_smul,
      LinearMap.smul_apply, FormalStarSeries.coeff_smul, triContract_bubblePop_left,
      Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    congr 1
    calc (Complex.I / 2 : ℂ) ^ (2 * ij.2) / ((2 * ij.2 + 1)! : ℂ) *
            ((Complex.I / 2 : ℂ) ^ (2 * ij.1) / ((2 * ij.1 + 1)! : ℂ) *
              ((2 * ij.1 + 1).choose r : ℂ))
        = ((Complex.I / 2 : ℂ) ^ (2 * ij.1) / ((2 * ij.1 + 1)! : ℂ) *
            ((Complex.I / 2 : ℂ) ^ (2 * ij.2) / ((2 * ij.2 + 1)! : ℂ))) *
            ((2 * ij.1 + 1).choose r : ℂ) := by ring
      _ = (Complex.I / 2 : ℂ) ^ (2 * k) *
            (((r ! * (2 * ij.2 + 1)! * (2 * ij.1 + 1 - r)! : ℕ) : ℂ)⁻¹) :=
          moyal_choose_factor hij (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
      _ = (Complex.I / 2 : ℂ) ^ (2 * k) *
            ((((2 * ij.2 + 1)! * (2 * ij.1 + 1 - r)! * r ! : ℕ) : ℂ)⁻¹) := by
          push_cast; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum]; congr 1
  simp only [← Finset.sum_filter, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x ↦ ⟨2 * (k - x.1.1) + 1, 2 * x.1.1 + 1 - x.2, x.2⟩)
    (fun y ↦ ⟨((y.2.1 + y.2.2) / 2, y.1 / 2), y.2.2⟩)
    (fun ⟨⟨i, j⟩, r⟩ hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_range, Finset.mem_filter]
        at hx ⊢
      exact ⟨by omega, by omega, by omega, by omega, ⟨j, by omega⟩, ⟨i, by omega⟩⟩)
    (fun ⟨a, b, c⟩ hy ↦ by
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_antidiagonal]
        at hy ⊢
      obtain ⟨_, _, _, hsum, ⟨j, rfl⟩, ⟨i, hi⟩⟩ := hy
      exact ⟨by omega, by omega⟩)
    (fun ⟨⟨i, j⟩, r⟩ hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_range] at hx
      exact Sigma.ext (Prod.ext (by dsimp; omega) (by dsimp; omega)) (heq_of_eq rfl))
    (fun ⟨a, b, c⟩ hy ↦ by
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hy
      obtain ⟨_, _, _, hsum, ⟨j, rfl⟩, ⟨i, hi⟩⟩ := hy
      exact Sigma.ext (by dsimp; omega)
        (heq_of_eq (Sigma.ext (by dsimp; omega) (heq_of_eq rfl))))
    (fun ⟨⟨i, j⟩, r⟩ hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_range] at hx
      dsimp only
      rw [show k - i = j by omega])

/-- Exact reduced integrand coefficient of `triContract Pi a b c V₁ V₂ V₃` in the third-order
Moyal Magnus integrand (`\eqref{M3}`). -/
noncomputable def moyalIntegrandCoeff (a b c : ℕ) : ℚ :=
  if Odd a ∧ Odd b ∧ Even c then 1 / 3
  else if (Odd a ∧ Even b ∧ Odd c) ∨ (Even a ∧ Odd b ∧ Odd c) then 1 / 6
  else 0

theorem moyalIntegrandCoeff_def (a b c : ℕ) :
    moyalIntegrandCoeff a b c =
      if Odd a ∧ Odd b ∧ Even c then 1 / 3
      else if (Odd a ∧ Even b ∧ Odd c) ∨ (Even a ∧ Odd b ∧ Odd c) then 1 / 6
      else 0 := by rfl

private lemma moyalIntegrandCoeff_eq_sum (a b c : ℕ) :
    (moyalIntegrandCoeff a b c : ℂ) =
      (1 / 6 : ℂ) * ((if Odd b ∧ Odd (a + c) then (1 : ℂ) else 0) +
        (if Odd a ∧ Odd (b + c) then (1 : ℂ) else 0)) := by
  rcases Nat.even_or_odd' a with ⟨a, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' b with ⟨b, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' c with ⟨c, rfl | rfl⟩ <;>
    simp only [moyalIntegrandCoeff_def, Nat.odd_iff, Nat.even_iff] <;>
    split_ifs <;> first | omega | norm_num

/-- Odd-loop coefficients of the third-order Moyal Magnus integrand vanish (`\eqref{M3}`). -/
theorem moyalThirdOrderIntegrand_coeff_odd {N : ℕ} {Pi : Matrix (Fin N) (Fin N) ℂ}
    (hPi : Piᵀ = -Pi) (V₁ V₂ V₃ : MvPolynomial (Fin N) ℂ) (k : ℕ) :
    (thirdOrderMagnusIntegrand (moyalStarCoeffsN Pi) (-Complex.I) V₁ V₂ V₃).coeff
        (2 * k + 1) = 0 := by
  rw [thirdOrderMagnusIntegrand_def, FormalStarSeries.coeff_smul, FormalStarSeries.coeff_add,
    coeff_deformedPoissonBracket_constLinear_left, coeff_deformedPoissonBracket_constLinear_right]
  have h1 : (∑ ms ∈ Finset.antidiagonal (2 * k + 1),
      (deformedPoissonBracket (moyalStarCoeffsN Pi) (-Complex.I) (constLinear _ V₁)
        (constLinear _ ((deformedPoissonBracket (moyalStarCoeffsN Pi) (-Complex.I)
          (constLinear _ V₂) (constLinear _ V₃)).coeff ms.2))).coeff ms.1) = 0 :=
    Finset.sum_eq_zero fun ms hms ↦ by
      rw [Finset.mem_antidiagonal] at hms
      rcases Nat.even_or_odd' ms.1 with ⟨i, hi | hi⟩
      · have hodd : ms.2 = 2 * (k - i) + 1 := by omega
        rw [hodd, moyalStar_deformedPoissonBracket_coeff_odd hPi (k - i), map_zero, map_zero,
          FormalStarSeries.coeff_zero_val]
      · rw [hi, moyalStar_deformedPoissonBracket_coeff_odd hPi i]
  have h2 : (∑ ms ∈ Finset.antidiagonal (2 * k + 1),
      (deformedPoissonBracket (moyalStarCoeffsN Pi) (-Complex.I)
        (constLinear _ ((deformedPoissonBracket (moyalStarCoeffsN Pi) (-Complex.I)
          (constLinear _ V₁) (constLinear _ V₂)).coeff ms.2))
        (constLinear _ V₃)).coeff ms.1) = 0 :=
    Finset.sum_eq_zero fun ms hms ↦ by
      rw [Finset.mem_antidiagonal] at hms
      rcases Nat.even_or_odd' ms.1 with ⟨i, hi | hi⟩
      · have hodd : ms.2 = 2 * (k - i) + 1 := by omega
        rw [hodd, moyalStar_deformedPoissonBracket_coeff_odd hPi (k - i), map_zero, map_zero,
          LinearMap.zero_apply, FormalStarSeries.coeff_zero_val]
      · rw [hi, moyalStar_deformedPoissonBracket_coeff_odd hPi i]
  rw [h1, h2, add_zero, smul_zero]

/-- All-loop even-order expansion of the third-order Moyal Magnus integrand into 3-vertex graphs
`triContract Pi a b c V₁ V₂ V₃` (`\eqref{M3}`, `\eqref{M3!}`). -/
theorem moyalThirdOrderIntegrand_coeff_even {N : ℕ} {Pi : Matrix (Fin N) (Fin N) ℂ}
    (hPi : Piᵀ = -Pi) (V₁ V₂ V₃ : MvPolynomial (Fin N) ℂ) (k : ℕ) :
    (thirdOrderMagnusIntegrand (moyalStarCoeffsN Pi) (-Complex.I) V₁ V₂ V₃).coeff (2 * k) =
      (Complex.I / 2 : ℂ) ^ (2 * k) •
        ∑ a ∈ Finset.range (2 * k + 3), ∑ b ∈ Finset.range (2 * k + 3),
          ∑ c ∈ Finset.range (2 * k + 3),
            if a + b + c = 2 * k + 2 then
              ((moyalIntegrandCoeff a b c : ℂ) / ((a ! * b ! * c ! : ℕ) : ℂ)) •
                triContract Pi a b c V₁ V₂ V₃
            else 0 := by
  rw [thirdOrderMagnusIntegrand_def, FormalStarSeries.coeff_smul, FormalStarSeries.coeff_add,
    coeff_deformedPoissonBracket_moyal_nested_right hPi,
    coeff_deformedPoissonBracket_moyal_nested_left hPi, ← smul_add,
    smul_comm (algebraMap ℚ ℂ (1 / 6 : ℚ)) _]
  congr 1; rw [← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hsum : a + b + c = 2 * k + 2
  · simp only [hsum, true_and, ↓reduceIte]
    rw [eq_ratCast, show ((1 / 6 : ℚ) : ℂ) = 1 / 6 by norm_num, moyalIntegrandCoeff_eq_sum]
    by_cases h1 : Odd b ∧ Odd (a + c) <;> by_cases h2 : Odd a ∧ Odd (b + c)
    · simp only [h1, h2, and_self, ↓reduceIte, ← add_smul, smul_smul]; congr 1; ring
    · simp only [h1, h2, and_self, ↓reduceIte, add_zero, smul_smul]; congr 1; ring
    · simp only [h1, h2, and_self, ↓reduceIte, zero_add, smul_smul]; congr 1; ring
    · simp only [h1, h2, ↓reduceIte, add_zero, smul_zero, mul_zero, zero_div, zero_smul]
  · simp [hsum]

/-- Reduced Moyal-Magnus coefficient `ω₁(ML(a, b))` (`\eqref{M3L!}`). -/
noncomputable def omega1MoyalL (a b : ℕ) : ℚ := if Odd a ∧ Odd b then 1 / 3 else 0

/-- Moyal-Magnus coefficient `μ₁(ML(a, b)) = ω₁(ML(a, b)) / (a! b!)` (`\eqref{omega1}`). -/
noncomputable def mu1MoyalL (a b : ℕ) : ℚ := omega1MoyalL a b / ((a ! * b ! : ℕ) : ℚ)

/-- Reduced Moyal-Magnus coefficient `ω₁(MV(a, b))` (`\eqref{M3V!}`). -/
noncomputable def omega1MoyalV (a b : ℕ) : ℚ := if Odd a ∧ Odd b then 1 / 6 else 0

/-- Symmetry factor `σ(MV(a, b))`: `2 a!²` if `a = b`, `a! b!` if `a ≠ b`. -/
def sigmaMoyalV (a b : ℕ) : ℕ := if a = b then 2 * a ! ^ 2 else a ! * b !

/-- Moyal-Magnus coefficient `μ₁(MV(a, b)) = ω₁(MV(a, b)) / σ(MV(a, b))` (`\eqref{omega1}`). -/
noncomputable def mu1MoyalV (a b : ℕ) : ℚ := omega1MoyalV a b / (sigmaMoyalV a b : ℚ)

/-- Reduced Moyal-Magnus coefficient `ω₁(MTabc(a, b, c))` (`\eqref{M3T!}`). -/
noncomputable def omega1MoyalT (a b c : ℕ) : ℚ := moyalIntegrandCoeff a b c

/-- Moyal-Magnus coefficient `μ₁(MTabc(a, b, c)) = ω₁ / σ(graphMTabc a b c)` (`\eqref{omega1}`). -/
noncomputable def mu1MoyalT (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : ℚ :=
  omega1MoyalT a b c / ((graphMTabc a b c ha hb hc).symmetryFactor : ℚ)

theorem omega1MoyalL_eq_classical (a b : ℕ) :
    omega1MoyalL a b = magnusReducedCoeff graphF3L * (if Odd a ∧ Odd b then 1 else 0) := by
  rw [omega1MoyalL, magnusReducedCoeff_graphF3L]; split_ifs <;> norm_num

theorem omega1MoyalV_eq_classical (a b : ℕ) :
    omega1MoyalV a b = magnusReducedCoeff graphF3V * (if Odd a ∧ Odd b then 1 else 0) := by
  rw [omega1MoyalV, magnusReducedCoeff_graphF3V]; split_ifs <;> norm_num

theorem omega1MoyalL_eq_integrand (a b : ℕ) : omega1MoyalL a b = moyalIntegrandCoeff a b 0 := by
  simp [omega1MoyalL, moyalIntegrandCoeff_def]

theorem mu1MoyalV_eq_freed_diag (a : ℕ) :
    mu1MoyalV a a = (moyalIntegrandCoeff a 0 a / 2) / ((a ! * a ! : ℕ) : ℚ) := by
  simp only [mu1MoyalV, omega1MoyalV, sigmaMoyalV, ↓reduceIte, moyalIntegrandCoeff_def,
    show ¬ Odd 0 by decide, show Even 0 by decide]
  by_cases ha : Odd a
  · simp [ha]; ring
  · simp [ha]

theorem mu1MoyalV_eq_freed_offDiag {a b : ℕ} (hne : a ≠ b) :
    mu1MoyalV a b =
      (moyalIntegrandCoeff a 0 b / 2 + moyalIntegrandCoeff b 0 a / 2) / ((a ! * b ! : ℕ) : ℚ) := by
  simp only [mu1MoyalV, omega1MoyalV, sigmaMoyalV, hne, ↓reduceIte, moyalIntegrandCoeff_def,
    show ¬ Odd 0 by decide, show Even 0 by decide]
  by_cases ha : Odd a <;> by_cases hb : Odd b <;> simp [ha, hb]

theorem mu1MoyalT_eq_div_factorial (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    mu1MoyalT a b c ha hb hc = omega1MoyalT a b c / ((a ! * b ! * c ! : ℕ) : ℚ) := by
  rw [mu1MoyalT, symmetryFactor_graphMTabc]

/-- Two-loop Magnus-Moyal coefficients `\eqref{graphical.ME2}` for `MO`, `MR12`, `MR21`,
`ML(3, 1)`, and `MV(3, 1)`. -/
theorem moyal_twoLoop_coeffs :
    mu1MoyalT 1 1 2 Nat.one_pos Nat.one_pos (by decide) = 1 / 6 ∧
    mu1MoyalT 1 2 1 Nat.one_pos (by decide) Nat.one_pos = 1 / 12 ∧
    mu1MoyalT 2 1 1 (by decide) Nat.one_pos Nat.one_pos = 1 / 12 ∧
    mu1MoyalL 3 1 = 1 / 18 ∧ mu1MoyalV 3 1 = 1 / 36 := by
  simp only [mu1MoyalT_eq_div_factorial, omega1MoyalT, moyalIntegrandCoeff_def, mu1MoyalL,
    omega1MoyalL, mu1MoyalV, omega1MoyalV, sigmaMoyalV,
    show Odd 1 by decide, show Odd 3 by decide, show Even 2 by decide,
    show ¬ Odd 2 by decide, show ¬ Even 1 by decide]
  norm_num [Nat.factorial]

end MoyalMagnusThirdOrder

/-! ### 4. Asymmetric V-Graph Double-Counting Counterexample and Sharp Repair -/

section M3DescCounterexampleAndRepair

/-- Counterexample refuting the ordered `a ≠ b` factor-of-`2` sum in `QEMAGNUS.tex:1500-1523`
(`\eqref{M3.desc}`): summing `(1 / 12) * (2 / (a! * b!))` over ordered odd `(a, b) ∈ {(1, 3),
(3, 1)}` gives `1 / 18 ≠ 1 / 36`, contradicting `\eqref{graphical.ME2}` and
`\eqref{graphical.fuz3}`. -/
theorem m3_desc_asymmetric_v_doublecount_counterexample :
    (∑ p ∈ ({(1, 3), (3, 1)} : Finset (ℕ × ℕ)).filter
        (fun p ↦ Odd p.1 ∧ Odd p.2 ∧ p.1 ≠ p.2),
      (1 / 12 : ℚ) * (2 / ((p.1 ! * p.2 ! : ℕ) : ℚ))) = 1 / 18 ∧
    (1 / 18 : ℚ) ≠ mu1MoyalV 1 3 := by
  have h1 : (∑ p ∈ ({(1, 3), (3, 1)} : Finset (ℕ × ℕ)).filter
      (fun p ↦ Odd p.1 ∧ Odd p.2 ∧ p.1 ≠ p.2),
      (1 / 12 : ℚ) * (2 / ((p.1 ! * p.2 ! : ℕ) : ℚ))) = 1 / 18 := by
    rw [show ({(1, 3), (3, 1)} : Finset (ℕ × ℕ)).filter
        (fun p ↦ Odd p.1 ∧ Odd p.2 ∧ p.1 ≠ p.2) = {(1, 3), (3, 1)} by decide,
      Finset.sum_pair (by decide)]
    norm_num [Nat.factorial]
  have h2 : mu1MoyalV 1 3 = 1 / 36 := by
    simp only [mu1MoyalV, omega1MoyalV, sigmaMoyalV, show Odd 1 by decide, show Odd 3 by decide]
    norm_num [Nat.factorial]
  exact ⟨h1, by rw [h2]; norm_num⟩

/-- Sharp repair of `\eqref{M3.desc}`: summing `2 / (12 a! b!)` over unordered `a < b` equals
summing `1 / (12 a! b!)` over ordered `a ≠ b` at every loop order `a + b = 2 * n`, and each
unordered pair `{a, b}` (`a < b`) carries exact coefficient `1 / (6 a! b!) = mu1MoyalV a b`. -/
theorem m3_desc_asymmetric_v_repair (n : ℕ) :
    (∑ p ∈ (Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)).filter
        (fun p ↦ Odd p.1 ∧ Odd p.2 ∧ p.1 < p.2 ∧ p.1 + p.2 = 2 * n),
      (1 / 12 : ℚ) * (2 / ((p.1 ! * p.2 ! : ℕ) : ℚ))) =
    (∑ p ∈ (Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)).filter
        (fun p ↦ Odd p.1 ∧ Odd p.2 ∧ p.1 ≠ p.2 ∧ p.1 + p.2 = 2 * n),
      (1 / 12 : ℚ) * (1 / ((p.1 ! * p.2 ! : ℕ) : ℚ))) ∧
    (∀ a b : ℕ, Odd a → Odd b → a < b →
      (1 / 12 : ℚ) * (2 / ((a ! * b ! : ℕ) : ℚ)) = mu1MoyalV a b) := by
  constructor
  · let S := (Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)).filter
      (fun p ↦ Odd p.1 ∧ Odd p.2 ∧ p.1 ≠ p.2 ∧ p.1 + p.2 = 2 * n)
    have hsplit : S = S.filter (fun p ↦ p.1 < p.2) ∪ S.filter (fun p ↦ p.2 < p.1) := by
      ext ⟨a, b⟩; simp only [Finset.mem_union, Finset.mem_filter]; refine ⟨fun h ↦ ?_, ?_⟩
      · rcases lt_trichotomy a b with hlt | heq | hgt
        · exact Or.inl ⟨h, hlt⟩
        · exact absurd heq (Finset.mem_filter.mp h |>.2.2.2.1)
        · exact Or.inr ⟨h, hgt⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint (S.filter (fun p ↦ p.1 < p.2)) (S.filter (fun p ↦ p.2 < p.1)) := by
      rw [Finset.disjoint_filter]; intro ⟨a, b⟩ _ h1 h2; omega
    have hswap : (∑ p ∈ S.filter (fun p ↦ p.2 < p.1),
          (1 / 12 : ℚ) * (1 / ((p.1 ! * p.2 ! : ℕ) : ℚ))) =
        ∑ p ∈ S.filter (fun p ↦ p.1 < p.2),
          (1 / 12 : ℚ) * (1 / ((p.1 ! * p.2 ! : ℕ) : ℚ)) :=
      Finset.sum_nbij' Prod.swap Prod.swap
        (fun ⟨a, b⟩ h ↦ by
          simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Prod.fst_swap, Prod.snd_swap] at h ⊢
          exact ⟨⟨⟨h.1.1.2, h.1.1.1⟩, h.1.2.2.1, h.1.2.1, h.1.2.2.2.1.symm, by omega⟩, h.2⟩)
        (fun ⟨a, b⟩ h ↦ by
          simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Prod.fst_swap, Prod.snd_swap] at h ⊢
          exact ⟨⟨⟨h.1.1.2, h.1.1.1⟩, h.1.2.2.1, h.1.2.1, h.1.2.2.2.1.symm, by omega⟩, h.2⟩)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun ⟨a, b⟩ _ ↦ by dsimp [Prod.swap]; rw [mul_comm (b !)])
    have hfilt : S.filter (fun p ↦ p.1 < p.2) =
        (Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)).filter
          (fun p ↦ Odd p.1 ∧ Odd p.2 ∧ p.1 < p.2 ∧ p.1 + p.2 = 2 * n) := by
      ext ⟨a, b⟩; simp only [S, Finset.mem_filter]
      have := @ne_of_lt ℕ _ a b
      tauto
    change _ = ∑ p ∈ S, (1 / 12 : ℚ) * (1 / ((p.1 ! * p.2 ! : ℕ) : ℚ))
    rw [hsplit, Finset.sum_union hdisj, hswap, hfilt, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  · intro a b ha hb hlt
    simp only [mu1MoyalV, omega1MoyalV, sigmaMoyalV, ha, hb, and_self, ↓reduceIte, ne_of_lt hlt]
    ring

end M3DescCounterexampleAndRepair

/-! ### 5. Fuzzification Non-Commutativity Witness (`n = 3`) -/

section FuzzificationNonCommutativity

open MvPolynomial FormalStarSeries LinearMap

/-- The `ħ²` coefficient obtained by naively fuzzifying the classical third-order eikonal
`\eqref{graphical.fuz3}` (only `L` and `V` topologies, zero triangles). -/
noncomputable def fuzzifiedThirdOrderTwoLoopIntegrand {N : ℕ} (Pi : Matrix (Fin N) (Fin N) ℂ)
    (V₁ V₂ V₃ : MvPolynomial (Fin N) ℂ) : MvPolynomial (Fin N) ℂ :=
  (Complex.I / 2 : ℂ) ^ 2 • (
    ((1 / 3 : ℂ) / ((3 ! * 1 ! : ℕ) : ℂ)) •
      (triContract Pi 3 1 0 V₁ V₂ V₃ + triContract Pi 1 3 0 V₁ V₂ V₃) +
    ((1 / 6 : ℂ) / ((3 ! * 1 ! : ℕ) : ℂ)) •
      (triContract Pi 3 0 1 V₁ V₂ V₃ + triContract Pi 1 0 3 V₁ V₂ V₃ +
       triContract Pi 0 3 1 V₁ V₂ V₃ + triContract Pi 0 1 3 V₁ V₂ V₃))

private theorem totalDegree_iterDeriv_le {N : ℕ} :
    ∀ {m : ℕ} (I : Fin m → Fin N) (f : MvPolynomial (Fin N) ℂ),
      (iterDeriv (pderiv (R := ℂ) (σ := Fin N)) I f).totalDegree ≤ f.totalDegree - m
  | 0, _, f => by simp
  | m + 1, I, f => by
    rw [iterDeriv_succ_apply]
    calc (pderiv (I 0) (iterDeriv (pderiv (R := ℂ)) (fun k ↦ I k.succ) f)).totalDegree
        ≤ (iterDeriv (pderiv (R := ℂ)) (fun k ↦ I k.succ) f).totalDegree - 1 :=
          totalDegree_pderiv_le (I 0) _
      _ ≤ (f.totalDegree - m) - 1 :=
          Nat.sub_le_sub_right (totalDegree_iterDeriv_le (fun k ↦ I k.succ) f) 1
      _ = f.totalDegree - (m + 1) := by rw [Nat.sub_sub, Nat.add_comm]

private theorem iterDeriv_eq_zero_of_totalDegree_lt {N : ℕ} :
    ∀ {m : ℕ} (I : Fin m → Fin N) {f : MvPolynomial (Fin N) ℂ},
      f.totalDegree < m → iterDeriv (pderiv (R := ℂ) (σ := Fin N)) I f = 0
  | 0, _, _, h => by omega
  | m + 1, I, f, h => by
    rw [iterDeriv_succ_apply]
    have hdeg : (iterDeriv (pderiv (R := ℂ)) (fun k ↦ I k.succ) f).totalDegree ≤ 0 := by
      have := totalDegree_iterDeriv_le (fun k ↦ I k.succ) f; omega
    have hd0 : (iterDeriv (pderiv (R := ℂ)) (fun k ↦ I k.succ) f).degreeOf (I 0) < 1 := by
      have hle := MvPolynomial.degreeOf_le_totalDegree
        (iterDeriv (pderiv (R := ℂ)) (fun k ↦ I k.succ) f) (I 0); omega
    simpa only [Function.iterate_one] using MvPolynomial.iterate_pderiv_eq_zero_of_degreeOf_lt hd0

private theorem iterDeriv_comp_eq_zero_of_lt {N m n : ℕ} (I : Fin m → Fin N) (J : Fin n → Fin N)
    {f : MvPolynomial (Fin N) ℂ} (h : f.totalDegree < m + n) :
    iterDeriv (pderiv (R := ℂ) (σ := Fin N)) I (iterDeriv (pderiv (R := ℂ)) J f) = 0 := by
  rcases m with _ | m
  · rw [iterDeriv_zero_apply]; exact iterDeriv_eq_zero_of_totalDegree_lt J (by omega)
  · have hdeg : (iterDeriv (pderiv (R := ℂ)) J f).totalDegree < m + 1 := by
      have := totalDegree_iterDeriv_le J f; omega
    exact iterDeriv_eq_zero_of_totalDegree_lt I hdeg

private theorem triContract_eq_zero_of_bounds {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ)
    {a b c : ℕ} {V₁ V₂ V₃ : MvPolynomial (Fin N) ℂ}
    (h : V₁.totalDegree < a + c ∨ V₂.totalDegree < a + b ∨ V₃.totalDegree < b + c) :
    triContract W a b c V₁ V₂ V₃ = 0 := by
  rw [triContract_def, genTriContract_def]
  refine Finset.sum_eq_zero fun ia _ ↦ Finset.sum_eq_zero fun ib _ ↦
    Finset.sum_eq_zero fun ic _ ↦ ?_
  rcases h with h₁ | h₂ | h₃
  · rw [iterDeriv_comp_eq_zero_of_lt _ _ h₁, zero_mul, zero_mul, smul_zero]
  · rw [iterDeriv_comp_eq_zero_of_lt _ _ h₂, mul_zero, zero_mul, smul_zero]
  · rw [iterDeriv_comp_eq_zero_of_lt _ _ h₃, mul_zero, smul_zero]

private theorem iterDeriv_eq_zero_of_exists_kill {N : ℕ} :
    ∀ {m : ℕ} (I : Fin m → Fin N) (i : Fin N) (f : MvPolynomial (Fin N) ℂ),
      (∃ r, I r = i) → pderiv (R := ℂ) i f = 0 → iterDeriv (pderiv (R := ℂ)) I f = 0
  | 0, _, _, _, ⟨r, _⟩, _ => r.elim0
  | _ + 1, I, i, f, ⟨r, hr⟩, h0 => by
    rw [iterDeriv_succ_apply]
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
    · rw [hr]; change pderiv (R := ℂ) i (iterDeriv (pderiv (R := ℂ)) _ f) = 0
      rw [pderiv_iterDeriv, h0, map_zero]
    · change pderiv (I 0) (iterDeriv (pderiv (R := ℂ)) (fun k ↦ I k.succ) f) = 0
      rw [iterDeriv_eq_zero_of_exists_kill (fun k ↦ I k.succ) i f ⟨r', hr⟩ h0, map_zero]

private theorem iterDeriv_comm_pair {N : ℕ} :
    ∀ {m n : ℕ} (I : Fin m → Fin N) (J : Fin n → Fin N) (f : MvPolynomial (Fin N) ℂ),
      iterDeriv (pderiv (R := ℂ)) I (iterDeriv (pderiv (R := ℂ)) J f) =
        iterDeriv (pderiv (R := ℂ)) J (iterDeriv (pderiv (R := ℂ)) I f)
  | 0, _, _, _, _ => by simp only [iterDeriv_zero_apply]
  | _ + 1, _, I, J, f => by
    rw [iterDeriv_succ_apply, iterDeriv_succ_apply]
    change pderiv (R := ℂ) (I 0) (iterDeriv (pderiv (R := ℂ)) _
        (iterDeriv (pderiv (R := ℂ)) J f)) =
      iterDeriv (pderiv (R := ℂ)) J (pderiv (R := ℂ) (I 0) (iterDeriv (pderiv (R := ℂ)) _ f))
    rw [iterDeriv_comm_pair (fun k ↦ I k.succ) J f, pderiv_iterDeriv]

private theorem fin2_std_kill {m : ℕ} (Pi : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ x : Fin 2, Pi x x = 0) (u v : Fin 2) (hne : u ≠ v)
    (f : MvPolynomial (Fin 2) ℂ) (hk : pderiv (R := ℂ) v f = 0)
    (idx : Fin m → Fin 2 × Fin 2) (hidx : idx ≠ fun _ ↦ (u, v))
    (g : (Fin m → Fin 2 × Fin 2) → MvPolynomial (Fin 2) ℂ → MvPolynomial (Fin 2) ℂ)
    (hg : ∀ idx', g idx' 0 = 0) :
    (∏ r : Fin m, Pi (idx r).1 (idx r).2) •
      g idx (iterDeriv (pderiv (R := ℂ)) (fun r ↦ (idx r).1) f) = 0 := by
  obtain ⟨r, hr⟩ : ∃ r, idx r ≠ (u, v) := by by_contra h; push Not at h; exact hidx (funext h)
  rcases eq_or_ne (idx r).1 u with h1 | h1
  · have h2 : (idx r).2 = (idx r).1 := by
      revert hne hr h1
      rcases idx r with ⟨x, y⟩
      fin_cases u <;> fin_cases v <;> fin_cases x <;> fin_cases y <;> decide
    have hprod : (∏ s : Fin m, Pi (idx s).1 (idx s).2) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (by rw [h2, hdiag])
    rw [hprod, zero_smul]
  · have hv : (idx r).1 = v := by
      revert hne h1
      generalize (idx r).1 = x
      fin_cases u <;> fin_cases v <;> fin_cases x <;> decide
    rw [iterDeriv_eq_zero_of_exists_kill (fun s ↦ (idx s).1) v f ⟨r, hv⟩ hk, hg, smul_zero]

/-- Fuzzification non-commutativity witness at `n = 3`, `2` loops (`\eqref{eq:cd-fuzzification}`):
on `MvPolynomial (Fin 2) ℂ` with standard symplectic `Π = ![![0, 1], ![-1, 0]]`, the genuine 2-loop
Moyal Magnus integrand differs from the fuzzified classical 2-loop integrand at
`(V₁, V₂, V₃) = (x³, p², x p²)`. -/
theorem moyal_chi3_ne_fuzzification :
    let Pi : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![-1, 0]]
    let V₁ : MvPolynomial (Fin 2) ℂ := X 0 ^ 3
    let V₂ : MvPolynomial (Fin 2) ℂ := X 1 ^ 2
    let V₃ : MvPolynomial (Fin 2) ℂ := X 0 * X 1 ^ 2
    fuzzifiedThirdOrderTwoLoopIntegrand Pi V₁ V₂ V₃ = 0 ∧
    (thirdOrderMagnusIntegrand (moyalStarCoeffsN Pi) (-Complex.I) V₁ V₂ V₃).coeff 2 = C 1 ∧
    (thirdOrderMagnusIntegrand (moyalStarCoeffsN Pi) (-Complex.I) V₁ V₂ V₃).coeff 2 ≠
      fuzzifiedThirdOrderTwoLoopIntegrand Pi V₁ V₂ V₃ := by
  intro Pi V₁ V₂ V₃
  have hPi : Piᵀ = -Pi := by ext i j; fin_cases i <;> fin_cases j <;> simp [Pi]
  have hd1 : V₁.totalDegree ≤ 3 := by simp [V₁]
  have hd2 : V₂.totalDegree ≤ 2 := by simp [V₂]
  have hd3 : V₃.totalDegree ≤ 3 := by
    calc V₃.totalDegree ≤ (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ).totalDegree +
          (X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℂ).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 + 2 := Nat.add_le_add (by simp) (by simp)
      _ = 3 := rfl
  have hfuz : fuzzifiedThirdOrderTwoLoopIntegrand Pi V₁ V₂ V₃ = 0 := by
    rw [fuzzifiedThirdOrderTwoLoopIntegrand,
      triContract_eq_zero_of_bounds Pi (Or.inr (Or.inl (by omega))),
      triContract_eq_zero_of_bounds Pi (Or.inr (Or.inl (by omega))),
      triContract_eq_zero_of_bounds Pi (Or.inr (Or.inl (by omega))),
      triContract_eq_zero_of_bounds Pi (Or.inl (by omega)),
      triContract_eq_zero_of_bounds Pi (Or.inr (Or.inl (by omega))),
      triContract_eq_zero_of_bounds Pi (Or.inr (Or.inr (by omega)))]
    simp
  have hMO : triContract Pi 1 1 2 V₁ V₂ V₃ = C (-24) := by
    rw [triContract_def, genTriContract_def]
    have hdiag : ∀ x : Fin 2, Pi x x = 0 := fun x ↦ by fin_cases x <;> simp [Pi]
    have hV1_k : pderiv (R := ℂ) (1 : Fin 2) V₁ = 0 := by
      simp [V₁, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    have hV2_k : pderiv (R := ℂ) (0 : Fin 2) V₂ = 0 := by
      simp [V₂, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    rw [Finset.sum_eq_single (fun _ ↦ ((0 : Fin 2), (1 : Fin 2))),
      Finset.sum_eq_single (fun _ ↦ ((1 : Fin 2), (0 : Fin 2))),
      Finset.sum_eq_single (fun _ ↦ ((0 : Fin 2), (1 : Fin 2)))]
    · have hw : (∏ _ : Fin 1, Pi 0 1) * (∏ _ : Fin 1, Pi 1 0) * (∏ _ : Fin 2, Pi 0 1) =
          (-1 : ℂ) := by simp [Pi]
      have h1 : iterDeriv (pderiv (R := ℂ)) (fun _ : Fin 1 ↦ (0 : Fin 2))
          (iterDeriv (pderiv (R := ℂ)) (fun _ : Fin 2 ↦ (0 : Fin 2)) V₁) = C 6 := by
        simp [V₁, iterDeriv_succ_apply, pow_succ, map_ofNat]; norm_num
      have h2 : iterDeriv (pderiv (R := ℂ)) (fun _ : Fin 1 ↦ (1 : Fin 2))
          (iterDeriv (pderiv (R := ℂ)) (fun _ : Fin 1 ↦ (1 : Fin 2)) V₂) = C 2 := by
        simp [V₂, iterDeriv_succ_apply, sq, map_ofNat]; norm_num
      have h3 : iterDeriv (pderiv (R := ℂ)) (fun _ : Fin 1 ↦ (0 : Fin 2))
          (iterDeriv (pderiv (R := ℂ)) (fun _ : Fin 2 ↦ (1 : Fin 2)) V₃) = C 2 := by
        simp [V₃, iterDeriv_succ_apply, sq, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
          map_ofNat]; norm_num
      rw [hw, h1, h2, h3, Algebra.smul_def, MvPolynomial.algebraMap_eq, ← map_mul, ← map_mul,
        ← map_mul]; norm_num
    · intro ic _ hic
      have h0 := fin2_std_kill Pi hdiag 0 1 (by decide) V₁ hV1_k ic hic
        (fun idx' t ↦ iterDeriv (pderiv (R := ℂ)) (fun _ : Fin 1 ↦ (0 : Fin 2)) t *
          iterDeriv (pderiv (R := ℂ)) (fun _ : Fin 1 ↦ (1 : Fin 2))
            (iterDeriv (pderiv (R := ℂ)) (fun _ : Fin 1 ↦ (1 : Fin 2)) V₂) *
          iterDeriv (pderiv (R := ℂ)) (fun _ : Fin 1 ↦ (0 : Fin 2))
            (iterDeriv (pderiv (R := ℂ)) (fun r ↦ (idx' r).2) V₃))
        (fun _ ↦ by simp)
      rw [mul_smul, h0, smul_zero]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · intro ib _ hib
      refine Finset.sum_eq_zero fun ic _ ↦ ?_
      have h0 := fin2_std_kill Pi hdiag 1 0 (by decide) V₂ hV2_k ib hib
        (fun idx' t ↦ iterDeriv (pderiv (R := ℂ)) (fun _ : Fin 1 ↦ (0 : Fin 2))
            (iterDeriv (pderiv (R := ℂ)) (fun r ↦ (ic r).1) V₁) *
          iterDeriv (pderiv (R := ℂ)) (fun _ : Fin 1 ↦ (1 : Fin 2)) t *
          iterDeriv (pderiv (R := ℂ)) (fun r ↦ (idx' r).2)
            (iterDeriv (pderiv (R := ℂ)) (fun r ↦ (ic r).2) V₃))
        (fun _ ↦ by simp)
      rw [mul_right_comm, mul_smul, h0, smul_zero]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · intro ia _ hia
      refine Finset.sum_eq_zero fun ib _ ↦ Finset.sum_eq_zero fun ic _ ↦ ?_
      have h0 := fin2_std_kill Pi hdiag 0 1 (by decide) V₁ hV1_k ia hia
        (fun idx' t ↦ iterDeriv (pderiv (R := ℂ)) (fun r ↦ (ic r).1) t *
          iterDeriv (pderiv (R := ℂ)) (fun r ↦ (idx' r).2)
            (iterDeriv (pderiv (R := ℂ)) (fun r ↦ (ib r).1) V₂) *
          iterDeriv (pderiv (R := ℂ)) (fun r ↦ (ib r).2)
            (iterDeriv (pderiv (R := ℂ)) (fun r ↦ (ic r).2) V₃))
        (fun _ ↦ by simp)
      rw [iterDeriv_comm_pair (fun r ↦ (ic r).1)] at h0
      rw [show ((∏ r : Fin 1, Pi (ia r).1 (ia r).2) * (∏ r : Fin 1, Pi (ib r).1 (ib r).2) *
          (∏ r : Fin 2, Pi (ic r).1 (ic r).2)) =
          ((∏ r : Fin 1, Pi (ib r).1 (ib r).2) * (∏ r : Fin 2, Pi (ic r).1 (ic r).2)) *
          (∏ r : Fin 1, Pi (ia r).1 (ia r).2) by ring, mul_smul, h0, smul_zero]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have hgen : (thirdOrderMagnusIntegrand (moyalStarCoeffsN Pi) (-Complex.I) V₁ V₂ V₃).coeff 2 =
      C 1 := by
    change (thirdOrderMagnusIntegrand (moyalStarCoeffsN Pi) (-Complex.I) V₁ V₂ V₃).coeff (2 * 1) =
      C 1
    rw [moyalThirdOrderIntegrand_coeff_even hPi V₁ V₂ V₃ 1]
    have hkill : ∀ a ∈ Finset.range 5, ∀ b ∈ Finset.range 5, ∀ c ∈ Finset.range 5,
        (a, b, c) ≠ (1, 1, 2) → (if a + b + c = 4 then
          ((moyalIntegrandCoeff a b c : ℂ) / ((a ! * b ! * c ! : ℕ) : ℂ)) •
            triContract Pi a b c V₁ V₂ V₃ else 0) = 0 := by
      intro a _ b _ c _ hne; split_ifs with hsum
      · by_cases hbd : 3 < a + c ∨ 2 < a + b ∨ 3 < b + c
        · have hbd' : V₁.totalDegree < a + c ∨ V₂.totalDegree < a + b ∨ V₃.totalDegree < b + c := by
            rcases hbd with h | h | h
            · exact Or.inl (by omega)
            · exact Or.inr (Or.inl (by omega))
            · exact Or.inr (Or.inr (by omega))
          rw [triContract_eq_zero_of_bounds Pi hbd', smul_zero]
        · exfalso; apply hne; ext <;> dsimp <;> omega
      · rfl
    rw [Finset.sum_eq_single 1, Finset.sum_eq_single 1, Finset.sum_eq_single 2]
    · simp only [↓reduceIte, moyalIntegrandCoeff_def, show Odd 1 by decide, show Even 2 by decide,
        and_self, hMO, Algebra.smul_def, MvPolynomial.algebraMap_eq, ← map_mul]
      congr 1; rw [div_pow, Complex.I_sq]; norm_num [Nat.factorial]
    · exact fun c hc hne ↦ hkill 1 (by decide) 1 (by decide) c hc (by intro h; simp_all)
    · exact fun h ↦ (h (by decide)).elim
    · exact fun b hb hne ↦ Finset.sum_eq_zero fun c hc ↦
        hkill 1 (by decide) b hb c hc (by intro h; simp_all)
    · exact fun h ↦ (h (by decide)).elim
    · exact fun a ha hne ↦ Finset.sum_eq_zero fun b hb ↦ Finset.sum_eq_zero fun c hc ↦
        hkill a ha b hb c hc (by intro h; simp_all)
    · exact fun h ↦ (h (by decide)).elim
  refine ⟨hfuz, hgen, ?_⟩
  rw [hfuz, hgen]
  intro h
  have h1 := MvPolynomial.C_injective (R := ℂ) (σ := Fin 2) (h.trans (map_zero C).symm)
  norm_num at h1

end FuzzificationNonCommutativity

end Papers.arxiv_2512_23100

end
