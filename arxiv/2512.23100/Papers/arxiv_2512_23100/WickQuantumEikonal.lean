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
public import Papers.arxiv_2512_23100.MoyalQuantumEikonal

import Mathlib.Tactic.FieldSimp
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Wick Quantum Eikonal: All-Loop Third-Order Expansion and Magnus-Wick Coefficients

Formalizes `\Sec{QEMAGNUS.WICK}` (`QEMAGNUS.tex:2091-3424`) of Joon-Hwi Kim, *Phase Space
Formulation of S-matrix* (`arXiv:2512.23100v1`), under standard Lean axioms:
- Multivariate Wick star product `wickStarCoeffsN`, Poisson tensor `wickPoissonTensor`
  (`\eqref{W-to-Pi}`), and all-order deformed Poisson bracket (`\eqref{spbW}`,
  `\eqref{graphical.Wick}`, `\eqref{decomp}`);
- Second-order Wick eikonal integrand and exact all-loop fuzzification (`\eqref{graphical.schi2W}`);
- All-loop third-order Wick Magnus expansion into `L`, `V`, `Vr`, and acyclic triangle sectors
  (`\eqref{graphical.Tdemo-res}`, `\eqref{graphical.Tdemo-feyn}`, `\eqref{W3}`, `\eqref{W3!}`);
- One-loop `n = 3` Wick fuzzification non-commutativity witness (`\eqref{WE.primary}`);
- All-`n` tree bicoloring sign rule and descendant invariance (`QEMAGNUS.tex:3393-3408`).
-/

public section

open scoped Nat Matrix

namespace Papers.arxiv_2512_23100

/-! ### 1. Multivariate Wick Star Product and Deformed Poisson Bracket -/

section WickBracket
open MvPolynomial FormalStarSeries LinearMap

/-- Multivariate Wick star-product cochains `exp(ħ · ∂_I W^{IJ} ∂_J)` on `MvPolynomial (Fin N) ℂ`
(`\eqref{starW}`). -/
noncomputable def wickStarCoeffsN {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) :
    ℕ → MvPolynomial (Fin N) ℂ →ₗ[ℂ] MvPolynomial (Fin N) ℂ →ₗ[ℂ] MvPolynomial (Fin N) ℂ :=
  multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin N)) W
theorem wickStarCoeffsN_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) :
    wickStarCoeffsN W = multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin N)) W := by rfl
instance instFactIsStarProductCoeffsWickN {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) :
    Fact (IsStarProductCoeffs (wickStarCoeffsN W)) := instFactIsStarProductCoeffsMultivarPDeriv W

/-- Poisson tensor `Π = (1 / i)(W - Wᵀ) = (-i)(W - Wᵀ)` induced by `W` (`\eqref{W-to-Pi}`). -/
noncomputable def wickPoissonTensor {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ := (-Complex.I) • (W - Wᵀ)
theorem wickPoissonTensor_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) :
    wickPoissonTensor W = (-Complex.I) • (W - Wᵀ) := by rfl

/-- The Wick-induced Poisson tensor is skew-symmetric (`Πᵀ = -Π`). -/
theorem wickPoissonTensor_skew {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) :
    (wickPoissonTensor W)ᵀ = -wickPoissonTensor W := by
  rw [wickPoissonTensor_def, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_transpose, ← smul_neg, neg_sub]

/-- All-order `ħ^ℓ` coefficient of the Wick deformed Poisson bracket (`\eqref{spbW}`,
`\eqref{graphical.Wick}`). -/
theorem wickStar_deformedPoissonBracket_coeff {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (ℓ : ℕ)
    (f g : MvPolynomial (Fin N) ℂ) :
    (deformedPoissonBracket (wickStarCoeffsN W) (-Complex.I)
        (constLinear (wickStarCoeffsN W) f) (constLinear (wickStarCoeffsN W) g)).coeff ℓ =
      ((-Complex.I) / ((ℓ + 1)! : ℂ)) •
        (bidiffContract W (ℓ + 1) f g - bidiffContract Wᵀ (ℓ + 1) f g) := by
  have hcomm : (constLinear (wickStarCoeffsN W) f * constLinear (wickStarCoeffsN W) g -
      constLinear (wickStarCoeffsN W) g * constLinear (wickStarCoeffsN W) f).coeff (ℓ + 1) =
      multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin N)) W (ℓ + 1) f g -
        multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin N)) Wᵀ (ℓ + 1) f g :=
    coeff_succ_constLinear_commutator_multivarExpStarCoeffs
      (pderiv (R := ℂ) (σ := Fin N)) W ℓ f g
  rw [← coeff_succ_formalParam_mul ℓ, formalParam_mul_deformedPoissonBracket,
    FormalStarSeries.coeff_smul, hcomm, multivarExpStarCoeffs_pderiv_eq,
    multivarExpStarCoeffs_pderiv_eq, ← smul_sub, smul_smul, div_eq_mul_inv]

/-- Classical limit `ħ = 0` (`ℓ = 0`) of the Wick deformed Poisson bracket reproduces
`Π = (-i)(W - Wᵀ)` (`\eqref{W-to-Pi}`, `\eqref{decomp}`). -/
theorem wickStar_deformedPoissonBracket_coeff_zero {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ)
    (f g : MvPolynomial (Fin N) ℂ) :
    (deformedPoissonBracket (wickStarCoeffsN W) (-Complex.I)
        (constLinear (wickStarCoeffsN W) f) (constLinear (wickStarCoeffsN W) g)).coeff 0 =
      bidiffContract (wickPoissonTensor W) 1 f g := by
  rw [wickStar_deformedPoissonBracket_coeff, zero_add, Nat.factorial_one, Nat.cast_one, div_one,
    bidiffContract_one, bidiffContract_one, bidiffContract_one, wickPoissonTensor_def,
    ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul,
      ← sub_smul, smul_smul]
end WickBracket

/-! ### 2. Second-Order Wick Eikonal and Exact Fuzzification -/

section WickSecondOrder
open MvPolynomial FormalStarSeries LinearMap

/-- Second-order quantum Magnus integrand `(1 / 2) {V₁, V₂}^⋆` in `FormalStarSeries c`. -/
noncomputable def secondOrderMagnusIntegrand {R P : Type*} [CommRing R] [Algebra ℚ R] [CommRing P]
    [Algebra R P] (c : ℕ → P →ₗ[R] P →ₗ[R] P) [Fact (IsStarProductCoeffs c)]
    (κ : R) (V₁ V₂ : P) : FormalStarSeries c :=
  algebraMap ℚ R (1 / 2 : ℚ) • deformedPoissonBracket c κ (constLinear c V₁) (constLinear c V₂)
theorem secondOrderMagnusIntegrand_def {R P : Type*} [CommRing R] [Algebra ℚ R] [CommRing P]
    [Algebra R P] (c : ℕ → P →ₗ[R] P →ₗ[R] P) [Fact (IsStarProductCoeffs c)]
    (κ : R) (V₁ V₂ : P) :
    secondOrderMagnusIntegrand c κ V₁ V₂ =
      algebraMap ℚ R (1 / 2 : ℚ) •
        deformedPoissonBracket c κ (constLinear c V₁) (constLinear c V₂) := by rfl

/-- Exact all-loop second-order Wick eikonal integrand (`\eqref{graphical.schi2W}`):
`χ^⋆_(2) = Fuz(χ_(2))` at every loop order `ℓ`. -/
theorem wickSecondOrderIntegrand_coeff {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (ℓ : ℕ)
    (V₁ V₂ : MvPolynomial (Fin N) ℂ) :
    (secondOrderMagnusIntegrand (wickStarCoeffsN W) (-Complex.I) V₁ V₂).coeff ℓ =
      ((-Complex.I) / (2 * ((ℓ + 1)! : ℂ))) •
        (bidiffContract W (ℓ + 1) V₁ V₂ - bidiffContract Wᵀ (ℓ + 1) V₁ V₂) := by
  rw [secondOrderMagnusIntegrand_def, FormalStarSeries.coeff_smul,
    wickStar_deformedPoissonBracket_coeff, smul_smul]
  congr 1; rw [eq_ratCast]; push_cast; ring
end WickSecondOrder

/-! ### 3. All-Loop Third-Order Wick Magnus Expansion -/

section WickThirdOrder
open MvPolynomial FormalStarSeries LinearMap

/-- Wightman tensor assigned to a bichrome edge: `red ↦ W`, `blue ↦ Wᵀ`. -/
def wickEdgeMatrix {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) :
    EdgeColor → Matrix (Fin N) (Fin N) ℂ | .red => W | .blue => Wᵀ
theorem wickEdgeMatrix_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) :
    wickEdgeMatrix W = fun | .red => W | .blue => Wᵀ := by rfl
@[simp, grind =] theorem wickEdgeMatrix_red {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) :
    wickEdgeMatrix W .red = W := by rfl
@[simp, grind =] theorem wickEdgeMatrix_blue {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) :
    wickEdgeMatrix W .blue = Wᵀ := by rfl

/-- Bicoloring sign: `+1` for `red`, `-1` for `blue`. -/
def edgeColorSign : EdgeColor → ℚ | .red => 1 | .blue => -1
theorem edgeColorSign_def : edgeColorSign = fun | .red => 1 | .blue => -1 := by rfl
@[simp, grind =] theorem edgeColorSign_red : edgeColorSign .red = 1 := by rfl
@[simp, grind =] theorem edgeColorSign_blue : edgeColorSign .blue = -1 := by rfl

/-- Three-vertex bichrome contraction with edge colors `(c_a, c_b, c_c)` and multiplicities
`(a, b, c)` on edges `(1←2, 2←3, 1←3)`. -/
noncomputable def coloredTriContract {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ)
    (c_a c_b c_c : EdgeColor) (a b c : ℕ) (f₁ f₂ f₃ : MvPolynomial (Fin N) ℂ) :
    MvPolynomial (Fin N) ℂ :=
  genTriContract (wickEdgeMatrix W c_a) (wickEdgeMatrix W c_b) (wickEdgeMatrix W c_c)
    a b c f₁ f₂ f₃
theorem coloredTriContract_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ)
    (c_a c_b c_c : EdgeColor) (a b c : ℕ) (f₁ f₂ f₃ : MvPolynomial (Fin N) ℂ) :
    coloredTriContract W c_a c_b c_c a b c f₁ f₂ f₃ =
      genTriContract (wickEdgeMatrix W c_a) (wickEdgeMatrix W c_b) (wickEdgeMatrix W c_c)
        a b c f₁ f₂ f₃ := by rfl

/-- Reduced Magnus-Wick coefficient `ω₂` on the linear chain `ML(a, b)` (`\eqref{W3L!}`). -/
noncomputable def omega2WickL (c_a c_b : EdgeColor) : ℚ :=
  (1 / 3 : ℚ) * edgeColorSign c_a * edgeColorSign c_b
theorem omega2WickL_def (c_a c_b : EdgeColor) :
    omega2WickL c_a c_b = (1 / 3 : ℚ) * edgeColorSign c_a * edgeColorSign c_b := by rfl

/-- Reduced Magnus-Wick coefficient `ω₂` on `MV(a, b)` and `MVr(a, b)` (`\eqref{W3V!}`). -/
noncomputable def omega2WickV (c₁ c₂ : EdgeColor) : ℚ :=
  (1 / 6 : ℚ) * edgeColorSign c₁ * edgeColorSign c₂
theorem omega2WickV_def (c₁ c₂ : EdgeColor) :
    omega2WickV c₁ c₂ = (1 / 6 : ℚ) * edgeColorSign c₁ * edgeColorSign c₂ := by rfl

/-- Reduced Magnus-Wick coefficient `ω₂` on the colored 3-vertex triangle `MT(a, b, c)`
(`\eqref{W3T!}`): `1/3` monochrome, `-1/6` acyclic heterochrome, `0` cyclic. -/
noncomputable def omega2WickT (c_a c_b c_c : EdgeColor) : ℚ :=
  if c_a = c_b ∧ c_b = c_c then 1 / 3
  else if (c_a, c_b, c_c) = (.red, .red, .blue) ∨ (c_a, c_b, c_c) = (.blue, .blue, .red) then 0
  else -1 / 6
theorem omega2WickT_def (c_a c_b c_c : EdgeColor) :
    omega2WickT c_a c_b c_c =
      if c_a = c_b ∧ c_b = c_c then 1 / 3
      else if (c_a, c_b, c_c) = (.red, .red, .blue) ∨ (c_a, c_b, c_c) = (.blue, .blue, .red) then 0
      else -1 / 6 := by rfl

/-- `omega2WickT` vanishes iff the operator-ordering digraph `→_O` has a directed cycle. -/
theorem omega2WickT_eq_zero_iff_not_acyclic (c_a c_b c_c : EdgeColor) :
    omega2WickT c_a c_b c_c = 0 ↔ ¬ (triangleOpDir c_a c_b c_c).IsAcyclic := by
  rw [triangleOpDir_isAcyclic_iff]
  cases c_a <;> cases c_b <;> cases c_c <;> simp [omega2WickT_def]

/-- Monochrome triangle colorings carry `ω₂ = +1 / 3` (`\eqref{W3T!}`). -/
theorem omega2WickT_monochrome {c_a c_b c_c : EdgeColor} (h : c_a = c_b ∧ c_b = c_c) :
    omega2WickT c_a c_b c_c = 1 / 3 := by simp [omega2WickT_def, h]

/-- The `4` acyclic heterochrome triangle colorings carry `ω₂ = -1 / 6` (`\eqref{W3T!}`). -/
theorem omega2WickT_heterochrome_acyclic {c_a c_b c_c : EdgeColor}
    (hacyc : (triangleOpDir c_a c_b c_c).IsAcyclic) (hhet : ¬ (c_a = c_b ∧ c_b = c_c)) :
    omega2WickT c_a c_b c_c = -1 / 6 := by
  rw [triangleOpDir_isAcyclic_iff] at hacyc
  cases c_a <;> cases c_b <;> cases c_c <;> simp_all [omega2WickT_def]

/-- The `6` acyclic triangle colorings (`Tabcp`, `Tabcm`, `Tabc1`–`Tabc4`). -/
def acyclicTriangleColorings : Finset (EdgeColor × EdgeColor × EdgeColor) :=
  {(.red, .red, .red), (.blue, .blue, .blue),
   (.red, .blue, .red), (.blue, .red, .red), (.red, .blue, .blue), (.blue, .red, .blue)}
theorem acyclicTriangleColorings_def :
    acyclicTriangleColorings = {(.red, .red, .red), (.blue, .blue, .blue), (.red, .blue, .red),
      (.blue, .red, .red), (.red, .blue, .blue), (.blue, .red, .blue)} := by rfl
theorem mem_acyclicTriangleColorings_iff (col : EdgeColor × EdgeColor × EdgeColor) :
    col ∈ acyclicTriangleColorings ↔ (triangleOpDir col.1 col.2.1 col.2.2).IsAcyclic := by
  rw [triangleOpDir_isAcyclic_iff]; rcases col with ⟨c_a, c_b, c_c⟩
  cases c_a <;> cases c_b <;> cases c_c <;> simp [acyclicTriangleColorings_def]
theorem card_acyclicTriangleColorings : acyclicTriangleColorings.card = 6 := by decide
private noncomputable def wickPairSum {N : ℕ} (ℓ : ℕ) (w : EdgeColor → EdgeColor → ℚ)
    (F : EdgeColor → EdgeColor → ℕ → ℕ → MvPolynomial (Fin N) ℂ) : MvPolynomial (Fin N) ℂ :=
  ∑ a ∈ Finset.Icc 1 (ℓ + 1), ∑ b ∈ Finset.Icc 1 (ℓ + 1), if a + b = ℓ + 2 then
    ∑ c₁ : EdgeColor, ∑ c₂ : EdgeColor,
      ((1 / Complex.I ^ 2) * ((w c₁ c₂ : ℂ) / ((a ! * b ! : ℕ) : ℂ))) • F c₁ c₂ a b else 0
private noncomputable def wickTriSum {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (ℓ : ℕ)
    (w : EdgeColor → EdgeColor → EdgeColor → ℚ) (V₁ V₂ V₃ : MvPolynomial (Fin N) ℂ) :
    MvPolynomial (Fin N) ℂ :=
  ∑ a ∈ Finset.Icc 1 ℓ, ∑ b ∈ Finset.Icc 1 ℓ, ∑ c ∈ Finset.Icc 1 ℓ, if a + b + c = ℓ + 2 then
    ∑ c_a : EdgeColor, ∑ c_b : EdgeColor, ∑ c_c : EdgeColor,
      ((1 / Complex.I ^ 2) * ((w c_a c_b c_c : ℂ) / ((a ! * b ! * c ! : ℕ) : ℂ))) •
        coloredTriContract W c_a c_b c_c a b c V₁ V₂ V₃ else 0

/-- Linear-chain (`L`) sector of the `ℓ`-loop third-order Wick Magnus integrand. -/
noncomputable def wickThirdOrderL {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (ℓ : ℕ)
    (V₁ V₂ V₃ : MvPolynomial (Fin N) ℂ) : MvPolynomial (Fin N) ℂ :=
  wickPairSum ℓ omega2WickL fun c_a c_b a b ↦ coloredTriContract W c_a c_b .red a b 0 V₁ V₂ V₃

theorem wickThirdOrderL_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (ℓ : ℕ)
    (V₁ V₂ V₃ : MvPolynomial (Fin N) ℂ) :
    wickThirdOrderL W ℓ V₁ V₂ V₃ = ∑ a ∈ Finset.Icc 1 (ℓ + 1), ∑ b ∈ Finset.Icc 1 (ℓ + 1),
      if a + b = ℓ + 2 then ∑ c_a : EdgeColor, ∑ c_b : EdgeColor,
        ((1 / Complex.I ^ 2) * ((omega2WickL c_a c_b : ℂ) / ((a ! * b ! : ℕ) : ℂ))) •
          coloredTriContract W c_a c_b .red a b 0 V₁ V₂ V₃ else 0 := by rfl

/-- Left-sink V-graph (`V`) sector of the `ℓ`-loop third-order Wick Magnus integrand. -/
noncomputable def wickThirdOrderV {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (ℓ : ℕ)
    (V₁ V₂ V₃ : MvPolynomial (Fin N) ℂ) : MvPolynomial (Fin N) ℂ :=
  wickPairSum ℓ omega2WickV fun c_a c_c a c ↦ coloredTriContract W c_a .red c_c a 0 c V₁ V₂ V₃

theorem wickThirdOrderV_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (ℓ : ℕ)
    (V₁ V₂ V₃ : MvPolynomial (Fin N) ℂ) :
    wickThirdOrderV W ℓ V₁ V₂ V₃ = ∑ a ∈ Finset.Icc 1 (ℓ + 1), ∑ c ∈ Finset.Icc 1 (ℓ + 1),
      if a + c = ℓ + 2 then ∑ c_a : EdgeColor, ∑ c_c : EdgeColor,
        ((1 / Complex.I ^ 2) * ((omega2WickV c_a c_c : ℂ) / ((a ! * c ! : ℕ) : ℂ))) •
          coloredTriContract W c_a .red c_c a 0 c V₁ V₂ V₃ else 0 := by rfl

/-- Right-source reversed V-graph (`Vr`) sector of the `ℓ`-loop third-order Wick integrand. -/
noncomputable def wickThirdOrderVr {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (ℓ : ℕ)
    (V₁ V₂ V₃ : MvPolynomial (Fin N) ℂ) : MvPolynomial (Fin N) ℂ :=
  wickPairSum ℓ omega2WickV fun c_b c_c b c ↦ coloredTriContract W .red c_b c_c 0 b c V₁ V₂ V₃

theorem wickThirdOrderVr_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (ℓ : ℕ)
    (V₁ V₂ V₃ : MvPolynomial (Fin N) ℂ) :
    wickThirdOrderVr W ℓ V₁ V₂ V₃ = ∑ b ∈ Finset.Icc 1 (ℓ + 1), ∑ c ∈ Finset.Icc 1 (ℓ + 1),
      if b + c = ℓ + 2 then ∑ c_b : EdgeColor, ∑ c_c : EdgeColor,
        ((1 / Complex.I ^ 2) * ((omega2WickV c_b c_c : ℂ) / ((b ! * c ! : ℕ) : ℂ))) •
          coloredTriContract W .red c_b c_c 0 b c V₁ V₂ V₃ else 0 := by rfl

/-- Triangle (`T`) sector of the `ℓ`-loop third-order Wick Magnus integrand (`a, b, c ≥ 1`). -/
noncomputable def wickThirdOrderT {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (ℓ : ℕ)
    (V₁ V₂ V₃ : MvPolynomial (Fin N) ℂ) : MvPolynomial (Fin N) ℂ :=
  wickTriSum W ℓ omega2WickT V₁ V₂ V₃

theorem wickThirdOrderT_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (ℓ : ℕ)
    (V₁ V₂ V₃ : MvPolynomial (Fin N) ℂ) :
    wickThirdOrderT W ℓ V₁ V₂ V₃ =
      ∑ a ∈ Finset.Icc 1 ℓ, ∑ b ∈ Finset.Icc 1 ℓ, ∑ c ∈ Finset.Icc 1 ℓ, if a + b + c = ℓ + 2 then
        ∑ c_a : EdgeColor, ∑ c_b : EdgeColor, ∑ c_c : EdgeColor,
          ((1 / Complex.I ^ 2) * ((omega2WickT c_a c_b c_c : ℂ) / ((a ! * b ! * c ! : ℕ) : ℂ))) •
            coloredTriContract W c_a c_b c_c a b c V₁ V₂ V₃ else 0 := by rfl
private lemma genTriContract_zero_a {N : ℕ} (Wa Wa' Wb Wc : Matrix (Fin N) (Fin N) ℂ) (b c : ℕ)
    (f₁ f₂ f₃ : MvPolynomial (Fin N) ℂ) :
    genTriContract Wa Wb Wc 0 b c f₁ f₂ f₃ = genTriContract Wa' Wb Wc 0 b c f₁ f₂ f₃ := by
  simp only [genTriContract_def, Fintype.sum_unique, Fin.prod_univ_zero, one_mul,
    iterDeriv_zero_apply]
private lemma genTriContract_zero_b {N : ℕ} (Wa Wb Wb' Wc : Matrix (Fin N) (Fin N) ℂ) (a c : ℕ)
    (f₁ f₂ f₃ : MvPolynomial (Fin N) ℂ) :
    genTriContract Wa Wb Wc a 0 c f₁ f₂ f₃ = genTriContract Wa Wb' Wc a 0 c f₁ f₂ f₃ := by
  simp only [genTriContract_def, Fintype.sum_unique, Fin.prod_univ_zero, mul_one,
    iterDeriv_zero_apply]
private lemma genTriContract_zero_c {N : ℕ} (Wa Wb Wc Wc' : Matrix (Fin N) (Fin N) ℂ) (a b : ℕ)
    (f₁ f₂ f₃ : MvPolynomial (Fin N) ℂ) :
    genTriContract Wa Wb Wc a b 0 f₁ f₂ f₃ = genTriContract Wa Wb Wc' a b 0 f₁ f₂ f₃ := by
  simp only [genTriContract_def, Fintype.sum_unique, Fin.prod_univ_zero, mul_one,
    iterDeriv_zero_apply]
private lemma sum_edgeColor_eq_sub {α : Type*} [AddCommGroup α] [Module ℂ α] (F : EdgeColor → α) :
    F .red - F .blue = ∑ c : EdgeColor, (edgeColorSign c : ℂ) • F c := by
  rw [show (Finset.univ : Finset EdgeColor) = {.red, .blue} by decide, Finset.sum_pair (by decide)]
  simp [edgeColorSign_def, sub_eq_add_neg]
private lemma sum_colors_range_swap {α : Type*} [AddCommMonoid α] (m : ℕ)
    (F : EdgeColor → EdgeColor → ℕ → α) :
    (∑ c₁ : EdgeColor, ∑ c₂ : EdgeColor, ∑ r ∈ Finset.range (m + 2), F c₁ c₂ r) =
      ∑ r ∈ Finset.range (m + 2), ∑ c₁ : EdgeColor, ∑ c₂ : EdgeColor, F c₁ c₂ r := by
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
private lemma sum_range_succ_succ_split {α : Type*} [AddCommMonoid α] (m : ℕ) (F : ℕ → α) :
    ∑ r ∈ Finset.range (m + 2), F r = F 0 + (∑ r ∈ Finset.Icc 1 m, F r) + F (m + 1) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : ∑ r ∈ Finset.range m, F (r + 1) = ∑ r ∈ Finset.Icc 1 m, F r :=
    Finset.sum_nbij' (· + 1) (· - 1)
      (fun _ hr ↦ by rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega)
      (fun _ hr ↦ by rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega)
      (fun _ _ ↦ by omega) (fun _ hr ↦ by rw [Finset.mem_Icc] at hr; omega) (fun _ _ ↦ rfl)
  rw [hmid]; ac_rfl
private lemma wick_choose_factor {p q r : ℕ} (hr : r ≤ p) :
    ((-Complex.I / (p ! : ℂ)) * (-Complex.I / (q ! : ℂ))) * (p.choose r : ℂ) =
      (1 / Complex.I ^ 2) * (((r ! * q ! * (p - r)! : ℕ) : ℂ)⁻¹) := by
  have hne : (p ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hne2 : ((r ! * (p - r)! : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  have hc : ((p.choose r : ℂ) * ((r ! * (p - r)! : ℕ) : ℂ)) = (p ! : ℂ) := by
    have h := Nat.choose_mul_factorial_mul_factorial hr; rw [mul_assoc] at h; exact_mod_cast h
  have hfac : (p.choose r : ℂ) / (p ! : ℂ) = ((r ! * (p - r)! : ℕ) : ℂ)⁻¹ := by
    field_simp; linear_combination hc
  have hi : (-Complex.I) * (-Complex.I) = 1 / Complex.I ^ 2 := by
    rw [neg_mul_neg, ← sq, Complex.I_sq]; norm_num
  calc ((-Complex.I / (p ! : ℂ)) * (-Complex.I / (q ! : ℂ))) * (p.choose r : ℂ)
      = ((-Complex.I) * (-Complex.I)) * ((p.choose r : ℂ) / (p ! : ℂ)) * (q ! : ℂ)⁻¹ := by ring
    _ = (1 / Complex.I ^ 2) * (((r ! * q ! * (p - r)! : ℕ) : ℂ)⁻¹) := by
        rw [hi, hfac]; push_cast; ring
private lemma smul_wickPairSum {N : ℕ} (ℓ : ℕ) (k : ℚ) (w w' : EdgeColor → EdgeColor → ℚ)
    (hw : ∀ c₁ c₂, k * w c₁ c₂ = w' c₁ c₂)
    (F : EdgeColor → EdgeColor → ℕ → ℕ → MvPolynomial (Fin N) ℂ) :
    (k : ℂ) • wickPairSum ℓ w F = wickPairSum ℓ w' F := by
  rw [wickPairSum, wickPairSum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  split_ifs
  · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun c₁ _ ↦ ?_; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
    rw [smul_smul]; congr 1
    have hwc : (k : ℂ) * (w c₁ c₂ : ℂ) = (w' c₁ c₂ : ℂ) := by exact_mod_cast hw c₁ c₂
    rw [← hwc]; ring
  · simp
private lemma smul_add_wickTriSum {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (ℓ : ℕ) (k : ℚ)
    (w₁ w₂ w : EdgeColor → EdgeColor → EdgeColor → ℚ)
    (hw : ∀ c_a c_b c_c, k * (w₁ c_a c_b c_c + w₂ c_a c_b c_c) = w c_a c_b c_c)
    (V₁ V₂ V₃ : MvPolynomial (Fin N) ℂ) :
    (k : ℂ) • (wickTriSum W ℓ w₁ V₁ V₂ V₃ + wickTriSum W ℓ w₂ V₁ V₂ V₃) =
      wickTriSum W ℓ w V₁ V₂ V₃ := by
  rw [wickTriSum, wickTriSum, wickTriSum, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  split_ifs
  · rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c_a _ ↦ ?_; rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c_b _ ↦ ?_; rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c_c _ ↦ ?_
    rw [← add_smul, smul_smul]; congr 1
    have hwc : (k : ℂ) * ((w₁ c_a c_b c_c : ℂ) + (w₂ c_a c_b c_c : ℂ)) = (w c_a c_b c_c : ℂ) := by
      exact_mod_cast hw c_a c_b c_c
    rw [← hwc]; ring
  · simp
private lemma coeff_constLinear_mul_constLinear' {R P : Type*} [CommRing R] [CommRing P]
    [Algebra R P] (c : ℕ → P →ₗ[R] P →ₗ[R] P)
    (a b : P) (n : ℕ) : (constLinear c a * constLinear c b).coeff n = c n a b := by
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
private lemma coeff_deformedPoissonBracket_left {R P : Type*} [CommRing R] [CommRing P]
    [Algebra R P] (c : ℕ → P →ₗ[R] P →ₗ[R] P) [Fact (IsStarProductCoeffs c)]
    (κ : R) (a : P) (B : FormalStarSeries c) (ℓ : ℕ) :
    (deformedPoissonBracket c κ (constLinear c a) B).coeff ℓ =
      ∑ ms ∈ Finset.antidiagonal ℓ, (deformedPoissonBracket c κ (constLinear c a)
        (constLinear c (B.coeff ms.2))).coeff ms.1 := by
  rw [← coeff_succ_formalParam_mul ℓ, formalParam_mul_deformedPoissonBracket,
    FormalStarSeries.coeff_smul, FormalStarSeries.coeff_sub, FormalStarSeries.coeff_mul,
    FormalStarSeries.coeff_mul]
  have hc0 : ∀ x y : P, c 0 x y = x * y := (Fact.out : IsStarProductCoeffs c).coeff_zero_apply
  have hterm : ∀ m s : ℕ,
      (deformedPoissonBracket c κ (constLinear c a) (constLinear c (B.coeff s))).coeff m =
        κ • (c (m + 1) a (B.coeff s) - c (m + 1) (B.coeff s) a) := fun m s ↦ by
    rw [← coeff_succ_formalParam_mul m, formalParam_mul_deformedPoissonBracket,
      FormalStarSeries.coeff_smul, FormalStarSeries.coeff_sub,
      coeff_constLinear_mul_constLinear', coeff_constLinear_mul_constLinear']
  simp_rw [hterm, ← Finset.smul_sum]; congr 1
  have h1 : (∑ ij ∈ Finset.antidiagonal (ℓ + 1), ∑ uv ∈ Finset.antidiagonal ij.2,
      c ij.1 ((constLinear c a).coeff uv.1) (B.coeff uv.2)) =
      ∑ ij ∈ Finset.antidiagonal (ℓ + 1), c ij.1 a (B.coeff ij.2) :=
    Finset.sum_congr rfl fun ij _ ↦ by
      rw [Finset.sum_eq_single (0, ij.2)]
      · simp
      · rintro ⟨_ | u, v⟩ huv hne
        · rw [Finset.mem_antidiagonal, zero_add] at huv; exact (hne (Prod.ext rfl huv)).elim
        · simp
      · exact fun h ↦ (h (Finset.mem_antidiagonal.mpr (zero_add ij.2))).elim
  have h2 : (∑ ij ∈ Finset.antidiagonal (ℓ + 1), ∑ uv ∈ Finset.antidiagonal ij.2,
      c ij.1 (B.coeff uv.1) ((constLinear c a).coeff uv.2)) =
      ∑ ij ∈ Finset.antidiagonal (ℓ + 1), c ij.1 (B.coeff ij.2) a :=
    Finset.sum_congr rfl fun ij _ ↦ by
      rw [Finset.sum_eq_single (ij.2, 0)]
      · simp
      · rintro ⟨u, _ | v⟩ huv hne
        · rw [Finset.mem_antidiagonal, add_zero] at huv; exact (hne (Prod.ext huv rfl)).elim
        · simp
      · exact fun h ↦ (h (Finset.mem_antidiagonal.mpr (add_zero ij.2))).elim
  rw [h1, h2, ← Finset.sum_sub_distrib, Finset.Nat.sum_antidiagonal_succ]
  simp only [hc0, mul_comm a, sub_self, zero_add]
private lemma coeff_deformedPoissonBracket_right {R P : Type*} [CommRing R] [CommRing P]
    [Algebra R P] (c : ℕ → P →ₗ[R] P →ₗ[R] P) [Fact (IsStarProductCoeffs c)]
    (κ : R) (A : FormalStarSeries c) (b : P) (ℓ : ℕ) :
    (deformedPoissonBracket c κ A (constLinear c b)).coeff ℓ =
      ∑ ms ∈ Finset.antidiagonal ℓ, (deformedPoissonBracket c κ (constLinear c (A.coeff ms.2))
        (constLinear c b)).coeff ms.1 := by
  rw [deformedPoissonBracket_skew, FormalStarSeries.coeff_neg,
    coeff_deformedPoissonBracket_left, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [← FormalStarSeries.coeff_neg, ← deformedPoissonBracket_skew]
private lemma sum_antidiagonal_eq_Icc_pair {α : Type*} [AddCommMonoid α] (ℓ : ℕ) (F : ℕ → ℕ → α) :
    (∑ ms ∈ Finset.antidiagonal ℓ, F (ms.1 + 1) (ms.2 + 1)) =
      ∑ a ∈ Finset.Icc 1 (ℓ + 1), ∑ b ∈ Finset.Icc 1 (ℓ + 1),
        if a + b = ℓ + 2 then F a b else 0 := by
  simp only [← Finset.sum_filter, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun ms ↦ ⟨ms.1 + 1, ms.2 + 1⟩) (fun ab ↦ (ab.1 - 1, ab.2 - 1))
    (fun ⟨m, s⟩ h ↦ by
      simp only [Finset.mem_antidiagonal, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter]
        at h ⊢; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩)
    (fun ⟨a, b⟩ h ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_antidiagonal]
        at h ⊢; omega)
    (fun ⟨_, _⟩ _ ↦ by ext <;> rfl)
    (fun ⟨a, b⟩ h ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at h
      exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega)))
    (fun _ _ ↦ rfl)
private lemma sum_antidiagonal_swap_eq_Icc_pair {α : Type*} [AddCommMonoid α] (ℓ : ℕ)
    (F : ℕ → ℕ → α) :
    (∑ ms ∈ Finset.antidiagonal ℓ, F (ms.2 + 1) (ms.1 + 1)) =
      ∑ a ∈ Finset.Icc 1 (ℓ + 1), ∑ b ∈ Finset.Icc 1 (ℓ + 1),
        if a + b = ℓ + 2 then F a b else 0 := by
  rw [← sum_antidiagonal_eq_Icc_pair]
  exact Finset.sum_nbij' Prod.swap Prod.swap
    (fun ⟨_, _⟩ h ↦ by rw [Finset.mem_antidiagonal] at h ⊢; dsimp; omega)
    (fun ⟨_, _⟩ h ↦ by rw [Finset.mem_antidiagonal] at h ⊢; dsimp; omega)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
private lemma sum_antidiagonal_Icc_right {α : Type*} [AddCommMonoid α] (ℓ : ℕ)
    (F : ℕ → ℕ → ℕ → α) :
    (∑ ms ∈ Finset.antidiagonal ℓ, ∑ r ∈ Finset.Icc 1 ms.1, F r (ms.2 + 1) (ms.1 + 1 - r)) =
      ∑ a ∈ Finset.Icc 1 ℓ, ∑ b ∈ Finset.Icc 1 ℓ, ∑ c ∈ Finset.Icc 1 ℓ,
        if a + b + c = ℓ + 2 then F a b c else 0 := by
  simp only [← Finset.sum_filter, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x ↦ ⟨x.2, x.1.2 + 1, x.1.1 + 1 - x.2⟩)
    (fun y ↦ ⟨(y.1 + y.2.2 - 1, y.2.1 - 1), y.1⟩)
    (fun ⟨⟨m, s⟩, r⟩ hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_Icc, Finset.mem_filter]
        at hx ⊢; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩)
    (fun ⟨a, b, c⟩ hy ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_antidiagonal]
        at hy ⊢; exact ⟨by omega, by omega, by omega⟩)
    (fun ⟨⟨m, s⟩, r⟩ hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_Icc] at hx
      exact Sigma.ext (Prod.ext (by dsimp; omega) rfl) (heq_of_eq rfl))
    (fun ⟨a, b, c⟩ hy ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hy
      exact Sigma.ext rfl (heq_of_eq (Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega)))))
    (fun _ _ ↦ rfl)
private lemma sum_antidiagonal_Icc_left {α : Type*} [AddCommMonoid α] (ℓ : ℕ)
    (F : ℕ → ℕ → ℕ → α) :
    (∑ ms ∈ Finset.antidiagonal ℓ, ∑ r ∈ Finset.Icc 1 ms.1, F (ms.2 + 1) (ms.1 + 1 - r) r) =
      ∑ a ∈ Finset.Icc 1 ℓ, ∑ b ∈ Finset.Icc 1 ℓ, ∑ c ∈ Finset.Icc 1 ℓ,
        if a + b + c = ℓ + 2 then F a b c else 0 := by
  rw [sum_antidiagonal_Icc_right ℓ (fun c a b ↦ F a b c), Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [show c + a + b = a + b + c by omega]
private lemma wick_choose_color_factor {m s r : ℕ} (hr : r ≤ m + 1) (c₁ c₂ : EdgeColor) :
    ((-Complex.I) / ((m + 1)! : ℂ)) * ((-Complex.I) / ((s + 1)! : ℂ)) *
        ((edgeColorSign c₁ : ℂ) * ((edgeColorSign c₂ : ℂ) * ((m + 1).choose r : ℂ))) =
      (1 / Complex.I ^ 2) *
        (((edgeColorSign c₁ * edgeColorSign c₂ : ℚ) : ℂ) /
          ((r ! * (s + 1)! * (m + 1 - r)! : ℕ) : ℂ)) := by
  have hfac := wick_choose_factor (q := s + 1) hr
  calc ((-Complex.I) / ((m + 1)! : ℂ)) * ((-Complex.I) / ((s + 1)! : ℂ)) *
          ((edgeColorSign c₁ : ℂ) * ((edgeColorSign c₂ : ℂ) * ((m + 1).choose r : ℂ)))
      = (((-Complex.I / ((m + 1)! : ℂ)) * (-Complex.I / ((s + 1)! : ℂ))) *
          ((m + 1).choose r : ℂ)) * ((edgeColorSign c₁ : ℂ) * (edgeColorSign c₂ : ℂ)) := by ring
    _ = (1 / Complex.I ^ 2) * (((edgeColorSign c₁ * edgeColorSign c₂ : ℚ) : ℂ) /
          ((r ! * (s + 1)! * (m + 1 - r)! : ℕ) : ℂ)) := by
          rw [hfac, div_eq_mul_inv]; push_cast; ring
private lemma coeff_wick_nested_right {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ)
    (V₁ V₂ V₃ : MvPolynomial (Fin N) ℂ) (ℓ : ℕ) :
    (deformedPoissonBracket (wickStarCoeffsN W) (-Complex.I) (constLinear _ V₁)
        (deformedPoissonBracket (wickStarCoeffsN W) (-Complex.I) (constLinear _ V₂)
          (constLinear _ V₃))).coeff ℓ =
      wickPairSum ℓ (fun c₁ c₂ ↦ edgeColorSign c₁ * edgeColorSign c₂)
        (fun c_b c_c b c ↦ coloredTriContract W .red c_b c_c 0 b c V₁ V₂ V₃) +
      wickTriSum W ℓ (fun c_a c_b c_c ↦
        if c_a = c_c then edgeColorSign c_a * edgeColorSign c_b else 0) V₁ V₂ V₃ +
      wickPairSum ℓ (fun c₁ c₂ ↦ edgeColorSign c₁ * edgeColorSign c₂)
        (fun c_a c_b a b ↦ coloredTriContract W c_a c_b .red a b 0 V₁ V₂ V₃) := by
  let fVr (b c : ℕ) := ∑ c_b : EdgeColor, ∑ c_c : EdgeColor, ((1 / Complex.I ^ 2) *
    (((edgeColorSign c_b * edgeColorSign c_c : ℚ) : ℂ) / ((b ! * c ! : ℕ) : ℂ))) •
    coloredTriContract W .red c_b c_c 0 b c V₁ V₂ V₃
  let fTr (a b c : ℕ) := ∑ c_a : EdgeColor, ∑ c_b : EdgeColor, ∑ c_c : EdgeColor,
    ((1 / Complex.I ^ 2) *
      ((((if c_a = c_c then edgeColorSign c_a * edgeColorSign c_b else 0) : ℚ) : ℂ) /
        ((a ! * b ! * c ! : ℕ) : ℂ))) • coloredTriContract W c_a c_b c_c a b c V₁ V₂ V₃
  let fL (a b : ℕ) := ∑ c_a : EdgeColor, ∑ c_b : EdgeColor, ((1 / Complex.I ^ 2) *
    (((edgeColorSign c_a * edgeColorSign c_b : ℚ) : ℂ) / ((a ! * b ! : ℕ) : ℂ))) •
    coloredTriContract W c_a c_b .red a b 0 V₁ V₂ V₃
  rw [coeff_deformedPoissonBracket_left]
  trans (∑ ms ∈ Finset.antidiagonal ℓ, (fVr (ms.2 + 1) (ms.1 + 1) +
      (∑ r ∈ Finset.Icc 1 ms.1, fTr r (ms.2 + 1) (ms.1 + 1 - r)) + fL (ms.1 + 1) (ms.2 + 1)))
  · refine Finset.sum_congr rfl fun ⟨m, s⟩ _ ↦ ?_; dsimp only [fVr, fTr, fL]
    rw [wickStar_deformedPoissonBracket_coeff, wickStar_deformedPoissonBracket_coeff]
    have hsub2 : bidiffContract W (s + 1) V₂ V₃ - bidiffContract Wᵀ (s + 1) V₂ V₃ =
        ∑ c_b : EdgeColor, (edgeColorSign c_b : ℂ) •
          bidiffContract (wickEdgeMatrix W c_b) (s + 1) V₂ V₃ :=
      sum_edgeColor_eq_sub fun c_b ↦ bidiffContract (wickEdgeMatrix W c_b) (s + 1) V₂ V₃
    rw [hsub2, map_smul, map_smul, ← smul_sub, smul_smul]
    have hsub1 : bidiffContract W (m + 1) V₁ (∑ c_b : EdgeColor, (edgeColorSign c_b : ℂ) •
          bidiffContract (wickEdgeMatrix W c_b) (s + 1) V₂ V₃) -
        bidiffContract Wᵀ (m + 1) V₁ (∑ c_b : EdgeColor, (edgeColorSign c_b : ℂ) •
          bidiffContract (wickEdgeMatrix W c_b) (s + 1) V₂ V₃) =
        ∑ c_a : EdgeColor, (edgeColorSign c_a : ℂ) • ∑ c_b : EdgeColor, (edgeColorSign c_b : ℂ) •
          bidiffContract (wickEdgeMatrix W c_a) (m + 1) V₁
            (bidiffContract (wickEdgeMatrix W c_b) (s + 1) V₂ V₃) :=
      (sum_edgeColor_eq_sub fun c_a ↦ bidiffContract (wickEdgeMatrix W c_a) (m + 1) V₁ _).trans <|
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [map_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ map_smul _ _ _
    rw [hsub1]; simp_rw [genTriContract_bubblePop_right, Finset.smul_sum, smul_smul]
    rw [sum_colors_range_swap m]
    trans (∑ r ∈ Finset.range (m + 2), ∑ c_a : EdgeColor, ∑ c_b : EdgeColor, ((1 / Complex.I ^ 2) *
        (((edgeColorSign c_a * edgeColorSign c_b : ℚ) : ℂ) /
          ((r ! * (s + 1)! * (m + 1 - r)! : ℕ) : ℂ))) •
        coloredTriContract W c_a c_b c_a r (s + 1) (m + 1 - r) V₁ V₂ V₃)
    · exact Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun c_a _ ↦
        Finset.sum_congr rfl fun c_b _ ↦ by
          rw [coloredTriContract_def,
            wick_choose_color_factor (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
    rw [sum_range_succ_succ_split m]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c_b _ ↦ Finset.sum_congr rfl fun c_c _ ↦ ?_
      simp only [Nat.factorial_zero, one_mul, Nat.sub_zero, coloredTriContract_def]
      rw [genTriContract_zero_a (wickEdgeMatrix W c_c) (wickEdgeMatrix W .red)]
      congr 1; push_cast; ring
    · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun c_a _ ↦
        Finset.sum_congr rfl fun _ _ ↦ ?_
      symm; rw [Finset.sum_eq_single c_a]
      · simp
      · intro _ _ hne; simp [Ne.symm hne]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · refine Finset.sum_congr rfl fun c_a _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      simp only [Nat.sub_self, Nat.factorial_zero, mul_one, coloredTriContract_def]
      rw [genTriContract_zero_c _ _ (wickEdgeMatrix W c_a) (wickEdgeMatrix W .red)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, wickPairSum, wickTriSum, wickPairSum]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (sum_antidiagonal_swap_eq_Icc_pair ℓ fVr) (sum_antidiagonal_Icc_right ℓ fTr))
    (sum_antidiagonal_eq_Icc_pair ℓ fL)
private lemma coeff_wick_nested_left {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ)
    (V₁ V₂ V₃ : MvPolynomial (Fin N) ℂ) (ℓ : ℕ) :
    (deformedPoissonBracket (wickStarCoeffsN W) (-Complex.I)
        (deformedPoissonBracket (wickStarCoeffsN W) (-Complex.I) (constLinear _ V₁)
          (constLinear _ V₂)) (constLinear _ V₃)).coeff ℓ =
      wickPairSum ℓ (fun c₁ c₂ ↦ edgeColorSign c₁ * edgeColorSign c₂)
        (fun c_a c_b a b ↦ coloredTriContract W c_a c_b .red a b 0 V₁ V₂ V₃) +
      wickTriSum W ℓ (fun c_a c_b c_c ↦
        if c_b = c_c then edgeColorSign c_a * edgeColorSign c_c else 0) V₁ V₂ V₃ +
      wickPairSum ℓ (fun c₁ c₂ ↦ edgeColorSign c₁ * edgeColorSign c₂)
        (fun c_a c_c a c ↦ coloredTriContract W c_a .red c_c a 0 c V₁ V₂ V₃) := by
  let fL (a b : ℕ) := ∑ c_a : EdgeColor, ∑ c_b : EdgeColor, ((1 / Complex.I ^ 2) *
    (((edgeColorSign c_a * edgeColorSign c_b : ℚ) : ℂ) / ((a ! * b ! : ℕ) : ℂ))) •
    coloredTriContract W c_a c_b .red a b 0 V₁ V₂ V₃
  let fTl (a b c : ℕ) := ∑ c_a : EdgeColor, ∑ c_b : EdgeColor, ∑ c_c : EdgeColor,
    ((1 / Complex.I ^ 2) *
      ((((if c_b = c_c then edgeColorSign c_a * edgeColorSign c_c else 0) : ℚ) : ℂ) /
        ((a ! * b ! * c ! : ℕ) : ℂ))) • coloredTriContract W c_a c_b c_c a b c V₁ V₂ V₃
  let fV (a c : ℕ) := ∑ c_a : EdgeColor, ∑ c_c : EdgeColor, ((1 / Complex.I ^ 2) *
    (((edgeColorSign c_a * edgeColorSign c_c : ℚ) : ℂ) / ((a ! * c ! : ℕ) : ℂ))) •
    coloredTriContract W c_a .red c_c a 0 c V₁ V₂ V₃
  rw [coeff_deformedPoissonBracket_right]
  trans (∑ ms ∈ Finset.antidiagonal ℓ, (fL (ms.2 + 1) (ms.1 + 1) +
      (∑ r ∈ Finset.Icc 1 ms.1, fTl (ms.2 + 1) (ms.1 + 1 - r) r) + fV (ms.2 + 1) (ms.1 + 1)))
  · refine Finset.sum_congr rfl fun ⟨m, s⟩ _ ↦ ?_; dsimp only [fL, fTl, fV]
    rw [wickStar_deformedPoissonBracket_coeff, wickStar_deformedPoissonBracket_coeff]
    have hsub1 : bidiffContract W (s + 1) V₁ V₂ - bidiffContract Wᵀ (s + 1) V₁ V₂ =
        ∑ c_a : EdgeColor, (edgeColorSign c_a : ℂ) •
          bidiffContract (wickEdgeMatrix W c_a) (s + 1) V₁ V₂ :=
      sum_edgeColor_eq_sub fun c_a ↦ bidiffContract (wickEdgeMatrix W c_a) (s + 1) V₁ V₂
    rw [hsub1, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, ← smul_sub,
      smul_smul]
    have hsub2 : bidiffContract W (m + 1) (∑ c_a : EdgeColor, (edgeColorSign c_a : ℂ) •
          bidiffContract (wickEdgeMatrix W c_a) (s + 1) V₁ V₂) V₃ -
        bidiffContract Wᵀ (m + 1) (∑ c_a : EdgeColor, (edgeColorSign c_a : ℂ) •
          bidiffContract (wickEdgeMatrix W c_a) (s + 1) V₁ V₂) V₃ =
        ∑ c_c : EdgeColor, (edgeColorSign c_c : ℂ) • ∑ c_a : EdgeColor, (edgeColorSign c_a : ℂ) •
          bidiffContract (wickEdgeMatrix W c_c) (m + 1)
            (bidiffContract (wickEdgeMatrix W c_a) (s + 1) V₁ V₂) V₃ :=
      (sum_edgeColor_eq_sub fun c_c ↦ bidiffContract (wickEdgeMatrix W c_c) (m + 1) _ V₃).trans <|
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [map_sum, LinearMap.sum_apply]; congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, LinearMap.smul_apply]
    rw [hsub2]; simp_rw [genTriContract_bubblePop_left, Finset.smul_sum, smul_smul]
    rw [sum_colors_range_swap m]
    trans (∑ r ∈ Finset.range (m + 2), ∑ c_a : EdgeColor, ∑ c_c : EdgeColor, ((1 / Complex.I ^ 2) *
        (((edgeColorSign c_a * edgeColorSign c_c : ℚ) : ℂ) /
          (((s + 1)! * (m + 1 - r)! * r ! : ℕ) : ℂ))) •
        coloredTriContract W c_a c_c c_c (s + 1) (m + 1 - r) r V₁ V₂ V₃)
    · refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c_a _ ↦ Finset.sum_congr rfl fun c_c _ ↦ ?_
      rw [coloredTriContract_def,
        wick_choose_color_factor (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
      congr 1; push_cast; ring
    rw [sum_range_succ_succ_split m]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun c_b _ ↦ ?_
      simp only [Nat.sub_zero, Nat.factorial_zero, mul_one, coloredTriContract_def]
      rw [genTriContract_zero_c _ _ (wickEdgeMatrix W c_b) (wickEdgeMatrix W .red)]
    · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c_c _ ↦ ?_
      symm; rw [Finset.sum_eq_single c_c]
      · simp
      · intro _ _ hne; simp [hne]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun c_c _ ↦ ?_
      simp only [Nat.sub_self, Nat.factorial_zero, mul_one, coloredTriContract_def]
      rw [genTriContract_zero_b _ (wickEdgeMatrix W c_c) (wickEdgeMatrix W .red)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, wickPairSum, wickTriSum, wickPairSum]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (sum_antidiagonal_swap_eq_Icc_pair ℓ fL) (sum_antidiagonal_Icc_left ℓ fTl))
    (sum_antidiagonal_swap_eq_Icc_pair ℓ fV)

/-- Exact all-loop third-order Wick Magnus expansion (`\eqref{W3}`, `\eqref{W3!}`): at every loop
order `ℓ : ℕ`, the `ħ^ℓ` coefficient of `thirdOrderMagnusIntegrand (wickStarCoeffsN W) (-i)`
decomposes into the four disjoint sectors `L`, `V`, `Vr`, and `T`. -/
theorem wickThirdOrderIntegrand_coeff {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (ℓ : ℕ)
    (V₁ V₂ V₃ : MvPolynomial (Fin N) ℂ) :
    (thirdOrderMagnusIntegrand (wickStarCoeffsN W) (-Complex.I) V₁ V₂ V₃).coeff ℓ =
      wickThirdOrderL W ℓ V₁ V₂ V₃ + wickThirdOrderV W ℓ V₁ V₂ V₃ +
        wickThirdOrderVr W ℓ V₁ V₂ V₃ + wickThirdOrderT W ℓ V₁ V₂ V₃ := by
  rw [thirdOrderMagnusIntegrand_def, FormalStarSeries.coeff_smul, FormalStarSeries.coeff_add,
    coeff_wick_nested_right, coeff_wick_nested_left, eq_ratCast]
  set sL := wickPairSum ℓ (fun c₁ c₂ ↦ edgeColorSign c₁ * edgeColorSign c₂)
    (fun c_a c_b a b ↦ coloredTriContract W c_a c_b .red a b 0 V₁ V₂ V₃)
  set sV := wickPairSum ℓ (fun c₁ c₂ ↦ edgeColorSign c₁ * edgeColorSign c₂)
    (fun c_a c_c a c ↦ coloredTriContract W c_a .red c_c a 0 c V₁ V₂ V₃)
  set sVr := wickPairSum ℓ (fun c₁ c₂ ↦ edgeColorSign c₁ * edgeColorSign c₂)
    (fun c_b c_c b c ↦ coloredTriContract W .red c_b c_c 0 b c V₁ V₂ V₃)
  set sTr := wickTriSum W ℓ (fun c_a c_b c_c ↦
    if c_a = c_c then edgeColorSign c_a * edgeColorSign c_b else 0) V₁ V₂ V₃
  set sTl := wickTriSum W ℓ (fun c_a c_b c_c ↦
    if c_b = c_c then edgeColorSign c_a * edgeColorSign c_c else 0) V₁ V₂ V₃
  have hrearr : ((1 / 6 : ℚ) : ℂ) • ((sVr + sTr + sL) + (sL + sTl + sV)) =
      ((1 / 3 : ℚ) : ℂ) • sL + ((1 / 6 : ℚ) : ℂ) • sV + ((1 / 6 : ℚ) : ℂ) • sVr +
        ((1 / 6 : ℚ) : ℂ) • (sTr + sTl) := by
    have h2 : ((1 / 6 : ℚ) : ℂ) • sL + ((1 / 6 : ℚ) : ℂ) • sL = ((1 / 3 : ℚ) : ℂ) • sL := by
      rw [← add_smul]; congr 1; push_cast; ring
    simp only [smul_add]; rw [← h2]; abel
  rw [hrearr]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · exact smul_wickPairSum ℓ (1 / 3) _ omega2WickL (fun _ _ ↦ by rw [omega2WickL_def]; ring) _
  · exact smul_wickPairSum ℓ (1 / 6) _ omega2WickV (fun _ _ ↦ by rw [omega2WickV_def]; ring) _
  · exact smul_wickPairSum ℓ (1 / 6) _ omega2WickV (fun _ _ ↦ by rw [omega2WickV_def]; ring) _
  · exact smul_add_wickTriSum W ℓ (1 / 6) _ _ omega2WickT (fun c_a c_b c_c ↦ by
      cases c_a <;> cases c_b <;> cases c_c <;> simp [omega2WickT_def, edgeColorSign_def] <;>
        norm_num) V₁ V₂ V₃

/-- The fuzzified classical third-order Wick integrand `Fuz(χ_(3))` at loop order `ℓ`
(`L + V + Vr` sectors, `\eqref{W3}`). -/
noncomputable def wickFuzzifiedThirdOrderIntegrand {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (ℓ : ℕ)
    (V₁ V₂ V₃ : MvPolynomial (Fin N) ℂ) : MvPolynomial (Fin N) ℂ :=
  wickThirdOrderL W ℓ V₁ V₂ V₃ + wickThirdOrderV W ℓ V₁ V₂ V₃ + wickThirdOrderVr W ℓ V₁ V₂ V₃
theorem wickFuzzifiedThirdOrderIntegrand_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (ℓ : ℕ)
    (V₁ V₂ V₃ : MvPolynomial (Fin N) ℂ) :
    wickFuzzifiedThirdOrderIntegrand W ℓ V₁ V₂ V₃ =
      wickThirdOrderL W ℓ V₁ V₂ V₃ + wickThirdOrderV W ℓ V₁ V₂ V₃ +
        wickThirdOrderVr W ℓ V₁ V₂ V₃ := by rfl

/-- Exact all-loop excess `χ^⋆_(3) - Fuz(χ_(3))` (`\eqref{WE.primary}` at `n = 3`): only the `6`
acyclic triangle colorings in `Mag²` contribute. -/
theorem wickThirdOrderIntegrand_sub_fuzzified {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (ℓ : ℕ)
    (V₁ V₂ V₃ : MvPolynomial (Fin N) ℂ) :
    (thirdOrderMagnusIntegrand (wickStarCoeffsN W) (-Complex.I) V₁ V₂ V₃).coeff ℓ -
        wickFuzzifiedThirdOrderIntegrand W ℓ V₁ V₂ V₃ =
      ∑ a ∈ Finset.Icc 1 ℓ, ∑ b ∈ Finset.Icc 1 ℓ, ∑ c ∈ Finset.Icc 1 ℓ,
        if a + b + c = ℓ + 2 then
          ∑ col ∈ acyclicTriangleColorings,
            ((1 / Complex.I ^ 2) *
              ((omega2WickT col.1 col.2.1 col.2.2 : ℂ) / ((a ! * b ! * c ! : ℕ) : ℂ))) •
              coloredTriContract W col.1 col.2.1 col.2.2 a b c V₁ V₂ V₃
        else 0 := by
  rw [wickThirdOrderIntegrand_coeff, wickFuzzifiedThirdOrderIntegrand_def, add_sub_cancel_left,
    wickThirdOrderT_def]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs
  · have hprod : (∑ c_a : EdgeColor, ∑ c_b : EdgeColor, ∑ c_c : EdgeColor, ((1 / Complex.I ^ 2) *
        ((omega2WickT c_a c_b c_c : ℂ) / ((a ! * b ! * c ! : ℕ) : ℂ))) •
        coloredTriContract W c_a c_b c_c a b c V₁ V₂ V₃) =
      ∑ col : EdgeColor × EdgeColor × EdgeColor, ((1 / Complex.I ^ 2) *
        ((omega2WickT col.1 col.2.1 col.2.2 : ℂ) / ((a ! * b ! * c ! : ℕ) : ℂ))) •
        coloredTriContract W col.1 col.2.1 col.2.2 a b c V₁ V₂ V₃ := by
      simp_rw [Fintype.sum_prod_type]
    rw [hprod]; symm
    refine Finset.sum_subset (Finset.subset_univ _) fun col _ hnot ↦ ?_
    have h0 : omega2WickT col.1 col.2.1 col.2.2 = 0 :=
      (omega2WickT_eq_zero_iff_not_acyclic _ _ _).mpr
        (mt (mem_acyclicTriangleColorings_iff col).mpr hnot)
    simp [h0]
  · rfl

/-- One-loop (`ℓ = 1`, `a = b = c = 1`) triangle demo (`\eqref{graphical.Tdemo-res}`,
`\eqref{graphical.Tdemo-feyn}`): monochrome triangles carry `1 / (3 i²)` and the `4` acyclic
heterochrome triangles carry `-1 / (6 i²)`. -/
theorem wick_oneLoop_triangle_demo {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ)
    (V₁ V₂ V₃ : MvPolynomial (Fin N) ℂ) :
    (thirdOrderMagnusIntegrand (wickStarCoeffsN W) (-Complex.I) V₁ V₂ V₃).coeff 1 -
        wickFuzzifiedThirdOrderIntegrand W 1 V₁ V₂ V₃ =
      (1 / (3 * Complex.I ^ 2)) •
          (coloredTriContract W .red .red .red 1 1 1 V₁ V₂ V₃ +
            coloredTriContract W .blue .blue .blue 1 1 1 V₁ V₂ V₃) -
        (1 / (6 * Complex.I ^ 2)) •
          (coloredTriContract W .red .blue .red 1 1 1 V₁ V₂ V₃ +
            coloredTriContract W .blue .red .red 1 1 1 V₁ V₂ V₃ +
            coloredTriContract W .red .blue .blue 1 1 1 V₁ V₂ V₃ +
            coloredTriContract W .blue .red .blue 1 1 1 V₁ V₂ V₃) := by
  rw [wickThirdOrderIntegrand_sub_fuzzified, show Finset.Icc 1 1 = {1} by decide]
  simp only [Finset.sum_singleton, Nat.reduceAdd, ↓reduceIte, Nat.factorial_one, mul_one,
    Nat.cast_one, div_one, acyclicTriangleColorings_def]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Prod.mk.injEq, reduceCtorEq, and_self, and_false, false_and, or_self, not_false_eq_true]
  simp only [omega2WickT_def, ↓reduceIte, reduceCtorEq, and_false, false_and, and_self,
    Prod.mk.injEq, or_self]
  push_cast
  have hp : (1 / Complex.I ^ 2) * (1 / 3 : ℂ) = 1 / (3 * Complex.I ^ 2) := by ring
  have hm : (1 / Complex.I ^ 2) * (-1 / 6 : ℂ) = -(1 / (6 * Complex.I ^ 2)) := by ring
  rw [hp, hm]; simp only [neg_smul, smul_add, sub_eq_add_neg]; abel

/-! ### 4. Wick Fuzzification Non-Commutativity Witness (`n = 3`, `ℓ = 1`) -/
private lemma wickPairSum_eq_zero {N : ℕ} (ℓ : ℕ) (w : EdgeColor → EdgeColor → ℚ)
    (F : EdgeColor → EdgeColor → ℕ → ℕ → MvPolynomial (Fin N) ℂ)
    (hF : ∀ a b, a + b = ℓ + 2 → ∀ c₁ c₂, F c₁ c₂ a b = 0) : wickPairSum ℓ w F = 0 :=
  Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
    split_ifs with h
    · exact Finset.sum_eq_zero fun c₁ _ ↦ Finset.sum_eq_zero fun c₂ _ ↦ by rw [hF a b h c₁ c₂,
      smul_zero]
    · rfl
private lemma totalDegree_iterDeriv_le' {N : ℕ} :
    ∀ {m : ℕ} (I : Fin m → Fin N) (f : MvPolynomial (Fin N) ℂ),
      (iterDeriv (pderiv (R := ℂ) (σ := Fin N)) I f).totalDegree ≤ f.totalDegree - m
  | 0, _, f => by simp
  | m + 1, I, f => by
    rw [iterDeriv_succ_apply]
    calc (pderiv (I 0) (iterDeriv (pderiv (R := ℂ)) (fun k ↦ I k.succ) f)).totalDegree
        ≤ (iterDeriv (pderiv (R := ℂ)) (fun k ↦ I k.succ) f).totalDegree - 1 :=
          totalDegree_pderiv_le (I 0) _
      _ ≤ (f.totalDegree - m) - 1 :=
          Nat.sub_le_sub_right (totalDegree_iterDeriv_le' (fun k ↦ I k.succ) f) 1
      _ = f.totalDegree - (m + 1) := by rw [Nat.sub_sub, Nat.add_comm]
private lemma iterDeriv_eq_zero_of_totalDegree_lt' {N : ℕ} :
    ∀ {m : ℕ} (I : Fin m → Fin N) {f : MvPolynomial (Fin N) ℂ},
      f.totalDegree < m → iterDeriv (pderiv (R := ℂ) (σ := Fin N)) I f = 0
  | 0, _, _, h => by omega
  | m + 1, I, f, h => by
    rw [iterDeriv_succ_apply]
    have hdeg := totalDegree_iterDeriv_le' (fun k ↦ I k.succ) f
    have hle := MvPolynomial.degreeOf_le_totalDegree
      (iterDeriv (pderiv (R := ℂ)) (fun k ↦ I k.succ) f) (I 0)
    simpa only [Function.iterate_one] using
      MvPolynomial.iterate_pderiv_eq_zero_of_degreeOf_lt (by omega : _ < 1)
private lemma iterDeriv_comp_eq_zero_of_lt' {N m n : ℕ} (I : Fin m → Fin N) (J : Fin n → Fin N)
    {f : MvPolynomial (Fin N) ℂ} (h : f.totalDegree < m + n) :
    iterDeriv (pderiv (R := ℂ) (σ := Fin N)) I (iterDeriv (pderiv (R := ℂ)) J f) = 0 := by
  rcases m with _ | m
  · rw [iterDeriv_zero_apply]; exact iterDeriv_eq_zero_of_totalDegree_lt' J (by omega)
  · have := totalDegree_iterDeriv_le' J f; exact iterDeriv_eq_zero_of_totalDegree_lt' I (by omega)
private lemma coloredTriContract_eq_zero_of_bounds {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ)
    (c_a c_b c_c : EdgeColor) {a b c : ℕ} {V₁ V₂ V₃ : MvPolynomial (Fin N) ℂ}
    (h : V₁.totalDegree < a + c ∨ V₂.totalDegree < a + b ∨ V₃.totalDegree < b + c) :
    coloredTriContract W c_a c_b c_c a b c V₁ V₂ V₃ = 0 := by
  rw [coloredTriContract_def, genTriContract_def]
  refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ ?_
  rcases h with h₁ | h₂ | h₃
  · rw [iterDeriv_comp_eq_zero_of_lt' _ _ h₁, zero_mul, zero_mul, smul_zero]
  · rw [iterDeriv_comp_eq_zero_of_lt' _ _ h₂, mul_zero, zero_mul, smul_zero]
  · rw [iterDeriv_comp_eq_zero_of_lt' _ _ h₃, mul_zero, smul_zero]
private lemma coloredTriContract_one_holo (c_a c_b c_c : EdgeColor) :
    coloredTriContract (Matrix.of ![![0, (1 : ℂ)], ![0, 0]]) c_a c_b c_c 1 1 1
      (X 0 ^ 2) (X 0 * X 1) (X 1 ^ 2) =
      if c_a = .red ∧ c_b = .red ∧ c_c = .red then C 4 else 0 := by
  set W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
  have h1 : ∀ c : EdgeColor, ∀ idx : Fin 1 → Fin 2 × Fin 2,
      (∏ r : Fin 1, wickEdgeMatrix W c (idx r).1 (idx r).2) =
        if idx 0 = (match c with | .red => (0, 1) | .blue => (1, 0)) then 1 else 0 := by
    intro c idx; rw [Fin.prod_univ_one]
    cases c <;> (rcases h : idx 0 with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [W])
  rw [coloredTriContract_def, genTriContract_def]
  let pa : Fin 1 → Fin 2 × Fin 2 := fun _ ↦ match c_a with | .red => (0, 1) | .blue => (1, 0)
  let pb : Fin 1 → Fin 2 × Fin 2 := fun _ ↦ match c_b with | .red => (0, 1) | .blue => (1, 0)
  let pc : Fin 1 → Fin 2 × Fin 2 := fun _ ↦ match c_c with | .red => (0, 1) | .blue => (1, 0)
  rw [Finset.sum_eq_single pa, Finset.sum_eq_single pb, Finset.sum_eq_single pc]
  · simp only [h1, pa, pb, pc, ↓reduceIte, mul_one, one_smul, iterDeriv_one_apply]
    cases c_a <;> cases c_b <;> cases c_c <;>
      simp [sq, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), map_ofNat]; norm_num
  · intro ic _ hic
    have hne : ic 0 ≠ pc 0 := fun h ↦ hic (funext fun r ↦ by fin_cases r; exact h)
    rw [h1 c_c ic, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero, zero_smul]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · intro ib _ hib
    refine Finset.sum_eq_zero fun ic _ ↦ ?_
    have hne : ib 0 ≠ pb 0 := fun h ↦ hib (funext fun r ↦ by fin_cases r; exact h)
    rw [h1 c_b ib, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero, zero_mul, zero_smul]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · intro ia _ hia
    refine Finset.sum_eq_zero fun ib _ ↦ Finset.sum_eq_zero fun ic _ ↦ ?_
    have hne : ia 0 ≠ pa 0 := fun h ↦ hia (funext fun r ↦ by fin_cases r; exact h)
    rw [h1 c_a ia, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul, zero_mul, zero_smul]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- Non-degenerate `n = 3`, one-loop (`ℓ = 1`) Wick fuzzification non-commutativity witness
(`\eqref{WE.primary}`): on `MvPolynomial (Fin 2) ℂ` with Wightman tensor `W = !![0, 1; 0, 0]` and
`(V₁, V₂, V₃) = (a², a \bar a, \bar a²)`, the fuzzified one-loop integrand vanishes while the true
one-loop third-order Wick Magnus integrand equals `C (-4 / 3) ≠ 0`. -/
theorem wick_chi3_ne_fuzzification :
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
    let V₁ : MvPolynomial (Fin 2) ℂ := X 0 ^ 2
    let V₂ : MvPolynomial (Fin 2) ℂ := X 0 * X 1
    let V₃ : MvPolynomial (Fin 2) ℂ := X 1 ^ 2
    wickFuzzifiedThirdOrderIntegrand W 1 V₁ V₂ V₃ = 0 ∧
    (thirdOrderMagnusIntegrand (wickStarCoeffsN W) (-Complex.I) V₁ V₂ V₃).coeff 1 =
      C (-4 / 3 : ℂ) ∧
    (thirdOrderMagnusIntegrand (wickStarCoeffsN W) (-Complex.I) V₁ V₂ V₃).coeff 1 ≠
      wickFuzzifiedThirdOrderIntegrand W 1 V₁ V₂ V₃ := by
  intro W V₁ V₂ V₃
  have hd1 : V₁.totalDegree ≤ 2 := by simp [V₁]
  have hd2 : V₂.totalDegree ≤ 2 :=
    calc V₂.totalDegree ≤ (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ).totalDegree +
          (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 + 1 := Nat.add_le_add (by simp) (by simp)
      _ = 2 := rfl
  have hd3 : V₃.totalDegree ≤ 2 := by simp [V₃]
  have hfuz : wickFuzzifiedThirdOrderIntegrand W 1 V₁ V₂ V₃ = 0 := by
    rw [wickFuzzifiedThirdOrderIntegrand_def, wickThirdOrderL, wickThirdOrderV, wickThirdOrderVr,
      wickPairSum_eq_zero 1 _ _ (fun a b h c_a c_b ↦
        coloredTriContract_eq_zero_of_bounds W c_a c_b .red (Or.inr (Or.inl (by omega)))),
      wickPairSum_eq_zero 1 _ _ (fun a c h c_a c_c ↦
        coloredTriContract_eq_zero_of_bounds W c_a .red c_c (Or.inl (by omega))),
      wickPairSum_eq_zero 1 _ _ (fun b c h c_b c_c ↦
        coloredTriContract_eq_zero_of_bounds W .red c_b c_c (Or.inr (Or.inr (by omega)))),
      add_zero, add_zero]
  have hgen : (thirdOrderMagnusIntegrand (wickStarCoeffsN W) (-Complex.I) V₁ V₂ V₃).coeff 1 =
      C (-4 / 3 : ℂ) := by
    have hdiff := wick_oneLoop_triangle_demo W V₁ V₂ V₃
    rw [hfuz, sub_zero] at hdiff; rw [hdiff]
    simp only [W, V₁, V₂, V₃, coloredTriContract_one_holo, ↓reduceIte, reduceCtorEq, and_self,
      and_false, false_and, add_zero, smul_zero, sub_zero]
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← map_mul, Complex.I_sq]; congr 1; ring
  refine ⟨hfuz, hgen, ?_⟩
  rw [hfuz, hgen]; intro h
  have h0 := MvPolynomial.C_injective (R := ℂ) (σ := Fin 2) (h.trans (map_zero C).symm)
  norm_num at h0
end WickThirdOrder

/-! ### 5. All-`n` Tree Bicoloring Sign Rule and Descendant Invariance -/

section TreeBicoloringSignRule

/-- Product of `edgeColorSign` over any finite edge set equals `(-1)^{n_-}`, where `n_-` is the
number of blue edges. -/
theorem prod_edgeColorSign_eq_neg_one_pow {α : Type*} (s : Finset α) (γ : α → EdgeColor) :
    (∏ e ∈ s, edgeColorSign (γ e)) = (-1 : ℚ) ^ (s.filter fun e ↦ γ e = .blue).card := by
  rw [← Finset.prod_filter_mul_prod_filter_not s (fun e ↦ γ e = .blue)]
  have hblue : (∏ e ∈ s.filter (fun e ↦ γ e = .blue), edgeColorSign (γ e)) =
      (-1 : ℚ) ^ (s.filter fun e ↦ γ e = .blue).card :=
    (Finset.prod_congr rfl fun e he ↦ by
      rw [(Finset.mem_filter.mp he).2, edgeColorSign_blue]).trans (Finset.prod_const _)
  have hred : (∏ e ∈ s.filter (fun e ↦ ¬ γ e = .blue), edgeColorSign (γ e)) = 1 :=
    Finset.prod_eq_one fun e he ↦ by
      cases hc : γ e with
      | red => rfl
      | blue => exact ((Finset.mem_filter.mp he).2 hc).elim
  rw [hblue, hred, mul_one]

/-- Algebraic expansion of `∏_{e ∈ s} (w_+ e - w_- e)` over all bicolorings `γ : s → EdgeColor`,
yielding exact sign `(-1)^{n_-(γ)}` (`QEMAGNUS.tex:3393-3399`). -/
theorem prod_sub_eq_sum_edgeColor {α R : Type*} [DecidableEq α] [CommRing R] [Algebra ℚ R]
    (s : Finset α) (wPlus wMinus : α → R) :
    (∏ e ∈ s, (wPlus e - wMinus e)) =
      ∑ γ : s → EdgeColor,
        algebraMap ℚ R ((-1 : ℚ) ^ (Finset.univ.filter fun e : s ↦ γ e = .blue).card) *
          ∏ e : s, match γ e with | .red => wPlus e.1 | .blue => wMinus e.1 := by
  have hterm : ∀ e : s, wPlus e.1 - wMinus e.1 = ∑ c : EdgeColor,
      algebraMap ℚ R (edgeColorSign c) *
        (match c with | .red => wPlus e.1 | .blue => wMinus e.1) := fun e ↦ by
    rw [show (Finset.univ : Finset EdgeColor) = {.red, .blue} by decide,
      Finset.sum_pair (by decide)]; simp [edgeColorSign_def, sub_eq_add_neg]
  rw [← Finset.prod_coe_sort s (fun e ↦ wPlus e - wMinus e)]
  trans (∏ e : s, ∑ c : EdgeColor, algebraMap ℚ R (edgeColorSign c) *
      (match c with | .red => wPlus e.1 | .blue => wMinus e.1))
  · exact Finset.prod_congr rfl fun e _ ↦ hterm e
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Finset.prod_mul_distrib, ← map_prod, prod_edgeColorSign_eq_neg_one_pow]; congr 1

/-- Finite set of directed edges of a Magnus graph of the first kind (`→_T`). -/
noncomputable def directedEdgeFinset {V : Type*} [Fintype V] (G : MagnusGraph₁ V) :
    Finset (V × V) := by
  classical exact Finset.univ.filter fun p : V × V ↦ G.timeDir.Adj p.1 p.2
theorem directedEdgeFinset_def {V : Type*} [Fintype V] (G : MagnusGraph₁ V) :
    directedEdgeFinset G =
      by classical exact Finset.univ.filter fun p : V × V ↦ G.timeDir.Adj p.1 p.2 := by rfl

/-- Edge color induced by `G : MagnusGraph₂ V` on a directed pair `e = (u, v)`: `.blue` when
`G.isBlueEdge u v` (`→_T = -→_O`) and `.red` otherwise. -/
noncomputable def edgeColorOn {V : Type*} (G : MagnusGraph₂ V) (e : V × V) : EdgeColor := by
  classical exact if G.isBlueEdge e.1 e.2 then .blue else .red
theorem edgeColorOn_def {V : Type*} (G : MagnusGraph₂ V) (e : V × V) :
    edgeColorOn G e = by classical exact if G.isBlueEdge e.1 e.2 then .blue else .red := by rfl

/-- Expansion of a classical tree amplitude weighted by `ω(G₀)` and edge differences
`w₊(e) - w₋(e)` over all edge bicolorings `γ : E(G₀) → EdgeColor`: every `Mag²` descendant of a
classical tree `G₀ ∈ Mag(n, 0)` is trivial (`IsTrivial₂`), and each bicoloring `γ` carries the
exact reduced coefficient `(-1)^{n_-(γ)} ω(G₀)` (`QEMAGNUS.tex:3393-3399`). -/
theorem classicalGraphAmp_eq_sum_bicolorings {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Algebra ℚ R] {G₀ : MagnusGraph₁ V} (h0 : G₀.IsClassical)
    (wPlus wMinus : V × V → R) :
    (∀ G : MagnusGraph₂ V, G.toMagnusGraph₁.IsDescendantOf G₀ → G.IsTrivial₂) ∧
      algebraMap ℚ R (magnusReducedCoeff G₀) *
          ∏ e ∈ directedEdgeFinset G₀, (wPlus e - wMinus e) =
        ∑ γ : directedEdgeFinset G₀ → EdgeColor,
          algebraMap ℚ R ((-1 : ℚ) ^ (Finset.univ.filter fun e ↦ γ e = .blue).card *
            magnusReducedCoeff G₀) *
            ∏ e : directedEdgeFinset G₀,
              match γ e with | .red => wPlus e.1 | .blue => wMinus e.1 := by
  refine ⟨fun G hdesc ↦ G.isTrivial₂_of_isClassical_of_isDescendantOf h0 hdesc, ?_⟩
  rw [prod_sub_eq_sum_edgeColor (directedEdgeFinset G₀) wPlus wMinus, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [map_mul, ← mul_assoc, mul_comm (algebraMap ℚ R (magnusReducedCoeff G₀))]

private lemma card_filter_edgeColorOn_blue {V : Type*} [Fintype V] {G₀ : MagnusGraph₁ V}
    {G : MagnusGraph₂ V} (hdesc : G.toMagnusGraph₁.IsDescendantOf G₀) :
    ((directedEdgeFinset G₀).filter fun e ↦ edgeColorOn G e = .blue).card = G.blueCount := by
  classical
  have hcoll : G.toMagnusGraph₁.collapse = G₀ :=
    (MagnusGraph₁.isDescendantOf_iff_collapse G.toMagnusGraph₁ G₀).mp hdesc |>.2
  have htd : G.timeDir = G₀.timeDir := by rw [← hcoll, MagnusGraph₁.collapse_timeDir]
  rw [MagnusGraph₂.blueCount_def]
  congr 1; ext ⟨u, v⟩
  simp only [directedEdgeFinset_def, edgeColorOn_def, Finset.mem_filter, Finset.mem_univ,
    true_and, ← htd]
  split_ifs with hb
  · exact ⟨fun _ ↦ hb, fun _ ↦ ⟨G.adj_iff_isRedEdge_or_isBlueEdge.mpr (Or.inr hb), rfl⟩⟩
  · simp [hb]

/-- All-`n` tree bicoloring sign rule (`QEMAGNUS.tex:3393-3399`): for any classical Magnus tree
`G₀ ∈ Mag(n, 0)` and any Magnus graph `G ∈ Mag²` whose underlying `MagnusGraph₁` is a descendant
of `G₀`, `G` is trivial in `Mag²` (`G.IsTrivial₂`), the edge-sign product over `E(G₀)` multiplies
`ω(G₀)` by `(-1)^{n_-(G)}`, monochrome-red graphs carry `+ω(G₀)`, and monochrome-blue graphs carry
`(-1)^{|E(G₀)|} ω(G₀)`. -/
theorem omega2_tree_bicoloring_sign {V : Type*} [Fintype V] {G₀ : MagnusGraph₁ V}
    {G : MagnusGraph₂ V} (h0 : G₀.IsClassical) (hdesc : G.toMagnusGraph₁.IsDescendantOf G₀) :
    G.IsTrivial₂ ∧
      (∏ e ∈ directedEdgeFinset G₀, edgeColorSign (edgeColorOn G e)) * magnusReducedCoeff G₀ =
        (-1 : ℚ) ^ G.blueCount * magnusReducedCoeff G₀ ∧
      (G.IsMonochromeRed →
        (∏ e ∈ directedEdgeFinset G₀, edgeColorSign (edgeColorOn G e)) * magnusReducedCoeff G₀ =
          magnusReducedCoeff G₀) ∧
      (G.IsMonochromeBlue →
        (∏ e ∈ directedEdgeFinset G₀, edgeColorSign (edgeColorOn G e)) * magnusReducedCoeff G₀ =
          (-1 : ℚ) ^ G.timeDir.arcCount * magnusReducedCoeff G₀) := by
  have htriv : G.IsTrivial₂ := G.isTrivial₂_of_isClassical_of_isDescendantOf h0 hdesc
  have hbase :
      (∏ e ∈ directedEdgeFinset G₀, edgeColorSign (edgeColorOn G e)) * magnusReducedCoeff G₀ =
        (-1 : ℚ) ^ G.blueCount * magnusReducedCoeff G₀ := by
    rw [prod_edgeColorSign_eq_neg_one_pow, card_filter_edgeColorOn_blue hdesc]
  refine ⟨htriv, hbase, fun hred ↦ ?_, fun hblue ↦ ?_⟩
  · rw [hbase, G.isMonochromeRed_iff_blueCount_eq_zero.mp hred, pow_zero, one_mul]
  · have hbc : G.blueCount = G.timeDir.arcCount := by
      have hsum := G.redCount_add_blueCount
      rw [G.isMonochromeBlue_iff_redCount_eq_zero.mp hblue, zero_add] at hsum; exact hsum
    rw [hbase, hbc]

/-- At `n = 3`, `omega2WickL` matches `(-1)^{n_-} ω(F₃L)` (`\eqref{W3L!}`). -/
theorem omega2WickL_eq_classical (c_a c_b : EdgeColor) :
    omega2WickL c_a c_b =
      (-1 : ℚ) ^ ((if c_a = .blue then 1 else 0) + (if c_b = .blue then 1 else 0)) *
        magnusReducedCoeff graphF3L ∧
    omega2WickL c_a c_b = magnusReducedCoeff graphF3L * (if c_a = c_b then 1 else -1) := by
  rw [magnusReducedCoeff_graphF3L]
  cases c_a <;> cases c_b <;> simp [omega2WickL_def, edgeColorSign_def]

/-- At `n = 3`, `omega2WickV` matches `(-1)^{n_-} ω(F₃V) = (-1)^{n_-} ω(F₃Vr)` (`\eqref{W3V!}`).
-/
theorem omega2WickV_eq_classical (c₁ c₂ : EdgeColor) :
    omega2WickV c₁ c₂ =
      (-1 : ℚ) ^ ((if c₁ = .blue then 1 else 0) + (if c₂ = .blue then 1 else 0)) *
        magnusReducedCoeff graphF3V ∧
    omega2WickV c₁ c₂ = magnusReducedCoeff graphF3Vr * (if c₁ = c₂ then 1 else -1) := by
  rw [magnusReducedCoeff_graphF3V, magnusReducedCoeff_graphF3Vr]
  cases c₁ <;> cases c₂ <;> simp [omega2WickV_def, edgeColorSign_def]

/-- Magnus-Wick coefficient `μ₂(MT(a, b, c)) = ω₂ / σ(MTabc)` for any colored 3-vertex triangle
with positive multiplicities `a, b, c` (`\eqref{omega2}`, `\eqref{W3T!}`). -/
noncomputable def mu2WickT (c_a c_b c_c : EdgeColor) (a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) : ℚ :=
  omega2WickT c_a c_b c_c / ((graphMTabc a b c ha hb hc).symmetryFactor : ℚ)
theorem mu2WickT_def (c_a c_b c_c : EdgeColor) (a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) :
    mu2WickT c_a c_b c_c a b c ha hb hc =
      omega2WickT c_a c_b c_c / ((graphMTabc a b c ha hb hc).symmetryFactor : ℚ) := by rfl

/-- Descendant invariance at `n = 3` (`\eqref{W3T!}`, `QEMAGNUS.tex:3403-3408`): for every positive
multiplicity triple `(a, b, c)`, `μ₂(MT(a, b, c)) * σ(MT(a, b, c)) = ω₂(c_a, c_b, c_c)` is
independent of `(a, b, c)` and equals `μ₂(MT(1, 1, 1)) * σ(MT(1, 1, 1))`. -/
theorem mu2WickT_eq_div_factorial_and_descendant_invariant (c_a c_b c_c : EdgeColor) (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    mu2WickT c_a c_b c_c a b c ha hb hc =
      omega2WickT c_a c_b c_c / ((a ! * b ! * c ! : ℕ) : ℚ) ∧
    mu2WickT c_a c_b c_c a b c ha hb hc * ((graphMTabc a b c ha hb hc).symmetryFactor : ℚ) =
      mu2WickT c_a c_b c_c 1 1 1 Nat.one_pos Nat.one_pos Nat.one_pos *
        ((graphMTabc 1 1 1 Nat.one_pos Nat.one_pos Nat.one_pos).symmetryFactor : ℚ) := by
  refine ⟨by rw [mu2WickT_def, symmetryFactor_graphMTabc], ?_⟩
  have hpos1 := (graphMTabc a b c ha hb hc).symmetryFactor_pos
  have hpos2 := (graphMTabc 1 1 1 Nat.one_pos Nat.one_pos Nat.one_pos).symmetryFactor_pos
  rw [mu2WickT_def, mu2WickT_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (ne_of_gt hpos1)),
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (ne_of_gt hpos2))]
end TreeBicoloringSignRule
end Papers.arxiv_2512_23100

end
