module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athanasios Beslikas, "Composition Operators
   and Rational Inner Functions II: Boundedness between two different Bergman Spaces",
   arXiv:2509.04366, https://arxiv.org/abs/2509.04366. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_04366/README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.BidiscWeightedBergman
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree

/-!
# Bivariate Polynomials and Rational Inner Functions on the Bidisc: Core Definitions

Defines the polynomial and rational-inner-function carriers studied in `arXiv:2509.04366` on
`MvPolynomial (Fin 2) ℂ` and `Complex.bidisc`: bivariate evaluation on `ℂ × ℂ`, bidegree,
stability on the open bidisc $\mathbb{D}^2$, reflection polynomials $\widetilde{p}$, induced
rational inner functions $\phi = \widetilde{p} / p$ (and Rudin monomial twists
$z_1^N z_2^M \widetilde{p} / p$), level polynomials $P_\zeta = \widetilde{p} - \zeta p$, and the
concrete Knese and twisted-Knese symbols from Sections 1 and 3.

## Main declarations

* `Papers.arxiv_2509_04366.evalPair`, `Papers.arxiv_2509_04366.bidegree`,
  `Papers.arxiv_2509_04366.zeroSet`:
  evaluation, bidegree $(\deg_{z_1} p, \deg_{z_2} p)$, and zero locus of bivariate complex
  polynomials on `ℂ × ℂ`.
* `Papers.arxiv_2509_04366.IsStableOnBidisc`:
  stability ($p(z_1, z_2) \ne 0$ for all $(z_1, z_2) \in \mathbb{D}^2$) of a bivariate polynomial.
* `Papers.arxiv_2509_04366.reflectPolyAt`, `Papers.arxiv_2509_04366.reflectPoly`,
  `Papers.arxiv_2509_04366.levelPoly`:
  reflection polynomial $\widetilde{p}(z_1, z_2) = z_1^n z_2^m \overline{p(1/\bar{z}_1,
  1/\bar{z}_2)}$ and level polynomial $P_\zeta = \widetilde{p} - \zeta p$.
* `Papers.arxiv_2509_04366.rifFun`, `Papers.arxiv_2509_04366.rudinRifFun`,
  `Papers.arxiv_2509_04366.rifPair`:
  rational inner functions $\widetilde{p}/p$, $z_1^N z_2^M \widetilde{p}/p$, and bidisc pairs
  $\Phi = (\widetilde{p}_1 / p_1, \widetilde{p}_2 / p_2)$.
* `Papers.arxiv_2509_04366.knesePoly`, `Papers.arxiv_2509_04366.kneseRif`,
  `Papers.arxiv_2509_04366.twistedKnesePoly`, `Papers.arxiv_2509_04366.twistedKnesePair`:
  the Knese polynomial $2 - z_1 - z_2$, Knese rational inner function
  $(2 z_1 z_2 - z_1 - z_2)/(2 - z_1 - z_2)$, and rotated family $\Phi_{A, B}$.

## Source correspondence

* `main.tex` (`arXiv:2509.04366`):
  - Section 1 (`Introduction`, lines 33–40): `bidegree`, `IsStableOnBidisc`, `reflectPolyAt`,
    `reflectPoly`, `rifFun`, `rudinRifFun`, `knesePoly`, `kneseRif`.
  - Section 2 (`Statement and proof of the main result`, lines 53–73): `levelPoly`, `zeroSet`,
    `rifPair`.
  - Section 3 (`Comments`, lines 103–108): `twistedKnesePoly`, `twistedKnesePair`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_04366

open Filter MeasureTheory Metric MvPolynomial Set Topology

/-! ### Bivariate Polynomial Evaluation, Bidegree, and Zero Sets -/

/-- Evaluates a bivariate complex polynomial `p : MvPolynomial (Fin 2) ℂ` at a pair
`z = (z.1, z.2) : ℂ × ℂ`. -/
def evalPair (p : MvPolynomial (Fin 2) ℂ) (z : ℂ × ℂ) : ℂ :=
  MvPolynomial.eval ![z.1, z.2] p

/-- Definitional expansion of `evalPair`. -/
theorem evalPair_def (p : MvPolynomial (Fin 2) ℂ) (z : ℂ × ℂ) :
    evalPair p z = MvPolynomial.eval ![z.1, z.2] p := by rfl

@[simp, grind =]
theorem evalPair_C (c : ℂ) (z : ℂ × ℂ) : evalPair (MvPolynomial.C c) z = c := by
  simp [evalPair]

@[simp, grind =]
theorem evalPair_zero (z : ℂ × ℂ) : evalPair 0 z = 0 := by
  simp [evalPair]

@[simp, grind =]
theorem evalPair_one (z : ℂ × ℂ) : evalPair 1 z = 1 := by
  simp [evalPair]

@[simp, grind =]
theorem evalPair_X_zero (z : ℂ × ℂ) : evalPair (MvPolynomial.X 0) z = z.1 := by
  simp [evalPair]

@[simp, grind =]
theorem evalPair_X_one (z : ℂ × ℂ) : evalPair (MvPolynomial.X 1) z = z.2 := by
  simp [evalPair]

@[simp, grind =]
theorem evalPair_natCast (n : ℕ) (z : ℂ × ℂ) :
    evalPair (n : MvPolynomial (Fin 2) ℂ) z = (n : ℂ) := by
  simp [evalPair]

@[simp]
theorem evalPair_ofNat (n : ℕ) [n.AtLeastTwo] (z : ℂ × ℂ) :
    evalPair (no_index (OfNat.ofNat n)) z = OfNat.ofNat n := by
  simp [evalPair]

@[simp, grind =]
theorem evalPair_add (p q : MvPolynomial (Fin 2) ℂ) (z : ℂ × ℂ) :
    evalPair (p + q) z = evalPair p z + evalPair q z := by
  simp [evalPair]

@[simp, grind =]
theorem evalPair_sub (p q : MvPolynomial (Fin 2) ℂ) (z : ℂ × ℂ) :
    evalPair (p - q) z = evalPair p z - evalPair q z := by
  simp [evalPair]

@[simp, grind =]
theorem evalPair_neg (p : MvPolynomial (Fin 2) ℂ) (z : ℂ × ℂ) :
    evalPair (-p) z = -evalPair p z := by
  simp [evalPair]

@[simp, grind =]
theorem evalPair_mul (p q : MvPolynomial (Fin 2) ℂ) (z : ℂ × ℂ) :
    evalPair (p * q) z = evalPair p z * evalPair q z := by
  simp [evalPair]

@[simp, grind =]
theorem evalPair_pow (p : MvPolynomial (Fin 2) ℂ) (k : ℕ) (z : ℂ × ℂ) :
    evalPair (p ^ k) z = evalPair p z ^ k := by
  simp [evalPair]

/-- Evaluation of a single bivariate monomial at `z = (z.1, z.2)`. -/
theorem evalPair_monomial (d : Fin 2 →₀ ℕ) (c : ℂ) (z : ℂ × ℂ) :
    evalPair (MvPolynomial.monomial d c) z = c * z.1 ^ d 0 * z.2 ^ d 1 := by
  rw [evalPair_def, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype d (fun n e ↦ (![z.1, z.2] n) ^ e) (fun _ ↦ pow_zero _),
    Fin.prod_univ_two]
  simp [mul_assoc]

/-- Every bivariate polynomial evaluation `z ↦ evalPair p z` is complex-differentiable on
`ℂ × ℂ`. -/
theorem differentiable_evalPair (p : MvPolynomial (Fin 2) ℂ) :
    Differentiable ℂ (evalPair p) := by
  have hmap : Differentiable ℂ (fun z : ℂ × ℂ ↦ (![z.1, z.2] : Fin 2 → ℂ)) := by
    rw [differentiable_pi]
    intro i
    fin_cases i <;> simp
  exact (MvPolynomial.differentiable_eval p).comp hmap

/-- Every bivariate polynomial evaluation `z ↦ evalPair p z` is continuous on `ℂ × ℂ`. -/
theorem continuous_evalPair (p : MvPolynomial (Fin 2) ℂ) :
    Continuous (evalPair p) :=
  (differentiable_evalPair p).continuous

/-- Two bivariate polynomials agreeing on a nonempty open subset of `ℂ × ℂ` are equal. -/
theorem eq_of_evalPair_eq_on_open {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hne : U.Nonempty)
    {p q : MvPolynomial (Fin 2) ℂ} (h : ∀ z ∈ U, evalPair p z = evalPair q z) :
    p = q := by
  let e : (Fin 2 → ℂ) ≃ₜ ℂ × ℂ := Homeomorph.finTwoArrow
  have hV_open : IsOpen (e ⁻¹' U) := hU.preimage e.continuous
  obtain ⟨z₀, hz₀⟩ := hne
  have hV_ne : (e ⁻¹' U).Nonempty := ⟨e.symm z₀, by simpa using hz₀⟩
  refine MvPolynomial.eq_of_eval_eq_on_nonempty_open hV_open hV_ne fun v hv ↦ ?_
  have hv_eq : (![(e v).1, (e v).2] : Fin 2 → ℂ) = v := by
    ext i; fin_cases i <;> rfl
  simpa [evalPair_def, hv_eq] using h (e v) hv

/-- The bidegree $(\deg_{z_1} p, \deg_{z_2} p)$ of a bivariate polynomial
`p : MvPolynomial (Fin 2) ℂ`. -/
def bidegree (p : MvPolynomial (Fin 2) ℂ) : ℕ × ℕ :=
  (p.degreeOf 0, p.degreeOf 1)

/-- Definitional expansion of `bidegree`. -/
theorem bidegree_def (p : MvPolynomial (Fin 2) ℂ) :
    bidegree p = (p.degreeOf 0, p.degreeOf 1) := by rfl

/-- The zero locus $\mathcal{Z}(p) = \{z \in \mathbb{C}^2 : p(z_1, z_2) = 0\}$ of a bivariate
polynomial. -/
def zeroSet (p : MvPolynomial (Fin 2) ℂ) : Set (ℂ × ℂ) :=
  {z : ℂ × ℂ | evalPair p z = 0}

/-- Definitional expansion of `zeroSet`. -/
theorem zeroSet_def (p : MvPolynomial (Fin 2) ℂ) :
    zeroSet p = {z : ℂ × ℂ | evalPair p z = 0} := by rfl

@[simp, grind =]
theorem mem_zeroSet_iff {p : MvPolynomial (Fin 2) ℂ} {z : ℂ × ℂ} :
    z ∈ zeroSet p ↔ evalPair p z = 0 := by rfl

/-- `zeroSet p` is closed in `ℂ × ℂ`. -/
theorem isClosed_zeroSet (p : MvPolynomial (Fin 2) ℂ) : IsClosed (zeroSet p) :=
  isClosed_singleton.preimage (continuous_evalPair p)

/-! ### Stability, Reflection Polynomials, and Rational Inner Functions -/

/-- A bivariate polynomial `p` is stable on the open unit bidisc $\mathbb{D}^2$ if it has no zeros
in `Complex.bidisc`. -/
def IsStableOnBidisc (p : MvPolynomial (Fin 2) ℂ) : Prop :=
  ∀ z ∈ Complex.bidisc, evalPair p z ≠ 0

/-- Definitional expansion of `IsStableOnBidisc`. -/
theorem isStableOnBidisc_def (p : MvPolynomial (Fin 2) ℂ) :
    IsStableOnBidisc p ↔ ∀ z ∈ Complex.bidisc, evalPair p z ≠ 0 :=
  Iff.rfl

@[simp, grind =]
theorem isStableOnBidisc_iff (p : MvPolynomial (Fin 2) ℂ) :
    IsStableOnBidisc p ↔
      ∀ z : ℂ × ℂ, ‖z.1‖ < 1 → ‖z.2‖ < 1 → evalPair p z ≠ 0 := by
  simp [IsStableOnBidisc, Complex.mem_bidisc_iff]

/-- The reflection polynomial $R_{n, m}(p)(z_1, z_2) = \sum_{d} \overline{c_d} z_1^{n - d_0}
z_2^{m - d_1}$ at prescribed bidegree $(n, m)$. -/
def reflectPolyAt (n m : ℕ) (p : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ d ∈ p.support,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![n - d 0, m - d 1])
      ((starRingEnd ℂ) (p.coeff d))

/-- Definitional expansion of `reflectPolyAt`. -/
theorem reflectPolyAt_def (n m : ℕ) (p : MvPolynomial (Fin 2) ℂ) :
    reflectPolyAt n m p =
      ∑ d ∈ p.support,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![n - d 0, m - d 1])
          ((starRingEnd ℂ) (p.coeff d)) := by rfl

/-- The canonical reflection polynomial $\widetilde{p}(z_1, z_2) =
z_1^n z_2^m \overline{p(1/\bar{z}_1, 1/\bar{z}_2)}$ at the bidegree $(n, m) =
(\deg_{z_1} p, \deg_{z_2} p)$ of `p`. -/
def reflectPoly (p : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  reflectPolyAt (p.degreeOf 0) (p.degreeOf 1) p

/-- Definitional expansion of `reflectPoly`. -/
theorem reflectPoly_def (p : MvPolynomial (Fin 2) ℂ) :
    reflectPoly p = reflectPolyAt (p.degreeOf 0) (p.degreeOf 1) p := by rfl

/-- Algebraic evaluation formula for `reflectPolyAt n m p` away from the coordinate axes when
`p.degreeOf 0 ≤ n` and `p.degreeOf 1 ≤ m`. -/
theorem evalPair_reflectPolyAt_of_ne_zero {n m : ℕ} {p : MvPolynomial (Fin 2) ℂ}
    (hn : p.degreeOf 0 ≤ n) (hm : p.degreeOf 1 ≤ m) {z : ℂ × ℂ}
    (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0) :
    evalPair (reflectPolyAt n m p) z =
      z.1 ^ n * z.2 ^ m *
        (starRingEnd ℂ) (evalPair p (((starRingEnd ℂ) z.1)⁻¹, ((starRingEnd ℂ) z.2)⁻¹)) := by
  rw [reflectPolyAt_def, evalPair_def, map_sum]
  conv_rhs => rw [evalPair_def, MvPolynomial.eval_eq', map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d 0 ≤ n := MvPolynomial.degreeOf_le_iff.mp hn d hd
  have hd1 : d 1 ≤ m := MvPolynomial.degreeOf_le_iff.mp hm d hd
  rw [← evalPair_def, evalPair_monomial]
  have hf0 : (Finsupp.equivFunOnFinite.symm ![n - d 0, m - d 1]) 0 = n - d 0 := by simp
  have hf1 : (Finsupp.equivFunOnFinite.symm ![n - d 0, m - d 1]) 1 = m - d 1 := by simp
  rw [hf0, hf1, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow, map_inv₀,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hp1 : z.1 ^ n * (z.1⁻¹) ^ d 0 = z.1 ^ (n - d 0) := by
    have hsplit : z.1 ^ n = z.1 ^ (n - d 0) * z.1 ^ d 0 := by
      rw [← pow_add, Nat.sub_add_cancel hd0]
    rw [hsplit, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz1), mul_one]
  have hp2 : z.2 ^ m * (z.2⁻¹) ^ d 1 = z.2 ^ (m - d 1) := by
    have hsplit : z.2 ^ m = z.2 ^ (m - d 1) * z.2 ^ d 1 := by
      rw [← pow_add, Nat.sub_add_cancel hd1]
    rw [hsplit, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz2), mul_one]
  calc (starRingEnd ℂ) (p.coeff d) * z.1 ^ (n - d 0) * z.2 ^ (m - d 1)
      = (starRingEnd ℂ) (p.coeff d) * (z.1 ^ n * (z.1⁻¹) ^ d 0) *
          (z.2 ^ m * (z.2⁻¹) ^ d 1) := by rw [hp1, hp2]
    _ = z.1 ^ n * z.2 ^ m *
          ((starRingEnd ℂ) (p.coeff d) * ((z.1⁻¹) ^ d 0 * (z.2⁻¹) ^ d 1)) := by ring

/-- Algebraic evaluation formula $\widetilde{p}(z_1, z_2) =
z_1^n z_2^m \overline{p(1/\bar{z}_1, 1/\bar{z}_2)}$ away from the coordinate axes. -/
theorem evalPair_reflectPoly_of_ne_zero (p : MvPolynomial (Fin 2) ℂ) {z : ℂ × ℂ}
    (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0) :
    evalPair (reflectPoly p) z =
      z.1 ^ p.degreeOf 0 * z.2 ^ p.degreeOf 1 *
        (starRingEnd ℂ) (evalPair p (((starRingEnd ℂ) z.1)⁻¹, ((starRingEnd ℂ) z.2)⁻¹)) :=
  evalPair_reflectPolyAt_of_ne_zero le_rfl le_rfl hz1 hz2

/-- On the distinguished boundary $\mathbb{T}^2$, $\widetilde{p}(\zeta_1, \zeta_2) =
\zeta_1^n \zeta_2^m \overline{p(\zeta_1, \zeta_2)}$. -/
theorem evalPair_reflectPoly_of_mem_distinguishedBoundary (p : MvPolynomial (Fin 2) ℂ)
    {ζ : ℂ × ℂ} (hζ : ζ ∈ Complex.distinguishedBoundary) :
    evalPair (reflectPoly p) ζ =
      ζ.1 ^ p.degreeOf 0 * ζ.2 ^ p.degreeOf 1 * (starRingEnd ℂ) (evalPair p ζ) := by
  rw [Complex.mem_distinguishedBoundary_iff] at hζ
  have h1ne : ζ.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ.1]; exact one_ne_zero)
  have h2ne : ζ.2 ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ.2]; exact one_ne_zero)
  have hinv1 : ((starRingEnd ℂ) ζ.1)⁻¹ = ζ.1 := by
    have hmul : (starRingEnd ℂ) ζ.1 * ζ.1 = 1 := by
      rw [mul_comm, Complex.mul_conj', hζ.1]; norm_num
    exact inv_eq_of_mul_eq_one_right hmul
  have hinv2 : ((starRingEnd ℂ) ζ.2)⁻¹ = ζ.2 := by
    have hmul : (starRingEnd ℂ) ζ.2 * ζ.2 = 1 := by
      rw [mul_comm, Complex.mul_conj', hζ.2]; norm_num
    exact inv_eq_of_mul_eq_one_right hmul
  rw [evalPair_reflectPoly_of_ne_zero p h1ne h2ne, hinv1, hinv2]

/-- On the distinguished boundary $\mathbb{T}^2$, $|\widetilde{p}(\zeta)| = |p(\zeta)|$. -/
theorem norm_evalPair_reflectPoly_of_mem_distinguishedBoundary (p : MvPolynomial (Fin 2) ℂ)
    {ζ : ℂ × ℂ} (hζ : ζ ∈ Complex.distinguishedBoundary) :
    ‖evalPair (reflectPoly p) ζ‖ = ‖evalPair p ζ‖ := by
  rw [evalPair_reflectPoly_of_mem_distinguishedBoundary p hζ]
  rw [Complex.mem_distinguishedBoundary_iff] at hζ
  simp [hζ.1, hζ.2]

/-- The level polynomial $P_\zeta(z_1, z_2) = \widetilde{p}(z_1, z_2) - \zeta p(z_1, z_2)$. -/
def levelPoly (p : MvPolynomial (Fin 2) ℂ) (ζ : ℂ) : MvPolynomial (Fin 2) ℂ :=
  reflectPoly p - MvPolynomial.C ζ * p

/-- Definitional expansion of `levelPoly`. -/
theorem levelPoly_def (p : MvPolynomial (Fin 2) ℂ) (ζ : ℂ) :
    levelPoly p ζ = reflectPoly p - MvPolynomial.C ζ * p := by rfl

@[simp, grind =]
theorem evalPair_levelPoly (p : MvPolynomial (Fin 2) ℂ) (ζ : ℂ) (z : ℂ × ℂ) :
    evalPair (levelPoly p ζ) z = evalPair (reflectPoly p) z - ζ * evalPair p z := by
  simp [levelPoly_def]

/-- The rational inner function $\phi(z_1, z_2) = \widetilde{p}(z_1, z_2) / p(z_1, z_2)$ induced
by `p`. -/
def rifFun (p : MvPolynomial (Fin 2) ℂ) (z : ℂ × ℂ) : ℂ :=
  evalPair (reflectPoly p) z / evalPair p z

/-- Definitional expansion of `rifFun`. -/
theorem rifFun_def (p : MvPolynomial (Fin 2) ℂ) (z : ℂ × ℂ) :
    rifFun p z = evalPair (reflectPoly p) z / evalPair p z := by rfl

/-- Rudin's general monomial-twisted rational inner function
$z_1^N z_2^M \widetilde{p}(z_1, z_2) / p(z_1, z_2)$ on the bidisc. -/
def rudinRifFun (N M : ℕ) (p : MvPolynomial (Fin 2) ℂ) (z : ℂ × ℂ) : ℂ :=
  z.1 ^ N * z.2 ^ M * rifFun p z

/-- Definitional expansion of `rudinRifFun`. -/
theorem rudinRifFun_def (N M : ℕ) (p : MvPolynomial (Fin 2) ℂ) (z : ℂ × ℂ) :
    rudinRifFun N M p z = z.1 ^ N * z.2 ^ M * rifFun p z := by rfl

/-- The holomorphic self-map symbol $\Phi = (\widetilde{p}_1 / p_1, \widetilde{p}_2 / p_2)$ on the
bidisc induced by a pair of polynomials `(p₁, p₂)`. -/
def rifPair (p₁ p₂ : MvPolynomial (Fin 2) ℂ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (rifFun p₁ z, rifFun p₂ z)

/-- Definitional expansion of `rifPair`. -/
theorem rifPair_def (p₁ p₂ : MvPolynomial (Fin 2) ℂ) (z : ℂ × ℂ) :
    rifPair p₁ p₂ z = (rifFun p₁ z, rifFun p₂ z) := by rfl

@[simp, grind =]
theorem rifPair_fst (p₁ p₂ : MvPolynomial (Fin 2) ℂ) (z : ℂ × ℂ) :
    (rifPair p₁ p₂ z).1 = rifFun p₁ z := by rfl

@[simp, grind =]
theorem rifPair_snd (p₁ p₂ : MvPolynomial (Fin 2) ℂ) (z : ℂ × ℂ) :
    (rifPair p₁ p₂ z).2 = rifFun p₂ z := by rfl

/-! ### Concrete Knese and Twisted-Knese Symbols -/

/-- The Knese polynomial $p_{\mathrm{Knese}}(z_1, z_2) = 2 - z_1 - z_2$. -/
def knesePoly : MvPolynomial (Fin 2) ℂ :=
  2 - MvPolynomial.X 0 - MvPolynomial.X 1

/-- Definitional expansion of `knesePoly`. -/
theorem knesePoly_def :
    knesePoly = (2 : MvPolynomial (Fin 2) ℂ) - MvPolynomial.X 0 - MvPolynomial.X 1 := by rfl

@[simp, grind =]
theorem evalPair_knesePoly (z : ℂ × ℂ) :
    evalPair knesePoly z = 2 - z.1 - z.2 := by
  simp [knesePoly_def]

/-- The Knese rational inner function $\varphi(z_1, z_2) = \widetilde{p}_{\mathrm{Knese}}(z) /
p_{\mathrm{Knese}}(z)$. -/
def kneseRif : ℂ × ℂ → ℂ :=
  rifFun knesePoly

/-- Definitional expansion of `kneseRif`. -/
theorem kneseRif_def (z : ℂ × ℂ) : kneseRif z = rifFun knesePoly z := by rfl

/-- The rotated Knese denominator $p_{A, B}(z_1, z_2) = 2 - A z_1 - B z_2$. -/
def twistedKnesePoly (A B : ℂ) : MvPolynomial (Fin 2) ℂ :=
  2 - MvPolynomial.C A * MvPolynomial.X 0 - MvPolynomial.C B * MvPolynomial.X 1

/-- Definitional expansion of `twistedKnesePoly`. -/
theorem twistedKnesePoly_def (A B : ℂ) :
    twistedKnesePoly A B =
      (2 : MvPolynomial (Fin 2) ℂ) - MvPolynomial.C A * MvPolynomial.X 0 -
        MvPolynomial.C B * MvPolynomial.X 1 := by rfl

@[simp, grind =]
theorem evalPair_twistedKnesePoly (A B : ℂ) (z : ℂ × ℂ) :
    evalPair (twistedKnesePoly A B) z = 2 - A * z.1 - B * z.2 := by
  simp [twistedKnesePoly_def]

/-- The bidisc self-map symbol $\Phi_{A, B} = (\varphi, \widetilde{p}_{A, B} / p_{A, B})$ from
Section 3. -/
def twistedKnesePair (A B : ℂ) : ℂ × ℂ → ℂ × ℂ :=
  rifPair knesePoly (twistedKnesePoly A B)

/-- Definitional expansion of `twistedKnesePair`. -/
theorem twistedKnesePair_def (A B : ℂ) (z : ℂ × ℂ) :
    twistedKnesePair A B z = rifPair knesePoly (twistedKnesePoly A B) z := by rfl

end Papers.arxiv_2509_04366
