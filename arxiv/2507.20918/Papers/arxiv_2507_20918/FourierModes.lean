module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sultan Aitzhan, Benjamin F. Akers, David M.
   Ambrose, "Coherent Structures in Flame Fronts", arXiv:2507.20918,
   https://arxiv.org/abs/2507.20918. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.CircleParity

/-!
# Periodic Sobolev Spaces, Differential Operators, and Fourier Modes for Flame Fronts

Real odd and even $2\pi$-periodic Sobolev spaces $H^3_{\mathrm{odd}}$, $H^2_{\mathrm{even}}$, and
$L^2_{\mathrm{even}}$ on `AddCircle (2 * Real.pi)`, together with bounded spatial differentiation,
inclusion, constant-embedding, and pointwise multiplication operators, Fourier sine and cosine
modes and dual functionals, biorthogonality, completeness, and weighted Fourier synthesis for the
traveling flame-front bifurcation problem in Sultan Aitzhan, Benjamin F. Akers, and David M.
Ambrose, *Coherent Structures in Flame Fronts*
(`Traveling_Flames-arxiv.tex`, `arXiv:2507.20918v1`).

All declarations reside in `namespace Papers.arxiv_2507_20918` and rely only on standard Lean
axioms.

## Main declarations

- **Canonical real parity Sobolev spaces**:
  - `H3Odd`, `H2Even`, `L2Even`, `instFactTwoPiPos`.
- **Differential, inclusion, and algebra operators**:
  - `derivH3Odd`, `inclH2EvenToL2`, `derivH3OddToL2`, `deriv3H3Odd`, `constL2Even`, `mulH2Even`.
- **Fourier sine/cosine coefficient functionals and modes**:
  - `sinCoeffOdd`, `cosCoeffEven`, `sinMode`, `cosMode`, `sinCoeffOdd_sinMode`,
    `cosCoeffEven_cosMode`, `sinMode_ne_zero`, `cosMode_ne_zero`, `derivH3OddToL2_sinMode`,
    `deriv3H3Odd_sinMode`, `cosCoeffEven_derivH3OddToL2`, `cosCoeffEven_deriv3H3Odd`,
    `cosCoeffEven_constL2Even`.
- **Completeness and weighted Fourier synthesis**:
  - `eq_zero_of_forall_sinCoeffOdd_eq_zero`, `eq_zero_of_forall_cosCoeffEven_eq_zero`,
    `exists_h3Odd_of_weighted_coeffs`.

## Source correspondence

- `Traveling_Flames-arxiv.tex` (`arXiv:2507.20918v1`):
  - Section 3 (`\label{existenceSection}`, `\label{firstExistenceTheorem}`,
    `\label{secondExistenceTheorem}`): Banach spaces
    $X = H^3_{\mathrm{odd}} \times \mathbb{R}$ and $Z = L^2_{\mathrm{even}}$, spatial derivatives
    $\partial_\sigma$ and $\partial_\sigma^3$, Fourier sine/cosine bases $\sin(k\sigma)$ and
    $\cos(k\sigma)$, and weighted $H^3_{\mathrm{odd}}$ coefficient inversion.
-/

public section

noncomputable section

open Complex TauCeti
open scoped Real

namespace Papers.arxiv_2507_20918

/-- Period positivity `0 < 2 * π` for `AddCircle (2 * π)` Fourier analysis. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Canonical Real Odd and Even Periodic Sobolev Spaces -/

/-- The Banach space $H^3_{\mathrm{odd}}$ of real-valued odd $2\pi$-periodic $H^3$ loops. -/
abbrev H3Odd := AddCircle.realOddSobolev 3

/-- The Banach space $H^2_{\mathrm{even}}$ of real-valued even $2\pi$-periodic $H^2$ loops. -/
abbrev H2Even := AddCircle.realEvenSobolev 2

/-- The Hilbert/Banach space $L^2_{\mathrm{even}}$ of real-valued even $2\pi$-periodic $L^2$
loops. -/
abbrev L2Even := AddCircle.realEvenSobolev 0

/-! ### 2. Continuous Linear Differential, Inclusion, and Product Operators -/

/-- First derivative operator `H^3_odd →L[ℝ] H^2_even` on `AddCircle (2 * π)`. -/
def derivH3Odd : H3Odd →L[ℝ] H2Even :=
  ((CircleSobolev.derivative (2 * Real.pi) (show (2 : ℝ) + 1 ≤ 3 by norm_num)).restrictScalars ℝ
    |>.comp H3Odd.subtypeL).codRestrict H2Even fun v ↦
      ⟨v.2.1.derivative (2 * Real.pi) _, v.2.2.derivative (2 * Real.pi) _⟩

/-- Coercion of `derivH3Odd v` to `CircleSobolev 2 ℂ`. -/
@[grind =]
theorem coe_derivH3Odd (v : H3Odd) :
    (derivH3Odd v : CircleSobolev 2 ℂ) =
      CircleSobolev.derivative (2 * Real.pi) (show (2 : ℝ) + 1 ≤ 3 by norm_num) v.1 := (rfl)

/-- Fourier coefficients of `derivH3Odd v`. -/
@[simp, grind =]
theorem coeff_derivH3Odd (v : H3Odd) (n : ℤ) :
    (derivH3Odd v).1.coeff n =
      (2 * Real.pi * Complex.I * n / (2 * Real.pi) : ℂ) * v.1.coeff n := by
  simp [coe_derivH3Odd]

/-- Continuous Sobolev inclusion `H^2_even →L[ℝ] L^2_even`. -/
def inclH2EvenToL2 : H2Even →L[ℝ] L2Even :=
  ((CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num)).restrictScalars ℝ
    |>.comp H2Even.subtypeL).codRestrict L2Even fun w ↦
      ⟨w.2.1.inclusion _, w.2.2.inclusion _⟩

/-- Coercion of `inclH2EvenToL2 w` to `CircleSobolev 0 ℂ`. -/
@[grind =]
theorem coe_inclH2EvenToL2 (w : H2Even) :
    (inclH2EvenToL2 w : CircleSobolev 0 ℂ) =
      CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num) w.1 := (rfl)

/-- Fourier coefficients of `inclH2EvenToL2 w`. -/
@[simp, grind =]
theorem coeff_inclH2EvenToL2 (w : H2Even) (n : ℤ) :
    (inclH2EvenToL2 w).1.coeff n = w.1.coeff n := by
  simp [coe_inclH2EvenToL2]

/-- First derivative operator `H^3_odd →L[ℝ] L^2_even`. -/
def derivH3OddToL2 : H3Odd →L[ℝ] L2Even :=
  inclH2EvenToL2.comp derivH3Odd

/-- Definitional unfolding of `derivH3OddToL2`. -/
theorem derivH3OddToL2_def : derivH3OddToL2 = inclH2EvenToL2.comp derivH3Odd := (rfl)

/-- Coercion of `derivH3OddToL2 v` to `CircleSobolev 0 ℂ`. -/
@[grind =]
theorem coe_derivH3OddToL2 (v : H3Odd) :
    (derivH3OddToL2 v : CircleSobolev 0 ℂ) =
      CircleSobolev.derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 3 by norm_num) v.1 := by
  simp [derivH3OddToL2_def, coe_inclH2EvenToL2, coe_derivH3Odd]

/-- Fourier coefficients of `derivH3OddToL2 v`. -/
@[simp, grind =]
theorem coeff_derivH3OddToL2 (v : H3Odd) (n : ℤ) :
    (derivH3OddToL2 v).1.coeff n =
      (2 * Real.pi * Complex.I * n / (2 * Real.pi) : ℂ) * v.1.coeff n := by
  simp [coe_derivH3OddToL2]

/-- Third derivative operator `H^3_odd →L[ℝ] L^2_even`, given by three successive applications
of `CircleSobolev.derivative (2 * π)`. -/
def deriv3H3Odd : H3Odd →L[ℝ] L2Even :=
  ((((CircleSobolev.derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num)).comp
      ((CircleSobolev.derivative (2 * Real.pi) (show (1 : ℝ) + 1 ≤ 2 by norm_num)).comp
        (CircleSobolev.derivative (2 * Real.pi)
          (show (2 : ℝ) + 1 ≤ 3 by norm_num)))).restrictScalars
      ℝ).comp H3Odd.subtypeL).codRestrict L2Even fun v ↦
        ⟨((v.2.1.derivative (2 * Real.pi) _).derivative (2 * Real.pi) _).derivative
            (2 * Real.pi) _,
          ((v.2.2.derivative (2 * Real.pi) _).derivative (2 * Real.pi) _).derivative
            (2 * Real.pi) _⟩

/-- Coercion of `deriv3H3Odd v` to `CircleSobolev 0 ℂ`. -/
@[grind =]
theorem coe_deriv3H3Odd (v : H3Odd) :
    (deriv3H3Odd v : CircleSobolev 0 ℂ) =
      CircleSobolev.derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num)
        (CircleSobolev.derivative (2 * Real.pi) (show (1 : ℝ) + 1 ≤ 2 by norm_num)
          (CircleSobolev.derivative (2 * Real.pi)
            (show (2 : ℝ) + 1 ≤ 3 by norm_num) v.1)) := (rfl)

private lemma two_pi_mul_I_mul_div (n : ℤ) :
    (2 * (Real.pi : ℂ) * Complex.I * n / (2 * Real.pi) : ℂ) = Complex.I * n := by
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  field_simp

/-- Fourier coefficients of `deriv3H3Odd v`: `-I * n^3 * v̂(n)`. -/
@[simp, grind =]
theorem coeff_deriv3H3Odd (v : H3Odd) (n : ℤ) :
    (deriv3H3Odd v).1.coeff n = -Complex.I * (n : ℂ) ^ 3 * v.1.coeff n := by
  simp only [coe_deriv3H3Odd, CircleSobolev.coeff_derivative, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [two_pi_mul_I_mul_div n]
  calc Complex.I * n * (Complex.I * n * (Complex.I * n * v.1.coeff n)) =
        (Complex.I ^ 2 * Complex.I) * (n : ℂ) ^ 3 * v.1.coeff n := by ring
    _ = -Complex.I * (n : ℂ) ^ 3 * v.1.coeff n := by rw [Complex.I_sq]; ring

/-- Constant real function embedding `ℝ →L[ℝ] L^2_even`. -/
def constL2Even : ℝ →L[ℝ] L2Even :=
  (((CircleSobolev.single (s := 0) (E := ℂ) 0).restrictScalars ℝ).comp
    Complex.ofRealCLM).codRestrict L2Even fun r ↦ by
      refine ⟨?_, ?_⟩ <;> intro n <;> rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp [hn]
      · simp
      · simp [hn]

/-- Coercion of `constL2Even r` to `CircleSobolev 0 ℂ`. -/
@[grind =]
theorem coe_constL2Even (r : ℝ) :
    (constL2Even r : CircleSobolev 0 ℂ) = CircleSobolev.single 0 (r : ℂ) := (rfl)

/-- Fourier coefficients of `constL2Even r`. -/
@[simp, grind =]
theorem coeff_constL2Even (r : ℝ) (n : ℤ) :
    (constL2Even r).1.coeff n = if n = 0 then (r : ℂ) else 0 := by
  simp [coe_constL2Even, Pi.single_apply]

/-- Pointwise product on `H^2_even` as a continuous `ℝ`-bilinear map
`H^2_even →L[ℝ] H^2_even →L[ℝ] H^2_even`. -/
def mulH2Even : H2Even →L[ℝ] H2Even →L[ℝ] H2Even :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun a b : H2Even ↦
        ⟨CircleSobolev.convolution (show (1 / 2 : ℝ) < 2 by norm_num) (.mul ℂ ℂ) a.1 b.1,
          a.2.1.convolution _ b.2.1, a.2.2.convolution _ b.2.2⟩)
      (fun _ _ _ ↦ Subtype.ext (by simp))
      (fun r a b ↦ by
        apply Subtype.ext
        apply CircleSobolev.ext
        ext n
        simp [CircleSobolev.coeff_real_smul, Complex.real_smul])
      (fun _ _ _ ↦ Subtype.ext (by simp))
      (fun r a b ↦ by
        apply Subtype.ext
        apply CircleSobolev.ext
        ext n
        simp [CircleSobolev.coeff_real_smul, Complex.real_smul]))
    ‖(CircleSobolev.convolution (s := 2) (E := ℂ) (E' := ℂ) (F := ℂ)
      (show (1 / 2 : ℝ) < 2 by norm_num) (.mul ℂ ℂ))‖
    fun a b ↦ (CircleSobolev.convolution (s := 2) (E := ℂ) (E' := ℂ) (F := ℂ)
      (show (1 / 2 : ℝ) < 2 by norm_num) (.mul ℂ ℂ)).le_opNorm₂ a.1 b.1

/-- Coercion of `mulH2Even a b` to `CircleSobolev 2 ℂ`. -/
@[grind =]
theorem coe_mulH2Even (a b : H2Even) :
    (mulH2Even a b : CircleSobolev 2 ℂ) =
      CircleSobolev.convolution (show (1 / 2 : ℝ) < 2 by norm_num) (.mul ℂ ℂ) a.1 b.1 := (rfl)

/-- Pointwise evaluation of the continuous representative of `mulH2Even a b`. -/
@[simp]
theorem toContinuousMap_mulH2Even (a b : H2Even) (x : AddCircle (2 * Real.pi)) :
    CircleSobolev.toContinuousMap (2 * Real.pi) (show (1 / 2 : ℝ) < 2 by norm_num)
        (mulH2Even a b).1 x =
      CircleSobolev.toContinuousMap (2 * Real.pi) (show (1 / 2 : ℝ) < 2 by norm_num) a.1 x *
        CircleSobolev.toContinuousMap (2 * Real.pi) (show (1 / 2 : ℝ) < 2 by norm_num) b.1 x := by
  simp [coe_mulH2Even]

/-! ### 3. Fourier Sine and Cosine Modes, Functionals, and Completeness -/

/-- The `k`-th Fourier sine coefficient functional `v ↦ -2 * Im(v̂(k))` on `H^3_odd`. -/
def sinCoeffOdd (k : ℕ) : H3Odd →L[ℝ] ℝ :=
  (-2 : ℝ) •
    (Complex.imCLM.comp ((CircleSobolev.coeffCLM (s := 3) (E := ℂ) k).restrictScalars ℝ
      |>.comp H3Odd.subtypeL))

/-- Evaluation formula for `sinCoeffOdd k v`. -/
@[grind =]
theorem sinCoeffOdd_apply (k : ℕ) (v : H3Odd) :
    sinCoeffOdd k v = -2 * (v.1.coeff k).im := by
  simp [sinCoeffOdd]

/-- The zeroth Fourier sine coefficient on `H^3_odd` vanishes identically. -/
@[simp]
theorem sinCoeffOdd_zero (v : H3Odd) : sinCoeffOdd 0 v = 0 := by
  simp [sinCoeffOdd_apply, CircleSobolev.coeff_zero_eq_zero_of_isOdd v.2.2]

/-- The `k`-th Fourier cosine coefficient functional `w ↦ ŵ(0).re` (for `k = 0`) and
`w ↦ 2 * ŵ(k).re` (for `k ≥ 1`) on `L^2_even`. -/
def cosCoeffEven (k : ℕ) : L2Even →L[ℝ] ℝ :=
  (if k = 0 then (1 : ℝ) else 2) •
    (Complex.reCLM.comp ((CircleSobolev.coeffCLM (s := 0) (E := ℂ) k).restrictScalars ℝ
      |>.comp L2Even.subtypeL))

/-- Evaluation formula for `cosCoeffEven k w`. -/
@[grind =]
theorem cosCoeffEven_apply (k : ℕ) (w : L2Even) :
    cosCoeffEven k w = if k = 0 then (w.1.coeff 0).re else 2 * (w.1.coeff k).re := by
  by_cases hk : k = 0 <;> simp [cosCoeffEven, hk]

/-- Zeroth Fourier cosine coefficient formula `cosCoeffEven 0 w = (ŵ(0)).re`. -/
theorem cosCoeffEven_zero_apply (w : L2Even) :
    cosCoeffEven 0 w = (w.1.coeff 0).re := by simp [cosCoeffEven_apply]

/-- Nonzero-mode Fourier cosine coefficient formula `cosCoeffEven k w = 2 * (ŵ(k)).re`. -/
theorem cosCoeffEven_of_ne_zero {k : ℕ} (hk : k ≠ 0) (w : L2Even) :
    cosCoeffEven k w = 2 * (w.1.coeff k).re := by simp [cosCoeffEven_apply, hk]

private lemma single_pair_isReal {s : ℝ} (k : ℕ) (z : ℂ) :
    (CircleSobolev.single (s := s) (k : ℤ) z +
      CircleSobolev.single (s := s) (-(k : ℤ)) (star z)).IsReal := by
  intro n
  simp only [CircleSobolev.coeff_add, Pi.add_apply, CircleSobolev.coeff_single,
    Pi.single_apply]
  split_ifs <;> try omega
  all_goals simp_all [add_comm]

private lemma single_pair_isOdd {s : ℝ} (k : ℕ) (hk : 1 ≤ k) (z : ℂ) :
    (CircleSobolev.single (s := s) (k : ℤ) z +
      CircleSobolev.single (s := s) (-(k : ℤ)) (-z)).IsOdd := by
  intro n
  simp only [CircleSobolev.coeff_add, Pi.add_apply, CircleSobolev.coeff_single,
    Pi.single_apply]
  split_ifs <;> try omega
  all_goals ring

private lemma single_pair_isEven {s : ℝ} (k : ℕ) (z : ℂ) :
    (CircleSobolev.single (s := s) (k : ℤ) z +
      CircleSobolev.single (s := s) (-(k : ℤ)) z).IsEven := by
  intro n
  simp only [CircleSobolev.coeff_add, Pi.add_apply, CircleSobolev.coeff_single,
    Pi.single_apply]
  split_ifs <;> try omega
  all_goals ring

private lemma single_sinMode_mem (k : ℕ) :
    (if k = 0 then (0 : CircleSobolev 3 ℂ) else
      CircleSobolev.single (k : ℤ) (-Complex.I / 2) +
        CircleSobolev.single (-(k : ℤ)) (Complex.I / 2)) ∈ H3Odd := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk0 : k ≠ 0 := by omega
    have hstar : (Complex.I / 2 : ℂ) = star (-Complex.I / 2) := by simp [div_eq_mul_inv]
    have hneg : (Complex.I / 2 : ℂ) = -(-Complex.I / 2) := by ring
    simp only [hk0, ↓reduceIte]
    exact ⟨hstar ▸ single_pair_isReal k (-Complex.I / 2),
      hneg ▸ single_pair_isOdd k hk (-Complex.I / 2)⟩

/-- The `k`-th Fourier sine mode `σ ↦ sin(k σ)` in `H^3_odd` (`0` when `k = 0`). -/
def sinMode (k : ℕ) : H3Odd :=
  ⟨if k = 0 then (0 : CircleSobolev 3 ℂ) else
    CircleSobolev.single (k : ℤ) (-Complex.I / 2) +
      CircleSobolev.single (-(k : ℤ)) (Complex.I / 2),
    single_sinMode_mem k⟩

/-- At `k = 0`, `sinMode 0 = 0`. -/
@[simp]
theorem sinMode_zero : sinMode 0 = 0 := by
  ext n
  simp [sinMode]

/-- Coercion of `sinMode k` (`k ≥ 1`) to `CircleSobolev 3 ℂ`. -/
theorem coe_sinMode_of_pos {k : ℕ} (hk : 1 ≤ k) :
    (sinMode k : CircleSobolev 3 ℂ) =
      CircleSobolev.single (k : ℤ) (-Complex.I / 2) +
        CircleSobolev.single (-(k : ℤ)) (Complex.I / 2) := by
  have hk0 : k ≠ 0 := by omega
  simp [sinMode, hk0]

/-- Fourier coefficients of `sinMode k` for `k ≥ 1`. -/
theorem coeff_sinMode {k : ℕ} (hk : 1 ≤ k) (n : ℤ) :
    (sinMode k).1.coeff n =
      (if n = k then -Complex.I / 2 else 0) +
        (if n = -(k : ℤ) then Complex.I / 2 else 0) := by
  simp [coe_sinMode_of_pos hk, Pi.single_apply]

private lemma single_cosMode_mem (k : ℕ) :
    (if k = 0 then CircleSobolev.single (s := 0) (0 : ℤ) (1 : ℂ) else
      CircleSobolev.single (k : ℤ) (1 / 2) +
        CircleSobolev.single (-(k : ℤ)) (1 / 2)) ∈ L2Even := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩ <;>
      · rcases eq_or_ne n 0 with rfl | hn
        · simp
        · simp [hn]
  · have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte]
    refine ⟨?_, single_pair_isEven k (1 / 2)⟩
    simpa [Complex.star_def] using single_pair_isReal (s := 0) k (1 / 2 : ℂ)

/-- The `k`-th Fourier cosine mode `σ ↦ cos(k σ)` in `L^2_even`. -/
def cosMode (k : ℕ) : L2Even :=
  ⟨if k = 0 then CircleSobolev.single 0 1 else
    CircleSobolev.single (k : ℤ) (1 / 2) + CircleSobolev.single (-(k : ℤ)) (1 / 2),
    single_cosMode_mem k⟩

/-- At `k = 0`, `cosMode 0 = constL2Even 1`. -/
@[simp]
theorem cosMode_zero : cosMode 0 = constL2Even 1 := by
  ext n
  simp [cosMode, coe_constL2Even]

/-- Coercion of `cosMode k` (`k ≥ 1`) to `CircleSobolev 0 ℂ`. -/
theorem coe_cosMode_of_pos {k : ℕ} (hk : 1 ≤ k) :
    (cosMode k : CircleSobolev 0 ℂ) =
      CircleSobolev.single (k : ℤ) (1 / 2) + CircleSobolev.single (-(k : ℤ)) (1 / 2) := by
  have hk0 : k ≠ 0 := by omega
  simp [cosMode, hk0]

/-- Fourier coefficients of `cosMode k` for `k ≥ 1`. -/
theorem coeff_cosMode_of_pos {k : ℕ} (hk : 1 ≤ k) (n : ℤ) :
    (cosMode k).1.coeff n =
      (if n = k then (1 / 2 : ℂ) else 0) + (if n = -(k : ℤ) then (1 / 2 : ℂ) else 0) := by
  simp [coe_cosMode_of_pos hk, Pi.single_apply]

/-- Biorthogonality of `sinCoeffOdd` and `sinMode` for `k ≥ 1`. -/
@[simp]
theorem sinCoeffOdd_sinMode (j : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    sinCoeffOdd j (sinMode k) = if j = k then 1 else 0 := by
  have hk0 : k ≠ 0 := by omega
  rw [sinCoeffOdd_apply, coeff_sinMode hk]
  by_cases hj : j = k
  · subst hj
    simp [hk0]
    norm_num
  · simp [hj, hk0]

/-- Biorthogonality of `cosCoeffEven` and `cosMode`. -/
@[simp]
theorem cosCoeffEven_cosMode (j k : ℕ) :
    cosCoeffEven j (cosMode k) = if j = k then 1 else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [cosMode_zero, cosCoeffEven_apply]
    by_cases hj : j = 0 <;> simp [hj]
  · have hk0 : k ≠ 0 := by omega
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [cosCoeffEven_zero_apply, coeff_cosMode_of_pos hk]
      have h1 : (0 : ℤ) ≠ k := by omega
      have h2 : (0 : ℕ) ≠ k := by omega
      simp [hk0, h1, h2]
    · have hj0 : j ≠ 0 := by omega
      rw [cosCoeffEven_of_ne_zero hj0, coeff_cosMode_of_pos hk]
      by_cases hjk : j = k
      · subst hjk; simp [hj0]
      · simp [hjk, hj0, hk0]

/-- Every sine mode `sinMode k` with `k ≥ 1` is nonzero. -/
theorem sinMode_ne_zero {k : ℕ} (hk : 1 ≤ k) : sinMode k ≠ 0 := by
  intro h
  have h1 := congrArg (sinCoeffOdd k) h
  rw [sinCoeffOdd_sinMode k hk, map_zero] at h1
  simp at h1

/-- Every cosine mode `cosMode k` is nonzero. -/
theorem cosMode_ne_zero (k : ℕ) : cosMode k ≠ 0 := by
  intro h
  have h1 := congrArg (cosCoeffEven k) h
  rw [cosCoeffEven_cosMode k k, map_zero] at h1
  simp at h1

/-- First derivative of the `k`-th sine mode: `(sin (k σ))' = k cos (k σ)`. -/
@[simp]
theorem derivH3OddToL2_sinMode (k : ℕ) :
    derivH3OddToL2 (sinMode k) = (k : ℝ) • cosMode k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hne : (k : ℤ) ≠ -(k : ℤ) := by omega
    apply Subtype.ext
    ext n
    rw [coeff_derivH3OddToL2, two_pi_mul_I_mul_div, coeff_sinMode hk, Submodule.coe_smul,
      CircleSobolev.coeff_real_smul, Pi.smul_apply, coeff_cosMode_of_pos hk, Complex.real_smul]
    by_cases h1 : n = k
    · subst h1
      simp only [↓reduceIte, hne, add_zero, Int.cast_natCast]
      calc Complex.I * (k : ℂ) * (-Complex.I / 2) = -(Complex.I ^ 2) * (k : ℂ) / 2 := by ring
        _ = (k : ℂ) * (1 / 2) := by rw [Complex.I_sq]; ring
    · by_cases h2 : n = -(k : ℤ)
      · subst h2
        simp only [h1, ↓reduceIte, zero_add, Int.cast_neg, Int.cast_natCast]
        calc Complex.I * -(k : ℂ) * (Complex.I / 2) = -(Complex.I ^ 2) * (k : ℂ) / 2 := by ring
          _ = (k : ℂ) * (1 / 2) := by rw [Complex.I_sq]; ring
      · simp [h1, h2]

/-- Third derivative of the `k`-th sine mode: `(sin (k σ))''' = -k^3 cos (k σ)`. -/
@[simp]
theorem deriv3H3Odd_sinMode (k : ℕ) :
    deriv3H3Odd (sinMode k) = -((k : ℝ) ^ 3) • cosMode k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hne : (k : ℤ) ≠ -(k : ℤ) := by omega
    apply Subtype.ext
    ext n
    rw [coeff_deriv3H3Odd, coeff_sinMode hk, Submodule.coe_smul, CircleSobolev.coeff_real_smul,
      Pi.smul_apply, coeff_cosMode_of_pos hk, Complex.real_smul]
    by_cases h1 : n = k
    · subst h1
      simp only [↓reduceIte, hne, add_zero, Int.cast_natCast, Complex.ofReal_neg,
        Complex.ofReal_pow]
      calc -Complex.I * (k : ℂ) ^ 3 * (-Complex.I / 2) =
            Complex.I ^ 2 * (k : ℂ) ^ 3 / 2 := by ring
        _ = -((k : ℂ) ^ 3) * (1 / 2) := by rw [Complex.I_sq]; ring
    · by_cases h2 : n = -(k : ℤ)
      · subst h2
        simp only [h1, ↓reduceIte, zero_add, Int.cast_neg, Int.cast_natCast, Complex.ofReal_neg,
          Complex.ofReal_pow]
        calc -Complex.I * (-(k : ℂ)) ^ 3 * (Complex.I / 2) =
              Complex.I ^ 2 * (k : ℂ) ^ 3 / 2 := by ring
          _ = -((k : ℂ) ^ 3) * (1 / 2) := by rw [Complex.I_sq]; ring
      · simp [h1, h2]

/-- The `k`-th cosine coefficient of `derivH3OddToL2 v` equals `k * sinCoeffOdd k v`. -/
theorem cosCoeffEven_derivH3OddToL2 (k : ℕ) (v : H3Odd) :
    cosCoeffEven k (derivH3OddToL2 v) = (k : ℝ) * sinCoeffOdd k v := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [cosCoeffEven_apply]
  · have hcoeff : (derivH3OddToL2 v).1.coeff k = Complex.I * (k : ℂ) * v.1.coeff k := by
      rw [coeff_derivH3OddToL2, two_pi_mul_I_mul_div]
      push_cast
      rfl
    have hre : (v.1.coeff k).re = 0 := v.2.1.coeff_re_eq_zero_of_isOdd v.2.2 k
    rw [cosCoeffEven_of_ne_zero (by omega), hcoeff, sinCoeffOdd_apply]
    simp [Complex.mul_re, hre]
    ring

/-- The `k`-th cosine coefficient of `deriv3H3Odd v` equals `-k^3 * sinCoeffOdd k v`. -/
theorem cosCoeffEven_deriv3H3Odd (k : ℕ) (v : H3Odd) :
    cosCoeffEven k (deriv3H3Odd v) = -((k : ℝ) ^ 3) * sinCoeffOdd k v := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [cosCoeffEven_apply]
  · have hre : (v.1.coeff k).re = 0 := v.2.1.coeff_re_eq_zero_of_isOdd v.2.2 k
    have hcoeff : (deriv3H3Odd v).1.coeff k =
        -Complex.I * (((k : ℝ) ^ 3 : ℝ) : ℂ) * v.1.coeff k := by
      rw [coeff_deriv3H3Odd]
      push_cast
      rfl
    rw [cosCoeffEven_of_ne_zero (by omega), hcoeff, sinCoeffOdd_apply]
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, hre]
    ring

/-- Cosine coefficients of a constant `L^2_even` element. -/
@[simp]
theorem cosCoeffEven_constL2Even (k : ℕ) (c : ℝ) :
    cosCoeffEven k (constL2Even c) = if k = 0 then c else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [cosCoeffEven_apply]
  · simp [cosCoeffEven_of_ne_zero hk, hk]

/-- Completeness of the sine coefficients in `H^3_odd`: an element of `H^3_odd` all of whose
sine coefficients vanish is `0`. -/
theorem eq_zero_of_forall_sinCoeffOdd_eq_zero {v : H3Odd}
    (h : ∀ k : ℕ, sinCoeffOdd k v = 0) : v = 0 := by
  apply Subtype.ext; apply CircleSobolev.ext; ext n
  have hre : (v.1.coeff n).re = 0 := v.2.1.coeff_re_eq_zero_of_isOdd v.2.2 n
  have him : (v.1.coeff n).im = 0 := by
    rcases n with k | k
    · have hk := h k; rw [sinCoeffOdd_apply] at hk
      change (v.1.coeff (k : ℤ)).im = 0; linarith
    · have hk := h (k + 1); rw [sinCoeffOdd_apply] at hk
      have him_pos : (v.1.coeff (k + 1 : ℕ)).im = 0 := by linarith
      have hneg : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
      rw [hneg, v.2.2 (k + 1 : ℕ), Complex.neg_im, him_pos, neg_zero]
  exact Complex.ext hre him

/-- Completeness of the cosine coefficients in `L^2_even`: an element of `L^2_even` all of
whose cosine coefficients vanish is `0`. -/
theorem eq_zero_of_forall_cosCoeffEven_eq_zero {w : L2Even}
    (h : ∀ k : ℕ, cosCoeffEven k w = 0) : w = 0 := by
  apply Subtype.ext; apply CircleSobolev.ext; ext n
  have him : (w.1.coeff n).im = 0 := w.2.1.coeff_im_eq_zero_of_isEven w.2.2 n
  have hre : (w.1.coeff n).re = 0 := by
    rcases n with k | k
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa [cosCoeffEven_apply] using h 0
      · have h' := h k; rw [cosCoeffEven_of_ne_zero (by omega)] at h'
        change (w.1.coeff (k : ℤ)).re = 0; linarith
    · have h' := h (k + 1); rw [cosCoeffEven_of_ne_zero (by omega)] at h'
      have hre_pos : (w.1.coeff (k + 1 : ℕ)).re = 0 := by linarith
      have hneg : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
      rw [hneg, w.2.2 (k + 1 : ℕ)]; exact hre_pos
  exact Complex.ext hre him

/-- Construction of an `H^3_odd` loop from weighted sine coefficients: given `b : ℕ → ℝ` with
`∑ k, ((1 + k)^3 * |b k|)^2 < ∞`, there exists `v : H^3_odd` whose `k`-th sine coefficient is
`b k` for every `k ≥ 1`. -/
theorem exists_h3Odd_of_weighted_coeffs {b : ℕ → ℝ}
    (hb : Summable fun k : ℕ ↦ ((1 + (k : ℝ)) ^ 3 * |b k|) ^ 2) :
    ∃ v : H3Odd, ∀ k : ℕ, 1 ≤ k → sinCoeffOdd k v = b k := by
  let c : ℤ → ℂ := fun n ↦
    if n = 0 then 0 else if 0 < n then -(((b n.natAbs / 2 : ℝ) : ℂ) * Complex.I)
      else ((b n.natAbs / 2 : ℝ) : ℂ) * Complex.I
  have hbound : ∀ n : ℤ,
      (CircleSobolev.weight 3 n * ‖c n‖) ^ 2 ≤
        (1 / 4 : ℝ) * ((1 + (n.natAbs : ℝ)) ^ 3 * |b n.natAbs|) ^ 2 := by
    intro n
    have hw : CircleSobolev.weight 3 n = (1 + (n.natAbs : ℝ)) ^ (3 : ℕ) := by
      rw [CircleSobolev.weight_def, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hw]
    by_cases hn0 : n = 0
    · simp only [c, hn0, ↓reduceIte, norm_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      positivity
    · have hnorm : ‖c n‖ = |b n.natAbs| / 2 := by
        by_cases hpos : 0 < n <;> simp [c, hn0, hpos, Complex.norm_real]
      rw [hnorm]; apply le_of_eq; ring
  have hsum_nat : Summable fun k : ℕ ↦ (1 / 4 : ℝ) * ((1 + (k : ℝ)) ^ 3 * |b k|) ^ 2 :=
    hb.mul_left _
  have hmem : Memℓp (fun n : ℤ ↦ CircleSobolev.weight 3 n • c n) 2 := by
    rw [CircleSobolev.memℓp_weight_smul_iff]
    exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hbound
      (Summable.of_nat_of_neg (by simpa using hsum_nat) (by simpa [Int.natAbs_neg] using hsum_nat))
  let a : CircleSobolev 3 ℂ := ⟨c, hmem⟩
  have ha_real : a.IsReal := fun n ↦ by
    change c (-n) = star (c n); simp only [c, Int.natAbs_neg]; split_ifs <;> try omega
    all_goals simp
  have ha_odd : a.IsOdd := fun n ↦ by
    change c (-n) = -c n; simp only [c, Int.natAbs_neg]; split_ifs <;> try omega
    all_goals ring
  refine ⟨⟨a, ha_real, ha_odd⟩, fun k hk ↦ ?_⟩
  rw [sinCoeffOdd_apply]
  change -2 * (c k).im = b k
  dsimp only [c]
  split_ifs <;> try omega
  simp [Complex.mul_im]
  ring

end Papers.arxiv_2507_20918
