module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Gerasimov, Dmitry R. Lebedev,
   and Sergey V. Oblezin, "Global $GL_2$ Hecke-Baxter operator", arXiv:2507.09979 (v2),
   https://arxiv.org/abs/2507.09979. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Defs
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Data.Int.GCD
import Mathlib.Data.PNat.Basic

/-!
# Arithmetic Matrix Coset Decompositions and $\mathrm{GL}_2(\mathbb{Z})$ Zeta Function

Lean 4 formalization of the arithmetic matrix coset decompositions and $\mathrm{GL}_2(\mathbb{Z})$
zeta function from `HBGL2Qv2.tex` (`arXiv:2507.09979` v2):

1. **Borel subgroup $B(\mathbb{Z}) \le \mathrm{GL}_2(\mathbb{Z})$ and Lemma 3.2 (`\label{BZG}`)**:
   `borelGL2Z`, `mem_borelGL2Z_iff_exists`, `PrimitivePair`, `borelCosetRep`,
   `existsUnique_borelCosetRep`, `gl2ZBorelQuotEquiv`, and `swapGL2Z_det_neg_one`.
2. **Upper-triangular coset representatives and Lemma 4.1**:
   `UpperTriRepIndex`, `upperTriRepMat`, `existsUnique_gl2Z_mul_upperTriRep`,
   `card_upperTriRepIndex`, `Mat2StarRepIndex`, `mat2StarRepMat`,
   `existsUnique_gl2Z_mul_mat2StarRep`, and `not_exists_upperTriRep_pos_b_one`.
3. **The $\mathrm{GL}_2$ zeta function and Lemma 4.2**:
   `gl2Zeta`, `summable_gl2Zeta`, `gl2Zeta_eq_riemannZeta_mul`, and `gl2Zeta_eq_tsum_sigma`.

## Source correspondence

- Lemma 3.2 (`HBGL2Qv2.tex:1265-1333`, `\label{BZG}`, eqs. `(3.24)`–`(3.30)`):
  `borelGL2Z`, `mem_borelGL2Z_iff_exists`, `PrimitivePair`, `borelCosetRep`,
  `existsUnique_borelCosetRep`, `gl2ZBorelQuotEquiv`, `swapGL2Z_det_neg_one`.
- Lemma 4.1 (`HBGL2Qv2.tex:1539-1638`, eqs. `(4.5)`–`(4.8)`):
  `UpperTriRepIndex`, `upperTriRepMat`, `existsUnique_gl2Z_mul_upperTriRep`,
  `card_upperTriRepIndex`, `Mat2StarRepIndex`, `mat2StarRepMat`,
  `existsUnique_gl2Z_mul_mat2StarRep`, `not_exists_upperTriRep_pos_b_one`.
- Lemma 4.2 (`HBGL2Qv2.tex:1678-1712`, eqs. `(4.17)`–`(4.21)`):
  `gl2Zeta`, `summable_gl2Zeta`, `gl2Zeta_eq_riemannZeta_mul`, `gl2Zeta_eq_tsum_sigma`.
-/

public section

namespace Papers.arxiv_2507_09979
namespace HeckeBaxter

open Matrix

/-! ### Auxiliary $2 \times 2$ integer matrix helpers -/

protected lemma matrix_fin_two_eq_of (M : Matrix (Fin 2) (Fin 2) ℤ) :
    M = Matrix.of ![![M 0 0, M 0 1], ![M 1 0, M 1 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

protected lemma mul_fin_two_entries (a b c d e f g h : ℤ) :
    Matrix.of ![![a, b], ![c, d]] * Matrix.of ![![e, f], ![g, h]] =
      Matrix.of ![![a * e + b * g, a * f + b * h], ![c * e + d * g, c * f + d * h]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma gl2Z_mul_apply_00 (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    (A * B) 0 0 = A 0 0 * B 0 0 + A 0 1 * B 1 0 := by simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma gl2Z_mul_apply_01 (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    (A * B) 0 1 = A 0 0 * B 0 1 + A 0 1 * B 1 1 := by simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma gl2Z_mul_apply_10 (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    (A * B) 1 0 = A 1 0 * B 0 0 + A 1 1 * B 1 0 := by simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma gl2Z_mul_apply_11 (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    (A * B) 1 1 = A 1 0 * B 0 1 + A 1 1 * B 1 1 := by simp [Matrix.mul_apply, Fin.sum_univ_two]

protected lemma mat_entry {A B : Matrix (Fin 2) (Fin 2) ℤ} (h : A = B) (i j : Fin 2) :
    A i j = B i j := congrFun₂ h i j

private lemma gl2Z_det_unit_mul (g : GL (Fin 2) ℤ) :
    ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0) * ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1) -
      ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1) * ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0) =
      (g.det : ℤ) := by rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]

protected lemma gl2Z_cancel_left {g : GL (Fin 2) ℤ} {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (h : A = (g : Matrix (Fin 2) (Fin 2) ℤ) * B) :
    ((g⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) * A = B := by
  rw [h, ← Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.GeneralLinearGroup.coe_one, Matrix.one_mul]

protected lemma gl2Z_col0_zero_absurd (g : GL (Fin 2) ℤ)
    (h0 : (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 0)
    (h1 : (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0) : False := by
  have hdet := gl2Z_det_unit_mul g
  rw [h0, h1, zero_mul, mul_zero, sub_self] at hdet; exact g.det.ne_zero hdet.symm

private lemma int_unit_or_neg (x : ℤ) (hx : IsUnit x) : x = 1 ∨ x = -1 := Int.isUnit_iff.mp hx

protected lemma int_unit_sq (ε : ℤˣ) : (ε : ℤ) * (ε : ℤ) = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num

protected lemma int_unit_natAbs (ε : ℤˣ) : (ε : ℤ).natAbs = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> decide

protected lemma int_sign_unit {x : ℤ} (hx : x ≠ 0) :
    ∃ (ε : ℤˣ) (q : ℕ+), x = (ε : ℤ) * (q : ℤ) := by
  by_cases hpos : 0 < x
  · exact ⟨1, ⟨x.natAbs, Int.natAbs_pos.mpr hx⟩, by simp [Int.natAbs_of_nonneg hpos.le]⟩
  · have hneg : x < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx
    exact ⟨-1, ⟨x.natAbs, Int.natAbs_pos.mpr hx⟩,
      by simp [Int.ofNat_natAbs_of_nonpos hneg.le]⟩

protected lemma int_sign_unit_unique {ε₁ ε₂ : ℤˣ} {q₁ q₂ : ℕ+}
    (h : (ε₁ : ℤ) * (q₁ : ℤ) = (ε₂ : ℤ) * (q₂ : ℤ)) : ε₁ = ε₂ ∧ q₁ = q₂ := by
  have hq : (q₁ : ℕ) = (q₂ : ℕ) := by
    have habs := congrArg Int.natAbs h
    rcases Int.units_eq_one_or ε₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or ε₂ with rfl | rfl <;> simpa using habs
  have hq' : q₁ = q₂ := PNat.coe_injective hq; subst hq'
  exact ⟨Units.ext (mul_right_cancel₀ (by exact_mod_cast q₁.ne_zero) h), rfl⟩

protected lemma exists_sl2Z_col_gcd (x z : ℤ) (h : x ≠ 0 ∨ z ≠ 0) :
    ∃ (u v x' z' : ℤ) (g : ℕ+),
      u * x' + v * z' = 1 ∧ x = x' * (g : ℤ) ∧ z = z' * (g : ℤ) := by
  set gn : ℕ := Int.gcd x z
  have hg_pos : 0 < gn := by
    rcases h with h0 | h0
    · exact Int.gcd_pos_of_ne_zero_left z h0
    · exact Int.gcd_pos_of_ne_zero_right x h0
  obtain ⟨x', z', hcop, hx_eq, hz_eq⟩ := Int.exists_gcd_one hg_pos
  have hbez : (1 : ℤ) = x' * Int.gcdA x' z' + z' * Int.gcdB x' z' := by
    have h0 := Int.gcd_eq_gcd_ab x' z'; rwa [hcop, Int.natCast_one] at h0
  exact ⟨Int.gcdA x' z', Int.gcdB x' z', x', z', ⟨gn, hg_pos⟩,
    by linear_combination -hbez, hx_eq, hz_eq⟩

/-- Construct an element of `GL (Fin 2) ℤ` from matrix entries with determinant `ε : ℤˣ`. -/
@[expose] protected def mkGL2Z (a b c d : ℤ) (ε : ℤˣ) (h : a * d - b * c = (ε : ℤ)) :
    GL (Fin 2) ℤ where
  val := Matrix.of ![![a, b], ![c, d]]
  inv := Matrix.of ![![(ε : ℤ) * d, -((ε : ℤ) * b)], ![-((ε : ℤ) * c), (ε : ℤ) * a]]
  val_inv := by
    rw [HeckeBaxter.mul_fin_two_entries]; rcases Int.units_eq_one_or ε with rfl | rfl <;>
      · simp only [Units.val_one, Units.val_neg] at h ⊢
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
  inv_val := by
    rw [HeckeBaxter.mul_fin_two_entries]; rcases Int.units_eq_one_or ε with rfl | rfl <;>
      · simp only [Units.val_one, Units.val_neg] at h ⊢
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith

protected lemma mkGL2Z_coe (a b c d : ℤ) (ε : ℤˣ) (h : a * d - b * c = (ε : ℤ)) :
    (HeckeBaxter.mkGL2Z a b c d ε h : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![a, b], ![c, d]] := rfl

/-- Construct an element of `GL (Fin 2) ℤ` from matrix entries with determinant `1`. -/
@[expose] protected def mkSL2Z (a b c d : ℤ) (h : a * d - b * c = 1) : GL (Fin 2) ℤ :=
  HeckeBaxter.mkGL2Z a b c d 1 h

protected lemma mkSL2Z_coe (a b c d : ℤ) (h : a * d - b * c = 1) :
    (HeckeBaxter.mkSL2Z a b c d h : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![a, b], ![c, d]] := rfl

/-- The swap matrix `!![0, 1; 1, 0]` in `GL (Fin 2) ℤ`. -/
@[expose] protected def swapGL2Z : GL (Fin 2) ℤ := HeckeBaxter.mkGL2Z 0 1 1 0 (-1) (by decide)

protected lemma swapGL2Z_coe :
    (HeckeBaxter.swapGL2Z : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![(0 : ℤ), 1], ![1, 0]] := rfl

/-- Erratum witness for Lemma 3.2 (`HBGL2Qv2.tex:1287, 1293`): the cusp representative
`!![0, 1; 1, 0]` has determinant `-1 ≠ 1`. -/
theorem swapGL2Z_det_neg_one :
    (HeckeBaxter.swapGL2Z : Matrix (Fin 2) (Fin 2) ℤ).det = -1 ∧
      (HeckeBaxter.swapGL2Z : Matrix (Fin 2) (Fin 2) ℤ).det ≠ 1 := by
  rw [HeckeBaxter.swapGL2Z_coe, Matrix.det_fin_two_of]
  norm_num

/-! ### Section 1: Borel subgroup `B(ℤ) ≤ GL₂(ℤ)` and Lemma 3.2 -/

/-- The lower-triangular integral Borel subgroup $B(\mathbb{Z}) \le \mathrm{GL}_2(\mathbb{Z})$,
consisting of matrices whose upper-right entry vanishes. -/
@[expose] def borelGL2Z : Subgroup (GL (Fin 2) ℤ) where
  carrier := { β | (β : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change ((a * b : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0
    rw [Matrix.GeneralLinearGroup.coe_mul, gl2Z_mul_apply_01, ha, hb, mul_zero,
      zero_mul, add_zero]
  inv_mem' {a} ha := by
    change ((a⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0
    have hmul : ((a : Matrix (Fin 2) (Fin 2) ℤ) *
        ((a⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) 0 1 = 0 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
      simp
    have ha00_ne : (a : Matrix (Fin 2) (Fin 2) ℤ) 0 0 ≠ 0 := fun h0 ↦ by
      have hdet := gl2Z_det_unit_mul a
      rw [h0, ha, zero_mul, zero_mul, sub_zero] at hdet; exact a.det.ne_zero hdet.symm
    rw [gl2Z_mul_apply_01, ha, zero_mul, add_zero, mul_eq_zero] at hmul
    exact hmul.resolve_left ha00_ne

/-- Defining characterization of `borelGL2Z`. -/
theorem borelGL2Z_def : (borelGL2Z : Set (GL (Fin 2) ℤ)) =
    { β : GL (Fin 2) ℤ | (β : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 } := rfl

@[simp] theorem mem_borelGL2Z_iff (β : GL (Fin 2) ℤ) :
    β ∈ borelGL2Z ↔ (β : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := Iff.rfl

/-- Explicit diagonal-unit parameterization of $B(\mathbb{Z})$ (eq. `(3.24)`). -/
theorem mem_borelGL2Z_iff_exists (β : GL (Fin 2) ℤ) :
    β ∈ borelGL2Z ↔ ∃ (ε₁ ε₂ : ℤˣ) (r : ℤ),
      (β : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![(ε₁ : ℤ), 0], ![r, (ε₂ : ℤ)]] := by
  constructor
  · intro hβ; have h01 : (β : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := hβ
    have hdet : ((β : Matrix (Fin 2) (Fin 2) ℤ) 0 0) * ((β : Matrix (Fin 2) (Fin 2) ℤ) 1 1) =
        (β.det : ℤ) := by
      have h := gl2Z_det_unit_mul β
      rw [h01, zero_mul, sub_zero] at h; exact h
    obtain ⟨ε₁, hε₁⟩ := isUnit_of_mul_isUnit_left (hdet ▸ β.det.isUnit)
    obtain ⟨ε₂, hε₂⟩ := isUnit_of_mul_isUnit_right (hdet ▸ β.det.isUnit)
    refine ⟨ε₁, ε₂, (β : Matrix (Fin 2) (Fin 2) ℤ) 1 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [h01, hε₁, hε₂]
  · rintro ⟨ε₁, ε₂, r, hr⟩; rw [mem_borelGL2Z_iff, hr]; rfl

/-- Construct an element of `borelGL2Z` from diagonal units `ε₁, ε₂ : ℤˣ` and lower-left
entry `r : ℤ`. -/
@[expose] protected def mkBorelGL2Z (ε₁ ε₂ : ℤˣ) (r : ℤ) : borelGL2Z :=
  ⟨HeckeBaxter.mkGL2Z (ε₁ : ℤ) 0 r (ε₂ : ℤ) (ε₁ * ε₂) (by simp),
    by rw [mem_borelGL2Z_iff, HeckeBaxter.mkGL2Z_coe]; rfl⟩

protected lemma mkBorelGL2Z_coe (ε₁ ε₂ : ℤˣ) (r : ℤ) :
    ((HeckeBaxter.mkBorelGL2Z ε₁ ε₂ r).1 : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![(ε₁ : ℤ), 0], ![r, (ε₂ : ℤ)]] := rfl

protected lemma scalar_mem_borelGL2Z (ε : ℤˣ) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) ε ∈ borelGL2Z := by
  rw [mem_borelGL2Z_iff, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]; simp

/-- Canonical representatives for primitive integer pairs $(m, n) \in \mathbb{Z}^2 \setminus \{0\}$
modulo $\pm 1$: either $n > 0$ with $\gcd(m, n) = 1$, or $(m, n) = (1, 0)$. -/
abbrev PrimitivePair : Type :=
  { p : ℤ × ℤ // Int.gcd p.1 p.2 = 1 ∧ (0 < p.2 ∨ (p.2 = 0 ∧ p.1 = 1)) }

/-- Coprimality of a `PrimitivePair`. -/
theorem PrimitivePair.gcd_eq_one (p : PrimitivePair) : Int.gcd p.1.1 p.1.2 = 1 := p.2.1

/-- Nonnegativity of the second coordinate of a `PrimitivePair`. -/
theorem PrimitivePair.snd_nonneg (p : PrimitivePair) : 0 ≤ p.1.2 := by
  rcases p.2.2 with h | ⟨h, _⟩ <;> [exact h.le; simp [h]]

/-- If the second coordinate of a `PrimitivePair` vanishes, the first coordinate equals `1`. -/
theorem PrimitivePair.fst_eq_one_of_snd_eq_zero {p : PrimitivePair} (hp : p.1.2 = 0) :
    p.1.1 = 1 := by rcases p.2.2 with h | ⟨_, h1⟩ <;> [omega; exact h1]

/-- Two `PrimitivePair`s differing by a sign unit `ε : ℤˣ` must be equal with `ε = 1`. -/
theorem PrimitivePair.eq_of_unit_smul {p₁ p₂ : PrimitivePair} {ε : ℤˣ}
    (h₁ : p₁.1.1 = (ε : ℤ) * p₂.1.1) (h₂ : p₁.1.2 = (ε : ℤ) * p₂.1.2) :
    p₁ = p₂ ∧ ε = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [Units.val_one, one_mul] at h₁ h₂; exact ⟨Subtype.ext (Prod.ext h₁ h₂), rfl⟩
  · exfalso; have hn1 := p₁.snd_nonneg; have hn2 := p₂.snd_nonneg
    simp only [Units.val_neg, Units.val_one, neg_mul, one_mul] at h₁ h₂
    have hn0 : p₁.1.2 = 0 ∧ p₂.1.2 = 0 := by omega
    have hm1 := p₁.fst_eq_one_of_snd_eq_zero hn0.1
    have hm2 := p₂.fst_eq_one_of_snd_eq_zero hn0.2; omega

/-- Canonical `PrimitivePair` representative for a coprime integer pair `(m, n)`. -/
@[expose] def primitivePairOfCoprime (m n : ℤ) (h : Int.gcd m n = 1) : PrimitivePair :=
  if hn : 0 < n then ⟨(m, n), h, Or.inl hn⟩
  else if hn' : n < 0 then ⟨(-m, -n), by simpa [Int.gcd] using h, Or.inl (by omega)⟩
  else ⟨(1, 0), by decide, Or.inr ⟨rfl, rfl⟩⟩

/-- Sign unit relating a coprime pair `(m, n)` to `primitivePairOfCoprime m n h`. -/
@[expose] def primitivePairSign (m n : ℤ) : ℤˣ :=
  if 0 < n then 1 else if n < 0 then -1 else if 0 ≤ m then 1 else -1

/-- Every coprime pair `(m, n)` equals
`primitivePairSign m n • (primitivePairOfCoprime m n h).1`. -/
theorem primitivePairOfCoprime_spec (m n : ℤ) (h : Int.gcd m n = 1) :
    m = (primitivePairSign m n : ℤ) * (primitivePairOfCoprime m n h).1.1 ∧
      n = (primitivePairSign m n : ℤ) * (primitivePairOfCoprime m n h).1.2 := by
  unfold primitivePairOfCoprime primitivePairSign; split_ifs with h1 h2 h3
  · simp
  · simp
  · have hn0 : n = 0 := by omega
    rw [hn0] at h
    have hnat : m.natAbs = 1 := by simpa using h
    rcases Int.natAbs_eq_iff.mp hnat with rfl | rfl
    · simp [hn0]
    · norm_num at h3
  · have hn0 : n = 0 := by omega
    rw [hn0] at h
    have hnat : m.natAbs = 1 := by simpa using h
    rcases Int.natAbs_eq_iff.mp hnat with rfl | rfl
    · norm_num at h3
    · simp [hn0]

/-- Coprimality of the second column of any `g : GL (Fin 2) ℤ`. -/
theorem gl2Z_col_gcd_one (g : GL (Fin 2) ℤ) :
    Int.gcd ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1) ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1) = 1 := by
  have hdvd : (Int.gcd ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1)
      ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1) : ℤ) ∣ (g.det : ℤ) := by
    rw [← gl2Z_det_unit_mul g]
    exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
  have hu := isUnit_of_dvd_unit hdvd g.det.isUnit; rw [Int.isUnit_iff] at hu; omega

/-- Canonical `PrimitivePair` extracted from the second column of `g : GL (Fin 2) ℤ`. -/
@[expose] def colPrimitivePair (g : GL (Fin 2) ℤ) : PrimitivePair :=
  primitivePairOfCoprime ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1)
    ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1) (gl2Z_col_gcd_one g)

/-- Defining equation for `colPrimitivePair`. -/
theorem colPrimitivePair_def (g : GL (Fin 2) ℤ) :
    colPrimitivePair g = primitivePairOfCoprime ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1)
      ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1) (gl2Z_col_gcd_one g) := rfl

/-- Bézout-normalized first column bounds and determinant identity for `borelCosetRep`. -/
protected theorem borelCosetRep_bezout_spec (p : PrimitivePair) (hp : p.1.2 ≠ 0) :
    0 ≤ (-Int.gcdA p.1.1 p.1.2) % p.1.2 ∧ (-Int.gcdA p.1.1 p.1.2) % p.1.2 < p.1.2 ∧
      (Int.gcdB p.1.1 p.1.2 - ((-Int.gcdA p.1.1 p.1.2) / p.1.2) * p.1.1) * p.1.2 -
        p.1.1 * ((-Int.gcdA p.1.1 p.1.2) % p.1.2) = 1 := by
  have hn_pos : 0 < p.1.2 := lt_of_le_of_ne p.snd_nonneg hp.symm
  refine ⟨Int.emod_nonneg _ hp, Int.emod_lt_of_pos _ hn_pos, ?_⟩
  have hbez := Int.gcd_eq_gcd_ab p.1.1 p.1.2; rw [p.gcd_eq_one, Int.natCast_one] at hbez
  rw [Int.emod_def (-Int.gcdA p.1.1 p.1.2) p.1.2]; linear_combination -hbez

/-- Explicit coset representatives $\gamma_{(m, n)} \in \mathrm{GL}_2(\mathbb{Z})$ for
$\mathrm{GL}_2(\mathbb{Z}) / B(\mathbb{Z})$ (eqs. `(3.26)`–`(3.30)`). -/
@[expose] def borelCosetRep (p : PrimitivePair) : GL (Fin 2) ℤ :=
  if hp : p.1.2 = 0 then HeckeBaxter.swapGL2Z
  else let l₀ := -Int.gcdA p.1.1 p.1.2
    HeckeBaxter.mkSL2Z (Int.gcdB p.1.1 p.1.2 - (l₀ / p.1.2) * p.1.1) p.1.1 (l₀ % p.1.2) p.1.2
      (HeckeBaxter.borelCosetRep_bezout_spec p hp).2.2

/-- Defining equation for `borelCosetRep`. -/
theorem borelCosetRep_def (p : PrimitivePair) :
    borelCosetRep p =
      if hp : p.1.2 = 0 then HeckeBaxter.swapGL2Z
      else let l₀ := -Int.gcdA p.1.1 p.1.2
        HeckeBaxter.mkSL2Z (Int.gcdB p.1.1 p.1.2 - (l₀ / p.1.2) * p.1.1) p.1.1 (l₀ % p.1.2)
          p.1.2 (HeckeBaxter.borelCosetRep_bezout_spec p hp).2.2 := rfl

@[simp] theorem borelCosetRep_zero_one (p : PrimitivePair) :
    (borelCosetRep p : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = p.1.1 := by
  rw [borelCosetRep_def]; split_ifs with hp
  · rw [p.fst_eq_one_of_snd_eq_zero hp, HeckeBaxter.swapGL2Z_coe]; rfl
  · rfl

@[simp] theorem borelCosetRep_one_one (p : PrimitivePair) :
    (borelCosetRep p : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = p.1.2 := by
  rw [borelCosetRep_def]; split_ifs with hp
  · rw [hp, HeckeBaxter.swapGL2Z_coe]; rfl
  · rfl

/-- Explicit matrix of `borelCosetRep p` when `p.1.2 = 0`. -/
theorem borelCosetRep_of_snd_eq_zero {p : PrimitivePair} (hp : p.1.2 = 0) :
    (borelCosetRep p : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![(0 : ℤ), 1], ![1, 0]] := by
  rw [borelCosetRep_def, dite_eq_left hp, HeckeBaxter.swapGL2Z_coe]

/-- Determinant of `borelCosetRep p` when `p.1.2 ≠ 0` is `1`. -/
theorem borelCosetRep_det_of_snd_ne_zero {p : PrimitivePair} (hp : p.1.2 ≠ 0) :
    ((borelCosetRep p).det : ℤ) = 1 := by
  rw [borelCosetRep_def, dite_eq_right hp, ← gl2Z_det_unit_mul,
    HeckeBaxter.mkSL2Z_coe]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (HeckeBaxter.borelCosetRep_bezout_spec p hp).2.2

/-- Determinant of `borelCosetRep p` when `p.1.2 = 0` is `-1`. -/
theorem borelCosetRep_det_of_snd_eq_zero {p : PrimitivePair} (hp : p.1.2 = 0) :
    ((borelCosetRep p).det : ℤ) = -1 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, borelCosetRep_of_snd_eq_zero hp,
    Matrix.det_fin_two_of]; norm_num

/-- Nonnegativity of `(borelCosetRep p) 1 0` when `p.1.2 ≠ 0`. -/
theorem borelCosetRep_one_zero_nonneg_of_snd_ne_zero {p : PrimitivePair} (hp : p.1.2 ≠ 0) :
    0 ≤ (borelCosetRep p : Matrix (Fin 2) (Fin 2) ℤ) 1 0 := by
  rw [borelCosetRep_def, dite_eq_right hp, HeckeBaxter.mkSL2Z_coe]
  exact (HeckeBaxter.borelCosetRep_bezout_spec p hp).1

/-- Strict upper bound `(borelCosetRep p) 1 0 < p.1.2` when `p.1.2 ≠ 0`. -/
theorem borelCosetRep_one_zero_lt_of_snd_ne_zero {p : PrimitivePair} (hp : p.1.2 ≠ 0) :
    (borelCosetRep p : Matrix (Fin 2) (Fin 2) ℤ) 1 0 < p.1.2 := by
  rw [borelCosetRep_def, dite_eq_right hp, HeckeBaxter.mkSL2Z_coe]
  exact (HeckeBaxter.borelCosetRep_bezout_spec p hp).2.1

/-- Uniqueness of the first column entries `(k, l)` satisfying `0 ≤ l < n` and `k * n - l * m = 1`
for `p = (m, n)` with `n ≠ 0` (eqs. `(3.28)`–`(3.29)`). -/
theorem borelCosetRep_unique_entries {p : PrimitivePair} (hp : p.1.2 ≠ 0) {k l : ℤ}
    (hl0 : 0 ≤ l) (hln : l < p.1.2) (hdet : k * p.1.2 - l * p.1.1 = 1) :
    (borelCosetRep p : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = k ∧
      (borelCosetRep p : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = l := by
  set k' := (borelCosetRep p : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  set l' := (borelCosetRep p : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  have hl'0 := borelCosetRep_one_zero_nonneg_of_snd_ne_zero hp
  have hl'n := borelCosetRep_one_zero_lt_of_snd_ne_zero hp
  have hdet' : k' * p.1.2 - l' * p.1.1 = 1 := by
    have h1 := borelCosetRep_det_of_snd_ne_zero hp
    rw [← gl2Z_det_unit_mul (borelCosetRep p), borelCosetRep_zero_one,
      borelCosetRep_one_one] at h1
    change k' * p.1.2 - p.1.1 * l' = 1 at h1; linarith
  obtain ⟨q, hq⟩ := Int.dvd_of_dvd_mul_left_of_gcd_one
    (⟨k' - k, by
      calc (l' - l) * p.1.1 = (k' - k) * p.1.2 + (k * p.1.2 - l * p.1.1) -
          (k' * p.1.2 - l' * p.1.1) := by ring
        _ = p.1.2 * (k' - k) := by rw [hdet, hdet']; ring⟩ : p.1.2 ∣ (l' - l) * p.1.1)
    (by rw [Int.gcd_comm]; exact p.gcd_eq_one)
  have hq0 : q = 0 := by nlinarith
  rw [hq0, mul_zero] at hq
  have hl_eq : l' = l := sub_eq_zero.mp hq
  have hk_mul : (k' - k) * p.1.2 = 0 := by
    calc (k' - k) * p.1.2 = (k' * p.1.2 - l' * p.1.1) - (k * p.1.2 - l * p.1.1) := by
          rw [hl_eq]; ring
      _ = 0 := by rw [hdet', hdet, sub_self]
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hk_mul).resolve_right hp), hl_eq⟩

@[simp] theorem colPrimitivePair_borelCosetRep (p : PrimitivePair) :
    colPrimitivePair (borelCosetRep p) = p := by
  rw [colPrimitivePair_def]; simp only [borelCosetRep_zero_one, borelCosetRep_one_one]
  unfold primitivePairOfCoprime
  rcases p.2.2 with hp | ⟨hp2, hp1⟩
  · rw [dite_eq_left hp]
  · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    exact Subtype.ext (Prod.ext hp1.symm hp2.symm)

private lemma unit_cancel_smul_eq (εa ε₂ εb : ℤˣ) (x y : ℤ)
    (h : (εa : ℤ) * x = (ε₂ : ℤ) * ((εb : ℤ) * y)) :
    x = ((εa⁻¹ * ε₂ * εb : ℤˣ) : ℤ) * y := by
  have hεa : ((εa⁻¹ : ℤˣ) : ℤ) * (εa : ℤ) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc x = (((εa⁻¹ : ℤˣ) : ℤ) * (εa : ℤ)) * x := by rw [hεa, one_mul]
    _ = ((εa⁻¹ : ℤˣ) : ℤ) * ((ε₂ : ℤ) * ((εb : ℤ) * y)) := by rw [mul_assoc, h]
    _ = ((εa⁻¹ * ε₂ * εb : ℤˣ) : ℤ) * y := by simp only [Units.val_mul]; ring

@[simp] theorem colPrimitivePair_mul_of_mem_borelGL2Z {g b : GL (Fin 2) ℤ} (hb : b ∈ borelGL2Z) :
    colPrimitivePair (g * b) = colPrimitivePair g := by
  obtain ⟨ε₁, ε₂, r, hbr⟩ := (mem_borelGL2Z_iff_exists b).mp hb
  have h01 : ((g * b : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 =
      (ε₂ : ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 := by
    rw [Matrix.GeneralLinearGroup.coe_mul, gl2Z_mul_apply_01, hbr]; simp [mul_comm]
  have h11 : ((g * b : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 =
      (ε₂ : ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
    rw [Matrix.GeneralLinearGroup.coe_mul, gl2Z_mul_apply_11, hbr]; simp [mul_comm]
  have spec1 := primitivePairOfCoprime_spec
    (((g * b : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1)
    (((g * b : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 1) (gl2Z_col_gcd_one (g * b))
  have spec2 := primitivePairOfCoprime_spec
    ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1) ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1) (gl2Z_col_gcd_one g)
  set εa := primitivePairSign
    (((g * b : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1)
    (((g * b : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 1)
  set εb := primitivePairSign
    ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1) ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1)
  have h1a : (εa : ℤ) * (colPrimitivePair (g * b)).1.1 =
      (ε₂ : ℤ) * ((εb : ℤ) * (colPrimitivePair g).1.1) := by
    change (εa : ℤ) * (primitivePairOfCoprime _ _ (gl2Z_col_gcd_one (g * b))).1.1 =
      (ε₂ : ℤ) * ((εb : ℤ) * (primitivePairOfCoprime _ _ (gl2Z_col_gcd_one g)).1.1)
    rw [← spec1.1, h01, ← spec2.1]
  have h2a : (εa : ℤ) * (colPrimitivePair (g * b)).1.2 =
      (ε₂ : ℤ) * ((εb : ℤ) * (colPrimitivePair g).1.2) := by
    change (εa : ℤ) * (primitivePairOfCoprime _ _ (gl2Z_col_gcd_one (g * b))).1.2 =
      (ε₂ : ℤ) * ((εb : ℤ) * (primitivePairOfCoprime _ _ (gl2Z_col_gcd_one g)).1.2)
    rw [← spec1.2, h11, ← spec2.2]
  exact (PrimitivePair.eq_of_unit_smul (unit_cancel_smul_eq εa ε₂ εb _ _ h1a)
    (unit_cancel_smul_eq εa ε₂ εb _ _ h2a)).1

protected lemma borelCosetRep_inv_mul_mem_borel (g : GL (Fin 2) ℤ) :
    (borelCosetRep (colPrimitivePair g))⁻¹ * g ∈ borelGL2Z := by
  rw [mem_borelGL2Z_iff]; set γ := borelCosetRep (colPrimitivePair g)
  have spec := primitivePairOfCoprime_spec
    ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1) ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1) (gl2Z_col_gcd_one g)
  set ε := primitivePairSign
    ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1) ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1)
  have hcol : ∀ i : Fin 2, (g : Matrix (Fin 2) (Fin 2) ℤ) i 1 =
      (ε : ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ) i 1 := by
    intro i; fin_cases i
    · change (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = (ε : ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1
      rw [borelCosetRep_zero_one]; exact spec.1
    · change (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = (ε : ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1
      rw [borelCosetRep_one_one]; exact spec.2
  have hinv : ((γ⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
      (γ : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
    rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
  have hsum : (∑ k : Fin 2, ((γ⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 k *
      (g : Matrix (Fin 2) (Fin 2) ℤ) k 1) =
      (ε : ℤ) * ((((γ⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
        (γ : Matrix (Fin 2) (Fin 2) ℤ)) 0 1) := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hcol k]; ring
  rw [hsum, hinv]; simp

/-- **Lemma 3.2** (`\label{BZG}`, eq. `(3.25)`): every element `g ∈ GL₂(ℤ)` admits a unique
factorization `g = borelCosetRep p * b` with `p : PrimitivePair` and `b ∈ B(ℤ)`. -/
theorem existsUnique_borelCosetRep (g : GL (Fin 2) ℤ) :
    ∃! (p : PrimitivePair), ∃! (b : borelGL2Z), g = borelCosetRep p * b.1 := by
  set p₀ := colPrimitivePair g
  refine ⟨p₀, ⟨⟨(borelCosetRep p₀)⁻¹ * g, HeckeBaxter.borelCosetRep_inv_mul_mem_borel g⟩,
    by simp, ?_⟩, ?_⟩
  · rintro ⟨b', hb'⟩ heq; ext1
    simpa [← mul_assoc] using (congrArg (fun x ↦ (borelCosetRep p₀)⁻¹ * x) heq).symm
  · rintro p' ⟨⟨b', hb'⟩, heq, _⟩
    have hcol := congrArg colPrimitivePair heq
    rw [colPrimitivePair_mul_of_mem_borelGL2Z hb', colPrimitivePair_borelCosetRep] at hcol
    exact hcol.symm

/-- **Lemma 3.2** (`\label{BZG}`): canonical bijection between the coset space
`GL₂(ℤ) / B(ℤ)` and `PrimitivePair`. -/
@[expose] def gl2ZBorelQuotEquiv : GL (Fin 2) ℤ ⧸ borelGL2Z ≃ PrimitivePair where
  toFun := Quotient.lift colPrimitivePair fun x y hxy ↦ by
    have hmem : x⁻¹ * y ∈ borelGL2Z := QuotientGroup.leftRel_apply.mp hxy
    have hy : y = x * (x⁻¹ * y) := by simp
    rw [hy, colPrimitivePair_mul_of_mem_borelGL2Z hmem]
  invFun p := (borelCosetRep p : GL (Fin 2) ℤ ⧸ borelGL2Z)
  left_inv q := Quotient.inductionOn' q fun g ↦ Quotient.sound' (by
    rw [QuotientGroup.leftRel_apply]; simpa using HeckeBaxter.borelCosetRep_inv_mul_mem_borel g)
  right_inv p := colPrimitivePair_borelCosetRep p

@[simp] theorem gl2ZBorelQuotEquiv_mk (g : GL (Fin 2) ℤ) :
    gl2ZBorelQuotEquiv (g : GL (Fin 2) ℤ ⧸ borelGL2Z) = colPrimitivePair g := rfl

@[simp] theorem gl2ZBorelQuotEquiv_symm_apply (p : PrimitivePair) :
    gl2ZBorelQuotEquiv.symm p = (borelCosetRep p : GL (Fin 2) ℤ ⧸ borelGL2Z) := rfl

/-- Evaluation of `gl2ZBorelQuotEquiv` on the coset of `borelCosetRep p`. -/
theorem gl2ZBorelQuotEquiv_mk_borelCosetRep (p : PrimitivePair) :
    gl2ZBorelQuotEquiv (borelCosetRep p : GL (Fin 2) ℤ ⧸ borelGL2Z) = p := by simp

/-! ### Section 2: Lemma 4.1 (`UpperTriRepIndex` and `Mat2StarRepIndex`) -/

/-- Index set for upper-triangular left coset representatives of
`GL₂(ℤ) \ Mat₂^{(n)}(ℤ)` for `n : ℕ+`, consisting of triples `(a, b, d)` with
`0 < a`, `0 < d`, `a * d = n`, and `0 ≤ b < d`. -/
abbrev UpperTriRepIndex (n : ℕ+) : Type :=
  { t : ℕ × ℕ × ℕ // 0 < t.1 ∧ 0 < t.2.2 ∧ t.1 * t.2.2 = n ∧ t.2.1 < t.2.2 }

/-- Upper-triangular integer matrix `!![a, b; 0, d]` attached to `t : UpperTriRepIndex n`. -/
@[expose] def upperTriRepMat {n : ℕ+} (t : UpperTriRepIndex n) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![(t.1.1 : ℤ), (t.1.2.1 : ℤ)], ![0, (t.1.2.2 : ℤ)]]

/-- Defining equation for `upperTriRepMat`. -/
theorem upperTriRepMat_def {n : ℕ+} (t : UpperTriRepIndex n) :
    upperTriRepMat t = Matrix.of ![![(t.1.1 : ℤ), (t.1.2.1 : ℤ)], ![0, (t.1.2.2 : ℤ)]] := rfl

@[simp] theorem upperTriRepMat_det {n : ℕ+} (t : UpperTriRepIndex n) :
    (upperTriRepMat t).det = (n : ℤ) := by
  rw [upperTriRepMat_def, Matrix.det_fin_two_of, mul_zero, sub_zero]; exact_mod_cast t.2.2.2.1

/-- Erratum witness for Lemma 4.1 (`HBGL2Qv2.tex:1550`): under the literal positivity requirement
`b > 0` combined with `b < d`, no representative exists for `n = 1` (since `a * d = 1` forces
`d = 1`), so `I₂` has no factorization with `b > 0`. -/
theorem not_exists_upperTriRep_pos_b_one :
    ¬ ∃ (γ : GL (Fin 2) ℤ) (a b d : ℕ), 0 < a ∧ 0 < b ∧ 0 < d ∧ a * d = 1 ∧ b < d ∧
      (1 : Matrix (Fin 2) (Fin 2) ℤ) =
        (γ : Matrix (Fin 2) (Fin 2) ℤ) * Matrix.of ![![(a : ℤ), (b : ℤ)], ![0, (d : ℤ)]] := by
  rintro ⟨_, a, b, d, _, hb0, _, had, hbd, _⟩
  have hd1 : d = 1 := Nat.eq_one_of_mul_eq_one_left had
  omega

/-- Equivalence between `UpperTriRepIndex n` and `Σ d : (n : ℕ).divisors, Fin d.1`. -/
@[expose] def upperTriRepIndexEquiv (n : ℕ+) :
    UpperTriRepIndex n ≃ Σ d : (n : ℕ).divisors, Fin d.1 where
  toFun t :=
    ⟨⟨t.1.2.2, Nat.mem_divisors.mpr ⟨⟨t.1.1, by rw [mul_comm]; exact t.2.2.2.1.symm⟩, n.ne_zero⟩⟩,
      ⟨t.1.2.1, t.2.2.2.2⟩⟩
  invFun s :=
    ⟨((n : ℕ) / s.1.1, s.2.1, s.1.1),
      Nat.div_pos (Nat.le_of_dvd n.pos (Nat.dvd_of_mem_divisors s.1.2))
        (Nat.pos_of_mem_divisors s.1.2),
      Nat.pos_of_mem_divisors s.1.2, Nat.div_mul_cancel (Nat.dvd_of_mem_divisors s.1.2), s.2.2⟩
  left_inv t := by ext <;> dsimp; exact (Nat.eq_div_of_mul_eq_left t.2.2.1.ne' t.2.2.2.1).symm
  right_inv s := by rcases s with ⟨⟨d, hd⟩, ⟨b, hb⟩⟩; rfl

/-- Finite type instance on `UpperTriRepIndex n` induced by `upperTriRepIndexEquiv n`. -/
scoped instance instFintypeUpperTriRepIndex (n : ℕ+) : Fintype (UpperTriRepIndex n) :=
  Fintype.ofEquiv _ (upperTriRepIndexEquiv n).symm

/-- **Lemma 4.1** (cardinality): the number of upper-triangular representatives in
`GL₂(ℤ) \ Mat₂^{(n)}(ℤ)` equals the sum-of-divisors `σ(n) = ∑_{d ∣ n} d`. -/
theorem card_upperTriRepIndex (n : ℕ+) :
    Fintype.card (UpperTriRepIndex n) = ∑ d ∈ (n : ℕ).divisors, d := by
  rw [Fintype.card_congr (upperTriRepIndexEquiv n), Fintype.card_sigma]
  simp only [Fintype.card_fin]; exact Finset.sum_coe_sort (n : ℕ).divisors fun d ↦ d

private lemma exists_gl2Z_mul_upperTriRep_aux (n : ℕ+) (x : Matrix (Fin 2) (Fin 2) ℤ)
    (hx : x.det.natAbs = n) :
    ∃ (t : UpperTriRepIndex n) (γ : GL (Fin 2) ℤ),
      x = (γ : Matrix (Fin 2) (Fin 2) ℤ) * upperTriRepMat t := by
  have hxdet_ne : x.det ≠ 0 := fun h0 ↦ by rw [h0, Int.natAbs_zero] at hx; exact n.ne_zero hx.symm
  have hcol0_ne : x 0 0 ≠ 0 ∨ x 1 0 ≠ 0 := by
    by_contra h; push Not at h; apply hxdet_ne; rw [Matrix.det_fin_two, h.1, h.2]; ring
  obtain ⟨u, v, x', z', g, hbez, hx_g, hz_g⟩ :=
    HeckeBaxter.exists_sl2Z_col_gcd (x 0 0) (x 1 0) hcol0_ne
  set Λ₁ : GL (Fin 2) ℤ := HeckeBaxter.mkSL2Z u v (-z') x' (by linear_combination hbez)
  set y : Matrix (Fin 2) (Fin 2) ℤ := (Λ₁ : Matrix (Fin 2) (Fin 2) ℤ) * x
  have hy00 : y 0 0 = (g : ℤ) := by
    dsimp [y]; rw [gl2Z_mul_apply_00, HeckeBaxter.mkSL2Z_coe]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hx_g, hz_g]; linear_combination (g : ℤ) * hbez
  have hy10 : y 1 0 = 0 := by
    dsimp [y]; rw [gl2Z_mul_apply_10, HeckeBaxter.mkSL2Z_coe]
    simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [hx_g, hz_g]; ring
  have hydet : y.det.natAbs = n := by
    dsimp [y]; rw [Matrix.det_mul, Int.natAbs_mul, ← Matrix.GeneralLinearGroup.val_det_apply,
      show (Λ₁.det : ℤ) = 1 from by
        rw [← gl2Z_det_unit_mul Λ₁, HeckeBaxter.mkSL2Z_coe]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination hbez]
    simpa using hx
  have hy11_ne : y 1 1 ≠ 0 := fun h0 ↦ by
    have hdy : y.det = 0 := by rw [Matrix.det_fin_two, hy10, h0]; ring
    rw [hdy, Int.natAbs_zero] at hydet; exact n.ne_zero hydet.symm
  obtain ⟨ε, d, hyd_eq⟩ := HeckeBaxter.int_sign_unit hy11_ne
  set Λ₂ : GL (Fin 2) ℤ := HeckeBaxter.mkGL2Z 1 0 0 (ε : ℤ) ε (by simp)
  set y' : Matrix (Fin 2) (Fin 2) ℤ := (Λ₂ : Matrix (Fin 2) (Fin 2) ℤ) * y
  have hy'00 : y' 0 0 = (g : ℤ) := by
    dsimp [y']; rw [gl2Z_mul_apply_00, HeckeBaxter.mkGL2Z_coe]; simp [hy00]
  have hy'10 : y' 1 0 = 0 := by
    dsimp [y']; rw [gl2Z_mul_apply_10, HeckeBaxter.mkGL2Z_coe]; simp [hy10]
  have hy'11 : y' 1 1 = (d : ℤ) := by
    dsimp [y']; rw [gl2Z_mul_apply_11, HeckeBaxter.mkGL2Z_coe]
    simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, zero_add]
    rw [hyd_eq, ← mul_assoc, HeckeBaxter.int_unit_sq, one_mul]
  have hgd : (g : ℕ) * (d : ℕ) = n := by
    have hdy : y.det = (g : ℤ) * ((ε : ℤ) * (d : ℤ)) := by
      rw [Matrix.det_fin_two, hy00, hy10, hyd_eq]; ring
    have habs := congrArg Int.natAbs hdy
    rw [hydet, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
      HeckeBaxter.int_unit_natAbs, one_mul] at habs; exact habs.symm
  set q : ℤ := y' 0 1 / (d : ℤ); have hd_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast d.pos
  set b : ℕ := (y' 0 1 % (d : ℤ)).toNat
  have hb_cast : (b : ℤ) = y' 0 1 % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hd_pos.ne')
  have hb_lt : b < (d : ℕ) := by exact_mod_cast hb_cast.symm ▸ Int.emod_lt_of_pos (y' 0 1) hd_pos
  set Λ₃ : GL (Fin 2) ℤ := HeckeBaxter.mkSL2Z 1 (-q) 0 1 (by ring)
  set t : UpperTriRepIndex n := ⟨(g, b, d), g.pos, d.pos, hgd, hb_lt⟩
  refine ⟨t, (Λ₃ * Λ₂ * Λ₁)⁻¹, ?_⟩
  have hΛy : (Λ₃ : Matrix (Fin 2) (Fin 2) ℤ) * y' = upperTriRepMat t := by
    rw [upperTriRepMat_def, HeckeBaxter.mkSL2Z_coe]
    ext i j; fin_cases i <;> fin_cases j <;> dsimp
    · rw [gl2Z_mul_apply_00]; simp [hy'00, hy'10]; rfl
    · rw [gl2Z_mul_apply_01]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      rw [hy'11]; have hmod := Int.emod_def (y' 0 1) (d : ℤ)
      change y' 0 1 + -q * (d : ℤ) = (b : ℤ); rw [hb_cast, hmod]; dsimp [q]; ring
    · rw [gl2Z_mul_apply_10]; simp [hy'10]
    · rw [gl2Z_mul_apply_11]; simp [hy'11]; rfl
  have hmul : upperTriRepMat t =
      ((Λ₃ * Λ₂ * Λ₁ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) * x := by
    rw [← hΛy]; dsimp [y', y]; simp only [Matrix.mul_assoc]
  exact (HeckeBaxter.gl2Z_cancel_left hmul).symm

protected lemma upperTriRep_unique_aux {a₁ b₁ d₁ a₂ b₂ d₂ : ℕ}
    (ha₁ : 0 < a₁) (hd₁ : 0 < d₁) (hb₁ : b₁ < d₁)
    (ha₂ : 0 < a₂) (hd₂ : 0 < d₂) (hb₂ : b₂ < d₂) {δ : GL (Fin 2) ℤ}
    (h : (δ : Matrix (Fin 2) (Fin 2) ℤ) *
        Matrix.of ![![(a₁ : ℤ), (b₁ : ℤ)], ![0, (d₁ : ℤ)]] =
      Matrix.of ![![(a₂ : ℤ), (b₂ : ℤ)], ![0, (d₂ : ℤ)]]) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ δ = 1 := by
  have h10 : ((δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0) * (a₁ : ℤ) = 0 := by
    simpa [gl2Z_mul_apply_10] using HeckeBaxter.mat_entry h 1 0
  have hδ10 : (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 :=
    (mul_eq_zero.mp h10).resolve_right (Nat.cast_pos.mpr ha₁).ne'
  have hdet : ((δ : Matrix (Fin 2) (Fin 2) ℤ) 0 0) * ((δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1) =
      (δ.det : ℤ) := by simpa [hδ10] using gl2Z_det_unit_mul δ
  have h00 : ((δ : Matrix (Fin 2) (Fin 2) ℤ) 0 0) * (a₁ : ℤ) = (a₂ : ℤ) := by
    simpa [gl2Z_mul_apply_00] using HeckeBaxter.mat_entry h 0 0
  have hδ00 : (δ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := by
    have ha1 : (0 : ℤ) < a₁ := Nat.cast_pos.mpr ha₁
    have ha2 : (0 : ℤ) < a₂ := Nat.cast_pos.mpr ha₂
    rcases int_unit_or_neg _ (isUnit_of_mul_isUnit_left (hdet ▸ δ.det.isUnit)) with
      h1 | h1
    · exact h1
    · rw [h1, neg_mul, one_mul] at h00; linarith
  have ha : a₁ = a₂ := by rw [hδ00, one_mul] at h00; exact_mod_cast h00
  have h11 : ((δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1) * (d₁ : ℤ) = (d₂ : ℤ) := by
    simpa [gl2Z_mul_apply_11, hδ10] using HeckeBaxter.mat_entry h 1 1
  have hδ11 : (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
    have hd1 : (0 : ℤ) < d₁ := Nat.cast_pos.mpr hd₁
    have hd2 : (0 : ℤ) < d₂ := Nat.cast_pos.mpr hd₂
    rcases int_unit_or_neg _ (isUnit_of_mul_isUnit_right (hdet ▸ δ.det.isUnit)) with
      h1 | h1
    · exact h1
    · rw [h1, neg_mul, one_mul] at h11; linarith
  have hd : d₁ = d₂ := by rw [hδ11, one_mul] at h11; exact_mod_cast h11
  have h01 : (b₁ : ℤ) + ((δ : Matrix (Fin 2) (Fin 2) ℤ) 0 1) * (d₁ : ℤ) = (b₂ : ℤ) := by
    simpa [gl2Z_mul_apply_01, hδ00] using HeckeBaxter.mat_entry h 0 1
  have hδ01 : (δ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := by
    have hb1_lt : (b₁ : ℤ) < d₁ := Nat.cast_lt.mpr hb₁
    have hb2_lt : (b₂ : ℤ) < d₁ := Nat.cast_lt.mpr (hd ▸ hb₂); nlinarith
  have hb : b₁ = b₂ := by rw [hδ01, zero_mul, add_zero] at h01; exact_mod_cast h01
  refine ⟨ha, hb, hd, Matrix.GeneralLinearGroup.ext fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp [hδ00, hδ01, hδ10, hδ11]

/-- **Lemma 4.1** (`HBGL2Qv2.tex:1539-1638`): every integer matrix `x` with `x.det.natAbs = n`
factors uniquely as `γ * upperTriRepMat t` with `t : UpperTriRepIndex n` and `γ ∈ GL₂(ℤ)`. -/
theorem existsUnique_gl2Z_mul_upperTriRep (n : ℕ+) (x : Matrix (Fin 2) (Fin 2) ℤ)
    (hx : x.det.natAbs = n) :
    ∃! (t : UpperTriRepIndex n), ∃! (γ : GL (Fin 2) ℤ),
      x = (γ : Matrix (Fin 2) (Fin 2) ℤ) * upperTriRepMat t := by
  obtain ⟨t₀, γ₀, hx₀⟩ := exists_gl2Z_mul_upperTriRep_aux n x hx
  refine ⟨t₀, ⟨γ₀, hx₀, fun γ₁ hx₁ ↦ ?_⟩, ?_⟩
  · have hδ := HeckeBaxter.gl2Z_cancel_left (hx₀.symm.trans hx₁)
    rw [← Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, upperTriRepMat_def] at hδ
    exact inv_mul_eq_one.mp (HeckeBaxter.upperTriRep_unique_aux t₀.2.1 t₀.2.2.1 t₀.2.2.2.2
      t₀.2.1 t₀.2.2.1 t₀.2.2.2.2 hδ).2.2.2
  · rintro t₁ ⟨γ₁, hx₁, _⟩
    have hδ := HeckeBaxter.gl2Z_cancel_left (hx₀.symm.trans hx₁)
    rw [← Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, upperTriRepMat_def,
      upperTriRepMat_def] at hδ
    have huniq := HeckeBaxter.upperTriRep_unique_aux t₀.2.1 t₀.2.2.1 t₀.2.2.2.2
      t₁.2.1 t₁.2.2.1 t₁.2.2.2.2 hδ
    ext <;> simp [huniq.1, huniq.2.1, huniq.2.2.1]

/-- Global index set for `GL₂(ℤ) \ Mat₂*(ℤ)` consisting of triples `(a, b, d)` with
`0 < a`, `0 < d`, and `0 ≤ b < d`. -/
abbrev Mat2StarRepIndex : Type :=
  { t : ℕ × ℕ × ℕ // 0 < t.1 ∧ 0 < t.2.2 ∧ t.2.1 < t.2.2 }

/-- Upper-triangular integer matrix `!![a, b; 0, d]` attached to `t : Mat2StarRepIndex`. -/
@[expose] def mat2StarRepMat (t : Mat2StarRepIndex) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![(t.1.1 : ℤ), (t.1.2.1 : ℤ)], ![0, (t.1.2.2 : ℤ)]]

/-- Defining equation for `mat2StarRepMat`. -/
theorem mat2StarRepMat_def (t : Mat2StarRepIndex) :
    mat2StarRepMat t = Matrix.of ![![(t.1.1 : ℤ), (t.1.2.1 : ℤ)], ![0, (t.1.2.2 : ℤ)]] := rfl

@[simp] theorem mat2StarRepMat_det (t : Mat2StarRepIndex) :
    (mat2StarRepMat t).det = (t.1.1 : ℤ) * (t.1.2.2 : ℤ) := by
  rw [mat2StarRepMat_def, Matrix.det_fin_two_of, mul_zero, sub_zero]

/-- Every `mat2StarRepMat t` has nonzero determinant. -/
theorem mat2StarRepMat_det_ne_zero (t : Mat2StarRepIndex) : (mat2StarRepMat t).det ≠ 0 := by
  rw [mat2StarRepMat_det]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr t.2.1.ne') (Nat.cast_ne_zero.mpr t.2.2.1.ne')

/-- Every nonsingular matrix `x` (`x.det ≠ 0`) factors uniquely as `γ * mat2StarRepMat t`. -/
theorem existsUnique_gl2Z_mul_mat2StarRep (x : Matrix (Fin 2) (Fin 2) ℤ) (hx : x.det ≠ 0) :
    ∃! (t : Mat2StarRepIndex), ∃! (γ : GL (Fin 2) ℤ),
      x = (γ : Matrix (Fin 2) (Fin 2) ℤ) * mat2StarRepMat t := by
  set n : ℕ+ := ⟨x.det.natAbs, Int.natAbs_pos.mpr hx⟩
  obtain ⟨tₙ, ⟨γ₀, hx₀, hγ₀⟩, htₙ⟩ := existsUnique_gl2Z_mul_upperTriRep n x rfl
  refine ⟨⟨tₙ.1, tₙ.2.1, tₙ.2.2.1, tₙ.2.2.2.2⟩, ⟨γ₀, hx₀, fun γ₁ hx₁ ↦ hγ₀ γ₁ hx₁⟩, ?_⟩
  rintro t₁ ⟨γ₁, hx₁, _⟩
  have hdet_t₁ : t₁.1.1 * t₁.1.2.2 = n := by
    have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M.det.natAbs) hx₁
    rw [Matrix.det_mul, Int.natAbs_mul, ← Matrix.GeneralLinearGroup.val_det_apply,
      mat2StarRepMat_det, HeckeBaxter.int_unit_natAbs, one_mul, Int.natAbs_mul,
      Int.natAbs_natCast, Int.natAbs_natCast] at h1
    simpa [n] using h1.symm
  set t₁' : UpperTriRepIndex n := ⟨t₁.1, t₁.2.1, t₁.2.2.1, hdet_t₁, t₁.2.2.2⟩
  have ht_eq := htₙ t₁' ⟨γ₁, hx₁, fun γ₂ hx₂ ↦ by
    have hδ := HeckeBaxter.gl2Z_cancel_left (hx₁.symm.trans hx₂)
    rw [← Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul] at hδ
    exact inv_mul_eq_one.mp (HeckeBaxter.upperTriRep_unique_aux t₁'.2.1 t₁'.2.2.1 t₁'.2.2.2.2
      t₁'.2.1 t₁'.2.2.1 t₁'.2.2.2.2 hδ).2.2.2⟩
  exact Subtype.ext (congrArg Subtype.val ht_eq : t₁.1 = tₙ.1)

/-- Decomposition of `Mat2StarRepIndex` by determinant `n : ℕ+`. -/
@[expose] def mat2StarRepIndexEquivSigma : Mat2StarRepIndex ≃ Σ n : ℕ+, UpperTriRepIndex n where
  toFun t := ⟨⟨t.1.1 * t.1.2.2, mul_pos t.2.1 t.2.2.1⟩, ⟨t.1, t.2.1, t.2.2.1, rfl, t.2.2.2⟩⟩
  invFun s := ⟨s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.2⟩
  left_inv t := by ext <;> rfl
  right_inv s := by rcases s with ⟨⟨n, hn⟩, ⟨t, h1, h2, h3, h4⟩⟩; dsimp at h3 ⊢; cases h3; rfl

/-- Decomposition of `Mat2StarRepIndex` into `(a, d) : ℕ+ × ℕ+` and `b : Fin d`. -/
@[expose] def mat2StarRepIndexEquivProd : Mat2StarRepIndex ≃ Σ p : ℕ+ × ℕ+, Fin p.2 where
  toFun t := ⟨(⟨t.1.1, t.2.1⟩, ⟨t.1.2.2, t.2.2.1⟩), ⟨t.1.2.1, t.2.2.2⟩⟩
  invFun s := ⟨(s.1.1.1, s.2.1, s.1.2.1), s.1.1.2, s.1.2.2, s.2.2⟩
  left_inv t := by ext <;> rfl
  right_inv s := by rcases s with ⟨⟨a, d⟩, b⟩; rfl

/-! ### Section 3: Lemma 4.2 (`gl2Zeta`) -/

/-- The $\mathrm{GL}_2(\mathbb{Z})$ zeta function $\zeta^{\mathrm{GL}_2}(s) =
\sum_{\alpha \in \mathrm{GL}_2(\mathbb{Z}) \backslash \mathrm{Mat}_2^*(\mathbb{Z})}
|\det \alpha|^{-(s + 1/2)}$ (eq. `(4.17)`). -/
@[expose] noncomputable def gl2Zeta (s : ℂ) : ℂ :=
  ∑' t : Mat2StarRepIndex, ((t.1.1 * t.1.2.2 : ℕ) : ℂ) ^ (-(s + 1 / 2))

/-- Defining equation for `gl2Zeta`. -/
theorem gl2Zeta_def (s : ℂ) :
    gl2Zeta s = ∑' t : Mat2StarRepIndex, ((t.1.1 * t.1.2.2 : ℕ) : ℂ) ^ (-(s + 1 / 2)) := rfl

private lemma tsum_pnat_cpow_eq_riemannZeta {w : ℂ} (hw : 1 < w.re) :
    ∑' n : ℕ+, (n : ℂ) ^ (-w) = riemannZeta w := by
  have hs : Summable (fun n : ℕ ↦ 1 / (n : ℂ) ^ w) := Complex.summable_one_div_nat_cpow.mpr hw
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hw; linarith
  have h0 : (1 / ((0 : ℕ) : ℂ) ^ w) = 0 := by simp [Complex.zero_cpow hw_ne]
  have hpnat : ∑' n : ℕ+, 1 / ((n : ℕ) : ℂ) ^ w = ∑' n : ℕ, 1 / (n : ℂ) ^ w := by
    rw [hs.tsum_eq_zero_add, h0, zero_add]
    exact tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ 1 / (n : ℂ) ^ w)
  rw [zeta_eq_tsum_one_div_nat_cpow hw, ← hpnat]
  exact tsum_congr fun n ↦ by rw [one_div, Complex.cpow_neg]

private lemma summable_norm_pnat_cpow {w : ℂ} (hw : 1 < w.re) :
    Summable (fun n : ℕ+ ↦ ‖(n : ℂ) ^ (-w)‖) := by
  refine ((Real.summable_one_div_nat_rpow.mpr hw).comp_injective PNat.coe_injective).congr
    fun n ↦ ?_
  dsimp [Function.comp_def]
  rw [Complex.norm_natCast_cpow_of_pos n.pos, Complex.neg_re, Real.rpow_neg (Nat.cast_nonneg _),
    one_div]

private lemma summable_gl2Zeta_prod {s : ℂ} (hs : 3 / 2 < s.re) :
    Summable (fun x : Σ p : ℕ+ × ℕ+, Fin p.2 ↦
      (((x.1.1 : ℕ) * (x.1.2 : ℕ) : ℕ) : ℂ) ^ (-(s + 1 / 2))) := by
  have hw1 : 1 < (s + 1 / 2).re := by simp; linarith
  have hw2 : 1 < (s - 1 / 2).re := by simp; linarith
  apply Summable.of_norm; rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
  refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
  refine ((summable_norm_pnat_cpow hw1).mul_of_nonneg (summable_norm_pnat_cpow hw2)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr fun p ↦ ?_
  simp only [tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [Complex.norm_natCast_cpow_of_pos (mul_pos p.1.pos p.2.pos),
    Complex.norm_natCast_cpow_of_pos p.1.pos, Complex.norm_natCast_cpow_of_pos p.2.pos]
  have hmul : (((p.1 : ℕ) * (p.2 : ℕ) : ℕ) : ℝ) = (p.1 : ℝ) * (p.2 : ℝ) := by push_cast; ring
  have hexp : (-(s - 1 / 2)).re = 1 + (-(s + 1 / 2)).re := by simp; ring
  rw [hmul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), hexp,
    Real.rpow_add (Nat.cast_pos.mpr p.2.pos), Real.rpow_one]; ring

/-- Absolute summability of the $\mathrm{GL}_2(\mathbb{Z})$ zeta series for
$\mathrm{Re}(s) > 3/2$. -/
theorem summable_gl2Zeta {s : ℂ} (hs : 3 / 2 < s.re) :
    Summable (fun t : Mat2StarRepIndex ↦ ((t.1.1 * t.1.2.2 : ℕ) : ℂ) ^ (-(s + 1 / 2))) := by
  rw [← mat2StarRepIndexEquivProd.symm.summable_iff]
  exact (summable_gl2Zeta_prod hs).congr fun ⟨⟨a, d⟩, b⟩ ↦ rfl

/-- **Lemma 4.2** (`HBGL2Qv2.tex:1678-1712`, eq. `(4.18)`): for $\mathrm{Re}(s) > 3/2$,
$\zeta^{\mathrm{GL}_2}(s) = \zeta(s + 1/2) \zeta(s - 1/2)$. -/
theorem gl2Zeta_eq_riemannZeta_mul {s : ℂ} (hs : 3 / 2 < s.re) :
    gl2Zeta s = riemannZeta (s + 1 / 2) * riemannZeta (s - 1 / 2) := by
  have hw1 : 1 < (s + 1 / 2).re := by simp; linarith
  have hw2 : 1 < (s - 1 / 2).re := by simp; linarith
  rw [gl2Zeta_def, ← mat2StarRepIndexEquivProd.symm.tsum_eq]
  have hs_prod := summable_gl2Zeta_prod hs
  have hrew : (fun x : Σ p : ℕ+ × ℕ+, Fin p.2 ↦
      (((mat2StarRepIndexEquivProd.symm x).1.1 *
        (mat2StarRepIndexEquivProd.symm x).1.2.2 : ℕ) : ℂ) ^ (-(s + 1 / 2))) =
      fun x : Σ p : ℕ+ × ℕ+, Fin p.2 ↦
        (((x.1.1 : ℕ) * (x.1.2 : ℕ) : ℕ) : ℂ) ^ (-(s + 1 / 2)) := by ext ⟨⟨a, d⟩, b⟩; rfl
  rw [hrew, hs_prod.tsum_sigma]
  have hfiber : ∀ p : ℕ+ × ℕ+,
      (∑' _ : Fin p.2, (((p.1 : ℕ) * (p.2 : ℕ) : ℕ) : ℂ) ^ (-(s + 1 / 2))) =
        (p.1 : ℂ) ^ (-(s + 1 / 2)) * (p.2 : ℂ) ^ (-(s - 1 / 2)) := by
    intro ⟨a, d⟩
    rw [tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow]
    have hexp : -(s - 1 / 2) = 1 + -(s + 1 / 2) := by ring
    calc (d : ℂ) * ((a : ℂ) ^ (-(s + 1 / 2)) * (d : ℂ) ^ (-(s + 1 / 2)))
        = (a : ℂ) ^ (-(s + 1 / 2)) * ((d : ℂ) ^ (1 : ℂ) * (d : ℂ) ^ (-(s + 1 / 2))) := by
          rw [Complex.cpow_one]; ring
      _ = (a : ℂ) ^ (-(s + 1 / 2)) * (d : ℂ) ^ (-(s - 1 / 2)) := by
          rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr d.ne_zero), ← hexp]
  simp_rw [hfiber]
  rw [← tsum_mul_tsum_of_summable_norm (summable_norm_pnat_cpow hw1) (summable_norm_pnat_cpow hw2),
    tsum_pnat_cpow_eq_riemannZeta hw1, tsum_pnat_cpow_eq_riemannZeta hw2]

/-- Divisor-sum Dirichlet series expansion of `gl2Zeta` for $\mathrm{Re}(s) > 3/2$:
$\zeta^{\mathrm{GL}_2}(s) = \sum_{n=1}^\infty \sigma(n) n^{-(s + 1/2)}$. -/
theorem gl2Zeta_eq_tsum_sigma {s : ℂ} (hs : 3 / 2 < s.re) :
    gl2Zeta s =
      ∑' n : ℕ+, ((∑ d ∈ (n : ℕ).divisors, d : ℕ) : ℂ) * ((n : ℂ) ^ (-(s + 1 / 2))) := by
  rw [gl2Zeta_def, ← mat2StarRepIndexEquivSigma.symm.tsum_eq]
  have hrew : (fun x : Σ n : ℕ+, UpperTriRepIndex n ↦
      (((mat2StarRepIndexEquivSigma.symm x).1.1 *
        (mat2StarRepIndexEquivSigma.symm x).1.2.2 : ℕ) : ℂ) ^ (-(s + 1 / 2))) =
      fun x : Σ n : ℕ+, UpperTriRepIndex n ↦ ((x.1 : ℕ) : ℂ) ^ (-(s + 1 / 2)) := by
    funext ⟨n, t⟩; change ((t.1.1 * t.1.2.2 : ℕ) : ℂ) ^ _ = _; rw [t.2.2.2.1]
  have hs_sig : Summable (fun x : Σ n : ℕ+, UpperTriRepIndex n ↦
      ((x.1 : ℕ) : ℂ) ^ (-(s + 1 / 2))) :=
    hrew ▸ (mat2StarRepIndexEquivSigma.symm.summable_iff.mpr (summable_gl2Zeta hs))
  rw [hrew, hs_sig.tsum_sigma]
  refine tsum_congr fun n ↦ ?_
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    card_upperTriRepIndex n]

end HeckeBaxter
end Papers.arxiv_2507_09979
