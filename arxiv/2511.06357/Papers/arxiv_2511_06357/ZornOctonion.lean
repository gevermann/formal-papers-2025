module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nassim Athmouni, "Explicit
   Baker--Campbell--Hausdorff Radii in Special Banach--Malcev Algebras of Shifts",
   arXiv:2511.06357, https://arxiv.org/abs/2511.06357v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Alternative
public import TauCeti.Algebra.Octonion.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Split-Fano Basis and Zorn Banach Alternative Algebra

Formalization of the split-octonion foundations (`Section 4.1`, `Section 4.3`, and `Section 5`,
`main.tex:545–571`, `679–698`, `748–770`) of Nassim Athmouni, *Explicit Baker–Campbell–Hausdorff
Radii in Special Banach–Malcev Algebras of Shifts* (`arXiv:2511.06357v1`), under standard Lean
axioms:

1. **Split-Fano basis (`SplitFanoBasis`)**: the 7-element imaginary split-Fano basis
   `zornImagBasis` and 8-element full basis `zornFullBasis` of `TauCeti.Octonion ℝ`, coordinate
   isomorphism `zornCoord`, signed product closure `zornFullBasis_mul`, and split-Fano commutator
   structure constants `c_{ij} ∈ {0, ±2}` (`zornImagBasis_comm_of_ne`).
2. **Banach alternative algebra `ZornOctonion`**: `TauCeti.Octonion ℝ` equipped with the
   submultiplicative `ℓ¹` norm `‖x‖ = ∑ μ : Fin 8, |zornCoord x.val μ|`, `CompleteSpace`,
   `IsAlternative`, `norm_mul_zornOctonion_le`, and `not_associative_zornOctonion`.
3. **Baez Eq. (34) quadratic-form commutator identity**: `zornPolar` and
   `baez_norm_commutator_imaginary` proving `N([x, y]) = 4 (N(x) N(y) - ⟨x, y⟩_N^2)` for all
   purely imaginary split octonions `x, y ∈ TauCeti.Octonion.imaginary ℝ`.

## Main declarations

- `Papers.arxiv_2511_06357.zornImagBasis`, `Papers.arxiv_2511_06357.zornFullBasis`,
  `Papers.arxiv_2511_06357.zornCoord`
- `Papers.arxiv_2511_06357.zornFullBasis_mul`,
  `Papers.arxiv_2511_06357.zornImagBasis_comm_of_ne`,
  `Papers.arxiv_2511_06357.zornImagBasis_comm_zero_one`
- `Papers.arxiv_2511_06357.ZornOctonion`, `Papers.arxiv_2511_06357.norm_zornOctonion`,
  `Papers.arxiv_2511_06357.norm_mul_zornOctonion_le`,
  `Papers.arxiv_2511_06357.not_associative_zornOctonion`
- `Papers.arxiv_2511_06357.zornPolar`,
  `Papers.arxiv_2511_06357.baez_norm_commutator_imaginary`
-/

public noncomputable section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2511_06357

/-! ### 1. Split-Fano basis of `TauCeti.Octonion ℝ` -/

section SplitFanoBasis

/-- Standard 7-element split-Fano basis of the imaginary split octonions
`TauCeti.Octonion.imaginary ℝ` (`main.tex:546–550`, `564–571`, `749–755`). -/
@[nolint defsWithUnderscore]
def zornImagBasis : Fin 7 → TauCeti.Octonion ℝ
  | ⟨0, _⟩ => ⟨1, -1, 0, 0⟩
  | ⟨1, _⟩ => ⟨0, 0, ![1, 0, 0], ![1, 0, 0]⟩
  | ⟨2, _⟩ => ⟨0, 0, ![0, 1, 0], ![0, 1, 0]⟩
  | ⟨3, _⟩ => ⟨0, 0, ![0, 0, 1], ![0, 0, 1]⟩
  | ⟨4, _⟩ => ⟨0, 0, ![1, 0, 0], ![-1, 0, 0]⟩
  | ⟨5, _⟩ => ⟨0, 0, ![0, 1, 0], ![0, -1, 0]⟩
  | ⟨6, _⟩ => ⟨0, 0, ![0, 0, 1], ![0, 0, -1]⟩

/-- Evaluation of `zornImagBasis 0`. -/
@[simp, grind =]
theorem zornImagBasis_zero : zornImagBasis 0 = ⟨1, -1, 0, 0⟩ := by rfl

/-- Evaluation of `zornImagBasis 1`. -/
@[simp, grind =]
theorem zornImagBasis_one : zornImagBasis 1 = ⟨0, 0, ![1, 0, 0], ![1, 0, 0]⟩ := by rfl

/-- Evaluation of `zornImagBasis 2`. -/
@[simp, grind =]
theorem zornImagBasis_two : zornImagBasis 2 = ⟨0, 0, ![0, 1, 0], ![0, 1, 0]⟩ := by rfl

/-- Evaluation of `zornImagBasis 3`. -/
@[simp, grind =]
theorem zornImagBasis_three : zornImagBasis 3 = ⟨0, 0, ![0, 0, 1], ![0, 0, 1]⟩ := by rfl

/-- Evaluation of `zornImagBasis 4`. -/
@[simp, grind =]
theorem zornImagBasis_four : zornImagBasis 4 = ⟨0, 0, ![1, 0, 0], ![-1, 0, 0]⟩ := by rfl

/-- Evaluation of `zornImagBasis 5`. -/
@[simp, grind =]
theorem zornImagBasis_five : zornImagBasis 5 = ⟨0, 0, ![0, 1, 0], ![0, -1, 0]⟩ := by rfl

/-- Evaluation of `zornImagBasis 6`. -/
@[simp, grind =]
theorem zornImagBasis_six : zornImagBasis 6 = ⟨0, 0, ![0, 0, 1], ![0, 0, -1]⟩ := by rfl

/-- Full 8-element split-Fano basis of `TauCeti.Octonion ℝ`, extending `1` by `zornImagBasis`. -/
@[nolint defsWithUnderscore]
def zornFullBasis : Fin 8 → TauCeti.Octonion ℝ :=
  Fin.cases 1 zornImagBasis

/-- Index-`0` element of `zornFullBasis` is `1`. -/
@[simp, grind =]
theorem zornFullBasis_zero : zornFullBasis 0 = 1 := by rfl

/-- Successor elements of `zornFullBasis` coincide with `zornImagBasis`. -/
@[simp, grind =]
theorem zornFullBasis_succ (i : Fin 7) : zornFullBasis i.succ = zornImagBasis i := by rfl

private def zornImagBasisInt : Fin 7 → TauCeti.Octonion ℤ
  | ⟨0, _⟩ => ⟨1, -1, 0, 0⟩
  | ⟨1, _⟩ => ⟨0, 0, ![1, 0, 0], ![1, 0, 0]⟩
  | ⟨2, _⟩ => ⟨0, 0, ![0, 1, 0], ![0, 1, 0]⟩
  | ⟨3, _⟩ => ⟨0, 0, ![0, 0, 1], ![0, 0, 1]⟩
  | ⟨4, _⟩ => ⟨0, 0, ![1, 0, 0], ![-1, 0, 0]⟩
  | ⟨5, _⟩ => ⟨0, 0, ![0, 1, 0], ![0, -1, 0]⟩
  | ⟨6, _⟩ => ⟨0, 0, ![0, 0, 1], ![0, 0, -1]⟩

private def zornFullBasisInt : Fin 8 → TauCeti.Octonion ℤ :=
  Fin.cases 1 zornImagBasisInt

private def octIntEq (x y : TauCeti.Octonion ℤ) : Bool :=
  decide (x.a = y.a ∧ x.b = y.b ∧
    x.v 0 = y.v 0 ∧ x.v 1 = y.v 1 ∧ x.v 2 = y.v 2 ∧
    x.w 0 = y.w 0 ∧ x.w 1 = y.w 1 ∧ x.w 2 = y.w 2)

private theorem octIntEq_eq_true_iff {x y : TauCeti.Octonion ℤ} :
    octIntEq x y = true ↔ x = y := by
  rw [octIntEq, decide_eq_true_iff]
  constructor
  · rintro ⟨ha, hb, hv0, hv1, hv2, hw0, hw1, hw2⟩
    ext i
    · exact ha
    · exact hb
    · fin_cases i <;> assumption
    · fin_cases i <;> assumption
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem intCast_zornImagBasisInt (i : Fin 7) :
    TauCeti.Octonion.intCast ℝ (zornImagBasisInt i) = zornImagBasis i := by
  fin_cases i <;>
    refine TauCeti.Octonion.ext ?_ ?_ (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;>
    first
    | (simp [zornImagBasisInt, zornImagBasis]; done)
    | (fin_cases j <;> simp [zornImagBasisInt, zornImagBasis])

private theorem intCast_zornFullBasisInt (μ : Fin 8) :
    TauCeti.Octonion.intCast ℝ (zornFullBasisInt μ) = zornFullBasis μ := by
  refine Fin.cases ?_ (fun i ↦ ?_) μ
  · exact TauCeti.Octonion.intCast_one ℝ
  · exact intCast_zornImagBasisInt i

/-- Every element of `zornImagBasis` has trace `0`, hence belongs to
`TauCeti.Octonion.imaginary ℝ`. -/
theorem zornImagBasis_mem_imaginary (i : Fin 7) :
    zornImagBasis i ∈ TauCeti.Octonion.imaginary ℝ := by
  rw [TauCeti.Octonion.mem_imaginary, ← intCast_zornImagBasisInt i,
    TauCeti.Octonion.trace_intCast]
  have h0 : TauCeti.Octonion.trace (zornImagBasisInt i) = 0 := by
    fin_cases i <;> simp [TauCeti.Octonion.trace_apply, zornImagBasisInt]
  rw [h0, Int.cast_zero]

/-- Explicit `ℝ`-linear coordinate isomorphism `TauCeti.Octonion ℝ ≃ₗ[ℝ] (Fin 8 → ℝ)` with
respect to `zornFullBasis`. -/
@[nolint defsWithUnderscore]
def zornCoord : TauCeti.Octonion ℝ ≃ₗ[ℝ] (Fin 8 → ℝ) where
  toFun x
    | ⟨0, _⟩ => (x.a + x.b) / 2
    | ⟨1, _⟩ => (x.a - x.b) / 2
    | ⟨2, _⟩ => (x.v 0 + x.w 0) / 2
    | ⟨3, _⟩ => (x.v 1 + x.w 1) / 2
    | ⟨4, _⟩ => (x.v 2 + x.w 2) / 2
    | ⟨5, _⟩ => (x.v 0 - x.w 0) / 2
    | ⟨6, _⟩ => (x.v 1 - x.w 1) / 2
    | ⟨7, _⟩ => (x.v 2 - x.w 2) / 2
  invFun c := ∑ μ : Fin 8, c μ • zornFullBasis μ
  map_add' x y := by
    ext μ
    fin_cases μ <;> simp <;> ring
  map_smul' r x := by
    ext μ
    fin_cases μ <;> simp <;> ring
  left_inv x := by
    ext j
    · simp [Fin.sum_univ_succ, zornFullBasis_zero, zornFullBasis_succ, zornImagBasis]
      ring
    · simp [Fin.sum_univ_succ, zornFullBasis_zero, zornFullBasis_succ, zornImagBasis]
      ring
    · fin_cases j <;>
        simp [Fin.sum_univ_succ, zornFullBasis_zero, zornFullBasis_succ, zornImagBasis] <;> ring
    · fin_cases j <;>
        simp [Fin.sum_univ_succ, zornFullBasis_zero, zornFullBasis_succ, zornImagBasis] <;> ring
  right_inv c := by
    ext μ
    fin_cases μ <;>
      simp [Fin.sum_univ_succ, zornFullBasis_zero, zornFullBasis_succ, zornImagBasis] <;> ring

/-- Basis expansion `x = ∑ μ : Fin 8, zornCoord x μ • zornFullBasis μ`. -/
theorem sum_zornCoord_smul_zornFullBasis (x : TauCeti.Octonion ℝ) :
    (∑ μ : Fin 8, zornCoord x μ • zornFullBasis μ) = x :=
  zornCoord.symm_apply_apply x

/-- Coordinate values of `zornFullBasis`. -/
@[simp, grind =]
theorem zornCoord_zornFullBasis (μ ν : Fin 8) :
    zornCoord (zornFullBasis μ) ν = if ν = μ then 1 else 0 := by
  have h : zornFullBasis μ = zornCoord.symm (fun κ ↦ if κ = μ then 1 else 0) := by
    change zornFullBasis μ = ∑ κ : Fin 8, (if κ = μ then (1 : ℝ) else 0) • zornFullBasis κ
    simp
  rw [h, zornCoord.apply_symm_apply]

/-- Zero-index coordinate `zornCoord x 0 = (x.a + x.b) / 2`. -/
@[simp, grind =]
theorem zornCoord_zero_apply (x : TauCeti.Octonion ℝ) :
    zornCoord x 0 = (x.a + x.b) / 2 := by rfl

/-- An octonion `x : TauCeti.Octonion ℝ` is purely imaginary iff `zornCoord x 0 = 0`. -/
theorem mem_imaginary_iff_zornCoord_zero (x : TauCeti.Octonion ℝ) :
    x ∈ TauCeti.Octonion.imaginary ℝ ↔ zornCoord x 0 = 0 := by
  rw [TauCeti.Octonion.mem_imaginary, TauCeti.Octonion.trace_apply, zornCoord_zero_apply]
  constructor <;> intro h <;> linarith

private theorem zornFullBasisInt_mul_check :
    (∀ μ ν : Fin 8, ∃ ρ : Fin 8,
      octIntEq (zornFullBasisInt μ * zornFullBasisInt ν) (zornFullBasisInt ρ) = true ∨
      octIntEq (zornFullBasisInt μ * zornFullBasisInt ν) (-zornFullBasisInt ρ) = true) := by
  decide

/-- Signed multiplicative closure of the 8-element split-Fano basis: every product
`zornFullBasis μ * zornFullBasis ν` equals `± zornFullBasis ρ` for some `ρ : Fin 8`. -/
theorem zornFullBasis_mul (μ ν : Fin 8) :
    ∃ ρ : Fin 8,
      zornFullBasis μ * zornFullBasis ν = zornFullBasis ρ ∨
      zornFullBasis μ * zornFullBasis ν = -zornFullBasis ρ := by
  obtain ⟨ρ, hpos | hneg⟩ := zornFullBasisInt_mul_check μ ν
  · refine ⟨ρ, Or.inl ?_⟩
    rw [← intCast_zornFullBasisInt μ, ← intCast_zornFullBasisInt ν,
      ← intCast_zornFullBasisInt ρ, ← TauCeti.Octonion.intCast_mul]
    exact congrArg (TauCeti.Octonion.intCast ℝ) (octIntEq_eq_true_iff.mp hpos)
  · refine ⟨ρ, Or.inr ?_⟩
    rw [← intCast_zornFullBasisInt μ, ← intCast_zornFullBasisInt ν,
      ← intCast_zornFullBasisInt ρ, ← TauCeti.Octonion.intCast_mul,
      ← TauCeti.Octonion.intCast_neg]
    exact congrArg (TauCeti.Octonion.intCast ℝ) (octIntEq_eq_true_iff.mp hneg)

private theorem zornImagBasisInt_comm_check :
    ∀ i j : Fin 7, i ≠ j → ∃ k : Fin 7,
      octIntEq (zornImagBasisInt i * zornImagBasisInt j - zornImagBasisInt j * zornImagBasisInt i)
        ((2 : ℤ) • zornImagBasisInt k) = true ∨
      octIntEq (zornImagBasisInt i * zornImagBasisInt j - zornImagBasisInt j * zornImagBasisInt i)
        ((-2 : ℤ) • zornImagBasisInt k) = true := by
  decide

/-- Diagonal split-Fano commutators vanish (`main.tex:548–550`, `765–769`). -/
theorem zornImagBasis_comm_self (i : Fin 7) :
    zornImagBasis i * zornImagBasis i - zornImagBasis i * zornImagBasis i = 0 :=
  sub_self _

/-- **Split-Fano commutator table (`main.tex:548–550`, `765–769`)**: for distinct imaginary
basis units `i ≠ j` in `Fin 7`, the commutator `[e_i, e_j] = e_i e_j - e_j e_i` equals
`± 2 • e_k` for a split-Fano basis unit `k : Fin 7`. -/
theorem zornImagBasis_comm_of_ne {i j : Fin 7} (hij : i ≠ j) :
    ∃ k : Fin 7, ∃ s : ℝ, (s = 2 ∨ s = -2) ∧
      zornImagBasis i * zornImagBasis j - zornImagBasis j * zornImagBasis i =
        s • zornImagBasis k := by
  obtain ⟨k, hpos | hneg⟩ := zornImagBasisInt_comm_check i j hij
  · refine ⟨k, 2, Or.inl rfl, ?_⟩
    have hint := congrArg (TauCeti.Octonion.intCast ℝ) (octIntEq_eq_true_iff.mp hpos)
    have h2 : TauCeti.Octonion.intCast ℝ ((2 : ℤ) • zornImagBasisInt k) =
        (2 : ℝ) • zornImagBasis k := by
      rw [two_zsmul, TauCeti.Octonion.intCast_add, intCast_zornImagBasisInt,
        two_smul (R := ℝ) (M := TauCeti.Octonion ℝ)]
    rw [← intCast_zornImagBasisInt i, ← intCast_zornImagBasisInt j,
      ← TauCeti.Octonion.intCast_mul, ← TauCeti.Octonion.intCast_mul, sub_eq_add_neg,
      ← TauCeti.Octonion.intCast_neg, ← TauCeti.Octonion.intCast_add, ← sub_eq_add_neg, hint, h2]
  · refine ⟨k, -2, Or.inr rfl, ?_⟩
    have hint := congrArg (TauCeti.Octonion.intCast ℝ) (octIntEq_eq_true_iff.mp hneg)
    have h2 : TauCeti.Octonion.intCast ℝ ((-2 : ℤ) • zornImagBasisInt k) =
        (-2 : ℝ) • zornImagBasis k := by
      have hneg2 : (-2 : ℤ) • zornImagBasisInt k = -((2 : ℤ) • zornImagBasisInt k) := by
        ext <;> simp
      rw [hneg2, TauCeti.Octonion.intCast_neg, two_zsmul, TauCeti.Octonion.intCast_add,
        intCast_zornImagBasisInt, neg_smul, two_smul (R := ℝ) (M := TauCeti.Octonion ℝ)]
    rw [← intCast_zornImagBasisInt i, ← intCast_zornImagBasisInt j,
      ← TauCeti.Octonion.intCast_mul, ← TauCeti.Octonion.intCast_mul, sub_eq_add_neg,
      ← TauCeti.Octonion.intCast_neg, ← TauCeti.Octonion.intCast_add, ← sub_eq_add_neg, hint, h2]

/-- Explicit commutator `[e_0, e_1] = 2 • e_4` on `zornImagBasis`. -/
theorem zornImagBasis_comm_zero_one :
    zornImagBasis 0 * zornImagBasis 1 - zornImagBasis 1 * zornImagBasis 0 =
      (2 : ℝ) • zornImagBasis 4 := by
  have hint : zornImagBasisInt 0 * zornImagBasisInt 1 -
      zornImagBasisInt 1 * zornImagBasisInt 0 = (2 : ℤ) • zornImagBasisInt 4 :=
    octIntEq_eq_true_iff.mp (by decide)
  have hreal := congrArg (TauCeti.Octonion.intCast ℝ) hint
  rw [sub_eq_add_neg, TauCeti.Octonion.intCast_add, TauCeti.Octonion.intCast_neg,
    TauCeti.Octonion.intCast_mul, TauCeti.Octonion.intCast_mul, two_zsmul,
    TauCeti.Octonion.intCast_add, intCast_zornImagBasisInt, intCast_zornImagBasisInt,
    intCast_zornImagBasisInt, ← sub_eq_add_neg,
    ← two_smul (R := ℝ) (M := TauCeti.Octonion ℝ)] at hreal
  exact hreal

/-- Every commutator `x * y - y * x` in `TauCeti.Octonion ℝ` has zero trace, hence lies in
`TauCeti.Octonion.imaginary ℝ`. -/
theorem comm_mem_imaginary (x y : TauCeti.Octonion ℝ) :
    x * y - y * x ∈ TauCeti.Octonion.imaginary ℝ := by
  rw [TauCeti.Octonion.mem_imaginary, map_sub, TauCeti.Octonion.trace_mul_comm, sub_self]

end SplitFanoBasis

/-! ### 2. `ZornOctonion` Banach alternative algebra -/

section ZornOctonionAlgebra

/-- The split-octonion algebra `TauCeti.Octonion ℝ` equipped with the submultiplicative `ℓ¹` norm
`‖x‖ = ∑ μ : Fin 8, |zornCoord x.val μ|` in the split-Fano basis `zornFullBasis`. -/
@[ext]
structure ZornOctonion where
  /-- Underlying split octonion in `TauCeti.Octonion ℝ`. -/
  val : TauCeti.Octonion ℝ

attribute [nolint defsWithUnderscore] ZornOctonion.val

@[nolint defsWithUnderscore]
instance instNonAssocRingZornOctonion : NonAssocRing ZornOctonion where
  zero := ⟨0⟩
  one := ⟨1⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  mul x y := ⟨x.val * y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  natCast n := ⟨n⟩
  intCast n := ⟨n⟩
  add_assoc x y z := ZornOctonion.ext (add_assoc x.val y.val z.val)
  zero_add x := ZornOctonion.ext (zero_add x.val)
  add_zero x := ZornOctonion.ext (add_zero x.val)
  nsmul_zero x := ZornOctonion.ext (zero_nsmul x.val)
  nsmul_succ n x := ZornOctonion.ext (succ_nsmul x.val n)
  zsmul_zero' x := ZornOctonion.ext (zero_zsmul x.val)
  zsmul_succ' n x := ZornOctonion.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ZornOctonion.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := ZornOctonion.ext (neg_add_cancel x.val)
  add_comm x y := ZornOctonion.ext (add_comm x.val y.val)
  sub_eq_add_neg x y := ZornOctonion.ext (sub_eq_add_neg x.val y.val)
  left_distrib x y z := ZornOctonion.ext (left_distrib x.val y.val z.val)
  right_distrib x y z := ZornOctonion.ext (right_distrib x.val y.val z.val)
  zero_mul x := ZornOctonion.ext (zero_mul x.val)
  mul_zero x := ZornOctonion.ext (mul_zero x.val)
  one_mul x := ZornOctonion.ext (one_mul x.val)
  mul_one x := ZornOctonion.ext (mul_one x.val)
  natCast_zero := ZornOctonion.ext Nat.cast_zero
  natCast_succ n := ZornOctonion.ext (Nat.cast_succ n)
  intCast_ofNat n := ZornOctonion.ext (Int.cast_natCast n)
  intCast_negSucc n := ZornOctonion.ext (Int.cast_negSucc n)

instance instIsAlternativeZornOctonion : IsAlternative ZornOctonion where
  left_alt x y := ZornOctonion.ext (TauCeti.Octonion.left_alternative x.val y.val)
  right_alt x y := ZornOctonion.ext (TauCeti.Octonion.right_alternative x.val y.val)

@[nolint defsWithUnderscore]
instance instModuleRealZornOctonion : Module ℝ ZornOctonion where
  smul r x := ⟨r • x.val⟩
  one_smul x := ZornOctonion.ext (one_smul ℝ x.val)
  mul_smul r s x := ZornOctonion.ext (mul_smul r s x.val)
  smul_zero r := ZornOctonion.ext (smul_zero r)
  smul_add r x y := ZornOctonion.ext (smul_add r x.val y.val)
  add_smul r s x := ZornOctonion.ext (add_smul r s x.val)
  zero_smul x := ZornOctonion.ext (zero_smul ℝ x.val)

instance instIsScalarTowerZornOctonion : IsScalarTower ℝ ZornOctonion ZornOctonion where
  smul_assoc r x y := ZornOctonion.ext (smul_assoc r x.val y.val)

instance instSMulCommClassZornOctonion : SMulCommClass ℝ ZornOctonion ZornOctonion where
  smul_comm r x y := ZornOctonion.ext (smul_comm r x.val y.val)

@[simp, grind =]
theorem ZornOctonion.val_zero : (0 : ZornOctonion).val = 0 := by rfl

@[simp, grind =]
theorem ZornOctonion.val_one : (1 : ZornOctonion).val = 1 := by rfl

@[simp, grind =]
theorem ZornOctonion.val_add (x y : ZornOctonion) : (x + y).val = x.val + y.val := by rfl

@[simp, grind =]
theorem ZornOctonion.val_neg (x : ZornOctonion) : (-x).val = -x.val := by rfl

@[simp, grind =]
theorem ZornOctonion.val_sub (x y : ZornOctonion) : (x - y).val = x.val - y.val := by rfl

@[simp, grind =]
theorem ZornOctonion.val_mul (x y : ZornOctonion) : (x * y).val = x.val * y.val := by rfl

@[simp, grind =]
theorem ZornOctonion.val_smul (r : ℝ) (x : ZornOctonion) : (r • x).val = r • x.val := by rfl

/-- Embedding of `ZornOctonion` into `PiLp 1 (fun _ : Fin 8 ↦ ℝ)` via `zornCoord`. -/
@[nolint defsWithUnderscore]
def zornOctonionToPiLp (x : ZornOctonion) : PiLp 1 (fun _ : Fin 8 ↦ ℝ) :=
  WithLp.toLp 1 (zornCoord x.val)

/-- Definitional unfolding of `zornOctonionToPiLp`. -/
theorem zornOctonionToPiLp_def :
    zornOctonionToPiLp = fun x : ZornOctonion ↦ WithLp.toLp 1 (zornCoord x.val) := by rfl

/-- Evaluation formula for `zornOctonionToPiLp`. -/
@[simp, grind =]
theorem zornOctonionToPiLp_apply (x : ZornOctonion) :
    zornOctonionToPiLp x = WithLp.toLp 1 (zornCoord x.val) := by rfl

@[nolint defsWithUnderscore]
instance instNormZornOctonion : Norm ZornOctonion where
  norm x := ‖zornOctonionToPiLp x‖

@[nolint defsWithUnderscore]
instance instNormedAddCommGroupZornOctonion : NormedAddCommGroup ZornOctonion where
  dist x y := dist (zornOctonionToPiLp x) (zornOctonionToPiLp y)
  edist x y := edist (zornOctonionToPiLp x) (zornOctonionToPiLp y)
  dist_self x := dist_self _
  dist_comm x y := dist_comm _ _
  dist_triangle x y z := dist_triangle _ _ _
  edist_dist x y := edist_dist _ _
  eq_of_dist_eq_zero {x y} h := by
    have hlp := eq_of_dist_eq_zero h
    have hc : zornCoord x.val = zornCoord y.val := congrArg WithLp.ofLp hlp
    exact ZornOctonion.ext (zornCoord.injective hc)
  dist_eq x y := by
    change dist (zornOctonionToPiLp x) (zornOctonionToPiLp y) = ‖zornOctonionToPiLp (-x + y)‖
    have hmap : zornOctonionToPiLp (-x + y) = -zornOctonionToPiLp x + zornOctonionToPiLp y := by
      ext μ
      change zornCoord (-x.val + y.val) μ = -zornCoord x.val μ + zornCoord y.val μ
      rw [map_add, map_neg]
      rfl
    rw [hmap]
    exact dist_eq_norm_neg_add _ _

@[nolint defsWithUnderscore]
instance instNormedSpaceZornOctonion : NormedSpace ℝ ZornOctonion where
  norm_smul_le r x := by
    change ‖WithLp.toLp 1 (zornCoord (r • x.val))‖ ≤ ‖r‖ * ‖zornOctonionToPiLp x‖
    rw [map_smul]
    exact norm_smul_le r (zornOctonionToPiLp x)

instance instCompleteSpaceZornOctonion : CompleteSpace ZornOctonion :=
  let e : ZornOctonion ≃ᵢ PiLp 1 (fun _ : Fin 8 ↦ ℝ) :=
    { toFun := zornOctonionToPiLp
      invFun := fun y ↦ ⟨zornCoord.symm (WithLp.ofLp y)⟩
      left_inv := fun x ↦ ZornOctonion.ext (zornCoord.symm_apply_apply x.val)
      right_inv := fun y ↦ by
        ext μ
        exact congrFun (zornCoord.apply_symm_apply (WithLp.ofLp y)) μ
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  e.completeSpace_iff.mpr inferInstance

/-- Explicit `ℓ¹` coordinate norm formula on `ZornOctonion`. -/
@[simp, grind =]
theorem norm_zornOctonion (x : ZornOctonion) :
    ‖x‖ = ∑ μ : Fin 8, |zornCoord x.val μ| := by
  change ‖WithLp.toLp 1 (zornCoord x.val)‖ = _
  rw [PiLp.norm_eq_of_nat 1 (by norm_num)]
  simp

/-- Each split-Fano basis element `⟨zornFullBasis μ⟩` has unit norm in `ZornOctonion`. -/
theorem norm_zornFullBasis (μ : Fin 8) :
    ‖(⟨zornFullBasis μ⟩ : ZornOctonion)‖ = 1 := by
  rw [norm_zornOctonion]
  simp [zornCoord_zornFullBasis, apply_ite abs]

instance instNormOneClassZornOctonion : NormOneClass ZornOctonion where
  norm_one := norm_zornFullBasis 0

/-- Exact submultiplicativity `‖x * y‖ ≤ ‖x‖ * ‖y‖` of the Zorn split-Fano `ℓ¹` norm. -/
theorem norm_mul_zornOctonion_le (x y : ZornOctonion) :
    ‖x * y‖ ≤ ‖x‖ * ‖y‖ := by
  have hx : x = ∑ μ : Fin 8, zornCoord x.val μ • (⟨zornFullBasis μ⟩ : ZornOctonion) := by
    ext : 1
    have hsum : (∑ μ : Fin 8, zornCoord x.val μ • (⟨zornFullBasis μ⟩ : ZornOctonion)).val =
        ∑ μ : Fin 8, zornCoord x.val μ • zornFullBasis μ := by
      simp [Fin.sum_univ_eight]
    rw [hsum, sum_zornCoord_smul_zornFullBasis]
  have hy : y = ∑ ν : Fin 8, zornCoord y.val ν • (⟨zornFullBasis ν⟩ : ZornOctonion) := by
    ext : 1
    have hsum : (∑ ν : Fin 8, zornCoord y.val ν • (⟨zornFullBasis ν⟩ : ZornOctonion)).val =
        ∑ ν : Fin 8, zornCoord y.val ν • zornFullBasis ν := by
      simp [Fin.sum_univ_eight]
    rw [hsum, sum_zornCoord_smul_zornFullBasis]
  have hprod : x * y =
      ∑ μ : Fin 8, ∑ ν : Fin 8,
        (zornCoord x.val μ * zornCoord y.val ν) •
          (⟨zornFullBasis μ * zornFullBasis ν⟩ : ZornOctonion) := by
    conv_lhs => rw [hx, hy]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    ext : 1
    change (zornCoord x.val μ • zornFullBasis μ) * (zornCoord y.val ν • zornFullBasis ν) =
      (zornCoord x.val μ * zornCoord y.val ν) • (zornFullBasis μ * zornFullBasis ν)
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have hbasis_norm : ∀ μ ν : Fin 8,
      ‖(⟨zornFullBasis μ * zornFullBasis ν⟩ : ZornOctonion)‖ = 1 := fun μ ν ↦ by
    obtain ⟨ρ, hpos | hneg⟩ := zornFullBasis_mul μ ν
    · rw [hpos, norm_zornFullBasis]
    · have heq : (⟨zornFullBasis μ * zornFullBasis ν⟩ : ZornOctonion) = -⟨zornFullBasis ρ⟩ :=
        ZornOctonion.ext hneg
      rw [heq, norm_neg, norm_zornFullBasis]
  rw [hprod]
  calc ‖∑ μ : Fin 8, ∑ ν : Fin 8,
          (zornCoord x.val μ * zornCoord y.val ν) •
            (⟨zornFullBasis μ * zornFullBasis ν⟩ : ZornOctonion)‖
      ≤ ∑ μ : Fin 8, ∑ ν : Fin 8,
          ‖(zornCoord x.val μ * zornCoord y.val ν) •
            (⟨zornFullBasis μ * zornFullBasis ν⟩ : ZornOctonion)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ ↦ norm_sum_le _ _)
    _ = ∑ μ : Fin 8, ∑ ν : Fin 8, |zornCoord x.val μ| * |zornCoord y.val ν| := by
        refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_mul, hbasis_norm, mul_one]
    _ = (∑ μ : Fin 8, |zornCoord x.val μ|) * (∑ ν : Fin 8, |zornCoord y.val ν|) :=
        (Finset.sum_mul_sum _ _ _ _).symm
    _ = ‖x‖ * ‖y‖ := by rw [norm_zornOctonion, norm_zornOctonion]

/-- `ZornOctonion` is not associative (`main.tex:546`, `697`). -/
theorem not_associative_zornOctonion :
    ∃ x y z : ZornOctonion, x * y * z ≠ x * (y * z) := by
  by_contra hall
  have hassoc : Std.Associative (· * · : TauCeti.Octonion ℝ → TauCeti.Octonion ℝ →
      TauCeti.Octonion ℝ) :=
    ⟨fun a b c ↦ by
      have h : (⟨a⟩ : ZornOctonion) * ⟨b⟩ * ⟨c⟩ = ⟨a⟩ * (⟨b⟩ * ⟨c⟩) :=
        Classical.not_not.mp fun hne ↦ hall ⟨⟨a⟩, ⟨b⟩, ⟨c⟩, hne⟩
      exact congrArg ZornOctonion.val h⟩
  exact TauCeti.Octonion.not_associative hassoc

end ZornOctonionAlgebra

/-! ### 3. Baez Eq. (34) quadratic-form commutator identity -/

section BaezIdentity

/-- Polar bilinear form `(N(x + y) - N(x) - N(y)) / 2` associated to the split-octonion quadratic
form `TauCeti.Octonion.norm` (`main.tex:681`, Baez 2002 Eq. (34)). -/
@[nolint defsWithUnderscore]
def zornPolar (x y : TauCeti.Octonion ℝ) : ℝ :=
  (TauCeti.Octonion.norm (x + y) - TauCeti.Octonion.norm x - TauCeti.Octonion.norm y) / 2

/-- Definitional unfolding of `zornPolar`. -/
theorem zornPolar_def :
    zornPolar = fun x y : TauCeti.Octonion ℝ ↦
      (TauCeti.Octonion.norm (x + y) - TauCeti.Octonion.norm x - TauCeti.Octonion.norm y) / 2 := by
  rfl

/-- Evaluation of `zornPolar`. -/
@[simp, grind =]
theorem zornPolar_apply (x y : TauCeti.Octonion ℝ) :
    zornPolar x y =
      (TauCeti.Octonion.norm (x + y) - TauCeti.Octonion.norm x - TauCeti.Octonion.norm y) / 2 := by
  rfl

/-- **Baez's quadratic-form commutator identity on `TauCeti.Octonion.imaginary ℝ`
(`main.tex:680–683`, Baez 2002 Eq. (34))**: for the algebraic split-octonion quadratic form `N` and
its polar form `zornPolar`, `N(x * y - y * x) = 4 * (N(x) * N(y) - (zornPolar x y) ^ 2)` for all
purely imaginary split octonions `x, y`. -/
theorem baez_norm_commutator_imaginary {x y : TauCeti.Octonion ℝ}
    (hx : x ∈ TauCeti.Octonion.imaginary ℝ) (hy : y ∈ TauCeti.Octonion.imaginary ℝ) :
    TauCeti.Octonion.norm (x * y - y * x) =
      4 * (TauCeti.Octonion.norm x * TauCeti.Octonion.norm y - (zornPolar x y) ^ 2) := by
  rw [TauCeti.Octonion.mem_imaginary, TauCeti.Octonion.trace_apply] at hx hy
  have hxb : x.b = -x.a := by linarith
  have hyb : y.b = -y.a := by linarith
  simp [zornPolar_apply, TauCeti.Octonion.norm_def, Matrix.vec3_dotProduct,
    cross_apply, Matrix.vecHead, Matrix.vecTail, hxb, hyb]
  ring

end BaezIdentity

end Papers.arxiv_2511_06357
