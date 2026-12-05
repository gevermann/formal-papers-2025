module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriana Cardoso, António Machiavelo,
   "The Dedekind-Hasse Criterion in Quaternion Algebras", arXiv:2506.22651,
   https://arxiv.org/abs/2506.22651. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2506_22651.BasisBound

/-!
# Maximal Order of Discriminant 13 in $\left(\frac{-7,-13}{\mathbb{Q}}\right)$

Formalization of the order $\mathcal{H}_{7,13}$, its multiplication matrix $B_{13}$, its $p < 125$
prime reduction, its Hadamard ratio, and exhaustive small-prime verification for $p \in \{2, 3, 5\}$
from Section 5.2 and Section 6 of Adriana Cardoso and António Machiavelo, *The Dedekind–Hasse
Criterion in Quaternion Algebras* (`arXiv:2506.22651`, lines 787–838 and 860–878):

* `v0_13`, `v1_13`, `v2_13`, `v3_13`, `orderDisc13`, `isOrder_orderDisc13`, and
  `basisOrderDisc13`: construction of the maximal order $\mathcal{H}_{7,13} = \mathbb{Z}[1,
  \frac{1}{2}(1+i), \frac{1}{7}(i+k), \frac{1}{14}(7+i+7j+k)]$ in
  $\mathbb{A} = \left(\frac{-7,-13}{\mathbb{Q}}\right)$ and its `ℤ`-basis, together with its
  norm form `norm13Int` and `intNorm_basisLinComb_orderDisc13`.
* `quatMatrix13`, `leftMulMatrix13`, and `basisLinComb_mul_orderDisc13`: explicit $4 \times 4$
  integer matrix $B_{13}$ for left multiplication in $\mathcal{H}_{7,13}$ (line 871) and its
  companion matrix for right action on multiplier coordinates.
* `qNorm_div_prime_lt_one_orderDisc13` and `isPrincipalIdealRing_orderDisc13_of_lt_125`:
  tightened prime reduction $p < 125$ via simultaneous Dirichlet approximation at $Q = 5$ on the
  three fractional basis coordinates (lines 804–830).
* `hadamardRatio_basisOrderDisc13`: computation of the Hadamard ratio $(13/16)^{1/4}$ for the
  Euclidean lattice embedding of $\mathcal{H}_{7,13}$ (lines 834–836).
* `mem_dedekindHasseSet_orderDisc13_of_small_primes`: exhaustive verification of the
  Dedekind–Hasse condition for the small primes $p \in \{2, 3, 5\}$ (lines 837–838); see
  `Papers/arxiv-2506.22651/DiscriminantThirteenPID.lean` for $p \ge 7$ and the main theorems.
-/

@[expose] public section

open scoped Quaternion

namespace Papers.arxiv_2506_22651

open TauCeti.IntegralOrder

section OrderDisc13

/-- Ambient definite quaternion algebra $\mathbb{A} = \left(\frac{-7,-13}{\mathbb{Q}}\right)$. -/
abbrev AlgDisc13 : Type := ℍ[ℚ, -(7 : ℚ), -(13 : ℚ)]

private theorem ha13 : (0 : ℚ) < (7 : ℚ) := by norm_num
private theorem hb13 : (0 : ℚ) < (13 : ℚ) := by norm_num

/-- First basis element `v₀ = 1` of $\mathcal{H}_{7,13}$. -/
def v0_13 : AlgDisc13 := 1
/-- Second basis element `v₁ = (1 + i) / 2` of $\mathcal{H}_{7,13}$. -/
def v1_13 : AlgDisc13 := ⟨1 / 2, 1 / 2, 0, 0⟩
/-- Third basis element `v₂ = (i + k) / 7` of $\mathcal{H}_{7,13}$. -/
def v2_13 : AlgDisc13 := ⟨0, 1 / 7, 0, 1 / 7⟩
/-- Fourth basis element `v₃ = (7 + i + 7j + k) / 14` of $\mathcal{H}_{7,13}$. -/
def v3_13 : AlgDisc13 := ⟨1 / 2, 1 / 14, 1 / 2, 1 / 14⟩

@[simp, grind =] theorem v0_13_def : v0_13 = 1 := rfl
@[simp, grind =] theorem v1_13_def : v1_13 = ⟨1 / 2, 1 / 2, 0, 0⟩ := rfl
@[simp, grind =] theorem v2_13_def : v2_13 = ⟨0, 1 / 7, 0, 1 / 7⟩ := rfl
@[simp, grind =] theorem v3_13_def : v3_13 = ⟨1 / 2, 1 / 14, 1 / 2, 1 / 14⟩ := rfl

/-- Indexed family `(v₀, v₁, v₂, v₃)` generating $\mathcal{H}_{7,13}$. -/
def vecDisc13 : Fin 4 → AlgDisc13
  | 0 => v0_13
  | 1 => v1_13
  | 2 => v2_13
  | 3 => v3_13

@[simp, grind =] theorem vecDisc13_0 : vecDisc13 0 = v0_13 := rfl
@[simp, grind =] theorem vecDisc13_1 : vecDisc13 1 = v1_13 := rfl
@[simp, grind =] theorem vecDisc13_2 : vecDisc13 2 = v2_13 := rfl
@[simp, grind =] theorem vecDisc13_3 : vecDisc13 3 = v3_13 := rfl

/-- Multiplication matrix $B_{13}$ representing $\alpha = a v_0 + b v_1 + c v_2 + d v_3$ in
the basis `(v₀, v₁, v₂, v₃)` of $\mathcal{H}_{7,13}$ (`OrdersPID_ArXiv.tex`, line 871). -/
def quatMatrix13 (a b c d : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![a, -2 * b - c - d, -2 * c - 2 * d, -4 * d],
              ![b, a + b + d, 2 * d, -2 * c],
              ![c, -2 * d, a + b, 2 * b + c],
              ![d, c + d, -b, a + d]]

/-- Matrix whose columns represent `v₀ δ, v₁ δ, v₂ δ, v₃ δ` in the basis `(v₀, v₁, v₂, v₃)`
for `δ = d₀ v₀ + d₁ v₁ + d₂ v₂ + d₃ v₃`, so `(leftMulMatrix13 d₀ d₁ d₂ d₃).mulVec a` gives the
coordinates of `(a₀ v₀ + a₁ v₁ + a₂ v₂ + a₃ v₃) * δ`. -/
def leftMulMatrix13 (d0 d1 d2 d3 : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![d0, -2 * d1, -d1 - 2 * d2, -d1 - 2 * d2 - 4 * d3],
              ![d1, d0 + d1, -2 * d3, d1 + 2 * d2],
              ![d2, d2 + 2 * d3, d0 + d3, -2 * d1],
              ![d3, -d2, d1, d0 + d1 + d3]]

@[simp, grind =]
theorem leftMulMatrix13_apply (d0 d1 d2 d3 : ℤ) :
    leftMulMatrix13 d0 d1 d2 d3 =
      Matrix.of ![![d0, -2 * d1, -d1 - 2 * d2, -d1 - 2 * d2 - 4 * d3],
                  ![d1, d0 + d1, -2 * d3, d1 + 2 * d2],
                  ![d2, d2 + 2 * d3, d0 + d3, -2 * d1],
                  ![d3, -d2, d1, d0 + d1 + d3]] := rfl

/-- Integer linear combination `∑ i, d i • vecDisc13 i` in $\mathbb{A}$. -/
def linComb13 (d : Fin 4 → ℤ) : AlgDisc13 :=
  ∑ i : Fin 4, (d i : ℤ) • vecDisc13 i

theorem linComb13_apply (d : Fin 4 → ℤ) :
    linComb13 d =
      ⟨(d 0 : ℚ) + (d 1 : ℚ) / 2 + (d 3 : ℚ) / 2,
        (d 1 : ℚ) / 2 + (d 2 : ℚ) / 7 + (d 3 : ℚ) / 14,
        (d 3 : ℚ) / 2,
        (d 2 : ℚ) / 7 + (d 3 : ℚ) / 14⟩ := by
  ext <;> simp [linComb13, Fin.sum_univ_four, vecDisc13, v0_13, v1_13, v2_13, v3_13] <;> ring

theorem linComb13_mul (a d : Fin 4 → ℤ) :
    linComb13 a * linComb13 d =
      linComb13 ((quatMatrix13 (a 0) (a 1) (a 2) (a 3)).mulVec d) := by
  ext <;>
    simp [linComb13_apply, quatMatrix13, dotProduct, Fin.sum_univ_four] <;>
    ring

theorem quatMatrix13_mulVec_eq_leftMulMatrix13 (a d : Fin 4 → ℤ) :
    (quatMatrix13 (a 0) (a 1) (a 2) (a 3)).mulVec d =
      (leftMulMatrix13 (d 0) (d 1) (d 2) (d 3)).mulVec a := by
  ext i
  fin_cases i <;>
    simp [quatMatrix13, leftMulMatrix13, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    ring

theorem linearIndependent_vecDisc13 : LinearIndependent ℚ vecDisc13 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hre := congrArg QuaternionAlgebra.re hc
  have himI := congrArg QuaternionAlgebra.imI hc
  have himJ := congrArg QuaternionAlgebra.imJ hc
  have himK := congrArg QuaternionAlgebra.imK hc
  simp [Fin.sum_univ_four, vecDisc13, v0_13, v1_13, v2_13, v3_13] at hre himI himJ himK
  intro i
  fin_cases i <;> simp <;> linarith

private theorem span_vecDisc13_eq_top :
    Submodule.span ℚ (Set.range vecDisc13) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx :
      x = (x.re - x.imI - x.imJ + x.imK) • vecDisc13 0 +
            (2 * x.imI - 2 * x.imK) • vecDisc13 1 +
            (7 * x.imK - x.imJ) • vecDisc13 2 +
            (2 * x.imJ) • vecDisc13 3 := by
    ext <;> simp [vecDisc13, v0_13, v1_13, v2_13, v3_13] <;> ring
  rw [hx]
  exact Submodule.add_mem _
    (Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩))

/-- The maximal order $\mathcal{H}_{7,13} = \mathbb{Z}[1, \frac{1}{2}(1+i), \frac{1}{7}(i+k),
\frac{1}{14}(7+i+7j+k)]$ in $\mathbb{A} = \left(\frac{-7,-13}{\mathbb{Q}}\right)$. -/
def orderDisc13 : Subalgebra ℤ AlgDisc13 where
  carrier := Set.range linComb13
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨d, rfl⟩
    exact ⟨(quatMatrix13 (a 0) (a 1) (a 2) (a 3)).mulVec d, (linComb13_mul a d).symm⟩
  one_mem' := ⟨![1, 0, 0, 0], by
    ext <;> simp [linComb13_apply]⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨d, rfl⟩
    refine ⟨a + d, ?_⟩
    simp only [linComb13, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  zero_mem' := ⟨0, by simp [linComb13]⟩
  algebraMap_mem' z := ⟨![z, 0, 0, 0], by
    ext <;> simp [linComb13_apply]⟩

theorem vecDisc13_mem_orderDisc13 (i : Fin 4) : vecDisc13 i ∈ orderDisc13 := by
  refine ⟨Pi.single i 1, ?_⟩
  dsimp only [linComb13]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Canonical `ℤ`-basis `(v₀, v₁, v₂, v₃)` of `orderDisc13`. -/
noncomputable def basisOrderDisc13 : Module.Basis (Fin 4) ℤ orderDisc13 := by
  refine Module.Basis.mk
    (v := fun i : Fin 4 ↦ ⟨vecDisc13 i, vecDisc13_mem_orderDisc13 i⟩) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcQ : ∑ i : Fin 4, (c i : ℚ) • vecDisc13 i = 0 := by
      have h1 := congrArg (fun x : orderDisc13 ↦ (x : AlgDisc13)) hc
      simpa [Int.cast_smul_eq_zsmul] using h1
    have hli := Fintype.linearIndependent_iff.mp linearIndependent_vecDisc13
      (fun i ↦ (c i : ℚ)) hcQ
    intro i
    exact Int.cast_injective (hli i)
  · intro x _
    obtain ⟨d, hd⟩ := x.2
    have hx :
        x = ∑ i : Fin 4, d i • (⟨vecDisc13 i, vecDisc13_mem_orderDisc13 i⟩ : orderDisc13) := by
      apply Subtype.ext
      simpa [linComb13] using hd.symm
    rw [hx]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The first basis element `basisOrderDisc13 0` equals `1`. -/
@[simp, grind =]
theorem basisOrderDisc13_zero : basisOrderDisc13 0 = 1 := by
  apply Subtype.ext
  simp [basisOrderDisc13, vecDisc13, v0_13]

@[simp, grind =]
theorem basisOrderDisc13_apply (i : Fin 4) :
    (basisOrderDisc13 i : AlgDisc13) = vecDisc13 i := by
  simp [basisOrderDisc13]

theorem coe_basisLinComb_orderDisc13 (d : Fin 4 → ℤ) :
    (basisLinComb basisOrderDisc13 d : AlgDisc13) = linComb13 d := by
  simp [basisLinComb_apply, basisOrderDisc13, linComb13]

/-- `orderDisc13` is a `ℤ`-order in $\mathbb{A} = \left(\frac{-7,-13}{\mathbb{Q}}\right)$. -/
theorem isOrder_orderDisc13 : IsOrder ℚ orderDisc13 := by
  rw [isOrder_iff]
  refine ⟨Module.Finite.of_basis basisOrderDisc13, ?_⟩
  rw [eq_top_iff, ← span_vecDisc13_eq_top]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span (vecDisc13_mem_orderDisc13 i)

/-- Rational square decomposition of the reduced norm on `orderDisc13` (`OrdersPID_ArXiv.tex`,
lines 797–801). -/
theorem ratCast_intNorm_basisLinComb_orderDisc13 (d : Fin 4 → ℤ) :
    (intNorm isOrder_orderDisc13 (basisLinComb basisOrderDisc13 d) : ℚ) =
      ((d 0 : ℚ) + (d 1 : ℚ) / 2 + (d 3 : ℚ) / 2) ^ 2 +
        7 * ((d 1 : ℚ) / 2 + (d 2 : ℚ) / 7 + (d 3 : ℚ) / 14) ^ 2 +
        13 * ((d 3 : ℚ) / 2) ^ 2 +
        91 * ((d 2 : ℚ) / 7 + (d 3 : ℚ) / 14) ^ 2 := by
  rw [coe_intNorm, coe_basisLinComb_orderDisc13, linComb13_apply, qNorm_apply]
  ring

/-- Explicit integer quadratic form for the reduced norm on `orderDisc13`:
`N(d₀ v₀ + d₁ v₁ + d₂ v₂ + d₃ v₃) = d₀² + d₀ d₁ + d₀ d₃ + 2 d₁² + d₁ d₂ + d₁ d₃ + 2 d₂² +
2 d₂ d₃ + 4 d₃²`. -/
theorem intNorm_basisLinComb_orderDisc13 (d : Fin 4 → ℤ) :
    intNorm isOrder_orderDisc13 (basisLinComb basisOrderDisc13 d) =
      d 0 ^ 2 + d 0 * d 1 + d 0 * d 3 + 2 * d 1 ^ 2 + d 1 * d 2 + d 1 * d 3 +
        2 * d 2 ^ 2 + 2 * d 2 * d 3 + 4 * d 3 ^ 2 := by
  apply Int.cast_injective (α := ℚ)
  rw [ratCast_intNorm_basisLinComb_orderDisc13]
  push_cast
  ring

/-- Multiplication in `orderDisc13` corresponds to matrix-vector multiplication by
`quatMatrix13` (`B_{13}`, `OrdersPID_ArXiv.tex`, line 871). -/
theorem basisLinComb_mul_orderDisc13 (a d : Fin 4 → ℤ) :
    basisLinComb basisOrderDisc13 a * basisLinComb basisOrderDisc13 d =
      basisLinComb basisOrderDisc13 ((quatMatrix13 (a 0) (a 1) (a 2) (a 3)).mulVec d) := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, coe_basisLinComb_orderDisc13, coe_basisLinComb_orderDisc13,
    coe_basisLinComb_orderDisc13, linComb13_mul]

/-- Remainder-norm criterion for `p⁻¹ • δ` to belong to `dedekindHasseSet orderDisc13`. -/
theorem mem_dedekindHasseSet_of_mul_sub_prime_smul
    {p : ℕ} (hp : Nat.Prime p) {δ γ α β : orderDisc13}
    (hnot_mem : ((p : ℚ)⁻¹ • (δ : AlgDisc13)) ∉ orderDisc13)
    (hγ_ne : γ ≠ 0) (hγ_lt : qNorm (γ : AlgDisc13) < (p : ℚ) ^ 2)
    (hγ_eq : α * δ - (p : ℤ) • β = γ) :
    ((p : ℚ)⁻¹ • (δ : AlgDisc13)) ∈ dedekindHasseSet orderDisc13 := by
  have hp_ne_rat : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hdiff_coe :
      (α : AlgDisc13) * ((p : ℚ)⁻¹ • (δ : AlgDisc13)) - (β : AlgDisc13) =
        (p : ℚ)⁻¹ • (γ : AlgDisc13) := by
    have hp_coe : (((p : ℤ) : orderDisc13) : AlgDisc13) = ((p : ℚ) : AlgDisc13) := by
      rw [coe_intCast_order]
      push_cast
      rfl
    have h1 := congrArg (fun x : orderDisc13 ↦ (x : AlgDisc13)) hγ_eq
    rw [Subalgebra.coe_sub, Subalgebra.coe_mul, zsmul_eq_mul, Subalgebra.coe_mul, hp_coe,
      QuaternionAlgebra.coe_mul_eq_smul] at h1
    calc (α : AlgDisc13) * ((p : ℚ)⁻¹ • (δ : AlgDisc13)) - (β : AlgDisc13)
        = (p : ℚ)⁻¹ • ((α : AlgDisc13) * (δ : AlgDisc13)) - (β : AlgDisc13) := by
            rw [← QuaternionAlgebra.coe_mul_eq_smul (p : ℚ)⁻¹ _,
              ← mul_assoc, ← QuaternionAlgebra.coe_commutes (p : ℚ)⁻¹ (α : AlgDisc13),
              mul_assoc, QuaternionAlgebra.coe_mul_eq_smul (p : ℚ)⁻¹ _]
      _ = (p : ℚ)⁻¹ • ((α : AlgDisc13) * (δ : AlgDisc13) - (p : ℚ) • (β : AlgDisc13)) := by
            rw [smul_sub, smul_smul, inv_mul_cancel₀ hp_ne_rat, one_smul]
      _ = (p : ℚ)⁻¹ • (γ : AlgDisc13) := by rw [h1]
  refine mem_dedekindHasseSet_iff.mpr ⟨hnot_mem, α, β, ?_⟩
  rw [mem_unitNormBall_iff, hdiff_coe, qNorm_smul]
  have hnorm_pos : 0 < qNorm (γ : AlgDisc13) :=
    qNorm_pos_of_ne_zero ha13 hb13 (Subtype.coe_ne_coe.mpr hγ_ne)
  have hp_sq_pos : (0 : ℚ) < (p : ℚ) ^ 2 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [inv_pow, inv_mul_lt_iff₀ hp_sq_pos]
  linarith

end OrderDisc13

section TightenedPrimeBound

/-- Tightened norm bound (`OrdersPID_ArXiv.tex`, lines 815–826): if `|d₀| ≤ p/2` and
`|d₁|, |d₂|, |d₃| < p/5` ($Q = 5$) with `0 < p`, then `qNorm (δ / p) < 1` (bounded by
`93 / 100`). -/
theorem qNorm_div_prime_lt_one_orderDisc13 {p : ℕ} (hp : 0 < p) (d : Fin 4 → ℤ)
    (hd0 : |(d 0 : ℝ)| ≤ (p : ℝ) / 2) (hd1 : |(d 1 : ℝ)| < (p : ℝ) / 5)
    (hd2 : |(d 2 : ℝ)| < (p : ℝ) / 5) (hd3 : |(d 3 : ℝ)| < (p : ℝ) / 5) :
    qNorm ((p : ℚ)⁻¹ • (basisLinComb basisOrderDisc13 d : AlgDisc13)) < 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hp_ne_rat : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hnorm_rat :
      qNorm ((p : ℚ)⁻¹ • (basisLinComb basisOrderDisc13 d : AlgDisc13)) =
        ((d 0 : ℚ) / (p : ℚ) + (d 1 : ℚ) / (2 * (p : ℚ)) + (d 3 : ℚ) / (2 * (p : ℚ))) ^ 2 +
          7 * ((d 1 : ℚ) / (2 * (p : ℚ)) + (d 2 : ℚ) / (7 * (p : ℚ)) +
            (d 3 : ℚ) / (14 * (p : ℚ))) ^ 2 +
          13 * ((d 3 : ℚ) / (2 * (p : ℚ))) ^ 2 +
          91 * ((d 2 : ℚ) / (7 * (p : ℚ)) + (d 3 : ℚ) / (14 * (p : ℚ))) ^ 2 := by
    rw [qNorm_smul, ← coe_intNorm isOrder_orderDisc13, ratCast_intNorm_basisLinComb_orderDisc13]
    field_simp [hp_ne_rat]
  suffices hreal :
      ((qNorm ((p : ℚ)⁻¹ • (basisLinComb basisOrderDisc13 d : AlgDisc13)) : ℚ) : ℝ) < 1 by
    exact_mod_cast hreal
  rw [hnorm_rat]
  push_cast
  set x0 : ℝ := (d 0 : ℝ) / (p : ℝ)
  set x1 : ℝ := (d 1 : ℝ) / (p : ℝ)
  set x2 : ℝ := (d 2 : ℝ) / (p : ℝ)
  set x3 : ℝ := (d 3 : ℝ) / (p : ℝ)
  have hx0 : |x0| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hp_pos, div_le_iff₀ hp_pos]; linarith
  have hx1 : |x1| < 1 / 5 := by
    rw [abs_div, abs_of_pos hp_pos, div_lt_iff₀ hp_pos]; linarith
  have hx2 : |x2| < 1 / 5 := by
    rw [abs_div, abs_of_pos hp_pos, div_lt_iff₀ hp_pos]; linarith
  have hx3 : |x3| < 1 / 5 := by
    rw [abs_div, abs_of_pos hp_pos, div_lt_iff₀ hp_pos]; linarith
  have hx1_half : |x1 / 2| = |x1| / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hx3_half : |x3 / 2| = |x3| / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hx2_7 : |x2 / 7| = |x2| / 7 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 7)]
  have hx3_14 : |x3 / 14| = |x3| / 14 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 14)]
  have ha0 : |x0 + x1 / 2 + x3 / 2| < 7 / 10 := by
    calc |x0 + x1 / 2 + x3 / 2|
        ≤ |x0 + x1 / 2| + |x3 / 2| := abs_add_le _ _
      _ ≤ |x0| + |x1 / 2| + |x3 / 2| := by linarith [abs_add_le x0 (x1 / 2)]
      _ = |x0| + |x1| / 2 + |x3| / 2 := by rw [hx1_half, hx3_half]
      _ < 1 / 2 + (1 / 5) / 2 + (1 / 5) / 2 := by linarith
      _ = 7 / 10 := by norm_num
  have ha1 : |x1 / 2 + x2 / 7 + x3 / 14| < 1 / 7 := by
    calc |x1 / 2 + x2 / 7 + x3 / 14|
        ≤ |x1 / 2 + x2 / 7| + |x3 / 14| := abs_add_le _ _
      _ ≤ |x1 / 2| + |x2 / 7| + |x3 / 14| := by linarith [abs_add_le (x1 / 2) (x2 / 7)]
      _ = |x1| / 2 + |x2| / 7 + |x3| / 14 := by rw [hx1_half, hx2_7, hx3_14]
      _ < (1 / 5) / 2 + (1 / 5) / 7 + (1 / 5) / 14 := by linarith
      _ = 1 / 7 := by norm_num
  have ha2 : |x3 / 2| < 1 / 10 := by rw [hx3_half]; linarith
  have ha3 : |x2 / 7 + x3 / 14| < 3 / 70 := by
    calc |x2 / 7 + x3 / 14|
        ≤ |x2 / 7| + |x3 / 14| := abs_add_le _ _
      _ = |x2| / 7 + |x3| / 14 := by rw [hx2_7, hx3_14]
      _ < (1 / 5) / 7 + (1 / 5) / 14 := by linarith
      _ = 3 / 70 := by norm_num
  have hsq_lt : ∀ y b : ℝ, |y| < b → y ^ 2 < b ^ 2 := fun y b hy ↦ by
    obtain ⟨h1, h2⟩ := abs_lt.mp hy; nlinarith
  have hsq0 : (x0 + x1 / 2 + x3 / 2) ^ 2 < 49 / 100 := by
    have h1 := hsq_lt _ (7 / 10) ha0
    linarith [show ((7 : ℝ) / 10) ^ 2 = 49 / 100 by norm_num]
  have hsq1 : (x1 / 2 + x2 / 7 + x3 / 14) ^ 2 < 1 / 49 := by
    have h1 := hsq_lt _ (1 / 7) ha1
    linarith [show ((1 : ℝ) / 7) ^ 2 = 1 / 49 by norm_num]
  have hsq2 : (x3 / 2) ^ 2 < 1 / 100 := by
    have h1 := hsq_lt _ (1 / 10) ha2
    linarith [show ((1 : ℝ) / 10) ^ 2 = 1 / 100 by norm_num]
  have hsq3 : (x2 / 7 + x3 / 14) ^ 2 < 9 / 4900 := by
    have h1 := hsq_lt _ (3 / 70) ha3
    linarith [show ((3 : ℝ) / 70) ^ 2 = 9 / 4900 by norm_num]
  have hrew :
      (d 0 : ℝ) / (p : ℝ) + (d 1 : ℝ) / (2 * (p : ℝ)) + (d 3 : ℝ) / (2 * (p : ℝ)) =
        x0 + x1 / 2 + x3 / 2 ∧
      (d 1 : ℝ) / (2 * (p : ℝ)) + (d 2 : ℝ) / (7 * (p : ℝ)) + (d 3 : ℝ) / (14 * (p : ℝ)) =
        x1 / 2 + x2 / 7 + x3 / 14 ∧
      (d 3 : ℝ) / (2 * (p : ℝ)) = x3 / 2 ∧
      (d 2 : ℝ) / (7 * (p : ℝ)) + (d 3 : ℝ) / (14 * (p : ℝ)) = x2 / 7 + x3 / 14 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [x0, x1, x2, x3] <;> ring
  rw [hrew.1, hrew.2.1, hrew.2.2.1, hrew.2.2.2]
  linarith

/-- **Prime reduction to $p < 125$ for $\mathcal{H}_{7,13}$** (`OrdersPID_ArXiv.tex`, lines
828–830): using simultaneous Dirichlet approximation (`hardy_wright_thm_201`) at $Q = 5$ on the
three fractional coordinates `(d₁/p, d₂/p, d₃/p)`, `orderDisc13` is a principal ideal ring
provided the Dedekind-Hasse criterion holds for all reduced deltas at primes `p < 125`. -/
theorem isPrincipalIdealRing_orderDisc13_of_lt_125
    (hsmall : ∀ p : ℕ, Nat.Prime p → p < 125 → ∀ d : Fin 4 → ℤ,
      d ≠ 0 → 0 ≤ d 0 → (∀ i, |d i| ≤ (p : ℤ) / 2) →
      ((p : ℤ) ∣ intNorm isOrder_orderDisc13 (basisLinComb basisOrderDisc13 d)) →
      ((p : ℚ)⁻¹ • (basisLinComb basisOrderDisc13 d : AlgDisc13)) ∈ dedekindHasseSet orderDisc13) :
    IsPrincipalIdealRing orderDisc13 := by
  rw [isPrincipalIdealRing_iff_reduction_deltas ha13 hb13 isOrder_orderDisc13 basisOrderDisc13]
  intro p hp d hd_ne hd0 hd_bound hdvd
  by_cases hp125 : p < 125
  · exact hsmall p hp hp125 d hd_ne hd0 hd_bound hdvd
  · have hp_gt : 125 < p := by
      have hne125 : p ≠ 125 := fun h ↦ by subst h; revert hp; decide
      omega
    have hp_pos_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hp_pos_int : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
    have hp_ne_int : (p : ℤ) ≠ 0 := ne_of_gt hp_pos_int
    have hp_ne_rat : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    let ρ : AlgDisc13 := (p : ℚ)⁻¹ • (basisLinComb basisOrderDisc13 d : AlgDisc13)
    have hρ_not_mem : ρ ∉ orderDisc13 :=
      (div_prime_basisLinComb_not_mem_iff basisOrderDisc13 hp hd_bound).mpr hd_ne
    obtain ⟨u, hu1, hu_le, k, hk_approx⟩ :=
      hardy_wright_thm_201 (by decide : 1 ≤ 5) 3
        (fun j : Fin 3 ↦ (d j.succ : ℝ) / (p : ℝ))
    have hu_le_125 : u ≤ 125 := by norm_num at hu_le; exact hu_le
    have hu_lt_p : u < p := lt_of_le_of_lt hu_le_125 hp_gt
    have hr_succ_lt : ∀ j : Fin 3,
        |(((u : ℤ) * d j.succ - (p : ℤ) * k j : ℤ) : ℝ)| < (p : ℝ) / 5 := by
      intro j
      have hkj := hk_approx j
      have h5 : ((5 : ℕ) : ℝ)⁻¹ = 1 / 5 := by norm_num
      rw [h5] at hkj
      have heq :
          (((u : ℤ) * d j.succ - (p : ℤ) * k j : ℤ) : ℝ) =
            (p : ℝ) * ((u : ℝ) * ((d j.succ : ℝ) / (p : ℝ)) - (k j : ℝ)) := by
        push_cast; field_simp [hp_pos_real.ne']
      rw [heq, abs_mul, abs_of_pos hp_pos_real]
      nlinarith
    let cmod : ℤ → ℤ := fun z ↦
      let rem := z % (p : ℤ)
      if rem ≤ (p : ℤ) / 2 then rem else rem - (p : ℤ)
    let cquot : ℤ → ℤ := fun z ↦
      let rem := z % (p : ℤ)
      if rem ≤ (p : ℤ) / 2 then z / (p : ℤ) else z / (p : ℤ) + 1
    have hcmod_bound : ∀ z : ℤ, |cmod z| ≤ (p : ℤ) / 2 := by
      intro z
      dsimp only [cmod]
      have hnonneg : 0 ≤ z % (p : ℤ) := Int.emod_nonneg z hp_ne_int
      have hlt : z % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos z hp_pos_int
      split_ifs with hle
      · rw [abs_of_nonneg hnonneg]; exact hle
      · rw [abs_of_neg (by omega)]; omega
    have hcmod_decomp : ∀ z : ℤ, z = (p : ℤ) * cquot z + cmod z := by
      intro z; simp only [cquot, cmod]
      split_ifs <;> linarith [Int.mul_ediv_add_emod z (p : ℤ)]
    let r : Fin 4 → ℤ :=
      Fin.cons (cmod ((u : ℤ) * d 0)) (fun j : Fin 3 ↦ (u : ℤ) * d j.succ - (p : ℤ) * k j)
    let qv : Fin 4 → ℤ := Fin.cons (cquot ((u : ℤ) * d 0)) k
    have hud_eq : ∀ i : Fin 4, (u : ℤ) * d i = (p : ℤ) * qv i + r i := by
      intro i
      refine Fin.cases (hcmod_decomp ((u : ℤ) * d 0)) (fun j ↦ ?_) i
      simp [qv, r]
    let γ : orderDisc13 := basisLinComb basisOrderDisc13 r
    let w : orderDisc13 := basisLinComb basisOrderDisc13 qv
    let ρ' : AlgDisc13 := (p : ℚ)⁻¹ • (γ : AlgDisc13)
    have hsub_mem : ((u : orderDisc13) : AlgDisc13) * ρ - ρ' ∈ orderDisc13 := by
      have heq : ((u : orderDisc13) : AlgDisc13) * ρ - ρ' = (w : AlgDisc13) := by
        have hlin : (u : ℚ) • linComb13 d = (p : ℚ) • linComb13 qv + linComb13 r := by
          have hq : ∀ i : Fin 4, (u : ℚ) * (d i : ℚ) = (p : ℚ) * (qv i : ℚ) + (r i : ℚ) :=
            fun i ↦ by exact_mod_cast hud_eq i
          ext <;> simp only [linComb13_apply]
          · change (u : ℚ) * ((d 0 : ℚ) + (d 1 : ℚ) / 2 + (d 3 : ℚ) / 2) =
              (p : ℚ) * ((qv 0 : ℚ) + (qv 1 : ℚ) / 2 + (qv 3 : ℚ) / 2) +
                ((r 0 : ℚ) + (r 1 : ℚ) / 2 + (r 3 : ℚ) / 2)
            linarith [hq 0, hq 1, hq 3]
          · change (u : ℚ) * ((d 1 : ℚ) / 2 + (d 2 : ℚ) / 7 + (d 3 : ℚ) / 14) =
              (p : ℚ) * ((qv 1 : ℚ) / 2 + (qv 2 : ℚ) / 7 + (qv 3 : ℚ) / 14) +
                ((r 1 : ℚ) / 2 + (r 2 : ℚ) / 7 + (r 3 : ℚ) / 14)
            linarith [hq 1, hq 2, hq 3]
          · change (u : ℚ) * ((d 3 : ℚ) / 2) = (p : ℚ) * ((qv 3 : ℚ) / 2) + (r 3 : ℚ) / 2
            linarith [hq 3]
          · change (u : ℚ) * ((d 2 : ℚ) / 7 + (d 3 : ℚ) / 14) =
              (p : ℚ) * ((qv 2 : ℚ) / 7 + (qv 3 : ℚ) / 14) + ((r 2 : ℚ) / 7 + (r 3 : ℚ) / 14)
            linarith [hq 2, hq 3]
        have hu_coe : ((u : orderDisc13) : AlgDisc13) = ((u : ℚ) : AlgDisc13) := by
          rw [← Int.cast_natCast, coe_intCast_order]; norm_cast
        calc ((u : orderDisc13) : AlgDisc13) * ρ - ρ'
            = (p : ℚ)⁻¹ • ((u : ℚ) • linComb13 d) - (p : ℚ)⁻¹ • linComb13 r := by
                simp only [ρ, ρ', γ, hu_coe, QuaternionAlgebra.coe_mul_eq_smul,
                  coe_basisLinComb_orderDisc13, smul_smul, mul_comm (u : ℚ) (p : ℚ)⁻¹]
          _ = (p : ℚ)⁻¹ • ((p : ℚ) • linComb13 qv + linComb13 r) - (p : ℚ)⁻¹ • linComb13 r := by
                rw [hlin]
          _ = ((p : ℚ)⁻¹ * (p : ℚ)) • linComb13 qv := by
                rw [smul_add, smul_smul, add_sub_cancel_right]
          _ = (w : AlgDisc13) := by
                rw [inv_mul_cancel₀ hp_ne_rat, one_smul, coe_basisLinComb_orderDisc13]
      rw [heq]; exact w.2
    have hρ'_not_mem : ρ' ∉ orderDisc13 := by
      intro hmem'
      have huρ_mem : ((u : orderDisc13) : AlgDisc13) * ρ ∈ orderDisc13 := by
        have h1 := orderDisc13.add_mem hsub_mem hmem'; rwa [sub_add_cancel] at h1
      have hpρ_mem : ((p : orderDisc13) : AlgDisc13) * ρ ∈ orderDisc13 := by
        have hp_coe : ((p : orderDisc13) : AlgDisc13) = ((p : ℚ) : AlgDisc13) := by
          rw [← Int.cast_natCast, coe_intCast_order]; norm_cast
        have heq : ((p : orderDisc13) : AlgDisc13) * ρ =
            (basisLinComb basisOrderDisc13 d : AlgDisc13) := by
          simp only [ρ, hp_coe, QuaternionAlgebra.coe_mul_eq_smul, smul_smul,
            mul_inv_cancel₀ hp_ne_rat, one_smul]
        rw [heq]; exact (basisLinComb basisOrderDisc13 d).2
      have hcop : Nat.Coprime u p := by
        refine (hp.coprime_iff_not_dvd.mpr ?_).symm
        intro hdvd_u
        have hle := Nat.le_of_dvd (by omega) hdvd_u
        omega
      let a0 : ℤ := Nat.gcdA u p
      let b0 : ℤ := Nat.gcdB u p
      have hbez : a0 * (u : ℤ) + b0 * (p : ℤ) = 1 := by
        have hg := Nat.gcd_eq_gcd_ab u p
        rw [hcop, Nat.cast_one] at hg
        dsimp only [a0, b0]; linarith
      have hρ_in : ρ ∈ orderDisc13 := by
        have hcomb := orderDisc13.add_mem
          (orderDisc13.mul_mem (orderDisc13.algebraMap_mem a0) huρ_mem)
          (orderDisc13.mul_mem (orderDisc13.algebraMap_mem b0) hpρ_mem)
        have heq :
            ((algebraMap ℤ AlgDisc13 a0) * (((u : orderDisc13) : AlgDisc13) * ρ) +
              (algebraMap ℤ AlgDisc13 b0) * (((p : orderDisc13) : AlgDisc13) * ρ)) = ρ := by
          have ha_coe : algebraMap ℤ AlgDisc13 a0 = ((a0 : ℚ) : AlgDisc13) := by
            rw [IsScalarTower.algebraMap_apply ℤ ℚ AlgDisc13, eq_intCast]; push_cast; rfl
          have hb_coe : algebraMap ℤ AlgDisc13 b0 = ((b0 : ℚ) : AlgDisc13) := by
            rw [IsScalarTower.algebraMap_apply ℤ ℚ AlgDisc13, eq_intCast]; push_cast; rfl
          have hu_coe : ((u : orderDisc13) : AlgDisc13) = ((u : ℚ) : AlgDisc13) := by
            rw [← Int.cast_natCast, coe_intCast_order]; norm_cast
          have hp_coe : ((p : orderDisc13) : AlgDisc13) = ((p : ℚ) : AlgDisc13) := by
            rw [← Int.cast_natCast, coe_intCast_order]; norm_cast
          rw [ha_coe, hb_coe, hu_coe, hp_coe]
          simp only [QuaternionAlgebra.coe_mul_eq_smul, smul_smul, ← add_smul]
          have hbez_rat : (a0 : ℚ) * (u : ℚ) + (b0 : ℚ) * (p : ℚ) = 1 := by exact_mod_cast hbez
          rw [hbez_rat, one_smul]
        rwa [heq] at hcomb
      exact hρ_not_mem hρ_in
    have hr_bound : ∀ i : Fin 4, |r i| ≤ (p : ℤ) / 2 := by
      refine Fin.cases (hcmod_bound ((u : ℤ) * d 0)) fun j ↦ ?_
      have h1 : |(r j.succ : ℝ)| ≤ (p : ℝ) / 2 := by
        have := hr_succ_lt j; simp only [r, Fin.cons_succ] at this ⊢; linarith
      have h2 : ((|r j.succ| : ℤ) : ℝ) ≤ (p : ℝ) / 2 := by simpa [Int.cast_abs] using h1
      have h3 : 2 * |r j.succ| ≤ (p : ℤ) := by
        exact_mod_cast (by linarith : (2 : ℝ) * (|r j.succ| : ℤ) ≤ p)
      omega
    have hr_ne : r ≠ 0 :=
      (div_prime_basisLinComb_not_mem_iff basisOrderDisc13 hp hr_bound).mp hρ'_not_mem
    have hγ_ne : γ ≠ 0 := by
      intro h0
      apply hr_ne
      have hlin0 : ∑ i : Fin 4, (r i : ℚ) • vecDisc13 i = 0 := by
        have hc0 := congrArg (fun x : orderDisc13 ↦ (x : AlgDisc13)) h0
        rw [Subalgebra.coe_zero] at hc0
        dsimp only [γ] at hc0
        rw [coe_basisLinComb_orderDisc13] at hc0
        simpa [linComb13, Int.cast_smul_eq_zsmul] using hc0
      have hli := Fintype.linearIndependent_iff.mp linearIndependent_vecDisc13
        (fun i ↦ (r i : ℚ)) hlin0
      ext i; exact Int.cast_injective (hli i)
    have hρ'_ne : ρ' ≠ 0 := by
      intro h0
      rcases smul_eq_zero.mp h0 with hinv | hγ0
      · exact hp_ne_rat (inv_eq_zero.mp hinv)
      · exact hγ_ne (ZeroMemClass.coe_eq_zero.mp hγ0)
    have hρ'_pos : 0 < qNorm ρ' := qNorm_pos_of_ne_zero ha13 hb13 hρ'_ne
    have hρ'_lt : qNorm ρ' < 1 := by
      refine qNorm_div_prime_lt_one_orderDisc13 hp.pos r ?_ (hr_succ_lt 0) (hr_succ_lt 1)
        (hr_succ_lt 2)
      have h1 : (|r 0| : ℝ) ≤ (p : ℝ) / 2 := by
        have h2 : ((2 * |r 0| : ℤ) : ℝ) ≤ ((p : ℤ) : ℝ) := by
          exact_mod_cast (show 2 * |r 0| ≤ (p : ℤ) by have := hr_bound 0; omega)
        push_cast at h2; linarith
      simpa [Int.cast_abs] using h1
    have hρ'_dh : ρ' ∈ dedekindHasseSet orderDisc13 := by
      refine mem_dedekindHasseSet_iff.mpr ⟨hρ'_not_mem, 1, 0, ?_⟩
      rw [mem_unitNormBall_iff]
      simp only [Subalgebra.coe_one, Subalgebra.coe_zero, one_mul, sub_zero]
      exact ⟨hρ'_pos, hρ'_lt⟩
    have huρ_dh : ((u : orderDisc13) : AlgDisc13) * ρ ∈ dedekindHasseSet orderDisc13 :=
      (mem_dedekindHasseSet_iff_of_sub_mem (by
        intro hmem
        have h1 := orderDisc13.sub_mem hmem hsub_mem
        rw [sub_sub_cancel] at h1
        exact hρ'_not_mem h1) hsub_mem).mpr hρ'_dh
    exact mem_dedekindHasseSet_of_mul_mem hρ_not_mem (u : orderDisc13) huρ_dh

end TightenedPrimeBound

section HadamardRatio

/-- Canonical Euclidean embedding $\phi : \mathbb{A} \to \mathbb{R}^4$ sending
$t + x i + y j + z k \mapsto (t, x\sqrt{7}, y\sqrt{13}, z\sqrt{91})$. -/
noncomputable def embedEuclid13 (x : AlgDisc13) : EuclideanSpace ℝ (Fin 4) :=
  !₂[(x.re : ℝ), (x.imI : ℝ) * Real.sqrt 7, (x.imJ : ℝ) * Real.sqrt 13,
    (x.imK : ℝ) * Real.sqrt 91]

@[simp, grind =]
theorem embedEuclid13_zero : embedEuclid13 (0 : AlgDisc13) = 0 := by
  ext i; fin_cases i <;> simp [embedEuclid13]

/-- Additivity of the Euclidean embedding `embedEuclid13`. -/
theorem embedEuclid13_add (x y : AlgDisc13) :
    embedEuclid13 (x + y) = embedEuclid13 x + embedEuclid13 y := by
  ext i; fin_cases i <;> simp [embedEuclid13] <;> ring

/-- Rational scalar homogeneity of `embedEuclid13`. -/
theorem embedEuclid13_smul (q : ℚ) (x : AlgDisc13) :
    embedEuclid13 (q • x) = (q : ℝ) • embedEuclid13 x := by
  ext i; fin_cases i <;> simp [embedEuclid13] <;> ring

/-- Integer scalar homogeneity of `embedEuclid13`. -/
theorem embedEuclid13_zsmul (k : ℤ) (x : AlgDisc13) :
    embedEuclid13 (k • x) = k • embedEuclid13 x := by
  ext i; fin_cases i <;> simp [embedEuclid13] <;> ring

/-- Squared Euclidean norm under `embedEuclid13` equals the quaternion reduced norm. -/
theorem norm_sq_embedEuclid13 (x : AlgDisc13) :
    ‖embedEuclid13 x‖ ^ 2 = (qNorm x : ℝ) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_four, qNorm_apply]
  simp only [embedEuclid13, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Real.norm_eq_abs, sq_abs]
  push_cast
  have h7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
  have h13 : Real.sqrt 13 * Real.sqrt 13 = 13 := Real.mul_self_sqrt (by norm_num)
  have h91 : Real.sqrt 91 * Real.sqrt 91 = 91 := Real.mul_self_sqrt (by norm_num)
  calc (x.re : ℝ) ^ 2 + ((x.imI : ℝ) * Real.sqrt 7) ^ 2 +
        ((x.imJ : ℝ) * Real.sqrt 13) ^ 2 + ((x.imK : ℝ) * Real.sqrt 91) ^ 2
      = (x.re : ℝ) ^ 2 + (x.imI : ℝ) ^ 2 * (Real.sqrt 7 * Real.sqrt 7) +
          (x.imJ : ℝ) ^ 2 * (Real.sqrt 13 * Real.sqrt 13) +
          (x.imK : ℝ) ^ 2 * (Real.sqrt 91 * Real.sqrt 91) := by ring
    _ = _ := by rw [h7, h13, h91]; ring

/-- Basis matrix of `embedEuclid13 ∘ basisOrderDisc13` in $\mathbb{R}^4$. -/
noncomputable def basisMat13 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ embedEuclid13 (basisOrderDisc13 j : AlgDisc13) i

@[simp, grind =]
theorem basisMat13_apply (i j : Fin 4) :
    basisMat13 i j = embedEuclid13 (basisOrderDisc13 j : AlgDisc13) i := rfl

/-- Determinant of the lattice basis matrix `basisMat13` is `-13 / 4`. -/
theorem det_basisMat13 : basisMat13.det = -(13 / 4) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have hs0 : σ 0 = 0 := by decide
  have hs1 : σ 1 = 1 := by decide
  have hs2 : σ 2 = 3 := by decide
  have hs3 : σ 3 = 2 := by decide
  have hperm := Matrix.det_permute σ basisMat13
  rw [Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)] at hperm
  have hupper : (basisMat13.submatrix σ id).BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    · change basisMat13 (σ 1) 0 = 0
      rw [hs1]; simp [basisMat13, embedEuclid13, basisOrderDisc13, vecDisc13, v0_13]
    · change basisMat13 (σ 2) 0 = 0
      rw [hs2]; simp [basisMat13, embedEuclid13, basisOrderDisc13, vecDisc13, v0_13]
    · change basisMat13 (σ 2) 1 = 0
      rw [hs2]; simp [basisMat13, embedEuclid13, basisOrderDisc13, vecDisc13, v1_13]
    · change basisMat13 (σ 3) 0 = 0
      rw [hs3]; simp [basisMat13, embedEuclid13, basisOrderDisc13, vecDisc13, v0_13]
    · change basisMat13 (σ 3) 1 = 0
      rw [hs3]; simp [basisMat13, embedEuclid13, basisOrderDisc13, vecDisc13, v1_13]
    · change basisMat13 (σ 3) 2 = 0
      rw [hs3]; simp [basisMat13, embedEuclid13, basisOrderDisc13, vecDisc13, v2_13]
  have hsub_det : (basisMat13.submatrix σ id).det = 13 / 4 := by
    rw [Matrix.det_of_isUpperTriangular hupper, Fin.prod_univ_four]
    have hval :
        (1 : ℝ) * ((2⁻¹ : ℝ) * Real.sqrt 7) * ((7⁻¹ : ℝ) * Real.sqrt 91) *
          ((2⁻¹ : ℝ) * Real.sqrt 13) = 13 / 4 := by
      have h7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
      have h13 : Real.sqrt 13 * Real.sqrt 13 = 13 := Real.mul_self_sqrt (by norm_num)
      have h91 : Real.sqrt 91 = Real.sqrt 7 * Real.sqrt 13 := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 7)]; norm_num
      rw [h91]
      calc (1 : ℝ) * ((2⁻¹ : ℝ) * Real.sqrt 7) * ((7⁻¹ : ℝ) * (Real.sqrt 7 * Real.sqrt 13)) *
            ((2⁻¹ : ℝ) * Real.sqrt 13)
          = ((Real.sqrt 7 * Real.sqrt 7) * (Real.sqrt 13 * Real.sqrt 13)) / 28 := by ring
        _ = (7 * 13) / 28 := by rw [h7, h13]
        _ = 13 / 4 := by norm_num
    simpa [basisMat13, hs0, hs1, hs2, hs3, embedEuclid13, basisOrderDisc13, vecDisc13,
      v0_13, v1_13, v2_13, v3_13] using hval
  rw [hsub_det] at hperm
  have hneg : (-1 : ℝ) * basisMat13.det = 13 / 4 := by simpa using hperm.symm
  linarith

private theorem norm_basis13_0 :
    ‖embedEuclid13 (basisOrderDisc13 0 : AlgDisc13)‖ = 1 := by
  have h1 : ‖embedEuclid13 (basisOrderDisc13 0 : AlgDisc13)‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_embedEuclid13, qNorm_apply]; simp [basisOrderDisc13, vecDisc13, v0_13]
  nlinarith [norm_nonneg (embedEuclid13 (basisOrderDisc13 0 : AlgDisc13))]
private theorem norm_basis13_1 :
    ‖embedEuclid13 (basisOrderDisc13 1 : AlgDisc13)‖ = Real.sqrt 2 := by
  have h1 : ‖embedEuclid13 (basisOrderDisc13 1 : AlgDisc13)‖ ^ 2 = (Real.sqrt 2) ^ 2 := by
    rw [norm_sq_embedEuclid13, Real.sq_sqrt (by norm_num), qNorm_apply]
    simp [basisOrderDisc13, vecDisc13, v1_13]; norm_num
  nlinarith [norm_nonneg (embedEuclid13 (basisOrderDisc13 1 : AlgDisc13)), Real.sqrt_nonneg 2]
private theorem norm_basis13_2 :
    ‖embedEuclid13 (basisOrderDisc13 2 : AlgDisc13)‖ = Real.sqrt 2 := by
  have h1 : ‖embedEuclid13 (basisOrderDisc13 2 : AlgDisc13)‖ ^ 2 = (Real.sqrt 2) ^ 2 := by
    rw [norm_sq_embedEuclid13, Real.sq_sqrt (by norm_num), qNorm_apply]
    simp [basisOrderDisc13, vecDisc13, v2_13]; norm_num
  nlinarith [norm_nonneg (embedEuclid13 (basisOrderDisc13 2 : AlgDisc13)), Real.sqrt_nonneg 2]
private theorem norm_basis13_3 :
    ‖embedEuclid13 (basisOrderDisc13 3 : AlgDisc13)‖ = 2 := by
  have h1 : ‖embedEuclid13 (basisOrderDisc13 3 : AlgDisc13)‖ ^ 2 = 2 ^ 2 := by
    rw [norm_sq_embedEuclid13, qNorm_apply]; simp [basisOrderDisc13, vecDisc13, v3_13]; norm_num
  nlinarith [norm_nonneg (embedEuclid13 (basisOrderDisc13 3 : AlgDisc13))]

/-- **Hadamard ratio of $\mathcal{H}_{7,13}$** (`OrdersPID_ArXiv.tex`, lines 834–836): the basis
`(v₀, v₁, v₂, v₃)` has Hadamard ratio $(13 / 16)^{1/4}$. -/
theorem hadamardRatio_basisOrderDisc13 :
    hadamardRatio
      (fun j : Fin 4 ↦ embedEuclid13 (basisOrderDisc13 j : AlgDisc13)) =
        ((13 : ℝ) / 16) ^ ((1 : ℝ) / 4) := by
  rw [hadamardRatio_def]
  have hdet_eq :
      (Matrix.of fun i j ↦ embedEuclid13 (basisOrderDisc13 j : AlgDisc13) i).det =
        -(13 / 4) := det_basisMat13
  have hprod :
      ∏ i : Fin 4, ‖embedEuclid13 (basisOrderDisc13 i : AlgDisc13)‖ = 4 := by
    rw [Fin.prod_univ_four, norm_basis13_0, norm_basis13_1, norm_basis13_2, norm_basis13_3,
      one_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [hdet_eq, hprod, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 13 / 4)]
  norm_num

end HadamardRatio

section SmallPrimesCheck

private def intRange13 (lo hi : ℤ) : List ℤ :=
  (List.range (hi - lo).toNat).map fun n : ℕ ↦ lo + (n : ℤ)

private theorem mem_intRange13_iff {lo hi x : ℤ} :
    x ∈ intRange13 lo hi ↔ lo ≤ x ∧ x < hi := by
  simp only [intRange13, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨n, hn, rfl⟩
    have hlt : (n : ℤ) < hi - lo := Int.lt_toNat.mp hn
    omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨(x - lo).toNat, Int.lt_toNat.mpr (by omega), ?_⟩
    rw [Int.toNat_of_nonneg (by omega)]; omega

/-- Integer quadratic norm form on the basis coordinates `(d₀, d₁, d₂, d₃)` of
$\mathcal{H}_{7,13}$. -/
def norm13Int (d0 d1 d2 d3 : ℤ) : ℤ :=
  d0 ^ 2 + d0 * d1 + d0 * d3 + 2 * d1 ^ 2 + d1 * d2 + d1 * d3 +
    2 * d2 ^ 2 + 2 * d2 * d3 + 4 * d3 ^ 2

@[simp, grind =]
theorem norm13Int_def (d0 d1 d2 d3 : ℤ) :
    norm13Int d0 d1 d2 d3 =
      d0 ^ 2 + d0 * d1 + d0 * d3 + 2 * d1 ^ 2 + d1 * d2 + d1 * d3 +
        2 * d2 ^ 2 + 2 * d2 * d3 + 4 * d3 ^ 2 := rfl
private def mul13Tuple (x y : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  let (a, b, c, d) := x
  let (e, f, g, h) := y
  (a * e + (-2 * b - c - d) * f + (-2 * c - 2 * d) * g + (-4 * d) * h,
   b * e + (a + b + d) * f + (2 * d) * g + (-2 * c) * h,
   c * e + (-2 * d) * f + (a + b) * g + (2 * b + c) * h,
   d * e + (c + d) * f + (-b) * g + (a + d) * h)
private def cands13 (x p : ℤ) : List ℤ :=
  let r := x % p
  if p == 2 then
    if r == 0 then [0] else [-1, 1]
  else
    [if r ≤ p / 2 then r else r - p]
private def hasGoodRemainder13 (m : ℤ × ℤ × ℤ × ℤ) (p : ℤ) : Bool :=
  let (m0, m1, m2, m3) := m
  let pp := p * p
  (cands13 m0 p).any fun c0 ↦
    (cands13 m1 p).any fun c1 ↦
      (cands13 m2 p).any fun c2 ↦
        (cands13 m3 p).any fun c3 ↦
          let n := norm13Int c0 c1 c2 c3
          0 < n && n < pp
private def witnessAlphas13 : List (ℤ × ℤ × ℤ × ℤ) :=
  [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),
   (1, 1, 0, 0), (1, -1, 0, 0), (1, 0, 1, 0), (1, 0, -1, 0),
   (0, 1, 1, 0), (0, 1, -1, 0), (1, 1, 1, 0), (1, -1, 1, 0)]
private def checkDelta13 (p : ℤ) (d : ℤ × ℤ × ℤ × ℤ) : Bool :=
  let (d0, d1, d2, d3) := d
  if d == (0, 0, 0, 0) || norm13Int d0 d1 d2 d3 % p != 0 then
    true
  else
    witnessAlphas13.any fun a ↦ hasGoodRemainder13 (mul13Tuple a d) p
private def checkPrime13 (p : ℤ) : Bool :=
  let h := p / 2
  let rPos := intRange13 0 (h + 1)
  let rSym := intRange13 (-h) (h + 1)
  rPos.all fun d0 ↦
    rSym.all fun d1 ↦
      rSym.all fun d2 ↦
        rSym.all fun d3 ↦
          checkDelta13 p (d0, d1, d2, d3)

private theorem checkPrime13_2 : checkPrime13 2 = true := by decide
private theorem checkPrime13_3 : checkPrime13 3 = true := by decide
private theorem checkPrime13_5 : checkPrime13 5 = true := by decide

private theorem cands13_spec {x p c : ℤ} (hp : 0 < p) (hc : c ∈ cands13 x p) :
    ∃ b : ℤ, c = x - p * b := by
  have hp_ne : p ≠ 0 := ne_of_gt hp
  have hmod : x % p = x - p * (x / p) := by linarith [Int.mul_ediv_add_emod x p]
  dsimp only [cands13] at hc
  split_ifs at hc with hp2 hr0 hle
  · simp only [List.mem_singleton] at hc
    have hp_eq : p = 2 := by simpa using hp2
    subst hp_eq
    have hr_eq : x % 2 = 0 := by simpa using hr0
    have hmod2 : x % 2 = x - 2 * (x / 2) := by linarith [Int.mul_ediv_add_emod x 2]
    refine ⟨x / 2, ?_⟩; linarith
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    have hp_eq : p = 2 := by simpa using hp2
    subst hp_eq
    have hmod2 : x % 2 = x - 2 * (x / 2) := by linarith [Int.mul_ediv_add_emod x 2]
    have hr_ne0 : x % 2 ≠ 0 := by simpa using hr0
    have hr_bounds : 0 ≤ x % 2 ∧ x % 2 < 2 :=
      ⟨Int.emod_nonneg x (by norm_num), Int.emod_lt_of_pos x (by norm_num)⟩
    have hr_eq1 : x % 2 = 1 := by omega
    rcases hc with rfl | rfl
    · refine ⟨x / 2 + 1, ?_⟩; linarith
    · refine ⟨x / 2, ?_⟩; linarith
  · simp only [List.mem_singleton] at hc
    refine ⟨x / p, ?_⟩; linarith
  · simp only [List.mem_singleton] at hc
    refine ⟨x / p + 1, ?_⟩; linarith

/-- Componentwise characterization of `x - c • y = z` in `AlgDisc13`. -/
theorem quat_sub_smul_eq_iff (x y : AlgDisc13) (c : ℚ) (z : AlgDisc13) :
    x - c • y = z ↔
      x.re - c * y.re = z.re ∧
      x.imI - c * y.imI = z.imI ∧
      x.imJ - c * y.imJ = z.imJ ∧
      x.imK - c * y.imK = z.imK :=
  ⟨by rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩,
   by rintro ⟨h0, h1, h2, h3⟩; ext <;> assumption⟩

/-- Exhaustive verification of the Dedekind–Hasse condition for `p⁻¹ • δ` in $\mathcal{H}_{7,13}$
for the small primes `p ∈ {2, 3, 5}`. -/
theorem mem_dedekindHasseSet_orderDisc13_of_small_primes
    {p : ℕ} (hp_mem : p ∈ ({2, 3, 5} : Finset ℕ)) (d : Fin 4 → ℤ)
    (hd_ne : d ≠ 0) (hd0 : 0 ≤ d 0) (hd_bound : ∀ i, |d i| ≤ (p : ℤ) / 2)
    (hdvd : (p : ℤ) ∣ intNorm isOrder_orderDisc13 (basisLinComb basisOrderDisc13 d)) :
    ((p : ℚ)⁻¹ • (basisLinComb basisOrderDisc13 d : AlgDisc13)) ∈ dedekindHasseSet orderDisc13 := by
  have hp : Nat.Prime p := by fin_cases hp_mem <;> decide
  have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
  have hnot_mem :
      ((p : ℚ)⁻¹ • (basisLinComb basisOrderDisc13 d : AlgDisc13)) ∉ orderDisc13 :=
    (div_prime_basisLinComb_not_mem_iff basisOrderDisc13 hp hd_bound).mpr hd_ne
  have hchk_prime : checkPrime13 (p : ℤ) = true := by
    fin_cases hp_mem
    · exact checkPrime13_2
    · exact checkPrime13_3
    · exact checkPrime13_5
  have hmem_ico0 : d 0 ∈ intRange13 0 ((p : ℤ) / 2 + 1) := by
    rw [mem_intRange13_iff]; have := abs_le.mp (hd_bound 0); omega
  have hmem_ico1 : d 1 ∈ intRange13 (-((p : ℤ) / 2)) ((p : ℤ) / 2 + 1) := by
    rw [mem_intRange13_iff]; have := abs_le.mp (hd_bound 1); omega
  have hmem_ico2 : d 2 ∈ intRange13 (-((p : ℤ) / 2)) ((p : ℤ) / 2 + 1) := by
    rw [mem_intRange13_iff]; have := abs_le.mp (hd_bound 2); omega
  have hmem_ico3 : d 3 ∈ intRange13 (-((p : ℤ) / 2)) ((p : ℤ) / 2 + 1) := by
    rw [mem_intRange13_iff]; have := abs_le.mp (hd_bound 3); omega
  have hchk_delta : checkDelta13 (p : ℤ) (d 0, d 1, d 2, d 3) = true := by
    dsimp only [checkPrime13] at hchk_prime
    have h1 := List.all_eq_true.mp hchk_prime (d 0) hmem_ico0
    have h2 := List.all_eq_true.mp h1 (d 1) hmem_ico1
    have h3 := List.all_eq_true.mp h2 (d 2) hmem_ico2
    exact List.all_eq_true.mp h3 (d 3) hmem_ico3
  have hd_tuple_ne : ((d 0, d 1, d 2, d 3) == (0, 0, 0, 0)) = false := by
    rw [beq_eq_false_iff_ne]
    intro h0; apply hd_ne; ext i; fin_cases i <;> simp_all
  have hd_norm_mod : (norm13Int (d 0) (d 1) (d 2) (d 3) % (p : ℤ) != 0) = false := by
    rw [bne_eq_false_iff_eq]
    apply Int.emod_eq_zero_of_dvd
    rw [intNorm_basisLinComb_orderDisc13] at hdvd; exact hdvd
  dsimp only [checkDelta13] at hchk_delta
  simp only [hd_tuple_ne, hd_norm_mod, Bool.false_or, Bool.false_eq_true, ite_false] at hchk_delta
  obtain ⟨aTuple, _, ha_good⟩ := List.any_eq_true.mp hchk_delta
  rcases aTuple with ⟨a0, a1, a2, a3⟩
  dsimp only [hasGoodRemainder13, mul13Tuple] at ha_good
  obtain ⟨c0, hc0, ha_good1⟩ := List.any_eq_true.mp ha_good
  obtain ⟨c1, hc1, ha_good2⟩ := List.any_eq_true.mp ha_good1
  obtain ⟨c2, hc2, ha_good3⟩ := List.any_eq_true.mp ha_good2
  obtain ⟨c3, hc3, ha_good4⟩ := List.any_eq_true.mp ha_good3
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ha_good4
  obtain ⟨b0, hb0⟩ := cands13_spec hp_pos hc0
  obtain ⟨b1, hb1⟩ := cands13_spec hp_pos hc1
  obtain ⟨b2, hb2⟩ := cands13_spec hp_pos hc2
  obtain ⟨b3, hb3⟩ := cands13_spec hp_pos hc3
  let aVec : Fin 4 → ℤ := ![a0, a1, a2, a3]
  let bVec : Fin 4 → ℤ := ![b0, b1, b2, b3]
  let cVec : Fin 4 → ℤ := ![c0, c1, c2, c3]
  let α : orderDisc13 := basisLinComb basisOrderDisc13 aVec
  let β : orderDisc13 := basisLinComb basisOrderDisc13 bVec
  let γ : orderDisc13 := basisLinComb basisOrderDisc13 cVec
  have hγ_eq : α * basisLinComb basisOrderDisc13 d - (p : ℤ) • β = γ := by
    apply Subtype.ext
    dsimp only [α, β, γ]
    rw [Subalgebra.coe_sub, Subalgebra.coe_mul, zsmul_eq_mul, Subalgebra.coe_mul,
      coe_basisLinComb_orderDisc13, coe_basisLinComb_orderDisc13, coe_basisLinComb_orderDisc13,
      coe_basisLinComb_orderDisc13, coe_intCast_order, ← QuaternionAlgebra.coe_intCast,
      QuaternionAlgebra.coe_mul_eq_smul, linComb13_mul, quat_sub_smul_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [linComb13_apply, quatMatrix13, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        aVec, bVec, cVec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, Int.cast_natCast, hb0, hb1, hb2, hb3] <;>
      push_cast <;>
      ring
  have hγ_ne : γ ≠ 0 := by
    intro h0
    have hnorm0 : intNorm isOrder_orderDisc13 γ = 0 := by rw [h0, intNorm_zero]
    rw [intNorm_basisLinComb_orderDisc13] at hnorm0
    have hpos := ha_good4.1
    dsimp only [norm13Int] at hpos
    have hc0' : cVec 0 = c0 := rfl
    have hc1' : cVec 1 = c1 := rfl
    have hc2' : cVec 2 = c2 := rfl
    have hc3' : cVec 3 = c3 := rfl
    rw [hc0', hc1', hc2', hc3'] at hnorm0
    linarith
  have hγ_lt : qNorm (γ : AlgDisc13) < (p : ℚ) ^ 2 := by
    rw [← coe_intNorm isOrder_orderDisc13, intNorm_basisLinComb_orderDisc13]
    have hlt_int : norm13Int c0 c1 c2 c3 < (p : ℤ) * (p : ℤ) := ha_good4.2
    have hlt_rat : (norm13Int c0 c1 c2 c3 : ℚ) < (p : ℚ) ^ 2 := by
      have : (norm13Int c0 c1 c2 c3 : ℚ) < (p : ℚ) * (p : ℚ) := by exact_mod_cast hlt_int
      linarith [sq (p : ℚ)]
    simpa [cVec, norm13Int] using hlt_rat
  exact mem_dedekindHasseSet_of_mul_sub_prime_smul hp hnot_mem hγ_ne hγ_lt hγ_eq

end SmallPrimesCheck

end Papers.arxiv_2506_22651
