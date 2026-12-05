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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2506_22651.FiniteReduction
public import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet

/-!
# Maximal Order of Discriminant 7 in $\left(\frac{-1,-7}{\mathbb{Q}}\right)$

Formalization of Section 5.1 and the $\mathcal{H}_{1,7}$ matrix representation of Section 6 of
Adriana Cardoso and António Machiavelo, *The Dedekind–Hasse Criterion in Quaternion Algebras*
(`arXiv:2506.22651`, lines 701–786 and 860–906):

* `v0_7`, `v1_7`, `v2_7`, `v3_7`, `orderDisc7`, `isOrder_orderDisc7`, and `basisOrderDisc7`:
  construction of the maximal order $\mathcal{H}_{1,7} = \mathbb{Z}[1, i, \frac{1}{2}(1+j),
  \frac{1}{2}(i+k)]$ in $\mathbb{A} = \left(\frac{-1,-7}{\mathbb{Q}}\right)$ and its
  `ℤ`-basis, together with its norm form `intNorm_basisLinComb_orderDisc7`.
* `quatMatrix7` and `basisLinComb_mul_orderDisc7`: explicit $4 \times 4$ integer matrix $B_7$
  for left multiplication in $\mathcal{H}_{1,7}$ (lines 865–871 and 894–895).
* `qNorm_div_prime_lt_one_orderDisc7` and `isPrincipalIdealRing_orderDisc7_of_small_primes`:
  tightened prime reduction $p < 16$ (`p ∈ {2, 3, 5, 7, 11, 13}`) via simultaneous Dirichlet
  approximation at $Q = 4$ on the two half-integer coordinates (lines 734–763).
* `hadamardRatio_basisOrderDisc7`: computation of the Hadamard ratio $(7/8)^{1/4}$ for the
  Euclidean lattice embedding of $\mathcal{H}_{1,7}$ (lines 768–770).
* `isPrincipalIdealRing_orderDisc7`, `isPrincipalIdealRing_mulOpposite_orderDisc7`,
  `isMaximalOrder_orderDisc7`, and `not_isNormEuclidean_orderDisc7`: proof that
  $\mathcal{H}_{1,7}$ is a left and right principal ideal domain and a maximal order, while
  failing to be norm-Euclidean at the deep hole $\frac{1}{2}(v_0 + v_1 + v_2 + v_3)$.
-/

@[expose] public section

open scoped Quaternion

namespace Papers.arxiv_2506_22651

open TauCeti.IntegralOrder

section OrderDisc7

/-- Ambient definite quaternion algebra $\mathbb{A} = \left(\frac{-1,-7}{\mathbb{Q}}\right)$. -/
abbrev AlgDisc7 : Type := ℍ[ℚ, -(1 : ℚ), -(7 : ℚ)]

private theorem ha7 : (0 : ℚ) < (1 : ℚ) := by norm_num

private theorem hb7 : (0 : ℚ) < (7 : ℚ) := by norm_num

/-- First basis element `v₀ = 1` of $\mathcal{H}_{1,7}$. -/
def v0_7 : AlgDisc7 := 1

/-- Second basis element `v₁ = i` of $\mathcal{H}_{1,7}$. -/
def v1_7 : AlgDisc7 := ⟨0, 1, 0, 0⟩

/-- Third basis element `v₂ = (1 + j) / 2` of $\mathcal{H}_{1,7}$. -/
def v2_7 : AlgDisc7 := ⟨1 / 2, 0, 1 / 2, 0⟩

/-- Fourth basis element `v₃ = (i + k) / 2` of $\mathcal{H}_{1,7}$. -/
def v3_7 : AlgDisc7 := ⟨0, 1 / 2, 0, 1 / 2⟩

/-- Indexed family `(v₀, v₁, v₂, v₃)` generating $\mathcal{H}_{1,7}$. -/
def vecDisc7 : Fin 4 → AlgDisc7
  | 0 => v0_7
  | 1 => v1_7
  | 2 => v2_7
  | 3 => v3_7

/-- Right-multiplication matrix $B_7$ representing $\alpha = a v_0 + b v_1 + c v_2 + d v_3$ in
the basis `(v₀, v₁, v₂, v₃)` of $\mathcal{H}_{1,7}$ (`OrdersPID_ArXiv.tex`, line 865). -/
def quatMatrix7 (a b c d : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![a, -b - d, -2 * c, -2 * d],
              ![b, a + c, -2 * d, 2 * c],
              ![c, d, a + c, -b],
              ![d, -c, b + d, a]]

/-- Integer linear combination `∑ i, d i • vecDisc7 i` in $\mathbb{A}$. -/
def linComb7 (d : Fin 4 → ℤ) : AlgDisc7 :=
  ∑ i : Fin 4, (d i : ℤ) • vecDisc7 i

theorem linComb7_apply (d : Fin 4 → ℤ) :
    linComb7 d =
      ⟨(d 0 : ℚ) + (d 2 : ℚ) / 2, (d 1 : ℚ) + (d 3 : ℚ) / 2,
        (d 2 : ℚ) / 2, (d 3 : ℚ) / 2⟩ := by
  ext <;> simp [linComb7, Fin.sum_univ_four, vecDisc7, v0_7, v1_7, v2_7, v3_7] <;> ring

theorem linComb7_mul (a d : Fin 4 → ℤ) :
    linComb7 a * linComb7 d =
      linComb7 ((quatMatrix7 (a 0) (a 1) (a 2) (a 3)).mulVec d) := by
  ext <;>
    simp [linComb7_apply, quatMatrix7, dotProduct, Fin.sum_univ_four] <;>
    ring

theorem linearIndependent_vecDisc7 : LinearIndependent ℚ vecDisc7 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hre := congrArg QuaternionAlgebra.re hc
  have himI := congrArg QuaternionAlgebra.imI hc
  have himJ := congrArg QuaternionAlgebra.imJ hc
  have himK := congrArg QuaternionAlgebra.imK hc
  simp [Fin.sum_univ_four, vecDisc7, v0_7, v1_7, v2_7, v3_7] at hre himI himJ himK
  intro i
  fin_cases i <;> simp <;> linarith

private theorem span_vecDisc7_eq_top :
    Submodule.span ℚ (Set.range vecDisc7) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx :
      x = (x.re - x.imJ) • vecDisc7 0 + (x.imI - x.imK) • vecDisc7 1 +
            (2 * x.imJ) • vecDisc7 2 + (2 * x.imK) • vecDisc7 3 := by
    ext <;> simp [vecDisc7, v0_7, v1_7, v2_7, v3_7] <;> ring
  rw [hx]
  exact Submodule.add_mem _
    (Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩))

/-- The maximal order $\mathcal{H}_{1,7} = \mathbb{Z}[1, i, \frac{1}{2}(1+j), \frac{1}{2}(i+k)]$
in $\mathbb{A} = \left(\frac{-1,-7}{\mathbb{Q}}\right)$. -/
def orderDisc7 : Subalgebra ℤ AlgDisc7 where
  carrier := Set.range linComb7
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨d, rfl⟩
    exact ⟨(quatMatrix7 (a 0) (a 1) (a 2) (a 3)).mulVec d, (linComb7_mul a d).symm⟩
  one_mem' := ⟨![1, 0, 0, 0], by
    ext <;> simp [linComb7_apply]⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨d, rfl⟩
    refine ⟨a + d, ?_⟩
    simp only [linComb7, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  zero_mem' := ⟨0, by simp [linComb7]⟩
  algebraMap_mem' z := ⟨![z, 0, 0, 0], by
    ext <;> simp [linComb7_apply]⟩

theorem vecDisc7_mem_orderDisc7 (i : Fin 4) : vecDisc7 i ∈ orderDisc7 := by
  refine ⟨Pi.single i 1, ?_⟩
  dsimp only [linComb7]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Canonical `ℤ`-basis `(v₀, v₁, v₂, v₃)` of `orderDisc7`. -/
noncomputable def basisOrderDisc7 : Module.Basis (Fin 4) ℤ orderDisc7 := by
  refine Module.Basis.mk (v := fun i : Fin 4 ↦ ⟨vecDisc7 i, vecDisc7_mem_orderDisc7 i⟩) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcQ : ∑ i : Fin 4, (c i : ℚ) • vecDisc7 i = 0 := by
      have h1 := congrArg (fun x : orderDisc7 ↦ (x : AlgDisc7)) hc
      simpa [Int.cast_smul_eq_zsmul] using h1
    have hli := Fintype.linearIndependent_iff.mp linearIndependent_vecDisc7
      (fun i ↦ (c i : ℚ)) hcQ
    intro i
    exact Int.cast_injective (hli i)
  · intro x _
    obtain ⟨d, hd⟩ := x.2
    have hx : x = ∑ i : Fin 4, d i • (⟨vecDisc7 i, vecDisc7_mem_orderDisc7 i⟩ : orderDisc7) := by
      apply Subtype.ext
      simpa [linComb7] using hd.symm
    rw [hx]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The first basis element `basisOrderDisc7 0` equals `1`. -/
@[simp, grind =]
theorem basisOrderDisc7_zero : basisOrderDisc7 0 = 1 := by
  apply Subtype.ext
  simp [basisOrderDisc7, vecDisc7, v0_7]

theorem coe_basisLinComb_orderDisc7 (d : Fin 4 → ℤ) :
    (basisLinComb basisOrderDisc7 d : AlgDisc7) = linComb7 d := by
  simp [basisLinComb_apply, basisOrderDisc7, linComb7]

/-- `orderDisc7` is a `ℤ`-order in $\mathbb{A} = \left(\frac{-1,-7}{\mathbb{Q}}\right)$. -/
theorem isOrder_orderDisc7 : IsOrder ℚ orderDisc7 := by
  rw [isOrder_iff]
  refine ⟨Module.Finite.of_basis basisOrderDisc7, ?_⟩
  rw [eq_top_iff, ← span_vecDisc7_eq_top]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span (vecDisc7_mem_orderDisc7 i)

/-- Rational square decomposition of the reduced norm on `orderDisc7` (`OrdersPID_ArXiv.tex`,
lines 718–720). -/
theorem ratCast_intNorm_basisLinComb_orderDisc7 (d : Fin 4 → ℤ) :
    (intNorm isOrder_orderDisc7 (basisLinComb basisOrderDisc7 d) : ℚ) =
      ((d 0 : ℚ) + (d 2 : ℚ) / 2) ^ 2 + ((d 1 : ℚ) + (d 3 : ℚ) / 2) ^ 2 +
        7 * ((d 2 : ℚ) / 2) ^ 2 + 7 * ((d 3 : ℚ) / 2) ^ 2 := by
  rw [coe_intNorm, coe_basisLinComb_orderDisc7, linComb7_apply, qNorm_apply]
  ring

/-- Explicit integer quadratic form for the reduced norm on `orderDisc7`:
`N(d₀ v₀ + d₁ v₁ + d₂ v₂ + d₃ v₃) = d₀² + d₀ d₂ + 2 d₂² + d₁² + d₁ d₃ + 2 d₃²`. -/
theorem intNorm_basisLinComb_orderDisc7 (d : Fin 4 → ℤ) :
    intNorm isOrder_orderDisc7 (basisLinComb basisOrderDisc7 d) =
      d 0 ^ 2 + d 0 * d 2 + 2 * d 2 ^ 2 + d 1 ^ 2 + d 1 * d 3 + 2 * d 3 ^ 2 := by
  apply Int.cast_injective (α := ℚ)
  rw [ratCast_intNorm_basisLinComb_orderDisc7]
  push_cast
  ring

/-- Left multiplication in `orderDisc7` corresponds to matrix-vector multiplication by
`quatMatrix7` (`B_7`, `OrdersPID_ArXiv.tex`, line 865). -/
theorem basisLinComb_mul_orderDisc7 (a d : Fin 4 → ℤ) :
    basisLinComb basisOrderDisc7 a * basisLinComb basisOrderDisc7 d =
      basisLinComb basisOrderDisc7 ((quatMatrix7 (a 0) (a 1) (a 2) (a 3)).mulVec d) := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, coe_basisLinComb_orderDisc7, coe_basisLinComb_orderDisc7,
    coe_basisLinComb_orderDisc7, linComb7_mul]

end OrderDisc7

section TightenedPrimeBound

/-- Tightened norm bound (`OrdersPID_ArXiv.tex`, lines 743–755): if `|d₀| ≤ p/2`, `|d₁| ≤ p/2`,
`|d₂| < p/4`, and `|d₃| < p/4` with `0 < p`, then `qNorm (δ / p) < 1`. -/
theorem qNorm_div_prime_lt_one_orderDisc7 {p : ℕ} (hp : 0 < p) (d : Fin 4 → ℤ)
    (hd0 : |(d 0 : ℝ)| ≤ (p : ℝ) / 2) (hd1 : |(d 1 : ℝ)| ≤ (p : ℝ) / 2)
    (hd2 : |(d 2 : ℝ)| < (p : ℝ) / 4) (hd3 : |(d 3 : ℝ)| < (p : ℝ) / 4) :
    qNorm ((p : ℚ)⁻¹ • (basisLinComb basisOrderDisc7 d : AlgDisc7)) < 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hp_ne_rat : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hnorm_rat :
      qNorm ((p : ℚ)⁻¹ • (basisLinComb basisOrderDisc7 d : AlgDisc7)) =
        ((d 0 : ℚ) / (p : ℚ) + (d 2 : ℚ) / (2 * (p : ℚ))) ^ 2 +
          ((d 1 : ℚ) / (p : ℚ) + (d 3 : ℚ) / (2 * (p : ℚ))) ^ 2 +
          7 * ((d 2 : ℚ) / (2 * (p : ℚ))) ^ 2 +
          7 * ((d 3 : ℚ) / (2 * (p : ℚ))) ^ 2 := by
    rw [qNorm_smul, ← coe_intNorm isOrder_orderDisc7, ratCast_intNorm_basisLinComb_orderDisc7]
    field_simp [hp_ne_rat]
  suffices hreal :
      ((qNorm ((p : ℚ)⁻¹ • (basisLinComb basisOrderDisc7 d : AlgDisc7)) : ℚ) : ℝ) < 1 by
    exact_mod_cast hreal
  rw [hnorm_rat]
  push_cast
  set x0 : ℝ := (d 0 : ℝ) / (p : ℝ)
  set x1 : ℝ := (d 1 : ℝ) / (p : ℝ)
  set x2 : ℝ := (d 2 : ℝ) / (p : ℝ)
  set x3 : ℝ := (d 3 : ℝ) / (p : ℝ)
  have hx0 : |x0| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hp_pos, div_le_iff₀ hp_pos]
    linarith
  have hx1 : |x1| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hp_pos, div_le_iff₀ hp_pos]
    linarith
  have hx2 : |x2| < 1 / 4 := by
    rw [abs_div, abs_of_pos hp_pos, div_lt_iff₀ hp_pos]
    linarith
  have hx3 : |x3| < 1 / 4 := by
    rw [abs_div, abs_of_pos hp_pos, div_lt_iff₀ hp_pos]
    linarith
  have hx2_half : |x2 / 2| = |x2| / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hx3_half : |x3 / 2| = |x3| / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ha0 : |x0 + x2 / 2| < 5 / 8 := by
    calc |x0 + x2 / 2| ≤ |x0| + |x2 / 2| := abs_add_le _ _
      _ = |x0| + |x2| / 2 := by rw [hx2_half]
      _ < 1 / 2 + (1 / 4) / 2 := by linarith
      _ = 5 / 8 := by norm_num
  have ha1 : |x1 + x3 / 2| < 5 / 8 := by
    calc |x1 + x3 / 2| ≤ |x1| + |x3 / 2| := abs_add_le _ _
      _ = |x1| + |x3| / 2 := by rw [hx3_half]
      _ < 1 / 2 + (1 / 4) / 2 := by linarith
      _ = 5 / 8 := by norm_num
  have hsq_lt : ∀ y b : ℝ, |y| < b → y ^ 2 < b ^ 2 := by
    intro y b hy
    obtain ⟨h1, h2⟩ := abs_lt.mp hy
    nlinarith
  have hsq0 : (x0 + x2 / 2) ^ 2 < 25 / 64 := by
    have h1 := hsq_lt (x0 + x2 / 2) (5 / 8) ha0
    linarith [show ((5 : ℝ) / 8) ^ 2 = 25 / 64 by norm_num]
  have hsq1 : (x1 + x3 / 2) ^ 2 < 25 / 64 := by
    have h1 := hsq_lt (x1 + x3 / 2) (5 / 8) ha1
    linarith [show ((5 : ℝ) / 8) ^ 2 = 25 / 64 by norm_num]
  have hsq2 : (x2 / 2) ^ 2 < 1 / 64 := by
    have h1 := hsq_lt (x2 / 2) (1 / 8) (by linarith)
    linarith [show ((1 : ℝ) / 8) ^ 2 = 1 / 64 by norm_num]
  have hsq3 : (x3 / 2) ^ 2 < 1 / 64 := by
    have h1 := hsq_lt (x3 / 2) (1 / 8) (by linarith)
    linarith [show ((1 : ℝ) / 8) ^ 2 = 1 / 64 by norm_num]
  have hrew :
      (d 0 : ℝ) / (p : ℝ) + (d 2 : ℝ) / (2 * (p : ℝ)) = x0 + x2 / 2 ∧
        (d 1 : ℝ) / (p : ℝ) + (d 3 : ℝ) / (2 * (p : ℝ)) = x1 + x3 / 2 ∧
        (d 2 : ℝ) / (2 * (p : ℝ)) = x2 / 2 ∧
        (d 3 : ℝ) / (2 * (p : ℝ)) = x3 / 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [x0, x1, x2, x3] <;> ring
  rw [hrew.1, hrew.2.1, hrew.2.2.1, hrew.2.2.2]
  linarith

/-- **Prime reduction to $p < 16$ for $\mathcal{H}_{1,7}$** (`OrdersPID_ArXiv.tex`, lines 754–763):
using simultaneous Dirichlet approximation at $Q = 4$ on the two coordinates `(d₂/p, d₃/p)`,
`orderDisc7` is a principal ideal ring provided the Dedekind-Hasse criterion holds for all
reduced deltas at primes `p ∈ {2, 3, 5, 7, 11, 13}`. -/
theorem isPrincipalIdealRing_orderDisc7_of_small_primes
    (hsmall : ∀ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), ∀ d : Fin 4 → ℤ,
      d ≠ 0 → 0 ≤ d 0 → (∀ i, |d i| ≤ (p : ℤ) / 2) →
      ((p : ℤ) ∣ intNorm isOrder_orderDisc7 (basisLinComb basisOrderDisc7 d)) →
      ((p : ℚ)⁻¹ • (basisLinComb basisOrderDisc7 d : AlgDisc7)) ∈ dedekindHasseSet orderDisc7) :
    IsPrincipalIdealRing orderDisc7 := by
  rw [isPrincipalIdealRing_iff_reduction_deltas ha7 hb7 isOrder_orderDisc7 basisOrderDisc7]
  intro p hp d hd_ne hd0 hd_bound hdvd
  by_cases hp16 : p < 16
  · have hp_mem : p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
      interval_cases p
      all_goals first
        | decide
        | exfalso; revert hp; decide
    exact hsmall p hp_mem d hd_ne hd0 hd_bound hdvd
  · have hp_ge17 : 17 ≤ p := by
      have hne16 : p ≠ 16 := fun h ↦ by subst h; revert hp; decide
      omega
    have hp_pos_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hp_pos_int : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
    have hp_ne_int : (p : ℤ) ≠ 0 := ne_of_gt hp_pos_int
    have hp_ne_rat : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    let ρ : AlgDisc7 := (p : ℚ)⁻¹ • (basisLinComb basisOrderDisc7 d : AlgDisc7)
    have hρ_not_mem : ρ ∉ orderDisc7 :=
      (div_prime_basisLinComb_not_mem_iff basisOrderDisc7 hp hd_bound).mpr hd_ne
    -- Apply simultaneous Dirichlet approximation at Q = 4 to (d₂ / p, d₃ / p).
    let α : Fin 2 → ℝ := fun j ↦
      if j = 0 then (d 2 : ℝ) / (p : ℝ) else (d 3 : ℝ) / (p : ℝ)
    obtain ⟨k, u, hu_pos, hu_le, hk_approx⟩ :=
      TauCeti.simultaneous_dirichlet α (Q := (4 : ℝ)) (by norm_num)
    simp only [Fintype.card_fin] at hu_le
    have hu_le_int : u ≤ 16 := by exact_mod_cast (by linarith : (u : ℝ) ≤ 16)
    have hu_lt_p : u < (p : ℤ) := by omega
    have hndvd_4 : ¬ ((4 : ℤ) ∣ (p : ℤ)) := by
      rintro ⟨m, hm⟩
      have hdvd4 : 4 ∣ p := ⟨m.toNat, by omega⟩
      have h4 := hp.eq_one_or_self_of_dvd 4 hdvd4
      omega
    let r2 : ℤ := u * d 2 - (p : ℤ) * k 0
    let r3 : ℤ := u * d 3 - (p : ℤ) * k 1
    have hr2_lt : |(r2 : ℝ)| < (p : ℝ) / 4 := by
      have h1 : |(r2 : ℝ)| ≤ (p : ℝ) / 4 := by
        have hmul : |(r2 : ℝ)| = (p : ℝ) * |k 0 - α 0 * u| := by
          have heq : (r2 : ℝ) = -(p : ℝ) * (k 0 - α 0 * u) := by
            simp only [r2, α, ↓reduceIte]
            push_cast
            field_simp [hp_pos_real.ne']
            ring
          rw [heq, abs_mul, abs_neg, abs_of_pos hp_pos_real]
        rw [hmul]
        have hk0 := hk_approx 0
        nlinarith
      refine lt_of_le_of_ne h1 fun heq ↦ hndvd_4 ?_
      have h4eq : 4 * |r2| = (p : ℤ) := by
        have h4r : (4 : ℝ) * |(r2 : ℝ)| = (p : ℝ) := by linarith
        exact_mod_cast h4r
      exact ⟨|r2|, h4eq.symm⟩
    have hr3_lt : |(r3 : ℝ)| < (p : ℝ) / 4 := by
      have h1 : |(r3 : ℝ)| ≤ (p : ℝ) / 4 := by
        have hmul : |(r3 : ℝ)| = (p : ℝ) * |k 1 - α 1 * u| := by
          have heq : (r3 : ℝ) = -(p : ℝ) * (k 1 - α 1 * u) := by
            simp only [r3, α, one_ne_zero, ↓reduceIte]
            push_cast
            field_simp [hp_pos_real.ne']
            ring
          rw [heq, abs_mul, abs_neg, abs_of_pos hp_pos_real]
        rw [hmul]
        have hk1 := hk_approx 1
        nlinarith
      refine lt_of_le_of_ne h1 fun heq ↦ hndvd_4 ?_
      have h4eq : 4 * |r3| = (p : ℤ) := by
        have h4r : (4 : ℝ) * |(r3 : ℝ)| = (p : ℝ) := by linarith
        exact_mod_cast h4r
      exact ⟨|r3|, h4eq.symm⟩
    -- Center u * d₀ and u * d₁ modulo p into [-(p/2), p/2].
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
      intro z
      simp only [cquot, cmod]
      split_ifs <;> linarith [Int.mul_ediv_add_emod z (p : ℤ)]
    let r : Fin 4 → ℤ := ![cmod (u * d 0), cmod (u * d 1), r2, r3]
    let qv : Fin 4 → ℤ := ![cquot (u * d 0), cquot (u * d 1), k 0, k 1]
    have hud_eq : ∀ i : Fin 4, u * d i = (p : ℤ) * qv i + r i := by
      intro i
      fin_cases i
      · exact hcmod_decomp (u * d 0)
      · exact hcmod_decomp (u * d 1)
      · simp [qv, r, r2]
      · simp [qv, r, r3]
    let γ : orderDisc7 := basisLinComb basisOrderDisc7 r
    let w : orderDisc7 := basisLinComb basisOrderDisc7 qv
    let ρ' : AlgDisc7 := (p : ℚ)⁻¹ • (γ : AlgDisc7)
    have hsub_mem : ((u : orderDisc7) : AlgDisc7) * ρ - ρ' ∈ orderDisc7 := by
      have heq : ((u : orderDisc7) : AlgDisc7) * ρ - ρ' = (w : AlgDisc7) := by
        have hlin : (u : ℚ) • linComb7 d = (p : ℚ) • linComb7 qv + linComb7 r := by
          have hq0 : (u : ℚ) * (d 0 : ℚ) = (p : ℚ) * (qv 0 : ℚ) + (r 0 : ℚ) := by
            exact_mod_cast hud_eq 0
          have hq1 : (u : ℚ) * (d 1 : ℚ) = (p : ℚ) * (qv 1 : ℚ) + (r 1 : ℚ) := by
            exact_mod_cast hud_eq 1
          have hq2 : (u : ℚ) * (d 2 : ℚ) = (p : ℚ) * (qv 2 : ℚ) + (r 2 : ℚ) := by
            exact_mod_cast hud_eq 2
          have hq3 : (u : ℚ) * (d 3 : ℚ) = (p : ℚ) * (qv 3 : ℚ) + (r 3 : ℚ) := by
            exact_mod_cast hud_eq 3
          ext
          · simp only [linComb7_apply]
            change (u : ℚ) * ((d 0 : ℚ) + (d 2 : ℚ) / 2) =
              (p : ℚ) * ((qv 0 : ℚ) + (qv 2 : ℚ) / 2) + ((r 0 : ℚ) + (r 2 : ℚ) / 2)
            linarith
          · simp only [linComb7_apply]
            change (u : ℚ) * ((d 1 : ℚ) + (d 3 : ℚ) / 2) =
              (p : ℚ) * ((qv 1 : ℚ) + (qv 3 : ℚ) / 2) + ((r 1 : ℚ) + (r 3 : ℚ) / 2)
            linarith
          · simp only [linComb7_apply]
            change (u : ℚ) * ((d 2 : ℚ) / 2) =
              (p : ℚ) * ((qv 2 : ℚ) / 2) + (r 2 : ℚ) / 2
            linarith
          · simp only [linComb7_apply]
            change (u : ℚ) * ((d 3 : ℚ) / 2) =
              (p : ℚ) * ((qv 3 : ℚ) / 2) + (r 3 : ℚ) / 2
            linarith
        have hu_coe : ((u : orderDisc7) : AlgDisc7) = ((u : ℚ) : AlgDisc7) := by
          rw [coe_intCast_order]
          push_cast
          rfl
        calc ((u : orderDisc7) : AlgDisc7) * ρ - ρ'
            = (p : ℚ)⁻¹ • ((u : ℚ) • linComb7 d) - (p : ℚ)⁻¹ • linComb7 r := by
                simp only [ρ, ρ', γ, hu_coe, QuaternionAlgebra.coe_mul_eq_smul,
                  coe_basisLinComb_orderDisc7, smul_smul, mul_comm (u : ℚ) (p : ℚ)⁻¹]
          _ = (p : ℚ)⁻¹ • ((p : ℚ) • linComb7 qv + linComb7 r) - (p : ℚ)⁻¹ • linComb7 r := by
                rw [hlin]
          _ = ((p : ℚ)⁻¹ * (p : ℚ)) • linComb7 qv := by
                rw [smul_add, smul_smul, add_sub_cancel_right]
          _ = (w : AlgDisc7) := by
                rw [inv_mul_cancel₀ hp_ne_rat, one_smul, coe_basisLinComb_orderDisc7]
      rw [heq]
      exact w.2
    have hρ'_not_mem : ρ' ∉ orderDisc7 := by
      intro hmem'
      have huρ_mem : ((u : orderDisc7) : AlgDisc7) * ρ ∈ orderDisc7 := by
        have h1 := orderDisc7.add_mem hsub_mem hmem'
        rwa [sub_add_cancel] at h1
      have hpρ_mem : ((p : orderDisc7) : AlgDisc7) * ρ ∈ orderDisc7 := by
        have hp_coe : ((p : orderDisc7) : AlgDisc7) = ((p : ℚ) : AlgDisc7) := by
          rw [← Int.cast_natCast, coe_intCast_order]
          norm_cast
        have heq : ((p : orderDisc7) : AlgDisc7) * ρ =
            (basisLinComb basisOrderDisc7 d : AlgDisc7) := by
          simp only [ρ, hp_coe, QuaternionAlgebra.coe_mul_eq_smul, smul_smul,
            mul_inv_cancel₀ hp_ne_rat, one_smul]
        rw [heq]
        exact (basisLinComb basisOrderDisc7 d).2
      have hcop : Nat.Coprime u.natAbs p := by
        refine (hp.coprime_iff_not_dvd.mpr ?_).symm
        intro hdvd_u
        have hle := Nat.le_of_dvd (by omega) hdvd_u
        omega
      let a0 : ℤ := Nat.gcdA u.natAbs p
      let b0 : ℤ := Nat.gcdB u.natAbs p
      have hbez : a0 * u + b0 * (p : ℤ) = 1 := by
        have hg := Nat.gcd_eq_gcd_ab u.natAbs p
        rw [hcop, Nat.cast_one] at hg
        have hu_abs : (u.natAbs : ℤ) = u := Int.natAbs_of_nonneg hu_pos.le
        rw [hu_abs] at hg
        dsimp only [a0, b0]
        linarith
      have hρ_in : ρ ∈ orderDisc7 := by
        have hcomb := orderDisc7.add_mem
          (orderDisc7.mul_mem (orderDisc7.algebraMap_mem a0) huρ_mem)
          (orderDisc7.mul_mem (orderDisc7.algebraMap_mem b0) hpρ_mem)
        have heq :
            ((algebraMap ℤ AlgDisc7 a0) * (((u : orderDisc7) : AlgDisc7) * ρ) +
              (algebraMap ℤ AlgDisc7 b0) * (((p : orderDisc7) : AlgDisc7) * ρ)) = ρ := by
          have ha_coe : algebraMap ℤ AlgDisc7 a0 = ((a0 : ℚ) : AlgDisc7) := by
            rw [IsScalarTower.algebraMap_apply ℤ ℚ AlgDisc7, eq_intCast]
            push_cast
            rfl
          have hb_coe : algebraMap ℤ AlgDisc7 b0 = ((b0 : ℚ) : AlgDisc7) := by
            rw [IsScalarTower.algebraMap_apply ℤ ℚ AlgDisc7, eq_intCast]
            push_cast
            rfl
          have hu_coe : ((u : orderDisc7) : AlgDisc7) = ((u : ℚ) : AlgDisc7) := by
            rw [coe_intCast_order]
            push_cast
            rfl
          have hp_coe : ((p : orderDisc7) : AlgDisc7) = ((p : ℚ) : AlgDisc7) := by
            rw [← Int.cast_natCast, coe_intCast_order]
            norm_cast
          rw [ha_coe, hb_coe, hu_coe, hp_coe]
          simp only [QuaternionAlgebra.coe_mul_eq_smul, smul_smul, ← add_smul]
          have hbez_rat : (a0 : ℚ) * (u : ℚ) + (b0 : ℚ) * (p : ℚ) = 1 := by exact_mod_cast hbez
          rw [hbez_rat, one_smul]
        rwa [heq] at hcomb
      exact hρ_not_mem hρ_in
    have hr_bound : ∀ i : Fin 4, |r i| ≤ (p : ℤ) / 2 := by
      intro i
      fin_cases i
      · exact hcmod_bound (u * d 0)
      · exact hcmod_bound (u * d 1)
      · change |r 2| ≤ (p : ℤ) / 2
        have hr2_eq : r 2 = r2 := rfl
        have h1 : |(r 2 : ℝ)| ≤ (p : ℝ) / 2 := by
          rw [hr2_eq]
          linarith
        have h2 : ((|r 2| : ℤ) : ℝ) ≤ (p : ℝ) / 2 := by simpa [Int.cast_abs] using h1
        have h3 : 2 * |r 2| ≤ (p : ℤ) := by
          exact_mod_cast (by linarith : (2 : ℝ) * (|r 2| : ℤ) ≤ p)
        omega
      · change |r 3| ≤ (p : ℤ) / 2
        have hr3_eq : r 3 = r3 := rfl
        have h1 : |(r 3 : ℝ)| ≤ (p : ℝ) / 2 := by
          rw [hr3_eq]
          linarith
        have h2 : ((|r 3| : ℤ) : ℝ) ≤ (p : ℝ) / 2 := by simpa [Int.cast_abs] using h1
        have h3 : 2 * |r 3| ≤ (p : ℤ) := by
          exact_mod_cast (by linarith : (2 : ℝ) * (|r 3| : ℤ) ≤ p)
        omega
    have hr_ne : r ≠ 0 :=
      (div_prime_basisLinComb_not_mem_iff basisOrderDisc7 hp hr_bound).mp hρ'_not_mem
    have hγ_ne : γ ≠ 0 := by
      intro h0
      apply hr_ne
      have hlin0 : ∑ i : Fin 4, (r i : ℚ) • vecDisc7 i = 0 := by
        have hc0 := congrArg (fun x : orderDisc7 ↦ (x : AlgDisc7)) h0
        rw [Subalgebra.coe_zero] at hc0
        dsimp only [γ] at hc0
        rw [coe_basisLinComb_orderDisc7] at hc0
        simpa [linComb7, Int.cast_smul_eq_zsmul] using hc0
      have hli := Fintype.linearIndependent_iff.mp linearIndependent_vecDisc7
        (fun i ↦ (r i : ℚ)) hlin0
      ext i
      exact Int.cast_injective (hli i)
    have hρ'_ne : ρ' ≠ 0 := by
      intro h0
      rcases smul_eq_zero.mp h0 with hinv | hγ0
      · exact hp_ne_rat (inv_eq_zero.mp hinv)
      · exact hγ_ne (ZeroMemClass.coe_eq_zero.mp hγ0)
    have hρ'_pos : 0 < qNorm ρ' := qNorm_pos_of_ne_zero ha7 hb7 hρ'_ne
    have hρ'_lt : qNorm ρ' < 1 := by
      refine qNorm_div_prime_lt_one_orderDisc7 hp.pos r ?_ ?_ ?_ ?_
      · have h1 : (|r 0| : ℝ) ≤ (p : ℝ) / 2 := by
          have h2 : ((2 * |r 0| : ℤ) : ℝ) ≤ ((p : ℤ) : ℝ) := by
            exact_mod_cast (show 2 * |r 0| ≤ (p : ℤ) by have := hr_bound 0; omega)
          push_cast at h2
          linarith
        simpa [Int.cast_abs] using h1
      · have h1 : (|r 1| : ℝ) ≤ (p : ℝ) / 2 := by
          have h2 : ((2 * |r 1| : ℤ) : ℝ) ≤ ((p : ℤ) : ℝ) := by
            exact_mod_cast (show 2 * |r 1| ≤ (p : ℤ) by have := hr_bound 1; omega)
          push_cast at h2
          linarith
        simpa [Int.cast_abs] using h1
      · simpa [r] using hr2_lt
      · simpa [r] using hr3_lt
    have hρ'_dh : ρ' ∈ dedekindHasseSet orderDisc7 := by
      refine mem_dedekindHasseSet_iff.mpr ⟨hρ'_not_mem, 1, 0, ?_⟩
      rw [mem_unitNormBall_iff]
      simp only [Subalgebra.coe_one, Subalgebra.coe_zero, one_mul, sub_zero]
      exact ⟨hρ'_pos, hρ'_lt⟩
    have huρ_dh : ((u : orderDisc7) : AlgDisc7) * ρ ∈ dedekindHasseSet orderDisc7 :=
      (mem_dedekindHasseSet_iff_of_sub_mem (by
        intro hmem
        have h1 := orderDisc7.sub_mem hmem hsub_mem
        rw [sub_sub_cancel] at h1
        exact hρ'_not_mem h1) hsub_mem).mpr hρ'_dh
    exact mem_dedekindHasseSet_of_mul_mem hρ_not_mem (u : orderDisc7) huρ_dh

end TightenedPrimeBound

section HadamardRatio

/-- Canonical Euclidean embedding $\phi : \mathbb{A} \to \mathbb{R}^4$ sending
$t + x i + y j + z k \mapsto (t, x\sqrt{1}, y\sqrt{7}, z\sqrt{7})$ (`OrdersPID_ArXiv.tex`,
line 658). -/
noncomputable def embedEuclid7 (x : AlgDisc7) : EuclideanSpace ℝ (Fin 4) :=
  !₂[(x.re : ℝ), (x.imI : ℝ) * Real.sqrt 1, (x.imJ : ℝ) * Real.sqrt 7,
    (x.imK : ℝ) * Real.sqrt 7]

private theorem norm_sq_embedEuclid7 (x : AlgDisc7) :
    ‖embedEuclid7 x‖ ^ 2 =
      (x.re : ℝ) ^ 2 + ((x.imI : ℝ) * Real.sqrt 1) ^ 2 +
        ((x.imJ : ℝ) * Real.sqrt 7) ^ 2 + ((x.imK : ℝ) * Real.sqrt 7) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_four]
  simp [embedEuclid7, -Rat.norm_cast_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 7)), sq_abs]
  simp only [mul_pow, sq_abs]

private theorem norm_embedEuclid7_basis0 :
    ‖embedEuclid7 (basisOrderDisc7 0 : AlgDisc7)‖ = 1 := by
  have h1 : ‖embedEuclid7 (basisOrderDisc7 0 : AlgDisc7)‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_embedEuclid7]
    simp [basisOrderDisc7, vecDisc7, v0_7]
  nlinarith [norm_nonneg (embedEuclid7 (basisOrderDisc7 0 : AlgDisc7))]

private theorem norm_embedEuclid7_basis1 :
    ‖embedEuclid7 (basisOrderDisc7 1 : AlgDisc7)‖ = 1 := by
  have h1 : ‖embedEuclid7 (basisOrderDisc7 1 : AlgDisc7)‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_embedEuclid7]
    simp [basisOrderDisc7, vecDisc7, v1_7]
  nlinarith [norm_nonneg (embedEuclid7 (basisOrderDisc7 1 : AlgDisc7))]

private theorem norm_embedEuclid7_basis2 :
    ‖embedEuclid7 (basisOrderDisc7 2 : AlgDisc7)‖ = Real.sqrt 2 := by
  have h1 : ‖embedEuclid7 (basisOrderDisc7 2 : AlgDisc7)‖ ^ 2 = (Real.sqrt 2) ^ 2 := by
    rw [norm_sq_embedEuclid7, Real.sq_sqrt (by norm_num)]
    simp [basisOrderDisc7, vecDisc7, v2_7]
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [norm_nonneg (embedEuclid7 (basisOrderDisc7 2 : AlgDisc7)), Real.sqrt_nonneg 2]

private theorem norm_embedEuclid7_basis3 :
    ‖embedEuclid7 (basisOrderDisc7 3 : AlgDisc7)‖ = Real.sqrt 2 := by
  have h1 : ‖embedEuclid7 (basisOrderDisc7 3 : AlgDisc7)‖ ^ 2 = (Real.sqrt 2) ^ 2 := by
    rw [norm_sq_embedEuclid7, Real.sq_sqrt (by norm_num)]
    simp [basisOrderDisc7, vecDisc7, v3_7]
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [norm_nonneg (embedEuclid7 (basisOrderDisc7 3 : AlgDisc7)), Real.sqrt_nonneg 2]

/-- **Hadamard ratio of $\mathcal{H}_{1,7}$** (`OrdersPID_ArXiv.tex`, lines 768–770): the basis
`(v₀, v₁, v₂, v₃)` has Hadamard ratio $(7 / 8)^{1/4}$. -/
theorem hadamardRatio_basisOrderDisc7 :
    let A : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun i j ↦ embedEuclid7 (basisOrderDisc7 j : AlgDisc7) i
    (|A.det| / ∏ i : Fin 4, ‖embedEuclid7 (basisOrderDisc7 i : AlgDisc7)‖) ^ ((1 : ℝ) / 4) =
      ((7 : ℝ) / 8) ^ ((1 : ℝ) / 4) := by
  intro A
  have hupper : A.BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [A, embedEuclid7, basisOrderDisc7, vecDisc7, v0_7, v1_7, v2_7, v3_7]
  have hdet : A.det = 7 / 4 := by
    rw [Matrix.det_of_isUpperTriangular hupper, Fin.prod_univ_four]
    suffices hval : (2⁻¹ : ℝ) * Real.sqrt 7 * (2⁻¹ * Real.sqrt 7) = 7 / 4 by
      simpa [A, embedEuclid7, basisOrderDisc7, vecDisc7, v0_7, v1_7, v2_7, v3_7] using hval
    have hsq7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
    calc (2⁻¹ : ℝ) * Real.sqrt 7 * (2⁻¹ * Real.sqrt 7)
        = (Real.sqrt 7 * Real.sqrt 7) / 4 := by ring
      _ = 7 / 4 := by rw [hsq7]
  have hprod : ∏ i : Fin 4, ‖embedEuclid7 (basisOrderDisc7 i : AlgDisc7)‖ = 2 := by
    rw [Fin.prod_univ_four, norm_embedEuclid7_basis0, norm_embedEuclid7_basis1,
      norm_embedEuclid7_basis2, norm_embedEuclid7_basis3, one_mul, one_mul,
      Real.mul_self_sqrt (by norm_num)]
  rw [hdet, hprod, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 4)]
  norm_num

end HadamardRatio

section MainTheorems

private def intRange (lo hi : ℤ) : List ℤ :=
  List.ofFn fun i : Fin (hi - lo).toNat ↦ lo + (i.1 : ℤ)

private theorem mem_intRange_iff {lo hi x : ℤ} :
    x ∈ intRange lo hi ↔ lo ≤ x ∧ x < hi := by
  simp only [intRange, List.mem_ofFn]
  constructor
  · rintro ⟨⟨i, hi_lt⟩, rfl⟩
    omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨⟨(x - lo).toNat, by omega⟩, ?_⟩
    dsimp only
    omega

private def norm7Int (a b c d : ℤ) : ℤ :=
  a ^ 2 + a * c + 2 * c ^ 2 + b ^ 2 + b * d + 2 * d ^ 2

private def mul7Tuple (x y : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  let (a, b, c, d) := x
  let (e, f, g, h) := y
  (a * e + (-b - d) * f + (-2 * c) * g + (-2 * d) * h,
   b * e + (a + c) * f + (-2 * d) * g + (2 * c) * h,
   c * e + d * f + (a + c) * g + (-b) * h,
   d * e + (-c) * f + (b + d) * g + a * h)

private def cands7 (x p : ℤ) : List ℤ :=
  let r := x % p
  if p == 2 then
    if r == 0 then [0] else [-1, 1]
  else
    [if r ≤ p / 2 then r else r - p]

private def hasGoodRemainder7 (m : ℤ × ℤ × ℤ × ℤ) (p : ℤ) : Bool :=
  let (m0, m1, m2, m3) := m
  let pp := p * p
  (cands7 m0 p).any fun c0 ↦
    (cands7 m1 p).any fun c1 ↦
      (cands7 m2 p).any fun c2 ↦
        (cands7 m3 p).any fun c3 ↦
          let n := norm7Int c0 c1 c2 c3
          0 < n && n < pp

private def witnessAlphas7 : List (ℤ × ℤ × ℤ × ℤ) :=
  [(1, -2, 2, -1), (0, -1, 0, 0), (1, -1, 0, 0)]

private def checkDelta7 (p : ℤ) (d : ℤ × ℤ × ℤ × ℤ) : Bool :=
  let (d0, d1, d2, d3) := d
  if d == (0, 0, 0, 0) || norm7Int d0 d1 d2 d3 % p != 0 then
    true
  else
    witnessAlphas7.any fun a ↦ hasGoodRemainder7 (mul7Tuple a d) p

private def checkPrime7 (p : ℤ) : Bool :=
  let h := p / 2
  let rPos := intRange 0 (h + 1)
  let rSym := intRange (-h) (h + 1)
  rPos.all fun d0 ↦
    rSym.all fun d1 ↦
      rSym.all fun d2 ↦
        rSym.all fun d3 ↦
          checkDelta7 p (d0, d1, d2, d3)

private theorem checkPrime7_2 : checkPrime7 2 = true := by decide
private theorem checkPrime7_3 : checkPrime7 3 = true := by decide
private theorem checkPrime7_5 : checkPrime7 5 = true := by decide
private theorem checkPrime7_7 : checkPrime7 7 = true := by decide
private theorem checkPrime7_11 : checkPrime7 11 = true := by decide
private theorem checkPrime7_13 : checkPrime7 13 = true := by decide

private theorem checkAllSmallPrimes7 :
    ([2, 3, 5, 7, 11, 13] : List ℤ).all checkPrime7 = true := by
  simp [checkPrime7_2, checkPrime7_3, checkPrime7_5, checkPrime7_7,
    checkPrime7_11, checkPrime7_13]

private theorem cands7_spec {x p c : ℤ} (hp : 0 < p) (hc : c ∈ cands7 x p) :
    ∃ b : ℤ, c = x - p * b := by
  have hp_ne : p ≠ 0 := ne_of_gt hp
  have hmod : x % p = x - p * (x / p) := by linarith [Int.mul_ediv_add_emod x p]
  dsimp only [cands7] at hc
  split_ifs at hc with hp2 hr0 hle
  · simp only [List.mem_singleton] at hc
    have hp_eq : p = 2 := by simpa using hp2
    subst hp_eq
    have hr_eq : x % 2 = 0 := by simpa using hr0
    have hmod2 : x % 2 = x - 2 * (x / 2) := by linarith [Int.mul_ediv_add_emod x 2]
    refine ⟨x / 2, ?_⟩
    linarith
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
    refine ⟨x / p, ?_⟩
    linarith
  · simp only [List.mem_singleton] at hc
    refine ⟨x / p + 1, ?_⟩
    linarith

/-- **Theorem (`OrdersPID_ArXiv.tex`, Section 5.1, line 783)**: The maximal order
$\mathcal{H}_{1,7}$ of discriminant $7$ in $\left(\frac{-1,-7}{\mathbb{Q}}\right)$ is a left
principal ideal domain. -/
theorem isPrincipalIdealRing_orderDisc7 : IsPrincipalIdealRing orderDisc7 := by
  refine isPrincipalIdealRing_orderDisc7_of_small_primes fun p hp_mem d hd_ne hd0 hd_bound hdvd ↦ ?_
  have hp : Nat.Prime p := by
    fin_cases hp_mem <;> decide
  have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
  have hp_ne_rat : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hnot_mem :
      ((p : ℚ)⁻¹ • (basisLinComb basisOrderDisc7 d : AlgDisc7)) ∉ orderDisc7 :=
    (div_prime_basisLinComb_not_mem_iff basisOrderDisc7 hp hd_bound).mpr hd_ne
  have hp_in_list : (p : ℤ) ∈ ([2, 3, 5, 7, 11, 13] : List ℤ) := by
    fin_cases hp_mem <;> simp
  have hchk_prime : checkPrime7 (p : ℤ) = true :=
    List.all_eq_true.mp checkAllSmallPrimes7 (p : ℤ) hp_in_list
  have hmem_ico0 : d 0 ∈ intRange 0 ((p : ℤ) / 2 + 1) := by
    rw [mem_intRange_iff]
    have := abs_le.mp (hd_bound 0)
    omega
  have hmem_ico1 : d 1 ∈ intRange (-((p : ℤ) / 2)) ((p : ℤ) / 2 + 1) := by
    rw [mem_intRange_iff]
    have := abs_le.mp (hd_bound 1)
    omega
  have hmem_ico2 : d 2 ∈ intRange (-((p : ℤ) / 2)) ((p : ℤ) / 2 + 1) := by
    rw [mem_intRange_iff]
    have := abs_le.mp (hd_bound 2)
    omega
  have hmem_ico3 : d 3 ∈ intRange (-((p : ℤ) / 2)) ((p : ℤ) / 2 + 1) := by
    rw [mem_intRange_iff]
    have := abs_le.mp (hd_bound 3)
    omega
  have hchk_delta : checkDelta7 (p : ℤ) (d 0, d 1, d 2, d 3) = true := by
    dsimp only [checkPrime7] at hchk_prime
    have h1 := List.all_eq_true.mp hchk_prime (d 0) hmem_ico0
    have h2 := List.all_eq_true.mp h1 (d 1) hmem_ico1
    have h3 := List.all_eq_true.mp h2 (d 2) hmem_ico2
    exact List.all_eq_true.mp h3 (d 3) hmem_ico3
  have hd_tuple_ne : ((d 0, d 1, d 2, d 3) == (0, 0, 0, 0)) = false := by
    rw [beq_eq_false_iff_ne]
    intro h0
    apply hd_ne
    ext i
    fin_cases i <;> simp_all
  have hd_norm_mod : (norm7Int (d 0) (d 1) (d 2) (d 3) % (p : ℤ) != 0) = false := by
    rw [bne_eq_false_iff_eq]
    apply Int.emod_eq_zero_of_dvd
    rw [intNorm_basisLinComb_orderDisc7] at hdvd
    exact hdvd
  dsimp only [checkDelta7] at hchk_delta
  simp only [hd_tuple_ne, hd_norm_mod, Bool.false_or, Bool.false_eq_true, ite_false] at hchk_delta
  obtain ⟨aTuple, _, ha_good⟩ := List.any_eq_true.mp hchk_delta
  rcases aTuple with ⟨a0, a1, a2, a3⟩
  dsimp only [hasGoodRemainder7, mul7Tuple] at ha_good
  obtain ⟨c0, hc0, ha_good1⟩ := List.any_eq_true.mp ha_good
  obtain ⟨c1, hc1, ha_good2⟩ := List.any_eq_true.mp ha_good1
  obtain ⟨c2, hc2, ha_good3⟩ := List.any_eq_true.mp ha_good2
  obtain ⟨c3, hc3, ha_good4⟩ := List.any_eq_true.mp ha_good3
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ha_good4
  obtain ⟨b0, hb0⟩ := cands7_spec hp_pos hc0
  obtain ⟨b1, hb1⟩ := cands7_spec hp_pos hc1
  obtain ⟨b2, hb2⟩ := cands7_spec hp_pos hc2
  obtain ⟨b3, hb3⟩ := cands7_spec hp_pos hc3
  let aVec : Fin 4 → ℤ := ![a0, a1, a2, a3]
  let bVec : Fin 4 → ℤ := ![b0, b1, b2, b3]
  let cVec : Fin 4 → ℤ := ![c0, c1, c2, c3]
  let α : orderDisc7 := basisLinComb basisOrderDisc7 aVec
  let β : orderDisc7 := basisLinComb basisOrderDisc7 bVec
  let γ : orderDisc7 := basisLinComb basisOrderDisc7 cVec
  have hγ_eq : α * basisLinComb basisOrderDisc7 d - (p : ℤ) • β = γ := by
    apply Subtype.ext
    dsimp only [α, β, γ]
    rw [Subalgebra.coe_sub, Subalgebra.coe_mul, zsmul_eq_mul, Subalgebra.coe_mul,
      coe_basisLinComb_orderDisc7, coe_basisLinComb_orderDisc7, coe_basisLinComb_orderDisc7,
      coe_basisLinComb_orderDisc7, coe_intCast_order, ← QuaternionAlgebra.coe_intCast,
      QuaternionAlgebra.coe_mul_eq_smul, linComb7_mul]
    ext <;>
      simp [linComb7_apply, quatMatrix7, dotProduct, Fin.sum_univ_four,
        aVec, bVec, cVec, hb0, hb1, hb2, hb3] <;>
      ring
  have hdiff_coe :
      (α : AlgDisc7) * ((p : ℚ)⁻¹ • (basisLinComb basisOrderDisc7 d : AlgDisc7)) -
        (β : AlgDisc7) = (p : ℚ)⁻¹ • (γ : AlgDisc7) := by
    have hp_coe : (((p : ℤ) : orderDisc7) : AlgDisc7) = ((p : ℚ) : AlgDisc7) := by
      rw [coe_intCast_order]
      push_cast
      rfl
    have h1 := congrArg (fun x : orderDisc7 ↦ (x : AlgDisc7)) hγ_eq
    rw [Subalgebra.coe_sub, Subalgebra.coe_mul, zsmul_eq_mul, Subalgebra.coe_mul, hp_coe,
      QuaternionAlgebra.coe_mul_eq_smul] at h1
    calc (α : AlgDisc7) * ((p : ℚ)⁻¹ • (basisLinComb basisOrderDisc7 d : AlgDisc7)) -
          (β : AlgDisc7)
        = (p : ℚ)⁻¹ • ((α : AlgDisc7) * (basisLinComb basisOrderDisc7 d : AlgDisc7)) -
            (β : AlgDisc7) := by
            rw [← QuaternionAlgebra.coe_mul_eq_smul (p : ℚ)⁻¹ _,
              ← mul_assoc, ← QuaternionAlgebra.coe_commutes (p : ℚ)⁻¹ (α : AlgDisc7),
              mul_assoc, QuaternionAlgebra.coe_mul_eq_smul (p : ℚ)⁻¹ _]
      _ = (p : ℚ)⁻¹ • ((α : AlgDisc7) * (basisLinComb basisOrderDisc7 d : AlgDisc7) -
            (p : ℚ) • (β : AlgDisc7)) := by
            rw [smul_sub, smul_smul, inv_mul_cancel₀ hp_ne_rat, one_smul]
      _ = (p : ℚ)⁻¹ • (γ : AlgDisc7) := by rw [h1]
  refine mem_dedekindHasseSet_iff.mpr ⟨hnot_mem, α, β, ?_⟩
  rw [mem_unitNormBall_iff, hdiff_coe, qNorm_smul, ← coe_intNorm isOrder_orderDisc7]
  have hnorm_γ : intNorm isOrder_orderDisc7 γ = norm7Int c0 c1 c2 c3 := by
    simpa [γ, cVec, norm7Int] using intNorm_basisLinComb_orderDisc7 cVec
  rw [hnorm_γ]
  have hnorm_pos_rat : (0 : ℚ) < (norm7Int c0 c1 c2 c3 : ℚ) := by exact_mod_cast ha_good4.1
  have hnorm_lt_rat : (norm7Int c0 c1 c2 c3 : ℚ) < (p : ℚ) ^ 2 := by
    have h2 : (norm7Int c0 c1 c2 c3 : ℚ) < (p : ℚ) * (p : ℚ) := by exact_mod_cast ha_good4.2
    linarith [sq (p : ℚ)]
  have hp_sq_pos : (0 : ℚ) < (p : ℚ) ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · positivity
  · rw [inv_pow, inv_mul_lt_iff₀ hp_sq_pos]
    linarith

/-- Right-PID property of $\mathcal{H}_{1,7}$, deduced from `isPrincipalIdealRing_orderDisc7` via
quaternion conjugation. -/
theorem isPrincipalIdealRing_mulOpposite_orderDisc7 : IsPrincipalIdealRing orderDisc7ᵐᵒᵖ :=
  (isPrincipalIdealRing_iff_mulOpposite isOrder_orderDisc7).mp isPrincipalIdealRing_orderDisc7

/-- Maximality of $\mathcal{H}_{1,7}$ in $\left(\frac{-1,-7}{\mathbb{Q}}\right)$, deduced from
`isPrincipalIdealRing_orderDisc7` via `isMaximalOrder_of_isPrincipalIdealRing`. -/
theorem isMaximalOrder_orderDisc7 : IsMaximalOrder ℚ orderDisc7 :=
  isMaximalOrder_of_isPrincipalIdealRing ha7 hb7 isOrder_orderDisc7 isPrincipalIdealRing_orderDisc7

/-- **Non-Euclideanity of $\mathcal{H}_{1,7}$**: the maximal order $\mathcal{H}_{1,7}$ is not
norm-Euclidean, witnessed by the deep hole $\rho = \frac{1}{2}(v_0 + v_1 + v_2 + v_3)$ where
$16\,\mathrm{N}(\rho - \beta) = (2m_0 + m_2)^2 + (2m_1 + m_3)^2 + 7m_2^2 + 7m_3^2 \ge 16$
for all $\beta \in \mathcal{H}_{1,7}$ ($m_r = 1 - 2 d_r$ odd). -/
theorem not_isNormEuclidean_orderDisc7 : ¬ IsNormEuclidean orderDisc7 := by
  intro hEuc
  let ρ : AlgDisc7 := (1 / 2 : ℚ) • (v0_7 + v1_7 + v2_7 + v3_7)
  obtain ⟨β, hlt⟩ := hEuc ρ
  obtain ⟨d, hd⟩ := β.2
  let m0 : ℤ := 1 - 2 * d 0
  let m1 : ℤ := 1 - 2 * d 1
  let m2 : ℤ := 1 - 2 * d 2
  let m3 : ℤ := 1 - 2 * d 3
  have hodd_sq : ∀ z : ℤ, (∃ k : ℤ, z = 1 - 2 * k) → (1 : ℚ) ≤ (z : ℚ) ^ 2 := by
    rintro z ⟨k, rfl⟩
    have hne : (1 - 2 * k : ℤ) ≠ 0 := by omega
    have habs : (1 : ℤ) ≤ |1 - 2 * k| := Int.one_le_abs hne
    have hsq_int : (1 : ℤ) ≤ (1 - 2 * k) ^ 2 := by
      nlinarith [abs_nonneg (1 - 2 * k), sq_abs (1 - 2 * k)]
    exact_mod_cast hsq_int
  have hm0 : (1 : ℚ) ≤ (m0 : ℚ) ^ 2 := hodd_sq m0 ⟨d 0, rfl⟩
  have hm1 : (1 : ℚ) ≤ (m1 : ℚ) ^ 2 := hodd_sq m1 ⟨d 1, rfl⟩
  have hm2 : (1 : ℚ) ≤ (m2 : ℚ) ^ 2 := hodd_sq m2 ⟨d 2, rfl⟩
  have hm3 : (1 : ℚ) ≤ (m3 : ℚ) ^ 2 := hodd_sq m3 ⟨d 3, rfl⟩
  have h2m0 : (1 : ℚ) ≤ (2 * (m0 : ℚ) + (m2 : ℚ)) ^ 2 := by
    have h := hodd_sq (2 * m0 + m2) ⟨2 * d 0 + d 2 - 1, by dsimp only [m0, m2]; ring⟩
    push_cast at h
    exact h
  have h2m1 : (1 : ℚ) ≤ (2 * (m1 : ℚ) + (m3 : ℚ)) ^ 2 := by
    have h := hodd_sq (2 * m1 + m3) ⟨2 * d 1 + d 3 - 1, by dsimp only [m1, m3]; ring⟩
    push_cast at h
    exact h
  have hnorm_eq :
      16 * qNorm (ρ - (β : AlgDisc7)) =
        (2 * (m0 : ℚ) + (m2 : ℚ)) ^ 2 + (2 * (m1 : ℚ) + (m3 : ℚ)) ^ 2 +
          7 * (m2 : ℚ) ^ 2 + 7 * (m3 : ℚ) ^ 2 := by
    have hβ : (β : AlgDisc7) = linComb7 d := hd.symm
    rw [hβ, linComb7_apply, qNorm_apply]
    dsimp only [ρ, v0_7, v1_7, v2_7, v3_7, m0, m1, m2, m3]
    simp only [one_mul]
    change
      16 * (((1 / 2 : ℚ) * (1 + 0 + 1 / 2 + 0) - ((d 0 : ℚ) + (d 2 : ℚ) / 2)) ^ 2 +
        ((1 / 2 : ℚ) * (0 + 1 + 0 + 1 / 2) - ((d 1 : ℚ) + (d 3 : ℚ) / 2)) ^ 2 +
        7 * ((1 / 2 : ℚ) * (0 + 0 + 1 / 2 + 0) - (d 2 : ℚ) / 2) ^ 2 +
        7 * ((1 / 2 : ℚ) * (0 + 0 + 0 + 1 / 2) - (d 3 : ℚ) / 2) ^ 2) =
      (2 * ((1 - 2 * d 0 : ℤ) : ℚ) + ((1 - 2 * d 2 : ℤ) : ℚ)) ^ 2 +
        (2 * ((1 - 2 * d 1 : ℤ) : ℚ) + ((1 - 2 * d 3 : ℤ) : ℚ)) ^ 2 +
        7 * ((1 - 2 * d 2 : ℤ) : ℚ) ^ 2 + 7 * ((1 - 2 * d 3 : ℤ) : ℚ) ^ 2
    push_cast
    ring
  have h16_le : (16 : ℚ) ≤ 16 * qNorm (ρ - (β : AlgDisc7)) := by
    rw [hnorm_eq]
    clear_value m0 m1 m2 m3
    linarith
  linarith

end MainTheorems

end Papers.arxiv_2506_22651
