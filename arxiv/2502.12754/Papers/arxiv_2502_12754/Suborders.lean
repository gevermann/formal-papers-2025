module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen-Thi Dang, Nihar Gargava, Jialun Li,
   "Density of shapes of periodic tori in the cubic case", arXiv:2502.12754,
   https://arxiv.org/abs/2502.12754. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12754.CubicOrders

import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Suborders $\mathbb{Z} + m \mathcal{O}$, Coprime Factorization, and Congruence Tools

Under standard Lean axioms, this module formalizes the basic theory of suborders
$\mathcal{O}_m = \mathbb{Z} + m \mathcal{O}$ from Section 4 (`\label{ss:suborders-matrix-eq}`,
lines 746–780) of Nguyen-Thi Dang, Nihar Gargava, and Jialun Li, *Density of shapes of periodic
tori in the cubic case* (`arXiv:2502.12754`):

1. **Suborders $\mathbb{Z} + m \mathcal{O}$**: `intAddSmulSubalgebra`, `intAddSmulOrder`,
   inclusion into $\mathcal{O}$, unit closure, and `intAddSmulOrder_unitSubgroup_eq`.
2. **Lemma 4.1**: coprime factorization `intAddSmulOrder_mul_eq_inf`
   and three-prime decomposition `intAddSmulOrder_prime_powers_inter`.
3. **Cubic monogenic congruence criterion and torsion/period bounds**:
   `dvd_coeffs_of_cubic_basis_mem_intAddSmul`, `exists_pos_pow_mem_intAddSmulSubalgebra`, and
   `bddAbove_pow_mem_intAddSmulSubalgebra`.

## Formalization Notes

None in this module (Lemma 4.2 and its $p = 2, c = 1$ erratum are formalized in
`Papers.arxiv_2502_12754.SuborderCongruence`).
-/

public section
noncomputable section

namespace Papers.arxiv_2502_12754

open Module NumberField Polynomial
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder

/-! ### 1. The suborder $\mathbb{Z} + m \mathcal{O}$ and Lemma 4.1 -/

section Suborder
variable {K : Type*} [Field K] [NumberField K]

/-- The $\mathbb{Z}$-subalgebra $\mathbb{Z} + m \mathcal{O} \subseteq K$ of an order
$\mathcal{O}$ (Section 4, line 749). -/
def intAddSmulSubalgebra (O : NumberFieldOrder K) (m : ℕ) : Subalgebra ℤ K where
  carrier := {x : K | ∃ a : ℤ, ∃ y ∈ O.toSubalgebra, x = (a : K) + (m : K) * y}
  mul_mem' := by
    rintro _ _ ⟨a, y, hy, rfl⟩ ⟨b, z, hz, rfl⟩
    refine ⟨a * b, (a : K) * z + (b : K) * y + (m : K) * y * z, ?_, ?_⟩
    · exact O.toSubalgebra.add_mem (O.toSubalgebra.add_mem
        (O.toSubalgebra.mul_mem (O.toSubalgebra.intCast_mem a) hz)
        (O.toSubalgebra.mul_mem (O.toSubalgebra.intCast_mem b) hy))
        (O.toSubalgebra.mul_mem (O.toSubalgebra.mul_mem (O.toSubalgebra.natCast_mem m) hy) hz)
    · push_cast; ring
  add_mem' := by
    rintro _ _ ⟨a, y, hy, rfl⟩ ⟨b, z, hz, rfl⟩
    exact ⟨a + b, y + z, O.toSubalgebra.add_mem hy hz, by push_cast; ring⟩
  algebraMap_mem' a := ⟨a, 0, O.toSubalgebra.zero_mem, by simp⟩

@[simp, grind =] theorem mem_intAddSmulSubalgebra_iff (O : NumberFieldOrder K) (m : ℕ) {x : K} :
    x ∈ intAddSmulSubalgebra O m ↔
      ∃ a : ℤ, ∃ y ∈ O.toSubalgebra, x = (a : K) + (m : K) * y :=
  Iff.rfl

theorem intAddSmulSubalgebra_le (O : NumberFieldOrder K) (m : ℕ) :
    intAddSmulSubalgebra O m ≤ O.toSubalgebra := by
  rintro _ ⟨a, y, hy, rfl⟩
  exact O.toSubalgebra.add_mem (O.toSubalgebra.intCast_mem a)
    (O.toSubalgebra.mul_mem (O.toSubalgebra.natCast_mem m) hy)

theorem intAddSmulSubalgebra_dvd_le (O : NumberFieldOrder K) {m n : ℕ} (hmn : m ∣ n) :
    intAddSmulSubalgebra O n ≤ intAddSmulSubalgebra O m := by
  rcases hmn with ⟨k, rfl⟩
  rintro _ ⟨a, y, hy, rfl⟩
  exact ⟨a, (k : K) * y, O.toSubalgebra.mul_mem (O.toSubalgebra.natCast_mem k) hy,
    by push_cast; ring⟩

/-- The suborder $\mathcal{O}_m = \mathbb{Z} + m \mathcal{O}$ of a number field order $\mathcal{O}$
for $m \ne 0$ (Section 4, line 749). -/
def intAddSmulOrder (O : NumberFieldOrder K) (m : ℕ) (hm : m ≠ 0) : NumberFieldOrder K where
  toSubalgebra := intAddSmulSubalgebra O m
  finite := Module.Finite.of_injective
    (Subalgebra.inclusion (intAddSmulSubalgebra_le O m)).toLinearMap
    (Subalgebra.inclusion_injective (intAddSmulSubalgebra_le O m))
  spans := by
    refine top_unique (O.spans.symm.trans_le (Submodule.span_le.mpr fun y hy ↦ ?_))
    have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hy' : y = (m : ℚ)⁻¹ • ((m : K) * y) := by
      rw [Rat.smul_def]; push_cast; field_simp
    rw [hy']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, y, hy, by simp⟩)

@[simp, grind =] theorem intAddSmulOrder_toSubalgebra (O : NumberFieldOrder K) (m : ℕ)
    (hm : m ≠ 0) :
    (intAddSmulOrder O m hm).toSubalgebra = intAddSmulSubalgebra O m := by
  rw [intAddSmulOrder]

theorem intAddSmulOrder_le (O : NumberFieldOrder K) (m : ℕ) (hm : m ≠ 0) :
    (intAddSmulOrder O m hm).toSubalgebra ≤ O.toSubalgebra := by
  rw [intAddSmulOrder_toSubalgebra]; exact intAddSmulSubalgebra_le O m

theorem intAddSmulOrder_unitSubgroup_eq (O : NumberFieldOrder K) (m : ℕ) (hm : m ≠ 0) :
    (intAddSmulOrder O m hm).unitSubgroup =
      {u ∈ O.unitSubgroup | ((u : 𝓞 K) : K) ∈ intAddSmulSubalgebra O m} := by
  ext u
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq, (intAddSmulOrder O m hm).mem_unitSubgroup_iff,
    O.mem_unitSubgroup_iff, intAddSmulOrder_toSubalgebra]
  exact ⟨fun hu ↦ ⟨intAddSmulSubalgebra_le O m hu, hu⟩, fun ⟨_, hu⟩ ↦ hu⟩

theorem inv_mem_intAddSmulSubalgebra_of_unit (O : NumberFieldOrder K) {m : ℕ} (hm : m ≠ 0)
    {u : O.toSubalgebraˣ} (hu : ((u : O.toSubalgebra) : K) ∈ intAddSmulSubalgebra O m) :
    (((u⁻¹ : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈ intAddSmulSubalgebra O m := by
  let u₀ : (intAddSmulOrder O m hm).unitSubgroup :=
    ⟨O.unitsMulEquivUnitSubgroup u,
      (intAddSmulOrder O m hm).mem_unitSubgroup_iff.mpr (by simpa using hu)⟩
  have hinv := (intAddSmulOrder O m hm).mem_unitSubgroup_iff.mp (u₀⁻¹).2
  have hu_ne : ((u : O.toSubalgebra) : K) ≠ 0 :=
    ((Units.map O.toSubalgebra.val.toMonoidHom u).isUnit).ne_zero
  have h1 : ((u : O.toSubalgebra) : K) *
      ((((u₀⁻¹ : (intAddSmulOrder O m hm).unitSubgroup) : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
    have hcoe : ((u : O.toSubalgebra) : K) = (((u₀ : (𝓞 K)ˣ) : 𝓞 K) : K) := by
      simp [u₀]
    rw [hcoe]
    change ((((((u₀ : (𝓞 K)ˣ) *
      ((u₀⁻¹ : (intAddSmulOrder O m hm).unitSubgroup) : (𝓞 K)ˣ)) : (𝓞 K)ˣ) : 𝓞 K) : K)) = 1
    simp
  have h2 : ((u : O.toSubalgebra) : K) *
      (((u⁻¹ : O.toSubalgebraˣ) : O.toSubalgebra) : K) = 1 := by
    change (((u * u⁻¹ : O.toSubalgebraˣ) : O.toSubalgebra) : K) = 1; simp
  have heq : ((((u₀⁻¹ : (intAddSmulOrder O m hm).unitSubgroup) : (𝓞 K)ˣ) : 𝓞 K) : K) =
      (((u⁻¹ : O.toSubalgebraˣ) : O.toSubalgebra) : K) :=
    mul_left_cancel₀ hu_ne (h1.trans h2.symm)
  rw [intAddSmulOrder_toSubalgebra] at hinv
  rwa [← heq]

theorem intAddSmulSubalgebra_mul_eq_inf (O : NumberFieldOrder K) {m n : ℕ}
    (hmn : Nat.Coprime m n) :
    intAddSmulSubalgebra O (m * n) = intAddSmulSubalgebra O m ⊓ intAddSmulSubalgebra O n := by
  apply le_antisymm
  · refine le_inf ?_ ?_ <;> rintro _ ⟨a, y, hy, rfl⟩
    · exact ⟨a, (n : K) * y, O.toSubalgebra.mul_mem (O.toSubalgebra.natCast_mem n) hy,
        by push_cast; ring⟩
    · exact ⟨a, (m : K) * y, O.toSubalgebra.mul_mem (O.toSubalgebra.natCast_mem m) hy,
        by push_cast; ring⟩
  · rintro x ⟨⟨a, y₁, hy₁, h1⟩, ⟨b, y₂, hy₂, h2⟩⟩
    have hbez : (m : ℤ) * Int.gcdA m n + (n : ℤ) * Int.gcdB m n = 1 := by
      have h := Int.gcd_eq_gcd_ab (m : ℤ) (n : ℤ)
      simpa [Int.gcd, Nat.coprime_iff_gcd_eq_one.mp hmn] using h.symm
    let u : ℤ := Int.gcdA m n; let v : ℤ := Int.gcdB m n
    let a₀ : ℤ := b * (m : ℤ) * u + a * (n : ℤ) * v
    refine ⟨a₀, (u : K) * y₂ + (v : K) * y₁, O.toSubalgebra.add_mem
      (O.toSubalgebra.mul_mem (O.toSubalgebra.intCast_mem u) hy₂)
      (O.toSubalgebra.mul_mem (O.toSubalgebra.intCast_mem v) hy₁), ?_⟩
    have hbezK : (m : K) * (u : K) + (n : K) * (v : K) = 1 := by exact_mod_cast hbez
    calc x = ((m : K) * (u : K) + (n : K) * (v : K)) * x := by rw [hbezK, one_mul]
      _ = (a₀ : K) + ((m * n : ℕ) : K) * ((u : K) * y₂ + (v : K) * y₁) := by
          have hxb : x - (b : K) = (n : K) * y₂ := by rw [h2]; ring
          have hxa : x - (a : K) = (m : K) * y₁ := by rw [h1]; ring
          push_cast [a₀]; linear_combination (m : K) * (u : K) * hxb + (n : K) * (v : K) * hxa

/-- Coprime factorization for `intAddSmulOrder`. -/
theorem intAddSmulOrder_mul_eq_inf (O : NumberFieldOrder K) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : Nat.Coprime m n) :
    (intAddSmulOrder O (m * n) (mul_ne_zero hm hn)).toSubalgebra =
      (intAddSmulOrder O m hm).toSubalgebra ⊓ (intAddSmulOrder O n hn).toSubalgebra := by
  simp only [intAddSmulOrder_toSubalgebra]
  exact intAddSmulSubalgebra_mul_eq_inf O hmn

theorem intAddSmulSubalgebra_prime_powers_inter (O : NumberFieldOrder K) {p₁ p₂ p₃ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) (c d r : ℕ) :
    intAddSmulSubalgebra O (p₁ ^ c * p₂ ^ d * p₃ ^ r) =
      intAddSmulSubalgebra O (p₁ ^ c) ⊓
        intAddSmulSubalgebra O (p₂ ^ d) ⊓
        intAddSmulSubalgebra O (p₃ ^ r) := by
  have hcp12 : Nat.Coprime (p₁ ^ c) (p₂ ^ d) := ((hp₁.coprime_iff_not_dvd).mpr
    (fun hd ↦ h12 ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp hd))).pow c d
  have hcp13 : Nat.Coprime (p₁ ^ c) (p₃ ^ r) := ((hp₁.coprime_iff_not_dvd).mpr
    (fun hd ↦ h13 ((Nat.prime_dvd_prime_iff_eq hp₁ hp₃).mp hd))).pow c r
  have hcp23 : Nat.Coprime (p₂ ^ d) (p₃ ^ r) := ((hp₂.coprime_iff_not_dvd).mpr
    (fun hd ↦ h23 ((Nat.prime_dvd_prime_iff_eq hp₂ hp₃).mp hd))).pow d r
  rw [intAddSmulSubalgebra_mul_eq_inf O (hcp13.mul_left hcp23),
    intAddSmulSubalgebra_mul_eq_inf O hcp12]

/-- **Lemma 4.1** (`\label{le:local_behaviour}`, lines 754–780): for pairwise distinct primes
$p_1, p_2, p_3$ and exponents $c, d, r \in \mathbb{N}$,
$\mathbb{Z} + p_1^c p_2^d p_3^r \mathcal{O} = (\mathbb{Z} + p_1^c \mathcal{O}) \cap
(\mathbb{Z} + p_2^d \mathcal{O}) \cap (\mathbb{Z} + p_3^r \mathcal{O})$. -/
theorem intAddSmulOrder_prime_powers_inter (O : NumberFieldOrder K) {p₁ p₂ p₃ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) (c d r : ℕ) :
    (intAddSmulOrder O (p₁ ^ c * p₂ ^ d * p₃ ^ r)
        (mul_ne_zero (mul_ne_zero (pow_ne_zero c hp₁.ne_zero) (pow_ne_zero d hp₂.ne_zero))
          (pow_ne_zero r hp₃.ne_zero))).toSubalgebra =
      (intAddSmulOrder O (p₁ ^ c) (pow_ne_zero c hp₁.ne_zero)).toSubalgebra ⊓
        (intAddSmulOrder O (p₂ ^ d) (pow_ne_zero d hp₂.ne_zero)).toSubalgebra ⊓
        (intAddSmulOrder O (p₃ ^ r) (pow_ne_zero r hp₃.ne_zero)).toSubalgebra := by
  simp only [intAddSmulOrder_toSubalgebra]
  exact intAddSmulSubalgebra_prime_powers_inter O hp₁ hp₂ hp₃ h12 h13 h23 c d r

end Suborder

/-! ### 2. Cubic basis congruence criterion and prime-power unit helpers -/

section CongruenceHelpers
variable {K : Type*} [Field K] [NumberField K]

/-- In a monogenic cubic order $\mathcal{O} = \mathbb{Z}[\theta]$ annihilated by a monic cubic
polynomial $f \in \mathbb{Z}[X]$, an integer combination $c_0 + c_1 \theta + c_2 \theta^2$ lies in
$\mathbb{Z} + M \mathcal{O}$ only if $M \mid c_1$ and $M \mid c_2$. -/
theorem dvd_coeffs_of_cubic_basis_mem_intAddSmul {f : ℤ[X]} (hf_mon : f.Monic)
    {θ : K} (hint : IsIntegral ℤ θ) (hgen : Algebra.adjoin ℚ ({θ} : Set K) = ⊤)
    (hlind : LinearIndependent ℚ ![1, θ, θ ^ 2]) (haeval : aeval θ f = 0)
    (hf_deg : f.natDegree = 3) {M : ℕ} {c₀ c₁ c₂ : ℤ}
    (hmem : (c₀ : K) + (c₁ : K) * θ + (c₂ : K) * θ ^ 2 ∈
      intAddSmulSubalgebra (monogenicOrder θ hint hgen) M) :
    (M : ℤ) ∣ c₁ ∧ (M : ℤ) ∣ c₂ := by
  obtain ⟨a, y, hy, hxy⟩ := (mem_intAddSmulSubalgebra_iff (monogenicOrder θ hint hgen) M).mp hmem
  rw [monogenicOrder_toSubalgebra, Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hy
  obtain ⟨P, rfl⟩ := hy
  let R := P %ₘ f
  have hR_lt : R.natDegree < 3 := by
    by_cases hR0 : R = 0
    · simp [hR0]
    · have hdeg := Polynomial.degree_modByMonic_lt P hf_mon
      rw [← hf_deg]
      exact (Polynomial.natDegree_lt_iff_degree_lt hR0).mpr
        (lt_of_lt_of_le hdeg (Polynomial.degree_le_natDegree))
  have hy_eq : aeval θ P =
      ((R.coeff 0 : ℤ) : K) + ((R.coeff 1 : ℤ) : K) * θ + ((R.coeff 2 : ℤ) : K) * θ ^ 2 := by
    have hdiv := Polynomial.modByMonic_add_div P f
    have hP_eq : aeval θ P = aeval θ R := by
      calc aeval θ P = aeval θ (R + f * (P /ₘ f)) := by rw [hdiv]
        _ = aeval θ R + aeval θ f * aeval θ (P /ₘ f) := by simp only [map_add, map_mul]
        _ = aeval θ R := by rw [haeval, zero_mul, add_zero]
    rw [hP_eq, Polynomial.aeval_eq_sum_range' (Nat.lt_of_lt_of_le hR_lt (le_refl 3)),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, pow_one]
    ring
  rw [hy_eq] at hxy
  let q : Fin 3 → ℚ := fun i ↦ match i with
    | 0 => ((c₀ - a - (M : ℤ) * R.coeff 0 : ℤ) : ℚ)
    | 1 => ((c₁ - (M : ℤ) * R.coeff 1 : ℤ) : ℚ)
    | 2 => ((c₂ - (M : ℤ) * R.coeff 2 : ℤ) : ℚ)
  have hlin : ∑ i : Fin 3, q i • (![1, θ, θ ^ 2] i) = 0 := by
    rw [Fin.sum_univ_three]
    have he0 : (![1, θ, θ ^ 2] : Fin 3 → K) 0 = 1 := rfl
    have he1 : (![1, θ, θ ^ 2] : Fin 3 → K) 1 = θ := rfl
    have he2 : (![1, θ, θ ^ 2] : Fin 3 → K) 2 = θ ^ 2 := rfl
    rw [he0, he1, he2]
    simp only [q, Algebra.smul_def, map_intCast]
    push_cast; linear_combination hxy
  have hq0 := Fintype.linearIndependent_iff.mp hlind q hlin
  have h1 : (c₁ - (M : ℤ) * R.coeff 1 : ℤ) = 0 :=
    Int.cast_injective (α := ℚ) (by simpa [q] using hq0 1)
  have h2 : (c₂ - (M : ℤ) * R.coeff 2 : ℤ) = 0 :=
    Int.cast_injective (α := ℚ) (by simpa [q] using hq0 2)
  exact ⟨⟨R.coeff 1, sub_eq_zero.mp h1⟩, ⟨R.coeff 2, sub_eq_zero.mp h2⟩⟩

lemma int_dvd_of_nat_mul_mem_order (O : NumberFieldOrder K) {m : ℕ} (hm : m ≠ 0)
    {d : ℤ} {w : K} (hw : w ∈ O.toSubalgebra) (hEq : (m : K) * w = (d : K)) :
    (m : ℤ) ∣ d := by
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hw_eq : algebraMap ℚ K ((d : ℚ) / (m : ℚ)) = w := by
    rw [map_div₀, map_intCast, map_natCast]
    exact div_eq_of_eq_mul hmK (hEq.symm.trans (mul_comm _ _))
  have hintK : IsIntegral ℤ (algebraMap ℚ K ((d : ℚ) / (m : ℚ))) := by
    rw [hw_eq]; exact O.isIntegral ⟨w, hw⟩
  have hintQ : IsIntegral ℤ ((d : ℚ) / (m : ℚ)) := isIntegral_algebraMap_iff.mp hintK
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintQ
  refine ⟨k, Int.cast_injective (α := ℚ) ?_⟩
  rw [eq_intCast] at hk
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  push_cast; field_simp [hmQ] at hk ⊢; linarith

lemma mem_intAddSmulSubalgebra_of_step {O : NumberFieldOrder K} {p : ℕ} (hp : p ≠ 0)
    {c : ℕ} {a b : ℤ} {y z : K} (hy : y ∈ O.toSubalgebra) (hz : z ∈ O.toSubalgebra)
    (hEq : (a : K) + (p : K) ^ c * y = (b : K) + (p : K) ^ (c + 1) * z) :
    y ∈ intAddSmulSubalgebra O p := by
  have hpc : (p : K) ^ c ≠ 0 := pow_ne_zero c (Nat.cast_ne_zero.mpr hp)
  have hmul : ((p ^ c : ℕ) : K) * (y - (p : K) * z) = ((b - a : ℤ) : K) := by
    push_cast; linear_combination hEq
  have hyz : y - (p : K) * z ∈ O.toSubalgebra :=
    O.toSubalgebra.sub_mem hy (O.toSubalgebra.mul_mem (O.toSubalgebra.natCast_mem p) hz)
  obtain ⟨k, hk⟩ := int_dvd_of_nat_mul_mem_order O (pow_ne_zero c hp) hyz hmul
  have hk' : ((p ^ c : ℕ) : K) * (y - (p : K) * z) = ((p ^ c : ℕ) : K) * (k : K) := by
    rw [hmul]; exact_mod_cast hk
  have hsub : y - (p : K) * z = (k : K) := mul_left_cancel₀ (by simpa using hpc) hk'
  exact (mem_intAddSmulSubalgebra_iff O p).mpr ⟨k, z, hz, by linear_combination hsub⟩

lemma mem_intAddSmulSubalgebra_of_coprime_mul {O : NumberFieldOrder K} {p : ℕ} (hp : p.Prime)
    {k : ℤ} (hk : ¬ (p : ℤ) ∣ k) {y : K} (hy : y ∈ O.toSubalgebra)
    (hky : (k : K) * y ∈ intAddSmulSubalgebra O p) :
    y ∈ intAddSmulSubalgebra O p := by
  obtain ⟨a, z, hz, haz⟩ := (mem_intAddSmulSubalgebra_iff O p).mp hky
  have hcp : Nat.Coprime p k.natAbs := (hp.coprime_iff_not_dvd).mpr fun h ↦
    hk (Int.natCast_dvd.mpr h)
  have hbez : (p : ℤ) * Int.gcdA (p : ℤ) k + k * Int.gcdB (p : ℤ) k = 1 := by
    have h := Int.gcd_eq_gcd_ab (p : ℤ) k
    have hgcd : Int.gcd (p : ℤ) k = 1 := by
      simpa [Int.gcd] using Nat.coprime_iff_gcd_eq_one.mp hcp
    rw [hgcd] at h; exact h.symm
  let s : ℤ := Int.gcdA (p : ℤ) k; let t : ℤ := Int.gcdB (p : ℤ) k
  refine ⟨t * a, (s : K) * y + (t : K) * z, O.toSubalgebra.add_mem
    (O.toSubalgebra.mul_mem (O.toSubalgebra.intCast_mem s) hy)
    (O.toSubalgebra.mul_mem (O.toSubalgebra.intCast_mem t) hz), ?_⟩
  have hbezK : (p : K) * (s : K) + (k : K) * (t : K) = 1 := by exact_mod_cast hbez
  calc y = ((p : K) * (s : K) + (k : K) * (t : K)) * y := by rw [hbezK, one_mul]
    _ = (t : K) * ((k : K) * y) + (p : K) * ((s : K) * y) := by ring
    _ = ((t * a : ℤ) : K) + (p : K) * ((s : K) * y + (t : K) * z) := by
        rw [haz]; push_cast; ring

lemma exists_pos_pow_mem_intAddSmulSubalgebra (O : NumberFieldOrder K) (u : O.toSubalgebraˣ)
    {p : ℕ} (hp : p.Prime) :
    ∃ l : ℕ, 1 ≤ l ∧
      (((u ^ l : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈ intAddSmulSubalgebra O p := by
  let I : Ideal O.toSubalgebra := Ideal.span {(p : O.toSubalgebra)}
  have hI : I ≠ ⊥ := by
    intro hbot
    have hp0 : (p : O.toSubalgebra) = 0 :=
      Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_singleton _))
    exact hp.ne_zero (Nat.cast_eq_zero.mp (congrArg Subtype.val hp0))
  have : Finite (O.toSubalgebra ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I hI
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ ↦ Ideal.Quotient.mk I ((u ^ n : O.toSubalgebraˣ) : O.toSubalgebra))
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  have hdvd : ((u ^ (j - i) : O.toSubalgebraˣ) : O.toSubalgebra) - 1 ∈ I := by
    have hu_sub : ((u ^ j : O.toSubalgebraˣ) : O.toSubalgebra) -
        ((u ^ i : O.toSubalgebraˣ) : O.toSubalgebra) ∈ I := Ideal.Quotient.eq.mp heq.symm
    have hmul := I.mul_mem_left ((u ^ (-(i : ℤ)) : O.toSubalgebraˣ) : O.toSubalgebra) hu_sub
    have hexp : ((u ^ (-(i : ℤ)) : O.toSubalgebraˣ) : O.toSubalgebra) *
        (((u ^ j : O.toSubalgebraˣ) : O.toSubalgebra) -
          ((u ^ i : O.toSubalgebraˣ) : O.toSubalgebra)) =
        ((u ^ (j - i) : O.toSubalgebraˣ) : O.toSubalgebra) - 1 := by
      have hji : (j : ℤ) - (i : ℤ) = ((j - i : ℕ) : ℤ) := by omega
      rw [mul_sub, ← Units.val_mul, ← Units.val_mul, ← zpow_natCast u j, ← zpow_natCast u i,
        ← _root_.zpow_add, ← _root_.zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
        add_comm, ← sub_eq_add_neg, hji, zpow_natCast]
    rwa [hexp] at hmul
  rcases Ideal.mem_span_singleton.mp hdvd with ⟨y, hy⟩
  refine ⟨j - i, by omega, ⟨1, y.1, y.2, ?_⟩⟩
  have hcoe := congrArg (Subtype.val : O.toSubalgebra → K) hy
  simp only [Subalgebra.coe_sub, Subalgebra.coe_one, Subalgebra.coe_mul] at hcoe
  have hpcoe : ((p : O.toSubalgebra) : K) = (p : K) := by norm_cast
  rw [hpcoe] at hcoe
  linear_combination hcoe

lemma non_torsion_pow_not_mem_int_range {O : NumberFieldOrder K} {u : O.toSubalgebraˣ}
    (hu : u ∉ CommGroup.torsion O.toSubalgebraˣ) {n : ℤ} (hn : n ≠ 0) :
    (((u ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∉ Set.range (Int.cast : ℤ → K) := by
  rintro ⟨a, ha⟩
  have hinv_mul : (a : K) * (((u ^ (-n) : O.toSubalgebraˣ) : O.toSubalgebra) : K) = 1 := by
    rw [ha, ← Subalgebra.coe_mul, ← Units.val_mul, ← _root_.zpow_add, add_neg_cancel, zpow_zero,
      Units.val_one, OneMemClass.coe_one]
  have ha0 : a ≠ 0 := by
    intro h0; subst h0; simp at hinv_mul
  let w : K := if 0 ≤ a then (((u ^ (-n) : O.toSubalgebraˣ) : O.toSubalgebra) : K)
    else -(((u ^ (-n) : O.toSubalgebraˣ) : O.toSubalgebra) : K)
  have hw_mem : w ∈ O.toSubalgebra := by
    dsimp only [w]; split_ifs
    · exact ((u ^ (-n) : O.toSubalgebraˣ) : O.toSubalgebra).2
    · exact O.toSubalgebra.neg_mem ((u ^ (-n) : O.toSubalgebraˣ) : O.toSubalgebra).2
  have hw_eq : (a.natAbs : K) * w = ((1 : ℤ) : K) := by
    dsimp only [w]; split_ifs with h0
    · have hca : (a.natAbs : K) = (a : K) := by
        simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → K) (Int.natAbs_of_nonneg h0)
      rw [hca, hinv_mul, Int.cast_one]
    · have hca : (a.natAbs : K) = -(a : K) := by
        simpa only [Int.cast_natCast, Int.cast_neg] using
          congrArg (Int.cast : ℤ → K) (Int.ofNat_natAbs_of_nonpos (le_of_not_ge h0))
      rw [hca, show -(a : K) * -(((u ^ (-n) : O.toSubalgebraˣ) : O.toSubalgebra) : K) =
        (a : K) * (((u ^ (-n) : O.toSubalgebraˣ) : O.toSubalgebra) : K) by ring, hinv_mul,
        Int.cast_one]
  have hdvd : (a : ℤ) ∣ 1 := by
    obtain ⟨k, hk⟩ := int_dvd_of_nat_mul_mem_order O (Int.natAbs_ne_zero.mpr ha0) hw_mem hw_eq
    exact Int.natAbs_dvd.mp ⟨k, hk⟩
  have ha1 : a = 1 ∨ a = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd)
  have h2n : u ^ (2 * n) = 1 := by
    apply Units.ext; apply Subtype.ext
    have hua : (((u ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : K) ^ 2 = 1 := by
      rw [← ha]; rcases ha1 with rfl | rfl <;> norm_num
    change (((u ^ (2 * n) : O.toSubalgebraˣ) : O.toSubalgebra) : K) = 1
    rw [show (2 : ℤ) * n = n + n by ring, _root_.zpow_add, Units.val_mul, Subalgebra.coe_mul,
      ← sq, hua]
  exact hu ((CommGroup.mem_torsion _).mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨2 * n.natAbs, by omega, by
      rcases Int.natAbs_eq n with hn_pos | hn_neg
      · have : ((2 * n.natAbs : ℕ) : ℤ) = 2 * n := by omega
        rw [← zpow_natCast, this, h2n]
      · have : ((2 * n.natAbs : ℕ) : ℤ) = -(2 * n) := by omega
        rw [← zpow_natCast, this, zpow_neg, h2n, inv_one]⟩))

lemma bddAbove_pow_mem_intAddSmulSubalgebra (O : NumberFieldOrder K) {u : O.toSubalgebraˣ}
    (hu : u ∉ CommGroup.torsion O.toSubalgebraˣ) {p : ℕ} (hp : p.Prime) {N : ℕ} (hN : 1 ≤ N) :
    BddAbove {l : ℕ | 1 ≤ l ∧
      (((u ^ N : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈ intAddSmulSubalgebra O (p ^ l)} := by
  let b := Module.Free.chooseBasis ℤ O.toSubalgebra
  let x₀ : O.toSubalgebra := (u ^ N : O.toSubalgebraˣ)
  let e₀ : O.toSubalgebra := 1
  have hnot_collinear : ∃ i j, b.repr x₀ i * b.repr e₀ j - b.repr x₀ j * b.repr e₀ i ≠ 0 := by
    by_contra hcol; push Not at hcol
    have he0 : e₀ ≠ 0 := one_ne_zero
    have hex : ∃ j, b.repr e₀ j ≠ 0 := by
      by_contra h0; push Not at h0
      have hz : b.repr e₀ = 0 := Finsupp.ext h0
      exact he0 (b.repr.injective (hz.trans b.repr.map_zero.symm))
    obtain ⟨j₀, hj₀⟩ := hex
    have hsmul : b.repr e₀ j₀ • x₀ = b.repr x₀ j₀ • e₀ := b.repr.injective (Finsupp.ext fun i ↦ by
      have hi := sub_eq_zero.mp (hcol i j₀)
      rw [b.repr.map_smul, b.repr.map_smul, Finsupp.coe_smul, Finsupp.coe_smul,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      linarith)
    have hK : ((b.repr e₀ j₀ : ℤ) : K) * (x₀ : K) = ((b.repr x₀ j₀ : ℤ) : K) := by
      have hc := congrArg (Subtype.val : O.toSubalgebra → K) hsmul
      simpa [e₀, zsmul_eq_mul] using hc
    have hdvd : (b.repr e₀ j₀ : ℤ) ∣ b.repr x₀ j₀ := by
      have hj0K : ((b.repr e₀ j₀ : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr hj₀
      have hq : algebraMap ℚ K ((b.repr x₀ j₀ : ℚ) / (b.repr e₀ j₀ : ℚ)) = (x₀ : K) := by
        rw [map_div₀, map_intCast, map_intCast]
        exact div_eq_of_eq_mul hj0K (hK.symm.trans (mul_comm _ _))
      have hintQ : IsIntegral ℤ ((b.repr x₀ j₀ : ℚ) / (b.repr e₀ j₀ : ℚ)) :=
        isIntegral_algebraMap_iff.mp (hq ▸ O.isIntegral x₀)
      obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintQ
      refine ⟨k, Int.cast_injective (α := ℚ) ?_⟩
      rw [eq_intCast] at hk
      have hj0Q : (b.repr e₀ j₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hj₀
      push_cast; field_simp [hj0Q] at hk ⊢; linarith
    rcases hdvd with ⟨k, hk⟩
    have hx_int : (x₀ : K) = (k : K) := by
      have hj0K : ((b.repr e₀ j₀ : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr hj₀
      apply mul_left_cancel₀ hj0K; rw [hK]; exact_mod_cast hk
    exact non_torsion_pow_not_mem_int_range hu (by omega : (N : ℤ) ≠ 0) ⟨k, by
      simpa [x₀, zpow_natCast] using hx_int.symm⟩
  obtain ⟨i₀, j₀, hne⟩ := hnot_collinear
  let C : ℕ := (b.repr x₀ i₀ * b.repr e₀ j₀ - b.repr x₀ j₀ * b.repr e₀ i₀).natAbs
  have hC : 0 < C := Int.natAbs_pos.mpr hne
  refine ⟨C, fun l ⟨hl1, hl_mem⟩ ↦ ?_⟩
  obtain ⟨a, y, hy, hxy⟩ := (mem_intAddSmulSubalgebra_iff O (p ^ l)).mp hl_mem
  have hxO : x₀ = a • e₀ + ((p ^ l : ℕ) : ℤ) • (⟨y, hy⟩ : O.toSubalgebra) := Subtype.ext (by
    rw [Subalgebra.coe_add, SetLike.val_smul, SetLike.val_smul, zsmul_eq_mul, zsmul_eq_mul]
    simpa [x₀, e₀] using hxy)
  have hci := congrArg (fun z ↦ b.repr z i₀) hxO
  have hcj := congrArg (fun z ↦ b.repr z j₀) hxO
  rw [b.repr.map_add, b.repr.map_smul, b.repr.map_smul, Finsupp.coe_add, Finsupp.coe_smul,
    Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul] at hci hcj
  have hdvdC : ((p ^ l : ℕ) : ℤ) ∣
      b.repr x₀ i₀ * b.repr e₀ j₀ - b.repr x₀ j₀ * b.repr e₀ i₀ := by
    refine ⟨b.repr ⟨y, hy⟩ i₀ * b.repr e₀ j₀ - b.repr ⟨y, hy⟩ j₀ * b.repr e₀ i₀, ?_⟩
    rw [hci, hcj]; ring
  have hle : p ^ l ≤ C := Int.ofNat_le.mp (Int.le_of_dvd (Int.natCast_pos.mpr hC)
    (Int.dvd_natAbs.mpr hdvdC))
  exact le_trans (Nat.lt_pow_self hp.one_lt).le hle

lemma unit_zpow_mem_intAddSmulSubalgebra (O : NumberFieldOrder K) {m : ℕ} (hm : m ≠ 0)
    {u : O.toSubalgebraˣ}
    (hu : ((u : O.toSubalgebra) : K) ∈ intAddSmulSubalgebra O m) (n : ℤ) :
    (((u ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈ intAddSmulSubalgebra O m := by
  induction n using Int.induction_on with
  | zero => exact ⟨1, 0, O.toSubalgebra.zero_mem, by simp⟩
  | succ k ih =>
      rw [_root_.zpow_add_one, Units.val_mul, Subalgebra.coe_mul]
      exact (intAddSmulSubalgebra O m).mul_mem ih hu
  | pred k ih =>
      rw [_root_.zpow_sub_one, Units.val_mul, Subalgebra.coe_mul]
      exact (intAddSmulSubalgebra O m).mul_mem ih
        (inv_mem_intAddSmulSubalgebra_of_unit O hm hu)

lemma int_subgroup_mem_iff_min_dvd {H : ℤ → Prop} (h0 : H 0)
    (hadd : ∀ x y, H x → H y → H (x + y)) (hneg : ∀ x, H x → H (-x))
    {N₀ : ℕ} (hN₀ : 1 ≤ N₀ ∧ H N₀) :
    ∃ l₁ : ℕ, 1 ≤ l₁ ∧ H l₁ ∧ (∀ k : ℕ, 1 ≤ k → k < l₁ → ¬ H k) ∧
      ∀ n : ℤ, H n ↔ (l₁ : ℤ) ∣ n := by
  classical
  have hex : ∃ l : ℕ, 1 ≤ l ∧ H l := ⟨N₀, hN₀⟩
  let l₁ := Nat.find hex
  have hl₁_spec := Nat.find_spec hex
  have hl₁_min : ∀ k : ℕ, 1 ≤ k → k < l₁ → ¬ H k := fun k hk1 hklt hHk ↦
    Nat.find_min hex hklt ⟨hk1, hHk⟩
  have hsmul : ∀ q : ℤ, H ((l₁ : ℤ) * q) := fun q ↦ by
    have hzpow : ∀ k : ℕ, H ((l₁ : ℤ) * k) := fun k ↦ by
      induction k with
      | zero => simpa using h0
      | succ k ih =>
        rw [Nat.cast_succ, mul_add, mul_one]; exact hadd _ _ ih hl₁_spec.2
    rcases Int.natAbs_eq q with hq | hq
    · rw [hq]; exact hzpow q.natAbs
    · rw [hq, show (l₁ : ℤ) * -(q.natAbs : ℤ) = -((l₁ : ℤ) * q.natAbs) by ring]
      exact hneg _ (hzpow q.natAbs)
  refine ⟨l₁, hl₁_spec.1, hl₁_spec.2, hl₁_min, fun n ↦ ⟨fun hn ↦ ?_, ?_⟩⟩
  · let q : ℤ := n / (l₁ : ℤ); let r : ℕ := (n % (l₁ : ℤ)).toNat
    have hr0 : (0 : ℤ) ≤ n % (l₁ : ℤ) :=
      Int.emod_nonneg n (by exact_mod_cast (by omega : l₁ ≠ 0))
    have hrlt : n % (l₁ : ℤ) < l₁ :=
      Int.emod_lt_of_pos n (by exact_mod_cast (by omega : 0 < l₁))
    have hrem_eq : (r : ℤ) = n % (l₁ : ℤ) := Int.toNat_of_nonneg hr0
    have hn_eq : n = (l₁ : ℤ) * q + r := by
      have := Int.mul_ediv_add_emod n (l₁ : ℤ); linarith
    have hr_mem : H r := by
      rw [show (r : ℤ) = n + -((l₁ : ℤ) * q) by linarith]
      exact hadd _ _ hn (hneg _ (hsmul q))
    have hr_zero : r = 0 := by
      by_contra hr_ne
      exact hl₁_min r (Nat.one_le_iff_ne_zero.mpr hr_ne) (by omega) hr_mem
    refine ⟨q, ?_⟩; rw [hn_eq, hr_zero]; simp
  · rintro ⟨q, rfl⟩; exact hsmul q

end CongruenceHelpers
end Papers.arxiv_2502_12754
