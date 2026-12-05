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

public import Papers.arxiv_2502_12754.SuborderCongruence

import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.RingTheory.Polynomial.Monic.Irreducible

/-!
# Polynomial Congruence Transfer and Universal $(2, 3, 5)$ Cubic Orders

Under standard Lean axioms, this module formalizes the polynomial transfer machinery and universal
orders needed for Proposition 4.3 (`prop:suborder`) and Section 5.1 (`arXiv:2502.12754`):

1. **Polynomial congruence transfer (`aeval_mem_intAddSmulSubalgebra_iff_of_poly_sub`)**:
   monogenic cubic orders whose defining polynomials agree modulo $M$ share identical integer
   polynomial membership in $\mathbb{Z} + M \mathcal{O}$.
2. **Universal cubic orders ($X^3 - X^2 - 1$ and $X(X - 1)^2 - 1$)**: exact unit periods at
   $(p_1, p_2, p_3) = (2, 3, 5)$ giving $(l_1, l_2, l_3) = (7, 8, 24)$ and
   $(j_1, j_2, j_3) = (1, 1, 1)$.

## Formalization Notes

- **Section 5.1 (line 936, `arXiv:2502.12754`)**: The prose writes "$l_3 = 1$" as a typo for
  "$j_3 = 1$", while Equation (`\ref{eq:defi_of_L}`, line 949) and line 939 use
  $(l_1, l_2, l_3) = (7, 8, 24)$.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_12754

open Module NumberField Polynomial
open TauCeti.GlobalNumberFields

/-! ### 1. Polynomial congruence transfer and unit congruence helpers -/

section PolyTransfer

/-- In a characteristic-zero field, if a monic cubic `f : ℤ[X]` is irreducible over `ℚ` and
annihilates `θ`, then `1, θ, θ ^ 2` are `ℚ`-linearly independent. -/
theorem linearIndependent_one_root_sq_deg3 {K : Type*} [Field K] [CharZero K]
    {f : ℤ[X]} (hf_mon : f.Monic) (hf_deg : f.natDegree = 3)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) {θ : K} (haeval : aeval θ f = 0) :
    LinearIndependent ℚ ![1, θ, θ ^ 2] := by
  rw [Fintype.linearIndependent_iff]
  intro q hq
  let P : ℚ[X] := C (q 0) + C (q 1) * X + C (q 2) * X ^ 2
  have hP0 : aeval θ P = 0 := by
    rw [Fin.sum_univ_three] at hq
    simpa [P, Algebra.smul_def] using hq
  have hmin : minpoly ℚ θ = f.map (algebraMap ℤ ℚ) :=
    (minpoly.eq_of_irreducible_of_monic (by simpa using hirr)
      (by rwa [Polynomial.aeval_map_algebraMap]) (hf_mon.map _)).symm
  have hdvd : minpoly ℚ θ ∣ P := minpoly.dvd ℚ θ hP0
  have hP_zero : P = 0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd (by
    rw [hmin, hf_mon.natDegree_map, hf_deg]
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt
      (lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt
        (by simp) (by compute_degree!)))
      (by compute_degree!)))
  have hcoeff (i : Fin 3) : P.coeff i = 0 := by rw [hP_zero, Polynomial.coeff_zero]
  intro i; fin_cases i
  · simpa [P] using hcoeff 0
  · simpa [P] using hcoeff 1
  · simpa [P] using hcoeff 2

/-- In a monogenic cubic order $\mathcal{O} = \mathbb{Z}[\theta]$, an integer combination
$c_0 + c_1 \theta + c_2 \theta^2$ lies in $\mathbb{Z} + M \mathcal{O}$ iff $M \mid c_1$ and
$M \mid c_2$. -/
theorem mem_intAddSmulSubalgebra_cubic_basis_iff {K : Type*} [Field K] [NumberField K]
    {f : ℤ[X]} (hf_mon : f.Monic) {θ : K} (hint : IsIntegral ℤ θ)
    (hgen : Algebra.adjoin ℚ ({θ} : Set K) = ⊤) (hlind : LinearIndependent ℚ ![1, θ, θ ^ 2])
    (haeval : aeval θ f = 0) (hf_deg : f.natDegree = 3) (M : ℕ) (c₀ c₁ c₂ : ℤ) :
    (c₀ : K) + (c₁ : K) * θ + (c₂ : K) * θ ^ 2 ∈
        intAddSmulSubalgebra (monogenicOrder θ hint hgen) M ↔
      (M : ℤ) ∣ c₁ ∧ (M : ℤ) ∣ c₂ := by
  refine ⟨dvd_coeffs_of_cubic_basis_mem_intAddSmul hf_mon hint hgen hlind haeval hf_deg, ?_⟩
  rintro ⟨⟨k₁, rfl⟩, ⟨k₂, rfl⟩⟩
  let O := monogenicOrder θ hint hgen
  have hθ : θ ∈ O.toSubalgebra := by
    dsimp [O]; rw [monogenicOrder_toSubalgebra]; exact Algebra.self_mem_adjoin_singleton ℤ θ
  refine (mem_intAddSmulSubalgebra_iff O M).mpr ⟨c₀, (k₁ : K) * θ + (k₂ : K) * θ ^ 2,
    O.toSubalgebra.add_mem
      (O.toSubalgebra.mul_mem (O.toSubalgebra.intCast_mem k₁) hθ)
      (O.toSubalgebra.mul_mem (O.toSubalgebra.intCast_mem k₂) (O.toSubalgebra.pow_mem hθ 2)),
    ?_⟩
  push_cast; ring

private lemma aeval_poly_lt_three {K' : Type*} [Field K'] {R : ℤ[X]} (hR : R.natDegree < 3)
    (x : K') :
    aeval x R = ((R.coeff 0 : ℤ) : K') + ((R.coeff 1 : ℤ) : K') * x +
      ((R.coeff 2 : ℤ) : K') * x ^ 2 := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_of_lt_of_le hR (le_refl 3)),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, pow_one]; ring

/-- Congruence transfer between monogenic cubic orders whose defining polynomials agree modulo
$M$: for every $P \in \mathbb{Z}[X]$, $P(\alpha) \in \mathbb{Z} + M \mathbb{Z}[\alpha] \iff
P(\theta) \in \mathbb{Z} + M \mathbb{Z}[\theta]$. -/
theorem aeval_mem_intAddSmulSubalgebra_iff_of_poly_sub
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    {f g : ℤ[X]} (hf_mon : f.Monic) (hg_mon : g.Monic)
    (hf_deg : f.natDegree = 3) (hg_deg : g.natDegree = 3)
    {M : ℕ} {H : ℤ[X]} (hsub : f - g = C (M : ℤ) * H)
    {α : K} (hintα : IsIntegral ℤ α) (hgenα : Algebra.adjoin ℚ ({α} : Set K) = ⊤)
    (hlindα : LinearIndependent ℚ ![1, α, α ^ 2]) (haevalα : aeval α f = 0)
    {θ : L} (hintθ : IsIntegral ℤ θ) (hgenθ : Algebra.adjoin ℚ ({θ} : Set L) = ⊤)
    (hlindθ : LinearIndependent ℚ ![1, θ, θ ^ 2]) (haevalθ : aeval θ g = 0)
    (P : ℤ[X]) :
    aeval α P ∈ intAddSmulSubalgebra (monogenicOrder α hintα hgenα) M ↔
      aeval θ P ∈ intAddSmulSubalgebra (monogenicOrder θ hintθ hgenθ) M := by
  let R := P %ₘ g; let Q := P /ₘ g
  have hdiv : R + g * Q = P := Polynomial.modByMonic_add_div P g
  have hR_lt : R.natDegree < 3 := by
    by_cases hR0 : R = 0
    · simp [hR0]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hR0).mpr (lt_of_lt_of_le
        (Polynomial.degree_modByMonic_lt P hg_mon) (hg_deg ▸ Polynomial.degree_le_natDegree))
  have hθ_eq : aeval θ P = aeval θ R := by
    rw [← hdiv, map_add, map_mul, haevalθ, zero_mul, add_zero]
  have hα_sub : aeval α P - aeval α R ∈
      intAddSmulSubalgebra (monogenicOrder α hintα hgenα) M := by
    have hg_eq : g = f - C (M : ℤ) * H := by linear_combination -hsub
    have hdiff : aeval α P - aeval α R =
        ((0 : ℤ) : K) + (M : K) * (-aeval α (H * Q)) := by
      calc aeval α P - aeval α R = aeval α g * aeval α Q := by
            rw [← hdiv, map_add, map_mul]; ring
        _ = (aeval α f - (M : K) * aeval α H) * aeval α Q := by
            rw [hg_eq, map_sub, map_mul, aeval_C]; simp
        _ = ((0 : ℤ) : K) + (M : K) * (-aeval α (H * Q)) := by
            rw [haevalα, zero_sub, map_mul]; ring
    have hmemHQ : -aeval α (H * Q) ∈ (monogenicOrder α hintα hgenα).toSubalgebra := by
      rw [monogenicOrder_toSubalgebra]
      exact (Algebra.adjoin ℤ ({α} : Set K)).neg_mem
        (by rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨H * Q, rfl⟩)
    exact (mem_intAddSmulSubalgebra_iff (monogenicOrder α hintα hgenα) M).mpr
      ⟨0, -aeval α (H * Q), hmemHQ, hdiff⟩
  have hα_iff : aeval α P ∈ intAddSmulSubalgebra (monogenicOrder α hintα hgenα) M ↔
      aeval α R ∈ intAddSmulSubalgebra (monogenicOrder α hintα hgenα) M := by
    let S := intAddSmulSubalgebra (monogenicOrder α hintα hgenα) M
    refine ⟨fun hP ↦ ?_, fun hR ↦ ?_⟩
    · have h : aeval α P - (aeval α P - aeval α R) ∈ S := S.sub_mem hP hα_sub
      rwa [sub_sub_cancel] at h
    · have h : aeval α R + (aeval α P - aeval α R) ∈ S := S.add_mem hR hα_sub
      rwa [add_sub_cancel] at h
  rw [hα_iff, hθ_eq, aeval_poly_lt_three hR_lt α, aeval_poly_lt_three hR_lt θ,
    mem_intAddSmulSubalgebra_cubic_basis_iff hf_mon hintα hgenα hlindα haevalα hf_deg,
    mem_intAddSmulSubalgebra_cubic_basis_iff hg_mon hintθ hgenθ hlindθ haevalθ hg_deg]

/-- Two elements of `O` congruent modulo `M * O` have equivalent membership in `ℤ + M * O`. -/
theorem mem_intAddSmulSubalgebra_iff_of_sub_mem_ideal {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) (M : ℕ) {x y : O.toSubalgebra}
    (hxy : x - y ∈ Ideal.span {((M : ℤ) : O.toSubalgebra)}) :
    (x : K) ∈ intAddSmulSubalgebra O M ↔ (y : K) ∈ intAddSmulSubalgebra O M := by
  rcases Ideal.mem_span_singleton.mp hxy with ⟨z, hz⟩
  have hdiff : (x : K) - (y : K) ∈ intAddSmulSubalgebra O M := by
    refine (mem_intAddSmulSubalgebra_iff O M).mpr ⟨0, z.1, z.2, ?_⟩
    have hcoe := congrArg (Subtype.val : O.toSubalgebra → K) hz
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Int.cast_natCast,
      Int.cast_zero, zero_add] at hcoe ⊢
    exact hcoe
  refine ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩
  · have := (intAddSmulSubalgebra O M).sub_mem hx hdiff; simpa using this
  · have := (intAddSmulSubalgebra O M).add_mem hy hdiff; simpa using this

/-- If units `u, v ∈ Oˣ` are congruent modulo `M * O`, then `u ^ n ≡ v ^ n (mod M * O)`. -/
theorem unit_zpow_sub_mem_ideal {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) (M : ℕ) {u v : O.toSubalgebraˣ}
    (huv : (u : O.toSubalgebra) - (v : O.toSubalgebra) ∈
      Ideal.span {((M : ℤ) : O.toSubalgebra)})
    (n : ℤ) :
    ((u ^ n : O.toSubalgebraˣ) : O.toSubalgebra) -
      ((v ^ n : O.toSubalgebraˣ) : O.toSubalgebra) ∈ Ideal.span {((M : ℤ) : O.toSubalgebra)} := by
  let I : Ideal O.toSubalgebra := Ideal.span {((M : ℤ) : O.toSubalgebra)}
  let q := Ideal.Quotient.mk I
  have hq : q (u : O.toSubalgebra) = q (v : O.toSubalgebra) := Ideal.Quotient.eq.mpr huv
  have hqu : Units.map q.toMonoidHom u = Units.map q.toMonoidHom v := Units.ext hq
  have hqn := congrArg
    (fun g : (O.toSubalgebra ⧸ I)ˣ ↦ (g : O.toSubalgebra ⧸ I)) (congrArg (· ^ n) hqu)
  rw [← map_zpow, ← map_zpow] at hqn
  exact Ideal.Quotient.eq.mp hqn

/-- When `b₁ ≡ b₂ (mod M * O)`, `b₁ ^ m * b₂ ^ n ∈ ℤ + M * O` iff `b₁ ^ (m + n) ∈ ℤ + M * O`. -/
theorem zpow_prod_mem_intAddSmul_iff_add {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) (M : ℕ) {b₁ b₂ : O.toSubalgebraˣ}
    (hb : (b₁ : O.toSubalgebra) - (b₂ : O.toSubalgebra) ∈
      Ideal.span {((M : ℤ) : O.toSubalgebra)})
    (m n : ℤ) :
    (((b₁ ^ m * b₂ ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈ intAddSmulSubalgebra O M ↔
      (((b₁ ^ (m + n) : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
        intAddSmulSubalgebra O M := by
  let I : Ideal O.toSubalgebra := Ideal.span {((M : ℤ) : O.toSubalgebra)}
  have hn := I.neg_mem (unit_zpow_sub_mem_ideal O M hb n)
  have hmul : ((b₁ ^ m : O.toSubalgebraˣ) : O.toSubalgebra) *
      -(((b₁ ^ n : O.toSubalgebraˣ) : O.toSubalgebra) -
        ((b₂ ^ n : O.toSubalgebraˣ) : O.toSubalgebra)) ∈ I :=
    I.mul_mem_left _ hn
  refine mem_intAddSmulSubalgebra_iff_of_sub_mem_ideal O M ?_
  convert hmul using 1
  rw [_root_.zpow_add]
  simp only [Units.val_mul]
  ring

/-- When `b₁ * b₂ * b₃ = 1` and `b₁ ≡ b₃ (mod M * O)`, `b₁ ^ m * b₂ ^ n ∈ ℤ + M * O` iff
`b₁ ^ (m - 2 * n) ∈ ℤ + M * O`. -/
theorem zpow_prod_mem_intAddSmul_iff_sub_two {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) (M : ℕ) {b₁ b₂ b₃ : O.toSubalgebraˣ} (hprod : b₁ * b₂ * b₃ = 1)
    (hb : (b₁ : O.toSubalgebra) - (b₃ : O.toSubalgebra) ∈
      Ideal.span {((M : ℤ) : O.toSubalgebra)})
    (m n : ℤ) :
    (((b₁ ^ m * b₂ ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈ intAddSmulSubalgebra O M ↔
      (((b₁ ^ (m - 2 * n) : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
        intAddSmulSubalgebra O M := by
  let I : Ideal O.toSubalgebra := Ideal.span {((M : ℤ) : O.toSubalgebra)}
  let q := Ideal.Quotient.mk I
  have h13 : Units.map q.toMonoidHom b₁ = Units.map q.toMonoidHom b₃ :=
    Units.ext (Ideal.Quotient.eq.mpr hb)
  have hqprod := congrArg (Units.map q.toMonoidHom) hprod
  rw [map_mul, map_mul, map_one, ← h13] at hqprod
  have hq2 : Units.map q.toMonoidHom b₂ = (Units.map q.toMonoidHom b₁) ^ (-(2 : ℤ)) := by
    apply eq_inv_of_mul_eq_one_left
    rw [pow_succ, pow_one]
    calc (Units.map q.toMonoidHom b₂) *
          (Units.map q.toMonoidHom b₁ * Units.map q.toMonoidHom b₁)
        = Units.map q.toMonoidHom b₁ * Units.map q.toMonoidHom b₂ *
            Units.map q.toMonoidHom b₁ := by ac_rfl
      _ = 1 := hqprod
  have hpow : Units.map q.toMonoidHom (b₁ ^ m * b₂ ^ n) =
      Units.map q.toMonoidHom (b₁ ^ (m - 2 * n)) := by
    rw [map_mul, map_zpow, map_zpow, hq2, ← _root_.zpow_mul, ← _root_.zpow_add,
      show m + -(2 : ℤ) * n = m - 2 * n by ring, ← map_zpow]
  have hqeq := congrArg (fun g : (O.toSubalgebra ⧸ I)ˣ ↦ (g : O.toSubalgebra ⧸ I)) hpow
  exact mem_intAddSmulSubalgebra_iff_of_sub_mem_ideal O M (Ideal.Quotient.eq.mp hqeq)

/-- Two inversion-closed predicates on `ℤ` that agree on `ℕ` agree everywhere. -/
theorem int_subgroup_eq_of_nat_eq {H₁ H₂ : ℤ → Prop}
    (h1neg : ∀ n, H₁ n → H₁ (-n)) (h2neg : ∀ n, H₂ n → H₂ (-n))
    (hnat : ∀ k : ℕ, H₁ (k : ℤ) ↔ H₂ (k : ℤ)) (n : ℤ) : H₁ n ↔ H₂ n := by
  rcases Int.natAbs_eq n with h | h
  · rw [h]; exact hnat n.natAbs
  · rw [h]; exact ⟨fun hx ↦ by
      have := h2neg _ ((hnat n.natAbs).mp (by simpa using h1neg _ hx)); simpa using this,
      fun hx ↦ by
      have := h1neg _ ((hnat n.natAbs).mpr (by simpa using h2neg _ hx)); simpa using this⟩

/-- Cast of a natural-number `zpow` of an order unit equals its `ℕ`-power in `K`. -/
private lemma int_cast_zpow_eq_nat_pow {K : Type*} [Field K] [NumberField K]
    {O : NumberFieldOrder K} (u : O.toSubalgebraˣ) (k : ℕ) :
    (((u ^ (k : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : K) =
      ((u : O.toSubalgebra) : K) ^ k := by
  rw [zpow_natCast, Units.val_pow_eq_pow_val, Subalgebra.coe_pow]

end PolyTransfer

/-! ### 2. Universal cubic orders $X^3 - X^2 - 1$ and $X(X - 1)^2 - 1$ -/

section UniversalOrders

/-- The first universal cubic polynomial $X^3 - X^2 - 1 \in \mathbb{Z}[X]$
(Section 5.1, lines 928–933). -/
def univ1Poly : ℤ[X] := X ^ 3 - X ^ 2 - 1
theorem univ1Poly_def : univ1Poly = X ^ 3 - X ^ 2 - 1 := by rw [univ1Poly]
theorem monic_univ1Poly : univ1Poly.Monic := by rw [univ1Poly_def]; monicity!
theorem natDegree_univ1Poly : univ1Poly.natDegree = 3 := by
  rw [univ1Poly_def]; compute_degree!
theorem irreducible_univ1Poly_rat :
    Irreducible (univ1Poly.map (Int.castRingHom ℚ)) := by
  simpa using Monic.irreducible_map_of_natDegree_eq_three (K := ℚ)
    monic_univ1Poly natDegree_univ1Poly fun m hm ↦ by
      rw [univ1Poly_def] at hm; simp only [eval_sub, eval_pow, eval_X, eval_one] at hm
      have hd := Int.eq_one_or_neg_one_of_mul_eq_one
        (show m * (m ^ 2 - m) = 1 by linear_combination hm)
      rcases hd with rfl | rfl <;> norm_num at hm

/-- Number field $\mathbb{Q}[X] / (X^3 - X^2 - 1)$. -/
def Univ1Field : Type := AdjoinRoot (univ1Poly.map (Int.castRingHom ℚ))
instance instFieldUniv1Field : Field Univ1Field :=
  let _ : Fact (Irreducible (univ1Poly.map (Int.castRingHom ℚ))) := ⟨irreducible_univ1Poly_rat⟩
  inferInstanceAs (Field (AdjoinRoot (univ1Poly.map (Int.castRingHom ℚ))))
instance instCharZeroUniv1Field : CharZero Univ1Field :=
  let _ : Fact (Irreducible (univ1Poly.map (Int.castRingHom ℚ))) := ⟨irreducible_univ1Poly_rat⟩
  inferInstanceAs (CharZero (AdjoinRoot (univ1Poly.map (Int.castRingHom ℚ))))
private def univ1AlgEquiv :
    AdjoinRoot (univ1Poly.map (Int.castRingHom ℚ)) ≃ₐ[ℚ] Univ1Field :=
  let _ : Fact (Irreducible (univ1Poly.map (Int.castRingHom ℚ))) := ⟨irreducible_univ1Poly_rat⟩
  { RingEquiv.refl _ with commutes' := fun q ↦ RingHom.congr_fun rfl q }
instance instNumberFieldUniv1Field : NumberField Univ1Field :=
  have : Module.Finite ℚ (AdjoinRoot (univ1Poly.map (Int.castRingHom ℚ))) :=
    (AdjoinRoot.powerBasis irreducible_univ1Poly_rat.ne_zero).finite
  have : FiniteDimensional ℚ Univ1Field := Module.Finite.equiv univ1AlgEquiv.toLinearEquiv
  ⟨⟩

/-- Distinguished generator of `Univ1Field`. -/
def univ1Root : Univ1Field :=
  univ1AlgEquiv (AdjoinRoot.root (univ1Poly.map (Int.castRingHom ℚ)))
private lemma univ1Root_aevalℚ : aeval univ1Root (univ1Poly.map (algebraMap ℤ ℚ)) = 0 := by
  dsimp [univ1Root]; rw [Polynomial.aeval_algHom_apply]
  simp [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
theorem univ1Root_aeval : aeval univ1Root univ1Poly = 0 := by
  have h := univ1Root_aevalℚ
  rwa [Polynomial.aeval_map_algebraMap] at h
theorem isIntegral_univ1Root : IsIntegral ℤ univ1Root :=
  ⟨univ1Poly, monic_univ1Poly, univ1Root_aeval⟩
theorem adjoin_rat_univ1Root : Algebra.adjoin ℚ ({univ1Root} : Set Univ1Field) = ⊤ := by
  let pb := AdjoinRoot.powerBasis irreducible_univ1Poly_rat.ne_zero
  rw [eq_top_iff]; intro x _
  have himg : univ1AlgEquiv (univ1AlgEquiv.symm x) ∈
      (Algebra.adjoin ℚ ({pb.gen} : Set _)).map univ1AlgEquiv.toAlgHom :=
    Subalgebra.mem_map.mpr ⟨univ1AlgEquiv.symm x, by rw [pb.adjoin_gen_eq_top]; trivial, rfl⟩
  rwa [univ1AlgEquiv.apply_symm_apply, AlgHom.map_adjoin, Set.image_singleton,
    AdjoinRoot.powerBasis_gen] at himg
theorem hlind_univ1Root : LinearIndependent ℚ ![1, univ1Root, univ1Root ^ 2] :=
  linearIndependent_one_root_sq_deg3 monic_univ1Poly natDegree_univ1Poly
    irreducible_univ1Poly_rat univ1Root_aeval
private lemma univ1Root_cube : univ1Root ^ 3 = univ1Root ^ 2 + 1 := by
  have h := univ1Root_aeval; rw [univ1Poly_def] at h
  simp only [map_sub, map_pow, aeval_X, map_one] at h; linear_combination h
/-- Monogenic order $\mathbb{Z}[\theta] \subset \mathbb{Q}[X]/(X^3 - X^2 - 1)$. -/
def univ1Order : NumberFieldOrder Univ1Field :=
  monogenicOrder univ1Root isIntegral_univ1Root adjoin_rat_univ1Root
@[simp] theorem univ1Order_toSubalgebra :
    univ1Order.toSubalgebra = Algebra.adjoin ℤ ({univ1Root} : Set Univ1Field) := by
  rw [univ1Order, monogenicOrder_toSubalgebra]
private lemma univ1Root_mem_order : univ1Root ∈ univ1Order.toSubalgebra := by
  dsimp [univ1Order]; rw [monogenicOrder_toSubalgebra]; exact Algebra.self_mem_adjoin_singleton ℤ _
/-- Fundamental universal unit $\theta \in \mathbb{Z}[\theta]^\times$. -/
def univ1Unit : univ1Order.toSubalgebraˣ :=
  let θO : univ1Order.toSubalgebra := ⟨univ1Root, univ1Root_mem_order⟩
  ⟨θO, θO ^ 2 - θO,
    Subtype.ext (by
      change univ1Root * (univ1Root ^ 2 - univ1Root) = 1
      linear_combination univ1Root_cube),
    Subtype.ext (by
      change (univ1Root ^ 2 - univ1Root) * univ1Root = 1
      linear_combination univ1Root_cube)⟩
@[simp] theorem univ1Unit_coe :
    ((univ1Unit : univ1Order.toSubalgebra) : Univ1Field) = univ1Root := by
  rfl
private lemma univ1Unit_non_torsion : univ1Unit ∉ CommGroup.torsion univ1Order.toSubalgebraˣ := by
  let fR : ℝ → ℝ := fun x ↦ x ^ 3 - x ^ 2 - 1
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2)
    ((by fun_prop : Continuous fR).continuousOn.mono (Set.subset_univ _))
    (⟨by dsimp [fR]; norm_num, by dsimp [fR]; norm_num⟩ : (0 : ℝ) ∈ Set.Ioo (fR 1) (fR 2))
  let σ : Univ1Field →+* ℝ :=
    (AdjoinRoot.lift (algebraMap ℚ ℝ) r (by
      rw [Polynomial.eval₂_map,
        show (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℝ from rfl,
        ← aeval_def, univ1Poly_def]
      simpa [fR] using hr0)).comp univ1AlgEquiv.symm.toAlgHom.toRingHom
  have hσθ : σ univ1Root = r := by simp [σ, univ1Root]
  intro htor
  rcases isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion _).mp htor) with ⟨k, hk, hpow⟩
  have hcoe : σ (((univ1Unit ^ k : univ1Order.toSubalgebraˣ) : univ1Order.toSubalgebra) :
      Univ1Field) = 1 := by rw [hpow]; simp
  rw [Units.val_pow_eq_pow_val, Subalgebra.coe_pow, map_pow] at hcoe
  change (σ univ1Root) ^ k = 1 at hcoe; rw [hσθ] at hcoe
  linarith [one_lt_pow₀ hr.1 hk.ne']

private def step1 (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (t.2.2, t.1, t.2.1 + t.2.2)
private def step1Mod (m : ℤ) (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (t.2.2 % m, t.1 % m, (t.2.1 + t.2.2) % m)

private lemma univ1Unit_pow_eq_triple (k : ℕ) :
    let t := step1^[k] (1, 0, 0)
    (univ1Root ^ k : Univ1Field) = (t.1 : Univ1Field) + (t.2.1 : Univ1Field) * univ1Root +
      (t.2.2 : Univ1Field) * univ1Root ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      set t := step1^[k] (1, 0, 0)
      change univ1Root ^ (k + 1) = (t.2.2 : Univ1Field) + (t.1 : Univ1Field) * univ1Root +
        ((t.2.1 + t.2.2 : ℤ) : Univ1Field) * univ1Root ^ 2
      rw [pow_succ, ih]; push_cast; linear_combination t.2.2 * univ1Root_cube

private lemma step1Mod_eq (m : ℤ) (k : ℕ) :
    let t := step1^[k] (1, 0, 0); let u := (step1Mod m)^[k] (1 % m, 0, 0)
    t.1 % m = u.1 ∧ t.2.1 % m = u.2.1 ∧ t.2.2 % m = u.2.2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rcases ih with ⟨h0, h1, h2⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      dsimp only [step1, step1Mod]
      exact ⟨by rw [← h2, Int.emod_emod], by rw [← h0, Int.emod_emod],
        by rw [Int.add_emod, h1, h2]⟩

private lemma univ1Unit_pow_mem_iff_step1Mod {M : ℕ} (k : ℕ) :
    (univ1Root ^ k : Univ1Field) ∈ intAddSmulSubalgebra univ1Order M ↔
      ((step1Mod M)^[k] (1 % M, 0, 0)).2 = (0, 0) := by
  rw [univ1Unit_pow_eq_triple k]
  change _ ∈ intAddSmulSubalgebra
    (monogenicOrder univ1Root isIntegral_univ1Root adjoin_rat_univ1Root) M ↔ _
  rw [mem_intAddSmulSubalgebra_cubic_basis_iff monic_univ1Poly isIntegral_univ1Root
    adjoin_rat_univ1Root hlind_univ1Root univ1Root_aeval natDegree_univ1Poly]
  obtain ⟨_, h1, h2⟩ := step1Mod_eq M k
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, h1, h2, Prod.ext_iff]

/-- Exact $2$-adic period of `univ1Unit`: $l_1 = 7$, $j_1 = 1$. -/
theorem univ1Unit_period_two (c : ℕ) (hc : 1 ≤ c) (n : ℤ) :
    (((univ1Unit ^ n : univ1Order.toSubalgebraˣ) : univ1Order.toSubalgebra) : Univ1Field) ∈
      intAddSmulSubalgebra univ1Order (2 ^ c) ↔ ((7 * 2 ^ (c - 1) : ℕ) : ℤ) ∣ n := by
  obtain ⟨l₁, hl₁, hmin, hcond⟩ :=
    unit_pow_mem_intAddSmulOrder_two_pow univ1Order univ1Unit_non_torsion
  have h1_6 : ∀ k ∈ Finset.Ico 1 7, ((step1Mod 2)^[k] (1 % 2, 0, 0)).2 ≠ (0, 0) := by decide
  have h7_mod2 : ((step1Mod 2)^[7] (1 % 2, 0, 0)).2 = (0, 0) := by decide
  have h7_mod4 : ((step1Mod 4)^[7] (1 % 4, 0, 0)).2 ≠ (0, 0) := by decide
  have h14_mod8 : ((step1Mod 8)^[14] (1 % 8, 0, 0)).2 ≠ (0, 0) := by decide
  have hl₁_dvd : (l₁ : ℤ) ∣ 7 := (hmin 7).mp (by
    rw [show (7 : ℤ) = (7 : ℕ) by rfl, int_cast_zpow_eq_nat_pow]
    exact (univ1Unit_pow_mem_iff_step1Mod 7).mpr h7_mod2)
  have hl₁_le : l₁ ≤ 7 := Int.ofNat_le.mp (Int.le_of_dvd (by decide) hl₁_dvd)
  have hl₁_7 : l₁ = 7 := by
    by_contra hne
    have hmem : ((step1Mod 2)^[l₁] (1 % 2, 0, 0)).2 = (0, 0) :=
      (univ1Unit_pow_mem_iff_step1Mod l₁).mp (by
        change ((univ1Unit : univ1Order.toSubalgebra) : Univ1Field) ^ l₁ ∈ _
        rw [← int_cast_zpow_eq_nat_pow]; exact (hmin l₁).mpr dvd_rfl)
    exact absurd hmem (h1_6 l₁ (Finset.mem_Ico.mpr ⟨hl₁, by omega⟩))
  subst hl₁_7
  have h8 : (((univ1Unit ^ ((2 * 7 : ℕ) : ℤ) : univ1Order.toSubalgebraˣ) :
      univ1Order.toSubalgebra) : Univ1Field) ∉ intAddSmulSubalgebra univ1Order 8 := by
    rw [int_cast_zpow_eq_nat_pow]
    exact fun h ↦ h14_mod8 ((univ1Unit_pow_mem_iff_step1Mod 14).mp h)
  obtain ⟨l₂, hl₂, hiff⟩ := hcond (Or.inr h8)
  have h7_not4 : (((univ1Unit ^ (7 : ℤ) : univ1Order.toSubalgebraˣ) :
      univ1Order.toSubalgebra) : Univ1Field) ∉ intAddSmulSubalgebra univ1Order 4 := by
    rw [show (7 : ℤ) = (7 : ℕ) by rfl, int_cast_zpow_eq_nat_pow]
    exact fun h ↦ h7_mod4 ((univ1Unit_pow_mem_iff_step1Mod 7).mp h)
  have hl₂_1 : l₂ = 1 := by
    by_contra hne
    have hge : 2 ≤ l₂ := by omega
    have h7mem : ((7 * 2 ^ (2 - l₂) : ℕ) : ℤ) ∣ 7 := by
      rw [Nat.sub_eq_zero_of_le hge, pow_zero, mul_one]; exact dvd_rfl
    exact h7_not4 ((hiff 2 (by decide) 7).mpr h7mem)
  subst hl₂_1; exact hiff c hc n

/-- Exact $3$-adic period of `univ1Unit`: $l_2 = 8$, $j_2 = 1$. -/
theorem univ1Unit_period_three (d : ℕ) (hd : 1 ≤ d) (n : ℤ) :
    (((univ1Unit ^ n : univ1Order.toSubalgebraˣ) : univ1Order.toSubalgebra) : Univ1Field) ∈
      intAddSmulSubalgebra univ1Order (3 ^ d) ↔ ((8 * 3 ^ (d - 1) : ℕ) : ℤ) ∣ n := by
  obtain ⟨l₁, l₂, hl₁, hl₂, hiff⟩ := unit_pow_mem_intAddSmulOrder_prime_pow_of_odd
    univ1Order univ1Unit_non_torsion (by decide : Nat.Prime 3) (by decide)
  have h1_7 : ∀ k ∈ Finset.Ico 1 8, ((step1Mod 3)^[k] (1 % 3, 0, 0)).2 ≠ (0, 0) := by decide
  have h8_mod3 : ((step1Mod 3)^[8] (1 % 3, 0, 0)).2 = (0, 0) := by decide
  have h8_mod9 : ((step1Mod 9)^[8] (1 % 9, 0, 0)).2 ≠ (0, 0) := by decide
  have hl₁_dvd : (l₁ : ℤ) ∣ 8 := by
    have h := (hiff 1 (le_refl 1) 8).mp (by
      rw [show (8 : ℤ) = (8 : ℕ) by rfl, int_cast_zpow_eq_nat_pow]
      exact (univ1Unit_pow_mem_iff_step1Mod 8).mpr h8_mod3)
    rwa [Nat.sub_eq_zero_of_le hl₂, pow_zero, mul_one] at h
  have hl₁_le : l₁ ≤ 8 := Int.ofNat_le.mp (Int.le_of_dvd (by decide) hl₁_dvd)
  have hl₁_8 : l₁ = 8 := by
    by_contra hne
    have hmem : ((step1Mod 3)^[l₁] (1 % 3, 0, 0)).2 = (0, 0) :=
      (univ1Unit_pow_mem_iff_step1Mod l₁).mp (by
        change ((univ1Unit : univ1Order.toSubalgebra) : Univ1Field) ^ l₁ ∈ _
        rw [← int_cast_zpow_eq_nat_pow]
        exact (hiff 1 (le_refl 1) l₁).mpr
          (by rw [Nat.sub_eq_zero_of_le hl₂, pow_zero, mul_one]))
    exact absurd hmem (h1_7 l₁ (Finset.mem_Ico.mpr ⟨hl₁, by omega⟩))
  subst hl₁_8
  have h8_not9 : (((univ1Unit ^ (8 : ℤ) : univ1Order.toSubalgebraˣ) :
      univ1Order.toSubalgebra) : Univ1Field) ∉ intAddSmulSubalgebra univ1Order 9 := by
    rw [show (8 : ℤ) = (8 : ℕ) by rfl, int_cast_zpow_eq_nat_pow]
    exact fun h ↦ h8_mod9 ((univ1Unit_pow_mem_iff_step1Mod 8).mp h)
  have hl₂_1 : l₂ = 1 := by
    by_contra hne
    have hge : 2 ≤ l₂ := by omega
    have h8mem : ((8 * 3 ^ (2 - l₂) : ℕ) : ℤ) ∣ 8 := by
      rw [Nat.sub_eq_zero_of_le hge, pow_zero, mul_one]; exact dvd_rfl
    exact h8_not9 ((hiff 2 (by decide) 8).mpr h8mem)
  subst hl₂_1; exact hiff d hd n

/-- Universal prime-power period for `univ1Unit` at any prime `p` (handling both `p = 2` and odd
`p`). -/
theorem univ1Unit_period_prime {p : ℕ} (hp : p.Prime) :
    ∃ l₁ l₂ : ℕ, 1 ≤ l₁ ∧ 1 ≤ l₂ ∧ ∀ c : ℕ, 1 ≤ c →
      ∀ n : ℤ, (((univ1Unit ^ n : univ1Order.toSubalgebraˣ) : univ1Order.toSubalgebra) :
          Univ1Field) ∈ intAddSmulSubalgebra univ1Order (p ^ c) ↔
        ((l₁ * p ^ (c - l₂) : ℕ) : ℤ) ∣ n := by
  by_cases hp2 : p = 2
  · subst hp2; exact ⟨7, 1, by decide, le_refl 1, univ1Unit_period_two⟩
  · exact unit_pow_mem_intAddSmulOrder_prime_pow_of_odd univ1Order univ1Unit_non_torsion hp hp2

/-- The second universal cubic polynomial $X(X - 1)^2 - 1 \in \mathbb{Z}[X]$
(Section 5.1, line 935). -/
def univ3Poly : ℤ[X] := X * (X - 1) ^ 2 - 1
theorem univ3Poly_def : univ3Poly = X * (X - 1) ^ 2 - 1 := by rw [univ3Poly]
theorem univ3Poly_expand : univ3Poly = X ^ 3 - 2 * X ^ 2 + X - 1 := by
  rw [univ3Poly_def]; ring
theorem monic_univ3Poly : univ3Poly.Monic := by rw [univ3Poly_expand]; monicity!
theorem natDegree_univ3Poly : univ3Poly.natDegree = 3 := by
  rw [univ3Poly_expand]; compute_degree!
theorem irreducible_univ3Poly_rat :
    Irreducible (univ3Poly.map (Int.castRingHom ℚ)) := by
  simpa using Monic.irreducible_map_of_natDegree_eq_three (K := ℚ)
    monic_univ3Poly natDegree_univ3Poly fun m hm ↦ by
      rw [univ3Poly_def] at hm; simp only [eval_sub, eval_mul, eval_X, eval_pow, eval_one] at hm
      have hd := Int.eq_one_or_neg_one_of_mul_eq_one
        (show m * (m - 1) ^ 2 = 1 by linear_combination hm)
      rcases hd with rfl | rfl <;> norm_num at hm

private def univ3ShiftPoly : ℤ[X] := X ^ 3 + X ^ 2 - 1
private lemma monic_univ3ShiftPoly : univ3ShiftPoly.Monic := by rw [univ3ShiftPoly]; monicity!
private lemma natDegree_univ3ShiftPoly : univ3ShiftPoly.natDegree = 3 := by
  rw [univ3ShiftPoly]; compute_degree!
private lemma irreducible_univ3ShiftPoly_rat :
    Irreducible (univ3ShiftPoly.map (Int.castRingHom ℚ)) := by
  simpa using Monic.irreducible_map_of_natDegree_eq_three (K := ℚ)
    monic_univ3ShiftPoly natDegree_univ3ShiftPoly fun m hm ↦ by
      rw [univ3ShiftPoly] at hm; simp only [eval_sub, eval_add, eval_pow, eval_X, eval_one] at hm
      rcases Int.eq_one_or_neg_one_of_mul_eq_one
        (show m * (m * (m + 1)) = 1 by linear_combination hm) with rfl | rfl <;> norm_num at hm

/-- Number field $\mathbb{Q}[X] / (X(X - 1)^2 - 1)$. -/
def Univ3Field : Type := AdjoinRoot (univ3Poly.map (Int.castRingHom ℚ))
instance instFieldUniv3Field : Field Univ3Field :=
  let _ : Fact (Irreducible (univ3Poly.map (Int.castRingHom ℚ))) := ⟨irreducible_univ3Poly_rat⟩
  inferInstanceAs (Field (AdjoinRoot (univ3Poly.map (Int.castRingHom ℚ))))
instance instCharZeroUniv3Field : CharZero Univ3Field :=
  let _ : Fact (Irreducible (univ3Poly.map (Int.castRingHom ℚ))) := ⟨irreducible_univ3Poly_rat⟩
  inferInstanceAs (CharZero (AdjoinRoot (univ3Poly.map (Int.castRingHom ℚ))))
private def univ3AlgEquiv :
    AdjoinRoot (univ3Poly.map (Int.castRingHom ℚ)) ≃ₐ[ℚ] Univ3Field :=
  let _ : Fact (Irreducible (univ3Poly.map (Int.castRingHom ℚ))) := ⟨irreducible_univ3Poly_rat⟩
  { RingEquiv.refl _ with commutes' := fun q ↦ RingHom.congr_fun rfl q }
instance instNumberFieldUniv3Field : NumberField Univ3Field :=
  have : Module.Finite ℚ (AdjoinRoot (univ3Poly.map (Int.castRingHom ℚ))) :=
    (AdjoinRoot.powerBasis irreducible_univ3Poly_rat.ne_zero).finite
  have : FiniteDimensional ℚ Univ3Field := Module.Finite.equiv univ3AlgEquiv.toLinearEquiv
  ⟨⟩

/-- Distinguished generator of `Univ3Field`. -/
def univ3Root : Univ3Field :=
  univ3AlgEquiv (AdjoinRoot.root (univ3Poly.map (Int.castRingHom ℚ)))
private lemma univ3Root_aevalℚ : aeval univ3Root (univ3Poly.map (algebraMap ℤ ℚ)) = 0 := by
  dsimp [univ3Root]; rw [Polynomial.aeval_algHom_apply]
  simp [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
theorem univ3Root_aeval : aeval univ3Root univ3Poly = 0 := by
  have h := univ3Root_aevalℚ
  rwa [Polynomial.aeval_map_algebraMap] at h
theorem isIntegral_univ3Root : IsIntegral ℤ univ3Root :=
  ⟨univ3Poly, monic_univ3Poly, univ3Root_aeval⟩
theorem adjoin_rat_univ3Root : Algebra.adjoin ℚ ({univ3Root} : Set Univ3Field) = ⊤ := by
  let pb := AdjoinRoot.powerBasis irreducible_univ3Poly_rat.ne_zero
  rw [eq_top_iff]; intro x _
  have himg : univ3AlgEquiv (univ3AlgEquiv.symm x) ∈
      (Algebra.adjoin ℚ ({pb.gen} : Set _)).map univ3AlgEquiv.toAlgHom :=
    Subalgebra.mem_map.mpr ⟨univ3AlgEquiv.symm x, by rw [pb.adjoin_gen_eq_top]; trivial, rfl⟩
  rwa [univ3AlgEquiv.apply_symm_apply, AlgHom.map_adjoin, Set.image_singleton,
    AdjoinRoot.powerBasis_gen] at himg
theorem hlind_univ3Root : LinearIndependent ℚ ![1, univ3Root, univ3Root ^ 2] :=
  linearIndependent_one_root_sq_deg3 monic_univ3Poly natDegree_univ3Poly
    irreducible_univ3Poly_rat univ3Root_aeval
/-- Monogenic order $\mathbb{Z}[\theta] \subset \mathbb{Q}[X]/(X(X - 1)^2 - 1)$. -/
def univ3Order : NumberFieldOrder Univ3Field :=
  monogenicOrder univ3Root isIntegral_univ3Root adjoin_rat_univ3Root
@[simp] theorem univ3Order_toSubalgebra :
    univ3Order.toSubalgebra = Algebra.adjoin ℤ ({univ3Root} : Set Univ3Field) := by
  rw [univ3Order, monogenicOrder_toSubalgebra]

/-- Shifted generator $\theta - 1$ satisfying $(\theta - 1)^3 + (\theta - 1)^2 - 1 = 0$. -/
def univ3Shift : Univ3Field := univ3Root - 1
theorem univ3Shift_def : univ3Shift = univ3Root - 1 := by rw [univ3Shift]
private lemma univ3Shift_aeval : aeval univ3Shift univ3ShiftPoly = 0 := by
  have h := univ3Root_aeval; rw [univ3Poly_def] at h
  simp only [map_sub, map_mul, map_pow, aeval_X, map_one] at h
  rw [univ3ShiftPoly]; simp only [map_sub, map_add, map_pow, aeval_X, map_one]
  dsimp [univ3Shift]; linear_combination h
private lemma univ3Shift_cube : univ3Shift ^ 3 = -(univ3Shift ^ 2) + 1 := by
  have h := univ3Shift_aeval; rw [univ3ShiftPoly] at h
  simp only [map_sub, map_add, map_pow, aeval_X, map_one] at h; linear_combination h
private lemma isIntegral_univ3Shift : IsIntegral ℤ univ3Shift :=
  ⟨univ3ShiftPoly, monic_univ3ShiftPoly, univ3Shift_aeval⟩
private lemma adjoin_rat_univ3Shift : Algebra.adjoin ℚ ({univ3Shift} : Set Univ3Field) = ⊤ := by
  rw [eq_top_iff, ← adjoin_rat_univ3Root]
  refine Algebra.adjoin_le fun x hx ↦ ?_
  rcases Set.mem_singleton_iff.mp hx with rfl
  rw [show univ3Root = univ3Shift + 1 by dsimp [univ3Shift]; ring]
  exact (Algebra.adjoin ℚ _).add_mem (Algebra.self_mem_adjoin_singleton ℚ _)
    (Algebra.adjoin ℚ _).one_mem
private lemma hlind_univ3Shift : LinearIndependent ℚ ![1, univ3Shift, univ3Shift ^ 2] :=
  linearIndependent_one_root_sq_deg3 monic_univ3ShiftPoly natDegree_univ3ShiftPoly
    irreducible_univ3ShiftPoly_rat univ3Shift_aeval
private lemma univ3Order_eq_shift :
    univ3Order = monogenicOrder univ3Shift isIntegral_univ3Shift adjoin_rat_univ3Shift := by
  ext x; dsimp [univ3Order]; simp only [monogenicOrder_toSubalgebra]
  constructor <;> refine fun hx ↦ (Algebra.adjoin_le ?_) hx <;> intro y hy <;>
    rcases Set.mem_singleton_iff.mp hy with rfl
  · rw [show univ3Root = univ3Shift + 1 by dsimp [univ3Shift]; ring]
    exact (Algebra.adjoin ℤ _).add_mem (Algebra.self_mem_adjoin_singleton ℤ _)
      (Algebra.adjoin ℤ _).one_mem
  · exact (Algebra.adjoin ℤ _).sub_mem (Algebra.self_mem_adjoin_singleton ℤ _)
      (Algebra.adjoin ℤ _).one_mem

private lemma univ3Shift_mem_order : univ3Shift ∈ univ3Order.toSubalgebra := by
  rw [univ3Order_eq_shift, monogenicOrder_toSubalgebra]; exact Algebra.self_mem_adjoin_singleton ℤ _
/-- Shifted universal unit $\theta - 1 \in \mathbb{Z}[\theta]^\times$. -/
def univ3Unit : univ3Order.toSubalgebraˣ :=
  let yO : univ3Order.toSubalgebra := ⟨univ3Shift, univ3Shift_mem_order⟩
  ⟨yO, yO ^ 2 + yO,
    Subtype.ext (by
      change univ3Shift * (univ3Shift ^ 2 + univ3Shift) = 1
      linear_combination univ3Shift_cube),
    Subtype.ext (by
      change (univ3Shift ^ 2 + univ3Shift) * univ3Shift = 1
      linear_combination univ3Shift_cube)⟩
@[simp] theorem univ3Unit_coe :
    ((univ3Unit : univ3Order.toSubalgebra) : Univ3Field) = univ3Shift := by
  rfl
private lemma univ3Unit_non_torsion : univ3Unit ∉ CommGroup.torsion univ3Order.toSubalgebraˣ := by
  let fR : ℝ → ℝ := fun x ↦ x * (x - 1) ^ 2 - 1
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2)
    ((by fun_prop : Continuous fR).continuousOn.mono (Set.subset_univ _))
    (⟨by dsimp [fR]; norm_num, by dsimp [fR]; norm_num⟩ : (0 : ℝ) ∈ Set.Ioo (fR 1) (fR 2))
  let σ : Univ3Field →+* ℝ :=
    (AdjoinRoot.lift (algebraMap ℚ ℝ) r (by
      rw [Polynomial.eval₂_map,
        show (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℝ from rfl,
        ← aeval_def, univ3Poly_def]
      simpa [fR] using hr0)).comp univ3AlgEquiv.symm.toAlgHom.toRingHom
  have hσy : σ univ3Shift = r - 1 := by simp [σ, univ3Shift, univ3Root]
  intro htor
  rcases isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion _).mp htor) with ⟨k, hk, hpow⟩
  have hcoe : σ (((univ3Unit ^ k : univ3Order.toSubalgebraˣ) : univ3Order.toSubalgebra) :
      Univ3Field) = 1 := by rw [hpow]; simp
  rw [Units.val_pow_eq_pow_val, Subalgebra.coe_pow, map_pow] at hcoe
  change (σ univ3Shift) ^ k = 1 at hcoe; rw [hσy] at hcoe
  linarith [pow_lt_one₀ (by linarith [hr.1] : 0 ≤ r - 1) (by linarith [hr.2] : r - 1 < 1) hk.ne']

private def step3 (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (t.2.2, t.1, t.2.1 - t.2.2)
private def step3Mod (m : ℤ) (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (t.2.2 % m, t.1 % m, (t.2.1 - t.2.2) % m)

private lemma univ3Shift_pow_eq_triple (k : ℕ) :
    let t := step3^[k] (1, 0, 0)
    (univ3Shift ^ k : Univ3Field) = (t.1 : Univ3Field) + (t.2.1 : Univ3Field) * univ3Shift +
      (t.2.2 : Univ3Field) * univ3Shift ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      set t := step3^[k] (1, 0, 0)
      change univ3Shift ^ (k + 1) = (t.2.2 : Univ3Field) + (t.1 : Univ3Field) * univ3Shift +
        ((t.2.1 - t.2.2 : ℤ) : Univ3Field) * univ3Shift ^ 2
      rw [pow_succ, ih]; push_cast; linear_combination t.2.2 * univ3Shift_cube

private lemma step3Mod_eq (m : ℤ) (k : ℕ) :
    let t := step3^[k] (1, 0, 0); let u := (step3Mod m)^[k] (1 % m, 0, 0)
    t.1 % m = u.1 ∧ t.2.1 % m = u.2.1 ∧ t.2.2 % m = u.2.2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rcases ih with ⟨h0, h1, h2⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      dsimp only [step3, step3Mod]
      exact ⟨by rw [← h2, Int.emod_emod], by rw [← h0, Int.emod_emod],
        by rw [Int.sub_emod, h1, h2]⟩

private lemma univ3Shift_pow_mem_iff_step3Mod {M : ℕ} (k : ℕ) :
    (univ3Shift ^ k : Univ3Field) ∈ intAddSmulSubalgebra univ3Order M ↔
      ((step3Mod M)^[k] (1 % M, 0, 0)).2 = (0, 0) := by
  rw [univ3Shift_pow_eq_triple k, univ3Order_eq_shift]
  rw [mem_intAddSmulSubalgebra_cubic_basis_iff monic_univ3ShiftPoly isIntegral_univ3Shift
    adjoin_rat_univ3Shift hlind_univ3Shift univ3Shift_aeval natDegree_univ3ShiftPoly]
  obtain ⟨_, h1, h2⟩ := step3Mod_eq M k
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, h1, h2, Prod.ext_iff]

/-- Exact $5$-adic period of `univ3Unit`: $l_3 = 24$, $j_3 = 1$. -/
theorem univ3Unit_period_five (r : ℕ) (hr : 1 ≤ r) (n : ℤ) :
    (((univ3Unit ^ n : univ3Order.toSubalgebraˣ) : univ3Order.toSubalgebra) : Univ3Field) ∈
      intAddSmulSubalgebra univ3Order (5 ^ r) ↔ ((24 * 5 ^ (r - 1) : ℕ) : ℤ) ∣ n := by
  obtain ⟨l₁, l₂, hl₁, hl₂, hiff⟩ := unit_pow_mem_intAddSmulOrder_prime_pow_of_odd
    univ3Order univ3Unit_non_torsion (by decide : Nat.Prime 5) (by decide)
  have h1_23 : ∀ k ∈ Finset.Ico 1 24, ((step3Mod 5)^[k] (1 % 5, 0, 0)).2 ≠ (0, 0) := by decide
  have h24_mod5 : ((step3Mod 5)^[24] (1 % 5, 0, 0)).2 = (0, 0) := by decide
  have h24_mod25 : ((step3Mod 25)^[24] (1 % 25, 0, 0)).2 ≠ (0, 0) := by decide
  have hl₁_dvd : (l₁ : ℤ) ∣ 24 := by
    have h := (hiff 1 (le_refl 1) 24).mp (by
      rw [show (24 : ℤ) = (24 : ℕ) by rfl, int_cast_zpow_eq_nat_pow]
      exact (univ3Shift_pow_mem_iff_step3Mod 24).mpr h24_mod5)
    rwa [Nat.sub_eq_zero_of_le hl₂, pow_zero, mul_one] at h
  have hl₁_le : l₁ ≤ 24 := Int.ofNat_le.mp (Int.le_of_dvd (by decide) hl₁_dvd)
  have hl₁_24 : l₁ = 24 := by
    by_contra hne
    have hmem : ((step3Mod 5)^[l₁] (1 % 5, 0, 0)).2 = (0, 0) :=
      (univ3Shift_pow_mem_iff_step3Mod l₁).mp (by
        change ((univ3Unit : univ3Order.toSubalgebra) : Univ3Field) ^ l₁ ∈ _
        rw [← int_cast_zpow_eq_nat_pow]
        exact (hiff 1 (le_refl 1) l₁).mpr
          (by rw [Nat.sub_eq_zero_of_le hl₂, pow_zero, mul_one]))
    exact absurd hmem (h1_23 l₁ (Finset.mem_Ico.mpr ⟨hl₁, by omega⟩))
  subst hl₁_24
  have h24_not25 : (((univ3Unit ^ (24 : ℤ) : univ3Order.toSubalgebraˣ) :
      univ3Order.toSubalgebra) : Univ3Field) ∉ intAddSmulSubalgebra univ3Order 25 := by
    rw [show (24 : ℤ) = (24 : ℕ) by rfl, int_cast_zpow_eq_nat_pow]
    exact fun h ↦ h24_mod25 ((univ3Shift_pow_mem_iff_step3Mod 24).mp h)
  have hl₂_1 : l₂ = 1 := by
    by_contra hne
    have hge : 2 ≤ l₂ := by omega
    have h24mem : ((24 * 5 ^ (2 - l₂) : ℕ) : ℤ) ∣ 24 := by
      rw [Nat.sub_eq_zero_of_le hge, pow_zero, mul_one]; exact dvd_rfl
    exact h24_not25 ((hiff 2 (by decide) 24).mpr h24mem)
  subst hl₂_1; exact hiff r hr n

/-- Universal prime-power period for `univ3Unit` at any prime `p` (handling both `p = 2` and odd
`p`). -/
theorem univ3Unit_period_prime {p : ℕ} (hp : p.Prime) :
    ∃ l₁ l₂ : ℕ, 1 ≤ l₁ ∧ 1 ≤ l₂ ∧ ∀ c : ℕ, 1 ≤ c →
      ∀ n : ℤ, (((univ3Unit ^ n : univ3Order.toSubalgebraˣ) : univ3Order.toSubalgebra) :
          Univ3Field) ∈ intAddSmulSubalgebra univ3Order (p ^ c) ↔
        ((l₁ * p ^ (c - l₂) : ℕ) : ℤ) ∣ n := by
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨l₁, hl₁, hmin, hcond⟩ :=
      unit_pow_mem_intAddSmulOrder_two_pow univ3Order univ3Unit_non_torsion
    have h1_6 : ∀ k ∈ Finset.Ico 1 7, ((step3Mod 2)^[k] (1 % 2, 0, 0)).2 ≠ (0, 0) := by decide
    have h7_mod2 : ((step3Mod 2)^[7] (1 % 2, 0, 0)).2 = (0, 0) := by decide
    have h14_mod8 : ((step3Mod 8)^[14] (1 % 8, 0, 0)).2 ≠ (0, 0) := by decide
    have hl₁_dvd : (l₁ : ℤ) ∣ 7 := (hmin 7).mp (by
      rw [show (7 : ℤ) = (7 : ℕ) by rfl, int_cast_zpow_eq_nat_pow]
      exact (univ3Shift_pow_mem_iff_step3Mod 7).mpr h7_mod2)
    have hl₁_le : l₁ ≤ 7 := Int.ofNat_le.mp (Int.le_of_dvd (by decide) hl₁_dvd)
    have hl₁_7 : l₁ = 7 := by
      by_contra hne
      have hmem : ((step3Mod 2)^[l₁] (1 % 2, 0, 0)).2 = (0, 0) :=
        (univ3Shift_pow_mem_iff_step3Mod l₁).mp (by
          change ((univ3Unit : univ3Order.toSubalgebra) : Univ3Field) ^ l₁ ∈ _
          rw [← int_cast_zpow_eq_nat_pow]; exact (hmin l₁).mpr dvd_rfl)
      exact absurd hmem (h1_6 l₁ (Finset.mem_Ico.mpr ⟨hl₁, by omega⟩))
    subst hl₁_7
    have h8 : (((univ3Unit ^ ((2 * 7 : ℕ) : ℤ) : univ3Order.toSubalgebraˣ) :
        univ3Order.toSubalgebra) : Univ3Field) ∉ intAddSmulSubalgebra univ3Order 8 := by
      rw [int_cast_zpow_eq_nat_pow]
      exact fun h ↦ h14_mod8 ((univ3Shift_pow_mem_iff_step3Mod 14).mp h)
    obtain ⟨l₂, hl₂, hiff⟩ := hcond (Or.inr h8)
    exact ⟨7, l₂, by decide, hl₂, hiff⟩
  · exact unit_pow_mem_intAddSmulOrder_prime_pow_of_odd univ3Order univ3Unit_non_torsion hp hp2

end UniversalOrders

end Papers.arxiv_2502_12754
