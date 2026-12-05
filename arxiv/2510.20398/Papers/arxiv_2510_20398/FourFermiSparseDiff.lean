module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delporte, Giacomo La Scala, Naoki
   Sasakura, Reiko Toriumi, "Real eigenvalue/vector distributions of random real antisymmetric
   tensors", arXiv:2510.20398 (v1), https://arxiv.org/abs/2510.20398v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20398.FourFermiSparseList
public import Papers.arxiv_2510_20398.FourFermiWick

import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Exponential Differential Operators, Evaluations, and Single-Mode Contractions

Degree-two nilpotency (`DropsDegTwo`), exponential operator additivity (`expDiffOp_add`), variable
specialization homomorphisms (`evalZeroLt`, `evalZeroAt`, `evalOneAt`), and closed-form Gaussian
contraction formulas for single pairs and diagonal terms (`expDiffOp_pair`, `pairOp_single_eval`,
`diagSelfOp_single_eval`).

## Main declarations

* `DropsDegTwo`, `dropsDegTwo_zero`, `dropsDegTwo_pderiv_comp`, `dropsDegTwo_smul`,
  `dropsDegTwo_add`, `dropsDegTwo_sum`, `dropsDegTwo_listSum`, `dropsDegTwo_pow_totalDegree_le`,
  `dropsDegTwo_pow_eq_zero`, `dropsDegTwo_expDiffOp_totalDegree_le`, `pderiv_comp_comm`.
* `expDiffOp_add`, `expDiffOp_linear`, `expDiffOp_sum`, `expDiffOp_smul`, `expDiffOp_zero_op`,
  `expDiffOp_list_eq`, `expDiffOp_eq_of_totalDegree_lt`.
* `totalDegree_aeval_le`, `pderiv_aeval_comm`, `pderiv_X_pow`, `iterate_pderiv_X_pow`,
  `pderiv_X_pow_ne`.
* `evalZeroLt`, `evalZeroAt`, `evalOneAt` and commutation / evaluation lemmas.
* `intNegTwoPowFac`, `intEvenPairFactor`, `tdCoeff`, `expDiffOp_pair`, `pairOp_single_eval`,
  `diagSelfOp_single_eval`.
-/

public section

namespace Papers.arxiv_2510_20398

section DropsDegTwoSection

noncomputable section

/-- Predicate asserting that a linear differential operator `D` annihilates degree `< 2`
polynomials and lowers total degree by at least `2`. -/
def DropsDegTwo {σ R : Type*} [CommRing R]
    (D : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) : Prop :=
  (∀ P : MvPolynomial σ R, P.totalDegree < 2 → D P = 0) ∧
    (∀ P : MvPolynomial σ R, (D P).totalDegree ≤ P.totalDegree - 2)

/-- Definitional unfolding of `DropsDegTwo`. -/
theorem dropsDegTwo_def {σ R : Type*} [CommRing R]
    (D : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) :
    DropsDegTwo D ↔
      (∀ P : MvPolynomial σ R, P.totalDegree < 2 → D P = 0) ∧
        (∀ P : MvPolynomial σ R, (D P).totalDegree ≤ P.totalDegree - 2) := by rfl

/-- Extraction of the sub-quadratic annihilation property from `DropsDegTwo`. -/
theorem dropsDegTwo_map_eq_zero_of_lt {σ R : Type*} [CommRing R]
    {D : MvPolynomial σ R →ₗ[R] MvPolynomial σ R} (hD : DropsDegTwo D)
    {P : MvPolynomial σ R} (hP : P.totalDegree < 2) : D P = 0 :=
  hD.1 P hP

/-- Extraction of the degree-drop bound from `DropsDegTwo`. -/
theorem dropsDegTwo_totalDegree_le {σ R : Type*} [CommRing R]
    {D : MvPolynomial σ R →ₗ[R] MvPolynomial σ R} (hD : DropsDegTwo D)
    (P : MvPolynomial σ R) : (D P).totalDegree ≤ P.totalDegree - 2 :=
  hD.2 P

/-- The zero operator satisfies `DropsDegTwo`. -/
theorem dropsDegTwo_zero {σ R : Type*} [CommRing R] :
    DropsDegTwo (0 : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) :=
  ⟨fun _ _ ↦ rfl, fun _ ↦ by simp⟩

/-- Second-order partial derivative `pderiv u ∘ pderiv v` satisfies `DropsDegTwo`. -/
theorem dropsDegTwo_pderiv_comp {σ R : Type*} [CommRing R] (u v : σ) :
    DropsDegTwo ((MvPolynomial.pderiv u).toLinearMap ∘ₗ (MvPolynomial.pderiv v).toLinearMap :
      MvPolynomial σ R →ₗ[R] MvPolynomial σ R) := by
  refine ⟨fun P hP ↦ ?_, fun P ↦ ?_⟩
  · change MvPolynomial.pderiv u (MvPolynomial.pderiv v P) = 0
    have hv : (MvPolynomial.pderiv v P).totalDegree = 0 := by
      have := MvPolynomial.totalDegree_pderiv_le v P; omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hv, MvPolynomial.pderiv_C]
  · change (MvPolynomial.pderiv u (MvPolynomial.pderiv v P)).totalDegree ≤ P.totalDegree - 2
    have h1 := MvPolynomial.totalDegree_pderiv_le u (MvPolynomial.pderiv v P)
    have h2 := MvPolynomial.totalDegree_pderiv_le v P; omega

/-- Scalar multiplication preserves `DropsDegTwo`. -/
theorem dropsDegTwo_smul {σ R : Type*} [CommRing R] (c : R)
    {D : MvPolynomial σ R →ₗ[R] MvPolynomial σ R} (hD : DropsDegTwo D) : DropsDegTwo (c • D) :=
  ⟨fun P hP ↦ by simp [hD.1 P hP], fun P ↦
    (MvPolynomial.totalDegree_smul_le c (D P)).trans (hD.2 P)⟩

/-- Addition preserves `DropsDegTwo`. -/
theorem dropsDegTwo_add {σ R : Type*} [CommRing R]
    {D₁ D₂ : MvPolynomial σ R →ₗ[R] MvPolynomial σ R} (h₁ : DropsDegTwo D₁)
    (h₂ : DropsDegTwo D₂) : DropsDegTwo (D₁ + D₂) :=
  ⟨fun P hP ↦ by simp [h₁.1 P hP, h₂.1 P hP], fun P ↦
    (MvPolynomial.totalDegree_add _ _).trans (max_le (h₁.2 P) (h₂.2 P))⟩

/-- Finite sums preserve `DropsDegTwo`. -/
theorem dropsDegTwo_sum {σ R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → MvPolynomial σ R →ₗ[R] MvPolynomial σ R) (hf : ∀ i ∈ s, DropsDegTwo (f i)) :
    DropsDegTwo (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [dropsDegTwo_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact dropsDegTwo_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- List sums preserve `DropsDegTwo`. -/
theorem dropsDegTwo_listSum {σ R : Type*} [CommRing R] :
    ∀ l : List (MvPolynomial σ R →ₗ[R] MvPolynomial σ R),
      (∀ D ∈ l, DropsDegTwo D) → DropsDegTwo l.sum
  | [], _ => by simp [dropsDegTwo_zero]
  | D :: l, h => by
    rw [List.sum_cons]
    exact dropsDegTwo_add (h D (List.mem_cons_self ..))
      (dropsDegTwo_listSum l fun E hE ↦ h E (List.mem_cons_of_mem _ hE))

/-- Iterated `D ^ k` drops total degree by at least `2 * k`. -/
theorem dropsDegTwo_pow_totalDegree_le {σ R : Type*} [CommRing R]
    {D : MvPolynomial σ R →ₗ[R] MvPolynomial σ R} (hD : DropsDegTwo D) :
    ∀ (k : ℕ) (P : MvPolynomial σ R), ((D ^ k) P).totalDegree ≤ P.totalDegree - 2 * k
  | 0, P => by simp
  | k + 1, P => by
    rw [pow_succ', mul_apply_eq_comp]
    have h1 := hD.2 ((D ^ k) P); have h2 := dropsDegTwo_pow_totalDegree_le hD k P; omega

/-- `D ^ k` annihilates polynomials of total degree strictly less than `2 * k`. -/
theorem dropsDegTwo_pow_eq_zero {σ R : Type*} [CommRing R]
    {D : MvPolynomial σ R →ₗ[R] MvPolynomial σ R} (hD : DropsDegTwo D) :
    ∀ {k : ℕ} {P : MvPolynomial σ R}, P.totalDegree < 2 * k → (D ^ k) P = 0
  | 0, _, hk => by omega
  | k + 1, P, hk => by
    rw [pow_succ', mul_apply_eq_comp]
    refine hD.1 _ ?_
    have := dropsDegTwo_pow_totalDegree_le hD k P; omega

/-- `expDiffOp D n` does not increase total degree when `DropsDegTwo D`. -/
theorem dropsDegTwo_expDiffOp_totalDegree_le {σ R : Type*} [CommRing R] [Algebra ℚ R]
    {D : MvPolynomial σ R →ₗ[R] MvPolynomial σ R} (hD : DropsDegTwo D) (n : ℕ)
    (P : MvPolynomial σ R) : (expDiffOp D n P).totalDegree ≤ P.totalDegree := by
  rw [expDiffOp_def]; refine totalDegree_sum_le (Finset.range (n + 1)) _ fun k _ ↦ ?_
  exact (MvPolynomial.totalDegree_smul_le _ _).trans
    ((dropsDegTwo_pow_totalDegree_le hD k P).trans (Nat.sub_le _ _))

/-- Second-order partial derivative operators commute with each other. -/
theorem pderiv_comp_comm {σ R : Type*} [CommRing R] (u₁ v₁ u₂ v₂ : σ) :
    ((MvPolynomial.pderiv u₁).toLinearMap ∘ₗ (MvPolynomial.pderiv v₁).toLinearMap :
        MvPolynomial σ R →ₗ[R] MvPolynomial σ R) ∘ₗ
      ((MvPolynomial.pderiv u₂).toLinearMap ∘ₗ (MvPolynomial.pderiv v₂).toLinearMap) =
    ((MvPolynomial.pderiv u₂).toLinearMap ∘ₗ (MvPolynomial.pderiv v₂).toLinearMap) ∘ₗ
      ((MvPolynomial.pderiv u₁).toLinearMap ∘ₗ (MvPolynomial.pderiv v₁).toLinearMap) := by
  refine LinearMap.ext fun P ↦ ?_
  change MvPolynomial.pderiv u₁ (MvPolynomial.pderiv v₁
    (MvPolynomial.pderiv u₂ (MvPolynomial.pderiv v₂ P))) =
    MvPolynomial.pderiv u₂ (MvPolynomial.pderiv v₂
      (MvPolynomial.pderiv u₁ (MvPolynomial.pderiv v₁ P)))
  rw [MvPolynomial.pderiv_comm v₁ u₂, MvPolynomial.pderiv_comm u₁ u₂,
    MvPolynomial.pderiv_comm v₁ v₂, MvPolynomial.pderiv_comm u₁ v₂]

private lemma sum_range_sub_eq_diffOp {A : Type*} [AddCommMonoid A] (g : ℕ → ℕ → A) :
    ∀ n : ℕ, (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i), g i j) =
      ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1), g i (k - i)
  | 0 => by simp
  | n + 1 => by
    have hstep : (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 + 1 - i), g i j) =
        (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i), g i j) +
          ∑ i ∈ Finset.range (n + 1), g i (n + 1 - i) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show n + 1 + 1 - i = (n + 1 - i) + 1 by omega, Finset.sum_range_succ]
    rw [Finset.sum_range_succ (n := n + 1), Finset.sum_range_succ (n := n + 1),
      show n + 1 + 1 - (n + 1) = 1 by omega, Finset.sum_range_one, hstep,
      sum_range_sub_eq_diffOp g n, add_assoc, Finset.sum_range_succ (n := n + 1), Nat.sub_self]

/-- Factorization of `expDiffOp (D₁ + D₂) n` on degree `≤ 2n + 1` polynomials for commuting
degree-dropping operators `D₁, D₂`. -/
theorem expDiffOp_add {σ R : Type*} [CommRing R] [Algebra ℚ R]
    {D₁ D₂ : MvPolynomial σ R →ₗ[R] MvPolynomial σ R}
    (h₁ : DropsDegTwo D₁) (h₂ : DropsDegTwo D₂) (hcomm : D₁ ∘ₗ D₂ = D₂ ∘ₗ D₁)
    {n : ℕ} {P : MvPolynomial σ R} (hdeg : P.totalDegree ≤ 2 * n + 1) :
    expDiffOp (D₁ + D₂) n P = expDiffOp D₁ n (expDiffOp D₂ n P) := by
  have hvan : ∀ a b : ℕ, n < a + b → (D₁ ^ a) ((D₂ ^ b) P) = 0 := fun a b hab ↦ by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [pow_zero, one_apply_eq_self]
      exact dropsDegTwo_pow_eq_zero h₂ (by omega)
    · refine dropsDegTwo_pow_eq_zero h₁ ?_
      have := dropsDegTwo_pow_totalDegree_le h₂ b P; omega
  have hpow : ∀ k : ℕ, ((D₁ + D₂) ^ k) P =
      ∑ i ∈ Finset.range (k + 1), k.choose i • (D₁ ^ i) ((D₂ ^ (k - i)) P) := fun k ↦ by
    have hcb := (show Commute D₁ D₂ from hcomm).add_pow k
    simp_rw [← nsmul_eq_mul'] at hcb
    have hap := congrArg (fun L : MvPolynomial σ R →ₗ[R] MvPolynomial σ R ↦ L P) hcb
    simpa [LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp] using hap
  rw [expDiffOp_def, expDiffOp_def, expDiffOp_def]
  calc (∑ k ∈ Finset.range (n + 1), algebraMap ℚ R (k.factorial : ℚ)⁻¹ • ((D₁ + D₂) ^ k) P)
      = ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
          algebraMap ℚ R ((i.factorial : ℚ)⁻¹ * ((k - i).factorial : ℚ)⁻¹) •
            (D₁ ^ i) ((D₂ ^ (k - i)) P) := by
        simp_rw [hpow, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
        have hik := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hc : (k.choose i : ℚ) * (i.factorial : ℚ) * ((k - i).factorial : ℚ) =
            (k.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
        have hq : (k.choose i : ℚ) * (k.factorial : ℚ)⁻¹ =
            (i.factorial : ℚ)⁻¹ * ((k - i).factorial : ℚ)⁻¹ := by
          field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]; linarith
        rw [smul_comm, ← Nat.cast_smul_eq_nsmul R (k.choose i),
          ← map_natCast (algebraMap ℚ R), smul_smul, ← map_mul, hq, map_mul]
    _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
          algebraMap ℚ R ((i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹) • (D₁ ^ i) ((D₂ ^ j) P) :=
        (sum_range_sub_eq_diffOp (fun a b ↦
          algebraMap ℚ R ((a.factorial : ℚ)⁻¹ * (b.factorial : ℚ)⁻¹) •
            (D₁ ^ a) ((D₂ ^ b) P)) n).symm
    _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          algebraMap ℚ R ((i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹) • (D₁ ^ i) ((D₂ ^ j) P) := by
        refine Finset.sum_congr rfl fun i hi ↦
          Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦ ?_
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have : n + 1 - i ≤ j := by simpa only [Finset.mem_range, not_lt] using hj
        rw [hvan i j (by omega), smul_zero]
    _ = ∑ a ∈ Finset.range (n + 1), algebraMap ℚ R (a.factorial : ℚ)⁻¹ •
          (D₁ ^ a) (∑ b ∈ Finset.range (n + 1),
            algebraMap ℚ R (b.factorial : ℚ)⁻¹ • (D₂ ^ b) P) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [LinearMap.map_smul, smul_smul, ← map_mul]

/-- Linearity of `expDiffOp D n`. -/
theorem expDiffOp_linear {σ R : Type*} [CommRing R] [Algebra ℚ R]
    (D : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) (n : ℕ) :
    IsLinearMap R (expDiffOp D n) where
  map_add P Q := by
    simp only [expDiffOp_def, map_add, smul_add, Finset.sum_add_distrib]
  map_smul r P := by
    simp only [expDiffOp_def, LinearMap.map_smul, Finset.smul_sum, smul_comm r]

/-- Additivity of `expDiffOp D n`. -/
theorem expDiffOp_sum {σ R : Type*} [CommRing R] [Algebra ℚ R]
    (D : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) (n : ℕ) (P Q : MvPolynomial σ R) :
    expDiffOp D n (P + Q) = expDiffOp D n P + expDiffOp D n Q :=
  (expDiffOp_linear D n).map_add P Q

/-- Scalar homogeneity of `expDiffOp D n`. -/
theorem expDiffOp_smul {σ R : Type*} [CommRing R] [Algebra ℚ R]
    (D : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) (n : ℕ) (r : R) (P : MvPolynomial σ R) :
    expDiffOp D n (r • P) = r • expDiffOp D n P :=
  (expDiffOp_linear D n).map_smul r P

/-- `expDiffOp` on the zero polynomial is `0`. -/
theorem expDiffOp_zero_poly {σ R : Type*} [CommRing R] [Algebra ℚ R]
    (D : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) (n : ℕ) :
    expDiffOp D n 0 = 0 := by
  simp [expDiffOp_def]

/-- `expDiffOp` of the zero operator is the identity. -/
theorem expDiffOp_zero_op {σ R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ)
    (P : MvPolynomial σ R) :
    expDiffOp (0 : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) n P = P := by
  rw [expDiffOp_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [zero_pow hk]
  · intro h; simp at h

/-- `expDiffOp D n` commutes with `List.sum`. -/
theorem expDiffOp_list_eq {σ R : Type*} [CommRing R] [Algebra ℚ R]
    (D : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) (n : ℕ) :
    ∀ ls : List (MvPolynomial σ R),
      expDiffOp D n ls.sum = (ls.map (expDiffOp D n)).sum
  | [] => by simp [expDiffOp_def]
  | P :: ls => by simp [expDiffOp_sum, expDiffOp_list_eq D n ls]

/-- `expDiffOp D n` commutes with `Finset.sum`. -/
theorem expDiffOp_finset_sum {σ R ι : Type*} [CommRing R] [Algebra ℚ R]
    (D : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) (n : ℕ) (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    expDiffOp D n (∑ i ∈ s, f i) = ∑ i ∈ s, expDiffOp D n (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [expDiffOp_zero_poly]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, expDiffOp_sum, ih]

/-- Stability of `expDiffOp D` when truncation order exceeds `P.totalDegree / 2`. -/
theorem expDiffOp_eq_of_totalDegree_lt {σ R : Type*} [CommRing R] [Algebra ℚ R]
    {D : MvPolynomial σ R →ₗ[R] MvPolynomial σ R} (hD : DropsDegTwo D) {N M : ℕ}
    (hNM : N ≤ M) {P : MvPolynomial σ R} (hdeg : P.totalDegree < 2 * (N + 1)) :
    expDiffOp D M P = expDiffOp D N P := by
  rw [expDiffOp_def, expDiffOp_def]; symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hNM)) fun k _ hkN ↦ ?_
  have hk_ge : N + 1 ≤ k := by simp only [Finset.mem_range, not_lt] at hkN; omega
  rw [dropsDegTwo_pow_eq_zero hD (by omega), smul_zero]

end

end DropsDegTwoSection

section AevalAndSpecializations

noncomputable section

/-- `MvPolynomial.aeval f P` preserves total degree whenever each `f v` has degree `≤ 1`. -/
theorem totalDegree_aeval_le {σ τ R : Type*} [CommRing R]
    (f : σ → MvPolynomial τ R) (hf : ∀ v, (f v).totalDegree ≤ 1)
    (P : MvPolynomial σ R) : (MvPolynomial.aeval f P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun d hd ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hC : (MvPolynomial.C (P.coeff d) : MvPolynomial τ R).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  have hprod : (d.prod fun i k ↦ f i ^ k).totalDegree ≤ d.sum fun _ e ↦ e := by
    rw [Finsupp.prod]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (totalDegree_pow_le (f i) (d i)).trans (by have := hf i; nlinarith)
  have hd_le := MvPolynomial.le_totalDegree hd
  exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

/-- Commutation of `pderiv u` with `MvPolynomial.aeval f` when `f u = X u` and `pderiv u (f w) = 0`
for `w ≠ u`. -/
theorem pderiv_aeval_comm {R : Type*} [CommRing R] (f : ℕ → MvPolynomial ℕ R) (u : ℕ)
    (hfu : f u = MvPolynomial.X u) (hfne : ∀ w, w ≠ u → MvPolynomial.pderiv u (f w) = 0)
    (P : MvPolynomial ℕ R) :
    MvPolynomial.pderiv u (MvPolynomial.aeval f P) =
      MvPolynomial.aeval f (MvPolynomial.pderiv u P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P w hP =>
    rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, hP,
      map_add, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_X]
    by_cases hwu : w = u
    · subst hwu; rw [hfu, Pi.single_eq_same, MvPolynomial.pderiv_X, Pi.single_eq_same]; simp
    · rw [hfne w hwu, Pi.single_eq_of_ne hwu]; simp

/-- Derivative of `X u ^ n` with respect to `u`. -/
theorem pderiv_X_pow {R : Type*} [CommRing R] (u : ℕ) :
    ∀ n : ℕ, MvPolynomial.pderiv u ((MvPolynomial.X u : MvPolynomial ℕ R) ^ n) =
      (n : MvPolynomial ℕ R) * MvPolynomial.X u ^ (n - 1)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_eq_same,
      pderiv_X_pow u n]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
      ring

/-- Derivative of `X v ^ k` with respect to `u ≠ v` vanishes. -/
theorem pderiv_X_pow_ne {R : Type*} [CommRing R] {u v : ℕ} (huv : u ≠ v) :
    ∀ k : ℕ, MvPolynomial.pderiv u ((MvPolynomial.X v : MvPolynomial ℕ R) ^ k) = 0
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, MvPolynomial.pderiv_mul, pderiv_X_pow_ne huv k,
      MvPolynomial.pderiv_X_of_ne huv.symm]
    simp

/-- `k`-th partial derivative of `X u ^ n` with respect to `u`. -/
theorem iterate_pderiv_X_pow {R : Type*} [CommRing R] (u : ℕ) :
    ∀ (k n : ℕ), (MvPolynomial.pderiv u)^[k] ((MvPolynomial.X u : MvPolynomial ℕ R) ^ n) =
      if k ≤ n then
        ((n.choose k * k.factorial : ℕ) : MvPolynomial ℕ R) * MvPolynomial.X u ^ (n - k)
      else 0
  | 0, n => by simp
  | k + 1, n => by
    rw [Function.iterate_succ_apply', iterate_pderiv_X_pow u k n]
    split_ifs with h1 h2 h2
    · rw [show ((n.choose k * k.factorial : ℕ) : MvPolynomial ℕ R) =
          MvPolynomial.C ((n.choose k * k.factorial : ℕ) : R) by rfl,
        MvPolynomial.pderiv_C_mul, pderiv_X_pow]
      have hsub : n - k - 1 = n - (k + 1) := by omega
      rw [hsub, show ((n - k : ℕ) : MvPolynomial ℕ R) = MvPolynomial.C ((n - k : ℕ) : R) by rfl,
        ← mul_assoc, ← map_mul, ← Nat.cast_mul, show (n.choose k * k.factorial) * (n - k) =
          n.choose (k + 1) * (k + 1).factorial by
          have hd := Nat.descFactorial_succ n k
          rw [Nat.descFactorial_eq_factorial_mul_choose,
            Nat.descFactorial_eq_factorial_mul_choose] at hd; linarith,
        MvPolynomial.C_eq_natCast]
    · have hnk : n = k := by omega
      subst hnk; simp
    · omega
    · simp

private lemma totalDegree_X_le_one {σ R : Type*} [CommRing R] (v : σ) :
    (MvPolynomial.X v : MvPolynomial σ R).totalDegree ≤ 1 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (MvPolynomial.X v : MvPolynomial σ R) 0]; simp
  · simp

/-- Algebra homomorphism setting all variables `< k` to `0`. -/
def evalZeroLt {R : Type*} [CommRing R] (k : ℕ) :
    MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R :=
  MvPolynomial.aeval fun v ↦ if v < k then 0 else MvPolynomial.X v

/-- Definitional unfolding of `evalZeroLt`. -/
theorem evalZeroLt_def {R : Type*} [CommRing R] (k : ℕ) :
    (evalZeroLt k : MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R) =
      MvPolynomial.aeval fun v ↦ if v < k then 0 else MvPolynomial.X v := by rfl

/-- Action of `evalZeroLt` on generators `X v`. -/
@[simp]
theorem evalZeroLt_X {R : Type*} [CommRing R] (k v : ℕ) :
    evalZeroLt k (MvPolynomial.X v : MvPolynomial ℕ R) =
      if v < k then 0 else MvPolynomial.X v := by
  simp [evalZeroLt]

/-- `evalZeroLt 0` is the identity. -/
theorem evalZeroLt_zero {R : Type*} [CommRing R] (P : MvPolynomial ℕ R) :
    evalZeroLt 0 P = P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P w hP => simp [map_mul, hP]

/-- `evalZeroLt k` does not increase total degree. -/
theorem evalZeroLt_totalDegree_le {R : Type*} [CommRing R] (k : ℕ) (P : MvPolynomial ℕ R) :
    (evalZeroLt k P).totalDegree ≤ P.totalDegree := by
  refine totalDegree_aeval_le _ (fun v ↦ ?_) P
  split_ifs
  · simp
  · exact totalDegree_X_le_one v

/-- Algebra homomorphism setting variable `v` to `0`. -/
def evalZeroAt {R : Type*} [CommRing R] (v : ℕ) :
    MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R :=
  MvPolynomial.aeval fun w ↦ if w = v then 0 else MvPolynomial.X w

/-- Definitional unfolding of `evalZeroAt`. -/
theorem evalZeroAt_def {R : Type*} [CommRing R] (v : ℕ) :
    (evalZeroAt v : MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R) =
      MvPolynomial.aeval fun w ↦ if w = v then 0 else MvPolynomial.X w := by rfl

/-- Action of `evalZeroAt` on generators `X w`. -/
@[simp]
theorem evalZeroAt_X {R : Type*} [CommRing R] (v w : ℕ) :
    evalZeroAt v (MvPolynomial.X w : MvPolynomial ℕ R) =
      if w = v then 0 else MvPolynomial.X w := by
  simp [evalZeroAt]

/-- `evalZeroAt v` does not increase total degree. -/
theorem evalZeroAt_totalDegree_le {R : Type*} [CommRing R] (v : ℕ) (P : MvPolynomial ℕ R) :
    (evalZeroAt v P).totalDegree ≤ P.totalDegree := by
  refine totalDegree_aeval_le _ (fun w ↦ ?_) P
  split_ifs
  · simp
  · exact totalDegree_X_le_one w

/-- Algebra homomorphism setting variable `v` to `1`. -/
def evalOneAt {R : Type*} [CommRing R] (v : ℕ) :
    MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R :=
  MvPolynomial.aeval fun w ↦ if w = v then 1 else MvPolynomial.X w

/-- Definitional unfolding of `evalOneAt`. -/
theorem evalOneAt_def {R : Type*} [CommRing R] (v : ℕ) :
    (evalOneAt v : MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R) =
      MvPolynomial.aeval fun w ↦ if w = v then 1 else MvPolynomial.X w := by rfl

/-- Action of `evalOneAt` on generators `X w`. -/
@[simp]
theorem evalOneAt_X {R : Type*} [CommRing R] (v w : ℕ) :
    evalOneAt v (MvPolynomial.X w : MvPolynomial ℕ R) =
      if w = v then 1 else MvPolynomial.X w := by
  simp [evalOneAt]

/-- `evalOneAt v` does not increase total degree. -/
theorem evalOneAt_totalDegree_le {R : Type*} [CommRing R] (v : ℕ) (P : MvPolynomial ℕ R) :
    (evalOneAt v P).totalDegree ≤ P.totalDegree := by
  refine totalDegree_aeval_le _ (fun w ↦ ?_) P
  split_ifs
  · simp
  · exact totalDegree_X_le_one w

/-- `evalZeroLt k` commutes with `pderiv u` when `k ≤ u`. -/
theorem evalZeroLt_pderiv_comm {R : Type*} [CommRing R] {k u : ℕ} (hku : k ≤ u)
    (P : MvPolynomial ℕ R) :
    MvPolynomial.pderiv u (evalZeroLt k P) = evalZeroLt k (MvPolynomial.pderiv u P) := by
  refine pderiv_aeval_comm _ u (by simp [not_lt.mpr hku]) (fun w hwu ↦ ?_) P
  split_ifs <;> simp [MvPolynomial.pderiv_X_of_ne hwu]

/-- `evalZeroAt v` commutes with `pderiv u` when `u ≠ v`. -/
theorem evalZeroAt_pderiv_comm {R : Type*} [CommRing R] {v u : ℕ} (hvu : u ≠ v)
    (P : MvPolynomial ℕ R) :
    MvPolynomial.pderiv u (evalZeroAt v P) = evalZeroAt v (MvPolynomial.pderiv u P) := by
  refine pderiv_aeval_comm _ u (by simp [hvu]) (fun w hwu ↦ ?_) P
  split_ifs <;> simp [MvPolynomial.pderiv_X_of_ne hwu]

/-- `evalOneAt v` commutes with `pderiv u` when `u ≠ v`. -/
theorem evalOneAt_pderiv_comm {R : Type*} [CommRing R] {v u : ℕ} (hvu : u ≠ v)
    (P : MvPolynomial ℕ R) :
    MvPolynomial.pderiv u (evalOneAt v P) = evalOneAt v (MvPolynomial.pderiv u P) := by
  refine pderiv_aeval_comm _ u (by simp [hvu]) (fun w hwu ↦ ?_) P
  split_ifs <;> simp [MvPolynomial.pderiv_X_of_ne hwu]

/-- `evalZeroLt k` fixes monomials supported strictly at indices `≥ k`. -/
theorem evalZeroLt_monToMvR_of_ge {R : Type*} [CommRing R] {k : ℕ} :
    ∀ l : List ℕ, (∀ v ∈ l, k ≤ v) →
      evalZeroLt k (monToMvR l : MvPolynomial ℕ R) = monToMvR l
  | [], _ => by simp
  | a :: as, h => by
    rw [monToMvR_cons, map_mul, evalZeroLt_X,
      ite_eq_right (not_lt.mpr (h a (List.mem_cons_self ..))),
      evalZeroLt_monToMvR_of_ge as (fun v hv ↦ h v (List.mem_cons_of_mem _ hv))]

/-- `evalZeroAt v` fixes monomials not containing `v`. -/
theorem evalZeroAt_monToMvR_of_notMem {R : Type*} [CommRing R] {v : ℕ} :
    ∀ l : List ℕ, v ∉ l → evalZeroAt v (monToMvR l : MvPolynomial ℕ R) = monToMvR l
  | [], _ => by simp
  | a :: as, h => by
    have hav : a ≠ v := fun heq ↦ h (heq ▸ List.mem_cons_self ..)
    have hvas : v ∉ as := fun hmem ↦ h (List.mem_cons_of_mem _ hmem)
    rw [monToMvR_cons, map_mul, evalZeroAt_X, ite_eq_right hav,
      evalZeroAt_monToMvR_of_notMem as hvas]

/-- `evalZeroLt (k + 1)` factors through `evalZeroAt k ∘ evalZeroLt k`. -/
theorem evalZeroLt_step {R : Type*} [CommRing R] (k : ℕ) (P : MvPolynomial ℕ R) :
    evalZeroLt (k + 1) P = evalZeroAt k (evalZeroLt k P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P w hP =>
    rw [map_mul, map_mul, map_mul, hP, evalZeroLt_X, evalZeroLt_X]
    congr 1; by_cases h1 : w < k
    · have h2 : w < k + 1 := by omega
      simp [h1, h2]
    · by_cases h2 : w = k
      · subst h2; simp
      · have h3 : ¬ (w < k + 1) := by omega
        simp [h1, h2, h3]

/-- Action of `evalZeroAt v` on `X v ^ k`. -/
theorem evalZeroAt_X_pow {R : Type*} [CommRing R] (v k : ℕ) :
    evalZeroAt v ((MvPolynomial.X v : MvPolynomial ℕ R) ^ k) = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp
  | succ k => simp [pow_succ]

/-- `evalZeroAt u` and `evalZeroAt v` commute. -/
theorem evalZeroAt_comm {R : Type*} [CommRing R] (u v : ℕ) (P : MvPolynomial ℕ R) :
    evalZeroAt u (evalZeroAt v P) = evalZeroAt v (evalZeroAt u P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P w hP =>
    rw [map_mul, map_mul, map_mul, map_mul, hP]; congr 1
    by_cases hwu : w = u
    · by_cases hwv : w = v
      · subst hwu; simp [← hwv]
      · subst hwu; simp [hwv]
    · by_cases hwv : w = v
      · subst hwv; simp [hwu]
      · simp [hwu, hwv]

/-- `evalZeroLt k` commutes with `expDiffOp D N` when `D` commutes with `evalZeroLt k`. -/
theorem evalZeroLt_comm_expDiffOp {R : Type*} [CommRing R] [Algebra ℚ R] {k N : ℕ}
    (D : MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R)
    (hcomm : ∀ P : MvPolynomial ℕ R, D (evalZeroLt k P) = evalZeroLt k (D P)) :
    ∀ (P : MvPolynomial ℕ R), evalZeroLt k (expDiffOp D N P) = expDiffOp D N (evalZeroLt k P) := by
  intro P
  have hpow : ∀ j : ℕ, (D ^ j) (evalZeroLt k P) = evalZeroLt k ((D ^ j) P) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_apply_eq_comp, ih, hcomm]; rfl
  simp only [expDiffOp_def, map_sum, AlgHom.map_smul_of_tower, hpow]

/-- `evalZeroAt v` commutes with `expDiffOp D N` when `D` commutes with `evalZeroAt v`. -/
theorem evalZeroAt_comm_expDiffOp {R : Type*} [CommRing R] [Algebra ℚ R] {v N : ℕ}
    (D : MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R)
    (hcomm : ∀ P : MvPolynomial ℕ R, D (evalZeroAt v P) = evalZeroAt v (D P)) :
    ∀ (P : MvPolynomial ℕ R), evalZeroAt v (expDiffOp D N P) = expDiffOp D N (evalZeroAt v P) := by
  intro P
  have hpow : ∀ j : ℕ, (D ^ j) (evalZeroAt v P) = evalZeroAt v ((D ^ j) P) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_apply_eq_comp, ih, hcomm]; rfl
  simp only [expDiffOp_def, map_sum, AlgHom.map_smul_of_tower, hpow]

/-- `evalOneAt v` commutes with `expDiffOp D N` when `D` commutes with `evalOneAt v`. -/
theorem evalOneAt_comm_expDiffOp {R : Type*} [CommRing R] [Algebra ℚ R] {v N : ℕ}
    (D : MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R)
    (hcomm : ∀ P : MvPolynomial ℕ R, D (evalOneAt v P) = evalOneAt v (D P)) :
    ∀ (P : MvPolynomial ℕ R), evalOneAt v (expDiffOp D N P) = expDiffOp D N (evalOneAt v P) := by
  intro P
  have hpow : ∀ j : ℕ, (D ^ j) (evalOneAt v P) = evalOneAt v ((D ^ j) P) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_apply_eq_comp, ih, hcomm]; rfl
  simp only [expDiffOp_def, map_sum, AlgHom.map_smul_of_tower, hpow]

/-- Evaluating at `reducedEvalFree p` absorbs `evalOneAt v` whenever `offLim ≤ v`. -/
theorem eval_reducedEvalFree_evalOneAt {R : Type*} [CommRing R] (p v : ℕ)
    (hv : 2 * (pairsNat p).length + (toffNat p).length ≤ v) (P : MvPolynomial ℕ R) :
    (evalOneAt v P).eval (reducedEvalFree p) = P.eval (reducedEvalFree p) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P w hP =>
    rw [map_mul, MvPolynomial.eval_mul, MvPolynomial.eval_mul, hP, evalOneAt_X]
    congr 1; by_cases hwv : w = v
    · subst hwv; rw [ite_eq_left rfl, map_one, MvPolynomial.eval_X, reducedEvalFree_def]
      dsimp only; rw [ite_eq_right (not_lt.mpr hv)]
    · simp [hwv]

/-- Evaluating at `reducedEvalFree p` absorbs `evalZeroLt k` whenever `k ≤ offLim`. -/
theorem eval_reducedEvalFree_evalZeroLt {R : Type*} [CommRing R] (p k : ℕ)
    (hk : k ≤ 2 * (pairsNat p).length + (toffNat p).length) (P : MvPolynomial ℕ R) :
    (evalZeroLt k P).eval (reducedEvalFree p) = P.eval (reducedEvalFree p) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P w hP =>
    rw [map_mul, MvPolynomial.eval_mul, MvPolynomial.eval_mul, hP, evalZeroLt_X]
    congr 1; by_cases hwk : w < k
    · rw [ite_eq_left hwk, map_zero, MvPolynomial.eval_X, reducedEvalFree_def]
      dsimp only; rw [ite_eq_left (lt_of_lt_of_le hwk hk)]
    · simp [hwk]

end

end AevalAndSpecializations

section SingleModeContractions

/-- Integer contraction factor `(-2)^j * j!` for matched conjugate pair monomials. -/
@[expose] def intNegTwoPowFac (j : ℕ) : ℤ :=
  ((-2 : ℤ) ^ j) * (j.factorial : ℤ)

/-- Definitional unfolding of `intNegTwoPowFac`. -/
theorem intNegTwoPowFac_def (j : ℕ) :
    intNegTwoPowFac j = ((-2 : ℤ) ^ j) * (j.factorial : ℤ) := by rfl

/-- Integer Wick factor `(2k)! / k!` for an even power of an off-diagonal variable. -/
@[expose] def intEvenPairFactor (k : ℕ) : ℤ :=
  (((2 * k).factorial / k.factorial : ℕ) : ℤ)

/-- Definitional unfolding of `intEvenPairFactor`. -/
theorem intEvenPairFactor_def (k : ℕ) :
    intEvenPairFactor k = (((2 * k).factorial / k.factorial : ℕ) : ℤ) := by rfl

/-- Integer binomial-factorial coefficient `u.choose k * v.choose k * k! * (-2)^k` for a single
`offLim` pair contraction. -/
@[expose] def tdCoeff (u v k : ℕ) : ℤ :=
  (((u.choose k * v.choose k * k.factorial : ℕ) : ℤ) * ((-2 : ℤ) ^ k))

/-- Definitional unfolding of `tdCoeff`. -/
theorem tdCoeff_def (u v k : ℕ) :
    tdCoeff u v k = (((u.choose k * v.choose k * k.factorial : ℕ) : ℤ) * ((-2 : ℤ) ^ k)) := by
  rfl

noncomputable section

private lemma pderiv_iterate_X_pow_ne {R : Type*} [CommRing R] {u v : ℕ} (huv : u ≠ v)
    (k n : ℕ) :
    MvPolynomial.pderiv u ((MvPolynomial.pderiv v)^[k]
      ((MvPolynomial.X v : MvPolynomial ℕ R) ^ n)) = 0 := by
  rw [iterate_pderiv_X_pow]; split_ifs
  · rw [show ((n.choose k * k.factorial : ℕ) : MvPolynomial ℕ R) =
        MvPolynomial.C _ from rfl, MvPolynomial.pderiv_C_mul, pderiv_X_pow_ne huv, mul_zero]
  · simp

/-- Exact action of `expDiffOp ((-2 * c) • (pderiv u ∘ pderiv v)) N` on `X u ^ a * X v ^ b * rest`
when `u ≠ v`, `rest` is independent of `u, v`, and `min a b ≤ N`. -/
theorem expDiffOp_pair {R : Type*} [CommRing R] [Algebra ℚ R] (c : R) (u v : ℕ)
    (huv : u ≠ v) (a b N : ℕ) (hminN : Nat.min a b ≤ N) (rest : MvPolynomial ℕ R)
    (hu_rest : MvPolynomial.pderiv u rest = 0)
    (hv_rest : MvPolynomial.pderiv v rest = 0) :
    let D := (-2 * c) • ((MvPolynomial.pderiv u).toLinearMap ∘ₗ
      (MvPolynomial.pderiv v).toLinearMap)
    expDiffOp D N (MvPolynomial.X u ^ a * MvPolynomial.X v ^ b * rest) =
      ∑ k ∈ Finset.range (Nat.min a b + 1),
        (tdCoeff a b k : MvPolynomial ℕ R) * MvPolynomial.C (c ^ k) *
          (MvPolynomial.X u ^ (a - k) * MvPolynomial.X v ^ (b - k) * rest) := by
  intro D
  have hD_pow : ∀ k : ℕ, (D ^ k) (MvPolynomial.X u ^ a * MvPolynomial.X v ^ b * rest) =
      ((-2 * c) ^ k) • ((MvPolynomial.pderiv u)^[k] (MvPolynomial.X u ^ a) *
        (MvPolynomial.pderiv v)^[k] (MvPolynomial.X v ^ b) * rest) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.map_smul, pow_succ, mul_smul]
      congr 1
      change (-2 * c) • MvPolynomial.pderiv u (MvPolynomial.pderiv v _) = _
      congr 1
      have hpu_B : MvPolynomial.pderiv u ((MvPolynomial.pderiv v)^[k]
          ((MvPolynomial.X v : MvPolynomial ℕ R) ^ b)) = 0 :=
        pderiv_iterate_X_pow_ne huv k b
      have hpv_A : MvPolynomial.pderiv v ((MvPolynomial.pderiv u)^[k]
          ((MvPolynomial.X u : MvPolynomial ℕ R) ^ a)) = 0 :=
        pderiv_iterate_X_pow_ne huv.symm k a
      have huv_AB : MvPolynomial.pderiv u (MvPolynomial.pderiv v
          ((MvPolynomial.pderiv u)^[k] ((MvPolynomial.X u : MvPolynomial ℕ R) ^ a) *
            (MvPolynomial.pderiv v)^[k] ((MvPolynomial.X v : MvPolynomial ℕ R) ^ b))) =
          MvPolynomial.pderiv u
            ((MvPolynomial.pderiv u)^[k] ((MvPolynomial.X u : MvPolynomial ℕ R) ^ a)) *
            MvPolynomial.pderiv v
              ((MvPolynomial.pderiv v)^[k] ((MvPolynomial.X v : MvPolynomial ℕ R) ^ b)) := by
        rw [MvPolynomial.pderiv_mul, hpv_A, zero_mul, zero_add, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_comm u v, hpu_B, map_zero, mul_zero, add_zero]
      rw [MvPolynomial.pderiv_mul, hv_rest, mul_zero, add_zero, MvPolynomial.pderiv_mul,
        hu_rest, mul_zero, add_zero, huv_AB,
        ← Function.iterate_succ_apply' (MvPolynomial.pderiv u),
        ← Function.iterate_succ_apply' (MvPolynomial.pderiv v)]
  rw [expDiffOp_def, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hminN))
    (fun k _ hk ↦ ?_)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ Nat.min a b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hka : k ≤ a := le_trans hk_le (Nat.min_le_left a b)
    have hkb : k ≤ b := le_trans hk_le (Nat.min_le_right a b)
    rw [hD_pow k, iterate_pderiv_X_pow u k a, iterate_pderiv_X_pow v k b,
      ite_eq_left hka, ite_eq_left hkb, smul_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    have hkfac_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hq_cancel : algebraMap ℚ R (k.factorial : ℚ)⁻¹ * ((k.factorial : ℕ) : R) = 1 := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ hkfac_ne, map_one]
    have hcoeff : MvPolynomial.C (algebraMap ℚ R (k.factorial : ℚ)⁻¹ * (-2 * c) ^ k) *
        (((a.choose k * k.factorial : ℕ) : MvPolynomial ℕ R) * MvPolynomial.X u ^ (a - k) *
          (((b.choose k * k.factorial : ℕ) : MvPolynomial ℕ R) *
            MvPolynomial.X v ^ (b - k)) * rest) =
        (tdCoeff a b k : MvPolynomial ℕ R) * MvPolynomial.C (c ^ k) *
          (MvPolynomial.X u ^ (a - k) * MvPolynomial.X v ^ (b - k) * rest) := by
      rw [tdCoeff_def, Int.cast_mul, Int.cast_pow, Int.cast_natCast, mul_pow,
        ← MvPolynomial.C_eq_natCast, ← MvPolynomial.C_eq_natCast,
        ← MvPolynomial.C_eq_natCast,
        show ((-2 : ℤ) : MvPolynomial ℕ R) = MvPolynomial.C (-2 : R) by
          rw [Int.cast_neg, Int.cast_ofNat, map_neg, map_ofNat],
        ← map_pow]
      have hc_eq : algebraMap ℚ R (k.factorial : ℚ)⁻¹ * ((-2 : R) ^ k * c ^ k) *
            ((a.choose k * k.factorial : ℕ) : R) * ((b.choose k * k.factorial : ℕ) : R) =
          (((a.choose k * b.choose k * k.factorial : ℕ) : R) * (-2 : R) ^ k) * c ^ k := by
        simp only [Nat.cast_mul]
        calc algebraMap ℚ R (k.factorial : ℚ)⁻¹ * ((-2 : R) ^ k * c ^ k) *
              ((a.choose k : R) * (k.factorial : R)) * ((b.choose k : R) * (k.factorial : R))
            = (algebraMap ℚ R (k.factorial : ℚ)⁻¹ * ((k.factorial : ℕ) : R)) *
                ((a.choose k : R) * (b.choose k : R) * (k.factorial : R)) *
                (-2 : R) ^ k * c ^ k := by ring
          _ = ((a.choose k : R) * (b.choose k : R) * (k.factorial : R)) *
                (-2 : R) ^ k * c ^ k := by rw [hq_cancel, one_mul]
          _ = _ := by ring
      calc MvPolynomial.C (algebraMap ℚ R (k.factorial : ℚ)⁻¹ * ((-2 : R) ^ k * c ^ k)) *
            (MvPolynomial.C ((a.choose k * k.factorial : ℕ) : R) * MvPolynomial.X u ^ (a - k) *
              (MvPolynomial.C ((b.choose k * k.factorial : ℕ) : R) *
                MvPolynomial.X v ^ (b - k)) * rest)
          = MvPolynomial.C (algebraMap ℚ R (k.factorial : ℚ)⁻¹ * ((-2 : R) ^ k * c ^ k) *
              ((a.choose k * k.factorial : ℕ) : R) * ((b.choose k * k.factorial : ℕ) : R)) *
              (MvPolynomial.X u ^ (a - k) * MvPolynomial.X v ^ (b - k) * rest) := by
            simp only [map_mul]; ring
        _ = MvPolynomial.C ((((a.choose k * b.choose k * k.factorial : ℕ) : R) *
              (-2 : R) ^ k) * c ^ k) *
              (MvPolynomial.X u ^ (a - k) * MvPolynomial.X v ^ (b - k) * rest) := by rw [hc_eq]
        _ = _ := by simp only [map_mul]
    exact hcoeff
  · have hk_gt : Nat.min a b < k := by simp only [Finset.mem_range, not_lt] at hk; omega
    rw [hD_pow k, iterate_pderiv_X_pow u k a, iterate_pderiv_X_pow v k b]
    have hlt := min_lt_iff.mp hk_gt
    rcases lt_or_ge a b with hab | hba
    · have hka : ¬ k ≤ a := by omega
      simp [hka]
    · have hkb : ¬ k ≤ b := by omega
      simp [hkb]

/-- Single conjugate-pair Gaussian contraction with evaluation at `u = 0, v = 0`. -/
theorem pairOp_single_eval {R : Type*} [CommRing R] [Algebra ℚ R] (c : R) (u v : ℕ)
    (huv : u ≠ v) (a b N : ℕ) (hminN : Nat.min a b ≤ N) (rest : MvPolynomial ℕ R)
    (hu_rest : MvPolynomial.pderiv u rest = 0)
    (hv_rest : MvPolynomial.pderiv v rest = 0)
    (hzu : evalZeroAt u rest = rest)
    (hzv : evalZeroAt v rest = rest) :
    let D := (-2 * c) • ((MvPolynomial.pderiv u).toLinearMap ∘ₗ
      (MvPolynomial.pderiv v).toLinearMap)
    evalZeroAt u (evalZeroAt v (expDiffOp D N
        (MvPolynomial.X u ^ a * MvPolynomial.X v ^ b * rest))) =
      if a = b then (intNegTwoPowFac a : MvPolynomial ℕ R) * MvPolynomial.C (c ^ a) * rest
      else 0 := by
  intro D
  have hC (w : ℕ) (r : R) :
      evalZeroAt w (MvPolynomial.C r : MvPolynomial ℕ R) = MvPolynomial.C r := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
  rw [expDiffOp_pair c u v huv a b N hminN rest hu_rest hv_rest, map_sum, map_sum]
  have hterm (k : ℕ) (hk : k ∈ Finset.range (Nat.min a b + 1)) :
      evalZeroAt u (evalZeroAt v ((tdCoeff a b k : MvPolynomial ℕ R) * MvPolynomial.C (c ^ k) *
        (MvPolynomial.X u ^ (a - k) * MvPolynomial.X v ^ (b - k) * rest))) =
      if k = a ∧ k = b then
        (intNegTwoPowFac a : MvPolynomial ℕ R) * MvPolynomial.C (c ^ a) * rest
      else 0 := by
    have hk_le : k ≤ Nat.min a b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hk_a : k ≤ a := le_trans hk_le (Nat.min_le_left a b)
    have hk_b : k ≤ b := le_trans hk_le (Nat.min_le_right a b)
    have hXv : evalZeroAt v ((MvPolynomial.X v : MvPolynomial ℕ R) ^ (b - k)) =
        if b - k = 0 then 1 else 0 := evalZeroAt_X_pow v (b - k)
    have hXu_v : evalZeroAt v ((MvPolynomial.X u : MvPolynomial ℕ R) ^ (a - k)) =
        MvPolynomial.X u ^ (a - k) := by
      rw [map_pow, evalZeroAt_X, ite_eq_right huv]
    have hXu : evalZeroAt u ((MvPolynomial.X u : MvPolynomial ℕ R) ^ (a - k)) =
        if a - k = 0 then 1 else 0 := evalZeroAt_X_pow u (a - k)
    have htd : (tdCoeff a b k : MvPolynomial ℕ R) = MvPolynomial.C (tdCoeff a b k : R) := by
      simp
    rw [htd, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
      hC, hC, hC, hC, hzv, hzu, hXu_v, hXv, hXu]
    rw [show evalZeroAt u (if b - k = 0 then (1 : MvPolynomial ℕ R) else 0) =
      (if b - k = 0 then 1 else 0) by split_ifs <;> simp]
    by_cases hka : k = a
    · subst hka; by_cases hkb : k = b
      · subst hkb
        simp only [↓reduceIte, true_and, Nat.sub_self, mul_one, one_mul]
        rw [show (intNegTwoPowFac k : MvPolynomial ℕ R) =
          MvPolynomial.C (intNegTwoPowFac k : R) by simp]
        refine congrArg (· * MvPolynomial.C (c ^ k) * rest) (congrArg MvPolynomial.C ?_)
        rw [tdCoeff_def, intNegTwoPowFac_def, Nat.choose_self, one_mul, one_mul]
        push_cast; ring
      · have hbne : b - k ≠ 0 := by omega
        simp [hkb, hbne]
    · have hane : a - k ≠ 0 := by omega
      simp [hka, hane]
  rw [Finset.sum_congr rfl hterm]
  by_cases hab : a = b
  · subst hab; rw [ite_eq_left rfl, show a.min a = a from Nat.min_self a, Finset.sum_eq_single a]
    · simp
    · intro k _ hka; simp [hka]
    · intro ha; simp at ha
  · rw [ite_eq_right hab]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with h
    · exact absurd (h.1.symm.trans h.2) hab
    · rfl

/-- Single diagonal Gaussian contraction `expDiffOp (c • (pderiv v)^2) N (X v ^ cnt * rest)`
evaluated at `v = 0`. -/
theorem diagSelfOp_single_eval {R : Type*} [CommRing R] [Algebra ℚ R] (c : R) (v : ℕ)
    (cnt N : ℕ) (hcntN : cnt ≤ 2 * N + 1) (rest : MvPolynomial ℕ R)
    (hv_rest : MvPolynomial.pderiv v rest = 0)
    (hzv : evalZeroAt v rest = rest) :
    let D := c • ((MvPolynomial.pderiv v).toLinearMap ∘ₗ (MvPolynomial.pderiv v).toLinearMap)
    evalZeroAt v (expDiffOp D N (MvPolynomial.X v ^ cnt * rest)) =
      if cnt % 2 = 0 then
        (intEvenPairFactor (cnt / 2) : MvPolynomial ℕ R) * MvPolynomial.C (c ^ (cnt / 2)) * rest
      else 0 := by
  intro D
  have hC (r : R) : evalZeroAt v (MvPolynomial.C r : MvPolynomial ℕ R) = MvPolynomial.C r := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
  have hD_pow : ∀ k : ℕ, (D ^ k) (MvPolynomial.X v ^ cnt * rest) =
      (c ^ k) • ((MvPolynomial.pderiv v)^[2 * k] (MvPolynomial.X v ^ cnt) * rest) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.map_smul, pow_succ, mul_smul]
      congr 1
      change c • MvPolynomial.pderiv v (MvPolynomial.pderiv v _) = _
      congr 1
      rw [MvPolynomial.pderiv_mul, hv_rest, mul_zero, add_zero,
        MvPolynomial.pderiv_mul, hv_rest, mul_zero, add_zero,
        ← Function.iterate_succ_apply' (MvPolynomial.pderiv v),
        ← Function.iterate_succ_apply' (MvPolynomial.pderiv v),
        show (2 * k).succ.succ = 2 * (k + 1) by omega]
  rw [expDiffOp_def, map_sum]
  have hterm (k : ℕ) :
      evalZeroAt v (algebraMap ℚ R (k.factorial : ℚ)⁻¹ •
        (D ^ k) (MvPolynomial.X v ^ cnt * rest)) =
      if 2 * k = cnt then
        (intEvenPairFactor k : MvPolynomial ℕ R) * MvPolynomial.C (c ^ k) * rest
      else 0 := by
    rw [AlgHom.map_smul_of_tower, hD_pow, map_smul, iterate_pderiv_X_pow]
    split_ifs with hk1 hk2 hk2
    · rw [map_mul, map_mul, hzv,
        show ((cnt.choose (2 * k) * (2 * k).factorial : ℕ) : MvPolynomial ℕ R) =
          MvPolynomial.C _ from rfl, hC, evalZeroAt_X_pow]
      subst hk2
      have hdiv : ((2 * k).factorial / k.factorial : ℕ) * k.factorial = (2 * k).factorial := by
        refine Nat.div_mul_cancel ?_
        have hch := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
        rw [show 2 * k - k = k by omega] at hch
        exact ⟨(2 * k).choose k * k.factorial, by linarith⟩
      have hkfac_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hq : algebraMap ℚ R (k.factorial : ℚ)⁻¹ * (((2 * k).factorial : ℕ) : R) =
          (((2 * k).factorial / k.factorial : ℕ) : R) := by
        calc algebraMap ℚ R (k.factorial : ℚ)⁻¹ * (((2 * k).factorial : ℕ) : R)
            = algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
                ((((2 * k).factorial / k.factorial : ℕ) * k.factorial : ℕ) : R) := by
              rw [hdiv]
          _ = (((2 * k).factorial / k.factorial : ℕ) : R) *
                (algebraMap ℚ R (k.factorial : ℚ)⁻¹ * ((k.factorial : ℕ) : R)) := by
              rw [Nat.cast_mul]; ring
          _ = (((2 * k).factorial / k.factorial : ℕ) : R) := by
              rw [← map_natCast (algebraMap ℚ R) k.factorial, ← map_mul,
                inv_mul_cancel₀ hkfac_ne, map_one, mul_one]
      rw [Nat.sub_self, ite_eq_left rfl, mul_one, Algebra.smul_def, Algebra.smul_def,
        MvPolynomial.algebraMap_eq, Nat.choose_self, one_mul, intEvenPairFactor_def,
        show ((↑((2 * k).factorial / k.factorial) : ℤ) : MvPolynomial ℕ R) =
          MvPolynomial.C (((2 * k).factorial / k.factorial : ℕ) : R) by
          rw [Int.cast_natCast, ← MvPolynomial.C_eq_natCast]]
      have hc_eq : MvPolynomial.C (algebraMap ℚ R (k.factorial : ℚ)⁻¹) *
          (MvPolynomial.C (c ^ k) * (MvPolynomial.C (((2 * k).factorial : ℕ) : R) * rest)) =
          MvPolynomial.C (((2 * k).factorial / k.factorial : ℕ) : R) *
            MvPolynomial.C (c ^ k) * rest := by
        calc MvPolynomial.C (algebraMap ℚ R (k.factorial : ℚ)⁻¹) *
              (MvPolynomial.C (c ^ k) * (MvPolynomial.C (((2 * k).factorial : ℕ) : R) * rest))
            = (MvPolynomial.C (algebraMap ℚ R (k.factorial : ℚ)⁻¹) *
                MvPolynomial.C (((2 * k).factorial : ℕ) : R)) * MvPolynomial.C (c ^ k) * rest := by
                ring
          _ = MvPolynomial.C (algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
                (((2 * k).factorial : ℕ) : R)) * MvPolynomial.C (c ^ k) * rest := by
                rw [← map_mul]
          _ = _ := by rw [hq]
      exact hc_eq
    · rw [map_mul, map_mul, hzv,
        show ((cnt.choose (2 * k) * (2 * k).factorial : ℕ) : MvPolynomial ℕ R) =
          MvPolynomial.C _ from rfl, hC, evalZeroAt_X_pow]
      have hne : cnt - 2 * k ≠ 0 := by omega
      simp [hne]
    · omega
    · simp
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  by_cases heven : cnt % 2 = 0
  · rw [ite_eq_left heven, Finset.sum_eq_single (cnt / 2)]
    · rw [ite_eq_left (by omega)]
    · intro k _ hk; rw [ite_eq_right (by omega)]
    · intro hk; exfalso; apply hk; rw [Finset.mem_range]; omega
  · rw [ite_eq_right heven]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [ite_eq_right (by omega)]

end

end SingleModeContractions

end Papers.arxiv_2510_20398
