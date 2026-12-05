module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gareth Speight, Scott Zimmerman,
   "Directional Pliability, Whitney Extension, and Lusin Approximation for Curves in Carnot
   Groups", arXiv:2505.14678v1, https://arxiv.org/abs/2505.14678. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14678.BCHStructure

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Cassano's Subadditive Box Norm in Exponential Coordinates of the First Kind

This module formalizes Cassano's subadditive homogeneous box norm on `TauCeti.NilpotentBCHGroup 𝔤`
from Gareth Speight and Scott Zimmerman, *Directional Pliability, Whitney Extension, and Lusin
Approximation for Curves in Carnot Groups* (`arXiv:2505.14678v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2505.14678».AdaptedCarnotBasis.stratumNorm`: Euclidean norm `|x̂_k|` of the
  `(k + 1)`-th stratum coordinate block.
- `Papers.«arxiv-2505.14678».AdaptedCarnotBasis.boxNorm`: Cassano's box norm
  `‖x‖_Box := max_{k=1..s} λ_k |x̂_k|^{1/k}`.
- `Papers.«arxiv-2505.14678».exists_boxNorm_subadditive`: existence of positive stratum weights
  `lam : Fin s → ℝ` making `B.boxNorm lam` a subadditive, symmetric, definite, `1`-homogeneous
  norm on `TauCeti.NilpotentBCHGroup 𝔤`.

## Source correspondence

- `main.tex` (`arXiv:2505.14678v1`), Section 2.1
  (`\cite{Cas16}`, lines 356--362):
  `AdaptedCarnotBasis.stratumNorm`, `AdaptedCarnotBasis.boxNorm`, `exists_boxNorm_subadditive`.

-/

public section

namespace Papers.arxiv_2505_14678

/-! ### Cassano's Subadditive Box Norm in Exponential Coordinates of the First Kind -/

section BCHBoxNorm

namespace AdaptedCarnotBasis

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  {V : ℕ → Submodule ℝ 𝔤} [GradedLieAlgebra V] {s n : ℕ}

/-- Euclidean norm `|x̂_k|` of the `(k + 1)`-th stratum coordinate block (`k : Fin s`) of an
element `x : Fin n → ℝ` with respect to an adapted Carnot basis `B`. -/
@[expose] noncomputable def stratumNorm (B : AdaptedCarnotBasis 𝔤 V s n) (x : Fin n → ℝ)
    (k : Fin s) : ℝ :=
  Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ B.d i = k.val + 1), (x i) ^ 2)

/-- Definitional unfolding of `AdaptedCarnotBasis.stratumNorm`. -/
theorem stratumNorm_def (B : AdaptedCarnotBasis 𝔤 V s n) (x : Fin n → ℝ) (k : Fin s) :
    B.stratumNorm x k =
      Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ B.d i = k.val + 1), (x i) ^ 2) := rfl

/-- Cassano's **box norm** `‖x‖_Box := max_{k=1..s} λ_k |x̂_k|^{1/k}` on exponential coordinates of
the first kind (`x : Fin n → ℝ`), returning `0` if `s = 0`. -/
@[expose] noncomputable def boxNorm (B : AdaptedCarnotBasis 𝔤 V s n) (lam : Fin s → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  if hs : 0 < s then
    Finset.univ.sup' ⟨⟨0, hs⟩, Finset.mem_univ _⟩
      fun k ↦ lam k * (B.stratumNorm x k) ^ (1 / (k.val + 1 : ℝ))
  else 0

/-- Definitional unfolding of `AdaptedCarnotBasis.boxNorm` when `0 < s`. -/
theorem boxNorm_of_pos (B : AdaptedCarnotBasis 𝔤 V s n) (hs : 0 < s) (lam : Fin s → ℝ)
    (x : Fin n → ℝ) :
    B.boxNorm lam x =
      Finset.univ.sup' ⟨⟨0, hs⟩, Finset.mem_univ _⟩
        (fun k ↦ lam k * (B.stratumNorm x k) ^ (1 / (k.val + 1 : ℝ))) := by
  dsimp [boxNorm]
  split_ifs; rfl

end AdaptedCarnotBasis

private theorem binomial_cross_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ k : ℕ, 1 ≤ k →
      a ^ (k + 1) + b ^ (k + 1) + a * b * (a + b) ^ (k - 1) ≤ (a + b) ^ (k + 1) := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp; nlinarith
    · have ih' := ih (by omega)
      simp only [Nat.add_sub_cancel] at ih' ⊢
      have hab : 0 ≤ a + b := add_nonneg ha hb
      have hmul := mul_le_mul_of_nonneg_left ih' hab
      have heq1 : (a + b) * (a ^ (m + 2) + b ^ (m + 2) + a * b * (a + b) ^ m) =
          a ^ (m + 3) + b ^ (m + 3) + a * b ^ (m + 2) + b * a ^ (m + 2) +
            a * b * (a + b) ^ (m + 1) := by ring
      have heq2 : (a + b) * (a + b) ^ (m + 2) = (a + b) ^ (m + 3) := by ring
      rw [heq1, heq2] at hmul
      have hnn1 : 0 ≤ a * b ^ (m + 2) := mul_nonneg ha (pow_nonneg hb _)
      have hnn2 : 0 ≤ b * a ^ (m + 2) := mul_nonneg hb (pow_nonneg ha _)
      linarith

private theorem stratumNorm_add_le {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {V : ℕ → Submodule ℝ 𝔤} [GradedLieAlgebra V] {s n : ℕ}
    (B : AdaptedCarnotBasis 𝔤 V s n) (x y : Fin n → ℝ) (k : Fin s) :
    B.stratumNorm (x + y) k ≤ B.stratumNorm x k + B.stratumNorm y k := by
  let S := Finset.univ.filter (fun i : Fin n ↦ B.d i = k.val + 1)
  let ux : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ if i ∈ S then x i else 0)
  let uy : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ if i ∈ S then y i else 0)
  have hnx : ‖ux‖ = B.stratumNorm x k := by
    rw [EuclideanSpace.norm_eq, AdaptedCarnotBasis.stratumNorm_def]
    congr 1; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖if i ∈ S then x i else 0‖ ^ 2 = if B.d i = k.val + 1 then x i ^ 2 else 0
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> simp
  have hny : ‖uy‖ = B.stratumNorm y k := by
    rw [EuclideanSpace.norm_eq, AdaptedCarnotBasis.stratumNorm_def]
    congr 1; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖if i ∈ S then y i else 0‖ ^ 2 = if B.d i = k.val + 1 then y i ^ 2 else 0
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> simp
  have hnsum : ‖ux + uy‖ = B.stratumNorm (x + y) k := by
    rw [EuclideanSpace.norm_eq, AdaptedCarnotBasis.stratumNorm_def]
    congr 1; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖(if i ∈ S then x i else 0) + (if i ∈ S then y i else 0)‖ ^ 2 =
      if B.d i = k.val + 1 then (x i + y i) ^ 2 else 0
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> simp
  rw [← hnsum, ← hnx, ← hny]
  exact norm_add_le ux uy

/-- **Cassano's Box Norm Theorem** (Cassano 2016): for any adapted Carnot basis `B` of a stratified
Carnot Lie algebra `𝔤` of step `s`, there exist strictly positive constants `lam : Fin s → ℝ`
(`0 < lam k`) such that `B.boxNorm lam` defines a subadditive, symmetric, definite,
`1`-homogeneous norm on `TauCeti.NilpotentBCHGroup 𝔤` in exponential coordinates of the first kind:
1. `B.boxNorm lam 0 = 0` and `0 < B.boxNorm lam x ↔ x ≠ 0`,
2. `B.boxNorm lam (-x) = B.boxNorm lam x` (inversion symmetry `‖x⁻¹‖_Box = ‖x‖_Box`),
3. `B.boxNorm lam (fun i ↦ r ^ B.d i * x i) = r * B.boxNorm lam x` for `r ≥ 0`, and
4. `B.boxNorm lam (x *_{BCH} y) ≤ B.boxNorm lam x + B.boxNorm lam y` for all `x, y : Fin n → ℝ`. -/
theorem exists_boxNorm_subadditive {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {V : ℕ → Submodule ℝ 𝔤} [GradedLieAlgebra V] {s n : ℕ}
    (B : AdaptedCarnotBasis 𝔤 V s n) :
    let _ : Module ℚ 𝔤 := Module.compHom 𝔤 (algebraMap ℚ ℝ)
    let _ : LieRing.IsNilpotent 𝔤 :=
      LieAlgebra.isNilpotent_of_isCarnotStratification B.isStratification
    ∃ lam : Fin s → ℝ,
      (∀ k : Fin s, 0 < lam k) ∧
      (∀ x : Fin n → ℝ, 0 ≤ B.boxNorm lam x) ∧
      (∀ x : Fin n → ℝ, B.boxNorm lam x = 0 ↔ x = 0) ∧
      (∀ x : Fin n → ℝ, B.boxNorm lam (-x) = B.boxNorm lam x) ∧
      (∀ (x : Fin n → ℝ) {r : ℝ}, 0 ≤ r →
        B.boxNorm lam (fun i ↦ r ^ B.d i * x i) = r * B.boxNorm lam x) ∧
      (∀ x y : Fin n → ℝ,
        B.boxNorm lam
          (B.basis.equivFun
            (TauCeti.NilpotentBCHGroup.exp (B.basis.equivFun.symm x) *
              TauCeti.NilpotentBCHGroup.exp (B.basis.equivFun.symm y)).log) ≤
          B.boxNorm lam x + B.boxNorm lam y) := by
  let _ : Module ℚ 𝔤 := Module.compHom 𝔤 (algebraMap ℚ ℝ)
  let _ : LieRing.IsNilpotent 𝔤 :=
    LieAlgebra.isNilpotent_of_isCarnotStratification B.isStratification
  by_cases hs : 0 < s
  · obtain ⟨Q, hQ_law, hQ_hor, hQ_anti, _, hQ_wh, hQ_vars⟩ := bch_groupLaw_structure B
    let killLeft : MvPolynomial (Fin n ⊕ Fin n) ℝ →+* MvPolynomial (Fin n) ℝ :=
      (MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim 0 MvPolynomial.X))
    let killRight : MvPolynomial (Fin n ⊕ Fin n) ℝ →+* MvPolynomial (Fin n) ℝ :=
      (MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim MvPolynomial.X 0))
    have hkillL_Q : ∀ i : Fin n, killLeft (Q i) = 0 := fun i ↦ by
      by_cases hi : i.val < B.horRank
      · rw [hQ_hor i hi, map_zero]
      · have hmem := hQ_anti i (Nat.le_of_not_lt hi)
        rw [← RingHom.mem_ker]
        refine Ideal.span_le.mpr ?_ hmem
        rintro p ⟨j, ℓ, _, _, rfl⟩
        simp only [SetLike.mem_coe, RingHom.mem_ker, killLeft, map_sub, map_mul,
          MvPolynomial.eval₂Hom_X', Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, sub_self]
    have hkillR_Q : ∀ i : Fin n, killRight (Q i) = 0 := fun i ↦ by
      by_cases hi : i.val < B.horRank
      · rw [hQ_hor i hi, map_zero]
      · have hmem := hQ_anti i (Nat.le_of_not_lt hi)
        rw [← RingHom.mem_ker]
        refine Ideal.span_le.mpr ?_ hmem
        rintro p ⟨j, ℓ, _, _, rfl⟩
        simp only [SetLike.mem_coe, RingHom.mem_ker, killRight, map_sub, map_mul,
          MvPolynomial.eval₂Hom_X', Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, sub_self]
    have hmon_both : ∀ (i : Fin n) (μ : (Fin n ⊕ Fin n) →₀ ℕ), μ ∈ (Q i).support →
        (∃ j : Fin n, 0 < μ (Sum.inl j)) ∧ (∃ ℓ : Fin n, 0 < μ (Sum.inr ℓ)) := by
      have hprod_mon : ∀ (f : Fin n → ℕ) (S : Finset (Fin n)),
          (∏ k ∈ S, (MvPolynomial.X k : MvPolynomial (Fin n) ℝ) ^ f k) =
            MvPolynomial.monomial (∑ k ∈ S, Finsupp.single k (f k)) 1 := by
        intro f S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      have hsum_single : ∀ (f : Fin n → ℕ) (S : Finset (Fin n)) (k : Fin n),
          (∑ a ∈ S, Finsupp.single a (f a)) k = if k ∈ S then f k else 0 := by
        intro f S k
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.sum_insert ha, Finsupp.add_apply, ih]
          by_cases hka : k = a
          · subst hka; simp [ha]
          · simp [hka]
      have htermL : ∀ (μ : (Fin n ⊕ Fin n) →₀ ℕ) (c : ℝ),
          killLeft (MvPolynomial.monomial μ c) =
            if ∀ j : Fin n, μ (Sum.inl j) = 0 then
              MvPolynomial.monomial (μ.comapDomain Sum.inr Sum.inr_injective.injOn) c
            else 0 := by
        intro μ c
        dsimp only [killLeft]
        rw [MvPolynomial.eval₂Hom_monomial]
        split_ifs with h
        · have heq : (μ.prod fun v k ↦ (Sum.elim 0 MvPolynomial.X v : MvPolynomial (Fin n) ℝ) ^ k) =
              MvPolynomial.monomial (μ.comapDomain Sum.inr Sum.inr_injective.injOn) 1 := by
            rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _), Fintype.prod_sum_type]
            · simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
              have h1 : (∏ j : Fin n, (0 : MvPolynomial (Fin n) ℝ) ^ μ (Sum.inl j)) = 1 :=
                Finset.prod_eq_one fun j _ ↦ by rw [h j, pow_zero]
              rw [h1, one_mul, hprod_mon]
              congr 2; ext ℓ
              rw [Finsupp.comapDomain_apply, hsum_single]
              simp
            · intro _ _; simp
          rw [heq, MvPolynomial.C_mul_monomial, mul_one]
        · push Not at h
          obtain ⟨j, hj⟩ := h
          have h0 :
              (μ.prod fun v k ↦
                (Sum.elim 0 MvPolynomial.X v : MvPolynomial (Fin n) ℝ) ^ k) = 0 := by
            rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _), Fintype.prod_sum_type]
            · refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ j) ?_) _
              simp [zero_pow hj]
            · intro _ _; simp
          rw [h0, mul_zero]
      have htermR : ∀ (μ : (Fin n ⊕ Fin n) →₀ ℕ) (c : ℝ),
          killRight (MvPolynomial.monomial μ c) =
            if ∀ ℓ : Fin n, μ (Sum.inr ℓ) = 0 then
              MvPolynomial.monomial (μ.comapDomain Sum.inl Sum.inl_injective.injOn) c
            else 0 := by
        intro μ c
        dsimp only [killRight]
        rw [MvPolynomial.eval₂Hom_monomial]
        split_ifs with h
        · have heq : (μ.prod fun v k ↦ (Sum.elim MvPolynomial.X 0 v : MvPolynomial (Fin n) ℝ) ^ k) =
              MvPolynomial.monomial (μ.comapDomain Sum.inl Sum.inl_injective.injOn) 1 := by
            rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _), Fintype.prod_sum_type]
            · simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
              have h1 : (∏ ℓ : Fin n, (0 : MvPolynomial (Fin n) ℝ) ^ μ (Sum.inr ℓ)) = 1 :=
                Finset.prod_eq_one fun ℓ _ ↦ by rw [h ℓ, pow_zero]
              rw [h1, mul_one, hprod_mon]
              congr 2; ext j
              rw [Finsupp.comapDomain_apply, hsum_single]
              simp
            · intro _ _; simp
          rw [heq, MvPolynomial.C_mul_monomial, mul_one]
        · push Not at h
          obtain ⟨ℓ, hℓ⟩ := h
          have h0 :
              (μ.prod fun v k ↦
                (Sum.elim MvPolynomial.X 0 v : MvPolynomial (Fin n) ℝ) ^ k) = 0 := by
            rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _), Fintype.prod_sum_type]
            · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ ℓ) ?_)
              simp [zero_pow hℓ]
            · intro _ _; simp
          rw [h0, mul_zero]
      intro i μ hμ
      constructor
      · by_contra hno; push Not at hno
        have hzero : ∀ j, μ (Sum.inl j) = 0 := fun j ↦ Nat.eq_zero_of_le_zero (hno j)
        let ν := μ.comapDomain Sum.inr Sum.inr_injective.injOn
        have hcoeff : (killLeft (Q i)).coeff ν = (Q i).coeff μ := by
          conv_lhs => rw [MvPolynomial.as_sum (Q i), map_sum, MvPolynomial.coeff_sum]
          rw [Finset.sum_eq_single μ]
          · rw [htermL μ _]; split_ifs; simp [ν, MvPolynomial.coeff_monomial]
          · intro μ' _ hne
            rw [htermL μ' _]
            split_ifs with h'
            · rw [MvPolynomial.coeff_monomial]
              split_ifs with heq
              · exfalso; apply hne; ext v; cases v with
                | inl j => rw [h' j, hzero j]
                | inr ℓ =>
                  have := Finsupp.ext_iff.mp heq ℓ
                  simpa [ν, Finsupp.comapDomain_apply] using this
              · rfl
            · simp
          · intro hnot; exact False.elim (hnot hμ)
        rw [hkillL_Q i, AddMonoidAlgebra.coeff_zero] at hcoeff
        exact (MvPolynomial.mem_support_iff.mp hμ) hcoeff.symm
      · by_contra hno; push Not at hno
        have hzero : ∀ ℓ, μ (Sum.inr ℓ) = 0 := fun ℓ ↦ Nat.eq_zero_of_le_zero (hno ℓ)
        let ν := μ.comapDomain Sum.inl Sum.inl_injective.injOn
        have hcoeff : (killRight (Q i)).coeff ν = (Q i).coeff μ := by
          conv_lhs => rw [MvPolynomial.as_sum (Q i), map_sum, MvPolynomial.coeff_sum]
          rw [Finset.sum_eq_single μ]
          · rw [htermR μ _]; split_ifs; simp [ν, MvPolynomial.coeff_monomial]
          · intro μ' _ hne
            rw [htermR μ' _]
            split_ifs with h'
            · rw [MvPolynomial.coeff_monomial]
              split_ifs with heq
              · exfalso; apply hne; ext v; cases v with
                | inl j =>
                  have := Finsupp.ext_iff.mp heq j
                  simpa [ν, Finsupp.comapDomain_apply] using this
                | inr ℓ => rw [h' ℓ, hzero ℓ]
              · rfl
            · simp
          · intro hnot; exact False.elim (hnot hμ)
        rw [hkillR_Q i, AddMonoidAlgebra.coeff_zero] at hcoeff
        exact (MvPolynomial.mem_support_iff.mp hμ) hcoeff.symm
    let monScale (prevLam : ℕ → ℝ) (i : Fin n) (μ : (Fin n ⊕ Fin n) →₀ ℕ) : ℝ :=
      |(Q i).coeff μ| *
        (∏ j : Fin n, (prevLam (B.d j - 1))⁻¹ ^ (B.d j * μ (Sum.inl j))) *
        (∏ ℓ : Fin n, (prevLam (B.d ℓ - 1))⁻¹ ^ (B.d ℓ * μ (Sum.inr ℓ)))
    let K_stratum (m : ℕ) (prevLam : ℕ → ℝ) : ℝ :=
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ B.d i = m + 1),
        ∑ μ ∈ (Q i).support, monScale prevLam i μ
    let lamSeq : ℕ → ℕ → ℝ := Nat.rec (fun _ ↦ 1)
      (fun m prev j ↦ if j = m + 1 then 1 / (K_stratum (m + 1) prev + 1) else prev j)
    have hK_nn : ∀ m prev, (∀ j, 0 < prev j) → 0 ≤ K_stratum m prev := fun m prev hprev ↦
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun μ _ ↦ by
        dsimp only [monScale]
        exact mul_nonneg (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun j _ ↦
          pow_nonneg (inv_nonneg.mpr (hprev _).le) _))
          (Finset.prod_nonneg fun ℓ _ ↦ pow_nonneg (inv_nonneg.mpr (hprev _).le) _)
    have hlamSeq_bounds : ∀ M j, 0 < lamSeq M j ∧ lamSeq M j ≤ 1 := by
      intro M
      induction M with
      | zero => intro j; simp [lamSeq]
      | succ m ih =>
        intro j
        change (if j = m + 1 then 1 / (K_stratum (m + 1) (lamSeq m) + 1) else lamSeq m j) ∈
          Set.Ioc 0 1
        split_ifs
        · have hK := hK_nn (m + 1) (lamSeq m) (fun k ↦ (ih k).1)
          exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
        · exact ih j
    have hlamSeq_freeze : ∀ {M j}, j ≤ M → lamSeq M j = lamSeq j j := by
      intro M j hj
      induction M with
      | zero => obtain rfl : j = 0 := Nat.le_zero.mp hj; rfl
      | succ m ih =>
        rcases hj.eq_or_lt with rfl | hlt
        · rfl
        · have hj_le : j ≤ m := Nat.lt_succ_iff.mp hlt
          change (if j = m + 1 then 1 / (K_stratum (m + 1) (lamSeq m) + 1) else lamSeq m j) = _
          split_ifs with h
          · exfalso; omega
          · exact ih hj_le
    let lam : Fin s → ℝ := fun k ↦ lamSeq s k.val
    have hlam_pos : ∀ k : Fin s, 0 < lam k := fun k ↦ (hlamSeq_bounds s k.val).1
    have hlam_le_one : ∀ k : Fin s, lam k ≤ 1 := fun k ↦ (hlamSeq_bounds s k.val).2
    have hlam_freeze : ∀ (k : Fin s) (hk : 1 ≤ k.val) (d : ℕ) (hd : d < k.val),
        lamSeq (k.val - 1) d = lam ⟨d, hd.trans k.isLt⟩ := by
      intro k hk d hd
      dsimp only [lam]
      rw [hlamSeq_freeze (show d ≤ k.val - 1 by omega), hlamSeq_freeze (show d ≤ s by omega)]
    have hlam_rec : ∀ (k : Fin s) (hk : 1 ≤ k.val),
        lam k = 1 / (K_stratum k.val (lamSeq (k.val - 1)) + 1) := by
      intro k hk
      dsimp only [lam]
      rw [hlamSeq_freeze (Nat.le_of_lt k.isLt)]
      obtain ⟨m, hm⟩ : ∃ m, k.val = m + 1 := ⟨k.val - 1, (Nat.sub_add_cancel hk).symm⟩
      rw [hm]; simp [lamSeq]
    refine ⟨lam, hlam_pos, ?_, ?_, ?_, ?_, ?_⟩
    · -- Nonnegativity
      intro x
      rw [AdaptedCarnotBasis.boxNorm_of_pos B hs]
      have h0 : 0 ≤ lam ⟨0, hs⟩ * (B.stratumNorm x ⟨0, hs⟩) ^ (1 / ((0 : ℕ) + 1 : ℝ)) :=
        mul_nonneg (hlam_pos ⟨0, hs⟩).le
          (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
      exact h0.trans (Finset.le_sup' (fun k : Fin s ↦
        lam k * (B.stratumNorm x k) ^ (1 / (k.val + 1 : ℝ))) (Finset.mem_univ ⟨0, hs⟩))
    · -- Definiteness: boxNorm lam x = 0 ↔ x = 0
      intro x
      rw [AdaptedCarnotBasis.boxNorm_of_pos B hs]
      constructor
      · intro h0
        ext i
        let k : Fin s := ⟨B.d i - 1, by have := B.one_le_d i; have := B.d_le_step i; omega⟩
        have hle := (Finset.le_sup' (fun k' : Fin s ↦
          lam k' * (B.stratumNorm x k') ^ (1 / (k'.val + 1 : ℝ)))
          (Finset.mem_univ k)).trans_eq h0
        have hsn_nonneg : 0 ≤ B.stratumNorm x k := Real.sqrt_nonneg _
        have hrpow0 : (B.stratumNorm x k) ^ (1 / (k.val + 1 : ℝ)) = 0 := by
          have := le_antisymm hle (mul_nonneg (hlam_pos k).le (Real.rpow_nonneg hsn_nonneg _))
          exact (mul_eq_zero.mp this).resolve_left (hlam_pos k).ne'
        have hsn0 : B.stratumNorm x k = 0 := by
          have hkpos : (0 : ℝ) < 1 / (k.val + 1 : ℝ) := by positivity
          exact (Real.rpow_eq_zero hsn_nonneg hkpos.ne').mp hrpow0
        rw [AdaptedCarnotBasis.stratumNorm_def,
          Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsn0
        have hi_mem : i ∈ Finset.univ.filter (fun j : Fin n ↦ B.d j = k.val + 1) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, k]
          have := B.one_le_d i; omega
        exact sq_eq_zero_iff.mp (hsn0 i hi_mem)
      · rintro rfl
        refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_) ?_
        · have hsn0 : B.stratumNorm 0 k = 0 := by simp [AdaptedCarnotBasis.stratumNorm_def]
          rw [hsn0, Real.zero_rpow (by positivity), mul_zero]
        · have h0 := Finset.le_sup' (fun k : Fin s ↦
            lam k * (B.stratumNorm (0 : Fin n → ℝ) k) ^ (1 / (k.val + 1 : ℝ)))
            (Finset.mem_univ ⟨0, hs⟩)
          simpa [AdaptedCarnotBasis.stratumNorm_def] using h0
    · -- Symmetry: boxNorm lam (-x) = boxNorm lam x
      intro x
      rw [AdaptedCarnotBasis.boxNorm_of_pos B hs, AdaptedCarnotBasis.boxNorm_of_pos B hs]
      congr 1; ext k
      simp [AdaptedCarnotBasis.stratumNorm_def]
    · -- Dilation homogeneity
      intro x r hr
      by_cases hr0 : r = 0
      · subst hr0
        have hzero : (fun i : Fin n ↦ (0 : ℝ) ^ B.d i * x i) = 0 := by
          ext i; have := B.one_le_d i; rw [zero_pow (by omega), zero_mul]; rfl
        rw [hzero, zero_mul, AdaptedCarnotBasis.boxNorm_of_pos B hs]
        refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_) ?_
        · have hsn0 : B.stratumNorm (0 : Fin n → ℝ) k = 0 := by
            simp [AdaptedCarnotBasis.stratumNorm_def]
          rw [hsn0, Real.zero_rpow (by positivity), mul_zero]
        · have h0 := Finset.le_sup' (fun k : Fin s ↦
            lam k * (B.stratumNorm (0 : Fin n → ℝ) k) ^ (1 / (k.val + 1 : ℝ)))
            (Finset.mem_univ ⟨0, hs⟩)
          simpa [AdaptedCarnotBasis.stratumNorm_def] using h0
      · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
        rw [AdaptedCarnotBasis.boxNorm_of_pos B hs, AdaptedCarnotBasis.boxNorm_of_pos B hs]
        have hterm : ∀ k : Fin s,
            lam k * (B.stratumNorm (fun i ↦ r ^ B.d i * x i) k) ^ (1 / (k.val + 1 : ℝ)) =
              r * (lam k * (B.stratumNorm x k) ^ (1 / (k.val + 1 : ℝ))) := fun k ↦ by
          have hsn : B.stratumNorm (fun i ↦ r ^ B.d i * x i) k =
              r ^ (k.val + 1) * B.stratumNorm x k := by
            rw [AdaptedCarnotBasis.stratumNorm_def, AdaptedCarnotBasis.stratumNorm_def,
              ← Real.sqrt_sq (pow_nonneg hr _), ← Real.sqrt_mul (by positivity)]
            congr 1; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hdi := (Finset.mem_filter.mp hi).2
            rw [hdi]; ring
          have hk_pos : (0 : ℝ) < k.val + 1 := by positivity
          have hcast : ((k.val + 1 : ℕ) : ℝ) = (k.val : ℝ) + 1 := by push_cast; rfl
          have hsn_nn : 0 ≤ B.stratumNorm x k := Real.sqrt_nonneg _
          rw [hsn, Real.mul_rpow (pow_nonneg hr _) hsn_nn,
            ← Real.rpow_natCast r (k.val + 1), ← Real.rpow_mul hr]
          rw [hcast, mul_one_div_cancel hk_pos.ne', Real.rpow_one]
          ring
        simp_rw [hterm]
        exact (Finset.apply_sup'_eq_sup'_comp _ (fun a : ℝ ↦ r * a)
          fun a b ↦ mul_max_of_nonneg a b hr).symm
    · -- Subadditivity: boxNorm lam (x *_{BCH} y) ≤ boxNorm lam x + boxNorm lam y
      intro x y
      let a := B.boxNorm lam x
      let b := B.boxNorm lam y
      have ha_nn : 0 ≤ a := by
        dsimp only [a]; rw [AdaptedCarnotBasis.boxNorm_of_pos B hs]
        have h0 : 0 ≤ lam ⟨0, hs⟩ * (B.stratumNorm x ⟨0, hs⟩) ^ (1 / ((0 : ℕ) + 1 : ℝ)) :=
          mul_nonneg (hlam_pos ⟨0, hs⟩).le (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
        exact h0.trans (Finset.le_sup' (fun k : Fin s ↦
          lam k * (B.stratumNorm x k) ^ (1 / (k.val + 1 : ℝ))) (Finset.mem_univ ⟨0, hs⟩))
      have hb_nn : 0 ≤ b := by
        dsimp only [b]; rw [AdaptedCarnotBasis.boxNorm_of_pos B hs]
        have h0 : 0 ≤ lam ⟨0, hs⟩ * (B.stratumNorm y ⟨0, hs⟩) ^ (1 / ((0 : ℕ) + 1 : ℝ)) :=
          mul_nonneg (hlam_pos ⟨0, hs⟩).le (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
        exact h0.trans (Finset.le_sup' (fun k : Fin s ↦
          lam k * (B.stratumNorm y k) ^ (1 / (k.val + 1 : ℝ))) (Finset.mem_univ ⟨0, hs⟩))
      have hcoord_x : ∀ j : Fin n,
          |x j| ≤ (a / lam ⟨B.d j - 1, by have := B.one_le_d j; have := B.d_le_step j; omega⟩) ^
            B.d j := fun j ↦ by
        have hdj1 := B.one_le_d j
        have hdjs := B.d_le_step j
        let k : Fin s := ⟨B.d j - 1, by omega⟩
        have hsup : lam k * (B.stratumNorm x k) ^ (1 / (k.val + 1 : ℝ)) ≤ a := by
          dsimp only [a]; rw [AdaptedCarnotBasis.boxNorm_of_pos B hs]
          exact Finset.le_sup' (fun k' : Fin s ↦
            lam k' * (B.stratumNorm x k') ^ (1 / (k'.val + 1 : ℝ))) (Finset.mem_univ k)
        have hlam_k := hlam_pos k
        have hrpow : (B.stratumNorm x k) ^ (1 / (k.val + 1 : ℝ)) ≤ a / lam k :=
          (le_div_iff₀' hlam_k).mpr hsup
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Real.sqrt_nonneg _) _) hrpow
          (show (0 : ℝ) ≤ k.val + 1 by positivity)
        have hk_pos : (0 : ℝ) < k.val + 1 := by positivity
        rw [← Real.rpow_mul (Real.sqrt_nonneg _), one_div_mul_cancel hk_pos.ne', Real.rpow_one]
          at hpow
        have hkd : k.val + 1 = B.d j := by dsimp [k]; omega
        have hpow_nat : B.stratumNorm x k ≤ (a / lam k) ^ B.d j := by
          rw [← hkd]
          have hcast : ((k.val + 1 : ℕ) : ℝ) = (k.val : ℝ) + 1 := by push_cast; rfl
          rwa [← hcast, Real.rpow_natCast] at hpow
        have hj_sn : |x j| ≤ B.stratumNorm x k := by
          rw [AdaptedCarnotBasis.stratumNorm_def, ← Real.sqrt_sq_eq_abs]
          refine Real.sqrt_le_sqrt ?_
          exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by dsimp [k]; omega⟩)
        exact hj_sn.trans hpow_nat
      have hcoord_y : ∀ ℓ : Fin n,
          |y ℓ| ≤ (b / lam ⟨B.d ℓ - 1, by have := B.one_le_d ℓ; have := B.d_le_step ℓ; omega⟩) ^
            B.d ℓ := fun ℓ ↦ by
        have hdℓ1 := B.one_le_d ℓ
        have hdℓs := B.d_le_step ℓ
        let k : Fin s := ⟨B.d ℓ - 1, by omega⟩
        have hsup : lam k * (B.stratumNorm y k) ^ (1 / (k.val + 1 : ℝ)) ≤ b := by
          dsimp only [b]; rw [AdaptedCarnotBasis.boxNorm_of_pos B hs]
          exact Finset.le_sup' (fun k' : Fin s ↦
            lam k' * (B.stratumNorm y k') ^ (1 / (k'.val + 1 : ℝ))) (Finset.mem_univ k)
        have hlam_k := hlam_pos k
        have hrpow : (B.stratumNorm y k) ^ (1 / (k.val + 1 : ℝ)) ≤ b / lam k :=
          (le_div_iff₀' hlam_k).mpr hsup
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Real.sqrt_nonneg _) _) hrpow
          (show (0 : ℝ) ≤ k.val + 1 by positivity)
        have hk_pos : (0 : ℝ) < k.val + 1 := by positivity
        rw [← Real.rpow_mul (Real.sqrt_nonneg _), one_div_mul_cancel hk_pos.ne', Real.rpow_one]
          at hpow
        have hkd : k.val + 1 = B.d ℓ := by dsimp [k]; omega
        have hpow_nat : B.stratumNorm y k ≤ (b / lam k) ^ B.d ℓ := by
          rw [← hkd]
          have hcast : ((k.val + 1 : ℕ) : ℝ) = (k.val : ℝ) + 1 := by push_cast; rfl
          rwa [← hcast, Real.rpow_natCast] at hpow
        have hℓ_sn : |y ℓ| ≤ B.stratumNorm y k := by
          rw [AdaptedCarnotBasis.stratumNorm_def, ← Real.sqrt_sq_eq_abs]
          refine Real.sqrt_le_sqrt ?_
          exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, by dsimp [k]; omega⟩)
        exact hℓ_sn.trans hpow_nat
      let z : Fin n → ℝ := fun i ↦
        B.basis.equivFun
          (TauCeti.NilpotentBCHGroup.exp (B.basis.equivFun.symm x) *
            TauCeti.NilpotentBCHGroup.exp (B.basis.equivFun.symm y)).log i
      change B.boxNorm lam z ≤ a + b
      rw [AdaptedCarnotBasis.boxNorm_of_pos B hs]
      refine Finset.sup'_le _ _ fun k _ ↦ ?_
      have h_tri : B.stratumNorm z k ≤ B.stratumNorm x k + B.stratumNorm y k +
          B.stratumNorm (fun i ↦ MvPolynomial.eval (Sum.elim x y) (Q i)) k := by
        have hz_eq : z = x + y + fun i ↦ MvPolynomial.eval (Sum.elim x y) (Q i) := by
          ext i; exact hQ_law x y i
        rw [hz_eq]
        exact (stratumNorm_add_le B (x + y) _ k).trans
          (add_le_add (stratumNorm_add_le B x y k) le_rfl)
      rcases Nat.eq_zero_or_pos k.val with hk0 | hk_pos
      · have hQ_k0 : B.stratumNorm (fun i ↦ MvPolynomial.eval (Sum.elim x y) (Q i)) k = 0 := by
          rw [AdaptedCarnotBasis.stratumNorm_def, Real.sqrt_eq_zero']
          refine Finset.sum_nonpos fun i hi ↦ ?_
          have hdi : B.d i = 1 := by
            have := (Finset.mem_filter.mp hi).2; omega
          have hi_hor : i.val < B.horRank := (B.val_lt_horRank_iff i).mpr hdi
          rw [hQ_hor i hi_hor, map_zero, sq, mul_zero]
        rw [hQ_k0, add_zero] at h_tri
        have hsn_x : B.stratumNorm x k ≤ a / lam k := by
          have hk1 : (k.val + 1 : ℝ) = 1 := by rw [hk0]; norm_num
          have hsup := Finset.le_sup' (fun k' : Fin s ↦
            lam k' * (B.stratumNorm x k') ^ (1 / (k'.val + 1 : ℝ))) (Finset.mem_univ k)
          have hsup' : lam k * B.stratumNorm x k ≤ a := by
            simpa [hk1, a, AdaptedCarnotBasis.boxNorm_of_pos B hs] using hsup
          exact (le_div_iff₀' (hlam_pos k)).mpr hsup'
        have hsn_y : B.stratumNorm y k ≤ b / lam k := by
          have hk1 : (k.val + 1 : ℝ) = 1 := by rw [hk0]; norm_num
          have hsup := Finset.le_sup' (fun k' : Fin s ↦
            lam k' * (B.stratumNorm y k') ^ (1 / (k'.val + 1 : ℝ))) (Finset.mem_univ k)
          have hsup' : lam k * B.stratumNorm y k ≤ b := by
            simpa [hk1, b, AdaptedCarnotBasis.boxNorm_of_pos B hs] using hsup
          exact (le_div_iff₀' (hlam_pos k)).mpr hsup'
        have hk1 : (1 / (k.val + 1 : ℝ)) = 1 := by rw [hk0]; norm_num
        rw [hk1, Real.rpow_one]
        calc lam k * B.stratumNorm z k
          _ ≤ lam k * (B.stratumNorm x k + B.stratumNorm y k) :=
              mul_le_mul_of_nonneg_left h_tri (hlam_pos k).le
          _ ≤ lam k * (a / lam k + b / lam k) :=
              mul_le_mul_of_nonneg_left (add_le_add hsn_x hsn_y) (hlam_pos k).le
          _ = a + b := by field_simp [(hlam_pos k).ne']
      · have hQ_bound : B.stratumNorm (fun i ↦ MvPolynomial.eval (Sum.elim x y) (Q i)) k ≤
            K_stratum k.val (lamSeq (k.val - 1)) * a * b * (a + b) ^ (k.val - 1) := by
          rw [AdaptedCarnotBasis.stratumNorm_def]
          have hsqrt_le : ∀ (S : Finset (Fin n)) (f : Fin n → ℝ),
              Real.sqrt (∑ i ∈ S, (f i) ^ 2) ≤ ∑ i ∈ S, |f i| := by
            intro S f
            rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
            refine Real.sqrt_le_sqrt ?_
            induction S using Finset.induction_on with
            | empty => simp
            | @insert i S hi ih =>
              rw [Finset.sum_insert hi, Finset.sum_insert hi, add_sq, sq_abs]
              have hS_nn : 0 ≤ ∑ j ∈ S, |f j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg (f j)
              nlinarith [abs_nonneg (f i)]
          refine (hsqrt_le (Finset.univ.filter fun i : Fin n ↦ B.d i = k.val + 1)
            (fun i ↦ MvPolynomial.eval (Sum.elim x y) (Q i))).trans ?_
          dsimp only [K_stratum]
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hdi : B.d i = k.val + 1 := (Finset.mem_filter.mp hi).2
          have hdi2 : 2 ≤ B.d i := by omega
          conv_lhs => rw [MvPolynomial.as_sum (Q i), map_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_le_sum fun μ hμ ↦ ?_
          have hwh_μ : Finsupp.weight (Sum.elim B.d B.d) μ = B.d i :=
            hQ_wh i (MvPolynomial.mem_support_iff.mp hμ)
          obtain ⟨⟨j₀, hj₀⟩, ⟨ℓ₀, hℓ₀⟩⟩ := hmon_both i μ hμ
          have hmon_eval :
              |MvPolynomial.eval (Sum.elim x y) (MvPolynomial.monomial μ ((Q i).coeff μ))| ≤
                monScale (lamSeq (k.val - 1)) i μ * a * b * (a + b) ^ (k.val - 1) := by
            rw [MvPolynomial.eval_monomial, abs_mul]
            let wx : ℕ := ∑ j : Fin n, B.d j * μ (Sum.inl j)
            let wy : ℕ := ∑ ℓ : Fin n, B.d ℓ * μ (Sum.inr ℓ)
            have hwx_pos : 1 ≤ wx := by
              have hle : B.d j₀ * μ (Sum.inl j₀) ≤ wx :=
                Finset.single_le_sum (f := fun j : Fin n ↦ B.d j * μ (Sum.inl j))
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
              exact (Nat.mul_pos (B.one_le_d j₀) hj₀).trans_le hle
            have hwy_pos : 1 ≤ wy := by
              have hle : B.d ℓ₀ * μ (Sum.inr ℓ₀) ≤ wy :=
                Finset.single_le_sum (f := fun ℓ : Fin n ↦ B.d ℓ * μ (Sum.inr ℓ))
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ℓ₀)
              exact (Nat.mul_pos (B.one_le_d ℓ₀) hℓ₀).trans_le hle
            have hw_sum : wx + wy = k.val + 1 := by
              rw [← hdi, ← hwh_μ, Finsupp.weight_apply, Finsupp.sum_of_support_subset _
                (Finset.subset_univ _)]
              · rw [Fintype.sum_sum_type]
                congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;>
                  simp [smul_eq_mul, mul_comm]
              · intro _ _; simp
            have hprod_split : |μ.prod fun v e ↦ Sum.elim x y v ^ e| =
                (∏ j : Fin n, |x j| ^ μ (Sum.inl j)) * (∏ ℓ : Fin n, |y ℓ| ^ μ (Sum.inr ℓ)) := by
              rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _), Fintype.prod_sum_type,
                abs_mul, Finset.abs_prod, Finset.abs_prod]
              · simp_rw [Sum.elim_inl, Sum.elim_inr, abs_pow]
              · intro _ _; simp
            rw [hprod_split]
            have hprod_x : ∏ j : Fin n, |x j| ^ μ (Sum.inl j) ≤
                (∏ j : Fin n, (lamSeq (k.val - 1) (B.d j - 1))⁻¹ ^ (B.d j * μ (Sum.inl j))) *
                  a ^ wx := by
              have hterm : ∀ j : Fin n, |x j| ^ μ (Sum.inl j) ≤
                  (lamSeq (k.val - 1) (B.d j - 1))⁻¹ ^ (B.d j * μ (Sum.inl j)) *
                    a ^ (B.d j * μ (Sum.inl j)) := fun j ↦ by
                by_cases hμj : μ (Sum.inl j) = 0
                · simp [hμj]
                · have hj_var : Sum.inl j ∈ MvPolynomial.vars (Q i) := by
                    rw [MvPolynomial.mem_vars_iff_mem_support]
                    exact ⟨μ, hμ, Finsupp.mem_support_iff.mpr hμj⟩
                  have hj_lt : B.d j < k.val + 1 := hdi ▸ hQ_vars i hdi2 _ hj_var
                  have hdj1 := B.one_le_d j
                  have hfr : lamSeq (k.val - 1) (B.d j - 1) =
                      lam ⟨B.d j - 1, by omega⟩ := hlam_freeze k hk_pos (B.d j - 1) (by omega)
                  rw [hfr]
                  have hxj := pow_le_pow_left₀ (abs_nonneg _) (hcoord_x j) (μ (Sum.inl j))
                  rw [div_eq_mul_inv, mul_comm a, ← pow_mul, mul_pow] at hxj
                  exact hxj
              calc ∏ j : Fin n, |x j| ^ μ (Sum.inl j)
                _ ≤ ∏ j : Fin n, (lamSeq (k.val - 1) (B.d j - 1))⁻¹ ^ (B.d j * μ (Sum.inl j)) *
                      a ^ (B.d j * μ (Sum.inl j)) := by
                    gcongr with j
                    exact hterm j
                _ = (∏ j : Fin n, (lamSeq (k.val - 1) (B.d j - 1))⁻¹ ^ (B.d j * μ (Sum.inl j))) *
                      a ^ wx := by
                    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
            have hprod_y : ∏ ℓ : Fin n, |y ℓ| ^ μ (Sum.inr ℓ) ≤
                (∏ ℓ : Fin n, (lamSeq (k.val - 1) (B.d ℓ - 1))⁻¹ ^ (B.d ℓ * μ (Sum.inr ℓ))) *
                  b ^ wy := by
              have hterm : ∀ ℓ : Fin n, |y ℓ| ^ μ (Sum.inr ℓ) ≤
                  (lamSeq (k.val - 1) (B.d ℓ - 1))⁻¹ ^ (B.d ℓ * μ (Sum.inr ℓ)) *
                    b ^ (B.d ℓ * μ (Sum.inr ℓ)) := fun ℓ ↦ by
                by_cases hμℓ : μ (Sum.inr ℓ) = 0
                · simp [hμℓ]
                · have hℓ_var : Sum.inr ℓ ∈ MvPolynomial.vars (Q i) := by
                    rw [MvPolynomial.mem_vars_iff_mem_support]
                    exact ⟨μ, hμ, Finsupp.mem_support_iff.mpr hμℓ⟩
                  have hℓ_lt : B.d ℓ < k.val + 1 := hdi ▸ hQ_vars i hdi2 _ hℓ_var
                  have hdℓ1 := B.one_le_d ℓ
                  have hfr : lamSeq (k.val - 1) (B.d ℓ - 1) =
                      lam ⟨B.d ℓ - 1, by omega⟩ := hlam_freeze k hk_pos (B.d ℓ - 1) (by omega)
                  rw [hfr]
                  have hyℓ := pow_le_pow_left₀ (abs_nonneg _) (hcoord_y ℓ) (μ (Sum.inr ℓ))
                  rw [div_eq_mul_inv, mul_comm b, ← pow_mul, mul_pow] at hyℓ
                  exact hyℓ
              calc ∏ ℓ : Fin n, |y ℓ| ^ μ (Sum.inr ℓ)
                _ ≤ ∏ ℓ : Fin n, (lamSeq (k.val - 1) (B.d ℓ - 1))⁻¹ ^ (B.d ℓ * μ (Sum.inr ℓ)) *
                      b ^ (B.d ℓ * μ (Sum.inr ℓ)) := by
                    gcongr with ℓ
                    exact hterm ℓ
                _ = (∏ ℓ : Fin n, (lamSeq (k.val - 1) (B.d ℓ - 1))⁻¹ ^ (B.d ℓ * μ (Sum.inr ℓ))) *
                      b ^ wy := by
                    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
            have hab_pow : a ^ wx * b ^ wy ≤ a * b * (a + b) ^ (k.val - 1) := by
              have hwa : a ^ wx = a * a ^ (wx - 1) := by
                have := Nat.sub_add_cancel hwx_pos
                conv_lhs => rw [← this, pow_succ']
              have hwb : b ^ wy = b * b ^ (wy - 1) := by
                have := Nat.sub_add_cancel hwy_pos
                conv_lhs => rw [← this, pow_succ']
              rw [hwa, hwb]
              have hexp : (wx - 1) + (wy - 1) = k.val - 1 := by omega
              have ha_le : a ^ (wx - 1) ≤ (a + b) ^ (wx - 1) :=
                pow_le_pow_left₀ ha_nn (le_add_of_nonneg_right hb_nn) _
              have hb_le : b ^ (wy - 1) ≤ (a + b) ^ (wy - 1) :=
                pow_le_pow_left₀ hb_nn (le_add_of_nonneg_left ha_nn) _
              calc a * a ^ (wx - 1) * (b * b ^ (wy - 1))
                _ = a * b * (a ^ (wx - 1) * b ^ (wy - 1)) := by ring
                _ ≤ a * b * ((a + b) ^ (wx - 1) * (a + b) ^ (wy - 1)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul ha_le hb_le (pow_nonneg hb_nn _)
                      (pow_nonneg (add_nonneg ha_nn hb_nn) _)) (mul_nonneg ha_nn hb_nn)
                _ = a * b * (a + b) ^ (k.val - 1) := by rw [← pow_add, hexp]
            have hmul_ab := mul_le_mul hprod_x hprod_y
              (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _)
              (mul_nonneg (Finset.prod_nonneg fun _ _ ↦
                pow_nonneg (inv_nonneg.mpr (hlamSeq_bounds _ _).1.le) _) (pow_nonneg ha_nn _))
            calc |(Q i).coeff μ| *
                  ((∏ j : Fin n, |x j| ^ μ (Sum.inl j)) * (∏ ℓ : Fin n, |y ℓ| ^ μ (Sum.inr ℓ)))
              _ ≤ |(Q i).coeff μ| *
                    (((∏ j : Fin n, (lamSeq (k.val - 1) (B.d j - 1))⁻¹ ^ (B.d j * μ (Sum.inl j))) *
                        a ^ wx) *
                      ((∏ ℓ : Fin n, (lamSeq (k.val - 1) (B.d ℓ - 1))⁻¹ ^ (B.d ℓ * μ (Sum.inr ℓ))) *
                        b ^ wy)) := mul_le_mul_of_nonneg_left hmul_ab (abs_nonneg _)
              _ = monScale (lamSeq (k.val - 1)) i μ * (a ^ wx * b ^ wy) := by
                  dsimp only [monScale]; ring
              _ ≤ monScale (lamSeq (k.val - 1)) i μ * (a * b * (a + b) ^ (k.val - 1)) :=
                  mul_le_mul_of_nonneg_left hab_pow (mul_nonneg (mul_nonneg (abs_nonneg _)
                    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (inv_nonneg.mpr
                      (hlamSeq_bounds _ _).1.le) _))
                    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (inv_nonneg.mpr
                      (hlamSeq_bounds _ _).1.le) _))
              _ = monScale (lamSeq (k.val - 1)) i μ * a * b * (a + b) ^ (k.val - 1) := by ring
          exact hmon_eval
        have hlam_K : lam k ^ (k.val + 1) * K_stratum k.val (lamSeq (k.val - 1)) ≤ 1 := by
          have hk_rec := hlam_rec k hk_pos
          have hlam_pow_le : lam k ^ (k.val + 1) ≤ lam k :=
            pow_le_of_le_one (hlam_pos k).le (hlam_le_one k) (by omega)
          have hK_nn' := hK_nn k.val (lamSeq (k.val - 1)) (fun j ↦ (hlamSeq_bounds _ j).1)
          calc lam k ^ (k.val + 1) * K_stratum k.val (lamSeq (k.val - 1))
            _ ≤ lam k * K_stratum k.val (lamSeq (k.val - 1)) :=
                mul_le_mul_of_nonneg_right hlam_pow_le hK_nn'
            _ = K_stratum k.val (lamSeq (k.val - 1)) /
                  (K_stratum k.val (lamSeq (k.val - 1)) + 1) := by
                rw [hk_rec]; ring
            _ ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
        have hsn_x : B.stratumNorm x k ≤ (a / lam k) ^ (k.val + 1) := by
          have hsup : lam k * (B.stratumNorm x k) ^ (1 / (k.val + 1 : ℝ)) ≤ a := by
            dsimp only [a]; rw [AdaptedCarnotBasis.boxNorm_of_pos B hs]
            exact Finset.le_sup' (fun k' : Fin s ↦
              lam k' * (B.stratumNorm x k') ^ (1 / (k'.val + 1 : ℝ))) (Finset.mem_univ k)
          have hsup' : (B.stratumNorm x k) ^ (1 / (k.val + 1 : ℝ)) ≤ a / lam k :=
            (le_div_iff₀' (hlam_pos k)).mpr hsup
          have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Real.sqrt_nonneg _) _) hsup'
            (show (0 : ℝ) ≤ k.val + 1 by positivity)
          have hk_pos_r : (0 : ℝ) < k.val + 1 := by positivity
          rw [← Real.rpow_mul (Real.sqrt_nonneg _), one_div_mul_cancel hk_pos_r.ne',
            Real.rpow_one] at hpow
          have hcast : ((k.val + 1 : ℕ) : ℝ) = (k.val : ℝ) + 1 := by push_cast; rfl
          rwa [← hcast, Real.rpow_natCast] at hpow
        have hsn_y : B.stratumNorm y k ≤ (b / lam k) ^ (k.val + 1) := by
          have hsup : lam k * (B.stratumNorm y k) ^ (1 / (k.val + 1 : ℝ)) ≤ b := by
            dsimp only [b]; rw [AdaptedCarnotBasis.boxNorm_of_pos B hs]
            exact Finset.le_sup' (fun k' : Fin s ↦
              lam k' * (B.stratumNorm y k') ^ (1 / (k'.val + 1 : ℝ))) (Finset.mem_univ k)
          have hsup' : (B.stratumNorm y k) ^ (1 / (k.val + 1 : ℝ)) ≤ b / lam k :=
            (le_div_iff₀' (hlam_pos k)).mpr hsup
          have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Real.sqrt_nonneg _) _) hsup'
            (show (0 : ℝ) ≤ k.val + 1 by positivity)
          have hk_pos_r : (0 : ℝ) < k.val + 1 := by positivity
          rw [← Real.rpow_mul (Real.sqrt_nonneg _), one_div_mul_cancel hk_pos_r.ne',
            Real.rpow_one] at hpow
          have hcast : ((k.val + 1 : ℕ) : ℝ) = (k.val : ℝ) + 1 := by push_cast; rfl
          rwa [← hcast, Real.rpow_natCast] at hpow
        have hpow_z : lam k ^ (k.val + 1) * B.stratumNorm z k ≤ (a + b) ^ (k.val + 1) := by
          have hstep : (lam k ^ (k.val + 1) * K_stratum k.val (lamSeq (k.val - 1))) *
              (a * b * (a + b) ^ (k.val - 1)) ≤ 1 * (a * b * (a + b) ^ (k.val - 1)) :=
            mul_le_mul_of_nonneg_right hlam_K
              (mul_nonneg (mul_nonneg ha_nn hb_nn) (pow_nonneg (add_nonneg ha_nn hb_nn) _))
          calc lam k ^ (k.val + 1) * B.stratumNorm z k
            _ ≤ lam k ^ (k.val + 1) *
                  ((a / lam k) ^ (k.val + 1) + (b / lam k) ^ (k.val + 1) +
                    K_stratum k.val (lamSeq (k.val - 1)) * a * b * (a + b) ^ (k.val - 1)) :=
                mul_le_mul_of_nonneg_left (h_tri.trans (add_le_add
                  (add_le_add hsn_x hsn_y) hQ_bound)) (pow_nonneg (hlam_pos k).le _)
            _ = a ^ (k.val + 1) + b ^ (k.val + 1) +
                  (lam k ^ (k.val + 1) * K_stratum k.val (lamSeq (k.val - 1))) *
                    (a * b * (a + b) ^ (k.val - 1)) := by
                rw [div_pow, div_pow]; field_simp [(hlam_pos k).ne']
            _ ≤ a ^ (k.val + 1) + b ^ (k.val + 1) + 1 * (a * b * (a + b) ^ (k.val - 1)) :=
                add_le_add le_rfl hstep
            _ = a ^ (k.val + 1) + b ^ (k.val + 1) + a * b * (a + b) ^ (k.val - 1) := by ring
            _ ≤ (a + b) ^ (k.val + 1) := binomial_cross_le ha_nn hb_nn k.val hk_pos
        have hrpow_z := Real.rpow_le_rpow (mul_nonneg (pow_nonneg (hlam_pos k).le _)
          (Real.sqrt_nonneg _)) hpow_z (show (0 : ℝ) ≤ 1 / (k.val + 1 : ℝ) by positivity)
        have hk_pos_r : (0 : ℝ) < k.val + 1 := by positivity
        rw [Real.mul_rpow (pow_nonneg (hlam_pos k).le _) (Real.sqrt_nonneg _)] at hrpow_z
        rw [← Real.rpow_natCast (lam k) (k.val + 1), ← Real.rpow_mul (hlam_pos k).le] at hrpow_z
        rw [← Real.rpow_natCast (a + b) (k.val + 1),
          ← Real.rpow_mul (add_nonneg ha_nn hb_nn)] at hrpow_z
        have hmul_c : ((k.val + 1 : ℕ) : ℝ) * (1 / (k.val + 1 : ℝ)) = 1 := by
          push_cast; exact mul_one_div_cancel hk_pos_r.ne'
        rw [hmul_c, Real.rpow_one, Real.rpow_one] at hrpow_z
        exact hrpow_z
  · refine ⟨fun k ↦ False.elim (hs (Nat.zero_lt_of_lt k.isLt)),
      fun k ↦ False.elim (hs (Nat.zero_lt_of_lt k.isLt)),
      fun x ↦ by simp [AdaptedCarnotBasis.boxNorm, hs],
      fun x ↦ ?_,
      fun x ↦ by simp [AdaptedCarnotBasis.boxNorm, hs],
      fun x _ _ ↦ by simp [AdaptedCarnotBasis.boxNorm, hs],
      fun x y ↦ by simp [AdaptedCarnotBasis.boxNorm, hs]⟩
    have hn0 : n = 0 := by
      by_contra hne
      have i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hne⟩
      have h1 := B.one_le_d i0
      have h2 := B.d_le_step i0
      omega
    subst hn0
    simp [AdaptedCarnotBasis.boxNorm, hs, Subsingleton.elim x 0]

end BCHBoxNorm

end Papers.arxiv_2505_14678
