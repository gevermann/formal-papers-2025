module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosuke Sakata, Tsuyoshi Takagi, "An
   Algorithm for Computing the Leading Monomials of a Minimal Groebner Basis of Generic
   Sequences", arXiv:2505.10246, https://arxiv.org/abs/2505.10246. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2505_10246.HilbertSeries

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Choose.Sum

/-!
# The HPS Algorithm for Hilbert Series of Monomial Ideals

This module formalizes Section 2.4 and Algorithm 1 (`HPS`) of Sakata–Takagi (`arXiv:2505.10246`,
`main.tex` lines 225–280):

* `invOneSubX`: the formal power series `(1 - z)⁻¹ = ∑ z^d ∈ ℤ⟦z⟧` and its powers `(1 - z)⁻ⁿ`.
* Monomial colon ideal formula `colon_X_monomialIdeal` (`main.tex:249-254`).
* The four HPS identities (`hilbertSeries_bot`, `hilbertSeries_top`, `hilbertSeries_vars`, and
  the recursion `hilbertSeries_monomialIdeal_step`, `main.tex:231-247`).
* `hps`: the well-founded recursive HPS algorithm (Algorithm 1, `main.tex:260-280`), together
  with its termination and correctness theorem `hps_eq_hilbertSeries`.
-/

public section

namespace Papers.arxiv_2505_10246

open MvPolynomial Finsupp

section GeometricSeries

/-- The formal power series `1 / (1 - z) = ∑_{d ≥ 0} z^d` in `ℤ⟦z⟧`. -/
def invOneSubX : PowerSeries ℤ :=
  PowerSeries.mk fun _ ↦ 1

/-- Every coefficient of `invOneSubX` equals `1`. -/
@[simp]
theorem coeff_invOneSubX (d : ℕ) : PowerSeries.coeff d invOneSubX = 1 :=
  PowerSeries.coeff_mk d _

/-- `(1 - z) * invOneSubX = 1` in `ℤ⟦z⟧`. -/
theorem one_sub_X_mul_invOneSubX : (1 - PowerSeries.X : PowerSeries ℤ) * invOneSubX = 1 := by
  ext d
  rw [sub_mul, one_mul, map_sub]
  cases d with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ d => simp [PowerSeries.coeff_succ_X_mul]

/-- `invOneSubX * (1 - z) = 1` in `ℤ⟦z⟧`. -/
theorem invOneSubX_mul_one_sub_X : invOneSubX * (1 - PowerSeries.X : PowerSeries ℤ) = 1 := by
  rw [mul_comm, one_sub_X_mul_invOneSubX]

/-- `invOneSubX` coincides with `PowerSeries.invOfUnit (1 - PowerSeries.X) 1`. -/
theorem invOneSubX_eq_invOfUnit :
    invOneSubX = PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1 := by
  have h1 : (1 - PowerSeries.X : PowerSeries ℤ) *
      PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  calc invOneSubX = invOneSubX * 1 := (mul_one _).symm
    _ = invOneSubX * ((1 - PowerSeries.X) * PowerSeries.invOfUnit (1 - PowerSeries.X) 1) := by
        rw [h1]
    _ = (invOneSubX * (1 - PowerSeries.X)) * PowerSeries.invOfUnit (1 - PowerSeries.X) 1 := by
        rw [mul_assoc]
    _ = PowerSeries.invOfUnit (1 - PowerSeries.X) 1 := by
        rw [invOneSubX_mul_one_sub_X, one_mul]

/-- The `d`-th coefficient of `(1 - z)⁻ⁿ` is `C(n + d - 1, d)`. -/
theorem coeff_invOneSubX_pow (n d : ℕ) :
    PowerSeries.coeff d (invOneSubX ^ n) = ((n + d - 1).choose d : ℤ) := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => simp
    | succ d =>
      simp only [pow_zero, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_add,
        Nat.add_one_sub_one]
      norm_cast
      exact (Nat.choose_eq_zero_of_lt (Nat.lt_succ_self d)).symm
  | succ n ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    have hsum : ∑ p ∈ Finset.antidiagonal d,
        PowerSeries.coeff p.1 (invOneSubX ^ n) * PowerSeries.coeff p.2 invOneSubX =
        ∑ i ∈ Finset.range (d + 1), ((n + i - 1).choose i : ℤ) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ PowerSeries.coeff a (invOneSubX ^ n) * PowerSeries.coeff b invOneSubX)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ih i, coeff_invOneSubX, mul_one]
    rw [hsum]
    clear hsum ih
    norm_cast
    induction d with
    | zero => simp
    | succ d ihd =>
      rw [Finset.sum_range_succ, ihd]
      cases n with
      | zero => simp
      | succ n =>
        have h1 : n + 1 + (d + 1) - 1 = (n + 1 + d) := by omega
        have h2 : n + 1 + 1 + d - 1 = n + 1 + d := by omega
        have h3 : n + 1 + 1 + (d + 1) - 1 = (n + 1 + d) + 1 := by omega
        rw [h1, h2, h3, Nat.choose_succ_succ, add_comm]

/-- **HPS Case 1** (`main.tex:231-234`): the Hilbert series of `R/(0)` is `(1 - z)⁻ⁿ`. -/
theorem hilbertSeries_bot {k σ : Type*} [Field k] [Fintype σ] :
    hilbertSeries (⊥ : Ideal (MvPolynomial σ k)) = invOneSubX ^ Fintype.card σ := by
  ext d
  rw [coeff_hilbertSeries, hilbertFunction_bot, coeff_invOneSubX_pow]

/-- **HPS Case 2** (`main.tex:235-238`): the Hilbert series of `R/R` is `0`. -/
@[simp]
theorem hilbertSeries_top {k σ : Type*} [Field k] [Finite σ] :
    hilbertSeries (⊤ : Ideal (MvPolynomial σ k)) = 0 := by
  ext d
  simp

/-- **HPS Case 3** (`main.tex:239-242`): if `J` is generated by `p` distinct variables, then
`H_{R/J}(z) = (1 - z)⁻⁽ⁿ⁻ᵖ⁾`. -/
theorem hilbertSeries_vars {k σ : Type*} [Field k] [Fintype σ] (V : Finset σ) :
    hilbertSeries (monomialIdeal k ((fun i : σ ↦ Finsupp.single i 1) '' (V : Set σ))) =
      invOneSubX ^ (Fintype.card σ - V.card) := by
  classical
  ext d
  rw [coeff_hilbertSeries, coeff_invOneSubX_pow]
  have hcard : hilbertFunction
      (monomialIdeal k ((fun i : σ ↦ Finsupp.single i 1) '' (V : Set σ))) d =
      (Fintype.card σ - V.card + d - 1).choose d := by
    rw [hilbertFunction_monomialIdeal_eq_ncard]
    have hset : {a : σ →₀ ℕ | a.degree = d ∧
        ∀ s ∈ (fun i : σ ↦ Finsupp.single i 1) '' (V : Set σ), ¬ s ≤ a} =
        ((Vᶜ.finsuppAntidiag d) : Set (σ →₀ ℕ)) := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_finsuppAntidiag',
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Finsupp.single_le_iff]
      constructor
      · rintro ⟨hdeg, hvan⟩
        refine ⟨by simpa [Finsupp.degree_apply, Finsupp.sum] using hdeg, fun i hi ↦ ?_⟩
        rw [Finset.mem_compl]
        intro hiV
        exact hvan i hiV (Nat.pos_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi))
      · rintro ⟨hsum, hsupp⟩
        refine ⟨by simpa [Finsupp.degree_apply, Finsupp.sum] using hsum, fun i hiV hpos ↦ ?_⟩
        have hmem : i ∈ a.support := Finsupp.mem_support_iff.2 (Nat.pos_iff_ne_zero.1 hpos)
        exact (Finset.mem_compl.1 (hsupp hmem)) hiV
    rw [hset, Set.ncard_coe_finset, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_compl]
  rw [hcard]

end GeometricSeries

section ColonAndRecursion

/-- The colon ideal `⟨S⟩ : ⟨x_i⟩` of a monomial ideal removes one factor of `x_i` from each
generator (`main.tex:253`). -/
theorem colon_X_monomialIdeal {k σ : Type*} [Field k]
    (S : Set (σ →₀ ℕ)) (i : σ) :
    (monomialIdeal k S).colon (↑(Ideal.span {MvPolynomial.X i} : Ideal (MvPolynomial σ k))) =
      monomialIdeal k ((fun a : σ →₀ ℕ ↦ a - Finsupp.single i 1) '' S) := by
  classical
  rw [Ideal.colon_span]
  refine le_antisymm ?_ ?_
  · intro p hp
    rw [Submodule.mem_colon_singleton] at hp
    rw [mem_monomialIdeal_iff]
    intro a ha
    have hmul : (p * MvPolynomial.X i).coeff (a + Finsupp.single i 1) = p.coeff a := by
      rw [MvPolynomial.X, MvPolynomial.coeff_mul_monomial, mul_one]
    have hsupp : a + Finsupp.single i 1 ∈ (p * MvPolynomial.X i).support := by
      rw [MvPolynomial.mem_support_iff, hmul]
      exact MvPolynomial.mem_support_iff.1 ha
    have hp' : p * MvPolynomial.X i ∈ monomialIdeal k S := by
      simpa [smul_eq_mul, mul_comm] using hp
    obtain ⟨s, hs, hsa⟩ := mem_monomialIdeal_iff.1 hp' (a + Finsupp.single i 1) hsupp
    refine ⟨s - Finsupp.single i 1, ⟨s, hs, rfl⟩, ?_⟩
    intro j
    exact Nat.sub_le_of_le_add (hsa j)
  · rw [monomialIdeal_le_iff]
    rintro _ ⟨s, hs, rfl⟩
    rw [Submodule.mem_colon_singleton]
    have hmul : MvPolynomial.monomial (s - Finsupp.single i 1) (1 : k) * MvPolynomial.X i =
        MvPolynomial.monomial (s - Finsupp.single i 1 + Finsupp.single i 1) (1 : k) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    dsimp only
    rw [smul_eq_mul, hmul, monomial_mem_monomialIdeal_iff]
    refine ⟨s, hs, fun j ↦ ?_⟩
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
    omega

/-- Adding a variable `x_i` to a monomial ideal `monomialIdeal k S` yields the monomial ideal
generated by `insert (single i 1) S`. -/
theorem sup_span_X_monomialIdeal {k σ : Type*} [CommSemiring k] (S : Set (σ →₀ ℕ)) (i : σ) :
    monomialIdeal k S ⊔ Ideal.span {MvPolynomial.X i} =
      monomialIdeal k (insert (Finsupp.single i 1) S) := by
  have hx : Ideal.span {MvPolynomial.X i} =
      monomialIdeal k ({Finsupp.single i 1} : Set (σ →₀ ℕ)) := by
    rw [monomialIdeal_singleton, MvPolynomial.X]
  rw [hx, ← monomialIdeal_union, Set.union_comm, Set.singleton_union]

/-- Hilbert-function step identity for a monomial ideal `J` and a variable `x_i`:
`h_{R/J}(0) = h_{R/(J + ⟨x_i⟩)}(0)`. -/
theorem hilbertFunction_monomialIdeal_step_zero {k σ : Type*} [Field k] [Finite σ]
    (S : Set (σ →₀ ℕ)) (i : σ) :
    hilbertFunction (monomialIdeal k S) 0 =
      hilbertFunction (monomialIdeal k S ⊔ Ideal.span {MvPolynomial.X i}) 0 := by
  rw [sup_span_X_monomialIdeal, hilbertFunction_monomialIdeal_eq_ncard,
    hilbertFunction_monomialIdeal_eq_ncard]
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, forall_eq_or_imp, and_congr_right_iff]
  intro ha0
  have hzero : a = 0 := (Finsupp.degree_eq_zero_iff a).1 ha0
  subst hzero
  have hns : ¬ Finsupp.single i 1 ≤ (0 : σ →₀ ℕ) := by
    intro h
    have := h i
    simp at this
  exact ⟨fun h ↦ ⟨hns, h⟩, fun h ↦ h.2⟩

/-- Hilbert-function step identity for a monomial ideal `J` and a variable `x_i` at degree `d + 1`:
`h_{R/J}(d + 1) = h_{R/(J + ⟨x_i⟩)}(d + 1) + h_{R/(J : x_i)}(d)`. -/
theorem hilbertFunction_monomialIdeal_step_succ {k σ : Type*} [Field k] [Finite σ]
    (S : Set (σ →₀ ℕ)) (i : σ) (d : ℕ) :
    hilbertFunction (monomialIdeal k S) (d + 1) =
      hilbertFunction (monomialIdeal k S ⊔ Ideal.span {MvPolynomial.X i}) (d + 1) +
        hilbertFunction
          ((monomialIdeal k S).colon
            (↑(Ideal.span {MvPolynomial.X i} : Ideal (MvPolynomial σ k))))
          d := by
  classical
  rw [sup_span_X_monomialIdeal, colon_X_monomialIdeal,
    hilbertFunction_monomialIdeal_eq_ncard, hilbertFunction_monomialIdeal_eq_ncard,
    hilbertFunction_monomialIdeal_eq_ncard]
  set A := {a : σ →₀ ℕ | a.degree = d + 1 ∧ ∀ s ∈ S, ¬ s ≤ a}
  set A₀ := {a : σ →₀ ℕ | a.degree = d + 1 ∧ ∀ s ∈ insert (Finsupp.single i 1) S, ¬ s ≤ a}
  set A₁ := {a ∈ A | 0 < a i}
  set B := {b : σ →₀ ℕ | b.degree = d ∧
    ∀ s ∈ (fun a : σ →₀ ℕ ↦ a - Finsupp.single i 1) '' S, ¬ s ≤ b}
  have hA_fin : A.Finite := (finite_degree_eq (σ := σ) (d + 1)).subset fun _ h ↦ h.1
  have hunion : A = A₀ ∪ A₁ := by
    ext a
    simp only [A, A₀, A₁, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, forall_eq_or_imp,
      Finsupp.single_le_iff]
    constructor
    · rintro ⟨hdeg, h⟩
      by_cases hi : 0 < a i
      · exact Or.inr ⟨⟨hdeg, h⟩, hi⟩
      · exact Or.inl ⟨hdeg, hi, h⟩
    · rintro (⟨hdeg, -, h⟩ | ⟨⟨hdeg, h⟩, -⟩) <;> exact ⟨hdeg, h⟩
  have hdisj : Disjoint A₀ A₁ := by
    rw [Set.disjoint_left]
    intro a ha₀ ha₁
    have hnot : ¬ Finsupp.single i 1 ≤ a := ha₀.2 _ (Or.inl rfl)
    exact hnot (Finsupp.single_le_iff.2 ha₁.2)
  have hcard_union : A.ncard = A₀.ncard + A₁.ncard := by
    rw [hunion]
    exact Set.ncard_union_eq hdisj (hA_fin.subset (hunion ▸ Set.subset_union_left))
      (hA_fin.subset (hunion ▸ Set.subset_union_right))
  have hbij : A₁.ncard = B.ncard := by
    have hinj : Function.Injective (fun b : σ →₀ ℕ ↦ b + Finsupp.single i 1) :=
      add_left_injective (Finsupp.single i 1)
    have himg : (fun b : σ →₀ ℕ ↦ b + Finsupp.single i 1) '' B = A₁ := by
      ext a
      constructor
      · rintro ⟨b, ⟨hbdeg, hbS⟩, rfl⟩
        refine ⟨⟨by simp [map_add, hbdeg], fun s hs hsa ↦ ?_⟩, by simp⟩
        refine hbS (s - Finsupp.single i 1) ⟨s, hs, rfl⟩ fun j ↦ ?_
        exact Nat.sub_le_of_le_add (hsa j)
      · rintro ⟨⟨hadeg, haS⟩, hai⟩
        refine ⟨a - Finsupp.single i 1, ⟨?_, ?_⟩, ?_⟩
        · have hsub_add : a - Finsupp.single i 1 + Finsupp.single i 1 = a := by
            ext j
            by_cases hji : j = i
            · subst hji; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                Finsupp.single_eq_same]; omega
            · simp [hji]
          have hdeg_add : (a - Finsupp.single i 1).degree + 1 = d + 1 := by
            simpa [map_add, hadeg] using congrArg Finsupp.degree hsub_add
          omega
        · rintro _ ⟨s, hs, rfl⟩ hle
          refine haS s hs fun j ↦ ?_
          have hj := hle j
          by_cases hji : j = i
          · subst hji
            simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same] at hj
            omega
          · simpa [hji] using hj
        · ext j
          by_cases hji : j = i
          · subst hji; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
              Finsupp.single_eq_same]; omega
          · simp [hji]
    rw [← himg, Set.ncard_image_of_injective B hinj]
  rw [hcard_union, hbij]

/-- **HPS Case 4 recursion** (`main.tex:246`): for any monomial ideal `J` and variable `x_i`,
`H_{R/J}(z) = H_{R/(J + ⟨x_i⟩)}(z) + z * H_{R/(J : x_i)}(z)`. -/
theorem hilbertSeries_monomialIdeal_step {k σ : Type*} [Field k] [Finite σ]
    (S : Set (σ →₀ ℕ)) (i : σ) :
    hilbertSeries (monomialIdeal k S) =
      hilbertSeries (monomialIdeal k S ⊔ Ideal.span {MvPolynomial.X i}) +
        PowerSeries.X *
          hilbertSeries
            ((monomialIdeal k S).colon
              (↑(Ideal.span {MvPolynomial.X i} : Ideal (MvPolynomial σ k)))) := by
  ext d
  rw [map_add, coeff_hilbertSeries, coeff_hilbertSeries]
  cases d with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul,
      add_zero, hilbertFunction_monomialIdeal_step_zero]
  | succ d =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_hilbertSeries, hilbertFunction_monomialIdeal_step_succ,
      Nat.cast_add]

end ColonAndRecursion

section HPSMinGen

variable {σ : Type*} [DecidableEq σ]

/-- Computable extraction of the minimal elements of a finite set of monomial exponents. -/
def reduceMinGen (T : Finset (σ →₀ ℕ)) : Finset (σ →₀ ℕ) :=
  T.filter fun a ↦ ∀ b ∈ T, b ≤ a → b = a

/-- Membership in `reduceMinGen T` characterizes minimal elements of `T`. -/
theorem mem_reduceMinGen {T : Finset (σ →₀ ℕ)} {a : σ →₀ ℕ} :
    a ∈ reduceMinGen T ↔ a ∈ T ∧ ∀ b ∈ T, b ≤ a → b = a := by
  simp [reduceMinGen]

/-- `reduceMinGen T` generates the same monomial ideal as `T`. -/
theorem monomialIdeal_reduceMinGen (k : Type*) [CommSemiring k] [Nontrivial k]
    (T : Finset (σ →₀ ℕ)) :
    monomialIdeal k (reduceMinGen T : Set (σ →₀ ℕ)) = monomialIdeal k (T : Set (σ →₀ ℕ)) := by
  refine le_antisymm (monomialIdeal_mono fun a ha ↦ (mem_reduceMinGen.1 ha).1) ?_
  rw [monomialIdeal_le_iff]
  intro a ha
  rw [monomial_mem_monomialIdeal_iff]
  obtain ⟨b, hb, hba⟩ := exists_mem_minGenerators_le (S := (T : Set (σ →₀ ℕ))) ha
  exact ⟨b, mem_reduceMinGen.2 (mem_minGenerators_iff.1 hb), hba⟩

/-- Termination measure for the recursive HPS algorithm: the sum of `deg(m) - 1` over minimal
generators `m`. -/
def hpsMeasure (T : Finset (σ →₀ ℕ)) : ℕ :=
  ∑ a ∈ reduceMinGen T, (a.degree - 1)

private theorem hpsMeasure_insert_single_lt {T : Finset (σ →₀ ℕ)} {m : σ →₀ ℕ} {i : σ}
    (hm : m ∈ reduceMinGen T) (hmdeg : 1 < m.degree) (hmi : 0 < m i) :
    hpsMeasure (insert (Finsupp.single i 1) (reduceMinGen T)) < hpsMeasure T := by
  set T' := reduceMinGen T
  have hsub : reduceMinGen (insert (Finsupp.single i 1) T') ⊆
      insert (Finsupp.single i 1) (T'.erase m) := by
    intro a ha
    have ha' := mem_reduceMinGen.1 ha
    rcases Finset.mem_insert.1 ha'.1 with rfl | haT'
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, haT'⟩)
      intro ham
      subst ham
      have hle : Finsupp.single i 1 ≤ a := Finsupp.single_le_iff.2 hmi
      have heq := ha'.2 (Finsupp.single i 1) (Finset.mem_insert_self _ _) hle
      have hdeg := congrArg Finsupp.degree heq
      simp at hdeg
      omega
  have hle1 : hpsMeasure (insert (Finsupp.single i 1) T') ≤
      ∑ a ∈ insert (Finsupp.single i 1) (T'.erase m), (a.degree - 1) :=
    Finset.sum_le_sum_of_subset hsub
  have hle2 : ∑ a ∈ insert (Finsupp.single i 1) (T'.erase m), (a.degree - 1) ≤
      ∑ a ∈ T'.erase m, (a.degree - 1) := by
    by_cases hmem : Finsupp.single i 1 ∈ T'.erase m
    · rw [Finset.insert_eq_of_mem hmem]
    · rw [Finset.sum_insert hmem]
      simp
  have hlt : ∑ a ∈ T'.erase m, (a.degree - 1) < ∑ a ∈ T', (a.degree - 1) := by
    rw [← Finset.add_sum_erase T' (fun a ↦ a.degree - 1) hm]
    omega
  exact (hle1.trans hle2).trans_lt hlt

private theorem hpsMeasure_image_sub_single_lt {T : Finset (σ →₀ ℕ)} {m : σ →₀ ℕ} {i : σ}
    (hm : m ∈ reduceMinGen T) (hmdeg : 1 < m.degree) (hmi : 0 < m i) :
    hpsMeasure ((reduceMinGen T).image (fun a ↦ a - Finsupp.single i 1)) < hpsMeasure T := by
  set T' := reduceMinGen T
  have hsub : reduceMinGen (T'.image (fun a ↦ a - Finsupp.single i 1)) ⊆
      T'.image (fun a ↦ a - Finsupp.single i 1) :=
    Finset.filter_subset _ _
  have hle1 : hpsMeasure (T'.image (fun a ↦ a - Finsupp.single i 1)) ≤
      ∑ a ∈ T'.image (fun a ↦ a - Finsupp.single i 1), (a.degree - 1) :=
    Finset.sum_le_sum_of_subset hsub
  have hle2 : ∑ a ∈ T'.image (fun a ↦ a - Finsupp.single i 1), (a.degree - 1) ≤
      ∑ a ∈ T', ((a - Finsupp.single i 1).degree - 1) :=
    Finset.sum_image_le_of_nonneg (fun _ _ ↦ Nat.zero_le _)
  have hlt : ∑ a ∈ T', ((a - Finsupp.single i 1).degree - 1) < ∑ a ∈ T', (a.degree - 1) := by
    refine Finset.sum_lt_sum (fun a _ ↦ ?_) ⟨m, hm, ?_⟩
    · exact Nat.sub_le_sub_right (Finsupp.degree_mono tsub_le_self) 1
    · have hsub_add : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
        ext j
        by_cases hji : j = i
        · subst hji; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_eq_same]; omega
        · simp [hji]
      have hdeg_eq : (m - Finsupp.single i 1).degree + 1 = m.degree := by
        simpa [map_add] using congrArg Finsupp.degree hsub_add
      omega
  exact (hle1.trans hle2).trans_lt hlt

end HPSMinGen

section HPSAlgorithm

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **Algorithm 1 (`HPS`)** (`main.tex:260-280`): computes the Hilbert series `H_{R/J}(z)` of the
monomial ideal `J = ⟨T⟩ ⊆ k[σ]` recursively via Cases 1–4. -/
noncomputable def hps (T : Finset (σ →₀ ℕ)) : PowerSeries ℤ :=
  let T' := reduceMinGen T
  if h1 : T' = ∅ then
    invOneSubX ^ Fintype.card σ
  else if h2 : (0 : σ →₀ ℕ) ∈ T' then
    0
  else if hdeg : ∀ a ∈ T', a.degree = 1 then
    invOneSubX ^ (Fintype.card σ - T'.card)
  else
    have hex : ∃ m ∈ T', ∃ i : σ, 1 < m.degree ∧ 0 < m i := by
      push Not at hdeg
      obtain ⟨m, hm, hmne⟩ := hdeg
      have hm0 : m ≠ 0 := fun h ↦ h2 (h ▸ hm)
      have hmpos : 0 < m.degree :=
        Nat.pos_iff_ne_zero.2 (by simpa [Finsupp.degree_eq_zero_iff] using hm0)
      have hmgt : 1 < m.degree := by omega
      obtain ⟨i, hi⟩ : m.support.Nonempty := Finsupp.support_nonempty_iff.2 hm0
      exact ⟨m, hm, i, hmgt, Nat.pos_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)⟩
    let i := hex.choose_spec.2.choose
    hps (insert (Finsupp.single i 1) T') +
      PowerSeries.X * hps (T'.image (fun a ↦ a - Finsupp.single i 1))
termination_by hpsMeasure T
decreasing_by
  · exact hpsMeasure_insert_single_lt hex.choose_spec.1
      hex.choose_spec.2.choose_spec.1 hex.choose_spec.2.choose_spec.2
  · exact hpsMeasure_image_sub_single_lt hex.choose_spec.1
      hex.choose_spec.2.choose_spec.1 hex.choose_spec.2.choose_spec.2

/-- **Correctness of Algorithm 1 (`HPS`)** (`main.tex:260-280`): for any finite set of monomial
generators `T` over any field `k`, `hps T` computes the exact Hilbert series `H_{R/⟨T⟩}(z)`. -/
theorem hps_eq_hilbertSeries (k : Type*) [Field k] (T : Finset (σ →₀ ℕ)) :
    hps T = hilbertSeries (monomialIdeal k (T : Set (σ →₀ ℕ))) := by
  suffices ∀ n (T : Finset (σ →₀ ℕ)), hpsMeasure T = n →
      hps T = hilbertSeries (monomialIdeal k (T : Set (σ →₀ ℕ))) from
    this (hpsMeasure T) T rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T hn
    rw [← monomialIdeal_reduceMinGen k T]
    rw [hps]
    dsimp only
    set T' := reduceMinGen T
    split_ifs with h1 h2 h3
    · -- Case 1: T' = ∅
      rw [h1, Finset.coe_empty, monomialIdeal_empty, hilbertSeries_bot]
    · -- Case 2: 0 ∈ T' (so ⟨T'⟩ = R)
      have htop : monomialIdeal k (T' : Set (σ →₀ ℕ)) = ⊤ :=
        top_unique (by
          rw [← monomialIdeal_singleton_zero k (σ := σ)]
          exact monomialIdeal_mono (Set.singleton_subset_iff.2 h2))
      rw [htop, hilbertSeries_top]
    · -- Case 3: every element of T' has degree 1
      let V : Finset σ := Finset.univ.filter fun i ↦ Finsupp.single i 1 ∈ T'
      have himg : (fun i : σ ↦ Finsupp.single i 1) '' (V : Set σ) = (T' : Set (σ →₀ ℕ)) := by
        ext a
        simp only [Set.mem_image, Finset.mem_coe, V, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro ha
          have hdeg1 : a.degree = 1 := h3 a ha
          have hne : a ≠ 0 := fun h ↦ by simp [h] at hdeg1
          obtain ⟨i, hi⟩ : a.support.Nonempty := Finsupp.support_nonempty_iff.2 hne
          have hai : 1 ≤ a i := Nat.pos_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
          have hle : Finsupp.single i 1 ≤ a := Finsupp.single_le_iff.2 hai
          have heq : Finsupp.single i 1 = a := by
            by_contra hne'
            have hlt := degree_lt_of_lt (lt_of_le_of_ne hle hne')
            simp [hdeg1] at hlt
          exact ⟨i, heq ▸ ha, heq⟩
      have hcard : V.card = T'.card := by
        have hinj : Function.Injective (fun i : σ ↦ Finsupp.single i 1) :=
          Finsupp.single_left_injective one_ne_zero
        have hnc := congrArg Set.ncard himg
        rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Set.ncard_coe_finset] at hnc
        exact hnc
      rw [← hcard, ← himg, hilbertSeries_vars]
    · -- Case 4: recursive split on a variable dividing a generator of degree ≥ 2
      have hex : ∃ m ∈ T', ∃ i : σ, 1 < m.degree ∧ 0 < m i := by
        push Not at h3
        obtain ⟨m, hm, hmne⟩ := h3
        have hm0 : m ≠ 0 := fun h ↦ h2 (h ▸ hm)
        have hmpos : 0 < m.degree :=
          Nat.pos_iff_ne_zero.2 (by simpa [Finsupp.degree_eq_zero_iff] using hm0)
        have hmgt : 1 < m.degree := by omega
        obtain ⟨i, hi⟩ : m.support.Nonempty := Finsupp.support_nonempty_iff.2 hm0
        exact ⟨m, hm, i, hmgt, Nat.pos_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)⟩
      let i := hex.choose_spec.2.choose
      have hlt1 : hpsMeasure (insert (Finsupp.single i 1) T') < n :=
        hn ▸ hpsMeasure_insert_single_lt hex.choose_spec.1
          hex.choose_spec.2.choose_spec.1 hex.choose_spec.2.choose_spec.2
      have hlt2 : hpsMeasure (T'.image (fun a ↦ a - Finsupp.single i 1)) < n :=
        hn ▸ hpsMeasure_image_sub_single_lt hex.choose_spec.1
          hex.choose_spec.2.choose_spec.1 hex.choose_spec.2.choose_spec.2
      rw [ih _ hlt1 _ rfl, ih _ hlt2 _ rfl, Finset.coe_insert, Finset.coe_image,
        ← sup_span_X_monomialIdeal, ← colon_X_monomialIdeal, ← hilbertSeries_monomialIdeal_step]

/-- For any monomial ideal `J ⊆ k[σ]`, `hps` applied to its minimal generators computes
`hilbertSeries J`. -/
theorem hps_minGenerators_eq_hilbertSeries {k : Type*} [Field k]
    {J : Ideal (MvPolynomial σ k)} (hJ : IsMonomialIdeal J) :
    hps (minGeneratorsFinset (monomialExponents J)) = hilbertSeries J := by
  rw [hps_eq_hilbertSeries k]
  have hset : (minGeneratorsFinset (monomialExponents J) : Set (σ →₀ ℕ)) =
      minGenerators (monomialExponents J) := by
    ext a
    simp [mem_minGeneratorsFinset]
  rw [hset, monomialIdeal_minGenerators_eq hJ]

end HPSAlgorithm

end Papers.arxiv_2505_10246
