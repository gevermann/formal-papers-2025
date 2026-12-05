module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhichao Chen, Zixu Li, "A cluster theory
   approach from mutation invariants to Diophantine equations", arXiv:2501.09435,
   https://arxiv.org/abs/2501.09435v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09435.RankTwoTables

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rank-Two Finite-Type Classification (Example 2.3)

Formalizes the complete classification of rank-two cluster algebras of finite type from
Section 2.1, Example 2.3 of Chen--Li, *A cluster theory approach from mutation invariants to
Diophantine equations* (`arXiv:2501.09435`):

1. **Skew-symmetrizability and coordinate-swap symmetry**: `isSkewSymmetrizer_rankTwoMatrix_iff`,
   `isFiniteType_swap_rankTwo` (via the `ℚ`-algebra involution swapping `ratVar 0 ↔ ratVar 1`
   and `ringHom_map_mutateWord`/`mutateWord_neg_B`), `isFiniteType_rankTwo_two_one`, and
   `isFiniteType_rankTwo_three_one`.
2. **Rational-function evaluation at rational points**: private evaluation predicate `HasEvalAt`
   with `unique`, `ratVar`, `one`, `add`, `sub`, `pow`, `div`.
3. **Infinite-type proofs via alternating seed evaluations**:
   - `not_isFiniteType_rankTwo_of_four_le_mul` (evaluating `altWord k` at `(1, 1)`) and
   - `not_isFiniteType_rankTwo_zero_left` / `not_isFiniteType_rankTwo_zero_right` (evaluating
     `altWord (4 * r)` at `(1, 2)`).
4. **Complete rank-two classification**: `isFiniteType_rankTwo_iff_of_isSkewSymmetrizer` and the
   unconditional characterization `isFiniteType_rankTwo_iff`.

## Main declarations

- `Papers.«arxiv-2501.09435».isSkewSymmetrizer_rankTwoMatrix_iff`
- `Papers.«arxiv-2501.09435».isFiniteType_swap_rankTwo`,
  `Papers.«arxiv-2501.09435».isFiniteType_rankTwo_two_one`,
  `Papers.«arxiv-2501.09435».isFiniteType_rankTwo_three_one`
- `Papers.«arxiv-2501.09435».not_isFiniteType_rankTwo_of_four_le_mul`,
  `Papers.«arxiv-2501.09435».not_isFiniteType_rankTwo_zero_left`,
  `Papers.«arxiv-2501.09435».not_isFiniteType_rankTwo_zero_right`
- `Papers.«arxiv-2501.09435».isFiniteType_rankTwo_iff_of_isSkewSymmetrizer`,
  `Papers.«arxiv-2501.09435».isFiniteType_rankTwo_iff`
-/

public section

namespace Papers.arxiv_2501_09435

/-! ### 1. Skew-Symmetrizability and Coordinate-Swap Symmetry -/

section SkewSymmetrizerAndSwap

/-- A rank-two integer matrix `rankTwoMatrix m n` (`m, n : ℕ`) admits a left skew-symmetrizer
if and only if `m = 0 ∧ n = 0` or `0 < m ∧ 0 < n`. -/
theorem isSkewSymmetrizer_rankTwoMatrix_iff (m n : ℕ) :
    (∃ s : Fin 2 → ℤ, (rankTwoMatrix m n).IsSkewSymmetrizer s) ↔
      (m = 0 ∧ n = 0) ∨ (0 < m ∧ 0 < n) := by
  constructor
  · rintro ⟨s, hs⟩
    have hs0 := hs.pos 0; have hs1 := hs.pos 1; have hmul := hs.mul_apply 0 1
    simp only [rankTwoMatrix_apply] at hmul; norm_num at hmul
    have heq : s 0 * (m : ℤ) = s 1 * (n : ℤ) := by linarith
    by_cases hm : m = 0 <;> by_cases hn : n = 0
    · exact Or.inl ⟨hm, hn⟩
    · have hmn : s 1 * (n : ℤ) = 0 := by rw [← heq, hm]; simp
      exact absurd ((mul_eq_zero.mp hmn).resolve_left hs1.ne') (Int.natCast_ne_zero.mpr hn)
    · have hmn : s 0 * (m : ℤ) = 0 := by rw [heq, hn]; simp
      exact absurd ((mul_eq_zero.mp hmn).resolve_left hs0.ne') (Int.natCast_ne_zero.mpr hm)
    · exact Or.inr ⟨Nat.pos_of_ne_zero hm, Nat.pos_of_ne_zero hn⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hm, hn⟩)
    · exact ⟨fun _ ↦ 1, isSkewSymmetrizer_rankTwoMatrix_zero⟩
    · exact ⟨fun i ↦ if i = 0 then (n : ℤ) else (m : ℤ),
        isSkewSymmetrizer_rankTwoMatrix (Int.natCast_pos.mpr hm) (Int.natCast_pos.mpr hn)⟩

private noncomputable def swapRatFunBaseHom : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] RatFun 2 :=
  (IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 2) ℚ) (RatFun 2)).comp
    (MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).toAlgHom

private lemma swapRatFunBaseHom_injective : Function.Injective swapRatFunBaseHom :=
  (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) (RatFun 2)).comp
    (MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).injective

private noncomputable def swapRatFunHom : RatFun 2 →ₐ[ℚ] RatFun 2 :=
  IsFractionRing.liftAlgHom swapRatFunBaseHom_injective

private lemma swapRatFunHom_ratVar (i : Fin 2) :
    swapRatFunHom (ratVar i) = ratVar (Equiv.swap (0 : Fin 2) 1 i) := by
  rw [swapRatFunHom, ratVar_def, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
  simp [swapRatFunBaseHom, ratVar_def]

private lemma swapRatFunHom_comp_self :
    swapRatFunHom.comp swapRatFunHom = AlgHom.id ℚ (RatFun 2) := by
  apply AlgHom.toRingHom_injective; apply @IsFractionRing.ringHom_ext (MvPolynomial (Fin 2) ℚ)
  intro p
  have hcomp : (swapRatFunHom.comp swapRatFunHom).comp
      (IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 2) ℚ) (RatFun 2)) =
      IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 2) ℚ) (RatFun 2) := by
    ext i; simp only [AlgHom.coe_comp, Function.comp_apply, IsScalarTower.coe_toAlgHom']
    change swapRatFunHom (swapRatFunHom (ratVar i)) = ratVar i
    rw [swapRatFunHom_ratVar, swapRatFunHom_ratVar]; fin_cases i <;> simp
  exact DFunLike.congr_fun hcomp p

private noncomputable def swapRatFunEquiv : RatFun 2 ≃ₐ[ℚ] RatFun 2 :=
  AlgEquiv.ofAlgHom swapRatFunHom swapRatFunHom swapRatFunHom_comp_self swapRatFunHom_comp_self

private lemma swapRatFunEquiv_ratVar (i : Fin 2) :
    swapRatFunEquiv (ratVar i) = ratVar (Equiv.swap (0 : Fin 2) 1 i) :=
  swapRatFunHom_ratVar i

private lemma permAct_swap_rankTwoMatrix (m n : ℕ) :
    permAct (Equiv.swap (0 : Fin 2) 1) (rankTwoMatrix m n) = -rankTwoMatrix n m := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [permAct_apply, rankTwoMatrix_apply]

private lemma isFiniteType_rankTwo_symm {m n : ℕ} (h : IsFiniteType (rankTwoMatrix m n)) :
    IsFiniteType (rankTwoMatrix n m) := by
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let Ψ : TauCeti.ClusterSeed (Fin 2) (RatFun 2) →
      TauCeti.ClusterSeed (Fin 2) (RatFun 2) :=
    fun s ↦ ⟨swapRatFunEquiv ∘ s.x ∘ σ, -permAct σ s.B⟩
  have hsub : Set.range (initialSeed (rankTwoMatrix n m)).mutateWord ⊆
      Ψ '' Set.range (initialSeed (rankTwoMatrix m n)).mutateWord := by
    rintro _ ⟨w, rfl⟩
    refine ⟨(initialSeed (rankTwoMatrix m n)).mutateWord (w.map σ), ⟨w.map σ, rfl⟩, ?_⟩
    have hσ_symm : σ.symm = σ := Equiv.swap_inv 0 1
    have hB_eq : (-rankTwoMatrix n m).submatrix σ.symm σ.symm = rankTwoMatrix m n := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [σ, rankTwoMatrix_apply]
    have hseed : (⟨swapRatFunEquiv.toRingHom ∘ (initialSeed (rankTwoMatrix m n)).x,
        (initialSeed (rankTwoMatrix m n)).B⟩ :
        TauCeti.ClusterSeed (Fin 2) (RatFun 2)) =
        (initialSeed (-rankTwoMatrix n m)).reindex σ := by
      ext i j
      · change swapRatFunEquiv (ratVar i) = ratVar (σ.symm i)
        rw [swapRatFunEquiv_ratVar, hσ_symm]
      · exact (congrFun (congrFun hB_eq i) j).symm
    have hB_mat : -permAct σ ((initialSeed (rankTwoMatrix m n)).mutateWord (w.map σ)).B =
        ((initialSeed (rankTwoMatrix n m)).mutateWord w).B := by
      rw [mutateWord_initialSeed_B, mutateWord_initialSeed_B, permAct_matrixMutateWord,
        permAct_swap_rankTwoMatrix, matrixMutateWord_neg, neg_neg]
    ext i j
    · change swapRatFunEquiv.toRingHom
        (((initialSeed (rankTwoMatrix m n)).mutateWord (w.map σ)).x (σ i)) =
        ((initialSeed (rankTwoMatrix n m)).mutateWord w).x i
      rw [ringHom_map_mutateWord swapRatFunEquiv.toRingHom, hseed]
      have hre := congrArg (fun s : TauCeti.ClusterSeed (Fin 2) (RatFun 2) ↦ s.x (σ i))
        (TauCeti.ClusterSeed.mutateWord_reindex σ (initialSeed (-rankTwoMatrix n m)) w)
      rw [hre, TauCeti.ClusterSeed.reindex_x, Function.comp_apply, hσ_symm,
        show σ (σ i) = i by fin_cases i <;> simp [σ]]
      rw [initialSeed_def, initialSeed_def, mutateWord_neg_B]
    · exact congrFun (congrFun hB_mat i) j
  exact (h.image Ψ).subset hsub

/-- Swapping `(m, n)` preserves finite-type status of `rankTwoMatrix m n`. -/
theorem isFiniteType_swap_rankTwo (m n : ℕ) :
    IsFiniteType (rankTwoMatrix n m) ↔ IsFiniteType (rankTwoMatrix m n) :=
  ⟨isFiniteType_rankTwo_symm, isFiniteType_rankTwo_symm⟩

/-- `rankTwoMatrix 2 1` is of finite type (type `B₂`). -/
theorem isFiniteType_rankTwo_two_one : IsFiniteType (rankTwoMatrix 2 1) :=
  (isFiniteType_swap_rankTwo 2 1).mp isFiniteType_b2

/-- `rankTwoMatrix 3 1` is of finite type (type `G₂`). -/
theorem isFiniteType_rankTwo_three_one : IsFiniteType (rankTwoMatrix 3 1) :=
  (isFiniteType_swap_rankTwo 3 1).mp isFiniteType_g2

end SkewSymmetrizerAndSwap

/-! ### 2. Rational-Function Evaluation at Rational Points -/

section HasEvalAt

private def HasEvalAt (v : Fin 2 → ℚ) (z : RatFun 2) (q : ℚ) : Prop :=
  ∃ P Q : MvPolynomial (Fin 2) ℚ,
    MvPolynomial.eval v Q ≠ 0 ∧
    z = algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2) P /
      algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2) Q ∧
    MvPolynomial.eval v P / MvPolynomial.eval v Q = q

private lemma algebraMap_ne_zero_of_eval {v : Fin 2 → ℚ} {Q : MvPolynomial (Fin 2) ℚ}
    (hQ : MvPolynomial.eval v Q ≠ 0) :
    algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2) Q ≠ 0 := fun h0 ↦ by
  have hQ0 : Q = 0 := (IsFractionRing.to_map_eq_zero_iff).mp h0
  rw [hQ0, map_zero] at hQ
  exact hQ rfl

namespace HasEvalAt

private lemma unique {v : Fin 2 → ℚ} {z : RatFun 2} {q₁ q₂ : ℚ}
    (h₁ : HasEvalAt v z q₁) (h₂ : HasEvalAt v z q₂) : q₁ = q₂ := by
  obtain ⟨P₁, Q₁, hQ₁, hz₁, hev₁⟩ := h₁; obtain ⟨P₂, Q₂, hQ₂, hz₂, hev₂⟩ := h₂
  have hmul : algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2) (P₁ * Q₂) =
      algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2) (P₂ * Q₁) := by
    simp only [map_mul]
    exact (div_eq_div_iff (algebraMap_ne_zero_of_eval hQ₁)
      (algebraMap_ne_zero_of_eval hQ₂)).mp (hz₁.symm.trans hz₂)
  have hev := congrArg (MvPolynomial.eval v) (IsFractionRing.injective _ _ hmul)
  simp only [map_mul] at hev; rw [← hev₁, ← hev₂]
  exact (div_eq_div_iff hQ₁ hQ₂).mpr hev

private lemma ratVar (v : Fin 2 → ℚ) (i : Fin 2) :
    HasEvalAt v (Papers.arxiv_2501_09435.ratVar i) (v i) :=
  ⟨MvPolynomial.X i, 1, by simp, by simp [ratVar_def], by simp⟩

private lemma one (v : Fin 2 → ℚ) : HasEvalAt v 1 1 := ⟨1, 1, by simp, by simp, by simp⟩

private lemma add {v : Fin 2 → ℚ} {z₁ z₂ : RatFun 2} {q₁ q₂ : ℚ}
    (h₁ : HasEvalAt v z₁ q₁) (h₂ : HasEvalAt v z₂ q₂) : HasEvalAt v (z₁ + z₂) (q₁ + q₂) := by
  obtain ⟨P₁, Q₁, hQ₁, rfl, rfl⟩ := h₁; obtain ⟨P₂, Q₂, hQ₂, rfl, rfl⟩ := h₂
  have hA₁ := algebraMap_ne_zero_of_eval hQ₁; have hA₂ := algebraMap_ne_zero_of_eval hQ₂
  refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, by simp [hQ₁, hQ₂], ?_, ?_⟩ <;>
    · simp only [map_add, map_mul]; field_simp

private lemma sub {v : Fin 2 → ℚ} {z₁ z₂ : RatFun 2} {q₁ q₂ : ℚ}
    (h₁ : HasEvalAt v z₁ q₁) (h₂ : HasEvalAt v z₂ q₂) : HasEvalAt v (z₁ - z₂) (q₁ - q₂) := by
  obtain ⟨P₁, Q₁, hQ₁, rfl, rfl⟩ := h₁; obtain ⟨P₂, Q₂, hQ₂, rfl, rfl⟩ := h₂
  have hA₁ := algebraMap_ne_zero_of_eval hQ₁; have hA₂ := algebraMap_ne_zero_of_eval hQ₂
  refine ⟨P₁ * Q₂ - P₂ * Q₁, Q₁ * Q₂, by simp [hQ₁, hQ₂], ?_, ?_⟩ <;>
    · simp only [map_sub, map_mul]; field_simp

private lemma pow {v : Fin 2 → ℚ} {z : RatFun 2} {q : ℚ}
    (h : HasEvalAt v z q) (k : ℕ) : HasEvalAt v (z ^ k) (q ^ k) := by
  obtain ⟨P, Q, hQ, rfl, rfl⟩ := h
  exact ⟨P ^ k, Q ^ k, by simp [hQ], by simp [div_pow], by simp [div_pow]⟩

private lemma div {v : Fin 2 → ℚ} {z₁ z₂ : RatFun 2} {q₁ q₂ : ℚ}
    (h₁ : HasEvalAt v z₁ q₁) (h₂ : HasEvalAt v z₂ q₂) (hq₂ : q₂ ≠ 0) :
    HasEvalAt v (z₁ / z₂) (q₁ / q₂) := by
  obtain ⟨P₁, Q₁, hQ₁, rfl, rfl⟩ := h₁; obtain ⟨P₂, Q₂, hQ₂, rfl, hev₂⟩ := h₂
  have hP₂ : MvPolynomial.eval v P₂ ≠ 0 := fun hp ↦ hq₂ (by rw [← hev₂, hp, zero_div])
  have hA₁ := algebraMap_ne_zero_of_eval hQ₁; have hA₂ := algebraMap_ne_zero_of_eval hQ₂
  have hAP₂ := algebraMap_ne_zero_of_eval hP₂
  refine ⟨P₁ * Q₂, Q₁ * P₂, by simp [hQ₁, hP₂], ?_, ?_⟩
  · simp only [map_mul]; field_simp
  · simp only [map_mul, ← hev₂]; field_simp

end HasEvalAt

end HasEvalAt

/-! ### 3. Infinite-Type Proofs via Alternating Seed Evaluations -/

section InfiniteTypeProofs

private lemma altWord_zero_eq : altWord 0 = [] := rfl

private lemma altWord_succ_eq (k : ℕ) :
    altWord (k + 1) = altWord k ++ [if Even k then 0 else 1] := rfl

private lemma clusterExchangeBinomial_rankTwo_nat (m n : ℕ) (x : Fin 2 → RatFun 2) :
    TauCeti.clusterExchangeBinomial x (rankTwoMatrix m n) 0 = x 1 ^ n + 1 ∧
      TauCeti.clusterExchangeBinomial x (rankTwoMatrix m n) 1 = x 0 ^ m + 1 := by
  constructor <;> simp [TauCeti.clusterExchangeBinomial_def, TauCeti.clusterPosMonomial_def,
    TauCeti.clusterNegMonomial_def, Fin.prod_univ_two]
  ring

private lemma rankTwo_growth_step {a b : ℚ} {p q : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : 0 < p) (hpq : 4 ≤ p * q) (hle : a ^ 2 ≤ b ^ q) :
    a < (b ^ q + 1) / a ∧ 1 ≤ (b ^ q + 1) / a ∧ b ^ 2 ≤ ((b ^ q + 1) / a) ^ p := by
  set a' := (b ^ q + 1) / a
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hmul : a * a' = b ^ q + 1 := mul_div_cancel₀ _ ha_pos.ne'
  have hlt : a < a' := lt_of_mul_lt_mul_left (by
    calc a * a = a ^ 2 := (sq a).symm
      _ ≤ b ^ q := hle
      _ < b ^ q + 1 := lt_add_one _
      _ = a * a' := hmul.symm) ha_pos.le
  have hsq : b ^ q < a' ^ 2 := by
    have h1' : a ^ 2 * b ^ q < (a * a') ^ 2 := by
      calc a ^ 2 * b ^ q ≤ b ^ q * b ^ q := mul_le_mul_of_nonneg_right hle (pow_nonneg hb_pos.le q)
        _ = (b ^ q) ^ 2 := (sq _).symm
        _ < (b ^ q + 1) ^ 2 :=
            pow_lt_pow_left₀ (lt_add_one _) (pow_nonneg hb_pos.le q) two_ne_zero
        _ = (a * a') ^ 2 := by rw [hmul]
    rw [mul_pow] at h1'; exact lt_of_mul_lt_mul_left h1' (sq_pos_of_pos ha_pos).le
  have hpows : (b ^ 2) ^ 2 < (a' ^ p) ^ 2 := by
    have hmp : b ^ (q * p) < (a' ^ 2) ^ p :=
      (pow_mul b q p).symm ▸ pow_lt_pow_left₀ hsq (pow_nonneg hb_pos.le q) hp.ne'
    have h4 : (b ^ 2) ^ 2 ≤ b ^ (q * p) := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hb (by simpa only [Nat.mul_comm] using hpq)
    have hswap : (a' ^ 2) ^ p = (a' ^ p) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
    exact lt_of_le_of_lt h4 (hswap ▸ hmp)
  have hbp : b ^ 2 ≤ a' ^ p := by
    by_contra hnot; push Not at hnot
    have hbad : (a' ^ p) ^ 2 < (b ^ 2) ^ 2 :=
      pow_lt_pow_left₀ hnot (pow_nonneg (lt_trans ha_pos hlt).le p) two_ne_zero
    linarith
  exact ⟨hlt, le_trans ha hlt.le, hbp⟩

private def evalOrbit (m n : ℕ) : ℕ → ℚ × ℚ
  | 0 => (1, 1)
  | k + 1 =>
    let p := evalOrbit m n k
    if Even k then ((p.2 ^ n + 1) / p.1, p.2) else (p.1, (p.1 ^ m + 1) / p.2)

private lemma evalOrbit_spec {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : 4 ≤ m * n) (k : ℕ) :
    1 ≤ (evalOrbit m n k).1 ∧ 1 ≤ (evalOrbit m n k).2 ∧
      (Even k → (evalOrbit m n k).1 ^ 2 ≤ (evalOrbit m n k).2 ^ n) ∧
      (Odd k → (evalOrbit m n k).2 ^ 2 ≤ (evalOrbit m n k).1 ^ m) := by
  induction k with
  | zero => simp [evalOrbit]
  | succ k ih =>
    rcases ih with ⟨h1, h2, he, ho⟩
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by simp [Nat.even_add_one, hk]
      obtain ⟨_, ha', hbp⟩ := rankTwo_growth_step h1 h2 hm hmn (he hk)
      simp only [evalOrbit, hk, ↓reduceIte]
      exact ⟨ha', h2, fun h ↦ absurd h hk1, fun _ ↦ hbp⟩
    · have hk1 : Even (k + 1) := by simp [Nat.even_add_one, hk]
      obtain ⟨_, hb', hap⟩ := rankTwo_growth_step h2 h1 hn (by rw [Nat.mul_comm]; exact hmn)
        (ho (Nat.not_even_iff_odd.mp hk))
      simp only [evalOrbit, hk, ↓reduceIte]
      exact ⟨h1, hb', fun _ ↦ hap, fun h ↦ absurd hk1 (Nat.not_even_iff_odd.mpr h)⟩

private lemma evalOrbit_sum_lt_succ {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : 4 ≤ m * n)
    (k : ℕ) :
    (evalOrbit m n k).1 + (evalOrbit m n k).2 <
      (evalOrbit m n (k + 1)).1 + (evalOrbit m n (k + 1)).2 := by
  obtain ⟨h1, h2, he, ho⟩ := evalOrbit_spec hm hn hmn k
  by_cases hk : Even k
  · obtain ⟨hlt, _, _⟩ := rankTwo_growth_step h1 h2 hm hmn (he hk)
    simp only [evalOrbit, hk, ↓reduceIte]; linarith
  · obtain ⟨hlt, _, _⟩ := rankTwo_growth_step h2 h1 hn (by rw [Nat.mul_comm]; exact hmn)
      (ho (Nat.not_even_iff_odd.mp hk))
    simp only [evalOrbit, hk, ↓reduceIte]; linarith

private lemma hasEvalAt_altWord {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : 4 ≤ m * n) (k : ℕ) :
    HasEvalAt (fun _ ↦ 1) (((initialSeed (rankTwoMatrix m n)).mutateWord (altWord k)).x 0)
        (evalOrbit m n k).1 ∧
      HasEvalAt (fun _ ↦ 1) (((initialSeed (rankTwoMatrix m n)).mutateWord (altWord k)).x 1)
        (evalOrbit m n k).2 := by
  let v : Fin 2 → ℚ := fun _ ↦ 1
  induction k with
  | zero =>
    rw [altWord_zero_eq, TauCeti.ClusterSeed.mutateWord_nil]; simp only [evalOrbit]
    exact ⟨HasEvalAt.ratVar v 0, HasEvalAt.ratVar v 1⟩
  | succ k ih =>
    obtain ⟨ih0, ih1⟩ := ih; obtain ⟨h1, h2, _, _⟩ := evalOrbit_spec hm hn hmn k
    let s := (initialSeed (rankTwoMatrix m n)).mutateWord (altWord k)
    have hB : s.B = rankTwoMatrix m n ∨ s.B = -rankTwoMatrix m n := by
      change ((initialSeed (rankTwoMatrix m n)).mutateWord (altWord k)).B = _ ∨ _
      rw [mutateWord_initialSeed_B,
        mutateWord_rankTwo_B m n (Int.natCast_nonneg m) (Int.natCast_nonneg n)]
      split_ifs <;> simp
    have hbin_eq : ∀ d : Fin 2, TauCeti.clusterExchangeBinomial s.x s.B d =
        TauCeti.clusterExchangeBinomial s.x (rankTwoMatrix m n) d := fun d ↦ by
      rcases hB with hB | hB <;> rw [hB]; exact TauCeti.clusterExchangeBinomial_neg _ _ d
    rw [altWord_succ_eq, TauCeti.ClusterSeed.mutateWord_concat]
    by_cases hk : Even k
    · simp only [hk, ↓reduceIte, evalOrbit]
      change HasEvalAt v ((s.mutate 0).x 0) _ ∧ HasEvalAt v ((s.mutate 0).x 1) _
      rw [TauCeti.ClusterSeed.mutate_x_same, hbin_eq 0,
        (clusterExchangeBinomial_rankTwo_nat m n s.x).1, inv_mul_eq_div,
        TauCeti.ClusterSeed.mutate_x_of_ne _ (by decide : (1 : Fin 2) ≠ 0)]
      exact ⟨((ih1.pow n).add (HasEvalAt.one v)).div ih0 (by linarith), ih1⟩
    · simp only [hk, ↓reduceIte, evalOrbit]
      change HasEvalAt v ((s.mutate 1).x 0) _ ∧ HasEvalAt v ((s.mutate 1).x 1) _
      rw [TauCeti.ClusterSeed.mutate_x_of_ne _ (by decide : (0 : Fin 2) ≠ 1),
        TauCeti.ClusterSeed.mutate_x_same, hbin_eq 1,
        (clusterExchangeBinomial_rankTwo_nat m n s.x).2, inv_mul_eq_div]
      exact ⟨ih0, ((ih0.pow m).add (HasEvalAt.one v)).div ih1 (by linarith)⟩

/-- Whenever `0 < m`, `0 < n`, and `4 ≤ m * n`, `rankTwoMatrix m n` is not of finite type. -/
theorem not_isFiniteType_rankTwo_of_four_le_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : 4 ≤ m * n) : ¬ IsFiniteType (rankTwoMatrix m n) := by
  intro hfin
  let f : ℕ → TauCeti.ClusterSeed (Fin 2) (RatFun 2) :=
    fun k ↦ (initialSeed (rankTwoMatrix m n)).mutateWord (altWord k)
  have hmono : StrictMono (fun k ↦ (evalOrbit m n k).1 + (evalOrbit m n k).2) :=
    strictMono_nat_of_lt_succ (evalOrbit_sum_lt_succ hm hn hmn)
  have hfinj : Function.Injective f := by
    intro k₁ k₂ heq
    obtain ⟨e10, e11⟩ := hasEvalAt_altWord hm hn hmn k₁
    obtain ⟨e20, e21⟩ := hasEvalAt_altWord hm hn hmn k₂
    rw [congrArg (fun s ↦ s.x 0) heq] at e10; rw [congrArg (fun s ↦ s.x 1) heq] at e11
    exact hmono.injective (by rw [e10.unique e20, e11.unique e21])
  exact Set.infinite_range_of_injective hfinj
    (hfin.subset (by rintro _ ⟨k, rfl⟩; exact ⟨altWord k, rfl⟩))

private lemma altWord_four_add (k : ℕ) (hk : Even k) :
    altWord (k + 4) = altWord k ++ [0, 1, 0, 1] := by
  have hk1 : ¬ Even (k + 1) := by simp [Nat.even_add_one, hk]
  have hk2 : Even (k + 2) := by simp [Nat.even_add_one, hk1]
  have hk3 : ¬ Even (k + 3) := by simp [Nat.even_add_one, hk2]
  rw [altWord_succ_eq, altWord_succ_eq, altWord_succ_eq, altWord_succ_eq]
  simp only [hk, hk1, hk2, hk3, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]

private lemma clusterExchangeBinomial_rankTwo_zero_left (n : ℕ) (x : Fin 2 → RatFun 2) :
    TauCeti.clusterExchangeBinomial x (rankTwoMatrix 0 n) 0 = x 1 ^ n + 1 ∧
      TauCeti.clusterExchangeBinomial x (rankTwoMatrix 0 n) 1 = x 0 ^ 0 + 1 := by
  simpa using clusterExchangeBinomial_rankTwo_nat 0 n x

private lemma mutateWord_zero_left_step (n : ℕ) (v : Fin 2 → ℚ) {a : ℚ} (ha : a ≠ 0)
    (s : TauCeti.ClusterSeed (Fin 2) (RatFun 2)) (hB : s.B = rankTwoMatrix 0 n)
    (hs0 : HasEvalAt v (s.x 0) a) (hs1 : HasEvalAt v (s.x 1) 2) :
    (s.mutateWord [0, 1, 0, 1]).B = rankTwoMatrix 0 n ∧
      HasEvalAt v ((s.mutateWord [0, 1, 0, 1]).x 0) (a * (2 / ((2 : ℚ) ^ n + 1))) ∧
      HasEvalAt v ((s.mutateWord [0, 1, 0, 1]).x 1) 2 := by
  have h0n : (0 : ℤ) ≤ 0 := le_rfl; have hnn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  have h2n_ne : ((2 : ℚ) ^ n + 1) ≠ 0 := by positivity
  let s₁ := s.mutate 0; let s₂ := s₁.mutate 1; let s₃ := s₂.mutate 0; let s₄ := s₃.mutate 1
  have hB₁ : s₁.B = -rankTwoMatrix 0 n := by
    change matrixMutate s.B 0 = _; rw [hB, matrixMutate_rankTwoMatrix h0n hnn 0]
  have hs₁0 : HasEvalAt v (s₁.x 0) (((2 : ℚ) ^ n + 1) / a) := by
    rw [show s₁.x 0 = (s.x 1 ^ n + 1) / s.x 0 by
      rw [TauCeti.ClusterSeed.mutate_x_same, hB,
        (clusterExchangeBinomial_rankTwo_zero_left n s.x).1, inv_mul_eq_div]]
    exact ((hs1.pow n).add (HasEvalAt.one v)).div hs0 ha
  have hs₁1 : HasEvalAt v (s₁.x 1) 2 := by
    simpa [s₁, TauCeti.ClusterSeed.mutate_x_of_ne _ (by decide : (1 : Fin 2) ≠ 0)] using hs1
  have hB₂ : s₂.B = rankTwoMatrix 0 n := by
    change matrixMutate s₁.B 1 = _
    rw [hB₁, matrixMutate_neg, matrixMutate_rankTwoMatrix h0n hnn 1, neg_neg]
  have hs₂0 : HasEvalAt v (s₂.x 0) (((2 : ℚ) ^ n + 1) / a) := by
    simpa [s₂, TauCeti.ClusterSeed.mutate_x_of_ne _ (by decide : (0 : Fin 2) ≠ 1)] using hs₁0
  have hs₂1 : HasEvalAt v (s₂.x 1) 1 := by
    rw [show s₂.x 1 = (s₁.x 0 ^ 0 + 1) / s₁.x 1 by
      rw [TauCeti.ClusterSeed.mutate_x_same, hB₁, TauCeti.clusterExchangeBinomial_neg,
        (clusterExchangeBinomial_rankTwo_zero_left n s₁.x).2, inv_mul_eq_div]]
    simpa [show (1 + 1 : ℚ) / 2 = 1 by norm_num] using
      (((hs₁0.pow 0).add (HasEvalAt.one v)).div hs₁1 (by norm_num))
  have hB₃ : s₃.B = -rankTwoMatrix 0 n := by
    change matrixMutate s₂.B 0 = _; rw [hB₂, matrixMutate_rankTwoMatrix h0n hnn 0]
  have hs₃0 : HasEvalAt v (s₃.x 0) (a * (2 / ((2 : ℚ) ^ n + 1))) := by
    have hq : ((1 : ℚ) ^ n + 1) / (((2 : ℚ) ^ n + 1) / a) = a * (2 / ((2 : ℚ) ^ n + 1)) := by
      rw [one_pow, one_add_one_eq_two]; field_simp
    rw [show s₃.x 0 = (s₂.x 1 ^ n + 1) / s₂.x 0 by
      rw [TauCeti.ClusterSeed.mutate_x_same, hB₂,
        (clusterExchangeBinomial_rankTwo_zero_left n s₂.x).1, inv_mul_eq_div], ← hq]
    exact ((hs₂1.pow n).add (HasEvalAt.one v)).div hs₂0 (div_ne_zero h2n_ne ha)
  have hs₃1 : HasEvalAt v (s₃.x 1) 1 := by
    simpa [s₃, TauCeti.ClusterSeed.mutate_x_of_ne _ (by decide : (1 : Fin 2) ≠ 0)] using hs₂1
  have hB₄ : s₄.B = rankTwoMatrix 0 n := by
    change matrixMutate s₃.B 1 = _
    rw [hB₃, matrixMutate_neg, matrixMutate_rankTwoMatrix h0n hnn 1, neg_neg]
  have hs₄0 : HasEvalAt v (s₄.x 0) (a * (2 / ((2 : ℚ) ^ n + 1))) := by
    simpa [s₄, TauCeti.ClusterSeed.mutate_x_of_ne _ (by decide : (0 : Fin 2) ≠ 1)] using hs₃0
  have hs₄1 : HasEvalAt v (s₄.x 1) 2 := by
    rw [show s₄.x 1 = (s₃.x 0 ^ 0 + 1) / s₃.x 1 by
      rw [TauCeti.ClusterSeed.mutate_x_same, hB₃, TauCeti.clusterExchangeBinomial_neg,
        (clusterExchangeBinomial_rankTwo_zero_left n s₃.x).2, inv_mul_eq_div]]
    simpa [show (1 + 1 : ℚ) / 1 = 2 by norm_num] using
      (((hs₃0.pow 0).add (HasEvalAt.one v)).div hs₃1 one_ne_zero)
  exact ⟨hB₄, hs₄0, hs₄1⟩

/-- Whenever `0 < n`, `rankTwoMatrix 0 n` is not of finite type. -/
theorem not_isFiniteType_rankTwo_zero_left {n : ℕ} (hn : 0 < n) :
    ¬ IsFiniteType (rankTwoMatrix 0 n) := by
  intro hfin
  let v : Fin 2 → ℚ := fun i ↦ if i = 0 then 1 else 2
  let c : ℚ := 2 / ((2 : ℚ) ^ n + 1)
  have hc_pos : 0 < c := div_pos zero_lt_two (by positivity)
  have hc_lt_one : c < 1 := by
    have h2n : (2 : ℚ) ≤ (2 : ℚ) ^ n := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hn)
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have horbit : ∀ r : ℕ,
      ((initialSeed (rankTwoMatrix 0 n)).mutateWord (altWord (4 * r))).B = rankTwoMatrix 0 n ∧
      HasEvalAt v (((initialSeed (rankTwoMatrix 0 n)).mutateWord (altWord (4 * r))).x 0)
        (c ^ r) ∧
      HasEvalAt v (((initialSeed (rankTwoMatrix 0 n)).mutateWord (altWord (4 * r))).x 1) 2 := by
    intro r
    induction r with
    | zero =>
      rw [Nat.mul_zero, altWord_zero_eq, TauCeti.ClusterSeed.mutateWord_nil]
      exact ⟨rfl, by simpa [v] using HasEvalAt.ratVar v 0,
        by simpa [v] using HasEvalAt.ratVar v 1⟩
    | succ r ih =>
      obtain ⟨hB, hx0, hx1⟩ := ih
      rw [show 4 * (r + 1) = 4 * r + 4 by ring, altWord_four_add (4 * r) ⟨2 * r, by ring⟩,
        TauCeti.ClusterSeed.mutateWord_append, pow_succ]
      exact mutateWord_zero_left_step n v (pow_ne_zero r hc_pos.ne') _ hB hx0 hx1
  have hanti : StrictAnti (fun r : ℕ ↦ c ^ r) :=
    strictAnti_nat_of_succ_lt fun r ↦ by
      rw [pow_succ]; exact mul_lt_of_lt_one_right (pow_pos hc_pos r) hc_lt_one
  let f : ℕ → TauCeti.ClusterSeed (Fin 2) (RatFun 2) :=
    fun r ↦ (initialSeed (rankTwoMatrix 0 n)).mutateWord (altWord (4 * r))
  have hfinj : Function.Injective f := by
    intro r₁ r₂ heq
    obtain ⟨_, e1, _⟩ := horbit r₁; obtain ⟨_, e2, _⟩ := horbit r₂
    rw [congrArg (fun s ↦ s.x 0) heq] at e1
    exact hanti.injective (e1.unique e2)
  exact Set.infinite_range_of_injective hfinj
    (hfin.subset (by rintro _ ⟨r, rfl⟩; exact ⟨altWord (4 * r), rfl⟩))

/-- Whenever `0 < m`, `rankTwoMatrix m 0` is not of finite type. -/
theorem not_isFiniteType_rankTwo_zero_right {m : ℕ} (hm : 0 < m) :
    ¬ IsFiniteType (rankTwoMatrix m 0) :=
  fun h ↦ not_isFiniteType_rankTwo_zero_left hm ((isFiniteType_swap_rankTwo m 0).mpr h)

end InfiniteTypeProofs

/-! ### 4. Complete Rank-Two Finite-Type Classification -/

section Classification

/-- Unconditional rank-two finite-type classification for `rankTwoMatrix m n` (`m, n : ℕ`):
finite type holds if and only if `(m = 0 ∧ n = 0) ∨ (0 < m ∧ 0 < n ∧ m * n ≤ 3)`. -/
theorem isFiniteType_rankTwo_iff (m n : ℕ) :
    IsFiniteType (rankTwoMatrix m n) ↔ (m = 0 ∧ n = 0) ∨ (0 < m ∧ 0 < n ∧ m * n ≤ 3) := by
  constructor
  · intro hft
    by_cases hm : m = 0 <;> by_cases hn : n = 0
    · exact Or.inl ⟨hm, hn⟩
    · subst hm; exact absurd hft (not_isFiniteType_rankTwo_zero_left (Nat.pos_of_ne_zero hn))
    · subst hn; exact absurd hft (not_isFiniteType_rankTwo_zero_right (Nat.pos_of_ne_zero hm))
    · refine Or.inr ⟨Nat.pos_of_ne_zero hm, Nat.pos_of_ne_zero hn, ?_⟩
      by_contra hnot
      exact not_isFiniteType_rankTwo_of_four_le_mul (Nat.pos_of_ne_zero hm)
        (Nat.pos_of_ne_zero hn) (by omega) hft
  · rintro (⟨rfl, rfl⟩ | ⟨hm, hn, hmn⟩)
    · exact isFiniteType_a1a1
    · have hm3 : m ≤ 3 := by nlinarith
      have hn3 : n ≤ 3 := by nlinarith
      interval_cases m <;> interval_cases n <;> first
        | exact isFiniteType_a2 | exact isFiniteType_b2 | exact isFiniteType_g2
        | exact isFiniteType_rankTwo_two_one | exact isFiniteType_rankTwo_three_one
        | exact absurd hmn (by decide)

/-- Complete rank-two finite-type classification under skew-symmetrizability: for `m, n : ℕ`
such that `rankTwoMatrix m n` is skew-symmetrizable, `IsFiniteType (rankTwoMatrix m n)` holds if
and only if `m * n ≤ 3`. -/
theorem isFiniteType_rankTwo_iff_of_isSkewSymmetrizer {m n : ℕ}
    (h : ∃ s : Fin 2 → ℤ, (rankTwoMatrix m n).IsSkewSymmetrizer s) :
    IsFiniteType (rankTwoMatrix m n) ↔ m * n ≤ 3 := by
  rw [isFiniteType_rankTwo_iff]
  rcases (isSkewSymmetrizer_rankTwoMatrix_iff m n).mp h with ⟨rfl, rfl⟩ | ⟨hm, hn⟩
  · simp
  · exact ⟨fun h ↦ by rcases h with ⟨rfl, _⟩ | ⟨_, _, hle⟩ <;> [omega; exact hle],
      fun hle ↦ Or.inr ⟨hm, hn, hle⟩⟩

end Classification

end Papers.arxiv_2501_09435
