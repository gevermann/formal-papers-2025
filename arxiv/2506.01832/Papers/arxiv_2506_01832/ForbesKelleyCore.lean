module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin Ho Lee, Emanuele Viola, "Pseudorandom
   bits for non-commutative programs", arXiv:2506.01832, https://arxiv.org/abs/2506.01832.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01832.FourierGrowthFK
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forbes–Kelley restriction matrices and telescoping identity

This module defines the transition matrices `singleBlockMat`, `prefixMat`, `truncPrefixMat`,
`crossingMat`, and `suffixMat` for a spill-free `(ℓ, w, 0)`-block product under a random
restriction `(d, t)`, establishes their Fourier expansions and column-stochasticity, and proves
the Forbes–Kelley telescoping identity `prefixMat_telescoping`.
-/

public section

namespace Papers.arxiv_2506_01832

open Cslib Cslib.BitString Cslib.Probability Finset Matrix
open scoped BigOperators Matrix Cslib.Probability.PMF

/-! ### Helper expectation identity for `PMF.map` -/

/-- Expectation of `g` under `D.map f` equals expectation of `g ∘ f` under `D`. -/
theorem sum_pmf_map_mul {α β : Type*} [Fintype α] [Fintype β]
    (D : PMF α) (f : α → β) (g : β → ℝ) :
    ∑ b : β, ((D.map f) b).toReal * g b = ∑ a : α, (D a).toReal * g (f a) := by
  classical
  have h1 : ∀ b : β, ((D.map f) b).toReal * g b =
      ∑ a : α, (if b = f a then (D a).toReal else 0) * g b := by
    intro b
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun a _ => by
        split_ifs <;> [exact PMF.apply_ne_top D a; exact ENNReal.zero_ne_top]),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Fourier expansion and matrix recursion for `D ⊕ (T ∧ U)` -/

/-- The indicator function `1_{· = b} : G → ℝ`. -/
@[expose] def indVec {G : Type*} [DecidableEq G] (b : G) : G → ℝ :=
  fun a => if a = b then 1 else 0

/-- Evaluation of `indVec b` at `a`. -/
theorem indVec_apply {G : Type*} [DecidableEq G] (b a : G) :
    indVec b a = if a = b then 1 else 0 := rfl

/-- `Φ(indVec b) ≤ 2 * |G|`. -/
theorem potentialPhi_indVec_le {G : Type*} [Fintype G] [DecidableEq G] (b : G) :
    potentialPhi (indVec b) ≤ 2 * (Fintype.card G : ℝ) := by
  refine (potentialPhi_le_two_card_mul_l1 (indVec b)).trans ?_
  have hsum : ∑ a : G, |indVec b a| = 1 := by
    rw [Finset.sum_eq_single b]
    · simp [indVec]
    · intro a _ ha; simp [indVec, ha]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [hsum, mul_one]

/-- Expectation of `chi S (restrictAssign d t u)` over uniform `u : BitString n`:
it equals `chi S d` if `t` is `false` everywhere on `S`, and `0` otherwise. -/
theorem avg_chi_restrictAssign {n : ℕ} (S : Finset (Fin n)) (d t : BitString n) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ u : BitString n, chi ℝ S (restrictAssign d t u) =
      if ∀ i ∈ S, t i = false then chi ℝ S d else 0 := by
  classical
  have hfactor : ∀ u : BitString n,
      chi ℝ S (restrictAssign d t u) = chi ℝ S d * chi ℝ (S.filter fun i => t i = true) u := by
    intro u
    rw [chi_eq_prod_signVal, chi_eq_prod_signVal, chi_eq_prod_signVal]
    have hsplit : ∏ i ∈ S, signVal (restrictAssign d t u i) =
        ∏ i ∈ S, (signVal (d i) * if t i = true then signVal (u i) else 1) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [restrictAssign_apply]
      cases d i <;> cases t i <;> cases u i <;> norm_num [signVal]
    rw [hsplit, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one]
  simp_rw [hfactor, ← Finset.mul_sum]
  rw [sum_chi]
  have hiff : (S.filter fun i => t i = true) = ∅ ↔ ∀ i ∈ S, t i = false := by
    rw [Finset.filter_eq_empty_iff]
    constructor
    · intro h i hi; exact Bool.eq_false_iff.mpr (h hi)
    · intro h i hi; simp [h i hi]
  by_cases h : ∀ i ∈ S, t i = false
  · simp only [hiff.mpr h, ↓reduceIte]
    rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
    have hcard : (Fintype.card (Fin n) : ℕ) = n := Fintype.card_fin n
    rw [hcard]; field_simp
  · have hne : ¬ (S.filter fun i => t i = true) = ∅ := fun he => h (hiff.mp he)
    simp only [hne, ↓reduceIte, mul_zero]
    rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]

/-- Indicator `1_{∀ i ∈ S, t i = false}` as a real number. -/
@[expose] def survInd {n : ℕ} (S : Finset (Fin n)) (t : BitString n) : ℝ :=
  if ∀ i ∈ S, t i = false then 1 else 0

/-- Evaluation of `survInd S t`. -/
theorem survInd_apply {n : ℕ} (S : Finset (Fin n)) (t : BitString n) :
    survInd S t = if ∀ i ∈ S, t i = false then 1 else 0 := rfl

/-- Product of `survInd` on two sets equals `survInd` on their union. -/
theorem survInd_union {n : ℕ} (S₁ S₂ : Finset (Fin n)) (t : BitString n) :
    survInd S₁ t * survInd S₂ t = survInd (S₁ ∪ S₂) t := by
  simp only [survInd]
  have hiff : (∀ i ∈ S₁ ∪ S₂, t i = false) ↔
      (∀ i ∈ S₁, t i = false) ∧ (∀ i ∈ S₂, t i = false) := by
    constructor
    · intro h
      exact ⟨fun i hi => h i (Finset.mem_union_left _ hi),
        fun i hi => h i (Finset.mem_union_right _ hi)⟩
    · rintro ⟨h1, h2⟩ i hi
      rcases Finset.mem_union.mp hi with hi1 | hi2
      · exact h1 i hi1
      · exact h2 i hi2
  by_cases h1 : ∀ i ∈ S₁, t i = false <;> by_cases h2 : ∀ i ∈ S₂, t i = false
  · have hu : ∀ i ∈ S₁ ∪ S₂, t i = false := hiff.mpr ⟨h1, h2⟩
    rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
      ite_eq_left_iff.mpr (fun hn => absurd h2 hn),
      ite_eq_left_iff.mpr (fun hn => absurd hu hn), mul_one]
  · have hu : ¬ ∀ i ∈ S₁ ∪ S₂, t i = false := fun h => h2 (hiff.mp h).2
    simp only [h2, hu, ↓reduceIte, mul_zero]
  · have hu : ¬ ∀ i ∈ S₁ ∪ S₂, t i = false := fun h => h1 (hiff.mp h).1
    simp only [h1, hu, ↓reduceIte, zero_mul]
  · have hu : ¬ ∀ i ∈ S₁ ∪ S₂, t i = false := fun h => h1 (hiff.mp h).1
    simp only [h1, hu, ↓reduceIte, zero_mul]

/-- Single-block transition matrix under random restriction `(d, t)`. -/
@[expose] noncomputable def singleBlockMat {n ℓ w : ℕ} {G : Type*} [Group G] [DecidableEq G]
    (B : BlockProduct n ℓ w 0 G) (idx : Fin ℓ) (d t : BitString n) : Matrix G G ℝ :=
  fun a b =>
    ((2 : ℝ) ^ (B.blocks idx).card)⁻¹ *
      ∑ u : B.blocks idx → Bool,
        if a * B.blockFn idx (fun r => xor (d r.1) (t r.1 && u r)) = b then 1 else 0

/-- Prefix transition matrix on the first `j` blocks under random restriction `(d, t)`. -/
@[expose] noncomputable def prefixMat {n ℓ w : ℕ} {G : Type*} [Group G] [DecidableEq G]
    (B : BlockProduct n ℓ w 0 G) (j : ℕ) (hj : j ≤ ℓ) (d t : BitString n) : Matrix G G ℝ :=
  fun a b =>
    ((2 : ℝ) ^ n)⁻¹ *
      ∑ u : BitString n,
        if a * ((List.finRange j).map fun i =>
            B.blockFn ⟨i.1, lt_of_lt_of_le i.2 hj⟩
              ((B.blocks ⟨i.1, lt_of_lt_of_le i.2 hj⟩).restrict (restrictAssign d t u))).prod = b
        then 1 else 0

/-- Entry formula for `prefixMat`. -/
theorem prefixMat_apply {n ℓ w : ℕ} {G : Type*} [Group G] [DecidableEq G]
    (B : BlockProduct n ℓ w 0 G) (j : ℕ) (hj : j ≤ ℓ) (d t : BitString n) (a b : G) :
    prefixMat B j hj d t a b =
      ((2 : ℝ) ^ n)⁻¹ *
        ∑ u : BitString n,
          if a * ((List.finRange j).map fun i =>
              B.blockFn ⟨i.1, lt_of_lt_of_le i.2 hj⟩
                ((B.blocks ⟨i.1, lt_of_lt_of_le i.2 hj⟩).restrict (restrictAssign d t u))).prod = b
          then 1 else 0 := rfl

/-- Suffix transition matrix on blocks `j + 1, …, ℓ - 1` under `(d, t)`. -/
@[expose] noncomputable def suffixMat {n ℓ w : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (B : BlockProduct n ℓ w 0 G) (j : ℕ) (d t : BitString n) : Matrix G G ℝ :=
  ((List.finRange ℓ).drop (j + 1)).map (fun i => singleBlockMat B i d t) |>.prod

/-- Fourier expansion of `prefixMat`:
`prefixMat B j hj d t a b = ∑ S, prefixBlockFourier B j hj S (indVec b) a * chi S d * survInd S t`.
-/
theorem prefixMat_eq_fourier {n ℓ w : ℕ} {G : Type*} [Group G] [DecidableEq G]
    (B : BlockProduct n ℓ w 0 G) (j : ℕ) (hj : j ≤ ℓ) (d t : BitString n) (a b : G) :
    prefixMat B j hj d t a b =
      ∑ S : Finset (Fin n),
        prefixBlockFourier B j hj S (indVec b) a * chi ℝ S d * survInd S t := by
  let f : BitString n → ℝ := fun x =>
    indVec b (a * ((List.finRange j).map fun i =>
      B.blockFn ⟨i.1, lt_of_lt_of_le i.2 hj⟩
        ((B.blocks ⟨i.1, lt_of_lt_of_le i.2 hj⟩).restrict x)).prod)
  have hinv : ∀ y : BitString n,
      f y = ∑ S : Finset (Fin n), prefixBlockFourier B j hj S (indVec b) a * chi ℝ S y := by
    intro y
    simp only [prefixBlockFourier_apply]
    calc f y
        = ((2 : ℝ) ^ n)⁻¹ *
            ∑ x : BitString n, f x * (if x = y then (2 : ℝ) ^ n else 0) := by
          rw [Finset.sum_eq_single y]
          · simp; field_simp
          · intro x _ hxy; simp [hxy]
          · intro hy; exact absurd (Finset.mem_univ y) hy
      _ = ((2 : ℝ) ^ n)⁻¹ *
            ∑ x : BitString n, f x * (∑ S : Finset (Fin n), chi ℝ S x * chi ℝ S y) := by
          congr 1
          refine Finset.sum_congr rfl fun x _ => congrArg _ ?_
          rw [sum_chi_mul_chi]
          simp [Fintype.card_fin]
      _ = ∑ S : Finset (Fin n),
            (((2 : ℝ) ^ n)⁻¹ * ∑ x : BitString n, f x * chi ℝ S x) * chi ℝ S y := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by ring
  calc prefixMat B j hj d t a b
      = ((2 : ℝ) ^ n)⁻¹ * ∑ u : BitString n, f (restrictAssign d t u) := rfl
    _ = ((2 : ℝ) ^ n)⁻¹ * ∑ u : BitString n,
          ∑ S : Finset (Fin n),
            prefixBlockFourier B j hj S (indVec b) a * chi ℝ S (restrictAssign d t u) := by
        congr 1; exact Finset.sum_congr rfl fun u _ => hinv (restrictAssign d t u)
    _ = ∑ S : Finset (Fin n),
          prefixBlockFourier B j hj S (indVec b) a *
            (((2 : ℝ) ^ n)⁻¹ * ∑ u : BitString n, chi ℝ S (restrictAssign d t u)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← Finset.mul_sum]; ring
    _ = ∑ S : Finset (Fin n),
          prefixBlockFourier B j hj S (indVec b) a * chi ℝ S d * survInd S t := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [avg_chi_restrictAssign]
        simp only [survInd]
        split_ifs <;> ring

/-- Exact Fourier expansion of `singleBlockMat`. -/
theorem singleBlockMat_eq_fourier {n ℓ w : ℕ} {G : Type*} [Group G] [DecidableEq G]
    (B : BlockProduct n ℓ w 0 G) (idx : Fin ℓ) (d t : BitString n) (a b : G) :
    singleBlockMat B idx d t a b =
      ∑ T : Finset (B.blocks idx),
        blockFourier (B.blockFn idx) T (indVec b) a *
          chi ℝ T ((B.blocks idx).restrict d) *
          (if ∀ r ∈ T, t r.1 = false then 1 else 0) := by
  classical
  let I := B.blocks idx
  let f : (I → Bool) → ℝ := fun u => indVec b (a * B.blockFn idx u)
  let dI : I → Bool := I.restrict d
  let tI : I → Bool := I.restrict t
  have hinv : ∀ y : I → Bool,
      f y = ∑ T : Finset I, blockFourier (B.blockFn idx) T (indVec b) a * chi ℝ T y := by
    intro y
    simp only [blockFourier_apply]
    calc f y
        = ((2 : ℝ) ^ I.card)⁻¹ *
            ∑ u : I → Bool, f u * (if u = y then (2 : ℝ) ^ I.card else 0) := by
          rw [Finset.sum_eq_single y]
          · simp; field_simp
          · intro u _ huy; simp [huy]
          · intro hy; exact absurd (Finset.mem_univ y) hy
      _ = ((2 : ℝ) ^ I.card)⁻¹ *
            ∑ u : I → Bool, f u * (∑ T : Finset I, chi ℝ T u * chi ℝ T y) := by
          congr 1
          refine Finset.sum_congr rfl fun u _ => congrArg _ ?_
          rw [sum_chi_mul_chi]; simp [Fintype.card_coe]
      _ = ∑ T : Finset I,
            (((2 : ℝ) ^ I.card)⁻¹ * ∑ u : I → Bool, f u * chi ℝ T u) * chi ℝ T y := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => by ring
  have havgT : ∀ T : Finset I,
      ((2 : ℝ) ^ I.card)⁻¹ * ∑ u : I → Bool, chi ℝ T (fun r => xor (dI r) (tI r && u r)) =
        if ∀ r ∈ T, t r.1 = false then chi ℝ T dI else 0 := by
    intro T
    have hfac : ∀ u : I → Bool,
        chi ℝ T (fun r => xor (dI r) (tI r && u r)) =
          chi ℝ T dI * chi ℝ (T.filter fun r => tI r = true) u := by
      intro u
      rw [chi_eq_prod_signVal, chi_eq_prod_signVal, chi_eq_prod_signVal]
      have hs : ∏ r ∈ T, signVal (xor (dI r) (tI r && u r)) =
          ∏ r ∈ T, (signVal (dI r) * if tI r = true then signVal (u r) else 1) := by
        refine Finset.prod_congr rfl fun r _ => ?_
        cases dI r <;> cases tI r <;> cases u r <;> norm_num [signVal]
      rw [hs, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one]
    simp_rw [hfac, ← Finset.mul_sum]
    rw [sum_chi]
    have hiff : (T.filter fun r => tI r = true) = ∅ ↔ ∀ r ∈ T, t r.1 = false := by
      rw [Finset.filter_eq_empty_iff]
      constructor
      · intro h r hr; exact Bool.eq_false_iff.mpr (h hr)
      · intro h r hr; simp [tI, h r hr]
    by_cases h : ∀ r ∈ T, t r.1 = false
    · simp only [hiff.mpr h, ↓reduceIte, Fintype.card_coe]
      rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
      field_simp
    · have hne : ¬ (T.filter fun r => tI r = true) = ∅ := fun he => h (hiff.mp he)
      simp only [hne, ↓reduceIte, mul_zero]
      rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]
  calc singleBlockMat B idx d t a b
      = ((2 : ℝ) ^ I.card)⁻¹ * ∑ u : I → Bool, f (fun r => xor (dI r) (tI r && u r)) := rfl
    _ = ((2 : ℝ) ^ I.card)⁻¹ * ∑ u : I → Bool,
          ∑ T : Finset I, blockFourier (B.blockFn idx) T (indVec b) a *
            chi ℝ T (fun r => xor (dI r) (tI r && u r)) := by
        congr 1; exact Finset.sum_congr rfl fun u _ => hinv _
    _ = ∑ T : Finset I,
          blockFourier (B.blockFn idx) T (indVec b) a *
            (((2 : ℝ) ^ I.card)⁻¹ *
              ∑ u : I → Bool, chi ℝ T (fun r => xor (dI r) (tI r && u r))) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [← Finset.mul_sum]; ring
    _ = _ := by
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [havgT T]; split_ifs <;> ring

/-- Multiplicative recursion for `prefixMat`:
`prefixMat B (j + 1) hj d t = prefixMat B j hj.le d t * singleBlockMat B ⟨j, hj⟩ d t`. -/
theorem prefixMat_succ {n ℓ w : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (B : BlockProduct n ℓ w 0 G) (j : ℕ) (hj : j < ℓ) (d t : BitString n) :
    prefixMat B (j + 1) hj d t = prefixMat B j hj.le d t * singleBlockMat B ⟨j, hj⟩ d t := by
  classical
  ext a b
  rw [Matrix.mul_apply, prefixMat_eq_fourier]
  have hlin : ∀ (S' : Finset (Fin n)) (v : G → ℝ),
      prefixBlockFourier B j hj.le S' v a =
        ∑ c : G, prefixBlockFourier B j hj.le S' (indVec c) a * v c := by
    intro S' v
    have hv : v = fun g => ∑ c : G, indVec c g * v c := by
      funext g
      rw [Finset.sum_eq_single g]
      · simp [indVec]
      · intro c _ hc; simp [indVec, hc.symm]
      · intro hg; exact absurd (Finset.mem_univ g) hg
    simp only [prefixBlockFourier_apply]
    conv_lhs =>
      arg 2; arg 2; ext x
      rw [hv]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => by ring
  let Ij := B.blocks ⟨j, hj⟩
  have hrhs :
      ∑ c : G, prefixMat B j hj.le d t a c * singleBlockMat B ⟨j, hj⟩ d t c b =
        ∑ S' : Finset (Fin n), ∑ T : Finset Ij,
          (∑ c : G, prefixBlockFourier B j hj.le S' (indVec c) a *
            blockFourier (B.blockFn ⟨j, hj⟩) T (indVec b) c) *
            chi ℝ S' d * survInd S' t *
            chi ℝ T (Ij.restrict d) * (if ∀ r ∈ T, t r.1 = false then 1 else 0) := by
    simp_rw [prefixMat_eq_fourier, singleBlockMat_eq_fourier, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [hrhs]
  have hvanish : ∀ S' : Finset (Fin n), ¬ Disjoint S' Ij →
      ∀ c : G, prefixBlockFourier B j hj.le S' (indVec c) a = 0 := by
    intro S' hnd c
    have hnot : ¬ S' ⊆ (Finset.univ : Finset (Fin j)).biUnion fun i =>
        B.blocks ⟨i.1, lt_trans i.2 hj⟩ := by
      intro hsub
      apply hnd
      rw [Finset.disjoint_left]
      intro idx hidxS' hidxIj
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hsub hidxS')
      have hdisj := B.pairwise_disjoint (show (⟨i.1, lt_trans i.2 hj⟩ : Fin ℓ) ≠ ⟨j, hj⟩ from
        fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      exact Finset.disjoint_left.mp hdisj hi hidxIj
    rw [prefixBlockFourier_eq_zero_of_not_subset B j hj.le S' hnot]; rfl
  let splitEquiv : Finset (Fin n) ≃ {S' : Finset (Fin n) // Disjoint S' Ij} × Finset Ij :=
    { toFun := fun S =>
        (⟨S \ Ij, disjoint_sdiff_self_left⟩, Finset.univ.filter fun u : Ij => u.1 ∈ S)
      invFun := fun p => p.1.1 ∪ p.2.map (Function.Embedding.subtype (· ∈ Ij))
      left_inv := fun S => by
        ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_map,
          Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coe_subtype]
        by_cases hi : i ∈ Ij
        · constructor
          · rintro (⟨_, hnot⟩ | ⟨⟨_, _⟩, hmem, rfl⟩)
            · exact absurd hi hnot
            · exact hmem
          · intro hS; right; exact ⟨⟨i, hi⟩, hS, rfl⟩
        · constructor
          · rintro (⟨hS, _⟩ | ⟨⟨_, hmem⟩, _, rfl⟩)
            · exact hS
            · exact absurd hmem hi
          · intro hS; left; exact ⟨hS, hi⟩
      right_inv := fun ⟨⟨S', hdisj⟩, T⟩ => by
        ext i
        · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_map,
            Function.Embedding.coe_subtype]
          constructor
          · rintro ⟨hS' | ⟨u, _, rfl⟩, hnot⟩
            · exact hS'
            · exact absurd u.2 hnot
          · intro hS'
            exact ⟨Or.inl hS', Finset.disjoint_left.mp hdisj hS'⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coe_subtype]
          constructor
          · rintro (hS' | ⟨u, huT, heq⟩)
            · exact absurd i.2 (Finset.disjoint_left.mp hdisj hS')
            · exact (Subtype.ext heq) ▸ huT
          · intro hiT; right; exact ⟨i, hiT, rfl⟩ }
  have hrhs_disj :
      (∑ S' : Finset (Fin n), ∑ T : Finset Ij,
        (∑ c : G, prefixBlockFourier B j hj.le S' (indVec c) a *
          blockFourier (B.blockFn ⟨j, hj⟩) T (indVec b) c) *
          chi ℝ S' d * survInd S' t *
          chi ℝ T (Ij.restrict d) * (if ∀ r ∈ T, t r.1 = false then 1 else 0)) =
      ∑ p : {S' : Finset (Fin n) // Disjoint S' Ij} × Finset Ij,
        (∑ c : G, prefixBlockFourier B j hj.le p.1.1 (indVec c) a *
          blockFourier (B.blockFn ⟨j, hj⟩) p.2 (indVec b) c) *
          chi ℝ p.1.1 d * survInd p.1.1 t *
          chi ℝ p.2 (Ij.restrict d) * (if ∀ r ∈ p.2, t r.1 = false then 1 else 0) := by
    rw [Fintype.sum_prod_type]
    have hsub :
        (∑ x : {S' : Finset (Fin n) // Disjoint S' Ij}, ∑ y : Finset Ij,
          (∑ c : G, prefixBlockFourier B j hj.le x.1 (indVec c) a *
            blockFourier (B.blockFn ⟨j, hj⟩) y (indVec b) c) *
            chi ℝ x.1 d * survInd x.1 t *
            chi ℝ y (Ij.restrict d) * (if ∀ r ∈ y, t r.1 = false then 1 else 0)) =
        ∑ S' ∈ (Finset.univ.filter fun S' : Finset (Fin n) => Disjoint S' Ij), ∑ y : Finset Ij,
          (∑ c : G, prefixBlockFourier B j hj.le S' (indVec c) a *
            blockFourier (B.blockFn ⟨j, hj⟩) y (indVec b) c) *
            chi ℝ S' d * survInd S' t *
            chi ℝ y (Ij.restrict d) * (if ∀ r ∈ y, t r.1 = false then 1 else 0) :=
      (Finset.sum_subtype (Finset.univ.filter fun S' : Finset (Fin n) => Disjoint S' Ij)
        (fun _ => by simp)
        (fun S' => ∑ y : Finset Ij,
          (∑ c : G, prefixBlockFourier B j hj.le S' (indVec c) a *
            blockFourier (B.blockFn ⟨j, hj⟩) y (indVec b) c) *
            chi ℝ S' d * survInd S' t *
            chi ℝ y (Ij.restrict d) * (if ∀ r ∈ y, t r.1 = false then 1 else 0))).symm
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S' _ => ?_
    split_ifs with h
    · rfl
    · refine Finset.sum_eq_zero fun T _ => ?_
      have h0 : ∑ c : G, prefixBlockFourier B j hj.le S' (indVec c) a *
          blockFourier (B.blockFn ⟨j, hj⟩) T (indVec b) c = 0 :=
        Finset.sum_eq_zero fun c _ => by rw [hvanish S' h c, zero_mul]
      rw [h0]; simp
  rw [hrhs_disj, ← Equiv.sum_comp splitEquiv]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hsucc := congrFun (prefixBlockFourier_succ B j hj S (indVec b)) a
  rw [hsucc, hlin (S \ Ij)
    (blockFourier (B.blockFn ⟨j, hj⟩) (Finset.univ.filter fun u : Ij => u.1 ∈ S) (indVec b))]
  let S' := S \ Ij
  let T : Finset Ij := Finset.univ.filter fun u : Ij => u.1 ∈ S
  have hS_eq : S = S' ∪ T.map (Function.Embedding.subtype (· ∈ Ij)) :=
    (splitEquiv.left_inv S).symm
  have hdisjST : Disjoint S' (T.map (Function.Embedding.subtype (· ∈ Ij))) := by
    rw [Finset.disjoint_left]
    intro i hiS' hiT
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hiT
    exact (Finset.mem_sdiff.mp hiS').2 u.2
  have hchi_eq : chi ℝ S d = chi ℝ S' d * chi ℝ T (Ij.restrict d) := by
    conv_lhs => rw [hS_eq]
    rw [chi_eq_prod_signVal, Finset.prod_union hdisjST, Finset.prod_map,
      chi_eq_prod_signVal, chi_eq_prod_signVal]
    rfl
  have hsurv_eq : survInd S t = survInd S' t * (if ∀ r ∈ T, t r.1 = false then 1 else 0) := by
    conv_lhs => rw [hS_eq]
    rw [← survInd_union]
    congr 1
    simp only [survInd, Finset.mem_map, Function.Embedding.coe_subtype]
    congr 1
    rw [eq_iff_iff]
    constructor
    · intro h r hr; exact h r.1 ⟨r, hr, rfl⟩
    · intro h i ⟨r, hr, hri⟩; rw [← hri]; exact h r hr
  simp only [splitEquiv, Equiv.coe_fn_mk]
  rw [hchi_eq, hsurv_eq]
  ring

/-- `singleBlockMat` has nonnegative entries. -/
theorem singleBlockMat_nonneg {n ℓ w : ℕ} {G : Type*} [Group G] [DecidableEq G]
    (B : BlockProduct n ℓ w 0 G) (idx : Fin ℓ) (d t : BitString n) (a b : G) :
    0 ≤ singleBlockMat B idx d t a b := by
  unfold singleBlockMat
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => by split_ifs <;> norm_num)

/-- Every column sum of `singleBlockMat` is `1`. -/
theorem singleBlockMat_col_sum {n ℓ w : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (B : BlockProduct n ℓ w 0 G) (idx : Fin ℓ) (d t : BitString n) (b : G) :
    ∑ a : G, singleBlockMat B idx d t a b = 1 := by
  simp only [singleBlockMat, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ u : B.blocks idx → Bool,
      ∑ a : G, (if a * B.blockFn idx (fun r => xor (d r.1) (t r.1 && u r)) = b then (1 : ℝ) else 0)
        = 1 := by
    intro u
    let g := B.blockFn idx (fun r => xor (d r.1) (t r.1 && u r))
    rw [Finset.sum_eq_single (b * g⁻¹)]
    · simp [g]
    · intro a _ ha
      have hne : a * g ≠ b := fun h => ha (by rw [← h]; group)
      simp [g, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ (by positivity)]

/-- Any product of nonnegative column-stochastic matrices is nonnegative and column-stochastic. -/
theorem list_prod_col_stochastic {G : Type*} [Fintype G] [DecidableEq G]
    (L : List (Matrix G G ℝ))
    (hnn : ∀ M ∈ L, ∀ a b, 0 ≤ M a b)
    (hcol : ∀ M ∈ L, ∀ b, ∑ a : G, M a b = 1) :
    (∀ a b, 0 ≤ L.prod a b) ∧ (∀ b, ∑ a : G, L.prod a b = 1) := by
  induction L with
  | nil =>
    refine ⟨fun a b => by simp [Matrix.one_apply]; split_ifs <;> norm_num, fun b => ?_⟩
    simp [Matrix.one_apply]
  | cons M tail ih =>
    obtain ⟨hnn_t, hcol_t⟩ := ih (fun N hN => hnn N (List.mem_cons_of_mem _ hN))
      (fun N hN => hcol N (List.mem_cons_of_mem _ hN))
    have hnn_M := hnn M List.mem_cons_self
    have hcol_M := hcol M List.mem_cons_self
    refine ⟨fun a b => ?_, fun b => ?_⟩
    · rw [List.prod_cons, Matrix.mul_apply]
      exact Finset.sum_nonneg fun c _ => mul_nonneg (hnn_M a c) (hnn_t c b)
    · rw [List.prod_cons]
      simp_rw [Matrix.mul_apply]
      rw [Finset.sum_comm]
      have hterm : ∀ c : G, ∑ a : G, M a c * tail.prod c b = tail.prod c b := fun c => by
        rw [← Finset.sum_mul, hcol_M c, one_mul]
      simp_rw [hterm]
      exact hcol_t b

/-- For any column-stochastic matrix `M` with nonnegative entries, `∑_a (M a b)^2 ≤ 1`. -/
theorem sum_sq_col_le_one {G : Type*} [Fintype G] (M : Matrix G G ℝ)
    (hnn : ∀ a b, 0 ≤ M a b) (hcol : ∀ b, ∑ a : G, M a b = 1) (b : G) :
    ∑ a : G, (M a b) ^ 2 ≤ 1 := by
  have hle1 : ∀ a : G, M a b ≤ 1 := fun a => by
    calc M a b ≤ ∑ c : G, M c b := Finset.single_le_sum (fun c _ => hnn c b) (Finset.mem_univ a)
      _ = 1 := hcol b
  calc ∑ a : G, (M a b) ^ 2
      ≤ ∑ a : G, M a b := Finset.sum_le_sum fun a _ => by nlinarith [hnn a b, hle1 a]
    _ = 1 := hcol b

/-- Truncated prefix matrix `P_j^{≤ k}(d, t)`. -/
@[expose] noncomputable def truncPrefixMat {n ℓ w : ℕ} {G : Type*} [Group G] [DecidableEq G]
    (B : BlockProduct n ℓ w 0 G) (j : ℕ) (hj : j ≤ ℓ) (k : ℕ) (d t : BitString n) : Matrix G G ℝ :=
  fun a b =>
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ k),
      prefixBlockFourier B j hj S (indVec b) a * chi ℝ S d * survInd S t

/-- Crossing matrix `Q_j(d, t)` summing over sets `S` with `#(S \ I_j) ≤ k < #S`. -/
@[expose] noncomputable def crossingMat {n ℓ w : ℕ} {G : Type*} [Group G] [DecidableEq G]
    (B : BlockProduct n ℓ w 0 G) (j : ℕ) (hj : j < ℓ) (k : ℕ) (d t : BitString n) : Matrix G G ℝ :=
  fun a b =>
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter
        (fun S => (S \ B.blocks ⟨j, hj⟩).card ≤ k ∧ k < S.card),
      prefixBlockFourier B (j + 1) hj S (indVec b) a * chi ℝ S d * survInd S t

/-- Entry formula for `truncPrefixMat`. -/
theorem truncPrefixMat_apply {n ℓ w : ℕ} {G : Type*} [Group G] [DecidableEq G]
    (B : BlockProduct n ℓ w 0 G) (j : ℕ) (hj : j ≤ ℓ) (k : ℕ) (d t : BitString n) (a b : G) :
    truncPrefixMat B j hj k d t a b =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ k),
        prefixBlockFourier B j hj S (indVec b) a * chi ℝ S d * survInd S t := rfl

/-- Entry formula for `crossingMat`. -/
theorem crossingMat_apply {n ℓ w : ℕ} {G : Type*} [Group G] [DecidableEq G]
    (B : BlockProduct n ℓ w 0 G) (j : ℕ) (hj : j < ℓ) (k : ℕ) (d t : BitString n) (a b : G) :
    crossingMat B j hj k d t a b =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter
          (fun S => (S \ B.blocks ⟨j, hj⟩).card ≤ k ∧ k < S.card),
        prefixBlockFourier B (j + 1) hj S (indVec b) a * chi ℝ S d * survInd S t := rfl

/-- Single-step truncation identity:
`truncPrefixMat B j hj.le k d t * singleBlockMat B ⟨j, hj⟩ d t =
  truncPrefixMat B (j + 1) hj k d t + crossingMat B j hj k d t`. -/
theorem truncPrefixMat_mul_singleBlockMat {n ℓ w : ℕ} {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (B : BlockProduct n ℓ w 0 G) (j : ℕ) (hj : j < ℓ) (k : ℕ)
    (d t : BitString n) :
    truncPrefixMat B j hj.le k d t * singleBlockMat B ⟨j, hj⟩ d t =
      truncPrefixMat B (j + 1) hj k d t + crossingMat B j hj k d t := by
  classical
  ext a b
  rw [Matrix.mul_apply, Matrix.add_apply]
  let Ij := B.blocks ⟨j, hj⟩
  have hrhs_union :
      truncPrefixMat B (j + 1) hj k d t a b + crossingMat B j hj k d t a b =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => (S \ Ij).card ≤ k),
          prefixBlockFourier B (j + 1) hj S (indVec b) a * chi ℝ S d * survInd S t := by
    simp only [truncPrefixMat, crossingMat]
    rw [← Finset.sum_union]
    · congr 1
      ext S
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have hle : (S \ Ij).card ≤ S.card := Finset.card_le_card Finset.sdiff_subset
      dsimp only [Ij] at hle ⊢
      omega
    · rw [Finset.disjoint_left]
      intro S h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2.2
      omega
  rw [hrhs_union]
  have hlin : ∀ (S' : Finset (Fin n)) (v : G → ℝ),
      prefixBlockFourier B j hj.le S' v a =
        ∑ c : G, prefixBlockFourier B j hj.le S' (indVec c) a * v c := by
    intro S' v
    have hv : v = fun g => ∑ c : G, indVec c g * v c := by
      funext g
      rw [Finset.sum_eq_single g]
      · simp [indVec]
      · intro c _ hc; simp [indVec, hc.symm]
      · intro hg; exact absurd (Finset.mem_univ g) hg
    simp only [prefixBlockFourier_apply]
    conv_lhs =>
      arg 2; arg 2; ext x
      rw [hv]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hvanish : ∀ S' : Finset (Fin n), ¬ Disjoint S' Ij →
      ∀ c : G, prefixBlockFourier B j hj.le S' (indVec c) a = 0 := by
    intro S' hnd c
    have hnot : ¬ S' ⊆ (Finset.univ : Finset (Fin j)).biUnion fun i =>
        B.blocks ⟨i.1, lt_trans i.2 hj⟩ := by
      intro hsub
      apply hnd
      rw [Finset.disjoint_left]
      intro idx hidxS' hidxIj
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hsub hidxS')
      have hdisj := B.pairwise_disjoint (show (⟨i.1, lt_trans i.2 hj⟩ : Fin ℓ) ≠ ⟨j, hj⟩ from
        fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      exact Finset.disjoint_left.mp hdisj hi hidxIj
    rw [prefixBlockFourier_eq_zero_of_not_subset B j hj.le S' hnot]; rfl
  have hlhs :
      ∑ c : G, truncPrefixMat B j hj.le k d t a c * singleBlockMat B ⟨j, hj⟩ d t c b =
        ∑ S' ∈ (Finset.univ : Finset (Finset (Fin n))).filter
            (fun S' => S'.card ≤ k ∧ Disjoint S' Ij),
          ∑ T : Finset Ij,
            (∑ c : G, prefixBlockFourier B j hj.le S' (indVec c) a *
              blockFourier (B.blockFn ⟨j, hj⟩) T (indVec b) c) *
              chi ℝ S' d * survInd S' t *
              chi ℝ T (Ij.restrict d) * (if ∀ r ∈ T, t r.1 = false then 1 else 0) := by
    conv_lhs =>
      simp only [truncPrefixMat, singleBlockMat_eq_fourier, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext T; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    have hfilt_eq :
        (Finset.univ : Finset (Finset (Fin n))).filter (fun S' => S'.card ≤ k ∧ Disjoint S' Ij) =
          ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ k)).filter
            (fun S' => Disjoint S' Ij) := by
      ext S'; simp
    conv_rhs => rw [hfilt_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S' _ => ?_
    split_ifs with h
    · refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => by ring
    · refine Finset.sum_eq_zero fun T _ => ?_
      have h0 : ∑ c : G, prefixBlockFourier B j hj.le S' (indVec c) a *
          blockFourier (B.blockFn ⟨j, hj⟩) T (indVec b) c = 0 :=
        Finset.sum_eq_zero fun c _ => by rw [hvanish S' h c, zero_mul]
      calc ∑ c : G,
            prefixBlockFourier B j hj.le S' (indVec c) a * chi ℝ S' d * survInd S' t *
              (blockFourier (B.blockFn ⟨j, hj⟩) T (indVec b) c * chi ℝ T (Ij.restrict d) *
                if ∀ r ∈ T, t r.1 = false then 1 else 0)
          = (∑ c : G, prefixBlockFourier B j hj.le S' (indVec c) a *
              blockFourier (B.blockFn ⟨j, hj⟩) T (indVec b) c) *
              chi ℝ S' d * survInd S' t * chi ℝ T (Ij.restrict d) *
              (if ∀ r ∈ T, t r.1 = false then 1 else 0) := by
            rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => by ring
        _ = 0 := by rw [h0]; simp
  rw [hlhs, ← Finset.sum_product']
  refine Finset.sum_bij (fun p _ => p.1 ∪ p.2.map (Function.Embedding.subtype (· ∈ Ij)))
    ?_ ?_ ?_ ?_
  · rintro ⟨S', T⟩ hp
    rw [Finset.mem_product] at hp
    obtain ⟨hS'k, hdisj⟩ := (Finset.mem_filter.mp hp.1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hsdiff : (S' ∪ T.map (Function.Embedding.subtype (· ∈ Ij))) \ Ij = S' := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨h1 | ⟨u, _, rfl⟩, hnot⟩
        · exact h1
        · exact absurd u.2 hnot
      · intro hiS'; exact ⟨Or.inl hiS', Finset.disjoint_left.mp hdisj hiS'⟩
    rw [hsdiff]; exact hS'k
  · rintro ⟨S₁, T₁⟩ h1 ⟨S₂, T₂⟩ h2 heq
    have hd1 : Disjoint S₁ Ij := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2.2
    have hd2 : Disjoint S₂ Ij := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2.2
    ext i
    · have hs : ∀ S' (T : Finset Ij), Disjoint S' Ij →
          (S' ∪ T.map (Function.Embedding.subtype (· ∈ Ij))) \ Ij = S' := by
        intro S' T hd; ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coe_subtype]
        constructor
        · rintro ⟨h | ⟨u, _, rfl⟩, hn⟩
          · exact h
          · exact absurd u.2 hn
        · intro hx; exact ⟨Or.inl hx, Finset.disjoint_left.mp hd hx⟩
      have hS := congrArg (· \ Ij) heq
      rw [hs S₁ T₁ hd1, hs S₂ T₂ hd2] at hS
      rw [hS]
    · have hi : i.1 ∈ S₁ ∪ T₁.map (Function.Embedding.subtype (· ∈ Ij)) ↔
          i.1 ∈ S₂ ∪ T₂.map (Function.Embedding.subtype (· ∈ Ij)) := by rw [heq]
      simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype] at hi
      have h1' : i.1 ∉ S₁ := Finset.disjoint_right.mp hd1 i.2
      have h2' : i.1 ∉ S₂ := Finset.disjoint_right.mp hd2 i.2
      constructor
      · intro hi1
        rcases hi.mp (Or.inr ⟨i, hi1, rfl⟩) with hS2 | ⟨u, hu2, hueq⟩
        · exact absurd hS2 h2'
        · exact (Subtype.ext hueq) ▸ hu2
      · intro hi2
        rcases hi.mpr (Or.inr ⟨i, hi2, rfl⟩) with hS1 | ⟨u, hu1, hueq⟩
        · exact absurd hS1 h1'
        · exact (Subtype.ext hueq) ▸ hu1
  · intro S hS
    have hSk : (S \ Ij).card ≤ k := (Finset.mem_filter.mp hS).2
    refine ⟨(S \ Ij, Finset.univ.filter fun u : Ij => u.1 ∈ S),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSk,
        disjoint_sdiff_self_left⟩, Finset.mem_univ _⟩, ?_⟩
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and, Function.Embedding.coe_subtype]
    by_cases hi : i ∈ Ij
    · constructor
      · rintro (⟨_, hn⟩ | ⟨u, hu, rfl⟩)
        · exact absurd hi hn
        · exact hu
      · intro hiS; right; exact ⟨⟨i, hi⟩, hiS, rfl⟩
    · constructor
      · rintro (⟨h, _⟩ | ⟨u, _, rfl⟩)
        · exact h
        · exact absurd u.2 hi
      · intro hiS; left; exact ⟨hiS, hi⟩
  · rintro ⟨S', T⟩ hp
    have hdisj : Disjoint S' Ij := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2.2
    let S := S' ∪ T.map (Function.Embedding.subtype (· ∈ Ij))
    have hdisjST : Disjoint S' (T.map (Function.Embedding.subtype (· ∈ Ij))) := by
      rw [Finset.disjoint_left]
      intro i hiS' hiT
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hiT
      exact Finset.disjoint_left.mp hdisj hiS' u.2
    have hsdiff : S \ Ij = S' := by
      ext i
      simp only [S, Finset.mem_sdiff, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨h | ⟨u, _, rfl⟩, hn⟩
        · exact h
        · exact absurd u.2 hn
      · intro hi; exact ⟨Or.inl hi, Finset.disjoint_left.mp hdisj hi⟩
    have hfilt : (Finset.univ.filter fun u : Ij => u.1 ∈ S) = T := by
      ext u
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coe_subtype]
      constructor
      · rintro (h | ⟨v, hv, heq⟩)
        · exact absurd u.2 (Finset.disjoint_left.mp hdisj h)
        · exact (Subtype.ext heq) ▸ hv
      · intro hu; right; exact ⟨u, hu, rfl⟩
    have hsucc := congrFun (prefixBlockFourier_succ B j hj S (indVec b)) a
    rw [hsdiff, hfilt, hlin S' (blockFourier (B.blockFn ⟨j, hj⟩) T (indVec b))] at hsucc
    rw [hsucc]
    have hchi_eq : chi ℝ S d = chi ℝ S' d * chi ℝ T (Ij.restrict d) := by
      rw [chi_eq_prod_signVal, Finset.prod_union hdisjST, Finset.prod_map,
        chi_eq_prod_signVal, chi_eq_prod_signVal]
      rfl
    have hsurv_eq : survInd S t = survInd S' t * (if ∀ r ∈ T, t r.1 = false then 1 else 0) := by
      rw [← survInd_union]
      congr 1
      simp only [survInd, Finset.mem_map, Function.Embedding.coe_subtype]
      congr 1; rw [eq_iff_iff]
      constructor
      · intro h r hr; exact h r.1 ⟨r, hr, rfl⟩
      · intro h i ⟨r, hr, hri⟩; rw [← hri]; exact h r hr
    rw [hchi_eq, hsurv_eq]
    ring

/-- **Forbes–Kelley Telescoping Identity**:
`prefixMat B ℓ le_rfl d t = truncPrefixMat B ℓ le_rfl k d t +
  ∑ j : Fin ℓ, crossingMat B j.1 j.2 k d t * suffixMat B j.1 d t`. -/
theorem prefixMat_telescoping {n ℓ w : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (B : BlockProduct n ℓ w 0 G) (k : ℕ) (d t : BitString n) :
    prefixMat B ℓ le_rfl d t =
      truncPrefixMat B ℓ le_rfl k d t +
        ∑ j : Fin ℓ, crossingMat B j.1 j.2 k d t * suffixMat B j.1 d t := by
  suffices h : ∀ (r : ℕ) (hr : r ≤ ℓ),
      prefixMat B r hr d t =
        truncPrefixMat B r hr k d t +
          ∑ j : Fin r, crossingMat B j.1 (lt_of_lt_of_le j.2 hr) k d t *
            (((List.finRange r).drop (j.1 + 1)).map fun i =>
              singleBlockMat B ⟨i.1, lt_of_lt_of_le i.2 hr⟩ d t).prod by
    simpa [suffixMat] using h ℓ le_rfl
  intro r
  induction r with
  | zero =>
    intro hr
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    ext a b
    rw [prefixMat_eq_fourier]
    simp only [truncPrefixMat]
    rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
    · rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
      · intro S _ hne
        have hnot : ¬ S ⊆ (Finset.univ : Finset (Fin 0)).biUnion fun i =>
            B.blocks ⟨i.1, lt_of_lt_of_le i.2 hr⟩ := by
          intro hsub; exact hne (Finset.subset_empty.mp (by simpa using hsub))
        rw [prefixBlockFourier_eq_zero_of_not_subset B 0 hr S hnot]; simp
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩) h
    · intro S _ hne
      have hnot : ¬ S ⊆ (Finset.univ : Finset (Fin 0)).biUnion fun i =>
          B.blocks ⟨i.1, lt_of_lt_of_le i.2 hr⟩ := by
        intro hsub; exact hne (Finset.subset_empty.mp (by simpa using hsub))
      rw [prefixBlockFourier_eq_zero_of_not_subset B 0 hr S hnot]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ r ih =>
    intro hr
    have hrle : r ≤ ℓ := Nat.le_of_succ_le hr
    rw [prefixMat_succ B r hr d t, ih hrle, add_mul, truncPrefixMat_mul_singleBlockMat B r hr k d t,
      add_assoc, Finset.sum_mul]
    congr 1
    rw [Fin.sum_univ_castSucc, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_assoc]
      congr 1
      have hdrop : ((List.finRange (r + 1)).drop (j.1 + 1)).map (fun i =>
            singleBlockMat B ⟨i.1, lt_of_lt_of_le i.2 hr⟩ d t) =
          (((List.finRange r).drop (j.1 + 1)).map fun i =>
            singleBlockMat B ⟨i.1, lt_of_lt_of_le i.2 hrle⟩ d t) ++
          [singleBlockMat B ⟨r, hr⟩ d t] := by
        rw [List.finRange_succ_last, List.drop_append_of_le_length (by simp),
          List.map_append, List.map_singleton, ← List.map_drop, List.map_map]
        rfl
      simp only [Fin.val_castSucc]
      rw [hdrop, List.prod_append, List.prod_singleton]
    · have hdrop_last : (List.finRange (r + 1)).drop (r + 1) = [] := by
        rw [List.drop_eq_nil_iff]; simp
      simp [hdrop_last]

end Papers.arxiv_2506_01832
