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

public import Papers.arxiv_2506_01832.Defs
public import Papers.arxiv_2506_01832.RepTheory
public import Papers.arxiv_2506_01832.SmallBiasTools
public import Papers.arxiv_2506_01832.WidthReductionCore
public import Papers.arxiv_2506_01832.WidthReductionLongHelpers
public import Papers.arxiv_2506_01832.WidthReductionShort
public import Papers.arxiv_2506_01832.WidthReductionSpill
public import Papers.arxiv_2506_01832.WidthReductionLong
import Cslib.Probability.StatisticalDistance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-iteration width reduction (`lem:sbpnfp` and `thm:one-iter`, Section 6.1)

This module proves:

* `lem_sbpnfp_with_spill` and `lem_sbpnfp` (`lem:sbpnfp`): explicit small-bias / almost `k`-wise
  Bernoulli restriction generators `(D, T)` fooling `(ℓ, w, q)`-block products under `D + T ∧ U`
  with seed length `O_m((q + w + log(ℓ / ε)) * log(w + 2) + log log n)`.
* `BlockProduct.shift` and `BlockProduct.foldConstBlocks`: shifting a block product by a fixed
  bitstring and collapsing blocks constant under a representation `ρ_c` without increasing spill.
* `FoolsBlockProductsRep`, `thm_one_iter_rep`, and `thm_one_iter` (`thm:one-iter`): one iteration
  of width reduction from `(ℓ', 2 * w, 2 * L)` to `(min ℓ_cap (m^5 * 2^(45 * w)), 3 * w, 2 * L)`
  over any finite `(1 / m)`-mixing group `G`, maintaining the operator-norm invariant so error
  accumulates additively across iterations.
-/

public section

namespace Papers.arxiv_2506_01832

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator Cslib.Probability.PMF

/-! ### Helper lemmas for `Nat.clog`, `genDist`, and `matrixExpect` -/

/-- `Nat.clog 2` is subadditive under multiplication: `clog 2 (a * b) ≤ clog 2 a + clog 2 b`. -/
theorem clog_two_mul_le (a b : ℕ) : Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  refine Nat.clog_le_iff_le_pow (by norm_num) |>.mpr ?_
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) a) (Nat.le_pow_clog (by norm_num) b)

/-- `Nat.clog 2 (a ^ k) ≤ k * Nat.clog 2 a`. -/
theorem clog_two_pow_le (a k : ℕ) : Nat.clog 2 (a ^ k) ≤ k * Nat.clog 2 a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (clog_two_mul_le (a ^ k) a).trans (Nat.add_le_add_right ih _)

/-- `Nat.clog 2 (a + b) ≤ Nat.clog 2 a + Nat.clog 2 b + 1`. -/
theorem clog_two_add_le (a b : ℕ) : Nat.clog 2 (a + b) ≤ Nat.clog 2 a + Nat.clog 2 b + 1 := by
  refine Nat.clog_le_iff_le_pow (by norm_num) |>.mpr ?_
  have h1 : a ≤ 2 ^ Nat.clog 2 a := Nat.le_pow_clog (by norm_num) a
  have h2 : b ≤ 2 ^ Nat.clog 2 b := Nat.le_pow_clog (by norm_num) b
  have h3 : 2 ^ Nat.clog 2 a ≤ 2 ^ (Nat.clog 2 a + Nat.clog 2 b) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
  have h4 : 2 ^ Nat.clog 2 b ≤ 2 ^ (Nat.clog 2 a + Nat.clog 2 b) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)
  rw [pow_succ']
  omega

private lemma clog_two_pow_two (k : ℕ) : Nat.clog 2 (2 ^ k) = k :=
  Nat.clog_pow 2 k (by norm_num)

/-- Splitting a `BitString (s₁ + s₂)` into `BitString s₁ × BitString s₂`. -/
@[expose] def bitStringSplitEquiv (s₁ s₂ : ℕ) :
    BitString (s₁ + s₂) ≃ BitString s₁ × BitString s₂ where
  toFun u := (fun i => u ⟨i.1, by omega⟩, fun j => u ⟨s₁ + j.1, by omega⟩)
  invFun p i := if h : i.1 < s₁ then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - s₁, by omega⟩
  left_inv u := by
    funext ⟨i, hi⟩
    by_cases h : i < s₁
    · simp [h]
    · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
  right_inv p := by
    refine Prod.ext (funext fun i => by simp [i.2]) (funext fun j => ?_)
    have h : ¬ (s₁ + j.1 < s₁) := by omega
    simp only [h, ↓reduceDIte]; exact congrArg p.2 (Fin.ext (by dsimp; omega))

/-- Generator combining `g₁ : BitString s₁ → BitString n` and `g₂ : BitString s₂ → BitString n`
by bitwise XOR on independent seeds. -/
@[expose] def bitXorGen {s₁ s₂ n : ℕ}
    (g₁ : BitString s₁ → BitString n) (g₂ : BitString s₂ → BitString n) :
    BitString (s₁ + s₂) → BitString n := fun u =>
  let (u₁, u₂) := bitStringSplitEquiv s₁ s₂ u
  bitXor (g₁ u₁) (g₂ u₂)

/-- Generator combining `gD`, `gT`, and `gU` via `restrictAssign` on independent seeds. -/
@[expose] def restrictGen {sD sT sU n : ℕ}
    (gD : BitString sD → BitString n) (gT : BitString sT → BitString n)
    (gU : BitString sU → BitString n) :
    BitString ((sD + sT) + sU) → BitString n := fun u =>
  let (uDT, uU) := bitStringSplitEquiv (sD + sT) sU u
  let (uD, uT) := bitStringSplitEquiv sD sT uDT
  restrictAssign (gD uD) (gT uT) (gU uU)

/-- `genDist (bitXorGen g₁ g₂) = pmfXor (genDist g₁) (genDist g₂)`. -/
theorem genDist_bitXorGen {s₁ s₂ n : ℕ}
    (g₁ : BitString s₁ → BitString n) (g₂ : BitString s₂ → BitString n) :
    genDist (bitXorGen g₁ g₂) = pmfXor (genDist g₁) (genDist g₂) := by
  have hrhs : pmfXor (genDist g₁) (genDist g₂) =
      (uniformBits s₁).bind fun u₁ => (uniformBits s₂).map fun u₂ => bitXor (g₁ u₁) (g₂ u₂) := by
    simp only [pmfXor_eq_bind, genDist_eq_map, PMF.bind_map, PMF.map_comp, Function.comp_def]
  rw [hrhs]
  ext z
  simp only [genDist_eq_map, PMF.bind_apply, PMF.map_apply, tsum_fintype]
  rw [← Equiv.sum_comp (bitStringSplitEquiv s₁ s₂).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u₂ _ => ?_
  have heq : bitXorGen g₁ g₂ ((bitStringSplitEquiv s₁ s₂).symm (u₁, u₂)) =
      bitXor (g₁ u₁) (g₂ u₂) := by simp [bitXorGen]
  rw [heq]
  split_ifs
  · simp only [uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply, Fintype.card_fun,
    Fintype.card_bool,
      Fintype.card_fin, pow_add, Nat.cast_mul]
    rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (by positivity)))
      (Or.inl (ENNReal.natCast_ne_top _))]
  · simp

/-- `genDist (restrictGen gD gT gU) = pmfRestrict (genDist gD) (genDist gT) (genDist gU)`. -/
theorem genDist_restrictGen {sD sT sU n : ℕ}
    (gD : BitString sD → BitString n) (gT : BitString sT → BitString n)
    (gU : BitString sU → BitString n) :
    genDist (restrictGen gD gT gU) = pmfRestrict (genDist gD) (genDist gT) (genDist gU) := by
  have hrhs : pmfRestrict (genDist gD) (genDist gT) (genDist gU) =
      (uniformBits sD).bind fun uD => (uniformBits sT).bind fun uT =>
        (uniformBits sU).map fun uU => restrictAssign (gD uD) (gT uT) (gU uU) := by
    simp only [pmfRestrict_eq_bind, genDist_eq_map, PMF.bind_map, PMF.map_comp, Function.comp_def]
  rw [hrhs]
  ext z
  simp only [genDist_eq_map, PMF.bind_apply, PMF.map_apply, tsum_fintype]
  let e : BitString ((sD + sT) + sU) ≃ BitString sD × (BitString sT × BitString sU) :=
    (bitStringSplitEquiv (sD + sT) sU).trans
      (((bitStringSplitEquiv sD sT).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun uD _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun uT _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun uU _ => ?_
  have heq : restrictGen gD gT gU (e.symm (uD, (uT, uU))) =
      restrictAssign (gD uD) (gT uT) (gU uU) := by
    simp [restrictGen, e]
  rw [heq]
  split_ifs
  · simp only [uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply, Fintype.card_fun,
    Fintype.card_bool,
      Fintype.card_fin, pow_add, Nat.cast_mul, mul_assoc]
    rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (by positivity)))
      (Or.inl (ENNReal.natCast_ne_top _)),
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (by positivity)))
      (Or.inl (ENNReal.natCast_ne_top _))]
  · simp

/-- Combine `gD`, `gT`, `gU`, and `gL` into a single generator on
`BitString (sU + ((sD + sT) + sL))` computing
`bitXor (restrictAssign (gD uD) (gT uT) (gU uU)) (gL uL)`. -/
@[expose] def iterStepGen {sD sT sU sL n : ℕ}
    (gD : BitString sD → BitString n) (gT : BitString sT → BitString n)
    (gU : BitString sU → BitString n) (gL : BitString sL → BitString n) :
    BitString (sU + ((sD + sT) + sL)) → BitString n := fun u =>
  let (uU, uRest) := bitStringSplitEquiv sU ((sD + sT) + sL) u
  let (uDT, uL) := bitStringSplitEquiv (sD + sT) sL uRest
  let (uD, uT) := bitStringSplitEquiv sD sT uDT
  bitXor (restrictAssign (gD uD) (gT uT) (gU uU)) (gL uL)

/-- `genDist (iterStepGen gD gT gU gL)` equals
`pmfXor (pmfRestrict (genDist gD) (genDist gT) (genDist gU)) (genDist gL)`. -/
theorem genDist_iterStepGen {sD sT sU sL n : ℕ}
    (gD : BitString sD → BitString n) (gT : BitString sT → BitString n)
    (gU : BitString sU → BitString n) (gL : BitString sL → BitString n) :
    genDist (iterStepGen gD gT gU gL) =
      pmfXor (pmfRestrict (genDist gD) (genDist gT) (genDist gU)) (genDist gL) := by
  let e1 : BitString (sU + ((sD + sT) + sL)) ≃
      BitString sU × (BitString (sD + sT) × BitString sL) :=
    (bitStringSplitEquiv sU ((sD + sT) + sL)).trans
      (Equiv.prodCongr (Equiv.refl _) (bitStringSplitEquiv (sD + sT) sL))
  let e2 : BitString sU × (BitString (sD + sT) × BitString sL) ≃
      (BitString (sD + sT) × BitString sU) × BitString sL :=
    { toFun := fun ⟨uU, uDT, uL⟩ => ((uDT, uU), uL)
      invFun := fun ⟨⟨uDT, uU⟩, uL⟩ => (uU, uDT, uL)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let e3 : (BitString (sD + sT) × BitString sU) × BitString sL ≃
      BitString (((sD + sT) + sU) + sL) :=
    (Equiv.prodCongr (bitStringSplitEquiv (sD + sT) sU).symm (Equiv.refl _)).trans
      (bitStringSplitEquiv ((sD + sT) + sU) sL).symm
  let e : BitString (sU + ((sD + sT) + sL)) ≃ BitString (((sD + sT) + sU) + sL) :=
    (e1.trans e2).trans e3
  have hcomp : iterStepGen gD gT gU gL = bitXorGen (restrictGen gD gT gU) gL ∘ e := by
    funext u
    simp only [Function.comp_apply, iterStepGen, bitXorGen, restrictGen, e, e1, e2, e3,
      Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
      Prod.map_fst, Prod.map_snd, Equiv.apply_symm_apply, Equiv.coe_fn_mk]
  have he : (PMF.uniformOfFintype (BitString (sU + ((sD + sT) + sL)))).map e =
      PMF.uniformOfFintype (BitString (((sD + sT) + sU) + sL)) := by
    ext v
    rw [PMF.map_apply, tsum_fintype,
      Finset.sum_eq_single (e.symm v)
        (fun u _ hu => by
          have : v ≠ e u := fun h => hu (by rw [h, e.symm_apply_apply])
          simp [this])
        (fun h => absurd (Finset.mem_univ _) h)]
    simp only [e.apply_symm_apply, ↓reduceIte, PMF.uniformOfFintype_apply, Fintype.card_congr e]
  rw [hcomp, genDist_eq_map, uniformBits_eq_uniformOfFintype, ← PMF.map_comp, he]
  exact (genDist_bitXorGen (restrictGen gD gT gU) gL).trans
    (by rw [genDist_restrictGen])

/-- Matrix expectation of `μ.bind f` decomposes linearly over `μ`. -/
theorem matrixExpect_bind {α : Type*} [Fintype α] {n d : ℕ}
    (μ : PMF α) (f : α → PMF (BitString n)) (M : BitString n → Matrix (Fin d) (Fin d) ℂ) :
    matrixExpect (μ.bind f) M = ∑ a : α, (μ a).toReal • matrixExpect (f a) M := by
  simp only [matrixExpect_eq_sum]
  have hterm : ∀ x : BitString n,
      ((μ.bind f) x).toReal • M x = ∑ a : α, ((μ a).toReal * (f a x).toReal) • M x := by
    intro x
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun a _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => by rw [ENNReal.toReal_mul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => by rw [smul_smul]

/-- Matrix expectation of `μ.map g` is the expectation of `M ∘ g` under `μ`. -/
theorem matrixExpect_map {α : Type*} [Fintype α] {n d : ℕ}
    (μ : PMF α) (g : α → BitString n) (M : BitString n → Matrix (Fin d) (Fin d) ℂ) :
    matrixExpect (μ.map g) M = ∑ a : α, (μ a).toReal • M (g a) := by
  simp only [matrixExpect_eq_sum]
  have hterm : ∀ x : BitString n,
      ((μ.map g) x).toReal • M x =
      ∑ a : α, if x = g a then (μ a).toReal • M (g a) else 0 := by
    intro x
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun a _ => by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : x = g a
    · subst h; simp
    · simp [h]
  simp_rw [hterm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (g a)]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Matrix expectation under `uniformBits n` is invariant under XOR shift `y ↦ bitXor y z`. -/
theorem matrixExpect_uniformBits_xor_shift {n d : ℕ} (z : BitString n)
    (M : BitString n → Matrix (Fin d) (Fin d) ℂ) :
    matrixExpect (uniformBits n) (fun y => M (bitXor y z)) = matrixExpect (uniformBits n) M := by
  simp only [matrixExpect_eq_sum]
  let e : BitString n ≃ BitString n :=
    { toFun := fun y => bitXor y z
      invFun := fun y => bitXor y z
      left_inv := fun y => by funext i; simp [bitXor_apply]
      right_inv := fun y => by funext i; simp [bitXor_apply] }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hy : bitXor (bitXor y z) z = y := by funext i; simp [bitXor_apply]
  simp [uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply, e, hy]

/-- Matrix expectation under `pmfXor X Y` conditioned on `X`. -/
theorem matrixExpect_pmfXor_left {n d : ℕ} (X Y : PMF (BitString n))
    (M : BitString n → Matrix (Fin d) (Fin d) ℂ) :
    matrixExpect (pmfXor X Y) M =
      ∑ x : BitString n, (X x).toReal • matrixExpect Y (fun y => M (bitXor x y)) := by
  rw [pmfXor_eq_bind, matrixExpect_bind]
  refine Finset.sum_congr rfl fun x _ => by rw [matrixExpect_map]; rfl

/-- Matrix expectation under `pmfXor X Y` conditioned on `Y`. -/
theorem matrixExpect_pmfXor_right {n d : ℕ} (X Y : PMF (BitString n))
    (M : BitString n → Matrix (Fin d) (Fin d) ℂ) :
    matrixExpect (pmfXor X Y) M =
      ∑ y : BitString n, (Y y).toReal • matrixExpect X (fun x => M (bitXor x y)) := by
  rw [matrixExpect_pmfXor_left]
  simp_rw [matrixExpect_eq_sum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [mul_comm]

/-- Matrix expectation under `pmfRestrict D T U` conditioned on `(d, t)`. -/
theorem matrixExpect_pmfRestrict {n d : ℕ} (D T U : PMF (BitString n))
    (M : BitString n → Matrix (Fin d) (Fin d) ℂ) :
    matrixExpect (pmfRestrict D T U) M =
      ∑ xD : BitString n, (D xD).toReal •
        ∑ t : BitString n, (T t).toReal •
          matrixExpect U (fun u => M (restrictAssign xD t u)) := by
  rw [pmfRestrict_eq_bind, matrixExpect_bind]
  refine Finset.sum_congr rfl fun xD _ => ?_
  rw [matrixExpect_bind]
  refine congrArg _ (Finset.sum_congr rfl fun t _ => by rw [matrixExpect_map]; rfl)

/-- Operator-norm difference of matrix expectations under an irreducible unitary representation is
bounded by `2 * dist (P.map f) (Q.map f)`. -/
theorem norm_matrixExpect_sub_le_two_mul_dist' {G : Type*} [Group G] [Fintype G]
    (c : let _ : TopologicalSpace G := ⊥; TauCeti.IrrepClass ℂ G)
    {n : ℕ} (P Q : PMF (BitString n)) (f : BitString n → G) :
    let _ : TopologicalSpace G := ⊥
    ‖matrixExpect P (fun x => irrepMatrix c.model (f x)) -
      matrixExpect Q (fun x => irrepMatrix c.model (f x))‖ ≤
    2 * dist (P.map f) (Q.map f) := by
  classical
  let _ : TopologicalSpace G := ⊥
  have hexp : ∀ D : PMF (BitString n),
      matrixExpect D (fun x => irrepMatrix c.model (f x)) =
      ∑ g : G, ((D.map f) g).toReal • irrepMatrix c.model g := by
    intro D; rw [matrixExpect_eq_sum]
    have hterm : ∀ g : G,
        ((D.map f) g).toReal • irrepMatrix c.model g =
        ∑ x : BitString n, if g = f x then (D x).toReal • irrepMatrix c.model (f x) else 0 := by
      intro g
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
        Finset.sum_smul]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : g = f x
      · subst h; simp
      · simp [h]
    simp_rw [hterm]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (f x)]
    · simp
    · intro g _ hg; simp [hg]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hexp P, hexp Q, ← Finset.sum_sub_distrib, Cslib.Probability.PMF.dist_eq]
  calc ‖∑ g : G, (((P.map f) g).toReal • irrepMatrix c.model g -
          ((Q.map f) g).toReal • irrepMatrix c.model g)‖
      ≤ ∑ g : G, ‖(((P.map f) g).toReal - ((Q.map f) g).toReal) • irrepMatrix c.model g‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun g _ => by rw [sub_smul]
    _ ≤ ∑ g : G, |((P.map f) g).toReal - ((Q.map f) g).toReal| := by
        refine Finset.sum_le_sum fun g _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (opNorm_irrepMatrix_le_one c.model g)
    _ = 2 * ((∑ g : G, |((P.map f) g).toReal - ((Q.map f) g).toReal|) / 2) := by ring

/-! ### Shifting and collapsing constant blocks of a `BlockProduct` -/

namespace BlockProduct

/-- Shift a block product `B` by XORing the input with a fixed bitstring `z`. -/
@[expose] def shift {n ℓ w q : ℕ} {G : Type*} [Group G]
    (B : BlockProduct n ℓ w q G) (z : BitString n) : BlockProduct n ℓ w q G where
  spill := B.spill
  blocks := B.blocks
  card_spill := B.card_spill
  card_blocks := B.card_blocks
  disjoint_spill := B.disjoint_spill
  pairwise_disjoint := B.pairwise_disjoint
  spillPrefix := fun a => B.spillPrefix fun j => xor (a j) (z j.1)
  blockFn := fun i a => B.blockFn i fun j => xor (a j) (z j.1)
  spillAfter := fun i a => B.spillAfter i fun j => xor (a j) (z j.1)

/-- The blocks of `B.shift z` coincide with `B.blocks`. -/
theorem shift_blocks {n ℓ w q : ℕ} {G : Type*} [Group G]
    (B : BlockProduct n ℓ w q G) (z : BitString n) :
    (B.shift z).blocks = B.blocks := rfl

/-- The `i`-th block function of `B.shift z`. -/
theorem shift_blockFn {n ℓ w q : ℕ} {G : Type*} [Group G]
    (B : BlockProduct n ℓ w q G) (z : BitString n) (i : Fin ℓ) (a : B.blocks i → Bool) :
    (B.shift z).blockFn i a = B.blockFn i fun j => xor (a j) (z j.1) := rfl

/-- Evaluating `B.shift z` on `x` equals `B.eval (bitXor x z)`. -/
theorem eval_shift {n ℓ w q : ℕ} {G : Type*} [Group G]
    (B : BlockProduct n ℓ w q G) (z x : BitString n) :
    (B.shift z).eval x = B.eval (bitXor x z) := by
  rfl

/-- Shifting by `z` preserves the set of blocks non-constant under any map `φ : G → α`. -/
theorem nc_blocks_shift {n ℓ w q : ℕ} {G α : Type*} [Group G]
    (B : BlockProduct n ℓ w q G) (z : BitString n) (φ : G → α) :
    @Finset.filter _ (fun i : Fin ℓ =>
      ∃ a b : (B.shift z).blocks i → Bool,
        φ ((B.shift z).blockFn i a) ≠ φ ((B.shift z).blockFn i b))
      (Classical.decPred _) Finset.univ =
    @Finset.filter _ (fun i : Fin ℓ =>
      ∃ a b : B.blocks i → Bool, φ (B.blockFn i a) ≠ φ (B.blockFn i b))
      (Classical.decPred _) Finset.univ := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp only [shift]
  constructor
  · rintro ⟨a, b, hne⟩
    exact ⟨fun j => xor (a j) (z j.1), fun j => xor (b j) (z j.1), hne⟩
  · rintro ⟨a, b, hne⟩
    refine ⟨fun j => xor (a j) (z j.1), fun j => xor (b j) (z j.1), ?_⟩
    have ha : (fun j : B.blocks i => xor (xor (a j) (z j.1)) (z j.1)) = a := by
      funext j; cases a j <;> cases z j.1 <;> rfl
    have hb : (fun j : B.blocks i => xor (xor (b j) (z j.1)) (z j.1)) = b := by
      funext j; cases b j <;> cases z j.1 <;> rfl
    rw [ha, hb]; exact hne

/-- Collapse all blocks outside `keep` by fixing their input bits to `false` via
`BlockProduct.restrictWithSpill`, keeping width `≤ w` and spill `≤ q` unchanged. -/
noncomputable def foldConstBlocks {n ℓ w q : ℕ} {G : Type*} [Group G]
    (B : BlockProduct n ℓ w q G) (keep : Finset (Fin ℓ)) :
    BlockProduct n keep.card w q G := by
  let t : BitString n := fun j => decide (j ∈ B.spill ∨ ∃ i ∈ keep, j ∈ B.blocks i)
  have hkeep_w : ∀ i ∈ keep, ((B.blocks i).filter fun j => t j = true).card ≤ w := fun i _ =>
    (Finset.card_filter_le _ _).trans (B.card_blocks i)
  have hspill_q :
      ((B.spill.filter fun j => t j = true) ∪
        (Finset.univ \ keep).biUnion fun i =>
          (B.blocks i).filter fun j => t j = true).card ≤ q := by
    have hempty : ∀ i ∈ Finset.univ \ keep,
        ((B.blocks i).filter fun j => t j = true) = ∅ := by
      intro i hi
      have hni : i ∉ keep := (Finset.mem_sdiff.mp hi).2
      rw [Finset.filter_eq_empty_iff]
      intro j hj ht
      simp only [t, decide_eq_true_eq] at ht
      rcases ht with hsp | ⟨i', hi', hji'⟩
      · exact Finset.disjoint_left.mp (B.disjoint_spill i) hsp hj
      · have hne : i' ≠ i := fun heq => hni (heq ▸ hi')
        exact Finset.disjoint_left.mp (B.pairwise_disjoint hne) hji' hj
    have hbi : ((Finset.univ \ keep).biUnion fun i =>
        (B.blocks i).filter fun j => t j = true) = ∅ := by
      ext j; simp only [Finset.mem_biUnion, Finset.notMem_empty, iff_false, not_exists, not_and]
      intro i hi hj; exact (Finset.notMem_empty j) (hempty i hi ▸ hj)
    rw [hbi, Finset.union_empty]
    exact (Finset.card_filter_le _ _).trans B.card_spill
  exact B.restrictWithSpill (fun _ => false) t keep hkeep_w hspill_q

/-- If every block `i ∉ keep` is constant under a group homomorphism `φ : G →* M`, then
`φ ((B.foldConstBlocks keep).eval x) = φ (B.eval x)` for every input `x : BitString n`. -/
theorem map_eval_foldConstBlocks {n ℓ w q : ℕ} {G M : Type*} [Group G] [Monoid M]
    (φ : G →* M) (B : BlockProduct n ℓ w q G) (keep : Finset (Fin ℓ))
    (hconst : ∀ i : Fin ℓ, i ∉ keep → ∀ a : B.blocks i → Bool,
      φ (B.blockFn i a) = φ (B.blockFn i (fun _ => false)))
    (x : BitString n) :
    φ ((B.foldConstBlocks keep).eval x) = φ (B.eval x) := by
  let t : BitString n := fun j => decide (j ∈ B.spill ∨ ∃ i ∈ keep, j ∈ B.blocks i)
  have heval : (B.foldConstBlocks keep).eval x = B.eval (restrictAssign (fun _ => false) t x) := by
    unfold foldConstBlocks
    exact B.eval_restrictWithSpill (fun _ => false) t keep _ _ x
  rw [heval]
  simp only [BlockProduct.eval_eq_prod]
  rw [map_mul, map_mul, map_list_prod, map_list_prod, List.map_map, List.map_map]
  have hsp : B.spill.restrict (restrictAssign (fun _ => false) t x) = B.spill.restrict x := by
    funext ⟨j, hj⟩
    have htj : t j = true := by simp [t, hj]
    simp [Finset.restrict, restrictAssign_apply, htj]
  rw [hsp]
  congr 1
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, map_mul]
  congr 1
  by_cases hi : i ∈ keep
  · have hbi : (B.blocks i).restrict (restrictAssign (fun _ => false) t x) =
        (B.blocks i).restrict x := by
      funext ⟨j, hj⟩
      have htj : t j = true := by simp only [t, decide_eq_true_eq]; exact Or.inr ⟨i, hi, hj⟩
      simp [Finset.restrict, restrictAssign_apply, htj]
    rw [hbi]
  · rw [hconst i hi ((B.blocks i).restrict (restrictAssign (fun _ => false) t x)),
      hconst i hi ((B.blocks i).restrict x)]

/-- Shifting a block product by `z` preserves `spillDepCount`. -/
theorem spillDepCount_shift {n ℓ w q : ℕ} {G : Type*} [Group G]
    (B : BlockProduct n ℓ w q G) (z : BitString n) :
    (B.shift z).spillDepCount = B.spillDepCount := by
  classical
  simp only [BlockProduct.spillDepCount_eq_card]
  refine congrArg Finset.card (Finset.ext fun i => ?_)
  rw [@Finset.mem_filter _ _ (Classical.decPred _), @Finset.mem_filter _ _ (Classical.decPred _)]
  simp only [Finset.mem_univ, true_and, shift]
  constructor
  · rintro ⟨a, b, hne⟩
    exact ⟨fun j => xor (a j) (z j.1), fun j => xor (b j) (z j.1), hne⟩
  · rintro ⟨a, b, hne⟩
    refine ⟨fun j => xor (a j) (z j.1), fun j => xor (b j) (z j.1), ?_⟩
    have ha : (fun j : B.spill => xor (xor (a j) (z j.1)) (z j.1)) = a := by
      funext j; cases a j <;> cases z j.1 <;> rfl
    have hb : (fun j : B.spill => xor (xor (b j) (z j.1)) (z j.1)) = b := by
      funext j; cases b j <;> cases z j.1 <;> rfl
    rw [ha, hb]; exact hne

/-- Collapsing blocks outside `keep` via `foldConstBlocks` never increases `spillDepCount`, since
every dropped block has all its bits fixed to `false`. -/
theorem spillDepCount_foldConstBlocks_le {n ℓ w q : ℕ} {G : Type*} [Group G]
    (B : BlockProduct n ℓ w q G) (keep : Finset (Fin ℓ)) :
    (B.foldConstBlocks keep).spillDepCount ≤ B.spillDepCount := by
  classical
  unfold foldConstBlocks
  dsimp only
  refine (B.spillDepCount_restrictWithSpill_le _ _ _ _ _).trans ?_
  have hzero : ((Finset.univ \ keep).filter fun i =>
      ((B.blocks i).filter fun j =>
        decide (j ∈ B.spill ∨ ∃ i' ∈ keep, j ∈ B.blocks i') = true).Nonempty) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i hi hne
    rcases hne with ⟨j, hj⟩
    rcases Finset.mem_filter.mp hj with ⟨hjb, htj⟩
    have hni : i ∉ keep := (Finset.mem_sdiff.mp hi).2
    simp only [decide_eq_true_eq] at htj
    rcases htj with hsp | ⟨i', hi', hji'⟩
    · exact Finset.disjoint_left.mp (B.disjoint_spill i) hsp hjb
    · have hne' : i' ≠ i := fun h => hni (h ▸ hi')
      exact Finset.disjoint_left.mp (B.pairwise_disjoint hne') hji' hjb
  rw [hzero, Finset.card_empty, add_zero]

end BlockProduct

/-! ### Lemma `lem:sbpnfp` (with and without spill) -/

private lemma cast_two_pow_mul_zpow_neg (b : ℕ) :
    ((2 ^ b : ℕ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) = 1 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  simp

private lemma sbpnfp_seed_arith {m n ℓ_max w q k_extra P22 : ℕ} {ε : ℝ}
    (hm_pos : 1 ≤ m) (hP22_pos : 1 ≤ P22) :
    let logM : ℕ := Nat.clog 2 (m + 2) + 1
    let t_ε : ℕ := Nat.clog 2 (4 * m * max 1 ℓ_max * Nat.ceil (1 / ε) + 1) + 1
    let k : ℕ := 2 * (P22 * t_ε)
    let K : ℕ := max k_extra (2 * (k + w) + q)
    let C_nat : ℕ := 2 * m ^ 2 * max 1 w
    let A_nat : ℕ := 16 * m ^ 3 * max 1 ℓ_max * 2 ^ w * C_nat ^ k * Nat.ceil (1 / ε)
    let δT : ℝ := (2 : ℝ) ^ (-(22 * (q + k_extra) + 3 : ℤ)) / ((A_nat : ℝ) ^ 2)
    let dD : ℕ := max 1 (Nat.clog 2 (n + 1))
    let rD : ℕ := max 1 (q + 2 + Nat.clog 2 (K * dD + 1) + 2 * Nat.clog 2 (A_nat + 1) + 1)
    let dT : ℕ := max 1 (Nat.clog 2 (n * 22 + 1))
    let rT : ℕ := max 1 (2 * K + Nat.clog 2 (K * 22 * dT + 1) +
      Nat.clog 2 (Nat.ceil (1 / δT) + 1) + 1)
    2 * rD + 2 * rT ≤ (2 ^ 8 * P22 * (logM + 10) ^ 2) *
      ((q + k_extra + w + Nat.clog 2 (ℓ_max + 2) + Nat.clog 2 (Nat.ceil (1 / ε) + 2)) *
        Nat.clog 2 (w + 2) + Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 1) := by
  intro logM t_ε k K C_nat A_nat δT dD rD dT rT
  set Lℓ : ℕ := Nat.clog 2 (ℓ_max + 2)
  set Lε : ℕ := Nat.clog 2 (Nat.ceil (1 / ε) + 2)
  set Lw : ℕ := Nat.clog 2 (w + 2)
  set LLn : ℕ := Nat.clog 2 (Nat.clog 2 (n + 2) + 2)
  set S : ℕ := q + k_extra + w + Lℓ + Lε
  set B_term : ℕ := S * Lw + LLn + 1
  have hLw_pos : 1 ≤ Lw := Nat.clog_pos (by norm_num) (by omega)
  have hB1 : 1 ≤ B_term := by dsimp only [B_term]; omega
  have hS_le_B : S ≤ B_term := by
    have : S * 1 ≤ S * Lw := Nat.mul_le_mul_left _ hLw_pos
    dsimp only [B_term]; omega
  have hS1_Lw : (S + 1) * Lw ≤ 2 * B_term := by
    by_cases h0 : S = 0
    · have hw0 : w = 0 := by dsimp only [S] at h0; omega
      have hLw1 : Lw = 1 := by
        dsimp only [Lw]; rw [hw0]; simpa using clog_two_pow_two 1
      dsimp only [B_term]; rw [h0, hLw1]; omega
    · have h1 : 1 ≤ S := by omega
      have : Lw ≤ S * Lw := by nlinarith
      dsimp only [B_term]; nlinarith
  have ht_le : t_ε ≤ 4 + logM + Lℓ + Lε := by
    have h1 : 4 * m * max 1 ℓ_max * Nat.ceil (1 / ε) + 1 ≤
        8 * (m + 2) * (ℓ_max + 2) * (Nat.ceil (1 / ε) + 2) := by
      have hm1 : m ≤ m + 2 := by omega
      have hℓ1 : max 1 ℓ_max ≤ ℓ_max + 2 := by omega
      have hε1 : Nat.ceil (1 / ε) ≤ Nat.ceil (1 / ε) + 2 := by omega
      have hp1 : 4 * m * max 1 ℓ_max * Nat.ceil (1 / ε) ≤
          4 * (m + 2) * (ℓ_max + 2) * (Nat.ceil (1 / ε) + 2) := by gcongr
      have hp2 : 1 ≤ 4 * (m + 2) * (ℓ_max + 2) * (Nat.ceil (1 / ε) + 2) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
      linarith only [hp1, hp2]
    have h3 : Nat.clog 2 (8 * (m + 2) * (ℓ_max + 2) * (Nat.ceil (1 / ε) + 2)) ≤
        3 + Nat.clog 2 (m + 2) + Lℓ + Lε := by
      calc _ ≤ Nat.clog 2 (8 * (m + 2) * (ℓ_max + 2)) + Lε := clog_two_mul_le _ _
        _ ≤ Nat.clog 2 (8 * (m + 2)) + Lℓ + Lε := Nat.add_le_add_right (clog_two_mul_le _ _) _
        _ ≤ Nat.clog 2 (2 ^ 3) + Nat.clog 2 (m + 2) + Lℓ + Lε :=
            Nat.add_le_add_right (Nat.add_le_add_right (clog_two_mul_le 8 (m + 2)) _) _
        _ = 3 + Nat.clog 2 (m + 2) + Lℓ + Lε := by rw [clog_two_pow_two]
    have h2 : Nat.clog 2 (4 * m * max 1 ℓ_max * Nat.ceil (1 / ε) + 1) ≤
        3 + Nat.clog 2 (m + 2) + Lℓ + Lε := (Nat.clog_mono_right 2 h1).trans h3
    dsimp only [t_ε, logM]; omega
  set P23 : ℕ := 2 * P22
  have hP23_pos : 1 ≤ P23 := by dsimp only [P23]; omega
  have hk_eq : k = P23 * t_ε := by dsimp only [k, P23]; rw [← Nat.mul_assoc]
  have hk_le : k ≤ P23 * (4 + logM + Lℓ + Lε) := by
    rw [hk_eq]; exact Nat.mul_le_mul_left _ ht_le
  have hK_le : K ≤ k_extra + 2 * k + 2 * w + q := by
    dsimp only [K]; exact max_le (by omega) (by omega)
  have hC_log : Nat.clog 2 C_nat ≤ 1 + 2 * logM + Lw := by
    have h1 : C_nat ≤ 2 * (m + 2) ^ 2 * (w + 2) := by
      dsimp only [C_nat]
      have : max 1 w ≤ w + 2 := by omega
      have : m ≤ m + 2 := by omega
      gcongr
    calc Nat.clog 2 C_nat ≤ Nat.clog 2 (2 * (m + 2) ^ 2 * (w + 2)) := Nat.clog_mono_right 2 h1
      _ ≤ Nat.clog 2 (2 * (m + 2) ^ 2) + Lw := clog_two_mul_le _ _
      _ ≤ Nat.clog 2 2 + Nat.clog 2 ((m + 2) ^ 2) + Lw :=
          Nat.add_le_add_right (clog_two_mul_le _ _) _
      _ ≤ 1 + 2 * Nat.clog 2 (m + 2) + Lw := by
          have h22 : Nat.clog 2 2 = 1 := by simpa using clog_two_pow_two 1
          rw [h22]; linarith [clog_two_pow_le (m + 2) 2]
      _ ≤ 1 + 2 * logM + Lw := by dsimp only [logM]; omega
  have hA_log : Nat.clog 2 (A_nat + 1) ≤
      6 + 3 * logM + Lℓ + w + k * (1 + 2 * logM + Lw) + Lε := by
    have hA_le2 : A_nat + 1 ≤
        2 ^ 5 * (m + 2) ^ 3 * (ℓ_max + 2) * 2 ^ w * C_nat ^ k * (Nat.ceil (1 / ε) + 2) := by
      have h1 : A_nat ≤ 16 * (m + 2) ^ 3 * (ℓ_max + 2) * 2 ^ w * C_nat ^ k *
          (Nat.ceil (1 / ε) + 2) := by
        dsimp only [A_nat]
        have : m ≤ m + 2 := by omega
        have : max 1 ℓ_max ≤ ℓ_max + 2 := by omega
        have : Nat.ceil (1 / ε) ≤ Nat.ceil (1 / ε) + 2 := by omega
        gcongr
      have h2 : 1 ≤ 16 * (m + 2) ^ 3 * (ℓ_max + 2) * 2 ^ w * C_nat ^ k *
          (Nat.ceil (1 / ε) + 2) := by
        have hCk : 1 ≤ C_nat ^ k := one_le_pow₀ (by
          dsimp only [C_nat]
          have : 1 ≤ m ^ 2 := one_le_pow₀ hm_pos
          have : 1 ≤ max 1 w := le_max_left _ _
          nlinarith only [this, ‹1 ≤ m ^ 2›])
        have hm3 : 1 ≤ (m + 2) ^ 3 := one_le_pow₀ (by omega)
        have h2w : 1 ≤ 2 ^ w := one_le_pow₀ (by norm_num)
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
          (by omega) hm3) (by omega)) h2w) hCk) (by omega)
      have h32 : 2 ^ 5 = 16 + 16 := by norm_num
      rw [h32]
      linarith only [h1, h2]
    calc Nat.clog 2 (A_nat + 1)
        ≤ Nat.clog 2 (2 ^ 5 * (m + 2) ^ 3 * (ℓ_max + 2) * 2 ^ w * C_nat ^ k *
            (Nat.ceil (1 / ε) + 2)) := Nat.clog_mono_right 2 hA_le2
      _ ≤ Nat.clog 2 (2 ^ 5 * (m + 2) ^ 3 * (ℓ_max + 2) * 2 ^ w * C_nat ^ k) + Lε :=
          clog_two_mul_le _ _
      _ ≤ Nat.clog 2 (2 ^ 5 * (m + 2) ^ 3 * (ℓ_max + 2) * 2 ^ w) + Nat.clog 2 (C_nat ^ k) + Lε :=
          Nat.add_le_add_right (clog_two_mul_le _ _) _
      _ ≤ Nat.clog 2 (2 ^ 5 * (m + 2) ^ 3 * (ℓ_max + 2)) + w + k * Nat.clog 2 C_nat + Lε := by
          have h1 := clog_two_mul_le (2 ^ 5 * (m + 2) ^ 3 * (ℓ_max + 2)) (2 ^ w)
          rw [clog_two_pow_two] at h1
          have h2 := clog_two_pow_le C_nat k
          linarith only [h1, h2]
      _ ≤ Nat.clog 2 (2 ^ 5 * (m + 2) ^ 3) + Lℓ + w + k * Nat.clog 2 C_nat + Lε := by
          have h1 := clog_two_mul_le (2 ^ 5 * (m + 2) ^ 3) (ℓ_max + 2)
          linarith only [h1]
      _ ≤ 5 + 3 * Nat.clog 2 (m + 2) + Lℓ + w + k * Nat.clog 2 C_nat + Lε := by
          have h1 := clog_two_mul_le (2 ^ 5) ((m + 2) ^ 3)
          rw [clog_two_pow_two] at h1
          have h2 := clog_two_pow_le (m + 2) 3
          linarith only [h1, h2]
      _ ≤ 6 + 3 * logM + Lℓ + w + k * (1 + 2 * logM + Lw) + Lε := by
          have hkC := Nat.mul_le_mul_left k hC_log
          have hmL : Nat.clog 2 (m + 2) ≤ logM := by dsimp only [logM]; omega
          linarith only [hkC, hmL]
  have hδT_log : Nat.clog 2 (Nat.ceil (1 / δT) + 1) ≤
      22 * (q + k_extra) + 4 + 2 * Nat.clog 2 (A_nat + 1) := by
    have hinv_eq : 1 / δT = ((2 ^ (22 * (q + k_extra) + 3) * A_nat ^ 2 : ℕ) : ℝ) := by
      dsimp only [δT]
      have hz : (2 : ℝ) ^ (-(22 * (q + k_extra) + 3 : ℤ)) =
          ((2 : ℝ) ^ (22 * (q + k_extra) + 3))⁻¹ := by
        rw [zpow_neg]
        have heq : (22 * ((q : ℤ) + (k_extra : ℤ)) + 3 : ℤ) =
            ((22 * (q + k_extra) + 3 : ℕ) : ℤ) := by push_cast; ring
        rw [heq, zpow_natCast]
      rw [hz, one_div_div, div_inv_eq_mul]
      push_cast; ring
    have hceil_eq : Nat.ceil (1 / δT) = 2 ^ (22 * (q + k_extra) + 3) * A_nat ^ 2 := by
      rw [hinv_eq, Nat.ceil_natCast]
    rw [hceil_eq]
    have hle : 2 ^ (22 * (q + k_extra) + 3) * A_nat ^ 2 + 1 ≤
        2 ^ (22 * (q + k_extra) + 4) * (A_nat + 1) ^ 2 := by
      have hp : 1 ≤ 2 ^ (22 * (q + k_extra) + 3) := one_le_pow₀ (by norm_num)
      have hsq : A_nat ^ 2 ≤ (A_nat + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ _) 2
      have hsq1 : 1 ≤ (A_nat + 1) ^ 2 := one_le_pow₀ (by omega)
      have hpow : 2 ^ (22 * (q + k_extra) + 4) = 2 * 2 ^ (22 * (q + k_extra) + 3) := by
        rw [show 22 * (q + k_extra) + 4 = (22 * (q + k_extra) + 3) + 1 by omega, pow_succ']
      rw [hpow]
      have hmul1 : 2 ^ (22 * (q + k_extra) + 3) * A_nat ^ 2 ≤
          2 ^ (22 * (q + k_extra) + 3) * (A_nat + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
      have hmul2 : 1 ≤ 2 ^ (22 * (q + k_extra) + 3) * (A_nat + 1) ^ 2 := Nat.mul_pos hp hsq1
      linarith only [hmul1, hmul2]
    calc Nat.clog 2 (2 ^ (22 * (q + k_extra) + 3) * A_nat ^ 2 + 1)
        ≤ Nat.clog 2 (2 ^ (22 * (q + k_extra) + 4) * (A_nat + 1) ^ 2) :=
          Nat.clog_mono_right 2 hle
      _ ≤ 22 * (q + k_extra) + 4 + 2 * Nat.clog 2 (A_nat + 1) := by
          have := clog_two_mul_le (2 ^ (22 * (q + k_extra) + 4)) ((A_nat + 1) ^ 2)
          rw [clog_two_pow_two] at this
          linarith only [this, clog_two_pow_le (A_nat + 1) 2]
  have hdD_log : Nat.clog 2 (dD + 1) ≤ LLn := by
    refine Nat.clog_mono_right 2 ?_
    have : Nat.clog 2 (n + 1) ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
    dsimp only [dD]; omega
  have hdT_log : Nat.clog 2 (dT + 1) ≤ 6 + LLn := by
    have h1 : n * 22 + 1 ≤ 2 ^ 5 * (n + 2) := by omega
    have h2 : Nat.clog 2 (n * 22 + 1) ≤ 5 + Nat.clog 2 (n + 2) := by
      calc _ ≤ Nat.clog 2 (2 ^ 5 * (n + 2)) := Nat.clog_mono_right 2 h1
        _ ≤ 5 + Nat.clog 2 (n + 2) := by
            have := clog_two_mul_le (2 ^ 5) (n + 2); rw [clog_two_pow_two] at this; exact this
    have h3 : dT + 1 ≤ 2 ^ 3 * (Nat.clog 2 (n + 2) + 2) := by dsimp only [dT]; omega
    calc Nat.clog 2 (dT + 1) ≤ Nat.clog 2 (2 ^ 3 * (Nat.clog 2 (n + 2) + 2)) :=
          Nat.clog_mono_right 2 h3
      _ ≤ 3 + LLn := by
          have := clog_two_mul_le (2 ^ 3) (Nat.clog 2 (n + 2) + 2)
          rw [clog_two_pow_two] at this; exact this
      _ ≤ 6 + LLn := by omega
  have hK_clog : Nat.clog 2 (K + 1) ≤ K + 1 :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by have := @Nat.lt_two_pow_self (K + 1); omega)
  have hKdD : Nat.clog 2 (K * dD + 1) ≤ K + LLn + 2 := by
    have h1 : K * dD + 1 ≤ (K + 1) * (dD + 1) := by
      calc K * dD + 1 ≤ K * dD + K + dD + 1 := by omega
        _ = (K + 1) * (dD + 1) := by ring
    calc _ ≤ Nat.clog 2 ((K + 1) * (dD + 1)) := Nat.clog_mono_right 2 h1
      _ ≤ Nat.clog 2 (K + 1) + Nat.clog 2 (dD + 1) := clog_two_mul_le _ _
      _ ≤ K + LLn + 2 := by linarith only [hK_clog, hdD_log]
  have hKdT : Nat.clog 2 (K * 22 * dT + 1) ≤ K + LLn + 12 := by
    have h1 : K * 22 * dT + 1 ≤ 2 ^ 5 * (K + 1) * (dT + 1) := by
      have h22 : K * 22 * dT ≤ 22 * ((K + 1) * (dT + 1)) := by
        have : K * dT ≤ (K + 1) * (dT + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
        linarith only [this]
      have hpos : 1 ≤ (K + 1) * (dT + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      linarith only [h22, hpos]
    calc _ ≤ Nat.clog 2 (2 ^ 5 * (K + 1) * (dT + 1)) := Nat.clog_mono_right 2 h1
      _ ≤ Nat.clog 2 (2 ^ 5 * (K + 1)) + Nat.clog 2 (dT + 1) := clog_two_mul_le _ _
      _ ≤ 5 + Nat.clog 2 (K + 1) + (6 + LLn) := by
          have := clog_two_mul_le (2 ^ 5) (K + 1); rw [clog_two_pow_two] at this
          linarith only [this, hdT_log]
      _ ≤ K + LLn + 12 := by linarith only [hK_clog]
  have hsum_r : 2 * rD + 2 * rT ≤
      8 * K + 8 * Nat.clog 2 (A_nat + 1) + 46 * (q + k_extra) + 4 * LLn + 60 := by
    have hrD_le : rD ≤ q + 3 + (K + LLn + 2) + 2 * Nat.clog 2 (A_nat + 1) := by
      dsimp only [rD]; exact max_le (by omega) (by linarith only [hKdD])
    have hrT_le : rT ≤ 2 * K + (K + LLn + 12) +
        (22 * (q + k_extra) + 4 + 2 * Nat.clog 2 (A_nat + 1)) + 1 := by
      dsimp only [rT]; exact max_le (by omega) (by linarith only [hKdT, hδT_log])
    linarith only [hrD_le, hrT_le]
  have hM_sq : logM + 10 ≤ (logM + 10) ^ 2 := by nlinarith only []
  have hM100 : 100 ≤ (logM + 10) ^ 2 := by
    have : 10 ≤ logM + 10 := by omega
    nlinarith only [this]
  have hk_mul : k * (1 + 2 * logM + Lw) ≤ 8 * P23 * (logM + 10) ^ 2 * B_term := by
    have h1 : 4 + logM + Lℓ + Lε ≤ (logM + 4) * (S + 1) := by
      have : Lℓ + Lε ≤ S := by dsimp only [S]; omega
      nlinarith only [this]
    have h2 : 1 + 2 * logM + Lw ≤ (2 * logM + 2) * Lw := by nlinarith only [hLw_pos]
    have h3 : (4 + logM + Lℓ + Lε) * (1 + 2 * logM + Lw) ≤
        ((logM + 4) * (2 * logM + 2)) * ((S + 1) * Lw) := by
      have := Nat.mul_le_mul h1 h2; linarith only [this]
    have h4 : (logM + 4) * (2 * logM + 2) ≤ 2 * (logM + 10) ^ 2 := by nlinarith only []
    have h5 : (4 + logM + Lℓ + Lε) * (1 + 2 * logM + Lw) ≤ 4 * (logM + 10) ^ 2 * B_term := by
      calc _ ≤ (2 * (logM + 10) ^ 2) * (2 * B_term) := h3.trans (Nat.mul_le_mul h4 hS1_Lw)
        _ = 4 * (logM + 10) ^ 2 * B_term := by ring
    calc k * (1 + 2 * logM + Lw)
        ≤ (P23 * (4 + logM + Lℓ + Lε)) * (1 + 2 * logM + Lw) := Nat.mul_le_mul_right _ hk_le
      _ = P23 * ((4 + logM + Lℓ + Lε) * (1 + 2 * logM + Lw)) := by ring
      _ ≤ P23 * (4 * (logM + 10) ^ 2 * B_term) := Nat.mul_le_mul_left _ h5
      _ = 4 * (P23 * (logM + 10) ^ 2 * B_term) := by ring
      _ ≤ 8 * (P23 * (logM + 10) ^ 2 * B_term) := Nat.mul_le_mul_right _ (by omega)
      _ = 8 * P23 * (logM + 10) ^ 2 * B_term := by ring
  have hk_B : k ≤ P23 * (logM + 10) * B_term := by
    have h1 : 4 + logM + Lℓ + Lε ≤ (logM + 10) * B_term := by
      have : Lℓ + Lε ≤ B_term := by dsimp only [S] at hS_le_B; omega
      nlinarith only [this, hB1]
    calc k ≤ P23 * (4 + logM + Lℓ + Lε) := hk_le
      _ ≤ P23 * ((logM + 10) * B_term) := Nat.mul_le_mul_left _ h1
      _ = P23 * (logM + 10) * B_term := by ring
  have hK_B : K ≤ 3 * P23 * (logM + 10) ^ 2 * B_term := by
    have hqk : k_extra + 2 * w + q ≤ 2 * B_term := by dsimp only [S] at hS_le_B; omega
    have h1 : P23 * (logM + 10) * B_term ≤ P23 * (logM + 10) ^ 2 * B_term :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM_sq)
    have h2 : 2 * B_term ≤ P23 * (logM + 10) ^ 2 * B_term := by
      have : 2 ≤ P23 * (logM + 10) ^ 2 := by nlinarith only [hP23_pos, hM100]
      exact Nat.mul_le_mul_right _ this
    calc K ≤ 2 * k + (k_extra + 2 * w + q) := by linarith only [hK_le]
      _ ≤ 2 * (P23 * (logM + 10) * B_term) + 2 * B_term := by linarith only [hk_B, hqk]
      _ ≤ 2 * (P23 * (logM + 10) ^ 2 * B_term) + P23 * (logM + 10) ^ 2 * B_term := by
          linarith only [h1, h2]
      _ = 3 * P23 * (logM + 10) ^ 2 * B_term := by ring
  have hA_B : Nat.clog 2 (A_nat + 1) ≤ 9 * P23 * (logM + 10) ^ 2 * B_term := by
    have hrest : 6 + 3 * logM + Lℓ + w + Lε ≤ P23 * (logM + 10) ^ 2 * B_term := by
      have h1 : Lℓ + w + Lε ≤ B_term := by dsimp only [S] at hS_le_B; omega
      have h2 : 6 + 3 * logM + 1 ≤ (logM + 10) ^ 2 := by nlinarith only []
      have h3 : (6 + 3 * logM + 1) * B_term ≤ (logM + 10) ^ 2 * B_term :=
        Nat.mul_le_mul_right _ h2
      have h4 : (logM + 10) ^ 2 * B_term ≤ P23 * (logM + 10) ^ 2 * B_term := by
        have := Nat.mul_le_mul_right ((logM + 10) ^ 2 * B_term) hP23_pos
        linarith only [this]
      nlinarith only [h1, hB1, h3, h4]
    calc Nat.clog 2 (A_nat + 1)
        ≤ (6 + 3 * logM + Lℓ + w + Lε) + k * (1 + 2 * logM + Lw) := by linarith only [hA_log]
      _ ≤ P23 * (logM + 10) ^ 2 * B_term + 8 * P23 * (logM + 10) ^ 2 * B_term := by
          linarith only [hrest, hk_mul]
      _ = 9 * P23 * (logM + 10) ^ 2 * B_term := by ring
  have hLLn_B : LLn ≤ B_term := by dsimp only [B_term]; omega
  have hqk_B : q + k_extra ≤ B_term := by dsimp only [S] at hS_le_B; omega
  have hrest_B : 46 * (q + k_extra) + 4 * LLn + 60 ≤ 2 * P23 * (logM + 10) ^ 2 * B_term := by
    have h1 : 46 * (q + k_extra) + 4 * LLn + 60 ≤ 110 * B_term := by
      linarith only [hqk_B, hLLn_B, hB1]
    have h2 : 110 ≤ 2 * P23 * (logM + 10) ^ 2 := by nlinarith only [hP23_pos, hM100]
    exact h1.trans (Nat.mul_le_mul_right _ h2)
  calc 2 * rD + 2 * rT
      ≤ 8 * K + 8 * Nat.clog 2 (A_nat + 1) + (46 * (q + k_extra) + 4 * LLn + 60) := by
          linarith only [hsum_r]
    _ ≤ 8 * (3 * P23 * (logM + 10) ^ 2 * B_term) + 8 * (9 * P23 * (logM + 10) ^ 2 * B_term) +
          2 * P23 * (logM + 10) ^ 2 * B_term := by linarith only [hK_B, hA_B, hrest_B]
    _ = 98 * P23 * (logM + 10) ^ 2 * B_term := by ring
    _ ≤ 2 ^ 7 * P23 * (logM + 10) ^ 2 * B_term := by
        have h98 : 98 ≤ 2 ^ 7 := by norm_num
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h98))
    _ = (2 ^ 8 * P22 * (logM + 10) ^ 2) * B_term := by
        dsimp only [P23]
        have h78 : 2 ^ 7 * 2 = 2 ^ 8 := by norm_num
        calc 2 ^ 7 * (2 * P22) * (logM + 10) ^ 2 * B_term
            = (2 ^ 7 * 2) * P22 * (logM + 10) ^ 2 * B_term := by ring
          _ = (2 ^ 8 * P22 * (logM + 10) ^ 2) * B_term := by rw [h78]

/-- Explicit parameter packaging and proof of Lemma `lem:sbpnfp` with spill:
for any `n, ℓ_max, w, q, k_extra : ℕ`, finite group `G` (`m := Fintype.card G`), and
`ε ∈ (0, 1 / 2]`, constructs explicit generators `gD : BitString sD → BitString n` and
`gT : BitString sT → BitString n` with explicit seed bound
`sD + sT ≤ (2 ^ 30 * (Nat.clog 2 (m + 2) + 11) ^ 2) *`
`  ((q + k_extra + w + log(ℓ_max + 2) + log(⌈1/ε⌉ + 2)) * log(w + 2) + log log(n + 2) + 1)`
such that `genDist gT` is `δT`-almost `k_extra`-wise `Ber(2^(-22))` with `δT ≤ (2^(-22))^k_extra`,
and `D + T ∧ U_n` `ε`-fools every `(ℓ', w, q)`-block product over `G` with `ℓ' ≤ ℓ_max`. -/
theorem lem_sbpnfp_with_spill {G : Type*} [Group G] [Fintype G]
    (n ℓ_max w q k_extra : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    let m : ℕ := Fintype.card G
    let p : ℝ := (2 : ℝ) ^ (-(22 : ℤ))
    ∃ (sD sT : ℕ) (gD : BitString sD → BitString n) (gT : BitString sT → BitString n) (δT : ℝ),
      sD + sT ≤ (2 ^ 30 * (Nat.clog 2 (m + 2) + 11) ^ 2) *
        ((q + k_extra + w + Nat.clog 2 (ℓ_max + 2) + Nat.clog 2 (Nat.ceil (1 / ε) + 2)) *
          Nat.clog 2 (w + 2) + Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 1) ∧
      IsAlmostKWiseBernoulli k_extra p δT (genDist gT) ∧
      δT ≤ p ^ k_extra ∧
      ∀ (ℓ' : ℕ) (B : BlockProduct n ℓ' w q G), ℓ' ≤ ℓ_max →
        dist ((pmfRestrict (genDist gD) (genDist gT) (uniformBits n)).map B.eval)
          ((uniformBits n).map B.eval) ≤ ε := by
  intro m p
  let t_ε : ℕ := Nat.clog 2 (4 * m * max 1 ℓ_max * Nat.ceil (1 / ε) + 1) + 1
  let k : ℕ := 2 * (2 ^ 22 * t_ε)
  let K : ℕ := max k_extra (2 * (k + w) + q)
  let C_nat : ℕ := 2 * m ^ 2 * max 1 w
  let A_nat : ℕ := 16 * m ^ 3 * max 1 ℓ_max * 2 ^ w * C_nat ^ k * Nat.ceil (1 / ε)
  let δT : ℝ := (2 : ℝ) ^ (-(22 * (q + k_extra) + 3 : ℤ)) / ((A_nat : ℝ) ^ 2)
  let dD : ℕ := max 1 (Nat.clog 2 (n + 1))
  let rD : ℕ := max 1 (q + 2 + Nat.clog 2 (K * dD + 1) + 2 * Nat.clog 2 (A_nat + 1) + 1)
  let dT : ℕ := max 1 (Nat.clog 2 (n * 22 + 1))
  let rT : ℕ := max 1 (2 * K + Nat.clog 2 (K * 22 * dT + 1) +
    Nat.clog 2 (Nat.ceil (1 / δT) + 1) + 1)
  have hm_pos : 1 ≤ m := Fintype.card_pos
  have hceil_pos : 1 ≤ Nat.ceil (1 / ε) := by
    have h1 : (2 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith only [hεhalf]
    have h2 : (2 : ℝ) ≤ (Nat.ceil (1 / ε) : ℝ) := h1.trans (Nat.le_ceil _)
    have h3 : 2 ≤ Nat.ceil (1 / ε) := by exact_mod_cast h2
    omega
  have hC_ge2 : 2 ≤ C_nat := by
    dsimp only [C_nat]
    have h1 : 1 ≤ m ^ 2 := one_le_pow₀ hm_pos
    have h2 : 1 ≤ max 1 w := le_max_left _ _
    nlinarith only [h1, h2]
  have hA_ge16 : 16 ≤ A_nat := by
    dsimp only [A_nat]
    have h1 : 1 ≤ m ^ 3 := one_le_pow₀ hm_pos
    have h2 : 1 ≤ max 1 ℓ_max := le_max_left _ _
    have h3 : 1 ≤ 2 ^ w := one_le_pow₀ (by norm_num)
    have h4 : 1 ≤ C_nat ^ k := one_le_pow₀ (by omega)
    have h5 : 1 ≤ m ^ 3 * max 1 ℓ_max * 2 ^ w * C_nat ^ k * Nat.ceil (1 / ε) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4) hceil_pos
    linarith only [h5]
  have hA_pos : (0 : ℝ) < (A_nat : ℝ) := by exact_mod_cast (by omega : 0 < A_nat)
  have hδT_pos : 0 < δT := by
    dsimp only [δT]
    exact div_pos (zpow_pos (by norm_num) _) (sq_pos_of_pos hA_pos)
  obtain ⟨gD, hgD⟩ := exists_kWiseSmallBias_generator n K rD (le_max_left _ _)
  obtain ⟨gT, hgT⟩ := exists_almostKWiseBernoulli_sharp n K 22 hδT_pos
  have hgT_extra : IsAlmostKWiseBernoulli k_extra p δT (genDist gT) := fun S hSc =>
    hgT S (hSc.trans (le_max_left _ _))
  refine ⟨2 * rD, 2 * rT, gD, gT, δT, ?_, hgT_extra, ?_, ?_⟩
  · have hsb := sbpnfp_seed_arith (m := m) (n := n) (ℓ_max := ℓ_max) (w := w) (q := q)
      (k_extra := k_extra) (P22 := 2 ^ 22) (ε := ε) hm_pos (one_le_pow₀ (by norm_num))
    have hpow30 : 2 ^ 8 * 2 ^ 22 = 2 ^ 30 := (pow_add 2 8 22).symm
    have h11 : Nat.clog 2 (m + 2) + 1 + 10 = Nat.clog 2 (m + 2) + 11 := Nat.add_assoc _ 1 10
    dsimp only at hsb
    rwa [hpow30, h11] at hsb
  · -- `δT ≤ p ^ k_extra`.
    have hp_pow : (2 : ℝ) ^ (-(22 * (q + k_extra) + 3 : ℤ)) ≤ p ^ k_extra := by
      have hp_eq : p ^ k_extra = (2 : ℝ) ^ (-(22 * k_extra : ℤ)) := by
        dsimp only [p]; rw [← zpow_natCast, ← zpow_mul]; congr 1
      rw [hp_eq]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hA2_ge1 : (1 : ℝ) ≤ (A_nat : ℝ) ^ 2 :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ A_nat))
    exact (div_le_self (zpow_nonneg zero_le_two _) hA2_ge1).trans hp_pow
  · -- Forbes-Kelley with spill bound `≤ ε`.
    intro ℓ' B hℓ'_le
    let γD : ℝ := ((K * dD - 1 : ℕ) : ℝ) / (2 : ℝ) ^ rD
    have hγD_nn : 0 ≤ γD := by positivity
    have hp0 : 0 < p := zpow_pos (by norm_num) _
    have hp_half : p ≤ 1 / 2 := by
      dsimp only [p]
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℤ)) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hγ_main : (2 : ℝ) ^ (q + 1) * γD ≤ 1 / (2 * (A_nat : ℝ) ^ 2) := by
      have hkd : ((K * dD - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (K * dD + 1) := by
        have h1 : K * dD - 1 ≤ K * dD + 1 := by omega
        have h2 : K * dD + 1 ≤ 2 ^ Nat.clog 2 (K * dD + 1) := Nat.le_pow_clog (by norm_num) _
        exact_mod_cast h1.trans h2
      have hA_le : (A_nat : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (A_nat + 1) := by
        have h1 : A_nat + 1 ≤ 2 ^ Nat.clog 2 (A_nat + 1) := Nat.le_pow_clog (by norm_num) _
        exact_mod_cast (show A_nat ≤ 2 ^ Nat.clog 2 (A_nat + 1) by omega)
      have hA2_le : (A_nat : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * Nat.clog 2 (A_nat + 1)) := by
        rw [mul_comm, pow_mul]
        exact pow_le_pow_left₀ hA_pos.le hA_le 2
      have hrD_ge : q + 2 + Nat.clog 2 (K * dD + 1) + 2 * Nat.clog 2 (A_nat + 1) ≤ rD := by
        dsimp only [rD]; exact le_trans (by omega) (le_max_right _ _)
      have h2rD : (2 : ℝ) ^ (q + 2 + Nat.clog 2 (K * dD + 1) + 2 * Nat.clog 2 (A_nat + 1)) ≤
          (2 : ℝ) ^ rD := pow_le_pow_right₀ (by norm_num) hrD_ge
      dsimp only [γD]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      calc (2 : ℝ) ^ (q + 1) * ((K * dD - 1 : ℕ) : ℝ) * (2 * (A_nat : ℝ) ^ 2)
          ≤ (2 : ℝ) ^ (q + 1) * (2 : ℝ) ^ Nat.clog 2 (K * dD + 1) *
              (2 * (2 : ℝ) ^ (2 * Nat.clog 2 (A_nat + 1))) := by gcongr
        _ = (2 : ℝ) ^ (q + 2 + Nat.clog 2 (K * dD + 1) + 2 * Nat.clog 2 (A_nat + 1)) := by
            have hpow : (2 : ℝ) ^ (q + 1) * 2 = (2 : ℝ) ^ (q + 2) := (pow_succ (2 : ℝ) (q + 1)).symm
            calc (2 : ℝ) ^ (q + 1) * (2 : ℝ) ^ Nat.clog 2 (K * dD + 1) *
                    (2 * (2 : ℝ) ^ (2 * Nat.clog 2 (A_nat + 1)))
                = ((2 : ℝ) ^ (q + 1) * 2) * (2 : ℝ) ^ Nat.clog 2 (K * dD + 1) *
                    (2 : ℝ) ^ (2 * Nat.clog 2 (A_nat + 1)) := by ring
              _ = (2 : ℝ) ^ (q + 2) * (2 : ℝ) ^ Nat.clog 2 (K * dD + 1) *
                    (2 : ℝ) ^ (2 * Nat.clog 2 (A_nat + 1)) := by rw [hpow]
              _ = _ := by rw [← pow_add, ← pow_add]
        _ ≤ 1 * (2 : ℝ) ^ rD := by rw [one_mul]; exact h2rD
    have hδ_main : 4 * δT / p ^ q ≤ 1 / (2 * (A_nat : ℝ) ^ 2) := by
      have hpq : p ^ q = (2 : ℝ) ^ (-(22 * q : ℤ)) := by
        dsimp only [p]; rw [← zpow_natCast, ← zpow_mul]; congr 1
      dsimp only [δT]
      rw [hpq, mul_div_assoc', div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpow : (2 : ℝ) ^ (-(22 * (q + k_extra) + 3 : ℤ)) * 8 ≤ (2 : ℝ) ^ (-(22 * q : ℤ)) := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hmul : 4 * (2 : ℝ) ^ (-(22 * (q + k_extra) + 3 : ℤ)) * (2 * (A_nat : ℝ) ^ 2) =
          (2 : ℝ) ^ (-(22 * (q + k_extra) + 3 : ℤ)) * 8 * (A_nat : ℝ) ^ 2 := by ring
      rw [hmul, one_mul, mul_comm ((A_nat : ℝ) ^ 2)]
      exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    have hA_ge_inv : 16 * (m : ℝ) ^ 3 * (max 1 ℓ_max : ℝ) * (2 : ℝ) ^ w * (C_nat : ℝ) ^ k / ε ≤
        (A_nat : ℝ) := by
      have hceil_ge : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      have hcast : (A_nat : ℝ) =
          16 * (m : ℝ) ^ 3 * (max 1 ℓ_max : ℝ) * (2 : ℝ) ^ w * (C_nat : ℝ) ^ k *
            (Nat.ceil (1 / ε) : ℝ) := by
        dsimp only [A_nat]; push_cast; ring
      rw [hcast, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hceil_ge (by positivity)
    have hγ_small : (2 : ℝ) ^ q * γD ≤ 1 / 4 := by
      have h1 : (2 : ℝ) ^ q * γD ≤ (2 : ℝ) ^ (q + 1) * γD :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ q)) hγD_nn
      have h2 : (1 : ℝ) / (2 * (A_nat : ℝ) ^ 2) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (16 : ℝ) ≤ (A_nat : ℝ) := by exact_mod_cast hA_ge16
        nlinarith only [this]
      exact h1.trans (hγ_main.trans h2)
    have hδ_small : 4 * δT ≤ p ^ q := by
      have h1 : 4 * δT / p ^ q ≤ 1 := hδ_main.trans (by
        rw [div_le_one (by positivity)]
        have : (16 : ℝ) ≤ (A_nat : ℝ) := by exact_mod_cast hA_ge16
        nlinarith only [this])
      exact (div_le_one (pow_pos hp0 q)).mp h1
    have hK_ge : 2 * (k + w) + q ≤ K := le_max_right _ _
    have hD_sub : IsKWiseSmallBias (2 * (k + w) + q) γD (genDist gD) := fun S hSne hSc =>
      hgD S hSne (hSc.trans hK_ge)
    have hT_sub : IsAlmostKWiseBernoulli (2 * (k + w) + q) p δT (genDist gT) := fun S hSc =>
      hgT S (hSc.trans hK_ge)
    have hFK := forbes_kelley_block_product_with_spill B k hp0 hp_half hγD_nn hδT_pos.le
      hγ_small hδ_small hD_sub hT_sub
    dsimp only at hFK
    have hC_eq : 2 * (Fintype.card G : ℝ) ^ 2 * ((max 1 w : ℕ) : ℝ) = (C_nat : ℝ) := by
      dsimp only [C_nat, m]; push_cast; ring
    have hmax1w : (max 1 (w : ℝ)) = ((max 1 w : ℕ) : ℝ) := by push_cast; rfl
    rw [hmax1w, hC_eq] at hFK
    have hterm1 : (2 : ℝ) ^ q * γD ≤ ε / 4 := by
      have h1 : (2 : ℝ) ^ q * γD ≤ 1 / (2 * (A_nat : ℝ) ^ 2) :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ q)) hγD_nn).trans
          hγ_main
      have hA_inv : 16 / ε ≤ (A_nat : ℝ) := by
        refine le_trans ?_ hA_ge_inv
        rw [div_le_div_iff_of_pos_right hε0]
        have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hm_pos)
        have h2 : (1 : ℝ) ≤ (max 1 ℓ_max : ℝ) := by exact_mod_cast (le_max_left 1 ℓ_max)
        have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ w := one_le_pow₀ (by norm_num)
        have h4 : (1 : ℝ) ≤ (C_nat : ℝ) ^ k :=
          one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ C_nat))
        have hprod : (1 : ℝ) ≤ (m : ℝ) ^ 3 * (max 1 ℓ_max : ℝ) * (2 : ℝ) ^ w * (C_nat : ℝ) ^ k := by
          calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
            _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul h1 h2 zero_le_one (by positivity))
                h3 zero_le_one (by positivity)) h4 zero_le_one (by positivity)
        linarith only [hprod]
      refine h1.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hA1 : (1 : ℝ) ≤ (A_nat : ℝ) := by exact_mod_cast (by omega : 1 ≤ A_nat)
      have hAε : 16 ≤ ε * (A_nat : ℝ) := by
        have := (div_le_iff₀ hε0).mp hA_inv; linarith only [this]
      nlinarith only [hA1, hAε, hA_pos]
    have hterm2 : (Fintype.card G : ℝ) *
        (2 * (Fintype.card G : ℝ) * ((2 : ℝ) ^ (q + 1) * γD) * (2 * (C_nat : ℝ)) ^ k) ≤ ε / 4 := by
      have h2C_le : (2 * (C_nat : ℝ)) ^ k ≤ (C_nat : ℝ) ^ (2 * k) := by
        rw [mul_pow, two_mul, pow_add]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ zero_le_two (by exact_mod_cast hC_ge2) k) (by positivity)
      have hA_lo2 : 16 * (m : ℝ) * (C_nat : ℝ) ^ k / ε ≤ (A_nat : ℝ) := by
        refine le_trans ?_ hA_ge_inv
        rw [div_le_div_iff_of_pos_right hε0]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        have hm3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by nlinarith only [hm1, sq_nonneg ((m : ℝ) - 1)]
        have h2 : (1 : ℝ) ≤ (max 1 ℓ_max : ℝ) := by exact_mod_cast (le_max_left 1 ℓ_max)
        have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ w := one_le_pow₀ (by norm_num)
        have hprod : (m : ℝ) ≤ (m : ℝ) ^ 3 * (max 1 ℓ_max : ℝ) * (2 : ℝ) ^ w := by
          calc (m : ℝ) ≤ (m : ℝ) ^ 3 * 1 * 1 := by linarith only [hm3]
            _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3
                zero_le_one (by positivity)
        have hCk : 0 ≤ (C_nat : ℝ) ^ k := by positivity
        have hmul := mul_le_mul_of_nonneg_right hprod hCk
        linarith only [hmul]
      have hA2_lo : (16 * (m : ℝ) * (C_nat : ℝ) ^ k / ε) ^ 2 ≤ (A_nat : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hA_lo2 2
      calc (Fintype.card G : ℝ) *
              (2 * (Fintype.card G : ℝ) * ((2 : ℝ) ^ (q + 1) * γD) * (2 * (C_nat : ℝ)) ^ k)
          ≤ (m : ℝ) * (2 * (m : ℝ) * (1 / (2 * (A_nat : ℝ) ^ 2)) * (C_nat : ℝ) ^ (2 * k)) := by
            have : (Fintype.card G : ℝ) = (m : ℝ) := rfl
            rw [this]; gcongr
        _ = (m : ℝ) ^ 2 * (C_nat : ℝ) ^ (2 * k) / (A_nat : ℝ) ^ 2 := by ring
        _ ≤ ε ^ 2 / 256 := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hA_pos) (by norm_num)]
            have hsq : 256 * (m : ℝ) ^ 2 * (C_nat : ℝ) ^ (2 * k) / ε ^ 2 ≤ (A_nat : ℝ) ^ 2 := by
              have : (16 * (m : ℝ) * (C_nat : ℝ) ^ k / ε) ^ 2 =
                  256 * (m : ℝ) ^ 2 * (C_nat : ℝ) ^ (2 * k) / ε ^ 2 := by
                rw [div_pow, mul_pow, mul_pow, ← pow_mul, mul_comm k 2]; norm_num
              rwa [← this]
            have h := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hsq
            linarith only [h]
        _ ≤ ε / 4 := by nlinarith only [hε0, hεhalf]
    have hterm3 : (Fintype.card G : ℝ) * ((ℓ' : ℝ) * (1 - p) ^ ((k : ℝ) / 2)) ≤ ε / 4 := by
      have hk_half : (k : ℝ) / 2 = ((2 ^ 22 * t_ε : ℕ) : ℝ) := by
        have hk_eq : k = 2 * (2 ^ 22 * t_ε) := rfl
        rw [hk_eq, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num)]
      have h1p_nn : 0 ≤ 1 - p := sub_nonneg.mpr (hp_half.trans (by norm_num))
      have hrpow : (1 - p) ^ ((k : ℝ) / 2) = ((1 - p) ^ (2 ^ 22)) ^ t_ε := by
        rw [hk_half, Real.rpow_natCast, pow_mul]
      have hbase : (1 - p) ^ (2 ^ 22) ≤ 1 / 2 := by
        have h1 : 1 - p ≤ Real.exp (-p) := by linarith only [Real.add_one_le_exp (-p)]
        have h2 : (1 - p) ^ (2 ^ 22) ≤ Real.exp (-1) := by
          calc (1 - p) ^ (2 ^ 22) ≤ (Real.exp (-p)) ^ (2 ^ 22) := pow_le_pow_left₀ h1p_nn h1 _
            _ = Real.exp (-(((2 ^ 22 : ℕ) : ℝ) * p)) := by
                rw [← Real.exp_nat_mul, mul_neg]
            _ = Real.exp (-1) := by
                dsimp only [p]
                have h22 : ((2 ^ 22 : ℕ) : ℝ) * (2 : ℝ) ^ (-(22 : ℤ)) = 1 :=
                  cast_two_pow_mul_zpow_neg 22
                rw [h22]
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        have hexp_half : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2e
        exact h2.trans hexp_half
      have hpow_te : ((1 - p) ^ (2 ^ 22)) ^ t_ε ≤ (1 / 2 : ℝ) ^ t_ε :=
        pow_le_pow_left₀ (pow_nonneg h1p_nn _) hbase t_ε
      have hte_le : (1 / 2 : ℝ) ^ t_ε ≤ ε / (4 * (m : ℝ) * (max 1 ℓ_max : ℝ)) := by
        have hclog : 4 * m * max 1 ℓ_max * Nat.ceil (1 / ε) + 1 ≤ 2 ^ t_ε := by
          have h1 := Nat.le_pow_clog (by norm_num : 1 < 2)
            (4 * m * max 1 ℓ_max * Nat.ceil (1 / ε) + 1)
          have h2 : 2 ^ Nat.clog 2 (4 * m * max 1 ℓ_max * Nat.ceil (1 / ε) + 1) ≤ 2 ^ t_ε :=
            Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
          exact h1.trans h2
        have hinv : 4 * (m : ℝ) * (max 1 ℓ_max : ℝ) * (1 / ε) ≤ (2 : ℝ) ^ t_ε := by
          have hceil_ge : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
          have hcast : (4 * m * max 1 ℓ_max * Nat.ceil (1 / ε) : ℝ) ≤ (2 : ℝ) ^ t_ε := by
            exact_mod_cast (show 4 * m * max 1 ℓ_max * Nat.ceil (1 / ε) ≤ 2 ^ t_ε by omega)
          calc 4 * (m : ℝ) * (max 1 ℓ_max : ℝ) * (1 / ε)
              ≤ 4 * (m : ℝ) * (max 1 ℓ_max : ℝ) * (Nat.ceil (1 / ε) : ℝ) := by gcongr
            _ ≤ (2 : ℝ) ^ t_ε := by simpa [Nat.cast_mul] using hcast
        have hden : (0 : ℝ) < 4 * (m : ℝ) * (max 1 ℓ_max : ℝ) := by positivity
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ t_ε := pow_pos zero_lt_two t_ε
        rw [one_div, inv_pow, inv_le_iff_one_le_mul₀ h2pos, div_mul_eq_mul_div, one_le_div hden]
        have hmul : 4 * (m : ℝ) * (max 1 ℓ_max : ℝ) / ε ≤ (2 : ℝ) ^ t_ε := by
          simpa [div_eq_mul_inv] using hinv
        have hmul' := (div_le_iff₀ hε0).mp hmul
        linarith only [hmul']
      have hℓ'_max : (ℓ' : ℝ) ≤ (max 1 ℓ_max : ℝ) := by
        exact_mod_cast hℓ'_le.trans (le_max_right 1 ℓ_max)
      calc (Fintype.card G : ℝ) * ((ℓ' : ℝ) * (1 - p) ^ ((k : ℝ) / 2))
          ≤ (m : ℝ) * ((max 1 ℓ_max : ℝ) * (ε / (4 * (m : ℝ) * (max 1 ℓ_max : ℝ)))) := by
            have : (Fintype.card G : ℝ) = (m : ℝ) := rfl
            rw [this, hrpow]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul hℓ'_max (hpow_te.trans hte_le) (by positivity) (by positivity))
              (by positivity)
        _ = ε / 4 := by
            have hm_ne : (m : ℝ) ≠ 0 := by positivity
            have hℓ_ne : (max 1 ℓ_max : ℝ) ≠ 0 := by positivity
            field_simp [hm_ne, hℓ_ne]
    have hterm4 : (Fintype.card G : ℝ) *
        ((ℓ' : ℝ) * (4 * (Fintype.card G : ℝ) ^ 2 * (2 : ℝ) ^ w * (C_nat : ℝ) ^ k *
          Real.sqrt ((2 : ℝ) ^ (q + 1) * γD + 4 * δT / p ^ q))) ≤ ε / 4 := by
      have hsqrt : Real.sqrt ((2 : ℝ) ^ (q + 1) * γD + 4 * δT / p ^ q) ≤ 1 / (A_nat : ℝ) := by
        have hhalf : (1 : ℝ) / (2 * (A_nat : ℝ) ^ 2) + 1 / (2 * (A_nat : ℝ) ^ 2) =
            1 / (A_nat : ℝ) ^ 2 := by ring
        have hsum : (2 : ℝ) ^ (q + 1) * γD + 4 * δT / p ^ q ≤ 1 / (A_nat : ℝ) ^ 2 := by
          linarith only [hγ_main, hδ_main, hhalf]
        calc Real.sqrt ((2 : ℝ) ^ (q + 1) * γD + 4 * δT / p ^ q)
            ≤ Real.sqrt (1 / (A_nat : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum
          _ = 1 / (A_nat : ℝ) := by
              rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hA_pos.le]
      have hℓ'_max : (ℓ' : ℝ) ≤ (max 1 ℓ_max : ℝ) := by
        exact_mod_cast hℓ'_le.trans (le_max_right 1 ℓ_max)
      calc (Fintype.card G : ℝ) *
              ((ℓ' : ℝ) * (4 * (Fintype.card G : ℝ) ^ 2 * (2 : ℝ) ^ w * (C_nat : ℝ) ^ k *
                Real.sqrt ((2 : ℝ) ^ (q + 1) * γD + 4 * δT / p ^ q)))
          ≤ (m : ℝ) * ((max 1 ℓ_max : ℝ) * (4 * (m : ℝ) ^ 2 * (2 : ℝ) ^ w * (C_nat : ℝ) ^ k *
              (1 / (A_nat : ℝ)))) := by
            have : (Fintype.card G : ℝ) = (m : ℝ) := rfl
            rw [this]; gcongr
        _ = (16 * (m : ℝ) ^ 3 * (max 1 ℓ_max : ℝ) * (2 : ℝ) ^ w * (C_nat : ℝ) ^ k) /
              (4 * (A_nat : ℝ)) := by ring
        _ ≤ ε / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have h := (div_le_iff₀ hε0).mp hA_ge_inv
            linarith only [h]
    have hsplit : (Fintype.card G : ℝ) *
        (2 * (Fintype.card G : ℝ) * ((2 : ℝ) ^ (q + 1) * γD) * (2 * (C_nat : ℝ)) ^ k +
          (ℓ' : ℝ) * ((1 - p) ^ ((k : ℝ) / 2) +
            4 * (Fintype.card G : ℝ) ^ 2 * (2 : ℝ) ^ w * (C_nat : ℝ) ^ k *
              Real.sqrt ((2 : ℝ) ^ (q + 1) * γD + 4 * δT / p ^ q))) =
        (Fintype.card G : ℝ) *
          (2 * (Fintype.card G : ℝ) * ((2 : ℝ) ^ (q + 1) * γD) * (2 * (C_nat : ℝ)) ^ k) +
        (Fintype.card G : ℝ) * ((ℓ' : ℝ) * (1 - p) ^ ((k : ℝ) / 2)) +
        (Fintype.card G : ℝ) *
          ((ℓ' : ℝ) * (4 * (Fintype.card G : ℝ) ^ 2 * (2 : ℝ) ^ w * (C_nat : ℝ) ^ k *
            Real.sqrt ((2 : ℝ) ^ (q + 1) * γD + 4 * δT / p ^ q))) := by
      rw [mul_add, mul_add (ℓ' : ℝ), mul_add, add_assoc]
    have hsum4 : (2 : ℝ) ^ q * γD +
        ((Fintype.card G : ℝ) *
            (2 * (Fintype.card G : ℝ) * ((2 : ℝ) ^ (q + 1) * γD) * (2 * (C_nat : ℝ)) ^ k) +
          (Fintype.card G : ℝ) * ((ℓ' : ℝ) * (1 - p) ^ ((k : ℝ) / 2)) +
          (Fintype.card G : ℝ) *
            ((ℓ' : ℝ) * (4 * (Fintype.card G : ℝ) ^ 2 * (2 : ℝ) ^ w * (C_nat : ℝ) ^ k *
              Real.sqrt ((2 : ℝ) ^ (q + 1) * γD + 4 * δT / p ^ q)))) ≤ ε := by
      calc _ ≤ ε / 4 + (ε / 4 + ε / 4 + ε / 4) :=
            add_le_add hterm1 (add_le_add (add_le_add hterm2 hterm3) hterm4)
        _ = ε := by ring
    exact hFK.trans (by rw [hsplit]; exact hsum4)

/-- **Lemma `lem:sbpnfp` (small-`p` variant, `p = 2^(-22)`)**:
for any finite group `G` and `ε ∈ (0, 1 / 2]`, there exist explicit generators `gD, gT` whose
distributions satisfy `D + T ∧ U_n` `ε`-fooling every `(ℓ, w, 0)`-block product over `G`, with
seed length `O_m((w + log(ℓ / ε)) * log(w + 2) + log log n)`. -/
theorem lem_sbpnfp_small_p {G : Type*} [Group G] [Fintype G] :
    ∃ c_G : ℕ, ∀ (n ℓ w : ℕ) {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
      ∃ (sD sT : ℕ) (gD : BitString sD → BitString n) (gT : BitString sT → BitString n),
        sD + sT ≤ c_G * ((w + Nat.clog 2 (ℓ + 2) + Nat.clog 2 (Nat.ceil (1 / ε) + 2)) *
          Nat.clog 2 (w + 2) + Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 1) ∧
        ∀ B : BlockProduct n ℓ w 0 G,
          dist ((pmfRestrict (genDist gD) (genDist gT) (uniformBits n)).map B.eval)
            ((uniformBits n).map B.eval) ≤ ε := by
  refine ⟨2 ^ 30 * (Nat.clog 2 (Fintype.card G + 2) + 11) ^ 2, fun n ℓ w ε hε0 hεhalf => ?_⟩
  obtain ⟨sD, sT, gD, gT, _, hs_le, _, _, hfool⟩ :=
    lem_sbpnfp_with_spill (G := G) n ℓ w 0 0 hε0 hεhalf
  exact ⟨sD, sT, gD, gT, by simpa using hs_le, fun B => hfool ℓ B (le_refl ℓ)⟩

end Papers.arxiv_2506_01832
