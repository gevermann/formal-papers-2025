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
public import Papers.arxiv_2506_01832.ForbesKelley
public import Papers.arxiv_2506_01832.SmallBiasTools
public import Papers.arxiv_2506_01832.ViolaPoly
public import Papers.arxiv_2506_01832.PGroupsPoly
public import Papers.arxiv_2506_01832.PGroupsHash
public import Mathlib.Data.ZMod.Basic
import Cslib.Probability.StatisticalDistance
import CslibFrontier.Probability.SmallBias
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spill-conditioning lemma for finite `p`-groups

This module proves `pGroup_xor_poly_fools_with_spill`, extending the `p`-group XOR-plus-noise
analysis to `(ℓ, 1, q)`-block products with arbitrary spill via `claim_bias_conditioning` and
`smallBiasModP_conditioning`.
-/

public section

namespace Papers.arxiv_2506_01832

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators Cslib.Probability.PMF

/-! ### Auxiliary product/restriction equivalences -/

private def piFinSuccEquiv (α : Type*) (d : ℕ) : α × (Fin d → α) ≃ (Fin (d + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun t => f t.succ)
  left_inv _ := Prod.ext rfl (funext fun _ => rfl)
  right_inv _ := funext fun t => Fin.cases rfl (fun _ => rfl) t

private lemma uniformBits_map_restrict_eq {n : ℕ} (S : Finset (Fin n)) :
    (uniformBits n).map S.restrict = PMF.uniformOfFintype (S → Bool) := by
  classical
  ext s0
  simp only [uniformBits_eq_uniformOfFintype, PMF.map_apply, PMF.uniformOfFintype_apply,
    tsum_fintype]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  let eFib : {x : BitString n // s0 = S.restrict x} ≃ ({i : Fin n // i ∉ S} → Bool) :=
    { toFun := fun x i => x.1 i.1
      invFun := fun u => ⟨fun i => if h : i ∈ S then s0 ⟨i, h⟩ else u ⟨i, h⟩,
        by funext ⟨i, hi⟩; simp [Finset.restrict, hi]⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext; funext i
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceDIte]; exact congrFun hx ⟨i, hi⟩
        · simp [hi]
      right_inv := fun u => by funext ⟨i, hi⟩; simp [hi] }
  have hcard : (Finset.univ.filter fun x : BitString n => s0 = S.restrict x).card =
      2 ^ (n - S.card) := by
    have hcompl : (Finset.univ.filter fun i : Fin n => i ∉ S).card = n - S.card := by
      have h1 : (Finset.univ.filter fun i : Fin n => i ∉ S) = Finset.univ \ S := by
        ext i; simp
      rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have := Fintype.card_congr eFib
    rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype,
      hcompl] at this
    exact this
  rw [hcard]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe]
  have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hpow : (2 : ENNReal) ^ n = (2 : ENNReal) ^ (n - S.card) * (2 : ENNReal) ^ S.card := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have h1 : ((2 ^ (n - S.card) : ℕ) : ENNReal) = (2 : ENNReal) ^ (n - S.card) := by push_cast; rfl
  have h2 : ((2 ^ n : ℕ) : ENNReal) = (2 : ENNReal) ^ n := by push_cast; rfl
  have h3 : ((2 ^ S.card : ℕ) : ENNReal) = (2 : ENNReal) ^ S.card := by push_cast; rfl
  rw [h1, h2, h3, hpow, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)),
    ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]

/-! ### Corollary `cor:prg-p-groups` (Section 8.1: fooling `(ℓ, 1, q)`-products with spill) -/

/-- Conditioning a product of independent `γ'`-biased `X` and `Ddeg` copies of `δ'`-biased `Y`
fools every `(ℓ, 1, q)`-block product with spill over a finite `p`-group `G`. -/
theorem pGroup_xor_poly_fools_with_spill {p k : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Fintype G]
    (hcard : Fintype.card G = p ^ k) (n ℓ q : ℕ) {ε : ℝ} (hε : 0 < ε)
    {X : PMF (BitString n)} {Y : PMF (Fin n → ZMod p)}
    {γ δ : ℝ} (hγ0 : 0 ≤ γ) (hδ0 : 0 ≤ δ)
    (hX : IsSmallBias γ X) (hY : IsSmallBiasModP δ Y)
    (hγ_spill : Real.sqrt ((2 : ℝ) ^ q) * γ ≤ ε / 2)
    (hγ_cond : (2 : ℝ) ^ (q + 1) * γ ≤
      (ε / 4 / (16 * (Fintype.card G : ℝ) ^ 3 * ((ℓ : ℝ) + 1) *
        (2 * (2 * (Fintype.card G : ℝ) ^ 2)) ^
          (p * Nat.ceil (Real.log (4 * (Fintype.card G : ℝ) * ((ℓ : ℝ) + 1) / (ε / 4)) + 1)))) ^ 2)
    (hδ_cond1 : (p : ℝ) ^ (q + 1) * δ ≤ 1)
    (hδ_cond : 2 * Real.sqrt ((p : ℝ) ^ k) *
      ((p : ℝ) ^ (q + 1) * δ) ^ ((2 : ℝ) ^ (-(((p - 1) * pGroupPolyDeg p k - 1 : ℕ) : ℤ))) ≤ ε / 4)
    (B : BlockProduct n ℓ 1 q G) :
    let Ddeg := (p - 1) * pGroupPolyDeg p k
    let Z : PMF (BitString n) := (pmfSumModP Ddeg Y).map projModPToBits
    FoolsFn (pmfXor X Z) ε B.eval := by
  classical
  intro Ddeg Z
  simp only [foolsFn_iff]
  have hp : p.Prime := Fact.out
  let S : Finset (Fin n) := B.spill
  have hScard : S.card ≤ q := B.card_spill
  let fixEval (s0 : S → Bool) (x : BitString n) : G :=
    B.spillPrefix s0 *
      ((List.finRange ℓ).map fun i =>
        B.blockFn i ((B.blocks i).restrict x) * B.spillAfter i s0).prod
  let wX (a0 : S → Bool) : ℝ := ∑ x : BitString n with S.restrict x = a0, (X x).toReal
  let wY (a : S → ZMod p) : ℝ := ∑ y : Fin n → ZMod p with S.restrict y = a, (Y y).toReal
  have hex_padX : ∀ a0 : S → Bool, 0 < wX a0 →
      ∃ X' : PMF (BitString n),
        IsSmallBias ((2 : ℝ) ^ (q + 1) * γ) X' ∧
        ∀ (f : BitString n → G), (∀ x₁ x₂, (∀ i ∉ S, x₁ i = x₂ i) → f x₁ = f x₂) →
          ∀ g : G, (wX a0) * ((X'.map f) g).toReal =
            ∑ x : BitString n with S.restrict x = a0, (X x).toReal * if g = f x then 1 else 0 := by
    intro a0 hwX
    let pFun (x : BitString n) : ENNReal :=
      ENNReal.ofReal ((∑ x' : BitString n with S.restrict x' = a0 ∧ ∀ i ∉ S, x' i = x i,
        (X x').toReal) / (wX a0 * (2 : ℝ) ^ S.card))
    have hsum1 : ∑ x : BitString n, pFun x = 1 := by
      have hterm_nn : ∀ x : BitString n,
          0 ≤ (∑ x' : BitString n with S.restrict x' = a0 ∧ ∀ i ∉ S, x' i = x i,
            (X x').toReal) / (wX a0 * (2 : ℝ) ^ S.card) := fun _ =>
        div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (by positivity)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hterm_nn x)]
      have hreal : (∑ x : BitString n,
          (∑ x' : BitString n with S.restrict x' = a0 ∧ ∀ i ∉ S, x' i = x i,
            (X x').toReal) / (wX a0 * (2 : ℝ) ^ S.card)) = 1 := by
        rw [← Finset.sum_div]
        have hswap : (∑ x : BitString n,
            ∑ x' : BitString n with S.restrict x' = a0 ∧ ∀ i ∉ S, x' i = x i, (X x').toReal) =
            wX a0 * (2 : ℝ) ^ S.card := by
          trans ∑ x' : BitString n with S.restrict x' = a0,
              (X x').toReal * ((Finset.univ.filter fun x : BitString n => ∀ i ∉ S, x' i =
                x i).card : ℝ)
          · simp only [Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x' _ => ?_
            by_cases ha : S.restrict x' = a0
            · simp only [ha, true_and, ↓reduceIte]
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            · simp [ha]
          · have hcnt : ∀ x' : BitString n,
                (Finset.univ.filter fun x : BitString n => ∀ i ∉ S, x' i = x i).card =
                  2 ^ S.card := by
              intro x'
              let eS : {x : BitString n // ∀ i ∉ S, x' i = x i} ≃ (S → Bool) :=
                { toFun := fun x i => x.1 i.1
                  invFun := fun u => ⟨fun i => if h : i ∈ S then u ⟨i, h⟩ else x' i,
                    fun i hi => by simp [hi]⟩
                  left_inv := fun ⟨x, hx⟩ => by
                    apply Subtype.ext; funext i
                    by_cases hi : i ∈ S
                    · simp [hi]
                    · simp [hi, hx i hi]
                  right_inv := fun u => by funext ⟨i, hi⟩; simp [hi] }
              have := Fintype.card_congr eS
              simpa [Fintype.card_subtype, Fintype.card_fun, Fintype.card_bool] using this
            simp only [hcnt, Nat.cast_pow, Nat.cast_ofNat, ← Finset.sum_mul, wX]
        rw [hswap, div_self (by positivity)]
      rw [hreal, ENNReal.ofReal_one]
    let X' : PMF (BitString n) := ⟨pFun, hsum1 ▸ hasSum_fintype pFun⟩
    have hX'_apply : ∀ x, X' x = pFun x := fun _ => rfl
    refine ⟨X', ?_, ?_⟩
    · intro T hT
      by_cases hdisj : Disjoint T S
      · have hbias_eq : Cslib.BitString.bias X' T =
            (∑ x' : BitString n with S.restrict x' = a0, (X x').toReal * chi ℝ T x') / wX a0 := by
          simp only [Cslib.BitString.bias, hX'_apply, pFun]
          have hterm_nn : ∀ x : BitString n,
              0 ≤ (∑ x' : BitString n with S.restrict x' = a0 ∧ ∀ i ∉ S, x' i = x i,
                (X x').toReal) / (wX a0 * (2 : ℝ) ^ S.card) := fun _ =>
            div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (by positivity)
          have h1 : ∀ x : BitString n,
              (ENNReal.ofReal ((∑ x' : BitString n with S.restrict x' = a0 ∧ ∀ i ∉ S, x' i = x i,
                (X x').toReal) / (wX a0 * (2 : ℝ) ^ S.card))).toReal * chi ℝ T x =
              (∑ x' : BitString n with S.restrict x' = a0 ∧ ∀ i ∉ S, x' i = x i,
                (X x').toReal * chi ℝ T x') / (wX a0 * (2 : ℝ) ^ S.card) := by
            intro x
            rw [ENNReal.toReal_ofReal (hterm_nn x), div_mul_eq_mul_div, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun x' hx' => ?_
            have hagree : ∀ i ∉ S, x' i = x i := (Finset.mem_filter.mp hx').2.2
            have hchi : chi ℝ T x = chi ℝ T x' := by
              simp only [chi]
              refine Finset.prod_congr rfl fun i hi => ?_
              have hiS : i ∉ S := Finset.disjoint_left.mp hdisj hi
              rw [hagree i hiS]
            rw [hchi]
          simp only [h1, ← Finset.sum_div]
          have hswap : (∑ x : BitString n,
              ∑ x' : BitString n with S.restrict x' = a0 ∧ ∀ i ∉ S, x' i = x i,
                (X x').toReal * chi ℝ T x') =
              (∑ x' : BitString n with S.restrict x' = a0, (X x').toReal * chi ℝ T x') *
                (2 : ℝ) ^ S.card := by
            simp only [Finset.sum_filter]
            rw [Finset.sum_comm, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x' _ => ?_
            by_cases ha : S.restrict x' = a0
            · simp only [ha, true_and, ↓reduceIte]
              have hcnt : (Finset.univ.filter fun x : BitString n => ∀ i ∉ S, x' i = x i).card =
                  2 ^ S.card := by
                let eS : {x : BitString n // ∀ i ∉ S, x' i = x i} ≃ (S → Bool) :=
                  { toFun := fun x i => x.1 i.1
                    invFun := fun u => ⟨fun i => if h : i ∈ S then u ⟨i, h⟩ else x' i,
                      fun i hi => by simp [hi]⟩
                    left_inv := fun ⟨x, hx⟩ => by
                      apply Subtype.ext; funext i
                      by_cases hi : i ∈ S <;> simp [hi, hx]
                    right_inv := fun u => by funext ⟨i, hi⟩; simp [hi] }
                simpa [Fintype.card_subtype, Fintype.card_fun, Fintype.card_bool] using
                  Fintype.card_congr eS
              rw [← Finset.sum_filter, Finset.sum_const, hcnt, nsmul_eq_mul, mul_comm,
                Nat.cast_pow, Nat.cast_ofNat]
            · simp [ha]
          rw [hswap, mul_div_mul_right _ _ (by positivity)]
        rw [hbias_eq, abs_div, abs_of_pos hwX, div_le_iff₀ hwX]
        have hcond := claim_bias_conditioning hγ0 hX S a0 T hT hdisj
        have hpow_le : (2 : ℝ) ^ (S.card + 1) ≤ (2 : ℝ) ^ (q + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        calc |∑ x' : BitString n with S.restrict x' = a0, (X x').toReal * chi ℝ T x'|
            ≤ (2 : ℝ) ^ (S.card + 1) * γ * wX a0 := hcond
          _ ≤ (2 : ℝ) ^ (q + 1) * γ * wX a0 := by gcongr
      · rw [Finset.not_disjoint_iff] at hdisj
        rcases hdisj with ⟨j, hjT, hjS⟩
        have hzero : Cslib.BitString.bias X' T = 0 := by
          let flip (x : BitString n) : BitString n := fun i => if i = j then !(x i) else x i
          have hflip_inv : Function.Involutive flip := by
            intro x; funext i; dsimp [flip]; split_ifs <;> simp
          have hflip_pFun : ∀ x, pFun (flip x) = pFun x := by
            intro x
            dsimp [pFun]
            congr 2
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext x'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine and_congr_right fun _ => forall₂_congr fun i hi => ?_
            have hij : i ≠ j := fun h => hi (h ▸ hjS)
            simp [flip, hij]
          have hflip_chi : ∀ x, chi ℝ T (flip x) = - chi ℝ T x := by
            intro x
            simp only [chi]
            rw [← Finset.mul_prod_erase _ _ hjT, ← Finset.mul_prod_erase _ _ hjT]
            have hrest : ∏ i ∈ T.erase j, (-1 : ℝ) ^ (flip x i).toNat =
                ∏ i ∈ T.erase j, (-1 : ℝ) ^ (x i).toNat :=
              Finset.prod_congr rfl fun i hi => by simp [flip, (Finset.mem_erase.mp hi).1]
            rw [hrest]
            dsimp [flip]
            cases x j <;> simp
          have hsum_neg : Cslib.BitString.bias X' T = - Cslib.BitString.bias X' T := by
            unfold Cslib.BitString.bias
            conv_lhs =>
              rw [← Fintype.sum_equiv hflip_inv.toPerm _ _ (fun x => rfl)]
            simp only [Function.Involutive.coe_toPerm, hX'_apply, hflip_pFun, hflip_chi,
              mul_neg, Finset.sum_neg_distrib]
          linarith
        rw [hzero, abs_zero]
        positivity
    · intro f hf g
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
      have hterm_nn : ∀ x : BitString n,
          0 ≤ (∑ x' : BitString n with S.restrict x' = a0 ∧ ∀ i ∉ S, x' i = x i,
            (X x').toReal) / (wX a0 * (2 : ℝ) ^ S.card) := fun _ =>
        div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (by positivity)
      simp only [hX'_apply, pFun]
      have h1 : ∀ x : BitString n,
          (if g = f x then ENNReal.ofReal ((∑ x' : BitString n with
            S.restrict x' = a0 ∧ ∀ i ∉ S, x' i = x i, (X x').toReal) /
            (wX a0 * (2 : ℝ) ^ S.card)) else 0).toReal =
          (∑ x' : BitString n with S.restrict x' = a0 ∧ ∀ i ∉ S, x' i = x i,
            (X x').toReal * if g = f x' then 1 else 0) / (wX a0 * (2 : ℝ) ^ S.card) := by
        intro x
        by_cases hg : g = f x
        · simp only [hg, ↓reduceIte, ENNReal.toReal_ofReal (hterm_nn x)]
          congr 1
          refine Finset.sum_congr rfl fun x' hx' => ?_
          have hfx : f x' = f x := hf x' x (Finset.mem_filter.mp hx').2.2
          simp [hfx]
        · simp only [hg, ↓reduceIte, ENNReal.toReal_zero]
          symm
          rw [div_eq_zero_iff]
          left
          refine Finset.sum_eq_zero fun x' hx' => ?_
          have hfx : f x' = f x := hf x' x (Finset.mem_filter.mp hx').2.2
          simp [hg, hfx]
      simp only [h1, ← Finset.sum_div]
      have hswap : (∑ x : BitString n,
          ∑ x' : BitString n with S.restrict x' = a0 ∧ ∀ i ∉ S, x' i = x i,
            (X x').toReal * if g = f x' then 1 else 0) =
          (∑ x' : BitString n with S.restrict x' = a0,
            (X x').toReal * if g = f x' then 1 else 0) * (2 : ℝ) ^ S.card := by
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x' _ => ?_
        by_cases ha : S.restrict x' = a0
        · simp only [ha, true_and, ↓reduceIte]
          have hcnt : (Finset.univ.filter fun x : BitString n => ∀ i ∉ S, x' i = x i).card =
              2 ^ S.card := by
            let eS : {x : BitString n // ∀ i ∉ S, x' i = x i} ≃ (S → Bool) :=
              { toFun := fun x i => x.1 i.1
                invFun := fun u => ⟨fun i => if h : i ∈ S then u ⟨i, h⟩ else x' i,
                  fun i hi => by simp [hi]⟩
                left_inv := fun ⟨x, hx⟩ => by
                  apply Subtype.ext; funext i
                  by_cases hi : i ∈ S <;> simp [hi, hx]
                right_inv := fun u => by funext ⟨i, hi⟩; simp [hi] }
            simpa [Fintype.card_subtype, Fintype.card_fun, Fintype.card_bool] using
              Fintype.card_congr eS
          rw [← Finset.sum_filter, Finset.sum_const, hcnt, nsmul_eq_mul, mul_comm,
            Nat.cast_pow, Nat.cast_ofNat]
        · simp [ha]
      rw [hswap]
      field_simp [hwX.ne']
  -- Similarly, for any `a : S → ZMod p` with `0 < wY a`, build padded `Y' : PMF (Fin n → ZMod p)`
  -- that is `((p : ℝ) ^ (q + 1) * δ)`-biased on ALL of `Fin n → ZMod p`!
  have hex_padY : ∀ a : S → ZMod p, 0 < wY a →
      ∃ Y' : PMF (Fin n → ZMod p),
        IsSmallBiasModP ((p : ℝ) ^ (q + 1) * δ) Y' ∧
        ∀ (f : (Fin n → ZMod p) → G), (∀ y₁ y₂, (∀ i ∉ S, y₁ i = y₂ i) → f y₁ = f y₂) →
          ∀ g : G, (wY a) * ((Y'.map f) g).toReal =
            ∑ y : Fin n → ZMod p with S.restrict y = a, (Y y).toReal * if g =
              f y then 1 else 0 := by
    intro a hwY
    have hp_r_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    let pFun (y : Fin n → ZMod p) : ENNReal :=
      ENNReal.ofReal ((∑ y' : Fin n → ZMod p with S.restrict y' = a ∧ ∀ i ∉ S, y' i = y i,
        (Y y').toReal) / (wY a * (p : ℝ) ^ S.card))
    have hcntY : ∀ y' : Fin n → ZMod p,
        (Finset.univ.filter fun y : Fin n → ZMod p => ∀ i ∉ S, y' i = y i).card = p ^ S.card := by
      intro y'
      let eS : {y : Fin n → ZMod p // ∀ i ∉ S, y' i = y i} ≃ (S → ZMod p) :=
        { toFun := fun y i => y.1 i.1
          invFun := fun u => ⟨fun i => if h : i ∈ S then u ⟨i, h⟩ else y' i,
            fun i hi => by simp [hi]⟩
          left_inv := fun ⟨y, hy⟩ => by
            apply Subtype.ext; funext i
            by_cases hi : i ∈ S <;> simp [hi, hy]
          right_inv := fun u => by funext ⟨i, hi⟩; simp [hi] }
      simpa [Fintype.card_subtype, Fintype.card_fun, ZMod.card] using Fintype.card_congr eS
    have hsum1 : ∑ y : Fin n → ZMod p, pFun y = 1 := by
      have hterm_nn : ∀ y : Fin n → ZMod p,
          0 ≤ (∑ y' : Fin n → ZMod p with S.restrict y' = a ∧ ∀ i ∉ S, y' i = y i,
            (Y y').toReal) / (wY a * (p : ℝ) ^ S.card) := fun _ =>
        div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (by positivity)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => hterm_nn y)]
      have hreal : (∑ y : Fin n → ZMod p,
          (∑ y' : Fin n → ZMod p with S.restrict y' = a ∧ ∀ i ∉ S, y' i = y i,
            (Y y').toReal) / (wY a * (p : ℝ) ^ S.card)) = 1 := by
        rw [← Finset.sum_div]
        have hswap : (∑ y : Fin n → ZMod p,
            ∑ y' : Fin n → ZMod p with S.restrict y' = a ∧ ∀ i ∉ S, y' i = y i, (Y y').toReal) =
            wY a * (p : ℝ) ^ S.card := by
          dsimp only [wY]
          simp only [Finset.sum_filter]
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y' _ => ?_
          by_cases ha : S.restrict y' = a
          · simp only [ha, true_and, ↓reduceIte]
            rw [← Finset.sum_filter, Finset.sum_const, hcntY y', nsmul_eq_mul, mul_comm,
              Nat.cast_pow]
          · simp [ha]
        rw [hswap, div_self (by positivity)]
      rw [hreal, ENNReal.ofReal_one]
    let Y' : PMF (Fin n → ZMod p) := ⟨pFun, hsum1 ▸ hasSum_fintype pFun⟩
    have hY'_apply : ∀ y, Y' y = pFun y := fun _ => rfl
    refine ⟨Y', ?_, ?_⟩
    · intro c hc
      by_cases hcS : ∀ i ∈ S, c i = 0
      · have hbias_eq : biasModP Y' c =
            ((wY a)⁻¹ : ℝ) •
              (∑ y' : Fin n → ZMod p with S.restrict y' = a,
                (Y y').toReal • omegaP (∑ i : Fin n, c i * y' i)) := by
          simp only [biasModP_eq_sum, hY'_apply, pFun]
          have hterm_nn : ∀ y : Fin n → ZMod p,
              0 ≤ (∑ y' : Fin n → ZMod p with S.restrict y' = a ∧ ∀ i ∉ S, y' i = y i,
                (Y y').toReal) / (wY a * (p : ℝ) ^ S.card) := fun _ =>
            div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (by positivity)
          have h1 : ∀ y : Fin n → ZMod p,
              (ENNReal.ofReal ((∑ y' : Fin n → ZMod p with S.restrict y' = a ∧ ∀ i ∉ S, y' i = y i,
                (Y y').toReal) / (wY a * (p : ℝ) ^ S.card))).toReal •
                omegaP (∑ i, c i * y i) =
              ((wY a * (p : ℝ) ^ S.card)⁻¹ : ℝ) •
                ∑ y' : Fin n → ZMod p with S.restrict y' = a ∧ ∀ i ∉ S, y' i = y i,
                  (Y y').toReal • omegaP (∑ i, c i * y' i) := by
            intro y
            rw [ENNReal.toReal_ofReal (hterm_nn y), div_eq_inv_mul, mul_smul, Finset.sum_smul]
            congr 1
            refine Finset.sum_congr rfl fun y' hy' => ?_
            have hagree : ∀ i ∉ S, y' i = y i := (Finset.mem_filter.mp hy').2.2
            have hdot : (∑ i : Fin n, c i * y i) = ∑ i : Fin n, c i * y' i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hi : i ∈ S
              · simp [hcS i hi]
              · rw [hagree i hi]
            rw [hdot]
          simp only [h1, ← Finset.smul_sum]
          have hswap : (∑ y : Fin n → ZMod p,
              ∑ y' : Fin n → ZMod p with S.restrict y' = a ∧ ∀ i ∉ S, y' i = y i,
                (Y y').toReal • omegaP (∑ i, c i * y' i)) =
              ((p : ℝ) ^ S.card) •
                ∑ y' : Fin n → ZMod p with S.restrict y' = a,
                  (Y y').toReal • omegaP (∑ i, c i * y' i) := by
            simp only [Finset.sum_filter]
            rw [Finset.sum_comm, Finset.smul_sum]
            refine Finset.sum_congr rfl fun y' _ => ?_
            by_cases ha : S.restrict y' = a
            · simp only [ha, true_and, ↓reduceIte]
              rw [← Finset.sum_filter, Finset.sum_const, hcntY y', ← Nat.cast_smul_eq_nsmul ℝ,
                Nat.cast_pow]
            · simp [ha]
          rw [hswap, smul_smul]
          congr 1
          field_simp [hwY.ne']
        rw [hbias_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwY.le),
          inv_mul_le_iff₀ hwY]
        have hcond := smallBiasModP_conditioning hδ0 hY S a c hc hcS
        have hpow_le : (p : ℝ) ^ (S.card + 1) ≤ (p : ℝ) ^ (q + 1) :=
          pow_le_pow_right₀ (by exact_mod_cast hp.one_le) (by omega)
        calc ‖∑ y' : Fin n → ZMod p with S.restrict y' = a,
                (Y y').toReal • omegaP (∑ i, c i * y' i)‖
            ≤ (p : ℝ) ^ (S.card + 1) * δ * wY a := hcond
          _ ≤ (p : ℝ) ^ (q + 1) * δ * wY a := by gcongr
          _ = wY a * ((p : ℝ) ^ (q + 1) * δ) := by ring
      · push Not at hcS
        rcases hcS with ⟨j, hjS, hcj⟩
        let shift (y : Fin n → ZMod p) : Fin n → ZMod p := fun i => if i = j then y i + 1 else y i
        let eShift : (Fin n → ZMod p) ≃ (Fin n → ZMod p) :=
          { toFun := shift
            invFun := fun y i => if i = j then y i - 1 else y i
            left_inv := fun y => by funext i; dsimp [shift]; split_ifs <;> ring
            right_inv := fun y => by funext i; dsimp [shift]; split_ifs <;> ring }
        have hshift_pFun : ∀ y, pFun (shift y) = pFun y := by
          intro y
          dsimp [pFun]; congr 2
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext y'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine and_congr_right fun _ => forall₂_congr fun i hi => ?_
          have hij : i ≠ j := fun h => hi (h ▸ hjS)
          simp [shift, hij]
        have hshift_sum : ∀ y, (∑ i : Fin n, c i * shift y i) = (∑ i : Fin n, c i * y i) + c j := by
          intro y
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          have hrest : ∑ i ∈ Finset.univ.erase j, c i * shift y i =
              ∑ i ∈ Finset.univ.erase j, c i * y i :=
            Finset.sum_congr rfl fun i hi => by simp [shift, (Finset.mem_erase.mp hi).1]
          rw [hrest]; simp [shift]; ring
        have hmul_eq : biasModP Y' c = omegaP (c j) * biasModP Y' c := by
          simp only [biasModP_eq_sum]
          conv_lhs => rw [← Fintype.sum_equiv eShift _ _ (fun y => rfl)]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [eShift, Equiv.coe_fn_mk, hY'_apply, hshift_pFun, hshift_sum, omegaP_add]
          rw [Algebra.smul_def, Algebra.smul_def]; ring
        have homega_ne : omegaP (c j) ≠ 1 := by
          intro h1
          have hsum := sum_omegaP_mul (p := p) (c j)
          simp only [hcj, ↓reduceIte] at hsum
          have hall : ∀ t : ZMod p, omegaP (c j * t) = 1 := by
            intro t
            have ht : c j * t = (t.val : ℕ) • c j := by
              rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
            rw [ht]
            induction t.val with
            | zero => simp [omegaP_zero]
            | succ k ihk => rw [succ_nsmul, omegaP_add, ihk, h1, mul_one]
          simp only [hall, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
            mul_one] at hsum
          exact (Nat.cast_ne_zero.mpr hp.ne_zero) hsum
        have hzero : biasModP Y' c = 0 := by
          have : (omegaP (c j) - 1) * biasModP Y' c = 0 := by linear_combination -hmul_eq
          exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr homega_ne)
        rw [hzero, norm_zero]
        positivity
    · intro f hf g
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
      have hterm_nn : ∀ y : Fin n → ZMod p,
          0 ≤ (∑ y' : Fin n → ZMod p with S.restrict y' = a ∧ ∀ i ∉ S, y' i = y i,
            (Y y').toReal) / (wY a * (p : ℝ) ^ S.card) := fun _ =>
        div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (by positivity)
      simp only [hY'_apply, pFun]
      have h1 : ∀ y : Fin n → ZMod p,
          (if g = f y then ENNReal.ofReal ((∑ y' : Fin n → ZMod p with
            S.restrict y' = a ∧ ∀ i ∉ S, y' i = y i, (Y y').toReal) /
            (wY a * (p : ℝ) ^ S.card)) else 0).toReal =
          (∑ y' : Fin n → ZMod p with S.restrict y' = a ∧ ∀ i ∉ S, y' i = y i,
            (Y y').toReal * if g = f y' then 1 else 0) / (wY a * (p : ℝ) ^ S.card) := by
        intro y
        by_cases hg : g = f y
        · simp only [hg, ↓reduceIte, ENNReal.toReal_ofReal (hterm_nn y)]
          congr 1
          refine Finset.sum_congr rfl fun y' hy' => ?_
          have hfy : f y' = f y := hf y' y (Finset.mem_filter.mp hy').2.2
          simp [hfy]
        · simp only [hg, ↓reduceIte, ENNReal.toReal_zero]
          symm
          rw [div_eq_zero_iff]
          left
          refine Finset.sum_eq_zero fun y' hy' => ?_
          have hfy : f y' = f y := hf y' y (Finset.mem_filter.mp hy').2.2
          simp [hg, hfy]
      simp only [h1, ← Finset.sum_div]
      have hswap : (∑ y : Fin n → ZMod p,
          ∑ y' : Fin n → ZMod p with S.restrict y' = a ∧ ∀ i ∉ S, y' i = y i,
            (Y y').toReal * if g = f y' then 1 else 0) =
          (∑ y' : Fin n → ZMod p with S.restrict y' = a,
            (Y y').toReal * if g = f y' then 1 else 0) * (p : ℝ) ^ S.card := by
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y' _ => ?_
        by_cases ha : S.restrict y' = a
        · simp only [ha, true_and, ↓reduceIte]
          rw [← Finset.sum_filter, Finset.sum_const, hcntY y', nsmul_eq_mul, mul_comm,
            Nat.cast_pow]
        · simp [ha]
      rw [hswap]
      field_simp [hwY.ne']
  -- Now compare `((pmfXor X Z).map B.eval)` to `((uniformBits n).map B.eval)` via hybrid:
  -- Hybrid `M`: sample `s0 ~ (pmfXor X Z).map S.restrict`, then sample `x ~ uniformBits n` on `Sᶜ`
  -- and evaluate `B.fixSpill s0`!
  let spillDist : PMF (S → Bool) := (pmfXor X Z).map S.restrict
  let hybridDist : PMF G :=
    spillDist.bind fun s0 => (uniformBits n).map fun x => fixEval s0 x
  -- Step A: `dist hybridDist ((uniformBits n).map B.eval) ≤ ε / 2` because `spillDist` is
  -- `(√(2^q) * γ)`-close to uniform on `S → Bool`!
  have hstepA : dist hybridDist ((uniformBits n).map B.eval) ≤ ε / 2 := by
    -- Under `uniformBits n`, `(S.restrict x)` and `Sᶜ`-bits are independent, so
    -- `((uniformBits n).map B.eval) = ((uniformBits n).map S.restrict).bind (fun s0 => (uniformBits
    -- n).map (fixEval s0))`.
    have hunif_split : (uniformBits n).map B.eval =
        ((uniformBits n).map S.restrict).bind fun s0 =>
          (uniformBits n).map fun x => fixEval s0 x := by
      ext g
      simp only [PMF.map_apply, PMF.bind_apply, uniformBits_eq_uniformOfFintype,
        PMF.uniformOfFintype_apply,
        tsum_fintype]
      -- Count pairs `(x, y)` with `S.restrict x = s0` and `fixEval s0 y = g`:
      -- Bijection `(x, y) ↦ (merge S x y, merge S y x)`!
      let merge (u v : BitString n) : BitString n := fun i => if i ∈ S then u i else v i
      have hmerge_eval : ∀ u v, fixEval (S.restrict u) v = B.eval (merge u v) := by
        intro u v
        dsimp [fixEval]
        simp only [BlockProduct.eval_eq_prod]
        congr 1
        · congr 1; funext ⟨i, hi⟩; simp [Finset.restrict, merge, hi]
        · congr 1
          refine List.map_congr_left fun j _ => ?_
          congr 1
          · congr 1; funext ⟨i, hi⟩
            have hiS : i ∉ S := Finset.disjoint_right.mp (B.disjoint_spill j) hi
            simp [Finset.restrict, merge, hiS]
          · congr 1; funext ⟨i, hi⟩; simp [Finset.restrict, merge, hi]
      have hswap_bij :
          ∑ s0 : S → Bool,
            (∑ x : BitString n, if s0 =
              S.restrict x then (Fintype.card (BitString n) : ENNReal)⁻¹ else 0) *
            (∑ y : BitString n, if g = fixEval s0 y then
              (Fintype.card (BitString n) : ENNReal)⁻¹ else 0) =
          ∑ x : BitString n, ∑ y : BitString n,
            if g = B.eval (merge x y) then
              (Fintype.card (BitString n) : ENNReal)⁻¹ * (Fintype.card (BitString n) : ENNReal)⁻¹
            else 0 := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (S.restrict x)]
        · simp only [↓reduceIte, hmerge_eval]
          refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
        · intro s0 _ hs0; simp [hs0]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hswap_bij]
      let eMerge : BitString n × BitString n ≃ BitString n × BitString n :=
        { toFun := fun p => (merge p.1 p.2, merge p.2 p.1)
          invFun := fun p => (merge p.1 p.2, merge p.2 p.1)
          left_inv := fun ⟨u, v⟩ => by
            apply Prod.ext <;> funext i <;> by_cases hi : i ∈ S <;> simp [merge, hi]
          right_inv := fun ⟨u, v⟩ => by
            apply Prod.ext <;> funext i <;> by_cases hi : i ∈ S <;> simp [merge, hi] }
      have hreidx :
          (∑ x : BitString n, ∑ y : BitString n,
            if g = B.eval (merge x y) then
              (Fintype.card (BitString n) : ENNReal)⁻¹ * (Fintype.card (BitString n) : ENNReal)⁻¹
            else 0) =
          ∑ x : BitString n, ∑ _y : BitString n,
            if g = B.eval x then
              (Fintype.card (BitString n) : ENNReal)⁻¹ * (Fintype.card (BitString n) : ENNReal)⁻¹
            else 0 := by
        trans ∑ p : BitString n × BitString n,
            if g = B.eval (merge p.1 p.2) then
              (Fintype.card (BitString n) : ENNReal)⁻¹ * (Fintype.card (BitString n) : ENNReal)⁻¹
            else 0
        · rw [Fintype.sum_prod_type]
        trans ∑ p : BitString n × BitString n,
            if g = B.eval p.1 then
              (Fintype.card (BitString n) : ENNReal)⁻¹ * (Fintype.card (BitString n) : ENNReal)⁻¹
            else 0
        · exact Fintype.sum_equiv eMerge _ _ fun _ => rfl
        · rw [Fintype.sum_prod_type]
      rw [hreidx]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      split_ifs
      · rw [← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _), one_mul]
      · simp
    rw [hunif_split]
    -- Data processing inequality for `PMF.bind` (`dist (P.bind K) (Q.bind K) ≤ dist P Q`).
    have hdp : dist hybridDist
        (((uniformBits n).map S.restrict).bind fun s0 =>
          (uniformBits n).map fun x => fixEval s0 x) ≤
        dist spillDist ((uniformBits n).map S.restrict) := by
      rw [Cslib.Probability.PMF.dist_eq, Cslib.Probability.PMF.dist_eq]
      gcongr
      calc ∑ g : G, |(hybridDist g).toReal -
              ((((uniformBits n).map S.restrict).bind fun s0 =>
                (uniformBits n).map fun x => fixEval s0 x) g).toReal|
          = ∑ g : G, |∑ s0 : S → Bool,
              ((spillDist s0).toReal - (((uniformBits n).map S.restrict) s0).toReal) *
                (((uniformBits n).map fun x => fixEval s0 x) g).toReal| := by
              refine Finset.sum_congr rfl fun g _ => ?_
              simp only [hybridDist, PMF.bind_apply, tsum_fintype,
                ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
                  (PMF.apply_ne_top _ _)), ENNReal.toReal_mul, ← Finset.sum_sub_distrib]
              congr 1; refine Finset.sum_congr rfl fun s0 _ => by ring
        _ ≤ ∑ g : G, ∑ s0 : S → Bool,
              |(spillDist s0).toReal - (((uniformBits n).map S.restrict) s0).toReal| *
                (((uniformBits n).map fun x => fixEval s0 x) g).toReal := by
              refine Finset.sum_le_sum fun g _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
              refine Finset.sum_le_sum fun s0 _ => ?_
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        _ = ∑ s0 : S → Bool,
              |(spillDist s0).toReal - (((uniformBits n).map S.restrict) s0).toReal| := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s0 _ => ?_
              rw [← Finset.mul_sum, Cslib.Probability.PMF.sum_toReal, mul_one]
    -- Bound `dist spillDist ((uniformBits n).map S.restrict) ≤ √(2^q) * γ`!
    have hspill_dist : dist spillDist ((uniformBits n).map S.restrict) ≤
        Real.sqrt ((2 : ℝ) ^ q) * γ := by
      have hX_dist : dist (X.map S.restrict) ((uniformBits n).map S.restrict) ≤
          Real.sqrt ((2 : ℝ) ^ S.card) * γ := by
        have hkw : IsKWiseSmallBias S.card γ X := fun T hT _ => hX T hT
        rw [uniformBits_map_restrict_eq S]
        have h1 := isAlmostKWiseIndep_of_isKWiseSmallBias hγ0 hkw S le_rfl
        have hnn : 0 ≤ Real.sqrt ((2 : ℝ) ^ S.card) * γ := by positivity
        linarith
      have hxor_le : dist spillDist ((uniformBits n).map S.restrict) ≤
          dist (X.map S.restrict) ((uniformBits n).map S.restrict) := by
        rw [Cslib.Probability.PMF.dist_eq, Cslib.Probability.PMF.dist_eq]
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        have hsp_eq : ∀ s0 : S → Bool, (spillDist s0).toReal =
            ∑ z : BitString n, (Z z).toReal *
              ((X.map S.restrict) (fun i => xor (s0 i) (z i.1))).toReal := by
          intro s0
          simp only [spillDist, pmfXor_eq_bind]
          rw [PMF.map_bind, PMF.bind_apply, tsum_fintype,
            ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
              (PMF.apply_ne_top _ _))]
          have hexp : ∀ x : BitString n,
              (X x * ((Z.map fun z => bitXor x z).map S.restrict) s0).toReal =
              ∑ z : BitString n, (Z z).toReal *
                (if s0 = S.restrict (bitXor x z) then (X x).toReal else 0) := by
            intro x
            rw [ENNReal.toReal_mul, PMF.map_comp, PMF.map_apply, tsum_fintype,
              ENNReal.toReal_sum (fun _ _ => by
                split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            simp only [Function.comp_apply]
            split_ifs <;> simp [mul_comm]
          simp only [hexp]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          conv_rhs =>
            arg 2
            rw [PMF.map_apply, tsum_fintype,
              ENNReal.toReal_sum (fun _ _ => by
                split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hiff : s0 = S.restrict (bitXor x z) ↔
              (fun i : S => xor (s0 i) (z i.1)) = S.restrict x := by
            constructor
            · intro h; funext i
              have := congrFun h i
              simp only [Finset.restrict, bitXor_apply] at this ⊢
              rw [this]; cases x i.1 <;> cases z i.1 <;> rfl
            · intro h; funext i
              have := congrFun h i
              simp only [Finset.restrict, bitXor_apply] at this ⊢
              rw [← this]; cases s0 i <;> cases z i.1 <;> rfl
          by_cases h1 : s0 = S.restrict (bitXor x z)
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
              ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp h1))]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
              ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mpr h1)),
              ENNReal.toReal_zero, mul_zero]
        have hunif_inv : ∀ (z : BitString n) (s0 : S → Bool),
            (((uniformBits n).map S.restrict) (fun i => xor (s0 i) (z i.1))).toReal =
            (((uniformBits n).map S.restrict) s0).toReal := by
          intro z s0
          congr 1
          simp only [PMF.map_apply, uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply,
            tsum_fintype]
          let eXor : BitString n ≃ BitString n :=
            { toFun := fun x => bitXor x z
              invFun := fun x => bitXor x z
              left_inv := fun x => by
                funext i; simp only [bitXor_apply]; cases x i <;> cases z i <;> rfl
              right_inv := fun x => by
                funext i; simp only [bitXor_apply]; cases x i <;> cases z i <;> rfl }
          refine Fintype.sum_equiv eXor _ _ fun x => ?_
          dsimp only [eXor, Equiv.coe_fn_mk]
          have hiff : (fun i : S => xor (s0 i) (z i.1)) = S.restrict x ↔
              s0 = S.restrict (bitXor x z) := by
            constructor
            · intro h; funext i; have := congrFun h i
              simp only [Finset.restrict, bitXor_apply] at this ⊢
              rw [← this]; cases s0 i <;> cases z i.1 <;> rfl
            · intro h; funext i; have := congrFun h i
              simp only [Finset.restrict, bitXor_apply] at this ⊢
              rw [this]; cases x i.1 <;> cases z i.1 <;> rfl
          by_cases h1 : (fun i : S => xor (s0 i) (z i.1)) = S.restrict x
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
              ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp h1))]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
              ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mpr h1))]
        calc ∑ s0 : S → Bool, |(spillDist s0).toReal - (((uniformBits n).map S.restrict) s0).toReal|
            = ∑ s0 : S → Bool, |∑ z : BitString n, (Z z).toReal *
                (((X.map S.restrict) (fun i => xor (s0 i) (z i.1))).toReal -
                 (((uniformBits n).map S.restrict) (fun i => xor (s0 i) (z i.1))).toReal)| := by
                refine Finset.sum_congr rfl fun s0 _ => ?_
                rw [hsp_eq s0]
                have h1 : (((uniformBits n).map S.restrict) s0).toReal =
                    ∑ z : BitString n, (Z z).toReal *
                      (((uniformBits n).map S.restrict) (fun i => xor (s0 i) (z i.1))).toReal := by
                  simp only [hunif_inv, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
                rw [h1, ← Finset.sum_sub_distrib]
                congr 1; refine Finset.sum_congr rfl fun z _ => by ring
          _ ≤ ∑ s0 : S → Bool, ∑ z : BitString n, (Z z).toReal *
                |((X.map S.restrict) (fun i => xor (s0 i) (z i.1))).toReal -
                 (((uniformBits n).map S.restrict) (fun i => xor (s0 i) (z i.1))).toReal| := by
                refine Finset.sum_le_sum fun s0 _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
                refine Finset.sum_le_sum fun z _ => ?_
                rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          _ = ∑ z : BitString n, (Z z).toReal *
                ∑ s0 : S → Bool, |((X.map S.restrict) s0).toReal -
                  (((uniformBits n).map S.restrict) s0).toReal| := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun z _ => ?_
                rw [← Finset.mul_sum]; congr 1
                let eS : (S → Bool) ≃ (S → Bool) :=
                  { toFun := fun s0 i => xor (s0 i) (z i.1)
                    invFun := fun s0 i => xor (s0 i) (z i.1)
                    left_inv := fun s0 => by
                      funext i; dsimp only; cases s0 i <;> cases z i.1 <;> rfl
                    right_inv := fun s0 => by
                      funext i; dsimp only; cases s0 i <;> cases z i.1 <;> rfl }
                exact Fintype.sum_equiv eS _ _ fun _ => rfl
          _ = ∑ s0 : S → Bool, |((X.map S.restrict) s0).toReal -
                (((uniformBits n).map S.restrict) s0).toReal| := by
                rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      calc dist spillDist ((uniformBits n).map S.restrict)
          ≤ Real.sqrt ((2 : ℝ) ^ S.card) * γ := hxor_le.trans hX_dist
        _ ≤ Real.sqrt ((2 : ℝ) ^ q) * γ := by
            gcongr; norm_num
    exact hdp.trans (hspill_dist.trans hγ_spill)
  -- Step B: `dist ((pmfXor X Z).map B.eval) hybridDist ≤ ε / 2`!
  -- Decompose `(pmfXor X Z)` over `a0 : S → Bool` (for `X_S`) and `aYs : Fin Ddeg → (S → ZMod p)`
  -- (for the `Ddeg` independent copies of `Y_S`)!
  have hstepB : dist ((pmfXor X Z).map B.eval) hybridDist ≤ ε / 2 := by
    have hadd_step : ∀ (A B' : PMF (Fin n → ZMod p)) (f : (Fin n → ZMod p) → ℝ),
        ∑ y : Fin n → ZMod p, ((pmfAddModP A B') y).toReal * f y =
        ∑ b : Fin n → ZMod p, (B' b).toReal * ∑ a : Fin n → ZMod p, (A a).toReal * f (a + b) := by
      intro A B' f
      have h1 : ∀ y : Fin n → ZMod p,
          ((pmfAddModP A B') y).toReal * f y =
          ∑ b : Fin n → ZMod p, ∑ a : Fin n → ZMod p,
            (B' b).toReal * (A a).toReal * (if y = a + b then f y else 0) := by
        intro y
        simp only [pmfAddModP_eq_bind]
        simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype]
        rw [ENNReal.toReal_sum (fun a _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (ENNReal.sum_ne_top.mpr fun b _ => by
            split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])), Finset.sum_mul]
        trans ∑ a : Fin n → ZMod p, ∑ b : Fin n → ZMod p,
            (B' b).toReal * (A a).toReal * (if y = a + b then f y else 0)
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun b _ => by
            split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
            Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs <;> simp [mul_comm]
        · exact Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (a + b)]
      · simp only [↓reduceIte]; ring
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_pmf_toReal : ∀ (d : ℕ) (f : (Fin n → ZMod p) → ℝ),
        ∑ y : Fin n → ZMod p, ((pmfSumModP d Y) y).toReal * f y =
        ∑ ys : Fin d → (Fin n → ZMod p), (∏ t : Fin d, (Y (ys t)).toReal) * f (∑ t, ys t) := by
      intro d
      induction d with
      | zero =>
        intro f
        rw [pmfSumModP_zero]; simp only [PMF.pure_apply]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      | succ d ih =>
        intro f
        rw [pmfSumModP_succ, hadd_step (pmfSumModP d Y) Y f]
        have hih := fun b => ih (fun a => f (a + b))
        simp_rw [hih]
        let eCons := piFinSuccEquiv (Fin n → ZMod p) d
        trans ∑ p' : (Fin n → ZMod p) × (Fin d → (Fin n → ZMod p)),
            (Y p'.1).toReal * ((∏ t : Fin d, (Y (p'.2 t)).toReal) *
              f ((∑ t : Fin d, p'.2 t) + p'.1))
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
        · refine Fintype.sum_equiv eCons _ _ fun ⟨b, ys⟩ => ?_
          have hprod_c : (∏ t : Fin (d + 1), (Y (eCons (b, ys) t)).toReal) =
              (Y b).toReal * ∏ t : Fin d, (Y (ys t)).toReal := by
            rw [Fin.prod_univ_succ]; simp [eCons, piFinSuccEquiv]
          have hsum_c : (∑ t : Fin (d + 1), eCons (b, ys) t) = (∑ t : Fin d, ys t) + b := by
            rw [Fin.sum_univ_succ, add_comm]; simp [eCons, piFinSuccEquiv]
          rw [hprod_c, hsum_c]; ring
    -- Given any `s0 : S → Bool` and any `X'`, `Ys'`, absorb constant spill of `fixEval s0` to
    -- apply `pGroup_xor_poly_fools_spillFree_list`!
    have hfools_fixSpill : ∀ (s0 : S → Bool) (X' : PMF (BitString n))
        (Ys' : List (PMF (Fin n → ZMod p))),
        Ys'.length = Ddeg →
        IsSmallBias ((2 : ℝ) ^ (q + 1) * γ) X' →
        (∀ Y' ∈ Ys', IsSmallBiasModP ((p : ℝ) ^ (q + 1) * δ) Y') →
        dist ((pmfXor X' ((pmfSumModPList Ys').map projModPToBits)).map (fixEval s0))
          ((uniformBits n).map (fixEval s0)) ≤ ε / 2 := by
      intro s0 X' Ys' hlenY hX' hYs'
      cases ℓ with
      | zero =>
        have hconst_fn : ∀ x : BitString n, fixEval s0 x = B.spillPrefix s0 := fun _ => by
          simp [fixEval]
        have hmap_const : ∀ D : PMF (BitString n),
            D.map (fixEval s0) = PMF.pure (B.spillPrefix s0) := by
          intro D
          ext g
          rw [PMF.map_apply, tsum_fintype, PMF.pure_apply]
          simp only [hconst_fn]
          by_cases hg : g = B.spillPrefix s0
          · simp only [hg, ↓reduceIte]
            have := D.tsum_coe; rwa [tsum_fintype] at this
          · simp [hg]
        rw [hmap_const, hmap_const, dist_self]; positivity
      | succ ℓ' =>
        let B' : BlockProduct n (ℓ' + 1) 1 0 G := B.fixSpill (Nat.succ_pos ℓ') s0
        have hBeq : B'.eval = fixEval s0 := by
          funext x
          change 1 * ((List.finRange (ℓ' + 1)).map fun i =>
            ((if i.val = 0 then B.spillPrefix s0 else 1) *
              B.blockFn i ((B.blocks i).restrict x) * B.spillAfter i s0) * 1).prod =
            B.spillPrefix s0 * ((List.finRange (ℓ' + 1)).map fun i =>
              B.blockFn i ((B.blocks i).restrict x) * B.spillAfter i s0).prod
          simp only [one_mul, mul_one]
          rw [List.finRange_succ, List.map_cons, List.prod_cons,
            List.map_cons, List.prod_cons]
          simp only [Fin.val_zero, ↓reduceIte, mul_assoc]
          congr 2
          rw [List.map_map, List.map_map]
          congr 1
          refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
          simp [Function.comp]
        rw [← hBeq]
        have hδ_nn : 0 ≤ (p : ℝ) ^ (q + 1) * δ := by positivity
        have h4 : (ε / 2) / 2 = ε / 4 := by ring
        exact pGroup_xor_poly_fools_spillFree_list (p := p) (G := G) hcard n (ℓ' + 1) (half_pos hε)
          hδ_nn hδ_cond1 hX' hlenY hYs'
          (by rw [h4]; exact hγ_cond)
          (by rw [h4]; exact hδ_cond)
          B' (fun _ => ⟨rfl, fun _ => rfl⟩)
    -- Helper: `fixEval s0` ignores coordinates in `S`.
    have hfix_indep : ∀ (s0 : S → Bool) (x₁ x₂ : BitString n),
        (∀ i ∉ S, x₁ i = x₂ i) → fixEval s0 x₁ = fixEval s0 x₂ := by
      intro s0 x₁ x₂ hagree
      dsimp [fixEval]
      congr 1; congr 1
      refine List.map_congr_left fun j _ => ?_
      congr 1; congr 1
      funext ⟨i, hi⟩
      exact hagree i (Finset.disjoint_right.mp (B.disjoint_spill j) hi)
    have hsum_list_toReal : ∀ (d : ℕ) (Ys' : Fin d → PMF (Fin n → ZMod p))
        (f : (Fin n → ZMod p) → ℝ),
        ∑ y : Fin n → ZMod p, ((pmfSumModPList (List.ofFn Ys')) y).toReal * f y =
        ∑ ys : Fin d → (Fin n → ZMod p), (∏ t : Fin d, (Ys' t (ys t)).toReal) * f (∑ t, ys t) := by
      intro d
      induction d with
      | zero =>
        intro Ys' f
        rw [List.ofFn_zero, pmfSumModPList_nil]; simp only [PMF.pure_apply]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      | succ d ih =>
        intro Ys' f
        rw [List.ofFn_succ, pmfSumModPList_cons, hadd_step]
        have hih := fun b => ih (fun t => Ys' t.succ) (fun a => f (a + b))
        simp_rw [hih]
        let eCons := piFinSuccEquiv (Fin n → ZMod p) d
        trans ∑ p' : (Fin n → ZMod p) × (Fin d → (Fin n → ZMod p)),
            (Ys' 0 p'.1).toReal * ((∏ t : Fin d, (Ys' t.succ (p'.2 t)).toReal) *
              f ((∑ t : Fin d, p'.2 t) + p'.1))
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
        · refine Fintype.sum_equiv eCons _ _ fun ⟨b, ys⟩ => ?_
          have hprod_c : (∏ t : Fin (d + 1), (Ys' t (eCons (b, ys) t)).toReal) =
              (Ys' 0 b).toReal * ∏ t : Fin d, (Ys' t.succ (ys t)).toReal := by
            rw [Fin.prod_univ_succ]; simp [eCons, piFinSuccEquiv]
          have hsum_c : (∑ t : Fin (d + 1), eCons (b, ys) t) = (∑ t : Fin d, ys t) + b := by
            rw [Fin.sum_univ_succ, add_comm]; simp [eCons, piFinSuccEquiv]
          rw [hprod_c, hsum_c]; ring
    -- Decompose both `((pmfXor X Z).map B.eval) g` and `hybridDist g` over `(a0, aYs)`.
    let wTuple (a0 : S → Bool) (aYs : Fin Ddeg → (S → ZMod p)) : ℝ :=
      wX a0 * ∏ t : Fin Ddeg, wY (aYs t)
    let spillOf (a0 : S → Bool) (aYs : Fin Ddeg → (S → ZMod p)) : S → Bool :=
      fun i => xor (a0 i) (decide ((∑ t : Fin Ddeg, aYs t i) = 1))
    have hwX_nn : ∀ a0, 0 ≤ wX a0 := fun _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hwY_nn : ∀ a, 0 ≤ wY a := fun _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hwT_nn : ∀ a0 aYs, 0 ≤ wTuple a0 aYs := fun a0 aYs =>
      mul_nonneg (hwX_nn a0) (Finset.prod_nonneg fun t _ => hwY_nn (aYs t))
    have hwX_sum : ∑ a0 : S → Bool, wX a0 = 1 :=
      (Finset.sum_fiberwise Finset.univ S.restrict (fun x => (X x).toReal)).trans
        (Cslib.Probability.PMF.sum_toReal X)
    have hwY_sum : ∑ a : S → ZMod p, wY a = 1 :=
      (Finset.sum_fiberwise Finset.univ S.restrict (fun y => (Y y).toReal)).trans
        (Cslib.Probability.PMF.sum_toReal Y)
    have hwT_sum : ∑ a0 : S → Bool, ∑ aYs : Fin Ddeg → (S → ZMod p), wTuple a0 aYs = 1 := by
      have hprod_sum : ∑ aYs : Fin Ddeg → (S → ZMod p), ∏ t : Fin Ddeg, wY (aYs t) = 1 := by
        rw [← Fintype.prod_sum]
        exact Finset.prod_eq_one fun _ _ => hwY_sum
      simp only [wTuple, ← Finset.mul_sum, hprod_sum, mul_one, hwX_sum]
    -- Choose padded `(X'_a0, Y'_a)` for each positive-weight `a0, a` (and uniform default when
    -- weight is 0).
    let padX (a0 : S → Bool) : PMF (BitString n) :=
      if h : 0 < wX a0 then (hex_padX a0 h).choose else uniformBits n
    let padY (a : S → ZMod p) : PMF (Fin n → ZMod p) :=
      if h : 0 < wY a then (hex_padY a h).choose else uniformModP p n
    have hpadX_prop : ∀ a0 (f : BitString n → G),
        (∀ x₁ x₂, (∀ i ∉ S, x₁ i = x₂ i) → f x₁ = f x₂) → ∀ g : G,
          wX a0 * (((padX a0).map f) g).toReal =
            ∑ x : BitString n with S.restrict x = a0, (X x).toReal * if g = f x then 1 else 0 := by
      intro a0 f hf g
      by_cases h : 0 < wX a0
      · simp only [padX, h, ↓reduceDIte]
        exact (hex_padX a0 h).choose_spec.2 f hf g
      · have h0 : wX a0 = 0 := le_antisymm (not_lt.mp h) (hwX_nn a0)
        rw [h0, zero_mul]
        symm
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx0 : (X x).toReal = 0 := by
          have hle : (X x).toReal ≤ wX a0 :=
            Finset.single_le_sum (fun _ _ => ENNReal.toReal_nonneg) hx
          linarith [ENNReal.toReal_nonneg (a := X x)]
        simp [hx0]
    have hpadY_prop : ∀ a (f : (Fin n → ZMod p) → G),
        (∀ y₁ y₂, (∀ i ∉ S, y₁ i = y₂ i) → f y₁ = f y₂) → ∀ g : G,
          wY a * (((padY a).map f) g).toReal =
            ∑ y : Fin n → ZMod p with S.restrict y = a, (Y y).toReal * if g =
              f y then 1 else 0 := by
      intro a f hf g
      by_cases h : 0 < wY a
      · simp only [padY, h, ↓reduceDIte]
        exact (hex_padY a h).choose_spec.2 f hf g
      · have h0 : wY a = 0 := le_antisymm (not_lt.mp h) (hwY_nn a)
        rw [h0, zero_mul]
        symm
        refine Finset.sum_eq_zero fun y hy => ?_
        have hy0 : (Y y).toReal = 0 := by
          have hle : (Y y).toReal ≤ wY a :=
            Finset.single_le_sum (fun _ _ => ENNReal.toReal_nonneg) hy
          linarith [ENNReal.toReal_nonneg (a := Y y)]
        simp [hy0]
    -- Key identity 1: for every `a0, aYs, g`, `wTuple a0 aYs * Pr[padX ⊕ proj(∑ padY) ↦ fixSpill =
    -- g]`
    -- equals the restricted sum over `X_S = a0` and `∀ t, (ys t)_S = aYs t`!
    have hpad_tuple_eq : ∀ (a0 : S → Bool) (aYs : Fin Ddeg → (S → ZMod p)) (g : G),
        wTuple a0 aYs *
          (((pmfXor (padX a0)
              ((pmfSumModPList (List.ofFn fun t => padY (aYs t))).map projModPToBits)).map
            (fixEval (spillOf a0 aYs))) g).toReal =
        ∑ x : BitString n with S.restrict x = a0, (X x).toReal *
          ∑ ys : Fin Ddeg → (Fin n → ZMod p) with ∀ t, S.restrict (ys t) = aYs t,
            (∏ t : Fin Ddeg, (Y (ys t)).toReal) *
              if g = B.eval (bitXor x (projModPToBits (∑ t, ys t))) then 1 else 0 := by
      intro a0 aYs g
      let s0 := spillOf a0 aYs
      let Ys' : Fin Ddeg → PMF (Fin n → ZMod p) := fun t => padY (aYs t)
      -- Expand `pmfXor` and `pmfSumModPList` using `hsum_list_toReal`!
      have hLHS_expand :
          (((pmfXor (padX a0)
              ((pmfSumModPList (List.ofFn Ys')).map projModPToBits)).map
            (fixEval s0)) g).toReal =
          ∑ ys : Fin Ddeg → (Fin n → ZMod p), (∏ t : Fin Ddeg, (Ys' t (ys t)).toReal) *
            (((padX a0).map fun x => fixEval s0 (bitXor x (projModPToBits (∑ t,
              ys t)))) g).toReal := by
        simp only [pmfXor_eq_bind]
        rw [PMF.map_bind, PMF.bind_apply, tsum_fintype,
          ENNReal.toReal_sum (fun x _ =>
            ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
        have hinner : ∀ x : BitString n,
            ((padX a0) x *
              ((((pmfSumModPList (List.ofFn Ys')).map projModPToBits).map
                (fun z => bitXor x z)).map (fixEval s0)) g).toReal =
            ((padX a0) x).toReal *
              ∑ y : Fin n → ZMod p, ((pmfSumModPList (List.ofFn Ys')) y).toReal *
                (if g = fixEval s0 (bitXor x (projModPToBits y)) then 1 else 0) := by
          intro x
          rw [ENNReal.toReal_mul, PMF.map_comp, PMF.map_comp, PMF.map_apply, tsum_fintype,
            ENNReal.toReal_sum (fun y _ => by
              split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
          congr 1
          refine Finset.sum_congr rfl fun y _ => by
            simp only [Function.comp_apply]; split_ifs <;> simp
        simp_rw [hinner]
        simp_rw [hsum_list_toReal Ddeg Ys']
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ys _ => ?_
        rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ => by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]), Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp [mul_comm]
      rw [hLHS_expand, Finset.mul_sum]
      -- First push `wX a0` into `padX a0` using `hpadX_prop`!
      have hstepX :
          ∑ ys : Fin Ddeg → (Fin n → ZMod p),
            wTuple a0 aYs * ((∏ t : Fin Ddeg, (Ys' t (ys t)).toReal) *
              (((padX a0).map fun x => fixEval s0 (bitXor x (projModPToBits (∑ t,
                ys t)))) g).toReal) =
          ∑ x : BitString n with S.restrict x = a0, (X x).toReal *
            ∑ ys : Fin Ddeg → (Fin n → ZMod p),
              (∏ t : Fin Ddeg, wY (aYs t) * (Ys' t (ys t)).toReal) *
                if g = fixEval s0 (bitXor x (projModPToBits (∑ t, ys t))) then 1 else 0 := by
        have h1 : ∀ ys : Fin Ddeg → (Fin n → ZMod p),
            wTuple a0 aYs * ((∏ t : Fin Ddeg, (Ys' t (ys t)).toReal) *
              (((padX a0).map fun x => fixEval s0 (bitXor x (projModPToBits (∑ t,
                ys t)))) g).toReal) =
            (∏ t : Fin Ddeg, wY (aYs t) * (Ys' t (ys t)).toReal) *
              (wX a0 * (((padX a0).map fun x =>
                fixEval s0 (bitXor x (projModPToBits (∑ t, ys t)))) g).toReal) := by
          intro ys; dsimp [wTuple]; rw [Finset.prod_mul_distrib]; ring
        simp_rw [h1]
        have h2 : ∀ ys : Fin Ddeg → (Fin n → ZMod p),
            wX a0 * (((padX a0).map fun x =>
              fixEval s0 (bitXor x (projModPToBits (∑ t, ys t)))) g).toReal =
            ∑ x : BitString n with S.restrict x = a0, (X x).toReal *
              if g = fixEval s0 (bitXor x (projModPToBits (∑ t, ys t))) then 1 else 0 := by
          intro ys
          refine hpadX_prop a0 _ (fun x₁ x₂ hagree => ?_) g
          exact hfix_indep s0 _ _ fun i hi => by simp [bitXor_apply, hagree i hi]
        simp_rw [h2, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        refine Finset.sum_congr rfl fun ys _ => by ring
      rw [hstepX]
      refine Finset.sum_congr rfl fun x hx => ?_
      congr 1
      have hindY : ∀ (d : ℕ) (as : Fin d → (S → ZMod p))
          (F : (Fin d → (Fin n → ZMod p)) → G),
          (∀ ys₁ ys₂, (∀ t, ∀ i ∉ S, ys₁ t i = ys₂ t i) → F ys₁ = F ys₂) →
          ∑ ys : Fin d → (Fin n → ZMod p),
            (∏ t : Fin d, wY (as t) * (padY (as t) (ys t)).toReal) *
              (if g = F ys then (1 : ℝ) else 0) =
          ∑ ys : Fin d → (Fin n → ZMod p) with ∀ t, S.restrict (ys t) = as t,
            (∏ t : Fin d, (Y (ys t)).toReal) * (if g = F ys then (1 : ℝ) else 0) := by
        intro d
        induction d with
        | zero =>
          intro as F _
          simp
        | succ d ihd =>
          intro as F hF
          let eCons := piFinSuccEquiv (Fin n → ZMod p) d
          have hLHS_c :
              ∑ ys : Fin (d + 1) → (Fin n → ZMod p),
                (∏ t : Fin (d + 1), wY (as t) * (padY (as t) (ys t)).toReal) *
                  (if g = F ys then (1 : ℝ) else 0) =
              ∑ ysRest : Fin d → (Fin n → ZMod p),
                (∏ t : Fin d, wY (as t.succ) * (padY (as t.succ) (ysRest t)).toReal) *
                  (wY (as 0) * (((padY (as 0)).map fun y0 => F (eCons (y0,
                    ysRest))) g).toReal) := by
            rw [← Fintype.sum_equiv eCons _ _ fun _ => rfl, Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl fun ysRest _ => ?_
            rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
              split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
              Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y0 _ => ?_
            rw [Fin.prod_univ_succ]
            simp only [eCons, piFinSuccEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
            split_ifs <;> simp; ring
          rw [hLHS_c]
          have hrepl0 : ∀ ysRest : Fin d → (Fin n → ZMod p),
              wY (as 0) * (((padY (as 0)).map fun y0 => F (eCons (y0, ysRest))) g).toReal =
              ∑ y0 : Fin n → ZMod p with S.restrict y0 = as 0,
                (Y y0).toReal * if g = F (eCons (y0, ysRest)) then 1 else 0 := by
            intro ysRest
            refine hpadY_prop (as 0) _ (fun y₁ y₂ hagree => ?_) g
            refine hF _ _ fun t i hi => ?_
            refine Fin.cases ?_ ?_ t
            · simpa [eCons, piFinSuccEquiv] using hagree i hi
            · intro t'; simp [eCons, piFinSuccEquiv]
          simp_rw [hrepl0, Finset.mul_sum]
          rw [Finset.sum_comm]
          have hstep_rest :
              ∑ y0 : Fin n → ZMod p with S.restrict y0 = as 0,
                ∑ ysRest : Fin d → (Fin n → ZMod p),
                  (∏ t : Fin d, wY (as t.succ) * (padY (as t.succ) (ysRest t)).toReal) *
                    ((Y y0).toReal * if g = F (eCons (y0, ysRest)) then 1 else 0) =
              ∑ y0 : Fin n → ZMod p with S.restrict y0 = as 0, (Y y0).toReal *
                ∑ ysRest : Fin d → (Fin n → ZMod p) with ∀ t, S.restrict (ysRest t) = as t.succ,
                  (∏ t : Fin d, (Y (ysRest t)).toReal) *
                    if g = F (eCons (y0, ysRest)) then 1 else 0 := by
            refine Finset.sum_congr rfl fun y0 _ => ?_
            have hpull :
                ∑ ysRest : Fin d → (Fin n → ZMod p),
                  (∏ t : Fin d, wY (as t.succ) * (padY (as t.succ) (ysRest t)).toReal) *
                    ((Y y0).toReal * if g = F (eCons (y0, ysRest)) then 1 else 0) =
                (Y y0).toReal * ∑ ysRest : Fin d → (Fin n → ZMod p),
                  (∏ t : Fin d, wY (as t.succ) * (padY (as t.succ) (ysRest t)).toReal) *
                    if g = F (eCons (y0, ysRest)) then 1 else 0 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            rw [hpull]
            congr 1
            refine ihd (fun t => as t.succ) (fun ysRest => F (eCons (y0, ysRest))) ?_
            intro ys₁ ys₂ hagree
            refine hF _ _ fun t i hi => ?_
            refine Fin.cases (by simp [eCons, piFinSuccEquiv])
              (fun t' => by simpa [eCons, piFinSuccEquiv] using hagree t' i hi) t
          rw [hstep_rest]
          simp only [Finset.sum_filter, Finset.mul_sum]
          trans ∑ a : Fin n → ZMod p, ∑ i : Fin d → (Fin n → ZMod p),
              if S.restrict a = as 0 then (Y a).toReal *
                (if ∀ t : Fin d, S.restrict (i t) = as t.succ then
                  (∏ t : Fin d, (Y (i t)).toReal) *
                    if g = F (eCons (a, i)) then 1 else 0 else 0)
              else 0
          · refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
          rw [← Fintype.sum_prod_type']
          refine Fintype.sum_equiv eCons _ _ fun ⟨y0, ysRest⟩ => ?_
          dsimp only
          have hiff : (S.restrict y0 = as 0 ∧ ∀ t : Fin d, S.restrict (ysRest t) = as t.succ) ↔
              ∀ t : Fin (d + 1), S.restrict (eCons (y0, ysRest) t) = as t := by
            constructor
            · rintro ⟨h0, hr⟩ t
              refine Fin.cases (by simpa [eCons, piFinSuccEquiv] using h0)
                (fun t' => by simpa [eCons, piFinSuccEquiv] using hr t') t
            · intro h
              exact ⟨by simpa [eCons, piFinSuccEquiv] using h 0,
                fun t' => by simpa [eCons, piFinSuccEquiv] using h t'.succ⟩
          by_cases hcond : S.restrict y0 = as 0 ∧ ∀ t : Fin d, S.restrict (ysRest t) = as t.succ
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond.1),
              ite_eq_left_of_eq_true _ _ (eq_true hcond.2),
              ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp hcond))]
            simp only [Fin.prod_univ_succ, eCons, piFinSuccEquiv, Equiv.coe_fn_mk,
              Fin.cons_zero, Fin.cons_succ]
            ring
          · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mpr hcond))]
            by_cases h0 : S.restrict y0 = as 0
            · have hr : ¬ ∀ t : Fin d, S.restrict (ysRest t) = as t.succ := fun h => hcond ⟨h0, h⟩
              rw [ite_eq_left_of_eq_true _ _ (eq_true h0),
                ite_eq_right_of_eq_false _ _ (eq_false hr), mul_zero]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
      rw [hindY Ddeg aYs (fun ys => fixEval s0 (bitXor x (projModPToBits (∑ t, ys t))))]
      · refine Finset.sum_congr rfl fun ys hys => ?_
        have hxS : S.restrict x = a0 := (Finset.mem_filter.mp hx).2
        have hysS : ∀ t, S.restrict (ys t) = aYs t := (Finset.mem_filter.mp hys).2
        have hsp_eq : S.restrict (bitXor x (projModPToBits (∑ t, ys t))) = s0 := by
          funext ⟨i, hi⟩
          simp only [Finset.restrict, bitXor_apply, projModPToBits_apply, s0, spillOf]
          have hxi : x i = a0 ⟨i, hi⟩ := by simpa [Finset.restrict] using congrFun hxS ⟨i, hi⟩
          have hsumi : (∑ t : Fin Ddeg, ys t) i = ∑ t : Fin Ddeg, aYs t ⟨i, hi⟩ := by
            rw [Finset.sum_apply]
            refine Finset.sum_congr rfl fun t _ => ?_
            simpa [Finset.restrict] using congrFun (hysS t) ⟨i, hi⟩
          rw [hxi, hsumi]
        have heval_eq : fixEval s0 (bitXor x (projModPToBits (∑ t, ys t))) =
            B.eval (bitXor x (projModPToBits (∑ t, ys t))) := by
          rw [← hsp_eq]; rfl
        rw [heval_eq]
      · intro ys₁ ys₂ hagree
        refine hfix_indep s0 _ _ fun i hi => ?_
        simp only [bitXor_apply, projModPToBits_apply, Finset.sum_apply]
        congr 2; congr 1
        exact Finset.sum_congr rfl fun t _ => hagree t i hi
    -- Key identity 2: summing `hpad_tuple_eq` over `(a0, aYs)` recovers `((pmfXor X Z).map B.eval)
    -- g`!
    have hsum_actual : ∀ g : G,
        ∑ a0 : S → Bool, ∑ aYs : Fin Ddeg → (S → ZMod p),
          wTuple a0 aYs *
            (((pmfXor (padX a0)
                ((pmfSumModPList (List.ofFn fun t => padY (aYs t))).map projModPToBits)).map
              (fixEval (spillOf a0 aYs))) g).toReal =
        (((pmfXor X Z).map B.eval) g).toReal := by
      intro g
      simp_rw [hpad_tuple_eq]
      have hYsum : ∀ x : BitString n,
          ∑ aYs : Fin Ddeg → (S → ZMod p),
            ∑ ys : Fin Ddeg → (Fin n → ZMod p) with ∀ t, S.restrict (ys t) = aYs t,
              (∏ t : Fin Ddeg, (Y (ys t)).toReal) *
                (if g = B.eval (bitXor x (projModPToBits (∑ t, ys t))) then 1 else 0) =
          ∑ ys : Fin Ddeg → (Fin n → ZMod p),
            (∏ t : Fin Ddeg, (Y (ys t)).toReal) *
              (if g = B.eval (bitXor x (projModPToBits (∑ t, ys t))) then 1 else 0) := by
        intro x
        have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Fin Ddeg → (Fin n → ZMod p)))
          (fun ys t => S.restrict (ys t))
          (fun ys => (∏ t : Fin Ddeg, (Y (ys t)).toReal) *
            if g = B.eval (bitXor x (projModPToBits (∑ t, ys t))) then 1 else 0)
        rw [← hfib]
        refine Finset.sum_congr rfl fun aYs _ => Finset.sum_congr ?_ fun _ _ => rfl
        ext ys; simp [Finset.mem_filter, funext_iff]
      calc ∑ a0 : S → Bool, ∑ aYs : Fin Ddeg → (S → ZMod p),
              ∑ x : BitString n with S.restrict x = a0, (X x).toReal *
                ∑ ys : Fin Ddeg → (Fin n → ZMod p) with ∀ t, S.restrict (ys t) = aYs t,
                  (∏ t : Fin Ddeg, (Y (ys t)).toReal) *
                    (if g = B.eval (bitXor x (projModPToBits (∑ t, ys t))) then (1 : ℝ) else 0)
          = ∑ a0 : S → Bool, ∑ x : BitString n with S.restrict x = a0, (X x).toReal *
              ∑ ys : Fin Ddeg → (Fin n → ZMod p),
                (∏ t : Fin Ddeg, (Y (ys t)).toReal) *
                  (if g = B.eval (bitXor x (projModPToBits (∑ t, ys t))) then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun a0 _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, hYsum x]
        _ = ∑ x : BitString n, (X x).toReal *
              ∑ ys : Fin Ddeg → (Fin n → ZMod p),
                (∏ t : Fin Ddeg, (Y (ys t)).toReal) *
                  (if g = B.eval (bitXor x (projModPToBits (∑ t, ys t))) then (1 : ℝ) else 0) :=
              Finset.sum_fiberwise (Finset.univ : Finset (BitString n)) S.restrict _
        _ = (((pmfXor X Z).map B.eval) g).toReal := by
              simp only [pmfXor_eq_bind]
              rw [PMF.map_bind, PMF.bind_apply, tsum_fintype,
                ENNReal.toReal_sum (fun x _ =>
                  ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [ENNReal.toReal_mul, PMF.map_comp, PMF.map_comp, PMF.map_apply, tsum_fintype,
                ENNReal.toReal_sum (fun y _ => by
                  split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
              congr 1
              have h1 := hsum_pmf_toReal Ddeg
                (fun y => if g = B.eval (bitXor x (projModPToBits y)) then (1 : ℝ) else 0)
              rw [← h1]
              refine Finset.sum_congr rfl fun y _ => by
                simp only [Function.comp_apply]; split_ifs <;> simp
    -- Key identity 3: summing `wTuple a0 aYs * Pr[U ↦ fixSpill (spillOf a0 aYs) = g]` gives
    -- `hybridDist g`!
    have hsum_hybrid : ∀ g : G,
        ∑ a0 : S → Bool, ∑ aYs : Fin Ddeg → (S → ZMod p),
          wTuple a0 aYs * (((uniformBits n).map (fixEval (spillOf a0 aYs))) g).toReal =
        (hybridDist g).toReal := by
      intro g
      -- First prove `∑_{a0, aYs | spillOf a0 aYs = s0} wTuple a0 aYs = (spillDist s0).toReal`!
      have hspill_wt : ∀ s0 : S → Bool,
          ∑ a0 : S → Bool, ∑ aYs : Fin Ddeg → (S → ZMod p),
            (if spillOf a0 aYs = s0 then wTuple a0 aYs else 0) = (spillDist s0).toReal := by
        intro s0
        have h1 : ∀ a0 aYs, (if spillOf a0 aYs = s0 then wTuple a0 aYs else 0) =
            ∑ x : BitString n with S.restrict x = a0, (X x).toReal *
              ∑ ys : Fin Ddeg → (Fin n → ZMod p) with ∀ t, S.restrict (ys t) = aYs t,
                (∏ t : Fin Ddeg, (Y (ys t)).toReal) *
                  if s0 = S.restrict (bitXor x (projModPToBits (∑ t, ys t))) then 1 else 0 := by
          intro a0 aYs
          have hsp_const : ∀ (x : BitString n) (ys : Fin Ddeg → (Fin n → ZMod p)),
              S.restrict x = a0 → (∀ t, S.restrict (ys t) = aYs t) →
              S.restrict (bitXor x (projModPToBits (∑ t, ys t))) = spillOf a0 aYs := by
            intro x ys hx hys
            funext ⟨i, hi⟩
            simp only [Finset.restrict, bitXor_apply, projModPToBits_apply, spillOf,
              Finset.sum_apply]
            have hxi : x i = a0 ⟨i, hi⟩ := by simpa [Finset.restrict] using congrFun hx ⟨i, hi⟩
            have hsumi : (∑ t : Fin Ddeg, ys t i) = ∑ t : Fin Ddeg, aYs t ⟨i, hi⟩ :=
              Finset.sum_congr rfl fun t _ => by
                simpa [Finset.restrict] using congrFun (hys t) ⟨i, hi⟩
            rw [hxi, hsumi]
          by_cases hs : spillOf a0 aYs = s0
          · simp only [hs, ↓reduceIte]
            have hinner : ∀ x, S.restrict x = a0 →
                ∑ ys : Fin Ddeg → (Fin n → ZMod p) with ∀ t, S.restrict (ys t) = aYs t,
                  (∏ t : Fin Ddeg, (Y (ys t)).toReal) *
                    (if s0 = S.restrict (bitXor x (projModPToBits (∑ t, ys t))) then 1 else 0) =
                ∏ t : Fin Ddeg, wY (aYs t) := by
              intro x hx
              have hcongr :
                  ∑ ys : Fin Ddeg → (Fin n → ZMod p) with ∀ t, S.restrict (ys t) = aYs t,
                    (∏ t : Fin Ddeg, (Y (ys t)).toReal) *
                      (if s0 = S.restrict (bitXor x (projModPToBits (∑ t, ys t))) then 1 else 0) =
                  ∑ ys : Fin Ddeg → (Fin n → ZMod p) with ∀ t, S.restrict (ys t) = aYs t,
                    ∏ t : Fin Ddeg, (Y (ys t)).toReal := by
                refine Finset.sum_congr rfl fun ys hys => ?_
                rw [hsp_const x ys hx (Finset.mem_filter.mp hys).2, hs]
                simp
              rw [hcongr]
              simp only [wY]
              rw [Finset.sum_filter]
              have hprod_ind : ∀ ys : Fin Ddeg → (Fin n → ZMod p),
                  (if ∀ t, S.restrict (ys t) =
                    aYs t then ∏ t : Fin Ddeg, (Y (ys t)).toReal else 0) =
                  ∏ t : Fin Ddeg, if S.restrict (ys t) = aYs t then (Y (ys t)).toReal else 0 := by
                intro ys
                by_cases h : ∀ t, S.restrict (ys t) = aYs t
                · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
                  exact Finset.prod_congr rfl fun t _ =>
                    (ite_eq_left_of_eq_true _ _ (eq_true (h t))).symm
                · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
                  push Not at h; rcases h with ⟨t, ht⟩
                  symm
                  exact Finset.prod_eq_zero (Finset.mem_univ t)
                    (ite_eq_right_of_eq_false _ _ (eq_false ht))
              simp_rw [hprod_ind]
              rw [← Fintype.prod_sum
                (fun t y => if S.restrict y = aYs t then (Y y).toReal else 0)]
              refine Finset.prod_congr rfl fun t _ => by rw [Finset.sum_filter]
            have hsumX :
                ∑ x : BitString n with S.restrict x = a0, (X x).toReal *
                  ∑ ys : Fin Ddeg → (Fin n → ZMod p) with ∀ t, S.restrict (ys t) = aYs t,
                    (∏ t : Fin Ddeg, (Y (ys t)).toReal) *
                      (if s0 = S.restrict (bitXor x (projModPToBits (∑ t, ys t))) then 1 else 0) =
                ∑ x : BitString n with S.restrict x =
                  a0, (X x).toReal * ∏ t : Fin Ddeg, wY (aYs t) :=
              Finset.sum_congr rfl fun x hx => by rw [hinner x (Finset.mem_filter.mp hx).2]
            rw [hsumX, ← Finset.sum_mul]
          · simp only [hs, ↓reduceIte]
            symm
            refine Finset.sum_eq_zero fun x hx => ?_
            have h0 :
                ∑ ys : Fin Ddeg → (Fin n → ZMod p) with ∀ t, S.restrict (ys t) = aYs t,
                  (∏ t : Fin Ddeg, (Y (ys t)).toReal) *
                    (if s0 = S.restrict (bitXor x (projModPToBits (∑ t, ys t))) then 1 else 0) =
                      0 := by
              refine Finset.sum_eq_zero fun ys hys => ?_
              rw [hsp_const x ys (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hys).2]
              have hne : s0 ≠ spillOf a0 aYs := Ne.symm hs
              simp only [hne, ↓reduceIte, mul_zero]
            rw [h0, mul_zero]
        simp_rw [h1]
        have hYsum : ∀ x : BitString n,
            ∑ aYs : Fin Ddeg → (S → ZMod p),
              ∑ ys : Fin Ddeg → (Fin n → ZMod p) with ∀ t, S.restrict (ys t) = aYs t,
                (∏ t : Fin Ddeg, (Y (ys t)).toReal) *
                  (if s0 = S.restrict (bitXor x (projModPToBits (∑ t, ys t))) then (1 : ℝ) else 0) =
            ∑ ys : Fin Ddeg → (Fin n → ZMod p),
              (∏ t : Fin Ddeg, (Y (ys t)).toReal) *
                (if s0 = S.restrict (bitXor x (projModPToBits (∑ t,
                  ys t))) then (1 : ℝ) else 0) := by
          intro x
          have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Fin Ddeg → (Fin n → ZMod p)))
            (fun ys t => S.restrict (ys t))
            (fun ys => (∏ t : Fin Ddeg, (Y (ys t)).toReal) *
              if s0 = S.restrict (bitXor x (projModPToBits (∑ t, ys t))) then 1 else 0)
          rw [← hfib]
          refine Finset.sum_congr rfl fun aYs _ => Finset.sum_congr ?_ fun _ _ => rfl
          ext ys; simp [Finset.mem_filter, funext_iff]
        calc ∑ a0 : S → Bool, ∑ aYs : Fin Ddeg → (S → ZMod p),
                ∑ x : BitString n with S.restrict x = a0, (X x).toReal *
                  ∑ ys : Fin Ddeg → (Fin n → ZMod p) with ∀ t, S.restrict (ys t) = aYs t,
                    (∏ t : Fin Ddeg, (Y (ys t)).toReal) *
                      (if s0 = S.restrict (bitXor x (projModPToBits (∑ t,
                        ys t))) then (1 : ℝ) else 0)
            = ∑ a0 : S → Bool, ∑ x : BitString n with S.restrict x = a0, (X x).toReal *
                ∑ ys : Fin Ddeg → (Fin n → ZMod p),
                  (∏ t : Fin Ddeg, (Y (ys t)).toReal) *
                    (if s0 = S.restrict (bitXor x (projModPToBits (∑ t,
                      ys t))) then (1 : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun a0 _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, hYsum x]
          _ = ∑ x : BitString n, (X x).toReal *
                ∑ ys : Fin Ddeg → (Fin n → ZMod p),
                  (∏ t : Fin Ddeg, (Y (ys t)).toReal) *
                    (if s0 = S.restrict (bitXor x (projModPToBits (∑ t,
                      ys t))) then (1 : ℝ) else 0) :=
                Finset.sum_fiberwise (Finset.univ : Finset (BitString n)) S.restrict _
          _ = (spillDist s0).toReal := by
                simp only [spillDist, pmfXor_eq_bind]
                rw [PMF.map_bind, PMF.bind_apply, tsum_fintype,
                  ENNReal.toReal_sum (fun x _ =>
                    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [ENNReal.toReal_mul, PMF.map_comp, PMF.map_comp, PMF.map_apply, tsum_fintype,
                  ENNReal.toReal_sum (fun y _ => by
                    split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
                congr 1
                have h2 := hsum_pmf_toReal Ddeg
                  (fun y => if s0 = S.restrict (bitXor x (projModPToBits y)) then (1 : ℝ) else 0)
                rw [← h2]
                refine Finset.sum_congr rfl fun y _ => by
                  simp only [Function.comp_apply]; split_ifs <;> simp
      symm
      simp only [hybridDist, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ =>
          ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
        ENNReal.toReal_mul]
      simp_rw [← hspill_wt, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a0 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun aYs _ => ?_
      rw [Finset.sum_eq_single (spillOf a0 aYs)]
      · simp
      · intro s0 _ hs0; simp [Ne.symm hs0]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Combine `hsum_actual`, `hsum_hybrid`, and `hfools_fixSpill` by triangle inequality!
    rw [Cslib.Probability.PMF.dist_eq]
    calc (∑ g : G, |(((pmfXor X Z).map B.eval) g).toReal - (hybridDist g).toReal|) / 2
        = (∑ g : G, |∑ a0 : S → Bool, ∑ aYs : Fin Ddeg → (S → ZMod p),
            wTuple a0 aYs *
              ((((pmfXor (padX a0)
                  ((pmfSumModPList (List.ofFn fun t => padY (aYs t))).map projModPToBits)).map
                (fixEval (spillOf a0 aYs))) g).toReal -
               (((uniformBits n).map (fixEval (spillOf a0 aYs))) g).toReal)|) / 2 := by
            congr 1; refine Finset.sum_congr rfl fun g _ => ?_
            rw [← hsum_actual g, ← hsum_hybrid g, ← Finset.sum_sub_distrib]
            congr 1; refine Finset.sum_congr rfl fun a0 _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun aYs _ => by ring
      _ ≤ (∑ g : G, ∑ a0 : S → Bool, ∑ aYs : Fin Ddeg → (S → ZMod p),
            wTuple a0 aYs *
              |(((pmfXor (padX a0)
                  ((pmfSumModPList (List.ofFn fun t => padY (aYs t))).map projModPToBits)).map
                (fixEval (spillOf a0 aYs))) g).toReal -
               (((uniformBits n).map (fixEval (spillOf a0 aYs))) g).toReal|) / 2 := by
            gcongr with g _
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            refine Finset.sum_le_sum fun a0 _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
            refine Finset.sum_le_sum fun aYs _ => ?_
            rw [abs_mul, abs_of_nonneg (hwT_nn a0 aYs)]
      _ = ∑ a0 : S → Bool, ∑ aYs : Fin Ddeg → (S → ZMod p), wTuple a0 aYs *
            dist ((pmfXor (padX a0)
                ((pmfSumModPList (List.ofFn fun t => padY (aYs t))).map projModPToBits)).map
              (fixEval (spillOf a0 aYs)))
              ((uniformBits n).map (fixEval (spillOf a0 aYs))) := by
            rw [Finset.sum_comm, Finset.sum_div]
            refine Finset.sum_congr rfl fun a0 _ => ?_
            rw [Finset.sum_comm, Finset.sum_div]
            refine Finset.sum_congr rfl fun aYs _ => ?_
            rw [← Finset.mul_sum, mul_div_assoc, Cslib.Probability.PMF.dist_eq]
      _ ≤ ∑ a0 : S → Bool, ∑ aYs : Fin Ddeg → (S → ZMod p), wTuple a0 aYs * (ε / 2) := by
            refine Finset.sum_le_sum fun a0 _ => Finset.sum_le_sum fun aYs _ => ?_
            by_cases hpos : 0 < wTuple a0 aYs
            · have hwX_pos : 0 < wX a0 := by
                by_contra h; push Not at h
                have h0 : wX a0 = 0 := le_antisymm h (hwX_nn a0)
                simp [wTuple, h0] at hpos
              have hwY_pos : ∀ t : Fin Ddeg, 0 < wY (aYs t) := by
                intro t
                by_contra h; push Not at h
                have h0 : wY (aYs t) = 0 := le_antisymm h (hwY_nn (aYs t))
                have hp0 : ∏ s : Fin Ddeg, wY (aYs s) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_univ t) h0
                simp [wTuple, hp0] at hpos
              have hX'_bias : IsSmallBias ((2 : ℝ) ^ (q + 1) * γ) (padX a0) := by
                simp only [padX, hwX_pos, ↓reduceDIte]
                exact (hex_padX a0 hwX_pos).choose_spec.1
              have hYs'_bias : ∀ W ∈ List.ofFn (fun t => padY (aYs t)),
                  IsSmallBiasModP ((p : ℝ) ^ (q + 1) * δ) W := by
                intro W hW
                rcases List.mem_ofFn.mp hW with ⟨t, rfl⟩
                simp only [padY, hwY_pos t, ↓reduceDIte]
                exact (hex_padY (aYs t) (hwY_pos t)).choose_spec.1
              exact mul_le_mul_of_nonneg_left
                (hfools_fixSpill (spillOf a0 aYs) (padX a0) _ List.length_ofFn hX'_bias hYs'_bias)
                hpos.le
            · simp [le_antisymm (not_lt.mp hpos) (hwT_nn a0 aYs)]
      _ = ε / 2 := by simp_rw [← Finset.sum_mul]; rw [hwT_sum, one_mul]
  exact (dist_triangle _ hybridDist _).trans (by linarith [hstepA, hstepB])

end Papers.arxiv_2506_01832
