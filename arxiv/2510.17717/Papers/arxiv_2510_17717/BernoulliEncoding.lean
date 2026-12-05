module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "Unifying the Landscape of
   Super-Logarithmic Dynamic Cell-Probe Lower Bounds", arXiv:2510.17717,
   https://arxiv.org/abs/2510.17717. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17717.ChebyshevApprox
public import Papers.arxiv_2510_17717.Defs
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cell-Snapshot Encodings, I.I.D. Bernoulli Sampling, and Newton Polynomial Weights

Auxiliary probability and encoding machinery for the static-cache cell-probe simulation
(`LySimulation.lean`) and the randomized guess process (`CombinatorialLB.lean`):

* `lyMsgBits`, `encodeSubset`, `lookupEncoded`: deterministic encoding of bounded-size cell-value
  snapshots into `lyMsgBits cells w L` bits;
* `bernoulliPMF`, `iidBernoulli`, `expect_iidBernoulli_split`, `chernoff_bernoulli_gt_eight`:
  product `Ber(p)` measures and an exponential Chernoff truncation bound;
* `stepPre`, `polyWeight`, `stepPre_iterate_polyWeight_zero`: forward-shift binomial operator and
  Newton-basis weights turning `Poly.eval r` into an iterated `Ber(p)` expectation.

## Main definitions

* `Papers.arxiv_2510_17717.lyMsgBits`: bit-length budget for encoding `L` cell-word pairs.
* `Papers.arxiv_2510_17717.bernoulliPMF`: Bernoulli distribution `Ber(p)` on `Bool`.
* `Papers.arxiv_2510_17717.iidBernoulli`: product of `m` i.i.d. `Ber(p)` coordinates.
* `Papers.arxiv_2510_17717.stepPre`, `Papers.arxiv_2510_17717.polyWeight`: forward shift and
  Newton-basis weight sequence.

## Main results

* `Papers.arxiv_2510_17717.card_cellSnapshotMsg_le`: message space size bound `≤ 2^(lyMsgBits)`.
* `Papers.arxiv_2510_17717.chernoff_bernoulli_gt_eight`: exponential Chernoff bound
  `Pr[|U ∩ R| > ⌊8 p S⌋] ≤ exp(-6 p S)`.
* `Papers.arxiv_2510_17717.stepPre_iterate_polyWeight_zero`:
  `(stepPre p)^[r] (polyWeight P p) 0 = (1 - p)^r * P.eval r`.
-/

public section

namespace Papers.arxiv_2510_17717

open Cslib.CellProbe Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

/-! ### Bit-Length Encoding Budget for Cell-Snapshot Messages -/

/-- Exact bit-length upper bound for encoding `L` optional `(cell, word)` pairs plus one abort
symbol `⊥`: `L * (w + Nat.clog 2 (cells + 1)) + 1`. When `cells < 2 ^ w`,
`Nat.clog 2 (cells + 1) ≤ w`, so this is at most `2 * L * w + 1`. -/
@[expose] def lyMsgBits (cells w L : ℕ) : ℕ :=
  L * (w + Nat.clog 2 (cells + 1)) + 1

theorem lyMsgBits_eq (cells w L : ℕ) :
    lyMsgBits cells w L = L * (w + Nat.clog 2 (cells + 1)) + 1 := rfl

theorem card_cellSnapshotMsg_le (cells w L : ℕ) :
    Fintype.card (Option (Fin L → Option (Fin cells × Fin (2 ^ w)))) ≤
      2 ^ lyMsgBits cells w L := by
  have h1 : cells * 2 ^ w + 1 ≤ 2 ^ (w + Nat.clog 2 (cells + 1)) := by
    have hw : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    have hclog : cells + 1 ≤ 2 ^ Nat.clog 2 (cells + 1) :=
      Nat.le_pow_clog (by norm_num) (cells + 1)
    calc cells * 2 ^ w + 1
        ≤ cells * 2 ^ w + 2 ^ w := Nat.add_le_add_left hw _
      _ = (cells + 1) * 2 ^ w := by ring
      _ ≤ 2 ^ Nat.clog 2 (cells + 1) * 2 ^ w := Nat.mul_le_mul_right _ hclog
      _ = 2 ^ (w + Nat.clog 2 (cells + 1)) := by rw [← pow_add, add_comm]
  have hpow : (cells * 2 ^ w + 1) ^ L ≤ 2 ^ (L * (w + Nat.clog 2 (cells + 1))) := by
    calc (cells * 2 ^ w + 1) ^ L
        ≤ (2 ^ (w + Nat.clog 2 (cells + 1))) ^ L := Nat.pow_le_pow_left h1 L
      _ = 2 ^ (L * (w + Nat.clog 2 (cells + 1))) := by rw [← pow_mul, mul_comm]
  have hpos : 1 ≤ 2 ^ (L * (w + Nat.clog 2 (cells + 1))) := Nat.one_le_two_pow
  simp only [Fintype.card_option, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ, lyMsgBits]
  rw [pow_succ, mul_two]
  omega

/-- Deterministic encoding of a finset `A : Finset (Fin cells)` with `A.card ≤ L` and a memory
`m : Mem cells w` into `Fin L → Option (Fin cells × Fin (2 ^ w))`. -/
noncomputable def encodeSubset {cells w : ℕ} (L : ℕ) (A : Finset (Fin cells)) (m : Mem cells w) :
    Fin L → Option (Fin cells × Fin (2 ^ w)) :=
  fun i =>
    let lst := A.toList
    if h : i.1 < lst.length then
      let c := lst.get ⟨i.1, h⟩
      some (c, m c)
    else none

/-- Lookup of a cell `c` in an encoded snapshot `enc`. -/
def lookupEncoded {cells w L : ℕ} (enc : Fin L → Option (Fin cells × Fin (2 ^ w)))
    (c : Fin cells) : Option (Fin (2 ^ w)) :=
  match (List.finRange L).find? (fun i =>
      match enc i with | some (c', _) => c' == c | none => false) with
  | some i => (enc i).map Prod.snd
  | none => none

theorem lookupEncoded_encodeSubset {cells w L : ℕ} {A : Finset (Fin cells)}
    (hcard : A.card ≤ L) (m : Mem cells w) (c : Fin cells) :
    lookupEncoded (encodeSubset L A m) c = if c ∈ A then some (m c) else none := by
  dsimp only [lookupEncoded]
  have hlen : A.toList.length = A.card := Finset.length_toList A
  split_ifs with hc
  · have hmem : c ∈ A.toList := Finset.mem_toList.mpr hc
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
    have hidxL : idx < L := lt_of_lt_of_le (hlen ▸ hidx_lt) hcard
    have hex : ∃ i ∈ List.finRange L,
        (match encodeSubset L A m i with | some (c', _) => c' == c | none => false) = true := by
      refine ⟨⟨idx, hidxL⟩, List.mem_finRange _, ?_⟩
      dsimp only [encodeSubset]
      rw [dite_eq_left hidx_lt]
      simp [hidx_eq]
    obtain ⟨i₀, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    rw [hfind]
    have hpred := List.find?_some hfind
    dsimp only [encodeSubset] at hpred ⊢
    by_cases hi0 : i₀.1 < A.toList.length
    · rw [dite_eq_left hi0] at hpred ⊢
      simp only [beq_iff_eq] at hpred
      simp only [Option.map_some, Option.some.injEq]
      exact congrArg m hpred
    · rw [dite_eq_right hi0] at hpred
      simp at hpred
  · cases hfind : (List.finRange L).find? (fun i =>
        match encodeSubset L A m i with | some (c', _) => c' == c | none => false) with
    | none => rfl
    | some i₀ =>
      exfalso
      have hpred := List.find?_some hfind
      dsimp only [encodeSubset] at hpred
      by_cases hi0 : i₀.1 < A.toList.length
      · rw [dite_eq_left hi0] at hpred
        simp only [beq_iff_eq] at hpred
        have hmem : A.toList.get ⟨i₀.1, hi0⟩ ∈ A.toList := List.get_mem _ _
        rw [hpred, Finset.mem_toList] at hmem
        exact hc hmem
      · rw [dite_eq_right hi0] at hpred
        simp at hpred

/-! ### I.I.D. Bernoulli Product Measure and Chernoff Truncation Bound -/

/-- Bernoulli distribution on `Bool` with parameter `p ∈ [0, 1]`. -/
noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hp0 (by linarith), add_sub_cancel, ENNReal.ofReal_one])

theorem bernoulliPMF_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    (bernoulliPMF p hp0 hp1 b).toReal = if b then p else 1 - p := by
  cases b <;> simp [bernoulliPMF, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal (show 0 ≤ 1 - p by linarith)]

/-- Product of `cells` i.i.d. `Ber(p)` bits. -/
noncomputable def iidBernoulli (cells : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (Fin cells → Bool) :=
  PMF.pi (fun _ : Fin cells => bernoulliPMF p hp0 hp1)

theorem iidBernoulli_toReal (cells : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (R : Fin cells → Bool) :
    (iidBernoulli cells p hp0 hp1 R).toReal = ∏ c : Fin cells, (if R c then p else 1 - p) := by
  dsimp only [iidBernoulli]
  rw [PMF.pi_apply, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun c _ => bernoulliPMF_toReal p hp0 hp1 (R c)

/-- Factoring out a single independent Bernoulli coordinate `c` from an expectation. -/
theorem expect_iidBernoulli_split {cells : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin cells) (g₀ g₁ : (Fin cells → Bool) → ℝ)
    (hg₀ : ∀ R b, g₀ (Function.update R c b) = g₀ R)
    (hg₁ : ∀ R b, g₁ (Function.update R c b) = g₁ R) :
    ∑ R : Fin cells → Bool,
        (iidBernoulli cells p hp0 hp1 R).toReal * (if R c then g₁ R else g₀ R) =
      p * (∑ R : Fin cells → Bool, (iidBernoulli cells p hp0 hp1 R).toReal * g₁ R) +
      (1 - p) * (∑ R : Fin cells → Bool, (iidBernoulli cells p hp0 hp1 R).toReal * g₀ R) := by
  let e : (Fin cells → Bool) ≃ Bool × ({j : Fin cells // j ≠ c} → Bool) :=
    { toFun := fun R => (R c, fun j => R j.1)
      invFun := fun p' j => if h : j = c then p'.1 else p'.2 ⟨j, h⟩
      left_inv := fun R => by
        funext j; dsimp only; split_ifs with h
        · subst h; rfl
        · rfl
      right_inv := fun ⟨b, f⟩ => by
        refine Prod.ext (by simp) ?_
        funext j
        simp [j.2] }
  have hw (b : Bool) (f : {j : Fin cells // j ≠ c} → Bool) :
      (iidBernoulli cells p hp0 hp1 (e.symm (b, f))).toReal =
        (if b then p else 1 - p) *
          ∏ j : {j : Fin cells // j ≠ c}, (if f j then p else 1 - p) := by
    rw [iidBernoulli_toReal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c)]
    congr 1
    · simp [e]
    · symm
      refine Finset.prod_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩
      · intro j₁ _ j₂ _ h; exact Subtype.ext h
      · intro j hj; exact ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩
      · intro j _; simp [e, j.2]
  have hind (h : (Fin cells → Bool) → ℝ) (hh : ∀ R b, h (Function.update R c b) = h R)
      (b₁ b₂ : Bool) (f : {j : Fin cells // j ≠ c} → Bool) :
      h (e.symm (b₁, f)) = h (e.symm (b₂, f)) := by
    have hupd : e.symm (b₁, f) = Function.update (e.symm (b₂, f)) c b₁ := by
      funext j; by_cases hj : j = c <;> simp [e, hj]
    rw [hupd, hh]
  have hsum_h (h : (Fin cells → Bool) → ℝ) (hh : ∀ R b, h (Function.update R c b) = h R) :
      ∑ R : Fin cells → Bool, (iidBernoulli cells p hp0 hp1 R).toReal * h R =
        ∑ f : {j : Fin cells // j ≠ c} → Bool,
          (∏ j : {j : Fin cells // j ≠ c}, (if f j then p else 1 - p)) * h (e.symm (false, f)) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Fintype.sum_bool, hw true f, hw false f, hind h hh true false f]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right, hsum_h g₁ hg₁, hsum_h g₀ hg₀,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fintype.sum_bool, hw true f, hw false f]
  have ht : e.symm (true, f) c = true := by simp [e]
  have hf : e.symm (false, f) c = false := by simp [e]
  rw [ht, hf, hind g₁ hg₁ true false f]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

/-- Exponential Chernoff bound: for `U : Finset (Fin cells)` with `U.card ≤ S` and `p ∈ [0, 1]`,
`Pr_{R ~ Ber(p)}[|U ∩ R| > ⌊8 p S⌋] ≤ exp(-6 p S)`. -/
theorem chernoff_bernoulli_gt_eight {cells S : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (U : Finset (Fin cells)) (hU : U.card ≤ S) :
    ∑ R : Fin cells → Bool,
        (iidBernoulli cells p hp0 hp1 R).toReal *
          (if Nat.floor (8 * p * (S : ℝ)) < (U.filter fun c => R c = true).card then (1 : ℝ) else 0)
      ≤ Real.exp (-(6 * p * (S : ℝ))) := by
  have hmgf : ∑ R : Fin cells → Bool,
        (iidBernoulli cells p hp0 hp1 R).toReal *
          Real.exp (((U.filter fun c => R c = true).card : ℕ) : ℝ) ≤
      Real.exp (2 * p * (S : ℝ)) := by
    have hprod_eq (R : Fin cells → Bool) :
        (iidBernoulli cells p hp0 hp1 R).toReal *
            Real.exp (((U.filter fun c => R c = true).card : ℕ) : ℝ) =
          ∏ c : Fin cells,
            (if R c then p else 1 - p) * (if c ∈ U ∧ R c = true then Real.exp 1 else 1) := by
      have hexp_prod : Real.exp (((U.filter fun c => R c = true).card : ℕ) : ℝ) =
          ∏ c : Fin cells, if c ∈ U ∧ R c = true then Real.exp 1 else 1 := by
        have hcard_sum : (((U.filter fun c => R c = true).card : ℕ) : ℝ) =
            ∑ c : Fin cells, if c ∈ U ∧ R c = true then (1 : ℝ) else 0 := by
          rw [Finset.sum_boole]
          congr 1
          refine Finset.card_bij (fun c _ => c) ?_ ?_ ?_
          · intro c hc
            obtain ⟨hcU, hcR⟩ := Finset.mem_filter.mp hc
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcU, hcR⟩
          · intro _ _ _ _ h; exact h
          · intro c hc
            obtain ⟨-, hcU, hcR⟩ := Finset.mem_filter.mp hc
            exact ⟨c, Finset.mem_filter.mpr ⟨hcU, hcR⟩, rfl⟩
        rw [hcard_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun c _ => by split_ifs <;> simp
      rw [iidBernoulli_toReal, hexp_prod, ← Finset.prod_mul_distrib]
    simp_rw [hprod_eq]
    rw [(Fintype.prod_sum fun (c : Fin cells) (b : Bool) =>
      (if b then p else 1 - p) * (if c ∈ U ∧ b = true then Real.exp 1 else 1)).symm]
    have hfac (c : Fin cells) :
        (∑ b : Bool, (if b then p else 1 - p) * (if c ∈ U ∧ b = true then Real.exp 1 else 1)) =
          if c ∈ U then 1 + (Real.exp 1 - 1) * p else 1 := by
      rw [Fintype.sum_bool]
      by_cases hc : c ∈ U <;> simp [hc]; ring
    simp only [hfac, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hbase : 1 + (Real.exp 1 - 1) * p ≤ Real.exp (2 * p) := by
      have he1 : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
      have h1 : 1 + (Real.exp 1 - 1) * p ≤ 1 + 2 * p := by nlinarith
      exact h1.trans (by linarith [Real.add_one_le_exp (2 * p)])
    have hbase_nn : 0 ≤ 1 + (Real.exp 1 - 1) * p := by
      have : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      nlinarith
    calc (1 + (Real.exp 1 - 1) * p) ^ U.card
        ≤ (Real.exp (2 * p)) ^ U.card := pow_le_pow_left₀ hbase_nn hbase _
      _ = Real.exp ((U.card : ℝ) * (2 * p)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (2 * p * (S : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hUS : (U.card : ℝ) ≤ (S : ℝ) := by exact_mod_cast hU
          nlinarith
  have hmarkov : Real.exp (8 * p * (S : ℝ)) *
        (∑ R : Fin cells → Bool, (iidBernoulli cells p hp0 hp1 R).toReal *
          (if Nat.floor (8 * p * (S : ℝ)) < (U.filter fun c => R c = true).card
            then (1 : ℝ) else 0)) ≤
      Real.exp (2 * p * (S : ℝ)) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun R _ => ?_).trans hmgf
    split_ifs with hgt
    · rw [mul_one]
      have hreal : 8 * p * (S : ℝ) ≤ ((U.filter fun c => R c = true).card : ℝ) :=
        le_of_lt ((Nat.floor_lt (by positivity)).mp hgt)
      calc Real.exp (8 * p * (S : ℝ)) * (iidBernoulli cells p hp0 hp1 R).toReal
          = (iidBernoulli cells p hp0 hp1 R).toReal * Real.exp (8 * p * (S : ℝ)) := mul_comm _ _
        _ ≤ (iidBernoulli cells p hp0 hp1 R).toReal *
              Real.exp (((U.filter fun c => R c = true).card : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hreal) ENNReal.toReal_nonneg
    · simp only [mul_zero]; positivity
  rw [← le_div_iff₀' (Real.exp_pos (8 * p * (S : ℝ)))] at hmarkov
  refine hmarkov.trans_eq ?_
  rw [← Real.exp_sub]; congr 1; ring

/-! ### Forward-Shift Operator and Newton-Basis Polynomial Weights -/

/-- Forward shift of a weight sequence `h : ℕ → ℝ` under one `Ber(p)` wrong-branch step:
`(stepPre p h) y = (1 - p) * h y + p * h (y + 1)`. -/
@[expose] def stepPre (p : ℝ) (h : ℕ → ℝ) : ℕ → ℝ :=
  fun y => (1 - p) * h y + p * h (y + 1)

theorem stepPre_iterate_eq_binomial (p : ℝ) (g : ℕ → ℝ) (r y : ℕ) :
    (stepPre p)^[r] g y =
      ∑ j ∈ Finset.range (r + 1),
        (Nat.choose r j : ℝ) * p ^ j * (1 - p) ^ (r - j) * g (y + j) := by
  induction r generalizing y with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    dsimp only [stepPre]
    rw [ih y, ih (y + 1), Finset.mul_sum, Finset.mul_sum]
    have h1 : (∑ j ∈ Finset.range (r + 1),
          (1 - p) * ((Nat.choose r j : ℝ) * p ^ j * (1 - p) ^ (r - j) * g (y + j))) =
        (1 - p) ^ (r + 1) * g y +
        ∑ j ∈ Finset.range r,
          (Nat.choose r (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (r - j) * g (y + (j + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, add_zero, one_mul,
        mul_one]
      rw [add_comm]
      congr 1
      · rw [pow_succ']; ring
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < r := Finset.mem_range.mp hj
        have hsub : r - j = (r - (j + 1)) + 1 := by omega
        rw [hsub, pow_succ']; ring
    have h2 : (∑ j ∈ Finset.range (r + 1),
          p * ((Nat.choose r j : ℝ) * p ^ j * (1 - p) ^ (r - j) * g (y + 1 + j))) =
        (∑ j ∈ Finset.range r,
          (Nat.choose r j : ℝ) * p ^ (j + 1) * (1 - p) ^ (r - j) * g (y + (j + 1))) +
        p ^ (r + 1) * g (y + (r + 1)) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, mul_one]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ', show y + 1 + j = y + (j + 1) by omega]; ring
      · rw [pow_succ', show y + 1 + r = y + (r + 1) by omega]; ring
    have hrhs : (∑ j ∈ Finset.range (r + 2),
          (Nat.choose (r + 1) j : ℝ) * p ^ j * (1 - p) ^ (r + 1 - j) * g (y + j)) =
        (1 - p) ^ (r + 1) * g y +
        (∑ j ∈ Finset.range r,
          (Nat.choose (r + 1) (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (r - j) * g (y + (j + 1))) +
        p ^ (r + 1) * g (y + (r + 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, mul_one,
        Nat.choose_zero_right, Nat.sub_zero, add_zero, Nat.add_sub_add_right]
      ring
    rw [h1, h2, hrhs]
    have hmid : (∑ j ∈ Finset.range r,
          (Nat.choose r (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (r - j) * g (y + (j + 1))) +
        (∑ j ∈ Finset.range r,
          (Nat.choose r j : ℝ) * p ^ (j + 1) * (1 - p) ^ (r - j) * g (y + (j + 1))) =
        ∑ j ∈ Finset.range r,
          (Nat.choose (r + 1) (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (r - j) * g (y + (j + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by
        rw [Nat.choose_succ_succ, Nat.cast_add]; simp only [Nat.succ_eq_add_one]; ring
    linarith

/-- Newton-basis polynomial weight `g_P(y) = newtonCoeff P y * ((1 - p) / p)^y` for `y ≤ deg(P)`,
else `0`. -/
@[expose] noncomputable def polyWeight (P : Polynomial ℝ) (p : ℝ) (y : ℕ) : ℝ :=
  if y ≤ P.natDegree then newtonCoeff P y * ((1 - p) / p) ^ y else 0

theorem polyWeight_apply (P : Polynomial ℝ) (p : ℝ) (y : ℕ) :
    polyWeight P p y = if y ≤ P.natDegree then newtonCoeff P y * ((1 - p) / p) ^ y else 0 := rfl

theorem stepPre_iterate_polyWeight_zero (P : Polynomial ℝ) {p : ℝ} (hp : p ≠ 0) (r : ℕ) :
    (stepPre p)^[r] (polyWeight P p) 0 = (1 - p) ^ r * P.eval (r : ℝ) := by
  rw [stepPre_iterate_eq_binomial, eval_nat_eq_sum_newtonCoeff, Finset.mul_sum]
  let N := max r P.natDegree
  have h1 : (∑ j ∈ Finset.range (r + 1),
        (Nat.choose r j : ℝ) * p ^ j * (1 - p) ^ (r - j) * polyWeight P p (0 + j)) =
      ∑ j ∈ Finset.range (N + 1),
        (Nat.choose r j : ℝ) * p ^ j * (1 - p) ^ (r - j) * polyWeight P p j := by
    have hsub : Finset.range (r + 1) ⊆ Finset.range (N + 1) :=
      Finset.range_mono (by dsimp only [N]; omega)
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j _ => by simp
    · intro j _ hnot
      have hgt : r < j := by simp only [Finset.mem_range] at hnot; omega
      simp [Nat.choose_eq_zero_of_lt hgt]
  have h2 : (∑ y ∈ Finset.range (P.natDegree + 1),
        (1 - p) ^ r * (newtonCoeff P y * (Nat.choose r y : ℝ))) =
      ∑ j ∈ Finset.range (N + 1),
        if j ≤ P.natDegree then (1 - p) ^ r * (newtonCoeff P j * (Nat.choose r j : ℝ)) else 0 := by
    have hsub : Finset.range (P.natDegree + 1) ⊆ Finset.range (N + 1) :=
      Finset.range_mono (by dsimp only [N]; omega)
    calc ∑ y ∈ Finset.range (P.natDegree + 1),
          (1 - p) ^ r * (newtonCoeff P y * (Nat.choose r y : ℝ))
        = ∑ j ∈ Finset.range (P.natDegree + 1),
            if j ≤ P.natDegree then (1 - p) ^ r * (newtonCoeff P j * (Nat.choose r j : ℝ))
            else 0 := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      _ = ∑ j ∈ Finset.range (N + 1),
            if j ≤ P.natDegree then (1 - p) ^ r * (newtonCoeff P j * (Nat.choose r j : ℝ))
            else 0 := by
          refine Finset.sum_subset hsub fun j _ hnot => ?_
          have hgt : ¬ j ≤ P.natDegree := by simp only [Finset.mem_range] at hnot; omega
          rw [ite_eq_right hgt]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [polyWeight]
  by_cases hjP : j ≤ P.natDegree
  · rw [ite_eq_left hjP, ite_eq_left hjP]
    by_cases hjr : j ≤ r
    · have hpow : p ^ j * (1 - p) ^ (r - j) * ((1 - p) / p) ^ j = (1 - p) ^ r := by
        rw [div_pow]
        have hpj : p ^ j ≠ 0 := pow_ne_zero j hp
        calc p ^ j * (1 - p) ^ (r - j) * ((1 - p) ^ j / p ^ j)
            = (p ^ j / p ^ j) * ((1 - p) ^ (r - j) * (1 - p) ^ j) := by ring
          _ = 1 * (1 - p) ^ (r - j + j) := by rw [div_self hpj, ← pow_add]
          _ = (1 - p) ^ r := by rw [one_mul, Nat.sub_add_cancel hjr]
      calc (Nat.choose r j : ℝ) * p ^ j * (1 - p) ^ (r - j) *
              (newtonCoeff P j * ((1 - p) / p) ^ j)
          = (p ^ j * (1 - p) ^ (r - j) * ((1 - p) / p) ^ j) *
              (newtonCoeff P j * (Nat.choose r j : ℝ)) := by ring
        _ = (1 - p) ^ r * (newtonCoeff P j * (Nat.choose r j : ℝ)) := by rw [hpow]
    · have hgt : r < j := by omega
      simp [Nat.choose_eq_zero_of_lt hgt]
  · rw [ite_eq_right hjP, ite_eq_right hjP, mul_zero]

end Papers.arxiv_2510_17717
