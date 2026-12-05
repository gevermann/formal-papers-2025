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

public import Papers.arxiv_2510_17717.MainTheorem
public import Papers.arxiv_2510_17717.MinEntropyChainRule
public import Papers.arxiv_2510_17717.MinEntropyChainRuleCounterexample
public import TauCeti.Probability.McDiarmid.Independent
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized 0-XOR Definitions, Min-Entropy Tail, and KKL Bounds (`arxiv-2510.17717`, Section 5.2)

Formalizes the Generalized 0-XOR problem (`main.tex:1324-1330`), its uniform probability and row
normalization identities, and Sections 5.2.1–5.2.3 (`prop:good_MB`, `lem:good_MB`,
`fact:mcdiarmid`, `lem:inductive_2` notes, `lem:KKL_applied`, and `cor:kkl_applied`).

## Main definitions

* `Papers.arxiv_2510_17717.ZeroXorTable`, `Papers.arxiv_2510_17717.ZeroXorQuery`: table and
  query types for `D` columns, `R` rows, and `M` entries per row.
* `Papers.arxiv_2510_17717.zeroXorColParity`, `Papers.arxiv_2510_17717.zeroXorEpoch`: single
  column 0-XOR parity and `AND` over `D` columns.
* `Papers.arxiv_2510_17717.zeroXorGMP`: multi-epoch `OR` Generalized Multiphase Problem for
  0-XOR (`main.tex:1326-1330`).

## Main results

* `Papers.arxiv_2510_17717.prop_good_MB` (`prop:good_MB`): prefix min-entropy bucketing on blocks.
* `Papers.arxiv_2510_17717.lem_good_MB` (`lem:good_MB`): column-wise average min-entropy tail
  bound `D · 2 ^ (-Δ)`.
* `Papers.arxiv_2510_17717.fact_mcdiarmid` (`fact:mcdiarmid`): lower-tail McDiarmid inequality
  (with the corrected negative exponent).
* `Papers.arxiv_2510_17717.avgMinEntropy_block_bounded_diff` and
  `Papers.arxiv_2510_17717.lem_inductive_2_counterexample` (`lem:inductive_2`).
* `Papers.arxiv_2510_17717.lem_KKL_applied` (`lem:KKL_applied`) and
  `Papers.arxiv_2510_17717.cor_kkl_applied` (`cor:kkl_applied`, sharp `2 ^ (-R)` bound).
-/

public section

namespace Papers.arxiv_2510_17717

open Cslib Cslib.BitString Cslib.CellProbe Cslib.Probability Cslib.Probability.PMF Finset
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-! ### 0-XOR Problem Definitions and Basic Uniform Probabilities (`main.tex:1324-1330`) -/

/-- A 0-XOR update table for one epoch: `D` columns, `R` rows, `M` bits per row. -/
abbrev ZeroXorTable (D R M : ℕ) : Type := Fin D → Fin R → Fin M → Bool

/-- A 0-XOR query for one epoch: for each column `d : Fin D` and row `r : Fin R`, selects one
entry `ς d r : Fin M` (`main.tex:1326-1328`). -/
abbrev ZeroXorQuery (D R M : ℕ) : Type := Fin D → Fin R → Fin M

/-- Column 0-XOR predicate `⟨σ, col⟩`: `true` iff the XOR (sum mod 2) of the `R` selected entries
is `0`. -/
@[expose] def zeroXorColParity {R M : ℕ} (σ : Fin R → Fin M) (col : Fin R → Fin M → Bool) : Bool :=
  decide ((∑ r : Fin R, (col r (σ r)).toNat) % 2 = 0)

/-- Single-epoch 0-XOR function `f_i(ς, T) = AND_{d ∈ [D]} ⟨ς[d], T[d]⟩` (`main.tex:1328`). -/
@[expose] def zeroXorEpoch {D R M : ℕ} (ς : ZeroXorQuery D R M) (T : ZeroXorTable D R M) : Bool :=
  decide (∀ d : Fin D, zeroXorColParity (ς d) (T d) = true)

theorem zeroXorEpoch_eq_true_iff {D R M : ℕ} (ς : ZeroXorQuery D R M) (T : ZeroXorTable D R M) :
    zeroXorEpoch ς T = true ↔ ∀ d : Fin D, zeroXorColParity (ς d) (T d) = true :=
  decide_eq_true_iff

/-- Packing `(d, r, m) ∈ Fin D × Fin R × Fin M` into `Fin (D * R * M)`. -/
@[expose] def zeroXorPack {D R M : ℕ} (d : Fin D) (r : Fin R) (m : Fin M) : Fin (D * R * M) :=
  finProdFinEquiv (finProdFinEquiv (d, r), m)

/-- Equivalence between `k = 1` epoch update vectors of length `D * R * M` and `ZeroXorTable`. -/
@[expose] def zeroXorTableEquiv (D R M : ℕ) :
    (Fin (D * R * M) → (Fin 1 → Bool)) ≃ ZeroXorTable D R M where
  toFun t d r m := t (zeroXorPack d r m) 0
  invFun T idx _ :=
    let p := finProdFinEquiv.symm idx
    let dr := finProdFinEquiv.symm p.1
    T dr.1 dr.2 p.2
  left_inv t := by
    funext idx b
    have hb : b = 0 := Fin.eq_zero b
    subst hb
    dsimp only [zeroXorPack]
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv T := by
    funext d r m
    dsimp only [zeroXorPack]
    simp only [Equiv.symm_apply_apply]

/-- Indicator encoding of a 0-XOR query `ς` as a 1-hot-per-row bit vector of length `D * R * M`. -/
@[expose] def encodeZeroXorQuery {D R M : ℕ} (ς : ZeroXorQuery D R M) :
    Fin (D * R * M) → (Fin 1 → Bool) := fun idx _ =>
  let p := finProdFinEquiv.symm idx
  let dr := finProdFinEquiv.symm p.1
  decide (ς dr.1 dr.2 = p.2)

/-- Bit-level column inner product mod 2 (`= 0`) on `Fin (D * R * M) → (Fin 1 → Bool)`. -/
@[expose] def zeroXorColOfBits {D R M : ℕ}
    (s t : Fin (D * R * M) → (Fin 1 → Bool)) (d : Fin D) : Bool :=
  decide ((∑ r : Fin R, ∑ m : Fin M,
    if s (zeroXorPack d r m) 0 && t (zeroXorPack d r m) 0 then 1 else 0) % 2 = 0)

/-- Bit-level single-epoch 0-XOR function `AND_{d ∈ [D]} ⟨s[d], t[d]⟩`. -/
@[expose] def zeroXorOfBits {D R M : ℕ} (s t : Fin (D * R * M) → (Fin 1 → Bool)) : Bool :=
  decide (∀ d : Fin D, zeroXorColOfBits s t d = true)

theorem zeroXorColOfBits_encodeZeroXorQuery {D R M : ℕ} (ς : ZeroXorQuery D R M)
    (t : Fin (D * R * M) → (Fin 1 → Bool)) (d : Fin D) :
    zeroXorColOfBits (encodeZeroXorQuery ς) t d =
      zeroXorColParity (ς d) (zeroXorTableEquiv D R M t d) := by
  have hsum : (∑ r : Fin R, ∑ m : Fin M,
      if encodeZeroXorQuery ς (zeroXorPack d r m) 0 && t (zeroXorPack d r m) 0 then 1 else 0) =
      ∑ r : Fin R, (zeroXorTableEquiv D R M t d r (ς d r)).toNat := by
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [zeroXorTableEquiv, encodeZeroXorQuery, zeroXorPack]
    simp only [Equiv.symm_apply_apply]
    rw [Finset.sum_eq_single (ς d r)]
    · cases h : t (finProdFinEquiv (finProdFinEquiv (d, r), ς d r)) 0 <;> simp [h]
    · intro m _ hne
      have hne' : ¬(ς d r = m) := Ne.symm hne
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [zeroXorColOfBits, zeroXorColParity, hsum]

theorem zeroXorOfBits_encodeZeroXorQuery {D R M : ℕ} (ς : ZeroXorQuery D R M)
    (t : Fin (D * R * M) → (Fin 1 → Bool)) :
    zeroXorOfBits (encodeZeroXorQuery ς) t =
      zeroXorEpoch ς (zeroXorTableEquiv D R M t) := by
  simp only [zeroXorOfBits, zeroXorEpoch, zeroXorColOfBits_encodeZeroXorQuery]

/-- Multi-epoch Generalized 0-XOR Multiphase Problem (`main.tex:1326-1330`): takes `OR` over active
epochs `j : Fin ℓ` of the single-epoch 0-XOR function `f_j`. -/
@[expose] def zeroXorGMP {ℓ : ℕ} (D : ℕ) (R M : Fin ℓ → ℕ) (active : Fin ℓ → Bool)
    (S T : EpochInput (fun j => D * R j * M j) 1) : Bool :=
  decide (∃ j : Fin ℓ, active j = true ∧ zeroXorOfBits (S j) (T j) = true)

theorem zeroXorGMP_apply {ℓ : ℕ} (D : ℕ) (R M : Fin ℓ → ℕ) (active : Fin ℓ → Bool)
    (S T : EpochInput (fun j => D * R j * M j) 1) :
    zeroXorGMP D R M active S T =
      decide (∃ j : Fin ℓ, active j = true ∧ zeroXorOfBits (S j) (T j) = true) := rfl

/-- Independent uniform query distribution on encoded 1-hot 0-XOR queries for one epoch. -/
@[expose] noncomputable def zeroXorQueryPMF (D R M : ℕ) [NeZero M] :
    PMF (Fin (D * R * M) → (Fin 1 → Bool)) :=
  (PMF.uniformOfFintype (ZeroXorQuery D R M)).map encodeZeroXorQuery

theorem zeroXorQueryPMF_eq_map (D R M : ℕ) [NeZero M] :
    zeroXorQueryPMF D R M =
      (PMF.uniformOfFintype (ZeroXorQuery D R M)).map encodeZeroXorQuery := rfl

private theorem posProb_zeroXorColParity_uniform {R M : ℕ} (hR : 0 < R)
    (σ : Fin R → Fin M) :
    posProb zeroXorColParity (PMF.uniformOfFintype (Fin R → Fin M → Bool)) σ = (1 / 2 : ℝ) := by
  let r₀ : Fin R := ⟨0, hR⟩
  let flip : (Fin R → Fin M → Bool) → (Fin R → Fin M → Bool) := fun col r m =>
    if r = r₀ ∧ m = σ r₀ then !col r m else col r m
  have hflip_inv : Function.Involutive flip := by
    intro col; funext r m; dsimp only [flip]; split_ifs <;> simp
  have hflip_parity (col : Fin R → Fin M → Bool) :
      zeroXorColParity σ (flip col) = !zeroXorColParity σ col := by
    dsimp only [zeroXorColParity]
    have hsum : (∑ r : Fin R, (flip col r (σ r)).toNat) =
        (∑ r ∈ Finset.univ.erase r₀, (col r (σ r)).toNat) + (!col r₀ (σ r₀)).toNat := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r₀)]
      congr 1
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hne : r ≠ r₀ := Finset.ne_of_mem_erase hr
        dsimp only [flip]; simp [hne]
      · dsimp only [flip]; simp
    have hsum0 : (∑ r : Fin R, (col r (σ r)).toNat) =
        (∑ r ∈ Finset.univ.erase r₀, (col r (σ r)).toNat) + (col r₀ (σ r₀)).toNat :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ r₀)).symm
    rw [hsum, hsum0]
    set s := ∑ r ∈ Finset.univ.erase r₀, (col r (σ r)).toNat
    cases hb : col r₀ (σ r₀) <;> simp only [Bool.not_false, Bool.not_true, Bool.toNat_false,
      Bool.toNat_true, add_zero] <;>
      rcases Nat.mod_two_eq_zero_or_one s with h0 | h1
    · have h1' : (s + 1) % 2 ≠ 0 := by omega
      simp [h0, h1']
    · have h1' : (s + 1) % 2 = 0 := by omega
      have h0' : s % 2 ≠ 0 := by omega
      simp [h1', h0']
    · have h1' : (s + 1) % 2 ≠ 0 := by omega
      simp [h0, h1']
    · have h1' : (s + 1) % 2 = 0 := by omega
      have h0' : s % 2 ≠ 0 := by omega
      simp [h1', h0']
  have hsum_eq :
      ∑ col : Fin R → Fin M → Bool,
        ((PMF.uniformOfFintype (Fin R → Fin M → Bool)) col).toReal *
          (if zeroXorColParity σ col then (1 : ℝ) else 0) =
      ∑ col : Fin R → Fin M → Bool,
        ((PMF.uniformOfFintype (Fin R → Fin M → Bool)) col).toReal *
          (if zeroXorColParity σ col then (0 : ℝ) else 1) := by
    refine Fintype.sum_equiv hflip_inv.toPerm _ _ fun col => ?_
    simp only [Function.Involutive.coe_toPerm, PMF.uniformOfFintype_apply, hflip_parity]
    cases zeroXorColParity σ col <;> simp
  have hsum_one :
      (∑ col : Fin R → Fin M → Bool,
        ((PMF.uniformOfFintype (Fin R → Fin M → Bool)) col).toReal *
          (if zeroXorColParity σ col then (1 : ℝ) else 0)) +
      (∑ col : Fin R → Fin M → Bool,
        ((PMF.uniformOfFintype (Fin R → Fin M → Bool)) col).toReal *
          (if zeroXorColParity σ col then (0 : ℝ) else 1)) = 1 := by
    rw [← Finset.sum_add_distrib]
    have hpt (col : Fin R → Fin M → Bool) :
        ((PMF.uniformOfFintype (Fin R → Fin M → Bool)) col).toReal *
            (if zeroXorColParity σ col then (1 : ℝ) else 0) +
          ((PMF.uniformOfFintype (Fin R → Fin M → Bool)) col).toReal *
            (if zeroXorColParity σ col then (0 : ℝ) else 1) =
          ((PMF.uniformOfFintype (Fin R → Fin M → Bool)) col).toReal := by
      cases zeroXorColParity σ col <;> simp
    simp_rw [hpt, sum_toReal]
  rw [posProb_eq_sum]
  linarith

private theorem uniformOfFintype_pi_eq {ι : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] :
    PMF.uniformOfFintype (∀ i, α i) = PMF.pi (fun i => PMF.uniformOfFintype (α i)) := by
  ext x
  simp only [PMF.uniformOfFintype_apply, PMF.pi_apply, Fintype.card_pi, Nat.cast_prod]
  suffices ∀ s : Finset ι, (∏ i ∈ s, (Fintype.card (α i) : ℝ≥0∞))⁻¹ =
      ∏ i ∈ s, (Fintype.card (α i) : ℝ≥0∞)⁻¹ from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _)), ih]

theorem posProb_zeroXorEpoch_uniform {D R M : ℕ} (hR : 0 < R)
    (ς : ZeroXorQuery D R M) :
    posProb zeroXorEpoch (PMF.uniformOfFintype (ZeroXorTable D R M)) ς =
      (2 : ℝ) ^ (-(D : ℝ)) := by
  have : Nonempty (Fin R → Fin M → Bool) := ⟨fun _ _ => false⟩
  rw [posProb_eq_sum, uniformOfFintype_pi_eq]
  have hterm (T : ZeroXorTable D R M) :
      ((PMF.pi (fun _ : Fin D => PMF.uniformOfFintype (Fin R → Fin M → Bool))) T).toReal *
          (if zeroXorEpoch ς T then (1 : ℝ) else 0) =
        ∏ d : Fin D, ((PMF.uniformOfFintype (Fin R → Fin M → Bool)) (T d)).toReal *
          (if zeroXorColParity (ς d) (T d) then (1 : ℝ) else 0) := by
    rw [PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
    congr 1
    by_cases hall : ∀ d : Fin D, zeroXorColParity (ς d) (T d) = true
    · have h1 : zeroXorEpoch ς T = true := by simp [zeroXorEpoch, hall]
      rw [ite_eq_left h1]
      exact (Finset.prod_eq_one fun d _ => by simp [hall d]).symm
    · have h0 : zeroXorEpoch ς T = false := by simp [zeroXorEpoch, hall]
      rw [ite_eq_right (by simp [h0])]
      push Not at hall
      obtain ⟨d₀, hd₀⟩ := hall
      exact (Finset.prod_eq_zero (Finset.mem_univ d₀) (by simp [hd₀])).symm
  simp_rw [hterm]
  have hps := Fintype.prod_sum (fun (d : Fin D) (col : Fin R → Fin M → Bool) =>
    ((PMF.uniformOfFintype (Fin R → Fin M → Bool)) col).toReal *
      (if zeroXorColParity (ς d) col then (1 : ℝ) else 0))
  rw [← hps]
  have heach (d : Fin D) :
      ∑ col : Fin R → Fin M → Bool,
        ((PMF.uniformOfFintype (Fin R → Fin M → Bool)) col).toReal *
          (if zeroXorColParity (ς d) col then (1 : ℝ) else 0) = (1 / 2 : ℝ) :=
    posProb_zeroXorColParity_uniform hR (ς d)
  simp_rw [heach, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]

theorem map_uniformOfFintype_equiv {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  ext y
  rw [PMF.map_apply, tsum_eq_single (e.symm y)]
  · simp [PMF.uniformOfFintype_apply, Fintype.card_congr e]
  · intro x hx
    have hne : y ≠ e x := fun h => hx (by rw [h, e.symm_apply_apply])
    simp [hne]

theorem posProb_zeroXorOfBits_encodeZeroXorQuery {D R M : ℕ} (hR : 0 < R)
    (ς : ZeroXorQuery D R M) :
    posProb zeroXorOfBits (PMF.uniformOfFintype (Fin (D * R * M) → (Fin 1 → Bool)))
      (encodeZeroXorQuery ς) = (2 : ℝ) ^ (-(D : ℝ)) := by
  have : Nonempty (Fin (D * R * M) → (Fin 1 → Bool)) := ⟨fun _ _ => false⟩
  have : Nonempty (ZeroXorTable D R M) := ⟨fun _ _ _ => false⟩
  have hmap := map_uniformOfFintype_equiv (zeroXorTableEquiv D R M)
  rw [← posProb_zeroXorEpoch_uniform (D := D) hR ς, ← hmap]
  rw [posProb_eq_sum, posProb_eq_sum, sum_map_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [zeroXorOfBits_encodeZeroXorQuery]

theorem normalizedRow_zeroXorEpoch_sum {D R M : ℕ} (hD : 1 ≤ D) (hR : 0 < R)
    (ς : ZeroXorQuery D R M) (ν : PMF (ZeroXorTable D R M)) :
    ∑ T, (ν T).toReal *
        normalizedRow zeroXorEpoch (PMF.uniformOfFintype (ZeroXorTable D R M)) ς T =
      (1 / (1 - (2 : ℝ) ^ (-(D : ℝ)))) * (posProb zeroXorEpoch ν ς - (2 : ℝ) ^ (-(D : ℝ))) := by
  set p := (2 : ℝ) ^ (-(D : ℝ))
  have hp_eq : posProb zeroXorEpoch (PMF.uniformOfFintype (ZeroXorTable D R M)) ς = p :=
    posProb_zeroXorEpoch_uniform hR ς
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_le_half : p ≤ 1 / 2 := by
    dsimp only [p]
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    calc (2 : ℝ) ^ (-(D : ℝ)) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num
  have h1p_pos : 0 < 1 - p := by linarith
  have hne01 : ¬(p = 0 ∨ p = 1) := by intro h; rcases h with h | h <;> linarith
  have hrow (T : ZeroXorTable D R M) :
      normalizedRow zeroXorEpoch (PMF.uniformOfFintype (ZeroXorTable D R M)) ς T =
        if zeroXorEpoch ς T then (1 : ℝ) else -(p / (1 - p)) := by
    rw [normalizedRow_eq_ite]
    dsimp only
    rw [hp_eq, ite_eq_right hne01]
    by_cases hhalf : (1 : ℝ) / 2 ≤ p
    · have hp_half : p = 1 / 2 := le_antisymm hp_le_half hhalf
      rw [ite_eq_left hhalf, hp_half]
      cases zeroXorEpoch ς T <;> norm_num
    · rw [ite_eq_right hhalf]
  simp_rw [hrow]
  have hsplit (T : ZeroXorTable D R M) :
      (ν T).toReal * (if zeroXorEpoch ς T then (1 : ℝ) else -(p / (1 - p))) =
        (1 / (1 - p)) * ((ν T).toReal * (if zeroXorEpoch ς T then (1 : ℝ) else 0)) -
          (p / (1 - p)) * (ν T).toReal := by
    cases zeroXorEpoch ς T <;> simp <;> field_simp
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_toReal]
  change (1 / (1 - p)) * posProb zeroXorEpoch ν ς - p / (1 - p) * 1 = _
  field_simp

/-! ### Section 5.2.1: Partitioning `ℬ` (`prop:good_MB`) and Good Messages (`lem:good_MB`) -/

/-- **Proposition (`prop:good_MB`, `main.tex:1381-1400`)**: direct instantiation of
`thm_strong_chain_rule_min_prefix` on a block-structured conditional distribution over
`Fin t → (Fin K → Bool)`. -/
theorem prop_good_MB {t K : ℕ} (ht : 0 < t)
    (ν : PMF (Fin t → (Fin K → Bool))) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) :
    ∃ (cB : Finset (Finset (Fin t → (Fin K → Bool)))),
      (cB : Set (Finset (Fin t → (Fin K → Bool)))).PairwiseDisjoint id ∧
      (∀ B ∈ cB, ∃ x ∈ (B : Set (Fin t → (Fin K → Bool))), x ∈ ν.support) ∧
      Real.logb 2 (cB.card : ℝ) ≤
        15 * (t : ℝ) *
          (Real.logb 2 ((K : ℝ) + 2) +
            Real.logb 2 (Real.logb 2 ε⁻¹ + 2) +
            Real.logb 2 ((t : ℝ) / δ + 2)) ∧
      1 - ε ≤ ∑ B ∈ cB, (ν.toOuterMeasure (B : Set (Fin t → (Fin K → Bool)))).toReal ∧
      (∀ B ∈ cB, ∀ (hB : ∃ x ∈ (B : Set (Fin t → (Fin K → Bool))), x ∈ ν.support),
        ∀ i : Fin t,
          let νB := ν.filter (B : Set (Fin t → (Fin K → Bool))) hB
          let Ji := νB.map fun x => (takePrefix i.1 i.2.le x, x i)
          (∀ x ∈ B, ∀ x' ∈ B,
            (2 : ℝ) ^ (-(2 * δ)) *
                (conditionalSnd Ji (takePrefix i.1 i.2.le x') (x' i)).toReal ≤
              (conditionalSnd Ji (takePrefix i.1 i.2.le x) (x i)).toReal ∧
            (conditionalSnd Ji (takePrefix i.1 i.2.le x) (x i)).toReal ≤
              (2 : ℝ) ^ (2 * δ) *
                (conditionalSnd Ji (takePrefix i.1 i.2.le x') (x' i)).toReal) ∧
          |worstMinEntropy Ji + minEntropy (νB.map (takePrefix i.1 i.2.le)) -
              minEntropy (νB.map (takePrefix (i.1 + 1) i.2))| ≤ 2 * δ ∧
          |avgMinEntropy Ji - worstMinEntropy Ji| ≤ 2 * δ ∧
          |avgMinEntropy Ji + minEntropy (νB.map (takePrefix i.1 i.2.le)) -
              minEntropy (νB.map (takePrefix (i.1 + 1) i.2))| ≤ 2 * δ) := by
  have hlog : Real.logb 2 (Fintype.card (Fin K → Bool) : ℝ) = (K : ℝ) := by
    have hc : (Fintype.card (Fin K → Bool) : ℝ) = (2 : ℝ) ^ K := by
      simp [Fintype.card_pi, Fintype.card_bool]
    rw [hc, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  simpa only [hlog] using thm_strong_chain_rule_min_prefix ht ν hε0 hε1 hδ

/-- **Lemma (`lem:good_MB`, `main.tex:1406-1430`)**: for uniform `T : Fin D → β` and any
deterministic message `msg : (Fin D → β) → Msg` with `|Msg| ≤ 2 ^ lam`, the probability over
`m ~ msg(T)` that some column `d : Fin D` has
`H̃_∞(T_d | T_{<d}, msg(T) = m) < log₂ |β| - (lam + Δ)` is at most `D · 2 ^ (-Δ)`. -/
theorem lem_good_MB {D : ℕ} {β Msg : Type*} [Fintype β] [Nonempty β] [Fintype Msg]
    (msg : (Fin D → β) → Msg) {lam Δ : ℝ} (hcard : (Fintype.card Msg : ℝ) ≤ (2 : ℝ) ^ lam) :
    let μT := PMF.uniformOfFintype (Fin D → β)
    let J := μT.map fun T => (msg T, T)
    ((μT.map msg).toOuterMeasure
      {m : Msg | ∃ d : Fin D,
        avgMinEntropy ((conditionalSnd J m).map fun T => (takePrefix d.1 d.2.le T, T d)) <
          Real.logb 2 (Fintype.card β : ℝ) - (lam + Δ)}).toReal ≤
      (D : ℝ) * (2 : ℝ) ^ (-Δ) := by
  classical
  dsimp only
  set μT := PMF.uniformOfFintype (Fin D → β)
  set J := μT.map fun T => (msg T, T)
  have hfstJ : J.map Prod.fst = μT.map msg := by
    dsimp only [J]; rw [PMF.map_comp]; rfl
  have hβ_pos : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  have hper_col (d : Fin D) :
      ((μT.map msg).toOuterMeasure
        {m : Msg |
          avgMinEntropy ((conditionalSnd J m).map fun T => (takePrefix d.1 d.2.le T, T d)) <
            Real.logb 2 (Fintype.card β : ℝ) - (lam + Δ)}).toReal ≤ (2 : ℝ) ^ (-Δ) := by
    let bad : Finset Msg := Finset.univ.filter fun m =>
      avgMinEntropy ((conditionalSnd J m).map fun T => (takePrefix d.1 d.2.le T, T d)) <
        Real.logb 2 (Fintype.card β : ℝ) - (lam + Δ)
    have hset : {m : Msg |
        avgMinEntropy ((conditionalSnd J m).map fun T => (takePrefix d.1 d.2.le T, T d)) <
          Real.logb 2 (Fintype.card β : ℝ) - (lam + Δ)} = (bad : Set Msg) := by
      ext m; simp [bad]
    rw [hset, PMF.toOuterMeasure_apply_finset, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
    have hexp_le :
        ∑ m : Msg, ((μT.map msg) m).toReal *
            avgGuessProb ((conditionalSnd J m).map fun T => (takePrefix d.1 d.2.le T, T d)) ≤
          (Fintype.card Msg : ℝ) * (Fintype.card β : ℝ)⁻¹ := by
      have hterm_le (m : Msg) :
          ((μT.map msg) m).toReal *
              avgGuessProb ((conditionalSnd J m).map fun T => (takePrefix d.1 d.2.le T, T d)) ≤
            (Fintype.card β : ℝ)⁻¹ := by
        by_cases hm : m ∈ (μT.map msg).support
        · set cm := conditionalSnd J m
          set Jm := cm.map fun T => (takePrefix d.1 d.2.le T, T d)
          rw [avgGuessProb_eq_sum, Finset.mul_sum]
          have hper_p (p : Fin d.1 → β) :
              ((μT.map msg) m).toReal *
                (((Jm.map Prod.fst) p).toReal *
                  (2 : ℝ) ^ (-minEntropy (conditionalSnd Jm p))) ≤
                ((μT.map (takePrefix d.1 d.2.le)) p).toReal * (Fintype.card β : ℝ)⁻¹ := by
            by_cases hp : p ∈ (Jm.map Prod.fst).support
            · obtain ⟨b, -, hb⟩ := two_rpow_neg_minEntropy_eq_sup (conditionalSnd Jm p)
              rw [← hb, ← ENNReal.toReal_mul, marginal_mul_conditionalSnd, ← ENNReal.toReal_mul]
              have hprod_le : (μT.map msg) m * Jm (p, b) ≤
                  (μT.map fun T => (takePrefix d.1 d.2.le T, T d)) (p, b) := by
                have hJm : Jm (p, b) = ∑ T : Fin D → β,
                    if (p, b) = (takePrefix d.1 d.2.le T, T d) then cm T else 0 := by
                  dsimp only [Jm]; rw [PMF.map_apply, tsum_fintype]
                  exact Finset.sum_congr rfl fun T _ => by split_ifs <;> rfl
                have hRHS : (μT.map fun T => (takePrefix d.1 d.2.le T, T d)) (p, b) =
                    ∑ T : Fin D → β,
                      if (p, b) = (takePrefix d.1 d.2.le T, T d) then μT T else 0 := by
                  rw [PMF.map_apply, tsum_fintype]
                  exact Finset.sum_congr rfl fun T _ => by split_ifs <;> rfl
                rw [hJm, hRHS, Finset.mul_sum]
                refine Finset.sum_le_sum fun T _ => ?_
                split_ifs with hT
                · dsimp only [cm]
                  rw [← hfstJ, marginal_mul_conditionalSnd J m T]
                  dsimp only [J]
                  rw [PMF.map_apply, tsum_eq_single T]
                  · split_ifs <;> simp
                  · intro T' hT'
                    have hne : (m, T) ≠ (msg T', T') := fun h =>
                      hT' (congrArg Prod.snd h).symm
                    simp [hne]
                · simp
              have hindep :
                  ((μT.map fun T => (takePrefix d.1 d.2.le T, T d)) (p, b)).toReal =
                    ((μT.map (takePrefix d.1 d.2.le)) p).toReal * (Fintype.card β : ℝ)⁻¹ := by
                have hpair_card :
                    (Finset.univ.filter fun T : Fin D → β =>
                      takePrefix d.1 d.2.le T = p ∧ T d = b).card * Fintype.card β =
                    (Finset.univ.filter fun T : Fin D → β =>
                      takePrefix d.1 d.2.le T = p).card := by
                  let e : {T : Fin D → β // takePrefix d.1 d.2.le T = p ∧ T d = b} × β ≃
                      {T : Fin D → β // takePrefix d.1 d.2.le T = p} :=
                    { toFun := fun ⟨⟨T, hTp, _⟩, b'⟩ =>
                        ⟨Function.update T d b', by
                          funext j
                          rw [takePrefix_apply]
                          have hne : (⟨j.1, lt_of_lt_of_le j.2 d.2.le⟩ : Fin D) ≠ d := by
                            intro h; have := congrArg Fin.val h; exact Nat.ne_of_lt j.2 this
                          rw [Function.update_of_ne hne]
                          exact congrFun hTp j⟩
                      invFun := fun ⟨T, hTp⟩ =>
                        ⟨⟨Function.update T d b, by
                          refine ⟨?_, Function.update_self d b T⟩
                          funext j
                          rw [takePrefix_apply]
                          have hne : (⟨j.1, lt_of_lt_of_le j.2 d.2.le⟩ : Fin D) ≠ d := by
                            intro h; have := congrArg Fin.val h; exact Nat.ne_of_lt j.2 this
                          rw [Function.update_of_ne hne]
                          exact congrFun hTp j⟩, T d⟩
                      left_inv := fun ⟨⟨T, _, hTd⟩, b'⟩ => by
                        ext i
                        · by_cases hi : i = d
                          · subst hi; simp [hTd]
                          · simp [Function.update_of_ne hi]
                        · simp
                      right_inv := fun ⟨T, _⟩ => by
                        ext i
                        by_cases hi : i = d
                        · subst hi; simp
                        · simp [Function.update_of_ne hi] }
                  have hcard_e := Fintype.card_congr e
                  simp only [Fintype.card_prod, Fintype.card_subtype] at hcard_e
                  exact hcard_e
                rw [map_apply_toReal, map_apply_toReal]
                have hpt (T : Fin D → β) :
                    (μT T).toReal = (Fintype.card (Fin D → β) : ℝ)⁻¹ := by
                  dsimp only [μT]
                  rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
                simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                have hf1 : Finset.univ.filter (fun T : Fin D → β =>
                    (p, b) = (takePrefix d.1 d.2.le T, T d)) =
                    Finset.univ.filter (fun T : Fin D → β =>
                      takePrefix d.1 d.2.le T = p ∧ T d = b) := by
                  ext T; simp [Prod.ext_iff, eq_comm]
                have hf2 : Finset.univ.filter (fun T : Fin D → β =>
                    p = takePrefix d.1 d.2.le T) =
                    Finset.univ.filter (fun T : Fin D → β => takePrefix d.1 d.2.le T = p) := by
                  ext T; simp [eq_comm]
                rw [hf1, hf2]
                have hcast : ((Finset.univ.filter fun T : Fin D → β =>
                    takePrefix d.1 d.2.le T = p ∧ T d = b).card : ℝ) * (Fintype.card β : ℝ) =
                    ((Finset.univ.filter fun T : Fin D → β =>
                      takePrefix d.1 d.2.le T = p).card : ℝ) := by exact_mod_cast hpair_card
                have hβ_ne : (Fintype.card β : ℝ) ≠ 0 := hβ_pos.ne'
                field_simp
                linarith
              calc ((μT.map msg) m * Jm (p, b)).toReal
                  ≤ ((μT.map fun T => (takePrefix d.1 d.2.le T, T d)) (p, b)).toReal :=
                    ENNReal.toReal_mono (PMF.apply_ne_top _ _) hprod_le
                _ = ((μT.map (takePrefix d.1 d.2.le)) p).toReal * (Fintype.card β : ℝ)⁻¹ := hindep
            · rw [((Jm.map Prod.fst).apply_eq_zero_iff p).mpr hp, ENNReal.toReal_zero, zero_mul,
                mul_zero]
              exact mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr hβ_pos.le)
          calc ∑ p : Fin d.1 → β, ((μT.map msg) m).toReal *
                (((Jm.map Prod.fst) p).toReal * (2 : ℝ) ^ (-minEntropy (conditionalSnd Jm p)))
              ≤ ∑ p : Fin d.1 → β,
                  ((μT.map (takePrefix d.1 d.2.le)) p).toReal * (Fintype.card β : ℝ)⁻¹ :=
                Finset.sum_le_sum fun p _ => hper_p p
            _ = (Fintype.card β : ℝ)⁻¹ := by rw [← Finset.sum_mul, sum_toReal, one_mul]
        · rw [((μT.map msg).apply_eq_zero_iff m).mpr hm, ENNReal.toReal_zero, zero_mul]
          exact inv_nonneg.mpr hβ_pos.le
      calc ∑ m : Msg, ((μT.map msg) m).toReal *
              avgGuessProb ((conditionalSnd J m).map fun T => (takePrefix d.1 d.2.le T, T d))
          ≤ ∑ _m : Msg, (Fintype.card β : ℝ)⁻¹ := Finset.sum_le_sum fun m _ => hterm_le m
        _ = (Fintype.card Msg : ℝ) * (Fintype.card β : ℝ)⁻¹ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hthresh : (0 : ℝ) < (2 : ℝ) ^ (lam + Δ) * (Fintype.card β : ℝ)⁻¹ := by positivity
    have hmarkov :
        (∑ m ∈ bad, ((μT.map msg) m).toReal) * ((2 : ℝ) ^ (lam + Δ) * (Fintype.card β : ℝ)⁻¹) ≤
          (2 : ℝ) ^ lam * (Fintype.card β : ℝ)⁻¹ := by
      calc (∑ m ∈ bad, ((μT.map msg) m).toReal) * ((2 : ℝ) ^ (lam + Δ) * (Fintype.card β : ℝ)⁻¹)
          = ∑ m ∈ bad, ((μT.map msg) m).toReal *
              ((2 : ℝ) ^ (lam + Δ) * (Fintype.card β : ℝ)⁻¹) := Finset.sum_mul _ _ _
        _ ≤ ∑ m ∈ bad, ((μT.map msg) m).toReal *
              avgGuessProb ((conditionalSnd J m).map fun T => (takePrefix d.1 d.2.le T, T d)) := by
            refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hlt := (Finset.mem_filter.mp hm).2
            rw [avgMinEntropy_eq_neg_logb] at hlt
            have hgt : Real.logb 2 ((2 : ℝ) ^ (lam + Δ) * (Fintype.card β : ℝ)⁻¹) <
                Real.logb 2 (avgGuessProb
                  ((conditionalSnd J m).map fun T => (takePrefix d.1 d.2.le T, T d))) := by
              rw [Real.logb_mul (by positivity) (inv_ne_zero hβ_pos.ne'), Real.logb_inv,
                Real.logb_rpow (by norm_num) (by norm_num)]
              linarith
            exact ((Real.logb_lt_logb_iff (by norm_num) hthresh (avgGuessProb_pos _)).mp hgt).le
        _ ≤ ∑ m : Msg, ((μT.map msg) m).toReal *
              avgGuessProb ((conditionalSnd J m).map fun T => (takePrefix d.1 d.2.le T, T d)) :=
            Finset.sum_le_univ_sum_of_nonneg fun m =>
              mul_nonneg ENNReal.toReal_nonneg (avgGuessProb_pos _).le
        _ ≤ (Fintype.card Msg : ℝ) * (Fintype.card β : ℝ)⁻¹ := hexp_le
        _ ≤ (2 : ℝ) ^ lam * (Fintype.card β : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hcard (inv_nonneg.mpr hβ_pos.le)
    have hdiv := (le_div_iff₀ hthresh).mpr hmarkov
    refine hdiv.trans_eq ?_
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have hβne : (Fintype.card β : ℝ) ≠ 0 := hβ_pos.ne'
    have h2lam : (2 : ℝ) ^ lam ≠ 0 := by positivity
    have h2Δ : (2 : ℝ) ^ Δ ≠ 0 := by positivity
    field_simp
  let badCol (d : Fin D) : Finset Msg := Finset.univ.filter fun m =>
    avgMinEntropy ((conditionalSnd J m).map fun T => (takePrefix d.1 d.2.le T, T d)) <
      Real.logb 2 (Fintype.card β : ℝ) - (lam + Δ)
  have hunion : {m : Msg | ∃ d : Fin D,
      avgMinEntropy ((conditionalSnd J m).map fun T => (takePrefix d.1 d.2.le T, T d)) <
        Real.logb 2 (Fintype.card β : ℝ) - (lam + Δ)} =
      ((Finset.univ.biUnion badCol : Finset Msg) : Set Msg) := by
    ext m; simp [badCol]
  rw [hunion, PMF.toOuterMeasure_apply_finset,
    ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
  have hbiUnion : ∑ m ∈ Finset.univ.biUnion badCol, ((μT.map msg) m).toReal ≤
      ∑ d : Fin D, ∑ m ∈ badCol d, ((μT.map msg) m).toReal := by
    suffices ∀ s : Finset (Fin D),
        ∑ m ∈ s.biUnion badCol, ((μT.map msg) m).toReal ≤
          ∑ d ∈ s, ∑ m ∈ badCol d, ((μT.map msg) m).toReal from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hun := Finset.sum_union_inter (s₁ := badCol a) (s₂ := s.biUnion badCol)
        (f := fun m => ((μT.map msg) m).toReal)
      have hinter_nn : 0 ≤ ∑ m ∈ badCol a ∩ s.biUnion badCol, ((μT.map msg) m).toReal :=
        Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      linarith
  calc ∑ m ∈ Finset.univ.biUnion badCol, ((μT.map msg) m).toReal
      ≤ ∑ d : Fin D, ∑ m ∈ badCol d, ((μT.map msg) m).toReal := hbiUnion
    _ = ∑ d : Fin D, ((μT.map msg).toOuterMeasure
          {m : Msg |
            avgMinEntropy ((conditionalSnd J m).map fun T => (takePrefix d.1 d.2.le T, T d)) <
              Real.logb 2 (Fintype.card β : ℝ) - (lam + Δ)}).toReal := by
        refine Finset.sum_congr rfl fun d _ => ?_
        have hsd : {m : Msg |
            avgMinEntropy ((conditionalSnd J m).map fun T => (takePrefix d.1 d.2.le T, T d)) <
              Real.logb 2 (Fintype.card β : ℝ) - (lam + Δ)} = (badCol d : Set Msg) := by
          ext m; simp [badCol]
        rw [hsd, PMF.toOuterMeasure_apply_finset,
          ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
    _ ≤ ∑ _d : Fin D, (2 : ℝ) ^ (-Δ) := Finset.sum_le_sum fun d _ => hper_col d
    _ = (D : ℝ) * (2 : ℝ) ^ (-Δ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Section 5.2.2: McDiarmid's Inequality (`fact:mcdiarmid`) and `lem:inductive_2` Notes -/

/-- **Fact (`fact:mcdiarmid`, `main.tex:1461-1470`, lower-tail form with corrected negative
exponent)**: for independent random variables `X_i` and a function `f` with bounded differences
`c_i`, `Pr[f(X) - E[f(X)] ≤ -ε] ≤ exp(-2 ε² / ∑ c_i²)`. -/
theorem fact_mcdiarmid {Ω ι : Type*} {β : ι → Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω}
    {X : ∀ i, Ω → β i} (h : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    (f : (∀ i, β i) → ℝ) (hf : Measurable f) (c : ι → ℝ≥0)
    (hbd : ∀ (i : ι) (x x' : ∀ i, β i), (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ c i)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | f (fun i => X i ω) - ∫ ω', f (fun i => X i ω') ∂P ≤ -ε} ≤
      Real.exp (-2 * ε ^ 2 / (∑ i, (c i : ℝ) ^ 2)) := by
  have hneg := h.measureReal_sub_integral_ge_le_of_bounded_differences hX (-f) hf.neg c
    (fun i x x' hne => by
      simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hbd i x x' hne)
    hε
  refine le_trans (le_of_eq ?_) hneg
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Pi.neg_apply, integral_neg]
  constructor <;> intro hle <;> linarith

/-- Unconditional bounded differences for selecting one `K`-bit block per row (`main.tex:1472`):
changing a single coordinate `j_r → j'_r` changes `H̃_∞({T^{(r, j_r)}} | W)` by at most `K`
(via `avgMinEntropy_pair_bounds`, without needing any chain-rule bucketing). -/
theorem avgMinEntropy_block_bounded_diff {Ω β : Type*} [Fintype β] {R J K : ℕ}
    (ν : PMF Ω) (W : Ω → β) (block : Fin R → Fin J → Ω → (Fin K → Bool))
    (j j' : Fin R → Fin J) (r₀ : Fin R) (hne : ∀ r, r ≠ r₀ → j r = j' r) :
    |avgMinEntropy (ν.map fun ω => (W ω, fun r : Fin R => block r (j r) ω)) -
        avgMinEntropy (ν.map fun ω => (W ω, fun r : Fin R => block r (j' r) ω))| ≤ (K : ℝ) := by
  let rest (ω : Ω) : {r : Fin R // r ≠ r₀} → (Fin K → Bool) := fun r => block r.1 (j r.1) ω
  have hcardK : Real.logb 2 (Fintype.card (Fin K → Bool) : ℝ) = (K : ℝ) := by
    have hc : (Fintype.card (Fin K → Bool) : ℝ) = (2 : ℝ) ^ K := by
      simp [Fintype.card_pi, Fintype.card_bool]
    rw [hc, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  let splitEquiv : (Fin R → (Fin K → Bool)) ≃
      (({r : Fin R // r ≠ r₀} → (Fin K → Bool)) × (Fin K → Bool)) :=
    { toFun := fun f => (fun r => f r.1, f r₀)
      invFun := fun p r => if h : r = r₀ then p.2 else p.1 ⟨r, h⟩
      left_inv := fun f => by funext r; dsimp only; split_ifs with h <;> [subst h; skip] <;> rfl
      right_inv := fun p => by
        apply Prod.ext
        · funext r k; dsimp only; rw [dite_eq_right r.2]
        · funext k; dsimp only; rw [dite_eq_left rfl] }
  have havg_equiv (f : Ω → (Fin R → (Fin K → Bool))) :
      avgMinEntropy (ν.map fun ω => (W ω, f ω)) =
        avgMinEntropy (ν.map fun ω => (W ω, splitEquiv (f ω))) := by
    set J₁ := ν.map fun ω => (W ω, f ω)
    set J₂ := ν.map fun ω => (W ω, splitEquiv (f ω))
    have hJ₂ : J₂ = J₁.map (Prod.map id splitEquiv) := by
      dsimp only [J₁, J₂]; rw [PMF.map_comp]; rfl
    have hfst : J₂.map Prod.fst = J₁.map Prod.fst := by
      rw [hJ₂, PMF.map_comp]; rfl
    have hcond (w : β) (hw : w ∈ (J₁.map Prod.fst).support) :
        conditionalSnd J₂ w = (conditionalSnd J₁ w).map splitEquiv := by
      have hW : (ν.map W) w ≠ 0 := by
        have : J₁.map Prod.fst = ν.map W := by dsimp only [J₁]; rw [PMF.map_comp]; rfl
        rwa [← this]
      dsimp only [J₁, J₂]
      rw [← conditionalSnd_map_prodMk_map ν W f hW,
        ← conditionalSnd_map_prodMk_map ν W (fun ω => splitEquiv (f ω)) hW, PMF.map_comp]
      rfl
    have hmin_eq (p : PMF (Fin R → (Fin K → Bool))) :
        minEntropy (p.map splitEquiv) = minEntropy p := by
      refine le_antisymm ?_ ?_
      · rw [le_minEntropy_iff]
        intro x
        have heq : (p.map splitEquiv) (splitEquiv x) = p x := by
          rw [PMF.map_apply, tsum_eq_single x]
          · simp
          · intro x' hx'
            have : splitEquiv x ≠ splitEquiv x' := fun h => hx' (splitEquiv.injective h).symm
            simp [this]
        rw [← heq]
        exact toReal_apply_le_rpow_neg_minEntropy (p.map splitEquiv) (splitEquiv x)
      · rw [le_minEntropy_iff]
        intro y
        have heq : (p.map splitEquiv) y = p (splitEquiv.symm y) := by
          rw [PMF.map_apply, tsum_eq_single (splitEquiv.symm y)]
          · simp
          · intro x hx
            have : y ≠ splitEquiv x := fun h => hx (by rw [h, splitEquiv.symm_apply_apply])
            simp [this]
        rw [heq]
        exact toReal_apply_le_rpow_neg_minEntropy p (splitEquiv.symm y)
    rw [avgMinEntropy_eq_neg_logb, avgMinEntropy_eq_neg_logb]
    congr 2
    rw [avgGuessProb_eq_sum, avgGuessProb_eq_sum, hfst]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : w ∈ (J₁.map Prod.fst).support
    · rw [hcond w hw, hmin_eq]
    · rw [((J₁.map Prod.fst).apply_eq_zero_iff w).mpr hw, ENNReal.toReal_zero, zero_mul, zero_mul]
  have h1 := avgMinEntropy_pair_bounds ν W rest (block r₀ (j r₀))
  have h2 := avgMinEntropy_pair_bounds ν W rest (block r₀ (j' r₀))
  rw [hcardK] at h1 h2
  have heq1 : (fun ω => (W ω, splitEquiv (fun r => block r (j r) ω))) =
      (fun ω => (W ω, (rest ω, block r₀ (j r₀) ω))) := rfl
  have heq2 : (fun ω => (W ω, splitEquiv (fun r => block r (j' r) ω))) =
      (fun ω => (W ω, (rest ω, block r₀ (j' r₀) ω))) := by
    funext ω
    congr 1
    apply Prod.ext
    · funext r k
      change block r.1 (j' r.1) ω k = block r.1 (j r.1) ω k
      rw [hne r.1 r.2]
    · rfl
  rw [havg_equiv (fun ω r => block r (j r) ω), havg_equiv (fun ω r => block r (j' r) ω),
    heq1, heq2]
  exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

/-- Witness that the arbitrary-subset chain-rule step used in the proof of `lem:inductive_2`
(`main.tex:1479-1488`) cannot hold universally for arbitrary subsets `I` of earlier blocks:
restates `thm_strong_chain_rule_min_arbitrary_subset_counterexample`. -/
theorem lem_inductive_2_counterexample (C_bits C_err : ℝ) (hCb : 0 < C_bits) (hCe : 0 < C_err) :
    ∃ (t : ℕ) (α : Type) (_ : Fintype α) (_ : Nonempty α) (μ : PMF (Fin t → α))
      (ε δ : ℝ), 0 < t ∧ 0 < ε ∧ ε < 1 ∧ 0 < δ ∧
      ¬ ∃ (cB : Finset (Finset (Fin t → α))),
          (cB : Set (Finset (Fin t → α))).PairwiseDisjoint id ∧
          Real.logb 2 (cB.card : ℝ) ≤
            C_bits * (t : ℝ) *
              (Real.logb 2 (Real.logb 2 (Fintype.card α : ℝ) + 2) +
                Real.logb 2 (Real.logb 2 ε⁻¹ + 2) +
                Real.logb 2 ((t : ℝ) / δ + 2)) ∧
          1 - ε ≤ ∑ B ∈ cB, (μ.toOuterMeasure (B : Set (Fin t → α))).toReal ∧
          (∀ B ∈ cB, ∀ (hB : ∃ x ∈ (B : Set (Fin t → α)), x ∈ μ.support),
            ∀ (i : Fin t) (I : Finset (Fin t)), (∀ j ∈ I, j.1 < i.1) →
              let ν := μ.filter (B : Set (Fin t → α)) hB
              let JI := ν.map fun x => (restrictSet I x, x i)
              |avgMinEntropy JI - worstMinEntropy JI| ≤ C_err * δ) := by
  obtain ⟨r, L, hr, δ, hδ, hnot⟩ :=
    thm_strong_chain_rule_min_arbitrary_subset_counterexample C_bits C_err hCb hCe
  exact ⟨2 * r + 1, AntiAtom r L, inferInstance, inferInstance, antiDist r L, 1 / 4, δ,
    by omega, by norm_num, by norm_num, hδ, hnot⟩

/-! ### Section 5.2.3: Average Min-Entropy KKL Bias Bounds (`lem:KKL_applied`, `cor:kkl_applied`) -/

/-- Graph subset `{(r, σ r) | r : Fin R} ⊆ Fin R × Fin M` associated to a column query `σ`. -/
@[expose] def graphSet {R M : ℕ} (σ : Fin R → Fin M) : Finset (Fin R × Fin M) :=
  Finset.univ.image fun r : Fin R => (r, σ r)

theorem card_graphSet {R M : ℕ} (σ : Fin R → Fin M) : (graphSet σ).card = R := by
  rw [graphSet, Finset.card_image_of_injective _ (fun r₁ r₂ h => congrArg Prod.fst h),
    Finset.card_univ, Fintype.card_fin]

theorem graphSet_injective {R M : ℕ} : Function.Injective (graphSet (R := R) (M := M)) := by
  intro σ₁ σ₂ h
  funext r
  have hmem : (r, σ₁ r) ∈ graphSet σ₂ := by
    rw [← h]; exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
  obtain ⟨r', -, hr'⟩ := Finset.mem_image.mp hmem
  have hrr : r' = r := congrArg Prod.fst hr'
  subst hrr
  exact (congrArg Prod.snd hr').symm

theorem boolSign_zeroXorColParity_eq_chi {R M : ℕ} (σ : Fin R → Fin M)
    (col : Fin R → Fin M → Bool) :
    boolSign (zeroXorColParity σ col) = chi ℝ (graphSet σ) (Function.uncurry col) := by
  rw [chi_eq_prod_univ]
  have hsub : ∏ p : Fin R × Fin M,
        (if p ∈ graphSet σ then (-1 : ℝ) ^ (Function.uncurry col p).toNat else 1) =
      ∏ p ∈ graphSet σ, (-1 : ℝ) ^ (Function.uncurry col p).toNat := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p => p ∈ graphSet σ)]
    have hnot : ∏ p ∈ Finset.univ.filter (fun p => p ∉ graphSet σ),
        (if p ∈ graphSet σ then (-1 : ℝ) ^ (Function.uncurry col p).toNat else 1) = 1 :=
      Finset.prod_eq_one fun p hp => by rw [ite_eq_right (Finset.mem_filter.mp hp).2]
    rw [hnot, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.prod_congr rfl fun p hp => by rw [ite_eq_left hp]
  rw [hsub, graphSet, Finset.prod_image (fun r₁ _ r₂ _ h => congrArg Prod.fst h)]
  simp only [Function.uncurry_apply_pair]
  rw [Finset.prod_pow_eq_pow_sum]
  dsimp only [zeroXorColParity]
  set s := ∑ r : Fin R, (col r (σ r)).toNat
  rcases Nat.mod_two_eq_zero_or_one s with h0 | h1
  · rw [decide_eq_true h0, boolSign_true]
    have hev : Even s := Nat.even_iff.mpr h0
    exact (hev.neg_one_pow (α := ℝ)).symm
  · have hne : s % 2 ≠ 0 := by omega
    rw [decide_eq_false hne, boolSign_false]
    have hodd : Odd s := Nat.odd_iff.mpr h1
    exact (hodd.neg_one_pow (α := ℝ)).symm

/-- **Lemma (`lem:KKL_applied`, `main.tex:1538-1588`, strengthened unconditional form)**:
for ANY joint distribution `(W, col)` on `β × (Fin R → Fin M → Bool)` with `R ≥ 1`, `M ≥ 1`,
and average min-entropy deficit `(R * M) - H̃_∞(col | W) ≤ L` (with `R ≤ L`),
`E_{σ ~ Unif}[(2 · Pr[⟨σ, col⟩ = 1] - 1)²] ≤ (4 L / (R M)) ^ R`.
Setting `L = γ R M` recovers `(4 γ) ^ R = 2 ^ (R log₂(4 γ))` directly without flatness. -/
theorem lem_KKL_applied {β : Type*} [Fintype β] {R M : ℕ} (hR : 0 < R) [NeZero M]
    (joint : PMF (β × (Fin R → Fin M → Bool))) {L : ℝ} (hRL : (R : ℝ) ≤ L)
    (hdef : (R * M : ℝ) - avgMinEntropy (joint.map (Prod.map id Function.uncurry)) ≤ L) :
    ∑ σ : Fin R → Fin M, ((PMF.uniformOfFintype (Fin R → Fin M)) σ).toReal *
        (2 * posProb zeroXorColParity (joint.map Prod.snd) σ - 1) ^ 2 ≤
      (4 * L / ((R : ℝ) * (M : ℝ))) ^ R := by
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hL_pos : 0 < L := lt_of_lt_of_le hR_pos hRL
  set δ : ℝ := (R : ℝ) / (2 * L)
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδhalf : δ ≤ 1 / 2 := by
    dsimp only [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set J := joint.map (Prod.map id Function.uncurry)
  have hkkl := sum_rpow_fourier_sq_le_of_avgMinEntropy J hδ0 hδhalf
  have hcard_prod : (Fintype.card (Fin R × Fin M) : ℝ) = (R : ℝ) * (M : ℝ) := by
    simp [Fintype.card_prod]
  have h2δL : 2 * δ * L = (R : ℝ) := by
    dsimp only [δ]; field_simp
  have hrhs_le : (2 : ℝ) ^ (2 * δ * (Fintype.card (Fin R × Fin M) - avgMinEntropy J)) ≤
      (2 : ℝ) ^ R := by
    rw [hcard_prod, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hmul := mul_le_mul_of_nonneg_left hdef (show 0 ≤ 2 * δ by positivity)
    linarith
  have hchi_eq (σ : Fin R → Fin M) :
      ∑ x : Fin R × Fin M → Bool, ((J.map Prod.snd) x).toReal * chi ℝ (graphSet σ) x =
        2 * posProb zeroXorColParity (joint.map Prod.snd) σ - 1 := by
    rw [← meanSign_eq_two_mul_posProb_sub_one]
    have hmap : J.map Prod.snd = (joint.map Prod.snd).map Function.uncurry := by
      dsimp only [J]; rw [PMF.map_comp, PMF.map_comp]; rfl
    rw [hmap, sum_map_mul]
    rw [meanSign_eq_sum]
    refine Finset.sum_congr rfl fun col _ => ?_
    rw [boolSign_zeroXorColParity_eq_chi]
  have hsub :
      δ ^ R * ∑ σ : Fin R → Fin M,
          (2 * posProb zeroXorColParity (joint.map Prod.snd) σ - 1) ^ 2 ≤
        (2 : ℝ) ^ R := by
    calc δ ^ R * ∑ σ : Fin R → Fin M,
            (2 * posProb zeroXorColParity (joint.map Prod.snd) σ - 1) ^ 2
        = ∑ σ : Fin R → Fin M, δ ^ (graphSet σ).card *
            (∑ x, ((J.map Prod.snd) x).toReal * chi ℝ (graphSet σ) x) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => by rw [card_graphSet, hchi_eq]
      _ = ∑ S ∈ Finset.univ.image (graphSet (R := R) (M := M)),
            δ ^ S.card * (∑ x, ((J.map Prod.snd) x).toReal * chi ℝ S x) ^ 2 :=
          (Finset.sum_image (f := fun S : Finset (Fin R × Fin M) =>
            δ ^ S.card * (∑ x, ((J.map Prod.snd) x).toReal * chi ℝ S x) ^ 2)
            (fun σ₁ _ σ₂ _ h => graphSet_injective h)).symm
      _ ≤ ∑ S : Finset (Fin R × Fin M),
            δ ^ S.card * (∑ x, ((J.map Prod.snd) x).toReal * chi ℝ S x) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun S => mul_nonneg (by positivity) (sq_nonneg _)
      _ ≤ (2 : ℝ) ^ R := hkkl.trans hrhs_le
  have hcard_q : (Fintype.card (Fin R → Fin M) : ℝ) = (M : ℝ) ^ R := by
    simp [Fintype.card_pi]
  have hunif (σ : Fin R → Fin M) :
      ((PMF.uniformOfFintype (Fin R → Fin M)) σ).toReal = ((M : ℝ) ^ R)⁻¹ := by
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard_q]
  simp_rw [hunif, ← Finset.mul_sum]
  have hden_pos : 0 < δ ^ R * (M : ℝ) ^ R := by positivity
  have hmul :
      ((M : ℝ) ^ R)⁻¹ * ∑ σ : Fin R → Fin M,
          (2 * posProb zeroXorColParity (joint.map Prod.snd) σ - 1) ^ 2 ≤
        (2 : ℝ) ^ R / (δ ^ R * (M : ℝ) ^ R) := by
    rw [le_div_iff₀ hden_pos]
    have hre : ((M : ℝ) ^ R)⁻¹ * (∑ σ : Fin R → Fin M,
          (2 * posProb zeroXorColParity (joint.map Prod.snd) σ - 1) ^ 2) *
          (δ ^ R * (M : ℝ) ^ R) =
        δ ^ R * ∑ σ : Fin R → Fin M,
          (2 * posProb zeroXorColParity (joint.map Prod.snd) σ - 1) ^ 2 := by
      have hMR : (M : ℝ) ^ R ≠ 0 := by positivity
      field_simp
    rw [hre]
    exact hsub
  refine hmul.trans_eq ?_
  rw [← mul_pow, ← div_pow]
  congr 1
  dsimp only [δ]
  field_simp
  ring

/-- **Corollary (`cor:kkl_applied`, `main.tex:1592-1607`, general Markov form)**:
under the hypotheses of `lem_KKL_applied`, for any `ε > 0`,
`Pr_{σ ~ Unif}[|2 Pr[⟨σ, col⟩ = 1] - 1| ≥ ε] ≤ (4 L / (R M)) ^ R / ε²`.
For `L = γ R M` and `ε = (8 γ) ^ (R / 2)` this gives the sharp bound `2 ^ (-R)` (correcting the
line-1605 arithmetic slip `2 ^ (1 - 2 R)`). -/
theorem cor_kkl_applied {β : Type*} [Fintype β] {R M : ℕ} (hR : 0 < R) [NeZero M]
    (joint : PMF (β × (Fin R → Fin M → Bool))) {L ε : ℝ} (hRL : (R : ℝ) ≤ L) (hε : 0 < ε)
    (hdef : (R * M : ℝ) - avgMinEntropy (joint.map (Prod.map id Function.uncurry)) ≤ L) :
    ((PMF.uniformOfFintype (Fin R → Fin M)).toOuterMeasure
      {σ | ε ≤ |2 * posProb zeroXorColParity (joint.map Prod.snd) σ - 1|}).toReal ≤
      (4 * L / ((R : ℝ) * (M : ℝ))) ^ R / ε ^ 2 := by
  classical
  let bad : Finset (Fin R → Fin M) := Finset.univ.filter fun σ =>
    ε ≤ |2 * posProb zeroXorColParity (joint.map Prod.snd) σ - 1|
  have hset : {σ : Fin R → Fin M |
      ε ≤ |2 * posProb zeroXorColParity (joint.map Prod.snd) σ - 1|} = (bad : Set _) := by
    ext σ; simp [bad]
  rw [hset, PMF.toOuterMeasure_apply_finset, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
  rw [le_div_iff₀ (sq_pos_of_pos hε)]
  calc (∑ σ ∈ bad, ((PMF.uniformOfFintype (Fin R → Fin M)) σ).toReal) * ε ^ 2
      = ∑ σ ∈ bad, ((PMF.uniformOfFintype (Fin R → Fin M)) σ).toReal * ε ^ 2 :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ σ ∈ bad, ((PMF.uniformOfFintype (Fin R → Fin M)) σ).toReal *
          (2 * posProb zeroXorColParity (joint.map Prod.snd) σ - 1) ^ 2 := by
        refine Finset.sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hle := (Finset.mem_filter.mp hσ).2
        rw [← sq_abs (2 * posProb zeroXorColParity (joint.map Prod.snd) σ - 1), sq, sq]
        exact mul_le_mul hle hle hε.le (abs_nonneg _)
    _ ≤ ∑ σ : Fin R → Fin M, ((PMF.uniformOfFintype (Fin R → Fin M)) σ).toReal *
          (2 * posProb zeroXorColParity (joint.map Prod.snd) σ - 1) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    _ ≤ (4 * L / ((R : ℝ) * (M : ℝ))) ^ R := lem_KKL_applied hR joint hRL hdef

end Papers.arxiv_2510_17717
