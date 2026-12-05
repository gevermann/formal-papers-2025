module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Daniel M. Kane, Jackson
   Morris, Anthony Ostuni, Kewen Wu, "Quantum Advantage from Sampling Shallow Circuits: Beyond
   Hardness of Marginals", arXiv:2510.07808, https://arxiv.org/abs/2510.07808. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.Product
public import Papers.arxiv_2510_07808.ClassicalLowerBoundTools
public import Papers.arxiv_2510_07808.Defs
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical `NC⁰` Upper Bounds (`prop:nc0_upper` and `prop:nc0_upper2`)

This module formalizes Section 5.2 of `arXiv:2510.07808` unconditionally under standard Lean
axioms, together with shared uniform parity-chain and XOR-symmetrization lemmas.

## Main results

* `prop_nc0_upper` (`prop:nc0_upper`): if `m ≥ Nat.choose (n + 1) 2` (`0 < m`), then
  `dHardBits n m hm` is a `6`-local distribution with unbiased random input bits.
* `prop_nc0_upper2` (`prop:nc0_upper2`): if `m ≥ n - 1` (`0 < m`), then `dHardStarBits n m hm` is
  a `6`-local distribution with unbiased random input bits.
-/

public section

namespace Papers.arxiv_2510_07808

open Cslib.Probability.PMF
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Helper Lemmas on Uniform Parity Samplers and XOR Symmetrization -/

/-- `2`-local Babai–Boppana–Lagarias chain sampler generating a uniform `m`-bit string of parity
`b` from `m - 1` uniform random bits `r`. -/
def parityChain (m : ℕ) (hm : 0 < m) (b : Bool) (r : Fin (m - 1) → Bool) : Fin m → Bool :=
  fun i ↦
    (if h1 : 0 < i.1 then r ⟨i.1 - 1, by have := i.2; omega⟩ else false) ^^
    (if h2 : i.1 < m - 1 then r ⟨i.1, h2⟩ else b)

private theorem parityBool_eq_decide {ι : Type*} [Fintype ι] (x : ι → Bool) :
    parityBool x = decide (hammingWeight x % 2 = 1) := by
  cases hp : parityBool x
  · have h0 := (parityBool_eq_false_iff x).mp hp
    symm; exact decide_eq_false (by omega)
  · have h1 := (parityBool_eq_true_iff x).mp hp
    symm; exact decide_eq_true h1

theorem parityChain_apply (m : ℕ) (hm : 0 < m) (b : Bool) (r : Fin (m - 1) → Bool) (i : Fin m) :
    parityChain m hm b r i =
      ((if h1 : 0 < i.1 then r ⟨i.1 - 1, by have := i.2; omega⟩ else false) ^^
       (if h2 : i.1 < m - 1 then r ⟨i.1, h2⟩ else b)) := by
  rfl

private theorem parityBool_parityChain (m : ℕ) (hm : 0 < m) (b : Bool) (r : Fin (m - 1) → Bool) :
    parityBool (parityChain m hm b r) = b := by
  have : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩
  have : Std.Associative Bool.xor := ⟨Bool.xor_assoc⟩
  have hfold : ∀ (k : ℕ) (hk : k ≤ m),
      (Finset.univ.filter fun i : Fin m ↦ i.1 < k).fold (· ^^ ·) false (parityChain m hm b r) =
        if h : k = 0 then false
        else if hlt : k < m then r ⟨k - 1, by omega⟩
        else b := by
    intro k
    induction k with
    | zero =>
      intro _
      have hempty : (Finset.univ.filter fun i : Fin m ↦ i.1 < 0) = ∅ := by ext i; simp
      rw [hempty, Finset.fold_empty]; rfl
    | succ k ih =>
      intro hk
      let ik : Fin m := ⟨k, by omega⟩
      have hset : (Finset.univ.filter fun i : Fin m ↦ i.1 < k + 1) =
          insert ik (Finset.univ.filter fun i : Fin m ↦ i.1 < k) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, ik]; omega
      have hnot : ik ∉ (Finset.univ.filter fun i : Fin m ↦ i.1 < k) := by
        simp [ik]
      rw [hset, Finset.fold_insert hnot, ih (by omega)]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceDIte, parityChain, ik, lt_self_iff_false, Bool.false_xor, Bool.xor_false,
          Nat.succ_ne_zero]
        by_cases h1 : 1 < m
        · have h0 : 0 < m - 1 := by omega
          simp [h1, h0]
        · have h0 : ¬(0 < m - 1) := by omega
          simp [h1, h0]
      · have hkm : k < m := by omega
        have hkpos : 0 < k := by omega
        simp only [hk0, hkm, ↓reduceDIte, parityChain, ik, hkpos, Nat.succ_ne_zero]
        by_cases hsucc : k + 1 < m
        · have hkm1 : k < m - 1 := by omega
          simp only [hsucc, hkm1, ↓reduceDIte, Nat.add_sub_cancel]
          cases r ⟨k - 1, by omega⟩ <;> cases r ⟨k, hkm1⟩ <;> decide
        · have hkm1 : ¬(k < m - 1) := by omega
          simp only [hsucc, hkm1, ↓reduceDIte]
          cases r ⟨k - 1, by omega⟩ <;> cases b <;> decide
  have hall : (Finset.univ.filter fun i : Fin m ↦ i.1 < m) = Finset.univ := by
    ext i; simp
  have hpar_fold : ∀ (x : Fin m → Bool),
      parityBool x = Finset.univ.fold (· ^^ ·) false x := by
    intro x
    have haux : ∀ (s : Finset (Fin m)),
        decide ((∑ i ∈ s, if x i then 1 else 0) % 2 = 1) = s.fold (· ^^ ·) false x := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.fold_insert ha, ← ih]
        cases x a
        · simp
        · by_cases hs : (∑ i ∈ s, if x i then 1 else 0) % 2 = 1
          · simp only [hs, decide_true, Bool.true_xor, ↓reduceIte]
            exact decide_eq_false (by omega)
          · simp only [hs, decide_false, Bool.true_xor, ↓reduceIte]
            exact decide_eq_true (by omega)
    rw [parityBool_eq_decide, hammingWeight_eq_sum]
    exact haux Finset.univ
  have hf := hfold m le_rfl
  rw [hall] at hf
  have hne : m ≠ 0 := by omega
  have hnotlt : ¬(m < m) := lt_irrefl m
  simp only [hne, hnotlt, ↓reduceDIte] at hf
  rw [hpar_fold, hf]

private theorem parityChain_injective (m : ℕ) (hm : 0 < m) (b : Bool) :
    Function.Injective (parityChain m hm b) := by
  intro r₁ r₂ h
  funext j
  induction hj : j.1 generalizing j with
  | zero =>
    have h0 := congrFun h ⟨0, hm⟩
    have hlt : 0 < m - 1 := by have := j.2; omega
    simp only [parityChain, lt_self_iff_false, ↓reduceDIte, Bool.false_xor, hlt] at h0
    have hfin : (⟨0, hlt⟩ : Fin (m - 1)) = j := Fin.ext hj.symm
    rwa [hfin] at h0
  | succ k ih =>
    have hlt : k + 1 < m - 1 := by have := j.2; omega
    have hprev : r₁ ⟨k, by omega⟩ = r₂ ⟨k, by omega⟩ := ih ⟨k, by omega⟩ rfl
    have hk := congrFun h ⟨k + 1, by omega⟩
    have hpos : 0 < k + 1 := by omega
    simp only [parityChain, hpos, hlt, ↓reduceDIte, Nat.add_sub_cancel, hprev] at hk
    have hfin : (⟨k + 1, hlt⟩ : Fin (m - 1)) = j := Fin.ext hj.symm
    rw [hfin] at hk
    cases h1 : r₂ ⟨k, by omega⟩ <;> cases h2 : r₁ j <;> cases h3 : r₂ j <;> simp_all

theorem map_uniform_parityChain (m : ℕ) (hm : 0 < m) (b : Bool) :
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    (uniformOfFintype (Fin (m - 1) → Bool)).map (parityChain m hm b) =
      uniformParityPMF (Fin m) b := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hbij : Set.BijOn (parityChain m hm b) Set.univ
      (uniformParityFinset (Fin m) b : Set (Fin m → Bool)) := by
    have hmaps : Set.MapsTo (parityChain m hm b) Set.univ
        (uniformParityFinset (Fin m) b : Set (Fin m → Bool)) := fun r _ ↦
      mem_uniformParityFinset_iff.mpr (parityBool_parityChain m hm b r)
    have hinj : Set.InjOn (parityChain m hm b) Set.univ := fun _ _ _ _ h ↦
      parityChain_injective m hm b h
    have hsurj : Set.SurjOn (parityChain m hm b) Set.univ
        (uniformParityFinset (Fin m) b : Set (Fin m → Bool)) := by
      have hcard_eq : (Finset.univ.image (parityChain m hm b)).card =
          (uniformParityFinset (Fin m) b).card := by
        rw [Finset.card_image_of_injective _ (parityChain_injective m hm b),
          Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          card_uniformParityFinset, Fintype.card_fin]
      have hsub : Finset.univ.image (parityChain m hm b) ⊆ uniformParityFinset (Fin m) b := by
        intro y hy
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy
        exact mem_uniformParityFinset_iff.mpr (parityBool_parityChain m hm b r)
      have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
      intro y hy
      have hy' : y ∈ Finset.univ.image (parityChain m hm b) := heq ▸ hy
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy'
      exact ⟨r, trivial, rfl⟩
    exact ⟨hmaps, hinj, hsurj⟩
  ext y
  rw [PMF.map_apply, uniformParityPMF_apply, Fintype.card_fin]
  by_cases hp : parityBool y = b
  · rw [ite_eq_left hp]
    obtain ⟨r₀, _, hr₀⟩ := hbij.2.2 (mem_uniformParityFinset_iff.mpr hp)
    rw [tsum_eq_single r₀]
    · simp only [hr₀, ↓reduceIte, uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
    · intro r hr
      rw [ite_eq_right]
      intro h; exact hr (parityChain_injective m hm b (hr₀.trans h)).symm
  · rw [ite_eq_right hp]
    rw [tsum_eq_zero_iff]
    intro r
    rw [ite_eq_right]
    intro h; exact hp (h ▸ parityBool_parityChain m hm b r)

/-- Averaging `uniformParityPMF` over a uniform parity bit gives `uniformOfFintype`. -/
theorem bind_bool_uniformParityPMF {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (c : Bool) :
    (uniformOfFintype Bool).bind (fun b ↦ uniformParityPMF ι (c ^^ b)) =
      uniformOfFintype (ι → Bool) := by
  ext y
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, uniformOfFintype_apply,
    uniformOfFintype_apply, uniformOfFintype_apply, Fintype.card_bool, Fintype.card_fun,
    Fintype.card_bool]
  simp only [uniformParityPMF_apply, Nat.cast_pow, Nat.cast_ofNat]
  have h1 : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hpow : (2 : ℝ≥0∞) ^ Fintype.card ι = 2 * (2 : ℝ≥0∞) ^ (Fintype.card ι - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ, mul_comm]
  have hmul : (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ (Fintype.card ι - 1))⁻¹ =
      ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ := by
    rw [hpow, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]
  cases parityBool y <;> cases c <;> simp [hmul]

/-- XORing two independent fixed-parity uniform strings gives a uniform string of XOR parity. -/
theorem uniformParityPMF_bind_xor {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (a b : Bool) :
    (uniformParityPMF ι a).bind (fun y ↦ (uniformParityPMF ι b).map fun y' i ↦ y i ^^ y' i) =
      uniformParityPMF ι (a ^^ b) := by
  have hstep (y : ι → Bool) :
      (uniformParityPMF ι b).map (fun y' i ↦ y i ^^ y' i) =
        uniformParityPMF ι (b ^^ parityBool y) := by
    have hcomm : (fun (y' : ι → Bool) (i : ι) ↦ y i ^^ y' i) =
        (fun (y' : ι → Bool) (i : ι) ↦ y' i ^^ y i) := by
      funext y' i; exact Bool.xor_comm _ _
    rw [hcomm, uniformParityPMF_map_xor]
  simp_rw [hstep]
  ext z
  rw [PMF.bind_apply, tsum_fintype]
  have hterm (y : ι → Bool) :
      uniformParityPMF ι a y * uniformParityPMF ι (b ^^ parityBool y) z =
        uniformParityPMF ι a y * uniformParityPMF ι (a ^^ b) z := by
    rw [uniformParityPMF_apply a y]
    by_cases hy : parityBool y = a
    · simp only [hy, ↓reduceIte, Bool.xor_comm b a]
    · simp [hy]
  simp_rw [hterm, ← Finset.sum_mul]
  have hsum : ∑ y : ι → Bool, uniformParityPMF ι a y = 1 := by
    simpa [tsum_fintype] using (uniformParityPMF ι a).tsum_coe
  rw [hsum, one_mul]

/-- XORing a uniform string with any fixed string preserves uniformity. -/
theorem uniformOfFintype_map_xor {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → Bool) :
    (uniformOfFintype (ι → Bool)).map (fun y i ↦ y i ^^ w i) = uniformOfFintype (ι → Bool) := by
  ext z
  rw [PMF.map_apply, tsum_eq_single (fun i ↦ z i ^^ w i)]
  · have heq : (fun i ↦ (z i ^^ w i) ^^ w i) = z :=
      funext fun i ↦ by cases z i <;> cases w i <;> rfl
    rw [heq]; simp [uniformOfFintype_apply]
  · intro y hy
    rw [ite_eq_right]
    intro h; apply hy; funext i
    have hi := congrFun h i
    cases y i <;> cases w i <;> cases z i <;> simp_all

/-- Reindexing `uniformOfFintype` along an equivalence of index types preserves uniformity. -/
theorem uniformOfFintype_map_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) :
    (uniformOfFintype (ι → Bool)).map (fun f (k : κ) ↦ f (e.symm k)) =
      uniformOfFintype (κ → Bool) := by
  let eF : (ι → Bool) ≃ (κ → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  change (uniformOfFintype (ι → Bool)).map eF = uniformOfFintype (κ → Bool)
  ext y
  rw [map_equiv_apply, uniformOfFintype_apply, uniformOfFintype_apply, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_congr e]

/-- Reindexing `IsLocal` along an equivalence of input types preserves `d`-locality. -/
theorem isLocal_comp_equiv {ι₁ ι₂ κ : Type*} {d : ℕ}
    (e : ι₁ ≃ ι₂) {f : (ι₁ → Bool) → κ → Bool} (hf : IsLocal d f) :
    IsLocal d (fun z : ι₂ → Bool ↦ f (z ∘ e)) := by
  classical
  rw [isLocal_iff] at hf ⊢
  intro o
  obtain ⟨S, hS, hdep⟩ := hf o
  refine ⟨S.image e, (Finset.card_image_le).trans hS,
    dependsOnCoord_iff.mpr fun z₁ z₂ hagree ↦ ?_⟩
  exact dependsOnCoord_iff.mp hdep (z₁ ∘ e) (z₂ ∘ e) fun i hi ↦
    hagree (e i) (Finset.mem_image_of_mem e hi)

/-- Uniform `Bool × Bool` mapped by `&&` yields `quarterBernoulli`. -/
private theorem uniform_and_eq_quarter :
    (uniformOfFintype (Bool × Bool)).map (fun p ↦ p.1 && p.2) = quarterBernoulli := by
  ext b
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  cases b
  · simp only [Fintype.sum_bool, uniformOfFintype_apply, Fintype.card_prod, Fintype.card_bool,
      Bool.and_true, Bool.and_false, ↓reduceIte, Bool.false_eq_true, quarterBernoulli_false]
    norm_num [ENNReal.div_eq_inv_mul]
    ring
  · simp only [Fintype.sum_bool, uniformOfFintype_apply, Fintype.card_prod, Fintype.card_bool,
      Bool.and_true, Bool.and_false, ↓reduceIte, quarterBernoulli_true]
    norm_num [one_div]

/-- Uniform `Fin n × Bool → Bool` mapped by `i ↦ a (i, false) && a (i, true)` yields
`quarterProductDist (Fin n)`. -/
private theorem uniform_and_pi_eq_quarter (n : ℕ) :
    (uniformOfFintype ((Fin n × Bool) → Bool)).map
        (fun a (i : Fin n) ↦ a (i, false) && a (i, true)) =
      quarterProductDist (Fin n) := by
  classical
  have heq : uniformOfFintype ((Fin n × Bool) → Bool) =
      (pi fun _ : Fin n ↦ uniformOfFintype (Bool × Bool)).map
        (fun g p ↦ if p.2 then (g p.1).2 else (g p.1).1) := by
    let e : (Fin n → Bool × Bool) ≃ ((Fin n × Bool) → Bool) :=
      { toFun := fun g p ↦ if p.2 then (g p.1).2 else (g p.1).1
        invFun := fun a i ↦ (a (i, false), a (i, true))
        left_inv := fun g ↦ funext fun i ↦ by ext <;> simp
        right_inv := fun a ↦ funext fun ⟨i, b⟩ ↦ by cases b <;> rfl }
    change uniformOfFintype _ = (pi fun _ : Fin n ↦ uniformOfFintype (Bool × Bool)).map e
    ext a
    rw [map_equiv_apply, uniformOfFintype_apply, pi_apply]
    simp only [uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Nat.cast_pow, Nat.cast_mul,
      Nat.cast_ofNat]
    rw [← ENNReal.inv_pow, show ((2 : ℝ≥0∞) * 2) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 n]
  rw [heq, PMF.map_comp]
  have hcomp : ((fun (a : (Fin n × Bool) → Bool) (i : Fin n) ↦ a (i, false) && a (i, true)) ∘
      fun (g : Fin n → Bool × Bool) p ↦ if p.2 then (g p.1).2 else (g p.1).1) =
      fun g (i : Fin n) ↦ (g i).1 && (g i).2 := by
    funext g i; rfl
  rw [hcomp, quarterProductDist_eq_pi]
  ext x
  rw [PMF.map_apply, tsum_fintype, pi_apply]
  have hfac : ∏ i : Fin n, quarterBernoulli (x i) =
      ∑ g : Fin n → Bool × Bool, ∏ i : Fin n,
        if x i = ((g i).1 && (g i).2) then uniformOfFintype (Bool × Bool) (g i) else 0 := by
    simp_rw [← uniform_and_eq_quarter, PMF.map_apply, tsum_fintype]
    trans ∏ i : Fin n, ∑ p : Bool × Bool,
        if x i = (p.1 && p.2) then uniformOfFintype (Bool × Bool) p else 0
    · refine Finset.prod_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h : x i = (p.1 && p.2)
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]
    · exact Fintype.prod_sum fun i p ↦
        if x i = (p.1 && p.2) then uniformOfFintype (Bool × Bool) p else 0
  rw [hfac]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  by_cases h : x = fun i ↦ (g i).1 && (g i).2
  · rw [ite_eq_left h, pi_apply]
    refine Finset.prod_congr rfl fun i _ ↦ by rw [ite_eq_left (congrFun h i)]
  · rw [ite_eq_right h]
    have hex : ∃ i : Fin n, x i ≠ ((g i).1 && (g i).2) := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)

/-- Evaluating a uniform `Bool → Bool` at `false` yields a uniform `Bool`. -/
private theorem map_uniform_eval_false :
    (uniformOfFintype (Bool → Bool)).map (fun f ↦ f false) = uniformOfFintype Bool := by
  ext b
  rw [PMF.map_apply, tsum_fintype, uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  trans ∑ f ∈ Finset.univ.filter (fun f : Bool → Bool ↦ f false = b), ((4 : ℕ) : ℝ≥0∞)⁻¹
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases h : f false = b
    · rw [ite_eq_left h.symm, ite_eq_left h, uniformOfFintype_apply]
      simp [Fintype.card_bool]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun f : Bool → Bool ↦ f false = b).card = 2 := by
      have : (Finset.univ.filter fun f : Bool → Bool ↦ f false = b) =
          {fun c ↦ if c then false else b, fun c ↦ if c then true else b} := by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hf
          cases ht : f true
          · left; funext c; cases c <;> simp [hf, ht]
          · right; funext c; cases c <;> simp [hf, ht]
        · rintro (rfl | rfl) <;> rfl
      rw [this, Finset.card_pair]
      intro h; exact Bool.false_ne_true (congrFun h true)
    rw [hcard, Nat.cast_ofNat, show ((4 : ℕ) : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul]

/-- Splitting `uniformOfFintype ((α ⊕ β) → Bool)` into independent uniform factors on `α` and
`β`. -/
theorem uniform_sum_split {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] :
    uniformOfFintype ((α ⊕ β) → Bool) =
      (uniformOfFintype (α → Bool)).bind fun u ↦
        (uniformOfFintype (β → Bool)).map fun v ↦ Sum.elim u v := by
  ext f
  rw [PMF.bind_apply, tsum_fintype, uniformOfFintype_apply]
  rw [Finset.sum_eq_single (f ∘ Sum.inl)]
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (f ∘ Sum.inr)]
    · have heq : f = Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) := by
        funext x; cases x <;> rfl
      rw [ite_eq_left heq]
      simp only [uniformOfFintype_apply, Fintype.card_fun, Fintype.card_sum, Fintype.card_bool]
      rw [pow_add, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by positivity))
        (Or.inl (ENNReal.natCast_ne_top _))]
    · intro v _ hv
      rw [ite_eq_right]
      intro h; apply hv; funext b; exact (congrFun h (.inr b)).symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu
    have h0 : ((uniformOfFintype (β → Bool)).map fun v ↦ Sum.elim u v) f = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro v; rw [ite_eq_right]
      intro h; apply hu; funext a; exact (congrFun h (.inl a)).symm
    rw [h0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Number of strictly ordered pairs `(i, j)` in `Fin N × Fin N` equals `Nat.choose N 2`. -/
private theorem card_ordered_pairs (N : ℕ) :
    (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2).card = Nat.choose N 2 := by
  induction N with
  | zero => decide
  | succ k ih =>
    let S : Finset (Fin (k + 1) × Fin (k + 1)) := Finset.univ.filter fun p ↦ p.1 < p.2
    let S_old : Finset (Fin (k + 1) × Fin (k + 1)) := S.filter fun p ↦ p.2.1 < k
    let S_new : Finset (Fin (k + 1) × Fin (k + 1)) := S.filter fun p ↦ ¬(p.2.1 < k)
    have hsplit : S_old.card + S_new.card = S.card :=
      Finset.card_filter_add_card_filter_not _
    have hold : S_old.card = Nat.choose k 2 := by
      rw [← ih]
      refine Finset.card_bij (fun p hp ↦ (⟨p.1.1, by
        have h1 := (Finset.mem_filter.mp hp).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        exact lt_trans h2 h1⟩, ⟨p.2.1, (Finset.mem_filter.mp hp).2⟩)) ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (Fin.ext (congrArg (fun q ↦ q.1.1) h))
          (Fin.ext (congrArg (fun q ↦ q.2.1) h))
      · intro q hq
        refine ⟨(⟨q.1.1, by omega⟩, ⟨q.2.1, by omega⟩), ?_, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hq).2⟩, q.2.2⟩
    have hnew : S_new.card = k := by
      have hcard_fin : (Finset.univ : Finset (Fin k)).card = k := by simp
      conv_rhs => rw [← hcard_fin]
      refine Finset.card_bij (fun p hp ↦ (⟨p.1.1, by
        have h1 := (Finset.mem_filter.mp hp).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hlt := p.2.2; omega⟩ : Fin k)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ h
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        have hb1 := p₁.2.2; have hb2 := p₂.2.2
        exact Prod.ext (Fin.ext (congrArg (Fin.val (n := k)) h)) (Fin.ext (by omega))
      · intro i _
        refine ⟨(⟨i.1, by omega⟩, ⟨k, Nat.lt_succ_self k⟩), ?_, Fin.ext rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, lt_irrefl k⟩
    have hchoose : Nat.choose (k + 1) 2 = Nat.choose k 2 + k := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    change S.card = Nat.choose (k + 1) 2
    omega

/-- Number of strictly ordered true pairs in `x : Fin N → Bool` equals `Nat.choose |x| 2`. -/
private theorem card_true_ordered_pairs {N : ℕ} (x : Fin N → Bool) :
    (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ x p.1 = true ∧ x p.2 = true).card =
      Nat.choose (hammingWeight x) 2 := by
  let T : Finset (Fin N) := Finset.univ.filter fun i ↦ x i = true
  have hT_card : T.card = hammingWeight x := by
    rw [hammingWeight_eq_sum, Finset.card_eq_sum_ones, Finset.sum_filter]
  have hpow2 : ∀ (s : Finset (Fin N)),
      (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ p.1 ∈ s ∧ p.2 ∈ s).card =
        Nat.choose s.card 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      let F (t : Finset (Fin N)) :=
        Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ p.1 ∈ t ∧ p.2 ∈ t
      let Fnew := (F (insert a s)).filter fun p ↦ p.1 = a ∨ p.2 = a
      let Fold := (F (insert a s)).filter fun p ↦ ¬(p.1 = a ∨ p.2 = a)
      have hsum := Finset.card_filter_add_card_filter_not (s := F (insert a s))
        (p := fun p ↦ p.1 = a ∨ p.2 = a)
      have hold : Fold = F s := by
        ext ⟨i, j⟩
        simp only [Fold, F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨⟨hij, rfl | hi, rfl | hj⟩, hne⟩ <;> simp_all
        · rintro ⟨hij, hi, hj⟩
          refine ⟨⟨hij, Or.inr hi, Or.inr hj⟩, ?_⟩
          rintro (rfl | rfl) <;> exact ha (by assumption)
      have hnew : Fnew.card = s.card := by
        refine Finset.card_bij (fun p hp ↦ if p.1 = a then p.2 else p.1) ?_ ?_ ?_
        · intro p hp
          obtain ⟨hpF, h3⟩ := Finset.mem_filter.mp hp
          obtain ⟨_, hij, h1, h2⟩ := Finset.mem_filter.mp hpF
          rw [Finset.mem_insert] at h1 h2
          rcases h3 with rfl | rfl
          · simp only [↓reduceIte]
            rcases h2 with h2' | h2'
            · exact absurd (h2' ▸ hij) (lt_irrefl _)
            · exact h2'
          · have hne : p.1 ≠ p.2 := ne_of_lt hij
            simp only [hne, ↓reduceIte]
            rcases h1 with h1' | h1'
            · exact absurd h1' hne
            · exact h1'
        · intro p₁ hp₁ p₂ hp₂ heq
          obtain ⟨hp1F, h1c⟩ := Finset.mem_filter.mp hp₁
          obtain ⟨_, hij1, _, _⟩ := Finset.mem_filter.mp hp1F
          obtain ⟨hp2F, h2c⟩ := Finset.mem_filter.mp hp₂
          obtain ⟨_, hij2, _, _⟩ := Finset.mem_filter.mp hp2F
          rcases h1c with h1l | h1r <;> rcases h2c with h2l | h2r
          · simp only [h1l, h2l, ↓reduceIte] at heq
            exact Prod.ext (h1l.trans h2l.symm) heq
          · have hne2 : p₂.1 ≠ a := h2r ▸ ne_of_lt hij2
            simp only [h1l, hne2, ↓reduceIte] at heq
            exact absurd (lt_trans (h1l ▸ hij1) (heq ▸ h2r ▸ hij2)) (lt_irrefl a)
          · have hne1 : p₁.1 ≠ a := h1r ▸ ne_of_lt hij1
            simp only [hne1, h2l, ↓reduceIte] at heq
            exact absurd (lt_trans (h2l ▸ hij2) (heq.symm ▸ h1r ▸ hij1)) (lt_irrefl a)
          · have hne1 : p₁.1 ≠ a := h1r ▸ ne_of_lt hij1
            have hne2 : p₂.1 ≠ a := h2r ▸ ne_of_lt hij2
            simp only [hne1, hne2, ↓reduceIte] at heq
            exact Prod.ext heq (h1r.trans h2r.symm)
        · intro b hb
          have hba : b ≠ a := fun h ↦ ha (h ▸ hb)
          rcases lt_or_gt_of_ne hba with hlt | hgt
          · refine ⟨(b, a), ?_, by simp [hba]⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt,
              Finset.mem_insert_of_mem hb, Finset.mem_insert_self a s⟩, Or.inr rfl⟩
          · refine ⟨(a, b), ?_, by simp⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt,
              Finset.mem_insert_self a s, Finset.mem_insert_of_mem hb⟩, Or.inl rfl⟩
      rw [Finset.card_insert_of_notMem ha, Nat.choose_succ_succ, Nat.choose_one_right]
      change Fnew.card + Fold.card = (F (insert a s)).card at hsum
      change (F (insert a s)).card = _
      rw [← hsum, hold, ih, hnew]
  rw [← hT_card]; simpa [T] using hpow2 T

/-! ### Section 5.2: `NC⁰` Upper Bounds (`prop:nc0_upper` and `prop:nc0_upper2`) -/

/-- **Proposition 5.8 (`prop:nc0_upper`)**: if `m ≥ Nat.choose (n + 1) 2` (`0 < m`), then
`dHardBits n m hm` is a `6`-local distribution with unbiased random input bits. -/
theorem prop_nc0_upper {n m : ℕ} (hm : 0 < m) (hchoose : Nat.choose (n + 1) 2 ≤ m) :
    IsUnbiasedLocalDist 6 (dHardBits n m hm) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let pairs : Finset (Fin (n + 1) × Fin (n + 1)) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hpairs_card : pairs.card = Nat.choose (n + 1) 2 := card_ordered_pairs (n + 1)
  let ePairs : pairs ≃ Fin (Nat.choose (n + 1) 2) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hpairs_card])
  let ι := ((Fin n × Bool) ⊕ Bool) ⊕ Fin (m - 1)
  let xOf (a : (Fin n × Bool) → Bool) : Fin n → Bool := fun i ↦ a (i, false) && a (i, true)
  let xTilde (a : (Fin n × Bool) → Bool) (b : Bool) : Fin (n + 1) → Bool :=
    fun k ↦ if h : k.1 < n then xOf a ⟨k.1, h⟩ else b
  let wOf (a : (Fin n × Bool) → Bool) (b : Bool) : Fin m → Bool := fun j ↦
    if h : j.1 < Nat.choose (n + 1) 2 then
      let p := (ePairs.symm ⟨j.1, h⟩).1
      xTilde a b p.1 && xTilde a b p.2
    else false
  let fRaw (u : ι → Bool) : (Fin n ⊕ Fin m) → Bool :=
    let a : (Fin n × Bool) → Bool := fun p ↦ u (.inl (.inl p))
    let b : Bool := u (.inl (.inr false))
    let r : Fin (m - 1) → Bool := fun j ↦ u (.inr j)
    let z : Fin m → Bool := parityChain m hm false r
    Sum.elim (xOf a) (fun j ↦ z j ^^ wOf a b j)
  have hfRaw_local : IsLocal 6 fRaw := by
    rw [isLocal_iff]
    rintro (i | j)
    · refine ⟨{.inl (.inl (i, false)), .inl (.inl (i, true))}, ?_,
        dependsOnCoord_iff.mpr fun u₁ u₂ h ↦ ?_⟩
      · exact (Finset.card_le_two).trans (by decide)
      · have h1 := h (.inl (.inl (i, false))) (by simp)
        have h2 := h (.inl (.inl (i, true))) (by simp)
        simp [fRaw, xOf, h1, h2]
    · let S_z : Finset ι :=
        (if h1 : 0 < j.1 then {.inr ⟨j.1 - 1, by have := j.2; omega⟩} else ∅) ∪
        (if h2 : j.1 < m - 1 then {.inr ⟨j.1, h2⟩} else ∅)
      let S_xt (k : Fin (n + 1)) : Finset ι :=
        if h : k.1 < n then
          {.inl (.inl (⟨k.1, h⟩, false)), .inl (.inl (⟨k.1, h⟩, true))}
        else {.inl (.inr false)}
      let S_w : Finset ι :=
        if h : j.1 < Nat.choose (n + 1) 2 then
          let p := (ePairs.symm ⟨j.1, h⟩).1
          S_xt p.1 ∪ S_xt p.2
        else ∅
      have hSz_card : S_z.card ≤ 2 := by
        refine (Finset.card_union_le _ _).trans ?_
        have h1 : (if h1 : 0 < j.1 then ({.inr ⟨j.1 - 1, by have := j.2; omega⟩} : Finset ι)
            else ∅).card ≤ 1 := by split_ifs <;> simp
        have h2 : (if h2 : j.1 < m - 1 then ({.inr ⟨j.1, h2⟩} : Finset ι)
            else ∅).card ≤ 1 := by split_ifs <;> simp
        omega
      have hSxt_card (k : Fin (n + 1)) : (S_xt k).card ≤ 2 := by
        dsimp only [S_xt]
        split_ifs
        · exact Finset.card_le_two
        · simp
      have hSw_card : S_w.card ≤ 4 := by
        dsimp only [S_w]
        split_ifs with h
        · exact (Finset.card_union_le _ _).trans
            (by
              have := hSxt_card (ePairs.symm ⟨j.1, h⟩).1.1
              have := hSxt_card (ePairs.symm ⟨j.1, h⟩).1.2
              omega)
        · simp
      refine ⟨S_z ∪ S_w, (Finset.card_union_le _ _).trans (by omega),
        dependsOnCoord_iff.mpr fun u₁ u₂ hagree ↦ ?_⟩
      have hz_eq : parityChain m hm false (fun k ↦ u₁ (.inr k)) j =
          parityChain m hm false (fun k ↦ u₂ (.inr k)) j := by
        dsimp only [parityChain]
        congr 1
        · split_ifs with h1
          · exact hagree _ (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h1])))
          · rfl
        · split_ifs with h2
          · exact hagree _ (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [h2])))
          · rfl
      have hxt_eq (k : Fin (n + 1)) (hsub : S_xt k ⊆ S_w) :
          xTilde (fun p ↦ u₁ (.inl (.inl p))) (u₁ (.inl (.inr false))) k =
          xTilde (fun p ↦ u₂ (.inl (.inl p))) (u₂ (.inl (.inr false))) k := by
        dsimp only [xTilde, xOf]
        split_ifs with hk
        · have h1 := hagree (.inl (.inl (⟨k.1, hk⟩, false))) (Finset.mem_union_right _
            (hsub (by dsimp only [S_xt]; rw [dite_eq_left hk]; simp)))
          have h2 := hagree (.inl (.inl (⟨k.1, hk⟩, true))) (Finset.mem_union_right _
            (hsub (by dsimp only [S_xt]; rw [dite_eq_left hk]; simp)))
          rw [h1, h2]
        · exact hagree (.inl (.inr false)) (Finset.mem_union_right _
            (hsub (by dsimp only [S_xt]; rw [dite_eq_right hk]; simp)))
      have hw_eq : wOf (fun p ↦ u₁ (.inl (.inl p))) (u₁ (.inl (.inr false))) j =
          wOf (fun p ↦ u₂ (.inl (.inl p))) (u₂ (.inl (.inr false))) j := by
        dsimp only [wOf]
        split_ifs with hj
        · have h1 := hxt_eq (ePairs.symm ⟨j.1, hj⟩).1.1
            (by dsimp only [S_w]; rw [dite_eq_left hj]; exact Finset.subset_union_left)
          have h2 := hxt_eq (ePairs.symm ⟨j.1, hj⟩).1.2
            (by dsimp only [S_w]; rw [dite_eq_left hj]; exact Finset.subset_union_right)
          rw [h1, h2]
        · rfl
      simp only [fRaw, Sum.elim_inr, hz_eq, hw_eq]
  have hw_weight (a : (Fin n × Bool) → Bool) (b : Bool) :
      hammingWeight (wOf a b) = Nat.choose (hammingWeight (xTilde a b)) 2 := by
    rw [← card_true_ordered_pairs (xTilde a b), hammingWeight_eq_sum, ← Finset.sum_filter,
      ← Finset.card_eq_sum_ones]
    refine Finset.card_bij (fun j hj ↦ (ePairs.symm ⟨j.1, by
      have hmem := (Finset.mem_filter.mp hj).2
      dsimp only [wOf] at hmem
      by_contra hnot; rw [dite_eq_right hnot] at hmem; exact Bool.false_ne_true hmem⟩).1) ?_ ?_ ?_
    · intro j hj
      have hmem := (Finset.mem_filter.mp hj).2
      dsimp only [wOf] at hmem
      have hjlt : j.1 < Nat.choose (n + 1) 2 := by
        by_contra hnot; rw [dite_eq_right hnot] at hmem; exact Bool.false_ne_true hmem
      rw [dite_eq_left hjlt] at hmem
      have hp := (Finset.mem_filter.mp (ePairs.symm ⟨j.1, hjlt⟩).2).2
      rw [Bool.and_eq_true] at hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hmem.1, hmem.2⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁.1 < Nat.choose (n + 1) 2 := by
        have hmem := (Finset.mem_filter.mp hj₁).2
        dsimp only [wOf] at hmem
        by_contra hnot; rw [dite_eq_right hnot] at hmem; exact Bool.false_ne_true hmem
      have h2 : j₂.1 < Nat.choose (n + 1) 2 := by
        have hmem := (Finset.mem_filter.mp hj₂).2
        dsimp only [wOf] at hmem
        by_contra hnot; rw [dite_eq_right hnot] at hmem; exact Bool.false_ne_true hmem
      have hsub : ePairs.symm ⟨j₁.1, h1⟩ = ePairs.symm ⟨j₂.1, h2⟩ := Subtype.ext heq
      have hfin := ePairs.symm.injective hsub
      exact Fin.ext (congrArg (Fin.val (n := Nat.choose (n + 1) 2)) hfin)
    · intro p hp
      obtain ⟨hlt, h1, h2⟩ := (Finset.mem_filter.mp hp).2
      have hp_mem : p ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      let idx := ePairs ⟨p, hp_mem⟩
      refine ⟨⟨idx.1, lt_of_lt_of_le idx.2 hchoose⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [wOf]
        rw [dite_eq_left idx.2]
        have hsymm : ePairs.symm ⟨idx.1, idx.2⟩ = ⟨p, hp_mem⟩ := ePairs.symm_apply_apply _
        rw [hsymm]; simp [h1, h2]
      · have hsymm : ePairs.symm ⟨idx.1, idx.2⟩ = ⟨p, hp_mem⟩ := ePairs.symm_apply_apply _
        exact congrArg Subtype.val hsymm
  have hwt_xTilde (a : (Fin n × Bool) → Bool) (b : Bool) :
      hammingWeight (xTilde a b) = hammingWeight (xOf a) + (if b then 1 else 0) := by
    rw [hammingWeight_eq_sum, hammingWeight_eq_sum, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [xTilde, i.2]
    · simp [xTilde]
  have hw_par (a : (Fin n × Bool) → Bool) (b : Bool) :
      parityBool (wOf a b) =
        if Odd (hammingWeight (xOf a)) then
          decide ((hammingWeight (xOf a) / 2) % 2 = 1) ^^ b
        else
          decide ((hammingWeight (xOf a) / 2) % 2 = 1) := by
    have hwt := hw_weight a b
    have hxt := hwt_xTilde a b
    have hch (t : ℕ) : Nat.choose t 2 = t * (t - 1) / 2 := Nat.choose_two_right t
    have hmul_odd_mod (a b : ℕ) (hb : b % 2 = 1) : (a * b) % 2 = a % 2 := by
      rw [Nat.mul_mod, hb, mul_one, Nat.mod_mod]
    by_cases hodd : Odd (hammingWeight (xOf a))
    · obtain ⟨k, hk⟩ := hodd
      rw [ite_eq_left ⟨k, hk⟩]
      have hdiv : hammingWeight (xOf a) / 2 = k := by omega
      rw [hdiv]
      cases b
      · have hval : hammingWeight (wOf a false) = k * (2 * k + 1) := by
          rw [hwt, hch, hxt, hk]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          have : (2 * k + 1) * (2 * k + 1 - 1) = 2 * (k * (2 * k + 1)) := by
            have : 2 * k + 1 - 1 = 2 * k := by omega
            rw [this]; ring
          omega
        rw [parityBool_eq_decide, hval, Bool.xor_false, hmul_odd_mod k (2 * k + 1) (by omega)]
      · have hval : hammingWeight (wOf a true) = (k + 1) * (2 * k + 1) := by
          rw [hwt, hch, hxt, hk]; simp only [↓reduceIte]
          have : (2 * k + 1 + 1) * (2 * k + 1 + 1 - 1) = 2 * ((k + 1) * (2 * k + 1)) := by
            have : 2 * k + 1 + 1 - 1 = 2 * k + 1 := by omega
            rw [this]; ring
          omega
        rw [parityBool_eq_decide, hval, hmul_odd_mod (k + 1) (2 * k + 1) (by omega)]
        by_cases hk2 : k % 2 = 1
        · simp only [hk2, decide_true, Bool.true_xor]; exact decide_eq_false (by omega)
        · simp only [hk2, decide_false, Bool.false_xor]; exact decide_eq_true (by omega)
    · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hodd
      rw [ite_eq_right hodd]
      have hdiv : hammingWeight (xOf a) / 2 = k := by omega
      rw [hdiv]
      cases b
      · have hval : hammingWeight (wOf a false) = k * (2 * k - 1) := by
          rw [hwt, hch, hxt, hk]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · simp
          · have : (k + k) * (k + k - 1) = 2 * (k * (2 * k - 1)) := by
              have h1 : k + k = 2 * k := by omega
              rw [h1]; ring
            omega
        rw [parityBool_eq_decide, hval]
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp
        · rw [hmul_odd_mod k (2 * k - 1) (by omega)]
      · have hval : hammingWeight (wOf a true) = k * (2 * k + 1) := by
          rw [hwt, hch, hxt, hk]; simp only [↓reduceIte]
          have : (k + k + 1) * (k + k + 1 - 1) = 2 * (k * (2 * k + 1)) := by
            have h1 : k + k + 1 - 1 = 2 * k := by omega
            rw [h1]; ring
          omega
        rw [parityBool_eq_decide, hval, hmul_odd_mod k (2 * k + 1) (by omega)]
  have hlaw : (uniformOfFintype (ι → Bool)).map fRaw = dHardBits n m hm := by
    rw [uniform_sum_split, PMF.map_bind]
    have hinner (ab : ((Fin n × Bool) ⊕ Bool) → Bool) :
        ((uniformOfFintype (Fin (m - 1) → Bool)).map fun r ↦ Sum.elim ab r).map fRaw =
          (uniformParityPMF (Fin m) (parityBool (wOf (ab ∘ Sum.inl) (ab (.inr false))))).map
            fun y ↦ (pairEquiv n m).symm (xOf (ab ∘ Sum.inl), y) := by
      rw [PMF.map_comp]
      have hcomp : (fRaw ∘ fun r ↦ Sum.elim ab r) =
          (fun y ↦ (pairEquiv n m).symm (xOf (ab ∘ Sum.inl), y)) ∘
          (fun z j ↦ z j ^^ wOf (ab ∘ Sum.inl) (ab (.inr false)) j) ∘
          parityChain m hm false := by
        funext r o
        cases o <;>
          simp only [Function.comp_apply, fRaw, Sum.elim_inl, Sum.elim_inr,
            pairEquiv_symm_inl, pairEquiv_symm_inr] <;> rfl
      rw [hcomp, ← PMF.map_comp, ← PMF.map_comp, map_uniform_parityChain,
        uniformParityPMF_map_xor, Bool.false_xor]
    simp_rw [hinner]
    rw [uniform_sum_split, PMF.bind_bind]
    have hstep_a (a : (Fin n × Bool) → Bool) :
        ((uniformOfFintype (Bool → Bool)).map fun bfun ↦ Sum.elim a bfun).bind
          (fun ab ↦ (uniformParityPMF (Fin m)
            (parityBool (wOf (ab ∘ Sum.inl) (ab (.inr false))))).map
            fun y ↦ (pairEquiv n m).symm (xOf (ab ∘ Sum.inl), y)) =
        ((if Odd (hammingWeight (xOf a)) then uniformOfFintype (Fin m → Bool)
          else uniformParityPMF (Fin m) (decide ((hammingWeight (xOf a) / 2) % 2 = 1))).map
          fun y ↦ (pairEquiv n m).symm (xOf a, y)) := by
      rw [PMF.bind_map]
      have hfun : ((fun ab : ((Fin n × Bool) ⊕ Bool) → Bool ↦
            (uniformParityPMF (Fin m)
              (parityBool (wOf (ab ∘ Sum.inl) (ab (.inr false))))).map
              fun y ↦ (pairEquiv n m).symm (xOf (ab ∘ Sum.inl), y)) ∘
            fun bfun ↦ Sum.elim a bfun) =
          (fun b ↦ (uniformParityPMF (Fin m) (parityBool (wOf a b))).map
            fun y ↦ (pairEquiv n m).symm (xOf a, y)) ∘
            (fun bfun : Bool → Bool ↦ bfun false) := by
        funext bfun
        have h1 : (Sum.elim a bfun) ∘ Sum.inl = a := rfl
        simp only [Function.comp_apply, h1, Sum.elim_inr]
      rw [hfun, ← PMF.bind_map, map_uniform_eval_false]
      simp_rw [hw_par a]
      by_cases hodd : Odd (hammingWeight (xOf a))
      · simp only [hodd, ↓reduceIte]
        rw [← PMF.map_bind, bind_bool_uniformParityPMF]
      · simp only [hodd, ↓reduceIte, PMF.bind_const]
    simp_rw [hstep_a]
    rw [dHardBits_eq, dHard_eq_bind, PMF.map_bind, ← uniform_and_pi_eq_quarter n, PMF.bind_map]
    refine congrArg (PMF.bind (uniformOfFintype ((Fin n × Bool) → Bool))) (funext fun a ↦ ?_)
    conv_rhs => dsimp only [Function.comp_apply]; rw [PMF.map_comp]
    rfl
  let eI : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  rw [isUnbiasedLocalDist_iff]
  refine ⟨Fintype.card ι, fun z ↦ fRaw (z ∘ eI), isLocal_comp_equiv eI hfRaw_local, ?_⟩
  rw [← hlaw, ← uniformOfFintype_map_comp_equiv eI.symm, PMF.map_comp]
  congr 1

/-- Exact Hamming-weight halving identity for the Babai–Boppana–Lagarias even-weight chain:
`|parityChain n hn false r| = 2 * ∑_{j < n - 1} (r_j ⊕ (r_j ∧ r_{j+1}))`. -/
private theorem hammingWeight_parityChain_eq_two_mul {n : ℕ} (hn : 0 < n)
    (r : Fin (n - 1) → Bool) :
    hammingWeight (parityChain n hn false r) =
      2 * ∑ j : Fin (n - 1),
        if (r j ^^ (r j && (if h : j.1 + 1 < n - 1 then r ⟨j.1 + 1, h⟩ else false)))
        then 1 else 0 := by
  let R (k : ℕ) : ℤ :=
    if h1 : 0 < k then
      if h2 : k - 1 < n - 1 then if r ⟨k - 1, h2⟩ then 1 else 0 else 0
    else 0
  have hR0 : R 0 = 0 := by simp [R]
  have hRn : R n = 0 := by
    dsimp only [R]
    by_cases h1 : 0 < n
    · simp [h1]
    · simp [h1]
  have hterm_int (i : Fin n) :
      ((if parityChain n hn false r i then (1 : ℕ) else 0 : ℕ) : ℤ) =
        R i.1 + R (i.1 + 1) - 2 * R i.1 * R (i.1 + 1) := by
    dsimp only [parityChain, R]
    by_cases h1 : 0 < i.1 <;> by_cases h2 : i.1 < n - 1
    · have h1' : i.1 - 1 < n - 1 := by have := i.2; omega
      have hpos : 0 < i.1 + 1 := by omega
      simp only [h1, h2, h1', hpos, Nat.add_sub_cancel, ↓reduceDIte]
      cases r ⟨i.1 - 1, h1'⟩ <;> cases r ⟨i.1, h2⟩ <;> decide
    · have h1' : i.1 - 1 < n - 1 := by have := i.2; omega
      have hpos : 0 < i.1 + 1 := by omega
      simp only [h1, h2, h1', hpos, Nat.add_sub_cancel, ↓reduceDIte]
      cases r ⟨i.1 - 1, h1'⟩ <;> decide
    · have hpos : 0 < i.1 + 1 := by omega
      simp only [h1, h2, hpos, Nat.add_sub_cancel, ↓reduceDIte]
      cases r ⟨i.1, h2⟩ <;> decide
    · have hpos : 0 < i.1 + 1 := by omega
      simp only [h1, h2, hpos, Nat.add_sub_cancel, ↓reduceDIte]
      decide
  have hsum_R : ∑ i : Fin n, R i.1 = ∑ j : Fin (n - 1), R (j.1 + 1) := by
    let i0 : Fin n := ⟨0, hn⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    change R 0 + _ = _
    rw [hR0, zero_add]
    refine Finset.sum_bij (fun (i : Fin n) (hi : i ∈ Finset.univ.erase i0) ↦
        (⟨i.1 - 1, by have := i.2; have hne : i.1 ≠ 0 := fun h ↦
          (Finset.mem_erase.mp hi).1 (Fin.ext h); omega⟩ : Fin (n - 1)))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi₁).1 (Fin.ext h)
      have h2 : i₂.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi₂).1 (Fin.ext h)
      exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
    · intro j _
      refine ⟨⟨j.1 + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ by
        have := congrArg Fin.val h; simp [i0] at this, Finset.mem_univ _⟩,
        Fin.ext (Nat.add_sub_cancel j.1 1)⟩
    · intro i hi
      have hne : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      congr 1; dsimp only; omega
  have hsum_Rsucc : ∑ i : Fin n, R (i.1 + 1) = ∑ j : Fin (n - 1), R (j.1 + 1) := by
    let ilast : Fin n := ⟨n - 1, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ilast)]
    have hlast_eq : R (ilast.1 + 1) = 0 := by
      have : ilast.1 + 1 = n := by dsimp [ilast]; omega
      rw [this, hRn]
    rw [hlast_eq, zero_add]
    refine Finset.sum_bij (fun (i : Fin n) (hi : i ∈ Finset.univ.erase ilast) ↦
        (⟨i.1, by have := i.2; have hne : i.1 ≠ n - 1 := fun h ↦
          (Finset.mem_erase.mp hi).1 (Fin.ext h); omega⟩ : Fin (n - 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := n - 1)) h))
      (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ by
        have := congrArg Fin.val h; dsimp [ilast] at this; omega, Finset.mem_univ _⟩,
        Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have hsum_prod : ∑ i : Fin n, R i.1 * R (i.1 + 1) =
      ∑ j : Fin (n - 1), R (j.1 + 1) * R (j.1 + 2) := by
    let i0 : Fin n := ⟨0, hn⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    change R 0 * R 1 + _ = _
    rw [hR0, zero_mul, zero_add]
    refine Finset.sum_bij (fun (i : Fin n) (hi : i ∈ Finset.univ.erase i0) ↦
        (⟨i.1 - 1, by have := i.2; have hne : i.1 ≠ 0 := fun h ↦
          (Finset.mem_erase.mp hi).1 (Fin.ext h); omega⟩ : Fin (n - 1)))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi₁).1 (Fin.ext h)
      have h2 : i₂.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi₂).1 (Fin.ext h)
      exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
    · intro j _
      refine ⟨⟨j.1 + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ by
        have := congrArg Fin.val h; simp [i0] at this, Finset.mem_univ _⟩,
        Fin.ext (Nat.add_sub_cancel j.1 1)⟩
    · intro i hi
      have hne : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have h1 : i.1 - 1 + 1 = i.1 := by omega
      have h2 : i.1 - 1 + 2 = i.1 + 1 := by omega
      rw [h1, h2]
  have hrhs_term (j : Fin (n - 1)) :
      R (j.1 + 1) - R (j.1 + 1) * R (j.1 + 2) =
        ((if (r j ^^ (r j && (if h : j.1 + 1 < n - 1 then r ⟨j.1 + 1, h⟩ else false)))
          then (1 : ℕ) else 0 : ℕ) : ℤ) := by
    have hpos1 : 0 < j.1 + 1 := by omega
    have hpos2 : 0 < j.1 + 2 := by omega
    have hlt1 : j.1 < n - 1 := j.2
    dsimp only [R]
    simp only [hpos1, hpos2, Nat.add_sub_cancel, hlt1, ↓reduceDIte]
    have hsub2 : j.1 + 2 - 1 = j.1 + 1 := by omega
    rw [hsub2]
    by_cases hlt2 : j.1 + 1 < n - 1
    · simp only [hlt2, ↓reduceDIte]
      cases r j <;> cases r ⟨j.1 + 1, hlt2⟩ <;> decide
    · simp only [hlt2, ↓reduceDIte]
      cases r j <;> decide
  have hcast : (hammingWeight (parityChain n hn false r) : ℤ) =
      (2 * ∑ j : Fin (n - 1),
        if (r j ^^ (r j && (if h : j.1 + 1 < n - 1 then r ⟨j.1 + 1, h⟩ else false)))
        then (1 : ℕ) else 0 : ℤ) := by
    rw [hammingWeight_eq_sum, Nat.cast_sum]
    simp_rw [hterm_int]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_R, hsum_Rsucc]
    have h2prod : ∑ i : Fin n, 2 * R i.1 * R (i.1 + 1) =
        2 * ∑ i : Fin n, R i.1 * R (i.1 + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h2prod, hsum_prod]
    have hcomb : (∑ j : Fin (n - 1), R (j.1 + 1)) + (∑ j : Fin (n - 1), R (j.1 + 1)) -
        2 * ∑ j : Fin (n - 1), R (j.1 + 1) * R (j.1 + 2) =
        2 * ∑ j : Fin (n - 1), (R (j.1 + 1) - R (j.1 + 1) * R (j.1 + 2)) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hcomb]
    simp_rw [hrhs_term]
    push_cast; rfl
  exact_mod_cast hcast

/-- **Proposition 5.9 (`prop:nc0_upper2`)**: if `m ≥ n - 1` (`0 < m`), then `dHardStarBits n m hm`
is a `6`-local distribution with unbiased random input bits. -/
theorem prop_nc0_upper2 {n m : ℕ} (hm : 0 < m) (hmn : n - 1 ≤ m) :
    IsUnbiasedLocalDist 6 (dHardStarBits n m hm) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `n = 0`: `x = ![]`, `|x| = 0` (even), `y ~ uniformParityPMF (Fin m) false` (`2`-local).
    let f0 (r : Fin (m - 1) → Bool) : (Fin 0 ⊕ Fin m) → Bool :=
      Sum.elim Fin.elim0 (parityChain m hm false r)
    have hf0_local : IsLocal 6 f0 := by
      rw [isLocal_iff]
      rintro (i | j)
      · exact Fin.elim0 i
      · let S : Finset (Fin (m - 1)) :=
          (if h1 : 0 < j.1 then {⟨j.1 - 1, by have := j.2; omega⟩} else ∅) ∪
          (if h2 : j.1 < m - 1 then {⟨j.1, h2⟩} else ∅)
        have hScard : S.card ≤ 6 := by
          refine (Finset.card_union_le _ _).trans ?_
          have h1 : (if h1 : 0 < j.1 then
              ({⟨j.1 - 1, by have := j.2; omega⟩} : Finset (Fin (m - 1)))
              else ∅).card ≤ 1 := by split_ifs <;> simp
          have h2 : (if h2 : j.1 < m - 1 then ({⟨j.1, h2⟩} : Finset (Fin (m - 1)))
              else ∅).card ≤ 1 := by split_ifs <;> simp
          omega
        refine ⟨S, hScard, dependsOnCoord_iff.mpr fun r₁ r₂ h ↦ ?_⟩
        dsimp only [f0, Sum.elim_inr, parityChain]
        congr 1
        · split_ifs with h1
          · exact h _ (Finset.mem_union_left _ (by simp [h1]))
          · rfl
        · split_ifs with h2
          · exact h _ (Finset.mem_union_right _ (by simp [h2]))
          · rfl
    rw [isUnbiasedLocalDist_iff]
    refine ⟨m - 1, f0, hf0_local, ?_⟩
    have hcomp : f0 = (fun y ↦ (pairEquiv 0 m).symm (Fin.elim0, y)) ∘ parityChain m hm false := by
      funext r o; cases o with | inl i => exact Fin.elim0 i | inr j => simp [f0]
    rw [dHardStarBits_eq, dHardStar_eq_bind, PMF.map_bind]
    have huni0 : uniformOfFintype (Fin 0 → Bool) = PMF.pure Fin.elim0 := by
      ext x
      have hx : x = Fin.elim0 := funext fun i ↦ Fin.elim0 i
      subst hx
      simp [uniformOfFintype_apply, PMF.pure_apply]
    rw [huni0, PMF.pure_bind, PMF.map_comp]
    have hnotodd : ¬Odd (hammingWeight (Fin.elim0 : Fin 0 → Bool)) := by
      rw [hammingWeight_eq_sum]; simp
    have hwt0 : hammingWeight (Fin.elim0 : Fin 0 → Bool) = 0 := by
      rw [hammingWeight_eq_sum]; simp
    rw [ite_eq_right hnotodd, hwt0]
    simp only [Nat.zero_div, Nat.zero_mod, zero_ne_one, decide_false]
    conv_rhs => rw [hcomp, ← PMF.map_comp, map_uniform_parityChain]
    rfl
  · -- `1 ≤ n`: branch on uniform bit `b` between `(x_even, y_even)` and `(x_odd, y_odd)`.
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let ι := Bool ⊕ (Fin (n - 1) ⊕ Fin m) ⊕ (Fin (n - 1) ⊕ Fin (m - 1))
    let wOf (r : Fin (n - 1) → Bool) : Fin m → Bool := fun j ↦
      if h : j.1 < n - 1 then
        r ⟨j.1, h⟩ ^^ (r ⟨j.1, h⟩ && (if h2 : j.1 + 1 < n - 1 then r ⟨j.1 + 1, h2⟩ else false))
      else false
    let fRaw (u : ι → Bool) : (Fin n ⊕ Fin m) → Bool :=
      let b := u (.inl false)
      let xOdd := parityChain n hn true (fun j ↦ u (.inr (.inl (.inl j))))
      let yOdd := fun j : Fin m ↦ u (.inr (.inl (.inr j)))
      let rEven := fun j : Fin (n - 1) ↦ u (.inr (.inr (.inl j)))
      let xEven := parityChain n hn false rEven
      let z := parityChain m hm false (fun j ↦ u (.inr (.inr (.inr j))))
      let yEven := fun j : Fin m ↦ z j ^^ wOf rEven j
      if b then Sum.elim xOdd yOdd else Sum.elim xEven yEven
    have hfRaw_local : IsLocal 6 fRaw := by
      rw [isLocal_iff]
      rintro (i | j)
      · let S_odd : Finset ι :=
          (if h1 : 0 < i.1 then {.inr (.inl (.inl ⟨i.1 - 1, by have := i.2; omega⟩))} else ∅) ∪
          (if h2 : i.1 < n - 1 then {.inr (.inl (.inl ⟨i.1, h2⟩))} else ∅)
        let S_even : Finset ι :=
          (if h1 : 0 < i.1 then {.inr (.inr (.inl ⟨i.1 - 1, by have := i.2; omega⟩))} else ∅) ∪
          (if h2 : i.1 < n - 1 then {.inr (.inr (.inl ⟨i.1, h2⟩))} else ∅)
        have hS1 : S_odd.card ≤ 2 := by
          refine (Finset.card_union_le _ _).trans ?_
          have a : (if h1 : 0 < i.1 then ({.inr (.inl (.inl ⟨i.1 - 1, by have := i.2; omega⟩))} :
              Finset ι) else ∅).card ≤ 1 := by split_ifs <;> simp
          have b : (if h2 : i.1 < n - 1 then ({.inr (.inl (.inl ⟨i.1, h2⟩))} :
              Finset ι) else ∅).card ≤ 1 := by split_ifs <;> simp
          omega
        have hS2 : S_even.card ≤ 2 := by
          refine (Finset.card_union_le _ _).trans ?_
          have a : (if h1 : 0 < i.1 then ({.inr (.inr (.inl ⟨i.1 - 1, by have := i.2; omega⟩))} :
              Finset ι) else ∅).card ≤ 1 := by split_ifs <;> simp
          have b : (if h2 : i.1 < n - 1 then ({.inr (.inr (.inl ⟨i.1, h2⟩))} :
              Finset ι) else ∅).card ≤ 1 := by split_ifs <;> simp
          omega
        refine ⟨insert (.inl false) (S_odd ∪ S_even),
          (Finset.card_insert_le _ _).trans (by have := Finset.card_union_le S_odd S_even; omega),
          dependsOnCoord_iff.mpr fun u₁ u₂ h ↦ ?_⟩
        have hb : u₁ (.inl false) = u₂ (.inl false) := h _ (Finset.mem_insert_self _ _)
        have hodd : parityChain n hn true (fun j ↦ u₁ (.inr (.inl (.inl j)))) i =
            parityChain n hn true (fun j ↦ u₂ (.inr (.inl (.inl j)))) i := by
          dsimp only [parityChain]
          congr 1
          · split_ifs with h1
            · exact h _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_union_left _ (by simp [h1]))))
            · rfl
          · split_ifs with h2
            · exact h _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_union_right _ (by simp [h2]))))
            · rfl
        have heven : parityChain n hn false (fun j ↦ u₁ (.inr (.inr (.inl j)))) i =
            parityChain n hn false (fun j ↦ u₂ (.inr (.inr (.inl j)))) i := by
          dsimp only [parityChain]
          congr 1
          · split_ifs with h1
            · exact h _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_union_left _ (by simp [h1]))))
            · rfl
          · split_ifs with h2
            · exact h _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_union_right _ (by simp [h2]))))
            · rfl
        simp only [fRaw, hb]
        split_ifs <;> simp [hodd, heven]
      · let S_z : Finset ι :=
          (if h1 : 0 < j.1 then {.inr (.inr (.inr ⟨j.1 - 1, by have := j.2; omega⟩))} else ∅) ∪
          (if h2 : j.1 < m - 1 then {.inr (.inr (.inr ⟨j.1, h2⟩))} else ∅)
        let S_w : Finset ι :=
          (if h1 : j.1 < n - 1 then {.inr (.inr (.inl ⟨j.1, h1⟩))} else ∅) ∪
          (if h2 : j.1 + 1 < n - 1 then {.inr (.inr (.inl ⟨j.1 + 1, h2⟩))} else ∅)
        have hSz : S_z.card ≤ 2 := by
          refine (Finset.card_union_le _ _).trans ?_
          have a : (if h1 : 0 < j.1 then ({.inr (.inr (.inr ⟨j.1 - 1, by have := j.2; omega⟩))} :
              Finset ι) else ∅).card ≤ 1 := by split_ifs <;> simp
          have b : (if h2 : j.1 < m - 1 then ({.inr (.inr (.inr ⟨j.1, h2⟩))} :
              Finset ι) else ∅).card ≤ 1 := by split_ifs <;> simp
          omega
        have hSw : S_w.card ≤ 2 := by
          refine (Finset.card_union_le _ _).trans ?_
          have a : (if h1 : j.1 < n - 1 then ({.inr (.inr (.inl ⟨j.1, h1⟩))} :
              Finset ι) else ∅).card ≤ 1 := by split_ifs <;> simp
          have b : (if h2 : j.1 + 1 < n - 1 then ({.inr (.inr (.inl ⟨j.1 + 1, h2⟩))} :
              Finset ι) else ∅).card ≤ 1 := by split_ifs <;> simp
          omega
        refine ⟨insert (.inl false) (insert (.inr (.inl (.inr j))) (S_z ∪ S_w)), ?_,
          dependsOnCoord_iff.mpr fun u₁ u₂ h ↦ ?_⟩
        · exact (Finset.card_insert_le _ _).trans (by
            have := Finset.card_insert_le (.inr (.inl (.inr j))) (S_z ∪ S_w)
            have := Finset.card_union_le S_z S_w
            omega)
        · have hb : u₁ (.inl false) = u₂ (.inl false) := h _ (Finset.mem_insert_self _ _)
          have hyo : u₁ (.inr (.inl (.inr j))) = u₂ (.inr (.inl (.inr j))) :=
            h _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          have hz : parityChain m hm false (fun k ↦ u₁ (.inr (.inr (.inr k)))) j =
              parityChain m hm false (fun k ↦ u₂ (.inr (.inr (.inr k)))) j := by
            dsimp only [parityChain]
            congr 1
            · split_ifs with h1
              · exact h _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h1])))))
              · rfl
            · split_ifs with h2
              · exact h _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [h2])))))
              · rfl
          have hw : wOf (fun k ↦ u₁ (.inr (.inr (.inl k)))) j =
              wOf (fun k ↦ u₂ (.inr (.inr (.inl k)))) j := by
            dsimp only [wOf]
            split_ifs with h1 h2
            · have ha := h _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_right _ (Finset.mem_union_left _
                  (by rw [dite_eq_left h1]; exact Finset.mem_singleton_self _)))))
              have hb' := h _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_right _ (Finset.mem_union_right _
                  (by rw [dite_eq_left h2]; exact Finset.mem_singleton_self _)))))
              rw [ha, hb']
            · have ha := h _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_right _ (Finset.mem_union_left _
                  (by rw [dite_eq_left h1]; exact Finset.mem_singleton_self _)))))
              rw [ha]
            · rfl
          simp only [fRaw, hb]
          split_ifs <;> simp [hyo, hz, hw]
    have hw_par (r : Fin (n - 1) → Bool) :
        parityBool (wOf r) = decide ((hammingWeight (parityChain n hn false r) / 2) % 2 = 1) := by
      have hwt_w : hammingWeight (wOf r) =
          ∑ j : Fin (n - 1),
            if (r j ^^ (r j && (if h : j.1 + 1 < n - 1 then r ⟨j.1 + 1, h⟩ else false)))
            then 1 else 0 := by
        rw [hammingWeight_eq_sum]
        have hzero : ∀ j : Fin m, ¬(j.1 < n - 1) → (if wOf r j then 1 else 0) = 0 := by
          intro j hj; simp [wOf, hj]
        rw [← Finset.sum_filter_of_ne (p := fun j : Fin m ↦ j.1 < n - 1)
          (fun j _ hne ↦ by by_contra hnot; exact hne (hzero j hnot))]
        refine Finset.sum_bij (fun (j : Fin m)
            (hj : j ∈ Finset.univ.filter fun j : Fin m ↦ j.1 < n - 1) ↦
            (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin (n - 1)))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := n - 1)) h))
          (fun k _ ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 hmn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩,
            Fin.ext rfl⟩)
          (fun j hj ↦ by simp [wOf, (Finset.mem_filter.mp hj).2])
      have h2 := hammingWeight_parityChain_eq_two_mul hn r
      rw [← hwt_w] at h2
      have hdiv : hammingWeight (parityChain n hn false r) / 2 = hammingWeight (wOf r) := by omega
      rw [hdiv, parityBool_eq_decide]
    have hodd_branch :
        (uniformOfFintype ((Fin (n - 1) ⊕ Fin m) → Bool)).map
          (fun p ↦ Sum.elim (parityChain n hn true (p ∘ Sum.inl)) (p ∘ Sum.inr)) =
        (uniformParityPMF (Fin n) true).bind fun x ↦
          (uniformOfFintype (Fin m → Bool)).map fun y ↦ (pairEquiv n m).symm (x, y) := by
      rw [uniform_sum_split, PMF.map_bind, ← map_uniform_parityChain n hn true, PMF.bind_map]
      refine congrArg (PMF.bind (uniformOfFintype (Fin (n - 1) → Bool))) (funext fun r ↦ ?_)
      rw [PMF.map_comp]; congr 1; funext y o
      have h1 : Sum.elim r y ∘ Sum.inl = r := funext fun _ ↦ rfl
      cases o <;> simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
        pairEquiv_symm_inl, pairEquiv_symm_inr, h1]
    have heven_branch :
        (uniformOfFintype ((Fin (n - 1) ⊕ Fin (m - 1)) → Bool)).map
          (fun p ↦ Sum.elim (parityChain n hn false (p ∘ Sum.inl))
            (fun j ↦ parityChain m hm false (p ∘ Sum.inr) j ^^ wOf (p ∘ Sum.inl) j)) =
        (uniformParityPMF (Fin n) false).bind fun x ↦
          (uniformParityPMF (Fin m) (decide ((hammingWeight x / 2) % 2 = 1))).map
            fun y ↦ (pairEquiv n m).symm (x, y) := by
      rw [uniform_sum_split, PMF.map_bind, ← map_uniform_parityChain n hn false, PMF.bind_map]
      refine congrArg (PMF.bind (uniformOfFintype (Fin (n - 1) → Bool))) (funext fun r ↦ ?_)
      rw [PMF.map_comp]
      have hcomp : ((fun p ↦ Sum.elim (parityChain n hn false (p ∘ Sum.inl))
            (fun j ↦ parityChain m hm false (p ∘ Sum.inr) j ^^ wOf (p ∘ Sum.inl) j)) ∘
          fun z ↦ Sum.elim r z) =
          (fun y ↦ (pairEquiv n m).symm (parityChain n hn false r, y)) ∘
          (fun z j ↦ z j ^^ wOf r j) ∘ parityChain m hm false := by
        funext z o
        have h1 : Sum.elim r z ∘ Sum.inl = r := funext fun _ ↦ rfl
        have h2 : Sum.elim r z ∘ Sum.inr = z := funext fun _ ↦ rfl
        cases o <;> simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
          pairEquiv_symm_inl, pairEquiv_symm_inr, h1, h2]
      rw [hcomp, ← PMF.map_comp, ← PMF.map_comp, map_uniform_parityChain,
        uniformParityPMF_map_xor, Bool.false_xor, hw_par r]
      rfl
    have hlaw : (uniformOfFintype (ι → Bool)).map fRaw = dHardStarBits n m hm := by
      rw [uniform_sum_split, PMF.map_bind]
      have hstep_b (bfun : Bool → Bool) :
          ((uniformOfFintype (((Fin (n - 1) ⊕ Fin m) ⊕ (Fin (n - 1) ⊕ Fin (m - 1))) → Bool)).map
            fun v ↦ Sum.elim bfun v).map fRaw =
          if bfun false then
            (uniformParityPMF (Fin n) true).bind fun x ↦
              (uniformOfFintype (Fin m → Bool)).map fun y ↦ (pairEquiv n m).symm (x, y)
          else
            (uniformParityPMF (Fin n) false).bind fun x ↦
              (uniformParityPMF (Fin m) (decide ((hammingWeight x / 2) % 2 = 1))).map
                fun y ↦ (pairEquiv n m).symm (x, y) := by
        rw [PMF.map_comp, uniform_sum_split, PMF.map_bind]
        cases hb : bfun false
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hconst (v₁ : (Fin (n - 1) ⊕ Fin m) → Bool) :
              ((uniformOfFintype ((Fin (n - 1) ⊕ Fin (m - 1)) → Bool)).map
                fun v₂ ↦ Sum.elim v₁ v₂).map
                (fRaw ∘ fun v ↦ Sum.elim bfun v) =
              (uniformOfFintype ((Fin (n - 1) ⊕ Fin (m - 1)) → Bool)).map
                (fun p ↦ Sum.elim (parityChain n hn false (p ∘ Sum.inl))
                  (fun j ↦ parityChain m hm false (p ∘ Sum.inr) j ^^ wOf (p ∘ Sum.inl) j)) := by
            rw [PMF.map_comp]
            congr 1; funext v₂; funext o
            simp only [Function.comp_apply, fRaw, Sum.elim_inl, hb, Bool.false_eq_true, ↓reduceIte]
            cases o <;> rfl
          simp_rw [hconst, PMF.bind_const, heven_branch]
        · simp only [↓reduceIte]
          have hconst (v₁ : (Fin (n - 1) ⊕ Fin m) → Bool) :
              ((uniformOfFintype ((Fin (n - 1) ⊕ Fin (m - 1)) → Bool)).map
                fun v₂ ↦ Sum.elim v₁ v₂).map
                (fRaw ∘ fun v ↦ Sum.elim bfun v) =
              PMF.pure (Sum.elim (parityChain n hn true (v₁ ∘ Sum.inl)) (v₁ ∘ Sum.inr)) := by
            rw [PMF.map_comp]
            have hc : ((fRaw ∘ fun v ↦ Sum.elim bfun v) ∘ fun v₂ ↦ Sum.elim v₁ v₂) =
                fun _ ↦ Sum.elim (parityChain n hn true (v₁ ∘ Sum.inl)) (v₁ ∘ Sum.inr) := by
              funext v₂; funext o
              simp only [Function.comp_apply, fRaw, Sum.elim_inl, hb, ↓reduceIte]
              cases o <;> rfl
            rw [hc]; exact PMF.map_const _ _
          simp_rw [hconst]
          exact hodd_branch
      simp_rw [hstep_b]
      let K : Bool → PMF ((Fin n ⊕ Fin m) → Bool) := fun b ↦
        if b then
          (uniformParityPMF (Fin n) true).bind fun x ↦
            (uniformOfFintype (Fin m → Bool)).map fun y ↦ (pairEquiv n m).symm (x, y)
        else
          (uniformParityPMF (Fin n) false).bind fun x ↦
            (uniformParityPMF (Fin m) (decide ((hammingWeight x / 2) % 2 = 1))).map
              fun y ↦ (pairEquiv n m).symm (x, y)
      have hbm : (uniformOfFintype (Bool → Bool)).bind (K ∘ fun f ↦ f false) =
          ((uniformOfFintype (Bool → Bool)).map fun f ↦ f false).bind K :=
        (PMF.bind_map _ _ _).symm
      change (uniformOfFintype (Bool → Bool)).bind (K ∘ fun f ↦ f false) = _
      rw [hbm, map_uniform_eval_false]
      rw [dHardStarBits_eq, dHardStar_eq_bind, PMF.map_bind]
      have huni_split : uniformOfFintype (Fin n → Bool) =
          (uniformOfFintype Bool).bind (fun b ↦ uniformParityPMF (Fin n) b) := by
        simpa [Bool.false_xor] using (bind_bool_uniformParityPMF (ι := Fin n) false).symm
      rw [huni_split, PMF.bind_bind]
      refine congrArg (PMF.bind (uniformOfFintype Bool)) (funext fun b ↦ ?_)
      cases b
      · dsimp only [K]; simp only [Bool.false_eq_true, ↓reduceIte]
        ext s
        simp only [PMF.bind_apply, tsum_fintype]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [uniformParityPMF_apply]
        by_cases hp : parityBool x = false
        · have hnotodd : ¬Odd (hammingWeight x) := by
            rw [Nat.not_odd_iff_even, Nat.even_iff]
            exact (parityBool_eq_false_iff x).mp hp
          simp only [hp, ↓reduceIte, hnotodd, PMF.map_comp]
          rfl
        · simp [hp]
      · dsimp only [K]; simp only [↓reduceIte]
        ext s
        simp only [PMF.bind_apply, tsum_fintype]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [uniformParityPMF_apply]
        by_cases hp : parityBool x = true
        · have hodd : Odd (hammingWeight x) := Nat.odd_iff.mpr ((parityBool_eq_true_iff x).mp hp)
          simp only [hp, ↓reduceIte, hodd, PMF.map_comp]
          rfl
        · simp [hp]
    let eI : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    rw [isUnbiasedLocalDist_iff]
    refine ⟨Fintype.card ι, fun z ↦ fRaw (z ∘ eI), isLocal_comp_equiv eI hfRaw_local, ?_⟩
    rw [← hlaw, ← uniformOfFintype_map_comp_equiv eI.symm, PMF.map_comp]
    congr 1


end Papers.arxiv_2510_07808
