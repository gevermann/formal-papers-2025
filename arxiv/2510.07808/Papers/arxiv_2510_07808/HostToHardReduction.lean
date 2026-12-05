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
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2510_07808.ClassicalLowerBound
public import Papers.arxiv_2510_07808.ClassicalLowerBoundTools
public import Papers.arxiv_2510_07808.ClassicalUpperBound
public import Papers.arxiv_2510_07808.Defs
public import Papers.arxiv_2510_07808.QuantumHostCircuit
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Locality Reduction (`𝒟_host → 𝒟_hard`) and Iterated Hardness

This module formalizes Section 5.3 (`lem:reduction`) and Corollary 2.6 (`cor:nc_iterated`) of
`arXiv:2510.07808` unconditionally under standard Lean axioms.

## Main results

* `lem_reduction_strong` / `lem_reduction` (`lem:reduction`): for any finite nonempty tree
  `T = (V, E)` and root `v* ∈ V` with `K = ∑ v, T.dist v* v`, there exists a `5`-local reduction
  `red : (Fin (3|V| - 1) → Bool) × (Fin k → Bool) → (Fin |V| ⊕ Fin (|V| + K) → Bool)` mapping
  `((dHost T).map (hostOutputEquiv T hT).symm, 𝒰_{1/2}^k)` exactly to `dHardBits |V| (|V| + K)`.
* `cor_nc_iterated` (`cor:nc_iterated`): for any tree `T`, root `v*`, `d ≥ 1`,
  `|V| ≥ tow (30 (d + 5))`, and `|V| + K ≤ |V|² / tow (30 (d + 5))`, every `d`-local distribution
  has total variation distance at least `0.24` from `(dHost T).map (hostOutputEquiv T hT).symm`.
-/

public section

namespace Papers.arxiv_2510_07808

open Cslib.Probability.PMF
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Section 5.3: Constant-Locality Reduction (`lem:reduction`) and `cor:nc_iterated` -/

private theorem parityBool_eq_decide {ι : Type*} [Fintype ι] (x : ι → Bool) :
    parityBool x = decide (hammingWeight x % 2 = 1) := by
  cases hp : parityBool x
  · have h0 := (parityBool_eq_false_iff x).mp hp
    symm; exact decide_eq_false (by omega)
  · have h1 := (parityBool_eq_true_iff x).mp hp
    symm; exact decide_eq_true h1

private theorem parityBool_list (l : List Bool) :
    parityBool (fun j : Fin l.length ↦ l[j.1]'j.2) = l.foldr (· ^^ ·) false := by
  induction l with
  | nil => simp [parityBool_eq_decide, hammingWeight_eq_sum]
  | cons a t ih =>
    have hwt : hammingWeight (fun j : Fin (a :: t).length ↦ (a :: t)[j.1]'j.2) =
        (if a = true then 1 else 0) + hammingWeight (fun j : Fin t.length ↦ t[j.1]'j.2) := by
      rw [hammingWeight_eq_sum, hammingWeight_eq_sum]
      exact Fin.sum_univ_succ fun j : Fin (t.length + 1) ↦
        if (a :: t)[j.1]'j.2 = true then 1 else 0
    rw [parityBool_eq_decide, List.foldr_cons, ← ih, parityBool_eq_decide]
    simp only [hwt]
    cases a
    · simp
    · by_cases hs : hammingWeight (fun j : Fin t.length ↦ t[j.1]'j.2) % 2 = 1
      · simp only [↓reduceIte, hs, decide_true, Bool.true_xor]
        exact decide_eq_false (by omega)
      · simp only [↓reduceIte, hs, decide_false, Bool.true_xor]
        exact decide_eq_true (by omega)

private theorem pmf_bind_comm {α β γ : Type*} [Finite α] [Finite β]
    (p₁ : PMF α) (p₂ : PMF β) (g : α → β → PMF γ) :
    (p₁.bind fun a ↦ p₂.bind fun b ↦ g a b) = p₂.bind fun b ↦ p₁.bind fun a ↦ g a b := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  ext c; simp only [PMF.bind_apply, tsum_fintype, Finset.mul_sum, mul_left_comm]
  exact Finset.sum_comm

/-- Telescoping edge-XOR identity along any walk `p : T.Walk u v`. -/
private theorem walk_edgeXor_fold {V : Type*} (T : SimpleGraph V) (z : V → Bool) :
    ∀ {u v : V} (p : T.Walk u v),
      (p.darts.map fun d ↦ edgeXor T z ⟨s(d.fst, d.snd), d.adj⟩).foldr (· ^^ ·) false =
        (z u ^^ z v)
  | _, _, .nil => by simp
  | u, v, .cons h q => by
    rw [SimpleGraph.Walk.darts_cons, List.map_cons, List.foldr_cons, walk_edgeXor_fold T z q,
      edgeXor_mk]
    cases z u <;> cases z _ <;> cases z v <;> decide

/-- Concatenating two fixed-parity uniform strings whose parities are jointly flipped by an
unbiased coin `b` produces a uniform `(n + K)`-bit string of parity `a ^^ c`. -/
private theorem bind_bool_concat_uniformParityPMF {n K : ℕ} (hn : 0 < n) (hK : 0 < K)
    (a c : Bool) :
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    have : Nonempty (Fin (n + K)) := ⟨⟨0, by omega⟩⟩
    let concat (y₁ : Fin n → Bool) (y₂ : Fin K → Bool) : Fin (n + K) → Bool :=
      fun j ↦ if h : j.1 < n then y₁ ⟨j.1, h⟩ else y₂ ⟨j.1 - n, by have := j.2; omega⟩
    (uniformOfFintype Bool).bind (fun b ↦
      (uniformParityPMF (Fin n) (a ^^ b)).bind fun y₁ ↦
        (uniformParityPMF (Fin K) (c ^^ b)).map fun y₂ ↦ concat y₁ y₂) =
      uniformParityPMF (Fin (n + K)) (a ^^ c) := by
  intro _ _ _ concat
  let splitEquiv : (Fin (n + K) → Bool) ≃ (Fin n → Bool) × (Fin K → Bool) :=
    { toFun := fun y ↦ (fun i ↦ y ⟨i.1, by omega⟩, fun j ↦ y ⟨n + j.1, by omega⟩)
      invFun := fun p ↦ concat p.1 p.2
      left_inv := fun y ↦ by
        funext j; dsimp only [concat]
        split_ifs with h
        · rfl
        · congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun ⟨y₁, y₂⟩ ↦ Prod.ext
        (funext fun i ↦ by dsimp only [concat]; rw [dite_eq_left i.2])
        (funext fun j ↦ by
          dsimp only [concat]
          have hnot : ¬(n + j.1 < n) := by omega
          rw [dite_eq_right hnot]; congr 1; exact Fin.ext (by dsimp; omega)) }
  have hpar_concat (y₁ : Fin n → Bool) (y₂ : Fin K → Bool) :
      parityBool (concat y₁ y₂) = (parityBool y₁ ^^ parityBool y₂) := by
    have hwt : hammingWeight (concat y₁ y₂) = hammingWeight y₁ + hammingWeight y₂ := by
      rw [hammingWeight_eq_sum, hammingWeight_eq_sum, hammingWeight_eq_sum, Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [concat, i.2]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hnot : ¬(n + j.1 < n) := by omega
        simp [concat, hnot]
    rw [parityBool_eq_decide, parityBool_eq_decide, parityBool_eq_decide, hwt]
    by_cases h1 : hammingWeight y₁ % 2 = 1 <;> by_cases h2 : hammingWeight y₂ % 2 = 1
    · simp only [h1, h2, decide_true, Bool.xor_self]; exact decide_eq_false (by omega)
    · simp only [h1, h2, decide_true, decide_false, Bool.true_xor]; exact decide_eq_true (by omega)
    · simp only [h1, h2, decide_true, decide_false, Bool.false_xor]; exact decide_eq_true (by omega)
    · simp only [h1, h2, decide_false, Bool.xor_self]; exact decide_eq_false (by omega)
  ext y
  obtain ⟨y₁, y₂, rfl⟩ : ∃ y₁ y₂, y = concat y₁ y₂ :=
    ⟨(splitEquiv y).1, (splitEquiv y).2, (splitEquiv.left_inv y).symm⟩
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, uniformOfFintype_apply, Fintype.card_bool]
  have hbranch (b : Bool) :
      ((uniformParityPMF (Fin n) (a ^^ b)).bind fun z₁ ↦
        (uniformParityPMF (Fin K) (c ^^ b)).map fun z₂ ↦ concat z₁ z₂) (concat y₁ y₂) =
        uniformParityPMF (Fin n) (a ^^ b) y₁ * uniformParityPMF (Fin K) (c ^^ b) y₂ := by
    rw [PMF.bind_apply, tsum_eq_single y₁]
    · rw [PMF.map_apply, tsum_eq_single y₂]
      · simp
      · intro z₂ hz₂; rw [ite_eq_right]; intro h
        exact hz₂ (congrArg Prod.snd
          (splitEquiv.symm.injective (a₁ := (y₁, y₂)) (a₂ := (y₁, z₂)) h)).symm
    · intro z₁ hz₁
      have h0 :
          ((uniformParityPMF (Fin K) (c ^^ b)).map fun z₂ ↦ concat z₁ z₂) (concat y₁ y₂) = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]; intro z₂; rw [ite_eq_right]; intro h
        exact hz₁ (congrArg Prod.fst
          (splitEquiv.symm.injective (a₁ := (y₁, y₂)) (a₂ := (z₁, z₂)) h)).symm
      rw [h0, mul_zero]
  rw [hbranch false, hbranch true, uniformParityPMF_apply, uniformParityPMF_apply,
    uniformParityPMF_apply, uniformParityPMF_apply, uniformParityPMF_apply,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hpar_concat]
  have hpow : (2 : ℝ≥0∞)⁻¹ *
      (((2 : ℝ≥0∞) ^ (n - 1))⁻¹ * ((2 : ℝ≥0∞) ^ (K - 1))⁻¹) =
      ((2 : ℝ≥0∞) ^ (n + K - 1))⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (pow_ne_zero _ (by norm_num)))
        (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)),
      ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]
    congr 1
    rw [← pow_add, ← pow_succ']
    congr 1; omega
  cases parityBool y₁ <;> cases parityBool y₂ <;> cases a <;> cases c <;> simp [hpow]

/-- Concatenating independent uniform `Fin n → Bool` and uniform `Fin K → Bool` gives
`uniformOfFintype (Fin (n + K) → Bool)`. -/
private theorem concat_uniformOfFintype {n K : ℕ} :
    let concat (y₁ : Fin n → Bool) (y₂ : Fin K → Bool) : Fin (n + K) → Bool :=
      fun j ↦ if h : j.1 < n then y₁ ⟨j.1, h⟩ else y₂ ⟨j.1 - n, by have := j.2; omega⟩
    (uniformOfFintype (Fin n → Bool)).bind (fun y₁ ↦
      (uniformOfFintype (Fin K → Bool)).map fun y₂ ↦ concat y₁ y₂) =
      uniformOfFintype (Fin (n + K) → Bool) := by
  intro concat
  let splitEquiv : (Fin (n + K) → Bool) ≃ (Fin n → Bool) × (Fin K → Bool) :=
    { toFun := fun y ↦ (fun i ↦ y ⟨i.1, by omega⟩, fun j ↦ y ⟨n + j.1, by omega⟩)
      invFun := fun p ↦ concat p.1 p.2
      left_inv := fun y ↦ by
        funext j; dsimp only [concat]
        split_ifs with h
        · rfl
        · congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun ⟨y₁, y₂⟩ ↦ Prod.ext
        (funext fun i ↦ by dsimp only [concat]; rw [dite_eq_left i.2])
        (funext fun j ↦ by
          dsimp only [concat]
          have hnot : ¬(n + j.1 < n) := by omega
          rw [dite_eq_right hnot]; congr 1; exact Fin.ext (by dsimp; omega)) }
  ext y
  obtain ⟨y₁, y₂, rfl⟩ : ∃ y₁ y₂, y = concat y₁ y₂ :=
    ⟨(splitEquiv y).1, (splitEquiv y).2, (splitEquiv.left_inv y).symm⟩
  rw [PMF.bind_apply, tsum_eq_single y₁]
  · rw [PMF.map_apply, tsum_eq_single y₂]
    · simp only [↓reduceIte, uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      rw [pow_add, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by positivity))
        (Or.inl (ENNReal.natCast_ne_top _))]
    · intro z₂ hz₂; rw [ite_eq_right]; intro h
      exact hz₂ (congrArg Prod.snd
        (splitEquiv.symm.injective (a₁ := (y₁, y₂)) (a₂ := (y₁, z₂)) h)).symm
  · intro z₁ hz₁
    have h0 : ((uniformOfFintype (Fin K → Bool)).map fun z₂ ↦ concat z₁ z₂) (concat y₁ y₂) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]; intro z₂; rw [ite_eq_right]; intro h
      exact hz₁ (congrArg Prod.fst
        (splitEquiv.symm.injective (a₁ := (y₁, y₂)) (a₂ := (z₁, z₂)) h)).symm
    rw [h0, mul_zero]

/-- Strong form of Lemma 2.4 / Section 5.3 (`lem:reduction`): constructs the `5`-local reduction
`red` from `dHost T` to `dHardBits |V| (|V| + K)` together with the exact `(2 * d + 2)`-locality
bound when composed with any `d`-local function `f`. -/
theorem lem_reduction_strong {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (T : SimpleGraph V) (hT : T.IsTree) (vStar : V) :
    let n := Fintype.card V
    let K := ∑ v : V, T.dist vStar v
    ∃ (kAux : ℕ) (red : ((Fin (3 * n - 1) ⊕ Fin kAux) → Bool) → (Fin n ⊕ Fin (n + K)) → Bool),
      IsLocal 5 red ∧
      (∀ {d kIn : ℕ} (f : (Fin kIn → Bool) → Fin (3 * n - 1) → Bool),
        IsLocal d f →
        IsLocal (2 * d + 2) (fun u : (Fin kIn ⊕ Fin kAux) → Bool ↦
          red (Sum.elim (f (u ∘ Sum.inl)) (u ∘ Sum.inr)))) ∧
      (((dHost T).map (hostOutputEquiv T hT).symm).bind fun s ↦
        (uniformOfFintype (Fin kAux → Bool)).map fun a ↦ red (Sum.elim s a)) =
        dHardBits n (n + K) (by have := Fintype.card_pos (α := V); omega) := by
  classical
  intro n K
  have hn : 0 < n := Fintype.card_pos
  have hm : 0 < n + K := by omega
  let eV : V ≃ Fin n := Fintype.equivFin V
  let eE : T.edgeSet ≃ Fin (n - 1) := treeEdgeEquiv T hT
  -- Case split on `K = 0` (`|V| = 1`, trivial identity reduction) vs `1 ≤ K`.
  rcases Nat.eq_zero_or_pos K with hK0 | hK_pos
  · have hV1 : ∀ v : V, v = vStar := by
      intro v
      have hdv : T.dist vStar v = 0 := by
        have hle : T.dist vStar v ≤ ∑ u : V, T.dist vStar u :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
        omega
      exact ((hT.connected.dist_eq_zero_iff).mp hdv).symm
    have hcard1 : n = 1 := by
      rw [show n = Fintype.card V from rfl, Fintype.card_eq_one_iff]
      exact ⟨vStar, hV1⟩
    let red0 (u : (Fin (3 * n - 1) ⊕ Fin 0) → Bool) : (Fin n ⊕ Fin (n + K)) → Bool :=
      fun o ↦ match o with
        | .inl i => u (.inl ⟨i.1, by omega⟩)
        | .inr j => u (.inl ⟨n + j.1, by have := j.2; omega⟩)
    refine ⟨0, red0, ?_, ?_, ?_⟩
    · rw [isLocal_iff]
      rintro (i | j)
      · exact ⟨{.inl ⟨i.1, by omega⟩}, by simp,
          dependsOnCoord_iff.mpr fun u₁ u₂ h ↦ h _ (by simp)⟩
      · exact ⟨{.inl ⟨n + j.1, by have := j.2; omega⟩}, by simp,
          dependsOnCoord_iff.mpr fun u₁ u₂ h ↦ h _ (by simp)⟩
    · intro d kIn f hf
      rw [isLocal_iff] at hf ⊢
      rintro (i | j)
      · obtain ⟨S, hS, hdep⟩ := hf ⟨i.1, by omega⟩
        refine ⟨S.image Sum.inl, (Finset.card_image_le).trans (by omega),
          dependsOnCoord_iff.mpr fun u₁ u₂ h ↦ ?_⟩
        exact dependsOnCoord_iff.mp hdep (u₁ ∘ Sum.inl) (u₂ ∘ Sum.inl)
          fun k hk ↦ h (.inl k) (Finset.mem_image_of_mem _ hk)
      · obtain ⟨S, hS, hdep⟩ := hf ⟨n + j.1, by have := j.2; omega⟩
        refine ⟨S.image Sum.inl, (Finset.card_image_le).trans (by omega),
          dependsOnCoord_iff.mpr fun u₁ u₂ h ↦ ?_⟩
        exact dependsOnCoord_iff.mp hdep (u₁ ∘ Sum.inl) (u₂ ∘ Sum.inl)
          fun k hk ↦ h (.inl k) (Finset.mem_image_of_mem _ hk)
    · have huni0 : uniformOfFintype (Fin 0 → Bool) = PMF.pure Fin.elim0 := by
        ext a; have ha : a = Fin.elim0 := funext fun i ↦ Fin.elim0 i
        subst ha; simp [uniformOfFintype_apply, PMF.pure_apply]
      have hmap_pure (s : Fin (3 * n - 1) → Bool) :
          (PMF.pure Fin.elim0).map (fun a ↦ red0 (Sum.elim s a)) =
            PMF.pure (red0 (Sum.elim s Fin.elim0)) := by
        ext y; simp [PMF.pure_apply]
      simp_rw [huni0, hmap_pure]
      change ((dHost T).map (hostOutputEquiv T hT).symm).map
          (fun s ↦ red0 (Sum.elim s Fin.elim0)) = _
      rw [PMF.map_comp]
      have hcomp : ((fun s ↦ red0 (Sum.elim s Fin.elim0)) ∘ (hostOutputEquiv T hT).symm) =
          fun xyw : (V → Bool) × (V → Bool) × (T.edgeSet → Bool) ↦
            (pairEquiv n (n + K)).symm
              (fun i ↦ xyw.1 (eV.symm i),
                fun j ↦ xyw.2.1 (eV.symm ⟨j.1, by have := j.2; omega⟩)) := by
        funext ⟨x, y, w⟩ o
        cases o with
        | inl i =>
          simp only [Function.comp_apply, red0, Sum.elim_inl, pairEquiv_symm_inl]
          change (hostOutputEquiv T hT).symm (x, y, w) ⟨i.1, _⟩ = _
          rw [hostOutputEquiv_symm_apply, dite_eq_left i.2]
        | inr j =>
          simp only [Function.comp_apply, red0, Sum.elim_inl, pairEquiv_symm_inr]
          change (hostOutputEquiv T hT).symm (x, y, w) ⟨n + j.1, _⟩ = _
          rw [hostOutputEquiv_symm_apply]
          have hnot : ¬(n + j.1 < n) := by omega
          have hlt2 : n + j.1 < 2 * n := by have := j.2; omega
          rw [dite_eq_right hnot, dite_eq_left hlt2]
          congr 2; exact Fin.ext (by dsimp; omega)
      rw [hcomp, dHost_eq_bind, dHardBits_eq, dHard_eq_bind, PMF.map_bind, PMF.map_bind]
      have hQ_reidx : (quarterProductDist V).map (fun x (i : Fin n) ↦ x (eV.symm i)) =
          quarterProductDist (Fin n) := by
        rw [quarterProductDist_eq_pi, quarterProductDist_eq_pi]
        exact pi_map_comp_injective _ eV.symm.injective
      rw [← hQ_reidx, PMF.bind_map]
      refine congrArg (PMF.bind (quarterProductDist V)) (funext fun x ↦ ?_)
      have hwt_eq : hammingWeight (fun i : Fin n ↦ x (eV.symm i)) = hammingWeight x :=
        hammingWeight_comp_equiv eV.symm x
      have hinner_z (z : V → Bool) :
          ((if Odd (hammingWeight x) then uniformOfFintype (V → Bool)
            else uniformParityPMF V (decide ((innerWeight z x + hammingWeight x / 2) % 2 = 1))).map
            fun y ↦ (x, y, edgeXor T z)).map
            (fun xyw ↦ (pairEquiv n (n + K)).symm
              (fun i ↦ xyw.1 (eV.symm i),
                fun j ↦ xyw.2.1 (eV.symm ⟨j.1, by have := j.2; omega⟩))) =
          ((if Odd (hammingWeight (fun i : Fin n ↦ x (eV.symm i))) then
              uniformOfFintype (Fin (n + K) → Bool)
            else uniformParityPMF (Fin (n + K))
              (decide ((hammingWeight (fun i : Fin n ↦ x (eV.symm i)) / 2) % 2 = 1))).map
            fun y ↦ (pairEquiv n (n + K)).symm (fun i : Fin n ↦ x (eV.symm i), y)) := by
        rw [PMF.map_comp, hwt_eq]
        let eVK : V ≃ Fin (n + K) := eV.trans (finCongr (by omega))
        have heq_fn : ((fun xyw : (V → Bool) × (V → Bool) × (T.edgeSet → Bool) ↦
            (pairEquiv n (n + K)).symm
              (fun i ↦ xyw.1 (eV.symm i),
                fun j ↦ xyw.2.1 (eV.symm ⟨j.1, by have := j.2; omega⟩))) ∘
            fun y ↦ (x, y, edgeXor T z)) =
            (fun y' : Fin (n + K) → Bool ↦
              (pairEquiv n (n + K)).symm (fun i ↦ x (eV.symm i), y')) ∘
            (fun y (j : Fin (n + K)) ↦ y (eVK.symm j)) := by
          funext y o; cases o with | inl i => rfl | inr j => simp [eVK]; rfl
        rw [heq_fn, ← PMF.map_comp]
        congr 1
        by_cases hodd : Odd (hammingWeight x)
        · simp only [hodd, ↓reduceIte]
          exact uniformOfFintype_map_comp_equiv eVK
        · simp only [hodd, ↓reduceIte]
          have hwt0 : hammingWeight x = 0 := by
            have hle : hammingWeight x ≤ n := hammingWeight_le_card x
            obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hodd
            omega
          have hinner0 : innerWeight z x = 0 := by
            have hle : innerWeight z x ≤ hammingWeight x := by
              rw [innerWeight_eq_sum, hammingWeight_eq_sum]
              refine Finset.sum_le_sum fun v _ ↦ by cases z v <;> cases x v <;> decide
            omega
          rw [hinner0, zero_add]
          let eF : (V → Bool) ≃ (Fin (n + K) → Bool) := Equiv.arrowCongr eVK (Equiv.refl Bool)
          change (uniformParityPMF V _).map eF = _
          ext y'
          rw [map_equiv_apply, uniformParityPMF_apply, uniformParityPMF_apply, Fintype.card_fin]
          have hpar : parityBool (eF.symm y') = parityBool y' := parityBool_comp_equiv eVK y'
          have hcard : Fintype.card V = n + K := by omega
          rw [hpar, hcard]
      rw [PMF.map_bind]
      simp_rw [hinner_z, PMF.bind_const]
      (conv_rhs => dsimp only [Function.comp_apply]; rw [PMF.map_comp]); rfl
  · -- Main case: `1 ≤ K`.
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : Nonempty (Fin K) := ⟨⟨0, hK_pos⟩⟩
    have : Nonempty (Fin (n + K)) := ⟨⟨0, hm⟩⟩
    -- For each `v : V`, pick the unique path `p_v : T.Walk vStar v` of length `T.dist vStar v`.
    have hpath_ex (v : V) : ∃ p : T.Walk vStar v, p.length = T.dist vStar v :=
      hT.connected.exists_walk_length_eq_dist vStar v
    let pathOf (v : V) : T.Walk vStar v := (hpath_ex v).choose
    have hpath_len (v : V) : (pathOf v).length = T.dist vStar v := (hpath_ex v).choose_spec
    have hcard_sig : Fintype.card (Σ v : V, Fin (T.dist vStar v)) = K := by
      simp [K]
    let eK : (Σ v : V, Fin (T.dist vStar v)) ≃ Fin K := Fintype.equivFinOfCardEq hcard_sig
    let edgeOf (idx : Fin K) : T.edgeSet :=
      let vj := eK.symm idx
      let d := (pathOf vj.1).darts[vj.2.1]'(by
        rw [SimpleGraph.Walk.length_darts, hpath_len]; exact vj.2.2)
      ⟨s(d.fst, d.snd), d.adj⟩
    let vertOf (idx : Fin K) : V := (eK.symm idx).1
    let Aux := Bool ⊕ Fin (n - 1) ⊕ Fin (K - 1)
    let eAux : Aux ≃ Fin (Fintype.card Aux) := Fintype.equivFin Aux
    let redAux (s : Fin (3 * n - 1) → Bool) (a : Aux → Bool) : (Fin n ⊕ Fin (n + K)) → Bool :=
      let b := a (.inl false)
      let y' := parityChain n hn b (fun j ↦ a (.inr (.inl j)))
      let zTilde := parityChain K hK_pos b (fun j ↦ a (.inr (.inr j)))
      fun o ↦ match o with
        | .inl i => s ⟨i.1, by omega⟩
        | .inr j =>
          if hj : j.1 < n then
            s ⟨n + j.1, by omega⟩ ^^ y' ⟨j.1, hj⟩
          else
            let idx : Fin K := ⟨j.1 - n, by have := j.2; omega⟩
            let vIdx := eV (vertOf idx)
            let eIdx := eE (edgeOf idx)
            zTilde idx ^^ (s ⟨vIdx.1, by omega⟩ && s ⟨2 * n + eIdx.1, by have := eIdx.2; omega⟩)
    let red (u : (Fin (3 * n - 1) ⊕ Fin (Fintype.card Aux)) → Bool) :
        (Fin n ⊕ Fin (n + K)) → Bool :=
      redAux (u ∘ Sum.inl) (fun q ↦ u (.inr (eAux q)))
    have hred_local : IsLocal 5 red := by
      rw [isLocal_iff]
      rintro (i | j)
      · exact ⟨{.inl ⟨i.1, by omega⟩}, by simp,
          dependsOnCoord_iff.mpr fun u₁ u₂ h ↦ h _ (by simp)⟩
      · by_cases hj : j.1 < n
        · let S_a : Finset (Fin (3 * n - 1) ⊕ Fin (Fintype.card Aux)) :=
            (if h1 : 0 < j.1 then {.inr (eAux (.inr (.inl ⟨j.1 - 1, by omega⟩)))} else ∅) ∪
            (if h2 : j.1 < n - 1 then {.inr (eAux (.inr (.inl ⟨j.1, h2⟩)))}
             else {.inr (eAux (.inl false))})
          have hSa : S_a.card ≤ 2 := by
            refine (Finset.card_union_le _ _).trans (show _ + _ ≤ 1 + 1 from Nat.add_le_add ?_ ?_)
              <;> (split_ifs <;> simp)
          refine ⟨insert (.inl ⟨n + j.1, by omega⟩) S_a,
            (Finset.card_insert_le _ _).trans (by omega),
            dependsOnCoord_iff.mpr fun u₁ u₂ h ↦ ?_⟩
          have hy : u₁ (.inl ⟨n + j.1, by omega⟩) = u₂ (.inl ⟨n + j.1, by omega⟩) :=
            h _ (Finset.mem_insert_self _ _)
          have hy' : parityChain n hn (u₁ (.inr (eAux (.inl false))))
                (fun k ↦ u₁ (.inr (eAux (.inr (.inl k))))) ⟨j.1, hj⟩ =
              parityChain n hn (u₂ (.inr (eAux (.inl false))))
                (fun k ↦ u₂ (.inr (eAux (.inr (.inl k))))) ⟨j.1, hj⟩ := by
            rw [parityChain_apply, parityChain_apply]
            congr 1
            · split_ifs with h1
              · exact h _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simp [h1])))
              · rfl
            · split_ifs with h2
              · exact h _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [h2])))
              · exact h _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [h2])))
          simp only [red, redAux, Function.comp_apply, hj, ↓reduceDIte, hy, hy']
        · let idx : Fin K := ⟨j.1 - n, by have := j.2; omega⟩
          let vIdx := eV (vertOf idx)
          let eIdx := eE (edgeOf idx)
          let S_z : Finset (Fin (3 * n - 1) ⊕ Fin (Fintype.card Aux)) :=
            (if h1 : 0 < idx.1 then {.inr (eAux (.inr (.inr ⟨idx.1 - 1, by have := idx.2; omega⟩)))}
             else ∅) ∪
            (if h2 : idx.1 < K - 1 then {.inr (eAux (.inr (.inr ⟨idx.1, h2⟩)))}
             else {.inr (eAux (.inl false))})
          have hSz : S_z.card ≤ 2 := by
            refine (Finset.card_union_le _ _).trans (show _ + _ ≤ 1 + 1 from Nat.add_le_add ?_ ?_)
              <;> (split_ifs <;> simp)
          refine ⟨insert (.inl ⟨vIdx.1, by omega⟩)
              (insert (.inl ⟨2 * n + eIdx.1, by have := eIdx.2; omega⟩) S_z), ?_,
              dependsOnCoord_iff.mpr fun u₁ u₂ h ↦ ?_⟩
          · exact (Finset.card_insert_le _ _).trans (by
              have := Finset.card_insert_le (.inl ⟨2 * n + eIdx.1, by have := eIdx.2; omega⟩) S_z
              omega)
          · have hv : u₁ (.inl ⟨vIdx.1, by omega⟩) = u₂ (.inl ⟨vIdx.1, by omega⟩) :=
              h _ (Finset.mem_insert_self _ _)
            have he : u₁ (.inl ⟨2 * n + eIdx.1, by have := eIdx.2; omega⟩) =
                u₂ (.inl ⟨2 * n + eIdx.1, by have := eIdx.2; omega⟩) :=
              h _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            have hz : parityChain K hK_pos (u₁ (.inr (eAux (.inl false))))
                  (fun k ↦ u₁ (.inr (eAux (.inr (.inr k))))) idx =
                parityChain K hK_pos (u₂ (.inr (eAux (.inl false))))
                  (fun k ↦ u₂ (.inr (eAux (.inr (.inr k))))) idx := by
              rw [parityChain_apply, parityChain_apply]
              congr 1
              · split_ifs with h1
                · exact h _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_union_left _ (by simp [h1]))))
                · rfl
              · split_ifs with h2
                · exact h _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_union_right _ (by simp [h2]))))
                · exact h _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_union_right _ (by simp [h2]))))
            simp only [red, redAux, Function.comp_apply, hj, ↓reduceDIte]
            exact congrArg₂ (· ^^ ·) hz (congrArg₂ (· && ·) hv he)
    have hcomp_local : ∀ {d kIn : ℕ} (f : (Fin kIn → Bool) → Fin (3 * n - 1) → Bool),
        IsLocal d f →
        IsLocal (2 * d + 2) (fun u : (Fin kIn ⊕ Fin (Fintype.card Aux)) → Bool ↦
          red (Sum.elim (f (u ∘ Sum.inl)) (u ∘ Sum.inr))) := by
      intro d kIn f hf
      rw [isLocal_iff] at hf ⊢
      rintro (i | j)
      · obtain ⟨S, hS, hdep⟩ := hf ⟨i.1, by omega⟩
        refine ⟨S.image Sum.inl, (Finset.card_image_le).trans (by omega),
          dependsOnCoord_iff.mpr fun u₁ u₂ h ↦ ?_⟩
        exact dependsOnCoord_iff.mp hdep (u₁ ∘ Sum.inl) (u₂ ∘ Sum.inl)
          fun k hk ↦ h (.inl k) (Finset.mem_image_of_mem _ hk)
      · by_cases hj : j.1 < n
        · obtain ⟨Sf, hSf, hdepf⟩ := hf ⟨n + j.1, by omega⟩
          let S_a : Finset (Fin kIn ⊕ Fin (Fintype.card Aux)) :=
            (if h1 : 0 < j.1 then {.inr (eAux (.inr (.inl ⟨j.1 - 1, by omega⟩)))} else ∅) ∪
            (if h2 : j.1 < n - 1 then {.inr (eAux (.inr (.inl ⟨j.1, h2⟩)))}
             else {.inr (eAux (.inl false))})
          have hSa : S_a.card ≤ 2 := by
            refine (Finset.card_union_le _ _).trans (show _ + _ ≤ 1 + 1 from Nat.add_le_add ?_ ?_)
              <;> (split_ifs <;> simp)
          refine ⟨Sf.image Sum.inl ∪ S_a, ?_, dependsOnCoord_iff.mpr fun u₁ u₂ h ↦ ?_⟩
          · calc (Sf.image Sum.inl ∪ S_a).card
                ≤ (Sf.image Sum.inl).card + S_a.card := Finset.card_union_le _ _
              _ ≤ Sf.card + S_a.card := Nat.add_le_add_right Finset.card_image_le _
              _ ≤ 2 * d + 2 := by omega
          · have hy : f (u₁ ∘ Sum.inl) ⟨n + j.1, by omega⟩ = f (u₂ ∘ Sum.inl) ⟨n + j.1, by omega⟩ :=
              dependsOnCoord_iff.mp hdepf _ _ fun k hk ↦
                h (.inl k) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk))
            have hy' : parityChain n hn (u₁ (.inr (eAux (.inl false))))
                  (fun k ↦ u₁ (.inr (eAux (.inr (.inl k))))) ⟨j.1, hj⟩ =
                parityChain n hn (u₂ (.inr (eAux (.inl false))))
                  (fun k ↦ u₂ (.inr (eAux (.inr (.inl k))))) ⟨j.1, hj⟩ := by
              rw [parityChain_apply, parityChain_apply]
              congr 1
              · split_ifs with h1
                · exact h _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [h1])))
                · rfl
              · split_ifs with h2
                · exact h _ (Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [h2])))
                · exact h _ (Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [h2])))
            simp only [red, redAux, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, hj,
              ↓reduceDIte, hy, hy']
        · let idx : Fin K := ⟨j.1 - n, by have := j.2; omega⟩
          let vIdx := eV (vertOf idx)
          let eIdx := eE (edgeOf idx)
          obtain ⟨Sv, hSv, hdepv⟩ := hf ⟨vIdx.1, by omega⟩
          obtain ⟨Se, hSe, hdepe⟩ := hf ⟨2 * n + eIdx.1, by have := eIdx.2; omega⟩
          let S_z : Finset (Fin kIn ⊕ Fin (Fintype.card Aux)) :=
            (if h1 : 0 < idx.1 then {.inr (eAux (.inr (.inr ⟨idx.1 - 1, by have := idx.2; omega⟩)))}
             else ∅) ∪
            (if h2 : idx.1 < K - 1 then {.inr (eAux (.inr (.inr ⟨idx.1, h2⟩)))}
             else {.inr (eAux (.inl false))})
          have hSz : S_z.card ≤ 2 := by
            refine (Finset.card_union_le _ _).trans (show _ + _ ≤ 1 + 1 from Nat.add_le_add ?_ ?_)
              <;> (split_ifs <;> simp)
          refine ⟨(Sv ∪ Se).image Sum.inl ∪ S_z, ?_, dependsOnCoord_iff.mpr fun u₁ u₂ h ↦ ?_⟩
          · calc ((Sv ∪ Se).image Sum.inl ∪ S_z).card
                ≤ ((Sv ∪ Se).image Sum.inl).card + S_z.card := Finset.card_union_le _ _
              _ ≤ (Sv ∪ Se).card + S_z.card := Nat.add_le_add_right Finset.card_image_le _
              _ ≤ (Sv.card + Se.card) + S_z.card :=
                Nat.add_le_add_right (Finset.card_union_le _ _) _
              _ ≤ 2 * d + 2 := by omega
          · have hv : f (u₁ ∘ Sum.inl) ⟨vIdx.1, by omega⟩ = f (u₂ ∘ Sum.inl) ⟨vIdx.1, by omega⟩ :=
              dependsOnCoord_iff.mp hdepv _ _ fun k hk ↦ h (.inl k) (Finset.mem_union_left _
                (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hk)))
            have he : f (u₁ ∘ Sum.inl) ⟨2 * n + eIdx.1, by have := eIdx.2; omega⟩ =
                f (u₂ ∘ Sum.inl) ⟨2 * n + eIdx.1, by have := eIdx.2; omega⟩ :=
              dependsOnCoord_iff.mp hdepe _ _ fun k hk ↦ h (.inl k) (Finset.mem_union_left _
                (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hk)))
            have hz : parityChain K hK_pos (u₁ (.inr (eAux (.inl false))))
                  (fun k ↦ u₁ (.inr (eAux (.inr (.inr k))))) idx =
                parityChain K hK_pos (u₂ (.inr (eAux (.inl false))))
                  (fun k ↦ u₂ (.inr (eAux (.inr (.inr k))))) idx := by
              rw [parityChain_apply, parityChain_apply]
              congr 1
              · split_ifs with h1
                · exact h _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [h1])))
                · rfl
              · split_ifs with h2
                · exact h _ (Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [h2])))
                · exact h _ (Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [h2])))
            simp only [red, redAux, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, hj,
              ↓reduceDIte]
            exact congrArg₂ (· ^^ ·) hz (congrArg₂ (· && ·) hv he)
    -- Verify the output distribution equals `dHardBits n (n + K) hm`.
    refine ⟨Fintype.card Aux, red, hred_local, hcomp_local, ?_⟩
    -- Key path-XOR parity identity for even `|x|`:
    have hpath_par (x z : V → Bool) (hev : Even (hammingWeight x)) :
        parityBool (fun idx : Fin K ↦ x (vertOf idx) && edgeXor T z (edgeOf idx)) =
          decide (innerWeight z x % 2 = 1) := by
      have hwt_split :
          hammingWeight (fun idx : Fin K ↦ x (vertOf idx) && edgeXor T z (edgeOf idx)) =
          ∑ v : V, hammingWeight (fun j : Fin (T.dist vStar v) ↦
            x v && edgeXor T z (edgeOf (eK ⟨v, j⟩))) := by
        rw [hammingWeight_eq_sum]
        rw [← Fintype.sum_equiv eK
          (fun q : (Σ v : V, Fin (T.dist vStar v)) ↦
            if (x q.1 && edgeXor T z (edgeOf (eK q))) then (1 : ℕ) else 0)
          _ (fun q ↦ by simp only [vertOf, Equiv.symm_apply_apply])]
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun v _ ↦ (hammingWeight_eq_sum _).symm
      have hpar_v (v : V) :
          parityBool (fun j : Fin (T.dist vStar v) ↦ x v && edgeXor T z (edgeOf (eK ⟨v, j⟩))) =
            (x v && (z vStar ^^ z v)) := by
        cases hxv : x v
        · simp only [Bool.false_and]
          rw [parityBool_eq_false_iff, hammingWeight_eq_sum]; simp
        · simp only [Bool.true_and]
          let l := (pathOf v).darts.map fun d ↦ edgeXor T z ⟨s(d.fst, d.snd), d.adj⟩
          have hlen : l.length = T.dist vStar v := by
            simp [l, SimpleGraph.Walk.length_darts, hpath_len]
          have heq_f : (fun j : Fin (T.dist vStar v) ↦ edgeXor T z (edgeOf (eK ⟨v, j⟩))) =
              (fun j : Fin l.length ↦ l[j.1]'j.2) ∘ finCongr hlen.symm := by
            funext j
            dsimp only [Function.comp_apply, l, edgeOf, finCongr]
            simp only [List.getElem_map, Equiv.coe_fn_mk, Fin.val_cast]
            generalize hq : eK.symm (eK ⟨v, j⟩) = q
            have hqv : q = ⟨v, j⟩ := hq ▸ eK.symm_apply_apply ⟨v, j⟩
            subst hqv; rfl
          rw [heq_f, parityBool_comp_equiv, parityBool_list]
          exact walk_edgeXor_fold T z (pathOf v)
      have hmod2 : ∀ (s : Finset V) (g : V → ℕ),
          (∑ v ∈ s, g v) % 2 = (∑ v ∈ s, if decide (g v % 2 = 1) then 1 else 0) % 2 := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          by_cases h1 : g a % 2 = 1
          · simp only [h1, decide_true, ↓reduceIte]; omega
          · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      rw [parityBool_eq_decide, hwt_split, hmod2, ← hammingWeight_eq_sum, ← parityBool_eq_decide]
      have hstep : (fun v : V ↦ decide (hammingWeight (fun j : Fin (T.dist vStar v) ↦
            x v && edgeXor T z (edgeOf (eK ⟨v, j⟩))) % 2 = 1)) =
          fun v ↦ (x v && z vStar) ^^ (z v && x v) := by
        funext v
        rw [← parityBool_eq_decide, hpar_v v]
        cases x v <;> cases z vStar <;> cases z v <;> decide
      rw [hstep, parityBool_xor]
      have hleft : parityBool (fun v : V ↦ x v && z vStar) = false := by
        cases hz : z vStar
        · simp only [Bool.and_false]
          rw [parityBool_eq_false_iff, hammingWeight_eq_sum]; simp
        · simp only [Bool.and_true]
          exact (parityBool_eq_false_iff x).mpr (Nat.even_iff.mp hev)
      have hright : parityBool (fun v : V ↦ z v && x v) = decide (innerWeight z x % 2 = 1) := by
        rw [parityBool_eq_decide, innerWeight_eq_sum, hammingWeight_eq_sum]
      rw [hleft, hright, Bool.false_xor]
    -- Now push `(dHost T, 𝒰_{1/2}^Aux)` through `red`.
    have haux_law : (uniformOfFintype (Fin (Fintype.card Aux) → Bool)).map
        (fun a q ↦ a (eAux q)) = uniformOfFintype (Aux → Bool) := by
      have := uniformOfFintype_map_comp_equiv eAux.symm
      simpa [Equiv.symm_symm] using this
    have hstep_s (s : Fin (3 * n - 1) → Bool) :
        (uniformOfFintype (Fin (Fintype.card Aux) → Bool)).map (fun a ↦ red (Sum.elim s a)) =
          (uniformOfFintype (Aux → Bool)).map (fun a ↦ redAux s a) := by
      rw [← haux_law, PMF.map_comp]; rfl
    simp_rw [hstep_s]
    rw [PMF.bind_map, dHost_eq_bind, PMF.bind_bind]
    have hstep_xyw (x y : V → Bool) (w : T.edgeSet → Bool) :
        let s := (hostOutputEquiv T hT).symm (x, y, w)
        let xFin : Fin n → Bool := fun i ↦ x (eV.symm i)
        let yFin : Fin n → Bool := fun i ↦ y (eV.symm i)
        let uFin : Fin K → Bool := fun idx ↦ x (vertOf idx) && w (edgeOf idx)
        let concat (y₁ : Fin n → Bool) (y₂ : Fin K → Bool) : Fin (n + K) → Bool :=
          fun j ↦ if h : j.1 < n then y₁ ⟨j.1, h⟩ else y₂ ⟨j.1 - n, by have := j.2; omega⟩
        (uniformOfFintype (Aux → Bool)).map (fun a ↦ redAux s a) =
          (uniformOfFintype Bool).bind fun b ↦
            (uniformParityPMF (Fin n) b).bind fun y' ↦
              (uniformParityPMF (Fin K) (b ^^ parityBool uFin)).map fun yTilde ↦
                (pairEquiv n (n + K)).symm (xFin, concat (fun i ↦ yFin i ^^ y' i) yTilde) := by
      intro s xFin yFin uFin concat
      have hs_inl (i : Fin n) : s ⟨i.1, by omega⟩ = xFin i := by
        dsimp only [s]; rw [hostOutputEquiv_symm_apply, dite_eq_left i.2]
      have hs_mid (i : Fin n) : s ⟨n + i.1, by omega⟩ = yFin i := by
        dsimp only [s]; rw [hostOutputEquiv_symm_apply]
        have hnot : ¬(n + i.1 < n) := by omega
        have hlt2 : n + i.1 < 2 * n := by have := i.2; omega
        rw [dite_eq_right hnot, dite_eq_left hlt2]
        congr 2; exact Fin.ext (by dsimp; omega)
      have hs_edge (e : T.edgeSet) :
          s ⟨2 * n + (eE e).1, by have := (eE e).2; omega⟩ = w e := by
        dsimp only [s]; rw [hostOutputEquiv_symm_apply]
        have h1 : ¬(2 * n + (eE e).1 < n) := by omega
        have h2 : ¬(2 * n + (eE e).1 < 2 * n) := by omega
        rw [dite_eq_right h1, dite_eq_right h2]
        have hfin : (⟨2 * n + (eE e).1 - 2 * n, by have := (eE e).2; omega⟩ : Fin (n - 1)) = eE e :=
          Fin.ext (by dsimp; omega)
        rw [hfin, eE.symm_apply_apply]
      rw [uniform_sum_split, PMF.map_bind]
      have hbfun : (uniformOfFintype (Bool → Bool)).map (fun f ↦ f false) =
          uniformOfFintype Bool := by
        ext b
        rw [PMF.map_apply, tsum_fintype, uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
        trans ∑ f ∈ Finset.univ.filter (fun f : Bool → Bool ↦ f false = b), ((4 : ℕ) : ℝ≥0∞)⁻¹
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          by_cases h : f false = b
          · rw [ite_eq_left h.symm, ite_eq_left h, uniformOfFintype_apply]; simp [Fintype.card_bool]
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
      have hstep_b (bfun : Bool → Bool) :
          ((uniformOfFintype ((Fin (n - 1) ⊕ Fin (K - 1)) → Bool)).map fun r ↦ Sum.elim bfun r).map
            (fun a ↦ redAux s a) =
          (uniformParityPMF (Fin n) (bfun false)).bind fun y' ↦
            (uniformParityPMF (Fin K) (bfun false ^^ parityBool uFin)).map fun yTilde ↦
              (pairEquiv n (n + K)).symm (xFin, concat (fun i ↦ yFin i ^^ y' i) yTilde) := by
        rw [PMF.map_comp, uniform_sum_split, PMF.map_bind,
          ← map_uniform_parityChain n hn (bfun false), PMF.bind_map]
        refine congrArg (PMF.bind (uniformOfFintype (Fin (n - 1) → Bool))) (funext fun r1 ↦ ?_)
        dsimp only [Function.comp_apply]
        rw [PMF.map_comp, ← uniformParityPMF_map_xor (bfun false) uFin,
          ← map_uniform_parityChain K hK_pos (bfun false), PMF.map_comp, PMF.map_comp]
        congr 1; funext r2; funext o
        cases o with
        | inl i =>
          simp only [Function.comp_apply, redAux, pairEquiv_symm_inl, hs_inl]
        | inr j =>
          simp only [Function.comp_apply, redAux, pairEquiv_symm_inr, concat]
          split_ifs with hj
          · rw [hs_mid ⟨j.1, hj⟩]; rfl
          · let idx : Fin K := ⟨j.1 - n, by have := j.2; omega⟩
            have h1 := hs_inl (eV (vertOf idx))
            have h2 := hs_edge (edgeOf idx)
            simp only [xFin, eV.symm_apply_apply] at h1
            change (parityChain K hK_pos (bfun false) r2 idx ^^
                (s ⟨(eV (vertOf idx)).1, by omega⟩ &&
                 s ⟨2 * n + (eE (edgeOf idx)).1, by have := (eE (edgeOf idx)).2; omega⟩)) =
              (parityChain K hK_pos (bfun false) r2 idx ^^ uFin idx)
            rw [h1, h2]
      simp_rw [hstep_b]
      rw [← hbfun, PMF.bind_map]
      rfl
    have hQ_reidx : (quarterProductDist V).map (fun x (i : Fin n) ↦ x (eV.symm i)) =
        quarterProductDist (Fin n) := by
      rw [quarterProductDist_eq_pi, quarterProductDist_eq_pi]
      exact pi_map_comp_injective _ eV.symm.injective
    rw [dHardBits_eq, dHard_eq_bind, PMF.map_bind, ← hQ_reidx, PMF.bind_map]
    refine congrArg (PMF.bind (quarterProductDist V)) (funext fun x ↦ ?_)
    have hwt_eq : hammingWeight (fun i : Fin n ↦ x (eV.symm i)) = hammingWeight x :=
      hammingWeight_comp_equiv eV.symm x
    let xFin : Fin n → Bool := fun i ↦ x (eV.symm i)
    let concat (y₁ : Fin n → Bool) (y₂ : Fin K → Bool) : Fin (n + K) → Bool :=
      fun j ↦ if h : j.1 < n then y₁ ⟨j.1, h⟩ else y₂ ⟨j.1 - n, by have := j.2; omega⟩
    rw [PMF.bind_bind]
    trans (uniformOfFintype (V → Bool)).bind fun _ ↦
        ((if Odd (hammingWeight xFin) then uniformOfFintype (Fin (n + K) → Bool)
          else uniformParityPMF (Fin (n + K)) (decide ((hammingWeight xFin / 2) % 2 = 1))).map
          fun y ↦ (pairEquiv n (n + K)).symm (xFin, y))
    · refine congrArg (PMF.bind (uniformOfFintype (V → Bool))) (funext fun z ↦ ?_)
      rw [PMF.bind_map]
      simp only [Function.comp_def]
      simp_rw [hstep_xyw]
      let uFin : Fin K → Bool := fun idx ↦ x (vertOf idx) && edgeXor T z (edgeOf idx)
      change ((if Odd (hammingWeight x) then uniformOfFintype (V → Bool)
          else uniformParityPMF V (decide ((innerWeight z x + hammingWeight x / 2) % 2 = 1))).bind
        fun y ↦ (uniformOfFintype Bool).bind fun b ↦
          (uniformParityPMF (Fin n) b).bind fun y' ↦
            (uniformParityPMF (Fin K) (b ^^ parityBool uFin)).map fun yTilde ↦
              (pairEquiv n (n + K)).symm
                (xFin, concat (fun i ↦ y (eV.symm i) ^^ y' i) yTilde)) = _
      rw [pmf_bind_comm]
      by_cases hodd : Odd (hammingWeight x)
      · have hodd' : Odd (hammingWeight xFin) := hwt_eq.symm ▸ hodd
        simp only [hodd, hodd', ↓reduceIte]
        have hinner_b (b : Bool) :
            (uniformOfFintype (V → Bool)).bind (fun y ↦
              (uniformParityPMF (Fin n) b).bind fun y' ↦
                (uniformParityPMF (Fin K) (b ^^ parityBool uFin)).map fun yTilde ↦
                  (pairEquiv n (n + K)).symm
                    (xFin, concat (fun i ↦ y (eV.symm i) ^^ y' i) yTilde)) =
            (uniformOfFintype (Fin n → Bool)).bind fun y₁ ↦
              (uniformParityPMF (Fin K) (b ^^ parityBool uFin)).map fun yTilde ↦
                (pairEquiv n (n + K)).symm (xFin, concat y₁ yTilde) := by
          rw [pmf_bind_comm]
          have hstep_y' (y' : Fin n → Bool) :
              (uniformOfFintype (V → Bool)).bind (fun y ↦
                (uniformParityPMF (Fin K) (b ^^ parityBool uFin)).map fun yTilde ↦
                  (pairEquiv n (n + K)).symm
                    (xFin, concat (fun i ↦ y (eV.symm i) ^^ y' i) yTilde)) =
              (uniformOfFintype (Fin n → Bool)).bind fun y₁ ↦
                (uniformParityPMF (Fin K) (b ^^ parityBool uFin)).map fun yTilde ↦
                  (pairEquiv n (n + K)).symm (xFin, concat y₁ yTilde) := by
            have h1 :
                (uniformOfFintype (V → Bool)).map (fun y (i : Fin n) ↦ y (eV.symm i) ^^ y' i) =
                uniformOfFintype (Fin n → Bool) := by
              have hc : (fun (y : V → Bool) (i : Fin n) ↦ y (eV.symm i) ^^ y' i) =
                  (fun (y₁ : Fin n → Bool) (i : Fin n) ↦ y₁ i ^^ y' i) ∘
                    (fun (y : V → Bool) (i : Fin n) ↦ y (eV.symm i)) := rfl
              rw [hc, ← PMF.map_comp, uniformOfFintype_map_comp_equiv eV, uniformOfFintype_map_xor]
            rw [← h1, PMF.bind_map]; rfl
          simp_rw [hstep_y', PMF.bind_const]
        simp_rw [hinner_b]
        rw [pmf_bind_comm]
        have hstep_y1 (y₁ : Fin n → Bool) :
            (uniformOfFintype Bool).bind (fun b ↦
              (uniformParityPMF (Fin K) (b ^^ parityBool uFin)).map fun yTilde ↦
                (pairEquiv n (n + K)).symm (xFin, concat y₁ yTilde)) =
            (uniformOfFintype (Fin K → Bool)).map fun yTilde ↦
              (pairEquiv n (n + K)).symm (xFin, concat y₁ yTilde) := by
          have hxor : ∀ b : Bool, (b ^^ parityBool uFin) = (parityBool uFin ^^ b) :=
            fun b ↦ Bool.xor_comm _ _
          simp_rw [hxor]
          rw [← PMF.map_bind, bind_bool_uniformParityPMF]
        simp_rw [hstep_y1]
        rw [← concat_uniformOfFintype, PMF.map_bind]
        refine congrArg (PMF.bind (uniformOfFintype (Fin n → Bool))) (funext fun y₁ ↦ ?_)
        rw [PMF.map_comp]; rfl
      · have hnotodd' : ¬Odd (hammingWeight xFin) := hwt_eq.symm ▸ hodd
        have hev : Even (hammingWeight x) := Nat.not_odd_iff_even.mp hodd
        simp only [hodd, hnotodd', ↓reduceIte]
        have hu_par : parityBool uFin = decide (innerWeight z x % 2 = 1) := hpath_par x z hev
        let pZX : Bool := decide (innerWeight z x % 2 = 1)
        let pHalf : Bool := decide ((hammingWeight x / 2) % 2 = 1)
        have hpar_sum :
            decide ((innerWeight z x + hammingWeight x / 2) % 2 = 1) = (pZX ^^ pHalf) := by
          dsimp only [pZX, pHalf]
          by_cases h1 : innerWeight z x % 2 = 1 <;> by_cases h2 : (hammingWeight x / 2) % 2 = 1
          · simp only [h1, h2, decide_true, Bool.xor_self]; exact decide_eq_false (by omega)
          · simp only [h1, h2, decide_true, decide_false, Bool.true_xor]
            exact decide_eq_true (by omega)
          · simp only [h1, h2, decide_true, decide_false, Bool.false_xor]
            exact decide_eq_true (by omega)
          · simp only [h1, h2, decide_false, Bool.xor_self]; exact decide_eq_false (by omega)
        have hreidx_par :
            (uniformParityPMF V (pZX ^^ pHalf)).map (fun y (i : Fin n) ↦ y (eV.symm i)) =
              uniformParityPMF (Fin n) (pZX ^^ pHalf) := by
          let eF : (V → Bool) ≃ (Fin n → Bool) := Equiv.arrowCongr eV (Equiv.refl Bool)
          change (uniformParityPMF V _).map eF = _
          ext y₁
          rw [map_equiv_apply, uniformParityPMF_apply, uniformParityPMF_apply, Fintype.card_fin]
          have hpar : parityBool (eF.symm y₁) = parityBool y₁ := parityBool_comp_equiv eV y₁
          rw [hpar]
        have hinner_b (b : Bool) :
            (uniformParityPMF V (decide ((innerWeight z x + hammingWeight x / 2) % 2 = 1))).bind
              (fun y ↦
                (uniformParityPMF (Fin n) b).bind fun y' ↦
                  (uniformParityPMF (Fin K) (b ^^ parityBool uFin)).map fun yTilde ↦
                    (pairEquiv n (n + K)).symm
                      (xFin, concat (fun i ↦ y (eV.symm i) ^^ y' i) yTilde)) =
            (uniformParityPMF (Fin n) ((pZX ^^ pHalf) ^^ b)).bind fun y₁ ↦
              (uniformParityPMF (Fin K) (pZX ^^ b)).map fun yTilde ↦
                (pairEquiv n (n + K)).symm (xFin, concat y₁ yTilde) := by
          rw [hpar_sum, hu_par, Bool.xor_comm b pZX, ← uniformParityPMF_bind_xor (pZX ^^ pHalf) b,
            ← hreidx_par, PMF.bind_bind, PMF.bind_map]
          refine congrArg (PMF.bind (uniformParityPMF V (pZX ^^ pHalf))) (funext fun y ↦ ?_)
          dsimp only [Function.comp_apply]; rw [PMF.bind_map]; rfl
        simp_rw [hinner_b]
        have hpush : (uniformOfFintype Bool).bind (fun b ↦
              (uniformParityPMF (Fin n) ((pZX ^^ pHalf) ^^ b)).bind fun y₁ ↦
                (uniformParityPMF (Fin K) (pZX ^^ b)).map fun yTilde ↦
                  (pairEquiv n (n + K)).symm (xFin, concat y₁ yTilde)) =
            ((uniformOfFintype Bool).bind fun b ↦
              (uniformParityPMF (Fin n) ((pZX ^^ pHalf) ^^ b)).bind fun y₁ ↦
                (uniformParityPMF (Fin K) (pZX ^^ b)).map fun yTilde ↦ concat y₁ yTilde).map
              (fun y ↦ (pairEquiv n (n + K)).symm (xFin, y)) := by
          rw [PMF.map_bind]
          refine congrArg (PMF.bind (uniformOfFintype Bool)) (funext fun b ↦ ?_)
          rw [PMF.map_bind]
          refine congrArg (PMF.bind (uniformParityPMF (Fin n) ((pZX ^^ pHalf) ^^ b)))
            (funext fun y₁ ↦ ?_)
          rw [PMF.map_comp]; rfl
        rw [hpush, bind_bool_concat_uniformParityPMF hn hK_pos (pZX ^^ pHalf) pZX]
        have hcancel : ((pZX ^^ pHalf) ^^ pZX) = pHalf := by cases pZX <;> cases pHalf <;> decide
        rw [hcancel]
        dsimp only [pHalf]
        rw [show hammingWeight xFin = hammingWeight x from hwt_eq]
    · rw [PMF.bind_const]
      (conv_rhs => dsimp only [Function.comp_apply]; rw [PMF.map_comp]); rfl

/-- **Lemma 2.4 (`lem:reduction`)**: for any finite nonempty tree `T = (V, E)` and root `v* ∈ V`
with `K = ∑ v, T.dist v* v`, there exists a `5`-local reduction from `dHost T` with unbiased
auxiliary randomness to `dHardBits |V| (|V| + K)`. -/
theorem lem_reduction {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (T : SimpleGraph V) (hT : T.IsTree) (vStar : V) :
    let n := Fintype.card V
    let K := ∑ v : V, T.dist vStar v
    ∃ (kAux : ℕ) (red : ((Fin (3 * n - 1) ⊕ Fin kAux) → Bool) → (Fin n ⊕ Fin (n + K)) → Bool),
      IsLocal 5 red ∧
      (((dHost T).map (hostOutputEquiv T hT).symm).bind fun s ↦
        (uniformOfFintype (Fin kAux → Bool)).map fun a ↦ red (Sum.elim s a)) =
        dHardBits n (n + K) (by have := Fintype.card_pos (α := V); omega) := by
  obtain ⟨kAux, red, hloc, _, hdist⟩ := lem_reduction_strong T hT vStar
  exact ⟨kAux, red, hloc, hdist⟩

/-- **Corollary 2.6 (`cor:nc_iterated`)**: for any tree `T = (V, E)`, root `v* ∈ V`, and integer
`d ≥ 1`, if `|V| ≥ tow (30 (d + 5))` and `|V| + K ≤ |V|² / tow (30 (d + 5))` (where
`K = ∑ v, T.dist v* v`), then every `d`-local distribution has total variation distance at least
`0.24` from `(dHost T).map (hostOutputEquiv T hT).symm`. -/
theorem cor_nc_iterated {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (T : SimpleGraph V) (hT : T.IsTree) (vStar : V) {d : ℕ} (hd : 1 ≤ d)
    (hV : tow (30 * (d + 5)) ≤ Fintype.card V)
    (hK : (Fintype.card V + ∑ v : V, T.dist vStar v : ℝ) ≤
      (Fintype.card V : ℝ) ^ 2 / (tow (30 * (d + 5)) : ℝ))
    {μ : PMF (Fin (3 * Fintype.card V - 1) → Bool)} (hμ : IsLocalDist d μ) :
    (24 / 100 : ℝ) ≤ dist μ ((dHost T).map (hostOutputEquiv T hT).symm) := by
  classical
  set n : ℕ := Fintype.card V
  set K : ℕ := ∑ v : V, T.dist vStar v
  have hn : 0 < n := Fintype.card_pos
  have hm_pos : 0 < n + K := by omega
  obtain ⟨kIn, f, p, hf, rfl⟩ := isLocalDist_iff.mp hμ
  obtain ⟨kAux, red, _, hcomp_loc, hred_dist⟩ := lem_reduction_strong T hT vStar
  let target : PMF (Fin (3 * n - 1) → Bool) := (dHost T).map (hostOutputEquiv T hT).symm
  let kernel : (Fin (3 * n - 1) → Bool) → PMF ((Fin n ⊕ Fin (n + K)) → Bool) := fun s ↦
    (uniformOfFintype (Fin kAux → Bool)).map fun a ↦ red (Sum.elim s a)
  -- Express `((pi p).map f).bind kernel` as a `(2 * d + 2)`-local distribution.
  let eIn : Fin kIn ⊕ Fin kAux ≃ Fin (kIn + kAux) := finSumFinEquiv
  let pFull : Fin (kIn + kAux) → PMF Bool := fun i ↦
    match eIn.symm i with
    | .inl j => p j
    | .inr _ => uniformOfFintype Bool
  let gRaw : ((Fin kIn ⊕ Fin kAux) → Bool) → (Fin n ⊕ Fin (n + K)) → Bool := fun u ↦
    red (Sum.elim (f (u ∘ Sum.inl)) (u ∘ Sum.inr))
  let g : (Fin (kIn + kAux) → Bool) → (Fin n ⊕ Fin (n + K)) → Bool := fun z ↦ gRaw (z ∘ eIn)
  have hg_local : IsLocal (2 * d + 2) g := isLocal_comp_equiv eIn (hcomp_loc f hf)
  have hpush_eq : ((pi p).map f).bind kernel = (pi pFull).map g := by
    have hsplit : (pi pFull).map (fun z ↦ z ∘ eIn) =
        (pi p).bind fun x ↦ (uniformOfFintype (Fin kAux → Bool)).map fun a ↦ Sum.elim x a := by
      ext u
      let eF : (Fin (kIn + kAux) → Bool) ≃ ((Fin kIn ⊕ Fin kAux) → Bool) :=
        Equiv.arrowCongr eIn.symm (Equiv.refl Bool)
      change ((pi pFull).map eF) u = _
      rw [map_equiv_apply, pi_apply]
      have hprod : ∏ i : Fin (kIn + kAux), pFull i (eF.symm u i) =
          (∏ j : Fin kIn, p j (u (.inl j))) *
            (∏ j : Fin kAux, uniformOfFintype Bool (u (.inr j))) := by
        rw [← Fintype.prod_equiv eIn
          (fun q : Fin kIn ⊕ Fin kAux ↦
            match q with
            | .inl j => p j (u (.inl j))
            | .inr j => uniformOfFintype Bool (u (.inr j)))
          _ (fun q ↦ by
            cases q <;> simp only [pFull, eF, Function.comp_apply, Equiv.arrowCongr_symm,
              Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm,
              Equiv.symm_apply_apply]),
          Fintype.prod_sum_type]
      rw [hprod, ← pi_apply, ← pi_apply, pi_uniformOfFintype]
      rw [PMF.bind_apply, tsum_eq_single (u ∘ Sum.inl)]
      · rw [PMF.map_apply, tsum_eq_single (u ∘ Sum.inr)]
        · have heq : u = Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) := by funext q; cases q <;> rfl
          rw [ite_eq_left heq]; rfl
        · intro a ha; rw [ite_eq_right]; intro h
          apply ha; funext k; exact (congrFun h (.inr k)).symm
      · intro x hx
        have h0 : ((uniformOfFintype (Fin kAux → Bool)).map fun a ↦ Sum.elim x a) u = 0 := by
          rw [PMF.map_apply, tsum_eq_zero_iff]; intro a; rw [ite_eq_right]; intro h
          apply hx; funext j; exact (congrFun h (.inl j)).symm
        rw [h0, mul_zero]
    have hcomp_g : (pi pFull).map g = ((pi pFull).map fun z ↦ z ∘ eIn).map gRaw := by
      rw [PMF.map_comp]; rfl
    rw [hcomp_g, hsplit, PMF.map_bind, PMF.bind_map]
    refine congrArg (PMF.bind (pi p)) (funext fun x ↦ ?_)
    rw [PMF.map_comp]; rfl
  -- Data processing for Markov kernel `bind kernel`:
  have hdp :
      dist (((pi p).map f).bind kernel) (target.bind kernel) ≤ dist ((pi p).map f) target := by
    have h1 : dist (((pi p).map f).bind kernel) (target.bind kernel) =
        dist ((((pi p).map f).bind fun s ↦ (uniformOfFintype (Fin kAux → Bool)).map (s, ·)).map
          (fun sa ↦ red (Sum.elim sa.1 sa.2)))
          ((target.bind fun s ↦ (uniformOfFintype (Fin kAux → Bool)).map (s, ·)).map
            (fun sa ↦ red (Sum.elim sa.1 sa.2))) := by
      congr 1 <;> (rw [PMF.map_bind]; congr 1; funext s; rw [PMF.map_comp]; rfl)
    rw [h1]
    refine (dist_map_le _ _ _).trans ?_
    have hprod_dist :
        dist (((pi p).map f).bind fun s ↦ (uniformOfFintype (Fin kAux → Bool)).map (s, ·))
          (target.bind fun s ↦ (uniformOfFintype (Fin kAux → Bool)).map (s, ·)) =
        dist ((pi p).map f) target := by
      rw [dist_eq, dist_eq, Fintype.sum_prod_type]
      have hterm (s : Fin (3 * n - 1) → Bool) :
          ∑ a : Fin kAux → Bool,
            |((((pi p).map f).bind
                fun s' ↦ (uniformOfFintype (Fin kAux → Bool)).map (s', ·)) (s, a)).toReal -
             ((target.bind
                fun s' ↦ (uniformOfFintype (Fin kAux → Bool)).map (s', ·)) (s, a)).toReal| =
            |(((pi p).map f) s).toReal - (target s).toReal| := by
        simp_rw [bind_map_prodMk_apply, ENNReal.toReal_mul, ← sub_mul, abs_mul,
          abs_of_nonneg ENNReal.toReal_nonneg, ← Finset.mul_sum, sum_toReal, mul_one]
      simp_rw [hterm]
    exact le_of_eq hprod_dist
  -- Apply `thm_nc0_sharp` at `d' = 2 * d + 2`, using `14 * d + 26 ≤ 30 * (d + 5)`.
  have htow : tow (7 * (2 * d + 2) + 12) ≤ tow (30 * (d + 5)) := tow_mono (by omega)
  have hhard := thm_nc0_sharp (d := 2 * d + 2) (n := n) (m := n + K) (by omega) hm_pos
    (htow.trans hV)
    (by
      have hK' : ((n + K : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / (tow (30 * (d + 5)) : ℝ) := by
        rw [Nat.cast_add]; exact hK
      exact hK'.trans (div_le_div_of_nonneg_left (sq_nonneg _)
        (by exact_mod_cast tow_pos (7 * (2 * d + 2) + 12)) (by exact_mod_cast htow)))
    (isLocalDist_iff.mpr ⟨kIn + kAux, g, pFull, hg_local, rfl⟩)
  rw [← hpush_eq, ← hred_dist] at hhard
  exact hhard.trans hdp

end Papers.arxiv_2510_07808
