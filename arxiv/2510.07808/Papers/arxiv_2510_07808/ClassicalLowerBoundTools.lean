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
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2510_07808.Defs
public import Papers.arxiv_2510_07808.GraphElimination
public import Papers.arxiv_2510_07808.ProbabilityTools
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural, Type-1, Potential, and Resampling Tools for the `NC⁰` Lower Bound

This module establishes the first half of Section 5.1 of `arXiv:2510.07808` unconditionally under
standard Lean axioms:

## Main definitions

* `pairEquiv`: equivalence `((Fin n ⊕ Fin m) → Bool) ≃ (Fin n → Bool) × (Fin m → Bool)`.
* `dHardBits`, `dHardStarBits`: flat bitstring versions of `dHard` and `dHardStar` on
  `Fin n ⊕ Fin m`.
* `headTailEquiv`: equivalence `Bool × (Fin (t - 1) → Bool) ≃ (Fin t → Bool)` for `1 ≤ t`.

## Main results

* `pi_map_disjoint_blocks`: pushing a product distribution through functions depending on
  pairwise-disjoint input blocks produces an independent product distribution.
* `lem_nc0_structure_sharp`, `lem_nc0_structure` (`lem:nc0_structure`): fixing a small input set
  `S` yields `r ≥ n / tow (7 d + 9)` (`≥ n / tow (20 d)`) pairwise non-connected `x`-neighborhoods
  of size at most `t ≤ tow (7 d + 9)`.
* `lem_nc0_type1` (`lem:nc0_type-1`): if at least `r / 2` indices are Type-1 under `ρ`, then
  `f_ρ(Π)` is `(1 - 2 exp (-r / 2^{12t}))`-far from `dHardBits n m`.
* `clm_dhard_potential` (`clm:dhard_potential`): `𝔼_{dHard(n, m)}[h] = 1/2 + (1/2)^{n+1}`.
* `lem_nc0_resample` (`lem:nc0_resample`): resampling anti-concentration modulo `2`.
* `clm_nc0_single_decay` (`clm:nc0_single_decay`): `|𝔼[i^A]| ≤ 1 - η / 4` when every residue
  mod `4` has probability at most `1 - η`.
-/

public section

namespace Papers.arxiv_2510_07808

open Cslib.Probability.PMF
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Bitstring Equivalences and Flat `dHard` / `dHardStar` -/

/-- Equivalence splitting a `(Fin n ⊕ Fin m)`-indexed bitstring into `(x, y)`. -/
def pairEquiv (n m : ℕ) :
    ((Fin n ⊕ Fin m) → Bool) ≃ (Fin n → Bool) × (Fin m → Bool) where
  toFun s := (fun i ↦ s (.inl i), fun j ↦ s (.inr j))
  invFun p := Sum.elim p.1 p.2
  left_inv s := funext fun x ↦ by cases x <;> rfl
  right_inv p := by rcases p with ⟨x, y⟩; rfl

@[simp] theorem pairEquiv_apply_fst {n m : ℕ} (s : (Fin n ⊕ Fin m) → Bool) :
    (pairEquiv n m s).1 = fun i ↦ s (.inl i) := by rfl

@[simp] theorem pairEquiv_apply_snd {n m : ℕ} (s : (Fin n ⊕ Fin m) → Bool) :
    (pairEquiv n m s).2 = fun j ↦ s (.inr j) := by rfl

@[simp] theorem pairEquiv_symm_inl {n m : ℕ} (p : (Fin n → Bool) × (Fin m → Bool)) (i : Fin n) :
    (pairEquiv n m).symm p (.inl i) = p.1 i := by rfl

@[simp] theorem pairEquiv_symm_inr {n m : ℕ} (p : (Fin n → Bool) × (Fin m → Bool)) (j : Fin m) :
    (pairEquiv n m).symm p (.inr j) = p.2 j := by rfl

/-- `dHard n m hm` viewed as a distribution over `(Fin n ⊕ Fin m) → Bool`. -/
noncomputable def dHardBits (n m : ℕ) (hm : 0 < m) : PMF ((Fin n ⊕ Fin m) → Bool) :=
  (dHard n m hm).map (pairEquiv n m).symm

theorem dHardBits_eq (n m : ℕ) (hm : 0 < m) :
    dHardBits n m hm = (dHard n m hm).map (pairEquiv n m).symm := by rfl

/-- `dHardStar n m hm` viewed as a distribution over `(Fin n ⊕ Fin m) → Bool`. -/
noncomputable def dHardStarBits (n m : ℕ) (hm : 0 < m) : PMF ((Fin n ⊕ Fin m) → Bool) :=
  (dHardStar n m hm).map (pairEquiv n m).symm

theorem dHardStarBits_eq (n m : ℕ) (hm : 0 < m) :
    dHardStarBits n m hm = (dHardStar n m hm).map (pairEquiv n m).symm := by rfl

theorem dHardBits_map_pairEquiv (n m : ℕ) (hm : 0 < m) :
    (dHardBits n m hm).map (pairEquiv n m) = dHard n m hm := by
  rw [dHardBits, PMF.map_comp,
    show (pairEquiv n m ∘ (pairEquiv n m).symm) = id from funext (pairEquiv n m).apply_symm_apply,
    PMF.map_id]

theorem dHardStarBits_map_pairEquiv (n m : ℕ) (hm : 0 < m) :
    (dHardStarBits n m hm).map (pairEquiv n m) = dHardStar n m hm := by
  rw [dHardStarBits, PMF.map_comp,
    show (pairEquiv n m ∘ (pairEquiv n m).symm) = id from funext (pairEquiv n m).apply_symm_apply,
    PMF.map_id]

/-- The `x`-marginal of `dHardBits n m hm` is `quarterProductDist (Fin n)`. -/
theorem dHardBits_map_inl (n m : ℕ) (hm : 0 < m) :
    (dHardBits n m hm).map (fun s (i : Fin n) ↦ s (.inl i)) = quarterProductDist (Fin n) := by
  rw [show (fun s : (Fin n ⊕ Fin m) → Bool ↦ fun i : Fin n ↦ s (.inl i)) =
    Prod.fst ∘ pairEquiv n m from rfl, ← PMF.map_comp, dHardBits_map_pairEquiv, dHard_map_fst]

/-- Equivalence `Bool × (Fin (t - 1) → Bool) ≃ (Fin t → Bool)` for `1 ≤ t`. -/
def headTailEquiv (t : ℕ) (ht : 1 ≤ t) :
    (Bool × (Fin (t - 1) → Bool)) ≃ (Fin t → Bool) where
  toFun p i := if h : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩
  invFun x := (x ⟨0, ht⟩, fun j ↦ x ⟨j.1 + 1, by omega⟩)
  left_inv p := by
    rcases p with ⟨b, v⟩
    refine Prod.ext (by simp) (funext fun j ↦ ?_)
    have hne : j.1 + 1 ≠ 0 := by omega
    simp only [dite_eq_right hne]
    exact congrArg v (Fin.ext (Nat.add_sub_cancel j.1 1))
  right_inv x := by
    funext i
    by_cases h0 : i.1 = 0
    · simp only [dite_eq_left h0]; congr 1; exact Fin.ext h0.symm
    · simp only [dite_eq_right h0]; congr 1; exact Fin.ext (by dsimp; omega)

@[simp] theorem headTailEquiv_symm_fst (t : ℕ) (ht : 1 ≤ t) (x : Fin t → Bool) :
    ((headTailEquiv t ht).symm x).1 = x ⟨0, ht⟩ := by rfl

/-- The Hamming weight of `headTailEquiv t ht (b, v)` is `(if b then 1 else 0) + |v|`. -/
theorem hammingWeight_headTailEquiv (t : ℕ) (ht : 1 ≤ t) (b : Bool) (v : Fin (t - 1) → Bool) :
    hammingWeight (headTailEquiv t ht (b, v)) = (if b then 1 else 0) + hammingWeight v := by
  classical
  rw [hammingWeight_eq_sum, hammingWeight_eq_sum]
  let i0 : Fin t := ⟨0, ht⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have h0 : headTailEquiv t ht (b, v) i0 = b := by simp [headTailEquiv, i0]
  rw [h0]
  congr 1
  refine Finset.sum_bij (fun (i : Fin t) (hi : i ∈ Finset.univ.erase i0) ↦
      (⟨i.1 - 1, by have := i.2; have hne : i.1 ≠ 0 := fun h ↦
        (Finset.mem_erase.mp hi).1 (Fin.ext h); omega⟩ : Fin (t - 1)))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 : i₁.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi₁).1 (Fin.ext h)
    have h2 : i₂.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi₂).1 (Fin.ext h)
    have hv := congrArg Fin.val heq
    exact Fin.ext (by dsimp at hv; omega)
  · intro j _
    refine ⟨⟨j.1 + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ by
      have := congrArg Fin.val h; simp [i0] at this, Finset.mem_univ _⟩,
      Fin.ext (Nat.add_sub_cancel j.1 1)⟩
  · intro i hi
    have hne : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
    simp [headTailEquiv, hne]

/-- The parity of `headTailEquiv t ht p` is `p.1 ^^ parityBool p.2`. -/
theorem parityBool_headTailEquiv (t : ℕ) (ht : 1 ≤ t) (p : Bool × (Fin (t - 1) → Bool)) :
    parityBool (headTailEquiv t ht p) = (p.1 ^^ parityBool p.2) := by
  rcases p with ⟨b, v⟩
  have hwt := hammingWeight_headTailEquiv t ht b v
  cases b <;> cases hp : parityBool v <;>
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] at hwt ⊢
  · rw [parityBool_eq_false_iff]; have := (parityBool_eq_false_iff v).mp hp; omega
  · rw [parityBool_eq_true_iff]; have := (parityBool_eq_true_iff v).mp hp; omega
  · rw [parityBool_eq_true_iff]; have := (parityBool_eq_false_iff v).mp hp; omega
  · rw [parityBool_eq_false_iff]; have := (parityBool_eq_true_iff v).mp hp; omega

/-! ### Reusable Product Independence Over Disjoint Input Blocks -/

/-- Currying a product distribution indexed by a sigma type yields a nested product distribution. -/
theorem pi_sigma_map_curry {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {α : (Σ i, κ i) → Type*} [∀ p, Finite (α p)]
    (p : ∀ q : Σ i, κ i, PMF (α q)) :
    (pi p).map (fun x (i : ι) (j : κ i) ↦ x ⟨i, j⟩) =
      pi (fun i : ι ↦ pi (fun j : κ i ↦ p ⟨i, j⟩)) := by
  let e : (∀ q : Σ i, κ i, α q) ≃ (∀ i : ι, ∀ j : κ i, α ⟨i, j⟩) :=
    { toFun := fun x i j ↦ x ⟨i, j⟩
      invFun := fun y q ↦ y q.1 q.2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  ext y
  change ((pi p).map e) y = _
  rw [map_equiv_apply, pi_apply, pi_apply]
  have hprod : (∏ i : ι, pi (fun j : κ i ↦ p ⟨i, j⟩) (y i)) =
      ∏ i : ι, ∏ j : κ i, p ⟨i, j⟩ (y i j) :=
    Finset.prod_congr rfl fun i _ ↦ pi_apply _ _
  rw [hprod, Fintype.prod_sigma]
  rfl

/-- Pushing a product distribution `pi p` through coordinate functions `F i` that depend on
pairwise-disjoint input blocks `A i` yields the product of the individual pushforwards. -/
theorem pi_map_disjoint_blocks {ι R : Type*} [Fintype ι] [Fintype R]
    {α : R → Type*} [∀ r, Finite (α r)] {β : ι → Type*} [∀ i, Finite (β i)]
    (p : ∀ r : R, PMF (α r))
    (A : ι → Finset R)
    (hdisj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (A i₁) (A i₂))
    (F : ∀ i, (∀ r : R, α r) → β i)
    (hdep : ∀ i (x y : ∀ r, α r), (∀ r ∈ A i, x r = y r) → F i x = F i y) :
    (pi p).map (fun x i ↦ F i x) = pi (fun i ↦ (pi p).map (F i)) := by
  classical
  have hinj : Function.Injective (fun q : Σ i : ι, A i ↦ q.2.1) := by
    rintro ⟨i₁, ⟨r₁, hr₁⟩⟩ ⟨i₂, ⟨r₂, hr₂⟩⟩ h
    dsimp only at h
    subst h
    have hi : i₁ = i₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj i₁ i₂ hne) hr₁ hr₂
    subst hi; rfl
  have hnonempty : ∀ r : R, Nonempty (α r) := fun r ↦
    let ⟨a, _⟩ := (p r).support_nonempty; ⟨a⟩
  let dflt : ∀ r : R, α r := fun r ↦ Classical.choice (hnonempty r)
  let extBlock (i : ι) (w : ∀ r : A i, α r.1) : ∀ r : R, α r :=
    fun r ↦ if h : r ∈ A i then w ⟨r, h⟩ else dflt r
  let g (i : ι) (w : ∀ r : A i, α r.1) : β i := F i (extBlock i w)
  have hF_eq (i : ι) (x : ∀ r : R, α r) : F i x = g i (fun r : A i ↦ x r.1) := by
    refine hdep i x (extBlock i fun r : A i ↦ x r.1) fun r hr ↦ ?_
    simp [extBlock, hr]
  have hcoord (i : ι) : (pi p).map (F i) = (pi fun r : A i ↦ p r.1).map (g i) := by
    have h1 : (pi p).map (F i) =
        ((pi p).map (fun x (r : A i) ↦ x r.1)).map (g i) := by
      rw [PMF.map_comp]
      congr 1; funext x; exact hF_eq i x
    rw [h1, pi_map_comp_injective p Subtype.val_injective]
  have hfull : (pi p).map (fun x i ↦ F i x) =
      (((pi p).map (fun x (q : Σ i : ι, A i) ↦ x q.2.1)).map
        (fun u (i : ι) (r : A i) ↦ u ⟨i, r⟩)).map (fun w i ↦ g i (w i)) := by
    rw [PMF.map_comp, PMF.map_comp]
    congr 1; funext x; funext i; exact hF_eq i x
  rw [hfull, pi_map_comp_injective p hinj, pi_sigma_map_curry, ← pi_map]
  congr 1; funext i; exact (hcoord i).symm

/-- Restricting a product distribution to pairwise-disjoint subsets `N i` of coordinates gives the
product of the marginals on each `N i`. -/
theorem pi_map_disjoint_coords {ι R : Type*} [Fintype ι] [Fintype R]
    {α : R → Type*} [∀ r, Finite (α r)]
    (p : ∀ r : R, PMF (α r))
    (N : ι → Finset R)
    (hdisj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (N i₁) (N i₂)) :
    (pi p).map (fun x (i : ι) (r : N i) ↦ x r.1) =
      pi (fun i : ι ↦ pi (fun r : N i ↦ p r.1)) := by
  have h := pi_map_disjoint_blocks p N hdisj
    (fun i (x : ∀ r, α r) (r : N i) ↦ x r.1)
    (fun i x y hxy ↦ funext fun r ↦ hxy r.1 r.2)
  rw [h]
  congr 1; funext i
  exact pi_map_comp_injective p Subtype.val_injective

/-- Splitting `pi p` across a subset `B : Finset ι` expresses `pi p` as a `bind` over `Bᶜ` and
`B`. -/
theorem pi_split_subtype {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → PMF Bool) (B : Finset ι) :
    pi p =
      (pi fun j : {j : ι // j ∉ B} ↦ p j.1).bind fun σ ↦
        (pi fun j : {j : ι // j ∈ B} ↦ p j.1).map fun u j ↦
          if h : j ∈ B then u ⟨j, h⟩ else σ ⟨j, h⟩ := by
  ext z
  rw [pi_apply, PMF.bind_apply, tsum_eq_single (fun j : {j : ι // j ∉ B} ↦ z j.1)]
  · rw [PMF.map_apply, tsum_eq_single (fun j : {j : ι // j ∈ B} ↦ z j.1)]
    · have heq : z = fun j ↦ if h : j ∈ B then z j else z j := funext fun j ↦ by split_ifs <;> rfl
      rw [ite_eq_left heq, pi_apply, pi_apply]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : ι ↦ j ∈ B), mul_comm]
      congr 1
      · refine Finset.prod_bij
          (fun (j : ι) (hj : j ∈ Finset.univ.filter (fun j : ι ↦ j ∉ B)) ↦
            (⟨j, (Finset.mem_filter.mp hj).2⟩ : {j : ι // j ∉ B}))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      · refine Finset.prod_bij
          (fun (j : ι) (hj : j ∈ Finset.univ.filter (fun j : ι ↦ j ∈ B)) ↦
            (⟨j, (Finset.mem_filter.mp hj).2⟩ : {j : ι // j ∈ B}))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
          (fun _ _ ↦ rfl)
    · intro u hu
      rw [ite_eq_right]
      intro h; apply hu; funext j
      have hj := congrFun h j.1
      simpa [j.2] using hj.symm
  · intro σ hσ
    have h0 : ((pi fun j : {j : ι // j ∈ B} ↦ p j.1).map fun u j ↦
        if h : j ∈ B then u ⟨j, h⟩ else σ ⟨j, h⟩) z = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro u; rw [ite_eq_right]
      intro h; apply hσ; funext j
      have hj := congrFun h j.1
      simpa [j.2] using hj.symm
    rw [h0, mul_zero]

/-- Splitting `pi p` across a deleted subset `S : Finset R` expresses `(pi p).map f` as a mixture
of restricted pushforwards `restrictFun f S ρ`. -/
theorem pi_map_eq_bind_restrictFun {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → PMF Bool) (f : (ι → Bool) → κ → Bool) (S : Finset ι) :
    (pi p).map f =
      (pi fun j : {j : ι // j ∈ S} ↦ p j.1).bind fun ρ ↦
        (pi fun j : {j : ι // j ∉ S} ↦ p j.1).map (restrictFun f S ρ) := by
  have hpi : pi p =
      (pi fun j : {j : ι // j ∈ S} ↦ p j.1).bind fun ρ ↦
        (pi fun j : {j : ι // j ∉ S} ↦ p j.1).map fun z j ↦
          if h : j ∈ S then ρ ⟨j, h⟩ else z ⟨j, h⟩ := by
    rw [pi_split_subtype p S]
    ext z
    simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h : z = fun j ↦ if h : j ∈ S then ρ ⟨j, h⟩ else u ⟨j, h⟩ <;> simp [h, mul_comm]
  rw [hpi, PMF.map_bind]
  refine congrArg (PMF.bind (pi fun j : {j : ι // j ∈ S} ↦ p j.1)) (funext fun ρ ↦ ?_)
  rw [PMF.map_comp]
  congr 1; funext z o
  rw [Function.comp_apply, restrictFun_apply]

/-! ### Lemma 5.1 (`lem:nc0_structure`): Structural Decomposition of `d`-Local Functions -/

/-- Elementary bound `6 + 6 c + 40 c² ≤ 2 ^ c` for all `c ≥ 16`. -/
private theorem poly_le_two_pow_of_ge_sixteen : ∀ {c : ℕ}, 16 ≤ c →
    6 + 6 * c + 40 * c ^ 2 ≤ 2 ^ c := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k, mul_two]
    have hstep : 6 + 6 * (k + 1) + 40 * (k + 1) ^ 2 ≤ 2 * (6 + 6 * k + 40 * k ^ 2) := by
      nlinarith
    omega

/-- Elementary bound `a ^ 2 ≤ 2 ^ a` for all `a ≥ 4`. -/
private theorem sq_le_two_pow_of_ge_four : ∀ {a : ℕ}, 4 ≤ a → a ^ 2 ≤ 2 ^ a := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k, mul_two]
    have : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    omega

/-- Real exponential upper bound `exp u ≤ 2 ^ (2 * N)` whenever `u ≤ N`. -/
private theorem exp_le_two_pow_two_mul {u : ℝ} {N : ℕ} (hu : u ≤ (N : ℝ)) :
    Real.exp u ≤ (2 : ℝ) ^ (2 * N) := by
  have he4 : Real.exp 1 ≤ (4 : ℝ) := by linarith [Real.exp_one_lt_d9]
  calc Real.exp u
      ≤ Real.exp (N : ℝ) := Real.exp_le_exp.mpr hu
    _ = (Real.exp 1) ^ N := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ (4 : ℝ) ^ N := pow_le_pow_left₀ (Real.exp_pos 1).le he4 N
    _ = (2 : ℝ) ^ (2 * N) := by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]

/-- Sharp version of Lemma 5.1 (`lem:nc0_structure`) with threshold `tow (7 * d + 9)`.
Using `7 * d + 9` simultaneously implies `lem:nc0_structure` (`tow (20 * d)`) and
`cor:nc_iterated` (`tow (30 * (d + 5))` under `(2 * d + 3)`-local composition). -/
theorem lem_nc0_structure_sharp {d n m k : ℕ} (hd : 1 ≤ d)
    (f : (Fin k → Bool) → (Fin n ⊕ Fin m) → Bool) (hf : IsLocal d f) :
    let G := BipartiteDepGraph.ofFun (fun z (i : Fin n) ↦ f z (.inl i))
    ∃ (S : Finset (Fin k)) (I : Finset (Fin n)) (t : ℕ),
      1 ≤ t ∧
      t ≤ tow (7 * d + 9) ∧
      (S.card : ℝ) ≤ (I.card : ℝ) / (2 : ℝ) ^ (20 * t) ∧
      (n : ℝ) / (tow (7 * d + 9) : ℝ) ≤ (I.card : ℝ) ∧
      (∀ i ∈ I, ((G.deleteRight S).leftNbhd i).card ≤ t) ∧
      (∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → ¬(G.deleteRight S).NbhdConnected i₁ i₂) := by
  classical
  intro G
  have hG : G.IsLeftBounded d := by
    rw [BipartiteDepGraph.isLeftBounded_iff]
    intro i
    rw [BipartiteDepGraph.ofFun_adj]
    have hsub : depInputs (fun z (i' : Fin n) ↦ f z (.inl i')) i ⊆ depInputs f (.inl i) := by
      intro j hj
      rw [mem_depInputs_iff] at hj ⊢
      exact hj
    exact (Finset.card_le_card hsub).trans (isLocal_iff_card_depInputs.mp hf (.inl i))
  let F : ℝ → ℝ := fun x ↦ (2 : ℝ) ^ (20 * Nat.ceil x)
  let H : ℝ → ℝ := fun x ↦ (2 : ℝ) ^ (2 ^ (2 ^ Nat.ceil x))
  let L₀ : ℝ := (tow (d + 2) : ℝ)
  have hF_mono : Monotone F := fun a b hab ↦
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 20 (Nat.ceil_mono hab))
  have hF_ge : ∀ x, 1 ≤ x → 1 ≤ F x := fun x _ ↦
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hH_mono : Monotone H := fun a b hab ↦
    pow_le_pow_right₀ (by norm_num)
      (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.ceil_mono hab)))
  have ht3 : 16 ≤ tow (d + 2) := by
    have hle : tow 3 ≤ tow (d + 2) := tow_mono (by omega)
    have h3 : tow 3 = 16 := by decide
    omega
  have hL₀ : 1 ≤ L₀ := by dsimp only [L₀]; exact_mod_cast (show 1 ≤ tow (d + 2) by omega)
  have hd_lt_L0 : d < tow (d + 2) := lt_of_lt_of_le (lt_tow d) (tow_mono (by omega))
  have hH_ge_tilde : ∀ x, L₀ ≤ x → tildeF d F x ≤ H x := by
    intro x hx
    set c : ℕ := Nat.ceil x
    have hc_ge : tow (d + 2) ≤ c := by
      have : (tow (d + 2) : ℝ) ≤ (c : ℝ) := hx.trans (Nat.le_ceil x)
      exact_mod_cast this
    have hc16 : 16 ≤ c := ht3.trans hc_ge
    have hdc : d < c := lt_of_lt_of_le hd_lt_L0 hc_ge
    have hx_le_c : x ≤ (c : ℝ) := Nat.le_ceil x
    have hx_nn : 0 ≤ x := (by positivity : (0 : ℝ) ≤ L₀).trans hx
    have hceil_2dx : Nat.ceil (2 * (d : ℝ) * x) ≤ 2 * d * c := by
      refine Nat.ceil_le.mpr ?_
      have : 2 * (d : ℝ) * x ≤ 2 * (d : ℝ) * (c : ℝ) := by gcongr
      simpa [Nat.cast_mul] using this
    have hF_bound : F (2 * (d : ℝ) * x) ≤ ((2 ^ (40 * d * c) : ℕ) : ℝ) := by
      dsimp only [F]
      have hmul : 20 * Nat.ceil (2 * (d : ℝ) * x) ≤ 40 * d * c := by nlinarith
      calc (2 : ℝ) ^ (20 * Nat.ceil (2 * (d : ℝ) * x))
          ≤ (2 : ℝ) ^ (40 * d * c) := pow_le_pow_right₀ (by norm_num) hmul
        _ = ((2 ^ (40 * d * c) : ℕ) : ℝ) := by push_cast; rfl
    have harg_le : 32 * (d : ℝ) ^ 4 * x ^ 2 * F (2 * (d : ℝ) * x) ≤
        ((32 * d ^ 4 * c ^ 2 * 2 ^ (40 * d * c) : ℕ) : ℝ) := by
      have hsq : x ^ 2 ≤ (c : ℝ) ^ 2 := by nlinarith
      have h1 : 32 * (d : ℝ) ^ 4 * x ^ 2 * F (2 * (d : ℝ) * x) ≤
          32 * (d : ℝ) ^ 4 * (c : ℝ) ^ 2 * ((2 ^ (40 * d * c) : ℕ) : ℝ) := by
        gcongr
      simpa [Nat.cast_mul, Nat.cast_pow] using h1
    have hnat_exp : 2 * (32 * d ^ 4 * c ^ 2 * 2 ^ (40 * d * c)) ≤ 2 ^ (2 ^ c) := by
      have hdc4 : d ^ 4 ≤ c ^ 4 := Nat.pow_le_pow_left hdc.le 4
      have hc6 : c ^ 6 ≤ 2 ^ (6 * c) := by
        rw [mul_comm 6 c, pow_mul]
        exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) 6
      have hprod : 2 * (32 * d ^ 4 * c ^ 2) ≤ 2 ^ (6 + 6 * c) := by
        calc 2 * (32 * d ^ 4 * c ^ 2)
            = 2 ^ 6 * (d ^ 4 * c ^ 2) := by ring
          _ ≤ 2 ^ 6 * (c ^ 4 * c ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hdc4)
          _ = 2 ^ 6 * c ^ 6 := by ring
          _ ≤ 2 ^ 6 * 2 ^ (6 * c) := Nat.mul_le_mul_left _ hc6
          _ = 2 ^ (6 + 6 * c) := by rw [← pow_add]
      have h40 : 40 * d * c ≤ 40 * c ^ 2 := by nlinarith
      calc 2 * (32 * d ^ 4 * c ^ 2 * 2 ^ (40 * d * c))
          = (2 * (32 * d ^ 4 * c ^ 2)) * 2 ^ (40 * d * c) := by ring
        _ ≤ 2 ^ (6 + 6 * c) * 2 ^ (40 * c ^ 2) :=
            Nat.mul_le_mul hprod (Nat.pow_le_pow_right (by norm_num) h40)
        _ = 2 ^ (6 + 6 * c + 40 * c ^ 2) := by rw [← pow_add]
        _ ≤ 2 ^ (2 ^ c) := Nat.pow_le_pow_right (by norm_num) (poly_le_two_pow_of_ge_sixteen hc16)
    have hd_inv : (1 : ℝ) / (d : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < (d : ℝ))]; exact_mod_cast hd
    rw [tildeF_eq]
    calc (1 / (d : ℝ)) * Real.exp (32 * (d : ℝ) ^ 4 * x ^ 2 * F (2 * (d : ℝ) * x))
        ≤ 1 * Real.exp (32 * (d : ℝ) ^ 4 * x ^ 2 * F (2 * (d : ℝ) * x)) :=
          mul_le_mul_of_nonneg_right hd_inv (Real.exp_pos _).le
      _ = Real.exp (32 * (d : ℝ) ^ 4 * x ^ 2 * F (2 * (d : ℝ) * x)) := one_mul _
      _ ≤ (2 : ℝ) ^ (2 * (32 * d ^ 4 * c ^ 2 * 2 ^ (40 * d * c))) :=
          exp_le_two_pow_two_mul harg_le
      _ ≤ (2 : ℝ) ^ (2 ^ (2 ^ c)) := pow_le_pow_right₀ (by norm_num) hnat_exp
  have hH_ge_two : ∀ x, L₀ ≤ x → 2 * x ≤ H x := by
    intro x hx
    set c : ℕ := Nat.ceil x
    have hc_ge : tow (d + 2) ≤ c := by
      have : (tow (d + 2) : ℝ) ≤ (c : ℝ) := hx.trans (Nat.le_ceil x)
      exact_mod_cast this
    have hc16 : 16 ≤ c := ht3.trans hc_ge
    have h2c : 2 * c ≤ 2 ^ (2 ^ (2 ^ c)) := by
      have h1 : 2 * c ≤ 2 ^ c := by
        calc 2 * c ≤ 6 + 6 * c + 40 * c ^ 2 := by nlinarith
          _ ≤ 2 ^ c := poly_le_two_pow_of_ge_sixteen hc16
      have h2 : 2 ^ c ≤ 2 ^ (2 ^ c) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt Nat.lt_two_pow_self)
      have h3 : 2 ^ (2 ^ c) ≤ 2 ^ (2 ^ (2 ^ c)) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt Nat.lt_two_pow_self)
      omega
    calc 2 * x ≤ 2 * (c : ℝ) := by linarith [Nat.le_ceil x]
      _ = ((2 * c : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((2 ^ (2 ^ (2 ^ c)) : ℕ) : ℝ) := by exact_mod_cast h2c
      _ = H x := by dsimp only [H]; push_cast; rfl
  have hH_iter : ∀ j : ℕ, H^[j] L₀ = (tow (d + 2 + 3 * j) : ℝ) := by
    intro j
    induction j with
    | zero => simp [L₀]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp only [H]
      rw [Nat.ceil_natCast]
      have heq : 2 ^ (2 ^ (2 ^ tow (d + 2 + 3 * j))) = tow (d + 2 + 3 * (j + 1)) := by
        rw [show d + 2 + 3 * (j + 1) = (d + 2 + 3 * j) + 1 + 1 + 1 by omega,
          tow_succ, tow_succ, tow_succ]
      rw [← heq]; push_cast; rfl
  have hlam_ge : (d : ℝ) * H^[2 * d + 2] L₀ ≤ (tow (7 * d + 9) : ℝ) := by
    rw [hH_iter, show d + 2 + 3 * (2 * d + 2) = 7 * d + 8 by omega]
    have hnat : d * tow (7 * d + 8) ≤ tow (7 * d + 9) := by
      have hge4 : 4 ≤ tow (7 * d + 8) := le_trans (by decide : 4 ≤ tow 2) (tow_mono (by omega))
      have hd_le : d ≤ tow (7 * d + 8) := le_trans (Nat.le_of_lt (lt_tow d)) (tow_mono (by omega))
      calc d * tow (7 * d + 8)
          ≤ tow (7 * d + 8) * tow (7 * d + 8) := Nat.mul_le_mul_right _ hd_le
        _ = (tow (7 * d + 8)) ^ 2 := (sq _).symm
        _ ≤ 2 ^ tow (7 * d + 8) := sq_le_two_pow_of_ge_four hge4
        _ = tow (7 * d + 9) := (tow_succ (7 * d + 8)).symm
    exact_mod_cast hnat
  obtain ⟨S, I, t, ht1, ht_le, hcard_nbhd, hnc, hS_le, hI_ge⟩ :=
    exists_nonConnected_neighborhoods G hd hG hF_mono hF_ge hL₀ hH_mono hH_ge_tilde hH_ge_two
      hlam_ge le_rfl
  refine ⟨S, I, t, ht1, by exact_mod_cast ht_le, ?_, ?_, hcard_nbhd, hnc⟩
  · simpa [F, Nat.ceil_natCast] using hS_le
  · simpa [Fintype.card_fin] using hI_ge

/-- **Lemma 5.1 (`lem:nc0_structure`)**: for any `d`-local function `f` (`d ≥ 1`), fixing a small
input set `S` yields `r ≥ n / tow (20 d)` pairwise non-connected `x`-neighborhoods of size at most
`t ≤ tow (20 d)` with `|S| ≤ r / 2^{20t}`. -/
theorem lem_nc0_structure {d n m k : ℕ} (hd : 1 ≤ d)
    (f : (Fin k → Bool) → (Fin n ⊕ Fin m) → Bool) (hf : IsLocal d f) :
    let G := BipartiteDepGraph.ofFun (fun z (i : Fin n) ↦ f z (.inl i))
    ∃ (S : Finset (Fin k)) (I : Finset (Fin n)) (t : ℕ),
      1 ≤ t ∧
      t ≤ tow (20 * d) ∧
      (S.card : ℝ) ≤ (I.card : ℝ) / (2 : ℝ) ^ (20 * t) ∧
      (n : ℝ) / (tow (20 * d) : ℝ) ≤ (I.card : ℝ) ∧
      (∀ i ∈ I, ((G.deleteRight S).leftNbhd i).card ≤ t) ∧
      (∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → ¬(G.deleteRight S).NbhdConnected i₁ i₂) := by
  obtain ⟨S, I, t, ht1, ht_le, hS_le, hI_ge, hcard_nbhd, hnc⟩ := lem_nc0_structure_sharp hd f hf
  have htow : tow (7 * d + 9) ≤ tow (20 * d) := tow_mono (by omega)
  refine ⟨S, I, t, ht1, ht_le.trans htow, hS_le, ?_, hcard_nbhd, hnc⟩
  refine le_trans ?_ hI_ge
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (by exact_mod_cast tow_pos (7 * d + 9)) (by exact_mod_cast htow)

/-! ### Disjointness of Non-Connected Left Neighborhoods and Lemma 5.2 (`lem:nc0_type-1`) -/

/-- Pairwise non-connected left neighborhoods in a bipartite dependency graph are pairwise
disjoint. -/
theorem disjoint_leftNbhd_of_not_nbhdConnected {L R : Type*} [Fintype L] [DecidableEq L]
    [DecidableEq R] (G : BipartiteDepGraph L R) {i₁ i₂ : L} (hne : i₁ ≠ i₂)
    (hnc : ¬G.NbhdConnected i₁ i₂) :
    Disjoint (G.leftNbhd i₁) (G.leftNbhd i₂) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  apply hnc
  rw [BipartiteDepGraph.nbhdConnected_iff]
  rw [BipartiteDepGraph.mem_leftNbhd_iff] at hu₁ hu₂
  rcases hu₁ with rfl | h1
  · rcases hu₂ with rfl | h2
    · exact absurd rfl hne
    · refine ⟨u, G.mem_leftNbhd_self u, i₂, G.mem_leftNbhd_self i₂, ?_⟩
      simpa [Finset.inter_comm] using h2
  · rcases hu₂ with rfl | h2
    · exact ⟨i₁, G.mem_leftNbhd_self i₁, u, G.mem_leftNbhd_self u, h1⟩
    · obtain ⟨e, he⟩ := h1
      exact ⟨u, G.mem_leftNbhd_iff.mpr (Or.inr ⟨e, he⟩),
        u, G.mem_leftNbhd_iff.mpr (Or.inr h2),
        ⟨e, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he).2, (Finset.mem_inter.mp he).2⟩⟩⟩

/-- **Lemma 5.2 (`lem:nc0_type-1`)**: if at least `|I| / 2` indices in `I` are Type-1 under `ρ`
(marginal on `N_S(i) ∩ [n]` is at distance `≥ 2^{-5t}` from `𝒰_{1/4}`), then `f_ρ(Π)` is
`(1 - 2 exp (-|I| / 2^{12t}))`-far from `dHardBits n m`. -/
theorem lem_nc0_type1 {n m k t : ℕ} (hm : 0 < m) (ht : 1 ≤ t)
    (f : (Fin k → Bool) → (Fin n ⊕ Fin m) → Bool)
    (p : Fin k → PMF Bool) (S : Finset (Fin k)) (ρ : S → Bool)
    (I I₁ : Finset (Fin n)) (hI₁_sub : I₁ ⊆ I) (hI₁_card : (I.card : ℝ) / 2 ≤ (I₁.card : ℝ))
    (hnc : let G := BipartiteDepGraph.ofFun (fun z (i : Fin n) ↦ f z (.inl i))
      ∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → ¬(G.deleteRight S).NbhdConnected i₁ i₂)
    (htype1 :
      let G := BipartiteDepGraph.ofFun (fun z (i : Fin n) ↦ f z (.inl i))
      let μρ := (pi fun j : {j : Fin k // j ∉ S} ↦ p j.1).map (restrictFun f S ρ)
      ∀ i ∈ I₁,
        ((2 : ℝ) ^ (5 * t))⁻¹ ≤
          dist (μρ.map fun y (u : (G.deleteRight S).leftNbhd i) ↦ y (.inl u.1))
            (quarterProductDist ((G.deleteRight S).leftNbhd i))) :
    1 - 2 * Real.exp (-(I.card : ℝ) / (2 : ℝ) ^ (12 * t)) ≤
      dist ((pi fun j : {j : Fin k // j ∉ S} ↦ p j.1).map (restrictFun f S ρ))
        (dHardBits n m hm) := by
  let G := BipartiteDepGraph.ofFun (fun z (i : Fin n) ↦ f z (.inl i))
  let G' := G.deleteRight S
  let pRest : {j : Fin k // j ∉ S} → PMF Bool := fun j ↦ p j.1
  let μρ : PMF ((Fin n ⊕ Fin m) → Bool) := (pi pRest).map (restrictFun f S ρ)
  let N : Fin n → Finset (Fin n) := fun i ↦ G'.leftNbhd i
  let padN (i : Fin n) (w : N i → Bool) : Fin n → Bool :=
    fun u ↦ if h : u ∈ N i then w ⟨u, h⟩ else false
  let projAll : ((Fin n ⊕ Fin m) → Bool) → Fin n → (Fin n → Bool) :=
    fun y i u ↦ if u ∈ N i then y (.inl u) else false
  have hN_disj : ∀ i₁ i₂ : I₁, i₁ ≠ i₂ → Disjoint (N i₁.1) (N i₂.1) := fun i₁ i₂ hne ↦
    disjoint_leftNbhd_of_not_nbhdConnected G' (fun h ↦ hne (Subtype.ext h))
      (hnc i₁.1 (hI₁_sub i₁.2) i₂.1 (hI₁_sub i₂.2) (fun h ↦ hne (Subtype.ext h)))
  let A : I₁ → Finset {j : Fin k // j ∉ S} := fun i ↦
    (N i.1).biUnion fun u ↦ Finset.univ.filter fun j ↦ j.1 ∈ G'.adj u
  have hA_disj : ∀ i₁ i₂ : I₁, i₁ ≠ i₂ → Disjoint (A i₁) (A i₂) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    obtain ⟨u₁, hu₁, he₁⟩ := Finset.mem_biUnion.mp hj₁
    obtain ⟨u₂, hu₂, he₂⟩ := Finset.mem_biUnion.mp hj₂
    exact hnc i₁.1 (hI₁_sub i₁.2) i₂.1 (hI₁_sub i₂.2) (fun h ↦ hne (Subtype.ext h))
      (BipartiteDepGraph.nbhdConnected_iff.mpr
        ⟨u₁, hu₁, u₂, hu₂,
          ⟨j.1, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he₁).2, (Finset.mem_filter.mp he₂).2⟩⟩⟩)
  have hdep : ∀ (i : I₁) (z₁ z₂ : {j : Fin k // j ∉ S} → Bool),
      (∀ j ∈ A i, z₁ j = z₂ j) →
      (fun u : Fin n ↦ if u ∈ N i.1 then restrictFun f S ρ z₁ (.inl u) else false) =
      (fun u : Fin n ↦ if u ∈ N i.1 then restrictFun f S ρ z₂ (.inl u) else false) := by
    intro i z₁ z₂ hagree
    funext u
    by_cases hu : u ∈ N i.1
    · simp only [hu, ↓reduceIte]
      refine dependsOnCoord_iff.mp (dependsOnCoord_depInputs (restrictFun f S ρ) (.inl u))
        z₁ z₂ fun j hj ↦ ?_
      refine hagree j
        (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩)
      have hsub := depInputs_restrictFun_subset f S ρ (.inl u)
      have hj_mem : j.1 ∈ depInputs f (.inl u) \ S :=
        hsub (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
      rw [Finset.mem_sdiff] at hj_mem
      rw [BipartiteDepGraph.deleteRight_adj, Finset.mem_sdiff, BipartiteDepGraph.ofFun_adj]
      refine ⟨?_, hj_mem.2⟩
      rw [mem_depInputs_iff] at hj_mem ⊢
      exact hj_mem.1
    · simp [hu]
  let P_i : I₁ → PMF (Fin n → Bool) := fun i ↦
    μρ.map fun y u ↦ if u ∈ N i.1 then y (.inl u) else false
  let W_i : I₁ → PMF (Fin n → Bool) := fun i ↦
    (quarterProductDist (N i.1)).map (padN i.1)
  have hP_prod : (μρ.map projAll).map (fun x (i : I₁) ↦ x i.1) = pi P_i := by
    change (((pi pRest).map (restrictFun f S ρ)).map projAll).map (fun x (i : I₁) ↦ x i.1) = _
    rw [PMF.map_comp, PMF.map_comp]
    have hblock := pi_map_disjoint_blocks pRest A hA_disj
      (fun i z (u : Fin n) ↦ if u ∈ N i.1 then restrictFun f S ρ z (.inl u) else false) hdep
    have hfn : ((fun x (i : I₁) ↦ x i.1) ∘ projAll) ∘ restrictFun f S ρ =
        fun z (i : I₁) (u : Fin n) ↦
          if u ∈ N i.1 then restrictFun f S ρ z (.inl u) else false := rfl
    rw [hfn, hblock]
    refine congrArg pi (funext fun i ↦ ?_)
    change (pi pRest).map (fun z (u : Fin n) ↦
        if u ∈ N i.1 then restrictFun f S ρ z (.inl u) else false) =
      ((pi pRest).map (restrictFun f S ρ)).map fun y (u : Fin n) ↦
        if u ∈ N i.1 then y (.inl u) else false
    rw [PMF.map_comp]; rfl
  have hW_prod : ((dHardBits n m hm).map projAll).map (fun x (i : I₁) ↦ x i.1) = pi W_i := by
    rw [PMF.map_comp]
    have hproj_eq : ((fun x (i : I₁) ↦ x i.1) ∘ projAll) =
        (fun (x : Fin n → Bool) (i : I₁) (u : Fin n) ↦ if u ∈ N i.1 then x u else false) ∘
        (fun s : (Fin n ⊕ Fin m) → Bool ↦ fun u : Fin n ↦ s (.inl u)) := rfl
    rw [hproj_eq, ← PMF.map_comp, dHardBits_map_inl, quarterProductDist_eq_pi]
    have hdepW : ∀ (i : I₁) (x₁ x₂ : Fin n → Bool), (∀ u ∈ N i.1, x₁ u = x₂ u) →
        (fun u : Fin n ↦ if u ∈ N i.1 then x₁ u else false) =
        (fun u : Fin n ↦ if u ∈ N i.1 then x₂ u else false) := by
      intro i x₁ x₂ hag; funext u
      by_cases hu : u ∈ N i.1 <;> simp [hu, hag]
    rw [pi_map_disjoint_blocks _ (fun i : I₁ ↦ N i.1) hN_disj _ hdepW]
    refine congrArg pi (funext fun i ↦ ?_)
    have hcomp : (fun (x : Fin n → Bool) (u : Fin n) ↦ if u ∈ N i.1 then x u else false) =
        padN i.1 ∘ fun (x : Fin n → Bool) (u : N i.1) ↦ x u.1 := by
      funext x u
      by_cases hu : u ∈ N i.1 <;> simp [padN, hu]
    rw [hcomp, ← PMF.map_comp, pi_map_comp_injective _ Subtype.val_injective,
      ← quarterProductDist_eq_pi]
  let ε : ℝ := ((2 : ℝ) ^ (5 * t))⁻¹
  have hε_nn : 0 ≤ ε := by positivity
  have htype1' (i : I₁) : ε ≤ dist (P_i i) (W_i i) := by
    have hP_res : (P_i i).map (fun w (u : N i.1) ↦ w u.1) =
        μρ.map fun y (u : N i.1) ↦ y (.inl u.1) := by
      dsimp only [P_i]; rw [PMF.map_comp]
      congr 1; funext y u; simp [u.2]
    have hW_res : (W_i i).map (fun w (u : N i.1) ↦ w u.1) = quarterProductDist (N i.1) := by
      dsimp only [W_i]; rw [PMF.map_comp]
      have hid : (fun w (u : N i.1) ↦ w u.1) ∘ padN i.1 = id := by
        funext w u; simp [padN, u.2]
      rw [hid, PMF.map_id]
    exact (htype1 i.1 i.2).trans (by
      rw [← hP_res, ← hW_res]
      exact dist_map_le (P_i i) (W_i i) _)
  have htv := tvDist_product_lower_bound (μρ.map projAll) ((dHardBits n m hm).map projAll)
    I₁ P_i W_i hP_prod hW_prod hε_nn htype1'
  have hexp_le : (I.card : ℝ) / (2 : ℝ) ^ (12 * t) ≤
      ε ^ 2 * (I₁.card : ℝ) / 2 := by
    have hpow : (2 : ℝ) ^ (10 * t + 2) ≤ (2 : ℝ) ^ (12 * t) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiv1 : (I.card : ℝ) / (2 : ℝ) ^ (12 * t) ≤ (I.card : ℝ) / (2 : ℝ) ^ (10 * t + 2) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hpow
    have hrew : ε ^ 2 * (I₁.card : ℝ) / 2 = (I₁.card : ℝ) / (2 : ℝ) ^ (10 * t + 1) := by
      dsimp only [ε]
      rw [inv_pow, ← pow_mul, show 5 * t * 2 = 10 * t by ring, pow_succ]
      ring
    rw [hrew]
    have h2 : (I.card : ℝ) / (2 : ℝ) ^ (10 * t + 2) =
        ((I.card : ℝ) / 2) / (2 : ℝ) ^ (10 * t + 1) := by
      rw [pow_succ]; ring
    rw [h2] at hdiv1
    exact hdiv1.trans (div_le_div_of_nonneg_right hI₁_card (by positivity))
  have hbound : 1 - 2 * Real.exp (-(I.card : ℝ) / (2 : ℝ) ^ (12 * t)) ≤
      1 - 2 * Real.exp (-(ε ^ 2 * (I₁.card : ℝ) / 2)) := by
    have h1 : -(ε ^ 2 * (I₁.card : ℝ) / 2) ≤ -(I.card : ℝ) / (2 : ℝ) ^ (12 * t) := by
      rw [neg_div]; exact neg_le_neg hexp_le
    linarith [Real.exp_le_exp.mpr h1]
  exact hbound.trans (htv.trans (dist_map_le μρ (dHardBits n m hm) projAll))

/-! ### Claim 5.3 (`clm:dhard_potential`): Potential Expectation on `𝒟_hard(n, m)` -/

/-- The alternating weight expectation `𝔼_{𝒰_{1/4}^ι}[(-1)^{|x|}] = (1/2)^{|ι|}`. -/
theorem expectComplex_neg_one_pow_quarterProduct (ι : Type*) [Fintype ι] [DecidableEq ι] :
    expectComplex (quarterProductDist ι) (fun x ↦ (-1 : ℂ) ^ hammingWeight x) =
      (1 / 2 : ℂ) ^ Fintype.card ι := by
  classical
  have hprod : (fun x : ι → Bool ↦ (-1 : ℂ) ^ hammingWeight x) =
      fun x ↦ ∏ i : ι, (if x i then (-1 : ℂ) else 1) := by
    funext x
    rw [hammingWeight_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases x i <;> simp
  rw [hprod, quarterProductDist_eq_pi,
    expectComplex_pi_prod (p := fun _ : ι ↦ quarterBernoulli)
      (f := fun _ b ↦ if b then (-1 : ℂ) else 1)]
  have h1 :
      expectComplex quarterBernoulli (fun b ↦ if b then (-1 : ℂ) else 1) = (1 / 2 : ℂ) := by
    rw [expectComplex_eq, Fintype.sum_bool]
    simp only [quarterBernoulli_true, quarterBernoulli_false, ↓reduceIte, Bool.false_eq_true]
    have h14 : ((1 / 4 : ℝ≥0∞).toReal : ℂ) = (1 / 4 : ℂ) := by
      rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]; push_cast; rfl
    have h34 : ((3 / 4 : ℝ≥0∞).toReal : ℂ) = (3 / 4 : ℂ) := by
      rw [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]; push_cast; rfl
    rw [h14, h34]; ring
  simp_rw [h1, Finset.prod_const, Finset.card_univ]

/-- Under `𝒰_{1/4}^ι`, `Pr[|x| even] = 1/2 + (1/2)^{|ι|+1}` and
`Pr[|x| odd] = 1/2 - (1/2)^{|ι|+1}`. -/
theorem prob_parityBool_quarterProduct (ι : Type*) [Fintype ι] (b : Bool) :
    ((quarterProductDist ι).toOuterMeasure {x | parityBool x = b}).toReal =
      if b then 1 / 2 - (1 / 2 : ℝ) ^ (Fintype.card ι + 1)
      else 1 / 2 + (1 / 2 : ℝ) ^ (Fintype.card ι + 1) := by
  classical
  have hre := congrArg Complex.re (expectComplex_neg_one_pow_quarterProduct ι)
  rw [re_expectComplex] at hre
  have hpow_re : ((1 / 2 : ℂ) ^ Fintype.card ι).re = (1 / 2 : ℝ) ^ Fintype.card ι := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_pow,
      Complex.ofReal_re]
  rw [hpow_re] at hre
  have hdiff :
      ((quarterProductDist ι).toOuterMeasure {x | parityBool x = false}).toReal -
      ((quarterProductDist ι).toOuterMeasure {x | parityBool x = true}).toReal =
        (1 / 2 : ℝ) ^ Fintype.card ι := by
    rw [← hre, toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, expectReal_eq,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    cases hp : parityBool x
    · have hev : Even (hammingWeight x) := Nat.even_iff.mpr (parityBool_eq_false_iff x |>.mp hp)
      simp only [Set.mem_ofPred_eq, hp, ↓reduceIte, Bool.false_eq_true, sub_zero,
        Even.neg_one_pow hev, Complex.one_re, mul_one]
    · have hodd : Odd (hammingWeight x) := Nat.odd_iff.mpr (parityBool_eq_true_iff x |>.mp hp)
      simp only [Set.mem_ofPred_eq, hp, Bool.true_eq_false, ↓reduceIte, zero_sub,
        Odd.neg_one_pow hodd, Complex.neg_re, Complex.one_re, mul_neg, mul_one]
  have hsum :
      ((quarterProductDist ι).toOuterMeasure {x | parityBool x = false}).toReal +
      ((quarterProductDist ι).toOuterMeasure {x | parityBool x = true}).toReal = 1 := by
    have hcompl : ({x : ι → Bool | parityBool x = false})ᶜ = {x | parityBool x = true} := by
      ext x; cases parityBool x <;> simp
    rw [← hcompl]
    exact toOuterMeasure_toReal_add_compl _ _
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> rw [pow_succ] <;> linarith

/-- **Claim 5.3 (`clm:dhard_potential`)**:
`𝔼_{(x,y) ~ 𝒟_hard(n, m)}[h(x, y)] = 1/2 + (1/2)^{n+1}`. -/
theorem clm_dhard_potential (n m : ℕ) (hm : 0 < m) :
    expectComplex (dHard n m hm) potentialH = 1 / 2 + (1 / 2 : ℂ) ^ (n + 1) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let j0 : Fin m := ⟨0, hm⟩
  rw [dHard_eq_bind, expectComplex_bind]
  have hinner (x : Fin n → Bool) :
      expectComplex
        ((if Odd (hammingWeight x) then uniformOfFintype (Fin m → Bool)
          else uniformParityPMF (Fin m) (decide ((hammingWeight x / 2) % 2 = 1))).map
          fun y ↦ (x, y)) potentialH =
      if Odd (hammingWeight x) then 0 else 1 := by
    rw [expectComplex_map]
    by_cases hodd : Odd (hammingWeight x)
    · simp only [hodd, ↓reduceIte]
      have hzero : expectComplex (uniformOfFintype (Fin m → Bool))
          (fun y ↦ (-1 : ℂ) ^ hammingWeight y) = 0 := by
        let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
          { toFun := fun y ↦ Function.update y j0 (!y j0)
            invFun := fun y ↦ Function.update y j0 (!y j0)
            left_inv := fun y ↦ by funext j; by_cases hj : j = j0 <;> simp [hj]
            right_inv := fun y ↦ by funext j; by_cases hj : j = j0 <;> simp [hj] }
        have hneg : ∀ y : Fin m → Bool,
            (-1 : ℂ) ^ hammingWeight (flip y) = -((-1 : ℂ) ^ hammingWeight y) := by
          intro y
          have hpar := parityBool_update_not y j0
          change parityBool (flip y) = !parityBool y at hpar
          cases hp : parityBool y
          · have hev : Even (hammingWeight y) :=
              Nat.even_iff.mpr ((parityBool_eq_false_iff y).mp hp)
            have hodd' : Odd (hammingWeight (flip y)) :=
              Nat.odd_iff.mpr ((parityBool_eq_true_iff _).mp (by simpa [hp] using hpar))
            rw [Even.neg_one_pow hev, Odd.neg_one_pow hodd']
          · have hodd' : Odd (hammingWeight y) := Nat.odd_iff.mpr ((parityBool_eq_true_iff y).mp hp)
            have hev : Even (hammingWeight (flip y)) :=
              Nat.even_iff.mpr ((parityBool_eq_false_iff _).mp (by simpa [hp] using hpar))
            rw [Odd.neg_one_pow hodd', Even.neg_one_pow hev, neg_neg]
        have hsymm : expectComplex (uniformOfFintype (Fin m → Bool))
            (fun y ↦ (-1 : ℂ) ^ hammingWeight y) =
            -(expectComplex (uniformOfFintype (Fin m → Bool))
              (fun y ↦ (-1 : ℂ) ^ hammingWeight y)) := by
          rw [expectComplex_eq]
          calc ∑ y : Fin m → Bool, ((uniformOfFintype (Fin m → Bool) y).toReal : ℂ) *
                (-1 : ℂ) ^ hammingWeight y
              = ∑ y : Fin m → Bool, ((uniformOfFintype (Fin m → Bool) (flip y)).toReal : ℂ) *
                  (-1 : ℂ) ^ hammingWeight (flip y) :=
                (Fintype.sum_equiv flip _ _ fun _ ↦ rfl).symm
            _ = ∑ y : Fin m → Bool, -(((uniformOfFintype (Fin m → Bool) y).toReal : ℂ) *
                  (-1 : ℂ) ^ hammingWeight y) := by
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                simp only [uniformOfFintype_apply, hneg, mul_neg]
            _ = -(∑ y : Fin m → Bool, ((uniformOfFintype (Fin m → Bool) y).toReal : ℂ) *
                  (-1 : ℂ) ^ hammingWeight y) := Finset.sum_neg_distrib _
        have h2 : (2 : ℂ) * expectComplex (uniformOfFintype (Fin m → Bool))
            (fun y ↦ (-1 : ℂ) ^ hammingWeight y) = 0 := by linear_combination hsymm
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      have hfac : expectComplex (uniformOfFintype (Fin m → Bool))
          (potentialH ∘ fun y ↦ (x, y)) =
          Complex.I ^ hammingWeight x *
            expectComplex (uniformOfFintype (Fin m → Bool))
              (fun y ↦ (-1 : ℂ) ^ hammingWeight y) := by
        simp only [expectComplex_eq, Function.comp_apply, potentialH_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hfac, hzero, mul_zero]
    · simp only [hodd, ↓reduceIte]
      have hev : Even (hammingWeight x) := Nat.not_odd_iff_even.mp hodd
      obtain ⟨k, hk⟩ := hev
      have hdiv : hammingWeight x / 2 = k := by omega
      have hIx : Complex.I ^ hammingWeight x = (-1 : ℂ) ^ k := by
        rw [hk, ← two_mul, pow_mul, Complex.I_sq]
      rw [expectComplex_eq]
      have hterm (y : Fin m → Bool) :
          ((uniformParityPMF (Fin m) (decide ((hammingWeight x / 2) % 2 = 1)) y).toReal : ℂ) *
            potentialH (x, y) =
          ((uniformParityPMF (Fin m) (decide ((hammingWeight x / 2) % 2 = 1)) y).toReal : ℂ) := by
        rw [uniformParityPMF_apply]
        by_cases hp : parityBool y = decide ((hammingWeight x / 2) % 2 = 1)
        · simp only [hp, ↓reduceIte, potentialH_eq, hIx]
          have hmod : hammingWeight y % 2 = k % 2 := by
            rw [hdiv] at hp
            cases hpy : parityBool y
            · rw [hpy] at hp
              have hy0 := (parityBool_eq_false_iff y).mp hpy
              have hk0 : ¬k % 2 = 1 := decide_eq_false_iff_not.mp hp.symm
              omega
            · rw [hpy] at hp
              have hy1 := (parityBool_eq_true_iff y).mp hpy
              have hk1 : k % 2 = 1 := decide_eq_true_iff.mp hp.symm
              omega
          have hpow : (-1 : ℂ) ^ k * (-1 : ℂ) ^ hammingWeight y = 1 := by
            rw [← pow_add]
            exact Even.neg_one_pow (Nat.even_iff.mpr (by omega))
          rw [hpow, mul_one]
        · simp [hp]
      simp_rw [Function.comp_apply, hterm]
      rw [← Complex.ofReal_sum, sum_toReal, Complex.ofReal_one]
  simp_rw [hinner]
  have hrew : expectComplex (quarterProductDist (Fin n))
        (fun x ↦ if Odd (hammingWeight x) then (0 : ℂ) else 1) =
      (1 / 2 : ℂ) * (1 + expectComplex (quarterProductDist (Fin n))
        (fun x ↦ (-1 : ℂ) ^ hammingWeight x)) := by
    have hsum1 : ∑ x : Fin n → Bool, ((quarterProductDist (Fin n) x).toReal : ℂ) = 1 := by
      rw [← Complex.ofReal_sum, sum_toReal, Complex.ofReal_one]
    rw [expectComplex_eq, expectComplex_eq]
    have hrhs : (1 / 2 : ℂ) * (1 + ∑ x : Fin n → Bool,
        ((quarterProductDist (Fin n) x).toReal : ℂ) * (-1 : ℂ) ^ hammingWeight x) =
        ∑ x : Fin n → Bool, (1 / 2 : ℂ) * (((quarterProductDist (Fin n) x).toReal : ℂ) +
          ((quarterProductDist (Fin n) x).toReal : ℂ) * (-1 : ℂ) ^ hammingWeight x) := by
      have hadd : (1 : ℂ) + ∑ x : Fin n → Bool,
          ((quarterProductDist (Fin n) x).toReal : ℂ) * (-1 : ℂ) ^ hammingWeight x =
          ∑ x : Fin n → Bool, (((quarterProductDist (Fin n) x).toReal : ℂ) +
            ((quarterProductDist (Fin n) x).toReal : ℂ) * (-1 : ℂ) ^ hammingWeight x) := by
        rw [Finset.sum_add_distrib, hsum1]
      rw [hadd, Finset.mul_sum]
    rw [hrhs]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hodd : Odd (hammingWeight x)
    · rw [ite_eq_left hodd, Odd.neg_one_pow hodd]; ring
    · rw [ite_eq_right hodd, Even.neg_one_pow (Nat.not_odd_iff_even.mp hodd)]; ring
  rw [hrew, expectComplex_neg_one_pow_quarterProduct, Fintype.card_fin, pow_succ']
  ring

/-! ### Lemma 5.4 (`lem:nc0_resample`): Resampling Anti-Concentration Modulo 2 -/

/-- Conditioning `𝒰_{1/4}^t` on its first bit being `a₀` and taking parity of all `t` bits gives
`a₀ ⊕ parity(𝒰_{1/4}^{t-1})`. -/
private theorem filter_quarterProduct_map_parity (t : ℕ) (ht : 1 ≤ t) (a₀ : Bool)
    (h : ∃ x ∈ {x : Fin t → Bool | x ⟨0, ht⟩ = a₀}, x ∈ (quarterProductDist (Fin t)).support) :
    ((quarterProductDist (Fin t)).filter {x | x ⟨0, ht⟩ = a₀} h).map parityBool =
      (quarterProductDist (Fin (t - 1))).map (fun v ↦ a₀ ^^ parityBool v) := by
  classical
  have hQ_head : (quarterProductDist (Fin t)).map (headTailEquiv t ht).symm =
      quarterBernoulli.bind fun b ↦ (quarterProductDist (Fin (t - 1))).map (b, ·) := by
    ext ⟨b, v⟩
    rw [map_equiv_apply, Equiv.symm_symm, bind_map_prodMk_apply]
    rw [quarterProductDist_eq_pi, pi_apply, quarterProductDist_eq_pi, pi_apply]
    let i0 : Fin t := ⟨0, ht⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have h0 : headTailEquiv t ht (b, v) i0 = b := by simp [headTailEquiv, i0]
    rw [h0]
    congr 1
    refine Finset.prod_bij (fun (i : Fin t) (hi : i ∈ Finset.univ.erase i0) ↦
        (⟨i.1 - 1, by have := i.2; have hne : i.1 ≠ 0 := fun h ↦
          (Finset.mem_erase.mp hi).1 (Fin.ext h); omega⟩ : Fin (t - 1)))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi₁).1 (Fin.ext h)
      have h2 : i₂.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi₂).1 (Fin.ext h)
      have hv := congrArg Fin.val heq
      exact Fin.ext (by dsimp at hv; omega)
    · intro j _
      refine ⟨⟨j.1 + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ by
        have := congrArg Fin.val h; simp [i0] at this, Finset.mem_univ _⟩,
        Fin.ext (Nat.add_sub_cancel j.1 1)⟩
    · intro i hi
      have hne : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [headTailEquiv, hne]
  have hpre : (headTailEquiv t ht).symm ⁻¹' (Prod.fst ⁻¹' {a₀}) =
      {x : Fin t → Bool | x ⟨0, ht⟩ = a₀} := by
    ext x; rfl
  have hmap_back : (quarterProductDist (Fin t)).filter {x | x ⟨0, ht⟩ = a₀} h =
      (((quarterProductDist (Fin t)).map (headTailEquiv t ht).symm).filter
        (Prod.fst ⁻¹' {a₀}) (by
          obtain ⟨x, hx, hxs⟩ := h
          exact ⟨(headTailEquiv t ht).symm x, hx,
            (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hxs, rfl⟩⟩)).map (headTailEquiv t ht) := by
    rw [filter_map _ (headTailEquiv t ht).symm _ _ (hpre.symm ▸ h), PMF.map_comp]
    have hid : (headTailEquiv t ht ∘ (headTailEquiv t ht).symm) = id :=
      funext (headTailEquiv t ht).apply_symm_apply
    rw [hid, PMF.map_id]
    congr 1
  have hba : ∃ b ∈ ({a₀} : Set Bool), b ∈ quarterBernoulli.support := by
    refine ⟨a₀, rfl, (PMF.mem_support_iff _ _).mpr ?_⟩
    cases a₀ <;> simp
  have hpure : quarterBernoulli.filter {a₀} hba = PMF.pure a₀ := by
    ext b
    rw [PMF.filter_apply, PMF.pure_apply, ← PMF.toOuterMeasure_apply,
      PMF.toOuterMeasure_apply_singleton]
    by_cases hb : b = a₀
    · subst hb
      rw [Set.indicator_of_mem rfl, ite_eq_left rfl, ENNReal.mul_inv_cancel
        ((PMF.mem_support_iff _ _).mp (by cases b <;> simp)) (PMF.apply_ne_top _ _)]
    · rw [Set.indicator_of_notMem hb, ite_eq_right hb, zero_mul]
  have hcongr : ∀ (p q : PMF (Bool × (Fin (t - 1) → Bool))) (_ : p = q) hp hq,
      p.filter (Prod.fst ⁻¹' {a₀}) hp = q.filter (Prod.fst ⁻¹' {a₀}) hq := by
    rintro p q rfl hp hq; rfl
  have hfilt_pair :
      ((quarterProductDist (Fin t)).map (headTailEquiv t ht).symm).filter (Prod.fst ⁻¹' {a₀})
        (by
          obtain ⟨x, hx, hxs⟩ := h
          exact ⟨(headTailEquiv t ht).symm x, hx,
            (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hxs, rfl⟩⟩) =
      (quarterProductDist (Fin (t - 1))).map (a₀, ·) := by
    have h1 := hcongr _ _ hQ_head
      (by
        obtain ⟨x, hx, hxs⟩ := h
        exact ⟨(headTailEquiv t ht).symm x, hx,
          (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hxs, rfl⟩⟩)
      (by
        obtain ⟨x, hx, hxs⟩ := h
        have hmem : (headTailEquiv t ht).symm x ∈
            ((quarterProductDist (Fin t)).map (headTailEquiv t ht).symm).support :=
          (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hxs, rfl⟩
        rw [hQ_head] at hmem
        exact ⟨(headTailEquiv t ht).symm x, hx, hmem⟩)
    rw [h1, filter_bind_pair _ _ _ _ hba, hpure, PMF.pure_bind]
  rw [hmap_back, hfilt_pair, PMF.map_comp, PMF.map_comp]
  congr 1; funext v
  simp only [Function.comp_apply, parityBool_headTailEquiv]

/-- Total variation distance between `parity(𝒰_{1/4}^k)` and `!parity(𝒰_{1/4}^k)` is `(1/2)^k`. -/
private theorem dist_parity_quarterProduct (k : ℕ) :
    dist ((quarterProductDist (Fin k)).map (fun v ↦ false ^^ parityBool v))
      ((quarterProductDist (Fin k)).map (fun v ↦ true ^^ parityBool v)) =
      (1 / 2 : ℝ) ^ k := by
  classical
  have hmap_apply (b₀ b : Bool) :
      (((quarterProductDist (Fin k)).map (fun v ↦ b₀ ^^ parityBool v)) b).toReal =
        ((quarterProductDist (Fin k)).toOuterMeasure {v | parityBool v = (b₀ ^^ b)}).toReal := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 2; ext v; cases b₀ <;> cases b <;> cases parityBool v <;> simp
  rw [dist_eq, Fintype.sum_bool, hmap_apply false true, hmap_apply true true,
    hmap_apply false false, hmap_apply true false]
  simp only [Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false,
    prob_parityBool_quarterProduct, Fintype.card_fin, ↓reduceIte, Bool.false_eq_true]
  have h1 : |(1 / 2 - (1 / 2 : ℝ) ^ (k + 1)) - (1 / 2 + (1 / 2 : ℝ) ^ (k + 1))| =
      (1 / 2 : ℝ) ^ k := by
    rw [show (1 / 2 - (1 / 2 : ℝ) ^ (k + 1)) - (1 / 2 + (1 / 2 : ℝ) ^ (k + 1)) =
      -((1 / 2 : ℝ) ^ k) by rw [pow_succ]; ring, abs_neg, abs_of_pos (by positivity)]
  have h2 : |(1 / 2 + (1 / 2 : ℝ) ^ (k + 1)) - (1 / 2 - (1 / 2 : ℝ) ^ (k + 1))| =
      (1 / 2 : ℝ) ^ k := by
    rw [show (1 / 2 + (1 / 2 : ℝ) ^ (k + 1)) - (1 / 2 - (1 / 2 : ℝ) ^ (k + 1)) =
      (1 / 2 : ℝ) ^ k by rw [pow_succ]; ring, abs_of_pos (by positivity)]
  rw [h1, h2]; ring

/-- **Lemma 5.4 (`lem:nc0_resample`)**: two coupled `2^{-5t}`-close-to-`𝒰_{1/4}^t` bitstrings
`(A, C)` and `(B, D)` with `A ⊥ (B, D)` and `B ⊥ (A, C)` agree in parity with probability at most
`1 - 2^{-3t}`. -/
theorem lem_nc0_resample {t : ℕ} (ht : 1 ≤ t)
    (μ : PMF (Bool × Bool × (Fin (t - 1) → Bool) × (Fin (t - 1) → Bool)))
    (hIndA : μ.map (fun p ↦ (p.1, (p.2.1, p.2.2.2))) =
      (μ.map Prod.fst).bind fun a ↦ (μ.map fun p ↦ (p.2.1, p.2.2.2)).map (a, ·))
    (hIndB : μ.map (fun p ↦ (p.2.1, (p.1, p.2.2.1))) =
      (μ.map fun p ↦ p.2.1).bind fun b ↦ (μ.map fun p ↦ (p.1, p.2.2.1)).map (b, ·))
    (hEqMarg : μ.map (fun p ↦ (p.1, p.2.2.1)) = μ.map (fun p ↦ (p.2.1, p.2.2.2)))
    (hClose : dist ((μ.map fun p ↦ (p.1, p.2.2.1)).map (headTailEquiv t ht))
      (quarterProductDist (Fin t)) ≤ ((2 : ℝ) ^ (5 * t))⁻¹) :
    (μ.toOuterMeasure {p | (p.1 ^^ parityBool p.2.2.1) = (p.2.1 ^^ parityBool p.2.2.2)}).toReal ≤
      1 - ((2 : ℝ) ^ (3 * t))⁻¹ := by
  classical
  let μA : PMF Bool := μ.map Prod.fst
  let μB : PMF Bool := μ.map fun p ↦ p.2.1
  let μAC : PMF (Bool × (Fin (t - 1) → Bool)) := μ.map fun p ↦ (p.1, p.2.2.1)
  let μBD : PMF (Bool × (Fin (t - 1) → Bool)) := μ.map fun p ↦ (p.2.1, p.2.2.2)
  have hμA_eq_μB : μA = μB := by
    have h1 : μA = μAC.map Prod.fst := by rw [PMF.map_comp]; rfl
    have h2 : μB = μBD.map Prod.fst := by rw [PMF.map_comp]; rfl
    rw [h1, h2]
    dsimp only [μAC, μBD]
    rw [hEqMarg]
  have hAB_ind : μ.map (fun p ↦ (p.1, p.2.1)) = μA.bind fun a ↦ μA.map (a, ·) := by
    have hproj :
        (fun p : Bool × Bool × (Fin (t - 1) → Bool) × (Fin (t - 1) → Bool) ↦ (p.1, p.2.1)) =
        (fun q : Bool × (Bool × (Fin (t - 1) → Bool)) ↦ (q.1, q.2.1)) ∘
        (fun p ↦ (p.1, (p.2.1, p.2.2.2))) := rfl
    rw [hproj, ← PMF.map_comp, hIndA, PMF.map_bind]
    congr 1; funext a
    rw [PMF.map_comp, hμA_eq_μB]
    have hB_eq : μB = (μ.map fun p ↦ (p.2.1, p.2.2.2)).map Prod.fst := by rw [PMF.map_comp]; rfl
    rw [hB_eq, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
  have hA_close : dist μA quarterBernoulli ≤ ((2 : ℝ) ^ (5 * t))⁻¹ := by
    have h1 : μA = (μAC.map (headTailEquiv t ht)).map (fun x ↦ x ⟨0, ht⟩) := by
      dsimp only [μA, μAC]
      rw [PMF.map_comp, PMF.map_comp]
      rfl
    have h2 : quarterBernoulli = (quarterProductDist (Fin t)).map (fun x ↦ x ⟨0, ht⟩) := by
      rw [quarterProductDist_eq_pi]
      have := pi_map_comp_injective (fun _ : Fin t ↦ quarterBernoulli)
        (e := fun _ : Unit ↦ (⟨0, ht⟩ : Fin t)) (fun _ _ _ ↦ rfl)
      have h3 := congrArg (PMF.map fun f : Unit → Bool ↦ f ()) this
      rw [PMF.map_comp] at h3
      have h4 : (pi fun _ : Unit ↦ quarterBernoulli).map (fun f : Unit → Bool ↦ f ()) =
          quarterBernoulli := by
        ext b; rw [PMF.map_apply, tsum_eq_single (fun _ ↦ b)]
        · simp [pi_apply]
        · intro f hf; rw [ite_eq_right]; intro h; apply hf; funext _; exact h.symm
      rw [h4] at h3
      exact h3.symm
    rw [h1, h2]
    exact (dist_map_le _ _ _).trans hClose
  set q : ℝ := (μA true).toReal
  have hq_dist : |q - 1 / 4| ≤ ((2 : ℝ) ^ (5 * t))⁻¹ := by
    have h := abs_toOuterMeasure_toReal_sub_le_dist μA quarterBernoulli {true}
    rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton,
      quarterBernoulli_true, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at h
    exact h.trans hA_close
  have hpow5_le : ((2 : ℝ) ^ (5 * t))⁻¹ ≤ 1 / 32 := by
    have h32 : (32 : ℝ) ≤ (2 : ℝ) ^ (5 * t) := by
      calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
        _ ≤ (2 : ℝ) ^ (5 * t) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [one_div]; exact inv_anti₀ (by norm_num) h32
  have hq_lo : 7 / 32 ≤ q := by linarith [(abs_le.mp hq_dist).1]
  have hq_hi : q ≤ 9 / 32 := by linarith [(abs_le.mp hq_dist).2]
  have hμA_false : (μA false).toReal = 1 - q := by
    have hsum := sum_toReal μA
    rw [Fintype.sum_bool] at hsum
    linarith
  have hprob_pair (a₀ b₀ : Bool) :
      (μ.toOuterMeasure {p | p.1 = a₀ ∧ p.2.1 = b₀}).toReal =
        (μA a₀).toReal * (μA b₀).toReal := by
    have h1 : μ.toOuterMeasure {p | p.1 = a₀ ∧ p.2.1 = b₀} =
        (μ.map fun p ↦ (p.1, p.2.1)) (a₀, b₀) := by
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      congr 1; ext p; simp [Prod.ext_iff]
    rw [h1, hAB_ind, bind_map_prodMk_apply, ENNReal.toReal_mul]
  have hprob_ne : 1 / 4 ≤ (μ.toOuterMeasure {p | p.1 ≠ p.2.1}).toReal := by
    have hsplit : (μ.toOuterMeasure {p | p.1 ≠ p.2.1}).toReal =
        (μ.toOuterMeasure {p | p.1 = false ∧ p.2.1 = true}).toReal +
        (μ.toOuterMeasure {p | p.1 = true ∧ p.2.1 = false}).toReal := by
      rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rcases p with ⟨a, b, c, d⟩; cases a <;> cases b <;> simp
    rw [hsplit, hprob_pair false true, hprob_pair true false, hμA_false]
    nlinarith
  rcases eq_or_lt_of_le ht with rfl | ht2
  · have hsub : {p : Bool × Bool × (Fin (1 - 1) → Bool) × (Fin (1 - 1) → Bool) |
        (p.1 ^^ parityBool p.2.2.1) = (p.2.1 ^^ parityBool p.2.2.2)} = {p | p.1 = p.2.1} := by
      ext p
      have h1 : parityBool p.2.2.1 = false :=
        (parityBool_eq_false_iff _).mpr (by rw [hammingWeight_eq_sum]; simp)
      have h2 : parityBool p.2.2.2 = false :=
        (parityBool_eq_false_iff _).mpr (by rw [hammingWeight_eq_sum]; simp)
      simp [h1, h2]
    rw [hsub]
    have hcompl : ({p : Bool × Bool × (Fin (1 - 1) → Bool) × (Fin (1 - 1) → Bool) | p.1 = p.2.1})ᶜ =
        {p | p.1 ≠ p.2.1} := by ext p; simp
    have hsum := toOuterMeasure_toReal_add_compl μ {p | p.1 = p.2.1}
    rw [hcompl] at hsum
    norm_num at *
    linarith
  · have hbranch (a₀ b₀ : Bool) (hab : a₀ ≠ b₀) :
        (μ.toOuterMeasure ({p | p.1 = a₀ ∧ p.2.1 = b₀} ∩
          {p | (p.1 ^^ parityBool p.2.2.1) = (p.2.1 ^^ parityBool p.2.2.2)})).toReal ≤
        (1 + 11 * ((2 : ℝ) ^ (5 * t))⁻¹ - (1 / 2 : ℝ) ^ (t - 1)) *
          (μ.toOuterMeasure {p | p.1 = a₀ ∧ p.2.1 = b₀}).toReal := by
      have hpos_ab : 0 < (μ.toOuterMeasure {p | p.1 = a₀ ∧ p.2.1 = b₀}).toReal := by
        rw [hprob_pair]
        cases a₀ <;> cases b₀
        · exact absurd rfl hab
        · simp only [hμA_false]; nlinarith
        · simp only [hμA_false]; nlinarith
        · exact absurd rfl hab
      have hab_supp : ∃ p ∈ {p : Bool × Bool × (Fin (t - 1) → Bool) × (Fin (t - 1) → Bool) |
          p.1 = a₀ ∧ p.2.1 = b₀}, p ∈ μ.support :=
        (toOuterMeasure_toReal_pos_iff μ _).mp hpos_ab
      have hmul := congrArg ENNReal.toReal (toOuterMeasure_filter_mul_eq_inter μ
        {p | p.1 = a₀ ∧ p.2.1 = b₀}
        {p | (p.1 ^^ parityBool p.2.2.1) = (p.2.1 ^^ parityBool p.2.2.2)} hab_supp)
      rw [ENNReal.toReal_mul] at hmul
      rw [← hmul]
      refine mul_le_mul_of_nonneg_right ?_ hpos_ab.le
      let μab := μ.filter {p | p.1 = a₀ ∧ p.2.1 = b₀} hab_supp
      let ω : PMF (Bool × Bool) := μab.map fun p ↦
        (p.1 ^^ parityBool p.2.2.1, p.2.1 ^^ parityBool p.2.2.2)
      have hsame_eq : (μab.toOuterMeasure {p | (p.1 ^^ parityBool p.2.2.1) =
            (p.2.1 ^^ parityBool p.2.2.2)}).toReal =
          (ω.toOuterMeasure {q : Bool × Bool | q.1 = q.2}).toReal := by
        rw [PMF.toOuterMeasure_map_apply]; rfl
      rw [hsame_eq]
      have hcoupl := prob_eq_le_one_sub_dist ω rfl rfl
      have hsupp_AC (c₀ : Bool) : ∃ x ∈ {x : Fin t → Bool | x ⟨0, ht⟩ = c₀},
          x ∈ (μAC.map (headTailEquiv t ht)).support := by
        rw [← toOuterMeasure_toReal_pos_iff]
        have heq : ((μAC.map (headTailEquiv t ht)).toOuterMeasure
            {x | x ⟨0, ht⟩ = c₀}).toReal = (μA c₀).toReal := by
          rw [PMF.toOuterMeasure_map_apply]
          have hset : ((headTailEquiv t ht) ⁻¹' {x | x ⟨0, ht⟩ = c₀}) = Prod.fst ⁻¹' {c₀} := by
            ext ⟨b, v⟩; simp [headTailEquiv]
          have hμA_eq : μAC.map Prod.fst = μA := by rw [PMF.map_comp]; rfl
          rw [hset, ← PMF.toOuterMeasure_map_apply, hμA_eq, PMF.toOuterMeasure_apply_singleton]
        rw [heq]
        cases c₀
        · rw [hμA_false]; linarith
        · change 0 < q; linarith
      have hsupp_Q (c₀ : Bool) : ∃ x ∈ {x : Fin t → Bool | x ⟨0, ht⟩ = c₀},
          x ∈ (quarterProductDist (Fin t)).support := by
        refine ⟨fun _ ↦ c₀, rfl, (PMF.mem_support_iff _ _).mpr ?_⟩
        rw [quarterProductDist_eq_pi, pi_apply]
        exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by cases c₀ <;> simp
      have hfilt_set_eq : ∀ {α : Type} (ν : PMF α) (s₁ s₂ : Set α) (_ : s₁ = s₂) h₁ h₂,
          ν.filter s₁ h₁ = ν.filter s₂ h₂ := by
        rintro _ ν _ _ rfl _ _; rfl
      have hmarg1 : ω.map Prod.fst =
          (((μAC.map (headTailEquiv t ht)).filter {x | x ⟨0, ht⟩ = a₀} (hsupp_AC a₀)).map
            parityBool) := by
        have hsupp_B : ∃ q ∈ ({b₀} : Set Bool) ×ˢ {ac : Bool × (Fin (t - 1) → Bool) | ac.1 = a₀},
            q ∈ (μ.map fun p ↦ (p.2.1, (p.1, p.2.2.1))).support := by
          obtain ⟨p, hp, hps⟩ := hab_supp
          exact ⟨(p.2.1, (p.1, p.2.2.1)), ⟨hp.2, hp.1⟩,
            (PMF.mem_support_map_iff _ _ _).mpr ⟨p, hps, rfl⟩⟩
        have hB_filt :
            (μab.map fun p ↦ (p.2.1, (p.1, p.2.2.1))) =
              (μ.map fun p ↦ (p.2.1, (p.1, p.2.2.1))).filter
                (({b₀} : Set Bool) ×ˢ {ac : Bool × (Fin (t - 1) → Bool) | ac.1 = a₀}) hsupp_B := by
          have hpre : (fun p : Bool × Bool × (Fin (t - 1) → Bool) × (Fin (t - 1) → Bool) ↦
              (p.2.1, (p.1, p.2.2.1))) ⁻¹'
              (({b₀} : Set Bool) ×ˢ {ac : Bool × (Fin (t - 1) → Bool) | ac.1 = a₀}) =
              {p | p.1 = a₀ ∧ p.2.1 = b₀} := by
            ext ⟨a, b, c, d⟩; simp [and_comm]
          rw [filter_map μ (fun p ↦ (p.2.1, (p.1, p.2.2.1))) _ _ (hpre.symm ▸ hab_supp)]
          exact congrArg (PMF.map _) (hfilt_set_eq μ {p | p.1 = a₀ ∧ p.2.1 = b₀} _ hpre.symm _ _)
        have hcongr : ∀ (p q : PMF (Bool × (Bool × (Fin (t - 1) → Bool)))) (_ : p = q) hp hq,
            p.filter (({b₀} : Set Bool) ×ˢ {ac | ac.1 = a₀}) hp =
            q.filter (({b₀} : Set Bool) ×ˢ {ac | ac.1 = a₀}) hq := by
          rintro p q rfl hp hq; rfl
        have hAC_supp' : ∃ ac ∈ {ac : Bool × (Fin (t - 1) → Bool) | ac.1 = a₀},
            ac ∈ μAC.support := by
          obtain ⟨p, hp, hps⟩ := hab_supp
          exact ⟨(p.1, p.2.2.1), hp.1, (PMF.mem_support_map_iff _ _ _).mpr ⟨p, hps, rfl⟩⟩
        have h_snd : (μab.map fun p ↦ (p.1, p.2.2.1)) = μAC.filter {ac | ac.1 = a₀} hAC_supp' := by
          have hcomp : (fun p : Bool × Bool × (Fin (t - 1) → Bool) × (Fin (t - 1) → Bool) ↦
              (p.1, p.2.2.1)) = Prod.snd ∘ fun p ↦ (p.2.1, (p.1, p.2.2.1)) := rfl
          rw [hcomp, ← PMF.map_comp, hB_filt]
          have hrew := hcongr _ _ hIndB hsupp_B (by rwa [← hIndB])
          rw [hrew]
          exact map_snd_filter_bind_pair_prod _ _ _ _ _ hAC_supp'
        rw [filter_map μAC (headTailEquiv t ht) _ _ (by
          obtain ⟨ac, hac, hacs⟩ := hAC_supp'
          exact ⟨ac, by simpa [headTailEquiv] using hac, hacs⟩), PMF.map_comp]
        have hpre_ac : (headTailEquiv t ht ⁻¹' {x | x ⟨0, ht⟩ = a₀}) =
            {ac : Bool × (Fin (t - 1) → Bool) | ac.1 = a₀} := by
          ext ⟨b, v⟩; simp [headTailEquiv]
        have hfilt_eq : μAC.filter (headTailEquiv t ht ⁻¹' {x | x ⟨0, ht⟩ = a₀})
            (by obtain ⟨ac, hac, hacs⟩ := hAC_supp'
                exact ⟨ac, by simpa [headTailEquiv] using hac, hacs⟩) =
            μAC.filter {ac | ac.1 = a₀} hAC_supp' :=
          hfilt_set_eq μAC _ _ hpre_ac _ _
        rw [hfilt_eq, ← h_snd, PMF.map_comp, PMF.map_comp]
        congr 1; funext p; simp only [Function.comp_apply, parityBool_headTailEquiv]
      have hmarg2 : ω.map Prod.snd =
          (((μAC.map (headTailEquiv t ht)).filter {x | x ⟨0, ht⟩ = b₀} (hsupp_AC b₀)).map
            parityBool) := by
        have hsupp_A : ∃ q ∈ ({a₀} : Set Bool) ×ˢ {bd : Bool × (Fin (t - 1) → Bool) | bd.1 = b₀},
            q ∈ (μ.map fun p ↦ (p.1, (p.2.1, p.2.2.2))).support := by
          obtain ⟨p, hp, hps⟩ := hab_supp
          exact ⟨(p.1, (p.2.1, p.2.2.2)), ⟨hp.1, hp.2⟩,
            (PMF.mem_support_map_iff _ _ _).mpr ⟨p, hps, rfl⟩⟩
        have hA_filt :
            (μab.map fun p ↦ (p.1, (p.2.1, p.2.2.2))) =
              (μ.map fun p ↦ (p.1, (p.2.1, p.2.2.2))).filter
                (({a₀} : Set Bool) ×ˢ {bd : Bool × (Fin (t - 1) → Bool) | bd.1 = b₀}) hsupp_A := by
          have hpre : (fun p : Bool × Bool × (Fin (t - 1) → Bool) × (Fin (t - 1) → Bool) ↦
              (p.1, (p.2.1, p.2.2.2))) ⁻¹'
              (({a₀} : Set Bool) ×ˢ {bd : Bool × (Fin (t - 1) → Bool) | bd.1 = b₀}) =
              {p | p.1 = a₀ ∧ p.2.1 = b₀} := by
            ext ⟨a, b, c, d⟩; simp
          rw [filter_map μ (fun p ↦ (p.1, (p.2.1, p.2.2.2))) _ _ (hpre.symm ▸ hab_supp)]
          exact congrArg (PMF.map _) (hfilt_set_eq μ {p | p.1 = a₀ ∧ p.2.1 = b₀} _ hpre.symm _ _)
        have hcongr : ∀ (p q : PMF (Bool × (Bool × (Fin (t - 1) → Bool)))) (_ : p = q) hp hq,
            p.filter (({a₀} : Set Bool) ×ˢ {bd | bd.1 = b₀}) hp =
            q.filter (({a₀} : Set Bool) ×ˢ {bd | bd.1 = b₀}) hq := by
          rintro p q rfl hp hq; rfl
        have hBD_supp' : ∃ bd ∈ {bd : Bool × (Fin (t - 1) → Bool) | bd.1 = b₀},
            bd ∈ μBD.support := by
          obtain ⟨p, hp, hps⟩ := hab_supp
          exact ⟨(p.2.1, p.2.2.2), hp.2, (PMF.mem_support_map_iff _ _ _).mpr ⟨p, hps, rfl⟩⟩
        have h_snd : (μab.map fun p ↦ (p.2.1, p.2.2.2)) =
            μBD.filter {bd | bd.1 = b₀} hBD_supp' := by
          have hcomp : (fun p : Bool × Bool × (Fin (t - 1) → Bool) × (Fin (t - 1) → Bool) ↦
              (p.2.1, p.2.2.2)) = Prod.snd ∘ fun p ↦ (p.1, (p.2.1, p.2.2.2)) := rfl
          rw [hcomp, ← PMF.map_comp, hA_filt]
          have hrew := hcongr _ _ hIndA hsupp_A (by rwa [← hIndA])
          rw [hrew]
          exact map_snd_filter_bind_pair_prod _ _ _ _ _ hBD_supp'
        rw [filter_map μAC (headTailEquiv t ht) _ _ (by
          obtain ⟨bd, hbd, hbds⟩ := hBD_supp'
          dsimp only [μAC, μBD] at hbds ⊢
          rw [← hEqMarg] at hbds
          exact ⟨bd, by simpa [headTailEquiv] using hbd, hbds⟩), PMF.map_comp]
        have hfilt_eq : μAC.filter (headTailEquiv t ht ⁻¹' {x | x ⟨0, ht⟩ = b₀})
            (by obtain ⟨bd, hbd, hbds⟩ := hBD_supp'
                dsimp only [μAC, μBD] at hbds ⊢; rw [← hEqMarg] at hbds
                exact ⟨bd, by simpa [headTailEquiv] using hbd, hbds⟩) =
            μBD.filter {bd | bd.1 = b₀} hBD_supp' := by
          have hcongr2 : ∀ (p q : PMF (Bool × (Fin (t - 1) → Bool))) (_ : p = q)
              (s₁ s₂ : Set _) (_ : s₁ = s₂) hp hq, p.filter s₁ hp = q.filter s₂ hq := by
            rintro p q rfl s₁ s₂ rfl hp hq; rfl
          exact hcongr2 μAC μBD hEqMarg _ _ (by ext ⟨b, v⟩; simp [headTailEquiv]) _ _
        rw [hfilt_eq, ← h_snd, PMF.map_comp, PMF.map_comp]
        congr 1; funext p; simp only [Function.comp_apply, parityBool_headTailEquiv]
      have hQ_prob (c₀ : Bool) :
          ((quarterProductDist (Fin t)).toOuterMeasure {x | x ⟨0, ht⟩ = c₀}).toReal =
            if c₀ then (1 / 4 : ℝ) else 3 / 4 := by
        have h1 : (quarterProductDist (Fin t)).toOuterMeasure {x | x ⟨0, ht⟩ = c₀} =
            quarterBernoulli c₀ := by
          have hmarg : (quarterProductDist (Fin t)).map (fun x ↦ x ⟨0, ht⟩) = quarterBernoulli := by
            rw [quarterProductDist_eq_pi]
            have := pi_map_comp_injective (fun _ : Fin t ↦ quarterBernoulli)
              (e := fun _ : Unit ↦ (⟨0, ht⟩ : Fin t)) (fun _ _ _ ↦ rfl)
            have h3 := congrArg (PMF.map fun f : Unit → Bool ↦ f ()) this
            rw [PMF.map_comp] at h3
            have h4 : (pi fun _ : Unit ↦ quarterBernoulli).map (fun f : Unit → Bool ↦ f ()) =
                quarterBernoulli := by
              ext b; rw [PMF.map_apply, tsum_eq_single (fun _ ↦ b)]
              · simp [pi_apply]
              · intro f hf; rw [ite_eq_right]; intro h; apply hf; funext _; exact h.symm
            rw [h4] at h3
            exact h3
          rw [← hmarg, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
          rfl
        rw [h1]
        cases c₀
        · rw [quarterBernoulli_false, ENNReal.toReal_div, ENNReal.toReal_ofNat,
            ENNReal.toReal_ofNat]; simp
        · rw [quarterBernoulli_true, ENNReal.toReal_div, ENNReal.toReal_one,
            ENNReal.toReal_ofNat]; simp
      have hD_dist (c₀ : Bool) :
          dist (((μAC.map (headTailEquiv t ht)).filter {x | x ⟨0, ht⟩ = c₀} (hsupp_AC c₀)).map
            parityBool)
            (((quarterProductDist (Fin t)).filter {x | x ⟨0, ht⟩ = c₀} (hsupp_Q c₀)).map
              parityBool) ≤
            (if c₀ then (8 : ℝ) else 3) * ((2 : ℝ) ^ (5 * t))⁻¹ := by
        have hle := tvDist_map_filter_le (μAC.map (headTailEquiv t ht))
          (quarterProductDist (Fin t)) {x | x ⟨0, ht⟩ = c₀} (hsupp_AC c₀) (hsupp_Q c₀)
          parityBool hClose
        rw [hQ_prob c₀] at hle
        cases c₀ <;> simp only [↓reduceIte, Bool.false_eq_true] at hle ⊢
        · have : (0 : ℝ) ≤ ((2 : ℝ) ^ (5 * t))⁻¹ := by positivity
          linarith
        · linarith
      have hD01 :
          dist (((quarterProductDist (Fin t)).filter {x | x ⟨0, ht⟩ = a₀} (hsupp_Q a₀)).map
              parityBool)
            (((quarterProductDist (Fin t)).filter {x | x ⟨0, ht⟩ = b₀} (hsupp_Q b₀)).map
              parityBool) = (1 / 2 : ℝ) ^ (t - 1) := by
        rw [filter_quarterProduct_map_parity t ht a₀ (hsupp_Q a₀),
          filter_quarterProduct_map_parity t ht b₀ (hsupp_Q b₀)]
        cases a₀ <;> cases b₀
        · exact absurd rfl hab
        · exact dist_parity_quarterProduct (t - 1)
        · rw [dist_comm]; exact dist_parity_quarterProduct (t - 1)
        · exact absurd rfl hab
      have hsum_coeff : (if a₀ then (8 : ℝ) else 3) + (if b₀ then (8 : ℝ) else 3) = 11 := by
        cases a₀ <;> cases b₀ <;> simp_all <;> norm_num
      have htri : (1 / 2 : ℝ) ^ (t - 1) - 11 * ((2 : ℝ) ^ (5 * t))⁻¹ ≤
          dist (ω.map Prod.fst) (ω.map Prod.snd) := by
        rw [hmarg1, hmarg2]
        let Pa := ((μAC.map (headTailEquiv t ht)).filter {x | x ⟨0, ht⟩ = a₀} (hsupp_AC a₀)).map
          parityBool
        let Pb := ((μAC.map (headTailEquiv t ht)).filter {x | x ⟨0, ht⟩ = b₀} (hsupp_AC b₀)).map
          parityBool
        let Qa := ((quarterProductDist (Fin t)).filter {x | x ⟨0, ht⟩ = a₀} (hsupp_Q a₀)).map
          parityBool
        let Qb := ((quarterProductDist (Fin t)).filter {x | x ⟨0, ht⟩ = b₀} (hsupp_Q b₀)).map
          parityBool
        have h1 : dist Qa Qb ≤ dist Qa Pa + dist Pa Qb := dist_triangle Qa Pa Qb
        have h2 : dist Pa Qb ≤ dist Pa Pb + dist Pb Qb := dist_triangle Pa Pb Qb
        have hd1 : dist Qa Pa ≤ (if a₀ then (8 : ℝ) else 3) * ((2 : ℝ) ^ (5 * t))⁻¹ := by
          rw [dist_comm]; exact hD_dist a₀
        have hd2 : dist Pb Qb ≤ (if b₀ then (8 : ℝ) else 3) * ((2 : ℝ) ^ (5 * t))⁻¹ := hD_dist b₀
        have hadd : dist Qa Pa + dist Pb Qb ≤ 11 * ((2 : ℝ) ^ (5 * t))⁻¹ := by
          rw [← hsum_coeff, add_mul]; linarith
        have h01 : dist Qa Qb = (1 / 2 : ℝ) ^ (t - 1) := hD01
        change (1 / 2 : ℝ) ^ (t - 1) - 11 * ((2 : ℝ) ^ (5 * t))⁻¹ ≤ dist Pa Pb
        linarith
      linarith
    have htotal :
        (μ.toOuterMeasure
          {p | (p.1 ^^ parityBool p.2.2.1) = (p.2.1 ^^ parityBool p.2.2.2)}).toReal ≤
        (μ.toOuterMeasure {p | p.1 = p.2.1}).toReal +
        (μ.toOuterMeasure ({p | p.1 = false ∧ p.2.1 = true} ∩
          {p | (p.1 ^^ parityBool p.2.2.1) = (p.2.1 ^^ parityBool p.2.2.2)})).toReal +
        (μ.toOuterMeasure ({p | p.1 = true ∧ p.2.1 = false} ∩
          {p | (p.1 ^^ parityBool p.2.2.1) = (p.2.1 ^^ parityBool p.2.2.2)})).toReal := by
      simp only [toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rcases p with ⟨a, b, c, d⟩
      cases a <;> cases b
      · simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Bool.false_xor, Bool.false_eq_true,
          and_false, false_and, ↓reduceIte, add_zero]
        split_ifs
        · exact le_rfl
        · exact ENNReal.toReal_nonneg
      · by_cases h : (false ^^ parityBool c) = (true ^^ parityBool d) <;> simp [h]
      · by_cases h : (true ^^ parityBool c) = (false ^^ parityBool d) <;> simp [h]
      · simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Bool.true_xor, Bool.true_eq_false,
          and_false, false_and, ↓reduceIte, add_zero]
        split_ifs
        · exact le_rfl
        · exact ENNReal.toReal_nonneg
    have h01 := hbranch false true Bool.false_ne_true
    have h10 := hbranch true false Bool.false_ne_true.symm
    have hne_sum :
        (μ.toOuterMeasure {p | p.1 = false ∧ p.2.1 = true}).toReal +
        (μ.toOuterMeasure {p | p.1 = true ∧ p.2.1 = false}).toReal =
          (μ.toOuterMeasure {p | p.1 ≠ p.2.1}).toReal := by
      simp only [toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rcases p with ⟨a, b, c, d⟩; cases a <;> cases b <;> simp
    have hcompl : ({p : Bool × Bool × (Fin (t - 1) → Bool) × (Fin (t - 1) → Bool) | p.1 = p.2.1})ᶜ =
        {p | p.1 ≠ p.2.1} := by ext p; simp
    have hsum1 := toOuterMeasure_toReal_add_compl μ {p | p.1 = p.2.1}
    rw [hcompl] at hsum1
    have hgap : ((2 : ℝ) ^ (t : ℕ))⁻¹ ≤ (1 / 2 : ℝ) ^ (t - 1) - 11 * ((2 : ℝ) ^ (5 * t))⁻¹ := by
      have h1 : (1 / 2 : ℝ) ^ (t - 1) = 2 * ((2 : ℝ) ^ t)⁻¹ := by
        rw [one_div_pow]
        have ht1 : t = (t - 1) + 1 := by omega
        conv_rhs => rw [ht1, pow_succ]
        field_simp
      have h11 : 11 * ((2 : ℝ) ^ (5 * t))⁻¹ ≤ ((2 : ℝ) ^ t)⁻¹ := by
        have hpow : (11 : ℝ) * (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (5 * t) := by
          have h16 : (11 : ℝ) ≤ (2 : ℝ) ^ (4 * t) := by
            calc (11 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
              _ ≤ (2 : ℝ) ^ (4 * t) := pow_le_pow_right₀ (by norm_num) (by omega)
          calc (11 : ℝ) * (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (4 * t) * (2 : ℝ) ^ t := by gcongr
            _ = (2 : ℝ) ^ (5 * t) := by rw [← pow_add]; congr 1; omega
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
          le_div_iff₀ (by positivity)]
        linarith
      linarith
    have hprod_ge : ((2 : ℝ) ^ (3 * t))⁻¹ ≤
        (μ.toOuterMeasure {p | p.1 ≠ p.2.1}).toReal *
          ((1 / 2 : ℝ) ^ (t - 1) - 11 * ((2 : ℝ) ^ (5 * t))⁻¹) := by
      have h3t : ((2 : ℝ) ^ (3 * t))⁻¹ ≤ (1 / 4 : ℝ) * ((2 : ℝ) ^ t)⁻¹ := by
        rw [show (1 / 4 : ℝ) * ((2 : ℝ) ^ t)⁻¹ = ((2 : ℝ) ^ (t + 2))⁻¹ by
          rw [pow_add]; norm_num]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      exact h3t.trans (mul_le_mul hprob_ne hgap (by positivity) (by positivity))
    have hsum_br :
        (μ.toOuterMeasure ({p | p.1 = false ∧ p.2.1 = true} ∩
          {p | (p.1 ^^ parityBool p.2.2.1) = (p.2.1 ^^ parityBool p.2.2.2)})).toReal +
        (μ.toOuterMeasure ({p | p.1 = true ∧ p.2.1 = false} ∩
          {p | (p.1 ^^ parityBool p.2.2.1) = (p.2.1 ^^ parityBool p.2.2.2)})).toReal ≤
        (μ.toOuterMeasure {p | p.1 ≠ p.2.1}).toReal -
          (μ.toOuterMeasure {p | p.1 ≠ p.2.1}).toReal *
            ((1 / 2 : ℝ) ^ (t - 1) - 11 * ((2 : ℝ) ^ (5 * t))⁻¹) := by
      have h1 : (1 + 11 * ((2 : ℝ) ^ (5 * t))⁻¹ - (1 / 2 : ℝ) ^ (t - 1)) *
            (μ.toOuterMeasure {p | p.1 ≠ p.2.1}).toReal =
          (μ.toOuterMeasure {p | p.1 ≠ p.2.1}).toReal -
            (μ.toOuterMeasure {p | p.1 ≠ p.2.1}).toReal *
              ((1 / 2 : ℝ) ^ (t - 1) - 11 * ((2 : ℝ) ^ (5 * t))⁻¹) := by ring
      rw [← h1, ← hne_sum, mul_add]
      linarith
    linarith

/-! ### Claim 5.5 (`clm:nc0_single_decay`): Phase Decay Modulo 4 -/

/-- **Claim 5.5 (`clm:nc0_single_decay`)**: if `Pr[A ≡ r (mod 4)] ≤ 1 - η` for all `r ∈ {0,1,2,3}`,
then `‖𝔼[i^A]‖ ≤ 1 - η / 4`. -/
theorem clm_nc0_single_decay {α : Type*} [Fintype α] (μ : PMF α) (A : α → ℕ) {η : ℝ}
    (hmax : ∀ r : Fin 4, (μ.toOuterMeasure {a | A a % 4 = r.1}).toReal ≤ 1 - η) :
    ‖expectComplex μ (fun a ↦ Complex.I ^ (A a))‖ ≤ 1 - η / 4 := by
  classical
  by_cases hη0 : η < 0
  · calc ‖expectComplex μ (fun a ↦ Complex.I ^ (A a))‖
        ≤ expectReal μ (fun a ↦ ‖Complex.I ^ (A a)‖) := norm_expectComplex_le μ _
      _ = expectReal μ (fun _ ↦ 1) := by simp
      _ = 1 := expectReal_const μ 1
      _ ≤ 1 - η / 4 := by linarith
  · push Not at hη0
    let p : Fin 4 → ℝ := fun r ↦ (μ.toOuterMeasure {a | A a % 4 = r.1}).toReal
    have hp_nn (r : Fin 4) : 0 ≤ p r := ENNReal.toReal_nonneg
    have hp_le (r : Fin 4) : p r ≤ 1 - η := hmax r
    have hp_sum : p 0 + p 1 + p 2 + p 3 = 1 := by
      have hsum : ∑ r : Fin 4, p r = 1 := by
        simp only [p, toOuterMeasure_apply_toReal]
        rw [Finset.sum_comm]
        trans ∑ a : α, (μ a).toReal
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_eq_single ⟨A a % 4, Nat.mod_lt _ (by decide)⟩]
          · simp
          · intro r _ hr
            rw [ite_eq_right]
            intro h
            exact hr (Fin.ext (Eq.symm h))
          · intro h; exact absurd (Finset.mem_univ _) h
        · exact sum_toReal μ
      simpa [Fin.sum_univ_four, add_assoc] using hsum
    have hη_le : η ≤ 3 / 4 := by linarith [hp_le 0, hp_le 1, hp_le 2, hp_le 3]
    have hexp_eq : expectComplex μ (fun a ↦ Complex.I ^ (A a)) =
        (((p 0 - p 2 : ℝ) : ℂ) + ((p 1 - p 3 : ℝ) : ℂ) * Complex.I) := by
      have hImod (k : ℕ) : Complex.I ^ k =
          if k % 4 = 0 then 1
          else if k % 4 = 1 then Complex.I
          else if k % 4 = 2 then -1
          else -Complex.I := by
        have hdiv : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
        conv_lhs => rw [hdiv, pow_add, pow_mul, show Complex.I ^ 4 = 1 by
          rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Complex.I_sq]; norm_num, one_pow, one_mul]
        have hlt : k % 4 < 4 := Nat.mod_lt k (by decide)
        interval_cases (k % 4) <;> norm_num [pow_succ, Complex.I_sq]
      rw [expectComplex_eq]
      simp_rw [hImod]
      simp only [p, toOuterMeasure_apply_toReal, Complex.ofReal_sub, Complex.ofReal_sum,
        Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hlt : A a % 4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases hmod : (A a % 4) <;> simp [hmod]
    have hnorm_sq : ‖expectComplex μ (fun a ↦ Complex.I ^ (A a))‖ ^ 2 =
        (p 0 - p 2) ^ 2 + (p 1 - p 3) ^ 2 := by
      rw [hexp_eq, Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    set u : ℝ := max (p 0) (p 2)
    set v : ℝ := max (p 1) (p 3)
    have hu_nn : 0 ≤ u := le_max_of_le_left (hp_nn 0)
    have hv_nn : 0 ≤ v := le_max_of_le_left (hp_nn 1)
    have hu_le : u ≤ 1 - η := max_le (hp_le 0) (hp_le 2)
    have hv_le : v ≤ 1 - η := max_le (hp_le 1) (hp_le 3)
    have huv_sum : u + v ≤ 1 := by
      have : u ≤ p 0 + p 2 := max_le (by linarith [hp_nn 2]) (by linarith [hp_nn 0])
      have : v ≤ p 1 + p 3 := max_le (by linarith [hp_nn 3]) (by linarith [hp_nn 1])
      linarith
    have hsq1 : (p 0 - p 2) ^ 2 ≤ u ^ 2 := by
      nlinarith [le_max_left (p 0) (p 2), le_max_right (p 0) (p 2), hp_nn 0, hp_nn 2]
    have hsq2 : (p 1 - p 3) ^ 2 ≤ v ^ 2 := by
      nlinarith [le_max_left (p 1) (p 3), le_max_right (p 1) (p 3), hp_nn 1, hp_nn 3]
    have huv_sq : u ^ 2 + v ^ 2 ≤ (1 - η) ^ 2 + η ^ 2 := by
      by_cases h1 : u ≤ 1 / 2 ∧ v ≤ 1 / 2
      · nlinarith [sq_nonneg (η - 1 / 2), h1.1, h1.2, hu_nn, hv_nn]
      · push Not at h1
        by_cases hu_half : 1 / 2 ≤ u
        · have : v ^ 2 ≤ (1 - u) ^ 2 := by nlinarith
          nlinarith
        · have : 1 / 2 ≤ v := by linarith [h1 (by linarith)]
          have : u ^ 2 ≤ (1 - v) ^ 2 := by nlinarith
          nlinarith
    have hnorm_le_sq : ‖expectComplex μ (fun a ↦ Complex.I ^ (A a))‖ ^ 2 ≤ (1 - η / 4) ^ 2 := by
      nlinarith [hnorm_sq, hsq1, hsq2, huv_sq]
    nlinarith [norm_nonneg (expectComplex μ (fun a ↦ Complex.I ^ (A a)))]

end Papers.arxiv_2510_07808

