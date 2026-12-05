module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Dimitris
   Fotakis, Panagiotis Patsilinakos, Michalis Xefteris, "Polynomial Time Learning-Augmented
   Algorithms for NP-hard Permutation Problems", arXiv:2502.00841,
   https://arxiv.org/abs/2502.00841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00841.Defs
public import Papers.arxiv_2502_00841.Examples
public import Papers.arxiv_2502_00841.HardnessPermClique
public import CslibFrontier.Computability.Complexity.FineGrained.GraphProblems
public import CslibFrontier.Computability.Complexity.Problems.FeedbackArcSet
public import Mathlib.Order.Filter.AtTopBot.Defs

import Papers.arxiv_2502_00841.BravermanMosselAlgDefs
import CslibFrontier.Computability.Complexity.FineGrained.Reduction
import CslibFrontier.Computability.Complexity.Problems.FeedbackVertexSet
import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Complexity.Problems.Graph.DirectedCycle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2: Tightness of `O(log n)` Position Enhancement (`prop:hardloc` & Remarks)

This module formalizes Section 4.2 (`sec:hardness`, Proposition 3 and the Section 4.2 remarks on
Minimum Linear Arrangement and `1|prec|∑ C_j`) of Bampis et al.,
*Polynomial Time Learning-Augmented Algorithms for NP-hard Permutation Problems*
(`arXiv:2502.00841`):

- **Proposition 3 (`prop:hardloc`, Maximum Acyclic Subgraph)**:
  - Linear-vertex polynomial-time reduction `VertexCover → FeedbackVertexSet → FeedbackArcSet →
    MaxAcyclicSubgraph` (`vcToMAS`), reusing `CslibFrontier`'s Karp reductions.
  - Isolated-vertex padding (`padMAS`) showing that for any unbounded function `f : ℕ → ℝ`
    (`Filter.Tendsto f atTop atTop`, in particular any unbounded monotone function), a
    polynomial-time algorithm for `f(n) log₂ n`-Position-Enhanced Maximum Acyclic Subgraph yields
    a `2^{o(|V| + |E|)}`-time algorithm for `VertexCover`, impossible under `ETH`.
- **Section 4.2 Remarks**:
  - Structural padding lemmas for Minimum Linear Arrangement (`padMLA_spec`, adding isolated
    vertices) and `1|prec|∑ C_j` (`padCompletionTime_spec`, prepending zero-processing-time dummy
    jobs).

(Proposition 4 for TSP lives in `Papers.arxiv_2502_00841.HardnessTSP`.)

## Main definitions

- `Papers.arxiv_2502_00841.MaxAcyclicInstance`, `encMaxAcyclic`, `MaxAcyclicSubgraph`,
  `PromiseMAS`, `padMAS`, `fasToMAS`, `vcToMAS`.
- `Papers.arxiv_2502_00841.extendPermId`, `restrictPerm`, `shiftPermId`, `restrictShiftPerm`.
- `Papers.arxiv_2502_00841.padGraphMLA`.

## Main results

- `Papers.arxiv_2502_00841.decidableInSubexpTime_vertexCover_of_posEnhancedMAS`
- `Papers.arxiv_2502_00841.prop_hardloc` & `prop_hardloc_monotone`: Proposition 3.
- `Papers.arxiv_2502_00841.padMLA_spec` & `padCompletionTime_spec`: Section 4.2 remark.
- `Papers.arxiv_2502_00841.nondegenerate_witness_maxAcyclic`: `n = 4` non-degenerate witness.
-/

public section

namespace Papers.arxiv_2502_00841

open Cslib.Complexity Turing.MultiTapeTM Filter

/-! ### Local Helpers for Permutations, Tendsto, and Cartesian Products -/

/-- Cartesian product of two lists. -/
private def listProdTight {α β : Type} (l₁ : List α) (l₂ : List β) : List (α × β) :=
  l₁.flatMap fun a ↦ l₂.map fun b ↦ (a, b)

private theorem mem_listProdTight {α β : Type} {l₁ : List α} {l₂ : List β} {p : α × β} :
    p ∈ listProdTight l₁ l₂ ↔ p.1 ∈ l₁ ∧ p.2 ∈ l₂ := by
  rcases p with ⟨a, b⟩
  simp [listProdTight]

private theorem computableInPolyTime_listProdTight {α β : Type}
    (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    ComputableInPolyTime (fun p : List α × List β ↦ listProdTight p.1 p.2)
      (encPair (encList encA) (encList encB)) (encList (encPair encA encB)) := by
  unfold listProdTight
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.fst (encList encA) (encList encB)) ?_
  refine ComputableInPolyTime.mapWithInput
    ((ComputableInPolyTime.snd (encList encA) (encList encB)).comp
      (ComputableInPolyTime.fst _ _)) ?_
  exact ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
    (ComputableInPolyTime.snd _ _)

/-- Any monotone unbounded function `f : ℕ → ℝ` satisfies `Tendsto f atTop atTop`. -/
theorem tendsto_atTop_of_monotone_unbounded {f : ℕ → ℝ} (hmono : Monotone f)
    (hunb : ∀ B : ℝ, ∃ n : ℕ, B ≤ f n) : Tendsto f atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨n₀, hn₀⟩ := hunb B
  exact ⟨n₀, fun n hn ↦ hn₀.trans (hmono hn)⟩

/-- Given `Tendsto f atTop atTop` and `M ≥ 1`, there exists `c₀ ≥ 1` such that for every `n : ℕ`,
`N = 2 ^ (n / M + c₀)` satisfies `n ≤ N` and `(n : ℝ) ≤ f N * Real.logb 2 N`. -/
theorem exists_pad_offset_of_tendsto {f : ℕ → ℝ} (hf : Tendsto f atTop atTop)
    {M : ℕ} (hM : 0 < M) :
    ∃ c₀ : ℕ, 1 ≤ c₀ ∧ ∀ n : ℕ,
      let N := 2 ^ (n / M + c₀)
      n ≤ N ∧ (n : ℝ) ≤ f N * Real.logb 2 (N : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := (tendsto_atTop_atTop.mp hf) (M : ℝ)
  set c₀ : ℕ := max (Nat.clog 2 (max N₀ 2)) (2 * M) + 1
  have hc_clog : Nat.clog 2 (max N₀ 2) ≤ c₀ :=
    (le_max_left _ _).trans (Nat.le_succ _)
  have hc_2M : 2 * M + 1 ≤ c₀ :=
    Nat.add_le_add_right (le_max_right _ _) 1
  refine ⟨c₀, by omega, fun n ↦ ?_⟩
  set ν : ℕ := n / M + c₀
  set N : ℕ := 2 ^ ν
  have hN_ge_N0 : N₀ ≤ N := by
    have h1 : max N₀ 2 ≤ 2 ^ Nat.clog 2 (max N₀ 2) := Nat.le_pow_clog Nat.one_lt_two _
    have h2 : 2 ^ Nat.clog 2 (max N₀ 2) ≤ 2 ^ ν :=
      Nat.pow_le_pow_right (by decide) (hc_clog.trans (Nat.le_add_left c₀ (n / M)))
    exact (le_max_left N₀ 2).trans (h1.trans h2)
  have hfN : (M : ℝ) ≤ f N := hN₀ N hN_ge_N0
  have hlogb : Real.logb 2 (N : ℝ) = (ν : ℝ) := by
    dsimp only [N]
    push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have hMn : n ≤ M * ν := by
    have hdiv : n < M * (n / M + 1) := by
      have h1 := Nat.div_add_mod n M
      have h2 := Nat.mod_lt n hM
      nlinarith
    have hmul : M * (n / M + 1) ≤ M * (n / M + c₀) := Nat.mul_le_mul_left M (by omega)
    dsimp only [ν]
    omega
  have hn_le_N : n ≤ N := by
    have h2m : M ≤ 2 ^ (2 * M) := by
      have h1 : M < 2 ^ M := Nat.lt_two_pow_self
      have h2 : 2 ^ M ≤ 2 ^ (2 * M) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h2q : n / M + 1 ≤ 2 ^ (n / M + 1) := Nat.le_of_lt Nat.lt_two_pow_self
    have hdiv : n ≤ M * (n / M + 1) := by
      have h1 := Nat.div_add_mod n M
      have h2 := Nat.mod_lt n hM
      nlinarith
    calc n ≤ M * (n / M + 1) := hdiv
      _ ≤ 2 ^ (2 * M) * 2 ^ (n / M + 1) := Nat.mul_le_mul h2m h2q
      _ = 2 ^ (2 * M + (n / M + 1)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ ν := Nat.pow_le_pow_right (by omega) (by dsimp only [ν]; omega)
  refine ⟨hn_le_N, ?_⟩
  rw [hlogb]
  have hMnR : (n : ℝ) ≤ (M : ℝ) * (ν : ℝ) := by exact_mod_cast hMn
  exact hMnR.trans (mul_le_mul_of_nonneg_right hfN (Nat.cast_nonneg ν))

/-- Extending a permutation `σ` of `Fin n` by the identity on `[n, N)` (`n ≤ N`). -/
noncomputable def extendPermId {n N : ℕ} (h : n ≤ N) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin N) :=
  let f : Fin N → Fin N := fun r ↦
    if hr : r.val < n then ⟨(σ ⟨r.val, hr⟩).val, by omega⟩ else r
  Equiv.ofBijective f <| Finite.injective_iff_bijective.mp fun r₁ r₂ heq ↦ by
    have hval : (f r₁).val = (f r₂).val := congrArg Fin.val heq
    dsimp only [f] at hval
    split_ifs at hval with h1 h2 h2'
    · have hfin : (⟨r₁.val, h1⟩ : Fin n) = ⟨r₂.val, h2⟩ := σ.injective (Fin.ext hval)
      exact Fin.ext (by have hv := congrArg Fin.val hfin; exact hv)
    · dsimp only at hval; have := (σ ⟨r₁.val, h1⟩).isLt; omega
    · dsimp only at hval; have := (σ ⟨r₂.val, h2'⟩).isLt; omega
    · exact Fin.ext hval

/-- Evaluation of `extendPermId` on indices `< n`. -/
theorem extendPermId_lt {n N : ℕ} (h : n ≤ N) (σ : Equiv.Perm (Fin n))
    (r : Fin N) (hr : r.val < n) :
    (extendPermId h σ r).val = (σ ⟨r.val, hr⟩).val := by
  change (if h' : r.val < n then (⟨(σ ⟨r.val, h'⟩).val, by omega⟩ : Fin N) else r).val = _
  simp [hr]

/-- Evaluation of `extendPermId` on indices `≥ n`. -/
theorem extendPermId_ge {n N : ℕ} (h : n ≤ N) (σ : Equiv.Perm (Fin n))
    (r : Fin N) (hr : n ≤ r.val) :
    (extendPermId h σ r).val = r.val := by
  have hnot : ¬r.val < n := by omega
  change (if h' : r.val < n then (⟨(σ ⟨r.val, h'⟩).val, by omega⟩ : Fin N) else r).val = _
  simp [hnot]

/-- `extendPermId h σ` is `n`-close to the identity permutation. -/
theorem extendPermId_isKClose {n N : ℕ} (h : n ≤ N) (σ : Equiv.Perm (Fin n)) :
    IsKClose n (extendPermId h σ) := by
  rw [isKClose_iff]
  intro r
  by_cases hr : r.val < n
  · rw [extendPermId_lt h σ r hr]
    have := (σ ⟨r.val, hr⟩).isLt
    omega
  · rw [extendPermId_ge h σ r (by omega)]
    omega

/-- Relative ordering of `Fin n` induced by a permutation `τ : Equiv.Perm (Fin N)` (`n ≤ N`). -/
noncomputable def restrictPerm {n N : ℕ} (h : n ≤ N) (τ : Equiv.Perm (Fin N)) :
    Equiv.Perm (Fin n) :=
  sortByKey fun u : Fin n ↦ (τ.symm ⟨u.val, by omega⟩).val

/-- `restrictPerm` preserves the exact relative order of `Fin n` in `τ`. -/
theorem restrictPerm_symm_lt_iff {n N : ℕ} (h : n ≤ N) (τ : Equiv.Perm (Fin N))
    (u v : Fin n) :
    (restrictPerm h τ).symm u < (restrictPerm h τ).symm v ↔
      τ.symm ⟨u.val, by omega⟩ < τ.symm ⟨v.val, by omega⟩ := by
  have hkey_inj : Function.Injective (fun x : Fin n ↦ (τ.symm ⟨x.val, by omega⟩).val) :=
    fun x y hxy ↦ by
      have h1 : τ.symm ⟨x.val, by omega⟩ = τ.symm ⟨y.val, by omega⟩ := Fin.ext hxy
      have h2 := τ.symm.injective h1
      exact Fin.ext (by have hv := congrArg Fin.val h2; exact hv)
  constructor
  · intro hlt
    have hle : (τ.symm ⟨u.val, by omega⟩).val ≤ (τ.symm ⟨v.val, by omega⟩).val := by
      have hmono := sortByKey_mono (fun x : Fin n ↦ (τ.symm ⟨x.val, by omega⟩).val) hlt
      simpa only [restrictPerm, Equiv.apply_symm_apply] using hmono
    have hne : (τ.symm ⟨u.val, by omega⟩).val ≠ (τ.symm ⟨v.val, by omega⟩).val :=
      fun heq ↦ hlt.ne (congrArg _ (hkey_inj heq))
    exact show (τ.symm ⟨u.val, by omega⟩).val < (τ.symm ⟨v.val, by omega⟩).val by omega
  · intro hlt
    by_contra hnot
    push Not at hnot
    rcases eq_or_lt_of_le hnot with heq | hgt
    · have huv : v = u := (restrictPerm h τ).symm.injective heq
      subst huv
      exact lt_irrefl _ hlt
    · have hle : (τ.symm ⟨v.val, by omega⟩).val ≤ (τ.symm ⟨u.val, by omega⟩).val := by
        have hmono := sortByKey_mono (fun x : Fin n ↦ (τ.symm ⟨x.val, by omega⟩).val) hgt
        simpa only [restrictPerm, Equiv.apply_symm_apply] using hmono
      exact absurd hlt (not_lt.mpr hle)

/-- Exact rewrite of `maxAcyclicObj` as a sum over vertex pairs `(u, v)`. -/
private theorem maxAcyclicObj_eq_vertex_sum {n : ℕ} (arc : Fin n → Fin n → Prop)
    [DecidableRel arc] (σ : Equiv.Perm (Fin n)) :
    maxAcyclicObj arc σ =
      ∑ u : Fin n, ∑ v : Fin n,
        if σ.symm u < σ.symm v ∧ arc u v then 1 else 0 := by
  rw [maxAcyclicObj_eq]
  rw [← Equiv.sum_comp σ.symm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_filter, ← Equiv.sum_comp σ.symm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [Equiv.apply_symm_apply]
  by_cases h1 : σ.symm u < σ.symm v <;> by_cases h2 : arc u v <;> simp [h1, h2]

/-! ### Section 4.2, Proposition 3 (`prop:hardloc`): Maximum Acyclic Subgraph -/

/-- An instance of **Maximum Acyclic Subgraph** (`arXiv:2502.00841` Section 4.2):
number of vertices `n`, list of directed arcs `(u, v)`, and target forward-arc count `target`. -/
@[ext]
structure MaxAcyclicInstance where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Directed arcs `(u, v)`. -/
  arcs : List (ℕ × ℕ)
  /-- Target number of forward-directed arcs. -/
  target : ℕ
  deriving DecidableEq, Repr

private abbrev MASTuple := (ℕ × List (ℕ × ℕ)) × ℕ

private def encMASTuple : MASTuple ↪ List Bool :=
  encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary

private def masToTuple (x : MaxAcyclicInstance) : MASTuple := ((x.n, x.arcs), x.target)
private def masOfTuple (p : MASTuple) : MaxAcyclicInstance := ⟨p.1.1, p.1.2, p.2⟩

private def masEquiv : MaxAcyclicInstance ≃ MASTuple where
  toFun := masToTuple
  invFun := masOfTuple
  left_inv _ := rfl
  right_inv _ := rfl

/-- Standard unary vertex-and-arc encoding of `MaxAcyclicInstance`. -/
def encMaxAcyclic : MaxAcyclicInstance ↪ List Bool :=
  masEquiv.toEmbedding.trans encMASTuple

private theorem computableInPolyTime_masToTuple :
    ComputableInPolyTime masToTuple encMaxAcyclic encMASTuple := by
  have hid : PolyBounded (fun a ↦ (encMaxAcyclic a).length)
      (fun a ↦ (encMaxAcyclic a).length) :=
    ⟨id, Cslib.polynomiallyBounded_iff_le.mpr ⟨1, 1, fun n ↦ by simp⟩, fun _ ↦ le_rfl⟩
  exact (ComputableInO.of_eq fun _ ↦ rfl).computableInPolyTime hid hid

private theorem computableInPolyTime_masOfTuple :
    ComputableInPolyTime masOfTuple encMASTuple encMaxAcyclic := by
  have hid : PolyBounded (fun a ↦ (encMASTuple a).length)
      (fun a ↦ (encMASTuple a).length) :=
    ⟨id, Cslib.polynomiallyBounded_iff_le.mpr ⟨1, 1, fun n ↦ by simp⟩, fun _ ↦ le_rfl⟩
  exact (ComputableInO.of_eq fun _ ↦ rfl).computableInPolyTime hid hid

private theorem computableInPolyTime_mas_n :
    ComputableInPolyTime MaxAcyclicInstance.n encMaxAcyclic encUnary :=
  (ComputableInPolyTime.fst encUnary _).comp
    ((ComputableInPolyTime.fst _ encUnary).comp computableInPolyTime_masToTuple)

private theorem computableInPolyTime_mas_arcs :
    ComputableInPolyTime MaxAcyclicInstance.arcs encMaxAcyclic
      (encList (encPair encUnary encUnary)) :=
  (ComputableInPolyTime.snd encUnary _).comp
    ((ComputableInPolyTime.fst _ encUnary).comp computableInPolyTime_masToTuple)

private theorem computableInPolyTime_mas_target :
    ComputableInPolyTime MaxAcyclicInstance.target encMaxAcyclic encUnary :=
  (ComputableInPolyTime.snd _ encUnary).comp computableInPolyTime_masToTuple

/-- Directed arc relation induced by a `MaxAcyclicInstance` on `Fin x.n`. -/
def MaxAcyclicInstance.arcRel (x : MaxAcyclicInstance) (u v : Fin x.n) : Prop :=
  (u.val, v.val) ∈ x.arcs

instance (x : MaxAcyclicInstance) : DecidableRel x.arcRel :=
  fun u v ↦ inferInstanceAs (Decidable ((u.val, v.val) ∈ x.arcs))

/-- The **Maximum Acyclic Subgraph** decision problem (`arXiv:2502.00841` Section 4.2):
does there exist a permutation `σ : Equiv.Perm (Fin x.n)` achieving at least `x.target` forward
arcs under `maxAcyclicObj`? -/
def MaxAcyclicSubgraph : Set MaxAcyclicInstance :=
  {x | ∃ σ : Equiv.Perm (Fin x.n), x.target ≤ maxAcyclicObj x.arcRel σ}

/-- The **`f(n) log₂ n`-position-enhanced promise** for Maximum Acyclic Subgraph
(`arXiv:2502.00841` Section 4.2, `prop:hardloc`): there exists a global maximizer `σStar` of
`maxAcyclicObj x.arcRel` with `|σStar(i) - i| ≤ f(n) log₂ n` for all `i`. -/
def PromiseMAS (f : ℕ → ℝ) : Set MaxAcyclicInstance :=
  {x | ∃ σStar : Equiv.Perm (Fin x.n),
    IsOptimalMax (maxAcyclicObj x.arcRel) σStar ∧
    ∀ i : Fin x.n, (Int.natAbs (((σStar i).val : ℤ) - (i.val : ℤ)) : ℝ) ≤
      f x.n * Real.logb 2 (x.n : ℝ)}

/-- Isolated-vertex padding of a `MaxAcyclicInstance` to `max x.n N` vertices (`prop:hardloc`). -/
def padMAS (x : MaxAcyclicInstance) (N : ℕ) : MaxAcyclicInstance :=
  ⟨max x.n N, x.arcs.filter fun e ↦ decide (e.1 < x.n) && decide (e.2 < x.n), x.target⟩

/-- Exact objective preservation and `x.n`-close optimality under `padMAS`. -/
theorem padMAS_spec (x : MaxAcyclicInstance) {N : ℕ} (hN : x.n ≤ N) :
    (∀ σ : Equiv.Perm (Fin x.n),
      ∃ σ' : Equiv.Perm (Fin (padMAS x N).n),
        maxAcyclicObj (padMAS x N).arcRel σ' = maxAcyclicObj x.arcRel σ ∧
        IsKClose x.n σ') ∧
    (∀ σ' : Equiv.Perm (Fin (padMAS x N).n),
      ∃ σ : Equiv.Perm (Fin x.n),
        maxAcyclicObj (padMAS x N).arcRel σ' = maxAcyclicObj x.arcRel σ) := by
  have hn_eq : (padMAS x N).n = N := by unfold padMAS; dsimp only; omega
  have harc_iff : ∀ u v : Fin (padMAS x N).n,
      (padMAS x N).arcRel u v ↔
        ∃ (hu : u.val < x.n) (hv : v.val < x.n), x.arcRel ⟨u.val, hu⟩ ⟨v.val, hv⟩ := by
    intro u v
    unfold MaxAcyclicInstance.arcRel padMAS
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hmem, hu, hv⟩; exact ⟨hu, hv, hmem⟩
    · rintro ⟨hu, hv, hmem⟩; exact ⟨hmem, hu, hv⟩
  have hsum_restrict : ∀ (τ : Equiv.Perm (Fin (padMAS x N).n)) (σ : Equiv.Perm (Fin x.n)),
      (∀ u v : Fin x.n,
        σ.symm u < σ.symm v ↔ τ.symm ⟨u.val, by omega⟩ < τ.symm ⟨v.val, by omega⟩) →
      maxAcyclicObj (padMAS x N).arcRel τ = maxAcyclicObj x.arcRel σ := by
    intro τ σ hord
    rw [maxAcyclicObj_eq_vertex_sum, maxAcyclicObj_eq_vertex_sum]
    have hsplit_u : ∀ F : Fin (padMAS x N).n → ℕ,
        (∀ u : Fin (padMAS x N).n, x.n ≤ u.val → F u = 0) →
        (∑ u : Fin (padMAS x N).n, F u) = ∑ u : Fin x.n, F ⟨u.val, by omega⟩ := by
      intro F hF
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun u : Fin (padMAS x N).n ↦ u.val < x.n)
        (Finset.subset_univ _)]
      · refine Finset.sum_bij (fun u _ ↦ (⟨u.val, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *; omega⟩ : Fin x.n))
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro u₁ _ u₂ _ heq; exact Fin.ext (by have := congrArg Fin.val heq; exact this)
        · intro u _; exact ⟨⟨u.val, by omega⟩, by simp [u.isLt], Fin.ext rfl⟩
        · intro u _; rfl
      · intro u _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact hF u hnot
    rw [hsplit_u]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hsplit_u]
      · refine Finset.sum_congr rfl fun v _ ↦ ?_
        have ha : (padMAS x N).arcRel ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ ↔ x.arcRel u v := by
          rw [harc_iff]
          exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨u.isLt, v.isLt, h⟩⟩
        simp only [ha, ← hord u v]
      · intro v hv
        have hnot : ¬(padMAS x N).arcRel ⟨u.val, by omega⟩ v := by
          rw [harc_iff]; rintro ⟨_, hv', _⟩; omega
        simp [hnot]
    · intro u hu
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hnot : ¬(padMAS x N).arcRel u v := by
        rw [harc_iff]; rintro ⟨hu', _, _⟩; omega
      simp [hnot]
  constructor
  · intro σ
    let σ' : Equiv.Perm (Fin (padMAS x N).n) := extendPermId (by omega) σ
    refine ⟨σ', hsum_restrict σ' σ fun u v ↦ ?_, extendPermId_isKClose (by omega) σ⟩
    have hsymm : ∀ w : Fin x.n, (σ'.symm ⟨w.val, by omega⟩).val = (σ.symm w).val := by
      intro w
      have hlt : (σ.symm w).val < x.n := (σ.symm w).isLt
      have h1 : σ' ⟨(σ.symm w).val, by omega⟩ = ⟨w.val, by omega⟩ := by
        apply Fin.ext
        have hlt' := extendPermId_lt (by omega : x.n ≤ (padMAS x N).n) σ
          ⟨(σ.symm w).val, by omega⟩ hlt
        simpa [σ'] using hlt'
      have h2 := congrArg σ'.symm h1
      rw [Equiv.symm_apply_apply] at h2
      exact congrArg Fin.val h2.symm
    change (σ.symm u).val < (σ.symm v).val ↔
      (σ'.symm ⟨u.val, by omega⟩).val < (σ'.symm ⟨v.val, by omega⟩).val
    rw [hsymm u, hsymm v]
  · intro σ'
    exact ⟨restrictPerm (by omega) σ',
      hsum_restrict σ' (restrictPerm (by omega) σ') (restrictPerm_symm_lt_iff (by omega) σ')⟩

private theorem computableInPolyTime_congr {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f g : α → β} (h : f = g)
    (hf : ComputableInPolyTime f encA encB) : ComputableInPolyTime g encA encB :=
  h ▸ hf

/-- `padMAS` is computable in polynomial time with unary `N`. -/
theorem computableInPolyTime_padMAS :
    ComputableInPolyTime (fun p : MaxAcyclicInstance × ℕ ↦ padMAS p.1 p.2)
      (encPair encMaxAcyclic encUnary) encMaxAcyclic := by
  let encA := encPair encUnary encUnary
  let encIn := encPair encMaxAcyclic encUnary
  have hx : ComputableInPolyTime (fun p : MaxAcyclicInstance × ℕ ↦ p.1)
      encIn encMaxAcyclic := ComputableInPolyTime.fst encMaxAcyclic encUnary
  have hN : ComputableInPolyTime (fun p : MaxAcyclicInstance × ℕ ↦ p.2)
      encIn encUnary := ComputableInPolyTime.snd encMaxAcyclic encUnary
  have hn : ComputableInPolyTime (fun p : MaxAcyclicInstance × ℕ ↦ p.1.n)
      encIn encUnary := computableInPolyTime_mas_n.comp hx
  have harcs : ComputableInPolyTime (fun p : MaxAcyclicInstance × ℕ ↦ p.1.arcs)
      encIn (encList encA) := computableInPolyTime_mas_arcs.comp hx
  have htgt : ComputableInPolyTime (fun p : MaxAcyclicInstance × ℕ ↦ p.1.target)
      encIn encUnary := computableInPolyTime_mas_target.comp hx
  have hn' : ComputableInPolyTime (fun p : MaxAcyclicInstance × ℕ ↦ max p.1.n p.2)
      encIn encUnary := ComputableInPolyTime.unary_max.comp (hn.prod hN)
  have hfilt : ComputableInPolyTime (fun p : MaxAcyclicInstance × ℕ ↦
      p.1.arcs.filter fun e ↦ decide (e.1 < p.1.n) && decide (e.2 < p.1.n))
      encIn (encList encA) := by
    refine ComputableInPolyTime.filterWithInput harcs ?_
    let encS := encPair encIn encA
    have hpn : ComputableInPolyTime (fun x : (MaxAcyclicInstance × ℕ) × (ℕ × ℕ) ↦ x.1.1.n)
        encS encUnary := hn.comp (ComputableInPolyTime.fst encIn encA)
    have hpe : ComputableInPolyTime (fun x : (MaxAcyclicInstance × ℕ) × (ℕ × ℕ) ↦ x.2)
        encS encA := ComputableInPolyTime.snd encIn encA
    have he1 : ComputableInPolyTime (fun x : (MaxAcyclicInstance × ℕ) × (ℕ × ℕ) ↦ x.2.1)
        encS encUnary := (ComputableInPolyTime.fst encUnary encUnary).comp hpe
    have he2 : ComputableInPolyTime (fun x : (MaxAcyclicInstance × ℕ) × (ℕ × ℕ) ↦ x.2.2)
        encS encUnary := (ComputableInPolyTime.snd encUnary encUnary).comp hpe
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_lt' he1 hpn)
      (ComputableInPolyTime.unary_lt' he2 hpn)
  have hprod : ComputableInPolyTime
      (fun p : MaxAcyclicInstance × ℕ ↦
        ((max p.1.n p.2, p.1.arcs.filter fun e ↦ decide (e.1 < p.1.n) && decide (e.2 < p.1.n)),
          p.1.target))
      encIn encMASTuple := (hn'.prod hfilt).prod htgt
  exact computableInPolyTime_congr (funext fun p ↦ by rfl)
    (computableInPolyTime_masOfTuple.comp hprod)

/-- Polynomial-time reduction from `FeedbackArcSet` to `MaxAcyclicSubgraph` (exact on all loopless
directed graphs). -/
def fasToMAS (y : FeedbackArcSetInstance) : MaxAcyclicInstance :=
  let V := y.graph.distinctVertices
  let n := V.length
  let arcs := (listProdTight (List.range n) (List.range n)).filter fun e ↦
    decide ((V.getD e.1 0, V.getD e.2 0) ∈ y.graph.edges)
  let k := min arcs.length y.bound
  ⟨n, arcs, arcs.length - k⟩

/-- Linear-vertex polynomial-time reduction `VertexCover → MaxAcyclicSubgraph` via Karp's
`VertexCover → FeedbackVertexSet → FeedbackArcSet` chain in `CslibFrontier`. -/
def vcToMAS (x : VertexCoverInstance) : MaxAcyclicInstance :=
  fasToMAS (FeedbackVertexSet.toFeedbackArcSet (VertexCover.toFeedbackVertexSet x))

private theorem splitVertices_loopless (G : Graph) (u : ℕ) :
    ¬(FeedbackVertexSet.splitVertices G).DirAdj u u := by
  rw [FeedbackVertexSet.dirAdj_splitVertices]
  rintro (⟨v, _, h1, h2⟩ | ⟨a, b, _, h1, h2⟩) <;> omega

private theorem fasToMAS_mem_iff_of_loopless {y : FeedbackArcSetInstance}
    (hloop : ∀ u, ¬y.graph.DirAdj u u) :
    fasToMAS y ∈ MaxAcyclicSubgraph ↔ y ∈ FeedbackArcSet := by
  classical
  obtain ⟨G, k⟩ := y
  rw [mem_FeedbackArcSet_iff]
  set V := G.distinctVertices
  set n := V.length
  have hnd : V.Nodup := G.nodup_distinctVertices
  have hget : ∀ {i : ℕ} (hi : i < n), V.getD i 0 = V[i] := fun hi ↦ by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hmem_arcs : ∀ e : ℕ × ℕ, e ∈ (fasToMAS ⟨G, k⟩).arcs ↔
      ∃ (hi : e.1 < n) (hj : e.2 < n), G.DirAdj V[e.1] V[e.2] := by
    intro ⟨a, b⟩
    unfold fasToMAS
    simp only [List.mem_filter, mem_listProdTight, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hmem⟩
      rw [hget ha, hget hb] at hmem
      refine ⟨ha, hb, G.mem_distinctVertices.mp (List.getElem_mem ha),
        G.mem_distinctVertices.mp (List.getElem_mem hb), hmem⟩
    · rintro ⟨ha, hb, _, _, hmem⟩
      refine ⟨⟨ha, hb⟩, ?_⟩
      rwa [hget ha, hget hb]
  have harcs_nodup : (fasToMAS ⟨G, k⟩).arcs.Nodup := by
    unfold fasToMAS
    refine List.Nodup.filter _ ?_
    unfold listProdTight
    rw [List.nodup_flatMap]
    refine ⟨fun a _ ↦ List.nodup_range.map fun b₁ b₂ h ↦ (Prod.mk.inj h).2, ?_⟩
    exact List.nodup_range.pairwise_of_forall_ne fun a₁ _ a₂ _ hne ↦ by
      change List.Disjoint _ _
      rw [List.disjoint_left]
      intro p hp1 hp2
      rw [List.mem_map] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, h2⟩ := hp2
      exact hne (Prod.mk.inj h2).1.symm
  let A : Finset (Fin n × Fin n) := Finset.univ.filter fun e ↦ G.DirAdj V[e.1.val] V[e.2.val]
  have hA_card : A.card = (fasToMAS ⟨G, k⟩).arcs.length := by
    rw [← List.toFinset_card_of_nodup harcs_nodup]
    refine Finset.card_bij (fun e _ ↦ (e.1.val, e.2.val)) ?_ ?_ ?_
    · intro e he
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rw [List.mem_toFinset, hmem_arcs]
      exact ⟨e.1.isLt, e.2.isLt, he⟩
    · intro e₁ _ e₂ _ heq
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    · intro e he
      rw [List.mem_toFinset, hmem_arcs] at he
      obtain ⟨h1, h2, hadj⟩ := he
      exact ⟨(⟨e.1, h1⟩, ⟨e.2, h2⟩), by simp [A, hadj], rfl⟩
  let arc' : Fin n → Fin n → Prop := (fasToMAS ⟨G, k⟩).arcRel
  let decArc' : DecidableRel arc' := instDecidableRelFinNArcRel (fasToMAS ⟨G, k⟩)
  have harcRel_iff : ∀ u v : Fin n, arc' u v ↔ G.DirAdj V[u.val] V[v.val] := by
    intro u v
    unfold arc' MaxAcyclicInstance.arcRel
    rw [hmem_arcs]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨u.isLt, v.isLt, h⟩⟩
  have hobj_eq : ∀ σ : Equiv.Perm (Fin n),
      @maxAcyclicObj n arc' decArc' σ = (A.filter fun e ↦ σ.symm e.1 < σ.symm e.2).card := by
    intro σ
    rw [@maxAcyclicObj_eq_vertex_sum n arc' decArc' σ]
    have hpair : (∑ u : Fin n, ∑ v : Fin n,
        @ite ℕ (σ.symm u < σ.symm v ∧ arc' u v)
          (@instDecidableAnd _ _ _ (decArc' u v)) 1 0) =
        ∑ e : Fin n × Fin n,
          if σ.symm e.1 < σ.symm e.2 ∧ G.DirAdj V[e.1.val] V[e.2.val] then 1 else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases h1 : σ.symm u < σ.symm v <;> by_cases h2 : G.DirAdj V[u.val] V[v.val]
      · have h2' : arc' u v := (harcRel_iff u v).mpr h2
        simp [h1, h2, h2']
      · have h2' : ¬arc' u v := fun h ↦ h2 ((harcRel_iff u v).mp h)
        simp [h1, h2, h2']
      · simp [h1]
      · simp [h1]
    rw [hpair, ← Finset.card_filter]
    congr 1
    ext ⟨u, v⟩
    simp [A, and_comm]
  have hpart : ∀ σ : Equiv.Perm (Fin n),
      (A.filter fun e ↦ σ.symm e.1 < σ.symm e.2).card +
        (A.filter fun e ↦ σ.symm e.2 < σ.symm e.1).card = A.card := by
    intro σ
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext ⟨u, v⟩
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hne : u ≠ v := fun heq ↦ by
          subst heq
          exact hloop V[u.val] (Finset.mem_filter.mp h).2
        rcases lt_or_gt_of_ne (fun heq ↦ hne (σ.symm.injective heq)) with hlt | hgt
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hgt⟩
    · rw [Finset.disjoint_left]
      intro e h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      exact lt_asymm ‹_› ‹_›
  have htarget : (fasToMAS ⟨G, k⟩).target = A.card - min A.card k := by
    change (fasToMAS ⟨G, k⟩).arcs.length - min (fasToMAS ⟨G, k⟩).arcs.length k = _
    rw [hA_card]
  have hV_inj : ∀ i j : Fin n, V[i.val] = V[j.val] → i = j := fun i j heq ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
  simp only [MaxAcyclicSubgraph, Set.mem_ofPred_eq]
  change (∃ σ : Equiv.Perm (Fin n),
    (fasToMAS ⟨G, k⟩).target ≤ @maxAcyclicObj n arc' decArc' σ) ↔ _
  constructor
  · rintro ⟨σ, hσ⟩
    rw [htarget, hobj_eq] at hσ
    let Back := A.filter fun e ↦ σ.symm e.2 < σ.symm e.1
    let S : Finset (ℕ × ℕ) := Back.image fun e ↦ (V[e.1.val], V[e.2.val])
    have hScard : S.card ≤ k := by
      have h1 : S.card ≤ Back.card := Finset.card_image_le
      dsimp only [Back] at h1
      have h2 := hpart σ
      omega
    refine ⟨S, ?_, hScard, ?_⟩
    · intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨e, he, rfl⟩ := hp
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.2.2
    · let rank : ℕ → ℕ := fun v ↦
        if hv : ∃ i : Fin n, V[i.val] = v then (σ.symm hv.choose).val else 0
      refine Graph.isDirAcyclic_of_rank (f := rank) fun u v huv ↦ ?_
      rw [Graph.dirAdj_deleteArcs] at huv
      obtain ⟨hadj, hnotS⟩ := huv
      obtain ⟨i, hi⟩ := List.mem_iff_getElem.mp (G.mem_distinctVertices.mpr hadj.1)
      obtain ⟨j, hj⟩ := List.mem_iff_getElem.mp (G.mem_distinctVertices.mpr hadj.2.1)
      let fi : Fin n := ⟨i, hi.1⟩
      let fj : Fin n := ⟨j, hj.1⟩
      have hfi : V[fi.val] = u := hi.2
      have hfj : V[fj.val] = v := hj.2
      have hr_u : rank u = (σ.symm fi).val := by
        have hex : ∃ t : Fin n, V[t.val] = u := ⟨fi, hfi⟩
        dsimp only [rank]
        simp only [hex, ↓reduceDIte]
        congr 2
        exact hV_inj hex.choose fi (hex.choose_spec.trans hfi.symm)
      have hr_v : rank v = (σ.symm fj).val := by
        have hex : ∃ t : Fin n, V[t.val] = v := ⟨fj, hfj⟩
        dsimp only [rank]
        simp only [hex, ↓reduceDIte]
        congr 2
        exact hV_inj hex.choose fj (hex.choose_spec.trans hfj.symm)
      rw [hr_u, hr_v]
      have hne : fi ≠ fj := fun heq ↦ by
        have huv : u = v := hfi.symm.trans ((congrArg (fun t : Fin n ↦ V[t.val]) heq).trans hfj)
        rw [huv] at hadj
        exact hloop v hadj
      rcases lt_or_gt_of_ne (fun heq ↦ hne (σ.symm.injective heq)) with hlt | hgt
      · exact hlt
      · exfalso
        apply hnotS
        refine Finset.mem_image.mpr ⟨(fi, fj), Finset.mem_filter.mpr ⟨?_, hgt⟩, ?_⟩
        · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hfi, hfj]
          exact hadj
        · exact Prod.ext hfi hfj
  · rintro ⟨S, _, hScard, hacyc⟩
    obtain ⟨f, _, hf⟩ := Graph.exists_rank_of_isDirAcyclic hacyc
    let σ : Equiv.Perm (Fin n) := sortByKey fun i : Fin n ↦ f V[i.val]
    refine ⟨σ, ?_⟩
    rw [htarget, hobj_eq]
    let Back := A.filter fun e ↦ σ.symm e.2 < σ.symm e.1
    have hBack_sub : Back.image (fun e ↦ (V[e.1.val], V[e.2.val])) ⊆ S := by
      intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨e, he, rfl⟩ := hp
      have heA : G.DirAdj V[e.1.val] V[e.2.val] :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      have hinv : σ.symm e.2 < σ.symm e.1 := (Finset.mem_filter.mp he).2
      have hf_le : f V[e.2.val] ≤ f V[e.1.val] := by
        have hmono := sortByKey_mono (fun i : Fin n ↦ f V[i.val]) hinv
        simpa only [σ, Equiv.apply_symm_apply] using hmono
      by_contra hnotS
      have hlt := hf V[e.1.val] V[e.2.val] (Graph.dirAdj_deleteArcs.mpr ⟨heA, hnotS⟩)
      omega
    have hBack_inj : Set.InjOn (fun e : Fin n × Fin n ↦ (V[e.1.val], V[e.2.val])) Back := by
      intro e₁ _ e₂ _ heq
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      exact Prod.ext (hV_inj _ _ h1) (hV_inj _ _ h2)
    have hBack_le : Back.card ≤ S.card := by
      rw [← Finset.card_image_of_injOn hBack_inj]
      exact Finset.card_le_card hBack_sub
    dsimp only [Back] at hBack_le
    have h2 := hpart σ
    omega

/-- `fasToMAS` is computable in polynomial time. -/
theorem computableInPolyTime_fasToMAS :
    ComputableInPolyTime fasToMAS encFeedbackArcSet encMaxAcyclic := by
  let encA := encPair encUnary encUnary
  have hG : ComputableInPolyTime FeedbackArcSetInstance.graph encFeedbackArcSet encGraph := by
    fun_prop
  have hk : ComputableInPolyTime FeedbackArcSetInstance.bound encFeedbackArcSet encNat := by
    fun_prop
  have hV : ComputableInPolyTime (fun y : FeedbackArcSetInstance ↦ y.graph.distinctVertices)
      encFeedbackArcSet (encList encNat) := Graph.computableInPolyTime_distinctVertices.comp hG
  have hn : ComputableInPolyTime (fun y : FeedbackArcSetInstance ↦ y.graph.distinctVertices.length)
      encFeedbackArcSet encUnary := (ComputableInPolyTime.length_list encNat).comp hV
  have hr : ComputableInPolyTime
      (fun y : FeedbackArcSetInstance ↦ List.range y.graph.distinctVertices.length)
      encFeedbackArcSet (encList encUnary) := ComputableInPolyTime.range.comp hn
  have hprod : ComputableInPolyTime
      (fun y : FeedbackArcSetInstance ↦
        listProdTight (List.range y.graph.distinctVertices.length)
          (List.range y.graph.distinctVertices.length))
      encFeedbackArcSet (encList encA) :=
    (computableInPolyTime_listProdTight encUnary encUnary).comp (hr.prod hr)
  have harcs : ComputableInPolyTime (fun y : FeedbackArcSetInstance ↦ (fasToMAS y).arcs)
      encFeedbackArcSet (encList encA) := by
    unfold fasToMAS
    dsimp only
    refine ComputableInPolyTime.filterWithInput hprod ?_
    let encS := encPair encFeedbackArcSet encA
    have hp1 : ComputableInPolyTime (fun p : FeedbackArcSetInstance × (ℕ × ℕ) ↦ p.1)
        encS encFeedbackArcSet := ComputableInPolyTime.fst encFeedbackArcSet encA
    have hp2 : ComputableInPolyTime (fun p : FeedbackArcSetInstance × (ℕ × ℕ) ↦ p.2)
        encS encA := ComputableInPolyTime.snd encFeedbackArcSet encA
    have hVs : ComputableInPolyTime
        (fun p : FeedbackArcSetInstance × (ℕ × ℕ) ↦ p.1.graph.distinctVertices)
        encS (encList encNat) := hV.comp hp1
    have hEs : ComputableInPolyTime
        (fun p : FeedbackArcSetInstance × (ℕ × ℕ) ↦ p.1.graph.edges)
        encS (encList (encPair encNat encNat)) := by fun_prop
    have hi : ComputableInPolyTime (fun p : FeedbackArcSetInstance × (ℕ × ℕ) ↦ p.2.1)
        encS encUnary := (ComputableInPolyTime.fst encUnary encUnary).comp hp2
    have hj : ComputableInPolyTime (fun p : FeedbackArcSetInstance × (ℕ × ℕ) ↦ p.2.2)
        encS encUnary := (ComputableInPolyTime.snd encUnary encUnary).comp hp2
    have hvi : ComputableInPolyTime
        (fun p : FeedbackArcSetInstance × (ℕ × ℕ) ↦ p.1.graph.distinctVertices.getD p.2.1 0)
        encS encNat := ComputableInPolyTime.listGetDWithInput hVs hi 0
    have hvj : ComputableInPolyTime
        (fun p : FeedbackArcSetInstance × (ℕ × ℕ) ↦ p.1.graph.distinctVertices.getD p.2.2 0)
        encS encNat := ComputableInPolyTime.listGetDWithInput hVs hj 0
    exact ComputableInPolyTime.decide_mem hEs (hvi.prod hvj)
  have hlen : ComputableInPolyTime (fun y : FeedbackArcSetInstance ↦ (fasToMAS y).arcs.length)
      encFeedbackArcSet encUnary := (ComputableInPolyTime.length_list encA).comp harcs
  have hmin : ComputableInPolyTime
      (fun y : FeedbackArcSetInstance ↦ min (fasToMAS y).arcs.length y.bound)
      encFeedbackArcSet encUnary := ComputableInPolyTime.binary_min_unary' hlen hk
  have htgt : ComputableInPolyTime (fun y : FeedbackArcSetInstance ↦ (fasToMAS y).target)
      encFeedbackArcSet encUnary := ComputableInPolyTime.unary_sub' hlen hmin
  have hall : ComputableInPolyTime (fun y : FeedbackArcSetInstance ↦
      ((y.graph.distinctVertices.length, (fasToMAS y).arcs), (fasToMAS y).target))
      encFeedbackArcSet encMASTuple := (hn.prod harcs).prod htgt
  exact computableInPolyTime_congr (funext fun y ↦ by rfl)
    (computableInPolyTime_masOfTuple.comp hall)

/-- `vcToMAS` is a linear-vertex polynomial-time reduction from `VertexCover` to
`MaxAcyclicSubgraph`. -/
theorem vcToMAS_spec :
    ComputableInPolyTime vcToMAS encVertexCoverInstance encMaxAcyclic ∧
    (∀ x : VertexCoverInstance, vcToMAS x ∈ MaxAcyclicSubgraph ↔ x ∈ VertexCover) ∧
    (∀ x : VertexCoverInstance,
      (vcToMAS x).n ≤ 2 * (x.graph.vertices.length + x.graph.edges.length) + 2) := by
  refine ⟨computableInPolyTime_fasToMAS.comp
      (FeedbackVertexSet.computableInPolyTime_toFeedbackArcSet.comp
        VertexCover.computableInPolyTime_toFeedbackVertexSet),
    fun x ↦ ?_, fun x ↦ ?_⟩
  · unfold vcToMAS
    rw [fasToMAS_mem_iff_of_loopless (splitVertices_loopless _),
      FeedbackVertexSet.toFeedbackArcSet_mem_iff, VertexCover.toFeedbackVertexSet_mem_iff]
  · unfold vcToMAS fasToMAS FeedbackVertexSet.toFeedbackArcSet VertexCover.toFeedbackVertexSet
    dsimp only
    split_ifs
    · dsimp only
      have h1 :
          (FeedbackVertexSet.splitVertices (VertexCover.bidirect x.graph)).distinctVertices.length ≤
            (FeedbackVertexSet.splitVertices (VertexCover.bidirect x.graph)).vertices.length := by
        rw [Graph.length_distinctVertices]
        exact List.toFinset_card_le _
      have h2 : (FeedbackVertexSet.splitVertices (VertexCover.bidirect x.graph)).vertices.length =
          2 * x.graph.vertices.length := by
        simp [FeedbackVertexSet.splitVertices, VertexCover.bidirect]; omega
      omega
    · dsimp only
      have h1 : (FeedbackVertexSet.splitVertices ⟨[0], [(0, 0)]⟩).distinctVertices.length ≤
          (FeedbackVertexSet.splitVertices ⟨[0], [(0, 0)]⟩).vertices.length := by
        rw [Graph.length_distinctVertices]
        exact List.toFinset_card_le _
      have h2 : (FeedbackVertexSet.splitVertices ⟨[0], [(0, 0)]⟩).vertices.length = 2 := by
        simp [FeedbackVertexSet.splitVertices]
      omega

/-- **Unconditional subexponential complexity transfer (`prop:hardloc`, Proposition 3)**:
for any unbounded function `f : ℕ → ℝ` (`Tendsto f atTop atTop`), if `f(n) log₂ n`-Position-Enhanced
Maximum Acyclic Subgraph is solvable in polynomial time (even merely on the promise set
`PromiseMAS f`), then `VertexCover` is decidable in time `2^{o(|V| + |E|)}`. -/
theorem decidableInSubexpTime_vertexCover_of_posEnhancedMAS {f : ℕ → ℝ}
    (hf : Tendsto f atTop atTop)
    (hsol : SolvableInPolyTimeOn encMaxAcyclic (PromiseMAS f) MaxAcyclicSubgraph) :
    DecidableInSubexpTime VertexCover encVertexCoverInstance
      (fun x ↦ x.graph.vertices.length + x.graph.edges.length) := by
  obtain ⟨alg, halg, hdec⟩ := solvableInPolyTimeOn_iff.mp hsol
  have hMAS_sub : DecidableInSubexpTime MaxAcyclicSubgraph encMaxAcyclic MaxAcyclicInstance.n := by
    refine decidableInSubexpTime_of_polyTime_pad_family
      (halg.comp computableInPolyTime_padMAS) computableInPolyTime_mas_n fun M hM ↦ ?_
    obtain ⟨c₀, _, hc₀⟩ := exists_pad_offset_of_tendsto hf hM
    refine ⟨c₀, fun x ↦ ?_⟩
    set N := 2 ^ (x.n / M + c₀)
    obtain ⟨hxN, hdispR⟩ := hc₀ x.n
    obtain ⟨hext, hres⟩ := padMAS_spec x hxN
    have hn'_eq : (padMAS x N).n = N := by unfold padMAS; dsimp only; omega
    have hprom : padMAS x N ∈ PromiseMAS f := by
      have hne : (Finset.univ : Finset (Equiv.Perm (Fin x.n))).Nonempty :=
        ⟨1, Finset.mem_univ 1⟩
      obtain ⟨σStar, _, hmax⟩ := Finset.exists_max_image Finset.univ (maxAcyclicObj x.arcRel) hne
      obtain ⟨σ', hval', hclose'⟩ := hext σStar
      refine ⟨σ', ?_, fun i ↦ ?_⟩
      · rw [isOptimalMax_iff]
        intro τ'
        obtain ⟨τ, hτ⟩ := hres τ'
        rw [hτ, hval']
        exact hmax τ (Finset.mem_univ τ)
      · conv_rhs => rw [hn'_eq]
        exact (Nat.cast_le.mpr (hclose'.apply i)).trans hdispR
    have hiff : x ∈ MaxAcyclicSubgraph ↔ padMAS x N ∈ MaxAcyclicSubgraph := by
      constructor
      · rintro ⟨σ, hσ⟩
        obtain ⟨σ', hval', _⟩ := hext σ
        exact ⟨σ', hval'.symm ▸ hσ⟩
      · rintro ⟨σ', hσ'⟩
        obtain ⟨σ, hval⟩ := hres σ'
        exact ⟨σ, hval ▸ hσ'⟩
    exact hiff.trans (hdec (padMAS x N) hprom)
  obtain ⟨hcomp, hiff, hlin⟩ := vcToMAS_spec
  exact hMAS_sub.of_reduction hcomp (fun x ↦ (hiff x).symm) (c := 2) hlin

/-- **Section 4.2, Proposition 3 (`prop:hardloc`, general `Tendsto` form)**:
under ETH, for any unbounded function `f : ℕ → ℝ` (`Tendsto f atTop atTop`),
`f(n) log₂ n`-Position-Enhanced Maximum Acyclic Subgraph is not solvable in polynomial time. -/
theorem prop_hardloc (hETH : ETH) {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    ¬SolvableInPolyTimeOn encMaxAcyclic (PromiseMAS f) MaxAcyclicSubgraph :=
  fun h ↦ hETH.not_decidableInSubexpTime_VertexCover
    (decidableInSubexpTime_vertexCover_of_posEnhancedMAS hf h)

/-- **Section 4.2, Proposition 3 (`prop:hardloc`, monotone unbounded form)**:
under ETH, for any unbounded increasing function `f : ℕ → ℝ`, `f(n) log₂ n`-Position-Enhanced
Maximum Acyclic Subgraph is not solvable in polynomial time. -/
theorem prop_hardloc_monotone (hETH : ETH) {f : ℕ → ℝ} (hmono : Monotone f)
    (hunb : ∀ B : ℝ, ∃ n : ℕ, B ≤ f n) :
    ¬SolvableInPolyTimeOn encMaxAcyclic (PromiseMAS f) MaxAcyclicSubgraph :=
  prop_hardloc hETH (tendsto_atTop_of_monotone_unbounded hmono hunb)

/-! ### Section 4.2 Remark: Structural Padding for Min Linear Arrangement and `1|prec|∑ C_j` -/

/-- Padded graph for Minimum Linear Arrangement (`arXiv:2502.00841` Section 4.2 remark):
adding `N - n` isolated vertices preserves the minimum linear arrangement cost while placing all
dummy vertices at the end of an `n`-close optimal ordering. -/
def padGraphMLA {n N : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin N) where
  Adj u v := ∃ (hu : u.val < n) (hv : v.val < n), G.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
  symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, G.symm.symm _ _ h⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ ↦ G.loopless.irrefl _ h⟩

/-- Adjacency characterization for `padGraphMLA`. -/
theorem padGraphMLA_adj_iff {n N : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin N) :
    (padGraphMLA (N := N) G).Adj u v ↔
      ∃ (hu : u.val < n) (hv : v.val < n), G.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ := Iff.rfl

instance {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    DecidableRel (padGraphMLA (N := N) G).Adj :=
  fun u v ↦
    if hu : u.val < n then
      if hv : v.val < n then
        decidable_of_iff (G.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩)
          ⟨fun h ↦ (padGraphMLA_adj_iff G u v).mpr ⟨hu, hv, h⟩,
           fun h ↦ let ⟨_, _, h'⟩ := (padGraphMLA_adj_iff G u v).mp h; h'⟩
      else isFalse fun h ↦ let ⟨_, hv', _⟩ := (padGraphMLA_adj_iff G u v).mp h; hv hv'
    else isFalse fun h ↦ let ⟨hu', _, _⟩ := (padGraphMLA_adj_iff G u v).mp h; hu hu'

/-- **Section 4.2 Remark (Minimum Linear Arrangement padding)**: adding `N - n` isolated vertices
yields an optimal ordering `σ'` with `IsKClose n σ'` achieving the exact same MLA optimum as `G`. -/
theorem padMLA_spec {n N : ℕ} (h : n ≤ N) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∀ σ : Equiv.Perm (Fin n),
      minLinearArrangementObj (padGraphMLA (N := N) G) (extendPermId h σ) =
        minLinearArrangementObj G σ) ∧
    (∀ σ' : Equiv.Perm (Fin N),
      minLinearArrangementObj G (restrictPerm h σ') ≤
        minLinearArrangementObj (padGraphMLA (N := N) G) σ') := by
  have hmla_vert : ∀ {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
      (π : Equiv.Perm (Fin m)),
      minLinearArrangementObj H π =
        ∑ u : Fin m, ∑ v : Fin m,
          if π.symm u < π.symm v ∧ H.Adj u v then (π.symm v).val - (π.symm u).val else 0 := by
    intro m H _ π
    rw [minLinearArrangementObj_eq]
    rw [← Equiv.sum_comp π.symm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_filter, ← Equiv.sum_comp π.symm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Equiv.apply_symm_apply]
    by_cases h1 : π.symm u < π.symm v <;> by_cases h2 : H.Adj u v <;> simp [h1, h2]
  have hsplit_sum : ∀ F : Fin N → ℕ, (∀ u : Fin N, n ≤ u.val → F u = 0) →
      (∑ u : Fin N, F u) = ∑ u : Fin n, F ⟨u.val, by omega⟩ := by
    intro F hF
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun u : Fin N ↦ u.val < n)
      (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun u _ ↦ (⟨u.val, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *; omega⟩ : Fin n))
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u₁ _ u₂ _ heq; exact Fin.ext (by have := congrArg Fin.val heq; exact this)
      · intro u _; exact ⟨⟨u.val, by omega⟩, by simp [u.isLt], Fin.ext rfl⟩
      · intro u _; rfl
    · intro u _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact hF u hnot
  constructor
  · intro σ
    rw [hmla_vert, hmla_vert]
    rw [hsplit_sum]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hsplit_sum]
      · refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hsymm : ∀ w : Fin n,
            ((extendPermId h σ).symm ⟨w.val, by omega⟩).val = (σ.symm w).val := by
          intro w
          have h1 : extendPermId h σ ⟨(σ.symm w).val, by omega⟩ = ⟨w.val, by omega⟩ := by
            apply Fin.ext
            rw [extendPermId_lt h σ _ (σ.symm w).isLt]; simp
          have h2 := congrArg (extendPermId h σ).symm h1
          rw [Equiv.symm_apply_apply] at h2
          exact congrArg Fin.val h2.symm
        have hlt_iff : (extendPermId h σ).symm ⟨u.val, by omega⟩ <
            (extendPermId h σ).symm ⟨v.val, by omega⟩ ↔ σ.symm u < σ.symm v := by
          change ((extendPermId h σ).symm ⟨u.val, by omega⟩).val <
            ((extendPermId h σ).symm ⟨v.val, by omega⟩).val ↔ (σ.symm u).val < (σ.symm v).val
          rw [hsymm u, hsymm v]
        have hadj_iff : (padGraphMLA (N := N) G).Adj ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ ↔
            G.Adj u v :=
          ⟨fun ⟨_, _, ha⟩ ↦ ha, fun ha ↦ ⟨u.isLt, v.isLt, ha⟩⟩
        simp only [hlt_iff, hadj_iff, hsymm]
      · intro v hv
        have hna : ¬(padGraphMLA (N := N) G).Adj ⟨u.val, by omega⟩ v := by
          rintro ⟨_, hv', _⟩; omega
        simp [hna]
    · intro u hu
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hna : ¬(padGraphMLA (N := N) G).Adj u v := by rintro ⟨hu', _, _⟩; omega
      simp [hna]
  · intro σ'
    rw [hmla_vert, hmla_vert]
    rw [hsplit_sum]
    · refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [hsplit_sum]
      · refine Finset.sum_le_sum fun v _ ↦ ?_
        have hadj_iff : (padGraphMLA (N := N) G).Adj ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ ↔
            G.Adj u v :=
          ⟨fun ⟨_, _, ha⟩ ↦ ha, fun ha ↦ ⟨u.isLt, v.isLt, ha⟩⟩
        simp only [← restrictPerm_symm_lt_iff h σ' u v, hadj_iff]
        split_ifs with hcond
        · -- Distance in restricted ordering `≤` distance in full ordering `σ'`!
          let S := (Finset.univ : Finset (Fin n)).filter fun w ↦
            (restrictPerm h σ').symm u < (restrictPerm h σ').symm w ∧
              (restrictPerm h σ').symm w ≤ (restrictPerm h σ').symm v
          have hScard : S.card = ((restrictPerm h σ').symm v).val -
              ((restrictPerm h σ').symm u).val := by
            let img := S.image fun w ↦ ((restrictPerm h σ').symm w).val
            have hinj : Set.InjOn (fun w : Fin n ↦ ((restrictPerm h σ').symm w).val) S :=
              fun a _ b _ heq ↦ (restrictPerm h σ').symm.injective (Fin.ext heq)
            have himg : img = Finset.Ioc ((restrictPerm h σ').symm u).val
                ((restrictPerm h σ').symm v).val := by
              ext k
              simp only [img, S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_Ioc]
              constructor
              · rintro ⟨w, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
              · rintro ⟨h1, h2⟩
                have hk : k < n := lt_of_le_of_lt h2 ((restrictPerm h σ').symm v).isLt
                exact ⟨restrictPerm h σ' ⟨k, hk⟩, by simp [Fin.lt_def, Fin.le_def, h1, h2], by simp⟩
            rw [← Finset.card_image_of_injOn hinj]
            change img.card = _
            rw [himg, Nat.card_Ioc]
          let img' := S.image fun w ↦ (σ'.symm ⟨w.val, by omega⟩).val
          have hinj' : Set.InjOn (fun w : Fin n ↦ (σ'.symm ⟨w.val, by omega⟩).val) S :=
            fun a _ b _ heq ↦ by
              have h1 := σ'.symm.injective (Fin.ext heq)
              exact Fin.ext (by have hv := congrArg Fin.val h1; exact hv)
          have hsub' : img' ⊆ Finset.Ioc (σ'.symm ⟨u.val, by omega⟩).val
              (σ'.symm ⟨v.val, by omega⟩).val := by
            intro k hk
            rw [Finset.mem_image] at hk
            obtain ⟨w, hw, rfl⟩ := hk
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
            rw [Finset.mem_Ioc]
            refine ⟨(restrictPerm_symm_lt_iff h σ' u w).mp hw.1, ?_⟩
            rcases eq_or_lt_of_le hw.2 with heq | hlt
            · have hwv : w = v := (restrictPerm h σ').symm.injective heq
              subst hwv; exact le_rfl
            · exact le_of_lt ((restrictPerm_symm_lt_iff h σ' w v).mp hlt)
          calc ((restrictPerm h σ').symm v).val - ((restrictPerm h σ').symm u).val
              = S.card := hScard.symm
            _ = img'.card := (Finset.card_image_of_injOn hinj').symm
            _ ≤ (Finset.Ioc (σ'.symm ⟨u.val, by omega⟩).val
                  (σ'.symm ⟨v.val, by omega⟩).val).card := Finset.card_le_card hsub'
            _ = (σ'.symm ⟨v.val, by omega⟩).val - (σ'.symm ⟨u.val, by omega⟩).val :=
                Nat.card_Ioc _ _
        · exact le_rfl
      · intro v hv
        have hna : ¬(padGraphMLA (N := N) G).Adj ⟨u.val, by omega⟩ v := by
          rintro ⟨_, hv', _⟩; omega
        simp [hna]
    · intro u hu
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hna : ¬(padGraphMLA (N := N) G).Adj u v := by rintro ⟨hu', _, _⟩; omega
      simp [hna]

/-- Shift a permutation `σ : Equiv.Perm (Fin n)` to the suffix `[N - n, N)` of `Fin N`, fixing all
prefix dummy positions `[0, N - n)`. -/
noncomputable def shiftPermId {n N : ℕ} (h : n ≤ N) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin N) :=
  let f : Fin N → Fin N := fun r ↦
    if hr : N - n ≤ r.val then ⟨(N - n) + (σ ⟨r.val - (N - n), by omega⟩).val, by omega⟩ else r
  Equiv.ofBijective f <| Finite.injective_iff_bijective.mp fun r₁ r₂ heq ↦ by
    have hval : (f r₁).val = (f r₂).val := congrArg Fin.val heq
    dsimp only [f] at hval
    split_ifs at hval with h1 h2 h2'
    · dsimp only at hval
      have hfin : (⟨r₁.val - (N - n), by omega⟩ : Fin n) = ⟨r₂.val - (N - n), by omega⟩ :=
        σ.injective (Fin.ext (by omega))
      have hv := congrArg Fin.val hfin
      dsimp only at hv
      exact Fin.ext (by omega)
    · dsimp only at hval; omega
    · dsimp only at hval; omega
    · exact Fin.ext hval

/-- Evaluation of `shiftPermId` on suffix indices `≥ N - n`. -/
theorem shiftPermId_ge {n N : ℕ} (h : n ≤ N) (σ : Equiv.Perm (Fin n)) (r : Fin N)
    (hr : N - n ≤ r.val) :
    (shiftPermId h σ r).val = (N - n) + (σ ⟨r.val - (N - n), by omega⟩).val := by
  change (if h' : N - n ≤ r.val then
    (⟨(N - n) + (σ ⟨r.val - (N - n), by omega⟩).val, by omega⟩ : Fin N) else r).val = _
  simp only [hr, ↓reduceDIte]

/-- Evaluation of `shiftPermId` on prefix indices `< N - n`. -/
theorem shiftPermId_lt {n N : ℕ} (h : n ≤ N) (σ : Equiv.Perm (Fin n)) (r : Fin N)
    (hr : r.val < N - n) : (shiftPermId h σ r).val = r.val := by
  have hnot : ¬(N - n ≤ r.val) := by omega
  change (if h' : N - n ≤ r.val then
    (⟨(N - n) + (σ ⟨r.val - (N - n), by omega⟩).val, by omega⟩ : Fin N) else r).val = _
  simp only [hnot, ↓reduceDIte]

/-- `shiftPermId h σ` is `n`-close to the identity permutation. -/
theorem isKClose_shiftPermId {n N : ℕ} (h : n ≤ N) (σ : Equiv.Perm (Fin n)) :
    IsKClose n (shiftPermId h σ) := by
  rw [isKClose_iff]
  intro r
  by_cases hr : N - n ≤ r.val
  · rw [shiftPermId_ge h σ r hr]
    have hlt := (σ ⟨r.val - (N - n), by omega⟩).isLt
    have hrN := r.isLt
    omega
  · rw [shiftPermId_lt h σ r (by omega)]
    omega

/-- Induced permutation on `Fin n` obtained by reading the suffix elements `[N - n, N)` in the order
they appear in `σ' : Equiv.Perm (Fin N)`. -/
noncomputable def restrictShiftPerm {n N : ℕ} (h : n ≤ N) (σ' : Equiv.Perm (Fin N)) :
    Equiv.Perm (Fin n) :=
  sortByKey fun u : Fin n ↦ (σ'.symm ⟨(N - n) + u.val, by omega⟩).val

/-- `restrictShiftPerm` preserves the exact relative order of the suffix jobs `[N - n, N)`. -/
theorem restrictShiftPerm_symm_lt_iff {n N : ℕ} (h : n ≤ N) (σ' : Equiv.Perm (Fin N))
    (u v : Fin n) :
    (restrictShiftPerm h σ').symm u < (restrictShiftPerm h σ').symm v ↔
      σ'.symm ⟨(N - n) + u.val, by omega⟩ < σ'.symm ⟨(N - n) + v.val, by omega⟩ := by
  have hkey_inj : Function.Injective (fun w : Fin n ↦ (σ'.symm ⟨(N - n) + w.val, by omega⟩).val) :=
    fun a b hab ↦ by
      have h1 := σ'.symm.injective (Fin.ext hab)
      have hv := congrArg Fin.val h1
      dsimp only at hv
      exact Fin.ext (by omega)
  have hmono : ∀ a b : Fin n,
      (restrictShiftPerm h σ').symm a < (restrictShiftPerm h σ').symm b →
        (σ'.symm ⟨(N - n) + a.val, by omega⟩).val <
          (σ'.symm ⟨(N - n) + b.val, by omega⟩).val := by
    intro a b hlt
    have hle : (σ'.symm ⟨(N - n) + a.val, by omega⟩).val ≤
        (σ'.symm ⟨(N - n) + b.val, by omega⟩).val := by
      have hm := sortByKey_mono (fun w : Fin n ↦ (σ'.symm ⟨(N - n) + w.val, by omega⟩).val) hlt
      simpa only [restrictShiftPerm, Equiv.apply_symm_apply] using hm
    exact lt_of_le_of_ne hle fun heq ↦
      (ne_of_lt hlt) (congrArg (restrictShiftPerm h σ').symm (hkey_inj heq))
  constructor
  · exact hmono u v
  · intro hlt
    rcases lt_trichotomy ((restrictShiftPerm h σ').symm u) ((restrictShiftPerm h σ').symm v) with
      h1 | h2 | h3
    · exact h1
    · have huv : u = v := (restrictShiftPerm h σ').symm.injective h2
      subst huv; exact (lt_irrefl _ hlt).elim
    · exact (lt_asymm hlt (hmono v u h3)).elim

/-- **Section 4.2 Remark (`1|prec|∑ C_j` padding)**: prepending `N - n` dummy jobs of processing
time `0` with no precedence constraints preserves the exact optimal sum of completion times while
admitting an `n`-close optimal schedule `shiftPermId h σ` (`IsKClose n (shiftPermId h σ)`). -/
theorem padCompletionTime_spec {n N : ℕ} (h : n ≤ N) (p : Fin n → ℕ)
    (prec : Fin n → Fin n → Prop) [DecidableRel prec] :
    let p' : Fin N → ℕ := fun u ↦ if hu : N - n ≤ u.val then p ⟨u.val - (N - n), by omega⟩ else 0
    let prec' : Fin N → Fin N → Prop :=
      fun u v ↦ ∃ (hu : N - n ≤ u.val) (hv : N - n ≤ v.val),
        prec ⟨u.val - (N - n), by omega⟩ ⟨v.val - (N - n), by omega⟩
    let dec' : DecidableRel prec' := fun u v ↦
      if hu : N - n ≤ u.val then
        if hv : N - n ≤ v.val then
          if hpr : prec ⟨u.val - (N - n), by omega⟩ ⟨v.val - (N - n), by omega⟩ then
            isTrue ⟨hu, hv, hpr⟩
          else isFalse (by rintro ⟨_, _, h'⟩; exact hpr h')
        else isFalse (by rintro ⟨_, hv', _⟩; exact hv hv')
      else isFalse (by rintro ⟨hu', _, _⟩; exact hu hu')
    (∀ σ : Equiv.Perm (Fin n),
      @completionTimeObj N p' prec' dec' (shiftPermId h σ) = completionTimeObj p prec σ) ∧
    (∀ σ' : Equiv.Perm (Fin N),
      completionTimeObj p prec (restrictShiftPerm h σ') ≤
        @completionTimeObj N p' prec' dec' σ') := by
  intro p' prec' dec'
  -- Helper: double sum in `WithTop ℕ` equals `⊤` iff some summand equals `⊤`, and `0` otherwise.
  have hpen_eq : ∀ {m : ℕ} (R : Fin m → Fin m → Prop) [DecidableRel R] (π : Equiv.Perm (Fin m)),
      (∑ i : Fin m, ∑ j : Fin m with i < j, if R (π j) (π i) then (⊤ : WithTop ℕ) else 0) =
        if ∃ u v : Fin m, π.symm v < π.symm u ∧ R u v then (⊤ : WithTop ℕ) else 0 := by
    intro m R _ π
    split_ifs with hex
    · obtain ⟨u, v, hlt, hR⟩ := hex
      have htop_inner : (∑ j : Fin m with π.symm v < j,
          if R (π j) (π (π.symm v)) then (⊤ : WithTop ℕ) else 0) = ⊤ := by
        refine top_unique ?_
        have hmem : π.symm u ∈ Finset.univ.filter (fun j : Fin m ↦ π.symm v < j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hle := Finset.single_le_sum (f := fun j : Fin m ↦
            if R (π j) (π (π.symm v)) then (⊤ : WithTop ℕ) else 0) (fun _ _ ↦ bot_le) hmem
        simpa [hR] using hle
      refine top_unique ?_
      have hle := Finset.single_le_sum (f := fun i : Fin m ↦
          ∑ j : Fin m with i < j, if R (π j) (π i) then (⊤ : WithTop ℕ) else 0)
        (fun _ _ ↦ bot_le) (Finset.mem_univ (π.symm v))
      rwa [htop_inner] at hle
    · push Not at hex
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      have hnot : ¬R (π j) (π i) := hex (π j) (π i) (by simpa using hij)
      simp [hnot]
  have hsum_vert : ∀ {m : ℕ} (q : Fin m → ℕ) (π : Equiv.Perm (Fin m)),
      (∑ r : Fin m, ∑ t : Fin m with t ≤ r, q (π t)) =
        ∑ u : Fin m, ∑ w : Fin m with π.symm w ≤ π.symm u, q w := by
    intro m q π
    rw [← Equiv.sum_comp π.symm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp_rw [Finset.sum_filter]
    rw [← Equiv.sum_comp π.symm]
    refine Finset.sum_congr rfl fun w _ ↦ by simp
  have hsum_suffix : ∀ F : Fin N → ℕ, (∀ u : Fin N, u.val < N - n → F u = 0) →
      (∑ u : Fin N, F u) = ∑ u : Fin n, F ⟨(N - n) + u.val, by omega⟩ := by
    intro F hF
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun u : Fin N ↦ N - n ≤ u.val)
      (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun u hu ↦ (⟨u.val - (N - n), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu; omega⟩ : Fin n))
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u₁ hu₁ u₂ hu₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
        have hv := congrArg Fin.val heq
        dsimp only at hv
        exact Fin.ext (by omega)
      · intro u _
        refine ⟨⟨(N - n) + u.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Fin.ext (by dsimp only; omega)⟩
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        congr 1
        exact Fin.ext (by dsimp only; omega)
    · intro u _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      exact hF u hnot
  have hprec'_iff : ∀ u v : Fin n,
      prec' ⟨(N - n) + u.val, by omega⟩ ⟨(N - n) + v.val, by omega⟩ ↔ prec u v := by
    intro u v
    constructor
    · rintro ⟨_, _, hpr⟩
      have hu : (⟨(N - n) + u.val - (N - n), by omega⟩ : Fin n) = u :=
        Fin.ext (by dsimp only; omega)
      have hv : (⟨(N - n) + v.val - (N - n), by omega⟩ : Fin n) = v :=
        Fin.ext (by dsimp only; omega)
      rwa [hu, hv] at hpr
    · intro hpr
      refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩
      have hu : (⟨(N - n) + u.val - (N - n), by omega⟩ : Fin n) = u :=
        Fin.ext (by dsimp only; omega)
      have hv : (⟨(N - n) + v.val - (N - n), by omega⟩ : Fin n) = v :=
        Fin.ext (by dsimp only; omega)
      rwa [hu, hv]
  constructor
  · intro σ
    rw [completionTimeObj_eq, completionTimeObj_eq]
    rw [hpen_eq, hpen_eq]
    have hsymm_ge : ∀ u : Fin n,
        ((shiftPermId h σ).symm ⟨(N - n) + u.val, by omega⟩).val = (N - n) + (σ.symm u).val := by
      intro u
      have h1 : shiftPermId h σ ⟨(N - n) + (σ.symm u).val, by omega⟩ =
          ⟨(N - n) + u.val, by omega⟩ := by
        apply Fin.ext
        rw [shiftPermId_ge h σ _ (by dsimp only; omega)]
        have heq : (⟨(N - n) + (σ.symm u).val - (N - n), by omega⟩ : Fin n) = σ.symm u :=
          Fin.ext (by dsimp only; omega)
        rw [heq, Equiv.apply_symm_apply]
      have h2 := congrArg (shiftPermId h σ).symm h1
      rw [Equiv.symm_apply_apply] at h2
      exact congrArg Fin.val h2.symm
    have hsymm_lt : ∀ u : Fin N, u.val < N - n → ((shiftPermId h σ).symm u).val = u.val := by
      intro u hu
      have h1 : shiftPermId h σ u = u := Fin.ext (shiftPermId_lt h σ u hu)
      have h2 := congrArg (shiftPermId h σ).symm h1
      rw [Equiv.symm_apply_apply] at h2
      exact congrArg Fin.val h2.symm
    have hpart1 : (∑ r : Fin N, ∑ t : Fin N with t ≤ r, p' (shiftPermId h σ t)) =
        ∑ r : Fin n, ∑ t : Fin n with t ≤ r, p (σ t) := by
      rw [hsum_vert, hsum_vert]
      rw [hsum_suffix]
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp_rw [Finset.sum_filter]
        rw [hsum_suffix]
        · refine Finset.sum_congr rfl fun w _ ↦ ?_
          have hle_iff : (shiftPermId h σ).symm ⟨(N - n) + w.val, by omega⟩ ≤
              (shiftPermId h σ).symm ⟨(N - n) + u.val, by omega⟩ ↔ σ.symm w ≤ σ.symm u := by
            change ((shiftPermId h σ).symm ⟨(N - n) + w.val, by omega⟩).val ≤
              ((shiftPermId h σ).symm ⟨(N - n) + u.val, by omega⟩).val ↔
              (σ.symm w).val ≤ (σ.symm u).val
            rw [hsymm_ge w, hsymm_ge u]; omega
          have hp_eq : p' ⟨(N - n) + w.val, by omega⟩ = p w := by
            have hge : N - n ≤ (⟨(N - n) + w.val, by omega⟩ : Fin N).val := by dsimp only; omega
            dsimp only [p']
            simp only [hge, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp only; omega)
          simp only [hle_iff, hp_eq]
        · intro w hw
          have hnot : ¬(N - n ≤ w.val) := by omega
          have hp0 : p' w = 0 := by dsimp only [p']; simp only [hnot, ↓reduceDIte]
          simp [hp0]
      · intro u hu
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        have hle : ((shiftPermId h σ).symm w).val ≤ ((shiftPermId h σ).symm u).val :=
          (Finset.mem_filter.mp hw).2
        rw [hsymm_lt u hu] at hle
        have hw_lt : w.val < N - n := by
          by_contra hge
          push Not at hge
          let w' : Fin n := ⟨w.val - (N - n), by omega⟩
          have hw_eq : w = ⟨(N - n) + w'.val, by omega⟩ := Fin.ext (by dsimp only [w']; omega)
          rw [hw_eq, hsymm_ge w'] at hle
          omega
        have hnot : ¬(N - n ≤ w.val) := by omega
        dsimp only [p']; simp only [hnot, ↓reduceDIte]
    have hpen_iff : (∃ u v : Fin N, (shiftPermId h σ).symm v < (shiftPermId h σ).symm u ∧
          prec' u v) ↔ (∃ u v : Fin n, σ.symm v < σ.symm u ∧ prec u v) := by
      constructor
      · rintro ⟨u, v, hlt, hu, hv, hpr⟩
        let u' : Fin n := ⟨u.val - (N - n), by omega⟩
        let v' : Fin n := ⟨v.val - (N - n), by omega⟩
        have hu_eq : u = ⟨(N - n) + u'.val, by omega⟩ := Fin.ext (by dsimp only [u']; omega)
        have hv_eq : v = ⟨(N - n) + v'.val, by omega⟩ := Fin.ext (by dsimp only [v']; omega)
        refine ⟨u', v', ?_, hpr⟩
        rw [hu_eq, hv_eq] at hlt
        change ((shiftPermId h σ).symm ⟨(N - n) + v'.val, by omega⟩).val <
          ((shiftPermId h σ).symm ⟨(N - n) + u'.val, by omega⟩).val at hlt
        rw [hsymm_ge v', hsymm_ge u'] at hlt
        exact show (σ.symm v').val < (σ.symm u').val by omega
      · rintro ⟨u, v, hlt, hpr⟩
        refine ⟨⟨(N - n) + u.val, by omega⟩, ⟨(N - n) + v.val, by omega⟩, ?_,
          (hprec'_iff u v).mpr hpr⟩
        change ((shiftPermId h σ).symm ⟨(N - n) + v.val, by omega⟩).val <
          ((shiftPermId h σ).symm ⟨(N - n) + u.val, by omega⟩).val
        rw [hsymm_ge v, hsymm_ge u]
        exact Nat.add_lt_add_left hlt (N - n)
    rw [hpart1, if_congr hpen_iff rfl rfl]
  · intro σ'
    rw [completionTimeObj_eq, completionTimeObj_eq]
    rw [hpen_eq, hpen_eq]
    have hpart1 : (∑ r : Fin n, ∑ t : Fin n with t ≤ r, p (restrictShiftPerm h σ' t)) ≤
        ∑ r : Fin N, ∑ t : Fin N with t ≤ r, p' (σ' t) := by
      rw [hsum_vert, hsum_vert]
      calc (∑ u : Fin n, ∑ w : Fin n with
              (restrictShiftPerm h σ').symm w ≤ (restrictShiftPerm h σ').symm u, p w)
          = ∑ u : Fin n, ∑ w : Fin N with σ'.symm w ≤ σ'.symm ⟨(N - n) + u.val, by omega⟩,
              p' w := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            simp_rw [Finset.sum_filter]
            rw [hsum_suffix]
            · refine Finset.sum_congr rfl fun w _ ↦ ?_
              have hle_iff : (restrictShiftPerm h σ').symm w ≤ (restrictShiftPerm h σ').symm u ↔
                  σ'.symm ⟨(N - n) + w.val, by omega⟩ ≤ σ'.symm ⟨(N - n) + u.val, by omega⟩ := by
                rw [← not_lt, ← not_lt, restrictShiftPerm_symm_lt_iff h σ' u w]
              have hp_eq : p' ⟨(N - n) + w.val, by omega⟩ = p w := by
                have hge : N - n ≤ (⟨(N - n) + w.val, by omega⟩ : Fin N).val := by dsimp only; omega
                dsimp only [p']
                simp only [hge, ↓reduceDIte]
                congr 1; exact Fin.ext (by dsimp only; omega)
              simp only [hle_iff, hp_eq]
            · intro w hw
              have hnot : ¬(N - n ≤ w.val) := by omega
              have hp0 : p' w = 0 := by dsimp only [p']; simp only [hnot, ↓reduceDIte]
              simp [hp0]
        _ = ∑ u : Fin N with N - n ≤ u.val, ∑ w : Fin N with σ'.symm w ≤ σ'.symm u, p' w := by
            rw [Finset.sum_filter, hsum_suffix]
            · refine Finset.sum_congr rfl fun u _ ↦ ?_
              have hge : N - n ≤ (⟨(N - n) + u.val, by omega⟩ : Fin N).val := by
                dsimp only; omega
              simp only [hge, ↓reduceIte]
            · intro u hu
              have hnot : ¬(N - n ≤ u.val) := by omega
              simp only [hnot, ↓reduceIte]
        _ ≤ ∑ u : Fin N, ∑ w : Fin N with σ'.symm w ≤ σ'.symm u, p' w :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hpen_imp : (∃ u v : Fin n,
        (restrictShiftPerm h σ').symm v < (restrictShiftPerm h σ').symm u ∧ prec u v) →
        ∃ u v : Fin N, σ'.symm v < σ'.symm u ∧ prec' u v := by
      rintro ⟨u, v, hlt, hpr⟩
      exact ⟨⟨(N - n) + u.val, by omega⟩, ⟨(N - n) + v.val, by omega⟩,
        (restrictShiftPerm_symm_lt_iff h σ' v u).mp hlt, (hprec'_iff u v).mpr hpr⟩
    have hpen_le : (if ∃ u v : Fin n,
          (restrictShiftPerm h σ').symm v < (restrictShiftPerm h σ').symm u ∧ prec u v
          then (⊤ : WithTop ℕ) else 0) ≤
        if ∃ u v : Fin N, σ'.symm v < σ'.symm u ∧ prec' u v then (⊤ : WithTop ℕ) else 0 := by
      split_ifs with h1 h2
      · exact le_rfl
      · exact (h2 (hpen_imp h1)).elim
      · exact bot_le
      · exact le_rfl
    exact add_le_add (WithTop.coe_le_coe.mpr hpart1) hpen_le

/-! ### Non-Degenerate Intended-Domain Witness (`n = 4`, `σ ≠ 1`) -/

/-- Explicit non-degenerate `n = 4` witness (`σ = Equiv.swap 0 2 ≠ 1`) for `MaxAcyclicSubgraph`
and `PromiseMAS (fun n ↦ (n : ℝ))`. -/
theorem nondegenerate_witness_maxAcyclic :
    ∃ (x : MaxAcyclicInstance) (σ : Equiv.Perm (Fin x.n)),
      x.n = 4 ∧ σ ≠ 1 ∧ IsOptimalMax (maxAcyclicObj x.arcRel) σ ∧
      x ∈ MaxAcyclicSubgraph ∧ x ∈ PromiseMAS (fun n ↦ (n : ℝ)) := by
  let σ₀ : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  let arcs : List (ℕ × ℕ) := [(2, 1), (1, 0), (0, 3)]
  let x : MaxAcyclicInstance := ⟨4, arcs, 3⟩
  have hne : σ₀ ≠ 1 := by
    intro h
    have := congrArg (fun π : Equiv.Perm (Fin 4) ↦ π 0) h
    simp [σ₀] at this
  have hobj_card : ∀ τ : Equiv.Perm (Fin 4),
      maxAcyclicObj x.arcRel τ =
        ((Finset.univ : Finset (Fin 4 × Fin 4)).filter
          fun e ↦ x.arcRel e.1 e.2 ∧ τ.symm e.1 < τ.symm e.2).card := by
    intro τ
    rw [maxAcyclicObj_eq_vertex_sum, ← Fintype.sum_prod_type', ← Finset.card_filter]
    congr 1
    ext e
    simp [and_comm]
  have hobj_le : ∀ τ : Equiv.Perm (Fin 4), maxAcyclicObj x.arcRel τ ≤ 3 := by
    intro τ
    rw [hobj_card]
    have hsub : ((Finset.univ : Finset (Fin 4 × Fin 4)).filter
        fun e ↦ x.arcRel e.1 e.2 ∧ τ.symm e.1 < τ.symm e.2) ⊆
        ({(2, 1), (1, 0), (0, 3)} : Finset (Fin 4 × Fin 4)) := by
      intro e he
      have harc : x.arcRel e.1 e.2 := (Finset.mem_filter.mp he).2.1
      simp only [MaxAcyclicInstance.arcRel, x, arcs, List.mem_cons, List.not_mem_nil, or_false]
        at harc
      rcases harc with h1 | h2 | h3
      · have : e = (2, 1) := Prod.ext (Fin.ext (Prod.mk.inj h1).1) (Fin.ext (Prod.mk.inj h1).2)
        simp [this]
      · have : e = (1, 0) := Prod.ext (Fin.ext (Prod.mk.inj h2).1) (Fin.ext (Prod.mk.inj h2).2)
        simp [this]
      · have : e = (0, 3) := Prod.ext (Fin.ext (Prod.mk.inj h3).1) (Fin.ext (Prod.mk.inj h3).2)
        simp [this]
    have hcard : ({(2, 1), (1, 0), (0, 3)} : Finset (Fin 4 × Fin 4)).card ≤ 3 := by decide
    exact (Finset.card_le_card hsub).trans hcard
  have hobj_eq : maxAcyclicObj x.arcRel σ₀ = 3 := by
    refine le_antisymm (hobj_le σ₀) ?_
    rw [hobj_card]
    have hsub : ({(2, 1), (1, 0), (0, 3)} : Finset (Fin 4 × Fin 4)) ⊆
        (Finset.univ : Finset (Fin 4 × Fin 4)).filter
          fun e ↦ x.arcRel e.1 e.2 ∧ σ₀.symm e.1 < σ₀.symm e.2 := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;>
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, by decide⟩
    exact (by decide : 3 ≤ ({(2, 1), (1, 0), (0, 3)} : Finset (Fin 4 × Fin 4)).card).trans
      (Finset.card_le_card hsub)
  have hopt : IsOptimalMax (maxAcyclicObj x.arcRel) σ₀ := by
    rw [isOptimalMax_iff]
    intro τ
    rw [hobj_eq]
    exact hobj_le τ
  have hmem : x ∈ MaxAcyclicSubgraph := ⟨σ₀, by rw [hobj_eq]⟩
  have hprom : x ∈ PromiseMAS (fun n ↦ (n : ℝ)) := by
    refine ⟨σ₀, hopt, fun i ↦ ?_⟩
    have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num
    change (Int.natAbs (((σ₀ i).val : ℤ) - (i.val : ℤ)) : ℝ) ≤ (4 : ℝ) * Real.logb 2 (4 : ℝ)
    rw [hlog4]
    have hnat : Int.natAbs (((σ₀ i).val : ℤ) - (i.val : ℤ)) ≤ 8 := by
      fin_cases i <;> decide
    linarith [show (Int.natAbs (((σ₀ i).val : ℤ) - (i.val : ℤ)) : ℝ) ≤ 8 by exact_mod_cast hnat]
  exact ⟨x, σ₀, rfl, hne, hopt, hmem, hprom⟩

end Papers.arxiv_2502_00841
