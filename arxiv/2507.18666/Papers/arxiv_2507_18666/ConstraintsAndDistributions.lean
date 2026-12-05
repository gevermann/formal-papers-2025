module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Fidalgo, Puyuan Ye, "Simulating
   Evolvability as a Learning Algorithm: Empirical Investigations on Distribution Sensitivity,
   Robustness, and Constraint Tradeoffs", arXiv:2507.18666, https://arxiv.org/abs/2507.18666.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18666.MonotoneEvolvability
import CslibFrontier.Probability.PMF
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neutral Plateaus, Initialization Constraints, and Majority Distribution Sensitivity
(`arXiv:2507.18666`, Sections 4–6)

This module formalizes the mathematical mechanisms behind the three experimental axes of Fidalgo and
Ye (`arXiv:2507.18666`, Sections 4, 5.2–5.4, and 6):

1. **Strictly beneficial (`no-neutral`) step-count bound and plateau vulnerability
   (`main.tex:169-170, 236, 351-355, 442-444`)**:
   - Every chain of `m` strictly beneficial transitions (`Δv ≥ t > 0`) has length `m ≤ ⌊2 / t⌋`.
   - In general conjunctions (`SignedLiteralSet n`), both inactive polarity flips (`j ∉ support`)
     and single-bit polarity flips when at least two active literals conflict with the target
     produce
     exact fitness-invariant steps (`Δperf = 0`). Consequently, for every `n ≥ 2` (and in particular
     at the plateau dimension `n = 10` highlighted in `main.tex:236, 442`), there exist states from
     which the strictly beneficial mutator halts with probability `1` at `perf = 0`, whereas
     Valiant's neutral-permitting mutator reaches the exact target (`perf = 1`) with probability `1`
     in `2` generations.
2. **Arbitrary vs. fixed initialization (`main.tex:167, 171, 279-314`)**:
   - `IsEvolvableAt` implies `IsFixedInitEvolvableAt` for every initial hypothesis `rInit`, whereas
     the converse fails strictly on `BitString 5`.
3. **Symmetry and distributional sensitivity of `k`-subset majority (`main.tex:159-163, 176-178,
   389-391, 444`)**:
   - Under any coordinate-permutation-invariant distribution (including `uniformDist n` and
     `productBernoulliDist n p`), all `k`-subset majority hypotheses `majorityOn S` of equal subset
     size `|S| = k` have identical true performance with respect to `majority n`.
   - On `BitString 5` (`main.tex:123`), `3`-variable subset majority `majorityOn {0, 1, 2}` exhibits
     strict distributional sensitivity across full-support product Bernoulli distributions,
     exceeding the `0.95` validation threshold under strong positive bias while falling strictly
     below `0.95` under `uniformDist 5`.

## Main definitions

* `Papers.arxiv_2507_18666.flipPolarity`: flips the negation polarity bit of coordinate `j` in a
  `SignedLiteralSet n`.
* `Papers.arxiv_2507_18666.activePolarityFlipNeighborhood`: single-bit polarity-flip neighborhood
  over active support variables.
* `Papers.arxiv_2507_18666.permInput`: coordinate permutation action on `BitString n`.

## Main results

* `Papers.arxiv_2507_18666.strictlyBeneficial_chain_bound`: `m ≤ ⌊2 / t⌋` for any strictly
  beneficial trajectory.
* `Papers.arxiv_2507_18666.perf_generalConjunction_flipPolarity_of_notMem`,
  `Papers.arxiv_2507_18666.perf_uniformDist_generalConjunction_of_conflict`: exact neutral
  plateaus in `generalConjunction` from inactive polarity bits and conflicting active literals.
* `Papers.arxiv_2507_18666.generalConjunction_neutral_vs_strict_separation`,
  `Papers.arxiv_2507_18666.generalConjunction_plateau_separation_n10`: strict probability-`1`
  separation between neutral-permitting and strictly beneficial evolution (general `n ≥ 2` and
  `n = 10`).
* `Papers.arxiv_2507_18666.isFixedInitEvolvableAt_of_isEvolvableAt`,
  `Papers.arxiv_2507_18666.exists_fixedInitEvolvable_not_arbitraryEvolvable`: comparison of
  arbitrary and fixed initialization.
* `Papers.arxiv_2507_18666.perf_majority_majorityOn_eq_of_card_eq`,
  `Papers.arxiv_2507_18666.majority_distribution_sensitivity_n5`: permutation invariance and
  distributional sensitivity of `k`-subset majority.
-/

public section

namespace Papers.arxiv_2507_18666

open Finset
open scoped BigOperators ENNReal NNReal unitInterval

/-! ### Strictly beneficial trajectory length bound (`main.tex:169-170`) -/

private theorem strictlyBeneficial_telescope {R : Type*} (v : R → ℝ) {t : ℝ} {m : ℕ}
    (seq : Fin (m + 1) → R) (hstep : ∀ k : Fin m, v (seq k.castSucc) + t ≤ v (seq k.succ)) :
    v (seq 0) + m * t ≤ v (seq (Fin.last m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev := ih (fun i ↦ seq i.castSucc) (fun k ↦ hstep k.castSucc)
    have hlast := hstep (Fin.last m)
    simp only [Fin.castSucc_zero, Fin.succ_last] at hprev hlast
    push_cast
    linarith

/-- Any chain of `m` strictly beneficial transitions (`v(r_{k+1}) ≥ v(r_k) + t` with `t > 0`) on a
performance metric `perf D f (eval r) ∈ [-1, 1]` has length `m ≤ ⌊2 / t⌋` (`main.tex:169-170`). -/
theorem strictlyBeneficial_chain_bound {n m : ℕ} {R : Type*}
    (D : PMF (Cslib.BitString n)) (f : Cslib.BooleanFunction n)
    (eval : R → Cslib.BooleanFunction n) {t : ℝ} (ht : 0 < t)
    (seq : Fin (m + 1) → R)
    (hstep : ∀ k : Fin m, perf D f (eval (seq k.castSucc)) + t ≤ perf D f (eval (seq k.succ))) :
    m ≤ Nat.floor (2 / t) := by
  have htel := strictlyBeneficial_telescope (fun r ↦ perf D f (eval r)) seq hstep
  have h0 := (perf_mem_Icc D f (eval (seq 0))).1
  have h1 := (perf_mem_Icc D f (eval (seq (Fin.last m)))).2
  have hmle : (m : ℝ) ≤ 2 / t := (le_div_iff₀ ht).mpr (by linarith)
  exact Nat.le_floor hmle

/-! ### Arbitrary vs. fixed initialization (`main.tex:167, 171`) -/

/-- Arbitrary-initialization evolvability implies fixed-initialization evolvability for every
starting hypothesis `rInit : R` (`main.tex:167, 171`). -/
theorem isFixedInitEvolvableAt_of_isEvolvableAt {n : ℕ} {R : Type*} [DecidableEq R]
    {sys : EvolutionarySystem n R}
    {C : Cslib.MachineLearning.PACLearning.ConceptClass (Cslib.BitString n) Bool}
    {D : PMF (Cslib.BitString n)} {v : Cslib.BooleanFunction n → R → ℝ}
    {t ε δ : ℝ} {g : ℕ} (h : IsEvolvableAt sys C D v t ε δ g) (rInit : R) :
    IsFixedInitEvolvableAt sys rInit C D v t ε δ g := by
  rw [isFixedInitEvolvableAt_iff]
  rw [isEvolvableAt_iff] at h
  exact fun f hf ↦ h f hf rInit

/-- Fixed-initialization evolvability is strictly weaker than arbitrary-initialization evolvability:
on `BitString 5`, there exists a system that succeeds with probability `1` from `rInit` at
`ε = 0.05` (`main.tex:125`) while failing from another initial hypothesis in `R`. -/
theorem exists_fixedInitEvolvable_not_arbitraryEvolvable :
    ∃ (sys : EvolutionarySystem 5 Bool) (rInit : Bool)
      (C : Cslib.MachineLearning.PACLearning.ConceptClass (Cslib.BitString 5) Bool),
      C.Nonempty ∧
      IsFixedInitEvolvableAt sys rInit C (uniformDist 5)
        (fun f r ↦ perf (uniformDist 5) f (sys.eval r)) (1 / 100) (1 / 20) 0 1 ∧
      ¬IsEvolvableAt sys C (uniformDist 5)
        (fun f r ↦ perf (uniformDist 5) f (sys.eval r)) (1 / 100) (1 / 20) 0 1 := by
  let target : Cslib.BooleanFunction 5 := monotoneConjunction {0}
  let sys : EvolutionarySystem 5 Bool :=
    { eval := fun b ↦ if b then target else constantFalseHypothesis 5
      neighborhood := fun _ _ ↦ ∅ }
  refine ⟨sys, true, {target}, Set.singleton_nonempty target, ?_, ?_⟩
  · rw [isFixedInitEvolvableAt_iff]
    intro f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    have hempty : beneficialSet (∅ : Finset Bool)
        (fun r ↦ perf (uniformDist 5) target (sys.eval r)) (1 / 100) true = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro r hr
      exact notMem_empty r (mem_beneficialSet_iff.mp hr).1
    have hneut : neutralSet (∅ : Finset Bool)
        (fun r ↦ perf (uniformDist 5) target (sys.eval r)) (1 / 100) true = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro r hr
      exact notMem_empty r (mem_neutralSet_iff.mp hr).1
    rw [evolveMarkov_succ, mutatorStepPMF_of_empty hempty hneut, PMF.pure_bind]
    have hgood :
        true ∈ {r : Bool | 1 - (1 / 20 : ℝ) < perf (uniformDist 5) target (sys.eval r)} := by
      simp only [Set.mem_ofPred_eq, sys, ↓reduceIte, perf_self]
      norm_num
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_left hgood]
    simp
  · intro hall
    rw [isEvolvableAt_iff] at hall
    have hfalse := hall target (Set.mem_singleton target) false
    have hempty : beneficialSet (∅ : Finset Bool)
        (fun r ↦ perf (uniformDist 5) target (sys.eval r)) (1 / 100) false = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro r hr
      exact notMem_empty r (mem_beneficialSet_iff.mp hr).1
    have hneut : neutralSet (∅ : Finset Bool)
        (fun r ↦ perf (uniformDist 5) target (sys.eval r)) (1 / 100) false = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro r hr
      exact notMem_empty r (mem_neutralSet_iff.mp hr).1
    rw [evolveMarkov_succ, mutatorStepPMF_of_empty hempty hneut, PMF.pure_bind] at hfalse
    have hperf0 : perf (uniformDist 5) target (constantFalseHypothesis 5) = 0 := by
      have hconst : constantFalseHypothesis 5 = fun x ↦ !monotoneConjunction ∅ x := by
        funext x
        rw [constantFalseHypothesis_apply]
        symm
        rw [Bool.not_eq_false', monotoneConjunction_eq_true_iff]
        intro i hi
        exact False.elim (notMem_empty i hi)
      rw [hconst, perf_not_right, perf_uniformDist_monotoneConjunction]
      simp only [union_empty, card_singleton, card_empty, pow_one, pow_zero]
      norm_num
    have hnotgood :
        false ∉ {r : Bool | 1 - (1 / 20 : ℝ) < perf (uniformDist 5) target (sys.eval r)} := by
      simp only [Set.mem_ofPred_eq, sys, Bool.false_eq_true, ↓reduceIte, hperf0]
      norm_num
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_right hnotgood] at hfalse
    simp at hfalse

/-! ### Exact neutral plateaus and strict separation in general conjunctions -/

/-- Flips the negation polarity bit at coordinate `j` in a `SignedLiteralSet n` (`main.tex:123`). -/
def flipPolarity {n : ℕ} (L : SignedLiteralSet n) (j : Fin n) : SignedLiteralSet n where
  support := L.support
  polarity := Function.update L.polarity j (!L.polarity j)

/-- Toggling the polarity bit of an inactive variable `j ∉ L.support` preserves the computed Boolean
function identically. -/
theorem generalConjunction_flipPolarity_of_notMem {n : ℕ} (L : SignedLiteralSet n) {j : Fin n}
    (hj : j ∉ L.support) :
    generalConjunction (flipPolarity L j) = generalConjunction L := by
  funext x
  rw [Bool.eq_iff_iff, generalConjunction_eq_true_iff, generalConjunction_eq_true_iff]
  refine forall₂_congr fun i hi ↦ ?_
  have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
  simp only [flipPolarity, Function.update_of_ne hij]

/-- Toggling an inactive polarity bit (`j ∉ L.support`) is fitness-invariant (`Δperf = 0`) under
every input distribution `D` and target `f` (`main.tex:236`). -/
theorem perf_generalConjunction_flipPolarity_of_notMem {n : ℕ}
    (D : PMF (Cslib.BitString n)) (f : Cslib.BooleanFunction n)
    (L : SignedLiteralSet n) {j : Fin n} (hj : j ∉ L.support) :
    perf D f (generalConjunction (flipPolarity L j)) = perf D f (generalConjunction L) := by
  rw [generalConjunction_flipPolarity_of_notMem L hj]

private def xorEquiv {n : ℕ} (p : Cslib.BitString n) : Cslib.BitString n ≃ Cslib.BitString n where
  toFun x i := x i ^^ p i
  invFun x i := x i ^^ p i
  left_inv x := by funext i; simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  right_inv x := by funext i; simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

private theorem sum_uniformDist_bitVal_generalConjunction {n : ℕ} (L : SignedLiteralSet n) :
    ∑ x : Cslib.BitString n,
      (uniformDist n x).toReal * Cslib.BitString.bitVal ℝ (generalConjunction L x) =
      (2⁻¹ : ℝ) ^ L.support.card := by
  let g : Cslib.BitString n → ℝ := fun y ↦
    (uniformDist n y).toReal * Cslib.BitString.bitVal ℝ (monotoneConjunction L.support y)
  have hcomp : ∑ x : Cslib.BitString n,
      (uniformDist n x).toReal * Cslib.BitString.bitVal ℝ (generalConjunction L x) =
      ∑ y : Cslib.BitString n, g y := by
    calc ∑ x : Cslib.BitString n,
          (uniformDist n x).toReal * Cslib.BitString.bitVal ℝ (generalConjunction L x)
        = ∑ x : Cslib.BitString n, g (xorEquiv L.polarity x) := by
          refine sum_congr rfl fun x _ ↦ ?_
          dsimp only [g]
          have hmass : uniformDist n (xorEquiv L.polarity x) = uniformDist n x := by
            simp only [uniformDist_eq, Cslib.Probability.PMF.uniformOfFintype_apply]
          have hgen : generalConjunction L x =
              monotoneConjunction L.support (xorEquiv L.polarity x) :=
            generalConjunction_eq_monotoneConjunction_xor L x
          rw [hmass, hgen]
      _ = ∑ y : Cslib.BitString n, g y := Equiv.sum_comp (xorEquiv L.polarity) g
  rw [hcomp, sum_uniformDist_bitVal_monotoneConjunction]

/-- When two general conjunctions disagree in polarity on a shared support variable
`i ∈ L₁.support ∩ L₂.support`, they cannot be simultaneously satisfied, and their uniform
performance depends solely on `|L₁.support|` and `|L₂.support|`. -/
theorem perf_uniformDist_generalConjunction_of_conflict {n : ℕ}
    (L₁ L₂ : SignedLiteralSet n) {i : Fin n}
    (hi₁ : i ∈ L₁.support) (hi₂ : i ∈ L₂.support) (hpol : L₁.polarity i ≠ L₂.polarity i) :
    perf (uniformDist n) (generalConjunction L₁) (generalConjunction L₂) =
      1 - 2 * (2⁻¹ : ℝ) ^ L₁.support.card - 2 * (2⁻¹ : ℝ) ^ L₂.support.card := by
  have hand_false : ∀ x : Cslib.BitString n,
      (generalConjunction L₁ x && generalConjunction L₂ x) = false := by
    intro x
    by_contra htrue
    rw [Bool.not_eq_false, Bool.and_eq_true, generalConjunction_eq_true_iff,
      generalConjunction_eq_true_iff] at htrue
    have h1 := htrue.1 i hi₁
    have h2 := htrue.2 i hi₂
    cases hx : x i <;> cases hp1 : L₁.polarity i <;> cases hp2 : L₂.polarity i
    all_goals simp_all
  have hdis : Cslib.MachineLearning.StatisticalQuery.disagreement (uniformDist n)
      (generalConjunction L₁) (generalConjunction L₂) =
      (2⁻¹ : ℝ) ^ L₁.support.card + (2⁻¹ : ℝ) ^ L₂.support.card := by
    unfold Cslib.MachineLearning.StatisticalQuery.disagreement
    have hterm : ∀ x : Cslib.BitString n,
        (uniformDist n x).toReal *
            (if generalConjunction L₁ x = generalConjunction L₂ x then 0 else 1) =
          (uniformDist n x).toReal * Cslib.BitString.bitVal ℝ (generalConjunction L₁ x) +
          (uniformDist n x).toReal * Cslib.BitString.bitVal ℝ (generalConjunction L₂ x) := by
      intro x
      have h0 : (if generalConjunction L₁ x = generalConjunction L₂ x then (0 : ℝ) else 1) =
          Cslib.BitString.bitVal ℝ (generalConjunction L₁ x) +
          Cslib.BitString.bitVal ℝ (generalConjunction L₂ x) -
          2 * Cslib.BitString.bitVal ℝ (generalConjunction L₁ x && generalConjunction L₂ x) := by
        cases generalConjunction L₁ x <;> cases generalConjunction L₂ x <;>
          norm_num [Cslib.BitString.bitVal]
      rw [h0, hand_false x]
      simp only [Cslib.BitString.bitVal_false]
      ring
    simp only [hterm, sum_add_distrib, sum_uniformDist_bitVal_generalConjunction]
  rw [perf_eq_one_sub_two_mul_disagreement, hdis]
  ring

/-- Single-bit polarity-flip neighborhood over active variables `L.support`. -/
def activePolarityFlipNeighborhood {n : ℕ} (L : SignedLiteralSet n) :
    Finset (SignedLiteralSet n) :=
  L.support.image (flipPolarity L)

/-- **Strict separation between neutral-permitting and strictly beneficial evolution on general
conjunctions (`main.tex:351-355, 442-444`)**. For any `n ≥ 2` and threshold `0 < t ≤ 1`, starting
from `L_init` (negated on both active coordinates `i₀, i₁`) toward `L_star = ⟨{i₀, i₁}, all-false⟩`
under `uniformDist n`:
1. Every strictly beneficial (`no-neutral`) trajectory halts immediately at `L_init` with
   `perf = 0` for all generation counts `g`.
2. Valiant's neutral-permitting mutator reaches `L_star` (`perf = 1`) with probability `1` in
   `2` generations (one neutral mutation followed by one beneficial mutation). -/
theorem generalConjunction_neutral_vs_strict_separation {n : ℕ} (hn : 2 ≤ n)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let L_star : SignedLiteralSet n := ⟨{i₀, i₁}, fun _ ↦ false⟩
    let L_init : SignedLiteralSet n := ⟨{i₀, i₁}, fun k ↦ decide (k = i₀ ∨ k = i₁)⟩
    let v : SignedLiteralSet n → ℝ :=
      fun L ↦ perf (uniformDist n) (generalConjunction L_star) (generalConjunction L)
    (∀ g : ℕ,
      evolveMarkov
        (fun L ↦ strictMutatorStepPMF (activePolarityFlipNeighborhood L) v t L) g L_init =
        PMF.pure L_init) ∧
    v L_init = 0 ∧
    evolveMarkov
      (fun L ↦ mutatorStepPMF (activePolarityFlipNeighborhood L) v t L) 2 L_init =
      PMF.pure L_star ∧
    v L_star = 1 := by
  intro i₀ i₁ L_star L_init v
  have hne01 : i₀ ≠ i₁ := by
    intro h
    have hval := congrArg Fin.val h
    simp [i₀, i₁] at hval
  have hcard : ({i₀, i₁} : Finset (Fin n)).card = 2 := card_pair hne01
  have hv_init : v L_init = 0 := by
    dsimp only [v]
    rw [perf_uniformDist_generalConjunction_of_conflict L_star L_init
      (mem_insert_self i₀ {i₁}) (mem_insert_self i₀ {i₁}) (by simp [L_star, L_init])]
    simp only [L_star, L_init, hcard]
    norm_num
  let L_mid₀ := flipPolarity L_init i₀
  let L_mid₁ := flipPolarity L_init i₁
  have hv_mid₀ : v L_mid₀ = 0 := by
    dsimp only [v]
    rw [perf_uniformDist_generalConjunction_of_conflict L_star L_mid₀
      (mem_insert_of_mem (mem_singleton_self i₁))
      (mem_insert_of_mem (mem_singleton_self i₁))
      (by simp [L_star, L_mid₀, flipPolarity, Function.update_of_ne hne01.symm, L_init])]
    simp only [L_star, L_mid₀, flipPolarity, L_init, hcard]
    norm_num
  have hv_mid₁ : v L_mid₁ = 0 := by
    dsimp only [v]
    rw [perf_uniformDist_generalConjunction_of_conflict L_star L_mid₁
      (mem_insert_self i₀ {i₁}) (mem_insert_self i₀ {i₁})
      (by simp [L_star, L_mid₁, flipPolarity, Function.update_of_ne hne01, L_init])]
    simp only [L_star, L_mid₁, flipPolarity, L_init, hcard]
    norm_num
  have hv_star : v L_star = 1 := perf_self (uniformDist n) (generalConjunction L_star)
  have hB_init : beneficialSet (activePolarityFlipNeighborhood L_init) v t L_init = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro L hL
    obtain ⟨hmem, hgain⟩ := mem_beneficialSet_iff.mp hL
    rcases mem_image.mp hmem with ⟨j, hj, rfl⟩
    simp only [L_init, mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl
    · change v L_init + t ≤ v L_mid₀ at hgain; linarith
    · change v L_init + t ≤ v L_mid₁ at hgain; linarith
  have hstrict : ∀ g : ℕ,
      evolveMarkov
        (fun L ↦ strictMutatorStepPMF (activePolarityFlipNeighborhood L) v t L) g L_init =
        PMF.pure L_init := by
    intro g
    cases g with
    | zero => exact evolveMarkov_zero _ L_init
    | succ g' =>
      rw [evolveMarkov_succ, strictMutatorStepPMF_of_empty hB_init, PMF.pure_bind]
  -- Step 1 from L_init selects from neutralSet ⊆ {L_mid₀, L_mid₁}:
  have hmid₀_neut : L_mid₀ ∈ neutralSet (activePolarityFlipNeighborhood L_init) v t L_init := by
    rw [mem_neutralSet_iff]
    exact ⟨mem_image_of_mem _ (mem_insert_self i₀ {i₁}), by linarith, by linarith⟩
  have hN_init : (neutralSet (activePolarityFlipNeighborhood L_init) v t L_init).Nonempty :=
    ⟨L_mid₀, hmid₀_neut⟩
  -- Compute beneficialSet at L_mid₀ and L_mid₁: both equal {L_star}!
  have hflip_00 : flipPolarity L_mid₀ i₀ = L_init := by
    ext k
    · rfl
    · by_cases hk : k = i₀
      · subst hk; simp [flipPolarity, L_mid₀, L_init]
      · simp [flipPolarity, L_mid₀]
  have hflip_01 : flipPolarity L_mid₀ i₁ = L_star := by
    ext k
    · rfl
    · by_cases hk1 : k = i₁
      · subst hk1; simp [flipPolarity, L_mid₀, L_init, L_star, hne01.symm]
      · by_cases hk0 : k = i₀
        · subst hk0; simp [flipPolarity, L_mid₀, L_init, L_star, hne01]
        · simp [flipPolarity, L_mid₀, L_init, L_star, hk0, hk1]
  have hflip_11 : flipPolarity L_mid₁ i₁ = L_init := by
    ext k
    · rfl
    · by_cases hk : k = i₁
      · subst hk; simp [flipPolarity, L_mid₁, L_init]
      · simp [flipPolarity, L_mid₁]
  have hflip_10 : flipPolarity L_mid₁ i₀ = L_star := by
    ext k
    · rfl
    · by_cases hk0 : k = i₀
      · subst hk0; simp [flipPolarity, L_mid₁, L_init, L_star, hne01]
      · by_cases hk1 : k = i₁
        · subst hk1; simp [flipPolarity, L_mid₁, L_init, L_star, hne01.symm]
        · simp [flipPolarity, L_mid₁, L_init, L_star, hk0, hk1]
  have hB_mid₀ : beneficialSet (activePolarityFlipNeighborhood L_mid₀) v t L_mid₀ = {L_star} := by
    ext L
    rw [mem_beneficialSet_iff, mem_singleton]
    constructor
    · rintro ⟨hmem, hgain⟩
      rcases mem_image.mp hmem with ⟨j, hj, rfl⟩
      simp only [L_mid₀, flipPolarity, L_init, mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl
      · rw [hflip_00] at hgain; exfalso; linarith
      · exact hflip_01
    · rintro rfl
      refine ⟨?_, by linarith⟩
      rw [← hflip_01]
      exact mem_image_of_mem _ (mem_insert_of_mem (mem_singleton_self i₁))
  have hB_mid₁ : beneficialSet (activePolarityFlipNeighborhood L_mid₁) v t L_mid₁ = {L_star} := by
    ext L
    rw [mem_beneficialSet_iff, mem_singleton]
    constructor
    · rintro ⟨hmem, hgain⟩
      rcases mem_image.mp hmem with ⟨j, hj, rfl⟩
      simp only [L_mid₁, flipPolarity, L_init, mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact hflip_10
      · rw [hflip_11] at hgain; exfalso; linarith
    · rintro rfl
      refine ⟨?_, by linarith⟩
      rw [← hflip_10]
      exact mem_image_of_mem _ (mem_insert_self i₀ {i₁})
  have hpmf_eq_pure : ∀ (p : PMF (SignedLiteralSet n)),
      (∀ x ∈ p.support, x = L_star) → p = PMF.pure L_star := by
    intro p hp
    ext Q
    by_cases hQ : Q = L_star
    · subst hQ
      rw [PMF.pure_apply_self]
      have hsum := p.tsum_coe
      have hsingle : ∑' x, p x = p L_star :=
        tsum_eq_single L_star fun x hx ↦
          not_not.mp ((PMF.mem_support_iff p x).not.mp fun hmem ↦ hx (hp x hmem))
      exact hsingle.symm.trans hsum
    · rw [PMF.pure_apply_of_ne _ _ hQ]
      exact not_not.mp ((PMF.mem_support_iff p Q).not.mp fun hmem ↦ hQ (hp Q hmem))
  have hevolve2 :
      evolveMarkov (fun L ↦ mutatorStepPMF (activePolarityFlipNeighborhood L) v t L) 2 L_init =
        PMF.pure L_star := by
    apply hpmf_eq_pure
    intro Q hQ
    rw [evolveMarkov_succ, PMF.mem_support_bind_iff] at hQ
    rcases hQ with ⟨opt1, hopt1, hQ1⟩
    rw [mutatorStepPMF_of_beneficial_empty_of_neutral_nonempty hB_init hN_init,
      PMF.mem_support_map_iff] at hopt1
    rcases hopt1 with ⟨M, hM, rfl⟩
    rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at hM
    have hMmem := (mem_neutralSet_iff.mp hM).1
    rcases mem_image.mp hMmem with ⟨j, hj, rfl⟩
    simp only [L_init, mem_insert, mem_singleton] at hj
    dsimp only at hQ1
    rw [evolveMarkov_succ, PMF.mem_support_bind_iff] at hQ1
    rcases hQ1 with ⟨opt2, hopt2, hQ2⟩
    rcases hj with rfl | rfl
    · have hneB₀ : (beneficialSet (activePolarityFlipNeighborhood L_mid₀) v t L_mid₀).Nonempty := by
        rw [hB_mid₀]; exact singleton_nonempty L_star
      rw [mutatorStepPMF_of_beneficial_nonempty hneB₀, PMF.mem_support_map_iff] at hopt2
      rcases hopt2 with ⟨R', hR', rfl⟩
      rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff, hB_mid₀, mem_singleton] at hR'
      subst hR'
      dsimp only at hQ2
      simpa only [evolveMarkov_zero, PMF.mem_support_pure_iff] using hQ2
    · have hneB₁ : (beneficialSet (activePolarityFlipNeighborhood L_mid₁) v t L_mid₁).Nonempty := by
        rw [hB_mid₁]; exact singleton_nonempty L_star
      rw [mutatorStepPMF_of_beneficial_nonempty hneB₁, PMF.mem_support_map_iff] at hopt2
      rcases hopt2 with ⟨R', hR', rfl⟩
      rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff, hB_mid₁, mem_singleton] at hR'
      subst hR'
      dsimp only at hQ2
      simpa only [evolveMarkov_zero, PMF.mem_support_pure_iff] using hQ2
  exact ⟨hstrict, hv_init, hevolve2, hv_star⟩

/-- Instantiation at the critical dimension `n = 10` (`main.tex:36, 234-236, 442`) and step
threshold `t = 1 / 100 = 0.01` (`main.tex:125`). -/
theorem generalConjunction_plateau_separation_n10 :
    let i₀ : Fin 10 := ⟨0, by omega⟩
    let i₁ : Fin 10 := ⟨1, by omega⟩
    let L_star : SignedLiteralSet 10 := ⟨{i₀, i₁}, fun _ ↦ false⟩
    let L_init : SignedLiteralSet 10 := ⟨{i₀, i₁}, fun k ↦ decide (k = i₀ ∨ k = i₁)⟩
    let v : SignedLiteralSet 10 → ℝ :=
      fun L ↦ perf (uniformDist 10) (generalConjunction L_star) (generalConjunction L)
    evolveMarkov
      (fun L ↦ strictMutatorStepPMF (activePolarityFlipNeighborhood L) v (1 / 100) L) 500 L_init =
      PMF.pure L_init ∧
    evolveMarkov
      (fun L ↦ mutatorStepPMF (activePolarityFlipNeighborhood L) v (1 / 100) L) 2 L_init =
      PMF.pure L_star := by
  have h := generalConjunction_neutral_vs_strict_separation (n := 10) (by omega)
    (t := 1 / 100) (by norm_num) (by norm_num)
  exact ⟨h.1 500, h.2.2.1⟩

/-! ### Permutation symmetry and distributional sensitivity of `k`-subset majority -/

/-- Coordinate-permutation action on `BitString n`. -/
def permInput {n : ℕ} (π : Equiv.Perm (Fin n)) : Cslib.BitString n ≃ Cslib.BitString n where
  toFun x i := x (π i)
  invFun x i := x (π.symm i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

/-- `productBernoulliDist n p` is invariant under every coordinate permutation `π`. -/
theorem productBernoulliDist_permInput {n : ℕ} (p : I) (π : Equiv.Perm (Fin n))
    (x : Cslib.BitString n) :
    productBernoulliDist n p (permInput π x) = productBernoulliDist n p x := by
  rw [productBernoulliDist_apply, productBernoulliDist_apply]
  exact Equiv.prod_comp π fun i ↦ Cslib.Probability.PMF.coin p (x i)

/-- `uniformDist n` is invariant under every coordinate permutation `π`. -/
theorem uniformDist_permInput {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Cslib.BitString n) :
    uniformDist n (permInput π x) = uniformDist n x := by
  simp only [uniformDist_eq, Cslib.Probability.PMF.uniformOfFintype_apply]

/-- `majorityOn S (permInput π x)` equals `majorityOn (S.map π.toEmbedding) x`. -/
theorem majorityOn_permInput {n : ℕ} (S : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (x : Cslib.BitString n) :
    majorityOn S (permInput π x) = majorityOn (S.map π.toEmbedding) x := by
  rw [Bool.eq_iff_iff, majorityOn_eq_true_iff, majorityOn_eq_true_iff, card_map]
  have hcard : #{i ∈ S | permInput π x i = true} = #{j ∈ S.map π.toEmbedding | x j = true} := by
    refine Finset.card_bij (fun i _ ↦ π i) ?_ ?_ ?_
    · intro i hi
      rcases mem_filter.mp hi with ⟨hiS, hx⟩
      exact mem_filter.mpr ⟨mem_map_of_mem π.toEmbedding hiS, hx⟩
    · intro i₁ _ i₂ _ h
      exact π.injective h
    · intro j hj
      rcases mem_filter.mp hj with ⟨hjMap, hxj⟩
      rcases mem_map.mp hjMap with ⟨i, hiS, rfl⟩
      exact ⟨i, mem_filter.mpr ⟨hiS, hxj⟩, rfl⟩
  rw [hcard]

/-- `majority n` is invariant under every coordinate permutation `π`. -/
theorem majority_permInput {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Cslib.BitString n) :
    majority n (permInput π x) = majority n x := by
  have huniv : (univ : Finset (Fin n)).map π.toEmbedding = univ :=
    eq_univ_of_forall fun j ↦ mem_map.mpr ⟨π.symm j, mem_univ _, π.apply_symm_apply j⟩
  rw [← majorityOn_univ, majorityOn_permInput, huniv, majorityOn_univ]

private theorem exists_perm_map_eq_of_card_eq {n : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hcard : S₁.card = S₂.card) :
    ∃ π : Equiv.Perm (Fin n), S₁.map π.toEmbedding = S₂ := by
  have hc : S₁ᶜ.card = S₂ᶜ.card := by rw [card_compl, card_compl, hcard]
  let e1 : ↥S₁ ≃ ↥S₂ := Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hcard])
  let e2 : ↥(S₁ᶜ) ≃ ↥(S₂ᶜ) := Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hc])
  let π : Equiv.Perm (Fin n) :=
    { toFun := fun i ↦ if hi : i ∈ S₁ then (e1 ⟨i, hi⟩).1 else (e2 ⟨i, mem_compl.mpr hi⟩).1
      invFun := fun j ↦
        if hj : j ∈ S₂ then (e1.symm ⟨j, hj⟩).1 else (e2.symm ⟨j, mem_compl.mpr hj⟩).1
      left_inv := fun i ↦ by
        by_cases hi : i ∈ S₁
        · simp only [hi, ↓reduceDIte, (e1 ⟨i, hi⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
        · have hnot2 : (e2 ⟨i, mem_compl.mpr hi⟩).1 ∉ S₂ :=
            mem_compl.mp (e2 ⟨i, mem_compl.mpr hi⟩).2
          simp only [hi, ↓reduceDIte, hnot2, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun j ↦ by
        by_cases hj : j ∈ S₂
        · simp only [hj, ↓reduceDIte, (e1.symm ⟨j, hj⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
        · have hnot1 : (e2.symm ⟨j, mem_compl.mpr hj⟩).1 ∉ S₁ :=
            mem_compl.mp (e2.symm ⟨j, mem_compl.mpr hj⟩).2
          simp only [hj, ↓reduceDIte, hnot1, Subtype.coe_eta, Equiv.apply_symm_apply] }
  refine ⟨π, ?_⟩
  ext j
  simp only [mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [π, Equiv.coe_fn_mk, hi, ↓reduceDIte, (e1 ⟨i, hi⟩).2]
  · intro hj
    refine ⟨(e1.symm ⟨j, hj⟩).1, (e1.symm ⟨j, hj⟩).2, ?_⟩
    simp only [π, Equiv.coe_fn_mk, (e1.symm ⟨j, hj⟩).2, ↓reduceDIte, Subtype.coe_eta,
      Equiv.apply_symm_apply]

/-- **Equal-size `k`-subset majority invariance (`main.tex:176-178`)**: under any coordinate-
permutation-invariant distribution `D` on `BitString n` (such as `uniformDist n` or
`productBernoulliDist n p`), all `k`-variable subset majorities `majorityOn S` of equal cardinality
`|S₁| = |S₂|` have identical true performance with respect to `majority n`. -/
theorem perf_majority_majorityOn_eq_of_card_eq {n : ℕ} (D : PMF (Cslib.BitString n))
    (hD : ∀ (π : Equiv.Perm (Fin n)) (x : Cslib.BitString n), D (permInput π x) = D x)
    {S₁ S₂ : Finset (Fin n)} (hcard : S₁.card = S₂.card) :
    perf D (majority n) (majorityOn S₁) = perf D (majority n) (majorityOn S₂) := by
  obtain ⟨π, rfl⟩ := exists_perm_map_eq_of_card_eq hcard
  have hmaj : majority n ∘ permInput π = majority n := funext (majority_permInput π)
  have hsub : majorityOn S₁ ∘ permInput π = majorityOn (S₁.map π.toEmbedding) :=
    funext (majorityOn_permInput S₁ π)
  calc perf D (majority n) (majorityOn S₁)
      = perf D (majority n ∘ permInput π) (majorityOn S₁ ∘ permInput π) :=
        (perf_comp_equiv D (permInput π) (hD π) (majority n) (majorityOn S₁)).symm
    _ = perf D (majority n) (majorityOn (S₁.map π.toEmbedding)) := by rw [hmaj, hsub]

/-- Dominant-label performance lower bound: if `f` and `r` each disagree with a constant bit `b`
with probability at most `δ₁` and `δ₂` under `D`, then `perf D f r ≥ 1 - 2 * (δ₁ + δ₂)`. -/
theorem perf_ge_of_disagreement_const {n : ℕ} (D : PMF (Cslib.BitString n))
    (f r : Cslib.BooleanFunction n) (b : Bool) {δ₁ δ₂ : ℝ}
    (hf : Cslib.MachineLearning.StatisticalQuery.disagreement D f (fun _ ↦ b) ≤ δ₁)
    (hr : Cslib.MachineLearning.StatisticalQuery.disagreement D r (fun _ ↦ b) ≤ δ₂) :
    1 - 2 * (δ₁ + δ₂) ≤ perf D f r := by
  have htri : Cslib.MachineLearning.StatisticalQuery.disagreement D f r ≤
      Cslib.MachineLearning.StatisticalQuery.disagreement D f (fun _ ↦ b) +
      Cslib.MachineLearning.StatisticalQuery.disagreement D r (fun _ ↦ b) := by
    unfold Cslib.MachineLearning.StatisticalQuery.disagreement
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ ↦ ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    cases f x <;> cases r x <;> cases b <;> norm_num
  rw [perf_eq_one_sub_two_mul_disagreement]
  linarith

/-- **Distributional sensitivity of `k`-subset majority on `BitString 5`** (`main.tex:123, 125,
159-163, 389-391, 444`): for `3`-subset majority `majorityOn {0, 1, 2}` on `5`-bit inputs, there
exist two full-support product Bernoulli distributions `D_skew` and `D_unif = uniformDist 5` such
that true performance exceeds the `0.95` validation threshold under `D_skew` (`perf > 19 / 20`)
while falling strictly below `0.95` under `D_unif` (`perf < 19 / 20`). -/
theorem majority_distribution_sensitivity_n5 :
    let S : Finset (Fin 5) := {0, 1, 2}
    let p_skew : I := ⟨499 / 500, by constructor <;> norm_num⟩
    let D_skew := productBernoulliDist 5 p_skew
    (D_skew.support = Set.univ) ∧
    (uniformDist 5).support = Set.univ ∧
    (19 / 20 : ℝ) < perf D_skew (majority 5) (majorityOn S) ∧
    perf (uniformDist 5) (majority 5) (majorityOn S) < (19 / 20 : ℝ) := by
  intro S p_skew D_skew
  -- 1. Full support of D_skew:
  have hsupp_skew : D_skew.support = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true, PMF.mem_support_iff, D_skew, productBernoulliDist_apply,
      Finset.prod_ne_zero_iff, mem_univ, forall_true_left]
    intro i
    rw [Cslib.Probability.PMF.coin_apply]
    cases x i
    · simp [p_skew]
      norm_num
    · simp [p_skew]
  -- 2. Full support of uniformDist 5:
  have hcard5 : Fintype.card (Cslib.BitString 5) = 32 := by
    change Fintype.card (Fin 5 → Bool) = 32
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  have hsupp_unif : (uniformDist 5).support = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true, PMF.mem_support_iff, uniformDist_eq,
      Cslib.Probability.PMF.uniformOfFintype_apply, hcard5]
    norm_num
  -- 3. Coordinate false-probability under D_skew equals 1 / 500:
  have hD_eq : D_skew =
      Cslib.Probability.PMF.pi (fun _ : Fin 5 ↦ Cslib.Probability.PMF.coin p_skew) :=
    PMF.ext fun x ↦ by
      rw [Cslib.Probability.PMF.pi_apply]
      exact productBernoulliDist_apply 5 p_skew x
  have hcoord : ∀ i : Fin 5,
      ∑ x : Cslib.BitString 5, (D_skew x).toReal * (if x i = true then (0 : ℝ) else 1) =
        1 / 500 := by
    intro i
    rw [hD_eq]
    have hpi := Cslib.Probability.PMF.sum_pi_mul_eval
      (fun _ : Fin 5 ↦ Cslib.Probability.PMF.coin p_skew) i
      (fun b : Bool ↦ if b = true then (0 : ℝ) else 1)
    rw [hpi, Fintype.sum_bool]
    simp only [↓reduceIte, mul_zero, Bool.false_eq_true, mul_one, zero_add,
      Cslib.Probability.PMF.coin_apply_toReal, p_skew]
    norm_num
  -- Bound disagreement of majority 5 with constant `true` by union bound ≤ 5 / 500:
  have hdis_maj :
      Cslib.MachineLearning.StatisticalQuery.disagreement D_skew (majority 5) (fun _ ↦ true) ≤
        5 / 500 := by
    unfold Cslib.MachineLearning.StatisticalQuery.disagreement
    calc ∑ x : Cslib.BitString 5, (D_skew x).toReal * (if majority 5 x = true then 0 else 1)
        ≤ ∑ x : Cslib.BitString 5,
            (D_skew x).toReal * ∑ i : Fin 5, (if x i = true then (0 : ℝ) else 1) := by
          refine sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          by_cases hmaj : majority 5 x = true
          · rw [ite_eq_left hmaj]
            exact sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
          · rw [ite_eq_right hmaj]
            have hall_not : ¬∀ i : Fin 5, x i = true := by
              intro hall
              apply hmaj
              rw [Cslib.majority_eq_true_iff]
              have hw : Cslib.BitString.weight x = 5 := by
                rw [Cslib.BitString.weight, filter_true_of_mem (fun i _ ↦ hall i), card_univ,
                  Fintype.card_fin]
              omega
            push Not at hall_not
            rcases hall_not with ⟨i₀, hi₀⟩
            have hle1 : (1 : ℝ) ≤ if x i₀ = true then 0 else 1 := by simp [hi₀]
            exact hle1.trans (single_le_sum
              (f := fun i : Fin 5 ↦ if x i = true then (0 : ℝ) else 1)
              (fun i _ ↦ by split_ifs <;> norm_num) (mem_univ i₀))
      _ = ∑ i : Fin 5,
            ∑ x : Cslib.BitString 5, (D_skew x).toReal * (if x i = true then (0 : ℝ) else 1) := by
          simp only [mul_sum]
          exact sum_comm
      _ = 5 / 500 := by
          simp only [hcoord, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
  -- Bound disagreement of majorityOn S with constant `true` by union bound ≤ 5 / 500:
  have hdis_sub :
      Cslib.MachineLearning.StatisticalQuery.disagreement D_skew (majorityOn S) (fun _ ↦ true) ≤
        5 / 500 := by
    unfold Cslib.MachineLearning.StatisticalQuery.disagreement
    calc ∑ x : Cslib.BitString 5, (D_skew x).toReal * (if majorityOn S x = true then 0 else 1)
        ≤ ∑ x : Cslib.BitString 5,
            (D_skew x).toReal * ∑ i : Fin 5, (if x i = true then (0 : ℝ) else 1) := by
          refine sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          by_cases hsub : majorityOn S x = true
          · rw [ite_eq_left hsub]
            exact sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
          · rw [ite_eq_right hsub]
            have hall_not : ¬∀ i : Fin 5, x i = true := by
              intro hall
              apply hsub
              rw [majorityOn_eq_true_iff]
              have hfilt : #{i ∈ S | x i = true} = S.card :=
                Finset.card_bij (fun i _ ↦ i) (fun _ hi ↦ (mem_filter.mp hi).1)
                  (fun _ _ _ _ h ↦ h) fun i hi ↦ ⟨i, mem_filter.mpr ⟨hi, hall i⟩, rfl⟩
              rw [hfilt]
              have hScard : S.card = 3 := by decide
              omega
            push Not at hall_not
            rcases hall_not with ⟨i₀, hi₀⟩
            have hle1 : (1 : ℝ) ≤ if x i₀ = true then 0 else 1 := by simp [hi₀]
            exact hle1.trans (single_le_sum
              (f := fun i : Fin 5 ↦ if x i = true then (0 : ℝ) else 1)
              (fun i _ ↦ by split_ifs <;> norm_num) (mem_univ i₀))
      _ = ∑ i : Fin 5,
            ∑ x : Cslib.BitString 5, (D_skew x).toReal * (if x i = true then (0 : ℝ) else 1) := by
          simp only [mul_sum]
          exact sum_comm
      _ = 5 / 500 := by
          simp only [hcoord, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
  have hhigh : (19 / 20 : ℝ) < perf D_skew (majority 5) (majorityOn S) := by
    have hge := perf_ge_of_disagreement_const D_skew (majority 5) (majorityOn S) true
      hdis_maj hdis_sub
    linarith
  -- 4. Under uniformDist 5, witness x_bad = fun i => decide (i.val < 2) where majorityOn S = true
  --    and majority 5 = false, giving disagreement ≥ 1 / 32 and perf ≤ 15 / 16 < 19 / 20:
  let x_bad : Cslib.BitString 5 := fun i ↦ decide (i.val < 2)
  have hx_maj : majority 5 x_bad = false := by
    rw [Bool.eq_false_iff, Ne, Cslib.majority_eq_true_iff]
    have hw : Cslib.BitString.weight x_bad = 2 := by decide
    omega
  have hx_sub : majorityOn S x_bad = true := by
    rw [majorityOn_eq_true_iff]
    have hScard : S.card = 3 := by decide
    have hfilt : #{i ∈ S | x_bad i = true} = 2 := by decide
    omega
  have hdis_unif : (1 / 32 : ℝ) ≤
      Cslib.MachineLearning.StatisticalQuery.disagreement (uniformDist 5)
        (majority 5) (majorityOn S) := by
    unfold Cslib.MachineLearning.StatisticalQuery.disagreement
    have hsingle := single_le_sum
      (f := fun x : Cslib.BitString 5 ↦
        (uniformDist 5 x).toReal * (if majority 5 x = majorityOn S x then (0 : ℝ) else 1))
      (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
      (mem_univ x_bad)
    have hval : (uniformDist 5 x_bad).toReal *
        (if majority 5 x_bad = majorityOn S x_bad then (0 : ℝ) else 1) = 1 / 32 := by
      rw [hx_maj, hx_sub, uniformDist_eq, Cslib.Probability.PMF.uniformOfFintype_apply, hcard5]
      norm_num
    linarith
  have hlow : perf (uniformDist 5) (majority 5) (majorityOn S) < (19 / 20 : ℝ) := by
    rw [perf_eq_one_sub_two_mul_disagreement]
    linarith
  exact ⟨hsupp_skew, hsupp_unif, hhigh, hlow⟩

end Papers.arxiv_2507_18666
