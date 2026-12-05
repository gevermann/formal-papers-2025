module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Raman, Holly Wiberg, "Matching with
   Choice: Menu Design for Patient--Provider Assignment", arXiv:2502.10353 (v3),
   https://arxiv.org/abs/2502.10353. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.ProductPartition
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2502_10353.Defs

import PaperLib.Computability.Complexity.BinaryArithmetic
import PaperLib.Computability.Complexity.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Computational Intractability of Menu Design (`arXiv:2502.10353v3`, Section 4.1)

Formalizes the NP-hardness result of Section 4.1 (`\label{subsec:fundamental_limits}`,
`\label{thm:nphard}`) and Appendix E.1 (`\label{app:intractability_proof}`) of
`arXiv:2502.10353v3`, using the unconditional NP-hardness theorem
`Computability.productPartitionLanguage_isNPHard` for `thm_nphard` and `thm_nphard_general`:

1. **Menu optimization decision language**: `MenuOptDecisionInstance`,
   `serializeMenuOpt`/`deserializeMenuOpt`, `expectedBernoulliWelfare`, `menuOptDecisionLanguage`,
   and `unitTwoMenuOptDecisionLanguage`.
2. **Exact unit-capacity Bernoulli welfare and reduction**: `expectedBernoulliWelfare_unitCap_eq`,
   `natSqrtBinary`, `productPartitionToMenuOpt`, `productPartitionToMenuOpt_unbiased_noise`, and
   `productPartitionToMenuOpt_mem_iff`.
3. **NP-Hardness**: `thm_nphard`, `thm_nphard_general`, and `unitTwoMenuOptDecision_witnesses` via
   `Computability.productPartitionLanguage_isNPHard`.

## Source correspondence

* `sections/complexity.tex`, lines 11–21 (`\label{thm:nphard}`).
* `appendix/menu_limit_proofs.tex`, lines 4–33 (`\label{app:intractability_proof}`).
-/

namespace Papers.arxiv_2502_10353

open scoped BigOperators Matrix

public noncomputable section

/-! ## Section 1: Menu Optimization Decision Problem & Bernoulli Welfare -/

/-- Decision instance for independent-Bernoulli menu optimization with rational exit utility
$\gamma = \mathrm{exitNum}/\mathrm{exitDen}$, Bernoulli probabilities $q_{i, j}$, and target
$\tau = \mathrm{targetNum}/\mathrm{targetDen}$. -/
@[ext]
structure MenuOptDecisionInstance where
  /-- Number of patients $N$. -/
  numPatients : ℕ
  /-- Number of providers $M$. -/
  numProviders : ℕ
  /-- Maximum menu size $k$. -/
  menuLimit : ℕ
  /-- Provider capacities $\bar{c}_1, \dots, \bar{c}_M$. -/
  cap : List ℕ
  /-- Numerator of the uniform exit utility $\gamma$. -/
  exitNum : ℕ
  /-- Denominator of the uniform exit utility $\gamma$. -/
  exitDen : ℕ
  /-- Row-major numerators of the Bernoulli match probabilities $q_{i, j}$. -/
  bernNum : List ℕ
  /-- Row-major denominators of the Bernoulli match probabilities $q_{i, j}$. -/
  bernDen : List ℕ
  /-- Numerator of the expected-welfare threshold $\tau$. -/
  targetNum : ℕ
  /-- Denominator of the expected-welfare threshold $\tau$. -/
  targetDen : ℕ

/-- Flat `List ℕ` serialization of a `MenuOptDecisionInstance` with length-prefixed header. -/
def serializeMenuOpt (inst : MenuOptDecisionInstance) : List ℕ :=
  [inst.numPatients, inst.numProviders, inst.menuLimit, inst.exitNum, inst.exitDen,
    inst.targetNum, inst.targetDen, inst.cap.length, inst.bernNum.length, inst.bernDen.length] ++
    inst.cap ++ inst.bernNum ++ inst.bernDen

/-- Total deserialization left-inverse to `serializeMenuOpt` on all `List ℕ` inputs. -/
def deserializeMenuOpt (ds : List ℕ) : MenuOptDecisionInstance :=
  let l1 := min (ds.getD 7 0) ds.length
  let l2 := min (ds.getD 8 0) ds.length
  let l3 := min (ds.getD 9 0) ds.length
  { numPatients := ds.getD 0 0, numProviders := ds.getD 1 0, menuLimit := ds.getD 2 0
    cap := (List.range l1).map fun r ↦ ds.getD (10 + r) 0
    exitNum := ds.getD 3 0, exitDen := ds.getD 4 0
    bernNum := (List.range l2).map fun r ↦ ds.getD (10 + l1 + r) 0
    bernDen := (List.range l3).map fun r ↦ ds.getD (10 + l1 + l2 + r) 0
    targetNum := ds.getD 5 0, targetDen := ds.getD 6 0 }

private lemma list_slice_append (a b c : List ℕ) (off : ℕ) (hoff : off = a.length) :
    (List.range b.length).map (fun r ↦ (a ++ b ++ c).getD (off + r) 0) = b := by
  subst hoff; refine List.ext_getElem (by simp) fun r hr _ ↦ ?_
  rw [List.length_map, List.length_range] at hr
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.append_assoc,
    List.getElem?_append_right (by omega), show a.length + r - a.length = r by omega,
    List.getElem?_append_left hr, List.getElem?_eq_getElem hr, Option.getD_some]

theorem deserializeMenuOpt_serializeMenuOpt (inst : MenuOptDecisionInstance) :
    deserializeMenuOpt (serializeMenuOpt inst) = inst := by
  let hdr : List ℕ :=
    [inst.numPatients, inst.numProviders, inst.menuLimit, inst.exitNum, inst.exitDen,
      inst.targetNum, inst.targetDen, inst.cap.length, inst.bernNum.length, inst.bernDen.length]
  have hhdr : hdr.length = 10 := rfl
  have hds : serializeMenuOpt inst = hdr ++ inst.cap ++ inst.bernNum ++ inst.bernDen := rfl
  have hlen : (serializeMenuOpt inst).length =
      10 + inst.cap.length + inst.bernNum.length + inst.bernDen.length := by
    rw [hds]; simp only [hdr, List.length_append, List.length_cons, List.length_nil]
  have h1 : min ((serializeMenuOpt inst).getD 7 0) (serializeMenuOpt inst).length =
      inst.cap.length := by
    rw [show (serializeMenuOpt inst).getD 7 0 = inst.cap.length from rfl, hlen]; omega
  have h2 : min ((serializeMenuOpt inst).getD 8 0) (serializeMenuOpt inst).length =
      inst.bernNum.length := by
    rw [show (serializeMenuOpt inst).getD 8 0 = inst.bernNum.length from rfl, hlen]; omega
  have h3 : min ((serializeMenuOpt inst).getD 9 0) (serializeMenuOpt inst).length =
      inst.bernDen.length := by
    rw [show (serializeMenuOpt inst).getD 9 0 = inst.bernDen.length from rfl, hlen]; omega
  refine MenuOptDecisionInstance.ext rfl rfl rfl ?_ rfl rfl ?_ ?_ rfl rfl
  · dsimp [deserializeMenuOpt]; rw [h1, hds,
      List.append_assoc (hdr ++ inst.cap) inst.bernNum inst.bernDen,
      List.append_assoc hdr inst.cap (inst.bernNum ++ inst.bernDen)]
    exact list_slice_append hdr inst.cap (inst.bernNum ++ inst.bernDen) 10 hhdr
  · dsimp [deserializeMenuOpt]; rw [h1, h2, hds]
    exact list_slice_append (hdr ++ inst.cap) inst.bernNum inst.bernDen
      (10 + inst.cap.length) (by simp [hhdr])
  · dsimp [deserializeMenuOpt]; rw [h1, h2, h3, hds]
    simpa [List.append_nil] using list_slice_append (hdr ++ inst.cap ++ inst.bernNum)
      inst.bernDen [] (10 + inst.cap.length + inst.bernNum.length) (by simp [hhdr, add_assoc])

/-- Binary encoding of `MenuOptDecisionInstance` via `Computability.encodeBinaryNatList`. -/
def encodeMenuOptDecision (inst : MenuOptDecisionInstance) : List Bool :=
  Computability.encodeBinaryNatList (serializeMenuOpt inst)

theorem encodeMenuOptDecision_injective : Function.Injective encodeMenuOptDecision :=
  fun _ _ h ↦ by
  simpa [deserializeMenuOpt_serializeMenuOpt] using
    congrArg deserializeMenuOpt (Computability.encodeBinaryNatList_injective h)

/-- Realized utility matrix $\boldsymbol{\theta}(B)$ for Boolean draw $B$ and exit utility
$\gamma$. -/
def bernoulliUtilMat {N M : ℕ} (γ : ℝ) (B : Fin N → Fin M → Bool) :
    Matrix (Fin N) (Fin (M + 1)) ℝ :=
  Matrix.of fun i o ↦ match optToOption o with | none => γ | some j => if B i j then 1 else 0

@[simp] theorem bernoulliUtilMat_providerOpt {N M : ℕ} (γ : ℝ) (B : Fin N → Fin M → Bool)
    (i : Fin N) (j : Fin M) :
    bernoulliUtilMat γ B i (providerOpt j) = if B i j then 1 else 0 := by
  simp [bernoulliUtilMat]

@[simp] theorem bernoulliUtilMat_exitOpt {N M : ℕ} (γ : ℝ) (B : Fin N → Fin M → Bool)
    (i : Fin N) : bernoulliUtilMat γ B i (exitOpt M) = γ := by simp [bernoulliUtilMat]

/-- Product Bernoulli probability of draw $B$ under independent probabilities $q_{i, j}$. -/
def bernoulliMatProb {N M : ℕ} (q : Fin N → Fin M → ℝ) (B : Fin N → Fin M → Bool) : ℝ :=
  ∏ i : Fin N, ∏ j : Fin M, if B i j then q i j else 1 - q i j

/-- Expected welfare $V(\mathbf{X})$ over independent Bernoulli utilities
$\mathrm{Bern}(q_{i, j})$. -/
def expectedBernoulliWelfare {N M : ℕ} (tie : TieRule N M) (γ : ℝ) (q : Fin N → Fin M → ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ) (D : PMF (Equiv.Perm (Fin N))) : ℝ :=
  ∑ B : Fin N → Fin M → Bool,
    bernoulliMatProb q B * expectedWelfareOrder tie (bernoulliUtilMat γ B) X cBar D

/-- Structural validity predicate for `MenuOptDecisionInstance`. -/
def IsValidMenuOptInstance (inst : MenuOptDecisionInstance) : Prop :=
  1 ≤ inst.numPatients ∧ 1 ≤ inst.numProviders ∧ 1 ≤ inst.menuLimit ∧
    inst.menuLimit ≤ inst.numProviders ∧ inst.cap.length = inst.numProviders ∧
    (∀ c ∈ inst.cap, 1 ≤ c) ∧ 1 ≤ inst.exitDen ∧ inst.exitNum ≤ inst.exitDen ∧
    inst.bernNum.length = inst.numPatients * inst.numProviders ∧
    inst.bernDen.length = inst.numPatients * inst.numProviders ∧ (∀ b ∈ inst.bernDen, 1 ≤ b) ∧
    (∀ idx < inst.numPatients * inst.numProviders,
      inst.bernNum.getD idx 0 ≤ inst.bernDen.getD idx 0) ∧ 1 ≤ inst.targetDen

/-- Menu optimization decision language for independent Bernoulli utilities. -/
def menuOptDecisionLanguage : Set MenuOptDecisionInstance :=
  {inst : MenuOptDecisionInstance | IsValidMenuOptInstance inst ∧
    ∃ X : Matrix (Fin inst.numPatients) (Fin inst.numProviders) ℝ, IsFeasibleMenu inst.menuLimit X ∧
      (inst.targetNum : ℝ) / (inst.targetDen : ℝ) ≤
        expectedBernoulliWelfare (defaultTieRule inst.numPatients inst.numProviders)
          ((inst.exitNum : ℝ) / (inst.exitDen : ℝ))
          (fun i j ↦ (inst.bernNum.getD (i.1 * inst.numProviders + j.1) 0 : ℝ) /
            (inst.bernDen.getD (i.1 * inst.numProviders + j.1) 1 : ℝ))
          X (fun j ↦ inst.cap.getD j.1 0) (uniformPMF (Equiv.Perm (Fin inst.numPatients)))}

/-- Restriction of `menuOptDecisionLanguage` to $M = 2$, $\bar{c} = [1, 1]$, and $k = 1$. -/
def unitTwoMenuOptDecisionLanguage : Set MenuOptDecisionInstance :=
  {inst ∈ menuOptDecisionLanguage | inst.numProviders = 2 ∧ inst.cap = [1, 1] ∧ inst.menuLimit = 1}

/-- Canonical valid no-instance with $\gamma = 1/3$, $q = 0$, and $\tau = 1$. -/
def trivialNoMenuOptInstance : MenuOptDecisionInstance :=
  { numPatients := 1, numProviders := 2, menuLimit := 1, cap := [1, 1]
    exitNum := 1, exitDen := 3, bernNum := [0, 0], bernDen := [1, 1]
    targetNum := 1, targetDen := 1 }

/-! ## Section 2: Exact Unit-Capacity Bernoulli Welfare & Reduction Equivalence -/

private lemma bernoulliMatProb_sum_univ {N M : ℕ} (q : Fin N → Fin M → ℝ) :
    ∑ B : Fin N → Fin M → Bool, bernoulliMatProb q B = 1 := by
  unfold bernoulliMatProb
  rw [← Fintype.prod_sum (fun i (row : Fin M → Bool) ↦ ∏ j, if row j then q i j else 1 - q i j)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [← Fintype.prod_sum (fun j (b : Bool) ↦ if b then q i j else 1 - q i j)]
  exact Finset.prod_eq_one fun j _ ↦ by simp

private lemma bernoulliMatProb_none_true {N M : ℕ} (q : Fin N → Fin M → ℝ)
    (P : Fin N → Fin M → Prop) [∀ i j, Decidable (P i j)] :
    ∑ B : Fin N → Fin M → Bool,
        bernoulliMatProb q B * (if ∀ i j, P i j → B i j = false then (1 : ℝ) else 0) =
      ∏ i : Fin N, ∏ j : Fin M, if P i j then 1 - q i j else 1 := by
  classical
  have hterm : ∀ B : Fin N → Fin M → Bool,
      bernoulliMatProb q B * (if ∀ i j, P i j → B i j = false then (1 : ℝ) else 0) =
        ∏ i : Fin N, ∏ j : Fin M, ((if B i j then q i j else 1 - q i j) *
          (if P i j then (if B i j = false then (1 : ℝ) else 0) else 1)) := fun B ↦ by
    have hind : (if ∀ i j, P i j → B i j = false then (1 : ℝ) else 0) =
        ∏ i : Fin N, ∏ j : Fin M,
          if P i j then (if B i j = false then (1 : ℝ) else 0) else 1 := by
      split_ifs with h
      · symm; refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j _ ↦ ?_
        by_cases hp : P i j
        · simp [hp, h i j hp]
        · simp [hp]
      · push Not at h; rcases h with ⟨i₀, j₀, hp, hb⟩; symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀)
          (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hp, hb]))
    rw [hind]; unfold bernoulliMatProb; simp_rw [← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum fun i (row : Fin M → Bool) ↦ ∏ j,
    ((if row j then q i j else 1 - q i j) *
      (if P i j then (if row j = false then (1 : ℝ) else 0) else 1))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Fintype.prod_sum fun j (b : Bool) ↦
    ((if b then q i j else 1 - q i j) *
      (if P i j then (if b = false then (1 : ℝ) else 0) else 1))]
  exact Finset.prod_congr rfl fun j _ ↦ by by_cases hp : P i j <;> simp [hp]

private lemma foldl_stepSeq_bernoulli_cap_zero {N M : ℕ} (tie : TieRule N M) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (B : Fin N → Fin M → Bool) {X : Matrix (Fin N) (Fin M) ℝ}
    (hX : IsFeasibleMenu 1 X) (L : List (Fin N)) (st : SimState N M) (hle : ∀ j, st.cap j ≤ 1) :
    (∀ j, (L.foldl (stepSeq tie (bernoulliUtilMat γ B) X) st).cap j ≤ 1) ∧
      (∀ j, (L.foldl (stepSeq tie (bernoulliUtilMat γ B) X) st).cap j = 0 ↔
        st.cap j = 0 ∨ ∃ i ∈ L, X i j = 1 ∧ B i j = true) := by
  let θ := bernoulliUtilMat γ B
  induction L generalizing st with
  | nil => exact ⟨hle, fun j ↦ by simp⟩
  | cons a rest ih =>
      have hle' : ∀ j, (stepSeq tie θ X st a).cap j ≤ 1 := fun j ↦ by
        rw [stepSeq_cap]; exact (decCap_le _ _ _).trans (hle j)
      have hstep : ∀ j, (stepSeq tie θ X st a).cap j = 0 ↔
          st.cap j = 0 ∨ (X a j = 1 ∧ B a j = true) := fun j ↦ by
        rw [stepSeq_cap, decCap_apply]
        by_cases hXB : X a j = 1 ∧ B a j = true
        · simp only [hXB.1, hXB.2, and_self, or_true, iff_true]
          by_cases hcap : st.cap j = 0
          · split_ifs <;> omega
          · have hsel : selectOption tie θ X st.cap a = providerOpt j := by
              refine selectOption_eq_of_strict_max tie θ X st.cap a
                ((providerOpt_mem_availOptions X st.cap a j).mpr
                  ⟨hXB.1, Nat.pos_of_ne_zero hcap⟩) ?_
              intro o' ho' hne
              rcases eq_exitOpt_or_exists_providerOpt o' with rfl | ⟨j', rfl⟩
              · simpa [θ, hXB.2] using hγ1
              · have hj' : j' ≠ j := fun h ↦ hne (by rw [h])
                have hX0 : X a j' = 0 := by
                  have hrow : X a j + X a j' ≤ ∑ j'' : Fin M, X a j'' := by
                    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
                      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj', Finset.mem_univ j'⟩)]
                    linarith [Finset.sum_nonneg fun j'' (_ : j'' ∈ (Finset.univ.erase j).erase j') ↦
                      (isFeasibleMenu_iff.mp hX).1.entry_nonneg a j'']
                  have hm := (isFeasibleMenu_iff.mp hX).2 a; rw [menuSize_def, Nat.cast_one] at hm
                  linarith [hXB.1, (isFeasibleMenu_iff.mp hX).1.entry_nonneg a j']
                rw [providerOpt_mem_availOptions] at ho'; linarith [ho'.1]
            have hle1 := hle j
            rw [ite_eq_left_iff.mpr fun hn ↦ absurd hsel hn]
            omega
        · have hne : selectOption tie θ X st.cap a ≠ providerOpt j := fun heq ↦ by
            have ho := (providerOpt_mem_availOptions X st.cap a j).mp
              (heq ▸ selectOption_mem_availOptions tie θ X st.cap a)
            have hB : B a j = false := by cases hb : B a j <;> [rfl; exact absurd ⟨ho.1, hb⟩ hXB]
            have hexit := exit_utility_le_selectOption tie θ X st.cap a
            rw [heq] at hexit
            simp only [θ, bernoulliUtilMat_exitOpt, bernoulliUtilMat_providerOpt, hB,
              Bool.false_eq_true, ↓reduceIte] at hexit
            linarith
          simp [hne, hXB]
      rcases ih (stepSeq tie θ X st a) hle' with ⟨ih1, ih2⟩
      exact ⟨ih1, fun j ↦ by rw [List.foldl_cons, ih2 j, hstep j]; simp [List.mem_cons, or_assoc]⟩

/-- Exact closed-form expected Bernoulli welfare for unit-capacity ($c_j = 1$), $k = 1$,
and $0 < \gamma < 1$, independent of the tie-breaking rule and arrival distribution. -/
theorem expectedBernoulliWelfare_unitCap_eq {N M : ℕ} (tie : TieRule N M) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (q : Fin N → Fin M → ℝ)
    {X : Matrix (Fin N) (Fin M) ℝ} (hX : IsFeasibleMenu 1 X)
    (D : PMF (Equiv.Perm (Fin N))) :
    expectedBernoulliWelfare tie γ q X (fun _ ↦ 1) D =
      (N : ℝ) * γ +
        (1 - γ) * ∑ j : Fin M, (1 - ∏ i : Fin N, if X i j = 1 then 1 - q i j else 1) := by
  classical
  have hreal : ∀ B : Fin N → Fin M → Bool, ∀ σ : Equiv.Perm (Fin N),
      realizedWelfare tie (bernoulliUtilMat γ B) X (fun _ ↦ 1) σ = (N : ℝ) * γ +
        (1 - γ) * ∑ j : Fin M, if ∃ i, X i j = 1 ∧ B i j = true then (1 : ℝ) else 0 := fun B σ ↦ by
    have hcap0 := (foldl_stepSeq_bernoulli_cap_zero tie hγ0 hγ1 B hX (permList σ)
      ⟨fun _ ↦ 1, fun _ ↦ exitOpt M⟩ (fun _ ↦ le_rfl)).2
    have hfill : ∀ j : Fin M, ((Finset.univ.filter fun i : Fin N ↦
          finalChoice tie (bernoulliUtilMat γ B) X (fun _ ↦ 1) σ i = providerOpt j).card : ℝ) =
          if ∃ i : Fin N, X i j = 1 ∧ B i j = true then 1 else 0 := fun j ↦ by
      have hfc := finalCap_add_fill_eq tie (bernoulliUtilMat γ B) X (fun _ ↦ 1) σ j
      have hcz : finalCap tie (bernoulliUtilMat γ B) X (fun _ ↦ 1) σ j = 0 ↔
          ∃ i : Fin N, X i j = 1 ∧ B i j = true := by
        simpa [finalCap_def, runList_def, mem_permList] using hcap0 j
      by_cases hex : ∃ i : Fin N, X i j = 1 ∧ B i j = true
      · simp only [hex, ↓reduceIte]; have := hcz.mpr hex; norm_cast; omega
      · simp only [hex, ↓reduceIte]
        have hnz : finalCap tie (bernoulliUtilMat γ B) X (fun _ ↦ 1) σ j ≠ 0 := by
          rwa [← hcz] at hex
        norm_cast; omega
    have hrel : relRealizedWelfare tie (bernoulliUtilMat γ B) X (fun _ ↦ 1) σ =
        (1 - γ) * ∑ j : Fin M, if ∃ i, X i j = 1 ∧ B i j = true then (1 : ℝ) else 0 := by
      have hpart : ∀ i : Fin N,
          (match optToOption (finalChoice tie (bernoulliUtilMat γ B) X (fun _ ↦ 1) σ i) with
            | none => (0 : ℝ) | some j => utilityAdv (bernoulliUtilMat γ B) i j) =
            (1 - γ) * ∑ j : Fin M,
              if finalChoice tie (bernoulliUtilMat γ B) X (fun _ ↦ 1) σ i = providerOpt j then
                (1 : ℝ) else 0 := fun i ↦ by
        rcases eq_exitOpt_or_exists_providerOpt
            (finalChoice tie (bernoulliUtilMat γ B) X (fun _ ↦ 1) σ i) with he | ⟨j₀, hj₀⟩
        · simp [he]
        · have hge := exit_utility_le_finalChoice tie (bernoulliUtilMat γ B) X (fun _ ↦ 1) σ i
          rw [hj₀, bernoulliUtilMat_exitOpt, bernoulliUtilMat_providerOpt] at hge
          have hB : B i j₀ = true := by cases hb : B i j₀ <;> simp_all; linarith
          rw [hj₀, optToOption_providerOpt]; dsimp only
          rw [utilityAdv_def, bernoulliUtilMat_providerOpt, bernoulliUtilMat_exitOpt,
            ite_eq_left_iff.mpr (fun hn ↦ absurd hB hn), Finset.sum_eq_single j₀]
          · simp
          · intro j _ hne; simp [hne.symm]
          · intro hm; exact absurd (Finset.mem_univ j₀) hm
      have hlhs : relRealizedWelfare tie (bernoulliUtilMat γ B) X (fun _ ↦ 1) σ =
          (1 - γ) * ∑ j : Fin M, ∑ i : Fin N,
            if finalChoice tie (bernoulliUtilMat γ B) X (fun _ ↦ 1) σ i = providerOpt j then
              (1 : ℝ) else 0 := by
        rw [relRealizedWelfare_eq_sum]
        calc (∑ i : Fin N,
            match optToOption (finalChoice tie (bernoulliUtilMat γ B) X (fun _ ↦ 1) σ i) with
            | none => (0 : ℝ) | some j => utilityAdv (bernoulliUtilMat γ B) i j)
            = ∑ i : Fin N, (1 - γ) * ∑ j : Fin M,
                if finalChoice tie (bernoulliUtilMat γ B) X (fun _ ↦ 1) σ i = providerOpt j then
                  (1 : ℝ) else 0 := Finset.sum_congr rfl fun i _ ↦ hpart i
          _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
      rw [hlhs]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hfill j, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [relRealizedWelfare_def] at hrel
    have hexit : ∑ i : Fin N, bernoulliUtilMat γ B i (exitOpt M) = (N : ℝ) * γ := by simp
    linarith
  have hexp : ∀ B : Fin N → Fin M → Bool,
      expectedWelfareOrder tie (bernoulliUtilMat γ B) X (fun _ ↦ 1) D = (N : ℝ) * γ +
        (1 - γ) * ∑ j : Fin M, if ∃ i, X i j = 1 ∧ B i j = true then (1 : ℝ) else 0 := fun B ↦ by
    rw [expectedWelfareOrder_def]; simp_rw [hreal B, ← Finset.sum_mul, sum_pmf_toReal_eq_one D,
      one_mul]
  unfold expectedBernoulliWelfare
  simp_rw [hexp, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, bernoulliMatProb_sum_univ,
    one_mul]
  congr 1
  have h1 : ∀ B : Fin N → Fin M → Bool, bernoulliMatProb q B *
      ((1 - γ) * ∑ j : Fin M, if ∃ i, X i j = 1 ∧ B i j = true then (1 : ℝ) else 0) =
      (1 - γ) * ∑ j : Fin M, bernoulliMatProb q B *
        (if ∃ i, X i j = 1 ∧ B i j = true then (1 : ℝ) else 0) := fun B ↦ by
    calc bernoulliMatProb q B * ((1 - γ) * ∑ j, _)
        = (1 - γ) * (bernoulliMatProb q B * ∑ j, _) := by ring
      _ = (1 - γ) * ∑ j, bernoulliMatProb q B * _ := by rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun B _ ↦ h1 B, ← Finset.mul_sum, Finset.sum_comm]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomp : ∀ B : Fin N → Fin M → Bool,
      bernoulliMatProb q B * (if ∃ i, X i j = 1 ∧ B i j = true then (1 : ℝ) else 0) =
        bernoulliMatProb q B - bernoulliMatProb q B *
          (if ∀ i : Fin N, ∀ j' : Fin M, j' = j ∧ X i j = 1 →
            B i j' = false then (1 : ℝ) else 0) := fun B ↦ by
    by_cases h1 : ∃ i, X i j = 1 ∧ B i j = true
    · have hnot : ¬ ∀ i : Fin N, ∀ j' : Fin M, j' = j ∧ X i j = 1 → B i j' = false := by
        rcases h1 with ⟨i, hXij, hB⟩; exact fun h ↦ absurd (h i j ⟨rfl, hXij⟩) (by simp [hB])
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot)]; ring
    · have hall : ∀ i : Fin N, ∀ j' : Fin M, j' = j ∧ X i j = 1 → B i j' = false := by
        intro i j' ⟨hj', hXij⟩; subst hj'
        cases hb : B i j' <;> [rfl; exact absurd ⟨i, hXij, hb⟩ h1]
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1),
        ite_eq_left_iff.mpr (fun hn ↦ absurd hall hn)]; ring
  have hnt := bernoulliMatProb_none_true q (fun i j' ↦ j' = j ∧ X i j = 1)
  have hnone : (∑ B : Fin N → Fin M → Bool, bernoulliMatProb q B *
        (if ∀ i : Fin N, ∀ j' : Fin M, j' = j ∧ X i j = 1 → B i j' = false then (1 : ℝ) else 0)) =
      ∏ i : Fin N, if X i j = 1 then 1 - q i j else 1 := by
    calc _ = ∏ i : Fin N, ∏ j' : Fin M, if j' = j ∧ X i j = 1 then 1 - q i j' else 1 := by
          convert hnt
      _ = ∏ i : Fin N, if X i j = 1 then 1 - q i j else 1 :=
          Finset.prod_congr rfl fun i _ ↦ by
            rw [Finset.prod_eq_single j]
            · simp
            · intro j' _ hj'; simp [hj']
            · intro hm; exact absurd (Finset.mem_univ j) hm
  rw [Finset.sum_congr rfl fun B _ ↦ hcomp B, Finset.sum_sub_distrib, bernoulliMatProb_sum_univ,
    hnone]

theorem trivialNoMenuOptInstance_not_mem : trivialNoMenuOptInstance ∉ menuOptDecisionLanguage := by
  rintro ⟨_, X, hX, hle⟩
  let t := trivialNoMenuOptInstance
  have hq : (fun (i : Fin t.numPatients) (j : Fin t.numProviders) ↦
      (t.bernNum.getD (i.1 * t.numProviders + j.1) 0 : ℝ) /
        (t.bernDen.getD (i.1 * t.numProviders + j.1) 1 : ℝ)) = fun _ _ ↦ 0 := by
    ext i j; fin_cases i; fin_cases j <;> simp [t, trivialNoMenuOptInstance]
  have hcap : (fun j : Fin t.numProviders ↦ t.cap.getD j.1 0) = fun _ ↦ 1 := by
    ext j; fin_cases j <;> rfl
  have hext : (t.exitNum : ℝ) / (t.exitDen : ℝ) = 1 / 3 := by norm_num [t, trivialNoMenuOptInstance]
  have htar : (t.targetNum : ℝ) / (t.targetDen : ℝ) = 1 := by norm_num [t, trivialNoMenuOptInstance]
  rw [hq, hcap, hext, htar] at hle
  have hew := expectedBernoulliWelfare_unitCap_eq (defaultTieRule t.numPatients t.numProviders)
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1) (fun _ _ ↦ 0) hX
    (uniformPMF (Equiv.Perm (Fin t.numPatients)))
  have hzero : (∑ j : Fin t.numProviders,
      (1 - ∏ i : Fin t.numPatients, if X i j = 1 then 1 - (0 : ℝ) else 1)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp
  rw [hzero, mul_zero, add_zero] at hew
  norm_num [t, trivialNoMenuOptInstance] at hew; linarith

private def sqrtStep (q : (ℕ × ℕ) × List Bool) : List Bool :=
  let n := q.1.1; let b := (Computability.encodeBinaryNat n).length - 1 - q.1.2
  let cand := Computability.natOfBits q.2 + 1 * 2 ^ b
  if decide (cand * cand ≤ n) then Computability.encodeBinaryNat cand else q.2

/-- Binary integer square root of `n : ℕ` via MSB-to-LSB bit search. -/
def natSqrtBinary (n : ℕ) : ℕ :=
  Computability.natOfBits
    (Computability.iterUnary sqrtStep (fun _ ↦ []) n (Computability.encodeBinaryNat n).length)

private lemma sqrt_iter_inv (n k : ℕ) (hk : k ≤ (Computability.encodeBinaryNat n).length) :
    (Computability.iterUnary sqrtStep (fun _ ↦ []) n k).length ≤
        (Computability.encodeBinaryNat n).length ∧
      Computability.natOfBits (Computability.iterUnary sqrtStep (fun _ ↦ []) n k) *
          Computability.natOfBits (Computability.iterUnary sqrtStep (fun _ ↦ []) n k) ≤ n ∧
        n < (Computability.natOfBits (Computability.iterUnary sqrtStep (fun _ ↦ []) n k) +
            2 ^ ((Computability.encodeBinaryNat n).length - k)) *
          (Computability.natOfBits (Computability.iterUnary sqrtStep (fun _ ↦ []) n k) +
            2 ^ ((Computability.encodeBinaryNat n).length - k)) := by
  let L := (Computability.encodeBinaryNat n).length
  induction k with
  | zero =>
      simp only [Computability.iterUnary_zero, List.length_nil, Nat.zero_le,
        Computability.natOfBits_nil, mul_zero, zero_add, Nat.sub_zero, true_and]
      have hn : n < 2 ^ L := Computability.lt_two_pow_length_encodeBinaryNat n
      have hpow : 1 ≤ 2 ^ L := Nat.one_le_two_pow; nlinarith
  | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨ihLen, ihSq, ihLt⟩
      rw [Computability.iterUnary_succ]; dsimp only [sqrtStep]
      set st := Computability.iterUnary sqrtStep (fun _ ↦ []) n k
      set acc := Computability.natOfBits st; set b := L - 1 - k
      have hLb : L - k = b + 1 := by omega
      have hLb' : L - (k + 1) = b := by omega
      have hsum : acc + 2 ^ (L - k) = (acc + 1 * 2 ^ b) + 2 ^ b := by rw [hLb, pow_succ']; ring
      rw [hsum] at ihLt
      by_cases hc : (acc + 1 * 2 ^ b) * (acc + 1 * 2 ^ b) ≤ n
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (decide_eq_true hc) hn,
          Computability.natOfBits_encodeBinaryNat]
        refine ⟨Computability.length_encodeBinaryNat_le_of_lt_two_pow _ _ (lt_of_le_of_lt
          ((Nat.le_mul_self _).trans hc) (Computability.lt_two_pow_length_encodeBinaryNat n)),
          hc, by change n < (acc + 1 * 2 ^ b + 2 ^ (L - (k + 1))) * _; rw [hLb']; exact ihLt⟩
      · rw [ite_eq_right_iff.mpr fun hd ↦ absurd (of_decide_eq_true hd) hc]
        refine ⟨ihLen, ihSq, by
          change n < (acc + 2 ^ (L - (k + 1))) * (acc + 2 ^ (L - (k + 1)))
          rw [hLb']; simpa [one_mul] using Nat.lt_of_not_le hc⟩

theorem natSqrtBinary_eq_sqrt (n : ℕ) : natSqrtBinary n = Nat.sqrt n := by
  have h := (sqrt_iter_inv n (Computability.encodeBinaryNat n).length le_rfl).2
  rw [Nat.sub_self, pow_zero] at h; exact Nat.eq_sqrt.mpr h

/-- Reduction from `Computability.productPartitionLanguage` to `unitTwoMenuOptDecisionLanguage`. -/
def productPartitionToMenuOpt (ws : List ℕ) : MenuOptDecisionInstance :=
  let W := ws.prod; let R := natSqrtBinary W
  if 2 ≤ ws.length ∧ (∀ w ∈ ws, 1 ≤ w) ∧ R * R = W then
    { numPatients := ws.length, numProviders := 2, menuLimit := 1, cap := [1, 1]
      exitNum := 1, exitDen := 2
      bernNum := ws.flatMap fun w ↦ [w - 1, w - 1]
      bernDen := ws.flatMap fun w ↦ [w, w]
      targetNum := (ws.length + 2) * R - 2, targetDen := 2 * R }
  else trivialNoMenuOptInstance

private lemma getD_flatMap_pair (ws : List ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : i < ws.length)
    (j : ℕ) (hj : j < 2) (d : ℕ) :
    (ws.flatMap fun w ↦ [f w, f w]).getD (i * 2 + j) d = f (ws[i]'hi) := by
  induction ws generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero i)
  | cons w ws ih =>
      cases i with
      | zero => rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [List.flatMap_cons]
      | succ i =>
          have hi' : i < ws.length := by simpa using hi
          rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append,
            show (i + 1) * 2 + j = i * 2 + j + 1 + 1 by ring]
          exact ih i hi'

private lemma length_flatMap_pair (ws : List ℕ) (f : ℕ → ℕ) :
    (ws.flatMap fun w ↦ [f w, f w]).length = ws.length * 2 := by
  induction ws with | nil => rfl | cons w ws ih => simp [List.flatMap_cons, ih]; ring

private lemma list_prod_eq_fin_prod (ws : List ℕ) : ws.prod = ∏ i : Fin ws.length, ws[i.1] := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
      rw [List.prod_cons, ih]
      exact (Fin.prod_univ_succ (n := ws.length)
        (fun i : Fin (w :: ws).length ↦ (w :: ws)[i.1])).symm

/-- Exact unbiased Bernoulli noise verification (`appendix/menu_limit_proofs.tex`, lines 18-22). -/
theorem productPartitionToMenuOpt_unbiased_noise {ws : List ℕ} (hpos : ∀ w ∈ ws, 1 ≤ w) :
    let q : Fin ws.length → Fin 2 → ℝ := fun i _ ↦ ((ws[i.1] - 1 : ℕ) : ℝ) / (ws[i.1] : ℝ)
    let θHat : Matrix (Fin ws.length) (Fin 3) ℝ :=
      Matrix.of fun i o ↦ match optToOption o with | none => 1 / 2 | some j => q i j
    IsUtilityMatrix θHat ∧
      (∀ B : Fin ws.length → Fin 2 → Bool, bernoulliUtilMat (1 / 2) B ∈ uncertBall θHat 1) ∧
      (∀ (i : Fin ws.length) (o : Fin 3),
        ∑ B : Fin ws.length → Fin 2 → Bool,
          bernoulliMatProb q B * (bernoulliUtilMat (1 / 2) B i o - θHat i o) = 0) := by
  intro q θHat
  have hq01 : ∀ i j, 0 ≤ q i j ∧ q i j ≤ 1 := fun i _ ↦ by
    have hw1 : 1 ≤ ws[i.1] := hpos ws[i.1] (List.getElem_mem i.2)
    have hw : (1 : ℝ) ≤ (ws[i.1] : ℝ) := by exact_mod_cast hw1
    dsimp [q]; rw [Nat.cast_sub hw1, Nat.cast_one]
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  refine ⟨isUtilityMatrix_iff.mpr fun i o ↦ ?_, fun B ↦ mem_uncertBall_iff.mpr
    ⟨isUtilityMatrix_iff.mpr fun i o ↦ ?_, fun i o ↦ ?_⟩, fun i o ↦ ?_⟩
  · rcases eq_exitOpt_or_exists_providerOpt o with rfl | ⟨j, rfl⟩
    · simp only [θHat, Matrix.of_apply, optToOption_exitOpt]; constructor <;> norm_num
    · simp only [θHat, Matrix.of_apply, optToOption_providerOpt]; exact hq01 i j
  · rcases eq_exitOpt_or_exists_providerOpt o with rfl | ⟨j, rfl⟩
    · simp only [bernoulliUtilMat_exitOpt]; constructor <;> norm_num
    · simp only [bernoulliUtilMat_providerOpt]; split_ifs <;> constructor <;> norm_num
  · rcases eq_exitOpt_or_exists_providerOpt o with rfl | ⟨j, rfl⟩
    · simp [θHat]
    · simp only [bernoulliUtilMat_providerOpt, θHat, Matrix.of_apply, optToOption_providerOpt]
      rcases hq01 i j with ⟨hq0, hq1⟩
      cases B i j <;> simp only [↓reduceIte, Bool.false_eq_true] <;> rw [abs_le] <;>
        constructor <;> linarith
  · rcases eq_exitOpt_or_exists_providerOpt o with rfl | ⟨j, rfl⟩
    · simp [θHat]
    · simp only [bernoulliUtilMat_providerOpt, θHat, Matrix.of_apply, optToOption_providerOpt,
        mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, bernoulliMatProb_sum_univ, one_mul]
      have hterm : ∀ B : Fin ws.length → Fin 2 → Bool,
          bernoulliMatProb q B * (if B i j = true then (1 : ℝ) else 0) =
            ∏ i' : Fin ws.length, ∏ j' : Fin 2, ((if B i' j' then q i' j' else 1 - q i' j') *
              (if i' = i ∧ j' = j then (if B i' j' then (1 : ℝ) else 0) else 1)) := fun B ↦ by
        have hind : (if B i j = true then (1 : ℝ) else 0) = ∏ i' : Fin ws.length, ∏ j' : Fin 2,
            if i' = i ∧ j' = j then (if B i' j' then (1 : ℝ) else 0) else 1 := by
          rw [Finset.prod_eq_single i, Finset.prod_eq_single j]
          · simp
          · intro j' _ hj'; simp [hj']
          · intro hm; exact absurd (Finset.mem_univ j) hm
          · intro i' _ hi'; exact Finset.prod_eq_one fun j' _ ↦ by simp [hi']
          · intro hm; exact absurd (Finset.mem_univ i) hm
        rw [hind]; unfold bernoulliMatProb; simp_rw [← Finset.prod_mul_distrib]
      simp_rw [hterm]
      rw [← Fintype.prod_sum fun i' (row : Fin 2 → Bool) ↦ ∏ j' : Fin 2,
        ((if row j' then q i' j' else 1 - q i' j') *
          (if i' = i ∧ j' = j then (if row j' then (1 : ℝ) else 0) else 1))]
      have hprod1 : (∏ i' : Fin ws.length, ∑ row : Fin 2 → Bool, ∏ j' : Fin 2,
          ((if row j' then q i' j' else 1 - q i' j') *
            (if i' = i ∧ j' = j then (if row j' then (1 : ℝ) else 0) else 1))) = q i j := by
        rw [Finset.prod_eq_single i]
        · rw [← Fintype.prod_sum fun j' (b : Bool) ↦
              ((if b then q i j' else 1 - q i j') *
                (if i = i ∧ j' = j then (if b then (1 : ℝ) else 0) else 1)),
            Finset.prod_eq_single j]
          · simp
          · intro j' _ hj'; simp [hj']
          · intro hm; exact absurd (Finset.mem_univ j) hm
        · intro i' _ hi'
          rw [← Fintype.prod_sum fun j' (b : Bool) ↦
            ((if b then q i' j' else 1 - q i' j') *
              (if i' = i ∧ j' = j then (if b then (1 : ℝ) else 0) else 1))]
          exact Finset.prod_eq_one fun j' _ ↦ by simp [hi']
        · intro hm; exact absurd (Finset.mem_univ i) hm
      rw [hprod1, sub_self]

private lemma mem_unitTwo_congr {a b : MenuOptDecisionInstance} (h : a = b) :
    a ∈ unitTwoMenuOptDecisionLanguage ↔ b ∈ unitTwoMenuOptDecisionLanguage := by rw [h]

theorem productPartitionToMenuOpt_mem_iff (ws : List ℕ) :
    ws ∈ Computability.productPartitionLanguage ↔
      productPartitionToMenuOpt ws ∈ unitTwoMenuOptDecisionLanguage := by
  let W := ws.prod; let R := natSqrtBinary W
  have hR : R = Nat.sqrt W := natSqrtBinary_eq_sqrt W
  by_cases hcond : 2 ≤ ws.length ∧ (∀ w ∈ ws, 1 ≤ w) ∧ R * R = W
  · have hcond1 := hcond.1; have hpos := hcond.2.1; have hsq := hcond.2.2
    have hW1 : 1 ≤ W := by
      have : ∀ l : List ℕ, (∀ w ∈ l, 1 ≤ w) → 1 ≤ l.prod := fun l hl ↦ by
        induction l with | nil => simp | cons w ws ih =>
          simp only [List.mem_cons, forall_eq_or_imp] at hl
          rw [List.prod_cons]; exact Nat.mul_pos hl.1 (ih hl.2)
      exact this ws hpos
    have hR1 : 1 ≤ R := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hsq; omega
    let inst : MenuOptDecisionInstance :=
      { numPatients := ws.length, numProviders := 2, menuLimit := 1, cap := [1, 1]
        exitNum := 1, exitDen := 2, bernNum := ws.flatMap fun w ↦ [w - 1, w - 1]
        bernDen := ws.flatMap fun w ↦ [w, w]
        targetNum := (ws.length + 2) * R - 2, targetDen := 2 * R }
    have hinst : productPartitionToMenuOpt ws = inst := by
      dsimp [productPartitionToMenuOpt]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd hcond hn]
    rw [mem_unitTwo_congr hinst]
    have hvalid : IsValidMenuOptInstance inst := by
      dsimp only [IsValidMenuOptInstance, inst]
      refine ⟨by omega, by omega, by omega, by omega, rfl, fun c hc ↦ ?_,
        by omega, by omega, length_flatMap_pair ws (· - 1), length_flatMap_pair ws (fun w ↦ w),
        fun b hb ↦ ?_, fun idx hidx ↦ ?_, by omega⟩
      · simp at hc; omega
      · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with ⟨w, hw, hbw | hbw⟩ <;> [rw [hbw]; rw [hbw]] <;> exact hpos w hw
      · have hidx_eq : idx = idx / 2 * 2 + idx % 2 := by omega
        conv_lhs => rw [hidx_eq]
        conv_rhs => rw [hidx_eq]
        rw [getD_flatMap_pair ws (· - 1) (idx / 2)
            (Nat.div_lt_of_lt_mul (by omega : idx < 2 * ws.length))
            (idx % 2) (Nat.mod_lt _ (by decide)) 0,
          getD_flatMap_pair ws (fun w ↦ w) (idx / 2)
            (Nat.div_lt_of_lt_mul (by omega : idx < 2 * ws.length))
            (idx % 2) (Nat.mod_lt _ (by decide)) 0]
        exact Nat.sub_le _ 1
    let q : Fin ws.length → Fin 2 → ℝ := fun i _ ↦ ((ws[i.1] - 1 : ℕ) : ℝ) / (ws[i.1] : ℝ)
    have hqs : (fun (i : Fin ws.length) (j : Fin 2) ↦
        (inst.bernNum.getD (i.1 * inst.numProviders + j.1) 0 : ℝ) /
          (inst.bernDen.getD (i.1 * inst.numProviders + j.1) 1 : ℝ)) = q :=
      funext fun i ↦ funext fun j ↦ by
        dsimp only [inst, q]
        rw [getD_flatMap_pair ws (· - 1) i.1 i.2 j.1 j.2 0,
          getD_flatMap_pair ws (fun w ↦ w) i.1 i.2 j.1 j.2 1]
    have hcap : (fun j : Fin 2 ↦ inst.cap.getD j.1 0) = fun _ ↦ 1 := by ext j; fin_cases j <;> rfl
    have hext : (inst.exitNum : ℝ) / (inst.exitDen : ℝ) = 1 / 2 := by norm_num [inst]
    have h1mq : ∀ (i : Fin ws.length) (j : Fin 2), 1 - q i j = (ws[i.1] : ℝ)⁻¹ := fun i _ ↦ by
      have hw1 : 1 ≤ ws[i.1] := hpos ws[i.1] (List.getElem_mem i.2)
      have hw : (0 : ℝ) < (ws[i.1] : ℝ) := by exact_mod_cast hw1
      dsimp [q]; rw [Nat.cast_sub hw1, Nat.cast_one]; field_simp; ring
    have htarget : (inst.targetNum : ℝ) / (inst.targetDen : ℝ) =
        (ws.length : ℝ) * (1 / 2) + (1 - 1 / 2) * (2 - 2 / (R : ℝ)) := by
      dsimp [inst]; have hsub : 2 ≤ (ws.length + 2) * R := by nlinarith
      have hRR : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
      rw [Nat.cast_sub hsub]; push_cast; field_simp; ring
    have hwelfare : ∀ X : Matrix (Fin ws.length) (Fin 2) ℝ, IsFeasibleMenu 1 X →
        expectedBernoulliWelfare (defaultTieRule ws.length 2) (1 / 2) q X (fun _ ↦ 1)
            (uniformPMF (Equiv.Perm (Fin ws.length))) =
          (ws.length : ℝ) * (1 / 2) + (1 - 1 / 2) *
            (2 - (∏ i ∈ Finset.univ.filter (fun i : Fin ws.length ↦ X i 0 = 1),
              (ws[i.1] : ℝ))⁻¹ -
              (∏ i ∈ Finset.univ.filter (fun i : Fin ws.length ↦ X i 1 = 1),
                (ws[i.1] : ℝ))⁻¹) := fun X hX ↦ by
      rw [expectedBernoulliWelfare_unitCap_eq _ (by norm_num) (by norm_num) q hX, Fin.sum_univ_two]
      have hterm : ∀ j : Fin 2, (∏ i : Fin ws.length, if X i j = 1 then 1 - q i j else 1) =
          (∏ i ∈ Finset.univ.filter (fun i : Fin ws.length ↦ X i j = 1), (ws[i.1] : ℝ))⁻¹ :=
          fun j ↦ by
        rw [← Finset.prod_filter (p := fun i : Fin ws.length ↦ X i j = 1) (f := fun i ↦ 1 - q i j),
          ← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ h1mq i j
      rw [hterm 0, hterm 1]; ring_nf
    constructor
    · intro hmem
      obtain ⟨_, _, E, hE⟩ := (Computability.mem_productPartitionLanguage_iff_finset ws).mp hmem
      let X : Matrix (Fin ws.length) (Fin 2) ℝ :=
        Matrix.of fun i j ↦ if j = 0 then (if i ∈ E then 1 else 0) else (if i ∈ E then 0 else 1)
      have hX : IsFeasibleMenu 1 X := isFeasibleMenu_iff.mpr
        ⟨isBinaryMenu_iff.mpr fun i j ↦ by
          fin_cases j <;> simp [X] <;> by_cases hi : i ∈ E <;> simp [hi], fun i ↦ by
          rw [menuSize_def, Fin.sum_univ_two]; by_cases hi : i ∈ E <;> simp [X, hi]⟩
      have hW12 : (∏ i ∈ E, ws[i.1]) * (∏ i ∈ Eᶜ, ws[i.1]) = R * R := by
        rw [Finset.prod_mul_prod_compl, ← list_prod_eq_fin_prod, hsq]
      have hE' : ∏ i ∈ E, ws[i.1] = ∏ i ∈ Eᶜ, ws[i.1] := hE
      have hWE : (∏ i ∈ E, ws[i.1]) = R := by
        rw [← hE'] at hW12
        rcases lt_trichotomy (∏ i ∈ E, ws[i.1]) R with hlt | heq | hgt
        · exact absurd (Nat.mul_lt_mul'' hlt hlt) (by omega)
        · exact heq
        · exact absurd (Nat.mul_lt_mul'' hgt hgt) (by omega)
      have hS0 : Finset.univ.filter (fun i : Fin ws.length ↦ X i 0 = 1) = E := by ext i; simp [X]
      have hS1 : Finset.univ.filter (fun i : Fin ws.length ↦ X i 1 = 1) = Eᶜ := by ext i; simp [X]
      refine ⟨⟨hvalid, X, hX, ?_⟩, rfl, rfl, rfl⟩
      rw [hqs, hcap, hext, hwelfare X hX, htarget, hS0, hS1, ← Nat.cast_prod, ← Nat.cast_prod,
        hE'.symm.trans hWE, hWE]
      exact le_of_eq (by ring)
    · intro hmem
      obtain ⟨⟨_, X, hX, hle⟩, _⟩ := hmem
      rw [hqs, hcap, hext, hwelfare X hX, htarget] at hle
      let S₀ := Finset.univ.filter (fun i : Fin ws.length ↦ X i 0 = 1)
      let S₁ := Finset.univ.filter (fun i : Fin ws.length ↦ X i 1 = 1)
      have hdisj : S₁ ⊆ S₀ᶜ := fun i hi ↦ by
        simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, S₀, S₁] at hi ⊢
        intro h0; have hm := (isFeasibleMenu_iff.mp hX).2 i
        dsimp [inst] at hm; rw [menuSize_def, Fin.sum_univ_two, Nat.cast_one] at hm; linarith
      have hprod_pos : ∀ S : Finset (Fin ws.length), 1 ≤ ∏ i ∈ S, ws[i.1] := fun S ↦
        Finset.one_le_prod fun i _ ↦ hpos ws[i.1] (List.getElem_mem i.2)
      let W₀ : ℕ := ∏ i ∈ S₀, ws[i.1]; let W₁ : ℕ := ∏ i ∈ S₁, ws[i.1]
      let W₁' : ℕ := ∏ i ∈ S₀ᶜ, ws[i.1]
      have hW0_pos : 1 ≤ W₀ := hprod_pos S₀
      have hW1_pos : 1 ≤ W₁ := hprod_pos S₁
      have hW1'_pos : 1 ≤ W₁' := hprod_pos S₀ᶜ
      have hW1_le : W₁ ≤ W₁' := by
        dsimp only [W₁, W₁']; rw [← Finset.prod_sdiff hdisj]
        exact Nat.le_mul_of_pos_left _ (lt_of_lt_of_le Nat.zero_lt_one (hprod_pos (S₀ᶜ \ S₁)))
      have hW_prod : W₀ * W₁' = R * R := by
        dsimp [W₀, W₁']; rw [Finset.prod_mul_prod_compl, ← list_prod_eq_fin_prod, hsq]
      have hinv_le : (W₁' : ℝ)⁻¹ ≤ (W₁ : ℝ)⁻¹ :=
        (inv_le_inv₀ (by exact_mod_cast hW1'_pos) (by exact_mod_cast hW1_pos)).mpr
          (by exact_mod_cast hW1_le)
      have hW0_cast : (∏ i ∈ Finset.univ.filter (fun i : Fin ws.length ↦ X i 0 = 1),
          (ws[i.1] : ℝ)) = (W₀ : ℝ) := by dsimp only [W₀, S₀]; rw [Nat.cast_prod]
      have hW1_cast : (∏ i ∈ Finset.univ.filter (fun i : Fin ws.length ↦ X i 1 = 1),
          (ws[i.1] : ℝ)) = (W₁ : ℝ) := by dsimp only [W₁, S₁]; rw [Nat.cast_prod]
      have hineq : (W₀ : ℝ)⁻¹ + (W₁' : ℝ)⁻¹ ≤ 2 / (R : ℝ) := by
        rw [hW0_cast, hW1_cast] at hle; linarith
      have hRR : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
      have hW0r : (0 : ℝ) < (W₀ : ℝ) := by exact_mod_cast hW0_pos
      have hW1'r : (0 : ℝ) < (W₁' : ℝ) := by exact_mod_cast hW1'_pos
      have hprodR : (W₀ : ℝ) * (W₁' : ℝ) = (R : ℝ) * (R : ℝ) := by exact_mod_cast hW_prod
      have hsum_le : (W₀ : ℝ) + (W₁' : ℝ) ≤ 2 * (R : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hineq (mul_pos (mul_pos hW0r hW1'r) hRR).le
        have hlhs : ((W₀ : ℝ)⁻¹ + (W₁' : ℝ)⁻¹) * ((W₀ : ℝ) * (W₁' : ℝ) * (R : ℝ)) =
            ((W₀ : ℝ) + (W₁' : ℝ)) * (R : ℝ) := by field_simp; ring
        have hrhs : (2 / (R : ℝ)) * ((W₀ : ℝ) * (W₁' : ℝ) * (R : ℝ)) = 2 * ((R : ℝ) * (R : ℝ)) := by
          rw [← hprodR]; field_simp
        rw [hlhs, hrhs] at hmul; nlinarith
      have hsq_diff : ((W₀ : ℝ) - (W₁' : ℝ)) ^ 2 ≤ 0 := by nlinarith
      have heq_nat : W₀ = W₁' := by
        exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_diff (sq_nonneg _)))
      exact (Computability.mem_productPartitionLanguage_iff_finset ws).mpr
        ⟨hcond1, hpos, S₀, heq_nat⟩
  · have hnot1 : ws ∉ Computability.productPartitionLanguage := fun hmem ↦ by
      rcases (Computability.mem_productPartitionLanguage_iff ws).mp hmem with ⟨h2, hpos, mask, hlen,
        heq⟩
      apply hcond; refine ⟨h2, hpos, ?_⟩; rw [hR]
      exact (Nat.exists_mul_self W).mp ⟨Computability.maskedProd ws mask true, by
        calc Computability.maskedProd ws mask true * Computability.maskedProd ws mask true
            = Computability.maskedProd ws mask true * Computability.maskedProd ws mask false := by
              rw [heq]
          _ = W := Computability.maskedProd_true_mul_false ws mask hlen⟩
    have hnot2 : productPartitionToMenuOpt ws ∉ unitTwoMenuOptDecisionLanguage := by
      have htriv : productPartitionToMenuOpt ws = trivialNoMenuOptInstance := by
        dsimp [productPartitionToMenuOpt]; rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hcond]
      rw [mem_unitTwo_congr htriv]
      intro hmem; exact trivialNoMenuOptInstance_not_mem hmem.1
    exact ⟨fun h ↦ absurd h hnot1, fun h ↦ absurd h hnot2⟩

/-! ## Section 3: Polynomial-Time Complexity & NP-Hardness (`thm_nphard`) -/

section PolyTimeSection

open Computability

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma natOfBitsPoly :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat natOfBits :=
  computableInPolyTime_stripTrailingFalse.reencode
    fun L ↦ (stripTrailingFalse_eq_encodeBinaryNat L).symm

private lemma binVal_eq_natOfBits (bs : List Bool) : binVal bs = natOfBits bs := by
  induction bs with
  | nil => simp
  | cons b bs ih => cases b <;> simp [binVal_cons, natOfBits_cons, ih]

private lemma computableInPolyTime_encodeBinaryNat_of_unary :
    ComputableInPolyTime unaryUnit encodeBinaryNat id := by
  refine (computableInPolyTime_binOfUnary.comp natOfBitsPoly).of_eq fun n ↦ ?_
  dsimp only [Function.comp_apply, id_eq]; rw [← binVal_eq_natOfBits, binVal_binOfUnary]

/-- `natSqrtBinary` is computable in polynomial time under `encodeBinaryNat`. -/
theorem computableInPolyTime_natSqrtBinary :
    ComputableInPolyTime encodeBinaryNat encodeBinaryNat natSqrtBinary := by
  let encS := encodeProdList (encodeProdList encodeBinaryNat unaryUnit) (id : List Bool → List Bool)
  have hN : ComputableInPolyTime encS encodeBinaryNat (fun q : (ℕ × ℕ) × List Bool ↦ q.1.1) :=
    pfst.comp pfst
  have hJ : ComputableInPolyTime encS unaryUnit (fun q : (ℕ × ℕ) × List Bool ↦ q.1.2) :=
    pfst.comp psnd
  have hb := (((hN.comp computableInPolyTime_natBitLength_binary).prodMk
    (pconst 1)).comp computableInPolyTime_sub_unary).prodMk hJ |>.comp
    computableInPolyTime_sub_unary
  have hCand := ((psnd.comp natOfBitsPoly).prodMk
    (((pconst 1).prodMk hb).comp computableInPolyTime_shiftLeft_binary)).comp
    computableInPolyTime_add_binary
  have hStep : ComputableInPolyTime encS (id : List Bool → List Bool) sqrtStep :=
    (ComputableInPolyTime.ite
      ((((hCand.prodMk hCand).comp computableInPolyTime_mul_binary).prodMk hN).comp
        computableInPolyTime_le_binary)
      (hCand.comp computableInPolyTime_encodeBinaryNat_raw) psnd).of_eq fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  exact (computableInPolyTime_natBitLength_binary.iterate_unary
    (pconst []) hStep Polynomial.X fun n j hj ↦ by
      simpa [Polynomial.eval_X] using (sqrt_iter_inv n j hj).1).comp natOfBitsPoly

private lemma list_prod_eq_maskedProd_true (ws : List ℕ) :
    ws.prod = maskedProd ws (List.replicate ws.length true) true := by
  have h0 : ∀ l : List ℕ, maskedProd l (List.replicate l.length true) false = 1 := fun l ↦ by
    induction l with | nil => simp | cons _ _ ih =>
      rw [List.length_cons, List.replicate_succ, maskedProd_cons]; simp [ih]
  have hm := maskedProd_true_mul_false ws (List.replicate ws.length true) List.length_replicate
  rw [h0 ws, mul_one] at hm; exact hm.symm

private lemma range_double_map_eq_flatMap (ws : List ℕ) (f : ℕ → ℕ) :
    (List.range (2 * ws.length)).map (fun r ↦ f (ws.getD (r / 2) 0)) =
      ws.flatMap fun w ↦ [f w, f w] := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
      rw [List.length_cons, mul_add, mul_one, add_comm (2 * ws.length) 2, List.range_add]
      simp only [List.map_append, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
        List.nil_append, List.map_map, Function.comp_def]
      have h01 : [f ((w :: ws).getD (0 / 2) 0)] ++ [f ((w :: ws).getD (1 / 2) 0)] = [f w, f w] :=
        by simp
      have htail : (List.range (2 * ws.length)).map (fun x ↦ f ((w :: ws).getD ((2 + x) / 2) 0)) =
          (List.range (2 * ws.length)).map (fun r ↦ f (ws.getD (r / 2) 0)) :=
        List.map_congr_left fun x _ ↦ by rw [show (2 + x) / 2 = x / 2 + 1 by omega]; rfl
      rw [h01, htail, ih]; simp [List.flatMap_cons]

private lemma length_filter_range_lt_eq_min (a b : ℕ) :
    ((List.range b).filter (fun i ↦ decide (i < a))).length = min a b := by
  rw [← List.countP_eq_length_filter]
  induction b with | zero => simp | succ b ih =>
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, ih]
    by_cases hb : b < a <;> simp [hb] <;> omega

/-- `productPartitionToMenuOpt` is computable in polynomial time from `encodeBinaryNatList` to
`encodeMenuOptDecision`. -/
theorem computableInPolyTime_productPartitionToMenuOpt :
    ComputableInPolyTime encodeBinaryNatList encodeMenuOptDecision productPartitionToMenuOpt := by
  have hW : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat List.prod :=
    (((computableInPolyTime_id encodeBinaryNatList).prodMk
      ((computableInPolyTime_length_binNatList.prodMk (pconst true)).comp
        computableInPolyTime_list_replicate)).comp
      (computableInPolyTime_maskedProd_binary true)).of_eq fun ws ↦
      (list_prod_eq_maskedProd_true ws).symm
  have hR := hW.comp computableInPolyTime_natSqrtBinary
  have hlen := computableInPolyTime_length_binNatList
  have hlenBin := hlen.comp computableInPolyTime_encodeBinaryNat_of_unary
  have h2len : ComputableInPolyTime encodeBinaryNatList unaryUnit (fun ws ↦ 2 * ws.length) :=
    ((pconst 2).prodMk hlen).comp computableInPolyTime_mul_unary
  have h2lenBin := h2len.comp computableInPolyTime_encodeBinaryNat_of_unary
  have hbernNum : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList
      (fun ws ↦ ws.flatMap fun w ↦ [w - 1, w - 1]) :=
    (computableInPolyTime_build_binNatList h2len
      ((((pfst.prodMk ((psnd.prodMk (pconst 2)).comp computableInPolyTime_div_unary)).comp
        computableInPolyTime_getD_binNatList).prodMk (pconst 1)).comp
        computableInPolyTime_sub_binary)).of_eq fun ws ↦ range_double_map_eq_flatMap ws (· - 1)
  have hbernDen : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList
      (fun ws ↦ ws.flatMap fun w ↦ [w, w]) :=
    (computableInPolyTime_build_binNatList h2len
      ((pfst.prodMk ((psnd.prodMk (pconst 2)).comp computableInPolyTime_div_unary)).comp
        computableInPolyTime_getD_binNatList)).of_eq fun ws ↦ range_double_map_eq_flatMap ws id
  have htarNum :=
    (((((hlenBin.prodMk (pconst 2)).comp computableInPolyTime_add_binary).prodMk hR).comp
      computableInPolyTime_mul_binary).prodMk (pconst 2)).comp computableInPolyTime_sub_binary
  have htarDen := ((pconst 2).prodMk hR).comp computableInPolyTime_mul_binary
  have hcond := ((((pconst 2).prodMk hlen).comp computableInPolyTime_le_unary).and
    (hlen.forall_lt (((pconst 1).prodMk computableInPolyTime_getD_binNatList).comp
      computableInPolyTime_le_binary))).and
    ((((hR.prodMk hR).comp computableInPolyTime_mul_binary).prodMk hW).comp
      computableInPolyTime_eq_binary)
  let hdrFn : List ℕ → List ℕ := fun ws ↦
    [ws.length, 2, 1, 1, 2, (ws.length + 2) * natSqrtBinary ws.prod - 2,
      2 * natSqrtBinary ws.prod, 2, 2 * ws.length, 2 * ws.length]
  have hcons := fun {f : List ℕ → ℕ} {g : List ℕ → List ℕ}
      (hf : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat f)
      (hg : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList g) ↦
    (hf.prodMk hg).comp computableInPolyTime_cons_binNatList
  have happ := fun {f g : List ℕ → List ℕ}
      (hf : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList f)
      (hg : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList g) ↦
    (hf.prodMk hg).comp computableInPolyTime_append_binNatList
  have hhdr : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList hdrFn :=
    hcons hlenBin (hcons (pconst 2) (hcons (pconst 1) (hcons (pconst 1) (hcons (pconst 2)
      (hcons htarNum (hcons htarDen (hcons (pconst 2)
        (hcons h2lenBin (hcons h2lenBin (pconst []))))))))))
  have hser : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList
      (fun ws ↦ serializeMenuOpt (productPartitionToMenuOpt ws)) := by
    refine (ComputableInPolyTime.ite hcond
      (happ (happ (happ hhdr (pconst [1, 1])) hbernNum) hbernDen)
      (pconst (serializeMenuOpt trivialNoMenuOptInstance))).of_eq fun ws ↦ ?_
    dsimp only [Function.comp_apply, id_eq]
    have hiff : (decide (2 ≤ ws.length) &&
          ((List.range ws.length).all fun j ↦ decide (1 ≤ ws.getD j 0)) &&
          decide (natSqrtBinary ws.prod * natSqrtBinary ws.prod = ws.prod)) = true ↔
        (2 ≤ ws.length ∧ (∀ w ∈ ws, 1 ≤ w) ∧
          natSqrtBinary ws.prod * natSqrtBinary ws.prod = ws.prod) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, ← forall_mem_one_le_iff_all_range, and_assoc]
    by_cases h : 2 ≤ ws.length ∧ (∀ w ∈ ws, 1 ≤ w) ∧
        natSqrtBinary ws.prod * natSqrtBinary ws.prod = ws.prod
    · rw [ite_eq_left_iff.mpr fun hf ↦ absurd (hiff.mpr h) hf]
      dsimp only [productPartitionToMenuOpt]
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
      simp [serializeMenuOpt, hdrFn, mul_comm 2 ws.length]
    · rw [ite_eq_right_iff.mpr fun ht ↦ absurd (hiff.mp ht) h]
      dsimp only [productPartitionToMenuOpt]
      rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h]
  exact computableInPolyTime_of_raw (hser.comp computableInPolyTime_encodeBinaryNatList_raw)
    fun _ ↦ rfl

/-- Polynomial-time many-one reduction from `productPartitionLanguage` to
`unitTwoMenuOptDecisionLanguage`. -/
theorem polyTimeManyOneReducible_productPartition_unitTwoMenuOpt :
    PolyTimeManyOneReducible encodeBinaryNatList encodeMenuOptDecision
      productPartitionLanguage unitTwoMenuOptDecisionLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨productPartitionToMenuOpt,
    computableInPolyTime_productPartitionToMenuOpt, productPartitionToMenuOpt_mem_iff⟩

private lemma computableInPolyTime_serializeMenuOpt :
    ComputableInPolyTime encodeMenuOptDecision encodeBinaryNatList serializeMenuOpt :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma computableInPolyTime_deserializeMenuOpt :
    ComputableInPolyTime encodeBinaryNatList encodeMenuOptDecision deserializeMenuOpt := by
  have hlen := computableInPolyTime_length_binNatList
  have hget : ∀ k : ℕ, ComputableInPolyTime encodeBinaryNatList encodeBinaryNat
      (fun ds : List ℕ ↦ ds.getD k 0) := fun k ↦
    ((computableInPolyTime_id encodeBinaryNatList).prodMk (pconst k)).comp
      computableInPolyTime_getD_binNatList
  have hmin : ∀ k : ℕ, ComputableInPolyTime encodeBinaryNatList unaryUnit
      (fun ds : List ℕ ↦ min (ds.getD k 0) ds.length) := fun k ↦
    (hlen.count_lt (((psnd : ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit)
          unaryUnit Prod.snd).comp computableInPolyTime_encodeBinaryNat_of_unary).prodMk
        ((pfst : ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit)
          encodeBinaryNatList Prod.fst).comp (hget k)) |>.comp
        computableInPolyTime_lt_binary)).of_eq fun ds ↦
      length_filter_range_lt_eq_min (ds.getD k 0) ds.length
  have hminBin := fun k ↦ (hmin k).comp computableInPolyTime_encodeBinaryNat_of_unary
  have hslice : ∀ off : List ℕ → ℕ, ComputableInPolyTime encodeBinaryNatList unaryUnit off →
      ∀ len : List ℕ → ℕ, ComputableInPolyTime encodeBinaryNatList unaryUnit len →
      ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList
        (fun ds ↦ (List.range (len ds)).map fun r ↦ ds.getD (off ds + r) 0) :=
    fun off hoff len hl ↦ computableInPolyTime_build_binNatList hl
      ((pfst.prodMk (((pfst.comp hoff).prodMk psnd).comp computableInPolyTime_add_unary)).comp
        computableInPolyTime_getD_binNatList)
  have h10 : ComputableInPolyTime encodeBinaryNatList unaryUnit (fun _ : List ℕ ↦ 10) := pconst 10
  have hoff2 := (h10.prodMk (hmin 7)).comp computableInPolyTime_add_unary
  have hoff3 := (hoff2.prodMk (hmin 8)).comp computableInPolyTime_add_unary
  have hcons := fun {f : List ℕ → ℕ} {g : List ℕ → List ℕ}
      (hf : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat f)
      (hg : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList g) ↦
    (hf.prodMk hg).comp computableInPolyTime_cons_binNatList
  have happ := fun {f g : List ℕ → List ℕ}
      (hf : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList f)
      (hg : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList g) ↦
    (hf.prodMk hg).comp computableInPolyTime_append_binNatList
  have hhdr : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList (fun ds : List ℕ ↦
      [ds.getD 0 0, ds.getD 1 0, ds.getD 2 0, ds.getD 3 0, ds.getD 4 0, ds.getD 5 0,
        ds.getD 6 0, min (ds.getD 7 0) ds.length, min (ds.getD 8 0) ds.length,
        min (ds.getD 9 0) ds.length]) :=
    hcons (hget 0) (hcons (hget 1) (hcons (hget 2) (hcons (hget 3) (hcons (hget 4)
      (hcons (hget 5) (hcons (hget 6) (hcons (hminBin 7) (hcons (hminBin 8)
        (hcons (hminBin 9) (pconst []))))))))))
  have hser : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList
      (fun ds ↦ serializeMenuOpt (deserializeMenuOpt ds)) := by
    refine (happ (happ (happ hhdr (hslice _ h10 _ (hmin 7)))
      (hslice _ hoff2 _ (hmin 8))) (hslice _ hoff3 _ (hmin 9))).of_eq fun ds ↦ ?_
    simp [serializeMenuOpt, deserializeMenuOpt]
  exact computableInPolyTime_of_raw (hser.comp computableInPolyTime_encodeBinaryNatList_raw)
    fun _ ↦ rfl

/-- **Theorem 1** (`\label{thm:nphard}`): Menu optimization is NP-hard even when restricted to
two providers ($M = 2$), unit capacities ($\bar c_1 = \bar c_2 = 1$), and menu size $k = 1$. -/
theorem thm_nphard : IsNPHard encodeMenuOptDecision unitTwoMenuOptDecisionLanguage :=
  productPartitionLanguage_isNPHard.of_retract_manyOneReducible
    polyTimeManyOneReducible_productPartition_unitTwoMenuOpt
    serializeMenuOpt deserializeMenuOpt
    computableInPolyTime_serializeMenuOpt computableInPolyTime_deserializeMenuOpt
    deserializeMenuOpt_serializeMenuOpt

/-- General menu optimization decision language is NP-hard under `encodeMenuOptDecision`. -/
theorem thm_nphard_general : IsNPHard encodeMenuOptDecision menuOptDecisionLanguage := by
  classical
  let clamp : MenuOptDecisionInstance → MenuOptDecisionInstance := fun inst ↦
    if inst.numProviders = 2 ∧ inst.cap = [1, 1] ∧ inst.menuLimit = 1 then inst
    else trivialNoMenuOptInstance
  have heq : ∀ k c : ℕ, ComputableInPolyTime encodeMenuOptDecision encodeBool
      (fun inst ↦ decide ((serializeMenuOpt inst).getD k 0 = c)) := fun k c ↦
    (((computableInPolyTime_serializeMenuOpt.prodMk (pconst k)).comp
      computableInPolyTime_getD_binNatList).prodMk (pconst c)).comp computableInPolyTime_eq_binary
  have hcond := ((((heq 1 2).and (heq 2 1)).and (heq 7 2)).and (heq 10 1)).and (heq 11 1)
  have hclamp : ComputableInPolyTime encodeMenuOptDecision encodeMenuOptDecision clamp := by
    refine (ComputableInPolyTime.ite hcond (computableInPolyTime_id encodeMenuOptDecision)
      (pconst trivialNoMenuOptInstance)).of_eq fun inst ↦ ?_
    have hiff : (decide ((serializeMenuOpt inst).getD 1 0 = 2) &&
          decide ((serializeMenuOpt inst).getD 2 0 = 1) &&
          decide ((serializeMenuOpt inst).getD 7 0 = 2) &&
          decide ((serializeMenuOpt inst).getD 10 0 = 1) &&
          decide ((serializeMenuOpt inst).getD 11 0 = 1)) = true ↔
        inst.numProviders = 2 ∧ inst.cap = [1, 1] ∧ inst.menuLimit = 1 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [show (serializeMenuOpt inst).getD 1 0 = inst.numProviders from rfl,
        show (serializeMenuOpt inst).getD 2 0 = inst.menuLimit from rfl,
        show (serializeMenuOpt inst).getD 7 0 = inst.cap.length from rfl]
      constructor
      · rintro ⟨⟨⟨⟨hp, hm⟩, hl⟩, h10⟩, h11⟩; refine ⟨hp, ?_, hm⟩
        rcases hcap : inst.cap with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩
        · simp [hcap] at hl
        · simp [hcap] at hl
        · have hc0 : (serializeMenuOpt inst).getD 10 0 = c0 := by simp [serializeMenuOpt, hcap]
          have hc1 : (serializeMenuOpt inst).getD 11 0 = c1 := by simp [serializeMenuOpt, hcap]
          simp [hc0 ▸ h10, hc1 ▸ h11]
        · simp [hcap] at hl
      · rintro ⟨hp, hcap, hm⟩; simp [serializeMenuOpt, hp, hcap, hm]
    dsimp only [clamp]
    by_cases h : inst.numProviders = 2 ∧ inst.cap = [1, 1] ∧ inst.menuLimit = 1
    · rw [ite_eq_left_iff.mpr fun hf ↦ absurd (hiff.mpr h) hf,
        ite_eq_left_iff.mpr fun hn ↦ absurd h hn]; rfl
    · rw [ite_eq_right_iff.mpr fun ht ↦ absurd (hiff.mp ht) h,
        ite_eq_right_iff.mpr fun hp ↦ absurd hp h]
  exact thm_nphard.of_manyOneReducible (polyTimeManyOneReducible_iff.mpr ⟨clamp, hclamp,
    fun inst ↦ by
    by_cases h : inst.numProviders = 2 ∧ inst.cap = [1, 1] ∧ inst.menuLimit = 1
    · simp [clamp, h, unitTwoMenuOptDecisionLanguage]
    · constructor
      · intro hmem; exact absurd hmem (fun hu ↦ h hu.2)
      · intro hc; exfalso; simp only [clamp, h, ↓reduceIte] at hc
        exact trivialNoMenuOptInstance_not_mem hc⟩)

end PolyTimeSection

/-- Positive and negative non-vacuity sanity witnesses for `unitTwoMenuOptDecisionLanguage`. -/
theorem unitTwoMenuOptDecision_witnesses :
    productPartitionToMenuOpt [2, 3, 6] ∈ unitTwoMenuOptDecisionLanguage ∧
      productPartitionToMenuOpt [2, 3] ∉ unitTwoMenuOptDecisionLanguage :=
  ⟨(productPartitionToMenuOpt_mem_iff [2, 3, 6]).mp
      Computability.productPartitionLanguage_witness_mem.left,
    fun h ↦ Computability.productPartitionLanguage_witness_not_mem.left
      ((productPartitionToMenuOpt_mem_iff [2, 3]).mpr h)⟩

end
end Papers.arxiv_2502_10353
