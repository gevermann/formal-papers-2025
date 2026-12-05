module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hojer Key, "A SAT-centered XAI method for
   Deep Learning based Video Understanding", arXiv:2503.23870, https://arxiv.org/abs/2503.23870.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23870.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Find
import Mathlib.Tactic.Linarith

/-!
# "Why Not?" (Contrastive) Explanations, Cardinality CNF & Abductive–Contrastive Duality

This module formalizes the "Why not?" (contrastive) explanation queries, Algorithm 2, and
complementary abductive–contrastive duality from Hojer Key, *A SAT-centered XAI method for Deep
Learning based Video Understanding* (`arXiv:2503.23870`, Sections 1.1.2, 2.1.1, 3.3.1–3.3.2,
Algorithm 2 at `main.tex:362-380`, and Section 4.1.4 at `main.tex:382-395`):

1. **Wording Clarification for Algorithm 2 (`main.tex:368-371`)**:
   `contrastiveHardFixed_unsat` proves that if `φ` hard-fixes the model's input variables to the
   original video `v` predicting `c₁ ≠ c₂`, then `φ ∧ (output = c₂)` is already unsatisfiable.
   Following Section 3.3.2 (`main.tex:264`), the model CNF `M` must instead constrain modified
   input variables `V'`, linked to the original input `v` by explicit flip indicator clauses
   `d_f ↔ (v'_f ≠ v_f)` (`main.tex:372-373`).
2. **Flip-Variable CNF & Sequential-Counter Cardinality CNF (`main.tex:268`, `main.tex:372-374`)**:
   - `flipVarsCNF` encodes `d_f ↔ (v'_f ≠ v_f)` so the true flip count equals `hammingDist v' v`.
   - `atMostKCNF` is a pure `Cslib.Logic.PL.CNF` Sinz sequential counter encoding `∑ d_i ≤ k`,
     proved both sound and complete.
   - `contrastiveBoundedCNF` combines `M(V')`, `output = c₂`, `flipVarsCNF`, and `atMostKCNF k`
     into a single pure CNF formula equisatisfiable with `∃ Δ, predict (flipFeatures v Δ) = c₂ ∧
     Δ.card ≤ k`.
3. **Algorithm 2 via Iterative Deepening (`whyNotExplanation`, `main.tex:374-378`)**:
   Proved **sound**, **minimum-cardinality** (hence **subset-minimal**), and **complete** (returns
   `none` iff no modification can achieve `c₂`, matching `main.tex:301`).
4. **Abductive–Contrastive Hitting-Set Duality (`main.tex:48-52`)**:
   Every abductive explanation intersects every contrastive explanation, and conversely hitting
   all contrastive (resp. abductive) explanations characterizes sufficiency (resp. contrastiveness).

## Main definitions

- `Papers.arxiv_2503_23870.flipBitCNF`
- `Papers.arxiv_2503_23870.flipVarsCNF`
- `Papers.arxiv_2503_23870.atMostKCNF`
- `Papers.arxiv_2503_23870.ContrastiveVar`
- `Papers.arxiv_2503_23870.contrastiveBoundedCNF`
- `Papers.arxiv_2503_23870.whyNotMinDist`
- `Papers.arxiv_2503_23870.whyNotExplanation`

## Main results

- `Papers.arxiv_2503_23870.contrastiveHardFixed_unsat`
- `Papers.arxiv_2503_23870.card_true_flips_eq_hammingDist`
- `Papers.arxiv_2503_23870.atMostKCNF_sound`
- `Papers.arxiv_2503_23870.atMostKCNF_complete`
- `Papers.arxiv_2503_23870.satisfiable_contrastiveBoundedCNF_iff`
- `Papers.arxiv_2503_23870.whyNotExplanation_sound`
- `Papers.arxiv_2503_23870.whyNotExplanation_minCard`
- `Papers.arxiv_2503_23870.whyNotExplanation_isSome_iff`
- `Papers.arxiv_2503_23870.abductive_inter_contrastive_nonempty`
- `Papers.arxiv_2503_23870.isSufficientExplanation_iff_hits_all_contrastive`
- `Papers.arxiv_2503_23870.exists_contrastive_subset_iff_hits_all_abductive`
-/

public section

namespace Papers.arxiv_2503_23870

open Cslib.Logic.PL

variable {V F O C : Type*}

/-! ### Wording Clarification for Algorithm 2 Lines 368–371 -/

/-- If the encoded formula fixes the model's input feature variables directly to the original video
`v` predicting `c₁ ≠ c₂`, then conjoining `output = c₂` is already unsatisfiable
(`main.tex:368-371`). Hence the contrastive query must evaluate `modelCNF` on modified input
variables `V'` (`main.tex:264`). -/
theorem contrastiveHardFixed_unsat [Fintype F] [DecidableEq F]
    {enc : LogicalEncoding V F O C} {predict : (F → Bool) → C}
    (hf : IsFaithfulEncoding enc predict) {feats : List F} (hfeats : ∀ f : F, f ∈ feats)
    {v : F → Bool} {c₂ : C} (hne : predict v ≠ c₂) :
    ¬ (enc.modelCNF ++ fixFeatureSet feats enc.featVar v Finset.univ ++
        enc.outputEqCNF c₂).Satisfiable := by
  rintro ⟨σ, hσ⟩
  simp only [CNF.eval_append, Bool.and_eq_true] at hσ
  have hfix := (eval_fixFeatureSet_eq_true_iff (fun f _ ↦ hfeats f) σ).mp hσ.1.2
  have hcomp : σ ∘ enc.featVar = v := funext fun f ↦ hfix f (Finset.mem_univ f)
  have hpred := hf.predict_eq_of_eval_outputEqCNF hσ.1.1 hσ.2
  rw [hcomp] at hpred
  exact hne hpred

/-! ### Flip-Variable CNF Clauses & Hamming Distance (`main.tex:268`, `main.tex:372-373`) -/

/-- Two-clause CNF encoding a flip indicator `flipV ↔ (featV ≠ origVal)`. -/
def flipBitCNF (origVal : Bool) (featV flipV : V) : CNF V :=
  if origVal then
    [[(featV, true), (flipV, true)], [(featV, false), (flipV, false)]]
  else
    [[(featV, false), (flipV, true)], [(featV, true), (flipV, false)]]

/-- Exact Boolean characterization of `flipBitCNF`. -/
theorem eval_flipBitCNF_iff (origVal : Bool) (featV flipV : V) (σ : V → Bool) :
    (flipBitCNF origVal featV flipV).eval σ = true ↔
      σ flipV = (σ featV != origVal) := by
  unfold flipBitCNF
  cases origVal <;>
    simp only [Bool.false_eq_true, ↓reduceIte, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons,
      Clause.eval_nil, Literal.eval_mk, Bool.or_false, Bool.and_true] <;>
    cases σ featV <;> cases σ flipV <;> decide

/-- CNF clauses relating modified input feature variables `featVar` to original values `v` via
flip indicator variables `flipVar` (`main.tex:372-373`). -/
def flipVarsCNF (feats : List F) (featVar flipVar : F → V) (v : F → Bool) : CNF V :=
  feats.flatMap fun f ↦ flipBitCNF (v f) (featVar f) (flipVar f)

/-- Exact characterization of `flipVarsCNF`: every `f ∈ feats` has
`σ (flipVar f) = (σ (featVar f) != v f)`. -/
theorem eval_flipVarsCNF_iff (feats : List F) (featVar flipVar : F → V) (v : F → Bool)
    (σ : V → Bool) :
    (flipVarsCNF feats featVar flipVar v).eval σ = true ↔
      ∀ f ∈ feats, σ (flipVar f) = (σ (featVar f) != v f) := by
  unfold flipVarsCNF
  simp [CNF.eval_flatMap_eq_true_iff, eval_flipBitCNF_iff]

/-- Under `flipVarsCNF`, the number of true flip variables equals `hammingDist (σ ∘ featVar) v`. -/
theorem card_true_flips_eq_hammingDist [Fintype F] {feats : List F} (hfeats : ∀ f : F, f ∈ feats)
    {featVar flipVar : F → V} {v : F → Bool} {σ : V → Bool}
    (h : (flipVarsCNF feats featVar flipVar v).eval σ = true) :
    (Finset.univ.filter fun f : F ↦ σ (flipVar f) = true).card =
      hammingDist (σ ∘ featVar) v := by
  have hflips := (eval_flipVarsCNF_iff feats featVar flipVar v σ).mp h
  rw [← card_diffFeatures_eq_hammingDist]
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_diffFeatures, Function.comp_apply]
  rw [hflips f (hfeats f)]
  cases σ (featVar f) <;> cases v f <;> decide

/-! ### Pure-CNF Sequential Counter Cardinality Constraint `∑ d_i ≤ k` (`main.tex:374`) -/

/-- Number of `true` bits among the first `r` coordinates of `x : Fin m → Bool`. -/
def prefixTrueCount {m : ℕ} (x : Fin m → Bool) (r : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ i.val < r ∧ x i = true).card

private theorem prefixTrueCount_zero {m : ℕ} (x : Fin m → Bool) :
    prefixTrueCount x 0 = 0 := by
  unfold prefixTrueCount
  simp

private theorem prefixTrueCount_succ {m : ℕ} (x : Fin m → Bool) {r : ℕ} (hr : r < m) :
    prefixTrueCount x (r + 1) = prefixTrueCount x r + (x ⟨r, hr⟩).toNat := by
  unfold prefixTrueCount
  cases hx : x ⟨r, hr⟩
  · simp only [Bool.toNat_false, add_zero]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hi⟩
      refine ⟨?_, hi⟩
      by_contra hge
      have heq : i = ⟨r, hr⟩ := Fin.ext (by dsimp; omega)
      rw [heq, hx] at hi
      exact Bool.noConfusion hi
    · rintro ⟨hlt, hi⟩
      exact ⟨by omega, hi⟩
  · simp only [Bool.toNat_true]
    have hnot : (⟨r, hr⟩ : Fin m) ∉
        Finset.univ.filter (fun i : Fin m ↦ i.val < r ∧ x i = true) := by
      simp
    have hins :
        Finset.univ.filter (fun i : Fin m ↦ i.val < r + 1 ∧ x i = true) =
          insert (⟨r, hr⟩ : Fin m)
            (Finset.univ.filter (fun i : Fin m ↦ i.val < r ∧ x i = true)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hlt, hi⟩
        by_cases heq : i.val = r
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr ⟨by omega, hi⟩
      · rintro (rfl | ⟨hlt, hi⟩)
        · exact ⟨Nat.lt_succ_self r, hx⟩
        · exact ⟨by omega, hi⟩
    rw [hins, Finset.card_insert_of_notMem hnot]

private theorem prefixTrueCount_full {m : ℕ} (x : Fin m → Bool) :
    prefixTrueCount x m = (Finset.univ.filter fun i : Fin m ↦ x i = true).card := by
  unfold prefixTrueCount
  congr 1
  ext i
  simp

/-- Sinz sequential-counter CNF encoding the cardinality bound `|{i : Fin m | d i = true}| ≤ k`
using tally variables `s : Fin (m + 1) → Fin (k + 2) → W` (`main.tex:374`). -/
def atMostKCNF {W : Type*} (m k : ℕ) (d : Fin m → W)
    (s : Fin (m + 1) → Fin (k + 2) → W) : CNF W :=
  ((List.finRange m).map fun i ↦
      [(d i, false), (s i.succ ⟨1, by omega⟩, true)]) ++
  ((List.finRange m).flatMap fun i ↦
    (List.finRange (k + 1)).map fun j ↦
      [(s i.castSucc j.succ, false), (s i.succ j.succ, true)]) ++
  ((List.finRange m).flatMap fun i ↦
    (List.finRange k).map fun j ↦
      [(d i, false), (s i.castSucc j.castSucc.succ, false), (s i.succ j.succ.succ, true)]) ++
  [litClause (s (Fin.last m) (Fin.last (k + 1))) false]

/-- **Soundness of `atMostKCNF`**: any satisfying assignment has at most `k` true bits among
`d 0, …, d (m - 1)`. -/
theorem atMostKCNF_sound {W : Type*} (m k : ℕ) (d : Fin m → W)
    (s : Fin (m + 1) → Fin (k + 2) → W) {σ : W → Bool}
    (h : (atMostKCNF m k d s).eval σ = true) :
    (Finset.univ.filter fun i : Fin m ↦ σ (d i) = true).card ≤ k := by
  unfold atMostKCNF at h
  simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_map_eq_true_iff,
    CNF.eval_flatMap_eq_true_iff, List.mem_finRange, forall_true_left, CNF.eval_cons,
    CNF.eval_nil, Bool.and_true, eval_litClause, beq_iff_eq] at h
  obtain ⟨⟨⟨htrig, hprop⟩, hinc⟩, hcap⟩ := h
  have hinv : ∀ (r : ℕ) (hr : r ≤ m) (j : Fin (k + 1)),
      j.val + 1 ≤ prefixTrueCount (σ ∘ d) r → σ (s ⟨r, by omega⟩ j.succ) = true := by
    intro r
    induction r with
    | zero =>
      intro _ j hle
      rw [prefixTrueCount_zero] at hle
      omega
    | succ r ih =>
      intro hr j hle
      have hrm : r < m := by omega
      let i : Fin m := ⟨r, hrm⟩
      have hcnt : prefixTrueCount (σ ∘ d) (r + 1) = prefixTrueCount (σ ∘ d) r + (σ (d i)).toNat :=
        prefixTrueCount_succ (σ ∘ d) hrm
      cases hdi : σ (d i)
      · rw [hcnt, hdi, Bool.toNat_false, add_zero] at hle
        have hprev := ih (by omega) j hle
        have hcl := hprop i j
        simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false,
          Bool.or_eq_true, beq_iff_eq] at hcl
        have hcast : i.castSucc = ⟨r, by omega⟩ := rfl
        have hsucc : i.succ = ⟨r + 1, by omega⟩ := rfl
        rw [hcast, hprev] at hcl
        rw [← hsucc]
        rcases hcl with hfalse | htrue
        · exact Bool.noConfusion hfalse
        · exact htrue
      · rw [hcnt, hdi, Bool.toNat_true] at hle
        by_cases hj0 : j.val = 0
        · have hj1 : j.succ = ⟨1, by omega⟩ := Fin.ext (by simp [hj0])
          have hcl := htrig i
          simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false,
            Bool.or_eq_true, beq_iff_eq] at hcl
          rw [hdi] at hcl
          have hsucc : i.succ = ⟨r + 1, by omega⟩ := rfl
          rw [← hsucc, hj1]
          rcases hcl with hfalse | htrue
          · exact Bool.noConfusion hfalse
          · exact htrue
        · let j' : Fin k := ⟨j.val - 1, by omega⟩
          have hprev := ih (by omega) j'.castSucc (by simp [j']; omega)
          have hcl := hinc i j'
          simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false,
            Bool.or_eq_true, beq_iff_eq] at hcl
          have hcast : i.castSucc = ⟨r, by omega⟩ := rfl
          have hsucc : i.succ = ⟨r + 1, by omega⟩ := rfl
          have hjeq : j'.succ.succ = j.succ := Fin.ext (by simp [j']; omega)
          rw [hdi, hcast, hprev] at hcl
          rw [← hsucc, ← hjeq]
          rcases hcl with hfalse | hfalse | htrue
          · exact Bool.noConfusion hfalse
          · exact Bool.noConfusion hfalse
          · exact htrue
  by_contra hgt
  have hge : k + 1 ≤ prefixTrueCount (σ ∘ d) m := by
    rw [prefixTrueCount_full]
    simp only [Function.comp_apply]
    omega
  have htrue := hinv m (Nat.le_refl m) (Fin.last k) (by simpa using hge)
  have hlast_r : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
  have hlast_j : (Fin.last k).succ = Fin.last (k + 1) := rfl
  rw [hlast_r, hlast_j, hcap] at htrue
  exact Bool.noConfusion htrue

/-- Standard tally assignment realizing `atMostKCNF` whenever at most `k` inputs are `true`. -/
def tallyAssign {m : ℕ} (x : Fin m → Bool) (k : ℕ)
    (r : Fin (m + 1)) (j : Fin (k + 2)) : Bool :=
  decide (j.val ≤ prefixTrueCount x r.val)

/-- **Completeness of `atMostKCNF`**: if an assignment `σ` agrees with `tallyAssign (σ ∘ d) k` on
all tally wires `s` and has at most `k` true bits on `d`, then it satisfies `atMostKCNF`. -/
theorem atMostKCNF_complete {W : Type*} (m k : ℕ) (d : Fin m → W)
    (s : Fin (m + 1) → Fin (k + 2) → W) {σ : W → Bool}
    (hs : ∀ r j, σ (s r j) = tallyAssign (σ ∘ d) k r j)
    (hcard : (Finset.univ.filter fun i : Fin m ↦ σ (d i) = true).card ≤ k) :
    (atMostKCNF m k d s).eval σ = true := by
  unfold atMostKCNF
  simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_map_eq_true_iff,
    CNF.eval_flatMap_eq_true_iff, List.mem_finRange, forall_true_left, CNF.eval_cons,
    CNF.eval_nil, Bool.and_true, eval_litClause, beq_iff_eq]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro i
    simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false,
      Bool.or_eq_true, beq_iff_eq, hs, tallyAssign, decide_eq_true_eq]
    cases hdi : σ (d i)
    · exact Or.inl rfl
    · right
      have hcnt : prefixTrueCount (σ ∘ d) (i.val + 1) =
          prefixTrueCount (σ ∘ d) i.val + 1 := by
        simpa [hdi] using prefixTrueCount_succ (σ ∘ d) i.isLt
      change 1 ≤ prefixTrueCount (σ ∘ d) (i.val + 1)
      omega
  · intro i j
    simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false,
      Bool.or_eq_true, beq_iff_eq, hs, tallyAssign, decide_eq_false_iff_not, decide_eq_true_eq]
    by_cases hle : j.succ.val ≤ prefixTrueCount (σ ∘ d) i.val
    · right
      have hcnt := prefixTrueCount_succ (σ ∘ d) i.isLt
      change j.succ.val ≤ prefixTrueCount (σ ∘ d) (i.val + 1)
      omega
    · exact Or.inl hle
  · intro i j
    simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false,
      Bool.or_eq_true, beq_iff_eq, hs, tallyAssign, decide_eq_false_iff_not, decide_eq_true_eq]
    cases hdi : σ (d i)
    · exact Or.inl rfl
    · by_cases hle : j.castSucc.succ.val ≤ prefixTrueCount (σ ∘ d) i.val
      · refine Or.inr (Or.inr ?_)
        have hcnt : prefixTrueCount (σ ∘ d) (i.val + 1) =
            prefixTrueCount (σ ∘ d) i.val + 1 := by
          simpa [hdi] using prefixTrueCount_succ (σ ∘ d) i.isLt
        change j.val + 2 ≤ prefixTrueCount (σ ∘ d) (i.val + 1)
        have hle' : j.val + 1 ≤ prefixTrueCount (σ ∘ d) i.val := hle
        omega
      · exact Or.inr (Or.inl hle)
  · rw [hs, tallyAssign, decide_eq_false_iff_not]
    change ¬ (k + 1 ≤ prefixTrueCount (σ ∘ d) m)
    rw [prefixTrueCount_full]
    simp only [Function.comp_apply]
    omega

/-! ### Combined Bounded Contrastive SAT Formula & Algorithm 2 (`main.tex:362-380`) -/

/-- Disjoint variable space for the cardinality-bounded contrastive SAT problem
(`main.tex:372-374`): model variables, feature-flip indicator variables, and sequential-counter
tally variables. -/
inductive ContrastiveVar (V F : Type*) (m k : ℕ) where
  /-- Encoded model variable in `V`. -/
  | model : V → ContrastiveVar V F m k
  /-- Bit-flip indicator variable `d_f` for feature `f : F`. -/
  | flip : F → ContrastiveVar V F m k
  /-- Sequential-counter tally variable `s_{r, j}` for `∑ d_i ≤ k`. -/
  | count : Fin (m + 1) → Fin (k + 2) → ContrastiveVar V F m k
  deriving DecidableEq

/-- Complete pure-CNF contrastive SAT query with Hamming-distance budget `k`
(`main.tex:264-268`, `main.tex:371-374`):
`M(V') ∧ (output = c₂) ∧ flipVarsCNF(V, V', d) ∧ atMostKCNF(d, k)`. -/
def contrastiveBoundedCNF {m : ℕ} (enc : LogicalEncoding V F O C) (e : Fin m ≃ F)
    (v : F → Bool) (c₂ : C) (k : ℕ) : CNF (ContrastiveVar V F m k) :=
  enc.modelCNF.relabel ContrastiveVar.model ++
  (enc.outputEqCNF c₂).relabel ContrastiveVar.model ++
  flipVarsCNF ((List.finRange m).map e)
    (ContrastiveVar.model ∘ enc.featVar) ContrastiveVar.flip v ++
  atMostKCNF m k (fun i ↦ ContrastiveVar.flip (e i)) ContrastiveVar.count

/-- **Exact equisatisfiability of `contrastiveBoundedCNF`**: under a faithful encoding of
`predict`, the bounded contrastive CNF is satisfiable iff there exists a contrastive explanation
`Δ` of cardinality at most `k` (equivalently a modified input `v'` with `predict v' = c₂` and
`hammingDist v' v ≤ k`). -/
theorem satisfiable_contrastiveBoundedCNF_iff {m : ℕ} [DecidableEq F]
    {enc : LogicalEncoding V F O C} {predict : (F → Bool) → C}
    (hf : IsFaithfulEncoding enc predict) (e : Fin m ≃ F) (v : F → Bool) (c₂ : C) (k : ℕ) :
    (contrastiveBoundedCNF enc e v c₂ k).Satisfiable ↔
      ∃ Δ : Finset F, IsContrastiveExplanation predict v c₂ Δ ∧ Δ.card ≤ k := by
  let _ : Fintype F := Fintype.ofEquiv (Fin m) e
  have hfeats : ∀ f : F, f ∈ (List.finRange m).map e := fun f ↦
    List.mem_map.mpr ⟨e.symm f, List.mem_finRange _, e.apply_symm_apply f⟩
  constructor
  · rintro ⟨σ, hσ⟩
    unfold contrastiveBoundedCNF at hσ
    simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_relabel] at hσ
    obtain ⟨⟨⟨hm, ho⟩, hflip⟩, hcard⟩ := hσ
    let v' : F → Bool := (σ ∘ ContrastiveVar.model) ∘ enc.featVar
    have hpred : predict v' = c₂ := hf.predict_eq_of_eval_outputEqCNF hm ho
    let Δ : Finset F := diffFeatures v v'
    have hcxp : IsContrastiveExplanation predict v c₂ Δ := by
      rw [isContrastiveExplanation_iff, flipFeatures_diffFeatures]
      exact hpred
    have hflips_card :
        (Finset.univ.filter fun f : F ↦ σ (ContrastiveVar.flip f) = true).card = Δ.card := by
      rw [card_true_flips_eq_hammingDist hfeats hflip, card_diffFeatures_eq_hammingDist]
      rfl
    have hbij :
        (Finset.univ.filter fun i : Fin m ↦ σ (ContrastiveVar.flip (e i)) = true).card =
          (Finset.univ.filter fun f : F ↦ σ (ContrastiveVar.flip f) = true).card := by
      refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · intro i₁ _ i₂ _ heq
        exact e.injective heq
      · intro f hfmem
        refine ⟨e.symm f, ?_, e.apply_symm_apply f⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfmem ⊢
        simpa using hfmem
    have hle : Δ.card ≤ k := by
      rw [← hflips_card, ← hbij]
      exact atMostKCNF_sound m k _ _ hcard
    exact ⟨Δ, hcxp, hle⟩
  · rintro ⟨Δ, hcxp, hle⟩
    have hcxp_eq : predict (flipFeatures v Δ) = c₂ :=
      (isContrastiveExplanation_iff predict v c₂ Δ).mp hcxp
    let v' : F → Bool := flipFeatures v Δ
    obtain ⟨σm, hm, hv', ho⟩ := hf.exists_assignment_for_input v'
    have ho₂ : (enc.outputEqCNF c₂).eval σm = true := by
      rwa [show predict v' = c₂ from hcxp_eq] at ho
    let dBits : Fin m → Bool := fun i ↦ (v' (e i) != v (e i))
    let σ : ContrastiveVar V F m k → Bool := fun w ↦ match w with
      | .model u => σm u
      | .flip f => v' f != v f
      | .count r j => tallyAssign dBits k r j
    refine ⟨σ, ?_⟩
    unfold contrastiveBoundedCNF
    simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_relabel]
    refine ⟨⟨⟨hm, ho₂⟩, ?_⟩, ?_⟩
    · rw [eval_flipVarsCNF_iff]
      intro f _
      change (v' f != v f) = (σm (enc.featVar f) != v f)
      rw [hv' f]
    · apply atMostKCNF_complete m k _ _ (fun _ _ ↦ rfl)
      have hcard_eq :
          (Finset.univ.filter fun i : Fin m ↦ σ (ContrastiveVar.flip (e i)) = true).card =
            Δ.card := by
        have hcard_f :
            (Finset.univ.filter fun f : F ↦ (v' f != v f) = true).card = Δ.card := by
          rw [← diffFeatures_flipFeatures v Δ]
          congr 1
          ext f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_diffFeatures]
          change (v' f != v f) = true ↔ v' f ≠ v f
          cases v' f <;> cases v f <;> simp
        rw [← hcard_f]
        refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi
        · intro i₁ _ i₂ _ heq
          exact e.injective heq
        · intro f hfmem
          refine ⟨e.symm f, ?_, e.apply_symm_apply f⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfmem ⊢
          simpa [σ] using hfmem
      rw [hcard_eq]
      exact hle

/-- Iterative-deepening search (`k = 0, 1, …, m`) for the minimum number of bit flips achieving
alternative prediction `c₂` (Algorithm 2, `main.tex:374-376`). -/
noncomputable def whyNotMinDist {m : ℕ} (enc : LogicalEncoding V F O C) (e : Fin m ≃ F)
    (v : F → Bool) (c₂ : C) : Option ℕ :=
  (List.range (m + 1)).find? fun k ↦
    by
      classical
      exact decide (contrastiveBoundedCNF enc e v c₂ k).Satisfiable

/-- Algorithm 2 ("Why not?" / contrastive explanation, `main.tex:362-380`): finds the minimum
flip budget `k` via iterative deepening over `contrastiveBoundedCNF` and extracts the flipped
feature set `Δ` from a satisfying assignment (or returns `none` if no modification reaches `c₂`).
-/
noncomputable def whyNotExplanation {m : ℕ} [Fintype F]
    (enc : LogicalEncoding V F O C) (e : Fin m ≃ F) (v : F → Bool) (c₂ : C) :
    Option (Finset F) :=
  match whyNotMinDist enc e v c₂ with
  | none => none
  | some k =>
    by
      classical
      exact if hsat : ∃ σ, (contrastiveBoundedCNF enc e v c₂ k).eval σ = true then
        let σ := Classical.choose hsat
        some (diffFeatures v ((σ ∘ ContrastiveVar.model) ∘ enc.featVar))
      else none

private theorem whyNotMinDist_spec {m : ℕ} {enc : LogicalEncoding V F O C} {e : Fin m ≃ F}
    {v : F → Bool} {c₂ : C} {k : ℕ} (h : whyNotMinDist enc e v c₂ = some k) :
    k ≤ m ∧ (contrastiveBoundedCNF enc e v c₂ k).Satisfiable ∧
      ∀ k' < k, ¬ (contrastiveBoundedCNF enc e v c₂ k').Satisfiable := by
  unfold whyNotMinDist at h
  have hmem : k ∈ List.range (m + 1) := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  have hle : k ≤ m := Nat.lt_succ_iff.mp (List.mem_range.mp hmem)
  have hsat : (contrastiveBoundedCNF enc e v c₂ k).Satisfiable := by
    classical
    exact of_decide_eq_true hpred
  refine ⟨hle, hsat, fun k' hk' ↦ ?_⟩
  have hidx := List.find?_eq_some_iff_append.mp h
  obtain ⟨_, as, bs, hrange, hnot⟩ := hidx
  have hlen_as : as.length = k := by
    have hget : (List.range (m + 1))[as.length]'(by rw [hrange]; simp) = k := by
      simp [hrange]
    rw [List.getElem_range] at hget
    exact hget
  have hk'_mem : k' ∈ as := by
    have hget_opt := congrArg (fun l : List ℕ ↦ l[k']?) hrange
    have hleft : (List.range (m + 1))[k']? = some k' := by
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_range]
    have hright : (as ++ k :: bs)[k']? = some (as[k']'(by omega)) := by
      rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
    rw [hleft, hright, Option.some.injEq] at hget_opt
    rw [hget_opt]
    exact List.getElem_mem (by omega)
  have hfalse := hnot k' hk'_mem
  classical
  exact of_decide_eq_false (by simpa using hfalse)

/-- **Soundness and optimality of Algorithm 2 (`main.tex:386-393`)**: if `whyNotExplanation`
returns `some Δ`, then `Δ` is a globally minimum-cardinality contrastive explanation (minimizing
`hammingDist`) and hence also subset-minimal. -/
theorem whyNotExplanation_minCard {m : ℕ} [Fintype F] [DecidableEq F]
    {enc : LogicalEncoding V F O C} {predict : (F → Bool) → C}
    (hf : IsFaithfulEncoding enc predict) (e : Fin m ≃ F) (v : F → Bool) (c₂ : C)
    {Δ : Finset F} (h : whyNotExplanation enc e v c₂ = some Δ) :
    IsMinCardContrastiveExplanation predict v c₂ Δ := by
  unfold whyNotExplanation at h
  cases hmin : whyNotMinDist enc e v c₂ with
  | none =>
    rw [hmin] at h
    cases h
  | some k =>
    obtain ⟨_, hsat, hleast⟩ := whyNotMinDist_spec hmin
    have hsat' : ∃ σ, (contrastiveBoundedCNF enc e v c₂ k).eval σ = true := hsat
    rw [hmin] at h
    dsimp only at h
    set σ := Classical.choose hsat'
    have hΔ : Δ = diffFeatures v ((σ ∘ ContrastiveVar.model) ∘ enc.featVar) := by
      classical
      simpa [σ, hsat'] using h.symm
    have hσ : (contrastiveBoundedCNF enc e v c₂ k).eval σ = true := Classical.choose_spec hsat'
    have hfeats : ∀ f : F, f ∈ (List.finRange m).map e := fun f ↦
      List.mem_map.mpr ⟨e.symm f, List.mem_finRange _, e.apply_symm_apply f⟩
    unfold contrastiveBoundedCNF at hσ
    simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_relabel] at hσ
    obtain ⟨⟨⟨hm, ho⟩, hflip⟩, hcard⟩ := hσ
    have hcxp : IsContrastiveExplanation predict v c₂ Δ := by
      rw [isContrastiveExplanation_iff, hΔ, flipFeatures_diffFeatures]
      exact hf.predict_eq_of_eval_outputEqCNF hm ho
    have hcard_le_k : Δ.card ≤ k := by
      have hflips_card :
          (Finset.univ.filter fun f : F ↦ σ (ContrastiveVar.flip f) = true).card = Δ.card := by
        rw [hΔ, card_true_flips_eq_hammingDist hfeats hflip, card_diffFeatures_eq_hammingDist]
        rfl
      have hbij :
          (Finset.univ.filter fun i : Fin m ↦ σ (ContrastiveVar.flip (e i)) = true).card =
          (Finset.univ.filter fun f : F ↦ σ (ContrastiveVar.flip f) = true).card := by
        refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
        · intro i hi; simpa using hi
        · intro i₁ _ i₂ _ heq; exact e.injective heq
        · intro f hfmem
          refine ⟨e.symm f, ?_, e.apply_symm_apply f⟩
          simpa using hfmem
      rw [← hflips_card, ← hbij]
      exact atMostKCNF_sound m k _ _ hcard
    rw [isMinCardContrastiveExplanation_iff]
    refine ⟨hcxp, fun Δ' hcxp' ↦ ?_⟩
    by_contra hgt
    have hlt : Δ'.card < k := by omega
    have hsat_lt : (contrastiveBoundedCNF enc e v c₂ Δ'.card).Satisfiable :=
      (satisfiable_contrastiveBoundedCNF_iff hf e v c₂ Δ'.card).mpr ⟨Δ', hcxp', Nat.le_refl _⟩
    exact hleast Δ'.card hlt hsat_lt

/-- **Soundness of Algorithm 2**: any returned flip set `Δ` produces alternative prediction `c₂`. -/
theorem whyNotExplanation_sound {m : ℕ} [Fintype F] [DecidableEq F]
    {enc : LogicalEncoding V F O C} {predict : (F → Bool) → C}
    (hf : IsFaithfulEncoding enc predict) (e : Fin m ≃ F) (v : F → Bool) (c₂ : C)
    {Δ : Finset F} (h : whyNotExplanation enc e v c₂ = some Δ) :
    IsContrastiveExplanation predict v c₂ Δ :=
  ((isMinCardContrastiveExplanation_iff predict v c₂ Δ).mp
    (whyNotExplanation_minCard hf e v c₂ h)).1

/-- **Subset-minimality of Algorithm 2**: no strict subset of the returned flip set `Δ` achieves
`c₂`. -/
theorem whyNotExplanation_subsetMinimal {m : ℕ} [Fintype F] [DecidableEq F]
    {enc : LogicalEncoding V F O C} {predict : (F → Bool) → C}
    (hf : IsFaithfulEncoding enc predict) (e : Fin m ≃ F) (v : F → Bool) (c₂ : C)
    {Δ : Finset F} (h : whyNotExplanation enc e v c₂ = some Δ) :
    IsSubsetMinimalContrastiveExplanation predict v c₂ Δ :=
  (whyNotExplanation_minCard hf e v c₂ h).subsetMinimal

/-- **Completeness of Algorithm 2 (`main.tex:301`, `main.tex:390-393`)**: `whyNotExplanation`
returns `some Δ` if and only if some modified input achieves alternative class `c₂` (equivalently
iff `(enc.modelCNF ++ enc.outputEqCNF c₂).Satisfiable`). -/
theorem whyNotExplanation_isSome_iff {m : ℕ} [Fintype F]
    {enc : LogicalEncoding V F O C} {predict : (F → Bool) → C}
    (hf : IsFaithfulEncoding enc predict) (e : Fin m ≃ F) (v : F → Bool) (c₂ : C) :
    (whyNotExplanation enc e v c₂).isSome ↔
      (enc.modelCNF ++ enc.outputEqCNF c₂).Satisfiable := by
  classical
  have hcardF : Fintype.card F = m := (Fintype.card_congr e).symm.trans (Fintype.card_fin m)
  constructor
  · intro hsome
    obtain ⟨Δ, hΔ⟩ := Option.isSome_iff_exists.mp hsome
    have hcxp := (isContrastiveExplanation_iff predict v c₂ Δ).mp
      (whyNotExplanation_sound hf e v c₂ hΔ)
    obtain ⟨σ, hm, _, ho⟩ := hf.exists_assignment_for_input (flipFeatures v Δ)
    refine ⟨σ, ?_⟩
    rw [CNF.eval_append, Bool.and_eq_true]
    exact ⟨hm, by rwa [hcxp] at ho⟩
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_append, Bool.and_eq_true] at hσ
    let Δ : Finset F := diffFeatures v (σ ∘ enc.featVar)
    have hcxp : IsContrastiveExplanation predict v c₂ Δ := by
      rw [isContrastiveExplanation_iff, flipFeatures_diffFeatures]
      exact hf.predict_eq_of_eval_outputEqCNF hσ.1 hσ.2
    have hle : Δ.card ≤ m := by
      rw [← hcardF]
      exact Finset.card_le_univ Δ
    have hsat_m : (contrastiveBoundedCNF enc e v c₂ m).Satisfiable :=
      (satisfiable_contrastiveBoundedCNF_iff hf e v c₂ m).mpr ⟨Δ, hcxp, hle⟩
    have hmin_some : (whyNotMinDist enc e v c₂).isSome := by
      unfold whyNotMinDist
      rw [List.find?_isSome]
      refine ⟨m, List.mem_range.mpr (Nat.lt_succ_self m), ?_⟩
      exact decide_eq_true hsat_m
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hmin_some
    obtain ⟨_, hsat_k, _⟩ := whyNotMinDist_spec hk
    have hsat_k' : ∃ σ, (contrastiveBoundedCNF enc e v c₂ k).eval σ = true := hsat_k
    unfold whyNotExplanation
    rw [hk]
    simp [hsat_k']

/-- When `whyNotExplanation` returns `none`, no input modification can flip the prediction to `c₂`
(`main.tex:301`). -/
theorem whyNotExplanation_eq_none_iff {m : ℕ} [Fintype F]
    {enc : LogicalEncoding V F O C} {predict : (F → Bool) → C}
    (hf : IsFaithfulEncoding enc predict) (e : Fin m ≃ F) (v : F → Bool) (c₂ : C) :
    whyNotExplanation enc e v c₂ = none ↔ ∀ v' : F → Bool, predict v' ≠ c₂ := by
  rw [← Option.not_isSome_iff_eq_none, whyNotExplanation_isSome_iff hf e v c₂]
  constructor
  · intro hunsat v' hpred
    obtain ⟨σ, hm, _, ho⟩ := hf.exists_assignment_for_input v'
    rw [hpred] at ho
    exact hunsat ⟨σ, by rw [CNF.eval_append, Bool.and_eq_true]; exact ⟨hm, ho⟩⟩
  · rintro hnone ⟨σ, hσ⟩
    rw [CNF.eval_append, Bool.and_eq_true] at hσ
    exact hnone (σ ∘ enc.featVar) (hf.predict_eq_of_eval_outputEqCNF hσ.1 hσ.2)

/-! ### Complementary Abductive–Contrastive Duality (§1.1.2, `main.tex:48-52`) -/

/-- Every sufficient (abductive) explanation `E` intersects every contrastive explanation `Δ`
for any alternative class `c₂ ≠ predict v`. -/
theorem abductive_inter_contrastive_nonempty [DecidableEq F]
    {predict : (F → Bool) → C} {v : F → Bool} {c₂ : C} {E Δ : Finset F}
    (hE : IsSufficientExplanation predict v E)
    (hΔ : IsContrastiveExplanation predict v c₂ Δ)
    (hne : c₂ ≠ predict v) :
    (E ∩ Δ).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hagree : ∀ f ∈ E, flipFeatures v Δ f = v f := by
    intro f hfE
    have hfnot : f ∉ Δ := by
      intro hfΔ
      have : f ∈ E ∩ Δ := Finset.mem_inter.mpr ⟨hfE, hfΔ⟩
      rw [hempty] at this
      exact Finset.notMem_empty f this
    exact flipFeatures_of_notMem v hfnot
  have hpred := (isSufficientExplanation_iff predict v E).mp hE (flipFeatures v Δ) hagree
  have hcxp := (isContrastiveExplanation_iff predict v c₂ Δ).mp hΔ
  exact hne (hcxp.symm.trans hpred)

/-- **Hitting-set characterization of abductive explanations**: `E` is a sufficient explanation for
`predict v` if and only if `E` intersects every contrastive flip set `Δ` that changes the
prediction away from `predict v`. -/
theorem isSufficientExplanation_iff_hits_all_contrastive [Finite F] [DecidableEq F]
    (predict : (F → Bool) → C) (v : F → Bool) (E : Finset F) :
    IsSufficientExplanation predict v E ↔
      ∀ Δ : Finset F, predict (flipFeatures v Δ) ≠ predict v → (E ∩ Δ).Nonempty := by
  let _ : Fintype F := Fintype.ofFinite F
  constructor
  · intro hE Δ hne
    exact abductive_inter_contrastive_nonempty hE
      ((isContrastiveExplanation_iff predict v (predict (flipFeatures v Δ)) Δ).mpr rfl) hne
  · intro hhits
    rw [isSufficientExplanation_iff]
    intro v' hv'
    by_contra hne
    let Δ : Finset F := diffFeatures v v'
    have hflip : predict (flipFeatures v Δ) ≠ predict v := by
      rwa [flipFeatures_diffFeatures]
    obtain ⟨f, hf⟩ := hhits Δ hflip
    obtain ⟨hfE, hfΔ⟩ := Finset.mem_inter.mp hf
    have hdiff : v' f ≠ v f := (mem_diffFeatures v v' f).mp hfΔ
    exact hdiff (hv' f hfE)

/-- **Dual hitting-set characterization of contrastive sets**: a feature set `Δ` contains some
subset of flips changing the prediction away from `predict v` if and only if `Δ` intersects every
sufficient (abductive) explanation `E`. -/
theorem exists_contrastive_subset_iff_hits_all_abductive [Finite F] [DecidableEq F]
    (predict : (F → Bool) → C) (v : F → Bool) (Δ : Finset F) :
    (∃ Δ' : Finset F, Δ' ⊆ Δ ∧ predict (flipFeatures v Δ') ≠ predict v) ↔
      ∀ E : Finset F, IsSufficientExplanation predict v E → (E ∩ Δ).Nonempty := by
  let _ : Fintype F := Fintype.ofFinite F
  constructor
  · rintro ⟨Δ', hsub, hne⟩ E hE
    obtain ⟨f, hf⟩ := abductive_inter_contrastive_nonempty hE
      ((isContrastiveExplanation_iff predict v (predict (flipFeatures v Δ')) Δ').mpr rfl) hne
    obtain ⟨hfE, hfΔ'⟩ := Finset.mem_inter.mp hf
    exact ⟨f, Finset.mem_inter.mpr ⟨hfE, hsub hfΔ'⟩⟩
  · intro hhits
    by_contra hno
    push Not at hno
    have hcomp_suff : IsSufficientExplanation predict v Δᶜ := by
      rw [isSufficientExplanation_iff]
      intro v' hv'
      let Δ' : Finset F := diffFeatures v v'
      have hsub : Δ' ⊆ Δ := by
        intro f hf
        have hdiff : v' f ≠ v f := (mem_diffFeatures v v' f).mp hf
        by_contra hnot
        exact hdiff (hv' f (Finset.mem_compl.mpr hnot))
      have heq := hno Δ' hsub
      rwa [flipFeatures_diffFeatures] at heq
    obtain ⟨f, hf⟩ := hhits Δᶜ hcomp_suff
    obtain ⟨hfC, hfΔ⟩ := Finset.mem_inter.mp hf
    exact Finset.mem_compl.mp hfC hfΔ

end Papers.arxiv_2503_23870
