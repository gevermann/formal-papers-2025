module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Jane Lange, Carmen
   Strassle, Li-Yang Tan, "Samplability makes learning easier", arXiv:2512.01276,
   https://arxiv.org/abs/2512.01276. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Boolean.Complexity
public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Basic
public import Papers.arxiv_2512_01276.Defs
public import Papers.arxiv_2512_01276.SpacVsPac

import Cslib.Computability.Circuit.Finite
import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.VCDimension
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Statistical Separation Against Efficient Adversaries (`arXiv:2512.01276`, §7.1)

This module formalizes Section 7.1 (`online.tex:64-135`):

- `card_circuitAdversary_le`: explicit counting bound for size-`s` `CircuitAdversary n`s.
- `mistakes_defaultZeroLearner_of_consistent`, `totalMistakes_defaultZeroLearner_le`: mistake bound
  for `defaultZeroLearner n cap` against any valid circuit adversary whose positive-labeled set has
  cardinality at most `cap`.
- `thm_statistical_online` (`online.tex:66-135`): statistical separation between unbounded and
  size-`s` circuit online adversaries (`optimalMistakeBound ≥ 2^n / 2` vs `O(s log s)` mistakes).
-/

public section

namespace Papers.arxiv_2512_01276

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability
open Cslib.MachineLearning.PACLearning Cslib.MachineLearning.OnlineLearning.MistakeBound
open scoped BigOperators ENNReal

/-! ### Counting Size-`s` Circuit Adversaries -/

private theorem outerMeasure_biUnion_finset_le_os {α ι : Type*} (μ : PMF α) (s : Finset ι)
    (f : ι → Set α) :
    (μ.toOuterMeasure (⋃ i ∈ s, f i)).toReal ≤ ∑ i ∈ s, (μ.toOuterMeasure (f i)).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [show μ.toOuterMeasure ∅ = 0 from μ.toOuterMeasure.empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top μ _,
       Cslib.Probability.PMF.toOuterMeasure_ne_top μ _⟩)
      (MeasureTheory.measure_union_le _ _)).trans ?_
    rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)]
    linarith

/-- Explicit finite cover and cardinality bound for all `CircuitAdversary n` of size at most `s`. -/
theorem card_circuitAdversary_le (n s : ℕ) :
    ∃ F : Finset (CircuitAdversary n),
      F.card ≤ (s + 1) ^ 2 * (5 * (2 * s + 1) ^ 2) ^ s * (2 * s + 1) ^ (s + 1 + n) ∧
      ∀ adv : CircuitAdversary n, adv.size ≤ s → adv ∈ F := by
  classical
  let T := Σ (st : Fin (s + 1)) (g : Fin (s + 1)),
    Program Boolean.signature (st.1 + 1) g.1 ×
      (Fin (st.1 + 1 + n) → Wire (st.1 + 1) g.1)
  let mkAdv : T → CircuitAdversary n := fun ⟨st, _, prog, outs⟩ =>
    { stateBits := st.1, circuit := ⟨prog, outs⟩ }
  have : Fintype T := Fintype.ofFinite T
  let F : Finset (CircuitAdversary n) := Finset.univ.image mkAdv
  refine ⟨F, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    dsimp only [T]
    rw [Nat.card_sigma]
    calc ∑ st : Fin (s + 1),
          Nat.card (Σ g : Fin (s + 1),
            Program Boolean.signature (st.1 + 1) g.1 ×
              (Fin (st.1 + 1 + n) → Wire (st.1 + 1) g.1))
        ≤ ∑ _st : Fin (s + 1),
            (s + 1) * (5 * (2 * s + 1) ^ 2) ^ s * (2 * s + 1) ^ (s + 1 + n) := by
          refine Finset.sum_le_sum fun st _ => ?_
          rw [Nat.card_sigma]
          calc ∑ g : Fin (s + 1),
                Nat.card (Program Boolean.signature (st.1 + 1) g.1 ×
                  (Fin (st.1 + 1 + n) → Wire (st.1 + 1) g.1))
              ≤ ∑ _g : Fin (s + 1),
                  (5 * (2 * s + 1) ^ 2) ^ s * (2 * s + 1) ^ (s + 1 + n) := by
                refine Finset.sum_le_sum fun g _ => ?_
                rw [Nat.card_prod, Nat.card_fun,
                  Nat.card_eq_fintype_card (α := Wire (st.1 + 1) g.1), Wire.card,
                  Nat.card_eq_fintype_card (α := Fin (st.1 + 1 + n)), Fintype.card_fin]
                have hst_le : st.1 ≤ s := Nat.le_of_lt_succ st.2
                have hg_le : g.1 ≤ s := Nat.le_of_lt_succ g.2
                have hprog : Nat.card (Program Boolean.signature (st.1 + 1) g.1) ≤
                    (5 * (2 * s + 1) ^ 2) ^ s := by
                  have hrec : ∀ k ≤ s, Nat.card (Program Boolean.signature (st.1 + 1) k) ≤
                      (5 * (2 * s + 1) ^ 2) ^ k := by
                    intro k hk
                    induction k with
                    | zero => simp
                    | succ k ih =>
                      rw [Program.card_succ, pow_succ]
                      refine Nat.mul_le_mul (ih (by omega)) ?_
                      have hl := Line.card_le (σ := Boolean.signature) (st.1 + 1) k 2
                        (fun op => by cases op <;> simp)
                      simp only [Nat.card_eq_fintype_card, Boolean.Op.card] at hl
                      exact hl.trans (Nat.mul_le_mul_left 5
                        (Nat.pow_le_pow_left (by omega) 2))
                  exact (hrec g.1 hg_le).trans (Nat.pow_le_pow_right (by positivity) hg_le)
                have hout : (st.1 + 1 + g.1) ^ (st.1 + 1 + n) ≤ (2 * s + 1) ^ (s + 1 + n) :=
                  (Nat.pow_le_pow_left (by omega) _).trans
                    (Nat.pow_le_pow_right (by omega) (by omega))
                exact Nat.mul_le_mul hprog hout
            _ = (s + 1) * (5 * (2 * s + 1) ^ 2) ^ s * (2 * s + 1) ^ (s + 1 + n) := by
                simp [mul_assoc]
      _ = (s + 1) ^ 2 * (5 * (2 * s + 1) ^ 2) ^ s * (2 * s + 1) ^ (s + 1 + n) := by
          simp [sq, mul_assoc]
  · intro adv hadv
    have hst : adv.stateBits < s + 1 := by rw [CircuitAdversary.size_eq] at hadv; omega
    have hg : adv.circuit.size < s + 1 := by rw [CircuitAdversary.size_eq] at hadv; omega
    exact Finset.mem_image.mpr
      ⟨⟨⟨adv.stateBits, hst⟩, ⟨adv.circuit.size, hg⟩, (adv.circuit.program, adv.circuit.outputs)⟩,
        Finset.mem_univ _, rfl⟩

/-! ### Default-Zero Online Learner Analysis (`online.tex:84-130`) -/

/-- The set `T_Adv` of inputs that circuit adversary `adv` ever labels `true` when interacting
with online learner `A` (`online.tex:111-112`). -/
noncomputable def adversaryPosSet {n : ℕ} (adv : CircuitAdversary n)
    (A : OnlineLearner (BitString n) Bool) : Finset (BitString n) := by
  classical
  exact Finset.univ.filter fun x => ∃ T : ℕ, (x, true) ∈ adv.transcript A T

/-- If `adv` is valid for `restrictClass H (allBooleanFunctions n)` against `A`, then every input
ever labeled `true` by `adv` belongs to `H`. -/
theorem adversaryPosSet_subset_of_validFor {n : ℕ} {H : Finset (BitString n)}
    {adv : CircuitAdversary n} {A : OnlineLearner (BitString n) Bool}
    (hvalid : adv.ValidFor (restrictClass H (allBooleanFunctions n)) A) :
    adversaryPosSet adv A ⊆ H := by
  classical
  intro x hx
  obtain ⟨T, hT⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨c, hcC, hc⟩ := hvalid T
  obtain ⟨f, _, rfl⟩ := mem_restrictClass.mp hcC
  have hcx := hc (x, true) hT
  by_contra hxH
  simp [hxH] at hcx

/-- Helper: `mistakes A (S ++ [p]) = mistakes A S + (if A S p.1 = p.2 then 0 else 1)`. -/
theorem mistakes_append_singleton {α β : Type*} [DecidableEq β]
    (A : OnlineLearner α β) (S : List (α × β)) (p : α × β) :
    mistakes A (S ++ [p]) = mistakes A S + if A S p.1 = p.2 then 0 else 1 := by
  have hgen : ∀ (h L : List (α × β)),
      mistakesFrom A h (L ++ [p]) =
        mistakesFrom A h L + if A (h ++ L) p.1 = p.2 then 0 else 1 := by
    intro h L
    induction L generalizing h with
    | nil => simp [mistakesFrom]
    | cons q qs ih =>
      rcases q with ⟨x, y⟩
      simp only [List.cons_append, mistakesFrom, ih, List.append_assoc, List.nil_append]
      omega
  simpa [mistakes] using hgen [] S

/-- Helper: `defaultZeroQueue cap (S ++ [p]) = defaultZeroUpdate cap (defaultZeroQueue cap S) p`. -/
theorem defaultZeroQueue_append_singleton {n : ℕ} (cap : ℕ) (S : List (BitString n × Bool))
    (p : BitString n × Bool) :
    defaultZeroQueue cap (S ++ [p]) = defaultZeroUpdate cap (defaultZeroQueue cap S) p := by
  simp [defaultZeroQueue_eq_foldl, List.foldl_append]

/-- If a transcript `S` has at most `cap` distinct inputs labeled `true` and is consistent with some
function `f`, then `defaultZeroLearner n cap` makes at most `|{x | (x, true) ∈ S}|` mistakes on
`S` (`online.tex:128-129`). -/
theorem mistakes_defaultZeroLearner_of_consistent {n cap : ℕ} {S : List (BitString n × Bool)}
    {f : BooleanFunction n} (hf : ∀ p ∈ S, f p.1 = p.2)
    (hcap : (Finset.univ.filter fun x : BitString n => (x, true) ∈ S).card ≤ cap) :
    mistakes (defaultZeroLearner n cap) S ≤
      (Finset.univ.filter fun x : BitString n => (x, true) ∈ S).card := by
  classical
  -- Prove by induction on `S` (using `List.reverseRecOn`) that:
  -- 1. `defaultZeroQueue cap S` is duplicate-free (`Nodup`) and equals `{x | (x, true) ∈ S}` as a
  -- set,
  -- 2. `mistakes (defaultZeroLearner n cap) S ≤ (defaultZeroQueue cap S).length`.
  have hinv : ∀ (L : List (BitString n × Bool)),
      (∀ p ∈ L, f p.1 = p.2) →
      (Finset.univ.filter fun x : BitString n => (x, true) ∈ L).card ≤ cap →
      (defaultZeroQueue cap L).Nodup ∧
      (∀ x, x ∈ defaultZeroQueue cap L ↔ (x, true) ∈ L) ∧
      mistakes (defaultZeroLearner n cap) L ≤
        (Finset.univ.filter fun x : BitString n => (x, true) ∈ L).card := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro _ _
      simp [defaultZeroQueue_nil, mistakes, mistakesFrom]
    | append_singleton L p ih =>
      intro hfL hcapL
      have hf_pref : ∀ q ∈ L, f q.1 = q.2 := fun q hq => hfL q (List.mem_append_left _ hq)
      have hsub : (Finset.univ.filter fun x : BitString n => (x, true) ∈ L) ⊆
          Finset.univ.filter fun x : BitString n => (x, true) ∈ L ++ [p] := by
        intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          List.mem_append_left _ (Finset.mem_filter.mp hx).2⟩
      obtain ⟨hnodup, hmem, hmist⟩ := ih hf_pref ((Finset.card_le_card hsub).trans hcapL)
      have hq_len : (defaultZeroQueue cap L).length =
          (Finset.univ.filter fun x : BitString n => (x, true) ∈ L).card := by
        rw [← List.toFinset_card_of_nodup hnodup]
        congr 1
        ext x
        simp [hmem x]
      rw [defaultZeroQueue_append_singleton, mistakes_append_singleton]
      rcases p with ⟨x, b⟩
      cases b with
      | false =>
        have hupd : defaultZeroUpdate cap (defaultZeroQueue cap L) (x, false) =
            defaultZeroQueue cap L := defaultZeroUpdate_false cap _ x
        have hx_not_mem : (x, true) ∉ L := by
          intro hxt
          have h1 := hf_pref (x, true) hxt
          have h2 := hfL (x, false) (by simp)
          simp only at h1 h2
          rw [h1] at h2
          exact Bool.false_ne_true h2.symm
        have hpred : defaultZeroLearner n cap L x = false := by
          simp [defaultZeroLearner_apply, hmem x, hx_not_mem]
        have hset_eq : (Finset.univ.filter fun y : BitString n => (y, true) ∈ L ++ [(x, false)]) =
            Finset.univ.filter fun y : BitString n => (y, true) ∈ L := by
          ext y; simp
        rw [hupd, hpred, ite_eq_left rfl, add_zero, hset_eq]
        refine ⟨hnodup, fun y => ?_, hmist⟩
        simp [hmem y]
      | true =>
        by_cases hxL : (x, true) ∈ L
        · have hxQ : x ∈ defaultZeroQueue cap L := (hmem x).mpr hxL
          have hupd : defaultZeroUpdate cap (defaultZeroQueue cap L) (x, true) =
              defaultZeroQueue cap L := defaultZeroUpdate_of_mem cap hxQ true
          have hpred : defaultZeroLearner n cap L x = true := by
            simp [defaultZeroLearner_apply, hxQ]
          have hset_eq : (Finset.univ.filter fun y : BitString n => (y, true) ∈ L ++ [(x, true)]) =
              Finset.univ.filter fun y : BitString n => (y, true) ∈ L := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_append,
              List.mem_singleton, Prod.mk.injEq, and_true]
            exact ⟨fun h => h.elim id (fun heq => heq ▸ hxL), Or.inl⟩
          rw [hupd, hpred, ite_eq_left rfl, add_zero, hset_eq]
          refine ⟨hnodup, fun y => ?_, hmist⟩
          rw [hmem y]
          simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, and_true]
          exact ⟨Or.inl, fun h => h.elim id (fun heq => heq ▸ hxL)⟩
        · have hxQ : x ∉ defaultZeroQueue cap L := fun h => hxL ((hmem x).mp h)
          have hset_ins : (Finset.univ.filter fun y : BitString n => (y, true) ∈ L ++ [(x, true)]) =
              insert x (Finset.univ.filter fun y : BitString n => (y, true) ∈ L) := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_append,
              List.mem_singleton, Prod.mk.injEq, and_true, Finset.mem_insert]
            exact or_comm
          have hcard_ins : (Finset.univ.filter fun y : BitString n => (y, true) ∈ L ++ [(x,
            true)]).card =
              (Finset.univ.filter fun y : BitString n => (y, true) ∈ L).card + 1 := by
            rw [hset_ins, Finset.card_insert_of_notMem (by simp [hxL])]
          have hlt_cap : (defaultZeroQueue cap L).length < cap := by omega
          have hcap_ne : cap ≠ 0 := by omega
          have hupd : defaultZeroUpdate cap (defaultZeroQueue cap L) (x, true) =
              defaultZeroQueue cap L ++ [x] :=
            defaultZeroUpdate_of_notMem_lt hxQ hlt_cap
          rw [hupd, hcard_ins]
          refine ⟨?_, fun y => ?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨hnodup, List.nodup_singleton x, fun a ha b hb => ?_⟩
            simp only [List.mem_singleton] at hb
            subst hb
            exact fun heq => hxQ (heq ▸ ha)
          · simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, and_true, hmem y]
          · split_ifs <;> omega
  exact (hinv S hf hcap).2.2

/-- If `adv` is valid for `restrictClass H all` against `defaultZeroLearner n cap` and
`|(adversaryPosSet adv (defaultZeroLearner n cap))| ≤ cap`, then `totalMistakes ≤ cap`. -/
theorem totalMistakes_defaultZeroLearner_le {n cap : ℕ} {H : Finset (BitString n)}
    {adv : CircuitAdversary n}
    (hvalid : adv.ValidFor (restrictClass H (allBooleanFunctions n)) (defaultZeroLearner n cap))
    (hcap : (adversaryPosSet adv (defaultZeroLearner n cap)).card ≤ cap) :
    totalMistakes (defaultZeroLearner n cap) adv ≤ (cap : ℕ∞) := by
  classical
  rw [totalMistakes_eq_iSup]
  refine iSup_le fun T => ?_
  obtain ⟨c, _, hc⟩ := hvalid T
  have hsub : (Finset.univ.filter fun x : BitString n =>
      (x, true) ∈ adv.transcript (defaultZeroLearner n cap) T) ⊆
      adversaryPosSet adv (defaultZeroLearner n cap) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, T, (Finset.mem_filter.mp hx).2⟩
  have hcard_le : (Finset.univ.filter fun x : BitString n =>
      (x, true) ∈ adv.transcript (defaultZeroLearner n cap) T).card ≤ cap :=
    (Finset.card_le_card hsub).trans hcap
  exact_mod_cast (mistakes_defaultZeroLearner_of_consistent hc hcard_le).trans hcard_le

/-! ### Theorem `thm:statistical-online` (`online.tex:66-135`) -/

/-- Probability that a `1/2`-biased `d`-wise independent subset contains a fixed set `S` is at most
`2 ^ (-min S.card d)`. -/
theorem prob_subset_dwise_half {n d : ℕ} {μ : PMF (BitString n → Bool)}
    (hind : IsDWiseIndependent d μ) (hbias : IsDeltaBiased (1 / 2) μ)
    (S : Finset (BitString n)) :
    (μ.toOuterMeasure {ω | S ⊆ setOfIndicator ω}).toReal ≤
      (1 / 2 : ℝ) ^ (min S.card d) := by
  classical
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (Nat.min_le_left S.card d)
  have hsub_ev : {ω : BitString n → Bool | S ⊆ setOfIndicator ω} ⊆
      {ω : BitString n → Bool | T.restrict ω = fun _ : T => true} := by
    intro ω hω
    funext ⟨x, hx⟩
    have hxS := hTsub hx
    have hxH := hω hxS
    simpa [mem_setOfIndicator] using hxH
  refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hsub_ev).trans ?_
  have hmap_eq : (μ.toOuterMeasure {ω | T.restrict ω = fun _ : T => true}).toReal =
      ((μ.map T.restrict) (fun _ : T => true)).toReal := by
    have hpre : {ω : BitString n → Bool | T.restrict ω = fun _ : T => true} =
        T.restrict ⁻¹' ({fun _ : T => true} : Set (T → Bool)) := by ext ω; simp
    rw [hpre, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton]
  rw [hmap_eq, hind T (hTcard.le.trans (Nat.min_le_right _ _)),
    Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  have hterm : ∀ i : T, ((μ.map fun ω => ω i.1) true).toReal = 1 / 2 := fun i => hbias i.1
  simp_rw [hterm]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hTcard]

/-- **Theorem `thm:statistical-online`** (`online.tex:66-135`): for every `n ≥ 1`, there exists a
concept class `C` over `{0, 1}^n` such that:
1. Its optimal mistake bound (and Littlestone dimension) is at least `2 ^ n / 2` (in fact,
   there is a shattered set `H` of size `≥ 2 ^ n / 2` with `C = restrictClass H all`).
2. There is a universal constant `C_k` such that for every `s ≥ n`, letting
   `k = C_k * s * (Nat.clog 2 (s + 2) + 1)`, every valid size-`s` `CircuitAdversary` suffers at most
   `k` total mistakes against `defaultZeroLearner n k`. -/
theorem thm_statistical_online :
    ∃ C_k : ℕ, 1 ≤ C_k ∧
      ∀ {n : ℕ}, 1 ≤ n →
        ∃ C : ConceptClass (BitString n) Bool,
          ((2 ^ n / 2 : ℕ) : ℕ∞) ≤ optimalMistakeBound C ∧
          ∀ s : ℕ, n ≤ s →
            let k := C_k * s * (Nat.clog 2 (s + 2) + 1)
            ∀ adv : CircuitAdversary n, adv.size ≤ s →
              adv.ValidFor C (defaultZeroLearner n k) →
              totalMistakes (defaultZeroLearner n k) adv ≤ (k : ℕ∞) := by
  classical
  refine ⟨40, by omega, fun {n} hn => ?_⟩
  let μ : PMF (BitString n → Bool) := bernoulliSetDist n (1 / 2) (by norm_num) (by norm_num)
  have hind : IsDWiseIndependent (2 ^ n) μ := by
    intro S _
    -- `bernoulliSetDist` is fully independent (`PMF.pi`), hence `d`-wise independent for all `d`.
    ext y
    have hproj : ∀ i : S, μ.map (fun ω => ω i.1) =
      bernoulliPMF (1 / 2) (by norm_num) (by norm_num) := by
      intro i
      dsimp only [μ]
      rw [bernoulliSetDist_eq_pi]
      exact Cslib.Probability.PMF.pi_map_eval
        (fun _ => bernoulliPMF (1 / 2) (by norm_num) (by norm_num)) i.1
    simp_rw [hproj]
    -- Show `μ.map S.restrict = PMF.pi (fun _ : S => bernoulliPMF ...)`.
    let e : (BitString n → Bool) ≃ (S → Bool) × ({x : BitString n // x ∉ S} → Bool) :=
      { toFun := fun ω => (S.restrict ω, fun x => ω x.1)
        invFun := fun p x => if h : x ∈ S then p.1 ⟨x, h⟩ else p.2 ⟨x, h⟩
        left_inv := fun ω => by funext x; by_cases h : x ∈ S <;> simp [h]
        right_inv := fun ⟨a, b⟩ => by
          ext i
          · simp [i.2]
          · simp [i.2] }
    have hcomp : S.restrict = Prod.fst ∘ e := rfl
    rw [hcomp, ← PMF.map_comp]
    have hsplit : μ.map e =
        (Cslib.Probability.PMF.pi fun _ : S => bernoulliPMF (1 / 2) (by norm_num)
          (by norm_num)).bind
          (fun a => (Cslib.Probability.PMF.pi fun _ : {x : BitString n // x ∉ S} =>
            bernoulliPMF (1 / 2) (by norm_num) (by norm_num)).map (a, ·)) := by
      ext ⟨a, b⟩
      rw [show (a, b) = e (e.symm (a, b)) from (e.apply_symm_apply (a, b)).symm,
        PMF.map_apply_of_injective _ e.injective, PMF.bind_apply, tsum_fintype]
      rw [show e (e.symm (a, b)) = (a, b) from e.apply_symm_apply (a, b)]
      rw [Finset.sum_eq_single a (fun a' _ ha' => by
        simp [PMF.map_apply, ha'.symm]) (fun h => (h (Finset.mem_univ a)).elim)]
      rw [PMF.map_apply_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      simp only [μ, bernoulliSetDist_eq_pi, Cslib.Probability.PMF.pi_apply]
      rw [← Finset.prod_mul_prod_compl S]
      congr 1
      · refine Finset.prod_bij (fun x hx => ⟨x, hx⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h) (fun ⟨x, hx⟩ _ => ⟨x, hx, rfl⟩)
          (fun x hx => by simp [e, hx])
      · refine Finset.prod_bij (fun x hx => ⟨x, Finset.mem_compl.mp hx⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨x, hx⟩ _ => ⟨x, Finset.mem_compl.mpr hx, rfl⟩)
          (fun x hx => by simp [e, Finset.mem_compl.mp hx])
    rw [hsplit, PMF.map_bind]
    have hconst : (fun a : S → Bool =>
        ((Cslib.Probability.PMF.pi fun _ : {x : BitString n // x ∉ S} =>
          bernoulliPMF (1 / 2) (by norm_num) (by norm_num)).map (a, ·)).map Prod.fst) =
        fun a => PMF.pure a := by
      funext a; rw [PMF.map_comp]
      change (Cslib.Probability.PMF.pi _).map (Function.const _ a) = PMF.pure a
      exact PMF.map_const _ _
    rw [hconst, PMF.bind_pure]
  have hbias : IsDeltaBiased (1 / 2) μ := by
    intro x
    dsimp only [μ]
    rw [bernoulliSetDist_eq_pi, Cslib.Probability.PMF.pi_map_eval]
    exact bernoulliPMF_true_toReal (1 / 2) (by norm_num) (by norm_num)
  -- Event 1: `|(setOfIndicator ω)| ≥ 2^n / 2` has probability `≥ 1/2` by symmetry `ω ↦ !ω`.
  let goodLarge : Set (BitString n → Bool) := {ω | 2 ^ n / 2 ≤ (setOfIndicator ω).card}
  have hlarge : (1 / 2 : ℝ) ≤ (μ.toOuterMeasure goodLarge).toReal := by
    let flip : (BitString n → Bool) ≃ (BitString n → Bool) :=
      { toFun := fun ω x => !(ω x), invFun := fun ω x => !(ω x),
        left_inv := fun ω => by funext x; simp, right_inv := fun ω => by funext x; simp }
    have hmu_flip : ∀ ω, μ (flip ω) = μ ω := fun ω => by
      simp only [μ, bernoulliSetDist_eq_pi, Cslib.Probability.PMF.pi_apply]
      refine Finset.prod_congr rfl fun x _ => ?_
      have h12 : (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
      cases ω x <;> simp [flip, bernoulliPMF_apply, h12]
    have hcard_flip : ∀ ω, (setOfIndicator ω).card + (setOfIndicator (flip ω)).card = 2 ^ n :=
      fun ω => by
      have hcompl : setOfIndicator (flip ω) = (setOfIndicator ω)ᶜ := by
        ext x; simp [mem_setOfIndicator, flip]
      rw [hcompl, Finset.card_add_card_compl]
      simp [BitString]
    have hcov : Set.univ ⊆ goodLarge ∪ flip ⁻¹' goodLarge := by
      intro ω _
      have := hcard_flip ω
      by_cases h : 2 ^ n / 2 ≤ (setOfIndicator ω).card
      · exact Or.inl h
      · exact Or.inr (by change 2 ^ n / 2 ≤ (setOfIndicator (flip ω)).card; omega)
    have hflip_eq : (μ.toOuterMeasure (flip ⁻¹' goodLarge)).toReal =
        (μ.toOuterMeasure goodLarge).toReal := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, tsum_fintype, tsum_fintype]
      congr 1
      exact Fintype.sum_equiv flip _ _ fun ω => by
        by_cases h : flip ω ∈ goodLarge
        · simp [Set.indicator, h, hmu_flip ω]
        · simp [Set.indicator, h]
    have h1 : (1 : ℝ) ≤ (μ.toOuterMeasure goodLarge).toReal +
        (μ.toOuterMeasure (flip ⁻¹' goodLarge)).toReal := by
      have huniv : (μ.toOuterMeasure Set.univ).toReal = 1 := by
        rw [PMF.toOuterMeasure_apply, tsum_fintype]
        simp only [Set.mem_univ, Set.indicator_of_mem,
          ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top μ _),
          Cslib.Probability.PMF.sum_toReal]
      have hm := Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hcov
      have hu := ENNReal.toReal_le_add
        (MeasureTheory.measure_union_le goodLarge (flip ⁻¹' goodLarge))
        (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      linarith
    linarith
  -- Event 2: bad event for `s ∈ [n, 2^n]` (for `s > 2^n`, `k ≥ 2^n ≥ |T_Adv|` automatically!).
  let kFn (s : ℕ) : ℕ := 40 * s * (Nat.clog 2 (s + 2) + 1)
  let badS (s : ℕ) : Set (BitString n → Bool) :=
    {ω | ∃ adv : CircuitAdversary n, adv.size ≤ s ∧
      kFn s < (adversaryPosSet adv (defaultZeroLearner n (kFn s))).card ∧
      adversaryPosSet adv (defaultZeroLearner n (kFn s)) ⊆ setOfIndicator ω}
  let badAll : Set (BitString n → Bool) := ⋃ s ∈ Finset.Icc n (2 ^ n), badS s
  have hbad_s : ∀ s ∈ Finset.Icc n (2 ^ n),
      (μ.toOuterMeasure (badS s)).toReal ≤ (1 / 4 : ℝ) / ((s + 1 : ℝ) ^ 2) := by
    intro s hs
    have hns : n ≤ s := (Finset.mem_Icc.mp hs).1
    have hs1 : 1 ≤ s := hn.trans hns
    obtain ⟨F, hFcard, hFcov⟩ := card_circuitAdversary_le n s
    let Fbig := F.filter fun adv =>
      kFn s < (adversaryPosSet adv (defaultZeroLearner n (kFn s))).card
    have hsub : badS s ⊆ ⋃ adv ∈ Fbig,
        {ω | adversaryPosSet adv (defaultZeroLearner n (kFn s)) ⊆ setOfIndicator ω} := by
      intro ω ⟨adv, hadv_sz, hadv_big, hadv_sub⟩
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hFcov adv hadv_sz, hadv_big⟩) hadv_sub
    refine ((Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hsub).trans
      (outerMeasure_biUnion_finset_le_os μ Fbig _)).trans ?_
    -- Each `adv ∈ Fbig` has `|T_Adv| ≥ kFn s`, so prob `≤ (1/2)^(min (kFn s) (2^n))`.
    -- Wait: if `kFn s > 2^n`, then `|T_Adv| ≤ 2^n < kFn s` so `Fbig = ∅`!
    by_cases hk_gt : 2 ^ n < kFn s
    · have hemp : Fbig = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro adv hadv
        have hlt := (Finset.mem_filter.mp hadv).2
        have hle : (adversaryPosSet adv (defaultZeroLearner n (kFn s))).card ≤ 2 ^ n := by
          have := Finset.card_le_univ (adversaryPosSet adv (defaultZeroLearner n (kFn s)))
          simpa [BitString] using this
        omega
      rw [hemp, Finset.sum_empty]
      positivity
    · push Not at hk_gt
      have heach : ∀ adv ∈ Fbig,
          (μ.toOuterMeasure
            {ω | adversaryPosSet adv (defaultZeroLearner n (kFn s)) ⊆ setOfIndicator ω}).toReal ≤
            (1 / 2 : ℝ) ^ (kFn s) := by
        intro adv hadv
        have hgt := (Finset.mem_filter.mp hadv).2
        refine (prob_subset_dwise_half hind hbias _).trans ?_
        have hmin : kFn s ≤ min (adversaryPosSet adv (defaultZeroLearner n (kFn s))).card (2 ^ n) :=
          le_min (by omega) hk_gt
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hmin
      refine (Finset.sum_le_sum heach).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_le : Fbig.card ≤
        (s + 1) ^ 2 * (5 * (2 * s + 1) ^ 2) ^ s * (2 * s + 1) ^ (s + 1 + n) :=
        (Finset.card_filter_le _ _).trans hFcard
      -- Bound `Fbig.card * (s + 1)^2 * 4 ≤ 2^(kFn s)`!
      let L := Nat.clog 2 (s + 2) + 1
      have h2L : s + 2 ≤ 2 ^ (L - 1) := Nat.le_pow_clog (by norm_num) (s + 2)
      have hL_ge2 : 2 ≤ L := by
        have : 1 ≤ Nat.clog 2 (s + 2) := by
          have h1 : 2 ^ 0 < s + 2 := by omega
          exact Nat.lt_clog_iff_pow_lt (by norm_num) |>.mpr h1
        omega
      have h2s1_le : 2 * s + 1 ≤ 2 ^ L := by
        have : 2 * s + 1 ≤ 2 * (s + 2) := by omega
        calc 2 * s + 1 ≤ 2 * (s + 2) := this
          _ ≤ 2 * 2 ^ (L - 1) := Nat.mul_le_mul_left 2 h2L
          _ = 2 ^ L := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have h5_le : 5 ≤ 2 ^ 3 := by decide
      have hFbig_pow : Fbig.card * (s + 1) ^ 2 * 4 ≤ 2 ^ (kFn s) := by
        have h1 : (s + 1) ^ 2 * (s + 1) ^ 2 * 4 ≤ (2 ^ L) ^ 6 := by
          have hs1_le : s + 1 ≤ 2 ^ L := le_trans (by omega) h2s1_le
          have h4_le : 4 ≤ (2 ^ L) ^ 2 := by
            have : 2 ≤ 2 ^ L := Nat.le_self_pow (by omega) 2
            nlinarith
          calc (s + 1) ^ 2 * (s + 1) ^ 2 * 4
              ≤ (2 ^ L) ^ 2 * (2 ^ L) ^ 2 * (2 ^ L) ^ 2 :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hs1_le 2)
                  (Nat.pow_le_pow_left hs1_le 2)) h4_le
            _ = (2 ^ L) ^ 6 := by ring
        have h2 : (5 * (2 * s + 1) ^ 2) ^ s ≤ 2 ^ (3 * s + 2 * s * L) := by
          calc (5 * (2 * s + 1) ^ 2) ^ s
              ≤ (2 ^ 3 * (2 ^ L) ^ 2) ^ s :=
                Nat.pow_le_pow_left (Nat.mul_le_mul h5_le (Nat.pow_le_pow_left h2s1_le 2)) s
            _ = 2 ^ (3 * s + 2 * s * L) := by
                rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
        have h3 : (2 * s + 1) ^ (s + 1 + n) ≤ 2 ^ ((2 * s + 1) * L) := by
          calc (2 * s + 1) ^ (s + 1 + n)
              ≤ (2 ^ L) ^ (s + 1 + n) := Nat.pow_le_pow_left h2s1_le _
            _ ≤ (2 ^ L) ^ (2 * s + 1) := Nat.pow_le_pow_right (by positivity) (by omega)
            _ = 2 ^ ((2 * s + 1) * L) := by rw [← pow_mul]; congr 1; ring
        calc Fbig.card * (s + 1) ^ 2 * 4
            ≤ ((s + 1) ^ 2 * (5 * (2 * s + 1) ^ 2) ^ s * (2 * s + 1) ^ (s + 1 + n)) *
                (s + 1) ^ 2 * 4 := Nat.mul_le_mul_right 4 (Nat.mul_le_mul_right _ hcard_le)
          _ = ((s + 1) ^ 2 * (s + 1) ^ 2 * 4) * (5 * (2 * s + 1) ^ 2) ^ s *
                (2 * s + 1) ^ (s + 1 + n) := by ring
          _ ≤ (2 ^ L) ^ 6 * 2 ^ (3 * s + 2 * s * L) * 2 ^ ((2 * s + 1) * L) :=
              Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
          _ = 2 ^ (6 * L + (3 * s + 2 * s * L) + (2 * s + 1) * L) := by
              rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
          _ ≤ 2 ^ (kFn s) := by
              refine Nat.pow_le_pow_right two_pos ?_
              dsimp only [kFn, L]
              nlinarith
      have hreal : (Fbig.card : ℝ) * ((s : ℝ) + 1) ^ 2 * 4 ≤ (2 : ℝ) ^ (kFn s) := by
        exact_mod_cast hFbig_pow
      rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  -- Sum over `s ∈ [n, 2^n]`: `∑ 1/(s+1)^2 ≤ 1`, so `Pr[badAll] ≤ 1/4 < 1/2`.
  have hbad_lt : (μ.toOuterMeasure badAll).toReal < 1 / 2 := by
    refine ((outerMeasure_biUnion_finset_le_os μ (Finset.Icc n (2 ^ n)) badS).trans
      (Finset.sum_le_sum hbad_s)).trans_lt ?_
    have htele : ∑ s ∈ Finset.Icc n (2 ^ n), (1 / 4 : ℝ) / ((s + 1 : ℝ) ^ 2) ≤ 1 / 4 := by
      have hterm : ∀ s ∈ Finset.Icc n (2 ^ n),
          (1 / 4 : ℝ) / ((s + 1 : ℝ) ^ 2) ≤ (1 / 4 : ℝ) * (1 / (s : ℝ) - 1 / ((s : ℝ) + 1)) := by
        intro s hs
        have hs1 : 1 ≤ s := hn.trans (Finset.mem_Icc.mp hs).1
        have hsp : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
        rw [div_eq_mul_one_div]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hdiff : 1 / (s : ℝ) - 1 / ((s : ℝ) + 1) = 1 / ((s : ℝ) * ((s : ℝ) + 1)) := by
          field_simp [hsp.ne']; ring
        rw [hdiff]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      have hsum_le : ∑ s ∈ Finset.Icc n (2 ^ n), (1 / (s : ℝ) - 1 / ((s : ℝ) + 1)) ≤ 1 := by
        have hrec : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
            ∑ s ∈ Finset.Icc a b, (1 / (s : ℝ) - 1 / ((s : ℝ) + 1)) =
              1 / (a : ℝ) - 1 / ((b : ℝ) + 1) := by
          intro a b ha hab
          induction b, hab using Nat.le_induction with
          | base => simp
          | succ b hab ih =>
            rw [Finset.sum_Icc_succ_top (by omega), ih]
            push_cast
            ring
        have hle2 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
        rw [hrec n (2 ^ n) hn hle2]
        have h1 : 1 / (n : ℝ) ≤ 1 := by
          rw [div_le_one (by exact_mod_cast hn)]; exact_mod_cast hn
        have h2 : (0 : ℝ) ≤ 1 / (((2 ^ n : ℕ) : ℝ) + 1) := by positivity
        linarith
      nlinarith
    linarith
  -- Existence of good `ω ∈ goodLarge \ badAll`.
  have hex : ∃ ω : BitString n → Bool, ω ∈ goodLarge ∧ ω ∉ badAll := by
    by_contra hall
    push Not at hall
    have hsub : goodLarge ⊆ badAll := fun ω hω => hall ω hω
    have hle := Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hsub
    linarith
  obtain ⟨ω, hω_large, hω_good⟩ := hex
  let H := setOfIndicator ω
  let C := restrictClass H (allBooleanFunctions n)
  refine ⟨C, ?_, ?_⟩
  · -- Part 1: `2^n / 2 ≤ |H| ≤ littlestoneDim C ≤ optimalMistakeBound C`.
    have hopt :=
      (natCast_le_littlestoneDim_of_setShatters H (setShatters_restrictClass_all H)).trans
        (littlestoneDim_le_optimalMistakeBound C)
    exact (by exact_mod_cast hω_large : ((2 ^ n / 2 : ℕ) : ℕ∞) ≤ (H.card : ℕ∞)).trans hopt
  · -- Part 2: every valid size-`s` adversary (`s ≥ n`) has `totalMistakes ≤ kFn s`.
    intro s hns k adv hadv_sz hvalid
    change totalMistakes (defaultZeroLearner n (kFn s)) adv ≤ (kFn s : ℕ∞)
    by_cases hs2 : s ≤ 2 ^ n
    · have hnot_bad : ω ∉ badS s := fun h =>
        hω_good (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hns, hs2⟩) h)
      have hcard_le : (adversaryPosSet adv (defaultZeroLearner n (kFn s))).card ≤ kFn s := by
        by_contra hgt
        push Not at hgt
        exact hnot_bad ⟨adv, hadv_sz, hgt, adversaryPosSet_subset_of_validFor hvalid⟩
      exact totalMistakes_defaultZeroLearner_le hvalid hcard_le
    · push Not at hs2
      have hcard_le : (adversaryPosSet adv (defaultZeroLearner n (kFn s))).card ≤ kFn s := by
        have h1 : (adversaryPosSet adv (defaultZeroLearner n (kFn s))).card ≤ 2 ^ n := by
          have := Finset.card_le_univ (adversaryPosSet adv (defaultZeroLearner n (kFn s)))
          simpa [BitString] using this
        have h2 : 2 ^ n ≤ kFn s := by
          dsimp only [kFn]
          have : 1 ≤ Nat.clog 2 (s + 2) + 1 := by omega
          nlinarith
        exact h1.trans h2
      exact totalMistakes_defaultZeroLearner_le hvalid hcard_le

end Papers.arxiv_2512_01276
