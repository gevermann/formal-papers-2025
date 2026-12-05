module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Averkov, Gregory Emdin, Viktoriia
   Krivogornitsyna, Alexander S. Kulikov, Fedor Kurmazov, Alexander Smal, Vsevolod Vaskin,
   "Simplifier: A New Tool for Boolean Circuit Simplification", arXiv:2503.19103,
   https://arxiv.org/abs/2503.19103. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19103.Formats
public import Papers.arxiv_2503_19103.PrincipalThreeLemma

import CslibFrontier.Computability.Circuit.Program
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

/-!
# Counterexamples, Figure Verifications, and Non-Vacuity Witnesses (`arXiv:2503.19103`)

This module provides machine-checked disproofs of the literal unguarded formulations of Theorem 2
(`thm:3-principal`), Lemma 5 (`lm:3-principal-lemma`), and the induced-subcircuit prose remark
(`main.tex:628`) in Averkov et al., *Simplifier: A New Tool for Boolean Circuit Simplification*
(`arXiv:2503.19103`, `main.tex`), together with concrete
verifications of `fig:induced-subcircuits` and `fig:principal` and unconditional non-degenerate
joint-hypothesis witnesses for all main positive theorems.

## Main results

* `not_thm_3_principal_literal` (`main.tex:641-643`): a 7-gate strictly binary BENCH circuit
  (`thm2Counterexample`) with 9 pairwise-distinct non-constant wire truth tables whose output gate
  admits three pairwise-incomparable maximal generators in `S_3(v)`.
* `not_thm_3_principal_induced` (`main.tex:562-571, 641-643`): a 6-gate BENCH circuit
  (`thm2InducedCounterexample`) refuting the two-generator property even when `S_3(v)` is
  restricted to generators whose generated sets literally satisfy `InducesSubcircuit`.
* `not_lm_3_principal_lemma_literal` (`main.tex:709-714`): a 5-gate strictly binary BENCH circuit
  (`lemma5Counterexample`) where `S_3(v)` has exactly two maximal elements `X, Y`, yet the minimal
  `(3, 3)`-annotated gate `w = v` has parent annotation set `{(3, 2), (1, 2)}`.
* `exists_properSubcircuitGenerator_not_inducesSubcircuit` (`main.tex:628`): a 2-gate BENCH
  circuit where `X ∈ S_2(v)` fails `InducesSubcircuit p (generatedSet p X)`.
* `figPrincipal_S2_x8`, `figPrincipal_S3_x9_and_lemma5_sym`, `asymmetricLemma5_witness`,
  `figInduced_G1_and_G2`: exact figure checks and unconditional non-degenerate witnesses covering
  Theorem 1, repaired Theorem 2, Lemmas 3–4, both symmetric and asymmetric cases of repaired
  Lemma 5, and acyclic induced subcircuits.
-/

public section

namespace Papers.arxiv_2503_19103

open Cslib Cslib.Circuits

section FastBoolKernel

variable {σ : Signature} {n g : ℕ}

/-- Fast quotient-free Boolean evaluator for `generatedSet p X`, enabling instant kernel `decide`
on concrete circuits without rebuilding `Finset.univ` at each gate layer. -/
private def evalGen {σ : Signature} {n : ℕ} :
    ∀ {g : ℕ}, Program σ n g → (Wire n g → Bool) → (Wire n g → Bool)
  | 0, .empty, m => m
  | g + 1, .gate p line, m =>
    let prev := evalGen p (m ∘ Wire.castSucc)
    fun
      | .input i => prev (.input i)
      | .gate j =>
        Fin.lastCases
          (m (.gate (Fin.last g)) ||
            (decide (0 < σ.Arity line.op) &&
              (List.finRange (σ.Arity line.op)).all (fun a => prev (line.wires a))))
          (fun k => prev (.gate k)) j

/-- `evalGen` agrees identically with membership in `generatedSet`. -/
private theorem evalGen_eq_mem_generatedSet {σ : Signature} {n : ℕ} :
    ∀ {g : ℕ} (p : Program σ n g) (m : Wire n g → Bool) (X : Finset (Wire n g)),
      (∀ w, m w = true ↔ w ∈ X) →
      ∀ w : Wire n g, evalGen p m w = true ↔ w ∈ generatedSet p X
  | 0, .empty, m, X, hm, w => by
    simpa [evalGen, generatedSet] using hm w
  | g + 1, .gate p line, m, X, hm, w => by
    let X₀ : Finset (Wire n g) := Finset.univ.filter fun u => u.castSucc ∈ X
    have hm₀ : ∀ u : Wire n g, (m ∘ Wire.castSucc) u = true ↔ u ∈ X₀ := by
      intro u
      simp only [Function.comp_apply, X₀, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hm u.castSucc
    have ih := evalGen_eq_mem_generatedSet p (m ∘ Wire.castSucc) X₀ hm₀
    cases w with
    | input i =>
      rw [evalGen]
      dsimp only
      rw [ih (.input i)]
      simp only [mem_generatedSet_input, X₀, Finset.mem_filter, Finset.mem_univ, true_and,
        Wire.castSucc_input]
    | gate j =>
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [evalGen]
        dsimp only
        rw [Fin.lastCases_last, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true, hm (.gate (Fin.last g)), mem_generatedSet_gate_last]
        refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
        exact ⟨fun h a => (ih (line.wires a)).mp (h a (List.mem_finRange a)),
          fun h a _ => (ih (line.wires a)).mpr (h a)⟩
      · rw [evalGen]
        dsimp only
        rw [Fin.lastCases_castSucc, ih (.gate k)]
        exact (mem_generatedSet_gate_castSucc p line X (.gate k)).symm

/-- Quotient-free list of all wires in `Wire n g`. -/
private def allWiresList (n g : ℕ) : List (Wire n g) :=
  (List.finRange n).map Wire.input ++ (List.finRange g).map Wire.gate

private theorem mem_allWiresList (w : Wire n g) : w ∈ allWiresList n g := by
  cases w with
  | input i =>
    exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  | gate j =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)

private theorem nodup_allWiresList (n g : ℕ) : (allWiresList n g).Nodup := by
  rw [allWiresList, List.nodup_append]
  refine ⟨(List.nodup_finRange n).map (fun _ _ h => Wire.input.inj h),
    (List.nodup_finRange g).map (fun _ _ h => Wire.gate.inj h), ?_⟩
  intro a ha b hb h
  rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
  rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
  exact nomatch h

/-- Quotient-free Boolean indicator for a `List (Wire n g)`. -/
private def listMask (L : List (Wire n g)) (w : Wire n g) : Bool :=
  L.any (fun x => decide (x = w))

private theorem listMask_eq_true_iff (L : List (Wire n g)) (w : Wire n g) :
    listMask L w = true ↔ w ∈ L := by
  rw [listMask, List.any_eq_true]
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hw => ⟨w, hw, rfl⟩⟩

/-- Quotient-free check that a list `L` equals `generatedSet p X` (via `evalGen`). -/
private theorem generatedSet_eq_toFinset_of_evalGen {p : Program σ n g}
    {X : Finset (Wire n g)} {L : List (Wire n g)}
    (h : (allWiresList n g).all
      (fun w => evalGen p (fun u => decide (u ∈ X)) w == listMask L w) = true) :
    generatedSet p X = L.toFinset := by
  ext w
  rw [← evalGen_eq_mem_generatedSet p (fun u => decide (u ∈ X)) X (fun u => by simp),
    List.mem_toFinset, ← listMask_eq_true_iff]
  have hw := List.all_eq_true.mp h w (mem_allWiresList w)
  rw [beq_iff_eq] at hw
  rw [hw]

/-- Quotient-free `IsMinimalGeneratorFor` check for a concrete list `X`. -/
private theorem isMinimalGeneratorFor_of_evalGen {p : Program σ n g} {v : Wire n g}
    {L : List (Wire n g)}
    (hmem : evalGen p (listMask L) v = true)
    (herase : L.all (fun x =>
      !evalGen p (fun u => listMask L u && decide (u ≠ x)) v) = true) :
    IsMinimalGeneratorFor p v L.toFinset := by
  rw [isMinimalGeneratorFor_iff_erase]
  have hmL : ∀ w, listMask L w = true ↔ w ∈ L.toFinset := by
    intro w
    rw [listMask_eq_true_iff, List.mem_toFinset]
  refine ⟨(evalGen_eq_mem_generatedSet p (listMask L) L.toFinset hmL v).mp hmem, fun x hx => ?_⟩
  have hxL : x ∈ L := List.mem_toFinset.mp hx
  have hf := List.all_eq_true.mp herase x hxL
  simp only [Bool.not_eq_true'] at hf
  have hmer : ∀ w, (listMask L w && decide (w ≠ x)) = true ↔ w ∈ L.toFinset.erase x := by
    intro w
    rw [Bool.and_eq_true, hmL, decide_eq_true_eq, Finset.mem_erase, and_comm]
  rw [← evalGen_eq_mem_generatedSet p _ (L.toFinset.erase x) hmer v, hf]
  decide

/-- Quotient-free Boolean check for `p.dag.Adj u v`. -/
private def dagAdjBool (p : Program σ n g) (u : Wire n g) : Wire n g → Bool
  | .input _ => false
  | .gate j =>
    (List.finRange (σ.Arity (p.lines j).op)).any fun a => decide ((p.lines j).wires a = u)

private theorem dagAdjBool_eq_true_iff (p : Program σ n g) (u v : Wire n g) :
    dagAdjBool p u v = true ↔ p.dag.Adj u v := by
  cases v with
  | input i =>
    simp [dagAdjBool, p.not_dag_adj_input u i]
  | gate j =>
    rw [dagAdjBool, List.any_eq_true, Program.dag_adj_gate]
    simp [List.mem_finRange]

/-- Quotient-free frontier predicate for a Boolean mask `m`. -/
private def frontierMask (p : Program σ n g) (m : Wire n g → Bool) (w : Wire n g) : Bool :=
  m w &&
    match w with
    | .input _ => true
    | .gate j => (List.finRange (σ.Arity (p.lines j).op)).any fun a => !m ((p.lines j).wires a)

private theorem frontierMask_eq_true_iff (p : Program σ n g) (m : Wire n g → Bool)
    (S : Finset (Wire n g)) (hm : ∀ w, m w = true ↔ w ∈ S) (w : Wire n g) :
    frontierMask p m w = true ↔ w ∈ frontier p S := by
  cases w with
  | input i =>
    simp [frontierMask, mem_frontier_input, hm]
  | gate j =>
    rw [frontierMask, Bool.and_eq_true, hm, mem_frontier_gate]
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.not_eq_true']
    constructor
    · rintro ⟨hj, a, ha⟩
      refine ⟨hj, (p.lines j).wires a, Program.dag_adj_gate.mpr ⟨a, rfl⟩, fun hmem => ?_⟩
      have ht := (hm _).mpr hmem
      rw [ha] at ht
      exact Bool.noConfusion ht
    · rintro ⟨hj, u, hadj, hu⟩
      obtain ⟨a, ha⟩ := Program.dag_adj_gate.mp hadj
      refine ⟨hj, a, ?_⟩
      cases hval : m ((p.lines j).wires a)
      · rfl
      · exact absurd ((hm _).mp hval) (ha ▸ hu)

/-- Quotient-free `InducesSubcircuit` check on a Boolean mask `m`. -/
private def inducesBool (p : Program σ n g) (m : Wire n g → Bool) : Bool :=
  (List.finRange g).all fun j =>
    !m (.gate j) ||
      (List.finRange (σ.Arity (p.lines j).op)).all (fun a => m ((p.lines j).wires a)) ||
      (List.finRange (σ.Arity (p.lines j).op)).all (fun a => !m ((p.lines j).wires a))

private theorem inducesBool_eq_true_iff (p : Program σ n g) (m : Wire n g → Bool)
    (S : Finset (Wire n g)) (hm : ∀ w, m w = true ↔ w ∈ S) :
    inducesBool p m = true ↔ InducesSubcircuit p S := by
  rw [inducesSubcircuit_iff, inducesBool, List.all_eq_true]
  constructor
  · intro h j hj
    have hj' := h j (List.mem_finRange j)
    have hmj : m (.gate j) = true := (hm _).mpr hj
    simp only [hmj, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.all_eq_true,
      List.mem_finRange, true_implies, Bool.not_eq_true'] at hj'
    rcases hj' with hall | hnone
    · left
      intro u hadj
      obtain ⟨a, ha⟩ := Program.dag_adj_gate.mp hadj
      exact (hm u).mp (ha ▸ hall a)
    · right
      intro u hadj hu
      obtain ⟨a, ha⟩ := Program.dag_adj_gate.mp hadj
      have ht := (hm u).mpr hu
      rw [← ha, hnone a] at ht
      exact Bool.noConfusion ht
  · intro h j _
    by_cases hj : Wire.gate j ∈ S
    · have hmj : m (.gate j) = true := (hm _).mpr hj
      simp only [hmj, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.all_eq_true,
        List.mem_finRange, true_implies, Bool.not_eq_true']
      rcases h j hj with hall | hnone
      · left
        intro a
        exact (hm _).mpr (hall _ (Program.dag_adj_gate.mpr ⟨a, rfl⟩))
      · right
        intro a
        cases hval : m ((p.lines j).wires a)
        · rfl
        · exact absurd ((hm _).mp hval) (hnone _ (Program.dag_adj_gate.mpr ⟨a, rfl⟩))
    · have hmj : m (.gate j) = false := by
        cases hval : m (.gate j)
        · rfl
        · exact absurd ((hm _).mp hval) hj
      simp [hmj]

/-- O(g) quotient-free `IsGenClosed` check on a Boolean mask `m` (avoids calling `evalGen`). -/
private def isClosedBool (p : Program σ n g) (m : Wire n g → Bool) : Bool :=
  (List.finRange g).all fun j =>
    !(decide (0 < σ.Arity (p.lines j).op) &&
      (List.finRange (σ.Arity (p.lines j).op)).all fun a => m ((p.lines j).wires a)) ||
    m (.gate j)

private theorem isClosedBool_of_isGenClosed (p : Program σ n g) (m : Wire n g → Bool)
    (S : Finset (Wire n g)) (hm : ∀ w, m w = true ↔ w ∈ S) (hcl : IsGenClosed p S) :
    isClosedBool p m = true := by
  rw [isClosedBool, List.all_eq_true]
  intro j _
  rw [Bool.or_eq_true]
  by_cases hcond : (decide (0 < σ.Arity (p.lines j).op) &&
      (List.finRange (σ.Arity (p.lines j).op)).all fun a => m ((p.lines j).wires a)) = true
  · right
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
    have hj : Wire.gate j ∈ generatedSet p S :=
      (mem_generatedSet_gate p S j).mpr
        (Or.inr ⟨hcond.1, fun a => subset_generatedSet p S
          ((hm _).mp (hcond.2 a (List.mem_finRange a)))⟩)
    rw [hcl] at hj
    exact (hm _).mpr hj
  · left
    cases hval : (decide (0 < σ.Arity (p.lines j).op) &&
        (List.finRange (σ.Arity (p.lines j).op)).all fun a => m ((p.lines j).wires a))
    · rfl
    · exact absurd hval hcond

/-- Unified quotient-free complement check for maximality in `S_k(v)`, induced `S_k(v)`, or
`S_{\le k}(v)`: checks that no nonempty subset `T` of complement list `R` extends `baseMask` to a
`g`-closed set (optionally inducing a subcircuit) whose frontier is a valid minimal generator for
`v` of size `= k` (or `≤ k`). -/
private def checkComplementMaxGen {σ : Signature} {n g : ℕ} (p : Program σ n g)
    (k : ℕ) (v : Wire n g) (requireInduced allowLe : Bool)
    (baseMask : Wire n g → Bool) (R : List (Wire n g)) : Bool :=
  R.sublists.all fun T =>
    T.isEmpty ||
      let m := fun w => baseMask w || listMask T w
      if !isClosedBool p m || (requireInduced && !inducesBool p m) then true
      else
        let F := (allWiresList n g).filter (frontierMask p m)
        let cardOk := if allowLe then decide (F.length ≤ k) else decide (F.length = k)
        if !cardOk then true
        else
          !evalGen p (listMask F) v ||
            F.any (fun x => evalGen p (fun u => listMask F u && decide (u ≠ x)) v)

/-- Soundness of `checkComplementMaxGen`. -/
private theorem generatedSet_eq_of_checkComplementMaxGen {p : Program σ n g}
    (hp : HasPositiveArity p) {k : ℕ} {v : Wire n g} {requireInduced allowLe : Bool}
    {X Z : Finset (Wire n g)} {base R : List (Wire n g)}
    (hbase : ∀ w, listMask base w = true ↔ w ∈ generatedSet p X)
    (hR : ∀ w, w ∉ generatedSet p X → w ∈ R)
    (hcheck : checkComplementMaxGen p k v requireInduced allowLe (listMask base) R = true)
    (hZmin : IsMinimalGeneratorFor p v Z)
    (hZcard : if allowLe then Z.card ≤ k else Z.card = k)
    (hZind : requireInduced = true → InducesSubcircuit p (generatedSet p Z))
    (hXZ : generatedSet p X ⊆ generatedSet p Z) :
    generatedSet p Z = generatedSet p X := by
  let T : List (Wire n g) := R.filter fun w => decide (w ∈ generatedSet p Z)
  have hT_sub : List.Sublist T R := List.filter_sublist
  by_cases hTempty : T.isEmpty = true
  · refine Finset.Subset.antisymm ?_ hXZ
    intro w hwZ
    by_contra hwX
    have hwT : w ∈ T := List.mem_filter.mpr ⟨hR w hwX, decide_eq_true hwZ⟩
    cases hTeq : T with
    | nil => rw [hTeq] at hwT; exact List.not_mem_nil hwT
    | cons _ _ => rw [hTeq] at hTempty; simp at hTempty
  · exfalso
    have hall := List.all_eq_true.mp hcheck T (List.mem_sublists.mpr hT_sub)
    simp only [hTempty, Bool.false_or] at hall
    let m : Wire n g → Bool := fun w => listMask base w || listMask T w
    have hm : ∀ w, m w = true ↔ w ∈ generatedSet p Z := by
      intro w
      simp only [m, Bool.or_eq_true, hbase, listMask_eq_true_iff, T, List.mem_filter,
        decide_eq_true_eq]
      constructor
      · rintro (hX | ⟨_, hZw⟩)
        · exact hXZ hX
        · exact hZw
      · intro hZw
        by_cases hX : w ∈ generatedSet p X
        · exact Or.inl hX
        · exact Or.inr ⟨hR w hX, hZw⟩
    have hisClosed : isClosedBool p m = true :=
      isClosedBool_of_isGenClosed p m (generatedSet p Z) hm (isGenClosed_generatedSet p Z)
    have hcond1 : (!isClosedBool p m || (requireInduced && !inducesBool p m)) = false := by
      rw [hisClosed]
      cases hreq : requireInduced
      · rfl
      · have hind : inducesBool p m = true :=
          (inducesBool_eq_true_iff p m (generatedSet p Z) hm).mpr (hZind hreq)
        simp [hind]
    let F := (allWiresList n g).filter (frontierMask p m)
    change (if (!isClosedBool p m || (requireInduced && !inducesBool p m)) = true then true
      else if (!(if allowLe then decide (F.length ≤ k) else decide (F.length = k))) = true then true
      else !evalGen p (listMask F) v ||
        F.any (fun x => evalGen p (fun u => listMask F u && decide (u ≠ x)) v)) = true at hall
    rw [hcond1] at hall
    simp only [Bool.false_eq_true, ↓reduceIte] at hall
    have hF_mem : ∀ w, w ∈ F ↔ w ∈ Z := by
      intro w
      rw [List.mem_filter]
      simp only [mem_allWiresList, true_and, frontierMask_eq_true_iff p m (generatedSet p Z) hm w,
        frontier_generatedSet_of_minimal hp hZmin]
    have hF_len : F.length = Z.card := by
      have hto : F.toFinset = Z := by ext w; rw [List.mem_toFinset, hF_mem]
      rw [← List.toFinset_card_of_nodup ((nodup_allWiresList n g).filter _), hto]
    have hcardOk : (if allowLe then decide (F.length ≤ k) else decide (F.length = k)) = true := by
      rw [hF_len]
      cases allowLe <;> simp_all
    rw [hcardOk] at hall
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hall
    have hlistF : ∀ w, listMask F w = true ↔ w ∈ Z := fun w => by
      rw [listMask_eq_true_iff, hF_mem]
    rcases Bool.or_eq_true_iff.mp hall with hnotv | hex
    · simp only [Bool.not_eq_true'] at hnotv
      have hv := (evalGen_eq_mem_generatedSet p (listMask F) Z hlistF v).mpr hZmin.mem
      rw [hnotv] at hv
      exact Bool.noConfusion hv
    · obtain ⟨x, hxF, hxer⟩ := List.any_eq_true.mp hex
      have hxZ : x ∈ Z := (hF_mem x).mp hxF
      have hmer : ∀ w, (listMask F w && decide (w ≠ x)) = true ↔ w ∈ Z.erase x := by
        intro w
        rw [Bool.and_eq_true, hlistF, decide_eq_true_eq, Finset.mem_erase, and_comm]
      have hven := (evalGen_eq_mem_generatedSet p _ (Z.erase x) hmer v).mp hxer
      exact hZmin.minimal (Z.erase x) (Finset.erase_ssubset hxZ) hven

/-- Quotient-free `depDegree` evaluator for a 3-element wire list `[a, b, c]`. -/
private theorem depDegree_eq_of_evalGen_triple {p : Program σ n g} {v a b c : Wire n g}
    {d : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hd : (if evalGen p (listMask [a]) v || evalGen p (listMask [b]) v ||
              evalGen p (listMask [c]) v then 1
           else if evalGen p (listMask [a, b]) v || evalGen p (listMask [a, c]) v ||
              evalGen p (listMask [b, c]) v then 2
           else if evalGen p (listMask [a, b, c]) v then 3
           else 0) = d) :
    depDegree p v ({a, b, c} : Finset (Wire n g)) = d := by
  have hmem1 : ∀ x : Wire n g, evalGen p (listMask [x]) v = true ↔ v ∈ generatedSet p {x} :=
    fun x => evalGen_eq_mem_generatedSet p (listMask [x]) {x} (fun w => by
      rw [listMask_eq_true_iff]; simp) v
  have hmem2 : ∀ x y : Wire n g,
      evalGen p (listMask [x, y]) v = true ↔ v ∈ generatedSet p {x, y} :=
    fun x y => evalGen_eq_mem_generatedSet p (listMask [x, y]) {x, y} (fun w => by
      rw [listMask_eq_true_iff]; simp) v
  have hmem3 : evalGen p (listMask [a, b, c]) v = true ↔ v ∈ generatedSet p {a, b, c} :=
    evalGen_eq_mem_generatedSet p (listMask [a, b, c]) {a, b, c} (fun w => by
      rw [listMask_eq_true_iff]; simp) v
  have hcard3 : ({a, b, c} : Finset (Wire n g)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  split_ifs at hd with h1 h2 h3
  · subst hd
    have hv3 : v ∈ generatedSet p {a, b, c} := by
      rcases Bool.or_eq_true_iff.mp h1 with h1ab | hc1
      · rcases Bool.or_eq_true_iff.mp h1ab with ha1 | hb1
        · exact generatedSet_mono p (by simp) ((hmem1 a).mp ha1)
        · exact generatedSet_mono p (by simp) ((hmem1 b).mp hb1)
      · exact generatedSet_mono p (by simp) ((hmem1 c).mp hc1)
    rw [depDegree_eq_one_iff hv3]
    rcases Bool.or_eq_true_iff.mp h1 with h1ab | hc1
    · rcases Bool.or_eq_true_iff.mp h1ab with ha1 | hb1
      · exact ⟨a, by simp, (hmem1 a).mp ha1⟩
      · exact ⟨b, by simp, (hmem1 b).mp hb1⟩
    · exact ⟨c, by simp, (hmem1 c).mp hc1⟩
  · subst hd
    have hv3 : v ∈ generatedSet p {a, b, c} := by
      rcases Bool.or_eq_true_iff.mp h2 with h2ab | hbc2
      · rcases Bool.or_eq_true_iff.mp h2ab with hab2 | hac2
        · exact generatedSet_mono p (by intro w hw; simp at hw ⊢; tauto) ((hmem2 a b).mp hab2)
        · exact generatedSet_mono p (by intro w hw; simp at hw ⊢; tauto) ((hmem2 a c).mp hac2)
      · exact generatedSet_mono p (by intro w hw; simp at hw ⊢; tauto) ((hmem2 b c).mp hbc2)
    have hle2 : depDegree p v {a, b, c} ≤ 2 := by
      rcases Bool.or_eq_true_iff.mp h2 with h2ab | hbc2
      · rcases Bool.or_eq_true_iff.mp h2ab with hab2 | hac2
        · exact (depDegree_le_of_subset (by intro w hw; simp at hw ⊢; tauto)
            ((hmem2 a b).mp hab2)).trans (by rw [Finset.card_pair hab])
        · exact (depDegree_le_of_subset (by intro w hw; simp at hw ⊢; tauto)
            ((hmem2 a c).mp hac2)).trans (by rw [Finset.card_pair hac])
      · exact (depDegree_le_of_subset (by intro w hw; simp at hw ⊢; tauto)
          ((hmem2 b c).mp hbc2)).trans (by rw [Finset.card_pair hbc])
    have hge1 := one_le_depDegree hv3
    have hne1 : depDegree p v {a, b, c} ≠ 1 := by
      intro h1eq
      rw [depDegree_eq_one_iff hv3] at h1eq
      obtain ⟨x, hx, hvx⟩ := h1eq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · have ht := (hmem1 x).mpr hvx; simp [ht] at h1
      · have ht := (hmem1 x).mpr hvx; simp [ht] at h1
      · have ht := (hmem1 x).mpr hvx; simp [ht] at h1
    omega
  · subst hd
    have hv3 : v ∈ generatedSet p {a, b, c} := hmem3.mp h3
    rw [← hcard3, depDegree_eq_card_iff hv3, isMinimalGeneratorFor_iff_erase]
    refine ⟨hv3, fun x hx hvx => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · have her : ({x, b, c} : Finset (Wire n g)).erase x = {b, c} := by
        ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | h | h⟩
          · exact absurd rfl hne
          · exact Or.inl h
          · exact Or.inr h
        · rintro (rfl | rfl)
          · exact ⟨hab.symm, Or.inr (Or.inl rfl)⟩
          · exact ⟨hac.symm, Or.inr (Or.inr rfl)⟩
      rw [her] at hvx
      have ht := (hmem2 b c).mpr hvx; simp [ht] at h2
    · have her : ({a, x, c} : Finset (Wire n g)).erase x = {a, c} := by
        ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, h | rfl | h⟩
          · exact Or.inl h
          · exact absurd rfl hne
          · exact Or.inr h
        · rintro (rfl | rfl)
          · exact ⟨hab, Or.inl rfl⟩
          · exact ⟨hbc.symm, Or.inr (Or.inr rfl)⟩
      rw [her] at hvx
      have ht := (hmem2 a c).mpr hvx; simp [ht] at h2
    · have her : ({a, b, x} : Finset (Wire n g)).erase x = {a, b} := by
        ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, h | h | rfl⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd rfl hne
        · rintro (rfl | rfl)
          · exact ⟨hac, Or.inl rfl⟩
          · exact ⟨hbc, Or.inr (Or.inl rfl)⟩
      rw [her] at hvx
      have ht := (hmem2 a b).mpr hvx; simp [ht] at h2
  · subst hd
    have hnot : v ∉ generatedSet p {a, b, c} := fun hv => h3 (hmem3.mpr hv)
    exact depDegree_eq_zero_of_not_mem hnot

/-- Pigeonhole refutation: if a family `P` contains three elements maximal under `g`-inclusion
with pairwise-distinct generated sets, then no two elements of `P` can cover `P`. -/
private theorem not_covered_by_two_of_three_maximal {p : Program σ n g}
    {P : Finset (Wire n g) → Prop} {X₁ X₂ X₃ : Finset (Wire n g)}
    (h1 : P X₁) (h2 : P X₂) (h3 : P X₃)
    (hmax1 : ∀ Z, P Z → generatedSet p X₁ ⊆ generatedSet p Z → generatedSet p Z = generatedSet p X₁)
    (hmax2 : ∀ Z, P Z → generatedSet p X₂ ⊆ generatedSet p Z → generatedSet p Z = generatedSet p X₂)
    (hmax3 : ∀ Z, P Z → generatedSet p X₃ ⊆ generatedSet p Z → generatedSet p Z = generatedSet p X₃)
    (hne12 : generatedSet p X₁ ≠ generatedSet p X₂)
    (hne13 : generatedSet p X₁ ≠ generatedSet p X₃)
    (hne23 : generatedSet p X₂ ≠ generatedSet p X₃) :
    ¬ ∃ X, P X ∧ ∃ Y, P Y ∧ ∀ Z, P Z →
      generatedSet p Z ⊆ generatedSet p X ∨ generatedSet p Z ⊆ generatedSet p Y := by
  rintro ⟨X, hX, Y, hY, hcov⟩
  rcases hcov X₁ h1 with h1X | h1Y <;>
    rcases hcov X₂ h2 with h2X | h2Y <;>
    rcases hcov X₃ h3 with h3X | h3Y
  · exact hne12 ((hmax1 X hX h1X).symm.trans (hmax2 X hX h2X))
  · exact hne12 ((hmax1 X hX h1X).symm.trans (hmax2 X hX h2X))
  · exact hne13 ((hmax1 X hX h1X).symm.trans (hmax3 X hX h3X))
  · exact hne23 ((hmax2 Y hY h2Y).symm.trans (hmax3 Y hY h3Y))
  · exact hne23 ((hmax2 X hX h2X).symm.trans (hmax3 X hX h3X))
  · exact hne13 ((hmax1 Y hY h1Y).symm.trans (hmax3 Y hY h3Y))
  · exact hne12 ((hmax1 Y hY h1Y).symm.trans (hmax2 Y hY h2Y))
  · exact hne12 ((hmax1 Y hY h1Y).symm.trans (hmax2 Y hY h2Y))

end FastBoolKernel

section CounterexampleThm2Literal

/-- 7-gate strictly binary BENCH program refuting the literal formulation of Theorem 2
(`thm:3-principal`, `main.tex:641-643`):
`g0 = AND(x0, x1)`, `g1 = NOR(x1, g0)`, `g2 = AND(g1, x0)`, `g3 = NOR(x0, g2)`,
`g4 = OR(g3, g2)`, `g5 = XOR(g1, g4)`, `g6 = NAND(g5, g4)`. -/
@[expose] def thm2CounterexampleProg : Program benchSignature 2 7 :=
  let p0 : Program benchSignature 2 0 := .empty
  let p1 := p0.gate ⟨.and, fun a => if a = 0 then .input 0 else .input 1⟩
  let p2 := p1.gate ⟨.nor, fun a => if a = 0 then .input 1 else .gate 0⟩
  let p3 := p2.gate ⟨.and, fun a => if a = 0 then .gate 1 else .input 0⟩
  let p4 := p3.gate ⟨.nor, fun a => if a = 0 then .input 0 else .gate 2⟩
  let p5 := p4.gate ⟨.or, fun a => if a = 0 then .gate 3 else .gate 2⟩
  let p6 := p5.gate ⟨.xor, fun a => if a = 0 then .gate 1 else .gate 4⟩
  p6.gate ⟨.nand, fun a => if a = 0 then .gate 5 else .gate 4⟩

/-- 7-gate strictly binary BENCH circuit wrapping `thm2CounterexampleProg`. -/
abbrev thm2Counterexample : BenchCircuit 2 1 :=
  ⟨thm2CounterexampleProg, fun _ => .gate 6⟩

/-- Every gate in `thm2CounterexampleProg` is strictly binary with two distinct parents, and no two
gates share the same unordered parent pair (ruling out unary, constant, self-loop, or duplicate
gate objections). -/
theorem thm2Counterexample_strictlyBinary :
    (∀ j : Fin 7,
      (Finset.univ.filter fun u : Wire 2 7 =>
        thm2CounterexampleProg.dag.Adj u (.gate j)).card = 2) ∧
    (∀ j₁ j₂ : Fin 7, j₁ ≠ j₂ →
      (Finset.univ.filter fun u : Wire 2 7 =>
        thm2CounterexampleProg.dag.Adj u (.gate j₁)) ≠
      (Finset.univ.filter fun u : Wire 2 7 =>
        thm2CounterexampleProg.dag.Adj u (.gate j₂))) := by
  have hcheck :
      ((List.finRange 7).all fun j =>
        ((allWiresList 2 7).filter (fun u => dagAdjBool thm2CounterexampleProg u (.gate j))).length
          == 2) = true ∧
      ((List.finRange 7).all fun j₁ =>
        (List.finRange 7).all fun j₂ =>
          decide (j₁ = j₂) ||
            (allWiresList 2 7).any fun u =>
              dagAdjBool thm2CounterexampleProg u (.gate j₁) !=
                dagAdjBool thm2CounterexampleProg u (.gate j₂)) = true := by
    decide
  constructor
  · intro j
    have hlen := beq_iff_eq.mp (List.all_eq_true.mp hcheck.1 j (List.mem_finRange j))
    have hset : (Finset.univ.filter fun u : Wire 2 7 =>
          thm2CounterexampleProg.dag.Adj u (.gate j)) =
        ((allWiresList 2 7).filter (fun u =>
          dagAdjBool thm2CounterexampleProg u (.gate j))).toFinset := by
      ext u
      rw [Finset.mem_filter, List.mem_toFinset, List.mem_filter]
      simp [mem_allWiresList, dagAdjBool_eq_true_iff]
    rw [hset, List.toFinset_card_of_nodup ((nodup_allWiresList 2 7).filter _), hlen]
  · intro j₁ j₂ hne heq
    have h1 := List.all_eq_true.mp
      (List.all_eq_true.mp hcheck.2 j₁ (List.mem_finRange j₁)) j₂ (List.mem_finRange j₂)
    have hne_b : decide (j₁ = j₂) = false := decide_eq_false hne
    simp only [hne_b, Bool.false_or, List.any_eq_true] at h1
    obtain ⟨u, _, hdiff⟩ := h1
    have hmem : u ∈ (Finset.univ.filter fun w : Wire 2 7 =>
          thm2CounterexampleProg.dag.Adj w (.gate j₁)) ↔
        u ∈ (Finset.univ.filter fun w : Wire 2 7 =>
          thm2CounterexampleProg.dag.Adj w (.gate j₂)) := by
      rw [heq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← dagAdjBool_eq_true_iff] at hmem
    cases hb1 : dagAdjBool thm2CounterexampleProg u (.gate j₁) <;>
      cases hb2 : dagAdjBool thm2CounterexampleProg u (.gate j₂) <;> simp_all

/-- Helper to enumerate `BitString 2`. -/
private def mkBits2 (b₀ b₁ : Bool) : BitString 2
  | ⟨0, _⟩ => b₀
  | ⟨1, _⟩ => b₁

/-- All 9 wires of `thm2CounterexampleProg` compute pairwise-distinct, non-constant Boolean
functions on `BitString 2` (ruling out semantically redundant or constant wires). -/
theorem thm2Counterexample_distinctNonConstFuns :
    (∀ w₁ w₂ : Wire 2 7, w₁ ≠ w₂ →
      ∃ x : BitString 2,
        thm2CounterexampleProg.trace benchInterpretation x w₁ ≠
          thm2CounterexampleProg.trace benchInterpretation x w₂) ∧
    (∀ w : Wire 2 7,
      (∃ x : BitString 2, thm2CounterexampleProg.trace benchInterpretation x w = false) ∧
      (∃ x : BitString 2, thm2CounterexampleProg.trace benchInterpretation x w = true)) := by
  have htable :
      (∀ w₁ w₂ : Wire 2 7, w₁ ≠ w₂ →
        ∃ b₀ b₁ : Bool,
          thm2CounterexampleProg.trace benchInterpretation (mkBits2 b₀ b₁) w₁ ≠
            thm2CounterexampleProg.trace benchInterpretation (mkBits2 b₀ b₁) w₂) ∧
      (∀ w : Wire 2 7,
        (∃ b₀ b₁ : Bool,
          thm2CounterexampleProg.trace benchInterpretation (mkBits2 b₀ b₁) w = false) ∧
        (∃ b₀ b₁ : Bool,
          thm2CounterexampleProg.trace benchInterpretation (mkBits2 b₀ b₁) w = true)) := by
    decide
  refine ⟨fun w₁ w₂ hne => ?_, fun w => ?_⟩
  · obtain ⟨b₀, b₁, h⟩ := htable.1 w₁ w₂ hne
    exact ⟨mkBits2 b₀ b₁, h⟩
  · obtain ⟨⟨b₀, b₁, hf⟩, ⟨c₀, c₁, ht⟩⟩ := htable.2 w
    exact ⟨⟨mkBits2 b₀ b₁, hf⟩, ⟨mkBits2 c₀ c₁, ht⟩⟩

/-- **Disproof of literal Theorem 2 (`thm:3-principal`, `main.tex:641-643`)**: At the output gate
`v = .gate 6` of `thm2Counterexample`, `S_3(v)` is nonempty, yet no two generators `X, Y ∈ S_3(v)`
cover all of `S_3(v)` under `g`-inclusion (the three generators `{x0, g2, g5}`, `{x1, g0, g4}`,
`{g1, g2, g3}` are pairwise-incomparable maximal elements of `S_3(v)`). -/
theorem not_thm_3_principal_literal :
    let p := thm2CounterexampleProg
    let v : Wire 2 7 := .gate 6
    (generatorsOfSize p 3 v).Nonempty ∧
      ¬ ∃ X ∈ generatorsOfSize p 3 v, ∃ Y ∈ generatorsOfSize p 3 v,
        ∀ Z ∈ generatorsOfSize p 3 v,
          generatedSet p Z ⊆ generatedSet p X ∨ generatedSet p Z ⊆ generatedSet p Y := by
  intro p v
  have hp : HasPositiveArity p := bench_hasPositiveArity p
  let L₁ : List (Wire 2 7) := [.input 0, .gate 2, .gate 5]
  let L₂ : List (Wire 2 7) := [.input 1, .gate 0, .gate 4]
  let L₃ : List (Wire 2 7) := [.gate 1, .gate 2, .gate 3]
  let X₁ : Finset (Wire 2 7) := L₁.toFinset
  let X₂ : Finset (Wire 2 7) := L₂.toFinset
  let X₃ : Finset (Wire 2 7) := L₃.toFinset
  have h1 : X₁ ∈ generatorsOfSize p 3 v :=
    mem_generatorsOfSize.mpr ⟨by decide, isMinimalGeneratorFor_of_evalGen (by decide) (by decide)⟩
  have h2 : X₂ ∈ generatorsOfSize p 3 v :=
    mem_generatorsOfSize.mpr ⟨by decide, isMinimalGeneratorFor_of_evalGen (by decide) (by decide)⟩
  have h3 : X₃ ∈ generatorsOfSize p 3 v :=
    mem_generatorsOfSize.mpr ⟨by decide, isMinimalGeneratorFor_of_evalGen (by decide) (by decide)⟩
  let B₁ : List (Wire 2 7) := [.input 0, .gate 2, .gate 3, .gate 4, .gate 5, .gate 6]
  let B₂ : List (Wire 2 7) := [.input 1, .gate 0, .gate 1, .gate 4, .gate 5, .gate 6]
  let B₃ : List (Wire 2 7) := [.gate 1, .gate 2, .gate 3, .gate 4, .gate 5, .gate 6]
  let R₁ : List (Wire 2 7) := [.input 1, .gate 0, .gate 1]
  let R₂ : List (Wire 2 7) := [.input 0, .gate 2, .gate 3]
  let R₃ : List (Wire 2 7) := [.input 0, .input 1, .gate 0]
  have hg1 : generatedSet p X₁ = B₁.toFinset := generatedSet_eq_toFinset_of_evalGen (by decide)
  have hg2 : generatedSet p X₂ = B₂.toFinset := generatedSet_eq_toFinset_of_evalGen (by decide)
  have hg3 : generatedSet p X₃ = B₃.toFinset := generatedSet_eq_toFinset_of_evalGen (by decide)
  have hb1 : ∀ w, listMask B₁ w = true ↔ w ∈ generatedSet p X₁ := fun w => by
    rw [hg1, listMask_eq_true_iff, List.mem_toFinset]
  have hb2 : ∀ w, listMask B₂ w = true ↔ w ∈ generatedSet p X₂ := fun w => by
    rw [hg2, listMask_eq_true_iff, List.mem_toFinset]
  have hb3 : ∀ w, listMask B₃ w = true ↔ w ∈ generatedSet p X₃ := fun w => by
    rw [hg3, listMask_eq_true_iff, List.mem_toFinset]
  have hr1 : ∀ w, w ∉ generatedSet p X₁ → w ∈ R₁ := fun w hw => by
    rw [hg1, List.mem_toFinset] at hw; revert w hw; decide
  have hr2 : ∀ w, w ∉ generatedSet p X₂ → w ∈ R₂ := fun w hw => by
    rw [hg2, List.mem_toFinset] at hw; revert w hw; decide
  have hr3 : ∀ w, w ∉ generatedSet p X₃ → w ∈ R₃ := fun w hw => by
    rw [hg3, List.mem_toFinset] at hw; revert w hw; decide
  have hmax1 : ∀ Z ∈ generatorsOfSize p 3 v,
      generatedSet p X₁ ⊆ generatedSet p Z → generatedSet p Z = generatedSet p X₁ := fun Z hZ =>
    generatedSet_eq_of_checkComplementMaxGen hp (k := 3) (v := v)
      (requireInduced := false) (allowLe := false) hb1 hr1 (by decide)
      (mem_generatorsOfSize.mp hZ).2 (mem_generatorsOfSize.mp hZ).1 (fun h => nomatch h)
  have hmax2 : ∀ Z ∈ generatorsOfSize p 3 v,
      generatedSet p X₂ ⊆ generatedSet p Z → generatedSet p Z = generatedSet p X₂ := fun Z hZ =>
    generatedSet_eq_of_checkComplementMaxGen hp (k := 3) (v := v)
      (requireInduced := false) (allowLe := false) hb2 hr2 (by decide)
      (mem_generatorsOfSize.mp hZ).2 (mem_generatorsOfSize.mp hZ).1 (fun h => nomatch h)
  have hmax3 : ∀ Z ∈ generatorsOfSize p 3 v,
      generatedSet p X₃ ⊆ generatedSet p Z → generatedSet p Z = generatedSet p X₃ := fun Z hZ =>
    generatedSet_eq_of_checkComplementMaxGen hp (k := 3) (v := v)
      (requireInduced := false) (allowLe := false) hb3 hr3 (by decide)
      (mem_generatorsOfSize.mp hZ).2 (mem_generatorsOfSize.mp hZ).1 (fun h => nomatch h)
  have hne12 : generatedSet p X₁ ≠ generatedSet p X₂ := by rw [hg1, hg2]; decide
  have hne13 : generatedSet p X₁ ≠ generatedSet p X₃ := by rw [hg1, hg3]; decide
  have hne23 : generatedSet p X₂ ≠ generatedSet p X₃ := by rw [hg2, hg3]; decide
  refine ⟨⟨X₁, h1⟩, ?_⟩
  exact not_covered_by_two_of_three_maximal h1 h2 h3 hmax1 hmax2 hmax3 hne12 hne13 hne23

/-- Universal refutation form of literal Theorem 2 over BENCH programs. -/
theorem not_forall_thm_3_principal_literal :
    ¬ ∀ (n g : ℕ) (p : Program benchSignature n g) (v : Wire n g),
      (generatorsOfSize p 3 v).Nonempty →
      ∃ X ∈ generatorsOfSize p 3 v, ∃ Y ∈ generatorsOfSize p 3 v,
        ∀ Z ∈ generatorsOfSize p 3 v,
          generatedSet p Z ⊆ generatedSet p X ∨ generatedSet p Z ⊆ generatedSet p Y := by
  intro hall
  exact not_thm_3_principal_literal.2
    (hall 2 7 thm2CounterexampleProg (.gate 6) not_thm_3_principal_literal.1)

end CounterexampleThm2Literal

section CounterexampleThm2Induced

/-- 6-gate BENCH program refuting literal Theorem 2 even when `S_3(v)` is restricted to
generators whose generated sets literally satisfy `InducesSubcircuit` (`main.tex:562-571`):
`g0 = NOT(x1)`, `g1 = AND(x0, x1)`, `g2 = NOT(x0)`, `g3 = NOT(g1)`, `g4 = AND(g3, g0)`,
`g5 = AND(g2, g4)`. -/
@[expose] def thm2InducedCounterexampleProg : Program benchSignature 2 6 :=
  let p0 : Program benchSignature 2 0 := .empty
  let p1 := p0.gate ⟨.not, fun _ => .input 1⟩
  let p2 := p1.gate ⟨.and, fun a => if a = 0 then .input 0 else .input 1⟩
  let p3 := p2.gate ⟨.not, fun _ => .input 0⟩
  let p4 := p3.gate ⟨.not, fun _ => .gate 1⟩
  let p5 := p4.gate ⟨.and, fun a => if a = 0 then .gate 3 else .gate 0⟩
  p5.gate ⟨.and, fun a => if a = 0 then .gate 2 else .gate 4⟩

/-- 6-gate BENCH circuit wrapping `thm2InducedCounterexampleProg`. -/
abbrev thm2InducedCounterexample : BenchCircuit 2 1 :=
  ⟨thm2InducedCounterexampleProg, fun _ => .gate 5⟩

/-- **Disproof of induced-subcircuit-restricted literal Theorem 2**: Even when restricting to
`X ∈ S_3(v)` satisfying `InducesSubcircuit p (generatedSet p X)`, no two such generators cover
all others at `v = .gate 5` of `thm2InducedCounterexample` (witnessed by `{x0, g0, g3}`,
`{x1, g2, g3}`, and `{g0, g1, g2}`). -/
theorem not_thm_3_principal_induced :
    let p := thm2InducedCounterexampleProg
    let v : Wire 2 6 := .gate 5
    let P : Finset (Wire 2 6) → Prop :=
      fun X => X ∈ generatorsOfSize p 3 v ∧ InducesSubcircuit p (generatedSet p X)
    (∃ X, P X) ∧
      ¬ ∃ X, P X ∧ ∃ Y, P Y ∧ ∀ Z, P Z →
        generatedSet p Z ⊆ generatedSet p X ∨ generatedSet p Z ⊆ generatedSet p Y := by
  intro p v P
  have hp : HasPositiveArity p := bench_hasPositiveArity p
  let L₁ : List (Wire 2 6) := [.input 0, .gate 0, .gate 3]
  let L₂ : List (Wire 2 6) := [.input 1, .gate 2, .gate 3]
  let L₃ : List (Wire 2 6) := [.gate 0, .gate 1, .gate 2]
  let X₁ : Finset (Wire 2 6) := L₁.toFinset
  let X₂ : Finset (Wire 2 6) := L₂.toFinset
  let X₃ : Finset (Wire 2 6) := L₃.toFinset
  let B₁ : List (Wire 2 6) := [.input 0, .gate 0, .gate 2, .gate 3, .gate 4, .gate 5]
  let B₂ : List (Wire 2 6) := [.input 1, .gate 0, .gate 2, .gate 3, .gate 4, .gate 5]
  let B₃ : List (Wire 2 6) := [.gate 0, .gate 1, .gate 2, .gate 3, .gate 4, .gate 5]
  let R₁ : List (Wire 2 6) := [.input 1, .gate 1]
  let R₂ : List (Wire 2 6) := [.input 0, .gate 1]
  let R₃ : List (Wire 2 6) := [.input 0, .input 1]
  have hg1 : generatedSet p X₁ = B₁.toFinset := generatedSet_eq_toFinset_of_evalGen (by decide)
  have hg2 : generatedSet p X₂ = B₂.toFinset := generatedSet_eq_toFinset_of_evalGen (by decide)
  have hg3 : generatedSet p X₃ = B₃.toFinset := generatedSet_eq_toFinset_of_evalGen (by decide)
  have hb1 : ∀ w, listMask B₁ w = true ↔ w ∈ generatedSet p X₁ := fun w => by
    rw [hg1, listMask_eq_true_iff, List.mem_toFinset]
  have hb2 : ∀ w, listMask B₂ w = true ↔ w ∈ generatedSet p X₂ := fun w => by
    rw [hg2, listMask_eq_true_iff, List.mem_toFinset]
  have hb3 : ∀ w, listMask B₃ w = true ↔ w ∈ generatedSet p X₃ := fun w => by
    rw [hg3, listMask_eq_true_iff, List.mem_toFinset]
  have h1 : P X₁ :=
    ⟨mem_generatorsOfSize.mpr ⟨by decide, isMinimalGeneratorFor_of_evalGen (by decide) (by decide)⟩,
      (inducesBool_eq_true_iff p (listMask B₁) (generatedSet p X₁) hb1).mp (by decide)⟩
  have h2 : P X₂ :=
    ⟨mem_generatorsOfSize.mpr ⟨by decide, isMinimalGeneratorFor_of_evalGen (by decide) (by decide)⟩,
      (inducesBool_eq_true_iff p (listMask B₂) (generatedSet p X₂) hb2).mp (by decide)⟩
  have h3 : P X₃ :=
    ⟨mem_generatorsOfSize.mpr ⟨by decide, isMinimalGeneratorFor_of_evalGen (by decide) (by decide)⟩,
      (inducesBool_eq_true_iff p (listMask B₃) (generatedSet p X₃) hb3).mp (by decide)⟩
  have hr1 : ∀ w, w ∉ generatedSet p X₁ → w ∈ R₁ := fun w hw => by
    rw [hg1, List.mem_toFinset] at hw; revert w hw; decide
  have hr2 : ∀ w, w ∉ generatedSet p X₂ → w ∈ R₂ := fun w hw => by
    rw [hg2, List.mem_toFinset] at hw; revert w hw; decide
  have hr3 : ∀ w, w ∉ generatedSet p X₃ → w ∈ R₃ := fun w hw => by
    rw [hg3, List.mem_toFinset] at hw; revert w hw; decide
  have hmax1 : ∀ Z, P Z → generatedSet p X₁ ⊆ generatedSet p Z →
      generatedSet p Z = generatedSet p X₁ := fun Z hZ =>
    generatedSet_eq_of_checkComplementMaxGen hp (k := 3) (v := v)
      (requireInduced := true) (allowLe := false) hb1 hr1 (by decide)
      (mem_generatorsOfSize.mp hZ.1).2 (mem_generatorsOfSize.mp hZ.1).1 (fun _ => hZ.2)
  have hmax2 : ∀ Z, P Z → generatedSet p X₂ ⊆ generatedSet p Z →
      generatedSet p Z = generatedSet p X₂ := fun Z hZ =>
    generatedSet_eq_of_checkComplementMaxGen hp (k := 3) (v := v)
      (requireInduced := true) (allowLe := false) hb2 hr2 (by decide)
      (mem_generatorsOfSize.mp hZ.1).2 (mem_generatorsOfSize.mp hZ.1).1 (fun _ => hZ.2)
  have hmax3 : ∀ Z, P Z → generatedSet p X₃ ⊆ generatedSet p Z →
      generatedSet p Z = generatedSet p X₃ := fun Z hZ =>
    generatedSet_eq_of_checkComplementMaxGen hp (k := 3) (v := v)
      (requireInduced := true) (allowLe := false) hb3 hr3 (by decide)
      (mem_generatorsOfSize.mp hZ.1).2 (mem_generatorsOfSize.mp hZ.1).1 (fun _ => hZ.2)
  have hne12 : generatedSet p X₁ ≠ generatedSet p X₂ := by rw [hg1, hg2]; decide
  have hne13 : generatedSet p X₁ ≠ generatedSet p X₃ := by rw [hg1, hg3]; decide
  have hne23 : generatedSet p X₂ ≠ generatedSet p X₃ := by rw [hg2, hg3]; decide
  refine ⟨⟨X₁, h1⟩, ?_⟩
  exact not_covered_by_two_of_three_maximal h1 h2 h3 hmax1 hmax2 hmax3 hne12 hne13 hne23

end CounterexampleThm2Induced

section CounterexampleLemma5Literal

/-- 5-gate strictly binary BENCH program refuting the literal formulation of Lemma 5
(`lm:3-principal-lemma`, `main.tex:709-714`):
`g0 = AND(x0, x1)`, `g1 = NOR(x1, g0)`, `g2 = AND(g1, x0)`, `g3 = XOR(g0, g2)`,
`g4 = OR(g3, g1)`. -/
@[expose] def lemma5CounterexampleProg : Program benchSignature 2 5 :=
  let p0 : Program benchSignature 2 0 := .empty
  let p1 := p0.gate ⟨.and, fun a => if a = 0 then .input 0 else .input 1⟩
  let p2 := p1.gate ⟨.nor, fun a => if a = 0 then .input 1 else .gate 0⟩
  let p3 := p2.gate ⟨.and, fun a => if a = 0 then .gate 1 else .input 0⟩
  let p4 := p3.gate ⟨.xor, fun a => if a = 0 then .gate 0 else .gate 2⟩
  p4.gate ⟨.or, fun a => if a = 0 then .gate 3 else .gate 1⟩

/-- 5-gate strictly binary BENCH circuit wrapping `lemma5CounterexampleProg`. -/
abbrev lemma5Counterexample : BenchCircuit 2 1 :=
  ⟨lemma5CounterexampleProg, fun _ => .gate 4⟩

private theorem lemma5_max_and_cov :
    let p := lemma5CounterexampleProg
    let v : Wire 2 5 := .gate 4
    let X : Finset (Wire 2 5) := {.input 0, .gate 0, .gate 1}
    let Y : Finset (Wire 2 5) := {.input 1, .gate 0, .gate 2}
    X ∈ maximalByGeneratedSet p (generatorsOfSize p 3 v) ∧
    Y ∈ maximalByGeneratedSet p (generatorsOfSize p 3 v) ∧
    (∀ Z ∈ generatorsOfSize p 3 v,
      generatedSet p Z ⊆ generatedSet p X ∨ generatedSet p Z ⊆ generatedSet p Y) ∧
    generatedSet p X =
      ([.input 0, .gate 0, .gate 1, .gate 2, .gate 3, .gate 4] : List (Wire 2 5)).toFinset ∧
    generatedSet p Y =
      ([.input 1, .gate 0, .gate 1, .gate 2, .gate 3, .gate 4] : List (Wire 2 5)).toFinset := by
  intro p v X Y
  have hp : HasPositiveArity p := bench_hasPositiveArity p
  have hXeq : X = ([.input 0, .gate 0, .gate 1] : List (Wire 2 5)).toFinset := by decide
  have hYeq : Y = ([.input 1, .gate 0, .gate 2] : List (Wire 2 5)).toFinset := by decide
  have hX3 : X ∈ generatorsOfSize p 3 v := mem_generatorsOfSize.mpr
    ⟨by decide, hXeq ▸ isMinimalGeneratorFor_of_evalGen (by decide) (by decide)⟩
  have hY3 : Y ∈ generatorsOfSize p 3 v := mem_generatorsOfSize.mpr
    ⟨by decide, hYeq ▸ isMinimalGeneratorFor_of_evalGen (by decide) (by decide)⟩
  let BX : List (Wire 2 5) := [.input 0, .gate 0, .gate 1, .gate 2, .gate 3, .gate 4]
  let BY : List (Wire 2 5) := [.input 1, .gate 0, .gate 1, .gate 2, .gate 3, .gate 4]
  have hgX : generatedSet p X = BX.toFinset := generatedSet_eq_toFinset_of_evalGen (by decide)
  have hgY : generatedSet p Y = BY.toFinset := generatedSet_eq_toFinset_of_evalGen (by decide)
  have hbX : ∀ w, listMask BX w = true ↔ w ∈ generatedSet p X := fun w => by
    rw [hgX, listMask_eq_true_iff, List.mem_toFinset]
  have hbY : ∀ w, listMask BY w = true ↔ w ∈ generatedSet p Y := fun w => by
    rw [hgY, listMask_eq_true_iff, List.mem_toFinset]
  have hrX : ∀ w, w ∉ generatedSet p X → w ∈ ([.input 1] : List (Wire 2 5)) := fun w hw => by
    rw [hgX, List.mem_toFinset] at hw; revert w hw; decide
  have hrY : ∀ w, w ∉ generatedSet p Y → w ∈ ([.input 0] : List (Wire 2 5)) := fun w hw => by
    rw [hgY, List.mem_toFinset] at hw; revert w hw; decide
  have hXmax : X ∈ maximalByGeneratedSet p (generatorsOfSize p 3 v) :=
    mem_maximalByGeneratedSet.mpr ⟨hX3, fun Z hZ hsub =>
      (generatedSet_eq_of_checkComplementMaxGen hp (k := 3) (v := v)
        (requireInduced := false) (allowLe := false) hbX hrX (by decide)
        (mem_generatorsOfSize.mp hZ).2 (mem_generatorsOfSize.mp hZ).1
        (fun h => nomatch h) hsub).subset⟩
  have hYmax : Y ∈ maximalByGeneratedSet p (generatorsOfSize p 3 v) :=
    mem_maximalByGeneratedSet.mpr ⟨hY3, fun Z hZ hsub =>
      (generatedSet_eq_of_checkComplementMaxGen hp (k := 3) (v := v)
        (requireInduced := false) (allowLe := false) hbY hrY (by decide)
        (mem_generatorsOfSize.mp hZ).2 (mem_generatorsOfSize.mp hZ).1
        (fun h => nomatch h) hsub).subset⟩
  have hcov : ∀ Z ∈ generatorsOfSize p 3 v,
      generatedSet p Z ⊆ generatedSet p X ∨ generatedSet p Z ⊆ generatedSet p Y := by
    intro Z hZ
    obtain ⟨hZcard, hZmin⟩ := mem_generatorsOfSize.mp hZ
    by_cases h1 : Wire.input 1 ∈ generatedSet p Z
    · by_cases h0 : Wire.input 0 ∈ generatedSet p Z
      · exfalso
        have hsub01 : ({.input 0, .input 1} : Finset (Wire 2 5)) ⊆ generatedSet p Z := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw1
          · exact h0
          · rwa [Finset.mem_singleton.mp hw1]
        have hgen01 : generatedSet p {.input 0, .input 1} = (allWiresList 2 5).toFinset :=
          generatedSet_eq_toFinset_of_evalGen (by decide)
        have hZuniv : generatedSet p Z = Finset.univ := by
          refine Finset.Subset.antisymm (Finset.subset_univ _) ?_
          intro w _
          have hw01 : w ∈ generatedSet p {.input 0, .input 1} := by
            rw [hgen01, List.mem_toFinset]
            exact mem_allWiresList w
          exact generatedSet_subset_of_subset p hsub01 hw01
        have hfr_univ : frontier p (Finset.univ : Finset (Wire 2 5)) = {.input 0, .input 1} := by
          ext w
          cases w with
          | input i =>
            simp only [mem_frontier_input, Finset.mem_univ, true_iff, Finset.mem_insert,
              Finset.mem_singleton]
            match i with
            | ⟨0, _⟩ => simp
            | ⟨1, _⟩ => simp
          | gate j =>
            simp [mem_frontier_gate]
        have hZeq01 : Z = {.input 0, .input 1} := by
          rw [← frontier_generatedSet_of_minimal hp hZmin, hZuniv, hfr_univ]
        rw [hZeq01] at hZcard
        have : ({Wire.input 0, Wire.input 1} : Finset (Wire 2 5)).card = 2 := by decide
        omega
      · right
        intro w hw
        rw [hgY, List.mem_toFinset]
        have hw_ne : w ≠ .input 0 := fun heq => h0 (heq ▸ hw)
        clear hw; revert w hw_ne; decide
    · left
      intro w hw
      rw [hgX, List.mem_toFinset]
      have hw_ne : w ≠ .input 1 := fun heq => h1 (heq ▸ hw)
      clear hw; revert w hw_ne; decide
  exact ⟨hXmax, hYmax, hcov, hgX, hgY⟩

private theorem lemma5_depDegrees :
    let p := lemma5CounterexampleProg
    let v : Wire 2 5 := .gate 4
    let X : Finset (Wire 2 5) := {.input 0, .gate 0, .gate 1}
    let Y : Finset (Wire 2 5) := {.input 1, .gate 0, .gate 2}
    depDegree p v X = 3 ∧ depDegree p v Y = 3 ∧
    depDegree p (.gate 3) X = 3 ∧ depDegree p (.gate 3) Y = 2 ∧
    depDegree p (.gate 1) X = 1 ∧ depDegree p (.gate 1) Y = 2 := by
  intro p v X Y
  exact ⟨depDegree_eq_of_evalGen_triple (by decide) (by decide) (by decide) (by decide),
    depDegree_eq_of_evalGen_triple (by decide) (by decide) (by decide) (by decide),
    depDegree_eq_of_evalGen_triple (by decide) (by decide) (by decide) (by decide),
    depDegree_eq_of_evalGen_triple (by decide) (by decide) (by decide) (by decide),
    depDegree_eq_of_evalGen_triple (by decide) (by decide) (by decide) (by decide),
    depDegree_eq_of_evalGen_triple (by decide) (by decide) (by decide) (by decide)⟩

/-- **Disproof of literal Lemma 5 (`lm:3-principal-lemma`, `main.tex:709-714`)**: At `v = .gate 4`
of `lemma5Counterexample`, `S_3(v)` has exactly two distinct maximal elements `X = {x0, g0, g1}`
and `Y = {x1, g0, g2}` covering all of `S_3(v)` (so literal Theorem 2 holds at `v`), and `w = v`
is a minimal `(3, 3)`-annotated gate in `g(X) ∩ g(Y)`, yet the annotation set of `w`'s two
predecessors `{g3, g1}` is `{(3, 2), (1, 2)}`, which lies outside
`{{(2, 1), (1, 2)}, {(2, 1), (1, 3)}, {(1, 2), (3, 1)}}`. -/
theorem not_lm_3_principal_lemma_literal :
    let p := lemma5CounterexampleProg
    let v : Wire 2 5 := .gate 4
    let X : Finset (Wire 2 5) := {.input 0, .gate 0, .gate 1}
    let Y : Finset (Wire 2 5) := {.input 1, .gate 0, .gate 2}
    X ∈ maximalByGeneratedSet p (generatorsOfSize p 3 v) ∧
    Y ∈ maximalByGeneratedSet p (generatorsOfSize p 3 v) ∧
    X ≠ Y ∧
    (∀ Z ∈ generatorsOfSize p 3 v,
      generatedSet p Z ⊆ generatedSet p X ∨ generatedSet p Z ⊆ generatedSet p Y) ∧
    v ∈ generatedSet p X ∩ generatedSet p Y ∧
    depDegree p v X = 3 ∧ depDegree p v Y = 3 ∧
    (∀ u : Wire 2 5, p.dag.Adj u v → (depDegree p u X, depDegree p u Y) ≠ (3, 3)) ∧
    ¬ ∃ u₁ u₂ : Wire 2 5, u₁ ≠ u₂ ∧
      (∀ u : Wire 2 5, p.dag.Adj u v ↔ u = u₁ ∨ u = u₂) ∧
      ({(depDegree p u₁ X, depDegree p u₁ Y), (depDegree p u₂ X, depDegree p u₂ Y)} :
        Finset (ℕ × ℕ)) ∈
        ({{(2, 1), (1, 2)}, {(2, 1), (1, 3)}, {(1, 2), (3, 1)}} :
          Finset (Finset (ℕ × ℕ))) := by
  intro p v X Y
  obtain ⟨hXmax, hYmax, hcov, hgX, hgY⟩ := lemma5_max_and_cov
  obtain ⟨hdd_vX, hdd_vY, hdd_3X, hdd_3Y, hdd_1X, hdd_1Y⟩ := lemma5_depDegrees
  have hpreds : ∀ u : Wire 2 5, p.dag.Adj u v ↔ u = .gate 3 ∨ u = .gate 1 := by
    intro u
    rw [← dagAdjBool_eq_true_iff]
    revert u; decide
  have hparents_ne : ∀ u : Wire 2 5, p.dag.Adj u v →
      (depDegree p u X, depDegree p u Y) ≠ (3, 3) := by
    intro u hadj
    rcases (hpreds u).mp hadj with rfl | rfl
    · rw [hdd_3X, hdd_3Y]; decide
    · rw [hdd_1X, hdd_1Y]; decide
  have hnot_in : ¬ ∃ u₁ u₂ : Wire 2 5, u₁ ≠ u₂ ∧
      (∀ u : Wire 2 5, p.dag.Adj u v ↔ u = u₁ ∨ u = u₂) ∧
      ({(depDegree p u₁ X, depDegree p u₁ Y), (depDegree p u₂ X, depDegree p u₂ Y)} :
        Finset (ℕ × ℕ)) ∈
        ({{(2, 1), (1, 2)}, {(2, 1), (1, 3)}, {(1, 2), (3, 1)}} :
          Finset (Finset (ℕ × ℕ))) := by
    rintro ⟨u₁, u₂, hu12, hiff, hmem⟩
    have h1 : u₁ = .gate 3 ∨ u₁ = .gate 1 := (hpreds u₁).mp ((hiff u₁).mpr (Or.inl rfl))
    have h2 : u₂ = .gate 3 ∨ u₂ = .gate 1 := (hpreds u₂).mp ((hiff u₂).mpr (Or.inr rfl))
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact hu12 rfl
    · rw [hdd_3X, hdd_3Y, hdd_1X, hdd_1Y] at hmem; revert hmem; decide
    · rw [hdd_3X, hdd_3Y, hdd_1X, hdd_1Y] at hmem; revert hmem; decide
    · exact hu12 rfl
  exact ⟨hXmax, hYmax, by decide, hcov, by rw [hgX, hgY]; decide,
    hdd_vX, hdd_vY, hparents_ne, hnot_in⟩

end CounterexampleLemma5Literal

section CounterexampleProseRemark

/-- 2-gate BENCH program refuting the prose remark at `main.tex:628` claiming that every proper
subcircuit generator `X` induces a subcircuit on `g(X)`: `g0 = AND(x0, x1)`, `g1 = XOR(x0, g0)`. -/
@[expose] def proseRemarkCounterexampleProg : Program benchSignature 2 2 :=
  let p0 : Program benchSignature 2 0 := .empty
  let p1 := p0.gate ⟨.and, fun a => if a = 0 then .input 0 else .input 1⟩
  p1.gate ⟨.xor, fun a => if a = 0 then .input 0 else .gate 0⟩

/-- 2-gate BENCH circuit wrapping `proseRemarkCounterexampleProg`. -/
abbrev proseRemarkCounterexample : BenchCircuit 2 1 :=
  ⟨proseRemarkCounterexampleProg, fun _ => .gate 1⟩

/-- **Disproof of the prose remark at `main.tex:628`**: In `proseRemarkCounterexample`,
`X = {x0, g0}` belongs to `S_2(g1)` (hence is a proper subcircuit generator), yet
`g(X) = {x0, g0, g1}` fails `InducesSubcircuit` because `g0` has parent `x0 ∈ g(X)` and parent
`x1 ∉ g(X)`. -/
theorem exists_properSubcircuitGenerator_not_inducesSubcircuit :
    let p := proseRemarkCounterexampleProg
    let X : Finset (Wire 2 2) := {.input 0, .gate 0}
    X ∈ generatorsOfSize p 2 (.gate 1) ∧
    IsProperSubcircuitGenerator p X ∧
    ¬ InducesSubcircuit p (generatedSet p X) := by
  intro p X
  have hXeq : X = ([.input 0, .gate 0] : List (Wire 2 2)).toFinset := by decide
  have hS2 : X ∈ generatorsOfSize p 2 (.gate 1) :=
    mem_generatorsOfSize.mpr ⟨by decide, hXeq ▸ isMinimalGeneratorFor_of_evalGen (by decide)
      (by decide)⟩
  let B : List (Wire 2 2) := [.input 0, .gate 0, .gate 1]
  have hg : generatedSet p X = B.toFinset := generatedSet_eq_toFinset_of_evalGen (by decide)
  have hnot_ind : ¬ InducesSubcircuit p (generatedSet p X) := by
    rw [← inducesBool_eq_true_iff p (listMask B) (generatedSet p X)
      (fun w => by rw [hg, listMask_eq_true_iff, List.mem_toFinset])]
    decide
  exact ⟨hS2, (mem_generatorsOfSize.mp hS2).2.isProperSubcircuitGenerator, hnot_ind⟩

/-- 3-gate unary BENCH chain `g0 = NOT(x0)`, `g1 = NOT(g0)`, `g2 = NOT(g1)` showing that an
induced subcircuit (`main.tex:562-571`) need not satisfy `IsAcyclicSubcircuit`. -/
@[expose] def nonAcyclicSubcircuitProg : Program benchSignature 1 3 :=
  let p0 : Program benchSignature 1 0 := .empty
  let p1 := p0.gate ⟨.not, fun _ => .input 0⟩
  let p2 := p1.gate ⟨.not, fun _ => .gate 0⟩
  p2.gate ⟨.not, fun _ => .gate 1⟩

/-- **Induced subcircuits need not be acyclic (`main.tex:562-607`)**: In `nonAcyclicSubcircuitProg`,
`G = {x0, g0, g2}` satisfies `InducesSubcircuit` with `inputs(G) = {x0, g2}` and internal gate
`g0 ∈ G \ inputs(G)`, yet `g0 → g1 → g2` is a directed path from an internal gate of `G` back to an
input of `G`, so `¬ IsAcyclicSubcircuit p G`. -/
theorem exists_inducesSubcircuit_not_acyclic :
    let p := nonAcyclicSubcircuitProg
    let G : Finset (Wire 1 3) := {.input 0, .gate 0, .gate 2}
    InducesSubcircuit p G ∧
    subcircuitInputs p G = {.input 0, .gate 2} ∧
    ¬ IsAcyclicSubcircuit p G := by
  intro p G
  let LG : List (Wire 1 3) := [.input 0, .gate 0, .gate 2]
  have hbG : ∀ w, listMask LG w = true ↔ w ∈ G := fun w => by
    rw [listMask_eq_true_iff]; revert w; decide
  have hind : InducesSubcircuit p G :=
    (inducesBool_eq_true_iff p (listMask LG) G hbG).mp (by decide)
  have hin : subcircuitInputs p G = {.input 0, .gate 2} := by
    ext w
    rw [mem_subcircuitInputs]
    have hpred : (∀ u, p.dag.Adj u w → u ∉ G) ↔
        (allWiresList 1 3).all (fun u => !dagAdjBool p u w || !listMask LG u) = true := by
      rw [List.all_eq_true]
      constructor
      · intro h u _
        rw [Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true']
        by_cases ha : dagAdjBool p u w = true
        · right
          cases hm : listMask LG u
          · rfl
          · exact absurd ((hbG u).mp hm) (h u ((dagAdjBool_eq_true_iff p u w).mp ha))
        · left; cases h' : dagAdjBool p u w <;> simp_all
      · intro h u hadj huG
        have := h u (mem_allWiresList u)
        rw [Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at this
        rcases this with h1 | h2
        · exact Bool.false_ne_true (h1.symm.trans ((dagAdjBool_eq_true_iff p u w).mpr hadj))
        · exact Bool.false_ne_true (h2.symm.trans ((hbG u).mpr huG))
    rw [hpred]
    revert w; decide
  have hnot_acyc : ¬ IsAcyclicSubcircuit p G := by
    intro hacyc
    have h01 : p.dag.Adj (.gate 0) (.gate 1) :=
      (dagAdjBool_eq_true_iff p (.gate 0) (.gate 1)).mp (by decide)
    have h12 : p.dag.Adj (.gate 1) (.gate 2) :=
      (dagAdjBool_eq_true_iff p (.gate 1) (.gate 2)).mp (by decide)
    have htr : Relation.TransGen p.dag.Adj (.gate 0) (.gate 2) :=
      Relation.TransGen.tail (Relation.TransGen.single h01) h12
    have h2in : Wire.gate 2 ∈ subcircuitInputs p G := by rw [hin]; decide
    have h0int : Wire.gate 0 ∈ G \ subcircuitInputs p G := by rw [hin]; decide
    exact (isAcyclicSubcircuit_iff.mp hacyc).2 (.gate 2) h2in (.gate 0) h0int htr
  exact ⟨hind, hin, hnot_acyc⟩

end CounterexampleProseRemark

section FigureChecksAndWitnesses

/-- The 5-gate circuit from `fig:principal` (`main.tex:673-676`):
inputs `x1..x4` (`0..3`), gates `x5 = x1 ∧ x2`, `x6 = x1 ∨ x2`, `x7 = x3 ∧ x4`,
`x8 = x5 ∧ x6`, `x9 = x5 ∧ x7`. -/
@[expose] def figPrincipalProgram : Program benchSignature 4 5 :=
  let p0 : Program benchSignature 4 0 := .empty
  let p1 := p0.gate ⟨.and, fun a => if a = 0 then .input 0 else .input 1⟩
  let p2 := p1.gate ⟨.or, fun a => if a = 0 then .input 0 else .input 1⟩
  let p3 := p2.gate ⟨.and, fun a => if a = 0 then .input 2 else .input 3⟩
  let p4 := p3.gate ⟨.and, fun a => if a = 0 then .gate 0 else .gate 1⟩
  p4.gate ⟨.and, fun a => if a = 0 then .gate 0 else .gate 2⟩

/-- Exact verification of `fig:principal` for `S_2(x8)` (`main.tex:673-675`), serving also as an
unconditional non-degenerate joint-hypothesis witness for Theorem 1 (`exists_maximal_generator_two`)
and Lemmas 3–4. -/
theorem figPrincipal_S2_x8 :
    let p := figPrincipalProgram
    let X₁ : Finset (Wire 4 5) := {.input 0, .input 1}
    let X₂ : Finset (Wire 4 5) := {.gate 0, .gate 1}
    HasPositiveArity p ∧
    X₁ ∈ generatorsOfSize p 2 (.gate 3) ∧
    X₂ ∈ generatorsOfSize p 2 (.gate 3) ∧
    generatedSet p X₁ = {.input 0, .input 1, .gate 0, .gate 1, .gate 3} ∧
    generatedSet p X₂ ⊂ generatedSet p X₁ := by
  intro p X₁ X₂
  have h1eq : X₁ = ([.input 0, .input 1] : List (Wire 4 5)).toFinset := by decide
  have h2eq : X₂ = ([.gate 0, .gate 1] : List (Wire 4 5)).toFinset := by decide
  have hg1 : generatedSet p X₁ =
      ([.input 0, .input 1, .gate 0, .gate 1, .gate 3] : List (Wire 4 5)).toFinset :=
    generatedSet_eq_toFinset_of_evalGen (by decide)
  have hg2 : generatedSet p X₂ =
      ([.gate 0, .gate 1, .gate 3] : List (Wire 4 5)).toFinset :=
    generatedSet_eq_toFinset_of_evalGen (by decide)
  refine ⟨bench_hasPositiveArity p,
    mem_generatorsOfSize.mpr ⟨by decide, h1eq ▸ isMinimalGeneratorFor_of_evalGen (by decide)
      (by decide)⟩,
    mem_generatorsOfSize.mpr ⟨by decide, h2eq ▸ isMinimalGeneratorFor_of_evalGen (by decide)
      (by decide)⟩,
    by rw [hg1]; decide,
    by rw [hg1, hg2]; decide⟩

/-- Exact verification of `fig:principal` for `S_3(x9)` (`main.tex:675-676`) and unconditional
non-degenerate joint-hypothesis witness for repaired Theorem 2 and the symmetric `{(2, 1), (1, 2)}`
case of repaired Lemma 5 (`parent_depDegrees_of_maximal_le_three`). -/
theorem figPrincipal_S3_x9_and_lemma5_sym :
    let p := figPrincipalProgram
    let X : Finset (Wire 4 5) := {.input 0, .input 1, .gate 2}
    let Y : Finset (Wire 4 5) := {.gate 0, .input 2, .input 3}
    let w : Wire 4 5 := .gate 4
    HasPositiveArity p ∧ p.FanInAtMost 2 ∧
    X ∈ maximalByGeneratedSet p (generatorsOfSizeLe p 3 w) ∧
    Y ∈ maximalByGeneratedSet p (generatorsOfSizeLe p 3 w) ∧
    X ≠ Y ∧
    w ∈ generatedSet p X ∩ generatedSet p Y ∧
    depDegree p w X = 3 ∧ depDegree p w Y = 3 ∧
    (∀ u : Wire 4 5, p.dag.Adj u w → (depDegree p u X, depDegree p u Y) ≠ (3, 3)) ∧
    ({(depDegree p (.gate 0) X, depDegree p (.gate 0) Y),
      (depDegree p (.gate 2) X, depDegree p (.gate 2) Y)} : Finset (ℕ × ℕ)) =
      {(2, 1), (1, 2)} := by
  intro p X Y w
  have hp : HasPositiveArity p := bench_hasPositiveArity p
  have hXeq : X = ([.input 0, .input 1, .gate 2] : List (Wire 4 5)).toFinset := by decide
  have hYeq : Y = ([.gate 0, .input 2, .input 3] : List (Wire 4 5)).toFinset := by decide
  have hXle : X ∈ generatorsOfSizeLe p 3 w :=
    mem_generatorsOfSizeLe.mpr ⟨by decide, hXeq ▸ isMinimalGeneratorFor_of_evalGen (by decide)
      (by decide)⟩
  have hYle : Y ∈ generatorsOfSizeLe p 3 w :=
    mem_generatorsOfSizeLe.mpr ⟨by decide, hYeq ▸ isMinimalGeneratorFor_of_evalGen (by decide)
      (by decide)⟩
  let BX : List (Wire 4 5) := [.input 0, .input 1, .gate 0, .gate 1, .gate 2, .gate 3, .gate 4]
  let BY : List (Wire 4 5) := [.input 2, .input 3, .gate 0, .gate 2, .gate 4]
  let RX : List (Wire 4 5) := [.input 2, .input 3]
  let RY : List (Wire 4 5) := [.input 0, .input 1, .gate 1, .gate 3]
  have hgX : generatedSet p X = BX.toFinset := generatedSet_eq_toFinset_of_evalGen (by decide)
  have hgY : generatedSet p Y = BY.toFinset := generatedSet_eq_toFinset_of_evalGen (by decide)
  have hbX : ∀ u, listMask BX u = true ↔ u ∈ generatedSet p X := fun u => by
    rw [hgX, listMask_eq_true_iff, List.mem_toFinset]
  have hbY : ∀ u, listMask BY u = true ↔ u ∈ generatedSet p Y := fun u => by
    rw [hgY, listMask_eq_true_iff, List.mem_toFinset]
  have hrX : ∀ u, u ∉ generatedSet p X → u ∈ RX := fun u hu => by
    rw [hgX, List.mem_toFinset] at hu; revert u hu; decide
  have hrY : ∀ u, u ∉ generatedSet p Y → u ∈ RY := fun u hu => by
    rw [hgY, List.mem_toFinset] at hu; revert u hu; decide
  have hXmax : X ∈ maximalByGeneratedSet p (generatorsOfSizeLe p 3 w) :=
    mem_maximalByGeneratedSet.mpr ⟨hXle, fun Z hZ hsub =>
      (generatedSet_eq_of_checkComplementMaxGen hp (k := 3) (v := w)
        (requireInduced := false) (allowLe := true) hbX hrX (by decide)
        (mem_generatorsOfSizeLe.mp hZ).2 (mem_generatorsOfSizeLe.mp hZ).1
        (fun h => nomatch h) hsub).subset⟩
  have hYmax : Y ∈ maximalByGeneratedSet p (generatorsOfSizeLe p 3 w) :=
    mem_maximalByGeneratedSet.mpr ⟨hYle, fun Z hZ hsub =>
      (generatedSet_eq_of_checkComplementMaxGen hp (k := 3) (v := w)
        (requireInduced := false) (allowLe := true) hbY hrY (by decide)
        (mem_generatorsOfSizeLe.mp hZ).2 (mem_generatorsOfSizeLe.mp hZ).1
        (fun h => nomatch h) hsub).subset⟩
  have hdd_wX : depDegree p w X = 3 :=
    depDegree_eq_of_evalGen_triple (by decide) (by decide) (by decide) (by decide)
  have hdd_wY : depDegree p w Y = 3 :=
    depDegree_eq_of_evalGen_triple (by decide) (by decide) (by decide) (by decide)
  have hdd_0X : depDegree p (.gate 0) X = 2 :=
    depDegree_eq_of_evalGen_triple (by decide) (by decide) (by decide) (by decide)
  have hdd_0Y : depDegree p (.gate 0) Y = 1 :=
    depDegree_eq_of_evalGen_triple (by decide) (by decide) (by decide) (by decide)
  have hdd_2X : depDegree p (.gate 2) X = 1 :=
    depDegree_eq_of_evalGen_triple (by decide) (by decide) (by decide) (by decide)
  have hdd_2Y : depDegree p (.gate 2) Y = 2 :=
    depDegree_eq_of_evalGen_triple (by decide) (by decide) (by decide) (by decide)
  have hpreds : ∀ u : Wire 4 5, p.dag.Adj u w ↔ u = .gate 0 ∨ u = .gate 2 := fun u => by
    rw [← dagAdjBool_eq_true_iff]; revert u; decide
  have hparents_ne : ∀ u : Wire 4 5, p.dag.Adj u w →
      (depDegree p u X, depDegree p u Y) ≠ (3, 3) := by
    intro u hadj
    rcases (hpreds u).mp hadj with rfl | rfl
    · rw [hdd_0X, hdd_0Y]; decide
    · rw [hdd_2X, hdd_2Y]; decide
  exact ⟨hp, bench_fanInAtMost_two p, hXmax, hYmax, by decide,
    by rw [hgX, hgY]; decide, hdd_wX, hdd_wY, hparents_ne,
    by rw [hdd_0X, hdd_0Y, hdd_2X, hdd_2Y]⟩

/-- 4-gate BENCH program hitting the asymmetric `{(2, 1), (1, 3)}` (and, on swapped `(Y, X)`,
`{(1, 2), (3, 1)}`) cases of repaired Lemma 5 (`parent_depDegrees_of_maximal_le_three`):
`g0 = AND(x0, x1)`, `g1 = AND(x2, g0)`, `g2 = XOR(g1, x3)`, `g3 = OR(g2, g0)`. -/
@[expose] def asymmetricLemma5Program : Program benchSignature 4 4 :=
  let p0 : Program benchSignature 4 0 := .empty
  let p1 := p0.gate ⟨.and, fun a => if a = 0 then .input 0 else .input 1⟩
  let p2 := p1.gate ⟨.and, fun a => if a = 0 then .input 2 else .gate 0⟩
  let p3 := p2.gate ⟨.xor, fun a => if a = 0 then .gate 1 else .input 3⟩
  p3.gate ⟨.or, fun a => if a = 0 then .gate 2 else .gate 0⟩

/-- Unconditional non-degenerate joint-hypothesis witness hitting the asymmetric `{(2, 1), (1, 3)}`
case of repaired Lemma 5 (`parent_depDegrees_of_maximal_le_three`). -/
theorem asymmetricLemma5_witness :
    let p := asymmetricLemma5Program
    let X : Finset (Wire 4 4) := {.input 0, .input 1, .gate 2}
    let Y : Finset (Wire 4 4) := {.input 2, .input 3, .gate 0}
    let w : Wire 4 4 := .gate 3
    HasPositiveArity p ∧ p.FanInAtMost 2 ∧
    X ∈ maximalByGeneratedSet p (generatorsOfSizeLe p 3 w) ∧
    Y ∈ maximalByGeneratedSet p (generatorsOfSizeLe p 3 w) ∧
    X ≠ Y ∧
    w ∈ generatedSet p X ∩ generatedSet p Y ∧
    depDegree p w X = 3 ∧ depDegree p w Y = 3 ∧
    (∀ u : Wire 4 4, p.dag.Adj u w → (depDegree p u X, depDegree p u Y) ≠ (3, 3)) ∧
    ({(depDegree p (.gate 0) X, depDegree p (.gate 0) Y),
      (depDegree p (.gate 2) X, depDegree p (.gate 2) Y)} : Finset (ℕ × ℕ)) =
      {(2, 1), (1, 3)} := by
  intro p X Y w
  have hp : HasPositiveArity p := bench_hasPositiveArity p
  have hXeq : X = ([.input 0, .input 1, .gate 2] : List (Wire 4 4)).toFinset := by decide
  have hYeq : Y = ([.input 2, .input 3, .gate 0] : List (Wire 4 4)).toFinset := by decide
  have hXle : X ∈ generatorsOfSizeLe p 3 w :=
    mem_generatorsOfSizeLe.mpr ⟨by decide, hXeq ▸ isMinimalGeneratorFor_of_evalGen (by decide)
      (by decide)⟩
  have hYle : Y ∈ generatorsOfSizeLe p 3 w :=
    mem_generatorsOfSizeLe.mpr ⟨by decide, hYeq ▸ isMinimalGeneratorFor_of_evalGen (by decide)
      (by decide)⟩
  let BX : List (Wire 4 4) := [.input 0, .input 1, .gate 0, .gate 2, .gate 3]
  let BY : List (Wire 4 4) := [.input 2, .input 3, .gate 0, .gate 1, .gate 2, .gate 3]
  let RX : List (Wire 4 4) := [.input 2, .input 3, .gate 1]
  let RY : List (Wire 4 4) := [.input 0, .input 1]
  have hgX : generatedSet p X = BX.toFinset := generatedSet_eq_toFinset_of_evalGen (by decide)
  have hgY : generatedSet p Y = BY.toFinset := generatedSet_eq_toFinset_of_evalGen (by decide)
  have hbX : ∀ u, listMask BX u = true ↔ u ∈ generatedSet p X := fun u => by
    rw [hgX, listMask_eq_true_iff, List.mem_toFinset]
  have hbY : ∀ u, listMask BY u = true ↔ u ∈ generatedSet p Y := fun u => by
    rw [hgY, listMask_eq_true_iff, List.mem_toFinset]
  have hrX : ∀ u, u ∉ generatedSet p X → u ∈ RX := fun u hu => by
    rw [hgX, List.mem_toFinset] at hu; revert u hu; decide
  have hrY : ∀ u, u ∉ generatedSet p Y → u ∈ RY := fun u hu => by
    rw [hgY, List.mem_toFinset] at hu; revert u hu; decide
  have hXmax : X ∈ maximalByGeneratedSet p (generatorsOfSizeLe p 3 w) :=
    mem_maximalByGeneratedSet.mpr ⟨hXle, fun Z hZ hsub =>
      (generatedSet_eq_of_checkComplementMaxGen hp (k := 3) (v := w)
        (requireInduced := false) (allowLe := true) hbX hrX (by decide)
        (mem_generatorsOfSizeLe.mp hZ).2 (mem_generatorsOfSizeLe.mp hZ).1
        (fun h => nomatch h) hsub).subset⟩
  have hYmax : Y ∈ maximalByGeneratedSet p (generatorsOfSizeLe p 3 w) :=
    mem_maximalByGeneratedSet.mpr ⟨hYle, fun Z hZ hsub =>
      (generatedSet_eq_of_checkComplementMaxGen hp (k := 3) (v := w)
        (requireInduced := false) (allowLe := true) hbY hrY (by decide)
        (mem_generatorsOfSizeLe.mp hZ).2 (mem_generatorsOfSizeLe.mp hZ).1
        (fun h => nomatch h) hsub).subset⟩
  have hdd_wX : depDegree p w X = 3 :=
    depDegree_eq_of_evalGen_triple (by decide) (by decide) (by decide) (by decide)
  have hdd_wY : depDegree p w Y = 3 :=
    depDegree_eq_of_evalGen_triple (by decide) (by decide) (by decide) (by decide)
  have hdd_0X : depDegree p (.gate 0) X = 2 :=
    depDegree_eq_of_evalGen_triple (by decide) (by decide) (by decide) (by decide)
  have hdd_0Y : depDegree p (.gate 0) Y = 1 :=
    depDegree_eq_of_evalGen_triple (by decide) (by decide) (by decide) (by decide)
  have hdd_2X : depDegree p (.gate 2) X = 1 :=
    depDegree_eq_of_evalGen_triple (by decide) (by decide) (by decide) (by decide)
  have hdd_2Y : depDegree p (.gate 2) Y = 3 :=
    depDegree_eq_of_evalGen_triple (by decide) (by decide) (by decide) (by decide)
  have hpreds : ∀ u : Wire 4 4, p.dag.Adj u w ↔ u = .gate 2 ∨ u = .gate 0 := fun u => by
    rw [← dagAdjBool_eq_true_iff]; revert u; decide
  have hparents_ne : ∀ u : Wire 4 4, p.dag.Adj u w →
      (depDegree p u X, depDegree p u Y) ≠ (3, 3) := by
    intro u hadj
    rcases (hpreds u).mp hadj with rfl | rfl
    · rw [hdd_2X, hdd_2Y]; decide
    · rw [hdd_0X, hdd_0Y]; decide
  exact ⟨hp, bench_fanInAtMost_two p, hXmax, hYmax, by decide,
    by rw [hgX, hgY]; decide, hdd_wX, hdd_wY, hparents_ne,
    by rw [hdd_0X, hdd_0Y, hdd_2X, hdd_2Y]⟩

/-- The 6-gate AIG program from `fig:induced-subcircuits` (`main.tex:575-600`). -/
@[expose] def figInducedProgram : Program aigSignature 4 6 :=
  let p0 : Program aigSignature 4 0 := .empty
  let p1 := p0.gate ⟨.and true false, fun a => if a = 0 then .input 0 else .input 1⟩
  let p2 := p1.gate ⟨.and false false, fun a => if a = 0 then .input 0 else .input 2⟩
  let p3 := p2.gate ⟨.and true false, fun a => if a = 0 then .input 2 else .input 3⟩
  let p4 := p3.gate ⟨.and false false, fun a => if a = 0 then .gate 0 else .input 2⟩
  let p5 := p4.gate ⟨.and true true, fun a => if a = 0 then .gate 1 else .gate 2⟩
  p5.gate ⟨.and true false, fun a => if a = 0 then .gate 3 else .gate 4⟩

/-- The 6-gate AIG circuit from `fig:induced-subcircuits` (`main.tex:575-600`). -/
abbrev figInducedCircuit : AigCircuit 4 1 :=
  ⟨⟨figInducedProgram, fun _ => .gate 5⟩, fun _ => false⟩

/-- No wire has a directed `TransGen` path into an input wire. -/
private theorem not_transGen_input {σ : Signature} {n g : ℕ} (p : Program σ n g)
    (u : Wire n g) (i : Fin n) : ¬ Relation.TransGen p.dag.Adj u (.input i) := by
  intro h
  cases h with
  | single hadj => exact p.not_dag_adj_input u i hadj
  | tail _ hadj => exact p.not_dag_adj_input _ i hadj

/-- Exact verification of `fig:induced-subcircuits` (`main.tex:598-600`) for both `G₁` and `G₂`,
including `IsKSubcircuit`, exact `subcircuitInputs` / `subcircuitOutputs`, and
`IsAcyclicSubcircuit` (non-degenerate witness for `exists_replace_subcircuit`). -/
theorem figInduced_G1_and_G2 :
    let c := figInducedCircuit.circuit
    let p := figInducedProgram
    let G₁ : Finset (Wire 4 6) := {.input 0, .input 1, .input 2, .gate 0, .gate 1, .gate 3}
    let G₂ : Finset (Wire 4 6) := {.gate 1, .gate 2, .gate 3, .gate 4, .gate 5}
    IsKSubcircuit p 3 G₁ ∧
    subcircuitInputs p G₁ = {.input 0, .input 1, .input 2} ∧
    subcircuitOutputs c G₁ = {.input 2, .gate 1, .gate 3} ∧
    IsAcyclicSubcircuit p G₁ ∧
    IsKSubcircuit p 3 G₂ ∧
    subcircuitInputs p G₂ = {.gate 1, .gate 2, .gate 3} ∧
    subcircuitOutputs c G₂ = {.gate 5} ∧
    IsAcyclicSubcircuit p G₂ := by
  intro c p G₁ G₂
  let LG₁ : List (Wire 4 6) := [.input 0, .input 1, .input 2, .gate 0, .gate 1, .gate 3]
  let LG₂ : List (Wire 4 6) := [.gate 1, .gate 2, .gate 3, .gate 4, .gate 5]
  have hmG1 : ∀ w, listMask LG₁ w = true ↔ w ∈ G₁ := fun w => by
    rw [listMask_eq_true_iff]; revert w; decide
  have hmG2 : ∀ w, listMask LG₂ w = true ↔ w ∈ G₂ := fun w => by
    rw [listMask_eq_true_iff]; revert w; decide
  have hind1 : InducesSubcircuit p G₁ :=
    (inducesBool_eq_true_iff p (listMask LG₁) G₁ hmG1).mp (by decide)
  have hind2 : InducesSubcircuit p G₂ :=
    (inducesBool_eq_true_iff p (listMask LG₂) G₂ hmG2).mp (by decide)
  have hsubIn : ∀ (G : Finset (Wire 4 6)) (LG : List (Wire 4 6)),
      (∀ w, listMask LG w = true ↔ w ∈ G) → ∀ w,
      w ∈ subcircuitInputs p G ↔
        (listMask LG w = true ∧
          (allWiresList 4 6).all (fun u => !dagAdjBool p u w || !listMask LG u) = true) := by
    intro G LG hmG w
    rw [mem_subcircuitInputs, hmG, List.all_eq_true]
    simp only [Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨hw, hall⟩
      refine ⟨hw, fun u _ => ?_⟩
      cases hd : dagAdjBool p u w
      · exact Or.inl rfl
      · right
        cases hl : listMask LG u
        · rfl
        · exact absurd ((hmG u).mp hl) (hall u ((dagAdjBool_eq_true_iff p u w).mp hd))
    · rintro ⟨hw, hall⟩
      refine ⟨hw, fun u hadj hu => ?_⟩
      rcases hall u (mem_allWiresList u) with hna | hnl
      · have ht := (dagAdjBool_eq_true_iff p u w).mpr hadj
        rw [hna] at ht; exact Bool.noConfusion ht
      · have ht := (hmG u).mpr hu; rw [hnl] at ht; exact Bool.noConfusion ht
  have hsubOut : ∀ (G : Finset (Wire 4 6)) (LG : List (Wire 4 6)),
      (∀ w, listMask LG w = true ↔ w ∈ G) → ∀ w,
      w ∈ subcircuitOutputs c G ↔
        (listMask LG w = true ∧
          ((allWiresList 4 6).any (fun u => !listMask LG u && dagAdjBool p w u) = true ∨
            w = .gate 5)) := by
    intro G LG hmG w
    rw [mem_subcircuitOutputs, hmG, List.any_eq_true]
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨hw, ⟨u, hu, hadj⟩ | ⟨k, hk⟩⟩
      · refine ⟨hw, Or.inl ⟨u, mem_allWiresList u, ?_, (dagAdjBool_eq_true_iff p w u).mpr hadj⟩⟩
        cases hl : listMask LG u
        · rfl
        · exact absurd ((hmG u).mp hl) hu
      · exact ⟨hw, Or.inr hk.symm⟩
    · rintro ⟨hw, ⟨u, _, hnl, hadj⟩ | rfl⟩
      · refine ⟨hw, Or.inl ⟨u, fun hu => ?_, (dagAdjBool_eq_true_iff p w u).mp hadj⟩⟩
        have ht := (hmG u).mpr hu; rw [hnl] at ht; exact Bool.noConfusion ht
      · exact ⟨hw, Or.inr ⟨0, rfl⟩⟩
  have hin1 : subcircuitInputs p G₁ = {.input 0, .input 1, .input 2} := by
    ext w; rw [hsubIn G₁ LG₁ hmG1 w]; revert w; decide
  have hin2 : subcircuitInputs p G₂ = {.gate 1, .gate 2, .gate 3} := by
    ext w; rw [hsubIn G₂ LG₂ hmG2 w]; revert w; decide
  have hout1 : subcircuitOutputs c G₁ = {.input 2, .gate 1, .gate 3} := by
    ext w; rw [hsubOut G₁ LG₁ hmG1 w]; revert w; decide
  have hout2 : subcircuitOutputs c G₂ = {.gate 5} := by
    ext w; rw [hsubOut G₂ LG₂ hmG2 w]; revert w; decide
  have hacyc1 : IsAcyclicSubcircuit p G₁ := by
    refine isAcyclicSubcircuit_iff.mpr ⟨hind1, fun a ha b _ htr => ?_⟩
    rw [hin1] at ha
    rcases Finset.mem_insert.mp ha with rfl | h12
    · exact not_transGen_input p b 0 htr
    · rcases Finset.mem_insert.mp h12 with rfl | h2
      · exact not_transGen_input p b 1 htr
      · rw [Finset.mem_singleton.mp h2] at htr
        exact not_transGen_input p b 2 htr
  have hacyc2 : IsAcyclicSubcircuit p G₂ := by
    refine isAcyclicSubcircuit_iff.mpr ⟨hind2, fun a ha b hb htr => ?_⟩
    have hstep : ∀ (x y : Fin 6), p.dag.Adj (.gate x) (.gate y) → x.val < y.val :=
      fun x y hadj => by
        have hbool := (dagAdjBool_eq_true_iff p (.gate x) (.gate y)).mpr hadj
        revert x y hbool; decide
    have hidx : ∀ u v : Wire 4 6, Relation.TransGen p.dag.Adj u v →
        ∀ j₁ j₂ : Fin 6, u = .gate j₁ → v = .gate j₂ → j₁.val < j₂.val := by
      intro u v h
      induction h with
      | single hadj =>
        intro j₁ j₂ hu hv
        subst hu; subst hv
        exact hstep j₁ j₂ hadj
      | @tail y z hxy hyz ih =>
        intro j₁ j₂ hu hv
        subst hu; subst hv
        cases y with
        | input i => exact absurd hxy (not_transGen_input p (.gate j₁) i)
        | gate jy => exact Nat.lt_trans (ih j₁ jy rfl rfl) (hstep jy j₂ hyz)
    rw [hin2] at ha hb
    have hcases_a : ∃ ja : Fin 6, a = .gate ja ∧ ja.val ≤ 3 := by
      rcases Finset.mem_insert.mp ha with rfl | h1
      · exact ⟨1, rfl, by decide⟩
      · rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact ⟨2, rfl, by decide⟩
        · exact ⟨3, Finset.mem_singleton.mp h2, by decide⟩
    have hb_eq : G₂ \ ({.gate 1, .gate 2, .gate 3} : Finset (Wire 4 6)) = {.gate 4, .gate 5} := by
      decide
    rw [hb_eq] at hb
    have hcases_b : ∃ jb : Fin 6, b = .gate jb ∧ 4 ≤ jb.val := by
      rcases Finset.mem_insert.mp hb with rfl | h1
      · exact ⟨4, rfl, by decide⟩
      · exact ⟨5, Finset.mem_singleton.mp h1, by decide⟩
    obtain ⟨ja, hja, hle⟩ := hcases_a
    obtain ⟨jb, hjb, hge⟩ := hcases_b
    have hlt := hidx b a htr jb ja hjb hja
    omega
  exact ⟨isKSubcircuit_iff.mpr ⟨hind1, by rw [hin1]; decide⟩, hin1, hout1, hacyc1,
    isKSubcircuit_iff.mpr ⟨hind2, by rw [hin2]; decide⟩, hin2, hout2, hacyc2⟩

end FigureChecksAndWitnesses

end Papers.arxiv_2503_19103
