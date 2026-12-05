module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Stefan Szeider, Tianwei
   Zhang, "Compilation and Fast Model Counting beyond CNF", arXiv:2502.00434,
   https://arxiv.org/abs/2502.00434, DOI: https://doi.org/10.24963/ijcai.2024/367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2502_00434.Circuits

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Monotone DNF Complete SDNNF Upper Bounds and Communication-Matrix Rank Lower Bounds

General algebraic and circuit-theoretic building blocks for the exponential separation between
slim complete SDNNFs and complete OBDDs / d-SDNNFs:

1. **Monotone 2-DNF and linear complete SDNNF upper bound**: `graphMonotone2DNF`,
   `hasCompleteSDNNFWidthLe_monotoneDNF`, and `monotone2DNF_hasCompleteSDNNFWidthLe`, showing that
   any `m`-term monotone DNF admits a complete SDNNF of width at most `max 1 (2 * m)` over every
   full vtree, and hence `graphMonotone2DNF G` has width at most `(2 * d + 1) * n` for every full
   vtree whenever every vertex of `G` has degree at most `d`.
2. **Full rank of the disjointness matrix**: `disjMat`, `invDisjMat`,
   `sum_disjMat_mul_invDisjMat`, `disjMatrix_linearIndependent`, and
   `two_pow_le_finrank_add_one_of_notDisj_mem`.
3. **Communication-matrix rank upper bounds**: `dSDNNF_rowSpace_dim_le`,
   `two_pow_le_numGates_add_two_of_isDSDNNF`, `completeOBDD_rowSpace_dim_le`, and
   `two_pow_le_obddWidth_add_one`.
4. **Concrete nontrivial witnesses**: `graphMonotone2DNF_top_fin2_witness` and
   `disjMat_fin2_witness`.

## Source correspondence

Supports `main.tex` §3.1
(`\label{lemma:slimSDNNF_do_not_give_slimOBDD}`) and §4 (`\label{section:lower_bounds}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_00434

/-! ### 1. Monotone 2-DNF and Linear Complete SDNNF Upper Bound -/

section MonotoneDNFUpperBound

/-- The monotone 2-DNF Boolean function associated with a simple graph `G` on `Fin n`, returning
`true` iff some edge `{u, v}` of `G` has both endpoints assigned `true`. -/
def graphMonotone2DNF {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (α : Fin n → Bool) : Bool :=
  decide (∃ u v : Fin n, G.Adj u v ∧ α u = true ∧ α v = true)

/-- Definitional expansion of `graphMonotone2DNF`. -/
lemma graphMonotone2DNF_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (α : Fin n → Bool) :
    graphMonotone2DNF G α = decide (∃ u v : Fin n, G.Adj u v ∧ α u = true ∧ α v = true) := by rfl

@[simp, grind =]
lemma graphMonotone2DNF_eq_true_iff {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {α : Fin n → Bool} :
    graphMonotone2DNF G α = true ↔ ∃ u v : Fin n, G.Adj u v ∧ α u = true ∧ α v = true := by
  simp [graphMonotone2DNF_def]

private lemma idxOf_map_cons {α : Type*} [DecidableEq α] (c : α) (l : List (List α))
    (x : List α) :
    (l.map (c :: ·)).idxOf (c :: x) = l.idxOf x := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    by_cases hxy : y = x
    · subst hxy; simp
    · have hne : c :: y ≠ c :: x := fun h ↦ hxy (List.cons.inj h).2
      rw [List.map_cons, List.idxOf_cons_ne _ hne, List.idxOf_cons_ne _ hxy, ih]

private lemma idxOf_lt_idxOf_of_prefix_ne {V : Type*} (τ : Vtree V) {p q : List Bool}
    (hp : p ∈ τ.ValidPos) (hq : q ∈ τ.ValidPos) (hpq : p <+: q) (hne : p ≠ q) :
    τ.validPosList.idxOf p < τ.validPosList.idxOf q := by
  induction τ generalizing p q with
  | leaf v =>
    have hp' : p = [] := by
      have := (Vtree.leaf v).mem_validPosList_iff.mpr hp
      simpa using this
    have hq' : q = [] := by
      have := (Vtree.leaf v).mem_validPosList_iff.mpr hq
      simpa using this
    exact (hne (hp'.trans hq'.symm)).elim
  | node l r ihl ihr =>
    cases p with
    | nil =>
      cases q with
      | nil => exact (hne rfl).elim
      | cons b q' =>
        rw [Vtree.validPosList_node, List.idxOf_cons_self, List.idxOf_cons_ne _ (by simp)]
        exact Nat.succ_pos _
    | cons bp p' =>
      cases q with
      | nil =>
        obtain ⟨s, hs⟩ := hpq
        cases hs
      | cons bq q' =>
        have hbeq : bp = bq := by
          obtain ⟨s, hs⟩ := hpq
          injection hs
        subst hbeq
        have hpq' : p' <+: q' := by
          obtain ⟨s, hs⟩ := hpq
          exact ⟨s, (List.cons.inj hs).2⟩
        have hne' : p' ≠ q' := fun h ↦ hne (congrArg (bp :: ·) h)
        cases bp
        · have hp' : p' ∈ l.ValidPos := by simpa [Vtree.validPos_def] using hp
          have hq' : q' ∈ l.ValidPos := by simpa [Vtree.validPos_def] using hq
          have hmem_p : false :: p' ∈ l.validPosList.map (false :: ·) :=
            List.mem_map.mpr ⟨p', l.mem_validPosList_iff.mpr hp', rfl⟩
          have hmem_q : false :: q' ∈ l.validPosList.map (false :: ·) :=
            List.mem_map.mpr ⟨q', l.mem_validPosList_iff.mpr hq', rfl⟩
          rw [Vtree.validPosList_node, List.idxOf_cons_ne _ (by simp),
            List.idxOf_cons_ne _ (by simp),
            List.idxOf_append_of_mem hmem_p, List.idxOf_append_of_mem hmem_q,
            idxOf_map_cons, idxOf_map_cons]
          exact Nat.succ_lt_succ (ihl hp' hq' hpq' hne')
        · have hp' : p' ∈ r.ValidPos := by simpa [Vtree.validPos_def] using hp
          have hq' : q' ∈ r.ValidPos := by simpa [Vtree.validPos_def] using hq
          have hnot_p : true :: p' ∉ l.validPosList.map (false :: ·) := by simp
          have hnot_q : true :: q' ∉ l.validPosList.map (false :: ·) := by simp
          rw [Vtree.validPosList_node, List.idxOf_cons_ne _ (by simp),
            List.idxOf_cons_ne _ (by simp),
            List.idxOf_append_of_notMem hnot_p, List.idxOf_append_of_notMem hnot_q,
            idxOf_map_cons, idxOf_map_cons]
          exact Nat.succ_lt_succ (Nat.add_lt_add_left (ihr hp' hq' hpq' hne') _)

private lemma idxOf_reverse_eq {α : Type*} [BEq α] [LawfulBEq α] {l : List α} (hnd : l.Nodup)
    {x : α} (hx : x ∈ l) :
    l.reverse.idxOf x = l.length - 1 - l.idxOf x := by
  have hx_lt : l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr hx
  have hmem_rev : x ∈ l.reverse := List.mem_reverse.mpr hx
  have hrev_lt : l.reverse.idxOf x < l.reverse.length := List.idxOf_lt_length_iff.mpr hmem_rev
  have hget : l.reverse[l.length - 1 - l.idxOf x]'(by rw [List.length_reverse]; omega) = x := by
    rw [List.getElem_reverse]
    have hidx : l.length - 1 - (l.length - 1 - l.idxOf x) = l.idxOf x := by omega
    simp only [hidx, List.getElem_idxOf]
  have hnd_rev : l.reverse.Nodup := List.nodup_reverse.mpr hnd
  have hget2 : l.reverse[l.reverse.idxOf x]'hrev_lt = x := List.getElem_idxOf hrev_lt
  exact (List.Nodup.getElem_inj_iff hnd_rev).mp (hget2.trans hget.symm)

private lemma validPosList_head_eq_nil {V : Type*} (τ : Vtree V) :
    ∃ tail, τ.validPosList = [] :: tail := by
  cases τ with
  | leaf v => exact ⟨[], rfl⟩
  | node l r => exact ⟨_, rfl⟩

private lemma validPosList_length_pos {V : Type*} (τ : Vtree V) :
    0 < τ.validPosList.length := by
  obtain ⟨tail, h⟩ := validPosList_head_eq_nil τ
  rw [h]
  exact Nat.succ_pos _

private lemma validPosList_reverse_getLast_eq_nil {V : Type*} (τ : Vtree V) :
    τ.validPosList.reverse[τ.validPosList.reverse.length - 1]'(by
      rw [List.length_reverse]; exact Nat.sub_lt (validPosList_length_pos τ) Nat.zero_lt_one) =
      [] := by
  obtain ⟨tail, h⟩ := validPosList_head_eq_nil τ
  have hlen : τ.validPosList.length = tail.length + 1 := by simp [h]
  rw [List.getElem_reverse]
  have hsub : τ.validPosList.length - 1 - (τ.validPosList.reverse.length - 1) = 0 := by
    rw [List.length_reverse]; omega
  simp [h]

private lemma posVars_node_eq_union {V : Type*} {τ l r : Vtree V} {p : List Bool}
    (hp : τ.subtreeAt p = some (.node l r)) :
    τ.posVars p = τ.posVars (p ++ [false]) ∪ τ.posVars (p ++ [true]) := by
  have hL : τ.subtreeAt (p ++ [false]) = some l := by
    rw [Vtree.subtreeAt_append, hp]; simp
  have hR : τ.subtreeAt (p ++ [true]) = some r := by
    rw [Vtree.subtreeAt_append, hp]; simp
  rw [Vtree.posVars_of_subtreeAt hp, Vtree.posVars_of_subtreeAt hL,
    Vtree.posVars_of_subtreeAt hR]
  ext v
  simp [Vtree.varSet_def]

private lemma rev_idxOf_child_lt {V : Type*} (τ : Vtree V)
    (j : Fin τ.validPosList.reverse.length) (b : Bool)
    (hint : τ.isInternalPos τ.validPosList.reverse[j.val]) :
    τ.validPosList.reverse.idxOf (τ.validPosList.reverse[j.val] ++ [b]) < j.val := by
  obtain ⟨l, r, hsub⟩ := hint
  have hnd : τ.validPosList.reverse.Nodup := List.nodup_reverse.mpr τ.nodup_validPosList
  have hp_valid : τ.validPosList.reverse[j.val] ∈ τ.ValidPos := by
    rw [← τ.mem_validPosList_iff, ← List.mem_reverse]
    exact List.getElem_mem j.isLt
  have hp_mem : τ.validPosList.reverse[j.val] ∈ τ.validPosList :=
    τ.mem_validPosList_iff.mpr hp_valid
  have hc_valid : τ.validPosList.reverse[j.val] ++ [b] ∈ τ.ValidPos := by
    rw [Vtree.mem_validPos_iff, Vtree.subtreeAt_append, hsub]
    cases b <;> simp
  have hc_mem : τ.validPosList.reverse[j.val] ++ [b] ∈ τ.validPosList :=
    τ.mem_validPosList_iff.mpr hc_valid
  have hlt := idxOf_lt_idxOf_of_prefix_ne τ hp_valid hc_valid ⟨[b], rfl⟩ (by simp)
  have hrev_p : τ.validPosList.reverse.idxOf τ.validPosList.reverse[j.val] = j.val :=
    List.Nodup.idxOf_getElem hnd j.val j.isLt
  have h1 := idxOf_reverse_eq τ.nodup_validPosList hp_mem
  have h2 := idxOf_reverse_eq τ.nodup_validPosList hc_mem
  have hlen_c : τ.validPosList.idxOf (τ.validPosList.reverse[j.val] ++ [b]) <
      τ.validPosList.length := List.idxOf_lt_length_iff.mpr hc_mem
  omega

private def dnfTermGate {V : Type*} [DecidableEq V] (τ : Vtree V) {m : ℕ}
    (terms : Fin m → Finset V) (i : ℕ) (hi : i < m * τ.validPosList.reverse.length) :
    NNFGate V (Fin i) :=
  let L := τ.validPosList.reverse
  let K := L.length
  have hK : 0 < K := by dsimp [K, L]; rw [List.length_reverse]; exact validPosList_length_pos τ
  let t : Fin m := ⟨i / K, (Nat.div_lt_iff_lt_mul hK).mpr hi⟩
  let j : Fin K := ⟨i % K, Nat.mod_lt _ hK⟩
  match hsub : τ.subtreeAt L[j.val] with
  | none => .const true
  | some (.leaf v) => if v ∈ terms t then .lit v true else .const true
  | some (.node l r) =>
    let jL := L.idxOf (L[j.val] ++ [false])
    let jR := L.idxOf (L[j.val] ++ [true])
    have hjL : jL < j.val := rev_idxOf_child_lt τ j false ⟨l, r, hsub⟩
    have hjR : jR < j.val := rev_idxOf_child_lt τ j true ⟨l, r, hsub⟩
    have hdiv : t.val * K + j.val = i := by
      dsimp only [t, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod i K
    .and ⟨t.val * K + jL, by omega⟩ ⟨t.val * K + jR, by omega⟩

private def dnfOrGate {V : Type*} (τ : Vtree V) {m : ℕ} (hm : 0 < m)
    (i : ℕ) (hi_lt : i < m * τ.validPosList.reverse.length + (m - 1))
    (hge : ¬ i < m * τ.validPosList.reverse.length) :
    NNFGate V (Fin i) :=
  let K := τ.validPosList.reverse.length
  let r : ℕ := i - m * K
  have hK : 0 < K := by dsimp [K]; rw [List.length_reverse]; exact validPosList_length_pos τ
  have hi_lt' : i < m * K + (m - 1) := hi_lt
  have hge' : ¬ i < m * K := hge
  have hr_lt : r < m - 1 := by omega
  if hr0 : r = 0 then
    .or ⟨K - 1, by
        have : K ≤ m * K := Nat.le_mul_of_pos_left K hm; omega⟩
      ⟨K + (K - 1), by
        have hm2 : 2 ≤ m := by omega
        have : 2 * K ≤ m * K := Nat.mul_le_mul_right K hm2; omega⟩
  else
    .or ⟨m * K + (r - 1), by omega⟩
      ⟨(r + 1) * K + (K - 1), by
        have hr2 : r + 2 ≤ m := by omega
        have : (r + 2) * K ≤ m * K := Nat.mul_le_mul_right K hr2
        have hmul : (r + 1) * K + K = (r + 2) * K := by ring
        omega⟩

/-- Auxiliary gate-specification function for a term-and-disjunction monotone DNF circuit over
a vtree `τ` with `m ≥ 1` terms. -/
private def dnfGates {V : Type*} [DecidableEq V] (τ : Vtree V) {m : ℕ} (hm : 0 < m)
    (terms : Fin m → Finset V) (i : Fin (m * τ.validPosList.reverse.length + (m - 1))) :
    NNFGate V (Fin i.val) :=
  if hi : i.val < m * τ.validPosList.reverse.length then
    dnfTermGate τ terms i.val hi
  else
    dnfOrGate τ hm i.val i.isLt hi

private lemma dnfGates_term_leaf {V : Type*} [DecidableEq V] (τ : Vtree V) {m : ℕ}
    (hm : 0 < m) (terms : Fin m → Finset V) (t : Fin m)
    (j : Fin τ.validPosList.reverse.length)
    (i : Fin (m * τ.validPosList.reverse.length + (m - 1)))
    (hi : i.val = t.val * τ.validPosList.reverse.length + j.val)
    {w : V} (hsub : τ.subtreeAt τ.validPosList.reverse[j.val] = some (.leaf w)) :
    dnfGates τ hm terms i = if w ∈ terms t then .lit w true else .const true := by
  let L := τ.validPosList.reverse
  let K := L.length
  have hK : 0 < K := by dsimp [K, L]; rw [List.length_reverse]; exact validPosList_length_pos τ
  have hlt : i.val < m * K := by
    have h1 : (t.val + 1) * K ≤ m * K := Nat.mul_le_mul_right K t.isLt
    have h2 : t.val * K + K = (t.val + 1) * K := by ring
    change i.val = t.val * K + j.val at hi
    have hj : j.val < K := j.isLt
    omega
  have hdiv : i.val / K = t.val := by
    rw [hi]
    change (t.val * K + j.val) / K = t.val
    rw [Nat.mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : i.val % K = j.val := by
    rw [hi]
    change (t.val * K + j.val) % K = j.val
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hjeq : (⟨i.val % K, Nat.mod_lt _ hK⟩ : Fin K) = j := Fin.ext hmod
  have hsub' : τ.subtreeAt τ.validPosList.reverse[i.val % τ.validPosList.reverse.length] =
      some (.leaf w) := by
    change τ.subtreeAt L[(⟨i.val % K, Nat.mod_lt _ hK⟩ : Fin K).val] = some (.leaf w)
    exact hjeq ▸ hsub
  have hd : dnfGates τ hm terms i = dnfTermGate τ terms i.val hlt := by
    unfold dnfGates
    split_ifs with h
    · rfl
    · exact (h hlt).elim
  rw [hd]
  unfold dnfTermGate
  dsimp only
  split
  · next hnone => exact absurd (hsub'.symm.trans hnone) (by simp)
  · next v' hleaf =>
    have hw : v' = w := Vtree.leaf.inj (Option.some.inj (hleaf.symm.trans hsub'))
    have htf : (⟨i.val / τ.validPosList.reverse.length,
        (Nat.div_lt_iff_lt_mul hK).mpr hlt⟩ : Fin m) = t := Fin.ext hdiv
    simp only [hw, htf]
  · next l' r' hnode => exact absurd (hsub'.symm.trans hnode) (by simp)

private lemma dnfGates_term_node {V : Type*} [DecidableEq V] (τ : Vtree V) {m : ℕ}
    (hm : 0 < m) (terms : Fin m → Finset V) (t : Fin m)
    (j : Fin τ.validPosList.reverse.length)
    (i : Fin (m * τ.validPosList.reverse.length + (m - 1)))
    (hi : i.val = t.val * τ.validPosList.reverse.length + j.val)
    {l r : Vtree V} (hsub : τ.subtreeAt τ.validPosList.reverse[j.val] = some (.node l r)) :
    dnfGates τ hm terms i =
      .and ⟨t.val * τ.validPosList.reverse.length +
              τ.validPosList.reverse.idxOf (τ.validPosList.reverse[j.val] ++ [false]), by
            have := rev_idxOf_child_lt τ j false ⟨l, r, hsub⟩
            omega⟩
           ⟨t.val * τ.validPosList.reverse.length +
              τ.validPosList.reverse.idxOf (τ.validPosList.reverse[j.val] ++ [true]), by
            have := rev_idxOf_child_lt τ j true ⟨l, r, hsub⟩
            omega⟩ := by
  let L := τ.validPosList.reverse
  let K := L.length
  have hK : 0 < K := by dsimp [K, L]; rw [List.length_reverse]; exact validPosList_length_pos τ
  have hlt : i.val < m * K := by
    have h1 : (t.val + 1) * K ≤ m * K := Nat.mul_le_mul_right K t.isLt
    have h2 : t.val * K + K = (t.val + 1) * K := by ring
    change i.val = t.val * K + j.val at hi
    have hj : j.val < K := j.isLt
    omega
  have hdiv : i.val / K = t.val := by
    rw [hi]
    change (t.val * K + j.val) / K = t.val
    rw [Nat.mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : i.val % K = j.val := by
    rw [hi]
    change (t.val * K + j.val) % K = j.val
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hjeq : (⟨i.val % K, Nat.mod_lt _ hK⟩ : Fin K) = j := Fin.ext hmod
  have hsub' : τ.subtreeAt τ.validPosList.reverse[i.val % τ.validPosList.reverse.length] =
      some (.node l r) := by
    change τ.subtreeAt L[(⟨i.val % K, Nat.mod_lt _ hK⟩ : Fin K).val] = some (.node l r)
    exact hjeq ▸ hsub
  have hd : dnfGates τ hm terms i = dnfTermGate τ terms i.val hlt := by
    unfold dnfGates
    split_ifs with h
    · rfl
    · exact (h hlt).elim
  rw [hd]
  unfold dnfTermGate
  dsimp only
  split
  · next hnone => exact absurd (hsub'.symm.trans hnone) (by simp)
  · next v' hleaf => exact absurd (hsub'.symm.trans hleaf) (by simp)
  · next l' r' hnode =>
    have hmod_lt : i.val % τ.validPosList.reverse.length < τ.validPosList.reverse.length :=
      Nat.mod_lt _ hK
    have hL_eq : τ.validPosList.reverse[i.val % τ.validPosList.reverse.length]'hmod_lt =
        τ.validPosList.reverse[j.val] :=
      congrArg (fun x : Fin τ.validPosList.reverse.length ↦ τ.validPosList.reverse[x.val]) hjeq
    congr 1 <;> apply Fin.ext <;> dsimp only
    · rw [hdiv, hL_eq]
    · rw [hdiv, hL_eq]

/-- Every `m`-term monotone DNF formula over `V` admits a complete SDNNF of width at most
`max 1 (2 * m)` for every full vtree `τ` over `V`. -/
theorem hasCompleteSDNNFWidthLe_monotoneDNF {V : Type*} [Fintype V] [DecidableEq V]
    (τ : Vtree V) (hτ : τ.IsFullOver) {m : ℕ} (terms : Fin m → Finset V) :
    HasCompleteSDNNFWidthLe
      (fun α ↦ decide (∃ t : Fin m, ∀ v ∈ terms t, α v = true)) τ (max 1 (2 * m)) := by
  by_cases hm : m = 0
  · subst hm
    let D : NNFCircuit V :=
      { numGates := 1
        gates := fun _ ↦ .const false
        output := ⟨0, Nat.zero_lt_one⟩ }
    let lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos} :=
      fun _ ↦ ⟨[], τ.nil_mem_validPos⟩
    refine ⟨D, lam, ?_, ?_, ?_⟩
    · refine ⟨fun _ _ _ hg ↦ ?_, fun _ _ _ hg ↦ ?_, fun _ _ _ hg ↦ ?_⟩ <;> cases hg
    · rw [NNFCircuit.sdnnfWidth_def]
      refine Finset.sup_le fun p _ ↦ ?_
      calc (Finset.univ.filter fun g : Fin D.numGates ↦ lam g = p).card
          ≤ (Finset.univ : Finset (Fin D.numGates)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = 1 := by simp [D]
        _ ≤ max 1 (2 * 0) := le_max_left _ _
    · intro α
      rw [NNFCircuit.eval_def, NNFCircuit.evalGate_const (b := false) rfl]
      simp
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let L : List (List Bool) := τ.validPosList.reverse
    let K : ℕ := L.length
    have hK_pos : 0 < K := by
      dsimp only [K, L]; rw [List.length_reverse]; exact validPosList_length_pos τ
    have hL_nodup : L.Nodup := List.nodup_reverse.mpr τ.nodup_validPosList
    have hL_mem : ∀ p, p ∈ L ↔ p ∈ τ.ValidPos := fun p ↦ by simp [L]
    have hL_valid : ∀ j : Fin K, L[j.val] ∈ τ.ValidPos := fun j ↦
      (hL_mem _).mp (List.getElem_mem j.isLt)
    have hL_last : L[K - 1]'(Nat.sub_lt hK_pos Nat.zero_lt_one) = [] :=
      validPosList_reverse_getLast_eq_nil τ
    let N : ℕ := m * K + (m - 1)
    have hN_pos : 0 < N := by
      have : 1 ≤ m * K := Nat.mul_pos hm_pos hK_pos; omega
    let D : NNFCircuit V :=
      { numGates := N
        gates := dnfGates τ hm_pos terms
        output := ⟨N - 1, Nat.sub_lt hN_pos Nat.zero_lt_one⟩ }
    have hD_num : D.numGates = m * K + (m - 1) := by rfl
    let lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos} := fun i ↦
      if _ : i.val < m * K then
        ⟨L[i.val % K]'(Nat.mod_lt _ hK_pos), hL_valid ⟨i.val % K, Nat.mod_lt _ hK_pos⟩⟩
      else
        ⟨[], τ.nil_mem_validPos⟩
    have hterm_lt : ∀ (t : Fin m) (j : Fin K), t.val * K + j.val < m * K := by
      intro t j
      have h1 : (t.val + 1) * K ≤ m * K := Nat.mul_le_mul_right K t.isLt
      have h2 : t.val * K + K = (t.val + 1) * K := by ring
      omega
    have hlam_term : ∀ (t : Fin m) (j : Fin K),
        lam ⟨t.val * K + j.val, Nat.lt_of_lt_of_le (hterm_lt t j) (by rw [hD_num]; omega)⟩ =
          ⟨L[j.val], hL_valid j⟩ := by
      intro t j
      have hlt := hterm_lt t j
      have hmod : (t.val * K + j.val) % K = j.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      simp only [lam, hlt, ↓reduceDIte, hmod]
    have hlam_last : ∀ (t : Fin m),
        lam ⟨t.val * K + (K - 1),
          Nat.lt_of_lt_of_le (hterm_lt t ⟨K - 1, Nat.sub_lt hK_pos Nat.zero_lt_one⟩)
            (by rw [hD_num]; omega)⟩ = ⟨[], τ.nil_mem_validPos⟩ := by
      intro t
      exact (hlam_term t ⟨K - 1, Nat.sub_lt hK_pos Nat.zero_lt_one⟩).trans (Subtype.ext hL_last)
    have hcomp : D.IsCompleteStructuredBy τ lam := by
      refine ⟨?_, ?_, ?_⟩
      · intro g v b hg
        change dnfGates τ hm_pos terms g = .lit v b at hg
        by_cases hlt : g.val < m * K
        · let t : Fin m := ⟨g.val / K, (Nat.div_lt_iff_lt_mul hK_pos).mpr hlt⟩
          let j : Fin K := ⟨g.val % K, Nat.mod_lt _ hK_pos⟩
          have hdiv : g.val = t.val * K + j.val := (Nat.div_add_mod g.val K).symm.trans
            (by simp [t, j, Nat.mul_comm])
          have hlam_g : (lam g).1 = L[j.val] := by simp [lam, hlt, j]
          have hsome : (τ.subtreeAt L[j.val]).isSome := hL_valid j
          cases hsub : τ.subtreeAt L[j.val] with
          | none => simp [hsub] at hsome
          | some σ =>
            cases σ with
            | leaf w =>
              have hgate_eq := dnfGates_term_leaf τ hm_pos terms t j g hdiv hsub
              rw [hgate_eq] at hg
              split_ifs at hg
              injection hg with hwv
              rw [hlam_g, ← hwv]
              exact hsub
            | node l r =>
              have hgate_eq := dnfGates_term_node τ hm_pos terms t j g hdiv hsub
              rw [hgate_eq] at hg
              cases hg
        · have hd : dnfGates τ hm_pos terms g = dnfOrGate τ hm_pos g.val g.isLt hlt := by
            unfold dnfGates
            split_ifs with h
            · exact (hlt h).elim
            · rfl
          rw [hd] at hg
          unfold dnfOrGate at hg
          dsimp only at hg
          split_ifs at hg
      · intro g g₁ g₂ hg
        change dnfGates τ hm_pos terms g = .or g₁ g₂ at hg
        by_cases hlt : g.val < m * K
        · let t : Fin m := ⟨g.val / K, (Nat.div_lt_iff_lt_mul hK_pos).mpr hlt⟩
          let j : Fin K := ⟨g.val % K, Nat.mod_lt _ hK_pos⟩
          have hdiv : g.val = t.val * K + j.val := (Nat.div_add_mod g.val K).symm.trans
            (by simp [t, j, Nat.mul_comm])
          have hsome : (τ.subtreeAt L[j.val]).isSome := hL_valid j
          cases hsub : τ.subtreeAt L[j.val] with
          | none => simp [hsub] at hsome
          | some σ =>
            cases σ with
            | leaf w =>
              have hgate_eq := dnfGates_term_leaf τ hm_pos terms t j g hdiv hsub
              rw [hgate_eq] at hg
              split_ifs at hg
            | node l r =>
              have hgate_eq := dnfGates_term_node τ hm_pos terms t j g hdiv hsub
              rw [hgate_eq] at hg
              cases hg
        · have hd : dnfGates τ hm_pos terms g = dnfOrGate τ hm_pos g.val g.isLt hlt := by
            unfold dnfGates
            split_ifs with h
            · exact (hlt h).elim
            · rfl
          rw [hd] at hg
          unfold dnfOrGate at hg
          dsimp only at hg
          have hg_lt : g.val < m * K + (m - 1) := g.isLt
          have hlam_g : lam g = ⟨[], τ.nil_mem_validPos⟩ := by simp [lam, hlt]
          rw [hlam_g]
          split_ifs at hg with hr0
          · cases hg
            have h1 := hlam_last ⟨0, hm_pos⟩
            have h2 := hlam_last ⟨1, by omega⟩
            simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at h1 h2
            exact ⟨h1.symm, h2.symm⟩
          · cases hg
            have hge1 : ¬ (m * K + (g.val - m * K - 1) < m * K) := by omega
            have h1 : lam ⟨m * K + (g.val - m * K - 1), by omega⟩ = ⟨[], τ.nil_mem_validPos⟩ := by
              simp [lam, hge1]
            have h2 := hlam_last ⟨g.val - m * K + 1, by omega⟩
            exact ⟨h1.symm, h2.symm⟩
      · intro g g₁ g₂ hg
        change dnfGates τ hm_pos terms g = .and g₁ g₂ at hg
        by_cases hlt : g.val < m * K
        · let t : Fin m := ⟨g.val / K, (Nat.div_lt_iff_lt_mul hK_pos).mpr hlt⟩
          let j : Fin K := ⟨g.val % K, Nat.mod_lt _ hK_pos⟩
          have hdiv : g.val = t.val * K + j.val := (Nat.div_add_mod g.val K).symm.trans
            (by simp [t, j, Nat.mul_comm])
          have hlam_g : (lam g).1 = L[j.val] := by simp [lam, hlt, j]
          have hsome : (τ.subtreeAt L[j.val]).isSome := hL_valid j
          cases hsub : τ.subtreeAt L[j.val] with
          | none => simp [hsub] at hsome
          | some σ =>
            cases σ with
            | leaf w =>
              have hgate_eq := dnfGates_term_leaf τ hm_pos terms t j g hdiv hsub
              rw [hgate_eq] at hg
              split_ifs at hg
            | node l r =>
              have hgate_eq := dnfGates_term_node τ hm_pos terms t j g hdiv hsub
              rw [hgate_eq] at hg
              cases hg
              have hjL : L.idxOf (L[j.val] ++ [false]) < j.val :=
                rev_idxOf_child_lt τ j false ⟨l, r, hsub⟩
              have hjR : L.idxOf (L[j.val] ++ [true]) < j.val :=
                rev_idxOf_child_lt τ j true ⟨l, r, hsub⟩
              have h1 := congrArg Subtype.val
                (hlam_term t ⟨L.idxOf (L[j.val] ++ [false]), lt_trans hjL j.isLt⟩)
              have h2 := congrArg Subtype.val
                (hlam_term t ⟨L.idxOf (L[j.val] ++ [true]), lt_trans hjR j.isLt⟩)
              have hgL : L[L.idxOf (L[j.val] ++ [false])]'(lt_trans hjL j.isLt) =
                  L[j.val] ++ [false] := List.getElem_idxOf (lt_trans hjL j.isLt)
              have hgR : L[L.idxOf (L[j.val] ++ [true])]'(lt_trans hjR j.isLt) =
                  L[j.val] ++ [true] := List.getElem_idxOf (lt_trans hjR j.isLt)
              refine ⟨⟨l, r, hlam_g ▸ hsub⟩, .inl ⟨?_, ?_⟩⟩
              · rw [hlam_g]; exact h1.trans hgL
              · rw [hlam_g]; exact h2.trans hgR
        · have hd : dnfGates τ hm_pos terms g = dnfOrGate τ hm_pos g.val g.isLt hlt := by
            unfold dnfGates
            split_ifs with h
            · exact (hlt h).elim
            · rfl
          rw [hd] at hg
          unfold dnfOrGate at hg
          dsimp only at hg
          split_ifs at hg
    have hwidth : D.sdnnfWidth τ lam ≤ max 1 (2 * m) := by
      rw [NNFCircuit.sdnnfWidth_def]
      refine Finset.sup_le fun p _ ↦ ?_
      let S₁ : Finset (Fin D.numGates) :=
        Finset.univ.filter fun g ↦ g.val < m * K ∧ lam g = p
      let S₂ : Finset (Fin D.numGates) :=
        Finset.univ.filter fun g ↦ ¬ g.val < m * K ∧ lam g = p
      have hsub : (Finset.univ.filter fun g ↦ lam g = p) ⊆ S₁ ∪ S₂ := by
        intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        by_cases hlt : g.val < m * K
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hg⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hg⟩)
      have hS₁ : S₁.card ≤ m := by
        have hinj : ∀ g₁ ∈ S₁, ∀ g₂ ∈ S₁, g₁.val / K = g₂.val / K → g₁ = g₂ := by
          intro g₁ hg₁ g₂ hg₂ hdiv
          obtain ⟨_, hlt₁, hlam₁⟩ := Finset.mem_filter.mp hg₁
          obtain ⟨_, hlt₂, hlam₂⟩ := Finset.mem_filter.mp hg₂
          have heq_pos : L[g₁.val % K]'(Nat.mod_lt _ hK_pos) =
              L[g₂.val % K]'(Nat.mod_lt _ hK_pos) := by
            have h1 := congrArg Subtype.val hlam₁
            have h2 := congrArg Subtype.val hlam₂
            simp only [lam, hlt₁, hlt₂, ↓reduceDIte] at h1 h2
            exact h1.trans h2.symm
          have hmod : g₁.val % K = g₂.val % K :=
            (List.Nodup.getElem_inj_iff hL_nodup).mp heq_pos
          exact Fin.ext (by
            rw [← Nat.div_add_mod g₁.val K, ← Nat.div_add_mod g₂.val K, hdiv, hmod])
        have himg : (S₁.image (fun g : Fin D.numGates ↦ g.val / K)) ⊆ Finset.range m := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨g, hg, rfl⟩
          have hlt := (Finset.mem_filter.mp hg).2.1
          exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hK_pos).mpr hlt)
        calc S₁.card = (S₁.image (fun g : Fin D.numGates ↦ g.val / K)).card :=
              (Finset.card_image_of_injOn fun g₁ hg₁ g₂ hg₂ h ↦ hinj g₁ hg₁ g₂ hg₂ h).symm
          _ ≤ (Finset.range m).card := Finset.card_le_card himg
          _ = m := Finset.card_range m
      have hS₂ : S₂.card ≤ m := by
        have himg : (S₂.image (fun g : Fin D.numGates ↦ g.val - m * K)) ⊆ Finset.range m := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨g, hg, rfl⟩
          have hge := (Finset.mem_filter.mp hg).2.1
          have hg_lt : g.val < m * K + (m - 1) := g.isLt
          exact Finset.mem_range.mpr (by omega)
        have hinj : Set.InjOn (fun g : Fin D.numGates ↦ g.val - m * K) S₂ := by
          intro g₁ hg₁ g₂ hg₂ h
          have hge₁ := (Finset.mem_filter.mp hg₁).2.1
          have hge₂ := (Finset.mem_filter.mp hg₂).2.1
          dsimp only at h
          exact Fin.ext (by omega)
        calc S₂.card = (S₂.image (fun g : Fin D.numGates ↦ g.val - m * K)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range m).card := Finset.card_le_card himg
          _ = m := Finset.card_range m
      calc (Finset.univ.filter fun g ↦ lam g = p).card
          ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
        _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
        _ ≤ m + m := Nat.add_le_add hS₁ hS₂
        _ = 2 * m := by ring
        _ ≤ max 1 (2 * m) := le_max_right _ _
    have heval_term_aux : ∀ (α : V → Bool) (t : Fin m) (n : ℕ) (hn : n < K),
        D.evalGate α ⟨t.val * K + n,
          Nat.lt_of_lt_of_le (hterm_lt t ⟨n, hn⟩) (by rw [hD_num]; omega)⟩ = true ↔
          ∀ v ∈ terms t, v ∈ τ.posVars L[n] → α v = true := by
      intro α t n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        let j : Fin K := ⟨n, hn⟩
        let g : Fin D.numGates := ⟨t.val * K + n,
          Nat.lt_of_lt_of_le (hterm_lt t j) (by rw [hD_num]; omega)⟩
        have hsome : (τ.subtreeAt L[n]).isSome := hL_valid j
        cases hsub : τ.subtreeAt L[n] with
        | none => simp [hsub] at hsome
        | some σ =>
          cases σ with
          | leaf w =>
            have hpv : τ.posVars L[n] = {w} := by
              rw [Vtree.posVars_of_subtreeAt hsub]; ext v; simp [Vtree.varSet_def]
            rw [hpv]
            have hgate_eq := dnfGates_term_leaf τ hm_pos terms t j g rfl hsub
            change D.gates g = _ at hgate_eq
            by_cases hw : w ∈ terms t
            · rw [ite_eq_left_iff.mpr fun hne ↦ (hne hw).elim] at hgate_eq
              rw [NNFCircuit.evalGate_lit hgate_eq]
              simp only [↓reduceIte, Set.mem_singleton_iff]
              exact ⟨fun h _ _ hvw ↦ hvw ▸ h, fun h ↦ h w hw rfl⟩
            · rw [ite_eq_right_iff.mpr fun hmem ↦ (hw hmem).elim] at hgate_eq
              rw [NNFCircuit.evalGate_const hgate_eq]
              simp only [true_iff]
              intro v hv hvw
              exact (hw ((Set.mem_singleton_iff.mp hvw) ▸ hv)).elim
          | node l r =>
            have hjL_lt : L.idxOf (L[n] ++ [false]) < n :=
              rev_idxOf_child_lt τ j false ⟨l, r, hsub⟩
            have hjR_lt : L.idxOf (L[n] ++ [true]) < n :=
              rev_idxOf_child_lt τ j true ⟨l, r, hsub⟩
            have hL_eq : L[L.idxOf (L[n] ++ [false])]'(lt_trans hjL_lt hn) = L[n] ++ [false] :=
              List.getElem_idxOf (lt_trans hjL_lt hn)
            have hR_eq : L[L.idxOf (L[n] ++ [true])]'(lt_trans hjR_lt hn) = L[n] ++ [true] :=
              List.getElem_idxOf (lt_trans hjR_lt hn)
            have hgate_eq := dnfGates_term_node τ hm_pos terms t j g rfl hsub
            change D.gates g = _ at hgate_eq
            rw [NNFCircuit.evalGate_and hgate_eq, Bool.and_eq_true,
              ih _ hjL_lt (lt_trans hjL_lt hn), ih _ hjR_lt (lt_trans hjR_lt hn), hL_eq, hR_eq,
              posVars_node_eq_union hsub]
            constructor
            · rintro ⟨h1, h2⟩ v hv (hvL | hvR)
              · exact h1 v hv hvL
              · exact h2 v hv hvR
            · intro h
              exact ⟨fun v hv hvL ↦ h v hv (.inl hvL), fun v hv hvR ↦ h v hv (.inr hvR)⟩
    have heval_root : ∀ (α : V → Bool) (t : Fin m),
        D.evalGate α ⟨t.val * K + (K - 1),
          Nat.lt_of_lt_of_le (hterm_lt t ⟨K - 1, Nat.sub_lt hK_pos Nat.zero_lt_one⟩)
            (by rw [hD_num]; omega)⟩ = true ↔ ∀ v ∈ terms t, α v = true := by
      intro α t
      have h := heval_term_aux α t (K - 1) (Nat.sub_lt hK_pos Nat.zero_lt_one)
      rw [hL_last, Vtree.posVars_nil, hτ.isOver_univ.2] at h
      simpa using h
    have heval_or : ∀ (α : V → Bool) (r : ℕ) (hr : r < m - 1),
        D.evalGate α ⟨m * K + r, by rw [hD_num]; omega⟩ = true ↔
          ∃ t : Fin m, t.val ≤ r + 1 ∧ ∀ v ∈ terms t, α v = true := by
      intro α r
      induction r with
      | zero =>
        intro hr
        have hm2 : 2 ≤ m := by omega
        let g : Fin D.numGates := ⟨m * K + 0, by rw [hD_num]; omega⟩
        have hnot : ¬ (g.val < m * τ.validPosList.reverse.length) := by
          change ¬ (m * K + 0 < m * K); omega
        have hsub0 : g.val - m * τ.validPosList.reverse.length = 0 := by
          change m * K + 0 - m * K = 0; omega
        have hg_or : D.gates g = .or ⟨K - 1, by
              have : K ≤ m * K := Nat.le_mul_of_pos_left K hm_pos; dsimp [g]; omega⟩
            ⟨K + (K - 1), by
              have : 2 * K ≤ m * K := Nat.mul_le_mul_right K hm2; dsimp [g]; omega⟩ := by
          change dnfGates τ hm_pos terms g = _
          unfold dnfGates dnfOrGate
          simp only [hnot, hsub0, ↓reduceDIte]
          rfl
        rw [NNFCircuit.evalGate_or (g := g) hg_or, Bool.or_eq_true]
        have h0 := heval_root α ⟨0, hm_pos⟩
        have h1 := heval_root α ⟨1, hm2⟩
        simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at h0 h1
        rw [h0, h1]
        constructor
        · rintro (h | h)
          · exact ⟨⟨0, hm_pos⟩, Nat.zero_le _, h⟩
          · exact ⟨⟨1, hm2⟩, le_rfl, h⟩
        · rintro ⟨t, ht, h⟩
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with h0' | h1'
          · exact .inl (by have ht0 : t = ⟨0, hm_pos⟩ := Fin.ext h0'; exact ht0 ▸ h)
          · exact .inr (by have ht1 : t = ⟨1, hm2⟩ := Fin.ext h1'; exact ht1 ▸ h)
      | succ r ih =>
        intro hr
        let g : Fin D.numGates := ⟨m * K + (r + 1), by rw [hD_num]; omega⟩
        have hnot : ¬ (g.val < m * τ.validPosList.reverse.length) := by
          change ¬ (m * K + (r + 1) < m * K); omega
        have hsub_ne : ¬ (g.val - m * τ.validPosList.reverse.length = 0) := by
          change ¬ (m * K + (r + 1) - m * K = 0); omega
        have hg_or : D.gates g = .or ⟨m * K + r, by dsimp [g]; omega⟩
            ⟨(r + 2) * K + (K - 1), by
              have hr2 : r + 3 ≤ m := by omega
              have : (r + 3) * K ≤ m * K := Nat.mul_le_mul_right K hr2
              have hmul : (r + 2) * K + K = (r + 3) * K := by ring
              dsimp [g]; omega⟩ := by
          change dnfGates τ hm_pos terms g = _
          unfold dnfGates dnfOrGate
          simp only [hnot, hsub_ne, ↓reduceDIte]
          have hsub_r : g.val - m * τ.validPosList.reverse.length = r + 1 := by
            change m * K + (r + 1) - m * K = r + 1; omega
          congr 1 <;> apply Fin.ext <;> dsimp only <;> rw [hsub_r]; rfl
        rw [NNFCircuit.evalGate_or (g := g) hg_or, Bool.or_eq_true,
          ih (Nat.lt_of_succ_lt hr), heval_root α ⟨r + 2, by omega⟩]
        constructor
        · rintro (⟨t, ht, h⟩ | h)
          · exact ⟨t, Nat.le_succ_of_le ht, h⟩
          · exact ⟨⟨r + 2, by omega⟩, le_rfl, h⟩
        · rintro ⟨t, ht, h⟩
          rcases Nat.lt_or_eq_of_le ht with hlt | heq
          · exact .inl ⟨t, Nat.lt_succ_iff.mp hlt, h⟩
          · exact .inr (by have ht' : t = ⟨r + 2, by omega⟩ := Fin.ext heq; exact ht' ▸ h)
    refine ⟨D, lam, hcomp, hwidth, fun α ↦ ?_⟩
    rw [Bool.eq_iff_iff, decide_eq_true_iff, NNFCircuit.eval_def]
    by_cases hm1 : m = 1
    · have hout : D.output = ⟨0 * K + (K - 1),
          Nat.lt_of_lt_of_le (hterm_lt ⟨0, hm_pos⟩ ⟨K - 1, Nat.sub_lt hK_pos Nat.zero_lt_one⟩)
            (by rw [hD_num]; omega)⟩ := by
        apply Fin.ext; dsimp [D, N]; rw [hm1]; omega
      rw [hout, heval_root α ⟨0, hm_pos⟩]
      constructor
      · intro h; exact ⟨⟨0, hm_pos⟩, h⟩
      · rintro ⟨t, h⟩
        have ht0 : t = ⟨0, hm_pos⟩ := Fin.ext (by omega)
        exact ht0 ▸ h
    · have hm2 : 2 ≤ m := by omega
      have hout : D.output = ⟨m * K + (m - 2), by rw [hD_num]; omega⟩ := by
        apply Fin.ext; dsimp [D, N]; omega
      rw [hout, heval_or α (m - 2) (by omega)]
      constructor
      · rintro ⟨t, _, h⟩; exact ⟨t, h⟩
      · rintro ⟨t, h⟩; exact ⟨t, by omega, h⟩

/-- If every vertex of `G : SimpleGraph (Fin n)` has degree at most `d`, then
`graphMonotone2DNF G` has complete SDNNF width at most `(2 * d + 1) * n` over every full vtree
`τ` on `Fin n` (for `1 ≤ n`). -/
theorem monotone2DNF_hasCompleteSDNNFWidthLe {n d : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hdeg : ∀ v : Fin n, G.degree v ≤ d)
    (τ : Vtree (Fin n)) (hτ : τ.IsFullOver) :
    HasCompleteSDNNFWidthLe (graphMonotone2DNF G) τ ((2 * d + 1) * n) := by
  let E : Finset (Fin n × Fin n) := Finset.univ.filter fun e ↦ G.Adj e.1 e.2
  have hE_card : E.card ≤ d * n := by
    have hsum : E.card = ∑ u : Fin n, G.degree u := by
      have h1 : E.card = ∑ u : Fin n, (Finset.univ.filter fun v : Fin n ↦ G.Adj u v).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.card_filter]
      rw [h1]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← G.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    rw [hsum]
    calc ∑ u : Fin n, G.degree u ≤ ∑ _u : Fin n, d := Finset.sum_le_sum fun u _ ↦ hdeg u
      _ = n * d := by simp
      _ = d * n := Nat.mul_comm n d
  let eEquiv : Fin E.card ≃ E := (Fintype.equivFinOfCardEq (Fintype.card_coe E)).symm
  let terms : Fin E.card → Finset (Fin n) := fun i ↦ {(eEquiv i).1.1, (eEquiv i).1.2}
  have hfn : ∀ α : Fin n → Bool,
      (∃ t : Fin E.card, ∀ v ∈ terms t, α v = true) ↔
        graphMonotone2DNF G α = true := by
    intro α
    rw [graphMonotone2DNF_eq_true_iff]
    constructor
    · rintro ⟨i, hi⟩
      have hadj : G.Adj (eEquiv i).1.1 (eEquiv i).1.2 := (Finset.mem_filter.mp (eEquiv i).2).2
      exact ⟨(eEquiv i).1.1, (eEquiv i).1.2, hadj, hi _ (by simp [terms]), hi _ (by simp [terms])⟩
    · rintro ⟨u, v, hadj, hu, hv⟩
      have huv : (u, v) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
      refine ⟨eEquiv.symm ⟨(u, v), huv⟩, fun w hw ↦ ?_⟩
      simp only [terms, Equiv.apply_symm_apply, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
  obtain ⟨D, lam, hstr, hw, hev⟩ := hasCompleteSDNNFWidthLe_monotoneDNF τ hτ terms
  refine ⟨D, lam, hstr, hw.trans ?_, fun α ↦ ?_⟩
  · have h1 : 1 ≤ (2 * d + 1) * n := by nlinarith
    have h2 : 2 * E.card ≤ (2 * d + 1) * n := by nlinarith
    exact max_le h1 h2
  · rw [Bool.eq_iff_iff, hev α]
    simp only [decide_eq_true_eq]
    exact hfn α

end MonotoneDNFUpperBound

/-! ### 2. Full Rank of the Disjointness Matrix -/

section DisjointnessRank

/-- The `2^m × 2^m` real disjointness matrix: entry `(a, b)` is `1` if `a` and `b` are disjoint
subsets of `Fin m` and `0` otherwise. -/
def disjMat (m : ℕ) (a b : Fin m → Bool) : ℝ :=
  if ∀ i : Fin m, ¬ (a i = true ∧ b i = true) then 1 else 0

/-- Definitional expansion of `disjMat`. -/
lemma disjMat_def (m : ℕ) (a b : Fin m → Bool) :
    disjMat m a b = if ∀ i : Fin m, ¬ (a i = true ∧ b i = true) then 1 else 0 := by rfl

/-- Explicit inverse of `disjMat m` given by the `m`-fold Kronecker power of
`[[0, 1], [1, -1]]`. -/
def invDisjMat (m : ℕ) (b c : Fin m → Bool) : ℝ :=
  ∏ i : Fin m,
    if b i then (if c i then (-1 : ℝ) else 1)
    else (if c i then 1 else 0)

/-- Definitional expansion of `invDisjMat`. -/
lemma invDisjMat_def (m : ℕ) (b c : Fin m → Bool) :
    invDisjMat m b c =
      ∏ i : Fin m,
        if b i then (if c i then (-1 : ℝ) else 1)
        else (if c i then 1 else 0) := by rfl

private lemma disjMat_eq_prod (m : ℕ) (a b : Fin m → Bool) :
    disjMat m a b = ∏ i : Fin m, (if a i = true ∧ b i = true then (0 : ℝ) else 1) := by
  rw [disjMat_def]
  by_cases h : ∀ i : Fin m, ¬ (a i = true ∧ b i = true)
  · rw [ite_eq_left_iff.mpr fun hne ↦ (hne h).elim]
    symm
    exact Finset.prod_eq_one (M := ℝ) fun i _ ↦ ite_eq_right_iff.mpr fun hc ↦ (h i hc).elim
  · rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim]
    push Not at h
    obtain ⟨i, hi⟩ := h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Matrix product identity `disjMat m * invDisjMat m = I`. -/
theorem sum_disjMat_mul_invDisjMat (m : ℕ) (a c : Fin m → Bool) :
    ∑ b : Fin m → Bool, disjMat m a b * invDisjMat m b c = if a = c then (1 : ℝ) else 0 := by
  let g : Fin m → Bool → ℝ := fun i y ↦
    (if a i = true ∧ y = true then (0 : ℝ) else 1) *
      (if y then (if c i then (-1 : ℝ) else 1) else (if c i then 1 else 0))
  have hterm : ∀ b : Fin m → Bool,
      disjMat m a b * invDisjMat m b c = ∏ i : Fin m, g i (b i) := by
    intro b
    rw [disjMat_eq_prod, invDisjMat_def, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum g]
  have hcoord : ∀ i : Fin m, (∑ y : Bool, g i y) = if a i = c i then (1 : ℝ) else 0 := by
    intro i
    dsimp only [g]
    cases ha : a i <;> cases hc : c i <;> simp
  simp_rw [hcoord]
  by_cases hac : a = c
  · subst hac
    simp
  · simp only [hac, ↓reduceIte]
    have hex : ∃ i : Fin m, a i ≠ c i := by
      by_contra h
      push Not at h
      exact hac (funext h)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The `2^m` columns of `disjMat m` are linearly independent over `ℝ`. -/
theorem disjMatrix_linearIndependent (m : ℕ) :
    LinearIndependent ℝ (fun (b : Fin m → Bool) (a : Fin m → Bool) ↦ disjMat m a b) := by
  rw [Fintype.linearIndependent_iff]
  intro coeff hzero c
  have hsum : ∑ a : Fin m → Bool, invDisjMat m a c *
      (∑ b : Fin m → Bool, coeff b * disjMat m a b) = 0 := by
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have ha := congrFun hzero a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha
    rw [ha, mul_zero]
  have hswap : ∑ a : Fin m → Bool, invDisjMat m a c *
      (∑ b : Fin m → Bool, coeff b * disjMat m a b) = coeff c := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ b : Fin m → Bool,
        ∑ a : Fin m → Bool, invDisjMat m a c * (coeff b * disjMat m a b) =
          coeff b * (if b = c then (1 : ℝ) else 0) := by
      intro b
      calc ∑ a : Fin m → Bool, invDisjMat m a c * (coeff b * disjMat m a b)
          = coeff b * ∑ a : Fin m → Bool, disjMat m b a * invDisjMat m a c := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              have hsym : disjMat m a b = disjMat m b a := by
                simp only [disjMat_def, and_comm]
              rw [hsym]; ring
        _ = coeff b * (if b = c then (1 : ℝ) else 0) := by
              rw [sum_disjMat_mul_invDisjMat]
    simp_rw [hinner]
    simp
  linarith

/-- If a real subspace `W` of `(Fin m → Bool) → ℝ` contains every column of the non-disjointness
indicator matrix, then `2 ^ m ≤ Module.finrank ℝ W + 1`. -/
theorem two_pow_le_finrank_add_one_of_notDisj_mem (m : ℕ)
    (W : Submodule ℝ ((Fin m → Bool) → ℝ))
    (hmem : ∀ b : Fin m → Bool,
      (fun a : Fin m → Bool ↦ if (∃ i : Fin m, a i = true ∧ b i = true) then (1 : ℝ) else 0) ∈
        W) :
    2 ^ m ≤ Module.finrank ℝ W + 1 := by
  let ones : (Fin m → Bool) → ℝ := fun _ ↦ (1 : ℝ)
  let W' : Submodule ℝ ((Fin m → Bool) → ℝ) := W ⊔ Submodule.span ℝ {ones}
  have hcol : ∀ b : Fin m → Bool, (fun a ↦ disjMat m a b) ∈ W' := by
    intro b
    have heq : (fun a ↦ disjMat m a b) =
        ones - (fun a ↦ if (∃ i : Fin m, a i = true ∧ b i = true) then (1 : ℝ) else 0) := by
      funext a
      simp only [disjMat_def, ones, Pi.sub_apply]
      by_cases h : ∃ i : Fin m, a i = true ∧ b i = true
      · simp [h]
      · have hall : ∀ i : Fin m, ¬ (a i = true ∧ b i = true) := fun i hi ↦ h ⟨i, hi⟩
        simp [hall]
    rw [heq]
    exact W'.sub_mem
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton ones)))
      (Submodule.mem_sup_left (hmem b))
  let v : (Fin m → Bool) → W' := fun b ↦ ⟨fun a ↦ disjMat m a b, hcol b⟩
  have hli : LinearIndependent ℝ v := by
    have hcomp : (W'.subtype ∘ v) = fun b a ↦ disjMat m a b := by rfl
    exact LinearIndependent.of_comp W'.subtype (hcomp ▸ disjMatrix_linearIndependent m)
  have hcard_le : Fintype.card (Fin m → Bool) ≤ Module.finrank ℝ W' :=
    hli.fintype_card_le_finrank
  have hpow : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
  have hsup : Module.finrank ℝ W' ≤
      Module.finrank ℝ W + Module.finrank ℝ (Submodule.span ℝ {ones}) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℝ {ones})
    change Module.finrank ℝ W' + Module.finrank ℝ ↥(W ⊓ Submodule.span ℝ {ones}) =
      Module.finrank ℝ W + Module.finrank ℝ (Submodule.span ℝ {ones}) at h
    omega
  have hspan1 : Module.finrank ℝ (Submodule.span ℝ {ones}) ≤ 1 := by
    simpa using finrank_span_le_card ({ones} : Set ((Fin m → Bool) → ℝ))
  omega

end DisjointnessRank

/-! ### 3. Communication-Matrix Rank Upper Bounds for d-SDNNF and Complete OBDD -/

section RankUpperBounds

private lemma prefix_or_fork (p q : List Bool) :
    p <+: q ∨ q <+: p ∨
      ∃ r : List Bool,
        (r ++ [false] <+: p ∧ r ++ [true] <+: q) ∨
        (r ++ [true] <+: p ∧ r ++ [false] <+: q) := by
  induction p generalizing q with
  | nil => exact .inl List.nil_prefix
  | cons a p ih =>
    cases q with
    | nil => exact .inr (.inl List.nil_prefix)
    | cons b q =>
      by_cases hab : a = b
      · subst hab
        rcases ih q with h1 | h2 | ⟨r, h3 | h4⟩
        · exact .inl (List.cons_prefix_cons.mpr ⟨rfl, h1⟩)
        · exact .inr (.inl (List.cons_prefix_cons.mpr ⟨rfl, h2⟩))
        · exact .inr (.inr ⟨a :: r, .inl ⟨List.cons_prefix_cons.mpr ⟨rfl, h3.1⟩,
            List.cons_prefix_cons.mpr ⟨rfl, h3.2⟩⟩⟩)
        · exact .inr (.inr ⟨a :: r, .inr ⟨List.cons_prefix_cons.mpr ⟨rfl, h4.1⟩,
            List.cons_prefix_cons.mpr ⟨rfl, h4.2⟩⟩⟩)
      · refine .inr (.inr ⟨[], ?_⟩)
        cases a <;> cases b
        · exact (hab rfl).elim
        · exact .inl ⟨List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩,
            List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩⟩
        · exact .inr ⟨List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩,
            List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩⟩
        · exact (hab rfl).elim

private lemma isInternalPos_of_child_prefix {V : Type*} {τ : Vtree V} {r p : List Bool} {b : Bool}
    (hp : p ∈ τ.ValidPos) (h1 : r ++ [b] <+: p) : τ.isInternalPos r := by
  have hr : r ++ [b] ∈ τ.ValidPos := Vtree.mem_validPos_of_prefix h1 hp
  rw [Vtree.mem_validPos_iff, Vtree.subtreeAt_append] at hr
  cases hsub : τ.subtreeAt r with
  | none => simp [hsub] at hr
  | some σ =>
    cases σ with
    | leaf v => simp [hsub] at hr
    | node l r' => exact ⟨l, r', hsub⟩

private lemma disjoint_posVars_of_incomparable {V : Type*} {τ : Vtree V} (hτ : τ.IsValid)
    {p q : List Bool} (hp : p ∈ τ.ValidPos) (hq : q ∈ τ.ValidPos)
    (h1 : ¬ p <+: q) (h2 : ¬ q <+: p) :
    Disjoint (τ.posVars p) (τ.posVars q) := by
  rcases prefix_or_fork p q with h | h | ⟨r, ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩⟩
  · exact (h1 h).elim
  · exact (h2 h).elim
  · exact Vtree.disjoint_posVars_of_fork hτ (isInternalPos_of_child_prefix hp hr1) hr1 hr2
  · exact (Vtree.disjoint_posVars_of_fork hτ (isInternalPos_of_child_prefix hq hr2) hr2 hr1).symm

/-- **d-SDNNF row-space dimension bound**: for any d-SDNNF circuit `D` structured by a valid
vtree `τ`, any cut position `t ∈ τ.ValidPos`, and any split input embedding `emb` separating
`τ.posVars t` from its complement, all `b`-slices `fun a ↦ if D.eval (emb a b) then 1 else 0` lie
in a subspace of dimension at most `D.numGates + 1`. -/
theorem dSDNNF_rowSpace_dim_le {V : Type*} {m : ℕ} (D : NNFCircuit V) (τ : Vtree V)
    (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos})
    (hτ : τ.IsValid) (hD : D.IsDSDNNF τ lam)
    (t : List Bool) (ht : t ∈ τ.ValidPos)
    (emb : (Fin m → Bool) → (Fin m → Bool) → (V → Bool))
    (hA : ∀ a b₁ b₂ v, v ∈ τ.posVars t → emb a b₁ v = emb a b₂ v)
    (hB : ∀ a₁ a₂ b v, v ∉ τ.posVars t → emb a₁ b v = emb a₂ b v) :
    ∃ W : Submodule ℝ ((Fin m → Bool) → ℝ),
      Module.finrank ℝ W ≤ D.numGates + 1 ∧
      ∀ b : Fin m → Bool,
        (fun a : Fin m → Bool ↦ if D.eval (emb a b) then (1 : ℝ) else 0) ∈ W := by
  let a₀ : Fin m → Bool := fun _ ↦ false
  let b₀ : Fin m → Bool := fun _ ↦ false
  let gen : Option (Fin D.numGates) → ((Fin m → Bool) → ℝ)
    | none => fun _ ↦ (1 : ℝ)
    | some g => fun a ↦ if D.evalGate (emb a b₀) g then (1 : ℝ) else 0
  let W : Submodule ℝ ((Fin m → Bool) → ℝ) := Submodule.span ℝ (Set.range gen)
  have hfin : Module.finrank ℝ W ≤ D.numGates + 1 := by
    calc Module.finrank ℝ W
        ≤ (Set.range gen).toFinset.card := by
          simpa [W] using finrank_span_le_card (Set.range gen)
      _ ≤ Fintype.card (Option (Fin D.numGates)) := by
          simpa using Finset.card_image_le (s := (Finset.univ : Finset (Option (Fin D.numGates))))
            (f := gen)
      _ = D.numGates + 1 := by simp
  have hconst_mem : ∀ c : ℝ, (fun _ : Fin m → Bool ↦ c) ∈ W := by
    intro c
    have heq : (fun _ : Fin m → Bool ↦ c) = c • gen none := by
      funext a; simp [gen]
    rw [heq]
    exact W.smul_mem c (Submodule.subset_span ⟨none, rfl⟩)
  have hgate : ∀ (k : ℕ) (hk : k < D.numGates) (b : Fin m → Bool),
      (fun a : Fin m → Bool ↦ if D.evalGate (emb a b) ⟨k, hk⟩ then (1 : ℝ) else 0) ∈ W := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk b
      let g : Fin D.numGates := ⟨k, hk⟩
      by_cases hsub : t <+: (lam g).1
      · have hvar : D.subcircuitVars g ⊆ τ.posVars t :=
          (hD.1.1 g).trans (Vtree.posVars_subset_of_prefix hsub)
        have heq : (fun a ↦ if D.evalGate (emb a b) g then (1 : ℝ) else 0) = gen (some g) := by
          funext a
          have hcongr := D.evalGate_congr_on_subcircuitVars g
            (fun v hv ↦ hA a b b₀ v (hvar hv))
          simp [gen, hcongr]
        rw [heq]
        exact Submodule.subset_span ⟨some g, rfl⟩
      · by_cases hanc : (lam g).1 <+: t
        · cases hg : D.gates g with
          | const c =>
            have heq : (fun a ↦ if D.evalGate (emb a b) g then (1 : ℝ) else 0) =
                fun _ ↦ if c then (1 : ℝ) else 0 := by
              funext a; rw [NNFCircuit.evalGate_const hg]
            rw [heq]
            exact hconst_mem _
          | lit v pos =>
            by_cases hv : v ∈ τ.posVars t
            · have heq : (fun a ↦ if D.evalGate (emb a b) g then (1 : ℝ) else 0) =
                  gen (some g) := by
                funext a
                have hcongr : D.evalGate (emb a b) g = D.evalGate (emb a b₀) g :=
                  D.evalGate_congr_on_subcircuitVars g (fun w hw ↦ by
                    rw [NNFCircuit.subcircuitVars_lit hg] at hw
                    exact hA a b b₀ w ((Set.mem_singleton_iff.mp hw) ▸ hv))
                simp [gen, hcongr]
              rw [heq]
              exact Submodule.subset_span ⟨some g, rfl⟩
            · have heq : (fun a ↦ if D.evalGate (emb a b) g then (1 : ℝ) else 0) =
                  fun _ ↦ if D.evalGate (emb a₀ b) g then (1 : ℝ) else 0 := by
                funext a
                have hcongr : D.evalGate (emb a b) g = D.evalGate (emb a₀ b) g :=
                  D.evalGate_congr_on_subcircuitVars g (fun w hw ↦ by
                    rw [NNFCircuit.subcircuitVars_lit hg] at hw
                    exact hB a a₀ b w ((Set.mem_singleton_iff.mp hw) ▸ hv))
                rw [hcongr]
              rw [heq]
              exact hconst_mem _
          | or g₁ g₂ =>
            let g₁' : Fin D.numGates := ⟨g₁.1, Nat.lt_trans g₁.2 hk⟩
            let g₂' : Fin D.numGates := ⟨g₂.1, Nat.lt_trans g₂.2 hk⟩
            have h1 := ih g₁.1 g₁.2 (Nat.lt_trans g₁.2 hk) b
            have h2 := ih g₂.1 g₂.2 (Nat.lt_trans g₂.2 hk) b
            have hsum : (fun a ↦ if D.evalGate (emb a b) g then (1 : ℝ) else 0) =
                (fun a ↦ if D.evalGate (emb a b) g₁' then (1 : ℝ) else 0) +
                (fun a ↦ if D.evalGate (emb a b) g₂' then (1 : ℝ) else 0) := by
              funext a
              have hdet := hD.2 g g₁ g₂ hg (emb a b)
              rw [NNFCircuit.evalGate_or hg]
              change (if (D.evalGate (emb a b) g₁' || D.evalGate (emb a b) g₂')
                  then (1 : ℝ) else 0) =
                (if D.evalGate (emb a b) g₁' then (1 : ℝ) else 0) +
                  (if D.evalGate (emb a b) g₂' then (1 : ℝ) else 0)
              cases h1a : D.evalGate (emb a b) g₁' <;> cases h2a : D.evalGate (emb a b) g₂'
              · simp
              · simp
              · simp
              · exact (hdet ⟨h1a, h2a⟩).elim
            rw [hsum]
            exact W.add_mem h1 h2
          | and g₁ g₂ =>
            let g₁' : Fin D.numGates := ⟨g₁.1, Nat.lt_trans g₁.2 hk⟩
            let g₂' : Fin D.numGates := ⟨g₂.1, Nat.lt_trans g₂.2 hk⟩
            obtain ⟨hint, hdir⟩ := hD.1.2.2 g g₁ g₂ hg
            have hne : (lam g).1 ≠ t := fun heq ↦ hsub (heq ▸ List.prefix_rfl)
            obtain ⟨tail, htail⟩ := hanc
            have htail_ne : tail ≠ [] := fun heq ↦ hne (by simpa [heq] using htail)
            cases htail_cons : tail with
            | nil => exact (htail_ne htail_cons).elim
            | cons d₀ rest =>
              have ht_pref : (lam g).1 ++ [d₀] <+: t :=
                ⟨rest, by rw [← htail, htail_cons]; simp⟩
              have hdisj_or : Disjoint (τ.posVars (lam g₁').1) (τ.posVars t) ∨
                  Disjoint (τ.posVars (lam g₂').1) (τ.posVars t) := by
                cases d₀
                · rcases hdir with ⟨_, hR⟩ | ⟨hR, _⟩
                  · exact .inr (Vtree.disjoint_posVars_of_fork hτ hint ht_pref hR).symm
                  · exact .inl (Vtree.disjoint_posVars_of_fork hτ hint ht_pref hR).symm
                · rcases hdir with ⟨hL, _⟩ | ⟨_, hL⟩
                  · exact .inl (Vtree.disjoint_posVars_of_fork hτ hint hL ht_pref)
                  · exact .inr (Vtree.disjoint_posVars_of_fork hτ hint hL ht_pref)
              rcases hdisj_or with hd1 | hd2
              · have hc1 : ∀ a, D.evalGate (emb a b) g₁' = D.evalGate (emb a₀ b) g₁' := fun a ↦
                  D.evalGate_congr_on_subcircuitVars g₁' fun v hv ↦
                    hB a a₀ b v (Set.disjoint_left.mp hd1 (hD.1.1 g₁' hv))
                cases hval : D.evalGate (emb a₀ b) g₁'
                · have heq : (fun a ↦ if D.evalGate (emb a b) g then (1 : ℝ) else 0) =
                      fun _ ↦ (0 : ℝ) := by
                    funext a
                    rw [NNFCircuit.evalGate_and hg]
                    change (if (D.evalGate (emb a b) g₁' && D.evalGate (emb a b) g₂')
                      then (1 : ℝ) else 0) = 0
                    rw [hc1 a, hval]; simp
                  rw [heq]; exact hconst_mem 0
                · have heq : (fun a ↦ if D.evalGate (emb a b) g then (1 : ℝ) else 0) =
                      fun a ↦ if D.evalGate (emb a b) g₂' then (1 : ℝ) else 0 := by
                    funext a
                    rw [NNFCircuit.evalGate_and hg]
                    change (if (D.evalGate (emb a b) g₁' && D.evalGate (emb a b) g₂')
                      then (1 : ℝ) else 0) = _
                    rw [hc1 a, hval]; simp
                  rw [heq]
                  exact ih g₂.1 g₂.2 (Nat.lt_trans g₂.2 hk) b
              · have hc2 : ∀ a, D.evalGate (emb a b) g₂' = D.evalGate (emb a₀ b) g₂' := fun a ↦
                  D.evalGate_congr_on_subcircuitVars g₂' fun v hv ↦
                    hB a a₀ b v (Set.disjoint_left.mp hd2 (hD.1.1 g₂' hv))
                cases hval : D.evalGate (emb a₀ b) g₂'
                · have heq : (fun a ↦ if D.evalGate (emb a b) g then (1 : ℝ) else 0) =
                      fun _ ↦ (0 : ℝ) := by
                    funext a
                    rw [NNFCircuit.evalGate_and hg]
                    change (if (D.evalGate (emb a b) g₁' && D.evalGate (emb a b) g₂')
                      then (1 : ℝ) else 0) = 0
                    rw [hc2 a, hval]; simp
                  rw [heq]; exact hconst_mem 0
                · have heq : (fun a ↦ if D.evalGate (emb a b) g then (1 : ℝ) else 0) =
                      fun a ↦ if D.evalGate (emb a b) g₁' then (1 : ℝ) else 0 := by
                    funext a
                    rw [NNFCircuit.evalGate_and hg]
                    change (if (D.evalGate (emb a b) g₁' && D.evalGate (emb a b) g₂')
                      then (1 : ℝ) else 0) = _
                    rw [hc2 a, hval]; simp
                  rw [heq]
                  exact ih g₁.1 g₁.2 (Nat.lt_trans g₁.2 hk) b
        · have hdisj := disjoint_posVars_of_incomparable hτ (lam g).2 ht hanc hsub
          have heq : (fun a ↦ if D.evalGate (emb a b) g then (1 : ℝ) else 0) =
              fun _ ↦ if D.evalGate (emb a₀ b) g then (1 : ℝ) else 0 := by
            funext a
            have hcongr := D.evalGate_congr_on_subcircuitVars g fun v hv ↦
              hB a a₀ b v (Set.disjoint_left.mp hdisj (hD.1.1 g hv))
            rw [hcongr]
          rw [heq]
          exact hconst_mem _
  refine ⟨W, hfin, fun b ↦ ?_⟩
  have h := hgate D.output.val D.output.isLt b
  have hout : (⟨D.output.val, D.output.isLt⟩ : Fin D.numGates) = D.output := Fin.eta _ _
  rw [hout] at h
  exact h

/-- Lower bound on the gate count of any d-SDNNF computing a function that embeds `m`-bit
non-disjointness across a vtree cut `t ∈ τ.ValidPos`: `2 ^ m ≤ D.numGates + 2`. -/
theorem two_pow_le_numGates_add_two_of_isDSDNNF {V : Type*} {m : ℕ} (D : NNFCircuit V)
    (τ : Vtree V) (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos})
    (hτ : τ.IsValid) (hD : D.IsDSDNNF τ lam)
    (t : List Bool) (ht : t ∈ τ.ValidPos)
    (emb : (Fin m → Bool) → (Fin m → Bool) → (V → Bool))
    (hA : ∀ a b₁ b₂ v, v ∈ τ.posVars t → emb a b₁ v = emb a b₂ v)
    (hB : ∀ a₁ a₂ b v, v ∉ τ.posVars t → emb a₁ b v = emb a₂ b v)
    (heval : ∀ a b, D.eval (emb a b) = true ↔ ∃ i : Fin m, a i = true ∧ b i = true) :
    2 ^ m ≤ D.numGates + 2 := by
  obtain ⟨W, hW_dim, hW_mem⟩ := dSDNNF_rowSpace_dim_le D τ lam hτ hD t ht emb hA hB
  have hmem' : ∀ b : Fin m → Bool,
      (fun a : Fin m → Bool ↦ if (∃ i : Fin m, a i = true ∧ b i = true) then (1 : ℝ) else 0) ∈
        W := by
    intro b
    have heq : (fun a ↦ if (∃ i : Fin m, a i = true ∧ b i = true) then (1 : ℝ) else 0) =
        (fun a ↦ if D.eval (emb a b) then (1 : ℝ) else 0) := by
      funext a
      by_cases h : D.eval (emb a b) = true
      · simp [h, (heval a b).mp h]
      · simp [h, mt (heval a b).mpr h]
    rw [heq]
    exact hW_mem b
  have hrank := two_pow_le_finrank_add_one_of_notDisj_mem m W hmem'
  omega

private lemma obdd_reachNode_congr {V : Type*} {n : ℕ} {π : Fin n ≃ V}
    (B : CompleteOBDD V π) {α β : V → Bool} (k : Fin (n + 1))
    (h : ∀ j : Fin n, j.val < k.val → α (π j) = β (π j)) :
    B.reachNode α k = B.reachNode β k := by
  induction k using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [CompleteOBDD.reachNode_succ, CompleteOBDD.reachNode_succ]
    have hprev := ih fun i hi ↦ h i (Nat.lt_trans hi (Nat.lt_succ_self _))
    rw [hprev, h j (Nat.lt_succ_self _)]

private lemma obdd_evalFrom_congr {V : Type*} {n : ℕ} {π : Fin n ≃ V}
    (B : CompleteOBDD V π) {α β : V → Bool} :
    ∀ (d : ℕ) (k : Fin (n + 1)), n - k.val = d →
      ∀ (u : OBDDNode B.levelWidth k),
        (∀ j : Fin n, k.val ≤ j.val → α (π j) = β (π j)) →
        B.evalFrom α k u = B.evalFrom β k u := by
  intro d
  induction d with
  | zero =>
    intro k hk u _
    have hkeq : k = Fin.last n := Fin.ext (by have := k.isLt; simp; omega)
    subst hkeq
    simp
  | succ d ih =>
    intro k hk u h
    have hlt : k.val < n := by omega
    let idx : Fin n := ⟨k.val, hlt⟩
    have hkeq : k = idx.castSucc := Fin.ext rfl
    rw [← OBDDNode.ofFin_toFin hlt u]
    have heval_rw : ∀ (γ : V → Bool) (x : Fin (B.levelWidth idx)),
        B.evalFrom γ k (OBDDNode.ofFin hlt x) =
          B.evalFrom γ idx.succ (if γ (π idx) then B.high idx x else B.low idx x) := by
      intro γ x
      cases hkeq
      exact CompleteOBDD.evalFrom_castSucc B γ idx x
    rw [heval_rw α _, heval_rw β _, h idx (by simp [idx])]
    exact ih idx.succ (by simp [idx] at hk ⊢; omega) _ fun j hj ↦
      h j (by simp [idx] at hj; omega)

/-- **Complete OBDD row-space dimension bound**: for any complete `π`-OBDD `B`, any level cut
`k : Fin n`, and any split embedding `emb` separating variables before `k` from variables at or
after `k`, all `b`-slices `fun a ↦ if B.eval (emb a b) then 1 else 0` lie in a subspace of
dimension at most `B.width`. -/
theorem completeOBDD_rowSpace_dim_le {V : Type*} {n m : ℕ} {π : Fin n ≃ V}
    (B : CompleteOBDD V π) (k : Fin n)
    (emb : (Fin m → Bool) → (Fin m → Bool) → (V → Bool))
    (hA : ∀ a b₁ b₂ v, (π.symm v).val < k.val → emb a b₁ v = emb a b₂ v)
    (hB : ∀ a₁ a₂ b v, k.val ≤ (π.symm v).val → emb a₁ b v = emb a₂ b v) :
    ∃ W : Submodule ℝ ((Fin m → Bool) → ℝ),
      Module.finrank ℝ W ≤ B.width ∧
      ∀ b : Fin m → Bool,
        (fun a : Fin m → Bool ↦ if B.eval (emb a b) then (1 : ℝ) else 0) ∈ W := by
  let a₀ : Fin m → Bool := fun _ ↦ false
  let b₀ : Fin m → Bool := fun _ ↦ false
  let φ : (Fin m → Bool) → Fin (B.levelWidth k) :=
    fun a ↦ (B.reachNode (emb a b₀) k.castSucc).toFin k.isLt
  let gen : Fin (B.levelWidth k) → ((Fin m → Bool) → ℝ) :=
    fun u a ↦ if φ a = u then (1 : ℝ) else 0
  let W : Submodule ℝ ((Fin m → Bool) → ℝ) := Submodule.span ℝ (Set.range gen)
  have hW_dim : Module.finrank ℝ W ≤ B.width := by
    calc Module.finrank ℝ W
        ≤ (Set.range gen).toFinset.card := by
          simpa [W] using finrank_span_le_card (Set.range gen)
      _ ≤ Fintype.card (Fin (B.levelWidth k)) := by
          simpa using Finset.card_image_le
            (s := (Finset.univ : Finset (Fin (B.levelWidth k)))) (f := gen)
      _ = B.levelWidth k := Fintype.card_fin _
      _ ≤ B.width := B.levelWidth_le_width k
  refine ⟨W, hW_dim, fun b ↦ ?_⟩
  have hdecomp :
      (fun a : Fin m → Bool ↦ if B.eval (emb a b) then (1 : ℝ) else 0) =
      ∑ u : Fin (B.levelWidth k),
        (if B.evalFrom (emb a₀ b) k.castSucc (OBDDNode.ofFin k.isLt u) then (1 : ℝ) else 0) •
          gen u := by
    funext a
    have hreach : B.reachNode (emb a b) k.castSucc = B.reachNode (emb a b₀) k.castSucc :=
      obdd_reachNode_congr B k.castSucc fun j hj ↦ hA a b b₀ (π j) (by simpa using hj)
    have heval_eq : B.eval (emb a b) =
        B.evalFrom (emb a₀ b) k.castSucc (OBDDNode.ofFin k.isLt (φ a)) := by
      rw [B.eval_eq_evalFrom_reachNode (emb a b) k.castSucc, hreach]
      have hcongr := obdd_evalFrom_congr B (n - k.castSucc.val) k.castSucc rfl
        (B.reachNode (emb a b₀) k.castSucc)
        fun j hj ↦ hB a a₀ b (π j) (by simpa using hj)
      rw [hcongr]
      exact congrArg (B.evalFrom (emb a₀ b) k.castSucc) (OBDDNode.ofFin_toFin k.isLt _).symm
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gen, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, heval_eq]
  rw [hdecomp]
  exact W.sum_mem fun u _ ↦ W.smul_mem _ (Submodule.subset_span ⟨u, rfl⟩)

/-- Lower bound on the width of any complete `π`-OBDD computing a function that embeds `m`-bit
non-disjointness across a level cut `k : Fin n`: `2 ^ m ≤ B.width + 1`. -/
theorem two_pow_le_obddWidth_add_one {V : Type*} {n m : ℕ} {π : Fin n ≃ V}
    (B : CompleteOBDD V π) (k : Fin n)
    (emb : (Fin m → Bool) → (Fin m → Bool) → (V → Bool))
    (hA : ∀ a b₁ b₂ v, (π.symm v).val < k.val → emb a b₁ v = emb a b₂ v)
    (hB : ∀ a₁ a₂ b v, k.val ≤ (π.symm v).val → emb a₁ b v = emb a₂ b v)
    (heval : ∀ a b, B.eval (emb a b) = true ↔ ∃ i : Fin m, a i = true ∧ b i = true) :
    2 ^ m ≤ B.width + 1 := by
  obtain ⟨W, hW_dim, hW_mem⟩ := completeOBDD_rowSpace_dim_le B k emb hA hB
  have hmem' : ∀ b : Fin m → Bool,
      (fun a : Fin m → Bool ↦ if (∃ i : Fin m, a i = true ∧ b i = true) then (1 : ℝ) else 0) ∈
        W := by
    intro b
    have heq : (fun a ↦ if (∃ i : Fin m, a i = true ∧ b i = true) then (1 : ℝ) else 0) =
        (fun a ↦ if B.eval (emb a b) then (1 : ℝ) else 0) := by
      funext a
      by_cases h : B.eval (emb a b) = true
      · simp [h, (heval a b).mp h]
      · simp [h, mt (heval a b).mpr h]
    rw [heq]
    exact hW_mem b
  have hrank := two_pow_le_finrank_add_one_of_notDisj_mem m W hmem'
  omega

end RankUpperBounds

/-! ### 4. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Concrete witness on `K₂` (`⊤ : SimpleGraph (Fin 2)`): `graphMonotone2DNF ⊤` computes
`α 0 && α 1` and admits a complete SDNNF of width at most `6` over `.node (.leaf 0) (.leaf 1)`. -/
theorem graphMonotone2DNF_top_fin2_witness :
    (∀ α : Fin 2 → Bool, graphMonotone2DNF (⊤ : SimpleGraph (Fin 2)) α = (α 0 && α 1)) ∧
    HasCompleteSDNNFWidthLe (graphMonotone2DNF (⊤ : SimpleGraph (Fin 2)))
      (.node (.leaf 0) (.leaf 1)) 6 := by
  refine ⟨fun α ↦ ?_, ?_⟩
  · rw [Bool.eq_iff_iff, graphMonotone2DNF_eq_true_iff, Bool.and_eq_true]
    constructor
    · rintro ⟨u, v, huv, hu, hv⟩
      fin_cases u <;> fin_cases v
      · exact (huv rfl).elim
      · exact ⟨hu, hv⟩
      · exact ⟨hv, hu⟩
      · exact (huv rfl).elim
    · rintro ⟨h0, h1⟩
      exact ⟨0, 1, by decide, h0, h1⟩
  · have hfull : (Vtree.node (.leaf (0 : Fin 2)) (.leaf 1)).IsFullOver :=
      ⟨by decide, fun v ↦ by fin_cases v <;> simp⟩
    have hdeg : ∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree v ≤ 1 := fun v ↦ by
      fin_cases v <;> decide
    exact monotone2DNF_hasCompleteSDNNFWidthLe (by decide) (⊤ : SimpleGraph (Fin 2))
      hdeg (.node (.leaf 0) (.leaf 1)) hfull

/-- Concrete witness for the `2 × 2` disjointness matrix inverse identity and linear independence
for `m = 2`. -/
theorem disjMat_fin2_witness :
    (∑ b : Fin 2 → Bool, disjMat 2 ![true, false] b * invDisjMat 2 b ![true, false] = 1) ∧
    (∑ b : Fin 2 → Bool, disjMat 2 ![true, false] b * invDisjMat 2 b ![false, true] = 0) ∧
    LinearIndependent ℝ (fun (b : Fin 2 → Bool) (a : Fin 2 → Bool) ↦ disjMat 2 a b) := by
  refine ⟨?_, ?_, disjMatrix_linearIndependent 2⟩
  · rw [sum_disjMat_mul_invDisjMat]; simp
  · rw [sum_disjMat_mul_invDisjMat]; simp

end Witnesses

end Papers.arxiv_2502_00434
