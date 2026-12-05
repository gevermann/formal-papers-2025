module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kévin Perrot, Sylvain Sené, Léah Tapin,
   "Creation of fixed points in block-parallel Boolean automata networks", arXiv:2505.15499,
   https://arxiv.org/abs/2505.15499. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15499.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith

/-!
# Counting Fixed Points on In-Degree-One Boolean Automata Networks

This module formalizes Subsection 4.2 (`ss:count`) of K. Perrot, S. Sené, and L. Tapin, *Creation
of fixed points in block-parallel Boolean automata networks* (`arXiv:2505.15499`), proving
Theorems `theorem:indegree_one` and `theorem:cyclefp`, along with functional-digraph tracking
machinery for parallelizations of positive in-degree-one BANs.

## Main definitions

- `Papers.arxiv_2505_15499.funcDigraph`: the functional digraph on `Fin n` with arcs `p v → v`.
- `Papers.arxiv_2505_15499.substepPred`: substep predecessor tracking for a positive
  in-degree-one BAN under a block-parallel schedule.

## Main results

- `hasInDegreeOne_iff_exists_xor`: a BAN has in-degree-one interaction graph iff every local
  function is of the form `x_j` or `¬x_j`.
- `hasInDegreeOne_and_positive_iff`: a BAN has in-degree one and only positive arcs iff every
  local function is of the form `f_i(x) = x_j`.
- `hasInDegreeOne_blockParDynamics` (`theorem:indegree_one`): block-parallel parallelization
  preserves in-degree one.
- `cycleCount_eq_componentCount_of_inDegreeOne` and `card_fixedPoints_eq_two_pow_cycleCount`
  (`theorem:cyclefp`): a positive in-degree-one BAN has `2^c` fixed points, where `c` is the
  number of directed cycles in `G_f`, which equals the number of weakly connected components.
- `cycleCount_funcDigraph_of_idempotent`: for an idempotent predecessor map `p ∘ p = p`, the
  number of directed cycles equals `Nat.card (Function.fixedPoints p)`.
-/

public section

namespace Papers.arxiv_2505_15499

/-! ### Characterization of in-degree-one Boolean automata networks -/

private lemma eq_of_not_essential_ne {n : ℕ} (g : Config n → Bool) (j : Fin n)
    (hnon : ∀ k : Fin n, k ≠ j → ∀ x : Config n, g (Function.update x k (!x k)) = g x)
    {x y : Config n} (hj : x j = y j) :
    g x = g y := by
  suffices ∀ (m : ℕ) (x : Config n),
      (Finset.univ.filter fun k : Fin n ↦ x k ≠ y k).card = m → x j = y j → g x = g y from
    this _ x rfl hj
  intro m
  induction m with
  | zero =>
    intro x hcard _
    have hxy : x = y := funext fun k ↦ by
      by_contra hne
      have hmem : k ∈ Finset.univ.filter fun k : Fin n ↦ x k ≠ y k := by simp [hne]
      rw [Finset.card_eq_zero.mp hcard] at hmem
      simp at hmem
    rw [hxy]
  | succ m ih =>
    intro x hcard hxj
    have hpos : 0 < (Finset.univ.filter fun k : Fin n ↦ x k ≠ y k).card := by omega
    obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hkj : k ≠ j := fun h ↦ hk (h ▸ hxj)
    let x' : Config n := Function.update x k (!x k)
    have hx'k : x' k = y k := by
      simp only [x', Function.update_self]
      cases h1 : x k <;> cases h2 : y k <;> simp_all
    have hset : (Finset.univ.filter fun r : Fin n ↦ x' r ≠ y r) =
        (Finset.univ.filter fun r : Fin n ↦ x r ≠ y r).erase k := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hr : r = k
      · subst hr
        simp [hx'k]
      · simp [x', hr]
    have hcard' : (Finset.univ.filter fun r : Fin n ↦ x' r ≠ y r).card = m := by
      rw [hset, Finset.card_erase_of_mem (by simp [hk]), hcard]
      omega
    have hx'j : x' j = y j := by
      simp [x', Function.update_of_ne hkj.symm, hxj]
    calc
      g x = g x' := (hnon k hkj x).symm
      _ = g y := ih x' hcard' hx'j

/-- A BAN `f` has interaction graph of in-degree one iff every local function `f_i` is either a
projection `x_j` or a negated projection `¬x_j`, written uniformly as `xor b (x j)`. -/
theorem hasInDegreeOne_iff_exists_xor {n : ℕ} (f : BAN n) :
    HasInDegreeOne (interactionGraph f) ↔
      ∀ i : Fin n, ∃ (j : Fin n) (b : Bool), ∀ x : Config n, f x i = xor b (x j) := by
  rw [hasInDegreeOne_iff_existsUnique]
  constructor
  · intro h i
    obtain ⟨j, hj_adj, hj_uniq⟩ := h i
    have hnon : ∀ k : Fin n, k ≠ j → ∀ x : Config n, f (Function.update x k (!x k)) i = f x i := by
      intro k hkj x
      by_contra hne
      have hadj : (interactionGraph f).Adj k i :=
        (interactionGraph_adj_iff f k i).mpr ⟨x, Ne.symm hne⟩
      exact hkj (hj_uniq k hadj)
    have hdep : ∀ x y : Config n, x j = y j → f x i = f y i :=
      fun x y hxy ↦ eq_of_not_essential_ne (fun z ↦ f z i) j hnon hxy
    let b₀ : Bool := f (fun _ ↦ false) i
    let b₁ : Bool := f (fun _ ↦ true) i
    have hbne : b₀ ≠ b₁ := by
      intro hbeq
      obtain ⟨x, hx⟩ := (interactionGraph_adj_iff f j i).mp hj_adj
      apply hx
      cases hxj : x j
      · have h1 : f x i = b₀ := hdep x (fun _ ↦ false) hxj
        have h2 : f (Function.update x j (!x j)) i = b₁ :=
          hdep _ (fun _ ↦ true) (by simp [hxj])
        rw [h1, ← hxj, h2, hbeq]
      · have h1 : f x i = b₁ := hdep x (fun _ ↦ true) hxj
        have h2 : f (Function.update x j (!x j)) i = b₀ :=
          hdep _ (fun _ ↦ false) (by simp [hxj])
        rw [h1, ← hxj, h2, hbeq]
    refine ⟨j, b₀, fun x ↦ ?_⟩
    cases hxj : x j
    · simpa [b₀] using hdep x (fun _ ↦ false) hxj
    · have h1 : f x i = b₁ := hdep x (fun _ ↦ true) hxj
      rw [h1]
      cases hb₀ : b₀ <;> cases hb₁ : b₁ <;> simp_all
  · intro h i
    obtain ⟨j, b, hfi⟩ := h i
    refine ⟨j, ?_, fun k hk ↦ ?_⟩
    · dsimp only
      rw [interactionGraph_adj_iff]
      refine ⟨fun _ ↦ false, ?_⟩
      simp only [hfi, Function.update_self, Bool.not_false]
      cases b <;> decide
    · dsimp only at hk
      rw [interactionGraph_adj_iff] at hk
      obtain ⟨x, hx⟩ := hk
      by_contra hkj
      apply hx
      rw [hfi, hfi, Function.update_of_ne (Ne.symm hkj)]

/-- A BAN `f` has interaction graph of in-degree one with only positive arcs iff every local
function is a positive copy `f_i(x) = x_j` for some `j`. -/
theorem hasInDegreeOne_and_positive_iff {n : ℕ} (f : BAN n) :
    HasInDegreeOne (interactionGraph f) ∧ HasOnlyPositiveArcs f ↔
      ∀ i : Fin n, ∃ j : Fin n, ∀ x : Config n, f x i = x j := by
  constructor
  · rintro ⟨hind, hpos⟩ i
    obtain ⟨j, b, hfi⟩ := (hasInDegreeOne_iff_exists_xor f).mp hind i
    have hadj : (interactionGraph f).Adj j i := by
      rw [interactionGraph_adj_iff]
      refine ⟨fun _ ↦ false, ?_⟩
      simp only [hfi, Function.update_self, Bool.not_false]
      cases b <;> decide
    have hle := (isPositiveArc_iff f j i).mp ((hasOnlyPositiveArcs_iff f).mp hpos j i hadj)
      (fun _ ↦ false)
    simp only [hfi, Function.update_self] at hle
    cases b
    · exact ⟨j, fun x ↦ by simpa using hfi x⟩
    · exact absurd hle (by decide)
  · intro h
    refine ⟨(hasInDegreeOne_iff_exists_xor f).mpr fun i ↦ ?_, ?_⟩
    · obtain ⟨j, hfi⟩ := h i
      exact ⟨j, false, fun x ↦ by simpa using hfi x⟩
    · rw [hasOnlyPositiveArcs_iff]
      intro i j hadj
      obtain ⟨k, hfj⟩ := h j
      have hik : i = k := by
        obtain ⟨x, hx⟩ := (interactionGraph_adj_iff f i j).mp hadj
        by_contra hne
        apply hx
        rw [hfj, hfj, Function.update_of_ne (Ne.symm hne)]
      subst hik
      rw [isPositiveArc_iff]
      intro x
      simp [hfj]

/-! ### Preservation of in-degree one (Theorem `theorem:indegree_one`) -/

private lemma hasInDegreeOne_blockUpdate_comp {n : ℕ} {f g : BAN n} (W : Finset (Fin n))
    (hf : HasInDegreeOne (interactionGraph f)) (hg : HasInDegreeOne (interactionGraph g)) :
    HasInDegreeOne (interactionGraph (fun x ↦ blockUpdate f W (g x))) := by
  rw [hasInDegreeOne_iff_exists_xor] at hf hg ⊢
  intro i
  by_cases hi : i ∈ W
  · obtain ⟨j, b₁, hfi⟩ := hf i
    obtain ⟨k, b₂, hgj⟩ := hg j
    refine ⟨k, xor b₁ b₂, fun x ↦ ?_⟩
    rw [blockUpdate_apply_of_mem f (g x) hi, hfi, hgj, Bool.xor_assoc]
  · obtain ⟨k, b, hgi⟩ := hg i
    refine ⟨k, b, fun x ↦ ?_⟩
    rw [blockUpdate_apply_of_notMem f (g x) hi, hgi]

/-- At every substep `t`, the substep parallelization `f_{\{μ\}}^{(t)}` of an in-degree-one BAN
has an interaction graph of in-degree one. -/
theorem hasInDegreeOne_blockParSubstep {n : ℕ} {f : BAN n}
    (hf : HasInDegreeOne (interactionGraph f)) (μ : BlockParallelSchedule n) (t : ℕ) :
    HasInDegreeOne (interactionGraph (blockParSubstep f μ t)) := by
  induction t with
  | zero =>
    rw [hasInDegreeOne_iff_exists_xor]
    exact fun i ↦ ⟨i, false, fun x ↦ by simp⟩
  | succ t ih =>
    have heq : blockParSubstep f μ (t + 1) =
        fun x ↦ blockUpdate f (μ.substepBlock t) (blockParSubstep f μ t x) :=
      funext fun x ↦ blockParSubstep_succ f μ t x
    rw [heq]
    exact hasInDegreeOne_blockUpdate_comp (μ.substepBlock t) hf ih

/-- **Theorem 2 (`theorem:indegree_one`)**: If a BAN `f` of size `n` has an interaction graph `G_f`
of in-degree one, then for any block-parallel update schedule `μ ∈ BP_n`, the parallelization
`G_{f_{\{μ\}}}` also has in-degree one. -/
theorem hasInDegreeOne_blockParDynamics {n : ℕ} {f : BAN n}
    (hf : HasInDegreeOne (interactionGraph f)) (μ : BlockParallelSchedule n) :
    HasInDegreeOne (interactionGraph (blockParDynamics f μ)) := by
  rw [blockParDynamics_eq_substep]
  exact hasInDegreeOne_blockParSubstep hf μ μ.numSubsteps

/-- Substep predecessor map tracking which initial coordinate determines each automaton after `t`
substeps of a positive in-degree-one BAN with predecessor map `pred`. -/
def substepPred {n : ℕ} (pred : Fin n → Fin n) (μ : BlockParallelSchedule n) :
    ℕ → Fin n → Fin n
  | 0 => id
  | t + 1 => fun i ↦ if i ∈ μ.substepBlock t then substepPred pred μ t (pred i)
      else substepPred pred μ t i

@[simp]
theorem substepPred_zero {n : ℕ} (pred : Fin n → Fin n) (μ : BlockParallelSchedule n) (i : Fin n) :
    substepPred pred μ 0 i = i := by
  rfl

/-- At substep `t`, an updated automaton copies the current predecessor of `pred i`. -/
theorem substepPred_succ_of_mem {n : ℕ} (pred : Fin n → Fin n) (μ : BlockParallelSchedule n)
    {t : ℕ} {i : Fin n} (hi : i ∈ μ.substepBlock t) :
    substepPred pred μ (t + 1) i = substepPred pred μ t (pred i) := by
  simp [substepPred, hi]

/-- At substep `t`, an automaton not in `μ.substepBlock t` retains its predecessor index. -/
theorem substepPred_succ_of_notMem {n : ℕ} (pred : Fin n → Fin n) (μ : BlockParallelSchedule n)
    {t : ℕ} {i : Fin n} (hi : i ∉ μ.substepBlock t) :
    substepPred pred μ (t + 1) i = substepPred pred μ t i := by
  simp [substepPred, hi]

/-- Persistence lemma: if automaton `i` is not updated at any substep `s` with `t₁ ≤ s < t₂`, then
`substepPred pred μ t₂ i = substepPred pred μ t₁ i`. -/
theorem substepPred_eq_of_notMem_Ico {n : ℕ} (pred : Fin n → Fin n) (μ : BlockParallelSchedule n)
    {i : Fin n} {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (hnot : ∀ s, t₁ ≤ s → s < t₂ → i ∉ μ.substepBlock s) :
    substepPred pred μ t₂ i = substepPred pred μ t₁ i := by
  induction t₂ with
  | zero =>
    have h0 : t₁ = 0 := Nat.eq_zero_of_le_zero hle
    subst h0
    rfl
  | succ t₂ ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hle' : t₁ ≤ t₂ := Nat.lt_succ_iff.mp hlt
      rw [substepPred_succ_of_notMem pred μ (hnot t₂ hle' (Nat.lt_succ_self t₂))]
      exact ih hle' (fun s hs₁ hs₂ ↦ hnot s hs₁ (Nat.lt_succ_of_lt hs₂))

private lemma mod_ne_of_between {m r q s : ℕ}
    (hlo : q * m + r < s) (hhi : s < (q + 1) * m + r) :
    s % m ≠ r := by
  intro hmod
  have hdiv := Nat.div_add_mod s m
  rw [hmod] at hdiv
  have h1 : q * m < m * (s / m) := by omega
  have h2 : m * (s / m) < (q + 1) * m := by omega
  have hq1 : q < s / m := by nlinarith
  have hq2 : s / m < q + 1 := by nlinarith
  omega

/-- If automaton `i` is updated periodically at substeps `t ≡ r (mod m)` (`r < m`), then
`substepPred` at `i` is constant on the interval `(q * m + r, (q + 1) * m + r]`. -/
theorem substepPred_eq_of_window {n : ℕ} (pred : Fin n → Fin n)
    (μ : BlockParallelSchedule n) {i : Fin n} {m r q a b : ℕ}
    (hupd : ∀ t : ℕ, i ∈ μ.substepBlock t ↔ t % m = r)
    (ha₁ : q * m + r < a) (ha₂ : a ≤ (q + 1) * m + r)
    (hb₁ : q * m + r < b) (hb₂ : b ≤ (q + 1) * m + r) :
    substepPred pred μ a i = substepPred pred μ b i := by
  rcases le_total a b with hab | hba
  · exact (substepPred_eq_of_notMem_Ico pred μ hab fun s hs₁ hs₂ ↦ by
      rw [hupd]
      exact mod_ne_of_between (q := q) (by omega) (by omega)).symm
  · exact substepPred_eq_of_notMem_Ico pred μ hba fun s hs₁ hs₂ ↦ by
      rw [hupd]
      exact mod_ne_of_between (q := q) (by omega) (by omega)

/-- Before its first update at substep `r`, `substepPred` at `i` is constant on `[0, r]`. -/
theorem substepPred_eq_of_le_pos {n : ℕ} (pred : Fin n → Fin n)
    (μ : BlockParallelSchedule n) {i : Fin n} {m r a b : ℕ} (hr : r < m)
    (hupd : ∀ t : ℕ, i ∈ μ.substepBlock t ↔ t % m = r)
    (ha : a ≤ r) (hb : b ≤ r) :
    substepPred pred μ a i = substepPred pred μ b i := by
  rcases le_total a b with hab | hba
  · exact (substepPred_eq_of_notMem_Ico pred μ hab fun s hs₁ hs₂ ↦ by
      rw [hupd, Nat.mod_eq_of_lt (by omega)]
      omega).symm
  · exact substepPred_eq_of_notMem_Ico pred μ hba fun s hs₁ hs₂ ↦ by
      rw [hupd, Nat.mod_eq_of_lt (by omega)]
      omega

/-- Unified periodic window persistence: if `t` lies in the `q`-th persistence window of an
automaton updated at `s ≡ r (mod m)`, then `substepPred pred μ t i = substepPred pred μ (q * m) i`.
-/
theorem substepPred_eq_mul_of_window {n : ℕ} (pred : Fin n → Fin n)
    (μ : BlockParallelSchedule n) {i : Fin n} {m r q t : ℕ} (hr : r < m)
    (hupd : ∀ s : ℕ, i ∈ μ.substepBlock s ↔ s % m = r)
    (ht : (q = 0 ∧ t ≤ r) ∨ (0 < q ∧ (q - 1) * m + r < t ∧ t ≤ q * m + r)) :
    substepPred pred μ t i = substepPred pred μ (q * m) i := by
  rcases ht with ⟨rfl, htr⟩ | ⟨hq, hlo, hhi⟩
  · simp only [Nat.zero_mul]
    exact substepPred_eq_of_le_pos pred μ hr hupd htr (Nat.zero_le r)
  · rcases q with _ | q'
    · omega
    · simp only [Nat.add_sub_cancel] at hlo
      exact substepPred_eq_of_window (q := q') pred μ hupd hlo hhi (by nlinarith) (by nlinarith)

/-- One full period of length `m`: if `i` is updated at `t ≡ r (mod m)` (`r < m`), then after
`(q + 1) * m` substeps its predecessor equals the predecessor of `pred i` at `q * m + r`. -/
theorem substepPred_cycle_succ {n : ℕ} (pred : Fin n → Fin n)
    (μ : BlockParallelSchedule n) {i : Fin n} {m r : ℕ} (hr : r < m)
    (hupd : ∀ t : ℕ, i ∈ μ.substepBlock t ↔ t % m = r) (q : ℕ) :
    substepPred pred μ ((q + 1) * m) i = substepPred pred μ (q * m + r) (pred i) := by
  have h1 : substepPred pred μ ((q + 1) * m) i = substepPred pred μ (q * m + r + 1) i :=
    substepPred_eq_of_window (q := q) pred μ hupd
      (by nlinarith) (by nlinarith) (by omega) (by nlinarith)
  have hmem : i ∈ μ.substepBlock (q * m + r) := by
    rw [hupd, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  rw [h1, substepPred_succ_of_mem pred μ hmem]

/-- For a positive in-degree-one BAN `f` with `f x i = x (pred i)`, the `t`-th substep
parallelization satisfies `f_{\{μ\}}^{(t)}(x)_i = x_{substepPred pred μ t i}`. -/
theorem blockParSubstep_eq_substepPred {n : ℕ} {f : BAN n} {pred : Fin n → Fin n}
    (hf : ∀ x i, f x i = x (pred i)) (μ : BlockParallelSchedule n) (t : ℕ)
    (x : Config n) (i : Fin n) :
    blockParSubstep f μ t x i = x (substepPred pred μ t i) := by
  induction t generalizing i with
  | zero => simp [blockParSubstep_zero, substepPred_zero]
  | succ t ih =>
    rw [blockParSubstep_succ]
    by_cases hi : i ∈ μ.substepBlock t
    · rw [blockUpdate_apply_of_mem f _ hi, substepPred_succ_of_mem pred μ hi, hf, ih (pred i)]
    · rw [blockUpdate_apply_of_notMem f _ hi, substepPred_succ_of_notMem pred μ hi, ih i]

/-- If `f` has in-degree one and only positive arcs, then so does `f_{\{μ\}}` for every
`μ ∈ BP_n`. -/
theorem hasInDegreeOne_and_positive_blockParDynamics {n : ℕ} {f : BAN n}
    (hind : HasInDegreeOne (interactionGraph f)) (hpos : HasOnlyPositiveArcs f)
    (μ : BlockParallelSchedule n) :
    HasInDegreeOne (interactionGraph (blockParDynamics f μ)) ∧
      HasOnlyPositiveArcs (blockParDynamics f μ) := by
  have hcopy := (hasInDegreeOne_and_positive_iff f).mp ⟨hind, hpos⟩
  choose pred hpred using hcopy
  rw [hasInDegreeOne_and_positive_iff]
  intro i
  refine ⟨substepPred pred μ μ.numSubsteps i, fun x ↦ ?_⟩
  rw [blockParDynamics_eq_substep]
  exact blockParSubstep_eq_substepPred (fun y j ↦ hpred j y) μ μ.numSubsteps x i

/-! ### Functional digraphs, directed cycles, and components (Theorem `theorem:cyclefp`) -/

/-- The functional digraph associated with a predecessor map `p : Fin n → Fin n`, having an arc
`u → v` iff `u = p v`. -/
def funcDigraph {n : ℕ} (p : Fin n → Fin n) : Digraph (Fin n) where
  Adj u v := u = p v

/-- Characterization of adjacency in `funcDigraph p`. -/
theorem funcDigraph_adj_iff {n : ℕ} (p : Fin n → Fin n) (u v : Fin n) :
    (funcDigraph p).Adj u v ↔ u = p v := by
  rfl

/-- If `f x i = x (p i)` for all `x` and `i`, then `interactionGraph f = funcDigraph p`. -/
theorem interactionGraph_eq_funcDigraph {n : ℕ} {f : BAN n} {p : Fin n → Fin n}
    (hf : ∀ x i, f x i = x (p i)) :
    interactionGraph f = funcDigraph p := by
  ext u v
  rw [interactionGraph_adj_iff, funcDigraph_adj_iff]
  constructor
  · rintro ⟨x, hx⟩
    by_contra hne
    apply hx
    rw [hf, hf, Function.update_of_ne (Ne.symm hne)]
  · rintro rfl
    refine ⟨fun _ ↦ false, ?_⟩
    simp [hf]

private lemma reachable_iterate {n : ℕ} (p : Fin n → Fin n) (u : Fin n) (k : ℕ) :
    (funcDigraph p).toSimpleGraphInclusive.Reachable u (p^[k] u) := by
  induction k with
  | zero => exact SimpleGraph.Reachable.refl u
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : p (p^[k] u) = p^[k] u
    · rw [h]
      exact ih
    · have hadj : (funcDigraph p).toSimpleGraphInclusive.Adj (p^[k] u) (p (p^[k] u)) :=
        ⟨Ne.symm h, Or.inr rfl⟩
      exact ih.trans hadj.reachable

private lemma reachable_funcDigraph_iff {n : ℕ} (p : Fin n → Fin n) (u v : Fin n) :
    (funcDigraph p).toSimpleGraphInclusive.Reachable u v ↔ ∃ a b : ℕ, p^[a] u = p^[b] v := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact ⟨0, 0, rfl⟩
    | @cons x y z hxy _ ih =>
      obtain ⟨a, b, hab⟩ := ih
      rcases hxy.2 with h1 | h2
      · change x = p y at h1
        cases a with
        | zero =>
          refine ⟨0, b + 1, ?_⟩
          simp only [Function.iterate_zero_apply] at hab ⊢
          rw [Function.iterate_succ_apply', ← hab, h1]
        | succ a' =>
          refine ⟨a', b, ?_⟩
          rw [h1, ← Function.iterate_succ_apply, hab]
      · change y = p x at h2
        refine ⟨a + 1, b, ?_⟩
        rw [Function.iterate_succ_apply, ← h2, hab]
  · rintro ⟨a, b, hab⟩
    exact (reachable_iterate p u a).trans (hab ▸ (reachable_iterate p v b).symm)

private lemma exists_periodic_iterate {n : ℕ} (p : Fin n → Fin n) (u : Fin n) :
    ∃ a : ℕ, p^[a] u ∈ Function.periodicPts p := by
  obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ p^[k] u)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨a, b - a, Nat.sub_pos_of_lt hlt, ?_⟩
    change p^[b - a] (p^[a] u) = p^[a] u
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), hab]
  · refine ⟨b, a - b, Nat.sub_pos_of_lt hgt, ?_⟩
    change p^[a - b] (p^[b] u) = p^[b] u
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hgt), hab.symm]

private lemma chain_reverse_iff {α : Type*} (r : α → α → Prop) (c : Cycle α) :
    Cycle.Chain (fun a b ↦ r b a) c.reverse ↔ Cycle.Chain r c := by
  induction c using Quotient.inductionOn' with | _ l
  rcases l with _ | ⟨a, l⟩
  · simp
  · change Cycle.Chain (fun x y ↦ r y x) (List.reverse (a :: l) : Cycle α) ↔
      Cycle.Chain r ((a :: l : List α) : Cycle α)
    rw [List.reverse_cons, ← Cycle.coe_cons_eq_coe_append, Cycle.chain_coe_cons,
      Cycle.chain_coe_cons]
    have hrev : a :: (l.reverse ++ [a]) = (a :: (l ++ [a])).reverse := by
      simp
    rw [hrev, List.isChain_reverse]

private lemma list_eq_map_range_of_chain_func {n : ℕ} (p : Fin n → Fin n)
    {v : Fin n} {t : List (Fin n)} (hchain : List.IsChain (fun a b ↦ p a = b) (v :: (t ++ [v]))) :
    (∀ (k : ℕ) (hk : k < (v :: t).length), (v :: t)[k]'hk = p^[k] v) ∧
      p^[(v :: t).length] v = v := by
  have hstep : ∀ (k : ℕ) (hk : k < t.length + 1),
      (v :: (t ++ [v]))[k]'(by simp; omega) = p^[k] v := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hrel := List.isChain_iff_getElem.mp hchain k (by simp; omega)
      rw [← hrel, ih (Nat.lt_of_succ_lt hk), Function.iterate_succ_apply']
  constructor
  · intro k hk
    rcases k with _ | k'
    · simp
    · have hk' : k' < t.length := by simpa using hk
      have h1 := hstep (k' + 1) (by omega)
      simp only [List.getElem_cons_succ] at h1 ⊢
      rwa [List.getElem_append_left hk'] at h1
  · have hrel := List.isChain_iff_getElem.mp hchain t.length (by simp)
    have hlast : (v :: (t ++ [v]))[t.length + 1]'(by simp) = v := by
      simp
    have hprev := hstep t.length (Nat.lt_succ_self t.length)
    rw [hlast, hprev] at hrel
    rw [List.length_cons, Function.iterate_succ_apply']
    exact hrel

/-- The canonical reverse periodic orbit cycle of a periodic point `v` of `p`. -/
private noncomputable def periodicCycle {n : ℕ} (p : Fin n → Fin n) (v : Fin n) : Cycle (Fin n) :=
  (((List.range (Function.minimalPeriod p v)).map fun k ↦ p^[k] v).reverse : Cycle (Fin n))

private lemma periodicCycle_isDirectedCycle {n : ℕ} (p : Fin n → Fin n) {v : Fin n}
    (hv : v ∈ Function.periodicPts p) :
    IsDirectedCycle (funcDigraph p) (periodicCycle p v) := by
  set m := Function.minimalPeriod p v with hm_def
  have hm : 0 < m := Function.minimalPeriod_pos_iff_mem_periodicPts.mpr hv
  let fwd : List (Fin n) := (List.range m).map fun k ↦ p^[k] v
  have hne : fwd ≠ [] := by
    simp only [fwd, ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
    omega
  have hnodup : fwd.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j heq
    have hi : i.val < m := by simpa [fwd] using i.isLt
    have hj : j.val < m := by simpa [fwd] using j.isLt
    simp only [fwd, List.getElem_map, List.getElem_range] at heq
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod hi hj heq)
  have hchain_fwd : Cycle.Chain (fun a b ↦ p a = b) (fwd : Cycle (Fin n)) := by
    rcases hm_eq : m with _ | m'
    · omega
    · have hfwd_cons : fwd = v :: (List.range m').map (fun k ↦ p^[k + 1] v) := by
        simp [fwd, hm_eq, List.range_succ_eq_map, List.map_map]
      rw [hfwd_cons, Cycle.chain_coe_cons, List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_cons, List.length_append, List.length_map, List.length_range] at hi
      have hget : ∀ (k : ℕ) (hk : k ≤ m' + 1),
          (v :: ((List.range m').map (fun k ↦ p^[k + 1] v) ++ [v]))[k]'(by simp; omega) =
            p^[k] v := by
        intro k hk
        rcases k with _ | k'
        · simp
        · simp only [List.getElem_cons_succ]
          by_cases hlt : k' < m'
          · rw [List.getElem_append_left (by simp [hlt])]
            simp
          · have hk' : k' = m' := by omega
            simp only [hk']
            rw [List.getElem_append_right (by simp)]
            simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem_singleton]
            have hper : p^[m' + 1] v = v := by
              rw [← hm_eq, hm_def]
              exact Function.isPeriodicPt_minimalPeriod p v
            exact hper.symm
      rw [hget i (by simp at hi; omega), hget (i + 1) (by simp at hi; omega),
        Function.iterate_succ_apply']
  rw [isDirectedCycle_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp only [periodicCycle, ne_eq, Cycle.coe_eq_nil, List.reverse_eq_nil_iff]
    exact hne
  · simpa [periodicCycle] using hnodup
  · change Cycle.Chain (fun a b ↦ a = p b) (fwd.reverse : Cycle (Fin n))
    have hrev := (chain_reverse_iff (fun a b ↦ p a = b) (fwd : Cycle (Fin n))).mpr hchain_fwd
    exact hrev.imp fun _ _ h ↦ h.symm

private lemma mem_periodicCycle {n : ℕ} (p : Fin n → Fin n) {v : Fin n}
    (hv : v ∈ Function.periodicPts p) :
    v ∈ periodicCycle p v := by
  have hm : 0 < Function.minimalPeriod p v :=
    Function.minimalPeriod_pos_iff_mem_periodicPts.mpr hv
  simp only [periodicCycle, Cycle.mem_coe_iff, List.mem_reverse, List.mem_map, List.mem_range]
  exact ⟨0, hm, rfl⟩

private lemma eq_periodicCycle_of_mem {n : ℕ} (p : Fin n → Fin n) {c : Cycle (Fin n)}
    (hc : IsDirectedCycle (funcDigraph p) c) {v : Fin n} (hv : v ∈ c) :
    c = periodicCycle p v ∧ v ∈ Function.periodicPts p ∧ ∀ k : ℕ, p^[k] v ∈ c := by
  rw [isDirectedCycle_iff] at hc
  obtain ⟨hne, hnodup, hchain⟩ := hc
  have hchain_rev : Cycle.Chain (fun a b ↦ p a = b) c.reverse :=
    ((chain_reverse_iff (fun a b ↦ a = p b) c).mpr hchain).imp fun _ _ h ↦ h.symm
  have hv_rev : v ∈ c.reverse := Cycle.mem_reverse_iff.mpr hv
  obtain ⟨l, hl⟩ := Quotient.exists_rep c.reverse
  have hvl : v ∈ l := by simpa [← hl] using hv_rev
  obtain ⟨l₁, l₂, hl_eq⟩ := List.append_of_mem hvl
  have hrot : List.IsRotated l (v :: (l₂ ++ l₁)) := by
    rw [hl_eq]
    simpa [List.append_assoc] using (List.isRotated_append (l := l₁) (l' := v :: l₂))
  have hc_rev_eq : c.reverse = ((v :: (l₂ ++ l₁) : List (Fin n)) : Cycle (Fin n)) := by
    rw [← hl]
    exact Quotient.sound hrot
  have hnodup_l : (v :: (l₂ ++ l₁)).Nodup := by
    have h1 : c.reverse.Nodup := Cycle.nodup_reverse_iff.mpr hnodup
    rw [hc_rev_eq] at h1
    exact h1
  have hchain_l : List.IsChain (fun a b ↦ p a = b) (v :: ((l₂ ++ l₁) ++ [v])) := by
    rw [hc_rev_eq, Cycle.chain_coe_cons] at hchain_rev
    exact hchain_rev
  obtain ⟨hget, hper⟩ := list_eq_map_range_of_chain_func p hchain_l
  set m := (v :: (l₂ ++ l₁)).length
  have hm_pos : 0 < m := by simp [m]
  have hper_pt : Function.IsPeriodicPt p m v := hper
  have hv_mem_per : v ∈ Function.periodicPts p := ⟨m, hm_pos, hper_pt⟩
  have hm_eq : Function.minimalPeriod p v = m := by
    apply le_antisymm
    · exact Function.IsPeriodicPt.minimalPeriod_le hm_pos hper_pt
    · by_contra hlt
      push Not at hlt
      have hmin_pos : 0 < Function.minimalPeriod p v :=
        Function.minimalPeriod_pos_iff_mem_periodicPts.mpr hv_mem_per
      have h0 := hget 0 hm_pos
      have hk := hget (Function.minimalPeriod p v) hlt
      have hper_min : p^[Function.minimalPeriod p v] v = v :=
        Function.isPeriodicPt_minimalPeriod p v
      have heq_elem : (v :: (l₂ ++ l₁))[0]'hm_pos =
          (v :: (l₂ ++ l₁))[Function.minimalPeriod p v]'hlt := by
        rw [h0, hk, hper_min]
        rfl
      have h0_eq := (List.Nodup.getElem_inj_iff hnodup_l).mp heq_elem
      omega
  have hl_map : v :: (l₂ ++ l₁) = (List.range m).map (fun k ↦ p^[k] v) := by
    apply List.ext_getElem
    · simp [m]
    · intro k hk₁ hk₂
      rw [hget k hk₁]
      simp
  have hc_eq : c = periodicCycle p v := by
    have hrev_eq : c.reverse = (((List.range (Function.minimalPeriod p v)).map
        fun k ↦ p^[k] v) : Cycle (Fin n)) := by
      rw [hc_rev_eq, hm_eq, hl_map]
    have := congrArg Cycle.reverse hrev_eq
    simpa [Cycle.reverse_reverse, periodicCycle] using this
  refine ⟨hc_eq, hv_mem_per, fun k ↦ ?_⟩
  rw [hc_eq]
  simp only [periodicCycle, Cycle.mem_coe_iff, List.mem_reverse, List.mem_map, List.mem_range]
  refine ⟨k % Function.minimalPeriod p v, Nat.mod_lt k (hm_eq ▸ hm_pos), ?_⟩
  exact (Function.iterate_mod_minimalPeriod_eq (f := p) (x := v) (n := k))

/-- Canonical bijection between directed cycles and weakly connected components of a functional
digraph `funcDigraph p`. -/
noncomputable def directedCycleEquivComponent {n : ℕ} (p : Fin n → Fin n) :
    { c : Cycle (Fin n) // IsDirectedCycle (funcDigraph p) c } ≃
      (funcDigraph p).toSimpleGraphInclusive.ConnectedComponent := by
  classical
  have hex : ∀ c : { c : Cycle (Fin n) // IsDirectedCycle (funcDigraph p) c },
      ∃ v : Fin n, v ∈ c.1 := by
    intro ⟨c, hc⟩
    rw [isDirectedCycle_iff] at hc
    obtain ⟨l, hl⟩ := Quotient.exists_rep c
    rcases l with _ | ⟨v, l⟩
    · exact (hc.1 (hl.symm)).elim
    · exact ⟨v, by change v ∈ c; rw [← hl]; simp⟩
  let rep : { c : Cycle (Fin n) // IsDirectedCycle (funcDigraph p) c } → Fin n :=
    fun c ↦ Classical.choose (hex c)
  have hrep : ∀ c, rep c ∈ c.1 := fun c ↦ Classical.choose_spec (hex c)
  let φ : { c : Cycle (Fin n) // IsDirectedCycle (funcDigraph p) c } →
      (funcDigraph p).toSimpleGraphInclusive.ConnectedComponent :=
    fun c ↦ (funcDigraph p).toSimpleGraphInclusive.connectedComponentMk (rep c)
  refine Equiv.ofBijective φ ⟨?_, ?_⟩
  · intro c₁ c₂ hφ
    have hreach : (funcDigraph p).toSimpleGraphInclusive.Reachable (rep c₁) (rep c₂) :=
      SimpleGraph.ConnectedComponent.exact hφ
    obtain ⟨a, b, hab⟩ := (reachable_funcDigraph_iff p _ _).mp hreach
    obtain ⟨_, _, hclosed₁⟩ := eq_periodicCycle_of_mem p c₁.2 (hrep c₁)
    obtain ⟨_, _, hclosed₂⟩ := eq_periodicCycle_of_mem p c₂.2 (hrep c₂)
    have hw₁ : p^[a] (rep c₁) ∈ c₁.1 := hclosed₁ a
    have hw₂ : p^[a] (rep c₁) ∈ c₂.1 := hab ▸ hclosed₂ b
    have heq₁ := (eq_periodicCycle_of_mem p c₁.2 hw₁).1
    have heq₂ := (eq_periodicCycle_of_mem p c₂.2 hw₂).1
    exact Subtype.ext (heq₁.trans heq₂.symm)
  · intro K
    induction K using SimpleGraph.ConnectedComponent.ind with
    | _ u =>
      obtain ⟨a, ha⟩ := exists_periodic_iterate p u
      let c : { c : Cycle (Fin n) // IsDirectedCycle (funcDigraph p) c } :=
        ⟨periodicCycle p (p^[a] u), periodicCycle_isDirectedCycle p ha⟩
      refine ⟨c, ?_⟩
      change (funcDigraph p).toSimpleGraphInclusive.connectedComponentMk (rep c) =
        (funcDigraph p).toSimpleGraphInclusive.connectedComponentMk u
      apply SimpleGraph.ConnectedComponent.sound
      have hv_mem : p^[a] u ∈ c.1 := mem_periodicCycle p ha
      have hrep_mem : rep c ∈ c.1 := hrep c
      have hreach_rep : (funcDigraph p).toSimpleGraphInclusive.Reachable (p^[a] u) (rep c) := by
        simp only [c, periodicCycle, Cycle.mem_coe_iff, List.mem_reverse, List.mem_map,
          List.mem_range] at hrep_mem
        obtain ⟨k, _, hk⟩ := hrep_mem
        exact hk ▸ reachable_iterate p (p^[a] u) k
      exact hreach_rep.symm.trans (reachable_iterate p u a).symm

/-- For any functional digraph `funcDigraph p`, the number of directed cycles equals the number of
weakly connected components. -/
theorem cycleCount_funcDigraph_eq_componentCount {n : ℕ} (p : Fin n → Fin n) :
    cycleCount (funcDigraph p) = componentCount (funcDigraph p) := by
  rw [cycleCount_eq_card, componentCount_eq_card]
  exact Nat.card_congr (directedCycleEquivComponent p)

/-- For any functional digraph `funcDigraph p` on `Fin n`, the number of cycles is at most `n`. -/
theorem cycleCount_funcDigraph_le {n : ℕ} (p : Fin n → Fin n) :
    cycleCount (funcDigraph p) ≤ n := by
  rw [cycleCount_funcDigraph_eq_componentCount, componentCount_eq_card]
  calc
    Nat.card (funcDigraph p).toSimpleGraphInclusive.ConnectedComponent
        ≤ Nat.card (Fin n) := Nat.card_le_card_of_surjective _
          (fun K ↦ K.exists_rep)
    _ = n := Nat.card_fin n

/-- For an idempotent predecessor map (`∀ i, p (p i) = p i`), the weakly connected components (and
hence the directed cycles) of `funcDigraph p` are in bijection with `Function.fixedPoints p`. -/
theorem cycleCount_funcDigraph_of_idempotent {n : ℕ} {p : Fin n → Fin n}
    (hidem : ∀ i : Fin n, p (p i) = p i) :
    cycleCount (funcDigraph p) = Nat.card (Function.fixedPoints p) := by
  rw [cycleCount_funcDigraph_eq_componentCount, componentCount_eq_card]
  let φ : Function.fixedPoints p → (funcDigraph p).toSimpleGraphInclusive.ConnectedComponent :=
    fun v ↦ (funcDigraph p).toSimpleGraphInclusive.connectedComponentMk v.1
  have hbij : Function.Bijective φ := by
    constructor
    · intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
      have hreach := SimpleGraph.ConnectedComponent.exact heq
      obtain ⟨a, b, hab⟩ := (reachable_funcDigraph_iff p v₁ v₂).mp hreach
      rw [Function.IsFixedPt.iterate hv₁ a, Function.IsFixedPt.iterate hv₂ b] at hab
      exact Subtype.ext hab
    · intro K
      induction K using SimpleGraph.ConnectedComponent.ind with
      | _ u =>
        refine ⟨⟨p u, hidem u⟩, SimpleGraph.ConnectedComponent.sound ?_⟩
        exact (reachable_iterate p u 1).symm
  exact (Nat.card_congr (Equiv.ofBijective φ hbij)).symm

/-- **Theorem 3 (`theorem:cyclefp`), Part 1**: If `f` is a BAN of size `n` whose interaction graph
has in-degree one and only positive arcs, then the number of cycles in `G_f` equals its number of
weakly connected components. -/
theorem cycleCount_eq_componentCount_of_inDegreeOne {n : ℕ} {f : BAN n}
    (hind : HasInDegreeOne (interactionGraph f)) (hpos : HasOnlyPositiveArcs f) :
    cycleCount (interactionGraph f) = componentCount (interactionGraph f) := by
  have hcopy := (hasInDegreeOne_and_positive_iff f).mp ⟨hind, hpos⟩
  choose p hp using hcopy
  rw [interactionGraph_eq_funcDigraph (fun x i ↦ hp i x)]
  exact cycleCount_funcDigraph_eq_componentCount p

/-- **Theorem 3 (`theorem:cyclefp`), Part 2**: If `f` is a BAN of size `n` whose interaction graph
has in-degree one and only positive arcs, then `f` has `2^c` fixed points, where `c` is the number
of directed cycles in `G_f` (which equals its number of components). -/
theorem card_fixedPoints_eq_two_pow_cycleCount {n : ℕ} {f : BAN n}
    (hind : HasInDegreeOne (interactionGraph f)) (hpos : HasOnlyPositiveArcs f) :
    Nat.card (Function.fixedPoints f) = 2 ^ cycleCount (interactionGraph f) := by
  have hcopy := (hasInDegreeOne_and_positive_iff f).mp ⟨hind, hpos⟩
  choose p hp using hcopy
  have hG : interactionGraph f = funcDigraph p :=
    interactionGraph_eq_funcDigraph (fun x i ↦ hp i x)
  rw [hG, cycleCount_funcDigraph_eq_componentCount, componentCount_eq_card]
  have hconst : ∀ (x : Function.fixedPoints f) (u v : Fin n),
      (funcDigraph p).toSimpleGraphInclusive.Reachable u v → x.1 u = x.1 v := by
    intro ⟨x, hx⟩ u v hreach
    dsimp only
    have hfix : ∀ i : Fin n, x (p i) = x i := fun i ↦ by
      have := congrFun hx i
      rwa [hp i x] at this
    obtain ⟨w⟩ := hreach
    induction w with
    | nil => rfl
    | @cons a b c hab _ ih =>
      rcases hab.2 with h1 | h2
      · change a = p b at h1
        rw [h1, hfix b, ih]
      · change b = p a at h2
        rw [← hfix a, ← h2, ih]
  let e : Function.fixedPoints f ≃
      ((funcDigraph p).toSimpleGraphInclusive.ConnectedComponent → Bool) :=
    { toFun := fun x K ↦ SimpleGraph.ConnectedComponent.lift (fun u ↦ x.1 u)
        (fun u v hwalk _ ↦ hconst x u v ⟨hwalk⟩) K
      invFun := fun φ ↦
        ⟨fun i ↦ φ ((funcDigraph p).toSimpleGraphInclusive.connectedComponentMk i), by
          funext i
          rw [hp i]
          congr 1
          exact SimpleGraph.ConnectedComponent.sound (reachable_iterate p i 1).symm⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        ext i
        rfl
      right_inv := fun φ ↦ by
        funext K
        induction K using SimpleGraph.ConnectedComponent.ind with
        | _ u => rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

/-- Direct corollary of Theorem 3 (`theorem:cyclefp`) in the explicit local-function form
`∀ i, ∃ j, ∀ x, f x i = x j`. -/
theorem card_fixedPoints_and_cycleCount_of_copy {n : ℕ} {f : BAN n}
    (hcopy : ∀ i : Fin n, ∃ j : Fin n, ∀ x : Config n, f x i = x j) :
    cycleCount (interactionGraph f) = componentCount (interactionGraph f) ∧
      Nat.card (Function.fixedPoints f) = 2 ^ cycleCount (interactionGraph f) := by
  obtain ⟨hind, hpos⟩ := (hasInDegreeOne_and_positive_iff f).mpr hcopy
  exact ⟨cycleCount_eq_componentCount_of_inDegreeOne hind hpos,
    card_fixedPoints_eq_two_pow_cycleCount hind hpos⟩

end Papers.arxiv_2505_15499
