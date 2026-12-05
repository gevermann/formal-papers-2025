module

public import PaperLib.Combinatorics.Graphing.CycleObstruction
public import PaperLib.MeasureTheory.Measure.InverseLimit
public import Papers.arxiv_2512_17071.FiniteCirculations

import PaperLib.MeasureTheory.Measure.Atomless
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.MetricSpace.Polish

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kun, László Márton Tóth,
   "Graphings with few circulations", arXiv:2512.17071, https://arxiv.org/abs/2512.17071.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Inverse Limits of `d`-Proper Sequences of Finite Graphs

Formalizes Section 2.2 inverse-limit constructions of Kun–Tóth (`arXiv:2512.17071`):
1. Iterated bonding maps `bondSeq`, `downUpSeq` / `exists_invLimVert_of_tail`, and `d`-proper
   graph sequences (`IsDProperSeq`).
2. Inverse-limit vertex space `InvLimVert` with compact, second-countable, Borel, and standard
   Borel instances, plus the inverse-limit graph `invLimGraph`, its Borel measurability, and
   bounded degree.
3. Canonical inverse-limit vertex measure `invLimVertexMeasure` and edge measure
   `invLimEdgeMeasure`, projection formulas, probability-measure instances, edge-set support, and
   swap invariance.

Proven under standard Lean axioms.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2512_17071

section InverseSystem

/-- Iterated bonding maps `f_m ∘ ... ∘ f_{n-1} : V n → V m` for `m ≤ n`. -/
def bondSeq {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n) : ∀ ⦃m n : ℕ⦄, m ≤ n → V n → V m
  | _, 0, h, x => (Nat.le_zero.mp h) ▸ x
  | m, n + 1, h, x =>
    if hm : m = n + 1 then hm ▸ x
    else bondSeq f (Nat.lt_succ_iff.mp (lt_of_le_of_ne h hm)) (f n x)

lemma bondSeq_self {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n) (n : ℕ) (x : V n) :
    bondSeq f (le_refl n) x = x := by cases n <;> simp [bondSeq]

@[simp] lemma bondSeq_le_rfl {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n) {m : ℕ}
    (h : m ≤ m) (x : V m) : bondSeq f h x = x := bondSeq_self f m x

lemma bondSeq_succ {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n) {m n : ℕ}
    (h : m ≤ n) (x : V (n + 1)) :
    bondSeq f (Nat.le_succ_of_le h) x = bondSeq f h (f n x) := by
  have hne : m ≠ n + 1 := by omega
  simp [bondSeq, hne]

@[simp] lemma bondSeq_succ_self {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n) (n : ℕ)
    (x : V (n + 1)) : bondSeq f (Nat.le_succ n) x = f n x := by
  rw [bondSeq_succ f (le_refl n) x, bondSeq_le_rfl]

lemma bondSeq_trans {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n) {m n p : ℕ}
    (hmn : m ≤ n) (hnp : n ≤ p) (x : V p) :
    bondSeq f (hmn.trans hnp) x = bondSeq f hmn (bondSeq f hnp x) := by
  induction p with
  | zero => obtain rfl := Nat.le_zero.mp hnp; obtain rfl := Nat.le_zero.mp hmn; simp
  | succ p ih =>
    by_cases hnp' : n = p + 1
    · subst hnp'; simp
    · have hle : n ≤ p := Nat.lt_succ_iff.mp (lt_of_le_of_ne hnp hnp')
      rw [bondSeq_succ f (hmn.trans hle) x, bondSeq_succ f hle x, ih hle (f p x)]

private lemma bondSeq_of_succ {V : ℕ → Type*} {f : ∀ n, V (n + 1) → V n}
    (c : ∀ n, V n) (hsucc : ∀ n, f n (c (n + 1)) = c n) :
    ∀ ⦃m n : ℕ⦄ (hmn : m ≤ n), bondSeq f hmn (c n) = c m := by
  intro m n hmn; induction n with
  | zero => obtain rfl := Nat.le_zero.mp hmn; simp
  | succ n ih =>
    by_cases hm : m = n + 1
    · subst hm; simp
    · have hle : m ≤ n := Nat.lt_succ_iff.mp (lt_of_le_of_ne hmn hm)
      rw [bondSeq_succ f hle, hsucc n, ih hle]

/-- A sequence `(G, f)` is `d`-proper if each `f n` is a homomorphism, each `G n` is `d`-regular,
and vertex and edge preimages have uniform cardinality `c n ≥ 1`. -/
def IsDProperSeq {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n) (d : ℕ) : Prop :=
  (∀ n u v, (G (n + 1)).Adj u v → (G n).Adj (f n u) (f n v)) ∧
  (∀ n (u : V n), ((G n).neighborSet u).ncard = d) ∧
  ∃ c : ℕ → ℕ,
    (∀ n, 1 ≤ c n ∧ Fintype.card (V (n + 1)) = c n * Fintype.card (V n)) ∧
    (∀ n (u : V n), {x : V (n + 1) | f n x = u}.ncard = c n) ∧
    (∀ n (u v : V n), (G n).Adj u v →
      {p : V (n + 1) × V (n + 1) |
        (G (n + 1)).Adj p.1 p.2 ∧ f n p.1 = u ∧ f n p.2 = v}.ncard = c n)

lemma isDProperSeq_def {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n) (d : ℕ) :
    IsDProperSeq G f d =
      ((∀ n u v, (G (n + 1)).Adj u v → (G n).Adj (f n u) (f n v)) ∧
      (∀ n (u : V n), ((G n).neighborSet u).ncard = d) ∧
      ∃ c : ℕ → ℕ,
        (∀ n, 1 ≤ c n ∧ Fintype.card (V (n + 1)) = c n * Fintype.card (V n)) ∧
        (∀ n (u : V n), {x : V (n + 1) | f n x = u}.ncard = c n) ∧
        (∀ n (u v : V n), (G n).Adj u v →
          {p : V (n + 1) × V (n + 1) |
            (G (n + 1)).Adj p.1 p.2 ∧ f n p.1 = u ∧ f n p.2 = v}.ncard = c n)) := by rfl

lemma isDProperSeq_iff_ratio {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n) {d : ℕ} (hd : 1 ≤ d) :
    IsDProperSeq G f d ↔
      (∀ n u v, (G (n + 1)).Adj u v → (G n).Adj (f n u) (f n v)) ∧
      (∀ n (u : V n), ((G n).neighborSet u).ncard = d) ∧
      (∀ n (u : V n), ({x : V (n + 1) | f n x = u}.ncard : ℝ) =
        (Fintype.card (V (n + 1)) : ℝ) / (Fintype.card (V n) : ℝ)) ∧
      (∀ n (u v : V n), (G n).Adj u v →
        ({p : V (n + 1) × V (n + 1) |
          (G (n + 1)).Adj p.1 p.2 ∧ f n p.1 = u ∧ f n p.2 = v}.ncard : ℝ) =
        (dirEdgeCount (G (n + 1)) : ℝ) / (dirEdgeCount (G n) : ℝ)) := by
  have hd0r : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨?_, ?_⟩
  · rintro ⟨hhom, hreg, c, hcard, hvfib, hefib⟩
    refine ⟨hhom, hreg, fun n u ↦ ?_, fun n u v huv ↦ ?_⟩
    · have hVn : (Fintype.card (V n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [hvfib n u, (hcard n).2, Nat.cast_mul, mul_div_cancel_right₀ _ hVn]
    · have hVn : (Fintype.card (V n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [hefib n u v huv, dirEdgeCount_eq_mul_of_regular (G (n + 1)) (hreg (n + 1)),
        dirEdgeCount_eq_mul_of_regular (G n) (hreg n), (hcard n).2]
      push_cast; field_simp [hd0r, hVn]
  · rintro ⟨hhom, hreg, hvfib, hefib⟩
    refine ⟨hhom, hreg, fun n ↦ {x : V (n + 1) | f n x = Classical.arbitrary (V n)}.ncard, ?_⟩
    have hcard : ∀ n, 1 ≤ {x : V (n + 1) | f n x = Classical.arbitrary (V n)}.ncard ∧
        Fintype.card (V (n + 1)) =
          {x : V (n + 1) | f n x = Classical.arbitrary (V n)}.ncard * Fintype.card (V n) := by
      intro n
      have hrat : (({x : V (n + 1) | f n x = Classical.arbitrary (V n)}.ncard : ℝ) *
          (Fintype.card (V n) : ℝ)) = (Fintype.card (V (n + 1)) : ℝ) := by
        rw [hvfib n (Classical.arbitrary (V n))]
        exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := V n)))
      have heq : Fintype.card (V (n + 1)) =
          {x : V (n + 1) | f n x = Classical.arbitrary (V n)}.ncard * Fintype.card (V n) := by
        exact_mod_cast hrat.symm
      exact ⟨Nat.pos_of_mul_pos_right (heq ▸ Fintype.card_pos (α := V (n + 1))), heq⟩
    refine ⟨hcard, fun n u ↦ ?_, fun n u v huv ↦ ?_⟩
    · exact_mod_cast (hvfib n u).trans (hvfib n (Classical.arbitrary (V n))).symm
    · have hde : (dirEdgeCount (G (n + 1)) : ℝ) / (dirEdgeCount (G n) : ℝ) =
          (Fintype.card (V (n + 1)) : ℝ) / (Fintype.card (V n) : ℝ) := by
        rw [dirEdgeCount_eq_mul_of_regular (G (n + 1)) (hreg (n + 1)),
          dirEdgeCount_eq_mul_of_regular (G n) (hreg n)]
        push_cast; field_simp [hd0r]
      exact_mod_cast (hefib n u v huv).trans
        (hde.trans (hvfib n (Classical.arbitrary (V n))).symm)

lemma bondSeq_adj_map {V : ℕ → Type*} {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n}
    (hhom : ∀ n u v, (G (n + 1)).Adj u v → (G n).Adj (f n u) (f n v))
    {m n : ℕ} (hmn : m ≤ n) {u v : V n} (huv : (G n).Adj u v) :
    (G m).Adj (bondSeq f hmn u) (bondSeq f hmn v) := by
  induction n with
  | zero => obtain rfl := Nat.le_zero.mp hmn; simpa using huv
  | succ n ih =>
    by_cases hm : m = n + 1
    · subst hm; simpa using huv
    · have hle : m ≤ n := Nat.lt_succ_iff.mp (lt_of_le_of_ne hmn hm)
      rw [bondSeq_succ f hle u, bondSeq_succ f hle v]; exact ih hle (hhom n u v huv)

lemma IsDProperSeq.adj_map {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) {m n : ℕ} (hmn : m ≤ n) {u v : V n}
    (huv : (G n).Adj u v) : (G m).Adj (bondSeq f hmn u) (bondSeq f hmn v) :=
  bondSeq_adj_map hprop.1 hmn huv

lemma IsDProperSeq.surjective_step {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) (n : ℕ) : Function.Surjective (f n) := fun u ↦ by
  rcases hprop.2.2 with ⟨c, hc, hvfib, _⟩
  exact Set.nonempty_of_ncard_ne_zero (by rw [hvfib n u]; have := (hc n).1; omega)

lemma IsDProperSeq.surjective_bond {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) {m n : ℕ} (hmn : m ≤ n) :
    Function.Surjective (bondSeq f hmn) := by
  induction n with
  | zero => obtain rfl := Nat.le_zero.mp hmn; exact fun u ↦ ⟨u, bondSeq_le_rfl f _ u⟩
  | succ n ih =>
    by_cases hm : m = n + 1
    · subst hm; exact fun u ↦ ⟨u, bondSeq_le_rfl f _ u⟩
    · have hle : m ≤ n := Nat.lt_succ_iff.mp (lt_of_le_of_ne hmn hm)
      intro u; obtain ⟨v, hv⟩ := ih hle u; obtain ⟨w, hw⟩ := hprop.surjective_step n v
      exact ⟨w, by rw [bondSeq_succ f hle, hw, hv]⟩

lemma IsDProperSeq.card_le_succ {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) (n : ℕ) : Fintype.card (V n) ≤ Fintype.card (V (n + 1)) := by
  rcases hprop.2.2 with ⟨c, hc, _⟩
  rw [(hc n).2]; exact Nat.le_mul_of_pos_left _ (hc n).1

/-- Inverse-limit vertex space `varprojlim_n V_n` for bonding maps `f n : V (n + 1) → V n`. -/
abbrev InvLimVert (V : ℕ → Type*) (f : ∀ n, V (n + 1) → V n) : Type _ :=
  Topology.DirectedInverseLimit V (bondSeq f)

/-- Sequence on `ℕ` extending a tail `up : ∀ k, V (m + k)` downwards below `m` via `bondSeq f`. -/
def downUpSeq {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n) (m : ℕ) (u : V m)
    (up : ∀ k : ℕ, V (m + k)) (n : ℕ) : V n :=
  if h : n ≤ m then bondSeq f h u
  else (Nat.add_sub_cancel' (Nat.le_of_not_ge h)) ▸ up (n - m)

lemma downUpSeq_def {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n) (m : ℕ) (u : V m)
    (up : ∀ k : ℕ, V (m + k)) (n : ℕ) :
    downUpSeq f m u up n =
      if h : n ≤ m then bondSeq f h u
      else (Nat.add_sub_cancel' (Nat.le_of_not_ge h)) ▸ up (n - m) := by rfl

lemma downUpSeq_le {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n) (m : ℕ) (u : V m)
    (up : ∀ k : ℕ, V (m + k)) {n : ℕ} (h : n ≤ m) :
    downUpSeq f m u up n = bondSeq f h u := by
  simp [downUpSeq_def, h]

lemma downUpSeq_add {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n) (m : ℕ) (u : V m)
    (up : ∀ k : ℕ, V (m + k)) (h0 : up 0 = u) (k : ℕ) :
    downUpSeq f m u up (m + k) = up k := by
  cases k with
  | zero => simp [downUpSeq_def, h0]
  | succ k =>
    rw [downUpSeq_def]
    split_ifs with h
    · omega
    · refine eq_of_heq ((eqRec_heq _ _).trans ?_)
      rw [Nat.add_sub_cancel_left]

/-- Construct an element of `InvLimVert V f` extending a tail sequence `up : ∀ k, V (m + k)`
downwards below level `m` via `bondSeq f`. -/
lemma exists_invLimVert_of_tail {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n)
    (m : ℕ) (u : V m) (up : ∀ k : ℕ, V (m + k))
    (h0 : up 0 = u) (hstep : ∀ k : ℕ, f (m + k) (up (k + 1)) = up k) :
    ∃ x : InvLimVert V f,
      (∀ n (hn : n ≤ m), x.1 n = bondSeq f hn u) ∧ ∀ k : ℕ, x.1 (m + k) = up k := by
  let c : ∀ n, V n := downUpSeq f m u up
  have hsucc : ∀ n, f n (c (n + 1)) = c n := fun n ↦ by
    by_cases h1 : n + 1 ≤ m
    · have h0' : n ≤ m := by omega
      rw [show c (n + 1) = bondSeq f h1 u from downUpSeq_le f m u up h1,
        show c n = bondSeq f h0' u from downUpSeq_le f m u up h0',
        ← bondSeq_succ_self f n, ← bondSeq_trans f (Nat.le_succ n) h1 u]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show m ≤ n by omega)
      subst hk
      rw [show c (m + k + 1) = up (k + 1) from downUpSeq_add f m u up h0 (k + 1),
        show c (m + k) = up k from downUpSeq_add f m u up h0 k]
      exact hstep k
  refine ⟨⟨c, fun _ _ h ↦ bondSeq_of_succ c hsucc h⟩,
    fun n hn ↦ downUpSeq_le f m u up hn, fun k ↦ downUpSeq_add f m u up h0 k⟩

private noncomputable def upSeq {V : ℕ → Type*} {f : ∀ n, V (n + 1) → V n}
    (hf : ∀ n, Function.Surjective (f n)) (m : ℕ) (u : V m) : ∀ k : ℕ, V (m + k)
  | 0 => u
  | k + 1 => (hf (m + k) (upSeq hf m u k)).choose

lemma bondSeq_surjective_proj {V : ℕ → Type*}
    {f : ∀ n, V (n + 1) → V n} (hf : ∀ n, Function.Surjective (f n)) (m : ℕ) :
    Function.Surjective (Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) m) := by
  intro u
  obtain ⟨x, hle, _⟩ := exists_invLimVert_of_tail f m u (upSeq hf m u) rfl
    fun k ↦ (hf (m + k) (upSeq hf m u k)).choose_spec
  exact ⟨x, by simpa using hle m le_rfl⟩

lemma IsDProperSeq.isSimplyMaximal {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) : MeasureTheory.IsSimplyMaximal V (bondSeq f) := by
  have hsurj := bondSeq_surjective_proj fun n ↦ hprop.surjective_step n
  obtain ⟨x, _⟩ := hsurj 0 (Classical.arbitrary (V 0))
  exact ⟨⟨x⟩, hsurj⟩

lemma compactSpace_invLimVert {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n)
    [∀ n, TopologicalSpace (V n)] [∀ n, DiscreteTopology (V n)] [∀ n, Finite (V n)] :
    CompactSpace (InvLimVert V f) := by
  have : ∀ n, CompactSpace (V n) := fun _ ↦ Finite.compactSpace
  have : ∀ n, T2Space (V n) := fun _ ↦ DiscreteTopology.toT2Space
  exact Topology.compactSpace_directedInverseLimit fun _ _ _ ↦ continuous_of_discreteTopology

lemma secondCountableTopology_invLimVert {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n)
    [∀ n, TopologicalSpace (V n)] [∀ n, DiscreteTopology (V n)] [∀ n, Countable (V n)] :
    SecondCountableTopology (InvLimVert V f) :=
  Topology.DirectedInverseLimit.isInducing_val.secondCountableTopology

lemma borelSpace_invLimVert {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n)
    [∀ n, TopologicalSpace (V n)] [∀ n, DiscreteTopology (V n)]
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)] [∀ n, Countable (V n)] :
    BorelSpace (InvLimVert V f) := by
  have : ∀ n, BorelSpace (V n) := fun _ ↦ inferInstance; exact Subtype.borelSpace _

lemma standardBorelSpace_invLimVert {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n)
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)] [∀ n, Countable (V n)] :
    StandardBorelSpace (InvLimVert V f) := by
  let _ : ∀ n, TopologicalSpace (V n) := fun _ ↦ ⊥
  have : ∀ n, DiscreteTopology (V n) := fun _ ↦ ⟨rfl⟩
  have : ∀ n, T2Space (V n) := fun _ ↦ DiscreteTopology.toT2Space
  have : SecondCountableTopology (InvLimVert V f) := secondCountableTopology_invLimVert f
  have : BorelSpace (InvLimVert V f) := borelSpace_invLimVert f
  have : PolishSpace (∀ n, V n) := inferInstance
  have hcl : IsClosed (Topology.DirectedInverseLimitSet V (bondSeq f)) :=
    Topology.isClosed_directedInverseLimitSet fun _ _ _ ↦ continuous_of_discreteTopology
  have : PolishSpace (InvLimVert V f) := hcl.polishSpace
  exact inferInstance

scoped instance instStandardBorelSpaceInvLimVert {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n)
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)] [∀ n, Countable (V n)] :
    StandardBorelSpace (InvLimVert V f) := standardBorelSpace_invLimVert f

/-- The inverse-limit simple graph `invLimGraph G f` on `InvLimVert V f`: `x` and `y` are adjacent
iff `(G n).Adj (x.1 n) (y.1 n)` for every `n`. -/
def invLimGraph {V : ℕ → Type*} (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n) :
    SimpleGraph (InvLimVert V f) where
  Adj x y := ∀ n, (G n).Adj (x.1 n) (y.1 n)
  symm := ⟨fun _ _ h n ↦ (h n).symm⟩
  loopless := ⟨fun x h ↦ (G 0).loopless.irrefl (x.1 0) (h 0)⟩

@[simp] lemma invLimGraph_adj {V : ℕ → Type*} (G : ∀ n, SimpleGraph (V n))
    (f : ∀ n, V (n + 1) → V n) {x y : InvLimVert V f} :
    (invLimGraph G f).Adj x y ↔ ∀ n, (G n).Adj (x.1 n) (y.1 n) := by rfl

lemma invLimGraph_isBorelGraph {V : ℕ → Type*} (G : ∀ n, SimpleGraph (V n))
    (f : ∀ n, V (n + 1) → V n) [∀ n, MeasurableSpace (V n)]
    [∀ n, MeasurableSingletonClass (V n)] [∀ n, Countable (V n)] :
    (invLimGraph G f).IsBorelGraph := by
  change MeasurableSet (invLimGraph G f).adjSet
  have heq : (invLimGraph G f).adjSet =
      ⋂ n : ℕ, (Prod.map (Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) n)
        (Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) n)) ⁻¹'
        {p : V n × V n | (G n).Adj p.1 p.2} := by ext ⟨x, y⟩; simp [SimpleGraph.mem_adjSet]
  rw [heq]
  exact MeasurableSet.iInter fun n ↦ ((Topology.DirectedInverseLimit.measurable_proj n).prodMap
    (Topology.DirectedInverseLimit.measurable_proj n)) MeasurableSet.of_discrete

lemma invLimGraph_hasBoundedDegree {V : ℕ → Type*} (G : ∀ n, SimpleGraph (V n))
    (f : ∀ n, V (n + 1) → V n) {d : ℕ} [∀ n, Finite (V n)]
    (hdeg : ∀ n (u : V n), ((G n).neighborSet u).ncard ≤ d) :
    (invLimGraph G f).HasBoundedDegree d := by
  classical
  intro x; by_contra hlt
  have hgt : (d : ℕ∞) < ((invLimGraph G f).neighborSet x).encard := lt_of_not_ge hlt
  obtain ⟨S, hSsub, hScard⟩ : ∃ S : Finset (InvLimVert V f),
      (S : Set (InvLimVert V f)) ⊆ (invLimGraph G f).neighborSet x ∧ S.card = d + 1 := by
    by_cases hfin : ((invLimGraph G f).neighborSet x).Finite
    · rw [hfin.encard_eq_coe_toFinset_card] at hgt
      obtain ⟨S, hS1, hS2⟩ := Finset.exists_subset_card_eq (by exact_mod_cast hgt)
      exact ⟨S, (Finset.coe_subset.mpr hS1).trans (by simp), hS2⟩
    · exact Set.Infinite.exists_subset_card_eq hfin (d + 1)
  let sep : InvLimVert V f × InvLimVert V f → ℕ := fun p ↦
    if h : p.1 ≠ p.2 then Nat.find (not_forall.mp fun heq ↦ h (Subtype.ext (funext heq))) else 0
  let N := (S ×ˢ S).sup sep
  have hinj : Set.InjOn (fun y : InvLimVert V f ↦ y.1 N) (S : Set (InvLimVert V f)) := by
    intro y hy z hz hyz; by_contra hne
    have hdiff := Nat.find_spec (not_forall.mp fun heq ↦ hne (Subtype.ext (funext heq)))
    have hleN : sep (y, z) ≤ N := Finset.le_sup (Finset.mem_product.mpr ⟨hy, hz⟩)
    simp only [sep, dite_eq_left hne] at hleN
    have hbond : bondSeq f hleN (y.1 N) = bondSeq f hleN (z.1 N) := congrArg _ hyz
    rw [y.bond hleN, z.bond hleN] at hbond; exact hdiff hbond
  have himg_sub : ((S.image (fun y : InvLimVert V f ↦ y.1 N) : Finset (V N)) : Set (V N)) ⊆
      (G N).neighborSet (x.1 N) := by
    rintro v hv; rw [Finset.mem_coe, Finset.mem_image] at hv
    rcases hv with ⟨y, hy, rfl⟩; exact (hSsub hy) N
  have hcard_le := (Set.ncard_le_ncard himg_sub (Set.toFinite _)).trans (hdeg N (x.1 N))
  rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, hScard] at hcard_le; omega

lemma isSigmaAdditiveOnCylinder_of_finite {Ω : ℕ → Type*} [∀ n, Finite (Ω n)]
    [∀ n, MeasurableSpace (Ω n)]
    {T : ∀ ⦃m n : ℕ⦄, m ≤ n → Ω n → Ω m} (μ : ∀ n, Measure (Ω n)) [IsInverseMeasureFamily T μ]
    (hmax : IsSimplyMaximal Ω T) : IsSigmaAdditiveOnCylinder T μ := by
  refine ⟨hmax, fun g hg hgU hdisj ↦ ?_⟩
  let _ : ∀ n, TopologicalSpace (Ω n) := fun _ ↦ ⊥
  have : ∀ n, DiscreteTopology (Ω n) := fun _ ↦ ⟨rfl⟩
  have : ∀ n, CompactSpace (Ω n) := fun _ ↦ Finite.compactSpace
  have : ∀ n, T2Space (Ω n) := fun _ ↦ DiscreteTopology.toT2Space
  have : CompactSpace (Topology.DirectedInverseLimit Ω T) :=
    Topology.compactSpace_directedInverseLimit fun _ _ _ ↦ continuous_of_discreteTopology
  have hopen : ∀ S ∈ cylinderAlgebra Ω T, IsOpen S := fun S hS ↦ by
    rcases (mem_cylinderAlgebra_iff Ω T).mp hS with ⟨i, A, _, rfl⟩
    exact (isOpen_discrete A).preimage (Topology.DirectedInverseLimit.continuous_proj i)
  have hclosed : ∀ S ∈ cylinderAlgebra Ω T, IsClosed S := fun S hS ↦ by
    rcases (mem_cylinderAlgebra_iff Ω T).mp hS with ⟨i, A, _, rfl⟩
    exact (isClosed_discrete A).preimage (Topology.DirectedInverseLimit.continuous_proj i)
  obtain ⟨s, hs⟩ := (hclosed _ hgU).isCompact.elim_finite_subcover g
    (fun n ↦ hopen _ (hg n)) Subset.rfl
  have hsub : ∀ n ∉ s, g n = ∅ := fun n hn ↦ by
    by_contra hne; obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    rcases Set.mem_iUnion₂.mp (hs (Set.mem_iUnion.mpr ⟨n, hx⟩)) with ⟨j, hj, hxj⟩
    exact Set.disjoint_left.mp (hdisj (by rintro rfl; exact hn hj)) hx hxj
  have hU_eq : (⋃ n, g n) = ⋃ n ∈ s, g n :=
    Subset.antisymm hs (Set.iUnion₂_subset fun n _ ↦ Set.subset_iUnion g n)
  have ht_eq : (∑' n, cylinderFun (T := T) μ (g n)) = ∑ n ∈ s, cylinderFun (T := T) μ (g n) :=
    tsum_eq_sum fun n hn ↦ by
      rw [hsub n hn,
        ← preimage_empty (f := Topology.DirectedInverseLimit.proj (P := Ω) (f := T) 0),
        cylinderFun_preimage μ hmax MeasurableSet.empty, measure_empty]
  have hcont := addContent_biUnion (m := cylinderContent (T := T) μ hmax)
    (fun n _ ↦ hg n) (fun a _ b _ hab ↦ hdisj hab) (hU_eq ▸ hgU)
  simp only [cylinderContent_def] at hcont; rw [hU_eq, ht_eq, hcont]

lemma ncard_preimage_eq_const_mul {α β : Type*} [Finite α] [Finite β]
    (g : α → β) (A : Set β) (P : α → Prop) (Q : β → Prop) (c : ℕ)
    (hmap : ∀ x, P x → Q (g x))
    (hfib : ∀ y ∈ A, Q y → {x : α | P x ∧ g x = y}.ncard = c) :
    ((g ⁻¹' A) ∩ {x | P x}).ncard = c * (A ∩ {y | Q y}).ncard := by
  classical
  have _ := Fintype.ofFinite α; have _ := Fintype.ofFinite β
  let S : Finset β := Finset.univ.filter fun y : β ↦ y ∈ A ∧ Q y
  have hS : (A ∩ {y | Q y}).ncard = S.card := by
    rw [show A ∩ {y | Q y} = (S : Set β) by ext; simp [S], Set.ncard_coe_finset]
  have hU : (Finset.univ.filter fun x : α ↦ g x ∈ A ∧ P x) =
      S.biUnion (fun y ↦ Finset.univ.filter fun x : α ↦ P x ∧ g x = y) := by
    ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun ⟨hxA, hxP⟩ ↦ ⟨g x, ⟨hxA, hmap x hxP⟩, hxP, rfl⟩,
      fun ⟨y, ⟨hyA, _⟩, hxP, hy⟩ ↦ ⟨hy ▸ hyA, hxP⟩⟩
  have hdisj : (S : Set β).PairwiseDisjoint
      (fun y ↦ Finset.univ.filter fun x : α ↦ P x ∧ g x = y) := fun y₁ _ y₂ _ hne ↦
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne ((Finset.mem_filter.mp hx₁).2.2.symm.trans (Finset.mem_filter.mp hx₂).2.2)
  have hL : (g ⁻¹' A) ∩ {x | P x} =
      ((Finset.univ.filter fun x : α ↦ g x ∈ A ∧ P x : Finset α) : Set α) := by ext; simp
  rw [hL, Set.ncard_coe_finset, hU, Finset.card_biUnion hdisj, hS]
  have hterm : ∀ y ∈ S, (Finset.univ.filter fun x : α ↦ P x ∧ g x = y).card = c := fun y hy ↦ by
    have hy' := (Finset.mem_filter.mp hy).2
    rw [← Set.ncard_coe_finset,
      show ((Finset.univ.filter fun x : α ↦ P x ∧ g x = y : Finset α) : Set α) =
        {x : α | P x ∧ g x = y} by ext; simp]
    exact hfib y hy'.1 hy'.2
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Uniform probability measure on `V n`. -/
noncomputable def vertexLevelMeasure (V : ℕ → Type*) [∀ n, Fintype (V n)]
    [∀ n, MeasurableSpace (V n)] (n : ℕ) : Measure (V n) :=
  (Fintype.card (V n) : ℝ≥0∞)⁻¹ • Measure.count

lemma vertexLevelMeasure_def (V : ℕ → Type*) [∀ n, Fintype (V n)]
    [∀ n, MeasurableSpace (V n)] (n : ℕ) :
    vertexLevelMeasure V n = (Fintype.card (V n) : ℝ≥0∞)⁻¹ • Measure.count := by rfl

lemma vertexLevelMeasure_apply {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)] (n : ℕ) (A : Set (V n)) :
    vertexLevelMeasure V n A = (A.ncard : ℝ≥0∞) / (Fintype.card (V n) : ℝ≥0∞) := by
  rw [vertexLevelMeasure_def, smul_apply, smul_eq_mul,
    Measure.count_apply MeasurableSet.of_discrete, ← (Set.toFinite A).cast_ncard_eq,
    ENat.toENNReal_coe, div_eq_mul_inv, mul_comm]

private lemma isInverseMeasureFamily_vertex {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) :
    IsInverseMeasureFamily (bondSeq f) (vertexLevelMeasure V) where
  map_self n x := bondSeq_le_rfl f _ x
  map_comp _ _ _ h12 h23 x := bondSeq_trans f h12 h23 x
  measurePreserving {m n} hmn := by
    refine ⟨Measurable.of_discrete, ?_⟩
    induction n with
    | zero =>
      obtain rfl := Nat.le_zero.mp hmn
      simp [show bondSeq f hmn = id from funext fun x ↦ bondSeq_le_rfl f hmn x]
    | succ n ih =>
      by_cases hm : m = n + 1
      · subst hm; simp [show bondSeq f hmn = id from funext fun x ↦ bondSeq_le_rfl f hmn x]
      · have hle : m ≤ n := Nat.lt_succ_iff.mp (lt_of_le_of_ne hmn hm)
        have hcomp : bondSeq f hmn = bondSeq f hle ∘ f n := funext fun x ↦ bondSeq_succ f hle x
        rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
        suffices hstep : (vertexLevelMeasure V (n + 1)).map (f n) = vertexLevelMeasure V n by
          rw [hstep]; exact ih hle
        ext A _; rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
          vertexLevelMeasure_apply, vertexLevelMeasure_apply]
        rcases hprop.2.2 with ⟨c, hcard, hvfib, _⟩
        have hpre := ncard_preimage_eq_const_mul (f n) A (fun _ ↦ True) (fun _ ↦ True) (c n)
          (fun _ _ ↦ trivial) (fun u _ _ ↦ by simpa using hvfib n u)
        simp only [Set.inter_univ, Set.ofPred_true] at hpre
        rw [hpre, (hcard n).2, Nat.cast_mul, Nat.cast_mul]
        exact ENNReal.mul_div_mul_left _ _
          (Nat.cast_ne_zero.mpr (by have := (hcard n).1; omega)) (ENNReal.natCast_ne_top _)

/-- Canonical probability measure `λ` on `InvLimVert V f` induced by a `d`-proper sequence. -/
noncomputable def invLimVertexMeasure {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n) {d : ℕ}
    (hprop : IsDProperSeq G f d) : Measure (InvLimVert V f) :=
  let _ := isInverseMeasureFamily_vertex hprop
  MeasureTheory.inverseLimitMeasure (bondSeq f) (vertexLevelMeasure V)
    (isSigmaAdditiveOnCylinder_of_finite (vertexLevelMeasure V) hprop.isSimplyMaximal)

lemma isProbabilityMeasure_invLimVertexMeasure {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, Nonempty (V n)] [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n) {d : ℕ}
    (hprop : IsDProperSeq G f d) : IsProbabilityMeasure (invLimVertexMeasure G f hprop) := by
  have : IsInverseMeasureFamily (bondSeq f) (vertexLevelMeasure V) :=
    isInverseMeasureFamily_vertex hprop
  have : ∀ n, IsProbabilityMeasure (vertexLevelMeasure V n) := fun n ↦ ⟨by
    rw [vertexLevelMeasure_apply, Set.ncard_univ, Nat.card_eq_fintype_card]
    exact ENNReal.div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)⟩
  exact MeasureTheory.isProbabilityMeasure_inverseLimitMeasure (bondSeq f) (vertexLevelMeasure V)
    (isSigmaAdditiveOnCylinder_of_finite (vertexLevelMeasure V) hprop.isSimplyMaximal)

lemma invLimVertexMeasure_proj {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) (n : ℕ) (S : Set (V n)) :
    invLimVertexMeasure G f hprop
        (Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) n ⁻¹' S) =
      (S.ncard : ℝ≥0∞) / (Fintype.card (V n) : ℝ≥0∞) := by
  have : IsInverseMeasureFamily (bondSeq f) (vertexLevelMeasure V) :=
    isInverseMeasureFamily_vertex hprop
  rw [invLimVertexMeasure, MeasureTheory.inverseLimitMeasure_preimage_proj _ _ _ n
    MeasurableSet.of_discrete, vertexLevelMeasure_apply]

lemma measurePreserving_proj_vertex {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, Nonempty (V n)] [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) (n : ℕ) :
    MeasurePreserving (Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) n)
      (invLimVertexMeasure G f hprop) (vertexLevelMeasure V n) := by
  have : IsInverseMeasureFamily (bondSeq f) (vertexLevelMeasure V) :=
    isInverseMeasureFamily_vertex hprop
  exact MeasureTheory.measurePreserving_proj (bondSeq f) (vertexLevelMeasure V)
    (isSigmaAdditiveOnCylinder_of_finite (vertexLevelMeasure V) hprop.isSimplyMaximal) n

private def pairBond {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n) :
    ∀ ⦃m n : ℕ⦄, m ≤ n → V n × V n → V m × V m := fun _ _ h p ↦ (bondSeq f h p.1, bondSeq f h p.2)

private def invLimPairEquiv {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n)
    [∀ n, MeasurableSpace (V n)] :
    Topology.DirectedInverseLimit (fun n ↦ V n × V n) (pairBond f) ≃ᵐ
      InvLimVert V f × InvLimVert V f where
  toEquiv :=
    { toFun z := (⟨fun n ↦ (z.1 n).1, fun _ _ h ↦ congrArg Prod.fst (z.2 h)⟩,
        ⟨fun n ↦ (z.1 n).2, fun _ _ h ↦ congrArg Prod.snd (z.2 h)⟩)
      invFun p := ⟨fun n ↦ (p.1.1 n, p.2.1 n), fun _ _ h ↦ Prod.ext (p.1.2 h) (p.2.2 h)⟩
      left_inv z := by ext n <;> rfl
      right_inv p := by ext n <;> rfl }
  measurable_toFun :=
    (Measurable.subtype_mk (measurable_pi_iff.mpr fun n ↦
      measurable_fst.comp (Topology.DirectedInverseLimit.measurable_proj n))).prodMk
      (Measurable.subtype_mk (measurable_pi_iff.mpr fun n ↦
        measurable_snd.comp (Topology.DirectedInverseLimit.measurable_proj n)))
  measurable_invFun := Measurable.subtype_mk (measurable_pi_iff.mpr fun n ↦
    ((Topology.DirectedInverseLimit.measurable_proj n).comp measurable_fst).prodMk
      ((Topology.DirectedInverseLimit.measurable_proj n).comp measurable_snd))

/-- Normalized uniform directed-edge measure on `V n × V n` supported on `G n`. -/
noncomputable def edgeLevelMeasure {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, MeasurableSpace (V n)] (G : ∀ n, SimpleGraph (V n)) (n : ℕ) : Measure (V n × V n) :=
  if dirEdgeCount (G n) = 0 then 0
  else (dirEdgeCount (G n) : ℝ≥0∞)⁻¹ •
    (Measure.count.restrict {p : V n × V n | (G n).Adj p.1 p.2})

lemma edgeLevelMeasure_def {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, MeasurableSpace (V n)] (G : ∀ n, SimpleGraph (V n)) (n : ℕ) :
    edgeLevelMeasure G n =
      if dirEdgeCount (G n) = 0 then 0
      else (dirEdgeCount (G n) : ℝ≥0∞)⁻¹ •
        (Measure.count.restrict {p : V n × V n | (G n).Adj p.1 p.2}) := by rfl

lemma edgeLevelMeasure_apply {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    (G : ∀ n, SimpleGraph (V n)) (n : ℕ) (Q : Set (V n × V n)) :
    edgeLevelMeasure G n Q =
      ((Q ∩ {p : V n × V n | (G n).Adj p.1 p.2}).ncard : ℝ≥0∞) /
        (dirEdgeCount (G n) : ℝ≥0∞) := by
  rw [edgeLevelMeasure_def]; split_ifs with h0
  · have hadj0 : {p : V n × V n | (G n).Adj p.1 p.2}.ncard = 0 := by
      rwa [← dirEdgeCount_eq_ncard_adjSet]
    simp [h0, (Set.ncard_eq_zero (Set.toFinite _)).mp hadj0]
  · rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.of_discrete,
      Measure.count_apply MeasurableSet.of_discrete,
      ← (Set.toFinite _).cast_ncard_eq, ENat.toENNReal_coe, div_eq_mul_inv, mul_comm]

private lemma isInverseMeasureFamily_edge {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) :
    IsInverseMeasureFamily (pairBond f) (edgeLevelMeasure G) where
  map_self n p := Prod.ext (bondSeq_le_rfl f (le_refl n) p.1) (bondSeq_le_rfl f (le_refl n) p.2)
  map_comp _ _ _ h12 h23 p := Prod.ext (bondSeq_trans f h12 h23 p.1) (bondSeq_trans f h12 h23 p.2)
  measurePreserving {m n} hmn := by
    refine ⟨Measurable.of_discrete, ?_⟩
    induction n with
    | zero =>
      obtain rfl := Nat.le_zero.mp hmn
      simp [show pairBond f hmn = id from funext fun p ↦
        Prod.ext (bondSeq_le_rfl f hmn p.1) (bondSeq_le_rfl f hmn p.2)]
    | succ n ih =>
      by_cases hm : m = n + 1
      · subst hm; simp [show pairBond f hmn = id from funext fun p ↦
          Prod.ext (bondSeq_le_rfl f hmn p.1) (bondSeq_le_rfl f hmn p.2)]
      · have hle : m ≤ n := Nat.lt_succ_iff.mp (lt_of_le_of_ne hmn hm)
        have hcomp : pairBond f hmn = pairBond f hle ∘ fun p ↦ (f n p.1, f n p.2) :=
          funext fun p ↦ Prod.ext (bondSeq_succ f hle p.1) (bondSeq_succ f hle p.2)
        rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
        suffices hstep : (edgeLevelMeasure G (n + 1)).map (fun p ↦ (f n p.1, f n p.2)) =
            edgeLevelMeasure G n by rw [hstep]; exact ih hle
        ext Q _; rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
          edgeLevelMeasure_apply, edgeLevelMeasure_apply]
        rcases hprop.2.2 with ⟨c, hcard, _, hefib⟩
        have hpre := ncard_preimage_eq_const_mul
          (fun p : V (n + 1) × V (n + 1) ↦ (f n p.1, f n p.2))
          Q (fun p ↦ (G (n + 1)).Adj p.1 p.2) (fun p ↦ (G n).Adj p.1 p.2) (c n)
          (fun p hp ↦ hprop.1 n p.1 p.2 hp)
          (fun p _ hp ↦ by simpa [Prod.ext_iff] using hefib n p.1 p.2 hp)
        rw [hpre, dirEdgeCount_eq_mul_of_regular (G (n + 1)) (hprop.2.1 (n + 1)),
          dirEdgeCount_eq_mul_of_regular (G n) (hprop.2.1 n), (hcard n).2,
          show d * (c n * Fintype.card (V n)) = c n * (d * Fintype.card (V n)) by ring,
          Nat.cast_mul, Nat.cast_mul]
        exact ENNReal.mul_div_mul_left _ _
          (Nat.cast_ne_zero.mpr (by have := (hcard n).1; omega)) (ENNReal.natCast_ne_top _)

private lemma isSimplyMaximal_pair {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) : IsSimplyMaximal (fun n ↦ V n × V n) (pairBond f) := by
  have hmaxV := hprop.isSimplyMaximal
  let x₀ := hmaxV.nonempty.some
  refine ⟨⟨⟨fun n ↦ (x₀.1 n, x₀.1 n), fun _ _ h ↦ Prod.ext (x₀.2 h) (x₀.2 h)⟩⟩, fun n p ↦ ?_⟩
  obtain ⟨x, hx⟩ := hmaxV.surjective_proj n p.1; obtain ⟨y, hy⟩ := hmaxV.surjective_proj n p.2
  exact ⟨⟨fun k ↦ (x.1 k, y.1 k), fun _ _ h ↦ Prod.ext (x.2 h) (y.2 h)⟩, Prod.ext hx hy⟩

private lemma isSigmaAdditiveOnCylinder_pair {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, Nonempty (V n)] [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) :
    IsSigmaAdditiveOnCylinder (pairBond f) (edgeLevelMeasure G) := by
  have : IsInverseMeasureFamily (pairBond f) (edgeLevelMeasure G) :=
    isInverseMeasureFamily_edge hprop
  exact isSigmaAdditiveOnCylinder_of_finite (edgeLevelMeasure G) (isSimplyMaximal_pair hprop)

/-- Canonical inverse-limit edge measure `η` on `InvLimVert V f × InvLimVert V f`. -/
noncomputable def invLimEdgeMeasure {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n) {d : ℕ}
    (hprop : IsDProperSeq G f d) : Measure (InvLimVert V f × InvLimVert V f) :=
  let _ := isInverseMeasureFamily_edge hprop
  (MeasureTheory.inverseLimitMeasure (pairBond f) (edgeLevelMeasure G)
    (isSigmaAdditiveOnCylinder_pair hprop)).map (invLimPairEquiv f)

lemma invLimEdgeMeasure_proj {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) (n : ℕ) (Q : Set (V n × V n)) :
    invLimEdgeMeasure G f hprop {p : InvLimVert V f × InvLimVert V f | (p.1.1 n, p.2.1 n) ∈ Q} =
      ((Q ∩ {p : V n × V n | (G n).Adj p.1 p.2}).ncard : ℝ≥0∞) /
        (dirEdgeCount (G n) : ℝ≥0∞) := by
  have : IsInverseMeasureFamily (pairBond f) (edgeLevelMeasure G) :=
    isInverseMeasureFamily_edge hprop
  have hm : MeasurableSet {p : InvLimVert V f × InvLimVert V f | (p.1.1 n, p.2.1 n) ∈ Q} :=
    ((Topology.DirectedInverseLimit.measurable_proj n).prodMap
      (Topology.DirectedInverseLimit.measurable_proj n)) MeasurableSet.of_discrete
  rw [invLimEdgeMeasure, Measure.map_apply (invLimPairEquiv f).measurable hm]
  have hpre : invLimPairEquiv f ⁻¹' {p | (p.1.1 n, p.2.1 n) ∈ Q} =
      Topology.DirectedInverseLimit.proj (P := fun n ↦ V n × V n) (f := pairBond f) n ⁻¹' Q := rfl
  rw [hpre, MeasureTheory.inverseLimitMeasure_preimage_proj _ _ _ n MeasurableSet.of_discrete,
    edgeLevelMeasure_apply]

lemma measurePreserving_proj_edge {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, Nonempty (V n)] [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) (n : ℕ) :
    MeasurePreserving (fun p : InvLimVert V f × InvLimVert V f ↦ (p.1.1 n, p.2.1 n))
      (invLimEdgeMeasure G f hprop) (edgeLevelMeasure G n) := by
  have hm : Measurable (fun p : InvLimVert V f × InvLimVert V f ↦ (p.1.1 n, p.2.1 n)) :=
    ((Topology.DirectedInverseLimit.measurable_proj n).comp measurable_fst).prodMk
      ((Topology.DirectedInverseLimit.measurable_proj n).comp measurable_snd)
  refine ⟨hm, ?_⟩
  ext Q _
  rw [Measure.map_apply hm MeasurableSet.of_discrete]
  exact (invLimEdgeMeasure_proj hprop n Q).trans (edgeLevelMeasure_apply G n Q).symm

lemma isProbabilityMeasure_invLimEdgeMeasure {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, Nonempty (V n)] [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n) {d : ℕ}
    (hprop : IsDProperSeq G f d) (hd : 1 ≤ d) :
    IsProbabilityMeasure (invLimEdgeMeasure G f hprop) := by
  refine ⟨?_⟩
  have heq : (Set.univ : Set (InvLimVert V f × InvLimVert V f)) =
      {p | (p.1.1 0, p.2.1 0) ∈ (Set.univ : Set (V 0 × V 0))} := by ext; simp
  rw [heq, invLimEdgeMeasure_proj hprop 0 Set.univ, Set.univ_inter,
    ← dirEdgeCount_eq_ncard_adjSet]
  refine ENNReal.div_self (Nat.cast_ne_zero.mpr ?_) (ENNReal.natCast_ne_top _)
  rw [dirEdgeCount_eq_mul_of_regular (G 0) (hprop.2.1 0)]
  exact Nat.mul_ne_zero (by omega) Fintype.card_ne_zero

lemma invLimEdgeMeasure_compl_adjSet {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, Nonempty (V n)] [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n) {d : ℕ}
    (hprop : IsDProperSeq G f d) :
    invLimEdgeMeasure G f hprop (invLimGraph G f).adjSetᶜ = 0 := by
  have heq : (invLimGraph G f).adjSetᶜ =
      ⋃ n : ℕ, {p : InvLimVert V f × InvLimVert V f |
        (p.1.1 n, p.2.1 n) ∈ {q : V n × V n | ¬ (G n).Adj q.1 q.2}} := by
    ext p; simp [SimpleGraph.mem_adjSet]
  rw [heq]; refine measure_iUnion_null fun n ↦ ?_
  rw [invLimEdgeMeasure_proj hprop n {q : V n × V n | ¬ (G n).Adj q.1 q.2}]
  have hemp : {q : V n × V n | ¬ (G n).Adj q.1 q.2} ∩
      {p : V n × V n | (G n).Adj p.1 p.2} = ∅ := by ext q; simp
  simp [hemp]

lemma invLimEdgeMeasure_map_swap {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n) {d : ℕ}
    (hprop : IsDProperSeq G f d) :
    (invLimEdgeMeasure G f hprop).map Prod.swap = invLimEdgeMeasure G f hprop := by
  have : IsInverseMeasureFamily (pairBond f) (edgeLevelMeasure G) :=
    isInverseMeasureFamily_edge hprop
  let μlim := MeasureTheory.inverseLimitMeasure (pairBond f) (edgeLevelMeasure G)
    (isSigmaAdditiveOnCylinder_pair hprop)
  have : ∀ n, IsFiniteMeasure (edgeLevelMeasure G n) := fun n ↦ ⟨by
    rw [edgeLevelMeasure_apply, Set.univ_inter, ← dirEdgeCount_eq_ncard_adjSet]
    by_cases h0 : dirEdgeCount (G n) = 0
    · simp [h0]
    · rw [ENNReal.div_self (Nat.cast_ne_zero.mpr h0) (ENNReal.natCast_ne_top _)]
      exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure μlim := MeasureTheory.isFiniteMeasure_inverseLimitMeasure _ _ _
  let sw : Topology.DirectedInverseLimit (fun n ↦ V n × V n) (pairBond f) →
      Topology.DirectedInverseLimit (fun n ↦ V n × V n) (pairBond f) :=
    fun z ↦ ⟨fun n ↦ (z.1 n).swap, fun _ _ h ↦ Prod.ext (congrArg Prod.snd (z.2 h))
      (congrArg Prod.fst (z.2 h))⟩
  have hsw_meas : Measurable sw := Measurable.subtype_mk (measurable_pi_iff.mpr fun n ↦
    measurable_swap.comp (Topology.DirectedInverseLimit.measurable_proj n))
  have hsw_eq : μlim.map sw = μlim := by
    refine MeasureTheory.inverseLimitMeasure_unique _ _ _ (μlim.map sw) fun n ↦
      ⟨Topology.DirectedInverseLimit.measurable_proj n, ?_⟩
    rw [Measure.map_map (Topology.DirectedInverseLimit.measurable_proj n) hsw_meas]
    have hcomp : Topology.DirectedInverseLimit.proj (P := fun n ↦ V n × V n)
        (f := pairBond f) n ∘ sw =
        Prod.swap ∘ Topology.DirectedInverseLimit.proj (P := fun n ↦ V n × V n)
          (f := pairBond f) n := rfl
    rw [hcomp,
      ← Measure.map_map measurable_swap (Topology.DirectedInverseLimit.measurable_proj n),
      (MeasureTheory.measurePreserving_proj _ _ _ n).map_eq]
    ext Q _; rw [Measure.map_apply measurable_swap MeasurableSet.of_discrete,
      edgeLevelMeasure_apply, edgeLevelMeasure_apply]
    have hcard : (Prod.swap ⁻¹' Q ∩ {p : V n × V n | (G n).Adj p.1 p.2}).ncard =
        (Q ∩ {p : V n × V n | (G n).Adj p.1 p.2}).ncard :=
      Set.ncard_congr (fun p _ ↦ p.swap) (fun p hp ↦ ⟨hp.1, hp.2.symm⟩)
        (fun _ _ _ _ h ↦ Prod.swap_injective h) fun q ⟨hq, hadj⟩ ↦
          ⟨q.swap, ⟨by simpa using hq, hadj.symm⟩, Prod.swap_swap q⟩
    rw [hcard]
  have hcomm : Prod.swap ∘ invLimPairEquiv f = invLimPairEquiv f ∘ sw := rfl
  rw [invLimEdgeMeasure, Measure.map_map measurable_swap (invLimPairEquiv f).measurable, hcomm,
    ← Measure.map_map (invLimPairEquiv f).measurable hsw_meas, hsw_eq]

end InverseSystem

end Papers.arxiv_2512_17071
