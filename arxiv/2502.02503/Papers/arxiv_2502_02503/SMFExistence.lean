module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "Near-Feasible Solutions to
   Complex Stable Matching Problems", arXiv:2502.02503, https://arxiv.org/abs/2502.02503.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2502_02503.Polyhedra

import CslibFrontier.Foundations.Analysis.Brouwer.Simplex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Stable Multicommodity Flows: Definitions and Fractional Existence

Formalization of Section 2 (`main.tex:168-197`), Section 2.3 (`main.tex:272-294`), and the
existence of fractional stable multicommodity flows (`main.tex:592-594`) from Gergely Csáji,
*Near-Feasible Solutions to Complex Stable Matching Problems* (`arXiv:2502.02503`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using
`Cslib.Brouwer.exists_isFixedPt_cube_of_finite`.

## Main definitions

- `SMFInstance`: an instance of Stable Multicommodity Flow (`SMF`) with directed arcs, commodity
  source-sink pairs `(src j, dst j)` (`src j ≠ dst j`), integer aggregate capacities `cap`,
  commodity capacities `capComm`, vertex weak preferences `vertPref`, and arc weak preferences
  `arcPref`.
- `SMFInstance.IsFlow`, `SMFInstance.IsMulticommodityFlow`,
  `SMFInstance.IsIntegralMulticommodityFlow`, `SMFInstance.flowSize`, `SMFInstance.aggFlowSize`.
- `DirectedWalk`, `SMFInstance.IsBlockingWalk`, `SMFInstance.IsStable`: blocking walks
  (Definition 5) and stability (Definition 6).

## Main results

- `SMFInstance.isStable_of_refinement`: tie-breaking preserves stability (`main.tex:592`).
- `smf_exists_fractional_stable_flow`: unconditional existence of a fractional stable
  multicommodity flow with zero inflow into every source and zero outflow from every sink, via
  the Fleiner–Király–Pap continuous operator and Brouwer's fixed-point theorem.
-/

public section

namespace Papers.arxiv_2502_02503

open Finset Set

/-! ## Stable Multicommodity Flow Model (Definitions 5 and 6) -/

/-- An instance of **Stable Multicommodity Flow (`SMF`)** (`main.tex:168-197, 274-292`):
a directed graph `(V, arcs)` with `k` commodities, distinguished source-sink pairs
`src j ≠ dst j`, integer aggregate capacities `cap` and commodity capacities `capComm`, vertex
weak preferences `vertPref j v` over incident arcs, and arc weak preferences `arcPref a` over
commodities. -/
@[ext]
structure SMFInstance (V : Type*) (k : ℕ) where
  /-- Set of directed arcs `𝒜 ⊆ V × V`. -/
  arcs : Finset (V × V)
  /-- Source vertex `s^j` of each commodity `j : Fin k`. -/
  src : Fin k → V
  /-- Sink vertex `t^j` of each commodity `j : Fin k`. -/
  dst : Fin k → V
  /-- Source and sink are distinguished vertices (`main.tex:171`). -/
  src_ne_dst : ∀ j, src j ≠ dst j
  /-- Aggregate integer arc capacities `c : 𝒜 → ℤ₊`. -/
  cap : V × V → ℕ
  /-- Commodity-specific integer arc capacities `c^j : 𝒜 → ℤ₊`. -/
  capComm : Fin k → V × V → ℕ
  /-- Vertex weak preference orders `≽_v^j` over arcs. -/
  vertPref : Fin k → V → WeakPref (V × V)
  /-- Arc weak preference orders `≽_a` over commodities. -/
  arcPref : V × V → WeakPref (Fin k)

/-- A directed walk `W = (v_1, a_1, v_2, ..., a_{l-1}, v_l)` (`l ≥ 2`) in `I` (`main.tex:276`),
represented by its nonempty list of directed arcs `arcsList` with consecutive endpoints matching. -/
@[ext]
structure DirectedWalk {V : Type*} {k : ℕ} (I : SMFInstance V k) where
  /-- Nonempty sequence of arcs `(a_1, ..., a_{l-1})`. -/
  arcsList : List I.arcs
  /-- A walk has at least one arc (`l ≥ 2`). -/
  nonempty : arcsList ≠ []
  /-- Consecutive arcs share an intermediate vertex (`a_i = v_i v_{i+1}`). -/
  chain : ∀ (i : ℕ) (hi : i + 1 < arcsList.length),
    (arcsList[i]'(Nat.lt_of_succ_lt hi)).1.2 = (arcsList[i + 1]'hi).1.1

namespace DirectedWalk

variable {V : Type*} {k : ℕ} {I : SMFInstance V k}

/-- First arc `a_1` of the walk. -/
@[expose]
def firstArc (W : DirectedWalk I) : I.arcs :=
  W.arcsList[0]'(List.length_pos_of_ne_nil W.nonempty)

/-- Last arc `a_{l-1}` of the walk. -/
@[expose]
def lastArc (W : DirectedWalk I) : I.arcs :=
  W.arcsList[W.arcsList.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil W.nonempty)
    Nat.zero_lt_one)

/-- Start vertex `v_1` of the walk. -/
@[expose]
def startVert (W : DirectedWalk I) : V := W.firstArc.1.1

/-- End vertex `v_l` of the walk. -/
@[expose]
def endVert (W : DirectedWalk I) : V := W.lastArc.1.2

theorem firstArc_mem (W : DirectedWalk I) : W.firstArc ∈ W.arcsList :=
  List.getElem_mem _

theorem lastArc_mem (W : DirectedWalk I) : W.lastArc ∈ W.arcsList :=
  List.getElem_mem _

theorem startVert_eq (W : DirectedWalk I) : W.startVert = W.firstArc.1.1 := by
  unfold startVert; rfl

theorem endVert_eq (W : DirectedWalk I) : W.endVert = W.lastArc.1.2 := by
  unfold endVert; rfl

end DirectedWalk

namespace SMFInstance

variable {V : Type*} {k : ℕ}

/-- Replace aggregate capacities `cap` and commodity capacities `capComm` of `I`. -/
@[expose]
def withCap (I : SMFInstance V k) (c' : V × V → ℕ) (cComm' : Fin k → V × V → ℕ) :
    SMFInstance V k where
  arcs := I.arcs
  src := I.src
  dst := I.dst
  src_ne_dst := I.src_ne_dst
  cap := c'
  capComm := cComm'
  vertPref := I.vertPref
  arcPref := I.arcPref

/-- Replace vertex and arc preference profiles of `I`. -/
@[expose]
def withPref (I : SMFInstance V k) (vp : Fin k → V → WeakPref (V × V))
    (ap : V × V → WeakPref (Fin k)) : SMFInstance V k where
  arcs := I.arcs
  src := I.src
  dst := I.dst
  src_ne_dst := I.src_ne_dst
  cap := I.cap
  capComm := I.capComm
  vertPref := vp
  arcPref := ap

/-- Total outgoing flow `∑_{a ∈ δ(v)} f(a)` at vertex `v` (`main.tex:175`). -/
noncomputable def outFlow (I : SMFInstance V k) (f : I.arcs → ℝ) (v : V) : ℝ := by
  classical
  exact ∑ a : I.arcs, if a.1.1 = v then f a else 0

theorem outFlow_eq [DecidableEq V] (I : SMFInstance V k) (f : I.arcs → ℝ) (v : V) :
    I.outFlow f v = ∑ a : I.arcs, if a.1.1 = v then f a else 0 := by
  classical
  unfold outFlow
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> rfl

/-- Total incoming flow `∑_{a ∈ ρ(v)} f(a)` at vertex `v` (`main.tex:175`). -/
noncomputable def inFlow (I : SMFInstance V k) (f : I.arcs → ℝ) (v : V) : ℝ := by
  classical
  exact ∑ a : I.arcs, if a.1.2 = v then f a else 0

theorem inFlow_eq [DecidableEq V] (I : SMFInstance V k) (f : I.arcs → ℝ) (v : V) :
    I.inFlow f v = ∑ a : I.arcs, if a.1.2 = v then f a else 0 := by
  classical
  unfold inFlow
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> rfl

/-- Size `|f^j| := ∑_{a ∈ δ(s^j)} f^j(a)` of a single-commodity flow (`main.tex:183`). -/
noncomputable def flowSize (I : SMFInstance V k) (f : I.arcs → ℝ) (j : Fin k) : ℝ :=
  I.outFlow f (I.src j)

theorem flowSize_eq (I : SMFInstance V k) (f : I.arcs → ℝ) (j : Fin k) :
    I.flowSize f j = I.outFlow f (I.src j) := by
  unfold flowSize; rfl

/-- Aggregate flow size `|f| := ∑_{j ∈ [k]} |f^j|` (`main.tex:196`). -/
noncomputable def aggFlowSize (I : SMFInstance V k) (f : Fin k → I.arcs → ℝ) : ℝ :=
  ∑ j : Fin k, I.flowSize (f j) j

theorem aggFlowSize_eq (I : SMFInstance V k) (f : Fin k → I.arcs → ℝ) :
    I.aggFlowSize f = ∑ j : Fin k, I.flowSize (f j) j := by
  unfold aggFlowSize; rfl

/-- A valid flow `f^j : 𝒜 → ℝ₊` for commodity `j` (`main.tex:171-181`): nonnegative, bounded by
`c^j(a)`, and satisfying Kirchhoff's law at every `v ∉ {s^j, t^j}`. -/
def IsFlow (I : SMFInstance V k) (j : Fin k) (f : I.arcs → ℝ) : Prop :=
  (∀ a, 0 ≤ f a ∧ f a ≤ I.capComm j a.1) ∧
  ∀ v, v ≠ I.src j → v ≠ I.dst j → I.outFlow f v = I.inFlow f v

theorem isFlow_iff (I : SMFInstance V k) (j : Fin k) (f : I.arcs → ℝ) :
    I.IsFlow j f ↔
      (∀ a, 0 ≤ f a ∧ f a ≤ I.capComm j a.1) ∧
      ∀ v, v ≠ I.src j → v ≠ I.dst j → I.outFlow f v = I.inFlow f v := Iff.rfl

/-- A valid multicommodity flow (`main.tex:187-194`): each `f^j` is a valid flow and total flow
on each arc does not exceed `c(a)`. -/
def IsMulticommodityFlow (I : SMFInstance V k) (f : Fin k → I.arcs → ℝ) : Prop :=
  (∀ j, I.IsFlow j (f j)) ∧ ∀ a : I.arcs, ∑ j : Fin k, f j a ≤ I.cap a.1

theorem isMulticommodityFlow_iff (I : SMFInstance V k) (f : Fin k → I.arcs → ℝ) :
    I.IsMulticommodityFlow f ↔
      (∀ j, I.IsFlow j (f j)) ∧ ∀ a : I.arcs, ∑ j : Fin k, f j a ≤ I.cap a.1 := Iff.rfl

/-- An integral multicommodity flow has every `f^j(a) ∈ ℕ`. -/
def IsIntegralMulticommodityFlow (I : SMFInstance V k) (f : Fin k → I.arcs → ℝ) : Prop :=
  I.IsMulticommodityFlow f ∧ ∀ j a, ∃ n : ℕ, f j a = n

theorem isIntegralMulticommodityFlow_iff (I : SMFInstance V k) (f : Fin k → I.arcs → ℝ) :
    I.IsIntegralMulticommodityFlow f ↔
      I.IsMulticommodityFlow f ∧ ∀ j a, ∃ n : ℕ, f j a = n := Iff.rfl

/-- **Definition 5 (`main.tex:278-286`)**: a directed walk `W` blocks multicommodity flow `f` for
commodity `j`. -/
def IsBlockingWalk (I : SMFInstance V k) (f : Fin k → I.arcs → ℝ) (j : Fin k)
    (W : DirectedWalk I) : Prop :=
  (∀ a ∈ W.arcsList, f j a < I.capComm j a.1) ∧
  (W.startVert = I.src j ∨
    ∃ b : I.arcs, b.1.1 = W.startVert ∧ 0 < f j b ∧
      (I.vertPref j W.startVert).gt W.firstArc.1 b.1) ∧
  (W.endVert = I.dst j ∨
    ∃ b : I.arcs, b.1.2 = W.endVert ∧ 0 < f j b ∧
      (I.vertPref j W.endVert).gt W.lastArc.1 b.1) ∧
  (∀ a ∈ W.arcsList, ∑ r : Fin k, f r a = I.cap a.1 →
    ∃ j' : Fin k, j' ≠ j ∧ 0 < f j' a ∧ (I.arcPref a.1).gt j j')

theorem isBlockingWalk_iff (I : SMFInstance V k) (f : Fin k → I.arcs → ℝ) (j : Fin k)
    (W : DirectedWalk I) :
    I.IsBlockingWalk f j W ↔
      (∀ a ∈ W.arcsList, f j a < I.capComm j a.1) ∧
      (W.startVert = I.src j ∨
        ∃ b : I.arcs, b.1.1 = W.startVert ∧ 0 < f j b ∧
          (I.vertPref j W.startVert).gt W.firstArc.1 b.1) ∧
      (W.endVert = I.dst j ∨
        ∃ b : I.arcs, b.1.2 = W.endVert ∧ 0 < f j b ∧
          (I.vertPref j W.endVert).gt W.lastArc.1 b.1) ∧
      (∀ a ∈ W.arcsList, ∑ r : Fin k, f r a = I.cap a.1 →
        ∃ j' : Fin k, j' ≠ j ∧ 0 < f j' a ∧ (I.arcPref a.1).gt j j') := Iff.rfl

/-- **Definition 6 (`main.tex:288-290`)**: a multicommodity flow `f` is stable if no walk blocks
it for any commodity. -/
def IsStable (I : SMFInstance V k) (f : Fin k → I.arcs → ℝ) : Prop :=
  ∀ j W, ¬ I.IsBlockingWalk f j W

theorem isStable_iff (I : SMFInstance V k) (f : Fin k → I.arcs → ℝ) :
    I.IsStable f ↔ ∀ j W, ¬ I.IsBlockingWalk f j W := Iff.rfl

/-- Stability under strict tie-broken preferences implies stability under the original weak
preferences (`main.tex:592`). -/
theorem isStable_of_refinement (I : SMFInstance V k)
    (vp : Fin k → V → WeakPref (V × V)) (ap : V × V → WeakPref (Fin k))
    (hrefV : ∀ j v a b, (I.vertPref j v).gt a b → (vp j v).gt a b)
    (hrefA : ∀ a j₁ j₂, (I.arcPref a).gt j₁ j₂ → (ap a).gt j₁ j₂)
    {f : Fin k → I.arcs → ℝ} (hstab : (I.withPref vp ap).IsStable f) : I.IsStable f := by
  intro j W ⟨hcap, hstart, hend, hagg⟩
  let W' : DirectedWalk (I.withPref vp ap) := ⟨W.arcsList, W.nonempty, W.chain⟩
  refine hstab j W' ⟨hcap, ?_, ?_, fun a ha hsat => ?_⟩
  · rcases hstart with hs | ⟨b, hb1, hfb, hgt⟩
    · exact Or.inl hs
    · exact Or.inr ⟨b, hb1, hfb, hrefV j W.startVert W.firstArc.1 b.1 hgt⟩
  · rcases hend with ht | ⟨b, hb2, hfb, hgt⟩
    · exact Or.inl ht
    · exact Or.inr ⟨b, hb2, hfb, hrefV j W.endVert W.lastArc.1 b.1 hgt⟩
  · obtain ⟨j', hne, hf', hgt⟩ := hagg a ha hsat
    exact ⟨j', hne, hf', hrefA a.1 j j' hgt⟩

end SMFInstance

/-! ## Greedy-Fill Sum Identity and Unconditional Fractional SMF Existence -/

/-- Every nonempty finite set has a maximum under any `WeakPref`. -/
private theorem exists_best_of_weakPref {α : Type*} (p : WeakPref α) :
    ∀ (S : Finset α), S.Nonempty → ∃ a₀ ∈ S, ∀ b ∈ S, p.ge a₀ b := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | @insert x s hx ih =>
    intro _
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨x, Finset.mem_singleton_self x, fun b hb => by
        rw [Finset.mem_singleton.1 hb]; exact p.refl x⟩
    · obtain ⟨a₀, ha₀s, hbest⟩ := ih hne
      rcases p.total x a₀ with hxa | hax
      · refine ⟨x, Finset.mem_insert_self x s, fun b hb => ?_⟩
        rcases Finset.mem_insert.1 hb with rfl | hbs
        · exact p.refl b
        · exact p.trans hxa (hbest b hbs)
      · refine ⟨a₀, Finset.mem_insert_of_mem ha₀s, fun b hb => ?_⟩
        rcases Finset.mem_insert.1 hb with rfl | hbs
        · exact hax
        · exact hbest b hbs

/-- Every nonempty finite set has a minimum (worst) element under any `WeakPref`. -/
private theorem exists_worst_of_weakPref {α : Type*} (p : WeakPref α)
    (S : Finset α) (hS : S.Nonempty) : ∃ a₀ ∈ S, ∀ b ∈ S, p.ge b a₀ := by
  let pRev : WeakPref α :=
    { ge := fun a b => p.ge b a
      refl := p.refl
      trans := fun h1 h2 => p.trans h2 h1
      total := fun a b => (p.total a b).symm }
  exact exists_best_of_weakPref pRev S hS

/-- **Greedy-fill sum identity**: given a strict preference `p` on a finite set `S`, nonnegative
capacities `u : α → ℝ`, and budget `B ≥ 0`, filling elements in order of `p` allocates total mass
`min B (∑ a ∈ S, u a)`. -/
private theorem greedy_fill_sum {α : Type*} (p : WeakPref α) (hp : p.IsStrict)
    [DecidableRel p.gt] :
    ∀ (n : ℕ) (S : Finset α), S.card = n →
      ∀ (u : α → ℝ), (∀ a ∈ S, 0 ≤ u a) → ∀ B : ℝ, 0 ≤ B →
        (∑ a ∈ S, min (u a) (max 0 (B - ∑ b ∈ S.filter (fun b => p.gt b a), u b))) =
          min B (∑ a ∈ S, u a) := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hcard u _ B hB
    have hS : S = ∅ := Finset.card_eq_zero.1 hcard
    subst hS
    simp [min_eq_right hB]
  | succ n ih =>
    intro S hcard u hu B hB
    have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨a₀, ha₀S, hbest⟩ := exists_best_of_weakPref p S hSne
    let S' : Finset α := S.erase a₀
    have hS'card : S'.card = n := by
      have h := Finset.card_erase_add_one ha₀S
      change S'.card + 1 = S.card at h
      omega
    have ha₀_top : S.filter (fun b => p.gt b a₀) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro b hb hgt
      exact ((p.gt_iff b a₀).1 hgt).2 (hbest b hb)
    have hfilt_eq (a : α) (ha : a ∈ S') :
        S.filter (fun b => p.gt b a) = insert a₀ (S'.filter (fun b => p.gt b a)) := by
      have hne : a ≠ a₀ := (Finset.mem_erase.1 ha).1
      have haS : a ∈ S := (Finset.mem_erase.1 ha).2
      have ha₀_gt : p.gt a₀ a :=
        (WeakPref.IsStrict.gt_iff_ge_and_ne hp).2 ⟨hbest a haS, hne.symm⟩
      ext b
      simp only [Finset.mem_filter, Finset.mem_insert, S', Finset.mem_erase]
      constructor
      · rintro ⟨hbS, hgt⟩
        by_cases hba : b = a₀
        · exact Or.inl hba
        · exact Or.inr ⟨⟨hba, hbS⟩, hgt⟩
      · rintro (rfl | ⟨⟨_, hbS⟩, hgt⟩)
        · exact ⟨ha₀S, ha₀_gt⟩
        · exact ⟨hbS, hgt⟩
    let B' : ℝ := max 0 (B - u a₀)
    have hB' : 0 ≤ B' := le_max_left 0 _
    have hsum_split :
        (∑ a ∈ S, min (u a) (max 0 (B - ∑ b ∈ S.filter (fun b => p.gt b a), u b))) =
          min (u a₀) B +
          ∑ a ∈ S', min (u a) (max 0 (B' - ∑ b ∈ S'.filter (fun b => p.gt b a), u b)) := by
      rw [← Finset.add_sum_erase S _ ha₀S]
      congr 1
      · rw [ha₀_top, Finset.sum_empty, sub_zero, max_eq_right hB]
      · refine Finset.sum_congr rfl fun a ha => ?_
        have hnot : a₀ ∉ S'.filter (fun b => p.gt b a) := by simp [S']
        rw [hfilt_eq a ha, Finset.sum_insert hnot]
        congr 1
        have hR : 0 ≤ ∑ b ∈ S'.filter (fun b => p.gt b a), u b :=
          Finset.sum_nonneg fun b hb => hu b (Finset.mem_of_mem_erase (Finset.mem_filter.1 hb).1)
        dsimp only [B']
        rcases le_total (u a₀) B with hle | hle
        · rw [max_eq_right (sub_nonneg.2 hle)]; ring_nf
        · rw [max_eq_left (sub_nonpos.2 hle), zero_sub, max_eq_left (by linarith),
            max_eq_left (by linarith)]
    rw [hsum_split, ih S' hS'card u (fun a ha => hu a (Finset.mem_of_mem_erase ha)) B' hB']
    rw [← Finset.add_sum_erase S u ha₀S]
    have hT : 0 ≤ ∑ a ∈ S', u a :=
      Finset.sum_nonneg fun a ha => hu a (Finset.mem_of_mem_erase ha)
    have hua₀ : 0 ≤ u a₀ := hu a₀ ha₀S
    dsimp only [B']
    rcases le_total B (u a₀) with hle | hle
    · rw [min_eq_right hle, max_eq_left (sub_nonpos.2 hle), min_eq_left hT, add_zero,
        min_eq_left (by linarith)]
    · rw [min_eq_left hle, max_eq_right (sub_nonneg.2 hle)]
      rcases le_total (B - u a₀) (∑ a ∈ S', u a) with h2 | h2
      · rw [min_eq_left h2, min_eq_left (by linarith)]; ring
      · rw [min_eq_right h2, min_eq_right (by linarith)]

private theorem continuous_finset_sum' {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a t)
    have h2 : Continuous (fun x => ∑ i ∈ t, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    convert h1.add h2 using 1
    ext x
    exact Finset.sum_insert ha

section FKPOperator

variable {V : Type*} {k : ℕ}

private noncomputable def fkpFlow {I : SMFInstance V k}
    (x : Fin k × I.arcs × Bool → ℝ) (j : Fin k) (a : I.arcs) : ℝ :=
  min (x (j, a, false)) (x (j, a, true))

private noncomputable def fkpCEff (I : SMFInstance V k)
    (x : Fin k × I.arcs × Bool → ℝ) (j : Fin k) (a : I.arcs) : ℝ := by
  classical
  exact min (I.capComm j a.1 : ℝ)
    (max 0 ((I.cap a.1 : ℝ) -
      ∑ r ∈ Finset.univ.filter (fun r : Fin k => (I.arcPref a.1).gt r j), fkpFlow x r a))

private noncomputable def fkpAlphaHat (I : SMFInstance V k)
    (x : Fin k × I.arcs × Bool → ℝ) (j : Fin k) (a : I.arcs) : ℝ :=
  min (x (j, a, false)) (fkpCEff I x j a)

private noncomputable def fkpBetaHat (I : SMFInstance V k)
    (x : Fin k × I.arcs × Bool → ℝ) (j : Fin k) (a : I.arcs) : ℝ :=
  min (x (j, a, true)) (fkpCEff I x j a)

private noncomputable def fkpIv (I : SMFInstance V k)
    (x : Fin k × I.arcs × Bool → ℝ) (j : Fin k) (v : V) : ℝ := by
  classical
  exact ∑ b ∈ Finset.univ.filter (fun b : I.arcs => b.1.2 = v), fkpBetaHat I x j b

private noncomputable def fkpOv (I : SMFInstance V k)
    (x : Fin k × I.arcs × Bool → ℝ) (j : Fin k) (v : V) : ℝ := by
  classical
  exact ∑ a ∈ Finset.univ.filter (fun a : I.arcs => a.1.1 = v), fkpAlphaHat I x j a

private noncomputable def fkpOp (I : SMFInstance V k)
    (x : Fin k × I.arcs × Bool → ℝ) : Fin k × I.arcs × Bool → ℝ := by
  classical
  exact fun ⟨j, a, side⟩ =>
    match side with
    | false =>
      if a.1.2 = I.dst j then fkpCEff I x j a
      else if a.1.2 = I.src j then 0
      else min (fkpCEff I x j a) (max 0 (fkpOv I x j a.1.2 -
        ∑ b ∈ Finset.univ.filter (fun b : I.arcs =>
          b.1.2 = a.1.2 ∧ (I.vertPref j a.1.2).gt b.1 a.1), fkpBetaHat I x j b))
    | true =>
      if a.1.1 = I.src j then fkpCEff I x j a
      else if a.1.1 = I.dst j then 0
      else min (fkpCEff I x j a) (max 0 (fkpIv I x j a.1.1 -
        ∑ a' ∈ Finset.univ.filter (fun a' : I.arcs =>
          a'.1.1 = a.1.1 ∧ (I.vertPref j a.1.1).gt a'.1 a.1), fkpAlphaHat I x j a'))

private theorem fkpCEff_nonneg (I : SMFInstance V k)
    (x : Fin k × I.arcs × Bool → ℝ) (j : Fin k) (a : I.arcs) : 0 ≤ fkpCEff I x j a := by
  classical
  exact le_min (Nat.cast_nonneg _) (le_max_left 0 _)

private theorem fkpOp_bounds (I : SMFInstance V k)
    (x : Fin k × I.arcs × Bool → ℝ) (q : Fin k × I.arcs × Bool) :
    0 ≤ fkpOp I x q ∧ fkpOp I x q ≤ (I.capComm q.1 q.2.1.1 : ℝ) := by
  classical
  rcases q with ⟨j, a, side⟩
  have hle : fkpCEff I x j a ≤ (I.capComm j a.1 : ℝ) := min_le_left _ _
  have hnn : 0 ≤ fkpCEff I x j a := fkpCEff_nonneg I x j a
  cases side
  · simp only [fkpOp]
    split_ifs
    · exact ⟨hnn, hle⟩
    · exact ⟨le_rfl, Nat.cast_nonneg _⟩
    · exact ⟨le_min hnn (le_max_left 0 _), (min_le_left _ _).trans hle⟩
  · simp only [fkpOp]
    split_ifs
    · exact ⟨hnn, hle⟩
    · exact ⟨le_rfl, Nat.cast_nonneg _⟩
    · exact ⟨le_min hnn (le_max_left 0 _), (min_le_left _ _).trans hle⟩

private theorem fkpOp_continuous (I : SMFInstance V k) : Continuous (fkpOp I) := by
  classical
  have hflow (j : Fin k) (a : I.arcs) :
      Continuous (fun x : Fin k × I.arcs × Bool → ℝ => fkpFlow x j a) :=
    (continuous_apply (j, a, false)).min (continuous_apply (j, a, true))
  have hcEff (j : Fin k) (a : I.arcs) :
      Continuous (fun x : Fin k × I.arcs × Bool → ℝ => fkpCEff I x j a) :=
    continuous_const.min (continuous_const.max
      (continuous_const.sub (continuous_finset_sum' _ _ fun r _ => hflow r a)))
  have hαHat (j : Fin k) (a : I.arcs) :
      Continuous (fun x : Fin k × I.arcs × Bool → ℝ => fkpAlphaHat I x j a) :=
    (continuous_apply (j, a, false)).min (hcEff j a)
  have hβHat (j : Fin k) (a : I.arcs) :
      Continuous (fun x : Fin k × I.arcs × Bool → ℝ => fkpBetaHat I x j a) :=
    (continuous_apply (j, a, true)).min (hcEff j a)
  have hIv (j : Fin k) (v : V) :
      Continuous (fun x : Fin k × I.arcs × Bool → ℝ => fkpIv I x j v) :=
    continuous_finset_sum' _ _ fun b _ => hβHat j b
  have hOv (j : Fin k) (v : V) :
      Continuous (fun x : Fin k × I.arcs × Bool → ℝ => fkpOv I x j v) :=
    continuous_finset_sum' _ _ fun a _ => hαHat j a
  refine continuous_pi fun ⟨j, a, side⟩ => ?_
  cases side
  · simp only [fkpOp]
    split_ifs
    · exact hcEff j a
    · exact continuous_const
    · exact (hcEff j a).min (continuous_const.max
        ((hOv j a.1.2).sub (continuous_finset_sum' _ _ fun b _ => hβHat j b)))
  · simp only [fkpOp]
    split_ifs
    · exact hcEff j a
    · exact continuous_const
    · exact (hcEff j a).min (continuous_const.max
        ((hIv j a.1.1).sub (continuous_finset_sum' _ _ fun a' _ => hαHat j a')))

private theorem fkpOp_exists_fixed (I : SMFInstance V k) :
    ∃ x : Fin k × I.arcs × Bool → ℝ, fkpOp I x = x := by
  classical
  let κ := Fin k × I.arcs × Bool
  let M : ℝ := 1 + ∑ j : Fin k, ∑ a : I.arcs, (I.capComm j a.1 : ℝ)
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ ∑ j : Fin k, ∑ a : I.arcs, (I.capComm j a.1 : ℝ) :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun a _ => Nat.cast_nonneg _
    linarith
  have hcap_le_M (j : Fin k) (a : I.arcs) : (I.capComm j a.1 : ℝ) ≤ M := by
    have h1 : (I.capComm j a.1 : ℝ) ≤ ∑ a' : I.arcs, (I.capComm j a'.1 : ℝ) :=
      Finset.single_le_sum (f := fun a' : I.arcs => (I.capComm j a'.1 : ℝ))
        (fun a' _ => Nat.cast_nonneg _) (Finset.mem_univ a)
    have h2 : (∑ a' : I.arcs, (I.capComm j a'.1 : ℝ)) ≤
        ∑ j' : Fin k, ∑ a' : I.arcs, (I.capComm j' a'.1 : ℝ) :=
      Finset.single_le_sum (f := fun j' : Fin k => ∑ a' : I.arcs, (I.capComm j' a'.1 : ℝ))
        (fun j' _ => Finset.sum_nonneg fun a' _ => Nat.cast_nonneg _) (Finset.mem_univ j)
    linarith
  let G (y : κ → ℝ) : κ → ℝ := fun q => fkpOp I (fun p => M * y p) q / M
  have hG_maps : MapsTo G (Icc (0 : κ → ℝ) 1) (Icc 0 1) := by
    intro y _
    refine ⟨fun q => div_nonneg (fkpOp_bounds I _ q).1 hM_pos.le,
      fun q => (div_le_one hM_pos).2 ((fkpOp_bounds I _ q).2.trans (hcap_le_M q.1 q.2.1))⟩
  have hG_cont : ContinuousOn G (Icc (0 : κ → ℝ) 1) := by
    refine Continuous.continuousOn (continuous_pi fun q => ?_)
    have hscale : Continuous (fun y : κ → ℝ => fun p : κ => M * y p) :=
      continuous_pi fun p => continuous_const.mul (continuous_apply p)
    exact ((continuous_apply q).comp ((fkpOp_continuous I).comp hscale)).div_const M
  obtain ⟨y, _, hyFix⟩ := Cslib.Brouwer.exists_isFixedPt_cube_of_finite hG_maps hG_cont
  refine ⟨fun p => M * y p, ?_⟩
  ext q
  have hq : fkpOp I (fun p => M * y p) q / M = y q := congrFun hyFix q
  calc
    fkpOp I (fun p => M * y p) q = M * (fkpOp I (fun p => M * y p) q / M) := by
      field_simp [hM_pos.ne']
    _ = M * y q := by rw [hq]

private theorem fkpOp_fixed_props (I : SMFInstance V k)
    (hvp : ∀ j v, (I.vertPref j v).IsStrict) (hap : ∀ a, (I.arcPref a).IsStrict)
    {x : Fin k × I.arcs × Bool → ℝ} (hxFix : fkpOp I x = x) :
    let f : Fin k → I.arcs → ℝ := fun j a => fkpFlow x j a
    I.IsMulticommodityFlow f ∧ I.IsStable f ∧
    (∀ j (a : I.arcs), a.1.2 = I.src j → f j a = 0) ∧
    (∀ j (a : I.arcs), a.1.1 = I.dst j → f j a = 0) := by
  classical
  intro f
  let α : Fin k → I.arcs → ℝ := fun j a => x (j, a, false)
  let β : Fin k → I.arcs → ℝ := fun j a => x (j, a, true)
  have hα_eq (j : Fin k) (a : I.arcs) : α j a = fkpOp I x (j, a, false) :=
    (congrFun hxFix (j, a, false)).symm
  have hβ_eq (j : Fin k) (a : I.arcs) : β j a = fkpOp I x (j, a, true) :=
    (congrFun hxFix (j, a, true)).symm
  have hα_nonneg (j : Fin k) (a : I.arcs) : 0 ≤ α j a := by
    rw [hα_eq]; exact (fkpOp_bounds I x (j, a, false)).1
  have hβ_nonneg (j : Fin k) (a : I.arcs) : 0 ≤ β j a := by
    rw [hβ_eq]; exact (fkpOp_bounds I x (j, a, true)).1
  have hα_le_cEff (j : Fin k) (a : I.arcs) : α j a ≤ fkpCEff I x j a := by
    rw [hα_eq]; simp only [fkpOp]
    split_ifs
    · exact le_rfl
    · exact fkpCEff_nonneg I x j a
    · exact min_le_left _ _
  have hβ_le_cEff (j : Fin k) (a : I.arcs) : β j a ≤ fkpCEff I x j a := by
    rw [hβ_eq]; simp only [fkpOp]
    split_ifs
    · exact le_rfl
    · exact fkpCEff_nonneg I x j a
    · exact min_le_left _ _
  have hαHat_eq (j : Fin k) (a : I.arcs) : fkpAlphaHat I x j a = α j a :=
    min_eq_left (hα_le_cEff j a)
  have hβHat_eq (j : Fin k) (a : I.arcs) : fkpBetaHat I x j a = β j a :=
    min_eq_left (hβ_le_cEff j a)
  have hf_nonneg (j : Fin k) (a : I.arcs) : 0 ≤ f j a :=
    le_min (hα_nonneg j a) (hβ_nonneg j a)
  have hf_le_cEff (j : Fin k) (a : I.arcs) : f j a ≤ fkpCEff I x j a :=
    (min_le_left _ _).trans (hα_le_cEff j a)
  have hIv_eq (j : Fin k) (v : V) :
      fkpIv I x j v = ∑ b ∈ Finset.univ.filter (fun b : I.arcs => b.1.2 = v), β j b :=
    Finset.sum_congr rfl fun b _ => hβHat_eq j b
  have hOv_eq (j : Fin k) (v : V) :
      fkpOv I x j v = ∑ a ∈ Finset.univ.filter (fun a : I.arcs => a.1.1 = v), α j a :=
    Finset.sum_congr rfl fun a _ => hαHat_eq j a
  have hIv_nonneg (j : Fin k) (v : V) : 0 ≤ fkpIv I x j v := by
    rw [hIv_eq]; exact Finset.sum_nonneg fun b _ => hβ_nonneg j b
  have hOv_nonneg (j : Fin k) (v : V) : 0 ≤ fkpOv I x j v := by
    rw [hOv_eq]; exact Finset.sum_nonneg fun a _ => hα_nonneg j a
  have hzero_in_src (j : Fin k) (a : I.arcs) (ha : a.1.2 = I.src j) : f j a = 0 := by
    have hα0 : α j a = 0 := by
      rw [hα_eq]; simp only [fkpOp]
      rw [ite_eq_right_iff.2 (fun h => absurd (ha.symm.trans h) (I.src_ne_dst j)),
        ite_eq_left_iff.2 (fun h => absurd ha h)]
    exact le_antisymm ((min_le_left _ _).trans hα0.le) (hf_nonneg j a)
  have hzero_out_dst (j : Fin k) (a : I.arcs) (ha : a.1.1 = I.dst j) : f j a = 0 := by
    have hβ0 : β j a = 0 := by
      rw [hβ_eq]; simp only [fkpOp]
      rw [ite_eq_right_iff.2 (fun h => absurd (h.symm.trans ha) (I.src_ne_dst j)),
        ite_eq_left_iff.2 (fun h => absurd ha h)]
    exact le_antisymm ((min_le_right _ _).trans hβ0.le) (hf_nonneg j a)
  have hkirchhoff (j : Fin k) (v : V) (hvs : v ≠ I.src j) (hvt : v ≠ I.dst j) :
      I.outFlow (f j) v = I.inFlow (f j) v := by
    let pA : WeakPref I.arcs := (I.vertPref j v).comap Subtype.val
    have hpA : pA.IsStrict := by
      rw [WeakPref.isStrict_iff]
      intro a b h1 h2
      exact Subtype.ext ((WeakPref.isStrict_iff _).1 (hvp j v) _ _
        ((WeakPref.comap_ge _ _ _ _).1 h1) ((WeakPref.comap_ge _ _ _ _).1 h2))
    let Out : Finset I.arcs := Finset.univ.filter fun a => a.1.1 = v
    let In : Finset I.arcs := Finset.univ.filter fun b => b.1.2 = v
    have hout : I.outFlow (f j) v = min (fkpIv I x j v) (fkpOv I x j v) := by
      rw [SMFInstance.outFlow, ← Finset.sum_filter]
      have hterm (a : I.arcs) (ha : a ∈ Out) :
          f j a = min (α j a) (max 0 (fkpIv I x j v -
            ∑ a' ∈ Out.filter (fun a' => pA.gt a' a), α j a')) := by
        have hav : a.1.1 = v := (Finset.mem_filter.1 ha).2
        have hβa : β j a = min (fkpCEff I x j a) (max 0 (fkpIv I x j v -
            ∑ a' ∈ Out.filter (fun a' => pA.gt a' a), α j a')) := by
          rw [hβ_eq]; simp only [fkpOp]
          rw [ite_eq_right_iff.2 (fun h => absurd (hav.symm.trans h) hvs),
            ite_eq_right_iff.2 (fun h => absurd (hav.symm.trans h) hvt), hav]
          congr 3
          have hfilt : (Finset.univ.filter fun a' : I.arcs =>
              a'.1.1 = v ∧ (I.vertPref j v).gt a'.1 a.1) = Out.filter (fun a' => pA.gt a' a) := by
            ext a'; simp [Out, pA, WeakPref.comap_gt]
          rw [hfilt]
          exact Finset.sum_congr rfl fun a' _ => hαHat_eq j a'
        change min (α j a) (β j a) = _
        rw [hβa, ← min_assoc, min_eq_left (hα_le_cEff j a)]
      rw [Finset.sum_congr rfl hterm,
        greedy_fill_sum pA hpA Out.card Out rfl (α j) (fun a _ => hα_nonneg j a)
          (fkpIv I x j v) (hIv_nonneg j v), hOv_eq]
    have hin : I.inFlow (f j) v = min (fkpOv I x j v) (fkpIv I x j v) := by
      rw [SMFInstance.inFlow, ← Finset.sum_filter]
      have hterm (b : I.arcs) (hb : b ∈ In) :
          f j b = min (β j b) (max 0 (fkpOv I x j v -
            ∑ b' ∈ In.filter (fun b' => pA.gt b' b), β j b')) := by
        have hbv : b.1.2 = v := (Finset.mem_filter.1 hb).2
        have hαb : α j b = min (fkpCEff I x j b) (max 0 (fkpOv I x j v -
            ∑ b' ∈ In.filter (fun b' => pA.gt b' b), β j b')) := by
          rw [hα_eq]; simp only [fkpOp]
          rw [ite_eq_right_iff.2 (fun h => absurd (hbv.symm.trans h) hvt),
            ite_eq_right_iff.2 (fun h => absurd (hbv.symm.trans h) hvs), hbv]
          congr 3
          have hfilt : (Finset.univ.filter fun b' : I.arcs =>
              b'.1.2 = v ∧ (I.vertPref j v).gt b'.1 b.1) = In.filter (fun b' => pA.gt b' b) := by
            ext b'; simp [In, pA, WeakPref.comap_gt]
          rw [hfilt]
          exact Finset.sum_congr rfl fun b' _ => hβHat_eq j b'
        change min (α j b) (β j b) = _
        rw [min_comm, hαb, ← min_assoc, min_eq_left (hβ_le_cEff j b)]
      rw [Finset.sum_congr rfl hterm,
        greedy_fill_sum pA hpA In.card In rfl (β j) (fun b _ => hβ_nonneg j b)
          (fkpOv I x j v) (hOv_nonneg j v), hIv_eq]
    rw [hout, hin, min_comm]
  have hagg_cap (a : I.arcs) : ∑ j : Fin k, f j a ≤ I.cap a.1 := by
    let Spos : Finset (Fin k) := Finset.univ.filter fun j => 0 < f j a
    rcases Spos.eq_empty_or_nonempty with hEmp | hNe
    · have h0 : ∑ j : Fin k, f j a = 0 := Finset.sum_eq_zero fun j _ => by
        have hnot : ¬ (0 < f j a) := fun hpos => by
          have : j ∈ Spos := Finset.mem_filter.2 ⟨Finset.mem_univ j, hpos⟩
          rw [hEmp] at this; exact Finset.notMem_empty j this
        exact le_antisymm (not_lt.1 hnot) (hf_nonneg j a)
      rw [h0]; exact Nat.cast_nonneg _
    · obtain ⟨j₀, hj₀S, hworst⟩ := exists_worst_of_weakPref (I.arcPref a.1) Spos hNe
      have hj₀pos : 0 < f j₀ a := (Finset.mem_filter.1 hj₀S).2
      have hsub : Spos.erase j₀ ⊆
          Finset.univ.filter (fun r : Fin k => (I.arcPref a.1).gt r j₀) := by
        intro r hr
        have hne : r ≠ j₀ := (Finset.mem_erase.1 hr).1
        have hrS : r ∈ Spos := (Finset.mem_erase.1 hr).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ r,
          (WeakPref.IsStrict.gt_iff_ge_and_ne (hap a.1)).2 ⟨hworst r hrS, hne⟩⟩
      have hsum_eq : ∑ j : Fin k, f j a = f j₀ a + ∑ r ∈ Spos.erase j₀, f r a := by
        rw [← Finset.sum_subset (Finset.subset_univ Spos), ← Finset.add_sum_erase Spos _ hj₀S]
        intro r _ hnot
        have hle : f r a ≤ 0 := not_lt.1 fun hpos =>
          hnot (Finset.mem_filter.2 ⟨Finset.mem_univ r, hpos⟩)
        exact le_antisymm hle (hf_nonneg r a)
      have hsum_le : ∑ r ∈ Spos.erase j₀, f r a ≤
          ∑ r ∈ Finset.univ.filter (fun r : Fin k => (I.arcPref a.1).gt r j₀), f r a :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => hf_nonneg r a
      have hbound : f j₀ a ≤ max 0 ((I.cap a.1 : ℝ) -
          ∑ r ∈ Finset.univ.filter (fun r : Fin k => (I.arcPref a.1).gt r j₀), f r a) :=
        (hf_le_cEff j₀ a).trans (min_le_right _ _)
      have hpos_rhs : 0 < (I.cap a.1 : ℝ) -
          ∑ r ∈ Finset.univ.filter (fun r : Fin k => (I.arcPref a.1).gt r j₀), f r a := by
        by_contra hle; push Not at hle
        rw [max_eq_left hle] at hbound
        linarith
      rw [max_eq_right hpos_rhs.le] at hbound
      linarith
  have hflow : I.IsMulticommodityFlow f :=
    ⟨fun j => ⟨fun a => ⟨hf_nonneg j a, (hf_le_cEff j a).trans (min_le_left _ _)⟩,
      hkirchhoff j⟩, hagg_cap⟩
  have hstab : I.IsStable f := by
    intro j W ⟨hcapW, hstartW, hendW, haggW⟩
    have hcEff_gt (a : I.arcs) (ha : a ∈ W.arcsList) : f j a < fkpCEff I x j a := by
      refine lt_min (hcapW a ha) ?_
      set Slt := Finset.univ.filter (fun r : Fin k => (I.arcPref a.1).gt r j)
      have hj_not : j ∉ Slt := by simp [Slt, (I.arcPref a.1).gt_irrefl j]
      have hsum_le : f j a + ∑ r ∈ Slt, f r a ≤ ∑ r : Fin k, f r a := by
        rw [← Finset.sum_insert (f := fun r => f r a) hj_not]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun r _ _ => hf_nonneg r a
      by_cases hsat : ∑ r : Fin k, f r a = I.cap a.1
      · obtain ⟨j', hne, hf'pos, hgt⟩ := haggW a ha hsat
        have hj'_not : j' ∉ insert j Slt := by
          simp only [Finset.mem_insert, Slt, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
          exact ⟨hne, (I.arcPref a.1).gt_asymm hgt⟩
        have hstrict_le : f j' a + (f j a + ∑ r ∈ Slt, f r a) ≤ ∑ r : Fin k, f r a := by
          rw [← Finset.sum_insert (f := fun r => f r a) hj_not,
            ← Finset.sum_insert (f := fun r => f r a) hj'_not]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun r _ _ => hf_nonneg r a
        exact lt_max_of_lt_right (by linarith)
      · have hlt : ∑ r : Fin k, f r a < I.cap a.1 := lt_of_le_of_ne (hagg_cap a) hsat
        exact lt_max_of_lt_right (by linarith)
    have hstep_head (a : I.arcs) (ha : a ∈ W.arcsList) (hβgt : f j a < β j a) :
        a.1.2 ≠ I.dst j ∧
        (a.1.2 ≠ I.src j →
          fkpOv I x j a.1.2 <
            ∑ b' ∈ Finset.univ.filter (fun b' : I.arcs =>
              b'.1.2 = a.1.2 ∧ (I.vertPref j a.1.2).ge b'.1 a.1), β j b') := by
      have hα_eq_f : α j a = f j a := by
        change α j a = min (α j a) (β j a)
        rcases le_total (α j a) (β j a) with hle | hle
        · exact (min_eq_left hle).symm
        · have hmin : f j a = β j a := min_eq_right hle
          linarith
      have hα_lt_cEff : α j a < fkpCEff I x j a := hα_eq_f ▸ hcEff_gt a ha
      have hne_dst : a.1.2 ≠ I.dst j := fun hdst => by
        have h1 : α j a = fkpCEff I x j a := by rw [hα_eq]; simp [fkpOp, hdst]
        linarith
      refine ⟨hne_dst, fun hne_src => ?_⟩
      have hα_formula : α j a = min (fkpCEff I x j a) (max 0 (fkpOv I x j a.1.2 -
          ∑ b' ∈ Finset.univ.filter (fun b' : I.arcs =>
            b'.1.2 = a.1.2 ∧ (I.vertPref j a.1.2).gt b'.1 a.1), β j b')) := by
        rw [hα_eq]; simp only [fkpOp]
        rw [ite_eq_right_iff.2 (fun h => absurd h hne_dst),
          ite_eq_right_iff.2 (fun h => absurd h hne_src)]
        congr 3
        exact Finset.sum_congr rfl fun b' _ => hβHat_eq j b'
      have hα_max : α j a = max 0 (fkpOv I x j a.1.2 -
          ∑ b' ∈ Finset.univ.filter (fun b' : I.arcs =>
            b'.1.2 = a.1.2 ∧ (I.vertPref j a.1.2).gt b'.1 a.1), β j b') := by
        rcases le_total (fkpCEff I x j a) (max 0 (fkpOv I x j a.1.2 -
            ∑ b' ∈ Finset.univ.filter (fun b' : I.arcs =>
              b'.1.2 = a.1.2 ∧ (I.vertPref j a.1.2).gt b'.1 a.1), β j b')) with hle | hle
        · rw [min_eq_left hle] at hα_formula; linarith
        · rwa [min_eq_right hle] at hα_formula
      have hsub : insert a (Finset.univ.filter fun b' : I.arcs =>
          b'.1.2 = a.1.2 ∧ (I.vertPref j a.1.2).gt b'.1 a.1) =
          Finset.univ.filter fun b' : I.arcs =>
            b'.1.2 = a.1.2 ∧ (I.vertPref j a.1.2).ge b'.1 a.1 := by
        ext b'
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨rfl, (I.vertPref j b'.1.2).refl b'.1⟩
          · exact ⟨h1, ((I.vertPref j a.1.2).gt_iff _ _).1 h2 |>.1⟩
        · rintro ⟨h1, h2⟩
          by_cases hba : b' = a
          · exact Or.inl hba
          · exact Or.inr ⟨h1, (WeakPref.IsStrict.gt_iff_ge_and_ne (hvp j a.1.2)).2
              ⟨h2, fun heq => hba (Subtype.ext heq)⟩⟩
      have ha_not : a ∉ Finset.univ.filter (fun b' : I.arcs =>
          b'.1.2 = a.1.2 ∧ (I.vertPref j a.1.2).gt b'.1 a.1) := by
        simp [(I.vertPref j a.1.2).gt_irrefl a.1]
      rw [← hsub, Finset.sum_insert ha_not]
      have hle_max : fkpOv I x j a.1.2 - ∑ b' ∈ Finset.univ.filter (fun b' : I.arcs =>
          b'.1.2 = a.1.2 ∧ (I.vertPref j a.1.2).gt b'.1 a.1), β j b' ≤ α j a := by
        rw [hα_max]; exact le_max_right 0 _
      linarith
    have hind : ∀ (i : ℕ) (hi : i < W.arcsList.length),
        f j (W.arcsList[i]'hi) < β j (W.arcsList[i]'hi) := by
      intro i
      induction i with
      | zero =>
        intro h0
        have ha0 : W.firstArc = W.arcsList[0]'h0 := rfl
        have hmem : W.firstArc ∈ W.arcsList := List.getElem_mem h0
        rw [← ha0]
        by_cases hsrc : W.firstArc.1.1 = I.src j
        · have hβ1 : β j W.firstArc = fkpCEff I x j W.firstArc := by
            rw [hβ_eq]; simp [fkpOp, hsrc]
          rw [hβ1]; exact hcEff_gt W.firstArc hmem
        · rcases hstartW with hs | ⟨b, hb1, hfb, hgt⟩
          · exact absurd hs hsrc
          · have hne_dst : W.firstArc.1.1 ≠ I.dst j := fun hdst => by
              have := hzero_out_dst j b (hb1.trans hdst); linarith
            have hβb_pos : 0 < β j b := lt_of_lt_of_le hfb (min_le_right _ _)
            have hβb_eq : β j b = min (fkpCEff I x j b) (max 0 (fkpIv I x j W.firstArc.1.1 -
                ∑ a' ∈ Finset.univ.filter (fun a' : I.arcs =>
                  a'.1.1 = W.firstArc.1.1 ∧ (I.vertPref j W.firstArc.1.1).gt a'.1 b.1),
                  α j a')) := by
              rw [hβ_eq]; simp only [fkpOp]
              have hb1' : b.1.1 = W.firstArc.1.1 := hb1
              rw [hb1', ite_eq_right_iff.2 (fun h => absurd h hsrc),
                ite_eq_right_iff.2 (fun h => absurd h hne_dst)]
              congr 3
              exact Finset.sum_congr rfl fun a' _ => hαHat_eq j a'
            have hIv_gt : ∑ a' ∈ Finset.univ.filter (fun a' : I.arcs =>
                a'.1.1 = W.firstArc.1.1 ∧ (I.vertPref j W.firstArc.1.1).gt a'.1 b.1), α j a' <
                fkpIv I x j W.firstArc.1.1 := by
              have hle := hβb_eq ▸ min_le_right (fkpCEff I x j b) _
              by_contra hnot; push Not at hnot
              rw [max_eq_left (sub_nonpos.2 hnot)] at hle; linarith
            let S1 := Finset.univ.filter (fun a' : I.arcs =>
              a'.1.1 = W.firstArc.1.1 ∧ (I.vertPref j W.firstArc.1.1).gt a'.1 W.firstArc.1)
            let S2 := Finset.univ.filter (fun a' : I.arcs =>
              a'.1.1 = W.firstArc.1.1 ∧ (I.vertPref j W.firstArc.1.1).gt a'.1 b.1)
            have hsub : insert W.firstArc S1 ⊆ S2 := by
              intro a' ha'
              rcases Finset.mem_insert.1 ha' with rfl | ha'S1
              · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, hgt⟩
              · rcases (Finset.mem_filter.1 ha'S1).2 with ⟨h1, h2⟩
                exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1,
                  (I.vertPref j W.firstArc.1.1).gt_trans h2 hgt⟩
            have hnot_in : W.firstArc ∉ S1 := by
              simp [S1, (I.vertPref j W.firstArc.1.1).gt_irrefl]
            have hsum_le : α j W.firstArc + ∑ a' ∈ S1, α j a' ≤ ∑ a' ∈ S2, α j a' := by
              rw [← Finset.sum_insert hnot_in]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun a' _ _ => hα_nonneg j a'
            have hβ_first : β j W.firstArc = min (fkpCEff I x j W.firstArc)
                (max 0 (fkpIv I x j W.firstArc.1.1 - ∑ a' ∈ S1, α j a')) := by
              rw [hβ_eq]; simp only [fkpOp]
              rw [ite_eq_right_iff.2 (fun h => absurd h hsrc),
                ite_eq_right_iff.2 (fun h => absurd h hne_dst)]
              congr 3
              exact Finset.sum_congr rfl fun a' _ => hαHat_eq j a'
            rw [hβ_first]
            refine lt_min (hcEff_gt W.firstArc hmem) (lt_max_of_lt_right ?_)
            have hf_le_α : f j W.firstArc ≤ α j W.firstArc := min_le_left _ _
            linarith
      | succ i ih =>
        intro hi1
        have hi : i < W.arcsList.length := Nat.lt_of_succ_lt hi1
        let ai := W.arcsList[i]'hi
        let ai1 := W.arcsList[i + 1]'hi1
        have hchain : ai.1.2 = ai1.1.1 := W.chain i hi1
        have hmem_i : ai ∈ W.arcsList := List.getElem_mem hi
        have hmem_i1 : ai1 ∈ W.arcsList := List.getElem_mem hi1
        have hprev := hstep_head ai hmem_i (ih hi)
        by_cases hsrc : ai1.1.1 = I.src j
        · have hβ1 : β j ai1 = fkpCEff I x j ai1 := by rw [hβ_eq]; simp [fkpOp, hsrc]
          rw [hβ1]; exact hcEff_gt ai1 hmem_i1
        · have hne_dst : ai1.1.1 ≠ I.dst j := hchain ▸ hprev.1
          have hOv_lt_sub := hprev.2 (hchain.symm ▸ hsrc)
          have hsub_le_Iv : (∑ b' ∈ Finset.univ.filter (fun b' : I.arcs =>
              b'.1.2 = ai.1.2 ∧ (I.vertPref j ai.1.2).ge b'.1 ai.1), β j b') ≤
              fkpIv I x j ai.1.2 := by
            rw [hIv_eq]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun b' hb' => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hb').2.1⟩)
              fun b' _ _ => hβ_nonneg j b'
          have hOv_lt_Iv : fkpOv I x j ai1.1.1 < fkpIv I x j ai1.1.1 := by
            rw [← hchain]; linarith
          let S1 := Finset.univ.filter (fun a' : I.arcs =>
            a'.1.1 = ai1.1.1 ∧ (I.vertPref j ai1.1.1).gt a'.1 ai1.1)
          have hai1_not : ai1 ∉ S1 := by simp [S1, (I.vertPref j ai1.1.1).gt_irrefl]
          have hsub_Ov : α j ai1 + ∑ a' ∈ S1, α j a' ≤ fkpOv I x j ai1.1.1 := by
            rw [hOv_eq, ← Finset.sum_insert hai1_not]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun a' ha' => ?_)
              fun a' _ _ => hα_nonneg j a'
            rcases Finset.mem_insert.1 ha' with rfl | ha'S1
            · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
            · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ha'S1).2.1⟩
          have hβ_i1 : β j ai1 = min (fkpCEff I x j ai1)
              (max 0 (fkpIv I x j ai1.1.1 - ∑ a' ∈ S1, α j a')) := by
            rw [hβ_eq]; simp only [fkpOp]
            rw [ite_eq_right_iff.2 (fun h => absurd h hsrc),
              ite_eq_right_iff.2 (fun h => absurd h hne_dst)]
            congr 3
            exact Finset.sum_congr rfl fun a' _ => hαHat_eq j a'
          rw [hβ_i1]
          refine lt_min (hcEff_gt ai1 hmem_i1) (lt_max_of_lt_right ?_)
          have hf_le_α : f j ai1 ≤ α j ai1 := min_le_left _ _
          linarith
    have hlast_idx : W.arcsList.length - 1 < W.arcsList.length :=
      Nat.sub_lt (List.length_pos_of_ne_nil W.nonempty) Nat.zero_lt_one
    have hlast_mem : W.lastArc ∈ W.arcsList := List.getElem_mem hlast_idx
    have hlast_step := hstep_head W.lastArc hlast_mem (hind (W.arcsList.length - 1) hlast_idx)
    rcases hendW with hdst | ⟨b, hb2, hfb, hgt⟩
    · exact hlast_step.1 hdst
    · have hne_src : W.lastArc.1.2 ≠ I.src j := fun hsrc => by
        have := hzero_in_src j b (hb2.trans hsrc); linarith
      have hOv_lt := hlast_step.2 hne_src
      have hαb_pos : 0 < α j b := lt_of_lt_of_le hfb (min_le_left _ _)
      have hαb_eq : α j b = min (fkpCEff I x j b) (max 0 (fkpOv I x j W.lastArc.1.2 -
          ∑ b' ∈ Finset.univ.filter (fun b' : I.arcs =>
            b'.1.2 = W.lastArc.1.2 ∧ (I.vertPref j W.lastArc.1.2).gt b'.1 b.1), β j b')) := by
        rw [hα_eq]; simp only [fkpOp]
        have hb2' : b.1.2 = W.lastArc.1.2 := hb2
        rw [hb2', ite_eq_right_iff.2 (fun h => absurd h hlast_step.1),
          ite_eq_right_iff.2 (fun h => absurd h hne_src)]
        congr 3
        exact Finset.sum_congr rfl fun b' _ => hβHat_eq j b'
      have hOv_gt : ∑ b' ∈ Finset.univ.filter (fun b' : I.arcs =>
          b'.1.2 = W.lastArc.1.2 ∧ (I.vertPref j W.lastArc.1.2).gt b'.1 b.1), β j b' <
          fkpOv I x j W.lastArc.1.2 := by
        have hle := hαb_eq ▸ min_le_right (fkpCEff I x j b) _
        by_contra hnot; push Not at hnot
        rw [max_eq_left (sub_nonpos.2 hnot)] at hle; linarith
      have hsub : (Finset.univ.filter fun b' : I.arcs =>
          b'.1.2 = W.lastArc.1.2 ∧ (I.vertPref j W.lastArc.1.2).ge b'.1 W.lastArc.1) ⊆
          (Finset.univ.filter fun b' : I.arcs =>
            b'.1.2 = W.lastArc.1.2 ∧ (I.vertPref j W.lastArc.1.2).gt b'.1 b.1) := by
        intro b' hb'
        rcases (Finset.mem_filter.1 hb').2 with ⟨h1, h2⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1,
          (I.vertPref j W.lastArc.1.2).gt_of_ge_of_gt h2 hgt⟩
      have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub fun b' _ _ => hβ_nonneg j b'
      linarith
  exact ⟨hflow, hstab, hzero_in_src, hzero_out_dst⟩

end FKPOperator

/-- **Unconditional existence of a fractional stable multicommodity flow (`main.tex:594`)**:
For any `SMFInstance V k`, there exists a fractional stable multicommodity flow `f` with zero
incoming flow at every source `s^j` and zero outgoing flow at every sink `t^j`. Proved via the
Fleiner–Király–Pap continuous operator and `Cslib.Brouwer.exists_isFixedPt_cube_of_finite`. -/
theorem smf_exists_fractional_stable_flow {V : Type*} {k : ℕ} [Finite V] (I : SMFInstance V k) :
    ∃ f : Fin k → I.arcs → ℝ,
      I.IsMulticommodityFlow f ∧
      I.IsStable f ∧
      (∀ j (a : I.arcs), a.1.2 = I.src j → f j a = 0) ∧
      (∀ j (a : I.arcs), a.1.1 = I.dst j → f j a = 0) := by
  classical
  have hvp_ex : ∀ j v, ∃ p : WeakPref (V × V),
      p.IsStrict ∧ ∀ a b, (I.vertPref j v).gt a b → p.gt a b :=
    fun j v => (I.vertPref j v).exists_strict_refinement
  have hap_ex : ∀ a : V × V, ∃ p : WeakPref (Fin k),
      p.IsStrict ∧ ∀ j₁ j₂, (I.arcPref a).gt j₁ j₂ → p.gt j₁ j₂ :=
    fun a => (I.arcPref a).exists_strict_refinement
  let vp : Fin k → V → WeakPref (V × V) := fun j v => (hvp_ex j v).choose
  let ap : V × V → WeakPref (Fin k) := fun a => (hap_ex a).choose
  let I' : SMFInstance V k := I.withPref vp ap
  obtain ⟨x, hxFix⟩ := fkpOp_exists_fixed I'
  obtain ⟨hflow, hstab, hzIn, hzOut⟩ :=
    fkpOp_fixed_props I' (fun j v => (hvp_ex j v).choose_spec.1)
      (fun a => (hap_ex a).choose_spec.1) hxFix
  exact ⟨fun j a => fkpFlow x j a, hflow,
    I.isStable_of_refinement vp ap (fun j v => (hvp_ex j v).choose_spec.2)
      (fun a => (hap_ex a).choose_spec.2) hstab,
    hzIn, hzOut⟩

end Papers.arxiv_2502_02503
