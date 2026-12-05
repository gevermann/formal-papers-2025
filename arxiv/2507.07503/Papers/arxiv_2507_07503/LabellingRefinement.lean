module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Gorazd, "Cocompact unfolding trees",
   arXiv:2507.07503, https://arxiv.org/abs/2507.07503. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.GraphAlgebra.HereditaryIdeal
public import PaperLib.GroupTheory.GeometricGroupTheory.SpiderUnfolding
public import Mathlib.Combinatorics.Quiver.ConnectedComponent
public import Papers.arxiv_2507_07503.RerootInvariance

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Option

/-!
# Coarsest Pre-Actual Labelling Refinement, Spider Extensions, and Graph-Monoid Criterion

Algorithm 1, root extension, spider-rooted graphs, and the graph-monoid
attachment criterion from Sections 3–4 (`main.tex` lines 1396–1450) of Roman Gorazd's
*Cocompact unfolding trees* (`arXiv:2507.07503`) under standard Lean axioms:

1. **Coarsest pre-actual labelling refinement and decidability**: `ConsistentPred`, `predCls`,
   `preActualSig`, `preActualStep`, `preActualIter`, `preActualIter_refines`,
   `preActualIter_terminates`, `coarsestPreActualLabelling`, `algorithm1_correct_and_coarsest`,
   `hasPreActualLabelling_iff_preActualIter_isSome`, `decidableHasPreActualLabelling`,
   `necRelOfPreActualLabelling`, and `unique_outNeighbour_label_eq_prevLabel_of_isNonRedundant`.
2. **Root extension, spider-rooted graphs, and graph-monoid criterion**:
   `rootOutTargetMultiset`, `extendPreActualLabelling`, `hasActualLabelling_iff_coarsest_extends`,
   `extendPreActualLabellingOnSpiderGraph`, `spiderGraph_hasActualLabelling_iff`,
   `spiderGraph_actualLabelling_of_vertex`, `cocompactSpiderAttachment`,
   `hasActualLabelling_spiderGraph_cocompactSpiderAttachment`,
   `isCocompactRootedTree_unfolding_spiderGraph_cocompactSpiderAttachment`,
   `graphMonoid_finsum_star_add_of_eq`, `graphMonoid_sum_star_add_of_eq`,
   `sum_graphMonoid_of_cocompactSpiderAttachment`, and
   `sum_graphMonoid_eq_cocompactSpiderAttachment_iff`.

## Formalization notes
1. `main.tex` lines 1403–1428 assert unconditionally that Algorithm 1 decides
   `HasPreActualLabelling` on any finite graph `G` and `HasActualLabelling` on any `(G, R)` via
   `G \ {R}`. However, at any source vertex `v` (`Quiver.Costar v` empty), line 1413 leaves
   `l_p(v)` underdetermined (`predCls` yields `∅`), which can trigger a false negative on a graph
   admitting a `PreActualLabelling` (`srcRooted_refutes_algorithm1`). Furthermore, extending a
   pre-actual labelling across `R` leaves `l_R` unconstrained when `R` has no outgoing edges
   (`edgelessUnit_refutes_rootOut`). Both characterizations require source-freeness
   (`Quiver.IsSourceFree`) and nonemptiness of `Quiver.Star R`.
-/

public section

namespace Papers.arxiv_2507_07503

universe u v w

/-! ### 4. Coarsest Pre-Actual Labelling Refinement and Decidability -/

section Algorithm1
variable {V : Type u} [Quiver.{v} V]
/-- Decidability of `Nonempty (a ⟶ b)` when hom-types carry `Fintype`. -/
@[expose] def decidableNonemptyHom [∀ a b : V, Fintype (a ⟶ b)] (a b : V) :
    Decidable (Nonempty (a ⟶ b)) :=
  decidable_of_iff (0 < Fintype.card (a ⟶ b)) Fintype.card_pos_iff
/-- Predecessor consistency of a vertex class assignment `cls : V → Finset V`: for every vertex `v`,
all incoming arrows into `v` originate at vertices in the same class. -/
@[expose] def ConsistentPred (cls : V → Finset V) : Prop :=
  ∀ v u₁ u₂ : V, Nonempty (u₁ ⟶ v) → Nonempty (u₂ ⟶ v) → cls u₁ = cls u₂
/-- Decidability of `ConsistentPred` on a finite quiver. -/
instance instDecidableConsistentPred [Fintype V] [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)]
    (cls : V → Finset V) : Decidable (ConsistentPred cls) :=
  decidable_of_iff
    (∀ v u₁ u₂ : V, 0 < Fintype.card (u₁ ⟶ v) → 0 < Fintype.card (u₂ ⟶ v) → cls u₁ = cls u₂)
    ⟨fun h v u₁ u₂ h₁ h₂ ↦ h v u₁ u₂ (Fintype.card_pos_iff.mpr h₁) (Fintype.card_pos_iff.mpr h₂),
     fun h v u₁ u₂ h₁ h₂ ↦ h v u₁ u₂ (Fintype.card_pos_iff.mp h₁) (Fintype.card_pos_iff.mp h₂)⟩
/-- Choice-free predecessor class `l_p(v)` computed as the supremum of `cls u` over incoming
neighbours `u` of `v`. -/
def predCls [Fintype V] [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)]
    (cls : V → Finset V) (v : V) : Finset V :=
  (@Finset.filter V (fun u ↦ Nonempty (u ⟶ v)) (fun u ↦ decidableNonemptyHom u v)
    Finset.univ |>.image cls).sup id
/-- Under `ConsistentPred cls`, `predCls cls v = cls u` along any arrow `u ⟶ v`. -/
theorem predCls_eq [Fintype V] [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)]
    {cls : V → Finset V} (hC : ConsistentPred cls) {u v : V} (e : u ⟶ v) :
    predCls cls v = cls u := by
  have himg : (@Finset.filter V (fun u' ↦ Nonempty (u' ⟶ v))
      (fun u' ↦ decidableNonemptyHom u' v) Finset.univ).image cls = {cls u} := by
    ext S; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun ⟨u', hu', hS⟩ ↦ hS.symm.trans (hC v u' u hu' ⟨e⟩), fun hS ↦ ⟨u, ⟨e⟩, hS.symm⟩⟩
  simp [predCls, himg]
/-- Refinement signature `(outTargetMultiset v).map cls + {predCls cls v}` of a vertex `v`. -/
noncomputable def preActualSig [Fintype V] [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)]
    (cls : V → Finset V) (v : V) : Multiset (Finset V) :=
  (outTargetMultiset v).map cls + {predCls cls v}
/-- Single refinement step of the pre-actual labelling algorithm. -/
noncomputable def preActualStep [Fintype V] [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)]
    (cls : V → Finset V) : Option (V → Finset V) :=
  if ConsistentPred cls then
    some fun v ↦ Finset.univ.filter fun w ↦ preActualSig cls w = preActualSig cls v
  else none
/-- Iterated partition refinement starting from the trivial single-class partition `Finset.univ`. -/
noncomputable def preActualIter [Fintype V] [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)] :
    ℕ → Option (V → Finset V)
  | 0 => some fun _ ↦ Finset.univ
  | n + 1 => (preActualIter n).bind preActualStep
/-- Characterization of `preActualStep cls = some cls'`. -/
theorem preActualStep_eq_some_iff [Fintype V] [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)]
    {cls cls' : V → Finset V} :
    preActualStep cls = some cls' ↔ ConsistentPred cls ∧
      cls' = fun v ↦ Finset.univ.filter fun w ↦ preActualSig cls w = preActualSig cls v := by
  unfold preActualStep; split_ifs with h <;> simp [h, eq_comm]
private lemma preActualIter_succ_eq_some [Fintype V] [DecidableEq V]
    [∀ a b : V, Fintype (a ⟶ b)] {n : ℕ} {c : V → Finset V}
    (h : preActualIter (V := V) (n + 1) = some c) :
    ∃ c₀ : V → Finset V, preActualIter (V := V) n = some c₀ ∧ preActualStep c₀ = some c := by
  rcases h₀ : preActualIter (V := V) n with _ | c₀
  · simp [preActualIter, h₀] at h
  · change (preActualIter n).bind preActualStep = some c at h; rw [h₀] at h; exact ⟨c₀, rfl, h⟩
/-- Every vertex belongs to its own equivalence class at any successful iteration. -/
theorem self_mem_of_preActualIter [Fintype V] [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)] :
    ∀ {n : ℕ} {cls : V → Finset V}, preActualIter (V := V) n = some cls → ∀ v : V, v ∈ cls v
  | 0, _, h, v => by cases h; exact Finset.mem_univ v
  | _ + 1, _, h, v => by
    obtain ⟨_, _, hstep⟩ := preActualIter_succ_eq_some h
    obtain ⟨_, rfl⟩ := preActualStep_eq_some_iff.mp hstep; simp
/-- Class membership characterizes class equality at any successful iteration. -/
theorem mem_iff_eq_of_preActualIter [Fintype V] [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)] :
    ∀ {n : ℕ} {cls : V → Finset V}, preActualIter (V := V) n = some cls →
      ∀ v w : V, w ∈ cls v ↔ cls w = cls v
  | 0, _, h, _, _ => by cases h; simp
  | _ + 1, _, h, v, w => by
    obtain ⟨_, _, hstep⟩ := preActualIter_succ_eq_some h
    obtain ⟨_, rfl⟩ := preActualStep_eq_some_iff.mp hstep
    exact ⟨fun hw ↦ by ext z; simp [(Finset.mem_filter.mp hw).2],
      fun heq ↦ heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩⟩
/-- Two successful iterates induce the same vertex equivalence relation iff they are equal. -/
theorem forall_eq_iff_eq_of_preActualIter [Fintype V] [DecidableEq V]
    [∀ a b : V, Fintype (a ⟶ b)] {n m : ℕ} {cls₁ cls₂ : V → Finset V}
    (h₁ : preActualIter (V := V) n = some cls₁) (h₂ : preActualIter (V := V) m = some cls₂) :
    (∀ v w : V, cls₁ v = cls₁ w ↔ cls₂ v = cls₂ w) ↔ cls₁ = cls₂ :=
  ⟨fun h ↦ funext fun v ↦ by
     ext w; rw [mem_iff_eq_of_preActualIter h₁, mem_iff_eq_of_preActualIter h₂, h],
   fun h ↦ by subst h; simp⟩
private lemma biUnion_refine_eq [Fintype V] [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)]
    {n : ℕ} {c₀ c₁ : V → Finset V} (h₁ : preActualIter (V := V) (n + 1) = some c₁)
    (href : ∀ v w : V, c₁ v = c₁ w → c₀ v = c₀ w) (x : V) :
    (c₁ x).biUnion c₀ = c₀ x := by
  ext z; simp only [Finset.mem_biUnion]
  exact ⟨fun ⟨y, hy, hz⟩ ↦ href y x ((mem_iff_eq_of_preActualIter h₁ x y).mp hy) ▸ hz,
    fun hz ↦ ⟨x, self_mem_of_preActualIter h₁ x, hz⟩⟩
/-- Monotone refinement: each successful iteration refines the previous vertex partition. -/
theorem preActualIter_refines [Fintype V] [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)]
    (hSrc : Quiver.IsSourceFree V) :
    ∀ {n : ℕ} {c₀ c₁ : V → Finset V},
      preActualIter (V := V) n = some c₀ → preActualIter (V := V) (n + 1) = some c₁ →
      ∀ v w : V, c₁ v = c₁ w → c₀ v = c₀ w
  | 0, _, _, h₀, _, _, _, _ => by cases h₀; rfl
  | n + 1, c₁, c₂, h₁, h₂, v, w, hvw => by
    obtain ⟨c₀, h₀, hs₁⟩ := preActualIter_succ_eq_some h₁
    obtain ⟨c₁', h₁', hs₂⟩ := preActualIter_succ_eq_some h₂
    obtain rfl := Option.some.inj (h₁.symm.trans h₁')
    obtain ⟨hC₀, hc₁_def⟩ := preActualStep_eq_some_iff.mp hs₁
    obtain ⟨hC₁, hc₂_def⟩ := preActualStep_eq_some_iff.mp hs₂
    have hcoarsen := biUnion_refine_eq h₁ (preActualIter_refines hSrc h₀ h₁)
    have hsig_map (x : V) : (preActualSig c₁ x).map (fun S ↦ S.biUnion c₀) = preActualSig c₀ x := by
      obtain ⟨⟨ux, ex⟩⟩ := hSrc x
      simp [preActualSig, Multiset.map_add, Multiset.map_map, hcoarsen,
        predCls_eq hC₁ ex, predCls_eq hC₀ ex]
    have hsig₁ : preActualSig c₁ v = preActualSig c₁ w := by
      have hm : v ∈ c₂ w := hvw ▸ self_mem_of_preActualIter h₂ v
      rw [hc₂_def] at hm; exact (Finset.mem_filter.mp hm).2
    have hsig₀ : preActualSig c₀ v = preActualSig c₀ w := by rw [← hsig_map v, ← hsig_map w, hsig₁]
    rw [hc₁_def]; ext z; simp [hsig₀]
private lemma preActualIter_add_of_step_eq_self [Fintype V] [DecidableEq V]
    [∀ a b : V, Fintype (a ⟶ b)] {n : ℕ} {cls : V → Finset V}
    (hn : preActualIter (V := V) n = some cls) (hs : preActualStep cls = some cls) :
    ∀ k : ℕ, preActualIter (V := V) (n + k) = some cls
  | 0 => hn
  | k + 1 => by
    rw [Nat.add_succ]; simp [preActualIter, preActualIter_add_of_step_eq_self hn hs k, hs]
private lemma card_image_lt_of_ne [Fintype V] [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)]
    (hSrc : Quiver.IsSourceFree V) {n : ℕ} {c₀ c₁ : V → Finset V}
    (h₀ : preActualIter (V := V) n = some c₀) (h₁ : preActualIter (V := V) (n + 1) = some c₁)
    (hne : c₁ ≠ c₀) :
    (Finset.univ.image c₀).card < (Finset.univ.image c₁).card := by
  have href := preActualIter_refines hSrc h₀ h₁
  let coarsen : Finset V → Finset V := fun S ↦ S.biUnion c₀
  have hcoarsen := biUnion_refine_eq h₁ href
  have himg : (Finset.univ.image c₁).image coarsen = Finset.univ.image c₀ := by
    rw [Finset.image_image]; congr 1; funext x; exact hcoarsen x
  refine lt_of_le_of_ne (himg ▸ Finset.card_image_le) fun heq ↦ hne ?_
  have hinj : Set.InjOn coarsen (Finset.univ.image c₁) :=
    Finset.card_image_iff.mp (by rw [himg, heq])
  exact (forall_eq_iff_eq_of_preActualIter h₁ h₀).mp fun v w ↦
    ⟨href v w, fun hvw ↦ hinj (Finset.mem_image_of_mem _ (Finset.mem_univ v))
      (Finset.mem_image_of_mem _ (Finset.mem_univ w))
      ((hcoarsen v).trans (hvw.trans (hcoarsen w).symm))⟩
/-- Termination in at most `Fintype.card V` steps: either `preActualIter (Fintype.card V)` returns
`none`, or it stabilizes at `some cls` with `preActualStep cls = some cls` at some step
`n ≤ Fintype.card V`. -/
theorem preActualIter_terminates [Fintype V] [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)]
    (hSrc : Quiver.IsSourceFree V) :
    preActualIter (V := V) (Fintype.card V) = none ∨
      ∃ (n : ℕ) (cls : V → Finset V), n ≤ Fintype.card V ∧
        preActualIter (V := V) n = some cls ∧ preActualIter (V := V) (n + 1) = some cls ∧
        preActualIter (V := V) (Fintype.card V) = some cls ∧ preActualStep cls = some cls := by
  cases hN : preActualIter (V := V) (Fintype.card V) with
  | none => exact .inl rfl
  | some cls =>
    right
    suffices hex : ∃ (n : ℕ) (c : V → Finset V), n ≤ Fintype.card V ∧
        preActualIter (V := V) n = some c ∧ preActualStep c = some c by
      obtain ⟨n, c, hn_le, hn, hs⟩ := hex
      have hN' : preActualIter (V := V) (Fintype.card V) = some c := by
        simpa [Nat.add_sub_of_le hn_le] using
          preActualIter_add_of_step_eq_self hn hs (Fintype.card V - n)
      obtain rfl : c = cls := Option.some.inj (hN'.symm.trans hN)
      exact ⟨n, c, hn_le, hn, by simp [preActualIter, hn, hs], rfl, hs⟩
    by_cases hemp : IsEmpty V
    · exact ⟨0, fun _ ↦ Finset.univ, Nat.zero_le _, rfl,
        preActualStep_eq_some_iff.mpr ⟨fun v ↦ isEmptyElim v, funext fun v ↦ isEmptyElim v⟩⟩
    · have _ : Nonempty V := not_isEmpty_iff.mp hemp
      by_contra hno; push Not at hno
      have hgrow : ∀ m ≤ Fintype.card V, ∀ cm : V → Finset V,
          preActualIter (V := V) m = some cm → m + 1 ≤ (Finset.univ.image cm).card := by
        intro m; induction m with
        | zero => intro _ cm _; exact Finset.Nonempty.card_pos (Finset.univ_nonempty.image cm)
        | succ m ih =>
          intro hm cm1 hm1; obtain ⟨cm0, hm0, hs⟩ := preActualIter_succ_eq_some hm1
          have hne : cm1 ≠ cm0 := fun heq ↦ hno m cm0 (Nat.le_of_succ_le hm) hm0 (heq ▸ hs)
          have hlt := card_image_lt_of_ne hSrc hm0 hm1 hne
          have ihm := ih (Nat.le_of_succ_le hm) cm0 hm0; omega
      have hbound : (Finset.univ.image cls).card ≤ Fintype.card V :=
        Finset.card_image_le.trans (by simp)
      have hcontr := hgrow (Fintype.card V) le_rfl cls hN; omega
/-- Canonical label carrier `Set.range cls` of a stabilized refinement partition `cls`. -/
abbrev CoarsestLabel (cls : V → Finset V) : Type u := Set.range cls
/-- Finiteness of `CoarsestLabel cls` on a finite quiver. -/
instance instFiniteCoarsestLabel [Finite V] (cls : V → Finset V) : Finite (CoarsestLabel cls) :=
  Set.finite_range cls
/-- Soundness of stabilization: a fixed point `preActualStep cls = some cls` at a successful iterate
induces a valid `PreActualLabelling V (CoarsestLabel cls)`. -/
noncomputable def coarsestPreActualLabelling [Fintype V] [DecidableEq V]
    [∀ a b : V, Fintype (a ⟶ b)] (hSrc : Quiver.IsSourceFree V)
    {n : ℕ} {cls : V → Finset V}
    (hn : preActualIter (V := V) n = some cls) (hstab : preActualStep cls = some cls) :
    PreActualLabelling V (CoarsestLabel cls) :=
  have hstep := preActualStep_eq_some_iff.mp hstab
  let lbl : V → CoarsestLabel cls := fun v ↦ ⟨cls v, v, rfl⟩
  let prev : V → CoarsestLabel cls := fun v ↦
    ⟨predCls cls v, by obtain ⟨⟨u, e⟩⟩ := hSrc v; exact ⟨u, (predCls_eq hstep.1 e).symm⟩⟩
  { label := lbl, prevLabel := prev
    multiset := fun x ↦ (outTargetMultiset x.2.choose).map lbl + {prev x.2.choose}
    out_add_prev := fun v ↦ by
      apply Multiset.map_injective Subtype.val_injective
      let v₀ : V := (lbl v).2.choose
      have hm : v ∈ cls v₀ := (lbl v).2.choose_spec ▸ self_mem_of_preActualIter hn v
      rw [hstep.2] at hm
      simpa [lbl, prev, preActualSig] using (Finset.mem_filter.mp hm).2
    incoming_eq := fun e ↦ Subtype.ext (predCls_eq hstep.1 e).symm }
/-- Underlying class of `(coarsestPreActualLabelling hSrc hn hstab).label v`. -/
@[simp] theorem coarsestPreActualLabelling_label_coe [Fintype V] [DecidableEq V]
    [∀ a b : V, Fintype (a ⟶ b)] (hSrc : Quiver.IsSourceFree V)
    {n : ℕ} {cls : V → Finset V}
    (hn : preActualIter (V := V) n = some cls) (hstab : preActualStep cls = some cls) (v : V) :
    ((coarsestPreActualLabelling hSrc hn hstab).label v).1 = cls v := by rfl
/-- Completeness and coarseness: for any `PreActualLabelling V X` on a source-free finite quiver,
every iterate `preActualIter n` succeeds and is coarser than `L.label`. -/
theorem preActualIter_coarser_of_preActualLabelling [Fintype V] [DecidableEq V]
    [∀ a b : V, Fintype (a ⟶ b)] (hSrc : Quiver.IsSourceFree V)
    {X : Type w} [Finite X] (L : PreActualLabelling V X) :
    ∀ n : ℕ, ∃ cls : V → Finset V, preActualIter (V := V) n = some cls ∧
      ∀ v w : V, L.label v = L.label w → cls v = cls w
  | 0 => ⟨fun _ ↦ Finset.univ, rfl, fun _ _ _ ↦ rfl⟩
  | n + 1 => by
    classical
    obtain ⟨c, hc, hL⟩ := preActualIter_coarser_of_preActualLabelling hSrc L n
    have hC : ConsistentPred c := fun v u₁ u₂ ⟨e₁⟩ ⟨e₂⟩ ↦
      hL u₁ u₂ ((L.incoming_eq e₁).trans (L.incoming_eq e₂).symm)
    let c' : V → Finset V := fun v ↦ Finset.univ.filter fun w ↦ preActualSig c w = preActualSig c v
    have hs : preActualStep c = some c' := preActualStep_eq_some_iff.mpr ⟨hC, rfl⟩
    refine ⟨c', by simp [preActualIter, hc, hs], fun v w hvw ↦ ?_⟩
    let φ : X → Finset V := fun x ↦ if h : ∃ u : V, L.label u = x then c h.choose else ∅
    have hφ (u : V) : φ (L.label u) = c u := by
      have hex : ∃ u' : V, L.label u' = L.label u := ⟨u, rfl⟩
      exact (dite_eq_left_of_eq_true (eq_true hex)).trans (hL hex.choose u hex.choose_spec)
    have hsig (u : V) : preActualSig c u = (L.multiset (L.label u)).map φ := by
      obtain ⟨⟨z, ez⟩⟩ := hSrc u
      rw [← L.out_add_prev u, Multiset.map_add, Multiset.map_map, Multiset.map_singleton,
        preActualSig, predCls_eq hC ez, ← L.incoming_eq ez, hφ]
      exact congrArg (· + {c z}) (Multiset.map_congr rfl fun y _ ↦ (hφ y).symm)
    have hsig_eq : preActualSig c v = preActualSig c w := by rw [hsig v, hsig w, hvw]
    ext z; simp [c', hsig_eq]
/-- Correctness and coarseness of the pre-actual refinement algorithm on a finite source-free
quiver: `HasPreActualLabelling V` holds iff `preActualIter (Fintype.card V)` returns `some cls`, in
which case `coarsestPreActualLabelling` is a valid `PreActualLabelling` coarser than every
`PreActualLabelling` on `V`. -/
theorem algorithm1_correct_and_coarsest [Fintype V] [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)]
    (hSrc : Quiver.IsSourceFree V) :
    (HasPreActualLabelling V ↔ (preActualIter (V := V) (Fintype.card V)).isSome) ∧
      ∀ {cls : V → Finset V} (hN : preActualIter (V := V) (Fintype.card V) = some cls),
        ∃ hstab : preActualStep cls = some cls,
          ∀ {Y : Type w} [Finite Y] (L : PreActualLabelling V Y) (v w : V),
            L.label v = L.label w →
              (coarsestPreActualLabelling hSrc hN hstab).label v =
                (coarsestPreActualLabelling hSrc hN hstab).label w := by
  have hstab_of_some {cls : V → Finset V}
      (hN : preActualIter (V := V) (Fintype.card V) = some cls) : preActualStep cls = some cls := by
    rcases preActualIter_terminates hSrc with hnone | ⟨_, c, _, _, _, hNc, hsc⟩
    · rw [hN] at hnone; cases hnone
    · cases Option.some.inj (hN.symm.trans hNc); exact hsc
  refine ⟨⟨fun ⟨X, _, ⟨L⟩⟩ ↦ ?_, fun hsome ↦ ?_⟩, fun {cls} hN ↦ ⟨hstab_of_some hN, ?_⟩⟩
  · obtain ⟨cls, hN, _⟩ := preActualIter_coarser_of_preActualLabelling hSrc L (Fintype.card V)
    simp [hN]
  · obtain ⟨cls, hN⟩ := Option.isSome_iff_exists.mp hsome
    exact hasPreActualLabelling_of_nonempty (coarsestPreActualLabelling hSrc hN (hstab_of_some hN))
  · intro Y _ L v w hvw
    obtain ⟨c, hNc, hco⟩ := preActualIter_coarser_of_preActualLabelling hSrc L (Fintype.card V)
    cases Option.some.inj (hN.symm.trans hNc); exact Subtype.ext (hco v w hvw)
/-- `HasPreActualLabelling V` holds iff `preActualIter (Fintype.card V)` is `some`. -/
theorem hasPreActualLabelling_iff_preActualIter_isSome [Fintype V] [DecidableEq V]
    [∀ a b : V, Fintype (a ⟶ b)] (hSrc : Quiver.IsSourceFree V) :
    HasPreActualLabelling V ↔ (preActualIter (V := V) (Fintype.card V)).isSome :=
  (algorithm1_correct_and_coarsest.{u, v, u} hSrc).1
/-- Decidability of `HasPreActualLabelling V` on any finite source-free quiver. -/
noncomputable def decidableHasPreActualLabelling [Fintype V] [DecidableEq V]
    [∀ a b : V, Fintype (a ⟶ b)] (hSrc : Quiver.IsSourceFree V) :
    Decidable (HasPreActualLabelling V) :=
  decidable_of_iff _ (hasPreActualLabelling_iff_preActualIter_isSome hSrc).symm
/-- Non-edge-collapsing equivalence relation induced by a `PreActualLabelling` via
`(L.prevLabel u, L.label u)`. -/
noncomputable def necRelOfPreActualLabelling [∀ u : V, Finite (Quiver.Star u)]
    {X : Type w} [Finite X] (L : PreActualLabelling V X) : Quiver.NonEdgeCollapsingRel V :=
  let fl : V → X × X := fun u ↦ (L.prevLabel u, L.label u)
  let srel : Setoid V := Setoid.ker fl
  have hout {u w : V} (h : fl u = fl w) :
      (outTargetMultiset u).map L.label = (outTargetMultiset w).map L.label := by
    have h1 := L.out_add_prev u; have h2 := L.out_add_prev w
    rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2, ← h2] at h1; exact add_right_cancel h1
  let eu (u : V) := starEquivOfMapOutTargetMultisetEq
    (hout (Quotient.exact (Quotient.out_eq (Quotient.mk srel u))).symm)
  have heu (u : V) (s : Quiver.Star u) := starEquivOfMapOutTargetMultisetEq_spec
    (hout (Quotient.exact (Quotient.out_eq (Quotient.mk srel u))).symm) s
  { vertSetoid := srel
    starEquiv := fun {u w} h ↦
      (eu u).trans ((Quiver.starTransport (congrArg Quotient.out (Quotient.sound h))).trans
        (eu w).symm)
    starEquiv_refl := fun u ↦ Equiv.ext fun s ↦ (eu u).left_inv s
    starEquiv_trans := fun {_ _ z} _ _ s ↦ by
      apply (eu z).injective; simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      exact Sigma.ext rfl ((Quiver.homOfEq_heq _ rfl _).trans
        ((Quiver.homOfEq_heq _ rfl _).trans (Quiver.homOfEq_heq _ rfl _)).symm)
    target_rel := fun {u w} h s ↦ by
      let t : Quiver.Star w :=
        (eu w).symm (Quiver.starTransport (congrArg Quotient.out (Quotient.sound h)) (eu u s))
      have h2 := heu w t; rw [(eu w).apply_symm_apply] at h2
      exact Prod.ext
        ((L.incoming_eq s.2).symm.trans ((Prod.mk.inj h).2.trans (L.incoming_eq t.2)))
        ((heu u s).symm.trans h2) }
/-- Characterization of vertex equivalence under `necRelOfPreActualLabelling`. -/
@[simp] theorem necRelOfPreActualLabelling_rel_iff [∀ u : V, Finite (Quiver.Star u)]
    {X : Type w} [Finite X] (L : PreActualLabelling V X) {u w : V} :
    (necRelOfPreActualLabelling L).vertSetoid.r u w ↔
      L.prevLabel u = L.prevLabel w ∧ L.label u = L.label w :=
  Iff.of_eq (Prod.mk.injEq _ _ _ _)
/-- In a non-redundant quiver carrying a `PreActualLabelling`, any vertex `v` has at most one
outgoing neighbour `v_p` with `L.label v_p = L.prevLabel v`. -/
theorem unique_outNeighbour_label_eq_prevLabel_of_isNonRedundant [∀ u : V, Finite (Quiver.Star u)]
    (hNR : Quiver.IsNonRedundant V) {X : Type w} [Finite X] (L : PreActualLabelling V X)
    {v w₁ w₂ : V} (e₁ : v ⟶ w₁) (e₂ : v ⟶ w₂)
    (hw₁ : L.label w₁ = L.prevLabel v) (hw₂ : L.label w₂ = L.prevLabel v) : w₁ = w₂ :=
  hNR (necRelOfPreActualLabelling L) w₁ w₂ <| (necRelOfPreActualLabelling_rel_iff L).mpr
    ⟨(L.incoming_eq e₁).symm.trans (L.incoming_eq e₂), hw₁.trans hw₂.symm⟩
end Algorithm1

/-! ### 5. Root Extension, Spider-Rooted Graphs, and Graph-Monoid Criterion -/

/-- Local `Finite` instance on outgoing stars in a complement subquiver. -/
local instance instFiniteStarComplSubquiver {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Quiver.Star u)] (H : Set V) (u : Quiver.ComplSubquiver H) :
    Finite (Quiver.Star u) := Quiver.ComplSubquiver.finite_star u
/-- Local `Fintype` instance on the complement of `{R}`. -/
local instance instFintypeComplSubquiverSingleton {V : Type u} [Fintype V] [DecidableEq V]
    (R : V) : Fintype (Quiver.ComplSubquiver ({R} : Set V)) :=
  Fintype.ofEquiv { u : V // u ≠ R }
    ⟨fun x ↦ ⟨x.1, fun h ↦ x.2 (Set.mem_singleton_iff.mp h)⟩,
     fun y ↦ ⟨y.1, fun h ↦ y.2 (Set.mem_singleton_iff.mpr h)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Local `Fintype` instance on hom-types in a complement subquiver. -/
local instance instFintypeHomComplSubquiver {V : Type u} [Quiver.{v} V]
    [∀ a b : V, Fintype (a ⟶ b)] (H : Set V) (a b : Quiver.ComplSubquiver H) :
    Fintype (a ⟶ b) := ‹∀ x y : V, Fintype (x ⟶ y)› a.1 b.1

section RootExtension
/-- Multiset of outgoing targets of `R` in `Quiver.ComplSubquiver ({R} : Set V)` when `R` has no
incoming arrows. -/
noncomputable def rootOutTargetMultiset {V : Type u} [Quiver.{v} V] {R : V}
    [Finite (Quiver.Star R)] (hNoIn : ∀ u : V, IsEmpty (u ⟶ R)) :
    Multiset (Quiver.ComplSubquiver ({R} : Set V)) :=
  (@Finset.univ (Quiver.Star R) (Fintype.ofFinite _)).val.map fun s ↦
    ⟨s.1, fun h ↦ (hNoIn R).false (Quiver.homOfEq s.2 rfl (Set.mem_singleton_iff.mp h))⟩
/-- Coercing `rootOutTargetMultiset` back to `V` recovers `outTargetMultiset R`. -/
@[simp] theorem rootOutTargetMultiset_map_val {V : Type u} [Quiver.{v} V] {R : V}
    [Finite (Quiver.Star R)] (hNoIn : ∀ u : V, IsEmpty (u ⟶ R)) :
    (rootOutTargetMultiset hNoIn).map Subtype.val = outTargetMultiset R := by
  rw [rootOutTargetMultiset, outTargetMultiset_def, Multiset.map_map]; rfl
private noncomputable def extendLbl {V : Type u} [Quiver.{v} V] {R : V} {X : Type w} [Finite X]
    [∀ u : V, Finite (Quiver.Star u)]
    (L₀ : PreActualLabelling (Quiver.ComplSubquiver ({R} : Set V)) X) (x_R : X) (u : V) : X := by
  classical exact if hu : u = R then x_R else L₀.label ⟨u, Set.mem_singleton_iff.not.mpr hu⟩
private lemma extendLbl_coe {V : Type u} [Quiver.{v} V] {R : V} {X : Type w} [Finite X]
    [∀ u : V, Finite (Quiver.Star u)]
    (L₀ : PreActualLabelling (Quiver.ComplSubquiver ({R} : Set V)) X) (x_R : X)
    (a : Quiver.ComplSubquiver ({R} : Set V)) : extendLbl L₀ x_R a.1 = L₀.label a := by
  classical
  exact (dite_eq_right_of_eq_false (eq_false (Set.mem_singleton_iff.not.mp a.2))).trans
    (congrArg L₀.label (Subtype.ext rfl))
private lemma extendLbl_root {V : Type u} [Quiver.{v} V] {R : V} {X : Type w} [Finite X]
    [∀ u : V, Finite (Quiver.Star u)]
    (L₀ : PreActualLabelling (Quiver.ComplSubquiver ({R} : Set V)) X) (x_R : X) :
    extendLbl L₀ x_R R = x_R := by classical exact dite_eq_left_of_eq_true (eq_true rfl)
/-- Extension of a `PreActualLabelling` on `Quiver.ComplSubquiver ({R} : Set V)` across `R` given a
root label `x_R` matching predecessor labels of outgoing neighbours of `R` and their target label
multiset. -/
noncomputable def extendPreActualLabelling {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Quiver.Star u)] {R : V} (hNoIn : ∀ u : V, IsEmpty (u ⟶ R))
    {X : Type w} [Finite X] (L₀ : PreActualLabelling (Quiver.ComplSubquiver ({R} : Set V)) X)
    (x_R : X)
    (hPrev : ∀ v : Quiver.ComplSubquiver ({R} : Set V), Nonempty (R ⟶ v.1) → L₀.prevLabel v = x_R)
    (hMult : (rootOutTargetMultiset hNoIn).map L₀.label = L₀.multiset x_R) :
    ActualLabelling V R X where
  no_incoming_root := hNoIn
  label := extendLbl L₀ x_R
  prevLabel v := L₀.prevLabel ⟨v.1, Set.mem_singleton_iff.not.mpr v.2⟩
  multiset := L₀.multiset
  out_add_prev v := by
    let v' : Quiver.ComplSubquiver ({R} : Set V) := ⟨v.1, Set.mem_singleton_iff.not.mpr v.2⟩
    let eCS : Quiver.Star v' ≃ Quiver.Star v'.1 :=
      ⟨fun s ↦ ⟨s.1.1, s.2⟩,
       fun t ↦ ⟨⟨t.1, fun h ↦ (hNoIn v'.1).false
         (Quiver.homOfEq t.2 rfl (Set.mem_singleton_iff.mp h))⟩, t.2⟩,
       fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    have h1 := outTargetMultiset_map_of_starEquiv eCS
      (extendLbl L₀ x_R) L₀.label fun s ↦ extendLbl_coe L₀ x_R s.1
    exact (congrArg (· + {L₀.prevLabel v'}) h1).trans
      ((L₀.out_add_prev v').trans (congrArg L₀.multiset (extendLbl_coe L₀ x_R v').symm))
  incoming_eq {u} v e := by
    let v' : Quiver.ComplSubquiver ({R} : Set V) := ⟨v.1, Set.mem_singleton_iff.not.mpr v.2⟩
    by_cases hu : u = R
    · subst hu; exact (extendLbl_root L₀ x_R).trans (hPrev v' ⟨e⟩).symm
    · exact (extendLbl_coe L₀ x_R ⟨u, Set.mem_singleton_iff.not.mpr hu⟩).trans
        (L₀.incoming_eq (u := ⟨u, _⟩) (v := v') e)
  root_multiset := by
    rw [extendLbl_root L₀ x_R, ← rootOutTargetMultiset_map_val hNoIn, Multiset.map_map, ← hMult]
    exact Multiset.map_congr rfl fun s _ ↦ extendLbl_coe L₀ x_R s
private lemma map_coarsest_eq_multiset_of_preActual {V : Type u} [Quiver.{v} V] [Fintype V]
    [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)] (hSrc : Quiver.IsSourceFree V)
    {cls : V → Finset V} (hN : preActualIter (V := V) (Fintype.card V) = some cls)
    (hstab : preActualStep cls = some cls)
    (hco : ∀ {Y : Type w} [Finite Y] (L : PreActualLabelling V Y) (v w : V),
      L.label v = L.label w →
        (coarsestPreActualLabelling hSrc hN hstab).label v =
          (coarsestPreActualLabelling hSrc hN hstab).label w)
    {X : Type w} [Finite X] (L' : PreActualLabelling V X) (u₀ : V)
    {ι : Type*} (S : Multiset ι) (f : ι → V)
    (hX : S.map (fun i ↦ L'.label (f i)) = L'.multiset (L'.label u₀)) :
    S.map (fun i ↦ (coarsestPreActualLabelling hSrc hN hstab).label (f i)) =
      (coarsestPreActualLabelling hSrc hN hstab).multiset
        ((coarsestPreActualLabelling hSrc hN hstab).label u₀) := by
  classical
  let L₀ := coarsestPreActualLabelling hSrc hN hstab
  obtain ⟨⟨z₀, ez₀⟩⟩ := hSrc u₀
  let φ : X → CoarsestLabel cls := fun y ↦
    if h : ∃ a : V, L'.label a = y then L₀.label h.choose else L₀.label u₀
  have hφ (a : V) : φ (L'.label a) = L₀.label a := by
    have hex : ∃ b, L'.label b = L'.label a := ⟨a, rfl⟩
    exact (dite_eq_left_of_eq_true (eq_true hex)).trans (hco L' hex.choose a hex.choose_spec)
  have hX' : S.map (fun i ↦ L'.label (f i)) = (outTargetMultiset u₀ + {z₀}).map L'.label := by
    rw [hX, Multiset.map_add, Multiset.map_singleton, L'.incoming_eq ez₀, L'.out_add_prev u₀]
  have hmap := congrArg (Multiset.map φ) hX'; rw [Multiset.map_map, Multiset.map_map] at hmap
  have hl : Multiset.map (φ ∘ fun i ↦ L'.label (f i)) S = S.map fun i ↦ L₀.label (f i) :=
    Multiset.map_congr rfl fun i _ ↦ hφ (f i)
  have hr : Multiset.map (φ ∘ L'.label) (outTargetMultiset u₀ + {z₀}) =
      L₀.multiset (L₀.label u₀) := by
    have hcongr : Multiset.map (φ ∘ L'.label) (outTargetMultiset u₀ + {z₀}) =
        (outTargetMultiset u₀ + {z₀}).map L₀.label := Multiset.map_congr rfl fun a _ ↦ hφ a
    rw [hcongr, Multiset.map_add, Multiset.map_singleton, L₀.incoming_eq ez₀, L₀.out_add_prev u₀]
  exact hl.symm.trans (hmap.trans hr)
/-- On a finite quiver `(V, R)` with no incoming arrows at `R`, at least one outgoing arrow from
`R`, and source-free complement `G' := Quiver.ComplSubquiver ({R} : Set V)`, `(V, R)` admits an
actual labelling iff `G'` stabilizes under `preActualIter` to its coarsest `PreActualLabelling`
`L₀` and some label `x_R` extends `L₀` across `R`. -/
theorem hasActualLabelling_iff_coarsest_extends {V : Type u} [Quiver.{v} V]
    [Fintype V] [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)] {R : V}
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R)) (hRootOut : Nonempty (Quiver.Star R))
    (hSrc : Quiver.IsSourceFree (Quiver.ComplSubquiver ({R} : Set V))) :
    HasActualLabelling V R ↔
      ∃ (cls : Quiver.ComplSubquiver ({R} : Set V) →
          Finset (Quiver.ComplSubquiver ({R} : Set V)))
        (hN : preActualIter (V := Quiver.ComplSubquiver ({R} : Set V))
          (Fintype.card (Quiver.ComplSubquiver ({R} : Set V))) = some cls)
        (hstab : preActualStep cls = some cls),
        let L₀ := coarsestPreActualLabelling hSrc hN hstab
        ∃ x_R : CoarsestLabel cls,
          (∀ v : Quiver.ComplSubquiver ({R} : Set V),
            Nonempty (R ⟶ v.1) → L₀.prevLabel v = x_R) ∧
          (rootOutTargetMultiset hNoIn).map L₀.label = L₀.multiset x_R := by
  refine ⟨fun ⟨X, _, ⟨L⟩⟩ ↦ ?_, fun ⟨cls, hN, hstab, x_R, hPrev, hMult⟩ ↦
    hasActualLabelling_of_nonempty (extendPreActualLabelling hNoIn
      (coarsestPreActualLabelling hSrc hN hstab) x_R hPrev hMult)⟩
  classical
  let L' : PreActualLabelling (Quiver.ComplSubquiver ({R} : Set V)) X :=
    { label := fun a ↦ L.label a.1
      prevLabel := fun a ↦ L.prevLabel ⟨a.1, Set.mem_singleton_iff.not.mp a.2⟩
      multiset := L.multiset
      out_add_prev := fun a ↦ by
        let eCS : Quiver.Star a ≃ Quiver.Star a.1 :=
          ⟨fun s ↦ ⟨s.1.1, s.2⟩,
           fun t ↦ ⟨⟨t.1, fun h ↦ (hNoIn a.1).false
             (Quiver.homOfEq t.2 rfl (Set.mem_singleton_iff.mp h))⟩, t.2⟩,
           fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
        rw [(outTargetMultiset_map_of_starEquiv eCS L.label
          (fun b : Quiver.ComplSubquiver ({R} : Set V) ↦ L.label b.1) fun _ ↦ rfl).symm]
        exact L.out_add_prev ⟨a.1, Set.mem_singleton_iff.not.mp a.2⟩
      incoming_eq := fun {_ b} e ↦ L.incoming_eq ⟨b.1, Set.mem_singleton_iff.not.mp b.2⟩ e }
  obtain ⟨cls, hN⟩ := Option.isSome_iff_exists.mp
    ((algorithm1_correct_and_coarsest.{u, v, u} hSrc).1.mp (hasPreActualLabelling_of_nonempty L'))
  obtain ⟨hstab, hco⟩ := (algorithm1_correct_and_coarsest.{u, v, u} hSrc).2 hN
  let L₀ := coarsestPreActualLabelling hSrc hN hstab
  obtain ⟨⟨v₀_val, e₀⟩⟩ := hRootOut
  let v₀ : Quiver.ComplSubquiver ({R} : Set V) :=
    ⟨v₀_val, fun h ↦ (hNoIn R).false (Quiver.homOfEq e₀ rfl (Set.mem_singleton_iff.mp h))⟩
  obtain ⟨⟨u₀, d₀⟩⟩ := hSrc v₀
  have hR_u₀ : L.label R = L'.label u₀ :=
    (L.incoming_eq ⟨v₀.1, Set.mem_singleton_iff.not.mp v₀.2⟩ e₀).trans (L'.incoming_eq d₀).symm
  refine ⟨cls, hN, hstab, L₀.label u₀, fun v ⟨ev⟩ ↦ ?_, ?_⟩
  · obtain ⟨⟨u, du⟩⟩ := hSrc v
    exact (L₀.incoming_eq du).symm.trans (hco L' u u₀
      ((L'.incoming_eq du).trans ((L.incoming_eq ⟨v.1, Set.mem_singleton_iff.not.mp v.2⟩
        ev).symm.trans hR_u₀)))
  · exact map_coarsest_eq_multiset_of_preActual hSrc hN hstab hco L' u₀
      (rootOutTargetMultiset hNoIn) id <| by
        change (rootOutTargetMultiset hNoIn).map L'.label = L.multiset (L'.label u₀)
        rw [← hR_u₀, ← L.root_multiset, ← rootOutTargetMultiset_map_val hNoIn, Multiset.map_map]
        rfl
end RootExtension

section SpiderExtension
private def spiderInlStarEquiv {V : Type u} [Quiver.{v} V] {m : ℕ} (γ : Fin m → V) (u : V) :
    Quiver.Star u ≃ Quiver.Star (Quiver.SpiderGraph.inl u : Quiver.SpiderGraph V γ) where
  toFun s := ⟨.inl s.1, s.2⟩
  invFun | ⟨.root, emp⟩ => PEmpty.elim emp | ⟨.inl b, e⟩ => ⟨b, e⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv | ⟨.root, emp⟩ => PEmpty.elim emp | ⟨.inl _, _⟩ => rfl
private def spiderRootStarEquiv {V : Type u} [Quiver.{v} V] {m : ℕ} (γ : Fin m → V) :
    Fin m ≃ Quiver.Star (Quiver.SpiderGraph.root : Quiver.SpiderGraph V γ) where
  toFun j := ⟨.inl (γ j), ULift.up ⟨j, rfl⟩⟩
  invFun | ⟨.root, emp⟩ => PEmpty.elim emp | ⟨.inl _, e⟩ => e.down.1
  left_inv _ := rfl
  right_inv | ⟨.root, emp⟩ => PEmpty.elim emp | ⟨.inl _, ⟨⟨_, rfl⟩⟩⟩ => rfl
/-- Explicit actual labelling on `Quiver.SpiderGraph V γ` extending a `PreActualLabelling` `L₀` on
`V` by assigning `x_R` to `Quiver.SpiderGraph.root`. -/
noncomputable def extendPreActualLabellingOnSpiderGraph {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Quiver.Star u)] {m : ℕ} {γ : Fin m → V} {X : Type w} [Finite X]
    (L₀ : PreActualLabelling V X) (x_R : X)
    (hPrev : ∀ j : Fin m, L₀.prevLabel (γ j) = x_R)
    (hMult : Finset.univ.val.map (fun j : Fin m ↦ L₀.label (γ j)) = L₀.multiset x_R) :
    ActualLabelling (Quiver.SpiderGraph V γ) .root X where
  no_incoming_root x := ⟨fun e ↦ by cases x <;> exact PEmpty.elim e⟩
  label | .root => x_R | .inl u => L₀.label u
  prevLabel | ⟨.root, h⟩ => (h rfl).elim | ⟨.inl u, _⟩ => L₀.prevLabel u
  multiset := L₀.multiset
  out_add_prev := fun
    | ⟨.root, h⟩ => (h rfl).elim
    | ⟨.inl u, _⟩ => by
      rw [outTargetMultiset_map_of_starEquiv (spiderInlStarEquiv γ u)
        (fun | .root => x_R | .inl b => L₀.label b) L₀.label fun _ ↦ rfl]
      exact L₀.out_add_prev u
  incoming_eq := fun {y} z e ↦ match y, z, e with
    | .root, ⟨.root, h⟩, _ => (h rfl).elim
    | .root, ⟨.inl _, _⟩, ⟨⟨j, rfl⟩⟩ => (hPrev j).symm
    | .inl _, ⟨.root, h⟩, _ => (h rfl).elim
    | .inl _, ⟨.inl _, _⟩, e => L₀.incoming_eq e
  root_multiset := by
    rw [outTargetMultiset_eq_of_equiv (spiderRootStarEquiv γ), Multiset.map_map]
    exact hMult
/-- Specialization of `extendPreActualLabellingOnSpiderGraph` taking `x_R := L₀.label v` for a
vertex `v : V`. -/
noncomputable def spiderGraph_actualLabelling_of_vertex {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Quiver.Star u)] {m : ℕ} {γ : Fin m → V} {X : Type w} [Finite X]
    (L₀ : PreActualLabelling V X) (v : V)
    (hPrev : ∀ j : Fin m, L₀.prevLabel (γ j) = L₀.label v)
    (hMult : Finset.univ.val.map (fun j : Fin m ↦ L₀.label (γ j)) = L₀.multiset (L₀.label v)) :
    ActualLabelling (Quiver.SpiderGraph V γ) .root X :=
  extendPreActualLabellingOnSpiderGraph L₀ (L₀.label v) hPrev hMult
/-- For `0 < m` and a finite source-free quiver `V`, `(Quiver.SpiderGraph V γ, .root)` admits
an actual labelling iff `V` stabilizes under `preActualIter` to its coarsest `PreActualLabelling`
`L₀` and some label `x_R` satisfies `L₀.prevLabel (γ j) = x_R` for all `j` together with
`Finset.univ.val.map (L₀.label ∘ γ) = L₀.multiset x_R`. -/
theorem spiderGraph_hasActualLabelling_iff {V : Type u} [Quiver.{v} V]
    [Fintype V] [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)] {m : ℕ} (hm : 0 < m)
    (γ : Fin m → V) (hSrc : Quiver.IsSourceFree V) :
    HasActualLabelling (Quiver.SpiderGraph V γ) .root ↔
      ∃ (cls : V → Finset V) (hN : preActualIter (V := V) (Fintype.card V) = some cls)
        (hstab : preActualStep cls = some cls),
        let L₀ := coarsestPreActualLabelling hSrc hN hstab
        ∃ x_R : CoarsestLabel cls,
          (∀ j : Fin m, L₀.prevLabel (γ j) = x_R) ∧
          Finset.univ.val.map (fun j : Fin m ↦ L₀.label (γ j)) = L₀.multiset x_R := by
  refine ⟨fun ⟨X, _, ⟨L⟩⟩ ↦ ?_, fun ⟨cls, hN, hstab, x_R, hPrev, hMult⟩ ↦
    hasActualLabelling_of_nonempty (extendPreActualLabellingOnSpiderGraph
      (coarsestPreActualLabelling hSrc hN hstab) x_R hPrev hMult)⟩
  classical
  let L' : PreActualLabelling V X :=
    { label := fun u ↦ L.label (.inl u)
      prevLabel := fun u ↦ L.prevLabel ⟨.inl u, fun h ↦ nomatch h⟩
      multiset := L.multiset
      out_add_prev := fun u ↦ by
        rw [(outTargetMultiset_map_of_starEquiv (spiderInlStarEquiv γ u)
          L.label (fun b : V ↦ L.label (.inl b)) fun _ ↦ rfl).symm]
        exact L.out_add_prev ⟨.inl u, fun h ↦ nomatch h⟩
      incoming_eq := fun {_ b} e ↦ L.incoming_eq ⟨.inl b, fun h ↦ nomatch h⟩ e }
  obtain ⟨cls, hN⟩ := Option.isSome_iff_exists.mp
    ((algorithm1_correct_and_coarsest.{u, v, u} hSrc).1.mp (hasPreActualLabelling_of_nonempty L'))
  obtain ⟨hstab, hco⟩ := (algorithm1_correct_and_coarsest.{u, v, u} hSrc).2 hN
  let L₀ := coarsestPreActualLabelling hSrc hN hstab
  let j₀ : Fin m := ⟨0, hm⟩
  obtain ⟨⟨u₀, d₀⟩⟩ := hSrc (γ j₀)
  have hR_u₀ : L.label .root = L'.label u₀ :=
    (L.incoming_eq ⟨.inl (γ j₀), fun h ↦ nomatch h⟩ (ULift.up ⟨j₀, rfl⟩)).trans
      (L'.incoming_eq d₀).symm
  refine ⟨cls, hN, hstab, L₀.label u₀, fun j ↦ ?_, ?_⟩
  · obtain ⟨⟨u, du⟩⟩ := hSrc (γ j)
    exact (L₀.incoming_eq du).symm.trans (hco L' u u₀
      ((L'.incoming_eq du).trans ((L.incoming_eq ⟨.inl (γ j), fun h ↦ nomatch h⟩
        (ULift.up ⟨j, rfl⟩)).symm.trans hR_u₀)))
  · exact map_coarsest_eq_multiset_of_preActual hSrc hN hstab hco L' u₀ Finset.univ.val γ <| by
      change (Finset.univ : Finset (Fin m)).val.map (fun i ↦ L'.label (γ i)) =
        L.multiset (L'.label u₀)
      rw [← hR_u₀, ← L.root_multiset,
        outTargetMultiset_eq_of_equiv (spiderRootStarEquiv γ), Multiset.map_map]; rfl
/-- Canonical spider attachment `γ_v : Fin (Fintype.card (Quiver.Star v) + 1) → V` listing all
outgoing targets of `v` (with multiplicity) together with a predecessor-labelled vertex `v_p`. -/
noncomputable def cocompactSpiderAttachment {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] (v v_p : V) :
    Fin (Fintype.card (Quiver.Star v) + 1) → V :=
  Fin.snoc (fun i : Fin (Fintype.card (Quiver.Star v)) ↦
    ((Fintype.equivFin (Quiver.Star v)).symm i).1) v_p
/-- Final entry of `cocompactSpiderAttachment v v_p` is `v_p`. -/
@[simp] theorem cocompactSpiderAttachment_last {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] (v v_p : V) :
    cocompactSpiderAttachment v v_p (Fin.last _) = v_p := by
  simp [cocompactSpiderAttachment]
/-- Initial entries of `cocompactSpiderAttachment v v_p` enumerate targets in `Quiver.Star v`. -/
@[simp] theorem cocompactSpiderAttachment_castSucc {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] (v v_p : V) (i : Fin (Fintype.card (Quiver.Star v))) :
    cocompactSpiderAttachment v v_p i.castSucc =
      ((Fintype.equivFin (Quiver.Star v)).symm i).1 := by
  simp [cocompactSpiderAttachment]
private lemma univ_val_map_cocompactSpiderAttachment {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] (v v_p : V) :
    (Finset.univ : Finset (Fin (Fintype.card (Quiver.Star v) + 1))).val.map
      (cocompactSpiderAttachment v v_p) = outTargetMultiset v + {v_p} := by
  let k := Fintype.card (Quiver.Star v)
  have huniv : (Finset.univ : Finset (Fin (k + 1))) =
      Finset.cons (Fin.last k) (Finset.univ.map Fin.castSuccEmb) (by simp) := by
    ext x; refine Fin.lastCases (by simp) (fun i ↦ by simp) x
  rw [huniv, Finset.cons_val, Multiset.map_cons, Finset.map_val, Multiset.map_map,
    cocompactSpiderAttachment, Fin.snoc_last]
  have hcs : (Fin.snoc (fun i : Fin k ↦ ((Fintype.equivFin (Quiver.Star v)).symm i).1) v_p ∘
      ⇑Fin.castSuccEmb) = fun i : Fin k ↦ ((Fintype.equivFin (Quiver.Star v)).symm i).1 :=
    funext fun i ↦ Fin.snoc_castSucc _ _ i
  rw [hcs, ← outTargetMultiset_eq_of_equiv (Fintype.equivFin (Quiver.Star v)).symm,
    ← Multiset.singleton_add, add_comm]
/-- Whenever `L₀` is a `PreActualLabelling` on `V` and `v_p` is an outgoing neighbour of `v` with
`L₀.label v_p = L₀.prevLabel v`, the spider graph `Quiver.SpiderGraph V (cocompactSpiderAttachment
v v_p)` admits an actual labelling. -/
theorem hasActualLabelling_spiderGraph_cocompactSpiderAttachment {V : Type u} [Quiver.{v} V]
    [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] {X : Type w} [Finite X]
    (L₀ : PreActualLabelling V X) {v v_p : V} (he : Nonempty (v ⟶ v_p))
    (hvp : L₀.label v_p = L₀.prevLabel v) :
    HasActualLabelling (Quiver.SpiderGraph V (cocompactSpiderAttachment v v_p)) .root := by
  refine hasActualLabelling_of_nonempty (spiderGraph_actualLabelling_of_vertex L₀ v (fun i ↦ ?_) ?_)
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [cocompactSpiderAttachment, Fin.snoc_last]; exact (L₀.incoming_eq he.some).symm
    · rw [cocompactSpiderAttachment, Fin.snoc_castSucc]
      exact (L₀.incoming_eq ((Fintype.equivFin (Quiver.Star v)).symm j).2).symm
  · have hmap := congrArg (Multiset.map L₀.label) (univ_val_map_cocompactSpiderAttachment v v_p)
    rw [Multiset.map_map] at hmap
    exact hmap.trans (by rw [Multiset.map_add, Multiset.map_singleton, hvp, L₀.out_add_prev v])
/-- Under the hypotheses of `hasActualLabelling_spiderGraph_cocompactSpiderAttachment`, the
unfolding tree of `Quiver.SpiderGraph V (cocompactSpiderAttachment v v_p)` is cocompact. -/
theorem isCocompactRootedTree_unfolding_spiderGraph_cocompactSpiderAttachment
    {V : Type u} [Quiver.{v} V] [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] {X : Type w} [Finite X]
    (L₀ : PreActualLabelling V X) {v v_p : V} (he : Nonempty (v ⟶ v_p))
    (hvp : L₀.label v_p = L₀.prevLabel v) :
    IsCocompactRootedTree
      (Quiver.UnfoldingVertex
        (Quiver.SpiderGraph.root : Quiver.SpiderGraph V (cocompactSpiderAttachment v v_p)))
      (isDirectedTree_unfoldingVertex _) :=
  isCocompactRootedTree_unfolding_of_hasActualLabelling
    (hasActualLabelling_spiderGraph_cocompactSpiderAttachment L₀ he hvp)
end SpiderExtension

section GraphMonoidCriterion
/-- For any vertex `v` with finite nonempty outgoing star and any `v_p : V`, summing the outgoing
targets of `v` plus `v_p` in `Quiver.GraphMonoid V` equals `of v + of v_p`. -/
theorem graphMonoid_finsum_star_add_of_eq {V : Type u} [Quiver.{v} V] {v : V}
    [Finite (Quiver.Star v)] (hv : Nonempty (Quiver.Star v)) (v_p : V) :
    (∑ᶠ s : Quiver.Star v, Quiver.GraphMonoid.of s.1) + Quiver.GraphMonoid.of v_p =
      Quiver.GraphMonoid.of v + Quiver.GraphMonoid.of v_p := by
  rw [← Quiver.GraphMonoid.of_eq_sum_star
    (Quiver.isRegularVertex_iff_nonempty_star.mpr ⟨hv, ‹_›⟩)]
/-- Finite-sum form of `graphMonoid_finsum_star_add_of_eq`. -/
theorem graphMonoid_sum_star_add_of_eq {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] {v : V} (hv : Nonempty (Quiver.Star v)) (v_p : V) :
    (∑ s : Quiver.Star v, Quiver.GraphMonoid.of s.1) + Quiver.GraphMonoid.of v_p =
      Quiver.GraphMonoid.of v + Quiver.GraphMonoid.of v_p := by
  rw [← finsum_eq_sum_of_fintype, graphMonoid_finsum_star_add_of_eq hv v_p]
/-- The sum in `Quiver.GraphMonoid V` of the entries of `cocompactSpiderAttachment v v_p` equals
`(∑ s : Quiver.Star v, of s.1) + of v_p`. -/
theorem sum_graphMonoid_of_cocompactSpiderAttachment {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] (v v_p : V) :
    ∑ i : Fin (Fintype.card (Quiver.Star v) + 1),
        Quiver.GraphMonoid.of (cocompactSpiderAttachment v v_p i) =
      (∑ s : Quiver.Star v, Quiver.GraphMonoid.of s.1) + Quiver.GraphMonoid.of v_p := by
  rw [cocompactSpiderAttachment, Fin.sum_univ_castSucc, Fin.snoc_last]
  simp only [Fin.snoc_castSucc]
  exact congrArg (· + Quiver.GraphMonoid.of v_p)
    (Equiv.sum_comp (Fintype.equivFin (Quiver.Star v)).symm fun s ↦ Quiver.GraphMonoid.of s.1)
/-- Graph-monoid attachment criterion: for any `ρ : Fin m → V` and `v v_p : V` with
`Nonempty (v ⟶ v_p)`, the sum of `ρ` matches that of `cocompactSpiderAttachment v v_p` in
`Quiver.GraphMonoid V` iff it equals `(∑ s : Quiver.Star v, of s.1) + of v_p`, and equivalently
`of v + of v_p`. -/
theorem sum_graphMonoid_eq_cocompactSpiderAttachment_iff {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] {m : ℕ} (ρ : Fin m → V) {v v_p : V} (he : Nonempty (v ⟶ v_p)) :
    (∑ j : Fin m, Quiver.GraphMonoid.of (ρ j) =
        ∑ i : Fin (Fintype.card (Quiver.Star v) + 1),
          Quiver.GraphMonoid.of (cocompactSpiderAttachment v v_p i)) ↔
      ∑ j : Fin m, Quiver.GraphMonoid.of (ρ j) =
        (∑ s : Quiver.Star v, Quiver.GraphMonoid.of s.1) + Quiver.GraphMonoid.of v_p ∧
      ∑ j : Fin m, Quiver.GraphMonoid.of (ρ j) =
        Quiver.GraphMonoid.of v + Quiver.GraphMonoid.of v_p := by
  have hsum := sum_graphMonoid_of_cocompactSpiderAttachment v v_p
  have hreg := graphMonoid_sum_star_add_of_eq (⟨⟨v_p, he.some⟩⟩ : Nonempty (Quiver.Star v)) v_p
  exact ⟨fun h ↦ ⟨h.trans hsum, (h.trans hsum).trans hreg⟩, fun h ↦ h.1.trans hsum.symm⟩
end GraphMonoidCriterion

/-! ### 6. Counterexamples to Omitted Source-Freeness and Root-Star Hypotheses -/

section Algorithm1Counterexamples

private inductive SrcRootedV : Type | R | v | w deriving DecidableEq
private instance instFintypeSrcRootedV : Fintype SrcRootedV :=
  ⟨{.R, .v, .w}, fun x ↦ by cases x <;> simp⟩
private instance instQuiverSrcRootedV : Quiver.{0} SrcRootedV where
  Hom
    | .R, .v => Bool
    | .v, .w => Unit
    | .w, .w => Unit
    | _, _ => Empty
private instance instFintypeSrcRootedHom (a b : SrcRootedV) : Fintype (a ⟶ b) :=
  match a, b with
  | .R, .v => (inferInstance : Fintype Bool)
  | .v, .w | .w, .w => (inferInstance : Fintype Unit)
  | .R, .R | .R, .w | .v, .R | .v, .v | .w, .R | .w, .v => (inferInstance : Fintype Empty)

private lemma card_srcStarR : Nat.card (Quiver.Star SrcRootedV.R) = 2 := by
  let e : Quiver.Star SrcRootedV.R ≃ Bool :=
    { toFun := fun | ⟨.v, b⟩ => b | ⟨.R, e⟩ | ⟨.w, e⟩ => Empty.elim e
      invFun := fun b ↦ ⟨.v, b⟩
      left_inv := fun | ⟨.v, _⟩ => rfl | ⟨.R, e⟩ | ⟨.w, e⟩ => Empty.elim e
      right_inv := fun _ ↦ rfl }
  exact (Nat.card_congr e).trans (by simp)
private lemma card_srcStarV : Nat.card (Quiver.Star SrcRootedV.v) = 1 := by
  let e : Quiver.Star SrcRootedV.v ≃ Unit :=
    { toFun := fun | ⟨.w, ()⟩ => () | ⟨.R, e⟩ | ⟨.v, e⟩ => Empty.elim e
      invFun := fun _ ↦ ⟨.w, ()⟩
      left_inv := fun | ⟨.w, _⟩ => rfl | ⟨.R, e⟩ | ⟨.v, e⟩ => Empty.elim e
      right_inv := fun _ ↦ rfl }
  exact (Nat.card_congr e).trans (by simp)
private lemma card_srcStarW : Nat.card (Quiver.Star SrcRootedV.w) = 1 := by
  let e : Quiver.Star SrcRootedV.w ≃ Unit :=
    { toFun := fun | ⟨.w, ()⟩ => () | ⟨.R, e⟩ | ⟨.v, e⟩ => Empty.elim e
      invFun := fun _ ↦ ⟨.w, ()⟩
      left_inv := fun | ⟨.w, _⟩ => rfl | ⟨.R, e⟩ | ⟨.v, e⟩ => Empty.elim e
      right_inv := fun _ ↦ rfl }
  exact (Nat.card_congr e).trans (by simp)

private abbrev SrcCompl := Quiver.ComplSubquiver ({SrcRootedV.R} : Set SrcRootedV)
private lemma src_v_mem : SrcRootedV.v ∉ ({SrcRootedV.R} : Set SrcRootedV) := fun h ↦ by cases h
private lemma src_w_mem : SrcRootedV.w ∉ ({SrcRootedV.R} : Set SrcRootedV) := fun h ↦ by cases h
private def srcC_v : SrcCompl := ⟨.v, src_v_mem⟩
private def srcC_w : SrcCompl := ⟨.w, src_w_mem⟩
private lemma srcC_cases (x : SrcCompl) : x = srcC_v ∨ x = srcC_w := by
  rcases x with ⟨_ | _ | _, hx⟩
  · exact (hx (Set.mem_singleton _)).elim
  · exact .inl (Subtype.ext rfl)
  · exact .inr (Subtype.ext rfl)
private def srcC_star_v_nonempty : Quiver.Star srcC_v ≃ Unit :=
  { toFun := fun _ ↦ ()
    invFun := fun () ↦ ⟨srcC_w, (() : SrcRootedV.v ⟶ .w)⟩
    left_inv := fun ⟨⟨x, hx⟩, e⟩ ↦ by
      rcases x with _ | _ | _; · exact (hx (Set.mem_singleton _)).elim
      · exact Empty.elim e
      · cases e; rfl
    right_inv := fun () ↦ rfl }
private def srcC_star_w_nonempty : Quiver.Star srcC_w ≃ Unit :=
  { toFun := fun _ ↦ ()
    invFun := fun () ↦ ⟨srcC_w, (() : SrcRootedV.w ⟶ .w)⟩
    left_inv := fun ⟨⟨x, hx⟩, e⟩ ↦ by
      rcases x with _ | _ | _; · exact (hx (Set.mem_singleton _)).elim
      · exact Empty.elim e
      · cases e; rfl
    right_inv := fun () ↦ rfl }

/-- **Counterexample to unguarded Algorithm 1 (`main.tex` lines 1403–1428)**: on the 3-vertex
finite sink-free rooted quiver `SrcRootedV` (`R →² v`, `v →¹ w`, `w →¹ w`) with `t⁻¹(R) = ∅`,
`(SrcRootedV, .R)` admits an actual labelling and its complement `ComplSubquiver {.R}` admits a
pre-actual labelling, yet `v` has empty `Costar` in `ComplSubquiver {.R}` and `preActualIter` fails
to terminate positively (`preActualIter 2 = none` and `preActualIter (Fintype.card _) = none`). -/
theorem srcRooted_refutes_algorithm1 :
    ∃ (V : Type) (_ : Quiver.{0} V) (_ : Fintype V) (_ : DecidableEq V)
      (_ : ∀ a b : V, Fintype (a ⟶ b)) (R : V),
      Quiver.IsRootedGraph V R ∧ Quiver.HasNoSinks V ∧ (∀ u : V, IsEmpty (u ⟶ R)) ∧
      HasActualLabelling V R ∧ HasPreActualLabelling (Quiver.ComplSubquiver ({R} : Set V)) ∧
      ¬ Quiver.IsSourceFree (Quiver.ComplSubquiver ({R} : Set V)) ∧
      preActualIter (V := Quiver.ComplSubquiver ({R} : Set V)) 2 = none ∧
      preActualIter (V := Quiver.ComplSubquiver ({R} : Set V))
        (Fintype.card (Quiver.ComplSubquiver ({R} : Set V))) = none := by
  let pR_v : Quiver.Path SrcRootedV.R .v :=
    (Quiver.Path.nil : Quiver.Path SrcRootedV.R .R).cons (true : SrcRootedV.R ⟶ .v)
  have hRoot : Quiver.IsRootedGraph SrcRootedV .R
    | .R => ⟨.nil⟩
    | .v => ⟨pR_v⟩
    | .w => ⟨pR_v.cons (() : SrcRootedV.v ⟶ .w)⟩
  have hNS : Quiver.HasNoSinks SrcRootedV := (Quiver.hasNoSinks_iff_nonempty_star SrcRootedV).mpr
    fun | .R => ⟨⟨.v, true⟩⟩ | .v => ⟨⟨.w, ()⟩⟩ | .w => ⟨⟨.w, ()⟩⟩
  have hNoIn : ∀ u : SrcRootedV, IsEmpty (u ⟶ .R) := fun
    | .R | .v | .w => inferInstanceAs (IsEmpty Empty)
  have hL : HasActualLabelling SrcRootedV .R := by
    let mult : Unit → Multiset Unit := fun _ ↦ {(), ()}
    have hUnit : ∀ s t : Multiset Unit, s.card = t.card → s = t := fun s t h ↦ by
      ext ⟨⟩; rw [Multiset.count_eq_card_filter_eq, Multiset.count_eq_card_filter_eq]; simpa using h
    refine hasActualLabelling_of_nonempty
      { no_incoming_root := hNoIn, label := fun _ ↦ (), prevLabel := fun _ ↦ (), multiset := mult
        out_add_prev := fun ⟨x, hx⟩ ↦ hUnit _ _ <| by
          rw [Multiset.card_add, Multiset.card_map, card_outTargetMultiset, Multiset.card_singleton]
          rcases x with _ | _ | _
          · exact (hx rfl).elim
          · rw [card_srcStarV]; rfl
          · rw [card_srcStarW]; rfl
        incoming_eq := fun _ _ ↦ rfl
        root_multiset := hUnit _ _ <| by
          rw [Multiset.card_map, card_outTargetMultiset, card_srcStarR]; rfl }
  have hPre : HasPreActualLabelling SrcCompl := by
    have hUnit : ∀ s t : Multiset Unit, s.card = t.card → s = t := fun s t h ↦ by
      ext ⟨⟩; rw [Multiset.count_eq_card_filter_eq, Multiset.count_eq_card_filter_eq]; simpa using h
    exact hasPreActualLabelling_of_nonempty
      { label := fun _ ↦ (), prevLabel := fun _ ↦ (), multiset := fun _ ↦ {(), ()}
        out_add_prev := fun x ↦ hUnit _ _ <| by
          have hs : Nat.card (Quiver.Star x) = 1 := by
            rcases srcC_cases x with rfl | rfl
            · exact (Nat.card_congr srcC_star_v_nonempty).trans (by simp)
            · exact (Nat.card_congr srcC_star_w_nonempty).trans (by simp)
          rw [Multiset.card_add, Multiset.card_map, card_outTargetMultiset, hs,
            Multiset.card_singleton]
          rfl
        incoming_eq := fun _ ↦ rfl }
  have hNotSrc : ¬ Quiver.IsSourceFree SrcCompl := fun h ↦ by
    obtain ⟨⟨x, hx⟩, e⟩ := h srcC_v
    rcases x with _ | _ | _; · exact hx (Set.mem_singleton _)
    · exact Empty.elim e
    · exact Empty.elim e
  let c₀ : SrcCompl → Finset SrcCompl := fun _ ↦ Finset.univ
  have hCons0 : ConsistentPred c₀ := fun _ _ _ _ _ ↦ rfl
  have hPredV : predCls c₀ srcC_v = ∅ := by
    have hflt : (@Finset.filter SrcCompl (fun u ↦ Nonempty (u ⟶ srcC_v))
        (fun u ↦ decidableNonemptyHom u srcC_v) Finset.univ) = ∅ := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_nonempty_iff]
      rcases srcC_cases u with rfl | rfl <;> exact ⟨fun e ↦ Empty.elim e⟩
    simp [predCls, hflt]
  have hPredW : predCls c₀ srcC_w = Finset.univ :=
    predCls_eq hCons0 (u := srcC_v) (v := srcC_w) (() : SrcRootedV.v ⟶ .w)
  have hOutV : (outTargetMultiset srcC_v).map c₀ = {Finset.univ} := by
    rw [outTargetMultiset_eq_of_equiv srcC_star_v_nonempty.symm, Multiset.map_map]; simp [c₀]
  have hOutW : (outTargetMultiset srcC_w).map c₀ = {Finset.univ} := by
    rw [outTargetMultiset_eq_of_equiv srcC_star_w_nonempty.symm, Multiset.map_map]; simp [c₀]
  have hSigNe : preActualSig c₀ srcC_v ≠ preActualSig c₀ srcC_w := fun heq ↦ by
    dsimp only [preActualSig] at heq
    rw [hOutV, hOutW, hPredV, hPredW] at heq
    have hmem :
        (∅ : Finset SrcCompl) ∈ ({Finset.univ} + {Finset.univ} : Multiset (Finset SrcCompl)) :=
      heq ▸ (by simp : (∅ : Finset SrcCompl) ∈ ({Finset.univ} + {∅} : Multiset (Finset SrcCompl)))
    simp only [Multiset.mem_add, Multiset.mem_singleton, or_self] at hmem
    exact absurd (hmem.symm ▸ Finset.mem_univ srcC_v) (Finset.notMem_empty _)
  let c₁ : SrcCompl → Finset SrcCompl :=
    fun x ↦ Finset.univ.filter fun y ↦ preActualSig c₀ y = preActualSig c₀ x
  have hc₁_ne : c₁ srcC_v ≠ c₁ srcC_w := fun h ↦ by
    have hmem : srcC_v ∈ c₁ srcC_w := h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    exact hSigNe (Finset.mem_filter.mp hmem).2
  have hNotCons1 : ¬ ConsistentPred c₁ := fun hC ↦
    hc₁_ne (hC srcC_w srcC_v srcC_w ⟨(() : srcC_v ⟶ srcC_w)⟩ ⟨(() : srcC_w ⟶ srcC_w)⟩)
  have hIter1 : preActualIter (V := SrcCompl) 1 = some c₁ := by
    change preActualStep c₀ = some c₁
    exact preActualStep_eq_some_iff.mpr ⟨hCons0, rfl⟩
  have hStep1 : preActualStep c₁ = none := by simp [preActualStep, hNotCons1]
  have hIter2 : preActualIter (V := SrcCompl) 2 = none := by
    change (preActualIter (V := SrcCompl) 1).bind preActualStep = none
    rw [hIter1, Option.bind_some, hStep1]
  have hCard : Fintype.card SrcCompl = 2 := by
    have hne : srcC_w ≠ srcC_v := fun h ↦ nomatch congrArg Subtype.val h
    have he : SrcCompl ≃ Bool :=
      { toFun := fun x ↦ if x = srcC_v then false else true
        invFun := fun b ↦ if b then srcC_w else srcC_v
        left_inv := fun x ↦ by
          rcases srcC_cases x with rfl | rfl
          · simp
          · simp [hne]
        right_inv := fun
          | false => by simp
          | true => by simp [hne] }
    exact (Fintype.card_congr he).trans (by simp)
  exact ⟨SrcRootedV, instQuiverSrcRootedV, instFintypeSrcRootedV, inferInstance,
    instFintypeSrcRootedHom, .R, hRoot, hNS, hNoIn, hL, hPre, hNotSrc, hIter2, hCard ▸ hIter2⟩

/-- **Counterexample to unguarded root extension (`main.tex` lines 1423–1428)**: the 1-vertex
edgeless quiver `(Unit, ())` is rooted with `t⁻¹(()) = ∅` and source-free complement, and admits
an actual labelling despite violating `Nonempty (Quiver.Star ())`. -/
theorem edgelessUnit_refutes_rootOut :
    ∃ (V : Type) (_ : Quiver.{0} V) (_ : Fintype V) (_ : ∀ a b : V, Fintype (a ⟶ b)) (R : V),
      Quiver.IsRootedGraph V R ∧ (∀ u : V, IsEmpty (u ⟶ R)) ∧
      Quiver.IsSourceFree (Quiver.ComplSubquiver ({R} : Set V)) ∧
      HasActualLabelling V R ∧ ¬ Nonempty (Quiver.Star R) := by
  let q : Quiver.{0} Unit := { Hom := fun _ _ ↦ Empty }
  let _ : Quiver.{0} Unit := q
  let _ : ∀ a b : Unit, Fintype (a ⟶ b) := fun _ _ ↦ inferInstanceAs (Fintype Empty)
  have hNoOut : IsEmpty (Quiver.Star ((): Unit)) := ⟨fun ⟨_, e⟩ ↦ Empty.elim e⟩
  refine ⟨Unit, q, inferInstance, inferInstance, (), fun () ↦ ⟨.nil⟩,
    fun () ↦ inferInstanceAs (IsEmpty Empty),
    fun ⟨(), h⟩ ↦ (h (Set.mem_singleton _)).elim, ?_, not_nonempty_iff.mpr hNoOut⟩
  exact hasActualLabelling_of_nonempty
    { no_incoming_root := fun () ↦ inferInstanceAs (IsEmpty Empty)
      label := fun _ ↦ (), prevLabel := fun ⟨(), h⟩ ↦ (h rfl).elim
      multiset := fun _ ↦ 0, out_add_prev := fun ⟨(), h⟩ ↦ (h rfl).elim
      incoming_eq := fun _ e ↦ Empty.elim e
      root_multiset := by
        let _ : IsEmpty (Quiver.Star ((): Unit)) := hNoOut
        rw [outTargetMultiset_eq_univ_map, Finset.univ_eq_empty]; rfl }

end Algorithm1Counterexamples

end Papers.arxiv_2507_07503
