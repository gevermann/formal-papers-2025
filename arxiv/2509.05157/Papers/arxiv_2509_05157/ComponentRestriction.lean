module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monika Henzinger, Evangelos Kosinas, Robin
   Münk, Harald Räcke, "Efficient Contractions of Dynamic Graphs -- with Applications",
   arXiv:2509.05157, https://arxiv.org/abs/2509.05157, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2025.36. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05157.Sparsifier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global-to-Component DSF/DCS Restriction and Batch Dynamic Graph Updates

This module supplies the data-structure plumbing needed to execute Algorithm 3
(`main.tex`, lines 606–638) on a **single global** fully dynamic
`(DSF, DCS, DynamicAdjSampler)` instance while invoking `corollary_ccNMC` on arbitrary
edge-isolated components `S ⊆ Fin n` with exact worst-case and telescoping amortized potentials:

* **Sequential probability union bound (`pmf_bind_fail_le`)**: composes high-probability bounds
  across adaptive `PMF.bind` steps.
* **Component restriction (`embedDSF`, `restrictDSFImpl_exists`, `embedDCS`,
  `restrictDCSImpl_exists`)**: simulates `dsfSpec S.card` and `dcsSpec S.card` inside global
  `dsfSpec n` and `dcsSpec n` implementations with identical update bounds and identical global
  amortized potential `Φ`.
-/

public section

namespace Papers.arxiv_2509_05157

open Finset
open scoped ENNReal
open Cslib.Multigraph Cslib.DataStructure

/-! ### Adaptive sequential union bound on `PMF.bind` -/

section PMFBind

/-- Adaptive union bound for `PMF.bind`: if `p` fails predicate `P` with probability `≤ ε₁` and
`f a` fails predicate `Q` with probability `≤ ε₂` whenever `P a` holds, then `p.bind f` fails `Q`
with probability `≤ ε₁ + ε₂`. -/
theorem pmf_bind_fail_le {α β : Type*} (p : PMF α) (f : α → PMF β)
    (P : α → Prop) (Q : β → Prop) (ε₁ ε₂ : ℝ≥0∞)
    (h1 : p.toOuterMeasure {a | ¬P a} ≤ ε₁)
    (h2 : ∀ a, P a → (f a).toOuterMeasure {b | ¬Q b} ≤ ε₂) :
    (p.bind f).toOuterMeasure {b | ¬Q b} ≤ ε₁ + ε₂ := by
  classical
  have hbind : (p.bind f).toOuterMeasure {b | ¬Q b} =
      ∑' a : α, p a * (f a).toOuterMeasure {b | ¬Q b} := by
    rw [PMF.toOuterMeasure_apply]
    have hstep : ∀ b : β, {b | ¬Q b}.indicator (p.bind f) b =
        ∑' a : α, p a * {b | ¬Q b}.indicator (f a) b := by
      intro b
      by_cases hb : ¬Q b
      · rw [Set.indicator_of_mem hb, PMF.bind_apply]
        exact tsum_congr fun a => by rw [Set.indicator_of_mem hb]
      · have hb' : b ∉ {b | ¬Q b} := hb
        simp only [Set.indicator_of_notMem hb', mul_zero, tsum_zero]
    simp_rw [hstep]
    rw [tsum_comm]
    refine tsum_congr fun a => ?_
    rw [ENNReal.tsum_mul_left, PMF.toOuterMeasure_apply]
  rw [hbind]
  have hsplit : ∀ a : α, p a * (f a).toOuterMeasure {b | ¬Q b} ≤
      {a | ¬P a}.indicator p a + p a * ε₂ := by
    intro a
    by_cases hPa : P a
    · have hnot : a ∉ {a | ¬P a} := by simpa [Set.mem_ofPred_eq] using hPa
      rw [Set.indicator_of_notMem hnot, zero_add]
      exact mul_le_mul_right (h2 a hPa) (p a)
    · have hmem : a ∈ {a | ¬P a} := hPa
      rw [Set.indicator_of_mem hmem]
      have hle1 : (f a).toOuterMeasure {b | ¬Q b} ≤ 1 := by
        rw [PMF.toOuterMeasure_apply]
        calc ∑' b : β, {b | ¬Q b}.indicator (f a) b
            ≤ ∑' b : β, (f a) b := tsum_le_tsum fun b => by
              by_cases hb : ¬Q b
              · rw [Set.indicator_of_mem hb]
              · rw [Set.indicator_of_notMem hb]; exact zero_le
          _ = 1 := (f a).tsum_coe
      calc p a * (f a).toOuterMeasure {b | ¬Q b} ≤ p a * 1 := mul_le_mul_right hle1 (p a)
        _ = p a := mul_one (p a)
        _ ≤ p a + p a * ε₂ := le_self_add
  calc ∑' a : α, p a * (f a).toOuterMeasure {b | ¬Q b}
      ≤ ∑' a : α, ({a | ¬P a}.indicator p a + p a * ε₂) := tsum_le_tsum hsplit
    _ = (∑' a : α, {a | ¬P a}.indicator p a) + ∑' a : α, p a * ε₂ := tsum_add
    _ = p.toOuterMeasure {a | ¬P a} + (∑' a : α, p a) * ε₂ := by
        rw [← PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right]
    _ = p.toOuterMeasure {a | ¬P a} + ε₂ := by rw [p.tsum_coe, one_mul]
    _ ≤ ε₁ + ε₂ := add_le_add_left h1 ε₂

end PMFBind

/-! ### Edge-isolated vertex subsets and global DSF/DCS restriction -/

section ComponentRestriction

/-- A vertex subset `S ⊆ Fin n` is **edge-isolated** in `G` if no edge of `G` connects a vertex
in `S` to a vertex outside `S`. -/
def IsEdgeIsolated {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∉ S, ¬G.Adj u v

/-- Characterization of `IsEdgeIsolated`. -/
theorem isEdgeIsolated_iff {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} :
    IsEdgeIsolated G S ↔ ∀ u ∈ S, ∀ v ∉ S, ¬G.Adj u v :=
  Iff.rfl

/-- Canonical vertex embedding `Fin S.card ↪ Fin n` induced by `compEquiv S`. -/
noncomputable def compEmb {n : ℕ} (S : Finset (Fin n)) : Fin S.card ↪ Fin n :=
  ⟨fun i => (compEquiv S i).1, fun _ _ h => (compEquiv S).injective (Subtype.ext h)⟩

/-- Evaluation of `compEmb`. -/
theorem compEmb_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin S.card) :
    compEmb S i = (compEquiv S i).1 := by
  unfold compEmb; rfl

/-- Canonical edge embedding `Sym2 (Fin S.card) ↪ Sym2 (Fin n)` induced by `compEmb S`. -/
noncomputable def compEdgeEmb {n : ℕ} (S : Finset (Fin n)) :
    Sym2 (Fin S.card) ↪ Sym2 (Fin n) :=
  ⟨Sym2.map (compEmb S), Sym2.map.injective (compEmb S).injective⟩

/-- Evaluation of `compEdgeEmb` on unordered pairs. -/
theorem compEdgeEmb_mk {n : ℕ} (S : Finset (Fin n)) (i j : Fin S.card) :
    compEdgeEmb S s(i, j) = s(compEmb S i, compEmb S j) := by
  unfold compEdgeEmb; rfl

/-- Every endpoint of `compEdgeEmb S e` lies in `S`. -/
private theorem mem_of_mem_compEdgeEmb {n : ℕ} {S : Finset (Fin n)} {e : Sym2 (Fin S.card)}
    {x : Fin n} (hx : x ∈ compEdgeEmb S e) : x ∈ S := by
  induction e using Sym2.ind with
  | _ i j =>
    change x ∈ s((compEquiv S i).1, (compEquiv S j).1) at hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact (compEquiv S i).2
    · exact (compEquiv S j).2

/-- `compEdgeEmb S e` is non-diagonal iff `e` is non-diagonal. -/
private theorem compEdgeEmb_isDiag_iff {n : ℕ} {S : Finset (Fin n)} (e : Sym2 (Fin S.card)) :
    (compEdgeEmb S e).IsDiag ↔ e.IsDiag := by
  induction e using Sym2.ind with
  | _ i j =>
    change (s(compEmb S i, compEmb S j)).IsDiag ↔ (s(i, j)).IsDiag
    simp [Sym2.mk_isDiag_iff, (compEmb S).injective.eq_iff]

/-- Connectivity in a disjoint union of `E_out` (both endpoints outside `S`) and `E_in` (image of
`F_loc` inside `S`) restricts faithfully to `S` and `Sᶜ`. -/
theorem joins_split_iff {n : ℕ} {S : Finset (Fin n)}
    {E_out : Finset (Sym2 (Fin n))} (hout : ∀ e ∈ E_out, ∀ v ∈ e, v ∉ S)
    (F_loc : Finset (Sym2 (Fin S.card))) :
    let E_tot : Set (Sym2 (Fin n)) := ↑(E_out ∪ F_loc.map (compEdgeEmb S))
    (∀ i j : Fin S.card,
      Joins id E_tot (compEmb S i) (compEmb S j) ↔
        Joins id (F_loc : Set (Sym2 (Fin S.card))) i j) ∧
    (∀ u v : Fin n, u ∉ S → v ∉ S →
      (Joins id E_tot u v ↔ Joins id (E_out : Set (Sym2 (Fin n))) u v)) ∧
    (∀ u v : Fin n, Joins id E_tot u v → (u ∈ S ↔ v ∈ S)) := by
  intro E_tot
  have hpres : ∀ u v : Fin n, Joins id E_tot u v → (u ∈ S ↔ v ∈ S) := by
    intro u v hj
    induction hj with
    | refl => exact Iff.rfl
    | @tail a b _ hstep ih =>
      obtain ⟨e, he, hab⟩ := hstep
      change e = s(a, b) at hab
      have he' : e ∈ E_out ∨ e ∈ F_loc.map (compEdgeEmb S) :=
        Finset.mem_union.mp (Finset.mem_coe.mp he)
      rcases he' with heo | hei
      · have ha : a ∉ S := hout e heo a (hab ▸ Sym2.mem_mk_left a b)
        have hb : b ∉ S := hout e heo b (hab ▸ Sym2.mem_mk_right a b)
        exact ih.trans (iff_of_false ha hb)
      · obtain ⟨e₀, _, rfl⟩ := Finset.mem_map.mp hei
        have ha : a ∈ S := mem_of_mem_compEdgeEmb (hab ▸ Sym2.mem_mk_left a b)
        have hb : b ∈ S := mem_of_mem_compEdgeEmb (hab ▸ Sym2.mem_mk_right a b)
        exact ih.trans (iff_of_true ha hb)
  have h1 : ∀ i j : Fin S.card,
      Joins id E_tot (compEmb S i) (compEmb S j) ↔
        Joins id (F_loc : Set (Sym2 (Fin S.card))) i j := by
    intro i j
    constructor
    · intro hj
      have hgen : ∀ x y : Fin n, Joins id E_tot x y →
          ∀ (hx : x ∈ S) (hy : y ∈ S),
            Joins id (F_loc : Set (Sym2 (Fin S.card)))
              ((compEquiv S).symm ⟨x, hx⟩) ((compEquiv S).symm ⟨y, hy⟩) := by
        intro x y hj'
        induction hj' with
        | refl =>
          intro hx hy
          exact Joins.refl _
        | @tail a b hj_xa hstep ih =>
          intro hx hb
          obtain ⟨e, he, hab⟩ := hstep
          change e = s(a, b) at hab
          have ha : a ∈ S := (hpres _ _ hj_xa).mp hx
          have he' : e ∈ E_out ∨ e ∈ F_loc.map (compEdgeEmb S) :=
            Finset.mem_union.mp (Finset.mem_coe.mp he)
          rcases he' with heo | hei
          · exact absurd ha (hout e heo a (hab ▸ Sym2.mem_mk_left a b))
          · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp hei
            refine (ih hx ha).trans (Joins.of_mem (Finset.mem_coe.mpr he₀) ?_)
            apply (compEdgeEmb S).injective
            change compEdgeEmb S e₀ = s(compEmb S ((compEquiv S).symm ⟨a, ha⟩),
              compEmb S ((compEquiv S).symm ⟨b, hb⟩))
            have ha' : compEmb S ((compEquiv S).symm ⟨a, ha⟩) = a := by
              change (compEquiv S ((compEquiv S).symm ⟨a, ha⟩)).1 = a; simp
            have hb' : compEmb S ((compEquiv S).symm ⟨b, hb⟩) = b := by
              change (compEquiv S ((compEquiv S).symm ⟨b, hb⟩)).1 = b; simp
            rw [ha', hb']; exact hab
      have hres := hgen (compEmb S i) (compEmb S j) hj (compEquiv S i).2 (compEquiv S j).2
      have hi : (compEquiv S).symm ⟨compEmb S i, (compEquiv S i).2⟩ = i :=
        (compEquiv S).symm_apply_apply i
      have hj' : (compEquiv S).symm ⟨compEmb S j, (compEquiv S j).2⟩ = j :=
        (compEquiv S).symm_apply_apply j
      rwa [hi, hj'] at hres
    · intro hj
      induction hj with
      | refl => exact Joins.refl _
      | @tail a b _ hstep ih =>
        obtain ⟨e₀, he₀, hab⟩ := hstep
        change e₀ = s(a, b) at hab
        refine ih.trans (Joins.of_mem (e := compEdgeEmb S e₀) ?_ ?_)
        · exact Finset.mem_coe.mpr (Finset.mem_union_right E_out
            (Finset.mem_map_of_mem (compEdgeEmb S) (Finset.mem_coe.mp he₀)))
        · change Sym2.map (compEmb S) e₀ = s(compEmb S a, compEmb S b)
          rw [hab, Sym2.map_mk]
  have h2 : ∀ u v : Fin n, u ∉ S → v ∉ S →
      (Joins id E_tot u v ↔ Joins id (E_out : Set (Sym2 (Fin n))) u v) := by
    intro u v hu hv
    constructor
    · intro hj
      have hgen : ∀ x y : Fin n, Joins id E_tot x y → x ∉ S →
          Joins id (E_out : Set (Sym2 (Fin n))) x y := by
        intro x y hj' hx
        induction hj' with
        | refl => exact Joins.refl _
        | @tail a b hj_xa hstep ih =>
          obtain ⟨e, he, hab⟩ := hstep
          change e = s(a, b) at hab
          have ha : a ∉ S := mt (hpres _ _ hj_xa).mpr hx
          have he' : e ∈ E_out ∨ e ∈ F_loc.map (compEdgeEmb S) :=
            Finset.mem_union.mp (Finset.mem_coe.mp he)
          rcases he' with heo | hei
          · exact ih.trans (Joins.of_mem (Finset.mem_coe.mpr heo) hab)
          · obtain ⟨e₀, _, rfl⟩ := Finset.mem_map.mp hei
            exact absurd (mem_of_mem_compEdgeEmb (hab ▸ Sym2.mem_mk_left a b)) ha
      exact hgen u v hj hu
    · intro hj
      exact hj.mono (Finset.coe_subset.mpr Finset.subset_union_left)
  exact ⟨h1, h2, hpres⟩

/-- Acyclicity in `E_out ∪ F_loc.map (compEdgeEmb S)` splits into acyclicity of `E_out` and
acyclicity of `F_loc`. -/
private theorem isAcyclic_split {n : ℕ} {S : Finset (Fin n)}
    {E_out : Finset (Sym2 (Fin n))} (hout : ∀ e ∈ E_out, ∀ v ∈ e, v ∉ S)
    {F_loc : Finset (Sym2 (Fin S.card))}
    (hAo : IsAcyclic id (E_out : Set (Sym2 (Fin n))))
    (hAi : IsAcyclic id (F_loc : Set (Sym2 (Fin S.card)))) :
    IsAcyclic id (↑(E_out ∪ F_loc.map (compEdgeEmb S)) : Set (Sym2 (Fin n))) := by
  classical
  have hdisj : Disjoint E_out (F_loc.map (compEdgeEmb S)) := by
    rw [Finset.disjoint_left]
    intro e heo hei
    obtain ⟨e₀, _, rfl⟩ := Finset.mem_map.mp hei
    induction e₀ using Sym2.ind with
    | _ i j => exact hout _ heo (compEmb S i) (Sym2.mem_mk_left _ _) (compEquiv S i).2
  rw [isAcyclic_iff] at hAo hAi ⊢
  intro e he a b hab hj
  change e = s(a, b) at hab
  rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with heo | hei
  · have hset : (↑(E_out ∪ F_loc.map (compEdgeEmb S)) : Set (Sym2 (Fin n))) \ {e} =
        ↑(E_out.erase e ∪ F_loc.map (compEdgeEmb S)) := by
      ext g
      simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_union, Set.mem_singleton_iff,
        Finset.mem_erase]
      constructor
      · rintro ⟨go | gi, hge⟩
        · exact Or.inl ⟨hge, go⟩
        · exact Or.inr gi
      · rintro (⟨hge, go⟩ | gi)
        · exact ⟨Or.inl go, hge⟩
        · exact ⟨Or.inr gi, fun h => Finset.disjoint_left.mp hdisj heo (h ▸ gi)⟩
    rw [hset] at hj
    have ha : a ∉ S := hout e heo a (hab ▸ Sym2.mem_mk_left a b)
    have hb : b ∉ S := hout e heo b (hab ▸ Sym2.mem_mk_right a b)
    have hjo := (joins_split_iff (fun g hg => hout g (Finset.mem_of_mem_erase hg)) F_loc).2.1
      a b ha hb |>.mp hj
    rw [Finset.coe_erase] at hjo
    exact hAo e heo a b hab hjo
  · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp hei
    have hset : (↑(E_out ∪ F_loc.map (compEdgeEmb S)) : Set (Sym2 (Fin n))) \ {compEdgeEmb S e₀} =
        ↑(E_out ∪ (F_loc.erase e₀).map (compEdgeEmb S)) := by
      ext g
      simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_union, Set.mem_singleton_iff,
        Finset.mem_map, Finset.mem_erase]
      constructor
      · rintro ⟨go | ⟨g₀, hg₀, rfl⟩, hne⟩
        · exact Or.inl go
        · exact Or.inr ⟨g₀, ⟨fun h => hne (congrArg (compEdgeEmb S) h), hg₀⟩, rfl⟩
      · rintro (go | ⟨g₀, ⟨hne, hg₀⟩, rfl⟩)
        · exact ⟨Or.inl go, fun h => Finset.disjoint_left.mp hdisj (h ▸ go) hei⟩
        · exact ⟨Or.inr ⟨g₀, hg₀, rfl⟩, fun h => hne ((compEdgeEmb S).injective h)⟩
    rw [hset] at hj
    induction e₀ using Sym2.ind with
    | _ i j =>
      have hab' : s(compEmb S i, compEmb S j) = s(a, b) := hab
      rcases Sym2.eq_iff.mp hab' with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · subst ha; subst hb
        have hji := (joins_split_iff hout (F_loc.erase s(i, j))).1 i j |>.mp hj
        rw [Finset.coe_erase] at hji
        exact hAi s(i, j) he₀ i j rfl hji
      · subst ha; subst hb
        have hji := (joins_split_iff hout (F_loc.erase s(i, j))).1 j i |>.mp hj
        rw [Finset.coe_erase] at hji
        exact hAi s(i, j) he₀ j i Sym2.eq_swap hji

/-- Embed a local `DSFState S.card` into a global `DSFState n` by adjoining frozen outside edges
`E_out` and outside spanning forest `F_out`. -/
noncomputable def embedDSF {n : ℕ} (S : Finset (Fin n))
    (E_out F_out : Finset (Sym2 (Fin n)))
    (hout : ∀ e ∈ E_out, ∀ v ∈ e, v ∉ S)
    (hloop_out : ∀ e ∈ E_out, ¬e.IsDiag)
    (hspan_out : IsSpanningForest id E_out F_out)
    (s : DSFState S.card) : DSFState n where
  edges := E_out ∪ s.edges.map (compEdgeEmb S)
  forest := F_out ∪ s.forest.map (compEdgeEmb S)
  loopless := by
    intro e he
    rcases Finset.mem_union.mp he with heo | hei
    · exact hloop_out e heo
    · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp hei
      exact mt (compEdgeEmb_isDiag_iff e₀).mp (s.loopless e₀ he₀)
  spanning := by
    have hFout_out : ∀ e ∈ F_out, ∀ v ∈ e, v ∉ S := fun e he => hout e (hspan_out.subset he)
    refine ⟨Finset.union_subset_union hspan_out.subset
        (Finset.map_subset_map.mpr s.spanning.subset),
      isAcyclic_split hFout_out hspan_out.isAcyclic s.spanning.isAcyclic, ?_⟩
    intro e he a b hab
    change e = s(a, b) at hab
    rcases Finset.mem_union.mp he with heo | hei
    · have ha : a ∉ S := hout e heo a (hab ▸ Sym2.mem_mk_left a b)
      have hb : b ∉ S := hout e heo b (hab ▸ Sym2.mem_mk_right a b)
      have hgj := (joins_split_iff hFout_out s.forest).2.1 a b ha hb |>.mpr
        (hspan_out.joins e heo a b hab)
      exact hgj
    · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp hei
      induction e₀ using Sym2.ind with
      | _ i j =>
        have hab' : s(compEmb S i, compEmb S j) = s(a, b) := hab
        rcases Sym2.eq_iff.mp hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (joins_split_iff hFout_out s.forest).1 i j |>.mpr
            (s.spanning.joins s(i, j) he₀ i j rfl)
        · exact (joins_split_iff hFout_out s.forest).1 j i |>.mpr
            (s.spanning.joins s(i, j) he₀ j i Sym2.eq_swap)

/-- Edges of `embedDSF`. -/
theorem embedDSF_edges {n : ℕ} (S : Finset (Fin n)) (E_out F_out : Finset (Sym2 (Fin n)))
    (hout : ∀ e ∈ E_out, ∀ v ∈ e, v ∉ S) (hloop_out : ∀ e ∈ E_out, ¬e.IsDiag)
    (hspan_out : IsSpanningForest id E_out F_out) (s : DSFState S.card) :
    (embedDSF S E_out F_out hout hloop_out hspan_out s).edges =
      E_out ∪ s.edges.map (compEdgeEmb S) := by
  unfold embedDSF; rfl

/-- Forest of `embedDSF`. -/
theorem embedDSF_forest {n : ℕ} (S : Finset (Fin n)) (E_out F_out : Finset (Sym2 (Fin n)))
    (hout : ∀ e ∈ E_out, ∀ v ∈ e, v ∉ S) (hloop_out : ∀ e ∈ E_out, ¬e.IsDiag)
    (hspan_out : IsSpanningForest id E_out F_out) (s : DSFState S.card) :
    (embedDSF S E_out F_out hout hloop_out hspan_out s).forest =
      F_out ∪ s.forest.map (compEdgeEmb S) := by
  unfold embedDSF; rfl

/-- Extensionality for `DSFState`: determined by `edges` and `forest`. -/
theorem dsfState_ext {n : ℕ} {s₁ s₂ : DSFState n}
    (he : s₁.edges = s₂.edges) (hf : s₁.forest = s₂.forest) : s₁ = s₂ := by
  cases s₁; cases s₂; congr

/-- Extensionality for `DCSState`: determined by `edges` and `forest`. -/
theorem dcsState_ext {n : ℕ} {s₁ s₂ : DCSState n}
    (he : s₁.edges = s₂.edges) (hf : s₁.forest = s₂.forest) : s₁ = s₂ := by
  cases s₁; cases s₂; congr

/-- Lift a local `DSFOp S.card` to a global `DSFOp n`. -/
private noncomputable def liftDSFOp {n : ℕ} (S : Finset (Fin n)) : DSFOp S.card → DSFOp n
  | .insert e => .insert (compEdgeEmb S e)
  | .delete e => .delete (compEdgeEmb S e)

/-- Lift a local `DCSOp S.card` to a global `DCSOp n`. -/
private noncomputable def liftDCSOp {n : ℕ} (S : Finset (Fin n)) : DCSOp S.card → DCSOp n
  | .insertG e => .insertG (compEdgeEmb S e)
  | .insertF e => .insertF (compEdgeEmb S e)
  | .deleteG e => .deleteG (compEdgeEmb S e)
  | .deleteF e => .deleteF (compEdgeEmb S e)
  | .findCutEdge v => .findCutEdge (compEmb S v)

/-- Restricted execution of `dsfSpec S.card` backed by a global `exec_SF : Execution (dsfSpec n)`.
-/
private noncomputable def restrictDSFExec {n : ℕ} (S : Finset (Fin n)) {C τ : Type}
    (exec_SF : Execution (dsfSpec n) C τ) : Execution (dsfSpec S.card) C τ
  | c, .insert e, added, c', t => exec_SF c (.insert (compEdgeEmb S e)) added c' t
  | c, .delete e, none, c', t => exec_SF c (.delete (compEdgeEmb S e)) none c' t
  | c, .delete e, some e', c', t =>
      exec_SF c (.delete (compEdgeEmb S e)) (some (compEdgeEmb S e')) c' t

/-- Restricting a global `StateTransitionImpl (dsfSpec n)` to an edge-isolated component `S`
yields a valid `StateTransitionImpl (dsfSpec S.card)` backed by the exact same concrete states,
preserving both worst-case `Bound` and amortized `Amortized` with identical global potential `Φ`. -/
theorem restrictDSFImpl_exists {n : ℕ} (S : Finset (Fin n))
    (E_out F_out : Finset (Sym2 (Fin n)))
    (hout : ∀ e ∈ E_out, ∀ v ∈ e, v ∉ S)
    (hloop_out : ∀ e ∈ E_out, ¬e.IsDiag)
    (hspan_out : IsSpanningForest id E_out F_out)
    {C τ : Type} {exec_SF : Execution (dsfSpec n) C τ}
    (R_SF : StateTransitionImpl (dsfSpec n) exec_SF) :
    let emb := embedDSF S E_out F_out hout hloop_out hspan_out
    ∃ (exec_loc : Execution (dsfSpec S.card) C τ)
      (R_loc : StateTransitionImpl (dsfSpec S.card) exec_loc),
      (∀ s c, R_loc.rep s c ↔ R_SF.rep (emb s) c) ∧
      (∀ {w : τ → ℕ} {U : ℕ},
        Bound R_SF w (fun _ _ => U) → Bound R_loc w (fun _ _ => U)) ∧
      (∀ {w : τ → ℕ} {Φ : DSFState n → C → ℕ} {U : ℕ},
        Amortized R_SF w Φ (fun _ _ => U) →
        Amortized R_loc w (fun s c => Φ (emb s) c) (fun _ _ => U)) := by
  classical
  intro emb
  have hFout_out : ∀ e ∈ F_out, ∀ v ∈ e, v ∉ S := fun e he => hout e (hspan_out.subset he)
  have hnot_out : ∀ e : Sym2 (Fin S.card), compEdgeEmb S e ∉ E_out := fun e hm => by
    induction e using Sym2.ind with
    | _ i j => exact hout _ hm (compEmb S i) (Sym2.mem_mk_left _ _) (compEquiv S i).2
  have hnot_Fout : ∀ e : Sym2 (Fin S.card), compEdgeEmb S e ∉ F_out :=
    fun e hm => hnot_out e (hspan_out.subset hm)
  have hvalid_lift : ∀ {s : DSFState S.card} (o : DSFOp S.card),
      (dsfSpec S.card).valid s o →
      match o with
      | .insert e => (dsfSpec n).valid (emb s) (.insert (compEdgeEmb S e))
      | .delete e => (dsfSpec n).valid (emb s) (.delete (compEdgeEmb S e)) := by
    intro s o hv
    cases o with
    | insert e =>
      refine ⟨mt (compEdgeEmb_isDiag_iff e).mp hv.1, fun hm => ?_⟩
      rcases Finset.mem_union.mp hm with heo | hei
      · exact hnot_out e heo
      · obtain ⟨e₀, he₀, hEq⟩ := Finset.mem_map.mp hei
        exact hv.2 ((compEdgeEmb S).injective hEq ▸ he₀)
    | delete e =>
      exact Finset.mem_union_right E_out (Finset.mem_map_of_mem (compEdgeEmb S) hv)
  -- Helper: any global step on `emb s` maps back to a unique local step `s'`.
  have hstep_back : ∀ {s : DSFState S.card} {s_g' : DSFState n} (o : DSFOp S.card)
      (a_g : DSFOp.Result (liftDSFOp S o)),
      (dsfSpec S.card).valid s o →
      (dsfSpec n).step (emb s) (liftDSFOp S o) s_g' a_g →
      ∃ (a : DSFOp.Result o) (s' : DSFState S.card),
        s_g' = emb s' ∧
        (dsfSpec S.card).step s o s' a ∧
        (match o, a, a_g with
         | .insert _, b₁, b₂ => b₁ = b₂
         | .delete _, none, none => True
         | .delete _, some e₁, some e₂ => compEdgeEmb S e₁ = e₂
         | .delete _, none, some _ => False
         | .delete _, some _, none => False) := by
    intro s s_g' o a_g hv hst
    cases o with
    | insert e =>
      obtain ⟨hEg, hJ_yes, hJ_no⟩ := hst
      let p := edgeEndpoints e
      have hp_mk : s(p.1, p.2) = e := edgeEndpoints_mk e
      let pg := edgeEndpoints (compEdgeEmb S e)
      have hpg_mk : s(pg.1, pg.2) = s(compEmb S p.1, compEmb S p.2) := by
        rw [edgeEndpoints_mk]; change Sym2.map (compEmb S) e = _; rw [← hp_mk, Sym2.map_mk]
      have hjoins_iff : Joins id ((emb s).forest : Set _) pg.1 pg.2 ↔
          Joins id (s.forest : Set _) p.1 p.2 := by
        have h1 := (joins_split_iff hFout_out s.forest).1 p.1 p.2
        rcases Sym2.eq_iff.mp hpg_mk with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · rwa [h1', h2']
        · rw [h1', h2']; exact ⟨fun h => h1.mp h.symm, fun h => (h1.mpr h).symm⟩
      have hE_eq : s_g'.edges = E_out ∪ (Insert.insert e s.edges).map (compEdgeEmb S) := by
        rw [hEg, Finset.map_insert]; ext g; simp [emb, embedDSF]
      by_cases hj : Joins id (s.forest : Set _) p.1 p.2
      · obtain ⟨ha, hFg⟩ := hJ_yes (hjoins_iff.mpr hj)
        let s' : DSFState S.card :=
          ⟨Insert.insert e s.edges, s.forest,
            fun g hg => (Finset.mem_insert.mp hg).elim (· ▸ hv.1) (s.loopless g),
            ⟨s.spanning.subset.trans (Finset.subset_insert e s.edges), s.spanning.isAcyclic,
              fun g hg a b hab => (Finset.mem_insert.mp hg).elim
                (fun hge => by
                  rcases Sym2.eq_iff.mp (hp_mk.trans (hge.symm.trans hab)) with
                    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hj
                  · exact hj.symm)
                (fun hgs => s.spanning.joins g hgs a b hab)⟩⟩
        exact ⟨a_g, s', dsfState_ext hE_eq hFg,
          ⟨rfl, fun _ => ⟨ha, rfl⟩, fun hn => absurd hj hn⟩, rfl⟩
      · obtain ⟨ha, hFg⟩ := hJ_no (mt hjoins_iff.mp hj)
        have hF_eq : s_g'.forest = F_out ∪ (Insert.insert e s.forest).map (compEdgeEmb S) := by
          rw [hFg, Finset.map_insert]; ext g; simp [emb, embedDSF]
        let s' : DSFState S.card :=
          ⟨Insert.insert e s.edges, Insert.insert e s.forest,
            fun g hg => (Finset.mem_insert.mp hg).elim (· ▸ hv.1) (s.loopless g),
            ⟨Finset.insert_subset_insert e s.spanning.subset,
              isAcyclic_insert_of_not_joins s.spanning.isAcyclic hp_mk.symm hj,
              fun g hg a b hab => (Finset.mem_insert.mp hg).elim
                (fun hge => Joins.of_mem (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
                  (hge ▸ hab))
                (fun hgs => (s.spanning.joins g hgs a b hab).mono
                  (Finset.coe_subset.mpr (Finset.subset_insert e s.forest)))⟩⟩
        exact ⟨a_g, s', dsfState_ext hE_eq hF_eq,
          ⟨rfl, fun h => absurd h hj, fun _ => ⟨ha, rfl⟩⟩, rfl⟩
    | delete e =>
      obtain ⟨hEg, hnotF, hinF⟩ := hst
      have hE_eq : s_g'.edges = E_out ∪ (s.edges.erase e).map (compEdgeEmb S) := by
        rw [hEg]; ext g
        simp only [emb, embedDSF, Finset.mem_erase, Finset.mem_union, Finset.mem_map]
        constructor
        · rintro ⟨hne, go | ⟨g₀, hg₀, rfl⟩⟩
          · exact Or.inl go
          · exact Or.inr ⟨g₀, ⟨fun h => hne (congrArg (compEdgeEmb S) h), hg₀⟩, rfl⟩
        · rintro (go | ⟨g₀, ⟨hne, hg₀⟩, rfl⟩)
          · exact ⟨fun h => hnot_out e (h ▸ go), Or.inl go⟩
          · exact ⟨fun h => hne ((compEdgeEmb S).injective h), Or.inr ⟨g₀, hg₀, rfl⟩⟩
      have hmemF_iff : compEdgeEmb S e ∈ (emb s).forest ↔ e ∈ s.forest := by
        simp only [emb, embedDSF, Finset.mem_union, Finset.mem_map]
        exact ⟨fun h => h.elim (fun h1 => absurd h1 (hnot_Fout e))
          (fun ⟨e₀, he₀, hEq⟩ => (compEdgeEmb S).injective hEq ▸ he₀),
          fun he => Or.inr ⟨e, he, rfl⟩⟩
      have hFer_eq : (emb s).forest.erase (compEdgeEmb S e) =
          F_out ∪ (s.forest.erase e).map (compEdgeEmb S) := by
        ext g
        simp only [emb, embedDSF, Finset.mem_erase, Finset.mem_union, Finset.mem_map]
        constructor
        · rintro ⟨hne, go | ⟨g₀, hg₀, rfl⟩⟩
          · exact Or.inl go
          · exact Or.inr ⟨g₀, ⟨fun h => hne (congrArg (compEdgeEmb S) h), hg₀⟩, rfl⟩
        · rintro (go | ⟨g₀, ⟨hne, hg₀⟩, rfl⟩)
          · exact ⟨fun h => hnot_Fout e (h ▸ go), Or.inl go⟩
          · exact ⟨fun h => hne ((compEdgeEmb S).injective h), Or.inr ⟨g₀, hg₀, rfl⟩⟩
      by_cases heF : e ∈ s.forest
      · have hcase := hinF (hmemF_iff.mpr heF)
        cases a_g with
        | none =>
          have hFg : s_g'.forest = F_out ∪ (s.forest.erase e).map (compEdgeEmb S) :=
            hcase.trans hFer_eq
          have hspan' : IsSpanningForest id (s.edges.erase e) (s.forest.erase e) := by
            refine ⟨Finset.erase_subset_erase e s.spanning.subset,
              s.spanning.isAcyclic.mono (Finset.coe_subset.mpr (Finset.erase_subset e s.forest)),
              fun g hg a b hab => ?_⟩
            change g = s(a, b) at hab
            have hgj := s_g'.spanning.joins (compEdgeEmb S g)
              (hE_eq ▸ Finset.mem_union_right E_out (Finset.mem_map_of_mem (compEdgeEmb S) hg))
              (compEmb S a) (compEmb S b)
              (by change Sym2.map (compEmb S) g = _; rw [hab, Sym2.map_mk])
            rw [hFg] at hgj
            exact (joins_split_iff hFout_out (s.forest.erase e)).1 a b |>.mp hgj
          let s' : DSFState S.card :=
            ⟨s.edges.erase e, s.forest.erase e,
              fun g hg => s.loopless g (Finset.mem_of_mem_erase hg), hspan'⟩
          exact ⟨none, s', dsfState_ext hE_eq hFg,
            ⟨rfl, fun h => absurd heF h, fun _ => rfl⟩, trivial⟩
        | some e_g' =>
          obtain ⟨he_g'E, he_g'F, hFg⟩ := hcase
          rw [← hEg, hE_eq] at he_g'E
          rw [hFer_eq] at hFg
          -- `e_g'` cannot lie in `E_out`, else `F_out ∪ {e_g'}` creates a cycle in `s_g'.forest`.
          have he_g'_in : e_g' ∈ (s.edges.erase e).map (compEdgeEmb S) := by
            rcases Finset.mem_union.mp he_g'E with heo | hei
            · exfalso
              have he_g'_not_Fout : e_g' ∉ F_out := fun hm =>
                he_g'F (hFer_eq ▸ Finset.mem_union_left _ hm)
              let p := edgeEndpoints e_g'
              have hpmk : s(p.1, p.2) = e_g' := edgeEndpoints_mk e_g'
              have hjout : Joins id (F_out : Set _) p.1 p.2 :=
                hspan_out.joins e_g' heo p.1 p.2 hpmk.symm
              have hsub : (F_out : Set _) ⊆ (s_g'.forest : Set _) \ {e_g'} := fun g hg =>
                ⟨Finset.mem_coe.mpr (hFg ▸ Finset.mem_insert_of_mem
                  (Finset.mem_union_left _ (Finset.mem_coe.mp hg))),
                  fun hEq => he_g'_not_Fout (hEq ▸ Finset.mem_coe.mp hg)⟩
              exact (isAcyclic_iff.mp s_g'.spanning.isAcyclic) e_g'
                (hFg ▸ Finset.mem_insert_self _ _) p.1 p.2 hpmk.symm (hjout.mono hsub)
            · exact hei
          obtain ⟨e', he'E, rfl⟩ := Finset.mem_map.mp he_g'_in
          have he'F : e' ∉ s.forest.erase e := fun hm =>
            he_g'F (hFer_eq ▸ Finset.mem_union_right F_out
              (Finset.mem_map_of_mem (compEdgeEmb S) hm))
          have hFg' : s_g'.forest =
              F_out ∪ (Insert.insert e' (s.forest.erase e)).map (compEdgeEmb S) := by
            rw [hFg, Finset.map_insert]; ext g; simp
          have hspan' : IsSpanningForest id (s.edges.erase e)
              (Insert.insert e' (s.forest.erase e)) := by
            refine ⟨Finset.insert_subset he'E (Finset.erase_subset_erase e s.spanning.subset),
              ?_, fun g hg a b hab => ?_⟩
            · rw [isAcyclic_iff]
              intro g hg a b hab hj
              change g = s(a, b) at hab
              have hgj : Joins id ((s_g'.forest : Set _) \ {compEdgeEmb S g})
                  (compEmb S a) (compEmb S b) := by
                have hsub : ((Insert.insert e' (s.forest.erase e)).erase g).map (compEdgeEmb S) ⊆
                    s_g'.forest.erase (compEdgeEmb S g) := by
                  intro x hx
                  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
                  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx₀
                  exact Finset.mem_erase.mpr
                    ⟨fun h => hne ((compEdgeEmb S).injective h),
                      hFg' ▸ Finset.mem_union_right F_out
                        (Finset.mem_map_of_mem (compEdgeEmb S) hmem)⟩
                have hj1 :
                    Joins id (((Insert.insert e' (s.forest.erase e)).erase g : Finset _) : Set _)
                      a b := by rwa [Finset.coe_erase]
                have hj2 := (joins_split_iff hFout_out
                  ((Insert.insert e' (s.forest.erase e)).erase g)).1 a b |>.mpr hj1
                have hsub2 : ((F_out ∪ ((Insert.insert e' (s.forest.erase e)).erase g).map
                    (compEdgeEmb S) : Finset _) : Set _) ⊆
                    (s_g'.forest : Set _) \ {compEdgeEmb S g} := by
                  intro x hx
                  rw [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
                  rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxo | hxi
                  · exact ⟨hFg' ▸ Finset.mem_union_left _ hxo,
                      fun hEq => hnot_Fout g (hEq ▸ hxo)⟩
                  · have hmem := hsub hxi
                    exact ⟨Finset.mem_of_mem_erase hmem, Finset.ne_of_mem_erase hmem⟩
                exact hj2.mono hsub2
              exact (isAcyclic_iff.mp s_g'.spanning.isAcyclic) (compEdgeEmb S g)
                (hFg' ▸ Finset.mem_union_right F_out (Finset.mem_map_of_mem (compEdgeEmb S) hg))
                (compEmb S a) (compEmb S b)
                (by change Sym2.map (compEmb S) g = _; rw [hab, Sym2.map_mk]) hgj
            · change g = s(a, b) at hab
              have hgj := s_g'.spanning.joins (compEdgeEmb S g)
                (hE_eq ▸ Finset.mem_union_right E_out (Finset.mem_map_of_mem (compEdgeEmb S) hg))
                (compEmb S a) (compEmb S b)
                (by change Sym2.map (compEmb S) g = _; rw [hab, Sym2.map_mk])
              rw [hFg'] at hgj
              exact (joins_split_iff hFout_out (Insert.insert e' (s.forest.erase e))).1 a b |>.mp
                hgj
          let s' : DSFState S.card :=
            ⟨s.edges.erase e, Insert.insert e' (s.forest.erase e),
              fun g hg => s.loopless g (Finset.mem_of_mem_erase hg), hspan'⟩
          exact ⟨some e', s', dsfState_ext hE_eq hFg',
            ⟨rfl, fun h => absurd heF h, fun _ => ⟨he'E, he'F, rfl⟩⟩, rfl⟩
      · obtain ⟨ha, hFg⟩ := hnotF (mt hmemF_iff.mp heF)
        have hspan' : IsSpanningForest id (s.edges.erase e) s.forest :=
          ⟨fun g hg => Finset.mem_erase.mpr ⟨fun h => heF (h ▸ hg), s.spanning.subset hg⟩,
            s.spanning.isAcyclic,
            fun g hg a b hab => s.spanning.joins g (Finset.mem_of_mem_erase hg) a b hab⟩
        let s' : DSFState S.card :=
          ⟨s.edges.erase e, s.forest,
            fun g hg => s.loopless g (Finset.mem_of_mem_erase hg), hspan'⟩
        cases a_g with
        | none =>
          exact ⟨none, s', dsfState_ext hE_eq hFg,
            ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun h => absurd h heF⟩, trivial⟩
        | some _ => exact absurd ha (by simp)
  let exec_loc := restrictDSFExec S exec_SF
  let R_loc : StateTransitionImpl (dsfSpec S.card) exec_loc := {
    rep := fun s c => R_SF.rep (emb s) c
    total := fun {s c} o hr hv => by
      cases o with
      | insert e =>
        obtain ⟨added, c', t, he⟩ := R_SF.total (.insert (compEdgeEmb S e)) hr (hvalid_lift _ hv)
        exact ⟨added, c', t, he⟩
      | delete e =>
        obtain ⟨rep?, c', t, he⟩ := R_SF.total (.delete (compEdgeEmb S e)) hr (hvalid_lift _ hv)
        obtain ⟨s_g', hst, _⟩ := R_SF.correct hr (hvalid_lift _ hv) he
        obtain ⟨a, _, _, _, ha_eq⟩ := hstep_back (.delete e) rep? hv hst
        cases a with
        | none =>
          cases rep? with
          | none => exact ⟨none, c', t, he⟩
          | some _ => exact False.elim ha_eq
        | some e' =>
          cases rep? with
          | none => exact False.elim ha_eq
          | some e_g' =>
            change compEdgeEmb S e' = e_g' at ha_eq
            rw [← ha_eq] at he
            exact ⟨some e', c', t, he⟩
    correct := fun {s c o a c' t} hr hv he => by
      cases o with
      | insert e =>
        obtain ⟨s_g', hst, hr'⟩ := R_SF.correct hr (hvalid_lift _ hv) he
        obtain ⟨a', s', rfl, hst', ha_eq⟩ := hstep_back (.insert e) a hv hst
        exact ⟨s', ha_eq ▸ hst', hr'⟩
      | delete e =>
        cases a with
        | none =>
          obtain ⟨s_g', hst, hr'⟩ := R_SF.correct hr (hvalid_lift _ hv) he
          obtain ⟨a', s', rfl, hst', ha_eq⟩ := hstep_back (.delete e) none hv hst
          cases a' with
          | none => exact ⟨s', hst', hr'⟩
          | some _ => exact False.elim ha_eq
        | some e' =>
          obtain ⟨s_g', hst, hr'⟩ := R_SF.correct hr (hvalid_lift _ hv) he
          obtain ⟨a', s', rfl, hst', ha_eq⟩ :=
            hstep_back (.delete e) (some (compEdgeEmb S e')) hv hst
          cases a' with
          | none => exact False.elim ha_eq
          | some e'' =>
            have heq : e'' = e' := (compEdgeEmb S).injective ha_eq
            exact ⟨s', heq ▸ hst', hr'⟩
  }
  refine ⟨exec_loc, R_loc, fun _ _ => Iff.rfl, ?_, ?_⟩
  · intro w U B s c o a c' t hr hv he
    cases o with
    | insert e => exact B hr (hvalid_lift _ hv) he
    | delete e =>
      cases a with
      | none => exact B hr (hvalid_lift _ hv) he
      | some e' => exact B hr (hvalid_lift _ hv) he
  · intro w Φ U A
    refine ⟨fun {s c o a c' t} hr hv he => ?_⟩
    cases o with
    | insert e =>
      obtain ⟨s_g', hst, hr', hpot⟩ := A.step hr (hvalid_lift _ hv) he
      obtain ⟨a', s', rfl, hst', ha_eq⟩ := hstep_back (.insert e) a hv hst
      exact ⟨s', ha_eq ▸ hst', hr', hpot⟩
    | delete e =>
      cases a with
      | none =>
        obtain ⟨s_g', hst, hr', hpot⟩ := A.step hr (hvalid_lift _ hv) he
        obtain ⟨a', s', rfl, hst', ha_eq⟩ := hstep_back (.delete e) none hv hst
        cases a' with
        | none => exact ⟨s', hst', hr', hpot⟩
        | some _ => exact False.elim ha_eq
      | some e' =>
        obtain ⟨s_g', hst, hr', hpot⟩ := A.step hr (hvalid_lift _ hv) he
        obtain ⟨a', s', rfl, hst', ha_eq⟩ :=
          hstep_back (.delete e) (some (compEdgeEmb S e')) hv hst
        cases a' with
        | none => exact False.elim ha_eq
        | some e'' =>
          have heq : e'' = e' := (compEdgeEmb S).injective ha_eq
          exact ⟨s', heq ▸ hst', hr', hpot⟩

/-- Embed a local `DCSState S.card` into a global `DCSState n` by adjoining frozen outside edges
`E_out` (with zero outside forest edges). -/
noncomputable def embedDCS {n : ℕ} (S : Finset (Fin n))
    (E_out : Finset (Sym2 (Fin n)))
    (hloop_out : ∀ e ∈ E_out, ¬e.IsDiag)
    (s : DCSState S.card) : DCSState n where
  edges := E_out ∪ s.edges.map (compEdgeEmb S)
  forest := s.forest.map (compEdgeEmb S)
  loopless := by
    intro e he
    rcases Finset.mem_union.mp he with heo | hei
    · exact hloop_out e heo
    · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp hei
      exact mt (compEdgeEmb_isDiag_iff e₀).mp (s.loopless e₀ he₀)
  forest_subset :=
    (Finset.map_subset_map.mpr s.forest_subset).trans Finset.subset_union_right
  acyclic := by
    have h0 := isAcyclic_split (S := S) (E_out := ∅) (by simp)
      (isAcyclic_iff.mpr (by simp)) s.acyclic
    simpa using h0

/-- Edges of `embedDCS`. -/
theorem embedDCS_edges {n : ℕ} (S : Finset (Fin n)) (E_out : Finset (Sym2 (Fin n)))
    (hloop_out : ∀ e ∈ E_out, ¬e.IsDiag) (s : DCSState S.card) :
    (embedDCS S E_out hloop_out s).edges = E_out ∪ s.edges.map (compEdgeEmb S) := by
  unfold embedDCS; rfl

/-- Forest of `embedDCS`. -/
theorem embedDCS_forest {n : ℕ} (S : Finset (Fin n)) (E_out : Finset (Sym2 (Fin n)))
    (hloop_out : ∀ e ∈ E_out, ¬e.IsDiag) (s : DCSState S.card) :
    (embedDCS S E_out hloop_out s).forest = s.forest.map (compEdgeEmb S) := by
  unfold embedDCS; rfl

/-- Restricted execution of `dcsSpec S.card` backed by a global `exec_CS : Execution (dcsSpec n)`.
-/
private noncomputable def restrictDCSExec {n : ℕ} (S : Finset (Fin n)) {C τ : Type}
    (exec_CS : Execution (dcsSpec n) C τ) : Execution (dcsSpec S.card) C τ
  | c, .insertG e, a, c', t => exec_CS c (.insertG (compEdgeEmb S e)) a c' t
  | c, .insertF e, a, c', t => exec_CS c (.insertF (compEdgeEmb S e)) a c' t
  | c, .deleteG e, a, c', t => exec_CS c (.deleteG (compEdgeEmb S e)) a c' t
  | c, .deleteF e, a, c', t => exec_CS c (.deleteF (compEdgeEmb S e)) a c' t
  | c, .findCutEdge v, none, c', t => exec_CS c (.findCutEdge (compEmb S v)) none c' t
  | c, .findCutEdge v, some e', c', t =>
      exec_CS c (.findCutEdge (compEmb S v)) (some (compEdgeEmb S e')) c' t

/-- Restricting a global `StateTransitionImpl (dcsSpec n)` to an edge-isolated component `S`
yields a valid `StateTransitionImpl (dcsSpec S.card)` backed by the exact same concrete states,
preserving both worst-case `Bound` and amortized `Amortized` with identical global potential `Φ`. -/
theorem restrictDCSImpl_exists {n : ℕ} (S : Finset (Fin n))
    (E_out : Finset (Sym2 (Fin n)))
    (hout : ∀ e ∈ E_out, ∀ v ∈ e, v ∉ S)
    (hloop_out : ∀ e ∈ E_out, ¬e.IsDiag)
    {C τ : Type} {exec_CS : Execution (dcsSpec n) C τ}
    (R_CS : StateTransitionImpl (dcsSpec n) exec_CS) :
    let emb := embedDCS S E_out hloop_out
    ∃ (exec_loc : Execution (dcsSpec S.card) C τ)
      (R_loc : StateTransitionImpl (dcsSpec S.card) exec_loc),
      (∀ s c, R_loc.rep s c ↔ R_CS.rep (emb s) c) ∧
      (∀ {w : τ → ℕ} {U : ℕ},
        Bound R_CS w (fun _ _ => U) → Bound R_loc w (fun _ _ => U)) ∧
      (∀ {w : τ → ℕ} {Φ : DCSState n → C → ℕ} {U : ℕ},
        Amortized R_CS w Φ (fun _ _ => U) →
        Amortized R_loc w (fun s c => Φ (emb s) c) (fun _ _ => U)) := by
  classical
  intro emb
  have hnot_out : ∀ e : Sym2 (Fin S.card), compEdgeEmb S e ∉ E_out := fun e hm => by
    induction e using Sym2.ind with
    | _ i j => exact hout _ hm (compEmb S i) (Sym2.mem_mk_left _ _) (compEquiv S i).2
  have hvalid_lift : ∀ {s : DCSState S.card} (o : DCSOp S.card),
      (dcsSpec S.card).valid s o →
      match o with
      | .insertG e => (dcsSpec n).valid (emb s) (.insertG (compEdgeEmb S e))
      | .insertF e => (dcsSpec n).valid (emb s) (.insertF (compEdgeEmb S e))
      | .deleteG e => (dcsSpec n).valid (emb s) (.deleteG (compEdgeEmb S e))
      | .deleteF e => (dcsSpec n).valid (emb s) (.deleteF (compEdgeEmb S e))
      | .findCutEdge v => (dcsSpec n).valid (emb s) (.findCutEdge (compEmb S v)) := by
    intro s o hv
    cases o with
    | insertG e =>
      refine ⟨mt (compEdgeEmb_isDiag_iff e).mp hv.1, fun hm => ?_⟩
      rcases Finset.mem_union.mp hm with heo | hei
      · exact hnot_out e heo
      · obtain ⟨e₀, he₀, hEq⟩ := Finset.mem_map.mp hei
        exact hv.2 ((compEdgeEmb S).injective hEq ▸ he₀)
    | insertF e =>
      exact Finset.mem_union_right E_out (Finset.mem_map_of_mem (compEdgeEmb S) hv)
    | deleteG e =>
      exact Finset.mem_union_right E_out (Finset.mem_map_of_mem (compEdgeEmb S) hv)
    | deleteF _ => trivial
    | findCutEdge _ => trivial
  have hjoins_F : ∀ (F_loc : Finset (Sym2 (Fin S.card))) (i j : Fin S.card),
      Joins id (↑(F_loc.map (compEdgeEmb S)) : Set (Sym2 (Fin n))) (compEmb S i) (compEmb S j) ↔
        Joins id (F_loc : Set _) i j := by
    intro F_loc i j
    have h0 := (joins_split_iff (S := S) (E_out := ∅) (by simp) F_loc).1 i j
    simpa using h0
  have hpres_F : ∀ (F_loc : Finset (Sym2 (Fin S.card))) (u v : Fin n),
      Joins id (↑(F_loc.map (compEdgeEmb S)) : Set (Sym2 (Fin n))) u v → (u ∈ S ↔ v ∈ S) := by
    intro F_loc u v hj
    have h0 := (joins_split_iff (S := S) (E_out := ∅) (by simp) F_loc).2.2 u v
    exact h0 (by simpa using hj)
  have hstep_back : ∀ {s : DCSState S.card} {s_g' : DCSState n} (o : DCSOp S.card)
      (a_g : DCSOp.Result (liftDCSOp S o)),
      (dcsSpec S.card).valid s o →
      (dcsSpec n).step (emb s) (liftDCSOp S o) s_g' a_g →
      ∃ (a : DCSOp.Result o) (s' : DCSState S.card),
        s_g' = emb s' ∧
        (dcsSpec S.card).step s o s' a ∧
        (match o, a, a_g with
         | .insertG _, _, _ => True
         | .insertF _, b₁, b₂ => b₁ = b₂
         | .deleteG _, _, _ => True
         | .deleteF _, b₁, b₂ => b₁ = b₂
         | .findCutEdge _, none, none => True
         | .findCutEdge _, some e₁, some e₂ => compEdgeEmb S e₁ = e₂
         | .findCutEdge _, none, some _ => False
         | .findCutEdge _, some _, none => False) := by
    intro s s_g' o a_g hv hst
    cases o with
    | insertG e =>
      obtain ⟨hEg, hFg⟩ := hst
      have hE_eq : s_g'.edges = E_out ∪ (Insert.insert e s.edges).map (compEdgeEmb S) := by
        rw [hEg, Finset.map_insert]; ext g; simp [emb, embedDCS]
      let s' : DCSState S.card :=
        ⟨Insert.insert e s.edges, s.forest,
          fun g hg => (Finset.mem_insert.mp hg).elim (· ▸ hv.1) (s.loopless g),
          s.forest_subset.trans (Finset.subset_insert e s.edges), s.acyclic⟩
      exact ⟨(), s', dcsState_ext hE_eq hFg, ⟨rfl, rfl⟩, trivial⟩
    | insertF e =>
      obtain ⟨hEg, hYes, hNo⟩ := hst
      let p := edgeEndpoints e
      have hp_mk : s(p.1, p.2) = e := edgeEndpoints_mk e
      let pg := edgeEndpoints (compEdgeEmb S e)
      have hpg_mk : s(pg.1, pg.2) = s(compEmb S p.1, compEmb S p.2) := by
        rw [edgeEndpoints_mk]; change Sym2.map (compEmb S) e = _; rw [← hp_mk, Sym2.map_mk]
      have hj_iff : Joins id ((emb s).forest : Set _) pg.1 pg.2 ↔
          Joins id (s.forest : Set _) p.1 p.2 := by
        have h1 := hjoins_F s.forest p.1 p.2
        rcases Sym2.eq_iff.mp hpg_mk with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · rwa [h1', h2']
        · rw [h1', h2']; exact ⟨fun h => h1.mp h.symm, fun h => (h1.mpr h).symm⟩
      have hmemE : compEdgeEmb S e ∈ (emb s).edges :=
        Finset.mem_union_right E_out (Finset.mem_map_of_mem (compEdgeEmb S) hv)
      by_cases hj : Joins id (s.forest : Set _) p.1 p.2
      · obtain ⟨ha, hFg⟩ := hNo (fun h => h.2 (hj_iff.mpr hj))
        exact ⟨a_g, s, dcsState_ext hEg hFg,
          ⟨rfl, fun h => absurd hj h.2, fun _ => ⟨ha, rfl⟩⟩, rfl⟩
      · obtain ⟨ha, hFg⟩ := hYes ⟨hmemE, mt hj_iff.mp hj⟩
        have hF_eq : s_g'.forest = (Insert.insert e s.forest).map (compEdgeEmb S) := by
          rw [hFg, Finset.map_insert]; rfl
        let s' : DCSState S.card :=
          ⟨s.edges, Insert.insert e s.forest, s.loopless,
            Finset.insert_subset hv s.forest_subset,
            isAcyclic_insert_of_not_joins s.acyclic hp_mk.symm hj⟩
        exact ⟨a_g, s', dcsState_ext hEg hF_eq,
          ⟨rfl, fun _ => ⟨ha, rfl⟩, fun hn => absurd ⟨hv, hj⟩ hn⟩, rfl⟩
    | deleteG e =>
      obtain ⟨hEg, hFg⟩ := hst
      have hE_eq : s_g'.edges = E_out ∪ (s.edges.erase e).map (compEdgeEmb S) := by
        rw [hEg]; ext g
        simp only [emb, embedDCS, Finset.mem_erase, Finset.mem_union, Finset.mem_map]
        constructor
        · rintro ⟨hne, go | ⟨g₀, hg₀, rfl⟩⟩
          · exact Or.inl go
          · exact Or.inr ⟨g₀, ⟨fun h => hne (congrArg (compEdgeEmb S) h), hg₀⟩, rfl⟩
        · rintro (go | ⟨g₀, ⟨hne, hg₀⟩, rfl⟩)
          · exact ⟨fun h => hnot_out e (h ▸ go), Or.inl go⟩
          · exact ⟨fun h => hne ((compEdgeEmb S).injective h), Or.inr ⟨g₀, hg₀, rfl⟩⟩
      have hF_eq : s_g'.forest = (s.forest.erase e).map (compEdgeEmb S) := by
        rw [hFg]; ext g
        simp only [emb, embedDCS, Finset.mem_erase, Finset.mem_map]
        constructor
        · rintro ⟨hne, g₀, hg₀, rfl⟩
          exact ⟨g₀, ⟨fun h => hne (congrArg (compEdgeEmb S) h), hg₀⟩, rfl⟩
        · rintro ⟨g₀, ⟨hne, hg₀⟩, rfl⟩
          exact ⟨fun h => hne ((compEdgeEmb S).injective h), g₀, hg₀, rfl⟩
      let s' : DCSState S.card :=
        ⟨s.edges.erase e, s.forest.erase e,
          fun g hg => s.loopless g (Finset.mem_of_mem_erase hg),
          Finset.erase_subset_erase e s.forest_subset,
          s.acyclic.mono (Finset.coe_subset.mpr (Finset.erase_subset e s.forest))⟩
      exact ⟨(), s', dcsState_ext hE_eq hF_eq, ⟨rfl, rfl⟩, trivial⟩
    | deleteF e =>
      obtain ⟨hEg, hIn, hOut⟩ := hst
      have hmemF_iff : compEdgeEmb S e ∈ (emb s).forest ↔ e ∈ s.forest := by
        simp only [emb, embedDCS, Finset.mem_map]
        exact ⟨fun ⟨e₀, he₀, hEq⟩ => (compEdgeEmb S).injective hEq ▸ he₀, fun h => ⟨e, h, rfl⟩⟩
      by_cases heF : e ∈ s.forest
      · obtain ⟨ha, hFg⟩ := hIn (hmemF_iff.mpr heF)
        have hF_eq : s_g'.forest = (s.forest.erase e).map (compEdgeEmb S) := by
          rw [hFg]; ext g
          simp only [emb, embedDCS, Finset.mem_erase, Finset.mem_map]
          constructor
          · rintro ⟨hne, g₀, hg₀, rfl⟩
            exact ⟨g₀, ⟨fun h => hne (congrArg (compEdgeEmb S) h), hg₀⟩, rfl⟩
          · rintro ⟨g₀, ⟨hne, hg₀⟩, rfl⟩
            exact ⟨fun h => hne ((compEdgeEmb S).injective h), g₀, hg₀, rfl⟩
        let s' : DCSState S.card :=
          ⟨s.edges, s.forest.erase e, s.loopless,
            (Finset.erase_subset e s.forest).trans s.forest_subset,
            s.acyclic.mono (Finset.coe_subset.mpr (Finset.erase_subset e s.forest))⟩
        exact ⟨a_g, s', dcsState_ext hEg hF_eq,
          ⟨rfl, fun _ => ⟨ha, rfl⟩, fun h => absurd heF h⟩, rfl⟩
      · obtain ⟨ha, hFg⟩ := hOut (mt hmemF_iff.mp heF)
        exact ⟨a_g, s, dcsState_ext hEg hFg,
          ⟨rfl, fun h => absurd h heF, fun _ => ⟨ha, rfl⟩⟩, rfl⟩
    | findCutEdge v =>
      obtain ⟨hEq_s, hspec⟩ := hst
      cases a_g with
      | none =>
        refine ⟨none, s, hEq_s, ⟨rfl, fun e he a b hab => ?_⟩, trivial⟩
        change e = s(a, b) at hab
        have h := hspec (compEdgeEmb S e)
          (Finset.mem_union_right E_out (Finset.mem_map_of_mem (compEdgeEmb S) he))
          (compEmb S a) (compEmb S b)
          (by change Sym2.map (compEmb S) e = _; rw [hab, Sym2.map_mk])
        dsimp only [emb, embedDCS] at h
        rwa [hjoins_F s.forest v a, hjoins_F s.forest v b] at h
      | some e_g' =>
        obtain ⟨he_g'E, a_g, b_g, hab_g, hva, hvb⟩ := hspec
        have haS : a_g ∈ S := (hpres_F s.forest (compEmb S v) a_g hva).mp (compEquiv S v).2
        have he_in : e_g' ∈ s.edges.map (compEdgeEmb S) := by
          rcases Finset.mem_union.mp he_g'E with heo | hei
          · exact absurd haS (hout e_g' heo a_g (hab_g ▸ Sym2.mem_mk_left a_g b_g))
          · exact hei
        obtain ⟨e', he'E, rfl⟩ := Finset.mem_map.mp he_in
        induction e' using Sym2.ind with
        | _ i j =>
          have hab' : s(compEmb S i, compEmb S j) = s(a_g, b_g) := hab_g
          rcases Sym2.eq_iff.mp hab' with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · subst ha; subst hb
            refine ⟨some s(i, j), s, hEq_s, ⟨rfl, he'E, i, j, rfl,
              (hjoins_F s.forest v i).mp hva, mt (hjoins_F s.forest v j).mpr hvb⟩, rfl⟩
          · subst ha; subst hb
            refine ⟨some s(i, j), s, hEq_s, ⟨rfl, he'E, j, i, Sym2.eq_swap,
              (hjoins_F s.forest v j).mp hva, mt (hjoins_F s.forest v i).mpr hvb⟩, rfl⟩
  let exec_loc := restrictDCSExec S exec_CS
  let R_loc : StateTransitionImpl (dcsSpec S.card) exec_loc := {
    rep := fun s c => R_CS.rep (emb s) c
    total := fun {s c} o hr hv => by
      cases o with
      | insertG e =>
        obtain ⟨a, c', t, he⟩ := R_CS.total (.insertG (compEdgeEmb S e)) hr (hvalid_lift _ hv)
        exact ⟨a, c', t, he⟩
      | insertF e =>
        obtain ⟨a, c', t, he⟩ := R_CS.total (.insertF (compEdgeEmb S e)) hr (hvalid_lift _ hv)
        exact ⟨a, c', t, he⟩
      | deleteG e =>
        obtain ⟨a, c', t, he⟩ := R_CS.total (.deleteG (compEdgeEmb S e)) hr (hvalid_lift _ hv)
        exact ⟨a, c', t, he⟩
      | deleteF e =>
        obtain ⟨a, c', t, he⟩ := R_CS.total (.deleteF (compEdgeEmb S e)) hr (hvalid_lift _ hv)
        exact ⟨a, c', t, he⟩
      | findCutEdge v =>
        obtain ⟨e'?, c', t, he⟩ := R_CS.total (.findCutEdge (compEmb S v)) hr (hvalid_lift _ hv)
        obtain ⟨s_g', hst, _⟩ := R_CS.correct hr (hvalid_lift _ hv) he
        obtain ⟨a, _, _, _, ha_eq⟩ := hstep_back (.findCutEdge v) e'? hv hst
        cases a with
        | none =>
          cases e'? with
          | none => exact ⟨none, c', t, he⟩
          | some _ => exact False.elim ha_eq
        | some e' =>
          cases e'? with
          | none => exact False.elim ha_eq
          | some e_g' =>
            change compEdgeEmb S e' = e_g' at ha_eq
            rw [← ha_eq] at he
            exact ⟨some e', c', t, he⟩
    correct := fun {s c o a c' t} hr hv he => by
      cases o with
      | insertG e =>
        obtain ⟨s_g', hst, hr'⟩ := R_CS.correct hr (hvalid_lift _ hv) he
        obtain ⟨_, s', rfl, hst', _⟩ := hstep_back (.insertG e) a hv hst
        exact ⟨s', hst', hr'⟩
      | insertF e =>
        obtain ⟨s_g', hst, hr'⟩ := R_CS.correct hr (hvalid_lift _ hv) he
        obtain ⟨a', s', rfl, hst', ha_eq⟩ := hstep_back (.insertF e) a hv hst
        exact ⟨s', ha_eq ▸ hst', hr'⟩
      | deleteG e =>
        obtain ⟨s_g', hst, hr'⟩ := R_CS.correct hr (hvalid_lift _ hv) he
        obtain ⟨_, s', rfl, hst', _⟩ := hstep_back (.deleteG e) a hv hst
        exact ⟨s', hst', hr'⟩
      | deleteF e =>
        obtain ⟨s_g', hst, hr'⟩ := R_CS.correct hr (hvalid_lift _ hv) he
        obtain ⟨a', s', rfl, hst', ha_eq⟩ := hstep_back (.deleteF e) a hv hst
        exact ⟨s', ha_eq ▸ hst', hr'⟩
      | findCutEdge v =>
        cases a with
        | none =>
          obtain ⟨s_g', hst, hr'⟩ := R_CS.correct hr (hvalid_lift _ hv) he
          obtain ⟨a', s', rfl, hst', ha_eq⟩ := hstep_back (.findCutEdge v) none hv hst
          cases a' with
          | none => exact ⟨s', hst', hr'⟩
          | some _ => exact False.elim ha_eq
        | some e' =>
          obtain ⟨s_g', hst, hr'⟩ := R_CS.correct hr (hvalid_lift _ hv) he
          obtain ⟨a', s', rfl, hst', ha_eq⟩ :=
            hstep_back (.findCutEdge v) (some (compEdgeEmb S e')) hv hst
          cases a' with
          | none => exact False.elim ha_eq
          | some e'' =>
            have heq : e'' = e' := (compEdgeEmb S).injective ha_eq
            exact ⟨s', heq ▸ hst', hr'⟩
  }
  refine ⟨exec_loc, R_loc, fun _ _ => Iff.rfl, ?_, ?_⟩
  · intro w U B s c o a c' t hr hv he
    cases o with
    | insertG e => exact B hr (hvalid_lift _ hv) he
    | insertF e => exact B hr (hvalid_lift _ hv) he
    | deleteG e => exact B hr (hvalid_lift _ hv) he
    | deleteF e => exact B hr (hvalid_lift _ hv) he
    | findCutEdge v =>
      cases a with
      | none => exact B hr (hvalid_lift _ hv) he
      | some e' => exact B hr (hvalid_lift _ hv) he
  · intro w Φ U A
    refine ⟨fun {s c o a c' t} hr hv he => ?_⟩
    cases o with
    | insertG e =>
      obtain ⟨s_g', hst, hr', hpot⟩ := A.step hr (hvalid_lift _ hv) he
      obtain ⟨_, s', rfl, hst', _⟩ := hstep_back (.insertG e) a hv hst
      exact ⟨s', hst', hr', hpot⟩
    | insertF e =>
      obtain ⟨s_g', hst, hr', hpot⟩ := A.step hr (hvalid_lift _ hv) he
      obtain ⟨a', s', rfl, hst', ha_eq⟩ := hstep_back (.insertF e) a hv hst
      exact ⟨s', ha_eq ▸ hst', hr', hpot⟩
    | deleteG e =>
      obtain ⟨s_g', hst, hr', hpot⟩ := A.step hr (hvalid_lift _ hv) he
      obtain ⟨_, s', rfl, hst', _⟩ := hstep_back (.deleteG e) a hv hst
      exact ⟨s', hst', hr', hpot⟩
    | deleteF e =>
      obtain ⟨s_g', hst, hr', hpot⟩ := A.step hr (hvalid_lift _ hv) he
      obtain ⟨a', s', rfl, hst', ha_eq⟩ := hstep_back (.deleteF e) a hv hst
      exact ⟨s', ha_eq ▸ hst', hr', hpot⟩
    | findCutEdge v =>
      cases a with
      | none =>
        obtain ⟨s_g', hst, hr', hpot⟩ := A.step hr (hvalid_lift _ hv) he
        obtain ⟨a', s', rfl, hst', ha_eq⟩ := hstep_back (.findCutEdge v) none hv hst
        cases a' with
        | none => exact ⟨s', hst', hr', hpot⟩
        | some _ => exact False.elim ha_eq
      | some e' =>
        obtain ⟨s_g', hst, hr', hpot⟩ := A.step hr (hvalid_lift _ hv) he
        obtain ⟨a', s', rfl, hst', ha_eq⟩ :=
          hstep_back (.findCutEdge v) (some (compEdgeEmb S e')) hv hst
        cases a' with
        | none => exact False.elim ha_eq
        | some e'' =>
          have heq : e'' = e' := (compEdgeEmb S).injective ha_eq
          exact ⟨s', heq ▸ hst', hr', hpot⟩

end ComponentRestriction

end Papers.arxiv_2509_05157
