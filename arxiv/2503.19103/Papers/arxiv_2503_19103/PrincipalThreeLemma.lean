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

public import Papers.arxiv_2503_19103.PrincipalThree

import CslibFrontier.Computability.Circuit.Program
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Dependency-Degree Annotations for Maximal Three-Principal Pairs (`arXiv:2503.19103`, §3.3)

This module proves the sharp repair of Lemma 5 (`lm:3-principal-lemma`, `main.tex:709-714`) and the
existence of minimal `(3, 3)`-annotated wires (`main.tex:708`) from Section 3.3
(`sec:principal-subcircuits`) of Averkov et al.,
*Simplifier: A New Tool for Boolean Circuit Simplification* (`arXiv:2503.19103`,
`main.tex`).

## Main results

* `exists_minimal_depDegree_three_gate` (`main.tex:708`): every `(3, 3)`-annotated wire has an
  ascending path to a `(3, 3)`-annotated wire whose immediate predecessors all have annotation
  different from `(3, 3)`.
* `parent_depDegrees_of_maximal_le_three` (sharp repair of Lemma 5, `lm:3-principal-lemma`,
  `main.tex:709-714`): for any two distinct maximal generators `X, Y ∈ S_{\le 3}(v)` in a
  positive-arity fan-in-`≤ 2` program, every minimal `(3, 3)`-annotated wire `w ∈ g(X) ∩ g(Y)` has
  exact two distinct predecessors whose annotation set lies in
  `{{(2, 1), (1, 2)}, {(2, 1), (1, 3)}, {(1, 2), (3, 1)}}`.
-/

public section

namespace Papers.arxiv_2503_19103

open Cslib.Circuits

section LemmaFive

variable {σ : Signature} {n g : ℕ}

/-- Every ascending path starting in `g(M)` stays inside `g(M)` as long as its vertices before the
endpoint avoid `M`. -/
private theorem mem_generatedSet_of_ascendingPath_avoiding {p : Program σ n g}
    (hp : HasPositiveArity p) {M : Finset (Wire n g)} {u w : Wire n g}
    (π : AscendingPath p u w) (hu : u ∈ generatedSet p M)
    (havoid : ∀ y ∈ π, y ≠ w → y ∉ M) : ∀ y ∈ π, y ∈ generatedSet p M := by
  induction π with
  | nil v =>
    intro y hy
    rwa [AscendingPath.mem_nil_iff.mp hy]
  | @cons v z w hadj rest ih =>
    intro y hy
    rcases (AscendingPath.mem_cons_iff hadj rest).mp hy with rfl | hyrest
    · exact hu
    · have hv_ne_w : v ≠ w := by
        intro heq
        subst heq
        exact AscendingPath.ne_of_mem_of_transGen (.cons hadj rest)
          ((AscendingPath.mem_cons_iff hadj rest).mpr (Or.inr rest.start_mem))
          (Relation.TransGen.single hadj)
      have hv_notM : v ∉ M := havoid v (AscendingPath.start_mem _) hv_ne_w
      have hzM : z ∈ generatedSet p M := by
        cases v with
        | input i => exact absurd hadj (p.not_dag_adj_input z i)
        | gate j =>
          exact (((mem_generatedSet_gate_of_pos hp M j).mp hu).resolve_left hv_notM) z hadj
      exact ih hzM
        (fun t ht hne => havoid t ((AscendingPath.mem_cons_iff hadj rest).mpr (Or.inr ht)) hne)
        y hyrest

/-- Existence of a minimal `(3, 3)`-annotated wire on an ascending path from `v`
(`main.tex:708`). -/
theorem exists_minimal_depDegree_three_gate {p : Program σ n g}
    {v : Wire n g} {X Y : Finset (Wire n g)}
    (hvX : depDegree p v X = 3) (hvY : depDegree p v Y = 3) :
    ∃ (w : Wire n g), Nonempty (AscendingPath p v w) ∧
      depDegree p w X = 3 ∧ depDegree p w Y = 3 ∧
      ∀ u : Wire n g, p.dag.Adj u w → (depDegree p u X, depDegree p u Y) ≠ (3, 3) := by
  induction v using p.wellFounded_dag.induction with
  | h v ih =>
    by_cases hex : ∃ u, p.dag.Adj u v ∧ (depDegree p u X, depDegree p u Y) = (3, 3)
    · obtain ⟨u, hadj, heq⟩ := hex
      obtain ⟨huX, huY⟩ := Prod.mk.inj heq
      obtain ⟨w, ⟨π⟩, hwX, hwY, hmin⟩ := ih u hadj huX huY
      exact ⟨w, ⟨.cons hadj π⟩, hwX, hwY, hmin⟩
    · push Not at hex
      exact ⟨v, ⟨.nil v⟩, hvX, hvY, hex⟩

/-- **Sharp Repair of Lemma 5 (`lm:3-principal-lemma`, `main.tex:709-714`)**: Let `X, Y` be two
distinct maximal generators in `S_{\le 3}(v)` of a positive-arity fan-in-`≤ 2` program, and let
`w ∈ g(X) ∩ g(Y)` be any wire with `(dd(w, X), dd(w, Y)) = (3, 3)` such that every immediate
predecessor of `w` has annotation `≠ (3, 3)`. Then `w` has exactly two distinct predecessors
`u₁, u₂`, and their annotation set `{a₁, a₂}` lies in
`{{(2, 1), (1, 2)}, {(2, 1), (1, 3)}, {(1, 2), (3, 1)}}`. -/
theorem parent_depDegrees_of_maximal_le_three {p : Program σ n g}
    (hp : HasPositiveArity p) (hfi : p.FanInAtMost 2)
    {v : Wire n g} {X Y : Finset (Wire n g)}
    (hX : X ∈ maximalByGeneratedSet p (generatorsOfSizeLe p 3 v))
    (hY : Y ∈ maximalByGeneratedSet p (generatorsOfSizeLe p 3 v))
    (hne : X ≠ Y)
    {w : Wire n g} (hw : w ∈ generatedSet p X ∩ generatedSet p Y)
    (hwX : depDegree p w X = 3) (hwY : depDegree p w Y = 3)
    (hparents : ∀ u : Wire n g, p.dag.Adj u w →
      (depDegree p u X, depDegree p u Y) ≠ (3, 3)) :
    ∃ u₁ u₂ : Wire n g, u₁ ≠ u₂ ∧
      (∀ u : Wire n g, p.dag.Adj u w ↔ u = u₁ ∨ u = u₂) ∧
      ({(depDegree p u₁ X, depDegree p u₁ Y), (depDegree p u₂ X, depDegree p u₂ Y)} :
        Finset (ℕ × ℕ)) ∈
        ({{(2, 1), (1, 2)}, {(2, 1), (1, 3)}, {(1, 2), (3, 1)}} :
          Finset (Finset (ℕ × ℕ))) := by
  obtain ⟨hX3, hY3, d, m₁, m₂, _, _, hm12, hXmind, hYmind, hMmin, _, hinter_eq,
    hm1X, hm1nY, hm2Y, hm2nX, hXinter, hYinter, hS1m1, hS1m2⟩ :=
    maximal_le_three_pair_structure hp hX hY hne
  set M : Finset (Wire n g) := {m₁, m₂}
  have hwM : w ∈ generatedSet p M := hinter_eq ▸ hw
  have hw_ne_m1 : w ≠ m₁ := by
    intro heq
    subst heq
    have h1 : depDegree p w X = 1 :=
      (depDegree_eq_one_iff (Finset.mem_inter.mp hw).1).mpr
        ⟨w, hm1X, subset_generatedSet p _ (Finset.mem_singleton_self w)⟩
    omega
  have hw_ne_m2 : w ≠ m₂ := by
    intro heq
    subst heq
    have h1 : depDegree p w Y = 1 :=
      (depDegree_eq_one_iff (Finset.mem_inter.mp hw).2).mpr
        ⟨w, hm2Y, subset_generatedSet p _ (Finset.mem_singleton_self w)⟩
    omega
  have hw_notM : w ∉ M := by
    intro hwmem
    rcases Finset.mem_insert.mp hwmem with rfl | h2
    · exact hw_ne_m1 rfl
    · exact hw_ne_m2 (Finset.mem_singleton.mp h2)
  have hw_is_gate : ∃ j : Fin g, w = .gate j := by
    cases w with
    | input i => exact absurd ((mem_generatedSet_input p M i).mp hwM) hw_notM
    | gate j => exact ⟨j, rfl⟩
  obtain ⟨jw, rfl⟩ := hw_is_gate
  have hpred_in_M : ∀ u, p.dag.Adj u (.gate jw) → u ∈ generatedSet p M :=
    ((mem_generatedSet_gate_of_pos hp M jw).mp hwM).resolve_left hw_notM
  have hdd_three : ∀ (S : Finset (Wire n g)) (a b : Wire n g),
      S.card = 3 → IsMinimalGeneratorFor p d S →
      a ∈ S → b ∉ S → b ∈ generatedSet p S → S ∩ generatedSet p {a, b} = {a} →
      d ∈ generatedSet p {a, b} →
      ∀ u ∈ generatedSet p {a, b}, u ∉ generatedSet p {a} → u ∉ generatedSet p {b} →
      depDegree p u S = 3 := by
    intro S a b hS3 hSmin haS hbS hb_gen hSinter hdab u huab hna hnb
    have huS : u ∈ generatedSet p S := by
      refine generatedSet_subset_of_subset p ?_ huab
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzb
      · exact subset_generatedSet p S haS
      · rw [Finset.mem_singleton.mp hzb]; exact hb_gen
    rw [← hS3, depDegree_eq_card_iff huS, isMinimalGeneratorFor_iff_erase]
    refine ⟨huS, fun x hxS hu_erase => ?_⟩
    by_cases hxa : x = a
    · subst hxa
      rw [mem_generatedSet_iff_forall_ascendingPath hp] at hnb
      push Not at hnb
      obtain ⟨i, ρ, hρb⟩ := hnb
      have hhit := (mem_generatedSet_iff_forall_ascendingPath hp {x, b} u).mp huab i ρ
      obtain ⟨z, ρ₁, _, hzab, hfirst, hρ1_sub, -⟩ := ρ.split_first_mem hhit
      have hza : z = x := by
        rcases Finset.mem_insert.mp hzab with rfl | hzb
        · rfl
        · exact absurd (hρ1_sub z ρ₁.end_mem)
            (hρb z (Finset.mem_singleton.mpr (Finset.mem_singleton.mp hzb)))
      subst hza
      have hρ1_inM := mem_generatedSet_of_ascendingPath_avoiding hp ρ₁ huab hfirst
      obtain ⟨j, π, hπ⟩ := exists_ascendingPath_inter_eq_singleton hp hSmin haS
      obtain ⟨_, σ, -, hσ_sub⟩ := π.split_of_mem ((hπ z haS).mpr rfl)
      obtain ⟨y, hy_er, hy_mem⟩ :=
        (mem_generatedSet_iff_forall_ascendingPath hp (S.erase z) u).mp hu_erase j (ρ₁.append σ)
      obtain ⟨hya, hyS⟩ := Finset.mem_erase.mp hy_er
      rcases (AscendingPath.mem_append_iff ρ₁ σ).mp hy_mem with hyρ1 | hyσ
      · have hyM : y ∈ generatedSet p {z, b} := hρ1_inM y hyρ1
        have hy_inter : y ∈ S ∩ generatedSet p {z, b} := Finset.mem_inter.mpr ⟨hyS, hyM⟩
        rw [hSinter, Finset.mem_singleton] at hy_inter
        exact hya hy_inter
      · exact hya ((hπ y hyS).mp (hσ_sub y hyσ))
    · rw [mem_generatedSet_iff_forall_ascendingPath hp] at hna
      push Not at hna
      obtain ⟨i, ρ, hρa⟩ := hna
      have hhit := (mem_generatedSet_iff_forall_ascendingPath hp {a, b} u).mp huab i ρ
      obtain ⟨z, ρ₁, _, hzab, hfirst, hρ1_sub, -⟩ := ρ.split_first_mem hhit
      have hzb : z = b := by
        rcases Finset.mem_insert.mp hzab with hza | hzb'
        · subst hza
          exact absurd (hρ1_sub z ρ₁.end_mem) (hρa z (Finset.mem_singleton_self z))
        · exact Finset.mem_singleton.mp hzb'
      subst hzb
      have hρ1_inM := mem_generatedSet_of_ascendingPath_avoiding hp ρ₁ huab hfirst
      obtain ⟨j, π, hπ⟩ := exists_ascendingPath_inter_eq_singleton hp hSmin hxS
      have hbπ : z ∈ π := by
        obtain ⟨t, htab, htπ⟩ :=
          (mem_generatedSet_iff_forall_ascendingPath hp {a, z} d).mp hdab j π
        rcases Finset.mem_insert.mp htab with hta | htb
        · rw [hta] at htπ
          exact absurd ((hπ a haS).mp htπ) (Ne.symm hxa)
        · rwa [Finset.mem_singleton.mp htb] at htπ
      obtain ⟨_, σ, -, hσ_sub⟩ := π.split_of_mem hbπ
      obtain ⟨y, hy_er, hy_mem⟩ :=
        (mem_generatedSet_iff_forall_ascendingPath hp (S.erase x) u).mp hu_erase j (ρ₁.append σ)
      obtain ⟨hyx, hyS⟩ := Finset.mem_erase.mp hy_er
      rcases (AscendingPath.mem_append_iff ρ₁ σ).mp hy_mem with hyρ1 | hyσ
      · have hyM : y ∈ generatedSet p {a, z} := hρ1_inM y hyρ1
        have hy_inter : y ∈ S ∩ generatedSet p {a, z} := Finset.mem_inter.mpr ⟨hyS, hyM⟩
        rw [hSinter, Finset.mem_singleton] at hy_inter
        subst hy_inter
        exact hρa y (Finset.mem_singleton_self y) (hρ1_sub y hyρ1)
      · exact hyx ((hπ y hyS).mp (hσ_sub y hyσ))
  have hm2_genX : m₂ ∈ generatedSet p X :=
    (Finset.mem_inter.mp (hinter_eq.symm ▸ subset_generatedSet p M
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₂)))).1
  have hm1_genY : m₁ ∈ generatedSet p Y :=
    (Finset.mem_inter.mp (hinter_eq.symm ▸ subset_generatedSet p M
      (Finset.mem_insert_self m₁ {m₂}))).2
  have hpred_split : ∀ u, p.dag.Adj u (.gate jw) →
      u ∈ generatedSet p {m₁} ∨ u ∈ generatedSet p {m₂} := by
    intro u hadj
    by_contra hneither
    push Not at hneither
    have huM := hpred_in_M u hadj
    have hcomm : ({m₂, m₁} : Finset (Wire n g)) = {m₁, m₂} := Finset.pair_comm m₂ m₁
    have hduX := hdd_three X m₁ m₂ hX3 hXmind hm1X hm2nX hm2_genX hXinter hMmin.mem
      u huM hneither.1 hneither.2
    have hduY := hdd_three Y m₂ m₁ hY3 hYmind hm2Y hm1nY hm1_genY (hcomm ▸ hYinter)
      (hcomm ▸ hMmin.mem) u (hcomm ▸ huM) hneither.2 hneither.1
    exact hparents u hadj (Prod.ext hduX hduY)
  have hex_not_m1 : ∃ u₂, p.dag.Adj u₂ (.gate jw) ∧ u₂ ∉ generatedSet p {m₁} := by
    by_contra hall
    push Not at hall
    have hwm1 : Wire.gate jw ∈ generatedSet p {m₁} :=
      (mem_generatedSet_gate_of_pos hp {m₁} jw).mpr (Or.inr hall)
    have h1 : depDegree p (.gate jw) X = 1 :=
      (depDegree_eq_one_iff (Finset.mem_inter.mp hw).1).mpr ⟨m₁, hm1X, hwm1⟩
    omega
  have hex_not_m2 : ∃ u₁, p.dag.Adj u₁ (.gate jw) ∧ u₁ ∉ generatedSet p {m₂} := by
    by_contra hall
    push Not at hall
    have hwm2 : Wire.gate jw ∈ generatedSet p {m₂} :=
      (mem_generatedSet_gate_of_pos hp {m₂} jw).mpr (Or.inr hall)
    have h1 : depDegree p (.gate jw) Y = 1 :=
      (depDegree_eq_one_iff (Finset.mem_inter.mp hw).2).mpr ⟨m₂, hm2Y, hwm2⟩
    omega
  obtain ⟨u₁, hu1_adj, hu1_notm2⟩ := hex_not_m2
  obtain ⟨u₂, hu2_adj, hu2_notm1⟩ := hex_not_m1
  have hu1_m1 : u₁ ∈ generatedSet p {m₁} := (hpred_split u₁ hu1_adj).resolve_right hu1_notm2
  have hu2_m2 : u₂ ∈ generatedSet p {m₂} := (hpred_split u₂ hu2_adj).resolve_left hu2_notm1
  have hu12 : u₁ ≠ u₂ := fun heq => hu2_notm1 (heq ▸ hu1_m1)
  have hpred_eq : ∀ u, p.dag.Adj u (.gate jw) ↔ u = u₁ ∨ u = u₂ := by
    have hncard : {u : Wire n g | p.dag.Adj u (.gate jw)}.ncard ≤ 2 :=
      Program.ncard_dag_adj_le hfi (.gate jw)
    have hsub : ({u₁, u₂} : Set (Wire n g)) ⊆ {u : Wire n g | p.dag.Adj u (.gate jw)} := by
      rintro u (rfl | rfl) <;> assumption
    have hpair_ncard : ({u₁, u₂} : Set (Wire n g)).ncard = 2 := Set.ncard_pair hu12
    have hset_eq : ({u₁, u₂} : Set (Wire n g)) = {u : Wire n g | p.dag.Adj u (.gate jw)} :=
      Set.eq_of_subset_of_ncard_le hsub (hpair_ncard ▸ hncard) (Set.toFinite _)
    intro u
    change u ∈ {u : Wire n g | p.dag.Adj u (.gate jw)} ↔ u = u₁ ∨ u = u₂
    rw [← hset_eq]
    simp
  have hu1X_mem : u₁ ∈ generatedSet p X :=
    (Finset.mem_inter.mp (hinter_eq.symm ▸ hpred_in_M u₁ hu1_adj)).1
  have hu1Y_mem : u₁ ∈ generatedSet p Y :=
    (Finset.mem_inter.mp (hinter_eq.symm ▸ hpred_in_M u₁ hu1_adj)).2
  have hu2X_mem : u₂ ∈ generatedSet p X :=
    (Finset.mem_inter.mp (hinter_eq.symm ▸ hpred_in_M u₂ hu2_adj)).1
  have hu2Y_mem : u₂ ∈ generatedSet p Y :=
    (Finset.mem_inter.mp (hinter_eq.symm ▸ hpred_in_M u₂ hu2_adj)).2
  have hdd_u1X : depDegree p u₁ X = 1 :=
    (depDegree_eq_one_iff hu1X_mem).mpr ⟨m₁, hm1X, hu1_m1⟩
  have hdd_u2Y : depDegree p u₂ Y = 1 :=
    (depDegree_eq_one_iff hu2Y_mem).mpr ⟨m₂, hm2Y, hu2_m2⟩
  have hdd_ne_one : ∀ (u a b : Wire n g) (S : Finset (Wire n g)),
      a ≠ b → ({a, b} : Finset (Wire n g)) = M →
      b ∈ S → S ∩ generatedSet p M = {b} →
      (∀ e, a ∈ generatedSet p {e} → e = a) →
      u ∈ generatedSet p {a} → u ∈ generatedSet p S → depDegree p u S ≠ 1 := by
    intro u a b S hab hMeq hbS hSinter hS1a hua huS h1
    obtain ⟨y, hyS, huy⟩ := (depDegree_eq_one_iff huS).mp h1
    rcases singleton_generator_total hp hua huy with hsub | hsub
    · have hay : a ∈ generatedSet p {y} :=
        hsub (subset_generatedSet p _ (Finset.mem_singleton_self a))
      have hya : y = a := hS1a y hay
      subst hya
      have haM : y ∈ generatedSet p M :=
        subset_generatedSet p M (hMeq ▸ Finset.mem_insert_self y {b})
      have ha_inter : y ∈ S ∩ generatedSet p M := Finset.mem_inter.mpr ⟨hyS, haM⟩
      rw [hSinter, Finset.mem_singleton] at ha_inter
      exact hab ha_inter
    · have hya : y ∈ generatedSet p {a} :=
        hsub (subset_generatedSet p _ (Finset.mem_singleton_self y))
      have hyM : y ∈ generatedSet p M :=
        generatedSet_mono p (Finset.singleton_subset_iff.mpr (hMeq ▸ Finset.mem_insert_self a {b}))
          hya
      have hyb : y = b := Finset.mem_singleton.mp (hSinter ▸ Finset.mem_inter.mpr ⟨hyS, hyM⟩)
      subst hyb
      have hda : d ∈ generatedSet p {a} := by
        refine generatedSet_subset_of_subset p ?_ (hMeq ▸ hMmin.mem)
        intro z hz
        rcases Finset.mem_insert.mp hz with hza | hzb
        · rw [hza]
          exact subset_generatedSet p _ (Finset.mem_singleton_self a)
        · rw [Finset.mem_singleton.mp hzb]; exact hya
      have hss : ({a} : Finset (Wire n g)) ⊂ {a, y} :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a {y}),
           fun h => hab (Finset.mem_singleton.mp (h ▸ Finset.mem_insert_of_mem
             (Finset.mem_singleton_self y))).symm⟩
      exact hMmin.minimal {a} (hMeq ▸ hss) hda
  have hdd_u1Y_ne1 : depDegree p u₁ Y ≠ 1 :=
    hdd_ne_one u₁ m₁ m₂ Y hm12 rfl hm2Y hYinter hS1m1 hu1_m1 hu1Y_mem
  have hdd_u2X_ne1 : depDegree p u₂ X ≠ 1 :=
    hdd_ne_one u₂ m₂ m₁ X hm12.symm (Finset.pair_comm m₂ m₁) hm1X hXinter hS1m2 hu2_m2 hu2X_mem
  have hdd_u1Y_ge1 := one_le_depDegree hu1Y_mem
  have hdd_u1Y_le3 : depDegree p u₁ Y ≤ 3 := hY3 ▸ depDegree_le_card hu1Y_mem
  have hdd_u2X_ge1 := one_le_depDegree hu2X_mem
  have hdd_u2X_le3 : depDegree p u₂ X ≤ 3 := hX3 ▸ depDegree_le_card hu2X_mem
  have hnot_both3 : ¬ (depDegree p u₁ Y = 3 ∧ depDegree p u₂ X = 3) := by
    rintro ⟨h13, h23⟩
    have hm1Y3 : depDegree p m₁ Y = 3 := by
      have hle1 := depDegree_le_of_mem_generatedSet_singleton hu1_m1 hm1_genY
      have hle2 : depDegree p m₁ Y ≤ 3 := hY3 ▸ depDegree_le_card hm1_genY
      omega
    have hm2X3 : depDegree p m₂ X = 3 := by
      have hle1 := depDegree_le_of_mem_generatedSet_singleton hu2_m2 hm2_genX
      have hle2 : depDegree p m₂ X ≤ 3 := hX3 ▸ depDegree_le_card hm2_genX
      omega
    have hm1minY : IsMinimalGeneratorFor p m₁ Y := (depDegree_eq_card_iff hm1_genY).mp (hY3 ▸ hm1Y3)
    have hm2minX : IsMinimalGeneratorFor p m₂ X := (depDegree_eq_card_iff hm2_genX).mp (hX3 ▸ hm2X3)
    have htr1 : Relation.TransGen p.dag.Adj m₂ m₁ :=
      transGen_of_mem_minimalGenerator hp hm1minY (by omega) hm2Y
    have htr2 : Relation.TransGen p.dag.Adj m₁ m₂ :=
      transGen_of_mem_minimalGenerator hp hm2minX (by omega) hm1X
    exact AscendingPath.not_transGen_self p m₂ (htr1.trans htr2)
  refine ⟨u₁, u₂, hu12, hpred_eq, ?_⟩
  have hc1 : depDegree p u₁ Y = 2 ∨ depDegree p u₁ Y = 3 := by omega
  have hc2 : depDegree p u₂ X = 2 ∨ depDegree p u₂ X = 3 := by omega
  rw [hdd_u1X, hdd_u2Y]
  rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2
  · rw [h1, h2]
    simp [Finset.pair_comm]
  · rw [h1, h2]
    simp [Finset.pair_comm]
  · rw [h1, h2]
    simp [Finset.pair_comm]
  · exact absurd ⟨h1, h2⟩ hnot_both3

end LemmaFive

end Papers.arxiv_2503_19103
