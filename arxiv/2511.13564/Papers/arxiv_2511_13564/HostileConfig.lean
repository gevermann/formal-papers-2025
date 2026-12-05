module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup, "Any fully graphic region of degree
sequences can be sampled rapidly", arXiv:2511.13564 (v1), https://arxiv.org/abs/2511.13564v1.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2511_13564/README.md. -/

public import Papers.arxiv_2511_13564.Defs
public import Papers.arxiv_2511_13564.WitnessTrail
import Mathlib.Tactic.FinCases

/-!
# Hostile Configurations, JMS Initial Structure, and Warm-Up Theorem

Non-graphicality of degree sequences admitting hostile perturbed realizations (Lemma 2.5), the
Jerrum–McKay–Sinclair initial vertex partition `(S, X, Y, Z, R, K)` and its structural properties
when no `7`-witness trail exists (Section 2.2, Lemma 2.7), the warm-up `7`-witness trail theorem
for fully graphic very simple regions $\mathbb{D}(n, c_1, c_2)$, and concrete `[Nontrivial]`
witnesses.

## Main declarations

* `Papers.arxiv_2511_13564.not_isGraphical_of_isHostileConfiguration`: Lemma 2.5, showing that a
  hostile configuration in a realization of `perturbSeq D'' p q` forces `¬ IsGraphical D''`.
* `Papers.arxiv_2511_13564.jmsS`, `Papers.arxiv_2511_13564.jmsX`,
  `Papers.arxiv_2511_13564.jmsY`, `Papers.arxiv_2511_13564.jmsZ`,
  `Papers.arxiv_2511_13564.jmsR`, `Papers.arxiv_2511_13564.jmsK`: the JMS vertex partition of
  `G : SimpleGraph (Fin n)` relative to `(p, q)`.
* `Papers.arxiv_2511_13564.jms_initial_structure`, `Papers.arxiv_2511_13564.jms_not_adj_pq`,
  `Papers.arxiv_2511_13564.jms_isIndepSet_jmsY`, `Papers.arxiv_2511_13564.jms_isClique_jmsK`,
  `Papers.arxiv_2511_13564.card_jmsX_ge`: Lemma 2.7 and neighborhood lower
  bounds.
* `Papers.arxiv_2511_13564.exists_isWitnessTrail_seven_of_isFullyGraphic_verySimpleRegion`:
  warm-up `lemma*` proving `7`-witness trail existence for fully graphic $\mathbb{D}(n, c_1, c_2)$.
* `Papers.arxiv_2511_13564.isHostileConfiguration_fin5_witness`,
  `Papers.arxiv_2511_13564.not_isGraphical_fin6_simpleRegion_hostile_witness`,
  `Papers.arxiv_2511_13564.jms_initial_structure_fin6_witness`,
  `Papers.arxiv_2511_13564.exists_isWitnessTrail_seven_fin5_witness`: concrete `[Nontrivial]`
  witnesses.

## Source correspondence

`p-stable-final.tex` (`arXiv:2511.13564v1`):
* Lemma 2.5 (`\label{lem:Sou-3}`, lines 380–425): `not_isGraphical_of_isHostileConfiguration`.
* Section 2.2 JMS partition (`\label{sec:initial}`, lines 440–447): `jmsS`, `jmsX`, `jmsY`, `jmsZ`,
  `jmsR`, `jmsK`.
* Lemma 2.7 (`\label{th:L1}`, lines 450–462): `jms_initial_structure` and standalone projections.
* Warm-up `lemma*` (`\label{sec:initial}`, lines 466–483):
  `exists_isWitnessTrail_seven_of_isFullyGraphic_verySimpleRegion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_13564

open Finset SimpleGraph

/-! ### Non-graphicality from hostile configurations (Lemma 2.5) -/

section HostileNonGraphical

/-- If `G'` realizes `perturbSeq D'' p q` and admits a hostile configuration `(K', Y', R')`
relative to `(p, q)`, then `D''` is not graphical. -/
theorem not_isGraphical_of_isHostileConfiguration {n : ℕ} {D'' : Fin n → ℕ} {p q : Fin n}
    {G' : SimpleGraph (Fin n)} {K' Y' R' : Finset (Fin n)}
    (hG' : G' ∈ realizations (perturbSeq D'' p q))
    (hhost : IsHostileConfiguration G' p q K' Y' R') :
    ¬ IsGraphical D'' := by
  intro hgr
  obtain ⟨H₀, hH₀⟩ := nonempty_realizations_iff_isGraphical.mpr hgr
  obtain ⟨vs, hvs⟩ := exists_isEdgeAbundantTrail_of_realizations hH₀ hG'
  rw [isEdgeAbundantTrail_iff] at hvs
  rcases hvs with ⟨halt, hhead, hlast, hodd⟩
  rw [isHostileConfiguration_iff] at hhost
  rcases hhost with ⟨hSK, _, _, hKY, _, _, hpart, hK_clique, hKR_adj, hY_indep, hYR_nadj, hpq_nb⟩
  have hlen := halt.length_ge
  have hloc : ∀ (j : ℕ) (hj : j < vs.length),
      if j % 2 = 0 then vs[j] ∈ ({p, q} : Finset (Fin n)) ∪ Y' else vs[j] ∈ K' := by
    intro j
    induction j with
    | zero =>
      intro _; rcases List.head?_eq_some_iff.mp hhead with ⟨tl, hvs_eq⟩; simp [hvs_eq]
    | succ j ih =>
      intro hj
      have hj_prev : j < vs.length := by omega
      have hprev := ih hj_prev
      have hk : (vs.zip vs.tail)[j]? = some (vs[j]'hj_prev, vs[j + 1]'hj) := by
        rw [List.getElem?_eq_getElem (by simp [List.length_zip]; omega)]
        simp [List.getElem_zip, List.getElem_tail]
      obtain ⟨hne, hadj_iff⟩ := halt.step hk
      have hmem_univ : vs[j + 1] ∈ ({p, q} : Finset (Fin n)) ∪ K' ∪ Y' ∪ R' := by
        rw [hpart]; exact Finset.mem_univ _
      by_cases hpar : j % 2 = 0
      · have hpar_succ : (j + 1) % 2 ≠ 0 := by omega
        simp only [hpar, ↓reduceIte] at hprev; simp only [hpar_succ, ↓reduceIte]
        have hadj : G'.Adj vs[j] vs[j + 1] := hadj_iff.mpr (by simp [hpar])
        rcases Finset.mem_union.mp hprev with hpq_mem | hy_mem
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hpq_mem
          rcases hpq_mem with h_eq | h_eq <;>
            [exact hpq_nb _ (Or.inl (h_eq ▸ hadj)); exact hpq_nb _ (Or.inr (h_eq ▸ hadj))]
        · simp only [Finset.mem_union] at hmem_univ
          rcases hmem_univ with ((hpq2 | hk2) | hy2) | hr2
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hpq2
            have h_in_K : vs[j] ∈ K' := by
              rcases hpq2 with h_eq | h_eq <;>
                [exact hpq_nb _ (Or.inl (h_eq ▸ hadj.symm));
                  exact hpq_nb _ (Or.inr (h_eq ▸ hadj.symm))]
            exact False.elim (Finset.disjoint_left.mp hKY h_in_K hy_mem)
          · exact hk2
          · exact False.elim (hY_indep hy_mem hy2 hne hadj)
          · exact False.elim (hYR_nadj _ hy_mem _ hr2 hadj)
      · have hpar_succ : (j + 1) % 2 = 0 := by omega
        simp only [hpar, ↓reduceIte] at hprev; simp only [hpar_succ, ↓reduceIte]
        have hnadj : ¬ G'.Adj vs[j] vs[j + 1] := by rw [hadj_iff]; simp [beq_false_of_ne hpar]
        simp only [Finset.mem_union] at hmem_univ ⊢
        rcases hmem_univ with ((hpq2 | hk2) | hy2) | hr2
        · exact Or.inl hpq2
        · exact False.elim (hnadj (hK_clique hprev hk2 hne))
        · exact Or.inr hy2
        · exact False.elim (hnadj (hKR_adj _ hprev _ hr2))
  have hlast_idx : vs.length - 1 < vs.length := by omega
  have hlast_mem := hloc (vs.length - 1) hlast_idx
  have hm_odd := Nat.odd_iff.mp hodd
  have hm_not0 : ¬ (vs.length - 1) % 2 = 0 := by omega
  simp only [hm_not0, ↓reduceIte] at hlast_mem
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlast_idx, Option.some.injEq] at hlast
  rw [hlast] at hlast_mem
  exact Finset.disjoint_left.mp hSK (by simp) hlast_mem

end HostileNonGraphical

/-! ### JMS vertex partition (Section 2.2) -/

section JMSPartition

/-- The endpoint pair `S = {p, q}` in the Jerrum–McKay–Sinclair vertex partition. -/
def jmsS {n : ℕ} (p q : Fin n) : Finset (Fin n) := {p, q}

/-- Definitional equation for `jmsS`. -/
theorem jmsS_def {n : ℕ} (p q : Fin n) : jmsS p q = {p, q} := by rfl

/-- Membership in `jmsS p q`. -/
@[simp, grind =]
theorem mem_jmsS_iff {n : ℕ} {p q v : Fin n} : v ∈ jmsS p q ↔ v = p ∨ v = q := by simp [jmsS]

/-- The neighborhood `X = Γ_G(p)` as a `Finset (Fin n)` in the JMS vertex partition. -/
noncomputable def jmsX {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n) : Finset (Fin n) := by
  classical exact Finset.univ.filter (G.Adj p ·)

/-- Definitional equation for `jmsX` under classical decidability. -/
theorem jmsX_def {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n) :
    jmsX G p = @Finset.filter (Fin n) (G.Adj p ·) (Classical.decPred _) Finset.univ := by rfl

/-- Membership in `jmsX G p`. -/
@[simp, grind =]
theorem mem_jmsX_iff {n : ℕ} {G : SimpleGraph (Fin n)} {p v : Fin n} :
    v ∈ jmsX G p ↔ G.Adj p v := by classical simp [jmsX]

/-- Coercion of `jmsX G p` to `Set (Fin n)` equals `G.neighborSet p`. -/
theorem coe_jmsX {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n) :
    (jmsX G p : Set (Fin n)) = G.neighborSet p := by ext v; simp

/-- Cardinality of `jmsX G p` equals `(G.neighborSet p).ncard`. -/
theorem card_jmsX {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n) :
    (jmsX G p).card = (G.neighborSet p).ncard := by rw [← Set.ncard_coe_finset, coe_jmsX]

/-- When `G.neighborSet p = G.neighborSet q`, `jmsX G p = jmsX G q`. -/
theorem jmsX_eq_of_neighborSet_eq {n : ℕ} {G : SimpleGraph (Fin n)} {p q : Fin n}
    (hnb : G.neighborSet p = G.neighborSet q) : jmsX G p = jmsX G q := by
  ext v; simp [← mem_neighborSet, hnb]

/-- When `G.neighborSet p = G.neighborSet q`, every neighbor of `p` or `q` lies in `jmsX G p`. -/
theorem mem_jmsX_of_adj_or_adj {n : ℕ} {G : SimpleGraph (Fin n)} {p q w : Fin n}
    (hnb : G.neighborSet p = G.neighborSet q) (hw : G.Adj p w ∨ G.Adj q w) : w ∈ jmsX G p := by
  rw [mem_jmsX_iff, ← mem_neighborSet]; exact hw.elim id (fun hqw ↦ hnb ▸ hqw)

/-- The subset `Y = {y ∈ V : |X \ Γ_G(y)| ≥ 2}` in the JMS vertex partition. -/
noncomputable def jmsY {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun y ↦ 2 ≤ (jmsX G p \ jmsX G y).card

/-- Definitional equation for `jmsY`. -/
theorem jmsY_def {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n) :
    jmsY G p = Finset.univ.filter fun y ↦ 2 ≤ (jmsX G p \ jmsX G y).card := by rfl

/-- Membership in `jmsY G p`. -/
@[simp, grind =]
theorem mem_jmsY_iff {n : ℕ} {G : SimpleGraph (Fin n)} {p y : Fin n} :
    y ∈ jmsY G p ↔ 2 ≤ (jmsX G p \ jmsX G y).card := by simp [jmsY]

/-- The subset `Z = Γ_G(Y) \ X` in the JMS vertex partition. -/
noncomputable def jmsZ {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n) : Finset (Fin n) :=
  (jmsY G p).biUnion (jmsX G) \ jmsX G p

/-- Definitional equation for `jmsZ`. -/
theorem jmsZ_def {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n) :
    jmsZ G p = (jmsY G p).biUnion (jmsX G) \ jmsX G p := by rfl

/-- Membership in `jmsZ G p`. -/
@[simp, grind =]
theorem mem_jmsZ_iff {n : ℕ} {G : SimpleGraph (Fin n)} {p z : Fin n} :
    z ∈ jmsZ G p ↔ (∃ y ∈ jmsY G p, G.Adj y z) ∧ z ∉ jmsX G p := by
  rw [jmsZ, Finset.mem_sdiff, Finset.mem_biUnion]
  exact and_congr_left fun _ ↦ exists_congr fun y ↦ and_congr_right fun _ ↦ mem_jmsX_iff

/-- The remainder subset `R = V \ (S ∪ X ∪ Y ∪ Z)` in the JMS vertex partition. -/
noncomputable def jmsR {n : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin n) : Finset (Fin n) :=
  Finset.univ \ (jmsS p q ∪ jmsX G p ∪ jmsY G p ∪ jmsZ G p)

/-- Definitional equation for `jmsR`. -/
theorem jmsR_def {n : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin n) :
    jmsR G p q = Finset.univ \ (jmsS p q ∪ jmsX G p ∪ jmsY G p ∪ jmsZ G p) := by rfl

/-- Membership in `jmsR G p q`. -/
@[simp, grind =]
theorem mem_jmsR_iff {n : ℕ} {G : SimpleGraph (Fin n)} {p q r : Fin n} :
    r ∈ jmsR G p q ↔ r ∉ jmsS p q ∧ r ∉ jmsX G p ∧ r ∉ jmsY G p ∧ r ∉ jmsZ G p := by
  rw [jmsR, Finset.mem_sdiff, and_iff_right (Finset.mem_univ r)]
  simp only [Finset.mem_union, not_or, and_assoc]

/-- The union `K = X ∪ Z` in the JMS vertex partition. -/
noncomputable def jmsK {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n) : Finset (Fin n) :=
  jmsX G p ∪ jmsZ G p

/-- Definitional equation for `jmsK`. -/
theorem jmsK_def {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n) :
    jmsK G p = jmsX G p ∪ jmsZ G p := by rfl

/-- Membership in `jmsK G p`. -/
@[simp, grind =]
theorem mem_jmsK_iff {n : ℕ} {G : SimpleGraph (Fin n)} {p v : Fin n} :
    v ∈ jmsK G p ↔ v ∈ jmsX G p ∨ v ∈ jmsZ G p := by exact Finset.mem_union

/-- Lower bounds `c₂ + 1 ≤ (jmsX G p).card` and `2 ≤ (jmsX G p).card` when `D` lies in
`verySimpleRegion n c₁ c₂` and `G` realizes `perturbSeq D p q`. -/
theorem card_jmsX_ge_of_verySimpleRegion {n c₁ c₂ : ℕ} {D : Fin n → ℕ}
    (hD : D ∈ verySimpleRegion n c₁ c₂) {p q : Fin n} {G : SimpleGraph (Fin n)}
    (hG : G ∈ realizations (perturbSeq D p q)) :
    c₂ + 1 ≤ (jmsX G p).card ∧ 2 ≤ (jmsX G p).card := by
  rw [mem_verySimpleRegion_iff] at hD
  rw [card_jmsX, (mem_realizations_iff.mp hG) p, perturbSeq_apply]
  have hp1 := hD.1.pos p; have hpc := (hD.2 p).1; split_ifs <;> omega

/-- Lower bounds `c₂ + 1 ≤ (jmsX G p).card` and `2 ≤ (jmsX G p).card` when `D` lies in
`simpleRegion n σ c₁ c₂` and `G` realizes `perturbSeq D p q`. -/
theorem card_jmsX_ge {n σ c₁ c₂ : ℕ} {D : Fin n → ℕ} (hD : D ∈ simpleRegion n σ c₁ c₂)
    {p q : Fin n} {G : SimpleGraph (Fin n)} (hG : G ∈ realizations (perturbSeq D p q)) :
    c₂ + 1 ≤ (jmsX G p).card ∧ 2 ≤ (jmsX G p).card :=
  card_jmsX_ge_of_verySimpleRegion (simpleRegion_subset_verySimpleRegion n σ c₁ c₂ hD) hG

end JMSPartition

/-! ### Initial structure without `7`-witness trails (Lemma 2.7) -/

section InitialStructure

private lemma sym2_ne_of_adj_of_not_adj {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hcd : ¬ G.Adj c d) : s(a, b) ≠ s(c, d) := fun h ↦ by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hcd hab; exact hcd hab.symm]
private lemma sym2_ne_left {α : Type*} {a b c d : α} (hac : a ≠ c) (had : a ≠ d) :
    s(a, b) ≠ s(c, d) := fun h ↦ by
  rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hac rfl; exact had rfl]
private lemma sym2_ne_right {α : Type*} {a b c d : α} (hbc : b ≠ c) (hbd : b ≠ d) :
    s(a, b) ≠ s(c, d) := Sym2.eq_swap ▸ sym2_ne_left hbc hbd
private lemma ne_of_disj {α : Type*} {A B : Finset α} (h : Disjoint A B) {a b : α}
    (ha : a ∈ A) (hb : b ∈ B) : a ≠ b :=
  fun hab ↦ Finset.disjoint_left.mp h ha (hab ▸ hb)

private lemma exists_ne_mem_of_two_le_card {α : Type*} {t : Finset α}
    (ht : 2 ≤ t.card) (x : α) : ∃ x' ∈ t, x' ≠ x := by
  classical
  have hpos : 0 < (t.erase x).card := by
    by_cases hx : x ∈ t
    · rw [Finset.card_erase_of_mem hx]; omega
    · rw [Finset.erase_eq_of_notMem hx]; omega
  obtain ⟨x', hx'⟩ := Finset.card_pos.mp hpos
  exact ⟨x', (Finset.mem_erase.mp hx').2, (Finset.mem_erase.mp hx').1⟩

private lemma isWitnessTrail_two {V : Type*} {G : SimpleGraph V} {p q : V} (ha : G.Adj p q) :
    IsWitnessTrail G 7 p q [p, q] := by
  refine (isWitnessTrail_iff G 7 p q [p, q]).mpr ⟨?_, rfl, rfl, ⟨0, rfl⟩, by simp⟩
  rw [isAltTrail_iff]; refine ⟨by simp, fun k e hk ↦ ?_, by simp⟩
  rcases k with _ | k
  · obtain rfl : (p, q) = e := Option.some.inj hk; exact ⟨ha.ne, by simp [ha]⟩
  · simp at hk

private lemma isWitnessTrail_four {V : Type*} {G : SimpleGraph V} {p v₁ v₂ q : V}
    (ha0 : G.Adj p v₁) (hne1 : v₁ ≠ v₂) (hn1 : ¬ G.Adj v₁ v₂) (ha2 : G.Adj v₂ q)
    (he02 : s(p, v₁) ≠ s(v₂, q)) : IsWitnessTrail G 7 p q [p, v₁, v₂, q] := by
  refine (isWitnessTrail_iff G 7 p q [p, v₁, v₂, q]).mpr ⟨?_, rfl, rfl, ⟨1, rfl⟩, by simp⟩
  rw [isAltTrail_iff]; refine ⟨by simp, fun k e hk ↦ ?_, ?_⟩
  · rcases k with _ | _ | _ | k
    · obtain rfl : (p, v₁) = e := Option.some.inj hk; exact ⟨ha0.ne, by simp [ha0]⟩
    · obtain rfl : (v₁, v₂) = e := Option.some.inj hk; exact ⟨hne1, by simp [hn1]⟩
    · obtain rfl : (v₂, q) = e := Option.some.inj hk; exact ⟨ha2.ne, by simp [ha2]⟩
    · simp at hk
  · simp [sym2_ne_of_adj_of_not_adj ha0 hn1, he02, (sym2_ne_of_adj_of_not_adj ha2 hn1).symm]

private lemma isWitnessTrail_six {V : Type*} {G : SimpleGraph V} {p v₁ v₂ v₃ v₄ q : V}
    (ha0 : G.Adj p v₁) (hne1 : v₁ ≠ v₂) (hn1 : ¬ G.Adj v₁ v₂) (ha2 : G.Adj v₂ v₃)
    (hne3 : v₃ ≠ v₄) (hn3 : ¬ G.Adj v₃ v₄) (ha4 : G.Adj v₄ q)
    (he02 : s(p, v₁) ≠ s(v₂, v₃)) (he04 : s(p, v₁) ≠ s(v₄, q))
    (he24 : s(v₂, v₃) ≠ s(v₄, q)) (he13 : s(v₁, v₂) ≠ s(v₃, v₄)) :
    IsWitnessTrail G 7 p q [p, v₁, v₂, v₃, v₄, q] := by
  refine (isWitnessTrail_iff G 7 p q [p, v₁, v₂, v₃, v₄, q]).mpr
    ⟨?_, rfl, rfl, ⟨2, rfl⟩, by simp⟩
  rw [isAltTrail_iff]; refine ⟨by simp, fun k e hk ↦ ?_, ?_⟩
  · rcases k with _ | _ | _ | _ | _ | k
    · obtain rfl : (p, v₁) = e := Option.some.inj hk; exact ⟨ha0.ne, by simp [ha0]⟩
    · obtain rfl : (v₁, v₂) = e := Option.some.inj hk; exact ⟨hne1, by simp [hn1]⟩
    · obtain rfl : (v₂, v₃) = e := Option.some.inj hk; exact ⟨ha2.ne, by simp [ha2]⟩
    · obtain rfl : (v₃, v₄) = e := Option.some.inj hk; exact ⟨hne3, by simp [hn3]⟩
    · obtain rfl : (v₄, q) = e := Option.some.inj hk; exact ⟨ha4.ne, by simp [ha4]⟩
    · simp at hk
  · simp [sym2_ne_of_adj_of_not_adj ha0 hn1, he02, sym2_ne_of_adj_of_not_adj ha0 hn3, he04,
      (sym2_ne_of_adj_of_not_adj ha2 hn1).symm, he13, (sym2_ne_of_adj_of_not_adj ha4 hn1).symm,
      sym2_ne_of_adj_of_not_adj ha2 hn3, he24, (sym2_ne_of_adj_of_not_adj ha4 hn3).symm]

private lemma isWitnessTrail_eight {V : Type*} {G : SimpleGraph V} {p v₁ v₂ v₃ v₄ v₅ v₆ q : V}
    (ha0 : G.Adj p v₁) (hne1 : v₁ ≠ v₂) (hn1 : ¬ G.Adj v₁ v₂) (ha2 : G.Adj v₂ v₃)
    (hne3 : v₃ ≠ v₄) (hn3 : ¬ G.Adj v₃ v₄) (ha4 : G.Adj v₄ v₅)
    (hne5 : v₅ ≠ v₆) (hn5 : ¬ G.Adj v₅ v₆) (ha6 : G.Adj v₆ q)
    (he02 : s(p, v₁) ≠ s(v₂, v₃)) (he04 : s(p, v₁) ≠ s(v₄, v₅)) (he06 : s(p, v₁) ≠ s(v₆, q))
    (he24 : s(v₂, v₃) ≠ s(v₄, v₅)) (he26 : s(v₂, v₃) ≠ s(v₆, q)) (he46 : s(v₄, v₅) ≠ s(v₆, q))
    (he13 : s(v₁, v₂) ≠ s(v₃, v₄)) (he15 : s(v₁, v₂) ≠ s(v₅, v₆))
    (he35 : s(v₃, v₄) ≠ s(v₅, v₆)) :
    IsWitnessTrail G 7 p q [p, v₁, v₂, v₃, v₄, v₅, v₆, q] := by
  refine (isWitnessTrail_iff G 7 p q [p, v₁, v₂, v₃, v₄, v₅, v₆, q]).mpr
    ⟨?_, rfl, rfl, ⟨3, rfl⟩, by simp⟩
  rw [isAltTrail_iff]; refine ⟨by simp, fun k e hk ↦ ?_, ?_⟩
  · rcases k with _ | _ | _ | _ | _ | _ | _ | k
    · obtain rfl : (p, v₁) = e := Option.some.inj hk; exact ⟨ha0.ne, by simp [ha0]⟩
    · obtain rfl : (v₁, v₂) = e := Option.some.inj hk; exact ⟨hne1, by simp [hn1]⟩
    · obtain rfl : (v₂, v₃) = e := Option.some.inj hk; exact ⟨ha2.ne, by simp [ha2]⟩
    · obtain rfl : (v₃, v₄) = e := Option.some.inj hk; exact ⟨hne3, by simp [hn3]⟩
    · obtain rfl : (v₄, v₅) = e := Option.some.inj hk; exact ⟨ha4.ne, by simp [ha4]⟩
    · obtain rfl : (v₅, v₆) = e := Option.some.inj hk; exact ⟨hne5, by simp [hn5]⟩
    · obtain rfl : (v₆, q) = e := Option.some.inj hk; exact ⟨ha6.ne, by simp [ha6]⟩
    · simp at hk
  · simp [sym2_ne_of_adj_of_not_adj ha0 hn1, he02, sym2_ne_of_adj_of_not_adj ha0 hn3, he04,
      sym2_ne_of_adj_of_not_adj ha0 hn5, he06,
      (sym2_ne_of_adj_of_not_adj ha2 hn1).symm, he13, (sym2_ne_of_adj_of_not_adj ha4 hn1).symm,
      he15, (sym2_ne_of_adj_of_not_adj ha6 hn1).symm,
      sym2_ne_of_adj_of_not_adj ha2 hn3, he24, sym2_ne_of_adj_of_not_adj ha2 hn5, he26,
      (sym2_ne_of_adj_of_not_adj ha4 hn3).symm, he35, (sym2_ne_of_adj_of_not_adj ha6 hn3).symm,
      sym2_ne_of_adj_of_not_adj ha4 hn5, he46, (sym2_ne_of_adj_of_not_adj ha6 hn5).symm]

/-- `jmsX G p` and `jmsZ G p` are always disjoint by definition of `jmsZ`. -/
theorem disjoint_jmsX_jmsZ {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n) :
    Disjoint (jmsX G p) (jmsZ G p) :=
  Finset.disjoint_left.mpr fun _ hx hz ↦ ((mem_jmsZ_iff.mp hz).2) hx

/-- `jmsS p q`, `jmsX G p`, `jmsY G p`, `jmsZ G p`, and `jmsK G p` are each disjoint from
`jmsR G p q`, and `jmsS p q ∪ jmsK G p ∪ jmsY G p ∪ jmsR G p q = Finset.univ`. -/
theorem jms_disjoint_jmsR_and_union_eq_univ {n : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin n) :
    Disjoint (jmsS p q) (jmsR G p q) ∧ Disjoint (jmsX G p) (jmsR G p q) ∧
    Disjoint (jmsY G p) (jmsR G p q) ∧ Disjoint (jmsZ G p) (jmsR G p q) ∧
    Disjoint (jmsK G p) (jmsR G p q) ∧
    jmsS p q ∪ jmsK G p ∪ jmsY G p ∪ jmsR G p q = Finset.univ := by
  refine ⟨Finset.disjoint_left.mpr fun _ hs hr ↦ (mem_jmsR_iff.mp hr).1 hs,
    Finset.disjoint_left.mpr fun _ hx hr ↦ (mem_jmsR_iff.mp hr).2.1 hx,
    Finset.disjoint_left.mpr fun _ hy hr ↦ (mem_jmsR_iff.mp hr).2.2.1 hy,
    Finset.disjoint_left.mpr fun _ hz hr ↦ (mem_jmsR_iff.mp hr).2.2.2 hz,
    Finset.disjoint_left.mpr fun _ hk hr ↦ (mem_jmsK_iff.mp hk).elim
      (fun hx ↦ (mem_jmsR_iff.mp hr).2.1 hx) (fun hz ↦ (mem_jmsR_iff.mp hr).2.2.2 hz), ?_⟩
  ext v
  simp only [Finset.mem_union, mem_jmsK_iff, mem_jmsR_iff, Finset.mem_univ, iff_true]
  tauto

/-- Lemma 2.7(iv): `G[Y, R]` has no edges. -/
theorem jms_not_adj_of_mem_jmsY_of_mem_jmsR {n : ℕ} {G : SimpleGraph (Fin n)} {p q y r : Fin n}
    (hy : y ∈ jmsY G p) (hr : r ∈ jmsR G p q) : ¬ G.Adj y r := fun hadj ↦
  (mem_jmsR_iff.mp hr).2.2.2 (mem_jmsZ_iff.mpr ⟨⟨y, hy, hadj⟩, (mem_jmsR_iff.mp hr).2.1⟩)

/-- Lemma 2.7(v): `|X \ Γ_G(r)| ≤ 1` for every `r ∈ R`. -/
theorem card_sdiff_jmsX_le_one_of_mem_jmsR {n : ℕ} {G : SimpleGraph (Fin n)} {p q r : Fin n}
    (hr : r ∈ jmsR G p q) : (jmsX G p \ jmsX G r).card ≤ 1 := by
  have hny := (mem_jmsR_iff.mp hr).2.2.1
  rw [mem_jmsY_iff] at hny; omega

/-- Lemma 2.7(i): if there is no `7`-witness trail between `p` and `q`, then `¬ G.Adj p q`. -/
theorem jms_not_adj_pq {n : ℕ} {G : SimpleGraph (Fin n)} {p q : Fin n}
    (hno7 : ¬ ∃ vs : List (Fin n), IsWitnessTrail G 7 p q vs) : ¬ G.Adj p q :=
  fun hadj ↦ hno7 ⟨[p, q], isWitnessTrail_two hadj⟩

/-- When `G.neighborSet p = G.neighborSet q`, `jmsS p q` is disjoint from both `jmsX G p` and
`jmsY G p`. -/
theorem disjoint_jmsS_jmsX_and_jmsY {n : ℕ} {G : SimpleGraph (Fin n)} {p q : Fin n}
    (hnb : G.neighborSet p = G.neighborSet q) :
    Disjoint (jmsS p q) (jmsX G p) ∧ Disjoint (jmsS p q) (jmsY G p) := by
  refine ⟨Finset.disjoint_left.mpr fun v hs hx ↦ ?_, Finset.disjoint_left.mpr fun v hs hy ↦ ?_⟩
  · rw [mem_jmsX_iff] at hx
    rcases mem_jmsS_iff.mp hs with rfl | rfl
    · exact G.loopless.irrefl v hx
    · have hqq : G.Adj v v := by rwa [← mem_neighborSet, ← hnb, mem_neighborSet]
      exact G.loopless.irrefl v hqq
  · rw [mem_jmsY_iff] at hy
    rcases mem_jmsS_iff.mp hs with rfl | rfl
    · simp at hy
    · rw [← jmsX_eq_of_neighborSet_eq hnb] at hy; simp at hy

/-- Under `G.neighborSet p = G.neighborSet q` and no `7`-witness trail, `jmsX G p` is a clique,
hence disjoint from `jmsY G p`, and `jmsS p q` is disjoint from `jmsZ G p` and `jmsK G p`. -/
theorem jms_isClique_jmsX {n : ℕ} {G : SimpleGraph (Fin n)} {p q : Fin n}
    (hnb : G.neighborSet p = G.neighborSet q)
    (hno7 : ¬ ∃ vs : List (Fin n), IsWitnessTrail G 7 p q vs) :
    G.IsClique (jmsX G p : Set (Fin n)) ∧ Disjoint (jmsX G p) (jmsY G p) ∧
    Disjoint (jmsS p q) (jmsZ G p) ∧ Disjoint (jmsS p q) (jmsK G p) := by
  have ⟨hSX, hSY⟩ := disjoint_jmsS_jmsX_and_jmsY hnb
  have hqX : ∀ x ∈ jmsX G p, G.Adj x q := fun x hx ↦ by
    have hpx : G.Adj p x := mem_jmsX_iff.mp hx
    have hqx : G.Adj q x := by rwa [← mem_neighborSet, ← hnb, mem_neighborSet]
    exact hqx.symm
  have hX_clique : G.IsClique (jmsX G p : Set (Fin n)) := fun x₁ hx₁ x₂ hx₂ hne ↦ by
    by_contra hnadj
    exact hno7 ⟨[p, x₁, x₂, q], isWitnessTrail_four (mem_jmsX_iff.mp hx₁) hne hnadj (hqX x₂ hx₂)
      (sym2_ne_right hne (ne_of_disj hSX.symm hx₁ (mem_jmsS_iff.mpr (Or.inr rfl))))⟩
  have hXY : Disjoint (jmsX G p) (jmsY G p) := Finset.disjoint_left.mpr fun x hx hy ↦ by
    have hsub : jmsX G p \ jmsX G x ⊆ {x} := fun w hw ↦ by
      rw [Finset.mem_sdiff] at hw; rw [Finset.mem_singleton]; by_contra hwx
      exact hw.2 (mem_jmsX_iff.mpr (hX_clique hx hw.1 (Ne.symm hwx)))
    have hle := (Finset.card_le_card hsub).trans (by simp : ({x} : Finset (Fin n)).card ≤ 1)
    have hge := mem_jmsY_iff.mp hy; omega
  have hSZ : Disjoint (jmsS p q) (jmsZ G p) := Finset.disjoint_left.mpr fun v hs hz ↦ by
    obtain ⟨⟨y, hy, hyv⟩, _⟩ := mem_jmsZ_iff.mp hz
    have hyX : y ∈ jmsX G p := mem_jmsX_of_adj_or_adj hnb
      ((mem_jmsS_iff.mp hs).elim (fun hp ↦ Or.inl (hp ▸ hyv.symm))
        (fun hq ↦ Or.inr (hq ▸ hyv.symm)))
    exact Finset.disjoint_left.mp hXY hyX hy
  exact ⟨hX_clique, hXY, hSZ, Finset.disjoint_union_right.mpr ⟨hSX, hSZ⟩⟩

/-- Lemma 2.7(ii): under `G.neighborSet p = G.neighborSet q` and no `7`-witness trail, `jmsY G p`
is an independent set in `G`, hence disjoint from `jmsZ G p` and `jmsK G p`. -/
theorem jms_isIndepSet_jmsY {n : ℕ} {G : SimpleGraph (Fin n)} {p q : Fin n}
    (hnb : G.neighborSet p = G.neighborSet q)
    (hno7 : ¬ ∃ vs : List (Fin n), IsWitnessTrail G 7 p q vs) :
    G.IsIndepSet (jmsY G p : Set (Fin n)) ∧ Disjoint (jmsY G p) (jmsZ G p) ∧
    Disjoint (jmsK G p) (jmsY G p) := by
  have ⟨hSX, hSY⟩ := disjoint_jmsS_jmsX_and_jmsY hnb
  have ⟨_, hXY, _, _⟩ := jms_isClique_jmsX hnb hno7
  have hp_mem : p ∈ jmsS p q := mem_jmsS_iff.mpr (Or.inl rfl)
  have hq_mem : q ∈ jmsS p q := mem_jmsS_iff.mpr (Or.inr rfl)
  have hY_indep : G.IsIndepSet (jmsY G p : Set (Fin n)) := fun y₁ hy₁ y₂ hy₂ hne hadj ↦ by
    have hc1 := mem_jmsY_iff.mp hy₁; have hc2 := mem_jmsY_iff.mp hy₂
    obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < (jmsX G p \ jmsX G y₁).card)
    obtain ⟨x₂, hx₂, hx21⟩ := exists_ne_mem_of_two_le_card hc2 x₁
    rw [Finset.mem_sdiff] at hx₁ hx₂
    have hn1 : ¬ G.Adj x₁ y₁ := fun h ↦ hx₁.2 (mem_jmsX_iff.mpr h.symm)
    have hn2 : ¬ G.Adj y₂ x₂ := fun h ↦ hx₂.2 (mem_jmsX_iff.mpr h)
    have hx₂q : G.Adj x₂ q :=
      ((mem_jmsX_iff.mp ((jmsX_eq_of_neighborSet_eq hnb) ▸ hx₂.1))).symm
    exact hno7 ⟨[p, x₁, y₁, y₂, x₂, q], isWitnessTrail_six (mem_jmsX_iff.mp hx₁.1)
      (ne_of_disj hXY hx₁.1 hy₁) hn1 hadj (ne_of_disj hXY.symm hy₂ hx₂.1) hn2 hx₂q
      (sym2_ne_left (ne_of_disj hSY hp_mem hy₁) (ne_of_disj hSY hp_mem hy₂))
      (sym2_ne_right hx21.symm (ne_of_disj hSX.symm hx₁.1 hq_mem))
      (sym2_ne_right (ne_of_disj hSY hq_mem hy₁) (ne_of_disj hSY hq_mem hy₂)).symm
      (sym2_ne_left (ne_of_disj hXY hx₁.1 hy₂) hx21.symm)⟩
  have hYZ : Disjoint (jmsY G p) (jmsZ G p) := Finset.disjoint_left.mpr fun w hwY hwZ ↦ by
    obtain ⟨⟨y, hy, hyw⟩, _⟩ := mem_jmsZ_iff.mp hwZ; exact hY_indep hy hwY hyw.ne hyw
  exact ⟨hY_indep, hYZ, Finset.disjoint_union_left.mpr ⟨hXY, hYZ.symm⟩⟩

/-- Lemma 2.7(iii): under `G.neighborSet p = G.neighborSet q` and no `7`-witness trail, `jmsK G p`
is a clique in `G`. -/
theorem jms_isClique_jmsK {n : ℕ} {G : SimpleGraph (Fin n)} {p q : Fin n}
    (hnb : G.neighborSet p = G.neighborSet q)
    (hno7 : ¬ ∃ vs : List (Fin n), IsWitnessTrail G 7 p q vs) :
    G.IsClique (jmsK G p : Set (Fin n)) := by
  have ⟨hSX, hSY⟩ := disjoint_jmsS_jmsX_and_jmsY hnb
  have ⟨hX_clique, hXY, hSZ, _⟩ := jms_isClique_jmsX hnb hno7
  have ⟨_, hYZ, _⟩ := jms_isIndepSet_jmsY hnb hno7
  have hXZ := disjoint_jmsX_jmsZ G p
  have hp_mem : p ∈ jmsS p q := mem_jmsS_iff.mpr (Or.inl rfl)
  have hq_mem : q ∈ jmsS p q := mem_jmsS_iff.mpr (Or.inr rfl)
  have hqX : ∀ x ∈ jmsX G p, G.Adj x q := fun x hx ↦
    (mem_jmsX_iff.mp ((jmsX_eq_of_neighborSet_eq hnb) ▸ hx)).symm
  have hXZ_adj : ∀ x ∈ jmsX G p, ∀ z ∈ jmsZ G p, G.Adj x z := fun x hx z hz ↦ by
    by_contra hnadj
    obtain ⟨⟨y, hy, hyz⟩, _⟩ := mem_jmsZ_iff.mp hz
    obtain ⟨x', hx', hx'x⟩ := exists_ne_mem_of_two_le_card (mem_jmsY_iff.mp hy) x
    rw [Finset.mem_sdiff] at hx'
    have hnyx' : ¬ G.Adj y x' := fun h ↦ hx'.2 (mem_jmsX_iff.mpr h)
    exact hno7 ⟨[p, x, z, y, x', q], isWitnessTrail_six (mem_jmsX_iff.mp hx)
      (ne_of_disj hXZ hx hz) hnadj hyz.symm (ne_of_disj hXY.symm hy hx'.1) hnyx' (hqX x' hx'.1)
      (sym2_ne_left (ne_of_disj hSZ hp_mem hz) (ne_of_disj hSY hp_mem hy))
      (sym2_ne_right hx'x.symm (ne_of_disj hSX.symm hx hq_mem))
      (sym2_ne_right (ne_of_disj hSZ hq_mem hz) (ne_of_disj hSY hq_mem hy)).symm
      (sym2_ne_right (ne_of_disj hYZ.symm hz hy) (ne_of_disj hXZ.symm hz hx'.1))⟩
  have hZ_clique : G.IsClique (jmsZ G p : Set (Fin n)) := fun z₁ hz₁ z₂ hz₂ hne ↦ by
    by_contra hnadj
    obtain ⟨⟨y₁, hy₁, hy₁z₁⟩, _⟩ := mem_jmsZ_iff.mp hz₁
    obtain ⟨⟨y₂, hy₂, hy₂z₂⟩, _⟩ := mem_jmsZ_iff.mp hz₂
    obtain ⟨x₁, hx₁⟩ :=
      Finset.card_pos.mp (by have := mem_jmsY_iff.mp hy₁; omega : 0 < (jmsX G p \ jmsX G y₁).card)
    obtain ⟨x₂, hx₂, hx21⟩ := exists_ne_mem_of_two_le_card (mem_jmsY_iff.mp hy₂) x₁
    rw [Finset.mem_sdiff] at hx₁ hx₂
    have hn1 : ¬ G.Adj x₁ y₁ := fun h ↦ hx₁.2 (mem_jmsX_iff.mpr h.symm)
    have hn5 : ¬ G.Adj y₂ x₂ := fun h ↦ hx₂.2 (mem_jmsX_iff.mpr h)
    exact hno7 ⟨[p, x₁, y₁, z₁, z₂, y₂, x₂, q], isWitnessTrail_eight
      (mem_jmsX_iff.mp hx₁.1) (ne_of_disj hXY hx₁.1 hy₁) hn1 hy₁z₁ hne hnadj hy₂z₂.symm
      (ne_of_disj hXY.symm hy₂ hx₂.1) hn5 (hqX x₂ hx₂.1)
      (sym2_ne_left (ne_of_disj hSY hp_mem hy₁) (ne_of_disj hSZ hp_mem hz₁))
      (sym2_ne_left (ne_of_disj hSZ hp_mem hz₂) (ne_of_disj hSY hp_mem hy₂))
      (sym2_ne_right hx21.symm (ne_of_disj hSX.symm hx₁.1 hq_mem))
      (sym2_ne_right hne (ne_of_disj hYZ.symm hz₁ hy₂))
      (sym2_ne_right (ne_of_disj hSY hq_mem hy₁) (ne_of_disj hSZ hq_mem hz₁)).symm
      (sym2_ne_right (ne_of_disj hSZ hq_mem hz₂) (ne_of_disj hSY hq_mem hy₂)).symm
      (sym2_ne_left (ne_of_disj hXZ hx₁.1 hz₁) (ne_of_disj hXZ hx₁.1 hz₂))
      (sym2_ne_left (ne_of_disj hXY hx₁.1 hy₂) hx21.symm)
      (sym2_ne_right (ne_of_disj hXZ hx₂.1 hz₁) (ne_of_disj hXZ hx₂.1 hz₂)).symm⟩
  intro u hu v hv huv
  rcases mem_jmsK_iff.mp hu with huX | huZ <;> rcases mem_jmsK_iff.mp hv with hvX | hvZ
  · exact hX_clique huX hvX huv
  · exact hXZ_adj u huX v hvZ
  · exact (hXZ_adj v hvX u huZ).symm
  · exact hZ_clique huZ hvZ huv

/-- **Lemma 2.7**: full Jerrum–McKay–Sinclair initial partition and structure
theorem when `G.neighborSet p = G.neighborSet q` and `G` has no `7`-witness trail between `p` and
`q`. -/
theorem jms_initial_structure {n : ℕ} {G : SimpleGraph (Fin n)} {p q : Fin n}
    (hnb : G.neighborSet p = G.neighborSet q)
    (hno7 : ¬ ∃ vs : List (Fin n), IsWitnessTrail G 7 p q vs) :
    Disjoint (jmsS p q) (jmsX G p) ∧ Disjoint (jmsS p q) (jmsY G p) ∧
    Disjoint (jmsS p q) (jmsZ G p) ∧ Disjoint (jmsS p q) (jmsR G p q) ∧
    Disjoint (jmsX G p) (jmsY G p) ∧ Disjoint (jmsX G p) (jmsZ G p) ∧
    Disjoint (jmsX G p) (jmsR G p q) ∧ Disjoint (jmsY G p) (jmsZ G p) ∧
    Disjoint (jmsY G p) (jmsR G p q) ∧ Disjoint (jmsZ G p) (jmsR G p q) ∧
    Disjoint (jmsS p q) (jmsK G p) ∧ Disjoint (jmsK G p) (jmsY G p) ∧
    Disjoint (jmsK G p) (jmsR G p q) ∧
    jmsS p q ∪ jmsK G p ∪ jmsY G p ∪ jmsR G p q = Finset.univ ∧
    ¬ G.Adj p q ∧ G.IsIndepSet (jmsY G p : Set (Fin n)) ∧ G.IsClique (jmsK G p : Set (Fin n)) ∧
    (∀ y ∈ jmsY G p, ∀ r ∈ jmsR G p q, ¬ G.Adj y r) ∧
    (∀ r ∈ jmsR G p q, (jmsX G p \ jmsX G r).card ≤ 1) := by
  have ⟨hSX, hSY⟩ := disjoint_jmsS_jmsX_and_jmsY hnb
  have ⟨_, hXY, hSZ, hSK⟩ := jms_isClique_jmsX hnb hno7
  have ⟨hY_indep, hYZ, hKY⟩ := jms_isIndepSet_jmsY hnb hno7
  have ⟨hSR, hXR, hYR, hZR, hKR, huniv⟩ := jms_disjoint_jmsR_and_union_eq_univ G p q
  exact ⟨hSX, hSY, hSZ, hSR, hXY, disjoint_jmsX_jmsZ G p, hXR, hYZ, hYR, hZR, hSK, hKY, hKR,
    huniv, jms_not_adj_pq hno7, hY_indep, jms_isClique_jmsK hnb hno7,
    fun _ hy _ hr ↦ jms_not_adj_of_mem_jmsY_of_mem_jmsR hy hr,
    fun _ hr ↦ card_sdiff_jmsX_le_one_of_mem_jmsR hr⟩

end InitialStructure

/-! ### Warm-up theorem for fully graphic very simple regions (Section 2.2 `lemma*`) -/

section WarmUp

/-- Warm-up `lemma*` (Section 2.2): if `D ∈ verySimpleRegion n c₁ c₂`, `G` realizes
`perturbSeq D p q` with `G.neighborSet p = G.neighborSet q`, and `verySimpleRegion n c₁ c₂` is
fully graphic, then there exists a `7`-witness trail between `p` and `q` in `G`. -/
theorem exists_isWitnessTrail_seven_of_isFullyGraphic_verySimpleRegion {n c₁ c₂ : ℕ}
    {D : Fin n → ℕ} (hD : D ∈ verySimpleRegion n c₁ c₂) {p q : Fin n}
    {G : SimpleGraph (Fin n)} (hG : G ∈ realizations (perturbSeq D p q))
    (hnb : G.neighborSet p = G.neighborSet q)
    (hfg : IsFullyGraphic (verySimpleRegion n c₁ c₂)) :
    ∃ vs : List (Fin n), IsWitnessTrail G 7 p q vs := by
  by_contra hno7
  obtain ⟨_, hSY, _, hSR, _, _, _, _, _, _, hSK, hKY, hKR, huniv, _, hY_indep, hK_clique,
    hYR_nadj, hXr_le⟩ := jms_initial_structure hnb hno7
  let G' : SimpleGraph (Fin n) :=
    { Adj u v := G.Adj u v ∧ ¬ (u ∈ jmsR G p q ∧ v ∈ jmsR G p q)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun ⟨hv, hu⟩ ↦ h.2 ⟨hu, hv⟩⟩⟩
      loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ }
  have hhost : IsHostileConfiguration G' p q (jmsK G p) (jmsY G p ∪ jmsR G p q) ∅ := by
    rw [isHostileConfiguration_iff]
    refine ⟨hSK, Finset.disjoint_union_right.mpr ⟨hSY, hSR⟩, Finset.disjoint_empty_right _,
      Finset.disjoint_union_right.mpr ⟨hKY, hKR⟩, Finset.disjoint_empty_right _,
      Finset.disjoint_empty_right _, by simpa [Finset.union_assoc, jmsS] using huniv,
      fun a ha b hb hne ↦ ⟨hK_clique ha hb hne, fun ⟨haR, _⟩ ↦
        Finset.disjoint_left.mp hKR ha haR⟩,
      by simp, fun a ha b hb hne ⟨hab, hnotRR⟩ ↦ ?_, by simp, fun w hw ↦ ?_⟩
    · rcases Finset.mem_union.mp ha with haY | haR <;> rcases Finset.mem_union.mp hb with hbY | hbR
      · exact hY_indep haY hbY hne hab
      · exact hYR_nadj a haY b hbR hab
      · exact hYR_nadj b hbY a haR hab.symm
      · exact hnotRR ⟨haR, hbR⟩
    · exact Finset.mem_union_left _ (mem_jmsX_of_adj_or_adj hnb (hw.imp And.left And.left))
  let D' : Fin n → ℕ := fun v ↦ (G'.neighborSet v).ncard
  let D'' : Fin n → ℕ := depressSeq D' p q
  have hD'_notR : ∀ v, v ∉ jmsR G p q → D' v = perturbSeq D p q v := fun v hv ↦ by
    have hset : G'.neighborSet v = G.neighborSet v := by
      ext w; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun ⟨hvR, _⟩ ↦ hv hvR⟩⟩
    rw [show D' v = (G'.neighborSet v).ncard from rfl, hset, mem_realizations_iff.mp hG v]
  have hp_notR : p ∉ jmsR G p q := Finset.disjoint_left.mp hSR (mem_jmsS_iff.mpr (Or.inl rfl))
  have hq_notR : q ∉ jmsR G p q := Finset.disjoint_left.mp hSR (mem_jmsS_iff.mpr (Or.inr rfl))
  have ⟨hX_c₂, hX_two⟩ := card_jmsX_ge_of_verySimpleRegion hD hG
  rw [mem_verySimpleRegion_iff] at hD
  have hp1 : 1 ≤ D' p := by have := hD.1.pos p; rw [hD'_notR p hp_notR, perturbSeq_apply]; omega
  have hq1 : 1 ≤ D' q := by have := hD.1.pos q; rw [hD'_notR q hq_notR, perturbSeq_apply]; omega
  have hpq2 : p = q → 2 ≤ D' p := fun hpq ↦ by
    subst hpq; rw [hD'_notR p hp_notR, perturbSeq_apply_self]; omega
  have hG'_mem : G' ∈ realizations (perturbSeq D'' p q) := by
    rw [perturbSeq_depressSeq D' hp1 hq1 hpq2, mem_realizations_iff]; exact fun _ ↦ rfl
  have hnot_gr : ¬ IsGraphical D'' := not_isGraphical_of_isHostileConfiguration hG'_mem hhost
  have hD'_gr : IsGraphical D' :=
    nonempty_realizations_iff_isGraphical.mp ⟨G', mem_realizations_iff.mpr fun _ ↦ rfl⟩
  have heven_D'' : Even (∑ i, D'' i) := by
    obtain ⟨m, hm⟩ := hD'_gr.even_sum
    have hsum : ∑ i, D'' i + 2 = ∑ i, D' i := sum_depressSeq D' hp1 hq1 hpq2
    exact ⟨m - 1, by omega⟩
  have hD''_mem : D'' ∈ verySimpleRegion n c₁ c₂ := by
    rw [mem_verySimpleRegion_iff, isDegreeSeq_iff]
    have hall : ∀ v, (1 ≤ D'' v ∧ D'' v < n) ∧ (c₂ ≤ D'' v ∧ D'' v ≤ c₁) := fun v ↦ by
      by_cases hvR : v ∈ jmsR G p q
      · have hvp : v ≠ p := fun h ↦ hp_notR (h ▸ hvR)
        have hvq : v ≠ q := fun h ↦ hq_notR (h ▸ hvR)
        have hD''_eq : D'' v = D' v := by simp [D'', depressSeq_apply, hvp, hvq]
        have hle_G : D' v ≤ D v := by
          have hsub : G'.neighborSet v ⊆ G.neighborSet v := fun _ hw ↦ hw.1
          have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
          rwa [mem_realizations_iff.mp hG v, perturbSeq_apply_of_ne D hvp hvq] at hle
        have hge_X : (jmsX G p ∩ jmsX G v).card ≤ D' v := by
          have hsub : (↑(jmsX G p ∩ jmsX G v) : Set (Fin n)) ⊆ G'.neighborSet v := fun x hx ↦ by
            rw [Finset.mem_coe, Finset.mem_inter] at hx
            exact ⟨mem_jmsX_iff.mp hx.2, fun ⟨_, hxR⟩ ↦
              Finset.disjoint_left.mp hKR (mem_jmsK_iff.mpr (Or.inl hx.1)) hxR⟩
          have h := Set.ncard_le_ncard hsub (Set.toFinite _)
          rwa [Set.ncard_coe_finset] at h
        have hinter := Finset.card_inter_add_card_sdiff (jmsX G p) (jmsX G v)
        have hsdiff := hXr_le v hvR; have hvD1 := hD.1.lt v; have hvDc := (hD.2 v).2
        rw [hD''_eq]; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · have hD''_eq : D'' v = D v := by
          simp only [D'', depressSeq_apply, hD'_notR v hvR, perturbSeq_apply]; omega
        rw [hD''_eq]; exact ⟨⟨hD.1.pos v, hD.1.lt v⟩, hD.2 v⟩
    exact ⟨⟨fun v ↦ (hall v).1, heven_D''⟩, fun v ↦ (hall v).2⟩
  exact hnot_gr ((isFullyGraphic_iff _).mp hfg D'' hD''_mem)

end WarmUp

/-! ### Concrete `[Nontrivial]` witnesses -/

section Witnesses

private lemma ncard_neighborSet_eq_card_filter {n : ℕ} (G : SimpleGraph (Fin n))
    (r : Fin n → Fin n → Prop) [DecidableRel r] (hr : ∀ v w, G.Adj v w ↔ r v w) (v : Fin n) :
    (G.neighborSet v).ncard = (Finset.univ.filter (r v)).card := by
  rw [show G.neighborSet v = ↑(Finset.univ.filter (r v)) by ext; simp [mem_neighborSet, hr],
    Set.ncard_coe_finset]

private def hostileFin5Graph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun i j : Fin 5 ↦
    (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ (j = 3 ∨ j = 4))

private lemma isHostileConfiguration_hostileFin5Graph :
    IsHostileConfiguration hostileFin5Graph 0 1 {2} {3} {4} := by
  rw [isHostileConfiguration_iff]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    fun a ha b hb hne ↦ ?_, fun x hx r hr ↦ ?_, fun a ha b hb hne ↦ ?_,
    fun y hy r hr ↦ ?_, fun w hw ↦ ?_⟩
  · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    exact False.elim (hne (ha.trans hb.symm))
  · simp only [Finset.mem_singleton] at hx hr; subst hx hr
    rw [hostileFin5Graph, SimpleGraph.fromRel_adj]; decide
  · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    exact False.elim (hne (ha.trans hb.symm))
  · simp only [Finset.mem_singleton] at hy hr; subst hy hr
    rw [hostileFin5Graph, SimpleGraph.fromRel_adj]; decide
  · simp only [hostileFin5Graph, SimpleGraph.fromRel_adj] at hw; revert hw; fin_cases w <;> decide

/-- Concrete hostile configuration witness on `Fin 5` with all four parts `{0, 1}`, `{2}`, `{3}`,
`{4}` nonempty. -/
theorem isHostileConfiguration_fin5_witness :
    Nontrivial (Fin 5) ∧ ∃ G : SimpleGraph (Fin 5),
      IsHostileConfiguration G 0 1 {2} {3} {4} :=
  ⟨inferInstance, hostileFin5Graph, isHostileConfiguration_hostileFin5Graph⟩

/-- Concrete non-graphicality witness on `Fin 5` proved via
`not_isGraphical_of_isHostileConfiguration`. -/
theorem not_isGraphical_fin5_hostile_witness :
    Nontrivial (Fin 5) ∧ ¬ IsGraphical ![0, 0, 4, 1, 1] := by
  refine ⟨inferInstance, not_isGraphical_of_isHostileConfiguration ?_
    isHostileConfiguration_hostileFin5Graph⟩
  rw [mem_realizations_iff]; intro v
  rw [perturbSeq_apply,
    ncard_neighborSet_eq_card_filter hostileFin5Graph _ fun a b ↦ SimpleGraph.fromRel_adj _ a b]
  fin_cases v <;> decide

private def hostileFin6Graph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun i j : Fin 6 ↦ (i = 2 ∨ i = 3) ∧ i ≠ j

private lemma hostileFin6Graph_mem_realizations :
    hostileFin6Graph ∈ realizations (perturbSeq ![1, 1, 5, 5, 2, 2] 0 1) := by
  rw [mem_realizations_iff]; intro v
  rw [perturbSeq_apply,
    ncard_neighborSet_eq_card_filter hostileFin6Graph _ fun a b ↦ SimpleGraph.fromRel_adj _ a b]
  fin_cases v <;> decide

/-- Intended-domain witness on `Fin 6` where `D'' = ![1, 1, 5, 5, 2, 2]` belongs to
`simpleRegion 6 16 5 1`, `perturbSeq D'' 0 1` has a hostile realization with all four parts
`{0, 1}`, `{2, 3}`, `{4}`, `{5}` nonempty, and `D''` is not graphical. -/
theorem not_isGraphical_fin6_simpleRegion_hostile_witness :
    Nontrivial (Fin 6) ∧
      (![1, 1, 5, 5, 2, 2] : Fin 6 → ℕ) ∈ simpleRegion 6 16 5 1 ∧
      ¬ IsGraphical (![1, 1, 5, 5, 2, 2] : Fin 6 → ℕ) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [mem_simpleRegion_iff, isDegreeSeq_iff]
    exact ⟨⟨fun i ↦ by fin_cases i <;> decide, ⟨8, by decide⟩⟩,
      fun i ↦ by fin_cases i <;> decide, by decide⟩
  · have hhost : IsHostileConfiguration hostileFin6Graph 0 1 {2, 3} {4} {5} := by
      rw [isHostileConfiguration_iff]
      refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        fun a ha b hb hne ↦ ?_, fun x hx r hr ↦ ?_, fun a ha b hb hne ↦ ?_,
        fun y hy r hr ↦ ?_, fun w hw ↦ ?_⟩
      · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rw [hostileFin6Graph, SimpleGraph.fromRel_adj]; exact ⟨hne, Or.inl ⟨ha, hne⟩⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hr; subst hr
        have hne : x ≠ 5 := by rcases hx with rfl | rfl <;> decide
        rw [hostileFin6Graph, SimpleGraph.fromRel_adj]; exact ⟨hne, Or.inl ⟨hx, hne⟩⟩
      · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
        exact False.elim (hne (ha.trans hb.symm))
      · simp only [Finset.mem_singleton] at hy hr; subst hy hr
        rw [hostileFin6Graph, SimpleGraph.fromRel_adj]; decide
      · simp only [hostileFin6Graph, SimpleGraph.fromRel_adj] at hw
        revert hw; fin_cases w <;> decide
    exact not_isGraphical_of_isHostileConfiguration hostileFin6Graph_mem_realizations hhost

/-- Non-vacuity witness for `jms_initial_structure` on `Fin 6`: `hostileFin6Graph` has
`neighborSet 0 = neighborSet 1`, no `7`-witness trail between `0` and `1`, and a clique `jmsK` of
cardinality `≥ 2`. -/
theorem jms_initial_structure_fin6_witness :
    Nontrivial (Fin 6) ∧ ∃ G : SimpleGraph (Fin 6),
      G.neighborSet 0 = G.neighborSet 1 ∧
      (¬ ∃ vs : List (Fin 6), IsWitnessTrail G 7 0 1 vs) ∧
      2 ≤ (jmsX G 0).card ∧ G.IsClique (jmsK G 0 : Set (Fin 6)) := by
  have hnb : hostileFin6Graph.neighborSet 0 = hostileFin6Graph.neighborSet 1 := by
    ext v; simp only [mem_neighborSet, hostileFin6Graph, SimpleGraph.fromRel_adj]
    fin_cases v <;> decide
  have hno7 : ¬ ∃ vs : List (Fin 6), IsWitnessTrail hostileFin6Graph 7 0 1 vs := fun ⟨vs, hvs⟩ ↦
    not_isGraphical_fin6_simpleRegion_hostile_witness.2.2
      (nonempty_realizations_iff_isGraphical.mp
        ⟨_, flipTrail_mem_realizations_of_isWitnessTrail hostileFin6Graph_mem_realizations hvs⟩)
  have hge := (card_jmsX_ge not_isGraphical_fin6_simpleRegion_hostile_witness.2.1
    hostileFin6Graph_mem_realizations).2
  exact ⟨inferInstance, hostileFin6Graph, hnb, hno7, hge, jms_isClique_jmsK hnb hno7⟩

/-- Non-vacuity witness for `exists_isWitnessTrail_seven_of_isFullyGraphic_verySimpleRegion` on
`Fin 5`: `verySimpleRegion 5 2 2` is fully graphic, `K_{2,3}` realizes
`perturbSeq (fun _ : Fin 5 ↦ 2) 0 1` with `neighborSet 0 = neighborSet 1` (`0 ≠ 1`), and admits a
`7`-witness trail between `0` and `1`. -/
theorem exists_isWitnessTrail_seven_fin5_witness :
    Nontrivial (Fin 5) ∧ IsFullyGraphic (verySimpleRegion 5 2 2) ∧
      ∃ G : SimpleGraph (Fin 5), G ∈ realizations (perturbSeq (fun _ : Fin 5 ↦ 2) 0 1) ∧
        G.neighborSet 0 = G.neighborSet 1 ∧ ∃ vs : List (Fin 5), IsWitnessTrail G 7 0 1 vs := by
  have hD : (fun _ : Fin 5 ↦ 2) ∈ verySimpleRegion 5 2 2 :=
    (mem_verySimpleRegion_iff).mpr ⟨(isDegreeSeq_iff _).mpr ⟨fun _ ↦ by decide, ⟨5, by decide⟩⟩,
      fun _ ↦ by decide⟩
  have hfg : IsFullyGraphic (verySimpleRegion 5 2 2) := (isFullyGraphic_iff _).mpr fun d hd ↦ by
    have hd_eq : d = fun _ : Fin 5 ↦ 2 := funext fun i ↦ by
      have hb := (mem_verySimpleRegion_iff.mp hd).2 i; omega
    subst hd_eq
    refine nonempty_realizations_iff_isGraphical.mp ⟨SimpleGraph.fromRel fun i j : Fin 5 ↦
      j = i + 1, mem_realizations_iff.mpr fun v ↦ ?_⟩
    rw [ncard_neighborSet_eq_card_filter _ _ fun a b ↦ SimpleGraph.fromRel_adj _ a b]
    fin_cases v <;> decide
  let G : SimpleGraph (Fin 5) :=
    SimpleGraph.fromRel fun i j : Fin 5 ↦ (i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3 ∨ j = 4)
  have hG : G ∈ realizations (perturbSeq (fun _ : Fin 5 ↦ 2) 0 1) := by
    rw [mem_realizations_iff]; intro v
    rw [perturbSeq_apply,
      ncard_neighborSet_eq_card_filter G _ fun a b ↦ SimpleGraph.fromRel_adj _ a b]
    fin_cases v <;> decide
  have hnb : G.neighborSet 0 = G.neighborSet 1 := by
    ext v; simp only [mem_neighborSet, G, SimpleGraph.fromRel_adj]; fin_cases v <;> decide
  exact ⟨inferInstance, hfg, G, hG, hnb,
    exists_isWitnessTrail_seven_of_isFullyGraphic_verySimpleRegion hD hG hnb hfg⟩

end Witnesses

end Papers.arxiv_2511_13564
