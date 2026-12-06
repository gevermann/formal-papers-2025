module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imran Allie, Brandon du Preez, Dean Reagon,
   Adriana Roux, "Bounds on the propagation radius in power domination", arXiv:2510.02211v2,
   https://arxiv.org/abs/2510.02211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02211.ForcingReversals
public import Papers.arxiv_2510_02211.SplitGraphs

/-!
# Sharpness Family $S(p, g)$ for Split Graphs

Construction and verification of the split-graph sharpness family $S(p, g)$ attaining equality in
the split-graph upper bound $\mathrm{rad}_p(G) \le (n - 3\gamma_p(G))/2 + 1$ for every combination
of positive integers $p = \mathrm{rad}_p \ge 1$ and $g = \gamma_p \ge 1$, formalizing the
sharpness construction and Figure 9 of Section 6 in Imran Allie,
Brandon du Preez, Dean Reagon, and Adriana Roux, *Bounds on the propagation radius in power
domination* (`arXiv:2510.02211v2`).

## Main declarations

- `Papers.arxiv_2510_02211.SplitSharpVertex`, `Papers.arxiv_2510_02211.splitSharpAdj`,
  `Papers.arxiv_2510_02211.splitSharpGraph`, `Papers.arxiv_2510_02211.splitSharpClique`,
  `Papers.arxiv_2510_02211.splitSharpIndep`, `Papers.arxiv_2510_02211.splitSharpOptSet`,
  `Papers.arxiv_2510_02211.card_splitSharpVertex`,
  `Papers.arxiv_2510_02211.connected_splitSharpGraph`,
  `Papers.arxiv_2510_02211.isSplitPartition_splitSharpGraph`,
  `Papers.arxiv_2510_02211.isSplit_splitSharpGraph`,
  `Papers.arxiv_2510_02211.cliqueNum_splitSharpGraph`,
  `Papers.arxiv_2510_02211.powerDominationNumber_splitSharpGraph`,
  `Papers.arxiv_2510_02211.propagationRadius_splitSharpGraph`,
  `Papers.arxiv_2510_02211.splitSharpGraph_attains_split_bound`.

## Source correspondence

- **Figure 9** (`Bounds_on_the_propagation_radius_in_power_domination_v2.tex:1024–1066`) and
  sharpness of **Theorem 6.4**
  (`Bounds_on_the_propagation_radius_in_power_domination_v2.tex:1068–1073`):
  `Papers.arxiv_2510_02211.SplitSharpVertex`, `Papers.arxiv_2510_02211.splitSharpAdj`,
  `Papers.arxiv_2510_02211.splitSharpGraph`, `Papers.arxiv_2510_02211.splitSharpClique`,
  `Papers.arxiv_2510_02211.splitSharpIndep`, `Papers.arxiv_2510_02211.card_splitSharpVertex`,
  `Papers.arxiv_2510_02211.connected_splitSharpGraph`,
  `Papers.arxiv_2510_02211.isSplitPartition_splitSharpGraph`,
  `Papers.arxiv_2510_02211.cliqueNum_splitSharpGraph`,
  `Papers.arxiv_2510_02211.powerDominationNumber_splitSharpGraph`,
  `Papers.arxiv_2510_02211.propagationRadius_splitSharpGraph`,
  `Papers.arxiv_2510_02211.splitSharpGraph_attains_split_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_02211

open SimpleGraph

section SplitSharpness

/-- Vertex carrier `(Fin g ⊕ Fin (p - 1)) ⊕ (Fin g ⊕ Fin g ⊕ Fin (p - 1))` of the split
sharpness graph $S(p, g)$, where `.inl (.inl i)` represents $s_{i+1}$, `.inl (.inr j)` represents
$t_{j+1}$, `.inr (.inl i)` represents $x_{i+1}$, `.inr (.inr (.inl i))` represents $y_{i+1}$, and
`.inr (.inr (.inr j))` represents $z_{j+1}$. -/
abbrev SplitSharpVertex (p g : ℕ) : Type :=
  (Fin g ⊕ Fin (p - 1)) ⊕ (Fin g ⊕ Fin g ⊕ Fin (p - 1))

private def sVert {p g : ℕ} (i : Fin g) : SplitSharpVertex p g := .inl (.inl i)
private def tVert {p g : ℕ} (j : Fin (p - 1)) : SplitSharpVertex p g := .inl (.inr j)
private def xVert {p g : ℕ} (i : Fin g) : SplitSharpVertex p g := .inr (.inl i)
private def yVert {p g : ℕ} (i : Fin g) : SplitSharpVertex p g := .inr (.inr (.inl i))
private def zVert {p g : ℕ} (j : Fin (p - 1)) : SplitSharpVertex p g := .inr (.inr (.inr j))

/-- Adjacency predicate for the split sharpness graph $S(p, g)$: $S \cup T$ forms a clique,
$s_i$ is adjacent to $x_i$ and $y_i$ for $1 \le i \le g$, and $z_j$ is adjacent to $t_j$
(for $1 \le j \le p - 1$) and to $t_{j-1}$ (for $2 \le j \le p - 1$). -/
def splitSharpAdj (p g : ℕ) (u v : SplitSharpVertex p g) : Prop :=
  match u, v with
  | .inl a, .inl b => a ≠ b
  | .inl (.inl i), .inr (.inl i') => i = i'
  | .inr (.inl i'), .inl (.inl i) => i = i'
  | .inl (.inl i), .inr (.inr (.inl i')) => i = i'
  | .inr (.inr (.inl i')), .inl (.inl i) => i = i'
  | .inl (.inr j), .inr (.inr (.inr j')) => j = j' ∨ j.1 + 1 = j'.1
  | .inr (.inr (.inr j')), .inl (.inr j) => j = j' ∨ j.1 + 1 = j'.1
  | _, _ => False

lemma splitSharpAdj_def (p g : ℕ) (u v : SplitSharpVertex p g) :
    splitSharpAdj p g u v =
      match u, v with
      | .inl a, .inl b => a ≠ b
      | .inl (.inl i), .inr (.inl i') => i = i'
      | .inr (.inl i'), .inl (.inl i) => i = i'
      | .inl (.inl i), .inr (.inr (.inl i')) => i = i'
      | .inr (.inr (.inl i')), .inl (.inl i) => i = i'
      | .inl (.inr j), .inr (.inr (.inr j')) => j = j' ∨ j.1 + 1 = j'.1
      | .inr (.inr (.inr j')), .inl (.inr j) => j = j' ∨ j.1 + 1 = j'.1
      | _, _ => False := by rfl

lemma splitSharpAdj_symm {p g : ℕ} {u v : SplitSharpVertex p g}
    (h : splitSharpAdj p g u v) : splitSharpAdj p g v u := by
  rcases u with (i | j) | (i | i | j) <;> rcases v with (i' | j') | (i' | i' | j') <;>
    simp only [splitSharpAdj] at h ⊢
  all_goals first | exact h.symm | exact h

lemma splitSharpAdj_irrefl {p g : ℕ} (u : SplitSharpVertex p g) :
    ¬ splitSharpAdj p g u u := by
  rcases u with (i | j) | (i | i | j) <;> simp [splitSharpAdj]

/-- The split sharpness graph $S(p, g)$ on `SplitSharpVertex p g`. -/
def splitSharpGraph (p g : ℕ) : SimpleGraph (SplitSharpVertex p g) where
  Adj := splitSharpAdj p g
  symm := ⟨fun _ _ h ↦ splitSharpAdj_symm h⟩
  loopless := ⟨fun u h ↦ splitSharpAdj_irrefl u h⟩

lemma splitSharpGraph_def (p g : ℕ) : (splitSharpGraph p g).Adj = splitSharpAdj p g := by rfl

@[simp, grind =]
lemma splitSharpGraph_adj {p g : ℕ} (u v : SplitSharpVertex p g) :
    (splitSharpGraph p g).Adj u v ↔ splitSharpAdj p g u v := Iff.rfl

/-- The clique part $C = S \cup T = \mathrm{Sum.inl} '' \mathrm{univ}$ of `splitSharpGraph p g`. -/
def splitSharpClique (p g : ℕ) : Set (SplitSharpVertex p g) := Sum.inl '' Set.univ

lemma splitSharpClique_def (p g : ℕ) :
    splitSharpClique p g = Sum.inl '' Set.univ := by rfl

@[simp, grind =]
lemma mem_splitSharpClique {p g : ℕ} (v : SplitSharpVertex p g) :
    v ∈ splitSharpClique p g ↔ ∃ a, Sum.inl a = v := by
  simp [splitSharpClique]

/-- The independent part $I = X \cup Y \cup Z = \mathrm{Sum.inr} '' \mathrm{univ}$ of
`splitSharpGraph p g`. -/
def splitSharpIndep (p g : ℕ) : Set (SplitSharpVertex p g) := Sum.inr '' Set.univ

lemma splitSharpIndep_def (p g : ℕ) :
    splitSharpIndep p g = Sum.inr '' Set.univ := by rfl

@[simp, grind =]
lemma mem_splitSharpIndep {p g : ℕ} (v : SplitSharpVertex p g) :
    v ∈ splitSharpIndep p g ↔ ∃ b, Sum.inr b = v := by
  simp [splitSharpIndep]

/-- The canonical optimal power dominating set $S = \{s_1, \dots, s_g\}$ of `splitSharpGraph p g`.
-/
def splitSharpOptSet (p g : ℕ) : Set (SplitSharpVertex p g) :=
  Set.range fun i : Fin g ↦ .inl (.inl i)

lemma splitSharpOptSet_def (p g : ℕ) :
    splitSharpOptSet p g = Set.range fun i : Fin g ↦ .inl (.inl i) := by rfl

@[simp, grind =]
lemma mem_splitSharpOptSet {p g : ℕ} (v : SplitSharpVertex p g) :
    v ∈ splitSharpOptSet p g ↔ ∃ i : Fin g, Sum.inl (.inl i) = v := Iff.rfl

/-- For every `1 ≤ p` and `g : ℕ`, `splitSharpGraph p g` has order `3 * g + 2 * p - 2`. -/
theorem card_splitSharpVertex {p g : ℕ} (hp : 1 ≤ p) :
    Fintype.card (SplitSharpVertex p g) = 3 * g + 2 * p - 2 := by
  simp only [SplitSharpVertex, Fintype.card_sum, Fintype.card_fin]
  omega

/-- `(splitSharpClique p g, splitSharpIndep p g)` is a split partition of `splitSharpGraph p g`.
-/
theorem isSplitPartition_splitSharpGraph (p g : ℕ) :
    (splitSharpGraph p g).IsSplitPartition (splitSharpClique p g) (splitSharpIndep p g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Set.disjoint_left.mpr fun v hvC hvI ↦ ?_
    obtain ⟨a, rfl⟩ := (mem_splitSharpClique v).mp hvC
    obtain ⟨b, hb⟩ := (mem_splitSharpIndep (Sum.inl a)).mp hvI
    cases hb
  · ext v; rcases v with a | b <;> simp
  · intro u hu v hv hne
    obtain ⟨a, rfl⟩ := (mem_splitSharpClique u).mp hu
    obtain ⟨b, rfl⟩ := (mem_splitSharpClique v).mp hv
    exact fun hab ↦ hne (congrArg Sum.inl hab)
  · intro u hu v hv _ hadj
    obtain ⟨a, rfl⟩ := (mem_splitSharpIndep u).mp hu
    obtain ⟨b, rfl⟩ := (mem_splitSharpIndep v).mp hv
    rcases a with i | i | j <;> rcases b with i' | i' | j' <;> simp [splitSharpAdj] at hadj

/-- `splitSharpGraph p g` is a split graph for all `p, g : ℕ`. -/
theorem isSplit_splitSharpGraph (p g : ℕ) : (splitSharpGraph p g).IsSplit :=
  ⟨splitSharpClique p g, splitSharpIndep p g, isSplitPartition_splitSharpGraph p g⟩

/-- For `1 ≤ g`, `splitSharpClique p g` is nonempty. -/
theorem nonempty_splitSharpClique {p g : ℕ} (hg : 1 ≤ g) : (splitSharpClique p g).Nonempty :=
  ⟨sVert ⟨0, hg⟩, ⟨.inl ⟨0, hg⟩, Set.mem_univ _, rfl⟩⟩

/-- For `1 ≤ g`, `splitSharpIndep p g` is nonempty. -/
theorem nonempty_splitSharpIndep {p g : ℕ} (hg : 1 ≤ g) : (splitSharpIndep p g).Nonempty :=
  ⟨xVert ⟨0, hg⟩, ⟨.inl ⟨0, hg⟩, Set.mem_univ _, rfl⟩⟩

/-- For `1 ≤ g`, `splitSharpGraph p g` is connected. -/
theorem connected_splitSharpGraph {p g : ℕ} (hg : 1 ≤ g) :
    (splitSharpGraph p g).Connected := by
  let s₀ : SplitSharpVertex p g := sVert ⟨0, hg⟩
  have : Nonempty (SplitSharpVertex p g) := ⟨s₀⟩
  have hreach : ∀ v : SplitSharpVertex p g, (splitSharpGraph p g).Reachable s₀ v := fun v ↦ by
    rcases v with (i | j) | (i | i | j)
    · by_cases hi : i = ⟨0, hg⟩
      · exact hi ▸ Reachable.rfl
      · exact Adj.reachable (by simp [s₀, sVert, splitSharpAdj, Ne.symm hi])
    · exact Adj.reachable (by simp [s₀, sVert, splitSharpAdj])
    · have hs : (splitSharpGraph p g).Reachable s₀ (sVert i) := by
        by_cases hi : i = ⟨0, hg⟩
        · exact hi ▸ Reachable.rfl
        · exact Adj.reachable (by simp [s₀, sVert, splitSharpAdj, Ne.symm hi])
      exact hs.trans (Adj.reachable (by simp [sVert, splitSharpAdj]))
    · have hs : (splitSharpGraph p g).Reachable s₀ (sVert i) := by
        by_cases hi : i = ⟨0, hg⟩
        · exact hi ▸ Reachable.rfl
        · exact Adj.reachable (by simp [s₀, sVert, splitSharpAdj, Ne.symm hi])
      exact hs.trans (Adj.reachable (by simp [sVert, splitSharpAdj]))
    · have ht : (splitSharpGraph p g).Reachable s₀ (tVert j) :=
        Adj.reachable (by simp [s₀, sVert, tVert, splitSharpAdj])
      exact ht.trans (Adj.reachable (by simp [tVert, splitSharpAdj]))
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- For `1 ≤ p`, the clique part `splitSharpClique p g` has cardinality `g + p - 1`. -/
theorem ncard_splitSharpClique {p g : ℕ} (hp : 1 ≤ p) :
    (splitSharpClique p g).ncard = g + p - 1 := by
  rw [splitSharpClique_def, Set.image_univ, Set.ncard_range_of_injective Sum.inl_injective,
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

/-- For `1 ≤ p`, `1 ≤ g`, and `3 ≤ p + g`, the clique number of `splitSharpGraph p g` equals
`g + p - 1 = (splitSharpClique p g).ncard`. -/
theorem cliqueNum_splitSharpGraph {p g : ℕ} (hp : 1 ≤ p) (hg : 1 ≤ g) (hpg : 3 ≤ p + g) :
    (splitSharpGraph p g).cliqueNum = g + p - 1 := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨K, hK⟩ := (splitSharpGraph p g).exists_isNClique_cliqueNum
    rw [← hK.card_eq]
    by_cases hI : ∃ w ∈ K, w ∈ splitSharpIndep p g
    · obtain ⟨w, hwK, hwI⟩ := hI
      have hsub : (K.erase w : Set (SplitSharpVertex p g)) ⊆
          (splitSharpGraph p g).neighborSet w := by
        intro u hu
        obtain ⟨huw, huK⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hu)
        exact hK.isClique hwK huK huw.symm
      have hw_deg : ((splitSharpGraph p g).neighborSet w).ncard ≤ g + p - 2 := by
        obtain ⟨b, rfl⟩ := (mem_splitSharpIndep w).mp hwI
        rcases b with i | i | j
        · have hN : (splitSharpGraph p g).neighborSet (.inr (.inl i)) = {sVert i} := by
            ext u; rcases u with (i' | j') | (i' | i' | j') <;>
              simp [sVert, splitSharpAdj, eq_comm]
          rw [hN, Set.ncard_singleton]; omega
        · have hN : (splitSharpGraph p g).neighborSet (.inr (.inr (.inl i))) = {sVert i} := by
            ext u; rcases u with (i' | j') | (i' | i' | j') <;>
              simp [sVert, splitSharpAdj, eq_comm]
          rw [hN, Set.ncard_singleton]; omega
        · by_cases hj0 : j.1 = 0
          · have hN : (splitSharpGraph p g).neighborSet (.inr (.inr (.inr j))) = {tVert j} := by
              ext u; rcases u with (i' | j') | (i' | i' | j')
              · simp [tVert, splitSharpAdj]
              · simp only [mem_neighborSet, splitSharpGraph_adj, splitSharpAdj, tVert,
                  Set.mem_singleton_iff, Sum.inl.injEq, Sum.inr.injEq]
                exact ⟨fun h ↦ h.elim id fun h1 ↦ by omega, fun h ↦ Or.inl h⟩
              · simp [tVert, splitSharpAdj]
              · simp [tVert, splitSharpAdj]
              · simp [tVert, splitSharpAdj]
            rw [hN, Set.ncard_singleton]; omega
          · have hj1_lt : j.1 - 1 < p - 1 := by omega
            have hN : (splitSharpGraph p g).neighborSet (.inr (.inr (.inr j))) =
                {tVert j, tVert ⟨j.1 - 1, hj1_lt⟩} := by
              ext u; rcases u with (i' | j') | (i' | i' | j')
              · simp [tVert, splitSharpAdj]
              · simp only [mem_neighborSet, splitSharpGraph_adj, splitSharpAdj, tVert,
                  Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, Sum.inr.injEq,
                  Fin.ext_iff]
                constructor
                · rintro (h | h)
                  · exact Or.inl h
                  · exact Or.inr (by omega)
                · rintro (h | h)
                  · exact Or.inl h
                  · exact Or.inr (by omega)
              · simp [tVert, splitSharpAdj]
              · simp [tVert, splitSharpAdj]
              · simp [tVert, splitSharpAdj]
            have hle2 : ((splitSharpGraph p g).neighborSet (.inr (.inr (.inr j)))).ncard ≤ 2 := by
              rw [hN]; exact (Set.ncard_insert_le _ _).trans (by simp)
            have hp3 : 3 ≤ p := by omega
            omega
      have herase : ((K.erase w : Finset _) : Set (SplitSharpVertex p g)).ncard ≤ g + p - 2 :=
        (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hw_deg
      rw [Set.ncard_coe_finset, Finset.card_erase_of_mem hwK] at herase
      have hk_pos : 1 ≤ K.card := Finset.card_pos.mpr ⟨w, hwK⟩
      omega
    · push Not at hI
      have hsubC : (K : Set (SplitSharpVertex p g)) ⊆ splitSharpClique p g := fun u hu ↦
        ((isSplitPartition_splitSharpGraph p g).mem_or_mem u).resolve_right (hI u hu)
      have hle := Set.ncard_le_ncard hsubC (Set.toFinite _)
      rw [Set.ncard_coe_finset, ncard_splitSharpClique hp] at hle
      exact hle
  · have hCfin := Set.toFinite (splitSharpClique p g)
    have hcl : (splitSharpGraph p g).IsClique (hCfin.toFinset : Set (SplitSharpVertex p g)) := by
      rw [Set.Finite.coe_toFinset]
      exact (isSplitPartition_splitSharpGraph p g).isClique
    have hle := hcl.card_le_cliqueNum
    rw [← Set.ncard_eq_toFinset_card _ hCfin, ncard_splitSharpClique hp] at hle
    exact hle

/-- The set of vertices monitored after `m` propagation steps from `splitSharpOptSet p g`:
all vertices except $z_j$ with $j + m < p - 1$ (propagation proceeds backward from $z_{p-1}$
down to $z_1$, forced by $t_{p-1}, \dots, t_1$ in turn). -/
private def splitSharpFilter (p g : ℕ) (m : ℕ) : Set (SplitSharpVertex p g) :=
  {v | ∀ j : Fin (p - 1), v = zVert j → p - 1 ≤ j.1 + m}

private lemma powerDomSeq_splitSharpOptSet_one {p g : ℕ} (hg : 1 ≤ g) :
    powerDomSeq (splitSharpGraph p g) (splitSharpOptSet p g) 1 = splitSharpFilter p g 0 := by
  rw [powerDomSeq_one]
  ext v; rcases v with (i | j) | (i | i | j)
  · simp [splitSharpOptSet, splitSharpFilter, zVert, mem_setClosedNeighborSet]
  · refine ⟨fun _ ↦ by simp [splitSharpFilter, zVert], fun _ ↦ ?_⟩
    exact ((splitSharpGraph p g).mem_setClosedNeighborSet _ _).mpr
      (Or.inr ⟨sVert ⟨0, hg⟩, ⟨⟨0, hg⟩, rfl⟩, by simp [sVert, splitSharpAdj]⟩)
  · refine ⟨fun _ ↦ by simp [splitSharpFilter, zVert], fun _ ↦ ?_⟩
    exact ((splitSharpGraph p g).mem_setClosedNeighborSet _ _).mpr
      (Or.inr ⟨sVert i, ⟨i, rfl⟩, by simp [sVert, splitSharpAdj]⟩)
  · refine ⟨fun _ ↦ by simp [splitSharpFilter, zVert], fun _ ↦ ?_⟩
    exact ((splitSharpGraph p g).mem_setClosedNeighborSet _ _).mpr
      (Or.inr ⟨sVert i, ⟨i, rfl⟩, by simp [sVert, splitSharpAdj]⟩)
  · simp only [mem_setClosedNeighborSet, splitSharpOptSet, Set.mem_range, splitSharpGraph_adj,
      splitSharpFilter, zVert, Set.mem_ofPred_eq, Nat.add_zero]
    refine ⟨fun h ↦ ?_, fun h ↦ absurd (h j rfl) (not_le.mpr j.2)⟩
    rcases h with ⟨i, hi⟩ | ⟨_, ⟨i, rfl⟩, hadj⟩
    · cases hi
    · simp [splitSharpAdj] at hadj

private lemma zeroForcingStep_splitSharpFilter (p g m : ℕ) :
    (splitSharpGraph p g).zeroForcingStep (splitSharpFilter p g m) =
      splitSharpFilter p g (m + 1) := by
  ext v; simp only [mem_zeroForcingStep, splitSharpFilter, Set.mem_ofPred_eq]
  rcases v with (i | j) | (i | i | j)
  · simp [zVert]
  · simp [zVert]
  · simp [zVert]
  · simp [zVert]
  · have hiff : ∀ k, (∀ j' : Fin (p - 1), zVert (p := p) (g := g) j = zVert j' →
        p - 1 ≤ j'.1 + k) ↔ p - 1 ≤ j.1 + k := fun k ↦
      ⟨fun h ↦ h j rfl, fun h j' hj' ↦ by
        have : j = j' := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hj'))
        exact this ▸ h⟩
    change (∀ j' : Fin (p - 1), zVert (p := p) (g := g) j = zVert j' → p - 1 ≤ j'.1 + m) ∨ _ ↔
      (∀ j' : Fin (p - 1), zVert (p := p) (g := g) j = zVert j' → p - 1 ≤ j'.1 + (m + 1))
    rw [hiff m, hiff (m + 1)]
    refine ⟨fun h ↦ h.elim (fun hm ↦ by omega) fun ⟨u, _, hvn, huv, huniq⟩ ↦ ?_, fun hle ↦ ?_⟩
    · rcases u with (i | k) | (i | i | k) <;>
        simp only [splitSharpGraph_adj, splitSharpAdj] at huv
      rcases huv with rfl | hk1
      · by_contra hlt; push Not at hlt
        have hk1_lt : k.1 + 1 < p - 1 := by omega
        let j1 : Fin (p - 1) := ⟨k.1 + 1, hk1_lt⟩
        have heq : zVert j1 = zVert k := huniq (zVert j1)
          (by simp [zVert, splitSharpAdj, j1])
          (fun hm ↦ by have h1 : p - 1 ≤ k.1 + 1 + m := hm j1 rfl; omega)
        have : j1 = k := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj heq))
        have : k.1 + 1 = k.1 := congrArg Fin.val this
        omega
      · exfalso
        have hk_not : ¬ (∀ j' : Fin (p - 1), zVert (p := p) (g := g) k = zVert j' →
            p - 1 ≤ j'.1 + m) := by
          intro hm
          have h1 := hm k rfl
          have h2 : ¬ (p - 1 ≤ j.1 + m) := fun hjm ↦ hvn ((hiff m).mpr hjm)
          omega
        have heq : zVert k = zVert j := huniq (zVert k)
          (by simp [zVert, splitSharpAdj]) hk_not
        have : k = j := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj heq))
        have : k.1 = j.1 := congrArg Fin.val this
        omega
    · by_cases hjm : p - 1 ≤ j.1 + m
      · exact Or.inl hjm
      · refine Or.inr ⟨tVert j, (fun j' hj' ↦ by cases hj'), fun hall ↦ hjm ((hiff m).mp hall),
          (by simp [tVert, splitSharpAdj]), fun w hw hwn ↦ ?_⟩
        rcases w with (i | k) | (i | i | k) <;>
          simp only [splitSharpGraph_adj, tVert, splitSharpAdj] at hw
        · exact absurd (fun j' hj' ↦ by cases hj') hwn
        · exact absurd (fun j' hj' ↦ by cases hj') hwn
        · rcases hw with rfl | hjk
          · rfl
          · exfalso; apply hwn; intro j' hj'
            have : k = j' := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hj'))
            omega

private lemma powerDomSeq_splitSharpOptSet_succ {p g : ℕ} (hg : 1 ≤ g) (m : ℕ) :
    powerDomSeq (splitSharpGraph p g) (splitSharpOptSet p g) (m + 1) =
      splitSharpFilter p g m := by
  induction m with
  | zero => exact powerDomSeq_splitSharpOptSet_one hg
  | succ m ih => rw [powerDomSeq_succ_succ, ih, zeroForcingStep_splitSharpFilter]

/-- For `1 ≤ p` and `1 ≤ g`, `splitSharpOptSet p g` is a power dominating set of
`splitSharpGraph p g`. -/
theorem isPowerDominatingSet_splitSharpOptSet {p g : ℕ} (hp : 1 ≤ p) (hg : 1 ≤ g) :
    IsPowerDominatingSet (splitSharpGraph p g) (splitSharpOptSet p g) := by
  have hp_eq : (p - 1) + 1 = p := Nat.sub_add_cancel hp
  have hPp : powerDomSeq (splitSharpGraph p g) (splitSharpOptSet p g) p = Set.univ := by
    rw [← hp_eq, powerDomSeq_splitSharpOptSet_succ hg (p - 1)]
    refine Set.eq_univ_of_forall fun v j _ ↦ ?_
    omega
  exact Set.eq_univ_of_univ_subset
    (hPp ▸ powerDomSeq_subset_powerDomClosure (splitSharpGraph p g) (splitSharpOptSet p g) p)

/-- The canonical set `splitSharpOptSet p g` has cardinality `g`. -/
theorem ncard_splitSharpOptSet (p g : ℕ) : (splitSharpOptSet p g).ncard = g := by
  rw [splitSharpOptSet_def, Set.ncard_range_of_injective
    (fun i j h ↦ Sum.inl.inj (Sum.inl.inj h)), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For `1 ≤ p` and `1 ≤ g`, `splitSharpGraph p g` has power domination number `g`. -/
theorem powerDominationNumber_splitSharpGraph {p g : ℕ} (hp : 1 ≤ p) (hg : 1 ≤ g) :
    powerDominationNumber (splitSharpGraph p g) = g := by
  refine le_antisymm ?_ (le_powerDominationNumber_iff.mpr fun S hS ↦ ?_)
  · exact (powerDominationNumber_le_of_isPowerDominatingSet
      (isPowerDominatingSet_splitSharpOptSet hp hg)).trans_eq (ncard_splitSharpOptSet p g)
  · let proj : SplitSharpVertex p g → Option (Fin g)
      | .inl (.inl i) => some i
      | .inr (.inl i) => some i
      | .inr (.inr (.inl i)) => some i
      | _ => none
    have hsub : (Set.range Option.some : Set (Option (Fin g))) ⊆ proj '' S := by
      rintro _ ⟨i, rfl⟩
      have htwin : (splitSharpGraph p g).neighborSet (xVert i) \ {yVert i} =
          (splitSharpGraph p g).neighborSet (yVert i) \ {xVert i} := by
        ext u; rcases u with (i' | j') | (i' | i' | j') <;>
          simp [xVert, yVert, splitSharpAdj]
      obtain ⟨w, hwNS, hwxy⟩ := IsPowerDominatingSet.setClosedNeighborSet_inter_pair_nonempty hS
        (by simp [xVert, yVert]) htwin
      rcases ((splitSharpGraph p g).mem_setClosedNeighborSet S w).mp hwNS with hwS | ⟨z, hzS, hzw⟩
      · refine ⟨w, hwS, ?_⟩
        rcases hwxy with rfl | rfl <;> rfl
      · refine ⟨z, hzS, ?_⟩
        rcases hwxy with rfl | rfl <;>
          rcases z with (i' | j') | (i' | i' | j') <;>
          simp only [splitSharpGraph_adj, xVert, yVert, splitSharpAdj] at hzw <;>
          (subst hzw; rfl)
    have hcard : (Set.range (Option.some : Fin g → Option (Fin g))).ncard = g := by
      rw [Set.ncard_range_of_injective (Option.some_injective _), Nat.card_eq_fintype_card,
        Fintype.card_fin]
    exact hcard.symm.le.trans ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (Set.ncard_image_le (Set.toFinite S)))

/-- `splitSharpOptSet p g` is a minimum power dominating set of `splitSharpGraph p g`. -/
theorem isMinimumPowerDominatingSet_splitSharpOptSet {p g : ℕ} (hp : 1 ≤ p) (hg : 1 ≤ g) :
    IsMinimumPowerDominatingSet (splitSharpGraph p g) (splitSharpOptSet p g) :=
  ⟨isPowerDominatingSet_splitSharpOptSet hp hg,
    (ncard_splitSharpOptSet p g).trans (powerDominationNumber_splitSharpGraph hp hg).symm⟩

/-- For `1 ≤ p` and `1 ≤ g`, `splitSharpGraph p g` has propagation radius `p`. -/
theorem propagationRadius_splitSharpGraph {p g : ℕ} (hp : 1 ≤ p) (hg : 1 ≤ g) :
    propagationRadius (splitSharpGraph p g) = p := by
  refine le_antisymm ?_ ?_
  · have hmin := isMinimumPowerDominatingSet_splitSharpOptSet hp hg
    have hp_eq : (p - 1) + 1 = p := Nat.sub_add_cancel hp
    have hPp : powerDomSeq (splitSharpGraph p g) (splitSharpOptSet p g) p = Set.univ := by
      rw [← hp_eq, powerDomSeq_splitSharpOptSet_succ hg (p - 1)]
      refine Set.eq_univ_of_forall fun v j _ ↦ ?_
      omega
    exact (propagationRadius_le_propagationRadiusOf hmin).trans
      ((propagationRadiusOf_le_iff hmin.1 hp).mpr hPp)
  · by_cases hp1 : p = 1
    · rw [hp1]; exact one_le_propagationRadius (splitSharpGraph 1 g)
    · rw [le_propagationRadius_iff]
      intro S ⟨hPDS, hcard⟩
      rw [powerDominationNumber_splitSharpGraph hp hg] at hcard
      let triple (i : Fin g) : Set (SplitSharpVertex p g) := {sVert i, xVert i, yVert i}
      have htriple_ne : ∀ i : Fin g, (S ∩ triple i).Nonempty := fun i ↦ by
        have htwin : (splitSharpGraph p g).neighborSet (xVert i) \ {yVert i} =
            (splitSharpGraph p g).neighborSet (yVert i) \ {xVert i} := by
          ext u; rcases u with (i' | j') | (i' | i' | j') <;>
            simp [xVert, yVert, splitSharpAdj]
        obtain ⟨w, hwNS, hwxy⟩ := IsPowerDominatingSet.setClosedNeighborSet_inter_pair_nonempty
          hPDS (by simp [xVert, yVert]) htwin
        rcases ((splitSharpGraph p g).mem_setClosedNeighborSet S w).mp hwNS with
          hwS | ⟨z, hzS, hzw⟩
        · refine ⟨w, hwS, ?_⟩
          rcases hwxy with rfl | rfl <;> simp [triple]
        · refine ⟨z, hzS, ?_⟩
          rcases hwxy with rfl | rfl <;>
            rcases z with (i' | j') | (i' | i' | j') <;>
            simp only [splitSharpGraph_adj, xVert, yVert, splitSharpAdj] at hzw <;>
            (subst hzw; simp [triple, sVert])
      have hdisj : ((Finset.univ : Finset (Fin g)) : Set (Fin g)).PairwiseDisjoint
          (fun i ↦ S ∩ triple i) := by
        intro i _ j _ hij
        refine Set.disjoint_left.mpr fun v ⟨_, hvi⟩ ⟨_, hvj⟩ ↦ ?_
        rcases hvi with rfl | rfl | rfl <;> rcases hvj with h | h | h <;>
          simp only [sVert, xVert, yVert, Set.mem_singleton_iff, reduceCtorEq, Sum.inl.injEq,
            Sum.inr.injEq] at h <;>
          exact hij h
      have hU_sub : (⋃ i ∈ (Finset.univ : Finset (Fin g)), S ∩ triple i) ⊆ S :=
        Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left
      have hU_card : g ≤ (⋃ i ∈ (Finset.univ : Finset (Fin g)), S ∩ triple i).ncard := by
        rw [ncard_biUnion_finset (Finset.univ : Finset (Fin g)) _ hdisj fun _ _ ↦ Set.toFinite _]
        calc g = ∑ _ ∈ (Finset.univ : Finset (Fin g)), 1 := by simp
          _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin g)), (S ∩ triple i).ncard :=
              Finset.sum_le_sum fun i _ ↦ (Set.ncard_pos (Set.toFinite _)).mpr (htriple_ne i)
      have hU_eq : (⋃ i ∈ (Finset.univ : Finset (Fin g)), S ∩ triple i) = S :=
        Set.eq_of_subset_of_ncard_le hU_sub (hcard.symm ▸ hU_card) (Set.toFinite S)
      have hP1 : powerDomSeq (splitSharpGraph p g) S 1 ⊆ splitSharpFilter p g 0 := by
        rw [powerDomSeq_one]
        intro v hv j hj
        subst hj
        rcases ((splitSharpGraph p g).mem_setClosedNeighborSet S (zVert j)).mp hv with
          hzS | ⟨u, huS, huz⟩
        · rw [← hU_eq, Set.mem_iUnion₂] at hzS
          obtain ⟨i, _, _, hzt⟩ := hzS
          rcases hzt with h | h | h <;> simp [zVert, sVert, xVert, yVert] at h
        · rw [← hU_eq, Set.mem_iUnion₂] at huS
          obtain ⟨i, _, _, hut⟩ := huS
          rcases hut with rfl | rfl | rfl <;>
            simp [zVert, sVert, xVert, yVert, splitSharpAdj] at huz
      have hiter : ∀ m : ℕ, powerDomSeq (splitSharpGraph p g) S (m + 1) ⊆
          splitSharpFilter p g m := by
        intro m; induction m with
        | zero => exact hP1
        | succ m ih =>
          rw [powerDomSeq_succ_succ]
          exact (zeroForcingStep_mono ih).trans_eq (zeroForcingStep_splitSharpFilter p g m)
      by_contra hlt; push Not at hlt
      have hpm1 : 1 ≤ p - 1 := by omega
      have hpm2 : (p - 2) + 1 = p - 1 := by omega
      have huniv : powerDomSeq (splitSharpGraph p g) S (p - 1) = Set.univ := by
        rw [← propagationRadiusOf_le_iff hPDS hpm1]; omega
      have hmem : zVert ⟨0, by omega⟩ ∈ splitSharpFilter p g (p - 2) :=
        hiter (p - 2) (by rw [hpm2, huniv]; exact Set.mem_univ _)
      have hle : p - 1 ≤ 0 + (p - 2) := hmem ⟨0, by omega⟩ rfl
      omega

/-- **Sharpness of the Split-Graph Propagation Radius Bound**: for every `1 ≤ p` and `1 ≤ g`,
`splitSharpGraph p g` is a connected split graph of order `3 * g + 2 * p - 2`, power domination
number `g`, and propagation radius `p`, attaining exact equality in the split-graph upper bound
in both natural-number and rational forms. -/
theorem splitSharpGraph_attains_split_bound {p g : ℕ} (hp : 1 ≤ p) (hg : 1 ≤ g) :
    2 * (propagationRadius (splitSharpGraph p g) - 1) +
        3 * powerDominationNumber (splitSharpGraph p g) =
      Fintype.card (SplitSharpVertex p g) ∧
    (propagationRadius (splitSharpGraph p g) : ℚ) =
      ((Fintype.card (SplitSharpVertex p g) : ℚ) -
        3 * (powerDominationNumber (splitSharpGraph p g) : ℚ)) / 2 + 1 := by
  rw [propagationRadius_splitSharpGraph hp hg, powerDominationNumber_splitSharpGraph hp hg,
    card_splitSharpVertex hp]
  refine ⟨by omega, ?_⟩
  have hcast : ((3 * g + 2 * p - 2 : ℕ) : ℚ) = 3 * (g : ℚ) + 2 * (p : ℚ) - 2 := by
    have h2 : 2 ≤ 3 * g + 2 * p := by omega
    rw [Nat.cast_sub h2]
    push_cast
    ring
  rw [hcast]
  ring

end SplitSharpness

end Papers.arxiv_2510_02211
