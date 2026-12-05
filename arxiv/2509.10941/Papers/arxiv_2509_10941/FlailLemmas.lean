module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Clow, Erin Meger, "Cops and
   Robbers on Graphs with Path Constraints", arXiv:2509.10941v1,
   https://arxiv.org/abs/2509.10941v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10941.Defs

/-!
# Flail Lemmas for `arXiv:2509.10941`

Structural lemmas governing induced $(k, t, S)$-flails in claw-free, $(\mathrm{claw},
\mathrm{butterfly})$-free, and $E$-free graphs from Alexander Clow and Erin Meger,
*Cops and Robbers on Graphs with Path Constraints* (`arXiv:2509.10941`):

- `lemma_3_1_flail_claw` (Lemma 3.1): in a claw-free graph, an interior path neighbor of a
  pendant vertex in an induced $(k, t, S)$-flail must have an adjacent neighbor on the path.
- `lemma_3_2_flail_claw_butterfly` (Lemma 3.2): in a $(\mathrm{claw}, \mathrm{butterfly})$-free
  graph, if no pendant is adjacent to the penultimate path vertex $u_k$ and one pendant is
  adjacent to consecutive path vertices $u_{i-1}, u_i$, then every pendant is adjacent to at
  least one of $u_{i-1}, u_i$.
- `lemma_5_1_flail_e_free` (Lemma 5.1): in an $E$-free graph, if no pendant is adjacent to the
  penultimate path vertex $u_k$, then an interior path neighbor $u_i$ ($3 \le i \le k - 3$ in
  1-based indexing) of a pendant vertex must have at least one of $u_{i-2}, u_{i-1}, u_{i+1}$
  adjacent to that pendant.
- Direct induced-path wrappers (`inducedPath_flail_claw`, `inducedPath_flail_claw_butterfly`,
  `inducedPath_flail_e_free`) applying the three lemmas to induced subgraphs of `G`.

All results are proved under standard Lean axioms.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2509_10941

private theorem pathGraph_adj_of_sub_one {n : ℕ} {a b : Fin n} (h : a.1 + 1 = b.1) :
    (pathGraph n).Adj a b :=
  (pathGraph_adj).mpr (.inl h)

private theorem not_pathGraph_adj_of_gap {n : ℕ} {a b : Fin n}
    (h1 : a.1 + 1 ≠ b.1) (h2 : b.1 + 1 ≠ a.1) : ¬ (pathGraph n).Adj a b := by
  rw [pathGraph_adj]
  rintro (h | h)
  · exact h1 h
  · exact h2 h

private theorem emb_u_ne_v {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (emb : H ↪g G) {k t : ℕ} {u : Fin (k + 1) ↪ W} {v : Fin t ↪ W}
    (hdisj : Disjoint (Set.range u) (Set.range v)) (a : Fin (k + 1)) (j : Fin t) :
    emb (u a) ≠ emb (v j) := by
  intro heq
  exact Set.disjoint_left.mp hdisj ⟨a, rfl⟩ ⟨j, (emb.injective heq).symm⟩

private theorem emb_u_ne_u {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (emb : H ↪g G) {k : ℕ} {u : Fin (k + 1) ↪ W} {a b : Fin (k + 1)} (hab : a.1 ≠ b.1) :
    emb (u a) ≠ emb (u b) := by
  intro heq
  exact hab (congrArg Fin.val (u.injective (emb.injective heq)))

/-! ### 1. Lemma 3.1: Flail Claw Lemma -/

/-- **Lemma 3.1**: Let `G` be a claw-free graph and `H` an induced $(k, t, S)$-flail in `G`
with `k ≥ 3`. For every `(i, j) ∈ S` with `0 < i.1` and `i.1 + 1 < k` (corresponding to
`1 < i < k` in 1-based indexing), either `(i - 1, j) ∈ S` or `(i + 1, j) ∈ S`. -/
theorem lemma_3_1_flail_claw {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsInducedSubgraphFree clawGraph) (emb : H ↪g G)
    {k t : ℕ} {S : Set (Fin k × Fin t)} (_hk : 3 ≤ k) (hH : IsFlail H k t S)
    {i : Fin k} {j : Fin t} (hi0 : 0 < i.1) (hik : i.1 + 1 < k) (hij : (i, j) ∈ S) :
    ((⟨i.1 - 1, by omega⟩ : Fin k), j) ∈ S ∨ ((⟨i.1 + 1, hik⟩ : Fin k), j) ∈ S := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hprev, hnext⟩ := hnot
  obtain ⟨u, v, hdisj, -, hpath, -, hS⟩ := isFlail_iff.mp hH
  let im : Fin k := ⟨i.1 - 1, by omega⟩
  let ip : Fin k := ⟨i.1 + 1, hik⟩
  have hca : G.Adj (emb (u i.castSucc)) (emb (u im.castSucc)) := by
    rw [emb.map_rel_iff, hpath]
    exact (pathGraph_adj).mpr (.inr (by simp [im]; omega))
  have hcb : G.Adj (emb (u i.castSucc)) (emb (u ip.castSucc)) := by
    rw [emb.map_rel_iff, hpath]
    exact pathGraph_adj_of_sub_one (by simp [ip])
  have hcd : G.Adj (emb (u i.castSucc)) (emb (v j)) :=
    emb.map_rel_iff.mpr ((hS i j).mpr hij)
  have hab : ¬ G.Adj (emb (u im.castSucc)) (emb (u ip.castSucc)) := by
    rw [emb.map_rel_iff, hpath]
    exact not_pathGraph_adj_of_gap (by simp [im, ip]; omega) (by simp [im, ip]; omega)
  have had : ¬ G.Adj (emb (u im.castSucc)) (emb (v j)) := by
    rw [emb.map_rel_iff, hS]
    exact hprev
  have hbd : ¬ G.Adj (emb (u ip.castSucc)) (emb (v j)) := by
    rw [emb.map_rel_iff, hS]
    exact hnext
  have hne_ab : emb (u im.castSucc) ≠ emb (u ip.castSucc) :=
    emb_u_ne_u emb (by simp [im, ip])
  have hne_ad : emb (u im.castSucc) ≠ emb (v j) := emb_u_ne_v emb hdisj im.castSucc j
  have hne_bd : emb (u ip.castSucc) ≠ emb (v j) := emb_u_ne_v emb hdisj ip.castSucc j
  exact not_isInducedSubgraphFree_claw hca hcb hcd hab had hbd hne_ab hne_ad hne_bd hG

/-! ### 2. Lemma 3.2: Flail Claw-Butterfly Lemma -/

/-- **Lemma 3.2**: Let `G` be a $(\mathrm{claw}, \mathrm{butterfly})$-free graph and `H` an
induced $(k, t, S)$-flail in `G` with `k ≥ 3` such that no pendant vertex is adjacent to the
penultimate path vertex (`(k - 1, j) ∉ S` for all `j`). If `(i, j) ∈ S` and `(i - 1, j) ∈ S`
for some `i` (`0 < i.1`) and `j`, then for every `q : Fin t`, `(i, q) ∈ S` or `(i - 1, q) ∈ S`. -/
theorem lemma_3_2_flail_claw_butterfly {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hclaw : G.IsInducedSubgraphFree clawGraph)
    (hbfly : G.IsInducedSubgraphFree butterflyGraph) (emb : H ↪g G)
    {k t : ℕ} {S : Set (Fin k × Fin t)} (hk : 3 ≤ k) (hH : IsFlail H k t S)
    (hno_k : ∀ j : Fin t, ((⟨k - 1, by omega⟩ : Fin k), j) ∉ S)
    {i : Fin k} {j : Fin t} (hi0 : 0 < i.1)
    (hi : (i, j) ∈ S) (hi' : ((⟨i.1 - 1, by omega⟩ : Fin k), j) ∈ S) :
    ∀ q : Fin t, (i, q) ∈ S ∨ ((⟨i.1 - 1, by omega⟩ : Fin k), q) ∈ S := by
  intro q
  by_contra hnot
  push Not at hnot
  obtain ⟨hqi, hqi'⟩ := hnot
  obtain ⟨u, v, hdisj, -, hpath, hlast, hS⟩ := isFlail_iff.mp hH
  have hqj : q ≠ j := fun h ↦ hqi (h ▸ hi)
  have hvjq : H.Adj (v j) (v q) := by
    by_contra hna
    let uk : Fin k := ⟨k - 1, by omega⟩
    have hca : G.Adj (emb (u (Fin.last k))) (emb (u uk.castSucc)) := by
      rw [emb.map_rel_iff, hpath]
      exact (pathGraph_adj).mpr (.inr (by simp [uk]; omega))
    have hcb : G.Adj (emb (u (Fin.last k))) (emb (v j)) := emb.map_rel_iff.mpr (hlast j)
    have hcd : G.Adj (emb (u (Fin.last k))) (emb (v q)) := emb.map_rel_iff.mpr (hlast q)
    have hab : ¬ G.Adj (emb (u uk.castSucc)) (emb (v j)) := by
      rw [emb.map_rel_iff, hS]
      exact hno_k j
    have had : ¬ G.Adj (emb (u uk.castSucc)) (emb (v q)) := by
      rw [emb.map_rel_iff, hS]
      exact hno_k q
    have hbd : ¬ G.Adj (emb (v j)) (emb (v q)) := by
      rw [emb.map_rel_iff]
      exact hna
    have hne_ab : emb (u uk.castSucc) ≠ emb (v j) := emb_u_ne_v emb hdisj uk.castSucc j
    have hne_ad : emb (u uk.castSucc) ≠ emb (v q) := emb_u_ne_v emb hdisj uk.castSucc q
    have hne_bd : emb (v j) ≠ emb (v q) := fun h ↦
      hqj (v.injective (emb.injective h)).symm
    exact not_isInducedSubgraphFree_claw hca hcb hcd hab had hbd hne_ab hne_ad hne_bd hclaw
  have hik : i.1 < k - 1 := by
    by_contra hge
    have heq : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    exact hno_k j (heq ▸ hi)
  let im : Fin k := ⟨i.1 - 1, by omega⟩
  have ha₁₂ : G.Adj (emb (u im.castSucc)) (emb (u i.castSucc)) := by
    rw [emb.map_rel_iff, hpath]
    exact pathGraph_adj_of_sub_one (by simp [im]; omega)
  have ha₁c : G.Adj (emb (u im.castSucc)) (emb (v j)) :=
    emb.map_rel_iff.mpr ((hS im j).mpr hi')
  have ha₂c : G.Adj (emb (u i.castSucc)) (emb (v j)) :=
    emb.map_rel_iff.mpr ((hS i j).mpr hi)
  have hb₁₂ : G.Adj (emb (u (Fin.last k))) (emb (v q)) :=
    emb.map_rel_iff.mpr (hlast q)
  have hb₁c : G.Adj (emb (u (Fin.last k))) (emb (v j)) :=
    emb.map_rel_iff.mpr (hlast j)
  have hb₂c : G.Adj (emb (v q)) (emb (v j)) :=
    emb.map_rel_iff.mpr hvjq.symm
  have hna₁₁ : ¬ G.Adj (emb (u im.castSucc)) (emb (u (Fin.last k))) := by
    rw [emb.map_rel_iff, hpath]
    exact not_pathGraph_adj_of_gap (by simp [im]; omega) (by simp [im]; omega)
  have hna₁₂ : ¬ G.Adj (emb (u im.castSucc)) (emb (v q)) := by
    rw [emb.map_rel_iff, hS]
    exact hqi'
  have hna₂₁ : ¬ G.Adj (emb (u i.castSucc)) (emb (u (Fin.last k))) := by
    rw [emb.map_rel_iff, hpath]
    exact not_pathGraph_adj_of_gap (by simp; omega) (by simp; omega)
  have hna₂₂ : ¬ G.Adj (emb (u i.castSucc)) (emb (v q)) := by
    rw [emb.map_rel_iff, hS]
    exact hqi
  have hne₁₁ : emb (u im.castSucc) ≠ emb (u (Fin.last k)) :=
    emb_u_ne_u emb (by simp [im]; omega)
  have hne₁₂ : emb (u im.castSucc) ≠ emb (v q) := emb_u_ne_v emb hdisj im.castSucc q
  have hne₂₁ : emb (u i.castSucc) ≠ emb (u (Fin.last k)) :=
    emb_u_ne_u emb (by simp; omega)
  have hne₂₂ : emb (u i.castSucc) ≠ emb (v q) := emb_u_ne_v emb hdisj i.castSucc q
  exact not_isInducedSubgraphFree_butterfly ha₁₂ ha₁c ha₂c hb₁₂ hb₁c hb₂c
    hna₁₁ hna₁₂ hna₂₁ hna₂₂ hne₁₁ hne₁₂ hne₂₁ hne₂₂ hbfly

/-! ### 3. Lemma 5.1: `E`-Free Flail Lemma -/

/-- **Lemma 5.1**: Let `G` be an $E$-free graph and `H` an induced $(k, t, S)$-flail in `G`
with `k ≥ 6` such that no pendant vertex is adjacent to the penultimate path vertex
(`(k - 1, j) ∉ S` for all `j`). For every `(i, j) ∈ S` with `2 ≤ i.1` and `i.1 + 3 < k`
(corresponding to `3 ≤ i ≤ k - 3` in 1-based indexing), at least one of `(i - 1, j)`,
`(i + 1, j)`, or `(i - 2, j)` lies in `S`. -/
theorem lemma_5_1_flail_e_free {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hE : G.IsInducedSubgraphFree eGraph) (emb : H ↪g G)
    {k t : ℕ} {S : Set (Fin k × Fin t)} (hk : 6 ≤ k) (hH : IsFlail H k t S)
    (_hno_k : ∀ j : Fin t, ((⟨k - 1, by omega⟩ : Fin k), j) ∉ S)
    {i : Fin k} {j : Fin t} (hi_lo : 2 ≤ i.1) (hi_hi : i.1 + 3 < k)
    (hij : (i, j) ∈ S) :
    ((⟨i.1 - 1, by omega⟩ : Fin k), j) ∈ S ∨
    ((⟨i.1 + 1, by omega⟩ : Fin k), j) ∈ S ∨
    ((⟨i.1 - 2, by omega⟩ : Fin k), j) ∈ S := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hm1, hp1, hm2⟩ := hnot
  obtain ⟨u, v, hdisj, -, hpath, hlast, hS⟩ := isFlail_iff.mp hH
  let im1 : Fin k := ⟨i.1 - 1, by omega⟩
  let im2 : Fin k := ⟨i.1 - 2, by omega⟩
  let ip1 : Fin k := ⟨i.1 + 1, by omega⟩
  let ulast : Fin (k + 1) := Fin.last k
  have hca₁ : G.Adj (emb (u i.castSucc)) (emb (u im1.castSucc)) := by
    rw [emb.map_rel_iff, hpath]
    exact (pathGraph_adj).mpr (.inr (by simp [im1]; omega))
  have ha₁₂ : G.Adj (emb (u im1.castSucc)) (emb (u im2.castSucc)) := by
    rw [emb.map_rel_iff, hpath]
    exact (pathGraph_adj).mpr (.inr (by simp [im1, im2]; omega))
  have hcb₁ : G.Adj (emb (u i.castSucc)) (emb (v j)) :=
    emb.map_rel_iff.mpr ((hS i j).mpr hij)
  have hb₁₂ : G.Adj (emb (v j)) (emb (u ulast)) :=
    emb.map_rel_iff.mpr (hlast j).symm
  have hcd : G.Adj (emb (u i.castSucc)) (emb (u ip1.castSucc)) := by
    rw [emb.map_rel_iff, hpath]
    exact pathGraph_adj_of_sub_one (by simp [ip1])
  have hna_ca₂ : ¬ G.Adj (emb (u i.castSucc)) (emb (u im2.castSucc)) := by
    rw [emb.map_rel_iff, hpath]
    exact not_pathGraph_adj_of_gap (by simp [im2]; omega) (by simp [im2]; omega)
  have hna_cb₂ : ¬ G.Adj (emb (u i.castSucc)) (emb (u ulast)) := by
    rw [emb.map_rel_iff, hpath]
    exact not_pathGraph_adj_of_gap (by simp [ulast]; omega) (by simp [ulast]; omega)
  have hna_a₁b₁ : ¬ G.Adj (emb (u im1.castSucc)) (emb (v j)) := by
    rw [emb.map_rel_iff, hS]
    exact hm1
  have hna_a₁b₂ : ¬ G.Adj (emb (u im1.castSucc)) (emb (u ulast)) := by
    rw [emb.map_rel_iff, hpath]
    exact not_pathGraph_adj_of_gap (by simp [im1, ulast]; omega) (by simp [im1, ulast]; omega)
  have hna_a₁d : ¬ G.Adj (emb (u im1.castSucc)) (emb (u ip1.castSucc)) := by
    rw [emb.map_rel_iff, hpath]
    exact not_pathGraph_adj_of_gap (by simp [im1, ip1]; omega) (by simp [im1, ip1]; omega)
  have hna_a₂b₁ : ¬ G.Adj (emb (u im2.castSucc)) (emb (v j)) := by
    rw [emb.map_rel_iff, hS]
    exact hm2
  have hna_a₂b₂ : ¬ G.Adj (emb (u im2.castSucc)) (emb (u ulast)) := by
    rw [emb.map_rel_iff, hpath]
    exact not_pathGraph_adj_of_gap (by simp [im2, ulast]; omega) (by simp [im2, ulast]; omega)
  have hna_a₂d : ¬ G.Adj (emb (u im2.castSucc)) (emb (u ip1.castSucc)) := by
    rw [emb.map_rel_iff, hpath]
    exact not_pathGraph_adj_of_gap (by simp [im2, ip1]; omega) (by simp [im2, ip1]; omega)
  have hna_b₁d : ¬ G.Adj (emb (v j)) (emb (u ip1.castSucc)) := by
    rw [G.adj_comm, emb.map_rel_iff, hS]
    exact hp1
  have hna_b₂d : ¬ G.Adj (emb (u ulast)) (emb (u ip1.castSucc)) := by
    rw [emb.map_rel_iff, hpath]
    exact not_pathGraph_adj_of_gap (by simp [ulast, ip1]; omega) (by simp [ulast, ip1]; omega)
  have hne_ca₂ : emb (u i.castSucc) ≠ emb (u im2.castSucc) :=
    emb_u_ne_u emb (by simp [im2]; omega)
  have hne_cb₂ : emb (u i.castSucc) ≠ emb (u ulast) :=
    emb_u_ne_u emb (by simp [ulast]; omega)
  have hne_a₁b₁ : emb (u im1.castSucc) ≠ emb (v j) := emb_u_ne_v emb hdisj im1.castSucc j
  have hne_a₁b₂ : emb (u im1.castSucc) ≠ emb (u ulast) :=
    emb_u_ne_u emb (by simp [im1, ulast]; omega)
  have hne_a₁d : emb (u im1.castSucc) ≠ emb (u ip1.castSucc) :=
    emb_u_ne_u emb (by simp [im1, ip1])
  have hne_a₂b₁ : emb (u im2.castSucc) ≠ emb (v j) := emb_u_ne_v emb hdisj im2.castSucc j
  have hne_a₂b₂ : emb (u im2.castSucc) ≠ emb (u ulast) :=
    emb_u_ne_u emb (by simp [im2, ulast]; omega)
  have hne_a₂d : emb (u im2.castSucc) ≠ emb (u ip1.castSucc) :=
    emb_u_ne_u emb (by simp [im2, ip1]; omega)
  have hne_b₁d : emb (v j) ≠ emb (u ip1.castSucc) :=
    (emb_u_ne_v emb hdisj ip1.castSucc j).symm
  have hne_b₂d : emb (u ulast) ≠ emb (u ip1.castSucc) :=
    emb_u_ne_u emb (by simp [ulast, ip1]; omega)
  exact not_isInducedSubgraphFree_eGraph hca₁ ha₁₂ hcb₁ hb₁₂ hcd
    hna_ca₂ hna_cb₂ hna_a₁b₁ hna_a₁b₂ hna_a₁d hna_a₂b₁ hna_a₂b₂ hna_a₂d hna_b₁d hna_b₂d
    hne_ca₂ hne_cb₂ hne_a₁b₁ hne_a₁b₂ hne_a₁d hne_a₂b₁ hne_a₂b₂ hne_a₂d hne_b₁d hne_b₂d hE

/-! ### 4. Direct Induced-Path Flail Wrappers -/

private theorem isFlail_induce_of_inducedPath {V : Type*} {G : SimpleGraph V}
    {k t : ℕ} {u : Fin (k + 1) → V} (hu : IsInducedPathSeq G (k + 1) u)
    {p : Fin t → V} (hp_inj : Function.Injective p)
    (hdisj : ∀ j : Fin t, p j ∉ Set.range u)
    (hlast : ∀ j : Fin t, G.Adj (u (Fin.last k)) (p j)) :
    IsFlail (G.induce (Set.range u ∪ Set.range p)) k t
      {x : Fin k × Fin t | G.Adj (u x.1.castSucc) (p x.2)} := by
  obtain ⟨hu_inj, hu_adj⟩ := isInducedPathSeq_iff.mp hu
  rw [isFlail_iff]
  let u' : Fin (k + 1) ↪ ↥(Set.range u ∪ Set.range p) :=
    ⟨fun a ↦ ⟨u a, .inl ⟨a, rfl⟩⟩, fun a b h ↦ hu_inj (congrArg Subtype.val h)⟩
  let v' : Fin t ↪ ↥(Set.range u ∪ Set.range p) :=
    ⟨fun j ↦ ⟨p j, .inr ⟨j, rfl⟩⟩, fun a b h ↦ hp_inj (congrArg Subtype.val h)⟩
  refine ⟨u', v', ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro x ⟨a, rfl⟩ ⟨j, hj⟩
    exact hdisj j ⟨a, (congrArg Subtype.val hj).symm⟩
  · ext ⟨x, hx⟩
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    rcases hx with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · exact .inl ⟨a, rfl⟩
    · exact .inr ⟨j, rfl⟩
  · intro a b
    exact hu_adj a b
  · intro j
    exact hlast j
  · intro i j
    rfl

/-- Direct wrapper around `lemma_3_1_flail_claw` for an induced path `u` and a single pendant
vertex `v ∉ Set.range u` adjacent to `u (Fin.last k)` in a claw-free graph `G`. -/
theorem inducedPath_flail_claw {V : Type*} {G : SimpleGraph V}
    (hG : G.IsInducedSubgraphFree clawGraph)
    {k : ℕ} {u : Fin (k + 1) → V} (hu : IsInducedPathSeq G (k + 1) u) (hk : 3 ≤ k)
    {v : V} (hv : v ∉ Set.range u) (hlast : G.Adj (u (Fin.last k)) v)
    {i : Fin k} (hi0 : 0 < i.1) (hik : i.1 + 1 < k) (hi : G.Adj (u i.castSucc) v) :
    G.Adj (u ⟨i.1 - 1, by omega⟩) v ∨ G.Adj (u ⟨i.1 + 1, by omega⟩) v := by
  let p : Fin 1 → V := fun _ ↦ v
  have hp_inj : Function.Injective p := fun a b _ ↦ Subsingleton.elim a b
  have hflail := isFlail_induce_of_inducedPath hu hp_inj (fun _ ↦ hv) (fun _ ↦ hlast)
  exact lemma_3_1_flail_claw hG (SimpleGraph.Embedding.induce _) hk hflail hi0 hik (j := 0) hi

/-- Direct wrapper around `lemma_3_2_flail_claw_butterfly` for an induced path `u` and two
pendant vertices `v, w ∉ Set.range u` adjacent to `u (Fin.last k)` and nonadjacent to
`u ⟨k - 1, _⟩` in a $(\mathrm{claw}, \mathrm{butterfly})$-free graph `G`. -/
theorem inducedPath_flail_claw_butterfly {V : Type*} {G : SimpleGraph V}
    (hclaw : G.IsInducedSubgraphFree clawGraph)
    (hbfly : G.IsInducedSubgraphFree butterflyGraph)
    {k : ℕ} {u : Fin (k + 1) → V} (hu : IsInducedPathSeq G (k + 1) u) (hk : 3 ≤ k)
    {v w : V} (hv : v ∉ Set.range u) (hw : w ∉ Set.range u)
    (hv_last : G.Adj (u (Fin.last k)) v) (hw_last : G.Adj (u (Fin.last k)) w)
    (hv_no_k : ¬ G.Adj (u ⟨k - 1, by omega⟩) v) (hw_no_k : ¬ G.Adj (u ⟨k - 1, by omega⟩) w)
    {i : Fin k} (hi0 : 0 < i.1)
    (hi : G.Adj (u i.castSucc) v) (hi' : G.Adj (u ⟨i.1 - 1, by omega⟩) v) :
    G.Adj (u i.castSucc) w ∨ G.Adj (u ⟨i.1 - 1, by omega⟩) w := by
  by_cases hvw : v = w
  · subst hvw
    exact .inl hi
  · let p : Fin 2 → V := ![v, w]
    have hp_inj : Function.Injective p := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact (hvw hab).elim
      · exact (hvw hab.symm).elim
      · rfl
    have hdisj : ∀ j : Fin 2, p j ∉ Set.range u := by
      intro j
      fin_cases j
      · exact hv
      · exact hw
    have hlast : ∀ j : Fin 2, G.Adj (u (Fin.last k)) (p j) := by
      intro j
      fin_cases j
      · exact hv_last
      · exact hw_last
    have hno_k : ∀ j : Fin 2,
        ((⟨k - 1, by omega⟩ : Fin k), j) ∉
          {x : Fin k × Fin 2 | G.Adj (u x.1.castSucc) (p x.2)} := by
      intro j
      fin_cases j
      · exact hv_no_k
      · exact hw_no_k
    have hflail := isFlail_induce_of_inducedPath hu hp_inj hdisj hlast
    exact lemma_3_2_flail_claw_butterfly hclaw hbfly (SimpleGraph.Embedding.induce _) hk hflail
      hno_k hi0 (j := 0) hi hi' 1

/-- Direct wrapper around `lemma_5_1_flail_e_free` for an induced path `u` and a single pendant
vertex `v ∉ Set.range u` adjacent to `u (Fin.last k)` and nonadjacent to `u ⟨k - 1, _⟩` in an
$E$-free graph `G`. -/
theorem inducedPath_flail_e_free {V : Type*} {G : SimpleGraph V}
    (hE : G.IsInducedSubgraphFree eGraph)
    {k : ℕ} {u : Fin (k + 1) → V} (hu : IsInducedPathSeq G (k + 1) u) (hk : 6 ≤ k)
    {v : V} (hv : v ∉ Set.range u) (hlast : G.Adj (u (Fin.last k)) v)
    (hno_k : ¬ G.Adj (u ⟨k - 1, by omega⟩) v)
    {i : Fin k} (hi_lo : 2 ≤ i.1) (hi_hi : i.1 + 3 < k)
    (hi : G.Adj (u i.castSucc) v) :
    G.Adj (u ⟨i.1 - 1, by omega⟩) v ∨
    G.Adj (u ⟨i.1 + 1, by omega⟩) v ∨
    G.Adj (u ⟨i.1 - 2, by omega⟩) v := by
  let p : Fin 1 → V := fun _ ↦ v
  have hp_inj : Function.Injective p := fun a b _ ↦ Subsingleton.elim a b
  have hflail := isFlail_induce_of_inducedPath hu hp_inj (fun _ ↦ hv) (fun _ ↦ hlast)
  exact lemma_5_1_flail_e_free hE (SimpleGraph.Embedding.induce _) hk hflail (fun _ ↦ hno_k)
    hi_lo hi_hi (j := 0) hi

end Papers.arxiv_2509_10941
