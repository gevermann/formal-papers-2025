module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Ben-Ameur, Harmender Gahlawat,
   Alessandro Maddaloni, "Hunting a rabbit: complexity, approximability and some
   characterizations", arXiv:2502.15982, https://arxiv.org/abs/2502.15982, DOI:
   https://doi.org/10.1016/j.tcs.2026.115946. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15982.Defs
public import PaperLib.Combinatorics.ErdosHajnal.Closures
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Copy

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Characterization of 1-Hunterwin Simple Graphs (`arXiv:2502.15982`)

Formalizes the Britnell–Wildon (2013) / Haslegrave (2014) characterization of finite simple graphs
with hunting number at most `1` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
- `huntingNumber G.toDigraph ≤ 1 ↔ G.IsAcyclic ∧ spiderThree.Free G`;
- the linear-round upper bound `IsBoundedWinningStrategy G.toDigraph Set.univ 1 (max 1 (4 * n))`;
- the corollary `huntingNumber G.toDigraph = 1 ↔ G.IsAcyclic ∧ spiderThree.Free G` when `G ≠ ⊥`.
-/

public section

namespace Papers.arxiv_2502_15982

/-! ### Section 1: The Forbidden `3`-Spider `S_3` -/

/-- The `3`-spider `S_3` (`H_1` in `mainTCS.tex` Figure 4): center `none` joined to three paths
of `3` vertices each (`10` vertices total). -/
def spiderThree : SimpleGraph (Option (Σ _ : Fin 3, Fin 3)) :=
  SimpleGraph.spiderGraph (fun _ : Fin 3 ↦ 3)

lemma spiderThree_def :
    spiderThree = SimpleGraph.spiderGraph (fun _ : Fin 3 ↦ 3) := by rfl

lemma spiderThree_adj_iff (u v : Option (Σ _ : Fin 3, Fin 3)) :
    spiderThree.Adj u v ↔ (SimpleGraph.spiderGraph (fun _ : Fin 3 ↦ 3)).Adj u v := by rfl

@[simp]
lemma spiderThree_adj_none_some (p : Σ _ : Fin 3, Fin 3) :
    spiderThree.Adj none (some p) ↔ p.2.1 = 0 := by rfl

@[simp]
lemma spiderThree_adj_some_none (p : Σ _ : Fin 3, Fin 3) :
    spiderThree.Adj (some p) none ↔ p.2.1 = 0 := by rfl

@[simp]
lemma spiderThree_adj_some_some (p q : Σ _ : Fin 3, Fin 3) :
    spiderThree.Adj (some p) (some q) ↔
      p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1) := by rfl

lemma spiderThree_adj_none_none : ¬ spiderThree.Adj none none := by intro h; exact h

/-! ### Section 2: Cycle Lower Bound -/

private lemma not_both_mem_of_ncard_le_one {V : Type*} {S : Set V} (hfin : S.Finite)
    (hcard : S.ncard ≤ 1) {a b : V} (hab : a ≠ b) : a ∉ S ∨ b ∉ S := by
  have hsub : S.Subsingleton := by
    rcases (Set.ncard_le_one_iff_eq hfin).mp hcard with rfl | ⟨x, rfl⟩
    · exact Set.subsingleton_empty
    · exact Set.subsingleton_singleton
  by_contra hboth; push Not at hboth; exact hab (hsub hboth.1 hboth.2)

/-- If a finite simple graph `G` contains a cycle, then `2 ≤ huntingNumber G.toDigraph`. -/
theorem two_le_huntingNumber_of_not_isAcyclic {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : ¬ G.IsAcyclic) :
    2 ≤ huntingNumber G.toDigraph := by
  classical
  obtain ⟨v₀, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hG
  set n : ℕ := c.length
  have hn : 3 ≤ n := hc.three_le_length
  let f : Fin n → V := fun i ↦ c.getVert i.1
  have hf_inj : Function.Injective f := fun i j hij ↦
    Fin.ext (hc.getVert_injOn' (by dsimp; omega) (by dsimp; omega) hij)
  let nextIdx : Fin n → Fin n := fun i ↦
    if h : i.1 + 1 < n then ⟨i.1 + 1, h⟩ else ⟨0, by omega⟩
  let prevIdx : Fin n → Fin n := fun i ↦
    if h : 0 < i.1 then ⟨i.1 - 1, by omega⟩ else ⟨n - 1, by omega⟩
  have hnext_ne_prev : ∀ i : Fin n, nextIdx i ≠ prevIdx i := fun i ↦ by
    dsimp [nextIdx, prevIdx]; split_ifs <;> simp only [Fin.ext_iff] <;> omega
  have hadj_next : ∀ i : Fin n, G.Adj (f i) (f (nextIdx i)) := fun i ↦ by
    dsimp [nextIdx, f]; split_ifs with h
    · exact c.adj_getVert_succ i.2
    · have hi : i.1 + 1 = n := by omega
      have h0 : c.getVert 0 = c.getVert (i.1 + 1) := by
        rw [hi]; exact c.getVert_zero.trans c.getVert_length.symm
      rw [h0]; exact c.adj_getVert_succ i.2
  have hadj_prev : ∀ i : Fin n, G.Adj (f i) (f (prevIdx i)) := fun i ↦ by
    dsimp [prevIdx, f]; split_ifs with h
    · simpa [show (i.1 - 1) + 1 = i.1 by omega] using
        (c.adj_getVert_succ (show i.1 - 1 < c.length by omega)).symm
    · have hi : i.1 = 0 := by omega
      have h0 : c.getVert i.1 = c.getVert ((n - 1) + 1) := by
        rw [hi, show n - 1 + 1 = n by omega]; exact c.getVert_zero.trans c.getVert_length.symm
      rw [h0]; exact (c.adj_getVert_succ (show n - 1 < c.length by omega)).symm
  refine le_huntingNumber_of_exists_escapeWalk G.toDigraph (k := 1) fun W hW ↦ ?_
  have hWt := strategyUses_iff.mp hW
  have h0_ne : f ⟨0, by omega⟩ ≠ f ⟨1, by omega⟩ :=
    fun h ↦ by have := Fin.mk.inj (hf_inj h); omega
  let step : ℕ → Fin n := fun t ↦ Nat.rec
    (if f ⟨0, by omega⟩ ∉ W 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩)
    (fun s prev ↦ if f (nextIdx prev) ∉ W (s + 1) then nextIdx prev else prevIdx prev) t
  have hstep0 : step 0 = if f ⟨0, by omega⟩ ∉ W 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩ := rfl
  have hstepS (t : ℕ) : step (t + 1) =
      if f (nextIdx (step t)) ∉ W (t + 1) then nextIdx (step t) else prevIdx (step t) := rfl
  have hstep_not : ∀ t : ℕ, f (step t) ∉ W t := fun t ↦ by
    cases t with
    | zero =>
      rw [hstep0]; by_cases h : f ⟨0, by omega⟩ ∉ W 0
      · simp [h]
      · rcases not_both_mem_of_ncard_le_one (hWt 0).1 (hWt 0).2 h0_ne with h0 | h1
        · exact absurd h0 h
        · simpa [h] using h1
    | succ t =>
      rw [hstepS]; by_cases h : f (nextIdx (step t)) ∉ W (t + 1)
      · simp [h]
      · have hne : f (nextIdx (step t)) ≠ f (prevIdx (step t)) :=
          fun heq ↦ hnext_ne_prev (step t) (hf_inj heq)
        rcases not_both_mem_of_ncard_le_one (hWt (t + 1)).1 (hWt (t + 1)).2 hne with h1 | h2
        · exact absurd h1 h
        · simpa [h] using h2
  have hstep_adj : ∀ t : ℕ, G.toDigraph.Adj (f (step t)) (f (step (t + 1))) := fun t ↦ by
    rw [SimpleGraph.toDigraph_adj, hstepS]
    by_cases h : f (nextIdx (step t)) ∉ W (t + 1)
    · simpa [h] using hadj_next (step t)
    · simpa [h] using hadj_prev (step t)
  exact ⟨fun t ↦ f (step t), isEscapeWalk_iff.mpr ⟨Set.mem_univ _, hstep_not, hstep_adj⟩⟩

/-! ### Section 3: `3`-Spider Lower Bound -/

private abbrev SpiderThreeV : Type := Option (Σ _ : Fin 3, Fin 3)

private def s3x : SpiderThreeV := none
private def s3a (i : Fin 3) : SpiderThreeV := some ⟨i, 0⟩
private def s3b (i : Fin 3) : SpiderThreeV := some ⟨i, 1⟩
private def s3c (i : Fin 3) : SpiderThreeV := some ⟨i, 2⟩

private lemma s3_distinct_x_b (i : Fin 3) : s3x ≠ s3b i := by simp [s3x, s3b]
private lemma s3_distinct_b_b {i j : Fin 3} (hij : i ≠ j) : s3b i ≠ s3b j :=
  fun h ↦ hij (congrArg Sigma.fst (Option.some.inj h))
private lemma s3_distinct_a_a {i j : Fin 3} (hij : i ≠ j) : s3a i ≠ s3a j :=
  fun h ↦ hij (congrArg Sigma.fst (Option.some.inj h))
private lemma s3_distinct_c_a (i j : Fin 3) : s3c i ≠ s3a j := fun h ↦ by
  have h20 : (2 : ℕ) = 0 := congrArg (fun p : Σ _ : Fin 3, Fin 3 ↦ p.2.1) (Option.some.inj h)
  exact absurd h20 (by decide)

private lemma s3_adj_x_a (i : Fin 3) : spiderThree.Adj s3x (s3a i) := by simp [s3x, s3a]
private lemma s3_adj_a_b (i : Fin 3) : spiderThree.Adj (s3a i) (s3b i) := by simp [s3a, s3b]
private lemma s3_adj_b_c (i : Fin 3) : spiderThree.Adj (s3b i) (s3c i) := by simp [s3b, s3c]

private def s3Core : Set SpiderThreeV := {s3x, s3b 0, s3b 1, s3b 2}

private def AtLeastTwoCore (R : Set SpiderThreeV) : Prop :=
  ∃ u v : SpiderThreeV, u ∈ s3Core ∧ v ∈ s3Core ∧ u ≠ v ∧ u ∈ R ∧ v ∈ R

private lemma two_of_three_not_mem {V : Type*} {S : Set V} (hfin : S.Finite)
    (hcard : S.ncard ≤ 1) {p q r : V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (p ∉ S ∧ q ∉ S) ∨ (p ∉ S ∧ r ∉ S) ∨ (q ∉ S ∧ r ∉ S) := by
  rcases not_both_mem_of_ncard_le_one hfin hcard hpq with hp | hq
  · rcases not_both_mem_of_ncard_le_one hfin hcard hqr with hq' | hr
    · exact Or.inl ⟨hp, hq'⟩
    · exact Or.inr (Or.inl ⟨hp, hr⟩)
  · rcases not_both_mem_of_ncard_le_one hfin hcard hpr with hp | hr
    · exact Or.inl ⟨hp, hq⟩
    · exact Or.inr (Or.inr ⟨hq, hr⟩)

private lemma two_of_three_core_survive {W : ℕ → Set SpiderThreeV}
    (hW : StrategyUses W 1) {Rprev : Set SpiderThreeV} (t : ℕ) {i j : Fin 3} (hij : i ≠ j)
    (hx : s3x ∈ spiderThree.toDigraph.outImage Rprev)
    (hbi : s3b i ∈ spiderThree.toDigraph.outImage Rprev)
    (hbj : s3b j ∈ spiderThree.toDigraph.outImage Rprev) :
    AtLeastTwoCore (spiderThree.toDigraph.outImage Rprev \ W t) := by
  have hWt := strategyUses_iff.mp hW t
  have hx_c : s3x ∈ s3Core := by simp [s3Core]
  have hbi_c : s3b i ∈ s3Core := by fin_cases i <;> simp [s3Core]
  have hbj_c : s3b j ∈ s3Core := by fin_cases j <;> simp [s3Core]
  rcases two_of_three_not_mem hWt.1 hWt.2 (s3_distinct_x_b i) (s3_distinct_x_b j)
    (s3_distinct_b_b hij) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨s3x, s3b i, hx_c, hbi_c, s3_distinct_x_b i, ⟨hx, h1⟩, ⟨hbi, h2⟩⟩
  · exact ⟨s3x, s3b j, hx_c, hbj_c, s3_distinct_x_b j, ⟨hx, h1⟩, ⟨hbj, h2⟩⟩
  · exact ⟨s3b i, s3b j, hbi_c, hbj_c, s3_distinct_b_b hij, ⟨hbi, h1⟩, ⟨hbj, h2⟩⟩

private lemma spiderThree_atLeastTwoCore_even (W : ℕ → Set SpiderThreeV)
    (hW : StrategyUses W 1) (s : ℕ) :
    AtLeastTwoCore (rabbitTerritory spiderThree.toDigraph Set.univ W (2 * s)) := by
  have hWt := strategyUses_iff.mp hW
  induction s with
  | zero =>
    simp only [Nat.mul_zero, rabbitTerritory_zero]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    rcases two_of_three_not_mem (hWt 0).1 (hWt 0).2 (s3_distinct_x_b 0) (s3_distinct_x_b 1)
      (s3_distinct_b_b h01) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨s3x, s3b 0, by simp [s3Core], by simp [s3Core], s3_distinct_x_b 0,
        ⟨Set.mem_univ _, h1⟩, ⟨Set.mem_univ _, h2⟩⟩
    · exact ⟨s3x, s3b 1, by simp [s3Core], by simp [s3Core], s3_distinct_x_b 1,
        ⟨Set.mem_univ _, h1⟩, ⟨Set.mem_univ _, h2⟩⟩
    · exact ⟨s3b 0, s3b 1, by simp [s3Core], by simp [s3Core], s3_distinct_b_b h01,
        ⟨Set.mem_univ _, h1⟩, ⟨Set.mem_univ _, h2⟩⟩
  | succ s ih =>
    rw [show 2 * (s + 1) = (2 * s + 1) + 1 by omega, rabbitTerritory_succ, rabbitTerritory_succ]
    set R0 := rabbitTerritory spiderThree.toDigraph Set.univ W (2 * s)
    set R1 := spiderThree.toDigraph.outImage R0 \ W (2 * s + 1)
    obtain ⟨u, v, hu_core, hv_core, huv, huR0, hvR0⟩ := ih
    have mem_R1 : ∀ {z y : SpiderThreeV}, z ∈ R0 → spiderThree.Adj z y →
        y ∉ W (2 * s + 1) → y ∈ R1 := fun hz hadj hyW ↦
      ⟨⟨_, hz, (SimpleGraph.toDigraph_adj _ _ _).mpr hadj⟩, hyW⟩
    have out_R1 : ∀ {z y : SpiderThreeV}, z ∈ R1 → spiderThree.Adj z y →
        y ∈ spiderThree.toDigraph.outImage R1 := fun {z _} hz hadj ↦
      ⟨z, hz, (SimpleGraph.toDigraph_adj _ _ _).mpr hadj⟩
    have hx_pair : s3x ∈ R0 → ∀ {i j : Fin 3}, i ≠ j →
        s3a i ∉ W (2 * s + 1) → s3a j ∉ W (2 * s + 1) →
        AtLeastTwoCore (spiderThree.toDigraph.outImage R1 \ W (2 * s + 1 + 1)) :=
      fun hxR0 {i j} hij hai haj ↦ two_of_three_core_survive hW (2 * s + 1 + 1) hij
        (out_R1 (mem_R1 hxR0 (s3_adj_x_a i) hai) (s3_adj_x_a i).symm)
        (out_R1 (mem_R1 hxR0 (s3_adj_x_a i) hai) (s3_adj_a_b i))
        (out_R1 (mem_R1 hxR0 (s3_adj_x_a j) haj) (s3_adj_a_b j))
    have hx_case : s3x ∈ R0 →
        AtLeastTwoCore (spiderThree.toDigraph.outImage R1 \ W (2 * s + 1 + 1)) := fun hxR0 ↦ by
      rcases two_of_three_not_mem (hWt (2 * s + 1)).1 (hWt (2 * s + 1)).2
        (s3_distinct_a_a (by decide : (0 : Fin 3) ≠ 1))
        (s3_distinct_a_a (by decide : (0 : Fin 3) ≠ 2))
        (s3_distinct_a_a (by decide : (1 : Fin 3) ≠ 2)) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hx_pair hxR0 (by decide) h1 h2
    have hb_left : ∀ {i j : Fin 3}, i ≠ j → s3b i ∈ R0 → s3b j ∈ R0 → s3a i ∉ W (2 * s + 1) →
        AtLeastTwoCore (spiderThree.toDigraph.outImage R1 \ W (2 * s + 1 + 1)) :=
      fun {i j} hij hbiR0 hbjR0 hai ↦ by
        have haiR1 : s3a i ∈ R1 := mem_R1 hbiR0 (s3_adj_a_b i).symm hai
        by_cases haj : s3a j ∈ W (2 * s + 1)
        · have hcj : s3c j ∉ W (2 * s + 1) := by
            rcases not_both_mem_of_ncard_le_one (hWt (2 * s + 1)).1 (hWt (2 * s + 1)).2
              (s3_distinct_c_a j j) with h1 | h2
            · exact h1
            · exact absurd haj h2
          exact two_of_three_core_survive hW (2 * s + 1 + 1) hij
            (out_R1 haiR1 (s3_adj_x_a i).symm) (out_R1 haiR1 (s3_adj_a_b i))
            (out_R1 (mem_R1 hbjR0 (s3_adj_b_c j) hcj) (s3_adj_b_c j).symm)
        · exact two_of_three_core_survive hW (2 * s + 1 + 1) hij
            (out_R1 haiR1 (s3_adj_x_a i).symm) (out_R1 haiR1 (s3_adj_a_b i))
            (out_R1 (mem_R1 hbjR0 (s3_adj_a_b j).symm haj) (s3_adj_a_b j))
    have hb_case : ∀ {i j : Fin 3}, i ≠ j → s3b i ∈ R0 → s3b j ∈ R0 →
        AtLeastTwoCore (spiderThree.toDigraph.outImage R1 \ W (2 * s + 1 + 1)) :=
      fun {i j} hij hbiR0 hbjR0 ↦ by
        rcases not_both_mem_of_ncard_le_one (hWt (2 * s + 1)).1 (hWt (2 * s + 1)).2
          (s3_distinct_a_a hij) with hai | haj
        · exact hb_left hij hbiR0 hbjR0 hai
        · exact hb_left hij.symm hbjR0 hbiR0 haj
    rcases hu_core with rfl | rfl | rfl | rfl <;> rcases hv_core with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl huv | exact hx_case huR0 | exact hx_case hvR0 |
        exact hb_case (by decide) huR0 hvR0

/-- If a finite simple graph `G` contains `spiderThree` as a subgraph, then
`2 ≤ huntingNumber G.toDigraph`. -/
theorem two_le_huntingNumber_of_not_free_spiderThree {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : ¬ spiderThree.Free G) :
    2 ≤ huntingNumber G.toDigraph := by
  obtain ⟨φ⟩ := SimpleGraph.not_free.mp hG
  refine le_huntingNumber_of_exists_escapeWalk G.toDigraph (k := 1) fun W hW ↦ ?_
  have hWt := strategyUses_iff.mp hW
  let W' : ℕ → Set SpiderThreeV := fun t ↦ φ ⁻¹' W t
  have hW' : StrategyUses W' 1 := strategyUses_iff.mpr fun t ↦ ⟨Set.toFinite _,
    Set.ncard_le_one_iff_subsingleton.mpr
      ((Set.ncard_le_one_iff_subsingleton.mp (hWt t).2).preimage φ.injective)⟩
  have hnotwin : ¬ IsWinningStrategy spiderThree.toDigraph Set.univ W' := fun hwin ↦ by
    obtain ⟨T, hT⟩ := isWinningStrategy_iff.mp hwin
    have hsucc : rabbitTerritory spiderThree.toDigraph Set.univ W' (2 * T) = ∅ :=
      rabbitTerritory_empty_of_le (by omega) hT
    obtain ⟨u, _, _, _, _, hu, _⟩ := spiderThree_atLeastTwoCore_even W' hW' T
    rw [hsucc] at hu; exact hu
  obtain ⟨v, hv⟩ :=
    (not_isWinningStrategy_iff_exists_escapeWalk spiderThree.toDigraph Set.univ W').mp hnotwin
  rw [isEscapeWalk_iff] at hv
  refine ⟨fun t ↦ φ (v t), isEscapeWalk_iff.mpr ⟨Set.mem_univ _, fun t ↦ hv.2.1 t, fun t ↦ ?_⟩⟩
  exact (SimpleGraph.toDigraph_adj _ _ _).mpr
    (φ.toHom.map_rel ((SimpleGraph.toDigraph_adj _ _ _).mp (hv.2.2 t)))

/-! ### Section 4: Acyclic and `3`-Spider-Free Upper Bound (`≤ 4 * n` Rounds) -/

private def shotStrategy {V : Type*} (L : List V) (t : ℕ) : Set V :=
  if h : t < L.length then {L[t]'h} else ∅

private lemma shotStrategy_uses {V : Type*} (L : List V) (t : ℕ) :
    (shotStrategy L t).Finite ∧ (shotStrategy L t).ncard ≤ 1 := by
  by_cases h : t < L.length <;> simp [shotStrategy, h]

private lemma rabbitTerritory_shotStrategy_empty {V : Type*} (G : SimpleGraph V) (L : List V)
    (hL : 1 ≤ L.length)
    (hkill : ∀ v : ℕ → V, (∀ (t : ℕ) (ht : t < L.length), v t ≠ L[t]'ht) →
      (∀ t < L.length - 1, G.Adj (v t) (v (t + 1))) → False) :
    rabbitTerritory G.toDigraph Set.univ (shotStrategy L) (L.length - 1) = ∅ := by
  by_contra hemp
  obtain ⟨v, hv⟩ := (rabbitTerritory_nonempty_iff_exists_finiteEscapeWalk G.toDigraph Set.univ
    (shotStrategy L) (L.length - 1)).mp (Set.nonempty_iff_ne_empty.mpr hemp)
  rw [isFiniteEscapeWalk_iff] at hv
  refine hkill v (fun t ht heq ↦ ?_) fun t ht ↦ (SimpleGraph.toDigraph_adj _ _ _).mp (hv.2.2 t ht)
  have hnot := hv.2.1 t (by omega)
  simp only [shotStrategy, ht, ↓reduceDIte, Set.mem_singleton_iff] at hnot
  exact hnot heq

private def zigZag {W : Type*} (p : W) : List W → List W
  | [] => [p]
  | z :: zs => p :: z :: zigZag p zs

private lemma length_zigZag {W : Type*} (p : W) (zs : List W) :
    (zigZag p zs).length = 2 * zs.length + 1 := by
  induction zs with
  | nil => simp [zigZag]
  | cons z zs ih => simp [zigZag, ih]; omega

private lemma zigZag_getElem_even {W : Type*} (p : W) (zs : List W) (k : ℕ)
    (hk : 2 * k < (zigZag p zs).length) : (zigZag p zs)[2 * k]'hk = p := by
  induction zs generalizing k with
  | nil => have : k = 0 := by simp [zigZag] at hk; omega
           subst this; rfl
  | cons z zs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hk' : 2 * k < (zigZag p zs).length := by rw [length_zigZag] at hk ⊢; simp at hk; omega
      simpa [zigZag, show 2 * (k + 1) = 2 * k + 2 by omega] using ih k hk'

private lemma zigZag_getElem_odd {W : Type*} (p : W) (zs : List W) (k : ℕ)
    (hk : k < zs.length) :
    (zigZag p zs)[2 * k + 1]'(by rw [length_zigZag]; omega) = zs[k]'hk := by
  induction zs generalizing k with
  | nil => cases hk
  | cons z zs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hk' : k < zs.length := by simp at hk; omega
      simpa [zigZag, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega] using ih k hk'

private def sweepAux {W : Type*} {T : SimpleGraph W} {u₀ v₀ : W}
    (P : T.Walk u₀ v₀) (children : ℕ → List W) : ℕ → ℕ → List W
  | _, 0 => []
  | i, k + 1 => zigZag (P.getVert i) (children i) ++ sweepAux P children (i + 1) k

private lemma length_sweepAux {W : Type*} {T : SimpleGraph W} {u₀ v₀ : W}
    (P : T.Walk u₀ v₀) (children : ℕ → List W) (i k : ℕ) :
    (sweepAux P children i k).length =
      ∑ j ∈ Finset.range k, (2 * (children (i + j)).length + 1) := by
  induction k generalizing i with
  | zero => simp [sweepAux]
  | succ k ih =>
    simp only [sweepAux, List.length_append, length_zigZag, ih, Finset.sum_range_succ']
    have hsum : ∑ x ∈ Finset.range k, (2 * (children (i + 1 + x)).length + 1) =
        ∑ x ∈ Finset.range k, (2 * (children (i + (x + 1))).length + 1) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [add_assoc, add_comm 1 x]
    rw [hsum]; simp [add_comm]

private lemma length_sweepAux_mod_two {W : Type*} {T : SimpleGraph W} {u₀ v₀ : W}
    (P : T.Walk u₀ v₀) (children : ℕ → List W) (i k : ℕ) :
    (sweepAux P children i k).length % 2 = k % 2 := by
  induction k generalizing i with
  | zero => simp [sweepAux]
  | succ k ih =>
    simp only [sweepAux, List.length_append, length_zigZag]; have := ih (i + 1); omega

private lemma length_sweepAux_pos {W : Type*} {T : SimpleGraph W} {u₀ v₀ : W}
    (P : T.Walk u₀ v₀) (children : ℕ → List W) (i : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ (sweepAux P children i k).length := by
  cases k with
  | zero => omega
  | succ k => simp [sweepAux, length_zigZag]; omega

private lemma coloringTwo_walk_mod {W : Type*} {T : SimpleGraph W}
    (col : T.Coloring (Fin 2)) (u : ℕ → W) {N : ℕ} (hu : ∀ t < N, T.Adj (u t) (u (t + 1))) :
    ∀ t ≤ N, (col (u t)).1 = ((col (u 0)).1 + t) % 2 := by
  intro t ht
  induction t with
  | zero => simp [Nat.mod_eq_of_lt (col (u 0)).2]
  | succ t ih =>
    have hne : (col (u t)).1 ≠ (col (u (t + 1))).1 :=
      fun h ↦ col.valid (hu t (by omega)) (Fin.ext h)
    have h1 := ih (by omega); have hb1 := (col (u t)).2; have hb2 := (col (u (t + 1))).2
    omega

private lemma coloringTwoOfVert_getVert {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) {u₀ v₀ : W} (p : T.Walk u₀ v₀) :
    ∀ i ≤ p.length, (hT.coloringTwoOfVert u₀ (p.getVert i)).1 = i % 2 := by
  intro i hi
  induction i with
  | zero => rw [SimpleGraph.Walk.getVert_zero]; change T.dist u₀ u₀ % 2 = 0 % 2; simp
  | succ i ih =>
    have hne : (hT.coloringTwoOfVert u₀ (p.getVert i)).1 ≠
        (hT.coloringTwoOfVert u₀ (p.getVert (i + 1))).1 :=
      fun h ↦ (hT.coloringTwoOfVert u₀).valid (p.adj_getVert_succ (by omega)) (Fin.ext h)
    have h1 := ih (by omega); have hb := (hT.coloringTwoOfVert u₀ (p.getVert (i + 1))).2
    omega

private lemma isPath_length_eq_dist {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) {a b : W} {q : T.Walk a b} (hq : q.IsPath) : q.length = T.dist a b := by
  classical
  refine le_antisymm ?_ (SimpleGraph.dist_le q)
  obtain ⟨r, hr⟩ := hT.connected.exists_walk_length_eq_dist a b
  have heq : (⟨q, hq⟩ : T.Path a b) = r.toPath := (hT.isAcyclic.subsingleton_path a b).elim _ _
  exact (congrArg (fun p : T.Path a b ↦ p.1.length) heq) ▸ (r.length_bypass_le_length.trans_eq hr)

private lemma isPath_append_of_inter {W : Type*} {G : SimpleGraph W} {u m v : W}
    {p : G.Walk u m} {q : G.Walk m v} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ x, x ∈ p.support → x ∈ q.support → x = m) : (p.append q).IsPath := by
  rw [SimpleGraph.Walk.isPath_append]
  refine ⟨hp, hq.tail, List.disjoint_left.mpr fun x hxp hxq ↦ ?_⟩
  cases q with
  | nil => simp at hxq
  | cons hadj q' =>
    have hxm : x = m := hinter x hxp (List.mem_cons_of_mem _ hxq)
    subst hxm; simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hxq
    exact ((SimpleGraph.Walk.cons_isPath_iff hadj q').mp hq).2 hxq

private noncomputable def treePath {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (a b : W) : T.Walk a b := (hT.existsUnique_path a b).choose

private lemma treePath_isPath {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (a b : W) : (treePath hT a b).IsPath :=
  (hT.existsUnique_path a b).choose_spec.1

private lemma eq_treePath_of_isPath {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) {a b : W} {q : T.Walk a b} (hq : q.IsPath) : q = treePath hT a b :=
  (hT.existsUnique_path a b).choose_spec.2 q hq

private lemma treePath_support_subset_of_mem {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) {u₀ v₀ : W} {P : T.Walk u₀ v₀} (hP : P.IsPath)
    {a b : W} (ha : a ∈ P.support) (hb : b ∈ P.support) :
    (treePath hT a b).support ⊆ P.support := by
  classical
  have hb' : b ∈ (P.takeUntil a ha).support ∨ b ∈ (P.dropUntil a ha).support := by
    rw [← SimpleGraph.Walk.mem_support_append_iff, P.take_spec ha]; exact hb
  rcases hb' with hb1 | hb2
  · rw [← eq_treePath_of_isPath hT ((hP.takeUntil ha).dropUntil hb1).reverse]
    intro z hz; rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    exact P.support_takeUntil_subset_support ha
      ((P.takeUntil a ha).support_dropUntil_subset_support hb1 hz)
  · rw [← eq_treePath_of_isPath hT ((hP.dropUntil ha).takeUntil hb2)]
    intro z hz
    exact P.support_dropUntil_subset_support ha
      ((P.dropUntil a ha).support_takeUntil_subset_support hb2 hz)

section Spine
variable {W : Type*} [Finite W] {T : SimpleGraph W}

private noncomputable def spineProj {u₀ v₀ : W} (P : T.Walk u₀ v₀) (x : W) : W := by
  classical
  let _ := Fintype.ofFinite W
  exact (Finset.exists_min_image P.support.toFinset (T.dist x)
    ⟨u₀, List.mem_toFinset.mpr P.start_mem_support⟩).choose

private lemma spineProj_spec {u₀ v₀ : W} (P : T.Walk u₀ v₀) (x : W) :
    spineProj P x ∈ P.support ∧ ∀ y ∈ P.support, T.dist x (spineProj P x) ≤ T.dist x y := by
  classical
  let _ := Fintype.ofFinite W
  have h := (Finset.exists_min_image P.support.toFinset (T.dist x)
    ⟨u₀, List.mem_toFinset.mpr P.start_mem_support⟩).choose_spec
  exact ⟨List.mem_toFinset.mp h.1, fun y hy ↦ h.2 y (List.mem_toFinset.mpr hy)⟩

private lemma treePath_spineProj_inter (hT : T.IsTree) {u₀ v₀ : W} (P : T.Walk u₀ v₀)
    (x z : W) (hzq : z ∈ (treePath hT (spineProj P x) x).support) (hzP : z ∈ P.support) :
    z = spineProj P x := by
  classical
  let q := treePath hT (spineProj P x) x
  have hlen : (q.takeUntil z hzq).length + (q.dropUntil z hzq).length = q.length := by
    rw [← SimpleGraph.Walk.length_append, q.take_spec hzq]
  have hqlen : q.length = T.dist (spineProj P x) x :=
    isPath_length_eq_dist hT (treePath_isPath hT _ _)
  have hdist_xz : T.dist x z ≤ (q.dropUntil z hzq).length := by
    simpa [SimpleGraph.Walk.length_reverse] using SimpleGraph.dist_le (q.dropUntil z hzq).reverse
  have hmin : T.dist (spineProj P x) x ≤ T.dist x z := by
    rw [SimpleGraph.dist_comm]; exact (spineProj_spec P x).2 z hzP
  exact ((SimpleGraph.Walk.nil_takeUntil q hzq).mp
    (SimpleGraph.Walk.length_eq_zero_iff.mp (by omega))).symm

private lemma spineProj_eq_of_isPath_inter (hT : T.IsTree) {u₀ v₀ : W} {P : T.Walk u₀ v₀}
    (hP : P.IsPath) {x y : W} (hy : y ∈ P.support) {r : T.Walk y x} (hr : r.IsPath)
    (hinter : ∀ z ∈ r.support, z ∈ P.support → z = y) : y = spineProj P x := by
  let s := treePath hT (spineProj P x) y
  have hsub := treePath_support_subset_of_mem hT hP (spineProj_spec P x).1 hy
  have happ : (s.append r).IsPath :=
    isPath_append_of_inter (treePath_isPath hT _ _) hr fun z hzs hzr ↦ hinter z hzr (hsub hzs)
  have hy_supp : y ∈ (treePath hT (spineProj P x) x).support := by
    rw [← eq_treePath_of_isPath hT happ, SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inr r.start_mem_support
  exact treePath_spineProj_inter hT P x y hy_supp hy

private lemma spineProj_eq_self_of_mem (hT : T.IsTree) {u₀ v₀ : W} {P : T.Walk u₀ v₀}
    (hP : P.IsPath) {x : W} (hx : x ∈ P.support) : spineProj P x = x :=
  (spineProj_eq_of_isPath_inter hT hP hx SimpleGraph.Walk.IsPath.nil
    fun z hz _ ↦ by simpa using hz).symm

private noncomputable def spineIdx {u₀ v₀ : W} (P : T.Walk u₀ v₀) (x : W) : ℕ := by
  classical
  exact P.support.idxOf (spineProj P x)

private noncomputable def offDepth (hT : T.IsTree) {u₀ v₀ : W} (P : T.Walk u₀ v₀) (x : W) : ℕ :=
  (treePath hT (spineProj P x) x).length

private lemma spineProj_eq_of_adj_mem (hT : T.IsTree) {u₀ v₀ : W} {P : T.Walk u₀ v₀}
    (hP : P.IsPath) {y x : W} (hy : y ∈ P.support) (hx : x ∉ P.support) (hadj : T.Adj y x) :
    spineProj P x = y ∧ offDepth hT P x = 1 := by
  have hy_eq : y = spineProj P x :=
    spineProj_eq_of_isPath_inter hT hP hy hadj.isPath_toWalk fun z hz hzP ↦ by
      simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · rfl
      · exact absurd hzP hx
  refine ⟨hy_eq.symm, ?_⟩
  change (treePath hT (spineProj P x) x).length = 1
  rw [isPath_length_eq_dist hT (treePath_isPath hT _ _), ← hy_eq, SimpleGraph.dist_eq_one_iff_adj]
  exact hadj

private lemma spineProj_eq_of_adj_not_mem (hT : T.IsTree) {u₀ v₀ : W} {P : T.Walk u₀ v₀}
    (hP : P.IsPath) {x x' : W} (hx' : x' ∉ P.support) (hadj : T.Adj x x') :
    spineProj P x = spineProj P x' := by
  classical
  let q := treePath hT (spineProj P x) x; have hq := treePath_isPath hT (spineProj P x) x
  by_cases hmem : x' ∈ q.support
  · exact spineProj_eq_of_isPath_inter hT hP (spineProj_spec P x).1 (hq.takeUntil hmem)
      fun z hz hzP ↦
        treePath_spineProj_inter hT P x z (q.support_takeUntil_subset_support hmem hz) hzP
  · refine spineProj_eq_of_isPath_inter hT hP (spineProj_spec P x).1 (hq.concat hmem hadj)
      fun z hz hzP ↦ ?_
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hzq | rfl
    · exact treePath_spineProj_inter hT P x z hzq hzP
    · exact absurd hzP hx'

private lemma spineIdx_le_length {u₀ v₀ : W} (P : T.Walk u₀ v₀) (x : W) :
    spineIdx P x ≤ P.length := by
  classical
  have hlt := List.idxOf_lt_length_of_mem (spineProj_spec P x).1
  rw [P.length_support] at hlt; exact Nat.lt_succ_iff.mp hlt

private lemma getVert_spineIdx {u₀ v₀ : W} (P : T.Walk u₀ v₀) (x : W) :
    P.getVert (spineIdx P x) = spineProj P x := by
  classical
  exact P.getVert_support_idxOf (spineProj_spec P x).1

private lemma offDepth_eq_zero_iff (hT : T.IsTree) {u₀ v₀ : W} {P : T.Walk u₀ v₀}
    (hP : P.IsPath) (x : W) : offDepth hT P x = 0 ↔ x ∈ P.support := by
  constructor
  · intro h
    rw [← (SimpleGraph.Walk.length_eq_zero_iff.mp h).eq]; exact (spineProj_spec P x).1
  · intro hx; change (treePath hT (spineProj P x) x).length = 0
    rw [isPath_length_eq_dist hT (treePath_isPath hT _ _), spineProj_eq_self_of_mem hT hP hx,
      SimpleGraph.dist_self]

private lemma spineIdx_eq_dist_of_mem (hT : T.IsTree) {u₀ v₀ : W} {P : T.Walk u₀ v₀}
    (hP : P.IsPath) {u : W} (hu : u ∈ P.support) : spineIdx P u = T.dist u₀ u := by
  classical
  have h1 : (P.takeUntil u hu).length = spineIdx P u := by
    rw [P.length_takeUntil hu]; simp [spineIdx, spineProj_eq_self_of_mem hT hP hu]
  rw [← h1]; exact isPath_length_eq_dist hT (hP.takeUntil hu)

private lemma spineIdx_adj_cases (hT : T.IsTree) {u₀ v₀ : W} {P : T.Walk u₀ v₀}
    (hP : P.IsPath) {u v : W} (hadj : T.Adj u v) :
    spineIdx P u = spineIdx P v ∨ (u ∈ P.support ∧ v ∈ P.support ∧
      (spineIdx P u + 1 = spineIdx P v ∨ spineIdx P v + 1 = spineIdx P u)) := by
  classical
  by_cases hu : u ∈ P.support <;> by_cases hv : v ∈ P.support
  · right; refine ⟨hu, hv, ?_⟩
    rw [spineIdx_eq_dist_of_mem hT hP hu, spineIdx_eq_dist_of_mem hT hP hv]
    have hdiff := hadj.diff_dist_adj (u := u₀); have hne := hT.dist_ne_of_adj u₀ hadj; omega
  · left; simp [spineIdx, (spineProj_eq_of_adj_mem hT hP hu hv hadj).1,
      spineProj_eq_self_of_mem hT hP hu]
  · left; simp [spineIdx, (spineProj_eq_of_adj_mem hT hP hv hu hadj.symm).1,
      spineProj_eq_self_of_mem hT hP hv]
  · left; simp [spineIdx, spineProj_eq_of_adj_not_mem hT hP hv hadj]

private lemma offDepth_le_bounds (hT : T.IsTree) {u₀ v₀ : W} {P : T.Walk u₀ v₀}
    (hP : P.IsPath)
    (hP_max : ∀ (u' v' : W) (P' : T.Walk u' v'), P'.IsPath → P'.length ≤ P.length) (x : W) :
    offDepth hT P x ≤ spineIdx P x ∧ offDepth hT P x ≤ P.length - spineIdx P x := by
  classical
  let y := spineProj P x; have hy := (spineProj_spec P x).1
  let P₁ := P.takeUntil y hy; let P₂ := P.dropUntil y hy
  have hlen_sum : P₁.length + P₂.length = P.length := by
    rw [← SimpleGraph.Walk.length_append, P.take_spec hy]
  have hP1_len : P₁.length = spineIdx P x := P.length_takeUntil hy
  let q := treePath hT y x; have hq := treePath_isPath hT y x
  have hmax1 := hP_max u₀ x (P₁.append q) (isPath_append_of_inter (hP.takeUntil hy) hq
    fun z hz1 hz2 ↦
      treePath_spineProj_inter hT P x z hz2 (P.support_takeUntil_subset_support hy hz1))
  have hmax2 := hP_max x v₀ (q.reverse.append P₂) (isPath_append_of_inter hq.reverse
    (hP.dropUntil hy) fun z hz1 hz2 ↦ by
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz1
      exact treePath_spineProj_inter hT P x z hz1 (P.support_dropUntil_subset_support hy hz2))
  rw [SimpleGraph.Walk.length_append] at hmax1 hmax2
  rw [SimpleGraph.Walk.length_reverse] at hmax2
  change q.length ≤ spineIdx P x ∧ q.length ≤ P.length - spineIdx P x; omega

private lemma offDepth_le_two (hT : T.IsTree) (hfree : spiderThree.Free T) {u₀ v₀ : W}
    {P : T.Walk u₀ v₀} (hP : P.IsPath)
    (hP_max : ∀ (u' v' : W) (P' : T.Walk u' v'), P'.IsPath → P'.length ≤ P.length) (x : W) :
    offDepth hT P x ≤ 2 := by
  classical
  by_contra hgt; push Not at hgt
  obtain ⟨hb1, hb2⟩ := offDepth_le_bounds hT hP hP_max x
  let y := spineProj P x; have hy := (spineProj_spec P x).1
  let L₀ := (P.takeUntil y hy).reverse; let L₁ := P.dropUntil y hy; let L₂ := treePath hT y x
  have hL0 := (hP.takeUntil hy).reverse; have hL1 := hP.dropUntil hy
  have hL2 := treePath_isPath hT y x
  have htake : (P.takeUntil y hy).length = spineIdx P x := P.length_takeUntil hy
  have hL0_len : 3 ≤ L₀.length := by rw [SimpleGraph.Walk.length_reverse, htake]; omega
  have hL1_len : 3 ≤ L₁.length := by
    have hsum : (P.takeUntil y hy).length + L₁.length = P.length := by
      rw [← SimpleGraph.Walk.length_append, P.take_spec hy]
    omega
  have hL2_len : 3 ≤ L₂.length := hgt
  let f : SpiderThreeV → W
    | none => y
    | some ⟨0, k⟩ => L₀.getVert (k.1 + 1)
    | some ⟨1, k⟩ => L₁.getVert (k.1 + 1)
    | some ⟨2, k⟩ => L₂.getVert (k.1 + 1)
  have hf_adj : ∀ a b : SpiderThreeV, spiderThree.Adj a b → T.Adj (f a) (f b) := by
    intro a b hab
    rcases a with _ | ⟨ia, ka⟩ <;> rcases b with _ | ⟨ib, kb⟩
    · simp at hab
    · simp only [spiderThree_adj_none_some] at hab
      fin_cases ib <;> dsimp [f] <;> rw [hab]
      · simpa [L₀.getVert_zero] using L₀.adj_getVert_succ (by omega : 0 < L₀.length)
      · simpa [L₁.getVert_zero] using L₁.adj_getVert_succ (by omega : 0 < L₁.length)
      · simpa [L₂.getVert_zero] using L₂.adj_getVert_succ (by omega : 0 < L₂.length)
    · simp only [spiderThree_adj_some_none] at hab
      fin_cases ia <;> dsimp [f] <;> rw [hab] <;> symm
      · simpa [L₀.getVert_zero] using L₀.adj_getVert_succ (by omega : 0 < L₀.length)
      · simpa [L₁.getVert_zero] using L₁.adj_getVert_succ (by omega : 0 < L₁.length)
      · simpa [L₂.getVert_zero] using L₂.adj_getVert_succ (by omega : 0 < L₂.length)
    · simp only [spiderThree_adj_some_some] at hab
      rcases hab with ⟨rfl, hk | hk⟩ <;> fin_cases ia <;> dsimp [f] <;> rw [← hk]
      · exact L₀.adj_getVert_succ (by omega)
      · exact L₁.adj_getVert_succ (by omega)
      · exact L₂.adj_getVert_succ (by omega)
      · exact (L₀.adj_getVert_succ (by omega)).symm
      · exact (L₁.adj_getVert_succ (by omega)).symm
      · exact (L₂.adj_getVert_succ (by omega)).symm
  have ne_y : ∀ {a : W} {q : T.Walk y a}, q.IsPath → 3 ≤ q.length →
      ∀ k : Fin 3, q.getVert (k.1 + 1) ≠ y := fun hq hq3 k heq ↦ by
    have := (hq.getVert_eq_start_iff (by omega)).mp heq; omega
  have ne_disj : ∀ {a b : W} {p : T.Walk y a} {q : T.Walk y b},
      p.IsPath → q.IsPath → 3 ≤ p.length → 3 ≤ q.length →
      (∀ z ∈ p.support, z ∈ q.support → z = y) →
      ∀ k₁ k₂ : Fin 3, p.getVert (k₁.1 + 1) ≠ q.getVert (k₂.1 + 1) :=
    fun {a b p q} hp hq hp3 hq3 hinter k₁ k₂ heq ↦
      ne_y hp hp3 k₁ (hinter _ (p.getVert_mem_support _) (heq ▸ q.getVert_mem_support _))
  have h01_inter : ∀ z ∈ L₀.support, z ∈ L₁.support → z = y := fun z hz0 hz1 ↦ by
    have hz0' : z ∈ (P.takeUntil y hy).support := by simpa [L₀] using hz0
    have hdisj : (P.takeUntil y hy).support.Disjoint L₁.support.tail := by
      have := hP; rw [← P.take_spec hy, SimpleGraph.Walk.isPath_append] at this; exact this.2.2
    have hnotnil : ¬ L₁.Nil := fun hn ↦ by have := hn.length_eq_zero; omega
    rw [← SimpleGraph.Walk.cons_support_tail hnotnil, List.mem_cons] at hz1
    rcases hz1 with rfl | htail
    · rfl
    · rw [SimpleGraph.Walk.support_tail_of_not_nil _ hnotnil] at htail
      exact absurd htail (List.disjoint_left.mp hdisj hz0')
  have h02_inter : ∀ z ∈ L₀.support, z ∈ L₂.support → z = y := fun z hz0 hz2 ↦
    treePath_spineProj_inter hT P x z hz2
      (P.support_takeUntil_subset_support hy (by simpa [L₀] using hz0))
  have h12_inter : ∀ z ∈ L₁.support, z ∈ L₂.support → z = y := fun z hz1 hz2 ↦
    treePath_spineProj_inter hT P x z hz2 (P.support_dropUntil_subset_support hy hz1)
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    rcases a with _ | ⟨ia, ka⟩ <;> rcases b with _ | ⟨ib, kb⟩
    · rfl
    · fin_cases ib <;> [exact absurd hab.symm (ne_y hL0 hL0_len kb);
        exact absurd hab.symm (ne_y hL1 hL1_len kb); exact absurd hab.symm (ne_y hL2 hL2_len kb)]
    · fin_cases ia <;> [exact absurd hab (ne_y hL0 hL0_len ka);
        exact absurd hab (ne_y hL1 hL1_len ka); exact absurd hab (ne_y hL2 hL2_len ka)]
    · fin_cases ia <;> fin_cases ib
      · dsimp only [f] at hab
        have hka : ka.1 + 1 ≤ L₀.length := by have := ka.2; omega
        have hkb : kb.1 + 1 ≤ L₀.length := by have := kb.2; omega
        have := hL0.getVert_injOn hka hkb hab
        congr 2; ext; omega
      · exact absurd hab (ne_disj hL0 hL1 hL0_len hL1_len h01_inter ka kb)
      · exact absurd hab (ne_disj hL0 hL2 hL0_len hL2_len h02_inter ka kb)
      · exact absurd hab.symm (ne_disj hL0 hL1 hL0_len hL1_len h01_inter kb ka)
      · dsimp only [f] at hab
        have hka : ka.1 + 1 ≤ L₁.length := by have := ka.2; omega
        have hkb : kb.1 + 1 ≤ L₁.length := by have := kb.2; omega
        have := hL1.getVert_injOn hka hkb hab
        congr 2; ext; omega
      · exact absurd hab (ne_disj hL1 hL2 hL1_len hL2_len h12_inter ka kb)
      · exact absurd hab.symm (ne_disj hL0 hL2 hL0_len hL2_len h02_inter kb ka)
      · exact absurd hab.symm (ne_disj hL1 hL2 hL1_len hL2_len h12_inter kb ka)
      · dsimp only [f] at hab
        have hka : ka.1 + 1 ≤ L₂.length := by have := ka.2; omega
        have hkb : kb.1 + 1 ≤ L₂.length := by have := kb.2; omega
        have := hL2.getVert_injOn hka hkb hab
        congr 2; ext; omega
  exact hfree ⟨⟨⟨f, fun h ↦ hf_adj _ _ h⟩, hf_inj⟩⟩

private lemma offDepth_two_parent_and_adj (hT : T.IsTree) (hfree : spiderThree.Free T)
    {u₀ v₀ : W} {P : T.Walk u₀ v₀} (hP : P.IsPath)
    (hP_max : ∀ (u' v' : W) (P' : T.Walk u' v'), P'.IsPath → P'.length ≤ P.length)
    {x : W} (hx : offDepth hT P x = 2) :
    let z := (treePath hT (spineProj P x) x).getVert 1
    spineIdx P z = spineIdx P x ∧ offDepth hT P z = 1 ∧
      T.Adj (P.getVert (spineIdx P x)) z ∧ T.Adj z x ∧ ∀ u : W, T.Adj x u → u = z := by
  classical
  intro z; let y := spineProj P x; let q := treePath hT y x
  have hq := treePath_isPath hT y x; have hqlen : q.length = 2 := hx
  have hadj_yz : T.Adj y z := by
    simpa [q, y, z] using q.adj_getVert_succ (by omega : 0 < q.length)
  have hadj_zx : T.Adj z x := by
    have h := q.adj_getVert_succ (by omega : 1 < q.length)
    rw [show (1 + 1 : ℕ) = q.length by omega, q.getVert_length] at h; simpa [q, z] using h
  have hz_notP : z ∉ P.support := fun hzP ↦ by
    have hzeq := treePath_spineProj_inter hT P x z (q.getVert_mem_support 1) hzP
    change T.Adj (spineProj P x) z at hadj_yz
    rw [hzeq] at hadj_yz; exact T.loopless.irrefl _ hadj_yz
  have hsp_z := spineProj_eq_of_adj_mem hT hP (spineProj_spec P x).1 hz_notP hadj_yz
  refine ⟨by simp [spineIdx, hsp_z.1], hsp_z.2, (getVert_spineIdx P x) ▸ hadj_yz, hadj_zx,
    fun u hadj ↦ ?_⟩
  have hx_notP : x ∉ P.support := fun h ↦ by
    have := (offDepth_eq_zero_iff hT hP x).mpr h; omega
  have hu_notP : u ∉ P.support := fun huP ↦ by
    have := (spineProj_eq_of_adj_mem hT hP huP hx_notP hadj.symm).2; omega
  have huq : u ∈ q.support := by
    by_contra huq
    have hr : (q.concat hadj).IsPath := hq.concat huq hadj
    have hinter := spineProj_eq_of_isPath_inter hT hP (spineProj_spec P x).1 hr
      fun w hw hwP ↦ by
        rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw
        rcases hw with hwq | rfl
        · exact treePath_spineProj_inter hT P x w hwq hwP
        · exact absurd hwP hu_notP
    have hdep_u : offDepth hT P u = 3 := by
      change (treePath hT (spineProj P u) u).length = 3
      rw [isPath_length_eq_dist hT (treePath_isPath hT _ _), ← hinter,
        ← isPath_length_eq_dist hT hr]; simp [q, hqlen]
    have := offDepth_le_two hT hfree hP hP_max u; omega
  obtain ⟨m, hmu, hmle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp huq
  have hm2 : m ≤ 2 := hqlen ▸ hmle
  have hm0 : m ≠ 0 := fun h0 ↦ by
    subst h0; rw [q.getVert_zero] at hmu; exact hu_notP (hmu ▸ (spineProj_spec P x).1)
  have hm2' : m ≠ 2 := fun h2 ↦ by
    subst h2; rw [show q.getVert 2 = x by rw [← hqlen]; exact q.getVert_length] at hmu
    exact T.loopless.irrefl x (hmu ▸ hadj)
  have hm1 : m = 1 := by omega
  subst hm1; exact hmu.symm

private lemma offDepth_one_adj_mem_iff (hT : T.IsTree) {u₀ v₀ : W} (P : T.Walk u₀ v₀)
    {z : W} (hz : offDepth hT P z = 1) : T.Adj (P.getVert (spineIdx P z)) z := by
  let q := treePath hT (spineProj P z) z
  have hadj := q.adj_getVert_succ (by change 0 < offDepth hT P z; omega)
  have hq1 : q.getVert 1 = z := by
    rw [show (1 : ℕ) = q.length from hz.symm]; exact q.getVert_length
  rw [q.getVert_zero, hq1] at hadj; rw [getVert_spineIdx P z]; exact hadj

private lemma spineIdx_one_adj_not_mem_spine_dep (hT : T.IsTree) (hfree : spiderThree.Free T)
    {u₀ v₀ : W} {P : T.Walk u₀ v₀} (hP : P.IsPath)
    (hP_max : ∀ (u' v' : W) (P' : T.Walk u' v'), P'.IsPath → P'.length ≤ P.length)
    {z w : W} (hz_dep : offDepth hT P z = 1)
    (hw_ne : w ≠ P.getVert (spineIdx P z)) (hadj : T.Adj z w) :
    spineIdx P w = spineIdx P z ∧ offDepth hT P w = 2 := by
  have hz_notP : z ∉ P.support := fun h ↦ by
    have := (offDepth_eq_zero_iff hT hP z).mpr h; omega
  have hw_notP : w ∉ P.support := fun hwP ↦
    hw_ne (by rw [getVert_spineIdx, (spineProj_eq_of_adj_mem hT hP hwP hz_notP hadj.symm).1])
  have hsp_eq := spineProj_eq_of_adj_not_mem hT hP hw_notP hadj
  have hdist_ne := hT.dist_ne_of_adj (spineProj P z) hadj
  have hlen_z : offDepth hT P z = T.dist (spineProj P z) z :=
    isPath_length_eq_dist hT (treePath_isPath hT _ _)
  have hlen_w : offDepth hT P w = T.dist (spineProj P z) w := by
    change (treePath hT (spineProj P w) w).length = _
    rw [← hsp_eq]; exact isPath_length_eq_dist hT (treePath_isPath hT _ _)
  have hne0 : offDepth hT P w ≠ 0 := fun h0 ↦ hw_notP ((offDepth_eq_zero_iff hT hP w).mp h0)
  have hle2 := offDepth_le_two hT hfree hP hP_max w
  exact ⟨by simp [spineIdx, hsp_eq], by omega⟩

private lemma zigZag_eliminates (hT : T.IsTree) (hfree : spiderThree.Free T) {u₀ v₀ : W}
    {P : T.Walk u₀ v₀} (hP : P.IsPath)
    (hP_max : ∀ (u' v' : W) (P' : T.Walk u' v'), P'.IsPath → P'.length ≤ P.length)
    {i : ℕ} (hid : i < P.length) (zs : List W)
    (hzs : ∀ z : W, spineIdx P z = i ∧ offDepth hT P z = 1 → z ∈ zs)
    (hzs_spec : ∀ z ∈ zs, spineIdx P z = i ∧ offDepth hT P z = 1)
    (u : ℕ → W) (hu_idx : i ≤ spineIdx P (u 0))
    (hu_col : (hT.coloringTwoOfVert u₀ (u 0)).1 = i % 2)
    (hu_shot : ∀ s (hs : s < (zigZag (P.getVert i) zs).length),
      u s ≠ (zigZag (P.getVert i) zs)[s]'hs)
    (hu_adj : ∀ s < (zigZag (P.getVert i) zs).length - 1, T.Adj (u s) (u (s + 1))) :
    i + 1 ≤ spineIdx P (u ((zigZag (P.getVert i) zs).length - 1)) := by
  set L := zigZag (P.getVert i) zs; set M := L.length
  have hM : M = 2 * zs.length + 1 := length_zigZag _ _
  have hcol_pi : (hT.coloringTwoOfVert u₀ (P.getVert i)).1 = i % 2 :=
    coloringTwoOfVert_getVert hT P i (by omega)
  have hcol_u : ∀ s < M, (hT.coloringTwoOfVert u₀ (u s)).1 = (i + s) % 2 := fun s hs ↦ by
    have := coloringTwo_walk_mod (hT.coloringTwoOfVert u₀) u hu_adj s (by omega); omega
  have hu_ne_pi : ∀ s < M, u s ≠ P.getVert i := fun s hs ↦ by
    by_cases hev : s % 2 = 0
    · have hk2 : 2 * (s / 2) < L.length := by change 2 * (s / 2) < M; omega
      have hshot := hu_shot s hs
      have hget : L[s]'hs = P.getVert i := by
        simpa [L, show 2 * (s / 2) = s by omega] using
          zigZag_getElem_even (P.getVert i) zs (s / 2) hk2
      rwa [hget] at hshot
    · intro heq; have h1 := hcol_u s hs; rw [heq, hcol_pi] at h1; omega
  have hu_ge : ∀ s < M, i ≤ spineIdx P (u s) := fun s hs ↦ by
    induction s with
    | zero => exact hu_idx
    | succ s ih =>
      have hprev := ih (by omega)
      rcases spineIdx_adj_cases hT hP (hu_adj s (by omega)) with hsame | ⟨huP, _, hstep⟩
      · omega
      · rcases hstep with h1 | h2
        · omega
        · by_contra hlt; push Not at hlt
          have hi_eq : spineIdx P (u s) = i := by omega
          exact hu_ne_pi s (by omega)
            (by rw [← spineProj_eq_self_of_mem hT hP huP, ← getVert_spineIdx P (u s), hi_eq])
  have hnot_child : ∀ (k : ℕ) (hk : k < zs.length) (t : ℕ), t < M → 2 * k + 2 ≤ t →
      u t ≠ zs[k]'hk ∧ ¬ T.Adj (zs[k]'hk) (u t) := by
    intro k hk; set z := zs[k]'hk
    obtain ⟨hz_idx, hz_dep⟩ := hzs_spec z (List.getElem_mem hk)
    have hz_adj_pi : T.Adj (P.getVert i) z := by
      have := offDepth_one_adj_mem_iff hT P hz_dep; rwa [hz_idx] at this
    have hcol_z : (hT.coloringTwoOfVert u₀ z).1 = (i + 1) % 2 := by
      have hne : (hT.coloringTwoOfVert u₀ (P.getVert i)).1 ≠
          (hT.coloringTwoOfVert u₀ z).1 :=
        fun h ↦ (hT.coloringTwoOfVert u₀).valid hz_adj_pi (Fin.ext h)
      have hb := (hT.coloringTwoOfVert u₀ z).2; omega
    intro t ht hle; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero =>
      have hne_z : u (2 * k + 2) ≠ z := fun heq ↦ by
        have h1 := hcol_u (2 * k + 2) ht; rw [heq, hcol_z] at h1; omega
      refine ⟨hne_z, fun hadj ↦ ?_⟩
      have h1 := spineIdx_one_adj_not_mem_spine_dep hT hfree hP hP_max hz_dep
        (by rw [hz_idx]; exact hu_ne_pi (2 * k + 2) ht) hadj
      obtain ⟨_, _, _, _, huniq⟩ := offDepth_two_parent_and_adj hT hfree hP hP_max h1.2
      have hshot := hu_shot (2 * k + 1) (by omega)
      have hget : L[2 * k + 1]'(by omega) = z := by
        simpa [L, z] using zigZag_getElem_odd (P.getVert i) zs k hk
      rw [hget] at hshot
      exact hshot ((huniq _ (hu_adj (2 * k + 1) (by omega)).symm).trans (huniq z hadj.symm).symm)
    | succ d ih =>
      have hprev := ih (by omega) (by omega)
      have hadj_step := hu_adj (2 * k + 2 + d) (by omega)
      have hne_z : u (2 * k + 2 + (d + 1)) ≠ z := fun heq ↦ by
        rw [show 2 * k + 2 + (d + 1) = 2 * k + 2 + d + 1 by omega] at heq
        rw [heq] at hadj_step; exact hprev.2 hadj_step.symm
      refine ⟨hne_z, fun hadj_z ↦ ?_⟩
      have h1 := spineIdx_one_adj_not_mem_spine_dep hT hfree hP hP_max hz_dep
        (by rw [hz_idx]; exact hu_ne_pi _ ht) hadj_z
      obtain ⟨_, _, _, _, huniq⟩ := offDepth_two_parent_and_adj hT hfree hP hP_max h1.2
      exact hprev.1 ((huniq (u (2 * k + 2 + d))
        (by simpa [Nat.add_assoc] using hadj_step.symm)).trans (huniq z hadj_z.symm).symm)
  have hge_last := hu_ge (M - 1) (by omega)
  have hne_last_pi := hu_ne_pi (M - 1) (by omega)
  have hne_last_idx : spineIdx P (u (M - 1)) ≠ i := fun hidx ↦ by
    set w := u (M - 1); have hle2 := offDepth_le_two hT hfree hP hP_max w
    rcases show offDepth hT P w = 0 ∨ offDepth hT P w = 1 ∨ offDepth hT P w = 2 by omega with
      h0 | h1 | h2
    · have hwP := (offDepth_eq_zero_iff hT hP w).mp h0
      exact hne_last_pi
        (by rw [← spineProj_eq_self_of_mem hT hP hwP, ← getVert_spineIdx P w, hidx])
    · obtain ⟨k, hk, hzk⟩ := List.mem_iff_getElem.mp (hzs w ⟨hidx, h1⟩)
      exact (hnot_child k hk (M - 1) (by omega) (by omega)).1 hzk.symm
    · obtain ⟨hz_idx, hz_dep, _, hadj_zw, _⟩ := offDepth_two_parent_and_adj hT hfree hP hP_max h2
      obtain ⟨k, hk, hzk⟩ := List.mem_iff_getElem.mp (hzs _ ⟨hidx ▸ hz_idx, hz_dep⟩)
      exact (hnot_child k hk (M - 1) (by omega) (by omega)).2 (hzk ▸ hadj_zw)
  omega

private lemma sweepAux_eliminates (hT : T.IsTree) (hfree : spiderThree.Free T) {u₀ v₀ : W}
    {P : T.Walk u₀ v₀} (hP : P.IsPath)
    (hP_max : ∀ (u' v' : W) (P' : T.Walk u' v'), P'.IsPath → P'.length ≤ P.length)
    (children : ℕ → List W)
    (hch : ∀ i z, spineIdx P z = i ∧ offDepth hT P z = 1 → z ∈ children i)
    (hch_spec : ∀ i z, z ∈ children i → spineIdx P z = i ∧ offDepth hT P z = 1) :
    ∀ k : ℕ, 1 ≤ k → ∀ i : ℕ, i + k ≤ P.length →
      ∀ u : ℕ → W, i ≤ spineIdx P (u 0) → (hT.coloringTwoOfVert u₀ (u 0)).1 = i % 2 →
        (∀ s (hs : s < (sweepAux P children i k).length),
          u s ≠ (sweepAux P children i k)[s]'hs) →
        (∀ s < (sweepAux P children i k).length - 1, T.Adj (u s) (u (s + 1))) →
        i + k ≤ spineIdx P (u ((sweepAux P children i k).length - 1)) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro i hik u hu_idx hu_col hu_shot hu_adj
    cases k with
    | zero =>
      simp only [sweepAux, List.append_nil] at hu_shot hu_adj ⊢
      exact zigZag_eliminates hT hfree hP hP_max (by omega) (children i) (hch i) (hch_spec i) u
        hu_idx hu_col hu_shot hu_adj
    | succ k =>
      set B := zigZag (P.getVert i) (children i); set R := sweepAux P children (i + 1) (k + 1)
      have hB_pos : 1 ≤ B.length := by simp [B, length_zigZag]
      have hR_pos : 1 ≤ R.length := length_sweepAux_pos P children (i + 1) (by omega)
      have hcat : sweepAux P children i (k + 1 + 1) = B ++ R := rfl
      have hlen_cat : (sweepAux P children i (k + 1 + 1)).length = B.length + R.length := by
        rw [hcat, List.length_append]
      have hB_end := zigZag_eliminates hT hfree hP hP_max (by omega) (children i)
        (hch i) (hch_spec i) u hu_idx hu_col
        (fun s hs ↦ by
          have hs_B : s < B.length := hs
          have hs' : s < (sweepAux P children i (k + 1 + 1)).length := by rw [hlen_cat]; omega
          have hget : (sweepAux P children i (k + 1 + 1))[s]'hs' = B[s]'hs := by
            simpa [hcat] using List.getElem_append_left hs
          simpa [hget] using hu_shot s hs')
        (fun s hs ↦ by
          have hs_B : s < B.length - 1 := hs
          exact hu_adj s (by rw [hlen_cat]; omega))
      change i + 1 ≤ spineIdx P (u (B.length - 1)) at hB_end
      have hadj_cross : T.Adj (u (B.length - 1)) (u B.length) := by
        simpa [show B.length - 1 + 1 = B.length by omega] using hu_adj (B.length - 1) (by omega)
      have hcol_R0 : (hT.coloringTwoOfVert u₀ (u B.length)).1 = (i + 1) % 2 := by
        have hmod := coloringTwo_walk_mod (hT.coloringTwoOfVert u₀) u hu_adj B.length (by omega)
        have hBl : B.length = 2 * (children i).length + 1 := length_zigZag _ _
        omega
      have hcol_pi : (hT.coloringTwoOfVert u₀ (P.getVert i)).1 = i % 2 :=
        coloringTwoOfVert_getVert hT P i (by omega)
      have hne_pi : u B.length ≠ P.getVert i := fun heq ↦ by
        rw [heq, hcol_pi] at hcol_R0; omega
      have hR0_idx : i + 1 ≤ spineIdx P (u B.length) := by
        rcases spineIdx_adj_cases hT hP hadj_cross with hsame | ⟨_, hvP, hstep⟩
        · omega
        · rcases hstep with h1 | h2
          · omega
          · by_contra hlt; push Not at hlt
            have hcur : spineIdx P (u B.length) = i := by omega
            exact hne_pi (by
              rw [← spineProj_eq_self_of_mem hT hP hvP, ← getVert_spineIdx P (u B.length), hcur])
      have hR := ih (by omega) (i + 1) (by omega) (fun s ↦ u (B.length + s)) hR0_idx hcol_R0
        (fun s hs ↦ by
          have hs_R : s < R.length := hs
          have hs' : B.length + s < (sweepAux P children i (k + 1 + 1)).length := by
            rw [hlen_cat]; omega
          have hget : (sweepAux P children i (k + 1 + 1))[B.length + s]'hs' = R[s]'hs := by
            simp [hcat]
          simpa [hget] using hu_shot (B.length + s) hs')
        (fun s hs ↦ by
          have hs_R : s < R.length - 1 := hs
          have hs' : B.length + s < (sweepAux P children i (k + 1 + 1)).length - 1 := by
            rw [hlen_cat]; omega
          simpa [Nat.add_assoc] using hu_adj (B.length + s) hs')
      rw [show B.length + (R.length - 1) = (sweepAux P children i (k + 1 + 1)).length - 1 by
        rw [hlen_cat]; omega] at hR
      omega

private lemma tree_bounded_shotList (hT : T.IsTree) (hfree : spiderThree.Free T) :
    ∃ L : List W, 1 ≤ L.length ∧ L.length ≤ 4 * Nat.card W ∧
      rabbitTerritory T.toDigraph Set.univ (shotStrategy L) (L.length - 1) = ∅ := by
  classical
  let _ := Fintype.ofFinite W; let _ : Nonempty W := hT.connected.nonempty
  obtain ⟨u₀, v₀, P, hP, hP_max⟩ :=
    SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length T
  set d : ℕ := P.length
  by_cases hd0 : d = 0
  · refine ⟨[P.getVert 0], by simp,
      by have := Nat.card_pos (α := W); simp only [List.length_singleton]; omega,
      rabbitTerritory_shotStrategy_empty T [P.getVert 0] (by simp) fun v hv_shot _ ↦ ?_⟩
    have hidx : spineIdx P (v 0) = 0 := by have := spineIdx_le_length P (v 0); omega
    have hdep : offDepth hT P (v 0) = 0 := by
      have := (offDepth_le_bounds hT hP hP_max (v 0)).1; omega
    have hvP := (offDepth_eq_zero_iff hT hP (v 0)).mp hdep
    exact hv_shot 0 (by simp) (by
      simpa using (by rw [← spineProj_eq_self_of_mem hT hP hvP,
        ← getVert_spineIdx P (v 0), hidx] : v 0 = P.getVert 0))
  · by_cases hd1 : d = 1
    · have hcard2 : 2 ≤ Nat.card W := by
        have hne : P.getVert 0 ≠ P.getVert 1 := fun heq ↦ by
          have := hP.getVert_injOn (by simp) (by simp; omega) heq; omega
        rw [Nat.card_eq_fintype_card]
        exact Fintype.one_lt_card_iff.mpr ⟨P.getVert 0, P.getVert 1, hne⟩
      refine ⟨[P.getVert 0, P.getVert 0], by simp,
        by simp only [List.length_cons, List.length_nil]; omega,
        rabbitTerritory_shotStrategy_empty T [P.getVert 0, P.getVert 0] (by simp)
          fun v hv_shot hv_adj ↦ ?_⟩
      have hmem : ∀ w : W, w = P.getVert 0 ∨ w = P.getVert 1 := fun w ↦ by
        obtain ⟨hb1, hb2⟩ := offDepth_le_bounds hT hP hP_max w
        have hidx := spineIdx_le_length P w
        have hwP := (offDepth_eq_zero_iff hT hP w).mp (by omega)
        have hweq : w = P.getVert (spineIdx P w) := by
          rw [getVert_spineIdx, spineProj_eq_self_of_mem hT hP hwP]
        rcases show spineIdx P w = 0 ∨ spineIdx P w = 1 by omega with h0 | h1
        · left; rw [hweq, h0]
        · right; rw [hweq, h1]
      have hv0 := (hmem (v 0)).resolve_left (by simpa using hv_shot 0 (by simp))
      have hv1 := (hmem (v 1)).resolve_right fun h ↦
        T.ne_of_adj (hv_adj 0 (by simp)) (hv0.trans h.symm)
      exact hv_shot 1 (by simp) (by simpa using hv1)
    · have hd2 : 2 ≤ d := by omega
      let children : ℕ → List W := fun i ↦
        (Finset.univ.filter fun z : W ↦ spineIdx P z = i ∧ offDepth hT P z = 1).toList
      have hch : ∀ i z, spineIdx P z = i ∧ offDepth hT P z = 1 → z ∈ children i :=
        fun i z hz ↦ Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
      have hch_spec : ∀ i z, z ∈ children i → spineIdx P z = i ∧ offDepth hT P z = 1 :=
        fun i z hz ↦ (Finset.mem_filter.mp (Finset.mem_toList.mp hz)).2
      let base : List W := sweepAux P children 1 (d - 1)
      have hbase_pos : 1 ≤ base.length := length_sweepAux_pos P children 1 (by omega)
      let sweepList : Fin 2 → List W := fun c ↦ if c = 0 then P.getVert 0 :: base else base
      have hsweep0 : sweepList 0 = P.getVert 0 :: base := rfl
      have hsweep1 : sweepList 1 = base := rfl
      let c' : Fin 2 := ⟨(1 + (sweepList 0).length) % 2, Nat.mod_lt _ two_pos⟩
      let full : List W := sweepList 0 ++ sweepList c'
      have hfull_pos : 1 ≤ full.length := by
        simp only [full, hsweep0, List.length_append, List.length_cons]; omega
      have hsum_children :
          (d + 1) + ∑ j ∈ Finset.range (d - 1), (children (1 + j)).length ≤ Nat.card W := by
        let S_P : Finset W := (Finset.range (d + 1)).image P.getVert
        have hS_P : S_P.card = d + 1 := by
          rw [Finset.card_image_of_injOn, Finset.card_range]
          intro a ha b hb hab
          exact hP.getVert_injOn (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) hab
        let A : Finset W := Finset.univ.filter fun z : W ↦
          1 ≤ spineIdx P z ∧ spineIdx P z < d ∧ offDepth hT P z = 1
        have hdisj : Disjoint S_P A := Finset.disjoint_left.mpr fun z hzP hzA ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzP
          have h0 := (offDepth_eq_zero_iff hT hP (P.getVert i)).mpr (P.getVert_mem_support i)
          have h1 := (Finset.mem_filter.mp hzA).2.2.2; omega
        have hA_sum : A.card = ∑ j ∈ Finset.range (d - 1), (children (1 + j)).length := by
          rw [Finset.card_eq_sum_card_fiberwise (f := fun z ↦ spineIdx P z - 1) (s := A)
            (t := Finset.range (d - 1)) fun z hz ↦
              Finset.mem_range.mpr (by dsimp only; have := (Finset.mem_filter.mp hz).2; omega)]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.length_toList]; congr 1; ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, A]
          have hj' := Finset.mem_range.mp hj
          exact ⟨fun ⟨⟨h1, h2, hdep⟩, hsub⟩ ↦ ⟨by omega, hdep⟩,
            fun ⟨hidx, hdep⟩ ↦ ⟨⟨by omega, by omega, hdep⟩, by omega⟩⟩
        have hle_univ : S_P.card + A.card ≤ Fintype.card W := by
          rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
        rw [Nat.card_eq_fintype_card]; omega
      have hbase_len : base.length ≤ 2 * Nat.card W - d - 3 := by
        have h1 : base.length =
            2 * (∑ j ∈ Finset.range (d - 1), (children (1 + j)).length) + (d - 1) := by
          change (sweepAux P children 1 (d - 1)).length = _
          rw [length_sweepAux]; simp [Finset.sum_add_distrib, Finset.mul_sum]
        omega
      have fin2_cases : ∀ c : Fin 2, c = 0 ∨ c = 1 := fun c ↦ by
        rcases show c.1 = 0 ∨ c.1 = 1 by have := c.2; omega with h | h <;>
          [left; right] <;> exact Fin.ext h
      have hsweep_len : ∀ c : Fin 2, (sweepList c).length ≤ 2 * Nat.card W := fun c ↦ by
        rcases fin2_cases c with rfl | rfl
        · rw [hsweep0, List.length_cons]; omega
        · rw [hsweep1]; omega
      have hfull_len : full.length ≤ 4 * Nat.card W := by
        rw [show full.length = (sweepList 0).length + (sweepList c').length from
          List.length_append]
        have := hsweep_len 0; have := hsweep_len c'; omega
      have hbase_elim : ∀ w : ℕ → W, (hT.coloringTwoOfVert u₀ (w 0)).1 = 1 →
          (∀ s (hs : s < base.length), w s ≠ base[s]'hs) →
          (∀ s < base.length - 1, T.Adj (w s) (w (s + 1))) → False := by
        intro w hw0 hw_shot hw_adj
        have hcol_p0 : (hT.coloringTwoOfVert u₀ (P.getVert 0)).1 = 0 :=
          coloringTwoOfVert_getVert hT P 0 (Nat.zero_le _)
        have hcol_pd : (hT.coloringTwoOfVert u₀ (P.getVert d)).1 = d % 2 :=
          coloringTwoOfVert_getVert hT P d le_rfl
        have hbase_mod : base.length % 2 = (d - 1) % 2 :=
          length_sweepAux_mod_two P children 1 (d - 1)
        have hw0_ne : w 0 ≠ P.getVert 0 := fun heq ↦ by rw [heq, hcol_p0] at hw0; omega
        have hw0_idx : 1 ≤ spineIdx P (w 0) := by
          by_contra hlt; push Not at hlt
          have h0 : spineIdx P (w 0) = 0 := by omega
          have hdep0 : offDepth hT P (w 0) = 0 := by
            have := (offDepth_le_bounds hT hP hP_max (w 0)).1; omega
          have hvP := (offDepth_eq_zero_iff hT hP (w 0)).mp hdep0
          exact hw0_ne
            (by rw [← spineProj_eq_self_of_mem hT hP hvP, ← getVert_spineIdx P (w 0), h0])
        have haux := sweepAux_eliminates hT hfree hP hP_max children hch hch_spec
          (d - 1) (by omega) 1 (by omega) w hw0_idx hw0 hw_shot hw_adj
        change 1 + (d - 1) ≤ spineIdx P (w (base.length - 1)) at haux
        have hlast_idx : spineIdx P (w (base.length - 1)) = d :=
          le_antisymm (spineIdx_le_length P _) (by omega)
        have hlast_dep : offDepth hT P (w (base.length - 1)) = 0 := by
          have := (offDepth_le_bounds hT hP hP_max (w (base.length - 1))).2; omega
        have hlast_eq : w (base.length - 1) = P.getVert d := by
          have hvP := (offDepth_eq_zero_iff hT hP _).mp hlast_dep
          rw [← hlast_idx, getVert_spineIdx, spineProj_eq_self_of_mem hT hP hvP]
        have hmod := coloringTwo_walk_mod (hT.coloringTwoOfVert u₀) w hw_adj
          (base.length - 1) (by omega)
        rw [hlast_eq, hcol_pd, hw0] at hmod; omega
      have hsweep_elim : ∀ c : Fin 2, ∀ u : ℕ → W, (hT.coloringTwoOfVert u₀ (u 0)).1 = c.1 →
          (∀ s (hs : s < (sweepList c).length), u s ≠ (sweepList c)[s]'hs) →
          (∀ s < (sweepList c).length - 1, T.Adj (u s) (u (s + 1))) → False := by
        intro c u hu0 hu_shot hu_adj
        rcases fin2_cases c with rfl | rfl
        · rw [hsweep0] at hu_shot hu_adj
          have hu1_col : (hT.coloringTwoOfVert u₀ (u 1)).1 = 1 := by
            have h := coloringTwo_walk_mod (hT.coloringTwoOfVert u₀) u hu_adj 1
              (by rw [List.length_cons]; omega)
            have hu0_val : (hT.coloringTwoOfVert u₀ (u 0)).1 = 0 := hu0
            omega
          exact hbase_elim (fun s ↦ u (1 + s)) hu1_col
            (fun s hs ↦ by
              simpa [Nat.add_comm 1 s] using hu_shot (1 + s) (by rw [List.length_cons]; omega))
            (fun s hs ↦ by
              simpa [Nat.add_assoc] using hu_adj (1 + s) (by rw [List.length_cons]; omega))
        · rw [hsweep1] at hu_shot hu_adj; exact hbase_elim u hu0 hu_shot hu_adj
      refine ⟨full, hfull_pos, hfull_len,
        rabbitTerritory_shotStrategy_empty T full hfull_pos fun v hv_shot hv_adj ↦ ?_⟩
      set M0 := (sweepList 0).length; set M1 := (sweepList c').length
      have hM0 : 1 ≤ M0 := by simp [M0, hsweep0]
      have hM1 : 1 ≤ M1 := by
        rcases fin2_cases c' with h0 | h1
        · simp [M1, h0, hsweep0]
        · simp [M1, h1, hsweep1]; omega
      have hlen_full : full.length = M0 + M1 := List.length_append
      have hc0 : (hT.coloringTwoOfVert u₀ (v 0)).1 = 0 ∨
          (hT.coloringTwoOfVert u₀ (v 0)).1 = 1 := by
        have := (hT.coloringTwoOfVert u₀ (v 0)).2; omega
      rcases hc0 with h0 | h1
      · refine hsweep_elim 0 v h0 (fun s hs ↦ ?_) (fun s hs ↦ hv_adj s (by omega))
        have hs' : s < full.length := by omega
        have hget : full[s]'hs' = (sweepList 0)[s]'hs := by
          simpa [full] using List.getElem_append_left hs
        simpa [hget] using hv_shot s hs'
      · have hmod := coloringTwo_walk_mod (hT.coloringTwoOfVert u₀) v hv_adj M0 (by omega)
        have hc' : (hT.coloringTwoOfVert u₀ (v M0)).1 = c'.1 := by
          change _ = (1 + M0) % 2; rw [hmod, h1, Nat.add_comm]
        refine hsweep_elim c' (fun s ↦ v (M0 + s)) hc' (fun s hs ↦ ?_) (fun s hs ↦ ?_)
        · have hs' : M0 + s < full.length := by omega
          have hget : full[M0 + s]'hs' = (sweepList c')[s]'hs := by
            simp only [full]; rw [List.getElem_append_right (Nat.le_add_right M0 s)]
            congr 1; exact Nat.add_sub_cancel_left M0 s
          simpa [hget] using hv_shot (M0 + s) hs'
        · simpa [Nat.add_assoc] using hv_adj (M0 + s) (by omega)

end Spine

private lemma flatMap_mem_slice {α β : Type*} (f : α → List β) :
    ∀ (l : List α) {a : α}, a ∈ l →
      ∃ offset : ℕ, ∃ (hoff : offset + (f a).length ≤ (l.flatMap f).length),
        ∀ (s : ℕ) (hs : s < (f a).length),
          (l.flatMap f)[offset + s]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hs offset) hoff) =
            (f a)[s]'hs
  | [], _, h => absurd h (List.not_mem_nil)
  | b :: bs, a, ha => by
    rcases List.mem_cons.mp ha with rfl | hab
    · refine ⟨0, by rw [List.flatMap_cons, List.length_append]; omega, fun s hs ↦ ?_⟩
      simpa [List.flatMap_cons] using List.getElem_append_left hs
    · obtain ⟨off, hoff, hget⟩ := flatMap_mem_slice f bs hab
      have hlen : (f b).length + off + (f a).length ≤ ((b :: bs).flatMap f).length := by
        rw [List.flatMap_cons, List.length_append]; omega
      refine ⟨(f b).length + off, hlen, fun s hs ↦ ?_⟩
      simp only [List.flatMap_cons]; rw [List.getElem_append_right (by omega)]
      simpa [show (f b).length + off + s - (f b).length = off + s by omega] using hget s hs

/-- Any finite `3`-spider-free tree admits a `1`-hunter bounded-time winning strategy in
`≤ 4 * Nat.card W` rounds. -/
theorem isBoundedWinningStrategy_of_isTree_of_free_spiderThree
    {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (hfree : spiderThree.Free T) :
    IsBoundedWinningStrategy T.toDigraph Set.univ 1 (4 * Nat.card W) := by
  obtain ⟨L, hL1, hL2, hR⟩ := tree_bounded_shotList hT hfree
  exact isBoundedWinningStrategy_iff.mpr
    ⟨shotStrategy L, fun t _ ↦ shotStrategy_uses L t, L.length - 1, by omega, hR⟩

/-- Any finite acyclic `3`-spider-free simple graph admits a `1`-hunter bounded-time winning
strategy in `max 1 (4 * Nat.card V)` rounds. -/
theorem isBoundedWinningStrategy_one_of_isAcyclic_of_free_spiderThree
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) (hfree : spiderThree.Free G) :
    IsBoundedWinningStrategy G.toDigraph Set.univ 1 (max 1 (4 * Nat.card V)) := by
  classical
  let _ := Fintype.ofFinite V
  by_cases hne : Nonempty V
  · have hfree_comp : ∀ C : G.ConnectedComponent, spiderThree.Free C.toSimpleGraph :=
      fun C hcon ↦
        hfree (hcon.trans (C.toSimpleGraph_hom.toCopy Subtype.val_injective).isContained)
    have hcomp : ∀ C : G.ConnectedComponent, ∃ L_C : List C,
        1 ≤ L_C.length ∧ L_C.length ≤ 4 * Nat.card C ∧
        rabbitTerritory C.toSimpleGraph.toDigraph Set.univ
          (shotStrategy L_C) (L_C.length - 1) = ∅ :=
      fun C ↦ tree_bounded_shotList (hacyc.isTree_connectedComponent C) (hfree_comp C)
    choose L_C hL1 hL2 hLR using hcomp
    let Cs : List G.ConnectedComponent := (Finset.univ : Finset G.ConnectedComponent).toList
    let f : G.ConnectedComponent → List V := fun C ↦ (L_C C).map Subtype.val
    let L : List V := Cs.flatMap f
    have hL_pos : 1 ≤ L.length := by
      obtain ⟨off, hoff, _⟩ := flatMap_mem_slice f Cs
        (Finset.mem_toList.mpr (Finset.mem_univ (G.connectedComponentMk hne.some)))
      change off + (f _).length ≤ L.length at hoff
      have hlenf : (f (G.connectedComponentMk hne.some)).length =
          (L_C (G.connectedComponentMk hne.some)).length := List.length_map _
      have := hL1 (G.connectedComponentMk hne.some); omega
    have hL_len : L.length ≤ 4 * Nat.card V := by
      have hlen1 : L.length = ∑ C ∈ Finset.univ, (L_C C).length := by
        simp only [L, Cs, List.length_flatMap, f, List.length_map]
        exact Finset.sum_map_toList Finset.univ (fun C ↦ (L_C C).length)
      have hcard_sum : ∑ C : G.ConnectedComponent, Nat.card C = Nat.card V := by
        have heq := Nat.card_congr G.verticesEquivSigmaConnectedComponent
        simp_rw [Nat.card_eq_fintype_card, Fintype.card_sigma] at heq
        simp_rw [Nat.card_eq_fintype_card]; exact heq.symm
      calc L.length = ∑ C : G.ConnectedComponent, (L_C C).length := hlen1
        _ ≤ ∑ C : G.ConnectedComponent, 4 * Nat.card C := Finset.sum_le_sum fun C _ ↦ hL2 C
        _ = 4 * ∑ C : G.ConnectedComponent, Nat.card C := (Finset.mul_sum _ _ _).symm
        _ = 4 * Nat.card V := by rw [hcard_sum]
    have hR : rabbitTerritory G.toDigraph Set.univ (shotStrategy L) (L.length - 1) = ∅ := by
      refine rabbitTerritory_shotStrategy_empty G L hL_pos fun v hv_shot hv_adj ↦ ?_
      set C := G.connectedComponentMk (v 0)
      have hv0_mem : v 0 ∈ C := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
      have hv_mem : ∀ t ≤ L.length - 1, v t ∈ C := fun t ht ↦ by
        induction t with
        | zero => exact hv0_mem
        | succ t ih => exact C.mem_supp_of_adj_mem_supp (ih (by omega)) (hv_adj t (by omega))
      obtain ⟨off, hoff, hget⟩ :=
        flatMap_mem_slice f Cs (Finset.mem_toList.mpr (Finset.mem_univ C))
      change off + (f C).length ≤ L.length at hoff
      have hf_len : (f C).length = (L_C C).length := List.length_map _
      have hLC_pos : 1 ≤ (L_C C).length := hL1 C
      let u : ℕ → C := fun s ↦
        if hs : s ≤ (L_C C).length - 1 then ⟨v (off + s), hv_mem (off + s) (by omega)⟩
        else ⟨v 0, hv0_mem⟩
      have hu_esc : IsFiniteEscapeWalk C.toSimpleGraph.toDigraph Set.univ
          (shotStrategy (L_C C)) ((L_C C).length - 1) u := by
        rw [isFiniteEscapeWalk_iff]
        refine ⟨Set.mem_univ _, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
        · have hs_lt : s < (L_C C).length := by omega
          have hs_f : s < (f C).length := by omega
          have hL_eq : L[off + s]'(by omega) = ((L_C C)[s]'hs_lt).1 := by
            change (Cs.flatMap f)[off + s]'_ = _; rw [hget s hs_f]; simp [f]
          simp only [shotStrategy, hs_lt, ↓reduceDIte, Set.mem_singleton_iff]
          intro heq; apply hv_shot (off + s) (by omega)
          rw [hL_eq, ← heq]; simp [u, hs]
        · rw [SimpleGraph.toDigraph_adj, C.toSimpleGraph_adj]
          have hs1 : s ≤ (L_C C).length - 1 := by omega
          have hs2 : s + 1 ≤ (L_C C).length - 1 := by omega
          simpa [u, hs1, hs2, Nat.add_assoc] using hv_adj (off + s) (by omega)
      have hmemR :=
        (rabbitTerritory_nonempty_iff_exists_finiteEscapeWalk C.toSimpleGraph.toDigraph Set.univ
          (shotStrategy (L_C C)) ((L_C C).length - 1)).mpr ⟨u, hu_esc⟩
      rw [hLR C] at hmemR; exact Set.not_nonempty_empty hmemR
    exact isBoundedWinningStrategy_iff.mpr
      ⟨shotStrategy L, fun t _ ↦ shotStrategy_uses L t, L.length - 1,
        lt_of_lt_of_le (by omega) (le_max_right _ _), hR⟩
  · exact isBoundedWinningStrategy_iff.mpr
      ⟨fun _ ↦ ∅, fun _ _ ↦ ⟨Set.finite_empty, by simp⟩, 0,
        lt_of_lt_of_le one_pos (le_max_left _ _), by ext x; exact absurd ⟨x⟩ hne⟩

/-- Bounded-time `1`-hunter upper bound `boundedHuntingNumber G.toDigraph (max 1 (4 * n)) ≤ 1`
for finite acyclic `3`-spider-free simple graphs. -/
theorem boundedHuntingNumber_toDigraph_le_one_of_isAcyclic_of_free_spiderThree
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) (hfree : spiderThree.Free G) :
    boundedHuntingNumber G.toDigraph (max 1 (4 * Nat.card V)) ≤ 1 :=
  (boundedHuntingNumber_le_iff G.toDigraph (le_max_left 1 _) 1).mpr
    (isBoundedWinningStrategy_one_of_isAcyclic_of_free_spiderThree hacyc hfree)

/-- If a finite simple graph `G` is acyclic and `spiderThree`-free, then
`huntingNumber G.toDigraph ≤ 1`. -/
theorem huntingNumber_toDigraph_le_one_of_isAcyclic_of_free_spiderThree
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) (hfree : spiderThree.Free G) :
    huntingNumber G.toDigraph ≤ 1 :=
  (huntingNumber_le_iff G.toDigraph 1).mpr
    (isBoundedWinningStrategy_one_of_isAcyclic_of_free_spiderThree hacyc hfree).to_unbounded

/-! ### Section 5: Britnell–Wildon / Haslegrave Characterization -/

/-- **Britnell–Wildon (2013) / Haslegrave (2014) simple-graph `1`-hunter characterization**:
a finite simple graph `G` satisfies `huntingNumber G.toDigraph ≤ 1` if and only if `G` is acyclic
and `spiderThree`-free. -/
theorem huntingNumber_toDigraph_le_one_iff {V : Type*} [Finite V] (G : SimpleGraph V) :
    huntingNumber G.toDigraph ≤ 1 ↔ G.IsAcyclic ∧ spiderThree.Free G := by
  constructor
  · intro hle
    refine ⟨?_, ?_⟩
    · by_contra hnot; have := two_le_huntingNumber_of_not_isAcyclic hnot; omega
    · by_contra hnot
      have hnot' : ¬ spiderThree.Free G := fun hf ↦ hf hnot
      have := two_le_huntingNumber_of_not_free_spiderThree hnot'; omega
  · rintro ⟨hacyc, hfree⟩
    exact huntingNumber_toDigraph_le_one_of_isAcyclic_of_free_spiderThree hacyc hfree

/-- A finite simple graph `G` has hunting number `0` if and only if it has no edges (`G = ⊥`). -/
theorem huntingNumber_toDigraph_eq_zero_iff {V : Type*} [Finite V] (G : SimpleGraph V) :
    huntingNumber G.toDigraph = 0 ↔ G = ⊥ := by
  constructor
  · intro h0
    by_contra hne
    have hpos : ∃ u v : V, G.Adj u v := by
      by_contra hnone; push Not at hnone; apply hne; ext u v; simp [hnone u v]
    obtain ⟨u, v, huv⟩ := hpos
    have hge : 1 ≤ huntingNumber G.toDigraph := by
      refine le_huntingNumber_of_exists_escapeWalk G.toDigraph (k := 0) fun W hW ↦ ?_
      have hWt := strategyUses_iff.mp hW
      have hW0 : ∀ t : ℕ, W t = ∅ := fun t ↦
        Set.ncard_eq_zero (hWt t).1 |>.mp (Nat.eq_zero_of_le_zero (hWt t).2)
      refine ⟨fun t ↦ if t % 2 = 0 then u else v, isEscapeWalk_iff.mpr ⟨Set.mem_univ _,
        fun t ↦ by simp [hW0 t], fun t ↦ ?_⟩⟩
      rw [SimpleGraph.toDigraph_adj]
      by_cases hp : t % 2 = 0
      · simp [hp, show (t + 1) % 2 ≠ 0 by omega, huv]
      · simp [hp, show (t + 1) % 2 = 0 by omega, huv.symm]
    omega
  · rintro rfl
    refine Nat.eq_zero_of_le_zero ((huntingNumber_le_iff _ 0).mpr ?_)
    refine ⟨fun _ ↦ ∅, strategyUses_iff.mpr fun _ ↦ ⟨Set.finite_empty, by simp⟩,
      isWinningStrategy_iff.mpr ⟨1, ?_⟩⟩
    ext x; simp

/-- Any finite simple graph with at least one edge requires at least `1` hunter. -/
theorem one_le_huntingNumber_toDigraph_of_ne_bot {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G ≠ ⊥) :
    1 ≤ huntingNumber G.toDigraph := by
  by_contra hlt; push Not at hlt
  exact hG ((huntingNumber_toDigraph_eq_zero_iff G).mp (by omega))

/-- For any finite simple graph `G ≠ ⊥`, `huntingNumber G.toDigraph = 1` if and only if `G` is
acyclic and `spiderThree`-free. -/
theorem huntingNumber_toDigraph_eq_one_iff {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G ≠ ⊥) :
    huntingNumber G.toDigraph = 1 ↔ G.IsAcyclic ∧ spiderThree.Free G := by
  have hge := one_le_huntingNumber_toDigraph_of_ne_bot hG
  rw [← huntingNumber_toDigraph_le_one_iff G]
  omega

end Papers.arxiv_2502_15982
