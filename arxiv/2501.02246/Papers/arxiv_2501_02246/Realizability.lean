module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Bonte, Gauvain Devillez, Valentin
   Dusollier, Alain Hertz, Hadrien Mélot, "Extremal chemical graphs of maximum degree at most 3
   for 33 degree-based topological indices", arXiv:2501.02246, https://arxiv.org/abs/2501.02246.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2501_02246.HansenConditions

/-!
# Constructive Sufficiency of Hansen Edge-Realizability Conditions

Constructive inductive proof on two-colored bounded-degree cores establishing that for `7 ≤ n` and
`2 m + 3 ≤ 3 n`, an edge-count record `x : EdgeCounts` is realized by a chemical graph of order `n`
and size `m` if and only if `MeetsHansenConditions n m x` holds, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_02246.exists_chemicalGraph_iff_meetsHansenConditions`: characterization of
  edge-count vectors of chemical graphs via `MeetsHansenConditions`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.02246v1`):
- Section 3: sufficiency of Constraints `\label{cond1}`–`\label{cond7}`
  together with Equations `\label{eq_n1}`–`\label{m}` for the existence of a chemical graph with
  prescribed `(i, j)`-edge counts.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2501_02246

private lemma ncard_neighborSet_eq_deg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : (G.neighborSet v).ncard = G.degree v :=
  (congrArg Set.ncard (G.coe_neighborFinset v)).symm.trans
    ((Set.ncard_coe_finset _).trans (G.card_neighborFinset_eq_degree v))

/-! ### 3. Constructive Sufficiency of Hansen Conditions -/

private def CoreBounds (n2 n3 x22 x23 x33 : ℕ) : Prop :=
  1 ≤ n2 + n3 ∧ 2 * x22 + x23 ≤ 2 * n2 ∧ 2 * x33 + x23 ≤ 3 * n3 ∧
  (n3 = 1 → x33 = 0) ∧ (n3 = 2 → x33 ≤ 1) ∧ (n3 = 3 → x33 ≤ 3) ∧
  (n2 = 1 → x22 = 0) ∧ (n2 = 2 → x22 ≤ 1) ∧
  (n2 = 1 ∧ n3 = 1 → x23 ≤ 1) ∧ (n2 = 2 ∧ n3 = 1 → x23 ≤ 2) ∧
  min n2 1 + min n3 1 ≤ x23 + 1 ∧ n3 + min n2 1 ≤ x23 + x33 + 1 ∧
  n2 + min n3 1 ≤ x22 + x23 + 1 ∧ n2 + n3 ≤ x22 + x23 + x33 + 1

private lemma coreBounds_trichotomy {n2 n3 x22 x23 x33 : ℕ}
    (h : CoreBounds n2 n3 x22 x23 x33) (hn2 : 1 ≤ n2) (hn3 : 1 ≤ n3) :
    (n2 = 1 ∧ n3 = 2 ∧ x22 = 0 ∧ x23 = 2 ∧ x33 = 1) ∨
    (n2 = 2 ∧ n3 = 1 ∧ x22 = 1 ∧ x23 = 2 ∧ x33 = 0) ∨
    (n2 = 1 ∧ n3 = 3 ∧ x22 = 0 ∧ x23 = 2 ∧ x33 = 3) ∨
    (n2 = 2 ∧ n3 = 2 ∧ x22 = 0 ∧ x23 = 4 ∧ x33 = 1) ∨
    (1 ≤ x22 ∧ 2 ≤ n2 ∧ CoreBounds (n2 - 1) n3 (x22 - 1) x23 x33) ∨
    (1 ≤ x23 ∧ CoreBounds (n2 - 1) n3 x22 (x23 - 1) x33) ∨
    (1 ≤ x23 ∧ CoreBounds n2 (n3 - 1) x22 (x23 - 1) x33) ∨
    (2 ≤ x23 ∧ CoreBounds (n2 - 1) n3 x22 (x23 - 2) (x33 + 1)) ∨
    (1 ≤ x33 ∧ 1 ≤ x23 ∧ CoreBounds n2 (n3 - 1) x22 x23 (x33 - 1)) := by
  dsimp only [CoreBounds] at h ⊢
  by_cases hx22 : 1 ≤ x22
  · by_cases hc1 : n2 = 2 ∧ n3 = 1 ∧ x23 = 2; · exact Or.inr (Or.inl (by omega))
    by_cases hc2 : n2 = 2 ∧ n3 = 1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    by_cases hc3 : n2 = 3 ∧ n3 = 1 ∧ x23 = 3
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · by_cases hn3_1 : n3 = 1
    · by_cases hn2_1 : n2 = 1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    by_cases hx23_1 : x23 = 1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    by_cases hB_ok : x23 < 2 * n2 ∧ n3 + 1 ≤ x23 + x33
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    by_cases hsum_eq : x23 + x33 = n3
    · by_cases hn3_2 : n3 = 2
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))))
    by_cases hn2_1 : n2 = 1
    · by_cases hn3_2 : n3 = 2; · exact Or.inl (by omega)
      by_cases hn3_3 : n3 = 3 ∧ x33 = 3; · exact Or.inr (Or.inr (Or.inl (by omega)))
      by_cases hE_ok : 2 * x33 + 3 ≤ 3 * n3
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
    by_cases hb4 : n2 = 2 ∧ n3 = 2 ∧ x33 = 1; · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))

private def colPairPred {W : Type*} (col : W → Bool) (c1 c2 : Bool) : Sym2 W → Prop :=
  Sym2.lift ⟨fun u v ↦ (col u = c1 ∧ col v = c2) ∨ (col u = c2 ∧ col v = c1),
    fun _ _ ↦ by simp only [eq_iff_iff]; tauto⟩

private noncomputable def colSetCount {W : Type*} (G : SimpleGraph W) (col : W → Bool)
    (c1 c2 : Bool) : ℕ :=
  {e ∈ G.edgeSet | colPairPred col c1 c2 e}.ncard

private lemma colSetCount_eq_card_filter {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (col : W → Bool) (c1 c2 : Bool) :
    colSetCount G col c1 c2 =
      #(G.edgeFinset.filter fun e ↦
        Sym2.lift ⟨fun (u v : W) ↦ decide ((col u = c1 ∧ col v = c2) ∨ (col u = c2 ∧ col v = c1)),
          fun _ _ ↦ by simp only [decide_eq_decide]; tauto⟩ e = true) := by
  classical
  have hset : {e ∈ G.edgeSet | colPairPred col c1 c2 e} =
      ((G.edgeFinset.filter fun e ↦
        Sym2.lift ⟨fun (u v : W) ↦ decide ((col u = c1 ∧ col v = c2) ∨ (col u = c2 ∧ col v = c1)),
          fun _ _ ↦ by simp only [decide_eq_decide]; tauto⟩ e = true) : Set (Sym2 W)) := by
    ext e; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, G.mem_edgeFinset]
    refine and_congr_right fun _ ↦ ?_
    induction e using Sym2.ind with | _ u v =>
      change ((col u = c1 ∧ col v = c2) ∨ (col u = c2 ∧ col v = c1)) ↔
        decide ((col u = c1 ∧ col v = c2) ∨ (col u = c2 ∧ col v = c1)) = true
      exact decide_eq_true_iff.symm
  rw [colSetCount, hset, Set.ncard_coe_finset]

private def IsColoredCore {W : Type*} (G : SimpleGraph W) (col : W → Bool)
    (x22 x23 x33 : ℕ) : Prop :=
  G.Connected ∧ (∀ w : W, (G.neighborSet w).ncard ≤ if col w then 2 else 3) ∧
  colSetCount G col true true = x22 ∧ colSetCount G col true false = x23 ∧
  colSetCount G col false false = x33

private lemma isColoredCore_map {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    {G : SimpleGraph W₁} {col₁ : W₁ → Bool} {col₂ : W₂ → Bool} {x22 x23 x33 : ℕ}
    (hG : IsColoredCore G col₁ x22 x23 x33) (e : W₁ ≃ W₂) (hcol : ∀ w, col₂ (e w) = col₁ w) :
    IsColoredCore (G.map e.toEmbedding) col₂ x22 x23 x33 := by
  classical
  cases nonempty_fintype W₁; cases nonempty_fintype W₂
  let iso : G ≃g G.map e.toEmbedding := SimpleGraph.Iso.map e G
  have hcnt : ∀ c1 c2, colSetCount (G.map e.toEmbedding) col₂ c1 c2 =
      colSetCount G col₁ c1 c2 := fun c1 c2 ↦ by
    rw [colSetCount_eq_card_filter, colSetCount_eq_card_filter]
    refine (Finset.card_bij (fun a _ ↦ Sym2.map iso a) (fun a ha ↦ ?_)
      (fun _ _ _ _ h ↦ Sym2.map.injective iso.injective h)
      (fun b hb ↦ ⟨Sym2.map iso.symm b, ?_,
        by induction b using Sym2.ind with | _ _ _ => simp⟩)).symm
    · obtain ⟨haG, hac⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨(G.map e.toEmbedding).mem_edgeFinset.mpr ?_, ?_⟩
      · induction a using Sym2.ind with
        | _ u v => exact iso.map_adj_iff.mpr (G.mem_edgeFinset.mp haG)
      · induction a using Sym2.ind with | _ u v => simpa [iso, hcol u, hcol v] using hac
    · obtain ⟨hbG, hbc⟩ := Finset.mem_filter.mp hb
      refine Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr ?_, ?_⟩
      · induction b using Sym2.ind with | _ u v =>
          exact iso.symm.map_adj_iff.mpr ((G.map e.toEmbedding).mem_edgeFinset.mp hbG)
      · induction b using Sym2.ind with | _ u v =>
          have hu : col₁ (e.symm u) = col₂ u := by rw [← hcol (e.symm u), e.apply_symm_apply]
          have hv : col₁ (e.symm v) = col₂ v := by rw [← hcol (e.symm v), e.apply_symm_apply]
          simpa [iso, hu, hv] using hbc
  refine ⟨iso.connected_iff.mp hG.1, fun w₂ ↦ ?_,
    (hcnt _ _).trans hG.2.2.1, (hcnt _ _).trans hG.2.2.2.1, (hcnt _ _).trans hG.2.2.2.2⟩
  have hdeg : ((G.map e.toEmbedding).neighborSet w₂).ncard = (G.neighborSet (e.symm w₂)).ncard := by
    rw [ncard_neighborSet_eq_deg, ncard_neighborSet_eq_deg]
    have hd := iso.degree_eq (e.symm w₂)
    change (G.map e.toEmbedding).degree (e (e.symm w₂)) = G.degree (e.symm w₂) at hd
    rw [e.apply_symm_apply w₂] at hd; exact hd
  have hcw : col₂ w₂ = col₁ (e.symm w₂) := by rw [← hcol (e.symm w₂), e.apply_symm_apply]
  rw [hdeg, hcw]; exact hG.2.1 (e.symm w₂)

private lemma sum_ncard_neighborSet_col {W : Type*} [Fintype W] (G : SimpleGraph W)
    (col : W → Bool) (c : Bool) :
    ∑ w ∈ Finset.univ.filter (fun w ↦ col w = c), (G.neighborSet w).ncard =
      2 * colSetCount G col c c + colSetCount G col c (!c) := by
  classical
  have hr : G.edgeWeightSum (fun u v ↦ (if col u = c then (1 : ℝ) else 0) +
      (if col v = c then 1 else 0)) (fun _ _ ↦ add_comm _ _) =
      ∑ w ∈ Finset.univ.filter (fun w ↦ col w = c), ((G.neighborSet w).ncard : ℝ) := by
    rw [G.edgeWeightSum_add_eq_sum_degree_mul (fun w ↦ if col w = c then (1 : ℝ) else 0),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← ncard_neighborSet_eq_deg]; split_ifs <;> ring
  have hl : G.edgeWeightSum (fun u v ↦ (if col u = c then (1 : ℝ) else 0) +
      (if col v = c then 1 else 0)) (fun _ _ ↦ add_comm _ _) =
      2 * (colSetCount G col c c : ℝ) + (colSetCount G col c (!c) : ℝ) := by
    let idx : Sym2 W → Fin 3 := Sym2.lift ⟨fun u v ↦
      if col u = c ∧ col v = c then 0 else if col u = c ∨ col v = c then 1 else 2,
      fun _ _ ↦ by simp [and_comm, or_comm]⟩
    rw [SimpleGraph.edgeWeightSum_def,
      ← Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
      show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
    simp only [Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
      Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))), Finset.sum_singleton]
    have hf0 : G.edgeFinset.filter (fun e ↦ idx e = 0) = G.edgeFinset.filter (fun e ↦
        Sym2.lift ⟨fun (u v : W) ↦ decide ((col u = c ∧ col v = c) ∨ (col u = c ∧ col v = c)),
          fun _ _ ↦ by simp only [decide_eq_decide]; tauto⟩ e = true) := by
      ext e; simp only [Finset.mem_filter]; refine and_congr_right fun _ ↦ ?_
      induction e using Sym2.ind with | _ u v =>
        change (if col u = c ∧ col v = c then (0 : Fin 3) else _) = 0 ↔
          decide ((col u = c ∧ col v = c) ∨ (col u = c ∧ col v = c)) = true
        cases col u <;> cases col v <;> cases c <;> decide
    have hf1 : G.edgeFinset.filter (fun e ↦ idx e = 1) = G.edgeFinset.filter (fun e ↦
        Sym2.lift ⟨fun (u v : W) ↦ decide ((col u = c ∧ col v = !c) ∨ (col u = !c ∧ col v = c)),
          fun _ _ ↦ by simp only [decide_eq_decide]; tauto⟩ e = true) := by
      ext e; simp only [Finset.mem_filter]; refine and_congr_right fun _ ↦ ?_
      induction e using Sym2.ind with | _ u v =>
        change (if col u = c ∧ col v = c then (0 : Fin 3) else _) = 1 ↔
          decide ((col u = c ∧ col v = !c) ∨ (col u = !c ∧ col v = c)) = true
        cases col u <;> cases col v <;> cases c <;> decide
    have hs0 : ∑ e ∈ G.edgeFinset.filter (fun e ↦ idx e = 0),
        Sym2.lift ⟨fun u v ↦ (if col u = c then (1 : ℝ) else 0) + (if col v = c then 1 else 0),
          fun _ _ ↦ add_comm _ _⟩ e = 2 * (colSetCount G col c c : ℝ) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (2 : ℝ)) (fun e he ↦ by
        obtain ⟨_, h0⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with | _ u v =>
          change (if col u = c ∧ col v = c then (0 : Fin 3) else _) = 0 at h0
          change (if col u = c then (1 : ℝ) else 0) + (if col v = c then 1 else 0) = 2
          cases hcu : col u <;> cases hcv : col v <;> cases hc : c <;> simp_all <;> norm_num),
        Finset.sum_const, nsmul_eq_mul, mul_comm, colSetCount_eq_card_filter, hf0]
    have hs1 : ∑ e ∈ G.edgeFinset.filter (fun e ↦ idx e = 1),
        Sym2.lift ⟨fun u v ↦ (if col u = c then (1 : ℝ) else 0) + (if col v = c then 1 else 0),
          fun _ _ ↦ add_comm _ _⟩ e = (colSetCount G col c (!c) : ℝ) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) (fun e he ↦ by
        obtain ⟨_, h1⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with | _ u v =>
          change (if col u = c ∧ col v = c then (0 : Fin 3) else _) = 1 at h1
          change (if col u = c then (1 : ℝ) else 0) + (if col v = c then 1 else 0) = 1
          cases hcu : col u <;> cases hcv : col v <;> cases hc : c <;> simp_all),
        Finset.sum_const, nsmul_eq_mul, mul_one, colSetCount_eq_card_filter, hf1]
    have hs2 : ∑ e ∈ G.edgeFinset.filter (fun e ↦ idx e = 2),
        Sym2.lift ⟨fun u v ↦ (if col u = c then (1 : ℝ) else 0) + (if col v = c then 1 else 0),
          fun _ _ ↦ add_comm _ _⟩ e = 0 := Finset.sum_eq_zero fun e he ↦ by
      obtain ⟨_, h2⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with | _ u v =>
        change (if col u = c ∧ col v = c then (0 : Fin 3) else _) = 2 at h2
        change (if col u = c then (1 : ℝ) else 0) + (if col v = c then 1 else 0) = 0
        cases hcu : col u <;> cases hcv : col v <;> cases hc : c <;> simp_all
    rw [hs0, hs1, hs2, add_zero]
  rw [hl] at hr
  exact_mod_cast (show ((∑ w ∈ Finset.univ.filter (fun w ↦ col w = c),
      (G.neighborSet w).ncard : ℕ) : ℝ) =
    ((2 * colSetCount G col c c + colSetCount G col c (!c) : ℕ) : ℝ) by push_cast; linarith)

private def chordGraph (n k : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v ↦ u.1 < k ∧ v.1 = u.1 + n / 2

private lemma chordGraph_adj {n k : ℕ} (hn : 4 ≤ n) {u v : Fin n} :
    (chordGraph n k).Adj u v ↔ (u.1 < k ∧ v.1 = u.1 + n / 2) ∨ (v.1 < k ∧ u.1 = v.1 + n / 2) := by
  simp only [chordGraph, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩

private lemma mono_colSetCount {W : Type*} [Finite W] (G : SimpleGraph W) :
    (colSetCount G (fun _ ↦ true) true true = G.edgeSet.ncard ∧
     colSetCount G (fun _ ↦ true) true false = 0 ∧
     colSetCount G (fun _ ↦ true) false false = 0) ∧
    (colSetCount G (fun _ ↦ false) true true = 0 ∧
     colSetCount G (fun _ ↦ false) true false = 0 ∧
     colSetCount G (fun _ ↦ false) false false = G.edgeSet.ncard) := by
  have heq : ∀ c : Bool, colSetCount G (fun _ ↦ c) c c = G.edgeSet.ncard := fun c ↦ by
    rw [colSetCount]; congr 1; ext e; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro _; induction e using Sym2.ind with | _ _ _ => simp [colPairPred]
  have hzero : ∀ c c1 c2 : Bool, ¬ (c = c1 ∧ c = c2) → colSetCount G (fun _ ↦ c) c1 c2 = 0 :=
    fun c c1 c2 hne ↦ by
      rw [colSetCount, Set.ncard_eq_zero (s := _) (hs := Set.toFinite _)]; ext e
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _; induction e using Sym2.ind with | _ _ _ =>
        change ¬ ((c = c1 ∧ c = c2) ∨ (c = c2 ∧ c = c1)); tauto
  exact ⟨⟨heq true, hzero true true false (by decide), hzero true false false (by decide)⟩,
    ⟨hzero false true true (by decide), hzero false true false (by decide), heq false⟩⟩

private lemma isColoredCore_pathGraph {n : ℕ} (hn : 1 ≤ n) (c : Bool) :
    IsColoredCore (SimpleGraph.pathGraph n) (fun _ ↦ c)
      (if c then n - 1 else 0) 0 (if c then 0 else n - 1) := by
  have hdeg : ∀ i : Fin n, ((SimpleGraph.pathGraph n).neighborSet i).ncard ≤ if c then 2 else 3 :=
    fun i ↦ by
      rw [ncard_neighborSet_eq_deg]
      rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
      · have hlt := (SimpleGraph.pathGraph 1).degree_lt_card_verts i
        rw [Fintype.card_fin] at hlt; cases c <;> omega
      · rw [degree_pathGraph_eq hn2 i]; cases c <;> split_ifs <;> omega
  cases c
  · obtain ⟨c1, c2, c3⟩ := (mono_colSetCount (SimpleGraph.pathGraph n)).2
    exact ⟨SimpleGraph.connected_pathGraph.mpr (by omega), hdeg,
      c1, c2, c3.trans (ncard_edgeSet_pathGraph hn)⟩
  · obtain ⟨c1, c2, c3⟩ := (mono_colSetCount (SimpleGraph.pathGraph n)).1
    exact ⟨SimpleGraph.connected_pathGraph.mpr (by omega), hdeg,
      c1.trans (ncard_edgeSet_pathGraph hn), c2, c3⟩

private lemma isColoredCore_cycleGraph {n : ℕ} (hn : 3 ≤ n) (c : Bool) :
    IsColoredCore (SimpleGraph.cycleGraph n) (fun _ ↦ c)
      (if c then n else 0) 0 (if c then 0 else n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hdeg : ∀ i : Fin (k + 3),
      ((SimpleGraph.cycleGraph (k + 3)).neighborSet i).ncard ≤ if c then 2 else 3 := fun i ↦ by
    rw [ncard_neighborSet_eq_deg, SimpleGraph.cycleGraph_degree_three_le]; cases c <;> simp
  cases c
  · obtain ⟨c1, c2, c3⟩ := (mono_colSetCount (SimpleGraph.cycleGraph (k + 3))).2
    exact ⟨SimpleGraph.connected_cycleGraph_add_one, hdeg,
      c1, c2, c3.trans (ncard_edgeSet_cycleGraph hn)⟩
  · obtain ⟨c1, c2, c3⟩ := (mono_colSetCount (SimpleGraph.cycleGraph (k + 3))).1
    exact ⟨SimpleGraph.connected_cycleGraph_add_one, hdeg,
      c1.trans (ncard_edgeSet_cycleGraph hn), c2, c3⟩

private lemma core_of_n3_zero {n2 x22 x23 x33 : ℕ} (h : CoreBounds n2 0 x22 x23 x33) :
    ∃ H : SimpleGraph (Fin n2 ⊕ Fin 0), IsColoredCore H Sum.isLeft x22 x23 x33 := by
  dsimp only [CoreBounds] at h
  have hx23 : x23 = 0 := by omega
  have hx33 : x33 = 0 := by omega
  subst hx23 hx33
  let eqv : Fin n2 ≃ Fin n2 ⊕ Fin 0 :=
    { toFun := Sum.inl, invFun := fun | .inl i => i | .inr j => j.elim0,
      left_inv := fun _ ↦ rfl, right_inv := fun | .inl _ => rfl | .inr j => j.elim0 }
  rcases (by omega : x22 = n2 - 1 ∨ (x22 = n2 ∧ 3 ≤ n2)) with rfl | ⟨rfl, hn2_3⟩
  · exact ⟨_, isColoredCore_map (isColoredCore_pathGraph (by omega) true) eqv (fun _ ↦ rfl)⟩
  · exact ⟨_, isColoredCore_map (isColoredCore_cycleGraph hn2_3 true) eqv (fun _ ↦ rfl)⟩

private lemma core_of_n2_zero {n3 x22 x23 x33 : ℕ} (h : CoreBounds 0 n3 x22 x23 x33) :
    ∃ H : SimpleGraph (Fin 0 ⊕ Fin n3), IsColoredCore H Sum.isLeft x22 x23 x33 := by
  dsimp only [CoreBounds] at h
  have hx22 : x22 = 0 := by omega
  have hx23 : x23 = 0 := by omega
  subst hx22 hx23
  let eqv : Fin n3 ≃ Fin 0 ⊕ Fin n3 :=
    { toFun := Sum.inr, invFun := fun | .inl i => i.elim0 | .inr j => j,
      left_inv := fun _ ↦ rfl, right_inv := fun | .inl i => i.elim0 | .inr _ => rfl }
  rcases (by omega : x33 = n3 - 1 ∨ (x33 = n3 ∧ 3 ≤ n3) ∨ (n3 + 1 ≤ x33 ∧ 4 ≤ n3)) with
      rfl | ⟨rfl, hn3_3⟩ | ⟨hx33_gt, hn3_4⟩
  · exact ⟨_, isColoredCore_map (isColoredCore_pathGraph (by omega) false) eqv (fun _ ↦ rfl)⟩
  · exact ⟨_, isColoredCore_map (isColoredCore_cycleGraph hn3_3 false) eqv (fun _ ↦ rfl)⟩
  · let k := x33 - n3
    have hk : 2 * k ≤ n3 := by omega
    let G := SimpleGraph.cycleGraph n3 ⊔ chordGraph n3 k
    have hcore : IsColoredCore G (fun _ ↦ false) 0 0 x33 := by
      obtain ⟨t, ht⟩ : ∃ t, n3 = t + 3 := ⟨n3 - 3, by omega⟩
      have hconn_cyc : (SimpleGraph.cycleGraph n3).Connected := by
        rw [ht]; exact SimpleGraph.connected_cycleGraph_add_one
      have hdeg_cyc : ∀ u : Fin n3, ((SimpleGraph.cycleGraph n3).neighborSet u).ncard = 2 := by
        intro u; rw [ncard_neighborSet_eq_deg]
        subst ht; exact SimpleGraph.cycleGraph_degree_three_le
      have hdeg_ch : ∀ u : Fin n3, ((chordGraph n3 k).neighborSet u).ncard ≤ 1 := fun u ↦ by
        by_cases hu1 : u.1 < k
        · refine (Set.ncard_le_ncard (t := {⟨u.1 + n3 / 2, by omega⟩}) (fun v hv ↦ ?_)
            (Set.finite_singleton _)).trans (by simp)
          rw [SimpleGraph.mem_neighborSet, chordGraph_adj hn3_4] at hv
          rw [Set.mem_singleton_iff, Fin.ext_iff]; dsimp; omega
        · by_cases hu2 : n3 / 2 ≤ u.1 ∧ u.1 < k + n3 / 2
          · refine (Set.ncard_le_ncard (t := {⟨u.1 - n3 / 2, by omega⟩}) (fun v hv ↦ ?_)
              (Set.finite_singleton _)).trans (by simp)
            rw [SimpleGraph.mem_neighborSet, chordGraph_adj hn3_4] at hv
            rw [Set.mem_singleton_iff, Fin.ext_iff]; dsimp; omega
          · have hemp : (chordGraph n3 k).neighborSet u = ∅ := by
              ext v; simp only [SimpleGraph.mem_neighborSet, chordGraph_adj hn3_4,
                Set.mem_empty_iff_false, iff_false]; omega
            simp [hemp]
      have _ : NeZero n3 := ⟨by omega⟩
      have hmod1 : ∀ x : Fin n3, (x + 1).1 = if x.1 + 1 = n3 then 0 else x.1 + 1 := fun x ↦ by
        have h1 : (1 : Fin n3).1 = 1 := by change 1 % n3 = 1; exact Nat.mod_eq_of_lt (by omega)
        rw [Fin.val_add, h1]; split_ifs with hx
        · rw [hx, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by have := x.is_lt; omega)
      have hdisj : Disjoint (SimpleGraph.cycleGraph n3).edgeSet (chordGraph n3 k).edgeSet := by
        rw [Set.disjoint_left]; intro e he1 he2
        induction e using Sym2.ind with | _ u v =>
          have hc := TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj
            ((SimpleGraph.cycleGraph n3).mem_edgeSet.mp he1)
          have hch := (chordGraph_adj hn3_4).mp ((chordGraph n3 k).mem_edgeSet.mp he2)
          rcases hc with rfl | rfl
          · rw [hmod1 u] at hch; split_ifs at hch <;> omega
          · rw [hmod1 v] at hch; split_ifs at hch <;> omega
      have hcard_ch : (chordGraph n3 k).edgeSet.ncard = k := by
        let f : Fin k → Sym2 (Fin n3) := fun r ↦ s(⟨r.1, by omega⟩, ⟨r.1 + n3 / 2, by omega⟩)
        have hinj : Function.Injective f := fun r1 r2 hr ↦ by
          rcases Sym2.eq_iff.mp hr with ⟨h1, _⟩ | ⟨h1, _⟩; · exact Fin.ext (Fin.mk.inj h1)
          have := Fin.mk.inj h1; omega
        have himg : (chordGraph n3 k).edgeSet = Set.range f := by
          ext e; constructor
          · intro he; induction e using Sym2.ind with | _ u v =>
              rcases (chordGraph_adj hn3_4).mp ((chordGraph n3 k).mem_edgeSet.mp he) with
                  ⟨hu, hv⟩ | ⟨hv, hu⟩
              · exact ⟨⟨u.1, hu⟩, by simp [f, Fin.ext_iff, hv]⟩
              · exact ⟨⟨v.1, hv⟩, by rw [Sym2.eq_swap]; simp [f, Fin.ext_iff, hu]⟩
          · rintro ⟨r, rfl⟩
            exact (chordGraph n3 k).mem_edgeSet.mpr ((chordGraph_adj hn3_4).mpr (Or.inl ⟨r.2, rfl⟩))
        rw [himg, Set.ncard_range_of_injective hinj, Nat.card_fin]
      obtain ⟨c1, c2, c3⟩ := (mono_colSetCount G).2
      refine ⟨hconn_cyc.mono le_sup_left, fun u ↦ ?_, c1, c2, c3.trans ?_⟩
      · rw [SimpleGraph.neighborSet_sup]
        have := hdeg_cyc u; have := hdeg_ch u
        exact (Set.ncard_union_le _ _).trans (by dsimp; omega)
      · rw [SimpleGraph.edgeSet_sup, Set.ncard_union_eq hdisj,
          ncard_edgeSet_cycleGraph (by omega), hcard_ch]; omega
    exact ⟨_, isColoredCore_map hcore eqv (fun _ ↦ rfl)⟩

private def diamondFin4 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun u v ↦ s(u, v) ≠ s(1, 3)

private instance : DecidableRel diamondFin4.Adj := by
  unfold diamondFin4; infer_instance

private lemma connected_diamondFin4 : diamondFin4.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h0 : ∀ x : Fin 4, x ≠ 0 → diamondFin4.Adj 0 x := by decide
  by_cases hu : u = 0
  · subst hu; by_cases hv : v = 0; · subst hv; exact SimpleGraph.Reachable.refl 0
    exact (h0 v hv).reachable
  · by_cases hv : v = 0; · subst hv; exact (h0 u hu).symm.reachable
    exact (h0 u hu).symm.reachable.trans (h0 v hv).reachable

private lemma core_finite_bases :
    (∃ H : SimpleGraph (Fin 1 ⊕ Fin 2), IsColoredCore H Sum.isLeft 0 2 1) ∧
    (∃ H : SimpleGraph (Fin 2 ⊕ Fin 1), IsColoredCore H Sum.isLeft 1 2 0) ∧
    (∃ H : SimpleGraph (Fin 1 ⊕ Fin 3), IsColoredCore H Sum.isLeft 0 2 3) ∧
    (∃ H : SimpleGraph (Fin 2 ⊕ Fin 2), IsColoredCore H Sum.isLeft 0 4 1) := by
  have hK3 : (⊤ : SimpleGraph (Fin 3)).Connected := SimpleGraph.connected_top
  let e12 : Fin 3 ≃ Fin 1 ⊕ Fin 2 :=
    { toFun := fun | 0 => .inl 0 | 1 => .inr 0 | 2 => .inr 1
      invFun := fun | .inl 0 => 0 | .inr 0 => 1 | .inr 1 => 2
      left_inv := by decide, right_inv := by decide }
  let e21 : Fin 3 ≃ Fin 2 ⊕ Fin 1 :=
    { toFun := fun | 0 => .inl 0 | 1 => .inl 1 | 2 => .inr 0
      invFun := fun | .inl 0 => 0 | .inl 1 => 1 | .inr 0 => 2
      left_inv := by decide, right_inv := by decide }
  let e13 : Fin 4 ≃ Fin 1 ⊕ Fin 3 :=
    { toFun := fun | 0 => .inr 0 | 1 => .inl 0 | 2 => .inr 1 | 3 => .inr 2
      invFun := fun | .inl 0 => 1 | .inr 0 => 0 | .inr 1 => 2 | .inr 2 => 3
      left_inv := by decide, right_inv := by decide }
  let e22 : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
    { toFun := fun | 0 => .inr 0 | 1 => .inl 0 | 2 => .inr 1 | 3 => .inl 1
      invFun := fun | .inl 0 => 1 | .inl 1 => 3 | .inr 0 => 0 | .inr 1 => 2
      left_inv := by decide, right_inv := by decide }
  have hcheck3 : ∀ col : Fin 3 → Bool,
      (∀ w : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree w ≤ if col w then 2 else 3) →
      IsColoredCore (⊤ : SimpleGraph (Fin 3)) col
        (colSetCount (⊤ : SimpleGraph (Fin 3)) col true true)
        (colSetCount (⊤ : SimpleGraph (Fin 3)) col true false)
        (colSetCount (⊤ : SimpleGraph (Fin 3)) col false false) := fun col hle ↦
    ⟨hK3, fun w ↦ by rw [ncard_neighborSet_eq_deg]; exact hle w, rfl, rfl, rfl⟩
  have hcheck4 : ∀ col : Fin 4 → Bool,
      (∀ w : Fin 4, diamondFin4.degree w ≤ if col w then 2 else 3) →
      IsColoredCore diamondFin4 col
        (colSetCount diamondFin4 col true true)
        (colSetCount diamondFin4 col true false)
        (colSetCount diamondFin4 col false false) := fun col hle ↦
    ⟨connected_diamondFin4, fun w ↦ by rw [ncard_neighborSet_eq_deg]; exact hle w, rfl, rfl, rfl⟩
  have hc1 := isColoredCore_map (hcheck3 (fun i ↦ (e12 i).isLeft) (by decide)) e12 (fun _ ↦ rfl)
  have hc2 := isColoredCore_map (hcheck3 (fun i ↦ (e21 i).isLeft) (by decide)) e21 (fun _ ↦ rfl)
  have hc3 := isColoredCore_map (hcheck4 (fun i ↦ (e13 i).isLeft) (by decide)) e13 (fun _ ↦ rfl)
  have hc4 := isColoredCore_map (hcheck4 (fun i ↦ (e22 i).isLeft) (by decide)) e22 (fun _ ↦ rfl)
  refine ⟨⟨_, hc1.1, hc1.2.1, hc1.2.2.1.trans ?_, hc1.2.2.2.1.trans ?_, hc1.2.2.2.2.trans ?_⟩,
    ⟨_, hc2.1, hc2.2.1, hc2.2.2.1.trans ?_, hc2.2.2.2.1.trans ?_, hc2.2.2.2.2.trans ?_⟩,
    ⟨_, hc3.1, hc3.2.1, hc3.2.2.1.trans ?_, hc3.2.2.2.1.trans ?_, hc3.2.2.2.2.trans ?_⟩,
    ⟨_, hc4.1, hc4.2.1, hc4.2.2.1.trans ?_, hc4.2.2.2.1.trans ?_, hc4.2.2.2.2.trans ?_⟩⟩
  all_goals (rw [colSetCount_eq_card_filter]; decide)

private def addLeafGraph {W : Type*} (G : SimpleGraph W) (v₀ : W) : SimpleGraph (W ⊕ Unit) :=
  SimpleGraph.fromRel fun a b ↦ match a, b with
    | .inl x, .inl y => G.Adj x y
    | .inl x, .inr () => x = v₀
    | _, _ => False

private lemma addLeafGraph_adj_inl {W : Type*} (G : SimpleGraph W) (v₀ x y : W) :
    (addLeafGraph G v₀).Adj (.inl x) (.inl y) ↔ G.Adj x y := by
  simp only [addLeafGraph, SimpleGraph.fromRel_adj, ne_eq, Sum.inl.injEq]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim id fun hyx ↦ hyx.symm, fun h ↦ ⟨G.ne_of_adj h, Or.inl h⟩⟩

private lemma addLeafGraph_adj_inr {W : Type*} (G : SimpleGraph W) (v₀ x : W) (u : Unit) :
    (addLeafGraph G v₀).Adj (.inl x) (.inr u) ↔ x = v₀ := by
  cases u; simp [addLeafGraph]

private lemma isColoredCore_addLeaf {W : Type*} [Finite W] {G : SimpleGraph W}
    {col : W → Bool} {x22 x23 x33 : ℕ} (hG : IsColoredCore G col x22 x23 x33)
    (v₀ : W) (c_new : Bool) (hdiff : col v₀ ≠ c_new)
    (hslot : (G.neighborSet v₀).ncard + 1 ≤ if col v₀ then 2 else 3) :
    IsColoredCore (addLeafGraph G v₀) (Sum.elim col (fun _ ↦ c_new)) x22 (x23 + 1) x33 := by
  cases nonempty_fintype W
  let G' := addLeafGraph G v₀
  let col' : W ⊕ Unit → Bool := Sum.elim col (fun _ ↦ c_new)
  have hreach_inl : ∀ x y : W, G.Reachable x y → G'.Reachable (.inl x) (.inl y) := by
    intro x y ⟨p⟩; induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b _ hab _ ih =>
      exact ((addLeafGraph_adj_inl G v₀ a b).mpr hab).reachable.trans ih
  have hv₀_inr : G'.Adj (.inl v₀) (.inr ()) := (addLeafGraph_adj_inr G v₀ v₀ ()).mpr rfl
  have hconn : G'.Connected := by
    have _ : Nonempty (W ⊕ Unit) := ⟨.inr ()⟩
    refine ⟨fun a b ↦ ?_⟩
    have ha : G'.Reachable a (.inl v₀) := by
      rcases a with x | ⟨⟩; · exact hreach_inl x v₀ (hG.1 x v₀)
      exact hv₀_inr.symm.reachable
    have hb : G'.Reachable (.inl v₀) b := by
      rcases b with y | ⟨⟩; · exact hreach_inl v₀ y (hG.1 v₀ y)
      exact hv₀_inr.reachable
    exact ha.trans hb
  have hdeg : ∀ z : W ⊕ Unit, (G'.neighborSet z).ncard ≤ if col' z then 2 else 3 := by
    rintro (x | ⟨⟩)
    · by_cases hxv : x = v₀
      · subst hxv
        have hset : G'.neighborSet (.inl x) = (Sum.inl '' G.neighborSet x) ∪ {.inr ()} := by
          ext (y | u); · simp [G', addLeafGraph_adj_inl]
          cases u; simp [G', addLeafGraph_adj_inr]
        rw [hset, Set.ncard_union_eq (by simp), Set.ncard_image_of_injective _ Sum.inl_injective,
          Set.ncard_singleton]; dsimp only [col', Sum.elim_inl]; exact hslot
      · have hset : G'.neighborSet (.inl x) = Sum.inl '' G.neighborSet x := by
          ext (y | u); · simp [G', addLeafGraph_adj_inl]
          cases u; simp [G', addLeafGraph_adj_inr, hxv]
        rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective]
        dsimp only [col', Sum.elim_inl]; exact hG.2.1 x
    · have hset : G'.neighborSet (.inr ()) = {.inl v₀} := by
        ext (y | u)
        · rw [SimpleGraph.mem_neighborSet, SimpleGraph.adj_comm, addLeafGraph_adj_inr]; simp
        cases u; simp [G', addLeafGraph]
      rw [hset, Set.ncard_singleton]; dsimp only [col', Sum.elim_inr]; cases c_new <;> simp
  have hedge_cnt : ∀ c1 c2 : Bool,
      colSetCount G' col' c1 c2 = colSetCount G col c1 c2 +
        (if (col v₀ = c1 ∧ c_new = c2) ∨ (col v₀ = c2 ∧ c_new = c1) then 1 else 0) := by
    intro c1 c2
    let extra : Set (Sym2 (W ⊕ Unit)) :=
      if (col v₀ = c1 ∧ c_new = c2) ∨ (col v₀ = c2 ∧ c_new = c1) then {s(.inl v₀, .inr ())} else ∅
    have hset : {e ∈ G'.edgeSet | colPairPred col' c1 c2 e} =
        (Sym2.map Sum.inl '' {e ∈ G.edgeSet | colPairPred col c1 c2 e}) ∪ extra := by
      ext e; constructor
      · rintro ⟨heG', hcp⟩; induction e using Sym2.ind with | _ a b =>
          rcases a with x | ⟨⟩ <;> rcases b with y | ⟨⟩
          · exact Or.inl ⟨s(x, y), ⟨(addLeafGraph_adj_inl G v₀ x y).mp heG', hcp⟩, rfl⟩
          · have rfl_x := (addLeafGraph_adj_inr G v₀ x ()).mp heG'; subst rfl_x
            have hcp' : (col x = c1 ∧ c_new = c2) ∨ (col x = c2 ∧ c_new = c1) := hcp
            exact Or.inr (by simp [extra, hcp'])
          · have rfl_y := (addLeafGraph_adj_inr G v₀ y ()).mp (G'.adj_symm heG'); subst rfl_y
            have hcp' : (col y = c1 ∧ c_new = c2) ∨ (col y = c2 ∧ c_new = c1) := by
              simpa [colPairPred, col', or_comm, and_comm] using hcp
            exact Or.inr (by simp [extra, hcp', Sym2.eq_swap])
          · exact False.elim (G'.loopless.irrefl _ heG')
      · rintro (⟨e₀, ⟨he₀, hcp₀⟩, rfl⟩ | hnew)
        · induction e₀ using Sym2.ind with | _ x y =>
            exact ⟨(addLeafGraph_adj_inl G v₀ x y).mpr he₀, hcp₀⟩
        · dsimp only [extra] at hnew; split_ifs at hnew with hcond
          · rw [Set.mem_singleton_iff] at hnew; subst hnew; exact ⟨hv₀_inr, hcond⟩
          · exact False.elim hnew
    have hdisj : Disjoint
        (Sym2.map Sum.inl '' {e ∈ G.edgeSet | colPairPred col c1 c2 e}) extra := by
      dsimp only [extra]; split_ifs
      · rw [Set.disjoint_singleton_right]; rintro ⟨e₀, _, heq⟩
        induction e₀ using Sym2.ind with | _ x y => simp at heq
      · exact Set.disjoint_empty _
    have hex : extra.ncard =
        if (col v₀ = c1 ∧ c_new = c2) ∨ (col v₀ = c2 ∧ c_new = c1) then 1 else 0 := by
      dsimp only [extra]; split_ifs <;> simp
    rw [colSetCount, hset, Set.ncard_union_eq hdisj,
      Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective), ← colSetCount, hex]
  refine ⟨hconn, hdeg, ?_, ?_, ?_⟩
  · rw [hedge_cnt, hG.2.2.1]; cases hcv : col v₀ <;> cases hcn : c_new <;> simp_all
  · rw [hedge_cnt, hG.2.2.2.1]; cases hcv : col v₀ <;> cases hcn : c_new <;> simp_all
  · rw [hedge_cnt, hG.2.2.2.2]; cases hcv : col v₀ <;> cases hcn : c_new <;> simp_all

private def subdivGraph {W : Type*} (G : SimpleGraph W) (u₀ v₀ : W) : SimpleGraph (W ⊕ Unit) :=
  SimpleGraph.fromRel fun a b ↦ match a, b with
    | .inl x, .inl y => G.Adj x y ∧ s(x, y) ≠ s(u₀, v₀)
    | .inl x, .inr () => x = u₀ ∨ x = v₀
    | _, _ => False

private lemma subdivGraph_adj_inl {W : Type*} (G : SimpleGraph W) (u₀ v₀ x y : W) :
    (subdivGraph G u₀ v₀).Adj (.inl x) (.inl y) ↔ G.Adj x y ∧ s(x, y) ≠ s(u₀, v₀) := by
  simp only [subdivGraph, SimpleGraph.fromRel_adj, ne_eq, Sum.inl.injEq]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨G.ne_of_adj h.1, Or.inl h⟩⟩
  rcases h with h | h; · exact h
  exact ⟨h.1.symm, fun heq ↦ h.2 (Sym2.eq_swap.trans heq)⟩

private lemma subdivGraph_adj_inr {W : Type*} (G : SimpleGraph W) (u₀ v₀ x : W) (u : Unit) :
    (subdivGraph G u₀ v₀).Adj (.inl x) (.inr u) ↔ x = u₀ ∨ x = v₀ := by
  cases u; simp [subdivGraph]

private lemma isColoredCore_subdiv {W : Type*} [Finite W] {G : SimpleGraph W}
    {col : W → Bool} {x22 x23 x33 : ℕ} (hG : IsColoredCore G col x22 x23 x33)
    {u₀ v₀ : W} (hadj : G.Adj u₀ v₀) (c_new : Bool) :
    IsColoredCore (subdivGraph G u₀ v₀) (Sum.elim col (fun _ ↦ c_new))
      (x22 - (if col u₀ = true ∧ col v₀ = true then 1 else 0) +
        (if col u₀ = true ∧ c_new = true then 1 else 0) +
        (if col v₀ = true ∧ c_new = true then 1 else 0))
      (x23 - (if col u₀ ≠ col v₀ then 1 else 0) +
        (if col u₀ ≠ c_new then 1 else 0) +
        (if col v₀ ≠ c_new then 1 else 0))
      (x33 - (if col u₀ = false ∧ col v₀ = false then 1 else 0) +
        (if col u₀ = false ∧ c_new = false then 1 else 0) +
        (if col v₀ = false ∧ c_new = false then 1 else 0)) := by
  cases nonempty_fintype W
  let G' := subdivGraph G u₀ v₀
  let col' : W ⊕ Unit → Bool := Sum.elim col (fun _ ↦ c_new)
  have huv : u₀ ≠ v₀ := G.ne_of_adj hadj
  have hu_inr : G'.Adj (.inl u₀) (.inr ()) := (subdivGraph_adj_inr G u₀ v₀ u₀ ()).mpr (Or.inl rfl)
  have hv_inr : G'.Adj (.inl v₀) (.inr ()) := (subdivGraph_adj_inr G u₀ v₀ v₀ ()).mpr (Or.inr rfl)
  have hstep_reach : ∀ x y : W, G.Adj x y → G'.Reachable (.inl x) (.inl y) := fun x y hxy ↦ by
    by_cases hne : (x = u₀ ∧ y = v₀) ∨ (x = v₀ ∧ y = u₀)
    · rcases hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hu_inr.reachable.trans hv_inr.symm.reachable
      · exact hv_inr.reachable.trans hu_inr.symm.reachable
    · exact ((subdivGraph_adj_inl G u₀ v₀ x y).mpr
        ⟨hxy, fun hs ↦ hne (Sym2.eq_iff.mp hs)⟩).reachable
  have hreach_inl : ∀ x y : W, G.Reachable x y → G'.Reachable (.inl x) (.inl y) := by
    intro x y ⟨p⟩; induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b _ hab _ ih => exact (hstep_reach a b hab).trans ih
  have hconn : G'.Connected := by
    have _ : Nonempty (W ⊕ Unit) := ⟨.inr ()⟩
    refine ⟨fun a b ↦ ?_⟩
    have ha : G'.Reachable a (.inl u₀) := by
      rcases a with x | ⟨⟩; · exact hreach_inl x u₀ (hG.1 x u₀)
      exact hu_inr.symm.reachable
    have hb : G'.Reachable (.inl u₀) b := by
      rcases b with y | ⟨⟩; · exact hreach_inl u₀ y (hG.1 u₀ y)
      exact hu_inr.reachable
    exact ha.trans hb
  have hdeg_end : ∀ a b : W, G.Adj a b → s(a, b) = s(u₀, v₀) →
      (G'.neighborSet (.inl a)).ncard = (G.neighborSet a).ncard := fun a b hab hsab ↦ by
    have hab_ne : a ≠ b := G.ne_of_adj hab
    have ha_uv : a = u₀ ∨ a = v₀ := by
      rcases Sym2.eq_iff.mp hsab with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    have hset : G'.neighborSet (.inl a) = Sum.inl '' (G.neighborSet a \ {b}) ∪ {.inr ()} := by
      ext (y | u)
      · simp only [SimpleGraph.mem_neighborSet, G', subdivGraph_adj_inl, Set.mem_union,
          Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, Sum.inl.injEq, exists_eq_right,
          reduceCtorEq, or_false]
        refine ⟨fun ⟨hay, hne⟩ ↦ ⟨hay, fun hyb ↦ hne (hyb ▸ hsab)⟩, fun ⟨hay, hyb⟩ ↦ ⟨hay, ?_⟩⟩
        intro hsy; rw [← hsab] at hsy
        rcases Sym2.eq_iff.mp hsy with ⟨_, rfl⟩ | ⟨h1, _⟩; · exact hyb rfl
        exact hab_ne h1
      · cases u; simp [G', subdivGraph_adj_inr, ha_uv]
    rw [hset, Set.ncard_union_eq (by simp),
      Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_singleton,
      Set.ncard_sdiff_singleton_of_mem hab]
    have hpos : 0 < (G.neighborSet a).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨b, hab⟩
    omega
  have hdeg : ∀ z : W ⊕ Unit, (G'.neighborSet z).ncard ≤ if col' z then 2 else 3 := by
    rintro (x | ⟨⟩)
    · have hncard : (G'.neighborSet (.inl x)).ncard = (G.neighborSet x).ncard := by
        by_cases hxu : x = u₀; · subst hxu; exact hdeg_end x v₀ hadj rfl
        by_cases hxv : x = v₀; · subst hxv; exact hdeg_end x u₀ hadj.symm Sym2.eq_swap
        have hset : G'.neighborSet (.inl x) = Sum.inl '' G.neighborSet x := by
          ext (y | u)
          · simp only [SimpleGraph.mem_neighborSet, G', subdivGraph_adj_inl, Set.mem_image,
              Sum.inl.injEq, exists_eq_right]
            refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hs ↦ ?_⟩⟩
            rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩; · exact hxu h1
            exact hxv h1
          · cases u; simp [G', subdivGraph_adj_inr, hxu, hxv]
        rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective]
      rw [hncard]; dsimp only [col', Sum.elim_inl]; exact hG.2.1 x
    · have hset : G'.neighborSet (.inr ()) = {.inl u₀, .inl v₀} := by
        ext (y | u)
        · rw [SimpleGraph.mem_neighborSet, SimpleGraph.adj_comm, subdivGraph_adj_inr]; simp
        cases u; simp [G', subdivGraph]
      rw [hset, Set.ncard_pair (by simpa using huv)]
      dsimp only [col', Sum.elim_inr]; cases c_new <;> simp
  have hedge_cnt : ∀ c1 c2 : Bool,
      colSetCount G' col' c1 c2 =
        (colSetCount G col c1 c2 -
          (if (col u₀ = c1 ∧ col v₀ = c2) ∨ (col u₀ = c2 ∧ col v₀ = c1) then 1 else 0)) +
        (if (col u₀ = c1 ∧ c_new = c2) ∨ (col u₀ = c2 ∧ c_new = c1) then 1 else 0) +
        (if (col v₀ = c1 ∧ c_new = c2) ∨ (col v₀ = c2 ∧ c_new = c1) then 1 else 0) := by
    intro c1 c2
    let baseS := {e ∈ G.edgeSet | colPairPred col c1 c2 e} \ {s(u₀, v₀)}
    let eu : Set (Sym2 (W ⊕ Unit)) :=
      if (col u₀ = c1 ∧ c_new = c2) ∨ (col u₀ = c2 ∧ c_new = c1) then {s(.inl u₀, .inr ())} else ∅
    let ev : Set (Sym2 (W ⊕ Unit)) :=
      if (col v₀ = c1 ∧ c_new = c2) ∨ (col v₀ = c2 ∧ c_new = c1) then {s(.inl v₀, .inr ())} else ∅
    have hset : {e ∈ G'.edgeSet | colPairPred col' c1 c2 e} =
        (Sym2.map Sum.inl '' baseS) ∪ (eu ∪ ev) := by
      ext e; constructor
      · rintro ⟨heG', hcp⟩; induction e using Sym2.ind with | _ a b =>
          rcases a with x | ⟨⟩ <;> rcases b with y | ⟨⟩
          · obtain ⟨hxy, hne⟩ := (subdivGraph_adj_inl G u₀ v₀ x y).mp heG'
            exact Or.inl ⟨s(x, y), ⟨⟨G.mem_edgeSet.mpr hxy, hcp⟩, hne⟩, rfl⟩
          · rcases (subdivGraph_adj_inr G u₀ v₀ x ()).mp heG' with rfl | rfl
            · have hcp' : (col x = c1 ∧ c_new = c2) ∨ (col x = c2 ∧ c_new = c1) := hcp
              exact Or.inr (Or.inl (by simp [eu, hcp']))
            · have hcp' : (col x = c1 ∧ c_new = c2) ∨ (col x = c2 ∧ c_new = c1) := hcp
              exact Or.inr (Or.inr (by simp [ev, hcp']))
          · rcases (subdivGraph_adj_inr G u₀ v₀ y ()).mp (G'.adj_symm heG') with rfl | rfl
            · have hcp' : (col y = c1 ∧ c_new = c2) ∨ (col y = c2 ∧ c_new = c1) := by
                simpa [colPairPred, col', or_comm, and_comm] using hcp
              exact Or.inr (Or.inl (by simp [eu, hcp', Sym2.eq_swap]))
            · have hcp' : (col y = c1 ∧ c_new = c2) ∨ (col y = c2 ∧ c_new = c1) := by
                simpa [colPairPred, col', or_comm, and_comm] using hcp
              exact Or.inr (Or.inr (by simp [ev, hcp', Sym2.eq_swap]))
          · exact False.elim (G'.loopless.irrefl _ heG')
      · rintro (⟨e₀, ⟨⟨he₀, hcp₀⟩, hne⟩, rfl⟩ | hnew | hnew)
        · induction e₀ using Sym2.ind with | _ x y =>
            exact ⟨(subdivGraph_adj_inl G u₀ v₀ x y).mpr ⟨he₀, hne⟩, hcp₀⟩
        · dsimp only [eu] at hnew; split_ifs at hnew with hcond
          · rw [Set.mem_singleton_iff] at hnew; subst hnew; exact ⟨hu_inr, hcond⟩
          · exact False.elim hnew
        · dsimp only [ev] at hnew; split_ifs at hnew with hcond
          · rw [Set.mem_singleton_iff] at hnew; subst hnew; exact ⟨hv_inr, hcond⟩
          · exact False.elim hnew
    have hdisj1 : Disjoint (Sym2.map Sum.inl '' baseS) (eu ∪ ev) := by
      rw [Set.disjoint_left]; rintro _ ⟨e₀, _, rfl⟩ (h1 | h1)
      · dsimp only [eu] at h1; split_ifs at h1
        · induction e₀ using Sym2.ind with | _ x y => simp at h1
        · exact h1
      · dsimp only [ev] at h1; split_ifs at h1
        · induction e₀ using Sym2.ind with | _ x y => simp at h1
        · exact h1
    have hdisj2 : Disjoint eu ev := by
      rw [Set.disjoint_left]; intro z hzu hzv; dsimp only [eu, ev] at hzu hzv
      split_ifs at hzu hzv
      · rw [Set.mem_singleton_iff] at hzu hzv; rw [hzu] at hzv
        rcases Sym2.eq_iff.mp hzv with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact huv (Sum.inl.inj h1)
        · exact Sum.inl_ne_inr h1
      · exact hzv
      · exact hzu
      · exact hzu
    have hbase : baseS.ncard = colSetCount G col c1 c2 -
        (if (col u₀ = c1 ∧ col v₀ = c2) ∨ (col u₀ = c2 ∧ col v₀ = c1) then 1 else 0) := by
      dsimp only [baseS]; split_ifs with hcond
      · exact Set.ncard_sdiff_singleton_of_mem ⟨G.mem_edgeSet.mpr hadj, hcond⟩
      · have hnot : s(u₀, v₀) ∉ {e ∈ G.edgeSet | colPairPred col c1 c2 e} := fun h ↦ hcond h.2
        rw [Set.sdiff_singleton_eq_self hnot, Nat.sub_zero]; rfl
    have heu : eu.ncard =
        if (col u₀ = c1 ∧ c_new = c2) ∨ (col u₀ = c2 ∧ c_new = c1) then 1 else 0 := by
      dsimp only [eu]; split_ifs <;> simp
    have hev : ev.ncard =
        if (col v₀ = c1 ∧ c_new = c2) ∨ (col v₀ = c2 ∧ c_new = c1) then 1 else 0 := by
      dsimp only [ev]; split_ifs <;> simp
    rw [colSetCount, hset, Set.ncard_union_eq hdisj1, Set.ncard_union_eq hdisj2,
      Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
      hbase, heu, hev, add_assoc]
  refine ⟨hconn, hdeg, ?_, ?_, ?_⟩
  · rw [hedge_cnt, hG.2.2.1]; cases col u₀ <;> cases col v₀ <;> cases c_new <;> simp
  · rw [hedge_cnt, hG.2.2.2.1]; cases col u₀ <;> cases col v₀ <;> cases c_new <;> simp
  · rw [hedge_cnt, hG.2.2.2.2]; cases col u₀ <;> cases col v₀ <;> cases c_new <;> simp

private def stepInlEquiv (k n3 : ℕ) : (Fin k ⊕ Fin n3) ⊕ Unit ≃ Fin (k + 1) ⊕ Fin n3 where
  toFun | .inl (.inl i) => .inl i.castSucc | .inl (.inr j) => .inr j | .inr () => .inl (Fin.last k)
  invFun | .inl i => if h : i.1 < k then .inl (.inl ⟨i.1, h⟩) else .inr () | .inr j => .inl (.inr j)
  left_inv := by
    rintro ((i | j) | ⟨⟩)
    · exact dite_eq_left_of_eq_true (eq_true i.is_lt)
    · rfl
    · exact dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl k))
  right_inv := by
    rintro (i | j)
    · dsimp; split_ifs with h
      · exact congrArg Sum.inl (Fin.ext rfl)
      · exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · rfl

private def stepInrEquiv (n2 k : ℕ) : (Fin n2 ⊕ Fin k) ⊕ Unit ≃ Fin n2 ⊕ Fin (k + 1) where
  toFun | .inl (.inl i) => .inl i | .inl (.inr j) => .inr j.castSucc | .inr () => .inr (Fin.last k)
  invFun | .inl i => .inl (.inl i) | .inr j => if h : j.1 < k then .inl (.inr ⟨j.1, h⟩) else .inr ()
  left_inv := by
    rintro ((i | j) | ⟨⟩)
    · rfl
    · exact dite_eq_left_of_eq_true (eq_true j.is_lt)
    · exact dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl k))
  right_inv := by
    rintro (i | j)
    · rfl
    · dsimp; split_ifs with h
      · exact congrArg Sum.inr (Fin.ext rfl)
      · exact congrArg Sum.inr (Fin.ext (by dsimp; omega))

private lemma exists_edge_of_colSetCount_pos {W : Type*} [Finite W] {G : SimpleGraph W}
    {col : W → Bool} {c1 c2 : Bool} (hpos : 1 ≤ colSetCount G col c1 c2) :
    ∃ u v : W, G.Adj u v ∧ col u = c1 ∧ col v = c2 := by
  have hpos' : 0 < {e ∈ G.edgeSet | colPairPred col c1 c2 e}.ncard := by
    rw [← colSetCount]; omega
  obtain ⟨e, heG, hcp⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos'
  induction e using Sym2.ind with | _ u v =>
    rcases hcp with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨u, v, G.mem_edgeSet.mp heG, hu, hv⟩
    · exact ⟨v, u, (G.mem_edgeSet.mp heG).symm, hv, hu⟩

private lemma card_filter_isLeft (n2 n3 : ℕ) :
    #(Finset.univ.filter fun w : Fin n2 ⊕ Fin n3 ↦ w.isLeft = true) = n2 ∧
    #(Finset.univ.filter fun w : Fin n2 ⊕ Fin n3 ↦ w.isLeft = false) = n3 := by
  have h1 : (Finset.univ.filter fun w : Fin n2 ⊕ Fin n3 ↦ w.isLeft = true) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by ext (i | j) <;> simp
  have h2 : (Finset.univ.filter fun w : Fin n2 ⊕ Fin n3 ↦ w.isLeft = false) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by ext (i | j) <;> simp
  rw [h1, h2, Finset.card_map, Finset.card_map, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin]; exact ⟨rfl, rfl⟩

private lemma exists_core_of_coreBounds :
    ∀ s : ℕ, ∀ {n2 n3 x22 x23 x33 : ℕ}, n2 + n3 = s →
      CoreBounds n2 n3 x22 x23 x33 →
      ∃ H : SimpleGraph (Fin n2 ⊕ Fin n3), IsColoredCore H Sum.isLeft x22 x23 x33 := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro n2 n3 x22 x23 x33 hs hcb
    rcases Nat.eq_zero_or_pos n3 with rfl | hn3; · exact core_of_n3_zero hcb
    rcases Nat.eq_zero_or_pos n2 with rfl | hn2; · exact core_of_n2_zero hcb
    obtain ⟨hb1, hb2, hb3, hb4⟩ := core_finite_bases
    rcases coreBounds_trichotomy hcb hn2 hn3 with
        ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨hx22, hn2_2, hsub⟩ | ⟨hx23, hsub⟩ | ⟨hx23, hsub⟩ |
        ⟨hx23_2, hsub⟩ | ⟨hx33, hx23, hsub⟩
    · exact hb1
    · exact hb2
    · exact hb3
    · exact hb4
    · obtain ⟨k, rfl⟩ : ∃ k, n2 = k + 1 := ⟨n2 - 1, by omega⟩
      simp only [add_tsub_cancel_right] at hsub
      obtain ⟨H₀, hH₀⟩ := ih (k + n3) (by omega) rfl hsub
      have hx23_pos : 1 ≤ x23 := by dsimp only [CoreBounds] at hsub; omega
      obtain ⟨u₀, v₀, hadj, hu₀, hv₀⟩ :=
        exists_edge_of_colSetCount_pos (hH₀.2.2.2.1.symm ▸ hx23_pos)
      have hstep := isColoredCore_subdiv hH₀ hadj true
      rw [hu₀, hv₀] at hstep; dsimp at hstep
      exact ⟨_, isColoredCore_map ⟨hstep.1, hstep.2.1, hstep.2.2.1.trans (by omega),
        hstep.2.2.2.1.trans (by omega), hstep.2.2.2.2.trans (by omega)⟩
        (stepInlEquiv k n3) (by rintro ((_ | _) | ⟨⟩) <;> rfl)⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n2 = k + 1 := ⟨n2 - 1, by omega⟩
      simp only [add_tsub_cancel_right] at hsub
      obtain ⟨H₀, hH₀⟩ := ih (k + n3) (by omega) rfl hsub
      have hsum3 := sum_ncard_neighborSet_col H₀ Sum.isLeft false
      have h23_symm : colSetCount H₀ Sum.isLeft false true = x23 - 1 := by
        rw [← hH₀.2.2.2.1, colSetCount]; congr 1; ext e
        induction e using Sym2.ind with | _ a b => simp [colPairPred, or_comm, and_comm]
      rw [hH₀.2.2.2.2, Bool.not_false, h23_symm] at hsum3
      have hlt : ∑ w ∈ Finset.univ.filter (fun w : Fin k ⊕ Fin n3 ↦ w.isLeft = false),
          (H₀.neighborSet w).ncard <
          ∑ _w ∈ Finset.univ.filter (fun w : Fin k ⊕ Fin n3 ↦ w.isLeft = false), 3 := by
        rw [Finset.sum_const, smul_eq_mul, (card_filter_isLeft k n3).2, hsum3]
        dsimp only [CoreBounds] at hcb; omega
      obtain ⟨v₀, hv₀F, hv₀_lt⟩ := Finset.exists_lt_of_sum_lt hlt
      have hv₀_col : v₀.isLeft = false := (Finset.mem_filter.mp hv₀F).2
      have hstep := isColoredCore_addLeaf hH₀ v₀ true (by simp [hv₀_col])
        (by rw [hv₀_col]; dsimp; omega)
      exact ⟨_, isColoredCore_map ⟨hstep.1, hstep.2.1, hstep.2.2.1,
        hstep.2.2.2.1.trans (by omega), hstep.2.2.2.2⟩
        (stepInlEquiv k n3) (by rintro ((_ | _) | ⟨⟩) <;> rfl)⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n3 = k + 1 := ⟨n3 - 1, by omega⟩
      simp only [add_tsub_cancel_right] at hsub
      obtain ⟨H₀, hH₀⟩ := ih (n2 + k) (by omega) rfl hsub
      have hsum2 := sum_ncard_neighborSet_col H₀ Sum.isLeft true
      rw [hH₀.2.2.1, Bool.not_true, hH₀.2.2.2.1] at hsum2
      have hlt : ∑ w ∈ Finset.univ.filter (fun w : Fin n2 ⊕ Fin k ↦ w.isLeft = true),
          (H₀.neighborSet w).ncard <
          ∑ _w ∈ Finset.univ.filter (fun w : Fin n2 ⊕ Fin k ↦ w.isLeft = true), 2 := by
        rw [Finset.sum_const, smul_eq_mul, (card_filter_isLeft n2 k).1, hsum2]
        dsimp only [CoreBounds] at hcb; omega
      obtain ⟨v₀, hv₀F, hv₀_lt⟩ := Finset.exists_lt_of_sum_lt hlt
      have hv₀_col : v₀.isLeft = true := (Finset.mem_filter.mp hv₀F).2
      have hstep := isColoredCore_addLeaf hH₀ v₀ false (by simp [hv₀_col])
        (by rw [hv₀_col]; dsimp; omega)
      exact ⟨_, isColoredCore_map ⟨hstep.1, hstep.2.1, hstep.2.2.1,
        hstep.2.2.2.1.trans (by omega), hstep.2.2.2.2⟩
        (stepInrEquiv n2 k) (by rintro ((_ | _) | ⟨⟩) <;> rfl)⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n2 = k + 1 := ⟨n2 - 1, by omega⟩
      simp only [add_tsub_cancel_right] at hsub
      obtain ⟨H₀, hH₀⟩ := ih (k + n3) (by omega) rfl hsub
      obtain ⟨u₀, v₀, hadj, hu₀, hv₀⟩ :=
        exists_edge_of_colSetCount_pos (hH₀.2.2.2.2.symm ▸ (Nat.le_add_left 1 x33))
      have hstep := isColoredCore_subdiv hH₀ hadj true
      rw [hu₀, hv₀] at hstep; dsimp at hstep
      exact ⟨_, isColoredCore_map ⟨hstep.1, hstep.2.1, hstep.2.2.1.trans (by omega),
        hstep.2.2.2.1.trans (by omega), hstep.2.2.2.2.trans (by omega)⟩
        (stepInlEquiv k n3) (by rintro ((_ | _) | ⟨⟩) <;> rfl)⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n3 = k + 1 := ⟨n3 - 1, by omega⟩
      simp only [add_tsub_cancel_right] at hsub
      obtain ⟨H₀, hH₀⟩ := ih (n2 + k) (by omega) rfl hsub
      obtain ⟨u₀, v₀, hadj, hu₀, hv₀⟩ :=
        exists_edge_of_colSetCount_pos (hH₀.2.2.2.1.symm ▸ hx23)
      have hstep := isColoredCore_subdiv hH₀ hadj false
      rw [hu₀, hv₀] at hstep; dsimp at hstep
      exact ⟨_, isColoredCore_map ⟨hstep.1, hstep.2.1, hstep.2.2.1.trans (by omega),
        hstep.2.2.2.1.trans (by omega), hstep.2.2.2.2.trans (by omega)⟩
        (stepInrEquiv n2 k) (by rintro ((_ | _) | ⟨⟩) <;> rfl)⟩

private def attachUnifiedLeaves {U : Type*} (H : SimpleGraph U) (rem : U → ℕ) :
    SimpleGraph ((Σ u : U, Fin (rem u)) ⊕ U) :=
  SimpleGraph.fromRel fun a b ↦ match a, b with
    | .inr u, .inr v => H.Adj u v
    | .inl p, .inr u => p.1 = u
    | _, _ => False

private lemma attachUnifiedLeaves_adj_inr {U : Type*} (H : SimpleGraph U) (rem : U → ℕ)
    (u v : U) : (attachUnifiedLeaves H rem).Adj (.inr u) (.inr v) ↔ H.Adj u v := by
  simp only [attachUnifiedLeaves, SimpleGraph.fromRel_adj, ne_eq, Sum.inr.injEq]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim id fun hvu ↦ hvu.symm, fun h ↦ ⟨H.ne_of_adj h, Or.inl h⟩⟩

private lemma attachUnifiedLeaves_adj_leaf {U : Type*} (H : SimpleGraph U) (rem : U → ℕ)
    (p : Σ u : U, Fin (rem u)) (u : U) :
    (attachUnifiedLeaves H rem).Adj (.inl p) (.inr u) ↔ p.1 = u := by
  simp [attachUnifiedLeaves]

private lemma realize_from_coloredCore {U V : Type*} [Fintype U] [Fintype V]
    (H : SimpleGraph U) (col : U → Bool) {m : ℕ} (x : EdgeCounts)
    (hcore : IsColoredCore H col x.x22 x.x23 x.x33)
    (hrem_t : ∑ u ∈ Finset.univ.filter (fun u ↦ col u = true),
      ((if col u then 2 else 3) - (H.neighborSet u).ncard) = x.x12)
    (hrem_f : ∑ u ∈ Finset.univ.filter (fun u ↦ col u = false),
      ((if col u then 2 else 3) - (H.neighborSet u).ncard) = x.x13)
    (hcard_eq : x.x12 + x.x13 + Fintype.card U = Fintype.card V)
    (hmsum : m = x.x12 + x.x13 + x.x22 + x.x23 + x.x33)
    (hn : 7 ≤ Fintype.card V) (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V) :
    ∃ G : SimpleGraph V, IsChemicalGraph G ∧ G.edgeSet.ncard = m ∧ edgeCounts G = x := by
  classical
  obtain ⟨hH_conn, hH_deg, hH22, hH23, hH33⟩ := hcore
  let tdeg : U → ℕ := fun u ↦ if col u then 2 else 3
  let rem : U → ℕ := fun u ↦ tdeg u - (H.neighborSet u).ncard
  let W₀ := (Σ u : U, Fin (rem u)) ⊕ U
  let G₀ : SimpleGraph W₀ := attachUnifiedLeaves H rem
  have hcardW₀ : Fintype.card W₀ = Fintype.card V := by
    have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset U))
      (p := fun u ↦ col u = true) (f := rem)
    simp only [Bool.not_eq_true] at hpart
    simp only [W₀, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    change (∑ u : U, rem u) + Fintype.card U = Fintype.card V
    rw [← hpart]; dsimp only [rem, tdeg]; rw [hrem_t, hrem_f, hcard_eq]
  have hG₀_conn : G₀.Connected := by
    obtain ⟨c₀⟩ := hH_conn.nonempty
    have _ : Nonempty W₀ := ⟨.inr c₀⟩
    have hreach_inr : ∀ u v : U, H.Reachable u v → G₀.Reachable (.inr u) (.inr v) := by
      intro u v ⟨p⟩; induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b _ hab _ ih =>
        exact ((attachUnifiedLeaves_adj_inr H rem a b).mpr hab).reachable.trans ih
    have hto_core : ∀ a : W₀, ∃ u : U, G₀.Reachable a (.inr u) := by
      rintro (p | u)
      · exact ⟨p.1, ((attachUnifiedLeaves_adj_leaf H rem p p.1).mpr rfl).reachable⟩
      · exact ⟨u, SimpleGraph.Reachable.refl _⟩
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨ua, hua⟩ := hto_core a; obtain ⟨ub, hub⟩ := hto_core b
    exact hua.trans ((hreach_inr ua ub (hH_conn ua ub)).trans hub.symm)
  have hG₀_deg : ∀ z : W₀, (G₀.neighborSet z).ncard =
      match z with | .inl _ => 1 | .inr u => tdeg u := by
    rintro (p | u)
    · have hset : G₀.neighborSet (.inl p) = {.inr p.1} := by
        ext (q | v); · simp [G₀, attachUnifiedLeaves]
        rw [SimpleGraph.mem_neighborSet, attachUnifiedLeaves_adj_leaf, Set.mem_singleton_iff,
          Sum.inr.injEq, eq_comm]
      rw [hset, Set.ncard_singleton]
    · let fl : Fin (rem u) → W₀ := fun t ↦ .inl ⟨u, t⟩
      have hfl_inj : Function.Injective fl := fun t1 t2 h ↦
        eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2
      have hset : G₀.neighborSet (.inr u) = (Sum.inr '' H.neighborSet u) ∪ Set.range fl := by
        ext (q | v)
        · rw [SimpleGraph.mem_neighborSet, SimpleGraph.adj_comm, attachUnifiedLeaves_adj_leaf]
          simp only [Set.mem_union, Set.mem_image, reduceCtorEq, and_false, exists_false,
            false_or, Set.mem_range, fl]
          exact ⟨fun h ↦ by subst h; exact ⟨q.2, rfl⟩, fun ⟨t, ht⟩ ↦ by cases ht; rfl⟩
        · simp only [SimpleGraph.mem_neighborSet, G₀, attachUnifiedLeaves_adj_inr, Set.mem_union,
            Set.mem_image, Set.mem_range, fl, reduceCtorEq, exists_false, or_false]
          exact ⟨fun h ↦ ⟨v, h, rfl⟩, fun ⟨x, hx, heq⟩ ↦ Sum.inr.inj heq ▸ hx⟩
      have hdisj : Disjoint (Sum.inr '' H.neighborSet u) (Set.range fl) := by
        rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, h⟩; cases h
      rw [hset, Set.ncard_union_eq hdisj,
        Set.ncard_image_of_injective _ Sum.inr_injective,
        Set.ncard_range_of_injective hfl_inj, Nat.card_fin]
      exact Nat.add_sub_of_le (hH_deg u)
  have hadj_cases : ∀ a b : W₀, G₀.Adj a b →
      (∃ p : Σ u : U, Fin (rem u),
        (a = .inl p ∧ b = .inr p.1) ∨ (b = .inl p ∧ a = .inr p.1)) ∨
      (∃ u v : U, a = .inr u ∧ b = .inr v ∧ H.Adj u v) := by
    intro a b hab; rcases a with p | u <;> rcases b with q | v
    · exact False.elim (by simp [G₀, attachUnifiedLeaves] at hab)
    · have hp := (attachUnifiedLeaves_adj_leaf H rem p v).mp hab
      subst hp; exact Or.inl ⟨p, Or.inl ⟨rfl, rfl⟩⟩
    · have hq := (attachUnifiedLeaves_adj_leaf H rem q u).mp (G₀.adj_symm hab)
      subst hq; exact Or.inl ⟨q, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨u, v, rfl, rfl, (attachUnifiedLeaves_adj_inr H rem u v).mp hab⟩
  have hleaf_cnt : ∀ (d : ℕ) (c : Bool), d = (if c then 2 else 3) →
      edgeTypeCount G₀ 1 d = ∑ u ∈ Finset.univ.filter (fun u : U ↦ col u = c), rem u := by
    intro d c hd
    let S := {p : Σ u : U, Fin (rem u) | col p.1 = c}
    let f : (Σ u : U, Fin (rem u)) → Sym2 W₀ := fun p ↦ s(.inl p, .inr p.1)
    have hinj : Function.Injective f := fun p1 p2 h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Sum.inl.inj h1
      · exact False.elim (Sum.inl_ne_inr h1)
    have himg : {e ∈ G₀.edgeSet | IsEdgeOfDegrees G₀ 1 d e} = f '' S := by
      ext e; constructor
      · rintro ⟨he, hdeg_e⟩; induction e using Sym2.ind with | _ a b =>
          rw [isEdgeOfDegrees_mk_iff_or, hG₀_deg a, hG₀_deg b] at hdeg_e
          rcases hadj_cases a b he with ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨u, v, rfl, rfl, _⟩
          · refine ⟨p, ?_, rfl⟩
            change col p.1 = c; dsimp only [tdeg] at hdeg_e; subst hd
            revert hdeg_e; cases col p.1 <;> cases c <;> decide
          · refine ⟨p, ?_, Sym2.eq_swap⟩
            change col p.1 = c; dsimp only [tdeg] at hdeg_e; subst hd
            revert hdeg_e; cases col p.1 <;> cases c <;> decide
          · exfalso; dsimp only [tdeg] at hdeg_e; subst hd
            cases hu : col u <;> cases hv : col v <;> cases c <;>
              rw [hu, hv] at hdeg_e <;> revert hdeg_e <;> decide
      · rintro ⟨p, hpS, rfl⟩
        have hpc : col p.1 = c := hpS
        refine ⟨(attachUnifiedLeaves_adj_leaf H rem p p.1).mpr rfl,
          (isEdgeOfDegrees_mk_iff_or G₀ 1 d _ _).mpr ?_⟩
        rw [hG₀_deg (.inl p), hG₀_deg (.inr p.1)]; exact Or.inl ⟨rfl, by simp [tdeg, hpc, hd]⟩
    have hcardS : S.ncard = ∑ u ∈ Finset.univ.filter (fun u : U ↦ col u = c), rem u := by
      let FS := (Finset.univ.filter fun u : U ↦ col u = c).sigma
        fun u ↦ (Finset.univ : Finset (Fin (rem u)))
      have hcoe : (FS : Set (Σ u : U, Fin (rem u))) = S := by
        ext ⟨u, t⟩
        simp only [FS, S, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter,
          Finset.mem_univ, true_and, and_true, Set.mem_ofPred_eq]
      rw [← hcoe, Set.ncard_coe_finset, Finset.card_sigma]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [Finset.card_univ, Fintype.card_fin]
    rw [edgeTypeCount_def, himg, Set.ncard_image_of_injective _ hinj, hcardS]
  have hcore_edge : ∀ (d1 d2 : ℕ) (c1 c2 : Bool),
      d1 = (if c1 then 2 else 3) → d2 = (if c2 then 2 else 3) →
      edgeTypeCount G₀ d1 d2 = colSetCount H col c1 c2 := by
    intro d1 d2 c1 c2 hd1 hd2
    have himg : {e ∈ G₀.edgeSet | IsEdgeOfDegrees G₀ d1 d2 e} =
        Sym2.map Sum.inr '' {e ∈ H.edgeSet | colPairPred col c1 c2 e} := by
      ext e; constructor
      · rintro ⟨he, hdeg_e⟩; induction e using Sym2.ind with | _ a b =>
          rw [isEdgeOfDegrees_mk_iff_or, hG₀_deg a, hG₀_deg b] at hdeg_e
          rcases hadj_cases a b he with ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨u, v, rfl, rfl, huv⟩
          · exfalso; subst hd1 hd2; cases c1 <;> cases c2 <;> simp at hdeg_e
          · exfalso; subst hd1 hd2; cases c1 <;> cases c2 <;> simp at hdeg_e
          · refine ⟨s(u, v), ⟨huv, ?_⟩, rfl⟩
            change (col u = c1 ∧ col v = c2) ∨ (col u = c2 ∧ col v = c1)
            dsimp only [tdeg] at hdeg_e; subst hd1 hd2
            cases hu : col u <;> cases hv : col v <;> cases c1 <;> cases c2 <;>
              rw [hu, hv] at hdeg_e <;> revert hdeg_e <;> decide
      · rintro ⟨e₀, ⟨he₀, hcp₀⟩, rfl⟩
        induction e₀ using Sym2.ind with | _ u v =>
          have hcp' : (col u = c1 ∧ col v = c2) ∨ (col u = c2 ∧ col v = c1) := hcp₀
          refine ⟨(attachUnifiedLeaves_adj_inr H rem u v).mpr he₀,
            (isEdgeOfDegrees_mk_iff_or G₀ d1 d2 (.inr u) (.inr v)).mpr ?_⟩
          rw [hG₀_deg (.inr u), hG₀_deg (.inr v)]; dsimp only [tdeg]; subst hd1 hd2
          cases hu : col u <;> cases hv : col v <;> cases c1 <;> cases c2 <;>
            rw [hu, hv] at hcp' <;> revert hcp' <;> decide
    rw [edgeTypeCount_def, himg,
      Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inr_injective), colSetCount]
  have hxG₀ : edgeCounts G₀ = x := by
    ext
    · exact (hleaf_cnt 2 true rfl).trans hrem_t
    · exact (hleaf_cnt 3 false rfl).trans hrem_f
    · exact (hcore_edge 2 2 true true rfl rfl).trans hH22
    · exact (hcore_edge 2 3 true false rfl rfl).trans hH23
    · exact (hcore_edge 3 3 false false rfl rfl).trans hH33
  have hdeg3_G₀ : ∀ z : W₀, (G₀.neighborSet z).ncard ≤ 3 := fun z ↦ by
    rw [hG₀_deg z]; rcases z with _ | u
    · change 1 ≤ 3; decide
    · change tdeg u ≤ 3; dsimp [tdeg]; split_ifs <;> decide
  have hmG₀ : G₀.edgeSet.ncard = m := by
    rw [ncard_edgeSet_eq_sum hG₀_conn (by omega) hdeg3_G₀, hxG₀, hmsum]
  let eqvV : W₀ ≃ V := Fintype.equivOfCardEq hcardW₀
  let isoV : G₀ ≃g G₀.map eqvV.toEmbedding := SimpleGraph.Iso.map eqvV G₀
  refine ⟨G₀.map eqvV.toEmbedding, ?_, (Iso.ncard_edgeSet_eq isoV).symm.trans hmG₀,
    (Iso.edgeCounts_eq isoV).symm.trans hxG₀⟩
  rw [← Iso.isChemicalGraph_iff isoV, isChemicalGraph_iff_nat, hcardW₀, hmG₀]
  exact ⟨hG₀_conn, hn, hm2, hdeg3_G₀⟩

/-- For `7 ≤ n` and `2 * m + 3 ≤ 3 * n`, an edge-count record `x` is realized by a chemical graph
on `V` (`Fintype.card V = n`) of size `m` iff `MeetsHansenConditions n m x` holds. -/
theorem exists_chemicalGraph_iff_meetsHansenConditions {V : Type*} [Fintype V] {m : ℕ}
    (hn : 7 ≤ Fintype.card V) (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V) (x : EdgeCounts) :
    (∃ G : SimpleGraph V, IsChemicalGraph G ∧ G.edgeSet.ncard = m ∧ edgeCounts G = x) ↔
      MeetsHansenConditions (Fintype.card V) m x := by
  refine ⟨fun ⟨G, hG, hGm, hGx⟩ ↦ hGm ▸ hGx ▸ hG.meetsHansenConditions, fun hM ↦ ?_⟩
  obtain ⟨n1, n2, n3, hn1, hn2, hn3, hnsum, hmsum, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ := hM
  simp only [deltaIndicator_eq_min] at hc4 hc5 hc6
  have hcb : CoreBounds n2 n3 x.x22 x.x23 x.x33 :=
    ⟨by omega, by omega, by omega,
      fun h ↦ by have := hc1 (by simp [h]); subst h; omega,
      fun h ↦ by have := hc1 (by simp [h]); subst h; omega,
      fun h ↦ by have := hc1 (by simp [h]); subst h; omega,
      fun h ↦ by have := hc2 (by simp [h]); subst h; omega,
      fun h ↦ by have := hc2 (by simp [h]); subst h; omega,
      fun ⟨h1, h2⟩ ↦ by have := hc3 ⟨by simp [h1], h2⟩; subst h1 h2; omega,
      fun ⟨h1, h2⟩ ↦ by have := hc3 ⟨by simp [h1], h2⟩; subst h1 h2; omega,
      hc4, hc5, hc6, hc7⟩
  obtain ⟨H, hcore⟩ := exists_core_of_coreBounds (n2 + n3) rfl hcb
  refine realize_from_coloredCore H Sum.isLeft x hcore ?_ ?_ ?_ hmsum hn hm2
  · have hs := sum_ncard_neighborSet_col H Sum.isLeft true
    rw [hcore.2.2.1, Bool.not_true, hcore.2.2.2.1] at hs
    have hadd : ∑ u ∈ Finset.univ.filter (fun u : Fin n2 ⊕ Fin n3 ↦ u.isLeft = true),
        (((if u.isLeft then 2 else 3) - (H.neighborSet u).ncard) + (H.neighborSet u).ncard) =
        2 * n2 := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ 2) (fun u hu ↦ by
        have hle := hcore.2.1 u; have hc := (Finset.mem_filter.mp hu).2
        rw [hc] at hle ⊢; dsimp at hle ⊢; omega),
        Finset.sum_const, (card_filter_isLeft n2 n3).1, smul_eq_mul, mul_comm]
    rw [Finset.sum_add_distrib, hs] at hadd; omega
  · have hs := sum_ncard_neighborSet_col H Sum.isLeft false
    have hsymm : colSetCount H Sum.isLeft false true = x.x23 := by
      rw [← hcore.2.2.2.1, colSetCount]; congr 1; ext e
      induction e using Sym2.ind with | _ a b => simp [colPairPred, or_comm, and_comm]
    rw [hcore.2.2.2.2, Bool.not_false, hsymm] at hs
    have hadd : ∑ u ∈ Finset.univ.filter (fun u : Fin n2 ⊕ Fin n3 ↦ u.isLeft = false),
        (((if u.isLeft then 2 else 3) - (H.neighborSet u).ncard) + (H.neighborSet u).ncard) =
        3 * n3 := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ 3) (fun u hu ↦ by
        have hle := hcore.2.1 u; have hc := (Finset.mem_filter.mp hu).2
        rw [hc] at hle ⊢; dsimp at hle ⊢; omega),
        Finset.sum_const, (card_filter_isLeft n2 n3).2, smul_eq_mul, mul_comm]
    rw [Finset.sum_add_distrib, hs] at hadd; omega
  · simp only [Fintype.card_sum, Fintype.card_fin]; omega

end Papers.arxiv_2501_02246
