module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Theodore Pan, Mahdi
   Qaempanah, Mohammad Amin Raeisi, "New Parallel and Streaming Algorithms for Directed Densest
   Subgraph", arXiv:2509.21729, https://arxiv.org/abs/2509.21729. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_21729.StreamingBase
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 5 Formalization Notes: Compiling Counterexamples for Literal Lemma 5.1 & Algorithm 3

This companion module records the two compiling counterexamples demonstrating why the sharp
repairs formalized in `StreamingBase.lean` and `Streaming.lean` are necessary for the compiled
LaTeX statements of Section 5 (`arXiv:2509.21729`, `main.tex:790-882`).

## Main results

* `Papers.arxiv_2509_21729.lemma_stream_nonempty_small_k_counterexample`: the literal unguarded
  statement of Lemma 5.1 (`main.tex:854-857`) fails when `k_S < 1` or `k_T < 1` (witnessed on
  `Fin 2` with one edge `(0, 0)`, `ε = 1`, `D = 1/32`, `z = 1`, `i = 2`).
* `Papers.arxiv_2509_21729.algStream_literal_zero_density_counterexample`: the literal
  post-processing loop of Algorithm 3 (`main.tex:818-825`), which returns `(S_i, T_i)` rather
  than `(S_{i-1}, T_{i-1})`, returns nonempty sets of density `0` on every edge stream of a
  16-vertex graph with `ε = 1`, `D = 8`, `z = 2`.
-/

public section

namespace Papers.arxiv_2509_21729

open Finset

private theorem algStreamStep_lS_mono {V : Type*} [DecidableEq V] (kS kT : ℝ)
    (st : StreamLevelState V) (e : V × V) (x : V) :
    st.lS x ≤ (algStreamStep kS kT st e).lS x := by
  rw [algStreamStep_lS]
  dsimp only
  by_cases hx : x = e.1
  · subst hx; simp only [Function.update_self]; split_ifs <;> omega
  · simp [Function.update_of_ne hx]

private theorem algStreamStep_lT_mono {V : Type*} [DecidableEq V] (kS kT : ℝ)
    (st : StreamLevelState V) (e : V × V) (y : V) :
    st.lT y ≤ (algStreamStep kS kT st e).lT y := by
  rw [algStreamStep_lT]
  dsimp only
  by_cases hy : y = e.2
  · subst hy; simp only [Function.update_self]; split_ifs <;> omega
  · simp [Function.update_of_ne hy]

private theorem foldl_lS_mono {V : Type*} [DecidableEq V] (kS kT : ℝ) :
    ∀ (l : List (V × V)) (st : StreamLevelState V) (x : V),
      st.lS x ≤ (l.foldl (algStreamStep kS kT) st).lS x
  | [], _, _ => le_rfl
  | e :: l, st, x => (algStreamStep_lS_mono kS kT st e x).trans (foldl_lS_mono kS kT l _ x)

private theorem foldl_lT_mono {V : Type*} [DecidableEq V] (kS kT : ℝ) :
    ∀ (l : List (V × V)) (st : StreamLevelState V) (y : V),
      st.lT y ≤ (l.foldl (algStreamStep kS kT) st).lT y
  | [], _, _ => le_rfl
  | e :: l, st, y => (algStreamStep_lT_mono kS kT st e y).trans (foldl_lT_mono kS kT l _ y)

private theorem foldl_dS_ge_of_lS_zero {V : Type*} [DecidableEq V] (kS kT : ℝ) (u : V) :
    ∀ (l : List (V × V)) (st : StreamLevelState V),
      st.lS u = 0 →
      (l.foldl (algStreamStep kS kT) st).lS u = 0 →
      st.dS u + (l.filter fun e ↦ decide (e.1 = u)).length ≤
        (l.foldl (algStreamStep kS kT) st).dS u
  | [], _, _, _ => by simp
  | e :: l, st, h0, hend => by
      simp only [List.foldl_cons] at hend ⊢
      set st₁ := algStreamStep kS kT st e
      have h1 : st₁.lS u = 0 := by
        have := foldl_lS_mono kS kT l st₁ u; omega
      have hih := foldl_dS_ge_of_lS_zero kS kT u l st₁ h1 hend
      rw [List.filter_cons]
      by_cases he1 : e.1 = u
      · simp only [he1, decide_true, ↓reduceIte, List.length_cons]
        have hd1 : st₁.dS u = st.dS u + 1 := by
          dsimp only [st₁]
          rw [algStreamStep_dS]
          dsimp only
          rw [he1, Function.update_self]
          have hnot : ¬(kS ≤ ((if st.lS u ≤ st.lT e.2 then st.dS u + 1
              else st.dS u : ℕ) : ℝ)) := by
            intro hadv
            have hstep : st₁.lS u = st.lS u + 1 := by
              dsimp only [st₁]
              rw [algStreamStep_lS]
              dsimp only
              rw [he1, Function.update_self, ite_eq_left hadv]
            omega
          rw [ite_eq_right hnot, h0, ite_eq_left (Nat.zero_le _)]
        omega
      · simp only [he1, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hd1 : st₁.dS u = st.dS u := by
          dsimp only [st₁]
          rw [algStreamStep_dS]
          dsimp only
          exact Function.update_of_ne (Ne.symm he1) _ _
        omega

private theorem foldl_dT_ge_of_lT_zero {V : Type*} [DecidableEq V] (kS kT : ℝ) (v : V) :
    ∀ (l : List (V × V)) (st : StreamLevelState V),
      st.lT v = 0 →
      (l.foldl (algStreamStep kS kT) st).lT v = 0 →
      st.dT v + (l.filter fun e ↦ decide (e.2 = v)).length ≤
        (l.foldl (algStreamStep kS kT) st).dT v
  | [], _, _, _ => by simp
  | e :: l, st, h0, hend => by
      simp only [List.foldl_cons] at hend ⊢
      set st₁ := algStreamStep kS kT st e
      have h1 : st₁.lT v = 0 := by
        have := foldl_lT_mono kS kT l st₁ v; omega
      have hih := foldl_dT_ge_of_lT_zero kS kT v l st₁ h1 hend
      rw [List.filter_cons]
      by_cases he2 : e.2 = v
      · simp only [he2, decide_true, ↓reduceIte, List.length_cons]
        have hd1 : st₁.dT v = st.dT v + 1 := by
          dsimp only [st₁]
          rw [algStreamStep_dT]
          dsimp only
          rw [he2, Function.update_self]
          have hnot : ¬(kT ≤ ((if st.lT v ≤ st.lS e.1 then st.dT v + 1
              else st.dT v : ℕ) : ℝ)) := by
            intro hadv
            have hstep : st₁.lT v = st.lT v + 1 := by
              dsimp only [st₁]
              rw [algStreamStep_lT]
              dsimp only
              rw [he2, Function.update_self, ite_eq_left hadv]
            omega
          rw [ite_eq_right hnot, h0, ite_eq_left (Nat.zero_le _)]
        omega
      · simp only [he2, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hd1 : st₁.dT v = st.dT v := by
          dsimp only [st₁]
          rw [algStreamStep_dT]
          dsimp only
          exact Function.update_of_ne (Ne.symm he2) _ _
        omega

/-- **Formalization-note counterexample 3**: without the integrality guard `1 ≤ k_S, 1 ≤ k_T`,
the literal unguarded statement of Lemma 5.1 (`main.tex:854-857`) fails on `V = Fin 2` (`n = 4`)
with the single edge `(0, 0)`, `ε = 1`, `D = 1/32`, `z = 1`: at level `i = 2 ≤ 2 log_2 4 = 4`,
both `S_2` and `T_2` are empty. -/
theorem lemma_stream_nonempty_small_k_counterexample :
    ∃ (G : Digraph (Fin 2)) (Sstar Tstar : Finset (Fin 2)) (s : List (Fin 2 × Fin 2))
      (ε D z : ℝ) (i : ℕ),
      IsDensestSubgraph G Sstar Tstar ∧ IsEdgeStream G s ∧
      0 < ε ∧ 0 < D ∧ 0 < z ∧
      D ≤ density G Sstar Tstar /
        (8 * (1 + ε) * Real.logb (1 + ε) ((2 * Fintype.card (Fin 2) : ℕ) : ℝ)) ∧
      ratio Sstar Tstar / (1 + ε) ≤ z ∧ z ≤ ratio Sstar Tstar ∧
      (i : ℝ) ≤ 2 * Real.logb (1 + ε) ((2 * Fintype.card (Fin 2) : ℕ) : ℝ) ∧
      streamLevelLeft (algStreamExec (D / (2 * z)) (D * z / 2) s) i = ∅ ∧
      streamLevelRight (algStreamExec (D / (2 * z)) (D * z / 2) s) i = ∅ := by
  let G : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 0⟩
  let Sstar : Finset (Fin 2) := {0}
  let Tstar : Finset (Fin 2) := {0}
  let s : List (Fin 2 × Fin 2) := [(0, 0)]
  have hden1 : density G Sstar Tstar = 1 := density_singleton_of_adj (G := G) ⟨rfl, rfl⟩
  have hrat1 : ratio Sstar Tstar = 1 := by
    rw [ratio_eq]; simp [Sstar, Tstar]
  have hlog : Real.logb (1 + (1 : ℝ)) ((2 * Fintype.card (Fin 2) : ℕ) : ℝ) = 2 := by
    have h4 : ((2 * Fintype.card (Fin 2) : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by
      simp only [Fintype.card_fin]; norm_num
    rw [show (1 + (1 : ℝ)) = 2 by norm_num, h4, ← Real.rpow_natCast,
      Real.logb_rpow (by norm_num) (by norm_num)]
    norm_num
  refine ⟨G, Sstar, Tstar, s, 1, 1 / 32, 1, 2, ?_, ?_, by norm_num, by norm_num, by norm_num,
    by rw [hden1, hlog]; norm_num, by rw [hrat1]; norm_num, by rw [hrat1],
    by rw [hlog]; norm_num, ?_, ?_⟩
  · refine ⟨singleton_nonempty 0, singleton_nonempty 0, fun A B ↦ ?_⟩
    rw [hden1]
    by_cases hA : A.Nonempty
    · by_cases hB : B.Nonempty
      · have hE : (edgesBetween G A B).card ≤ 1 := by
          have hsub : edgesBetween G A B ⊆ {(0, 0)} := by
            intro e he
            obtain ⟨_, _, h1, h2⟩ := mem_edgesBetween.mp he
            simp [Prod.ext_iff, h1, h2]
          exact (card_le_card hsub).trans (by simp)
        rw [density_eq]
        have hsq : (1 : ℝ) ≤ Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) := by
          have h1 : (1 : ℝ) ≤ A.card := Nat.one_le_cast.mpr hA.card_pos
          have h2 : (1 : ℝ) ≤ B.card := Nat.one_le_cast.mpr hB.card_pos
          exact Real.one_le_sqrt.mpr (by nlinarith)
        rw [div_le_one (by linarith)]
        exact (Nat.cast_le.mpr hE).trans (by simpa using hsq)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hB, density_empty_right]; norm_num
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA, density_empty_left]; norm_num
  · refine ⟨by simp [s], fun e ↦ ?_⟩
    simp [s, G, Prod.ext_iff]
  · ext u
    simp only [mem_streamLevelLeft, notMem_empty, iff_false, not_le]
    have hstep : (algStreamExec ((1 / 32 : ℝ) / (2 * 1)) ((1 / 32 : ℝ) * 1 / 2) s).lS u ≤ 1 := by
      rw [algStreamExec_eq_foldl]
      simp only [s, List.foldl_cons, List.foldl_nil]
      rw [algStreamStep_lS]
      dsimp only
      simp only [StreamLevelState.init_lS]
      by_cases hu : u = 0
      · subst hu; simp only [Function.update_self]; split_ifs <;> omega
      · simp [Function.update_of_ne hu]
    omega
  · ext v
    simp only [mem_streamLevelRight, notMem_empty, iff_false, not_le]
    have hstep : (algStreamExec ((1 / 32 : ℝ) / (2 * 1)) ((1 / 32 : ℝ) * 1 / 2) s).lT v ≤ 1 := by
      rw [algStreamExec_eq_foldl]
      simp only [s, List.foldl_cons, List.foldl_nil]
      rw [algStreamStep_lT]
      dsimp only
      simp only [StreamLevelState.init_lT]
      by_cases hv : v = 0
      · subst hv; simp only [Function.update_self]; split_ifs <;> omega
      · simp [Function.update_of_ne hv]
    omega

/-- **Formalization-note counterexample 4**: the literal post-processing loop of Algorithm 3
(`main.tex:818-825`) returns `(S_i, T_i)` instead of `(S_{i-1}, T_{i-1})`. On the 16-vertex
directed graph with 2-regular cycle edges on `{0..7}` and an 8-star from `{8..15}` into `{15}`,
with `ε = 1, D = 8, z = 2` (`k_S = 2, k_T = 8`), for **every** edge stream `s` of `G`, the literal
post-processing returns nonempty sets `(S_1, T_1)` with `density G S_1 T_1 = 0`. -/
theorem algStream_literal_zero_density_counterexample :
    ∃ (G : Digraph (Fin 16)),
      (∃ u v, G.Adj u v) ∧
      ∀ s : List (Fin 16 × Fin 16), IsEdgeStream G s →
        ∃ S T : Finset (Fin 16),
          algStreamLiteralPost
            (algStreamExec ((8 : ℝ) / (2 * 2)) ((8 : ℝ) * 2 / 2) s)
            (streamMaxLevel (2 * Fintype.card (Fin 16)) 1) 1 2 = some (S, T) ∧
          S.Nonempty ∧ T.Nonempty ∧ density G S T = 0 := by
  let G : Digraph (Fin 16) :=
    ⟨fun u v ↦ (u.val < 8 ∧ (v.val = u.val ∨ v.val = (u.val + 1) % 8)) ∨
      (8 ≤ u.val ∧ v.val = 15)⟩
  refine ⟨G, ⟨0, 0, Or.inl ⟨by omega, Or.inl rfl⟩⟩, fun s hs ↦ ?_⟩
  set kS : ℝ := (8 : ℝ) / (2 * 2)
  set kT : ℝ := (8 : ℝ) * 2 / 2
  have hkS : kS = 2 := by dsimp only [kS]; norm_num
  have hkT : kT = 8 := by dsimp only [kT]; norm_num
  have hkS_pos : 0 < kS := by rw [hkS]; norm_num
  have hkT_pos : 0 < kT := by rw [hkT]; norm_num
  set st := algStreamExec kS kT s
  have hcS : Nat.ceil kS = 2 := by rw [hkS]; norm_num
  have hcT : Nat.ceil kT = 8 := by rw [hkT]; norm_num
  have hdegL_ge8 : ∀ u : Fin 16, 8 ≤ u.val →
      ((edgesBetween G Finset.univ Finset.univ).filter fun e ↦ e.1 = u).card ≤ 1 := by
    intro u hu
    have hsub : ((edgesBetween G Finset.univ Finset.univ).filter fun e ↦ e.1 = u) ⊆ {(u, 15)} := by
      intro e he
      obtain ⟨heE, he1⟩ := mem_filter.mp he
      have hadj := (mem_edgesBetween.mp heE).2.2
      rw [he1] at hadj
      rcases hadj with ⟨hlt, _⟩ | ⟨_, hv15⟩
      · omega
      · rw [mem_singleton]; exact Prod.ext he1 (Fin.ext hv15)
    exact (card_le_card hsub).trans (by simp)
  have hdegR_lt15 : ∀ v : Fin 16, v.val < 15 →
      ((edgesBetween G Finset.univ Finset.univ).filter fun e ↦ e.2 = v).card ≤ 2 := by
    intro v hv
    by_cases hv8 : v.val < 8
    · let prev : Fin 16 := ⟨(v.val + 7) % 8, by omega⟩
      have hsub : ((edgesBetween G Finset.univ Finset.univ).filter fun e ↦ e.2 = v) ⊆
          {(v, v), (prev, v)} := by
        intro e he
        obtain ⟨heE, he2⟩ := mem_filter.mp he
        have hadj := (mem_edgesBetween.mp heE).2.2
        rw [he2] at hadj
        rcases hadj with ⟨hu8, hvu | hvu⟩ | ⟨_, hv15⟩
        · rw [mem_insert, mem_singleton]
          exact Or.inl (Prod.ext (Fin.ext hvu.symm) he2)
        · rw [mem_insert, mem_singleton]
          refine Or.inr (Prod.ext (Fin.ext ?_) he2)
          dsimp only [prev]; omega
        · omega
      exact (card_le_card hsub).trans card_le_two
    · have hsub : ((edgesBetween G Finset.univ Finset.univ).filter fun e ↦ e.2 = v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e heE he2
        have hadj := (mem_edgesBetween.mp heE).2.2
        rw [he2] at hadj
        rcases hadj with ⟨_, h1 | h2⟩ | ⟨_, h15⟩ <;> omega
      rw [hsub, card_empty]; omega
  have hlS_zero_of_ge8 : ∀ u : Fin 16, 8 ≤ u.val → st.lS u = 0 := by
    intro u hu
    have h1 : st.lS u * Nat.ceil kS + st.dS u ≤
        ((edgesBetween G Finset.univ Finset.univ).filter fun e ↦ e.1 = u).card :=
      algStreamExec_left_total_le hs hkS_pos hkT_pos u
    have h2 := hdegL_ge8 u hu
    rw [hcS] at h1
    omega
  have hlT_zero_of_lt15 : ∀ v : Fin 16, v.val < 15 → st.lT v = 0 := by
    intro v hv
    have h1 : st.lT v * Nat.ceil kT + st.dT v ≤
        ((edgesBetween G Finset.univ Finset.univ).filter fun e ↦ e.2 = v).card :=
      algStreamExec_right_total_le hs hkS_pos hkT_pos v
    have h2 := hdegR_lt15 v hv
    rw [hcT] at h1
    omega
  have hlS_ge1_of_lt8 : ∀ u : Fin 16, u.val < 8 → 1 ≤ st.lS u := by
    intro u hu
    by_contra h0
    have hlS0 : st.lS u = 0 := by omega
    let v2 : Fin 16 := ⟨(u.val + 1) % 8, by omega⟩
    have hv12 : u ≠ v2 := by
      intro h; have := congrArg Fin.val h; dsimp only [v2] at this; omega
    have hlen2 : 2 ≤ (s.filter fun e ↦ decide (e.1 = u)).length := by
      have hnd : (s.filter fun e ↦ decide (e.1 = u)).Nodup := hs.nodup.filter _
      rw [← List.toFinset_card_of_nodup hnd]
      have hsub : ({(u, u), (u, v2)} : Finset (Fin 16 × Fin 16)) ⊆
          (s.filter fun e ↦ decide (e.1 = u)).toFinset := by
        intro x hx
        rw [List.mem_toFinset, List.mem_filter, decide_eq_true_iff]
        rw [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ⟨(hs.mem_iff _).mpr (Or.inl ⟨hu, Or.inl rfl⟩), rfl⟩
        · exact ⟨(hs.mem_iff _).mpr (Or.inl ⟨hu, Or.inr rfl⟩), rfl⟩
      have h2 := card_le_card hsub
      rw [card_pair (fun h ↦ hv12 (congrArg Prod.snd h))] at h2
      exact h2
    have hd_ge := foldl_dS_ge_of_lS_zero kS kT u s StreamLevelState.init
      (StreamLevelState.init_lS u) (by rw [← algStreamExec_eq_foldl]; exact hlS0)
    rw [StreamLevelState.init_dS, zero_add, ← algStreamExec_eq_foldl] at hd_ge
    have hd_lt : (st.dS u : ℝ) < kS := algStreamExec_dS_lt hs hkS_pos hkT_pos u
    have hcast : (2 : ℝ) ≤ (st.dS u : ℝ) := Nat.cast_le.mpr (hlen2.trans hd_ge)
    linarith
  have hlT_ge1_15 : 1 ≤ st.lT 15 := by
    by_contra h0
    have hlT0 : st.lT 15 = 0 := by omega
    have hlen8 : 8 ≤ (s.filter fun e ↦ decide (e.2 = 15)).length := by
      have hnd : (s.filter fun e ↦ decide (e.2 = 15)).Nodup := hs.nodup.filter _
      rw [← List.toFinset_card_of_nodup hnd]
      let B : Finset (Fin 16) := Finset.univ.filter fun u ↦ 8 ≤ u.val
      have hB8 : B.card = 8 := by decide
      rw [← hB8]
      refine Finset.card_le_card_of_injOn (fun u ↦ (u, 15)) (fun u hu ↦ ?_) ?_
      · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, decide_eq_true_iff]
        exact ⟨(hs.mem_iff (u, 15)).mpr
          (Or.inr ⟨(mem_filter.mp (Finset.mem_coe.mp hu)).2, rfl⟩), trivial⟩
      · intro a _ b _ h; exact congrArg Prod.fst h
    have hd_ge := foldl_dT_ge_of_lT_zero kS kT 15 s StreamLevelState.init
      (StreamLevelState.init_lT 15) (by rw [← algStreamExec_eq_foldl]; exact hlT0)
    rw [StreamLevelState.init_dT, zero_add, ← algStreamExec_eq_foldl] at hd_ge
    have hd_lt : (st.dT 15 : ℝ) < kT := algStreamExec_dT_lt hs hkS_pos hkT_pos 15
    have hcast : (8 : ℝ) ≤ (st.dT 15 : ℝ) := Nat.cast_le.mpr (hlen8.trans hd_ge)
    linarith
  have hS1_eq : streamLevelLeft st 1 = Finset.univ.filter fun u : Fin 16 ↦ u.val < 8 := by
    ext u
    simp only [mem_streamLevelLeft, mem_filter, mem_univ, true_and]
    constructor
    · intro h1; by_contra h8; have := hlS_zero_of_ge8 u (by omega); omega
    · exact hlS_ge1_of_lt8 u
  have hT1_eq : streamLevelRight st 1 = {15} := by
    ext v
    simp only [mem_streamLevelRight, mem_singleton]
    constructor
    · intro h1
      by_contra hne
      have hv15 : v.val < 15 := by
        have : v.val ≠ 15 := fun h ↦ hne (Fin.ext h)
        omega
      have := hlT_zero_of_lt15 v hv15; omega
    · rintro rfl; exact hlT_ge1_15
  have hcardS1 : (streamLevelLeft st 1).card = 8 := by rw [hS1_eq]; decide
  have hcardT1 : (streamLevelRight st 1).card = 1 := by rw [hT1_eq, card_singleton]
  have hcardS0 : (streamLevelLeft st 0).card = 16 := by
    rw [streamLevelLeft_zero, card_univ, Fintype.card_fin]
  have hM_pos : 1 ≤ streamMaxLevel (2 * Fintype.card (Fin 16)) 1 :=
    (card_sq_le_pow_streamMaxLevel (m := Fintype.card (Fin 16)) (by decide)
      (by norm_num) (by norm_num)).1
  obtain ⟨M', hM'⟩ : ∃ M', streamMaxLevel (2 * Fintype.card (Fin 16)) 1 = M' + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by omega)
  refine ⟨streamLevelLeft st 1, streamLevelRight st 1, ?_, ?_, ?_, ?_⟩
  · rw [hM']
    apply algStreamLiteralPost_eq_some_of_first_left
    rw [hcardS1, hcardT1, hcardS0]
    norm_num
  · rw [← Finset.card_pos, hcardS1]; omega
  · rw [hT1_eq]; exact singleton_nonempty 15
  · rw [density_eq]
    have hE0 : edgesBetween G (streamLevelLeft st 1) (streamLevelRight st 1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨hu, hv, hadj⟩ := mem_edgesBetween.mp he
      rw [hS1_eq, mem_filter] at hu
      rw [hT1_eq, mem_singleton] at hv
      rw [hv] at hadj
      rcases hadj with ⟨_, h1 | h2⟩ | ⟨h8, _⟩
      · have : (15 : Fin 16).val = 15 := rfl; omega
      · have : (15 : Fin 16).val = 15 := rfl; omega
      · omega
    rw [hE0, card_empty, Nat.cast_zero, zero_div]

end Papers.arxiv_2509_21729
