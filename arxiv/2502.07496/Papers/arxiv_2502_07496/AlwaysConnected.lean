module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, "Exploring
   Word-Representable Temporal Graphs", arXiv:2502.07496, https://arxiv.org/abs/2502.07496.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07496.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Section 3: Always Connected Word-Representable Temporal Graphs

This module formalizes the positive results and initial counterexample of Section 3 of Duncan
Adamson,
*Exploring Word-Representable Temporal Graphs* (`arXiv:2502.07496`):

- **Lemma 1**: Proved in full (`gap_between_letters_window`,
  `gap_between_letters_slice`, `gap_between_letters_tail`): in any always-connected
  word-representable temporal graph $TG(w)$, every vertex $x$ appears in every window of
  $d(v_x) + 1$ consecutive timestep factors.
- **Corollary 1**: Proved in full (`gap_between_edges`):
  every edge $(v_x, v_y)$ of $G(w)$ is active in every window of
  $\min(d(v_x), d(v_y)) + 1$ consecutive timesteps.
- **Decidable alternation checkers** (`altBool`, `altBoolFactors`): verified linear-time and
  factor-chunked Boolean checkers for `SimpleGraph.AlternatesIn`.
- **Refutation of Lemma 2**: Disproved under all standing and local
  hypotheses (`not_min_gaps`): an explicit 6-vertex always-connected word-representable temporal
  graph with $\delta = 1$ in which an edge is absent across two consecutive timesteps.

The periodic family refuting Theorem 1 (and also giving an arbitrarily-long periodic refutation of
Lemma 2) is formalized in `Papers.arxiv_2502_07496.AlwaysConnectedCounterexample`.
-/

public section

namespace Papers.arxiv_2502_07496

/-! ### 1. Lemma 1 and Corollary 1 -/

section PositiveAlwaysConnected

variable {V : Type*}

private lemma flatten_take_length_mono (fs : List (List V)) {a b : ℕ} (hab : a ≤ b) :
    (fs.take a).flatten.length ≤ (fs.take b).flatten.length := by
  have hsplit : fs.take b = fs.take a ++ (fs.drop a).take (b - a) := by
    have h1 : (fs.take b).take a = fs.take a := by
      rw [List.take_take, Nat.min_eq_left hab]
    have h2 : (fs.take b).drop a = (fs.drop a).take (b - a) := List.drop_take
    rw [← h1, ← h2, List.take_append_drop]
  rw [hsplit, List.flatten_append, List.length_append]
  exact Nat.le_add_right _ _

/-- **Lemma 1** (`\label{lem:gap_between_letters}`, sharp window form):
In any always-connected word-representable temporal graph $TG(w)$ on a finite vertex set `V`,
every vertex `x` appears in at least one of any `d(x) + 1` consecutive timestep factors, where
`d(x) = (wordGraph w).degree x`. -/
theorem gap_between_letters_window [Fintype V] [DecidableEq V] (w : List V)
    [DecidableRel (wordGraph w).Adj]
    (hconn : (wordTemporalGraph w).IsAlwaysConnected) (x : V)
    {t : ℕ} (ht : t + (wordGraph w).degree x + 1 ≤ (wordTemporalGraph w).lifetime) :
    ∃ j : Fin ((wordGraph w).degree x + 1),
      x ∈ (timestepFactors w)[t + j.val]'(by
        rw [lifetime_wordTemporalGraph] at ht; omega) := by
  classical
  set d := (wordGraph w).degree x
  have hT : t + d + 1 ≤ (timestepFactors w).length := by
    simpa [lifetime_wordTemporalGraph] using ht
  by_cases hsub : Subsingleton V
  · refine ⟨⟨0, Nat.succ_pos d⟩, ?_⟩
    have hne : (timestepFactors w)[t + 0]'(by omega) ≠ [] :=
      mem_timestepFactors_ne_nil (List.getElem_mem _)
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hne
    have hzx : z = x := Subsingleton.elim z x
    exact hzx ▸ hz
  · rw [not_subsingleton_iff_nontrivial] at hsub
    by_contra hno
    push Not at hno
    have hex_nb : ∀ j : Fin (d + 1),
        ∃ y ∈ (wordGraph w).neighborFinset x,
          y ∈ (timestepFactors w)[t + j.val]'(by omega) := by
      intro j
      have htj : t + j.val < (wordTemporalGraph w).lifetime := by
        rw [lifetime_wordTemporalGraph]; omega
      have hcj := hconn.connected ⟨t + j.val, htj⟩
      obtain ⟨y, hyx⟩ := exists_ne x
      obtain ⟨p⟩ := hcj x y
      cases p with
      | nil => exact absurd rfl hyx
      | @cons _ z _ hadj _ =>
        rw [wordTemporalGraph_snapshot_adj_iff] at hadj
        refine ⟨z, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.1, ?_⟩
        rcases hadj.2 with hx_mem | hz_mem
        · exact absurd hx_mem (hno j)
        · exact hz_mem
    let f : Fin (d + 1) → (wordGraph w).neighborFinset x :=
      fun j ↦ ⟨Classical.choose (hex_nb j), (Classical.choose_spec (hex_nb j)).1⟩
    have hf_mem : ∀ j : Fin (d + 1),
        (f j).val ∈ (timestepFactors w)[t + j.val]'(by omega) :=
      fun j ↦ (Classical.choose_spec (hex_nb j)).2
    have hne_of_lt : ∀ j₁ j₂ : Fin (d + 1), j₁.val < j₂.val → f j₁ ≠ f j₂ := by
      intro j₁ j₂ hlt heq
      set y := (f j₁).val
      have hy_adj : (wordGraph w).Adj x y :=
        (SimpleGraph.mem_neighborFinset _ _ _).mp (f j₁).property
      have hy₁ : y ∈ (timestepFactors w)[t + j₁.val]'(by omega) := hf_mem j₁
      have hy₂ : y ∈ (timestepFactors w)[t + j₂.val]'(by omega) := by
        have hval : (f j₂).val = y := congrArg Subtype.val heq.symm
        simpa [hval] using hf_mem j₂
      obtain ⟨p₁, hp₁, hp₁_lo, hp₁_hi, hwp₁⟩ :=
        exists_index_of_mem_timestepFactor w (by omega) hy₁
      obtain ⟨p₂, hp₂, hp₂_lo, hp₂_hi, hwp₂⟩ :=
        exists_index_of_mem_timestepFactor w (by omega) hy₂
      have hmid_le : ((timestepFactors w).take (t + j₁.val + 1)).flatten.length ≤
          ((timestepFactors w).take (t + j₂.val)).flatten.length :=
        flatten_take_length_mono (timestepFactors w) (by omega)
      have hp₁₂ : p₁ < p₂ := by omega
      have halt : SimpleGraph.AlternatesIn w x y := (wordGraph_adj_iff w x y).mp hy_adj
      obtain ⟨q, hq, hpq, hqp, hwq⟩ :=
        ((SimpleGraph.alternatesIn_def w x y).mp halt).2.2.2.2 p₁ p₂ hp₁ hp₂ hp₁₂ hwp₁ hwp₂
      obtain ⟨s, hs, hs_lo, hs_hi, hws⟩ := exists_timestepFactor_of_index w hq
      have hs_ge : t + j₁.val ≤ s := by
        by_contra hlt_s
        have hle := flatten_take_length_mono (timestepFactors w) (a := s + 1) (b := t + j₁.val)
          (by omega)
        omega
      have hs_le : s ≤ t + j₂.val := by
        by_contra hgt_s
        have hle := flatten_take_length_mono (timestepFactors w) (a := t + j₂.val + 1) (b := s)
          (by omega)
        omega
      have hs_eq : t + (s - t) = s := by omega
      have hst_lt : s - t < d + 1 := by omega
      have hx_in : x ∈ (timestepFactors w)[t + (s - t)]'(by omega) := by
        simpa [hs_eq, hwq] using hws
      exact hno ⟨s - t, hst_lt⟩ hx_in
    have hinj : Function.Injective f := by
      intro j₁ j₂ heq
      rcases lt_trichotomy j₁.val j₂.val with hlt | hval | hgt
      · exact absurd heq (hne_of_lt j₁ j₂ hlt)
      · exact Fin.ext hval
      · exact absurd heq.symm (hne_of_lt j₂ j₁ hgt)
    have hcard := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin, Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree] at hcard
    omega

/-- **Lemma 1** (`\label{lem:gap_between_letters}`, contiguous-subword form):
For every $t$ with $t + d(v_x) + 1 \le T$, the symbol `x` appears in the concatenation of the
$d(v_x) + 1$ consecutive timestep factors $w[S_t, S_{t + d(v_x) + 1} - 1]$. -/
theorem gap_between_letters_slice [Fintype V] [DecidableEq V] (w : List V)
    [DecidableRel (wordGraph w).Adj]
    (hconn : (wordTemporalGraph w).IsAlwaysConnected) (x : V)
    {t : ℕ} (ht : t + (wordGraph w).degree x + 1 ≤ (wordTemporalGraph w).lifetime) :
    x ∈ (((timestepFactors w).drop t).take ((wordGraph w).degree x + 1)).flatten := by
  obtain ⟨j, hj⟩ := gap_between_letters_window w hconn x ht
  rw [List.mem_flatten]
  have hT : t + (wordGraph w).degree x + 1 ≤ (timestepFactors w).length := by
    simpa [lifetime_wordTemporalGraph] using ht
  refine ⟨(timestepFactors w)[t + j.val]'(by omega), ?_, hj⟩
  have hj_lt : j.val < (((timestepFactors w).drop t).take ((wordGraph w).degree x + 1)).length := by
    rw [List.length_take, List.length_drop]; omega
  have hget : (((timestepFactors w).drop t).take ((wordGraph w).degree x + 1))[j.val]'hj_lt =
      (timestepFactors w)[t + j.val]'(by omega) := by
    simp [List.getElem_take, List.getElem_drop]
  rw [← hget]
  exact List.getElem_mem hj_lt

/-- **Lemma 1** (`\label{lem:gap_between_letters}`, tail clause):
When $d(v_x) + 2 \le T$, the symbol `x` appears in the suffix of `w` starting at
$S_{T - d(v_x) - 1}$ (0-indexed factor `T - d(v_x) - 2`). -/
theorem gap_between_letters_tail [Fintype V] [DecidableEq V] (w : List V)
    [DecidableRel (wordGraph w).Adj]
    (hconn : (wordTemporalGraph w).IsAlwaysConnected) (x : V)
    (hT : (wordGraph w).degree x + 2 ≤ (wordTemporalGraph w).lifetime) :
    x ∈ ((timestepFactors w).drop
      ((wordTemporalGraph w).lifetime - (wordGraph w).degree x - 2)).flatten := by
  set T := (wordTemporalGraph w).lifetime
  set d := (wordGraph w).degree x
  have ht : (T - d - 2) + d + 1 ≤ T := by omega
  obtain ⟨j, hj⟩ := gap_between_letters_window w hconn x ht
  rw [List.mem_flatten]
  have hTlen : (timestepFactors w).length = T := (lifetime_wordTemporalGraph w).symm
  refine ⟨(timestepFactors w)[(T - d - 2) + j.val]'(by omega), ?_, hj⟩
  have hj_lt : j.val < ((timestepFactors w).drop (T - d - 2)).length := by
    rw [List.length_drop, hTlen]; omega
  have hget : ((timestepFactors w).drop (T - d - 2))[j.val]'hj_lt =
      (timestepFactors w)[(T - d - 2) + j.val]'(by omega) := by
    simp [List.getElem_drop]
  rw [← hget]
  exact List.getElem_mem hj_lt

/-- **Corollary 1**:
In any always-connected word-representable temporal graph $TG(w)$, every edge $(v_x, v_y)$ of
$G(w)$ is active in at least one of any $\min(d(v_x), d(v_y)) + 1$ consecutive timesteps. -/
theorem gap_between_edges [Fintype V] [DecidableEq V] (w : List V)
    [DecidableRel (wordGraph w).Adj]
    (hconn : (wordTemporalGraph w).IsAlwaysConnected) {x y : V}
    (hadj : (wordGraph w).Adj x y) {t : ℕ}
    (ht : t + min ((wordGraph w).degree x) ((wordGraph w).degree y) + 1 ≤
      (wordTemporalGraph w).lifetime) :
    ∃ j : Fin (min ((wordGraph w).degree x) ((wordGraph w).degree y) + 1),
      ((wordTemporalGraph w).snapshot ⟨t + j.val, by omega⟩).Adj x y := by
  rcases le_total ((wordGraph w).degree x) ((wordGraph w).degree y) with hxy | hyx
  · have hmin : min ((wordGraph w).degree x) ((wordGraph w).degree y) = (wordGraph w).degree x :=
      Nat.min_eq_left hxy
    have ht' : t + (wordGraph w).degree x + 1 ≤ (wordTemporalGraph w).lifetime := by omega
    obtain ⟨j, hj⟩ := gap_between_letters_window w hconn x ht'
    refine ⟨⟨j.val, by omega⟩, (wordTemporalGraph_snapshot_adj_iff w _ x y).mpr ⟨hadj, Or.inl hj⟩⟩
  · have hmin : min ((wordGraph w).degree x) ((wordGraph w).degree y) = (wordGraph w).degree y :=
      Nat.min_eq_right hyx
    have ht' : t + (wordGraph w).degree y + 1 ≤ (wordTemporalGraph w).lifetime := by omega
    obtain ⟨j, hj⟩ := gap_between_letters_window w hconn y ht'
    refine ⟨⟨j.val, by omega⟩, (wordTemporalGraph_snapshot_adj_iff w _ x y).mpr ⟨hadj, Or.inr hj⟩⟩

end PositiveAlwaysConnected

/-! ### 2. Linear-Time and Factor-Chunked Boolean Checkers for Letter Alternation -/

section AltBool

variable {V : Type*}

/-- Checks whether `x` and `y` alternate in `w` starting with `x` (when `x ≠ y`). -/
@[expose] def altPrefixBool [DecidableEq V] : List V → V → V → Bool
  | [], _, _ => true
  | z :: zs, x, y =>
    if z = x then altPrefixBool zs y x
    else if z = y then false
    else altPrefixBool zs x y

/-- Linear-time Boolean decision procedure for `SimpleGraph.AlternatesIn w x y`. -/
@[expose] def altBool [DecidableEq V] (w : List V) (x y : V) : Bool :=
  decide (x ≠ y) && decide (x ∈ w) && decide (y ∈ w) &&
    (altPrefixBool w x y || altPrefixBool w y x)

/-- Stateful alternation scanner over a single factor: `true` expects `x` next, `false` expects
`y` next, and `none` records a violation. -/
@[expose] def altStep [DecidableEq V] (x y : V) : List V → Bool → Option Bool
  | [], b => some b
  | z :: zs, true =>
    if z = x then altStep x y zs false
    else if z = y then none
    else altStep x y zs true
  | z :: zs, false =>
    if z = y then altStep x y zs true
    else if z = x then none
    else altStep x y zs false

/-- Composes `altStep` strictly across a list of short factors so kernel reduction stack depth
stays bounded by the sum of factor count and maximum factor length. -/
@[expose] def altFactors [DecidableEq V] (x y : V) : List (List V) → Option Bool → Option Bool
  | [], s => s
  | _, none => none
  | f :: fs, some b => altFactors x y fs (altStep x y f b)

/-- Factor-chunked Boolean checker equal to `altBool fs.flatten x y`. -/
@[expose] def altBoolFactors [DecidableEq V] (fs : List (List V)) (x y : V) : Bool :=
  decide (x ≠ y) && fs.any (fun f ↦ decide (x ∈ f)) && fs.any (fun f ↦ decide (y ∈ f)) &&
    ((altFactors x y fs (some true)).isSome || (altFactors x y fs (some false)).isSome)

private lemma altStep_append [DecidableEq V] (x y : V) (w₁ w₂ : List V) (b : Bool) :
    altStep x y (w₁ ++ w₂) b = (altStep x y w₁ b).bind (altStep x y w₂) := by
  induction w₁ generalizing b with
  | nil => rfl
  | cons z zs ih =>
    cases b with
    | true =>
      simp only [List.cons_append, altStep]
      split_ifs
      · exact ih false
      · rfl
      · exact ih true
    | false =>
      simp only [List.cons_append, altStep]
      split_ifs
      · exact ih true
      · rfl
      · exact ih false

private lemma altFactors_eq_bind [DecidableEq V] (x y : V) (fs : List (List V)) (s : Option Bool) :
    altFactors x y fs s = s.bind (altStep x y fs.flatten) := by
  induction fs generalizing s with
  | nil =>
    cases s <;> rfl
  | cons f fs ih =>
    cases s with
    | none => rfl
    | some b =>
      simp only [altFactors, List.flatten_cons, Option.bind_some]
      rw [ih, altStep_append]

private lemma altStep_isSome_eq_altPrefixBool [DecidableEq V] (x y : V) (w : List V) (b : Bool) :
    (altStep x y w b).isSome = if b then altPrefixBool w x y else altPrefixBool w y x := by
  induction w generalizing b with
  | nil => cases b <;> rfl
  | cons z zs ih =>
    cases b with
    | true =>
      simp only [altStep, altPrefixBool, ↓reduceIte]
      split_ifs
      · simpa using ih false
      · rfl
      · simpa using ih true
    | false =>
      simp only [altStep, altPrefixBool, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · simpa using ih true
      · rfl
      · simpa using ih false

/-- `altBoolFactors fs x y` agrees identically with `altBool fs.flatten x y`. -/
theorem altBoolFactors_eq_altBool [DecidableEq V] (fs : List (List V)) (x y : V) :
    altBoolFactors fs x y = altBool fs.flatten x y := by
  have hany : ∀ z : V, fs.any (fun f ↦ decide (z ∈ f)) = decide (z ∈ fs.flatten) := by
    intro z
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true, List.mem_flatten]
  simp only [altBoolFactors, altBool, hany, altFactors_eq_bind, Option.bind_some,
    altStep_isSome_eq_altPrefixBool, ↓reduceIte, Bool.false_eq_true]

private lemma altPrefixBool_eq_true_iff [DecidableEq V] {w : List V} {x y : V} (hxy : x ≠ y) :
    altPrefixBool w x y = true ↔
      (∀ (i j : ℕ) (hi : i < w.length) (hj : j < w.length),
        i < j → w[i] = x → w[j] = x →
        ∃ (k : ℕ) (hk : k < w.length), i < k ∧ k < j ∧ w[k] = y) ∧
      (∀ (i j : ℕ) (hi : i < w.length) (hj : j < w.length),
        i < j → w[i] = y → w[j] = y →
        ∃ (k : ℕ) (hk : k < w.length), i < k ∧ k < j ∧ w[k] = x) ∧
      (∀ (j : ℕ) (hj : j < w.length),
        w[j] = y → ∃ (i : ℕ) (hi : i < w.length), i < j ∧ w[i] = x) := by
  induction w generalizing x y with
  | nil => simp [altPrefixBool]
  | cons z zs ih =>
    simp only [altPrefixBool]
    by_cases hzx : z = x
    · subst hzx
      simp only [↓reduceIte, ih hxy.symm]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨?_, ?_, ?_⟩
        · intro i j hi hj hij hwi hwj
          cases i with
          | zero =>
            cases j with
            | zero => omega
            | succ j' =>
              simp only [List.getElem_cons_succ] at hwj
              obtain ⟨k', hk', hkj, hwk⟩ := h3 j' (Nat.lt_of_succ_lt_succ hj) hwj
              exact ⟨k' + 1, Nat.succ_lt_succ hk', Nat.succ_pos _, Nat.succ_lt_succ hkj, hwk⟩
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
              simp only [List.getElem_cons_succ] at hwi hwj
              obtain ⟨k', hk', hik, hkj, hwk⟩ := h2 i' j' (Nat.lt_of_succ_lt_succ hi)
                (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij) hwi hwj
              exact ⟨k' + 1, Nat.succ_lt_succ hk', Nat.succ_lt_succ hik,
                Nat.succ_lt_succ hkj, hwk⟩
        · intro i j hi hj hij hwi hwj
          cases i with
          | zero => simp only [List.getElem_cons_zero] at hwi; exact absurd hwi hxy
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
              simp only [List.getElem_cons_succ] at hwi hwj
              obtain ⟨k', hk', hik, hkj, hwk⟩ := h1 i' j' (Nat.lt_of_succ_lt_succ hi)
                (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij) hwi hwj
              exact ⟨k' + 1, Nat.succ_lt_succ hk', Nat.succ_lt_succ hik,
                Nat.succ_lt_succ hkj, hwk⟩
        · intro j hj hwj
          cases j with
          | zero => simp only [List.getElem_cons_zero] at hwj; exact absurd hwj hxy
          | succ j' => exact ⟨0, Nat.succ_pos _, Nat.succ_pos _, rfl⟩
      · rintro ⟨h1, h2, _⟩
        refine ⟨?_, ?_, ?_⟩
        · intro i j hi hj hij hwi hwj
          obtain ⟨k, hk, hik, hkj, hwk⟩ := h2 (i + 1) (j + 1) (Nat.succ_lt_succ hi)
            (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij) hwi hwj
          cases k with
          | zero => omega
          | succ k' => exact ⟨k', Nat.lt_of_succ_lt_succ hk, by omega, by omega, hwk⟩
        · intro i j hi hj hij hwi hwj
          obtain ⟨k, hk, hik, hkj, hwk⟩ := h1 (i + 1) (j + 1) (Nat.succ_lt_succ hi)
            (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij) hwi hwj
          cases k with
          | zero => omega
          | succ k' => exact ⟨k', Nat.lt_of_succ_lt_succ hk, by omega, by omega, hwk⟩
        · intro j hj hwj
          obtain ⟨k, hk, _, hkj, hwk⟩ :=
            h1 0 (j + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hj) (Nat.succ_pos _) rfl hwj
          cases k with
          | zero => omega
          | succ k' => exact ⟨k', Nat.lt_of_succ_lt_succ hk, by omega, hwk⟩
    · by_cases hzy : z = y
      · subst hzy
        simp only [hzx, ↓reduceIte, Bool.false_eq_true, false_iff]
        rintro ⟨_, _, h3⟩
        obtain ⟨i, _, hi0, _⟩ := h3 0 (Nat.succ_pos _) rfl
        omega
      · simp only [hzx, hzy, ↓reduceIte, ih hxy]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨?_, ?_, ?_⟩
          · intro i j hi hj hij hwi hwj
            cases i with
            | zero => simp only [List.getElem_cons_zero] at hwi; exact absurd hwi hzx
            | succ i' =>
              cases j with
              | zero => omega
              | succ j' =>
                simp only [List.getElem_cons_succ] at hwi hwj
                obtain ⟨k', hk', hik, hkj, hwk⟩ := h1 i' j' (Nat.lt_of_succ_lt_succ hi)
                  (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij) hwi hwj
                exact ⟨k' + 1, Nat.succ_lt_succ hk', Nat.succ_lt_succ hik,
                  Nat.succ_lt_succ hkj, hwk⟩
          · intro i j hi hj hij hwi hwj
            cases i with
            | zero => simp only [List.getElem_cons_zero] at hwi; exact absurd hwi hzy
            | succ i' =>
              cases j with
              | zero => omega
              | succ j' =>
                simp only [List.getElem_cons_succ] at hwi hwj
                obtain ⟨k', hk', hik, hkj, hwk⟩ := h2 i' j' (Nat.lt_of_succ_lt_succ hi)
                  (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij) hwi hwj
                exact ⟨k' + 1, Nat.succ_lt_succ hk', Nat.succ_lt_succ hik,
                  Nat.succ_lt_succ hkj, hwk⟩
          · intro j hj hwj
            cases j with
            | zero => simp only [List.getElem_cons_zero] at hwj; exact absurd hwj hzy
            | succ j' =>
              simp only [List.getElem_cons_succ] at hwj
              obtain ⟨i', hi', hij', hwi⟩ := h3 j' (Nat.lt_of_succ_lt_succ hj) hwj
              exact ⟨i' + 1, Nat.succ_lt_succ hi', Nat.succ_lt_succ hij', hwi⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨?_, ?_, ?_⟩
          · intro i j hi hj hij hwi hwj
            obtain ⟨k, hk, hik, hkj, hwk⟩ := h1 (i + 1) (j + 1) (Nat.succ_lt_succ hi)
              (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij) hwi hwj
            cases k with
            | zero => omega
            | succ k' => exact ⟨k', Nat.lt_of_succ_lt_succ hk, by omega, by omega, hwk⟩
          · intro i j hi hj hij hwi hwj
            obtain ⟨k, hk, hik, hkj, hwk⟩ := h2 (i + 1) (j + 1) (Nat.succ_lt_succ hi)
              (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij) hwi hwj
            cases k with
            | zero => omega
            | succ k' => exact ⟨k', Nat.lt_of_succ_lt_succ hk, by omega, by omega, hwk⟩
          · intro j hj hwj
            obtain ⟨i, hi, hij', hwi⟩ := h3 (j + 1) (Nat.succ_lt_succ hj) hwj
            cases i with
            | zero => simp only [List.getElem_cons_zero] at hwi; exact absurd hwi hzx
            | succ i' => exact ⟨i', Nat.lt_of_succ_lt_succ hi, by omega, hwi⟩

/-- Correctness of `altBool`: `altBool w x y = true` iff `SimpleGraph.AlternatesIn w x y`. -/
theorem altBool_eq_true_iff [DecidableEq V] (w : List V) (x y : V) :
    altBool w x y = true ↔ SimpleGraph.AlternatesIn w x y := by
  rw [altBool, SimpleGraph.alternatesIn_def]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨hxy, hx⟩, hy⟩, h1 | h2⟩
    · obtain ⟨a, b, _⟩ := (altPrefixBool_eq_true_iff hxy).mp h1
      exact ⟨hxy, hx, hy, a, b⟩
    · obtain ⟨a, b, _⟩ := (altPrefixBool_eq_true_iff hxy.symm).mp h2
      exact ⟨hxy, hx, hy, b, a⟩
  · rintro ⟨hxy, hx, hy, h1, h2⟩
    refine ⟨⟨⟨hxy, hx⟩, hy⟩, ?_⟩
    by_cases hfirst : ∀ (j : ℕ) (hj : j < w.length), w[j] = y →
        ∃ (i : ℕ) (hi : i < w.length), i < j ∧ w[i] = x
    · exact Or.inl ((altPrefixBool_eq_true_iff hxy).mpr ⟨h1, h2, hfirst⟩)
    · push Not at hfirst
      obtain ⟨j₀, hj₀, hwj₀, hno⟩ := hfirst
      refine Or.inr ((altPrefixBool_eq_true_iff hxy.symm).mpr ⟨h2, h1, fun i hi hwi ↦ ?_⟩)
      by_cases hij : i < j₀
      · exact absurd hwi (hno i hi hij)
      · have hne : j₀ ≠ i := fun h ↦ hxy (hwi.symm.trans (h ▸ hwj₀))
        exact ⟨j₀, hj₀, by omega, hwj₀⟩

end AltBool

/-! ### 3. Refutation of Lemma 2 -/

section RefuteMinGaps

/-- Six-vertex, ten-letter word `[0, 1, 2, 0, 3, 1, 0, 4, 5, 2]` over `Fin 6` witnessing
that Lemma 2 fails: all three timesteps are connected, vertex `0` has
degree `1` (so $\delta = 1$), edge `(4, 5)` belongs to $G(w)$, yet `(4, 5)` is absent in both
timesteps `0` and `1`. -/
def minGapsCounterexampleWord : List (Fin 6) :=
  [0, 1, 2, 0, 3, 1, 0, 4, 5, 2]

private lemma minGapsCounterexample_factors :
    timestepFactors minGapsCounterexampleWord = [[0, 1, 2], [0, 3, 1], [0, 4, 5, 2]] := by
  symm
  refine timestepFactors_eq_of_partition (by decide) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide
  · intro i hi
    have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases hi2 with rfl | rfl
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, by simp⟩

private lemma minGapsCounterexample_adj_iff (u v : Fin 6) :
    (wordGraph minGapsCounterexampleWord).Adj u v ↔
      altBool minGapsCounterexampleWord u v = true := by
  rw [wordGraph_adj_iff, altBool_eq_true_iff]

/-- Every vertex of `Fin 6` appears in `minGapsCounterexampleWord`. -/
theorem minGapsCounterexample_represents :
    (wordGraph minGapsCounterexampleWord).Represents minGapsCounterexampleWord :=
  wordGraph_represents (by decide)

/-- The temporal graph of `minGapsCounterexampleWord` is always connected. -/
theorem minGapsCounterexample_alwaysConnected :
    (wordTemporalGraph minGapsCounterexampleWord).IsAlwaysConnected := by
  rw [TemporalGraph.isAlwaysConnected_iff]
  intro t
  have hlife : (wordTemporalGraph minGapsCounterexampleWord).lifetime = 3 := by
    rw [lifetime_wordTemporalGraph, minGapsCounterexample_factors]; rfl
  have hlt : t.val < 3 := hlife ▸ t.isLt
  have hstep : ∀ (u v : Fin 6),
      altBool minGapsCounterexampleWord u v = true →
      (u ∈ (timestepFactors minGapsCounterexampleWord)[t.val]'(by
          rw [← lifetime_wordTemporalGraph]; exact t.isLt) ∨
        v ∈ (timestepFactors minGapsCounterexampleWord)[t.val]'(by
          rw [← lifetime_wordTemporalGraph]; exact t.isLt)) →
      ((wordTemporalGraph minGapsCounterexampleWord).snapshot t).Adj u v :=
    fun u v hab hmem ↦ (wordTemporalGraph_snapshot_adj_iff _ t u v).mpr
      ⟨(minGapsCounterexample_adj_iff u v).mpr hab, hmem⟩
  have hreach : ∀ v : Fin 6,
      ((wordTemporalGraph minGapsCounterexampleWord).snapshot t).Reachable 1 v := by
    rcases (by omega : t.val = 0 ∨ t.val = 1 ∨ t.val = 2) with h0 | h1 | h2
    · have hf : (timestepFactors minGapsCounterexampleWord)[t.val]'(by
          rw [← lifetime_wordTemporalGraph]; exact t.isLt) = [0, 1, 2] := by
        simp [minGapsCounterexample_factors, h0]
      intro v
      fin_cases v
      · exact SimpleGraph.Adj.reachable (hstep 1 0 (by decide) (by rw [hf]; decide))
      · exact SimpleGraph.Reachable.refl 1
      · exact SimpleGraph.Adj.reachable (hstep 1 2 (by decide) (by rw [hf]; decide))
      · exact SimpleGraph.Adj.reachable (hstep 1 3 (by decide) (by rw [hf]; decide))
      · exact (SimpleGraph.Adj.reachable (hstep 1 2 (by decide) (by rw [hf]; decide))).trans
          (SimpleGraph.Adj.reachable (hstep 2 4 (by decide) (by rw [hf]; decide)))
      · exact (SimpleGraph.Adj.reachable (hstep 1 2 (by decide) (by rw [hf]; decide))).trans
          (SimpleGraph.Adj.reachable (hstep 2 5 (by decide) (by rw [hf]; decide)))
    · have hf : (timestepFactors minGapsCounterexampleWord)[t.val]'(by
          rw [← lifetime_wordTemporalGraph]; exact t.isLt) = [0, 3, 1] := by
        simp [minGapsCounterexample_factors, h1]
      intro v
      fin_cases v
      · exact SimpleGraph.Adj.reachable (hstep 1 0 (by decide) (by rw [hf]; decide))
      · exact SimpleGraph.Reachable.refl 1
      · exact SimpleGraph.Adj.reachable (hstep 1 2 (by decide) (by rw [hf]; decide))
      · exact SimpleGraph.Adj.reachable (hstep 1 3 (by decide) (by rw [hf]; decide))
      · exact (SimpleGraph.Adj.reachable (hstep 1 3 (by decide) (by rw [hf]; decide))).trans
          (SimpleGraph.Adj.reachable (hstep 3 4 (by decide) (by rw [hf]; decide)))
      · exact (SimpleGraph.Adj.reachable (hstep 1 3 (by decide) (by rw [hf]; decide))).trans
          (SimpleGraph.Adj.reachable (hstep 3 5 (by decide) (by rw [hf]; decide)))
    · have hf : (timestepFactors minGapsCounterexampleWord)[t.val]'(by
          rw [← lifetime_wordTemporalGraph]; exact t.isLt) = [0, 4, 5, 2] := by
        simp [minGapsCounterexample_factors, h2]
      intro v
      fin_cases v
      · exact SimpleGraph.Adj.reachable (hstep 1 0 (by decide) (by rw [hf]; decide))
      · exact SimpleGraph.Reachable.refl 1
      · exact SimpleGraph.Adj.reachable (hstep 1 2 (by decide) (by rw [hf]; decide))
      · exact (SimpleGraph.Adj.reachable (hstep 1 2 (by decide) (by rw [hf]; decide))).trans
          (SimpleGraph.Adj.reachable (hstep 2 3 (by decide) (by rw [hf]; decide)))
      · exact (SimpleGraph.Adj.reachable (hstep 1 2 (by decide) (by rw [hf]; decide))).trans
          (SimpleGraph.Adj.reachable (hstep 2 4 (by decide) (by rw [hf]; decide)))
      · exact (SimpleGraph.Adj.reachable (hstep 1 2 (by decide) (by rw [hf]; decide))).trans
          (SimpleGraph.Adj.reachable (hstep 2 5 (by decide) (by rw [hf]; decide)))
  exact SimpleGraph.Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)

private lemma minGapsCounterexample_deg_zero
    [DecidableRel (wordGraph minGapsCounterexampleWord).Adj] :
    (wordGraph minGapsCounterexampleWord).degree 0 = 1 := by
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  refine ⟨1, (minGapsCounterexample_adj_iff 0 1).mpr (by decide), fun v hv ↦ ?_⟩
  have hv' : altBool minGapsCounterexampleWord 0 v = true :=
    (minGapsCounterexample_adj_iff 0 v).mp hv
  revert hv'
  fin_cases v <;> decide

/-- **Disproof of Lemma 2**:
There exists an always-connected word-representable temporal graph $TG(w)$ (with `w` representing
$G(w)$ and minimum degree $\delta = 1$) and an edge `(x, y)` of $G(w)$ together with a timestep
`t` satisfying `t + δ + 1 ≤ T` such that `(x, y)` is inactive across all `δ + 1` consecutive
timesteps `t, ..., t + δ`. -/
theorem not_min_gaps :
    ∃ (w : List (Fin 6)) (_ : DecidableRel (wordGraph w).Adj),
      (wordGraph w).Represents w ∧
      (wordTemporalGraph w).IsAlwaysConnected ∧
      ∃ (x y : Fin 6) (t : ℕ)
        (ht : t + (wordGraph w).minDegree + 1 ≤ (wordTemporalGraph w).lifetime),
        (wordGraph w).Adj x y ∧
        ∀ j : Fin ((wordGraph w).minDegree + 1),
          ¬ ((wordTemporalGraph w).snapshot ⟨t + j.val, by omega⟩).Adj x y := by
  classical
  have hmin_le : (wordGraph minGapsCounterexampleWord).minDegree ≤ 1 :=
    (SimpleGraph.minDegree_le_degree _ 0).trans minGapsCounterexample_deg_zero.le
  have hlife : (wordTemporalGraph minGapsCounterexampleWord).lifetime = 3 := by
    rw [lifetime_wordTemporalGraph, minGapsCounterexample_factors]; rfl
  refine ⟨minGapsCounterexampleWord, inferInstance, minGapsCounterexample_represents,
    minGapsCounterexample_alwaysConnected, 4, 5, 0, by omega,
    (minGapsCounterexample_adj_iff 4 5).mpr (by decide), ?_⟩
  intro j hadj
  rw [wordTemporalGraph_snapshot_adj_iff] at hadj
  have hj : j.val = 0 ∨ j.val = 1 := by omega
  rcases hadj.2 with h4 | h5
  · rcases hj with h0 | h1
    · simp [minGapsCounterexample_factors, h0] at h4
    · simp [minGapsCounterexample_factors, h1] at h4
  · rcases hj with h0 | h1
    · simp [minGapsCounterexample_factors, h0] at h5
    · simp [minGapsCounterexample_factors, h1] at h5

end RefuteMinGaps

end Papers.arxiv_2502_07496
