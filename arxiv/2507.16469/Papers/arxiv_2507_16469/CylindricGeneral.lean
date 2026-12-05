module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Shafi Alshammari, Sergey Kitaev,
   Artem Pyatkin, "On the representation number of grid graphs and cylindric grid graphs",
   arXiv:2507.16469 (arXiv:2507.16469v1), https://arxiv.org/abs/2507.16469v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2507_16469.Defs

/-!
# 3-Representability of General Cylindric Grid Graphs

This module formalizes the 3-uniform cycle words `oddCycleWord` ($\mathrm{Od}$) and
`evenCycleWord` ($\mathrm{Ev}$) for $n \ge 4$, their structural occurrence-order properties, and
the recursive parity-alternating construction `cylGenWord` proving that every cylindric grid graph
$\mathrm{CGr}_{m,n}$ with $m \ge 1$ and $n \ge 4$ is $3$-representable, from *On the
representation number of grid graphs and cylindric grid graphs* (`arXiv:2507.16469v1`) by
Nawaf Shafi Alshammari, Sergey Kitaev, and Artem Pyatkin.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_16469

open SimpleGraph

/-! ### Cycle Base Words `oddCycleWord` ($\mathrm{Od}$) and `evenCycleWord` ($\mathrm{Ev}$) -/

/-- The 3-uniform word $\mathrm{Od}$ over $\mathrm{Fin}\,n$ ($n \ge 4$) representing the cycle
graph $C_n$ (returning `[]` when $n < 4$). -/
def oddCycleWord (n : ℕ) : List (Fin n) := if hn : 4 ≤ n then
    [⟨0, by omega⟩, ⟨n - 1, by omega⟩] ++ (List.range (n - 2)).flatMap
      (fun d ↦ if hd : d + 1 < n then [⟨d + 1, hd⟩, ⟨d, by omega⟩] else []) ++
    [⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩] ++
    (List.range (n - 2)).flatMap (fun d ↦ if hd : d < n then [⟨d, hd⟩] else []) ++
    [⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩]
  else []

/-- Definitional unfolding of `oddCycleWord`. -/
lemma oddCycleWord_def (n : ℕ) : oddCycleWord n = if hn : 4 ≤ n then
      [⟨0, by omega⟩, ⟨n - 1, by omega⟩] ++ (List.range (n - 2)).flatMap
        (fun d ↦ if hd : d + 1 < n then [⟨d + 1, hd⟩, ⟨d, by omega⟩] else []) ++
      [⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩] ++
      (List.range (n - 2)).flatMap (fun d ↦ if hd : d < n then [⟨d, hd⟩] else []) ++
      [⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩] else [] := by rw [oddCycleWord]

/-- The 3-uniform word $\mathrm{Ev}$ over $\mathrm{Fin}\,n$ ($n \ge 4$) representing the cycle
graph $C_n$ (returning `[]` when $n < 4$). -/
def evenCycleWord (n : ℕ) : List (Fin n) := if hn : 4 ≤ n then
    (List.range (n - 2)).flatMap (fun d ↦ if hd : d < n then [⟨d, hd⟩] else []) ++
    [⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩] ++ [⟨0, by omega⟩, ⟨n - 1, by omega⟩] ++
    (List.range (n - 2)).flatMap
      (fun d ↦ if hd : d + 1 < n then [⟨d + 1, hd⟩, ⟨d, by omega⟩] else []) ++
    [⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩] else []

/-- Definitional unfolding of `evenCycleWord`. -/
lemma evenCycleWord_def (n : ℕ) : evenCycleWord n = if hn : 4 ≤ n then
      (List.range (n - 2)).flatMap (fun d ↦ if hd : d < n then [⟨d, hd⟩] else []) ++
      [⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩] ++ [⟨0, by omega⟩, ⟨n - 1, by omega⟩] ++
      (List.range (n - 2)).flatMap
        (fun d ↦ if hd : d + 1 < n then [⟨d + 1, hd⟩, ⟨d, by omega⟩] else []) ++
      [⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩] else [] := by rw [evenCycleWord]

private def permPrefix (n m : ℕ) : List (Fin n) :=
  (List.range m).flatMap (fun d ↦ if hd : d < n then [⟨d, hd⟩] else [])
private lemma permPrefix_succ {n m : ℕ} (hm : m + 1 ≤ n - 2) :
    permPrefix n (m + 1) = permPrefix n m ++ [⟨m, by omega⟩] := by
  simp only [permPrefix, List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]; split_ifs with h <;> [rfl; omega]
private lemma length_permPrefix {n : ℕ} : ∀ {m : ℕ}, m ≤ n - 2 → (permPrefix n m).length = m
  | 0, _ => rfl | m + 1, hm => by rw [permPrefix_succ hm, List.length_append,
    length_permPrefix (by omega)]; rfl
private lemma count_permPrefix {n : ℕ} (v : Fin n) :
    ∀ {m : ℕ}, m ≤ n - 2 → (permPrefix n m).count v = if v.val < m then 1 else 0
  | 0, _ => by simp [permPrefix] | m + 1, hm => by
    rw [permPrefix_succ hm, List.count_append, count_permPrefix v (by omega)]
    simp only [List.count_cons, List.count_nil, Fin.ext_iff, beq_iff_eq]; split_ifs <;> omega
private lemma occPos_permPrefix_zero {n : ℕ} (v : Fin n) :
    ∀ {m : ℕ}, m ≤ n - 2 → v.val < m → occPos (permPrefix n m) v 0 = v.val
  | 0, _, _ => by omega | m + 1, hm, hv => by
    rw [permPrefix_succ hm]; rcases (by omega : v.val < m ∨ v.val = m) with hlt | heq
    · rw [occPos_append_left (by rw [count_permPrefix v (by omega)]; split_ifs; omega)]
      exact occPos_permPrefix_zero v (by omega) hlt
    · rw [occPos_append_right (by rw [count_permPrefix v (by omega)]; split_ifs <;> omega),
        length_permPrefix (by omega), count_permPrefix v (by omega),
        ite_eq_right_iff.mpr (by omega), Nat.sub_zero, (Fin.ext heq : v = ⟨m, by omega⟩),
        occPos_cons_zero]; simp
private def cyclePermBlock (n : ℕ) (hn : 4 ≤ n) : List (Fin n) :=
  permPrefix n (n - 2) ++ [⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩]
private lemma length_cyclePermBlock {n : ℕ} (hn : 4 ≤ n) : (cyclePermBlock n hn).length = n := by
  rw [cyclePermBlock, List.length_append, length_permPrefix le_rfl]; simp; omega
private lemma count_cyclePermBlock {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    (cyclePermBlock n hn).count v = 1 := by
  rw [cyclePermBlock, List.count_append, count_permPrefix v le_rfl]
  simp only [List.count_cons, List.count_nil, Fin.ext_iff, beq_iff_eq]; split_ifs <;> omega
private lemma occPos_cyclePermBlock_zero {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    occPos (cyclePermBlock n hn) v 0 =
      if v.val ≤ n - 3 then v.val else if v.val = n - 1 then n - 2 else n - 1 := by
  rw [cyclePermBlock]; have hc0 := count_permPrefix v (m := n - 2) le_rfl
  rcases (by omega : v.val ≤ n - 3 ∨ v.val = n - 1 ∨ v.val = n - 2) with hle | heq | heq
  · rw [occPos_append_left (by rw [hc0]; split_ifs <;> omega),
      occPos_permPrefix_zero v le_rfl (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
  · rw [occPos_append_right (by rw [hc0]; split_ifs <;> omega), length_permPrefix le_rfl, hc0,
      ite_eq_right_iff.mpr (by omega), Nat.sub_zero, (Fin.ext heq : v = ⟨n - 1, by omega⟩),
      occPos_cons_zero]; dsimp only; split_ifs <;> omega
  · rw [occPos_append_right (by rw [hc0]; split_ifs <;> omega), length_permPrefix le_rfl, hc0,
      ite_eq_right_iff.mpr (by omega), Nat.sub_zero, (Fin.ext heq : v = ⟨n - 2, by omega⟩),
      occPos_cons_ne (by simp [Fin.ext_iff]; omega), occPos_cons_zero]
    dsimp only; split_ifs <;> omega
private def interleavePrefix (n : ℕ) (hn : 4 ≤ n) (m : ℕ) : List (Fin n) :=
  [⟨0, by omega⟩, ⟨n - 1, by omega⟩] ++ (List.range m).flatMap
    (fun d ↦ if hd : d + 1 < n then [⟨d + 1, hd⟩, ⟨d, by omega⟩] else [])
private lemma interleavePrefix_succ {n : ℕ} (hn : 4 ≤ n) {m : ℕ} (hm : m + 1 ≤ n - 2) :
    interleavePrefix n hn (m + 1) =
      interleavePrefix n hn m ++ [⟨m + 1, by omega⟩, ⟨m, by omega⟩] := by
  simp only [interleavePrefix, List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]; split_ifs with h <;> [rfl; omega]
private lemma length_interleavePrefix {n : ℕ} (hn : 4 ≤ n) :
    ∀ {m : ℕ}, m ≤ n - 2 → (interleavePrefix n hn m).length = 2 * m + 2
  | 0, _ => rfl | m + 1, hm => by
    rw [interleavePrefix_succ hn hm, List.length_append, length_interleavePrefix hn (by omega)]
    simp; omega
private lemma count_interleavePrefix {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    ∀ {m : ℕ}, m ≤ n - 2 → (interleavePrefix n hn m).count v =
      if v.val < m then 2 else if v.val = m ∨ v.val = n - 1 then 1 else 0
  | 0, _ => by
    simp only [interleavePrefix, List.range_zero, List.flatMap_nil, List.append_nil,
      List.count_cons, List.count_nil, Fin.ext_iff, beq_iff_eq]; split_ifs <;> omega
  | m + 1, hm => by
    rw [interleavePrefix_succ hn hm, List.count_append, count_interleavePrefix hn v (by omega)]
    simp only [List.count_cons, List.count_nil, Fin.ext_iff, beq_iff_eq]; split_ifs <;> omega
private lemma occPos_interleavePrefix_zero {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    ∀ {m : ℕ}, m ≤ n - 2 → (v.val ≤ m ∨ v.val = n - 1) → occPos (interleavePrefix n hn m) v 0 =
      if v.val = 0 then 0 else if v.val = n - 1 then 1 else 2 * v.val
  | 0, _, _ => by
    change occPos [⟨0, by omega⟩, ⟨n - 1, by omega⟩] v 0 = _
    rcases (by omega : v.val = 0 ∨ v.val = n - 1) with hv0 | hvn
    · rw [(Fin.ext hv0 : v = ⟨0, by omega⟩)]; simp [occPos_cons_zero]
    · rw [(Fin.ext hvn : v = ⟨n - 1, by omega⟩), occPos_cons_ne (by simp [Fin.ext_iff]; omega),
        occPos_cons_zero]; simp; omega
  | m + 1, hm, _ => by
    rw [interleavePrefix_succ hn hm]; have hc := count_interleavePrefix hn v (m := m) (by omega)
    rcases (by omega : (v.val ≤ m ∨ v.val = n - 1) ∨ v.val = m + 1) with hprev | heq
    · rw [occPos_append_left (by rw [hc]; split_ifs <;> omega)]
      exact occPos_interleavePrefix_zero hn v (by omega) hprev
    · rw [occPos_append_right (by rw [hc]; split_ifs <;> omega),
        length_interleavePrefix hn (by omega), hc, ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega), Nat.sub_zero, (Fin.ext heq : v = ⟨m + 1, by omega⟩),
        occPos_cons_zero]; dsimp only; split_ifs <;> omega
private lemma occPos_interleavePrefix_one {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    ∀ {m : ℕ}, m ≤ n - 2 → v.val < m → occPos (interleavePrefix n hn m) v 1 = 2 * v.val + 3
  | 0, _, _ => by omega | m + 1, hm, _ => by
    rw [interleavePrefix_succ hn hm]; have hc := count_interleavePrefix hn v (m := m) (by omega)
    rcases (by omega : v.val < m ∨ v.val = m) with hlt | heq
    · rw [occPos_append_left (by rw [hc]; split_ifs; omega)]
      exact occPos_interleavePrefix_one hn v (by omega) hlt
    · rw [occPos_append_right (by rw [hc]; split_ifs <;> omega),
        length_interleavePrefix hn (by omega), hc, ite_eq_right_iff.mpr (by omega),
        ite_eq_left_iff.mpr (by omega), Nat.sub_self, (Fin.ext heq : v = ⟨m, by omega⟩),
        occPos_cons_ne (by simp [Fin.ext_iff]), occPos_cons_zero]
private def cycleInterleaveBlock (n : ℕ) (hn : 4 ≤ n) : List (Fin n) :=
  interleavePrefix n hn (n - 2) ++ [⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩]
private lemma length_cycleInterleaveBlock {n : ℕ} (hn : 4 ≤ n) :
    (cycleInterleaveBlock n hn).length = 2 * n := by
  rw [cycleInterleaveBlock, List.length_append, length_interleavePrefix hn le_rfl]; simp; omega
private lemma count_cycleInterleaveBlock {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    (cycleInterleaveBlock n hn).count v = 2 := by
  rw [cycleInterleaveBlock, List.count_append, count_interleavePrefix hn v le_rfl]
  simp only [List.count_cons, List.count_nil, Fin.ext_iff, beq_iff_eq]; split_ifs <;> omega
private lemma occPos_cycleInterleaveBlock_zero {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    occPos (cycleInterleaveBlock n hn) v 0 =
      if v.val = 0 then 0 else if v.val = n - 1 then 1 else 2 * v.val :=
  (occPos_append_left (by rw [count_interleavePrefix hn v le_rfl]; split_ifs <;> omega)).trans
    (occPos_interleavePrefix_zero hn v le_rfl (by omega))
private lemma occPos_cycleInterleaveBlock_one {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    occPos (cycleInterleaveBlock n hn) v 1 = if v.val ≤ n - 3 then 2 * v.val + 3
      else if v.val = n - 1 then 2 * n - 2 else 2 * n - 1 := by
  rw [cycleInterleaveBlock]; have hc := count_interleavePrefix hn v (m := n - 2) le_rfl
  rcases (by omega : v.val ≤ n - 3 ∨ v.val = n - 1 ∨ v.val = n - 2) with hle | heq | heq
  · rw [occPos_append_left (by rw [hc]; split_ifs <;> omega),
      occPos_interleavePrefix_one hn v le_rfl (by omega), ite_eq_left_iff.mpr (by omega)]
  · rw [occPos_append_right (by rw [hc]; split_ifs <;> omega), length_interleavePrefix hn le_rfl,
      hc, ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega), Nat.sub_self,
      (Fin.ext heq : v = ⟨n - 1, by omega⟩), occPos_cons_zero]; dsimp only; split_ifs <;> omega
  · rw [occPos_append_right (by rw [hc]; split_ifs <;> omega), length_interleavePrefix hn le_rfl,
      hc, ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega), Nat.sub_self,
      (Fin.ext heq : v = ⟨n - 2, by omega⟩), occPos_cons_ne (by simp [Fin.ext_iff]; omega),
      occPos_cons_zero]; dsimp only; split_ifs <;> omega
private lemma oddCycleWord_eq_blocks {n : ℕ} (hn : 4 ≤ n) :
    oddCycleWord n = cycleInterleaveBlock n hn ++ cyclePermBlock n hn := by
  rw [oddCycleWord_def]; split_ifs
  simp [cycleInterleaveBlock, interleavePrefix, cyclePermBlock, permPrefix]
private lemma evenCycleWord_eq_blocks {n : ℕ} (hn : 4 ≤ n) :
    evenCycleWord n = cyclePermBlock n hn ++ cycleInterleaveBlock n hn := by
  rw [evenCycleWord_def]; split_ifs
  simp [cycleInterleaveBlock, interleavePrefix, cyclePermBlock, permPrefix]

/-- Length of `oddCycleWord n` for $n \ge 4$ is $3n$. -/
lemma length_oddCycleWord {n : ℕ} (hn : 4 ≤ n) : (oddCycleWord n).length = 3 * n := by
  rw [oddCycleWord_eq_blocks hn, List.length_append, length_cycleInterleaveBlock hn,
    length_cyclePermBlock hn]; omega

/-- Length of `evenCycleWord n` for $n \ge 4$ is $3n$. -/
lemma length_evenCycleWord {n : ℕ} (hn : 4 ≤ n) : (evenCycleWord n).length = 3 * n := by
  rw [evenCycleWord_eq_blocks hn, List.length_append, length_cyclePermBlock hn,
    length_cycleInterleaveBlock hn]; omega

/-- Every vertex $v \in \mathrm{Fin}\,n$ appears $3$ times in `oddCycleWord n` for $n \ge 4$. -/
lemma count_oddCycleWord {n : ℕ} (hn : 4 ≤ n) (v : Fin n) : (oddCycleWord n).count v = 3 := by
  rw [oddCycleWord_eq_blocks hn, List.count_append, count_cycleInterleaveBlock hn,
    count_cyclePermBlock hn]

/-- Every vertex $v \in \mathrm{Fin}\,n$ appears $3$ times in `evenCycleWord n` for $n \ge 4$. -/
lemma count_evenCycleWord {n : ℕ} (hn : 4 ≤ n) (v : Fin n) : (evenCycleWord n).count v = 3 := by
  rw [evenCycleWord_eq_blocks hn, List.count_append, count_cyclePermBlock hn,
    count_cycleInterleaveBlock hn]

/-- Cyclic shift identity relating `evenCycleWord n` to `oddCycleWord n` for $n \ge 4$. -/
theorem evenCycleWord_eq_rotate_oddCycleWord {n : ℕ} (hn : 4 ≤ n) :
    evenCycleWord n = (oddCycleWord n).rotate (2 * n) := by
  rw [oddCycleWord_eq_blocks hn, evenCycleWord_eq_blocks hn]
  have hlen := length_cycleInterleaveBlock hn
  rw [List.rotate_eq_drop_append_take (by rw [List.length_append, hlen]; omega), ← hlen,
    List.drop_left, List.take_left]

/-- Exact 0-indexed position of the first (`c = 0`) occurrence of `v` in `oddCycleWord n`. -/
lemma occPos_oddCycleWord_zero {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    SimpleGraph.occPos (oddCycleWord n) v 0 =
      if v.val = 0 then 0 else if v.val = n - 1 then 1 else 2 * v.val :=
  (oddCycleWord_eq_blocks hn ▸ occPos_append_left
    (by rw [count_cycleInterleaveBlock hn]; omega)).trans (occPos_cycleInterleaveBlock_zero hn v)

/-- Exact 0-indexed position of the second (`c = 1`) occurrence of `v` in `oddCycleWord n`. -/
lemma occPos_oddCycleWord_one {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    SimpleGraph.occPos (oddCycleWord n) v 1 = if v.val ≤ n - 3 then 2 * v.val + 3
      else if v.val = n - 1 then 2 * n - 2 else 2 * n - 1 :=
  (oddCycleWord_eq_blocks hn ▸ occPos_append_left
    (by rw [count_cycleInterleaveBlock hn]; omega)).trans (occPos_cycleInterleaveBlock_one hn v)

/-- Exact 0-indexed position of the third (`c = 2`) occurrence of `v` in `oddCycleWord n`. -/
lemma occPos_oddCycleWord_two {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    SimpleGraph.occPos (oddCycleWord n) v 2 = if v.val ≤ n - 3 then 2 * n + v.val
      else if v.val = n - 1 then 3 * n - 2 else 3 * n - 1 := by
  rw [oddCycleWord_eq_blocks hn, occPos_append_right (by rw [count_cycleInterleaveBlock hn]),
    length_cycleInterleaveBlock hn, count_cycleInterleaveBlock hn, Nat.sub_self,
    occPos_cyclePermBlock_zero hn]; split_ifs <;> omega

/-- Exact 0-indexed position of the first (`c = 0`) occurrence of `v` in `evenCycleWord n`. -/
lemma occPos_evenCycleWord_zero {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    SimpleGraph.occPos (evenCycleWord n) v 0 =
      if v.val ≤ n - 3 then v.val else if v.val = n - 1 then n - 2 else n - 1 :=
  (evenCycleWord_eq_blocks hn ▸ occPos_append_left
    (by rw [count_cyclePermBlock hn]; omega)).trans (occPos_cyclePermBlock_zero hn v)

/-- Exact 0-indexed position of the second (`c = 1`) occurrence of `v` in `evenCycleWord n`. -/
lemma occPos_evenCycleWord_one {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    SimpleGraph.occPos (evenCycleWord n) v 1 =
      if v.val = 0 then n else if v.val = n - 1 then n + 1 else n + 2 * v.val := by
  rw [evenCycleWord_eq_blocks hn, occPos_append_right (by rw [count_cyclePermBlock hn]),
    length_cyclePermBlock hn, count_cyclePermBlock hn, Nat.sub_self,
    occPos_cycleInterleaveBlock_zero hn]; split_ifs <;> omega

/-- Exact 0-indexed position of the third (`c = 2`) occurrence of `v` in `evenCycleWord n`. -/
lemma occPos_evenCycleWord_two {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    SimpleGraph.occPos (evenCycleWord n) v 2 = if v.val ≤ n - 3 then n + 2 * v.val + 3
      else if v.val = n - 1 then 3 * n - 2 else 3 * n - 1 := by
  rw [evenCycleWord_eq_blocks hn, occPos_append_right (by rw [count_cyclePermBlock hn]; omega),
    length_cyclePermBlock hn, count_cyclePermBlock hn, show 2 - 1 = 1 by rfl,
    occPos_cycleInterleaveBlock_one hn]; split_ifs <;> omega

private lemma cycleGraph_adj_iff_of_four_le {n : ℕ} (hn : 4 ≤ n) {x y : Fin n} :
    (cycleGraph n).Adj x y ↔ (x.val + 1 = y.val ∨ y.val + 1 = x.val) ∨
      (x.val = 0 ∧ y.val = n - 1) ∨ (y.val = 0 ∧ x.val = n - 1) := by
  rw [← (cylindricGridGraphOneIso n).symm.map_rel_iff, cylindricGridGraphOneIso_symm_apply,
    cylindricGridGraphOneIso_symm_apply, cylindricGridGraph_adj_iff_of_three_le (by omega),
    gridGraph_adj_iff]; simp
private lemma alternatesIn_oddCycleWord_of_lt {n : ℕ} (hn : 4 ≤ n) {x y : Fin n} (hxy : x < y) :
    AlternatesIn (oddCycleWord n) x y ↔ x.val + 1 = y.val ∨ (x.val = 0 ∧ y.val = n - 1) := by
  have hne : x ≠ y := ne_of_lt hxy; have hxy' : x.val < y.val := hxy
  rw [alternatesIn_iff_occPos_three (count_oddCycleWord hn x) (count_oddCycleWord hn y),
    occPos_oddCycleWord_zero hn x, occPos_oddCycleWord_zero hn y, occPos_oddCycleWord_one hn x,
    occPos_oddCycleWord_one hn y, occPos_oddCycleWord_two hn x, occPos_oddCycleWord_two hn y]
  rcases (by omega : y.val ≤ n - 2 ∨ (y.val = n - 1 ∧ x.val = 0) ∨
      (y.val = n - 1 ∧ 1 ≤ x.val ∧ x.val ≤ n - 3) ∨ (y.val = n - 1 ∧ x.val = n - 2)) with
    _ | ⟨hx0, hyn⟩ | _ | _
  · exact ⟨fun ⟨_, h⟩ ↦ by split_ifs at h <;> omega, fun _ ↦ ⟨hne, by split_ifs <;> omega⟩⟩
  · exact ⟨fun _ ↦ Or.inr ⟨hyn, hx0⟩, fun _ ↦ ⟨hne, by split_ifs <;> omega⟩⟩
  · exact ⟨fun ⟨_, h⟩ ↦ by split_ifs at h <;> omega, fun _ ↦ by omega⟩
  · exact ⟨fun _ ↦ Or.inl (by omega), fun _ ↦ ⟨hne, by split_ifs <;> omega⟩⟩

/-- For $n \ge 4$, `oddCycleWord n` represents the cycle graph `SimpleGraph.cycleGraph n`. -/
theorem represents_oddCycleWord {n : ℕ} (hn : 4 ≤ n) :
    (SimpleGraph.cycleGraph n).Represents (oddCycleWord n) := by
  rw [represents_def]
  refine ⟨fun _ ↦ List.count_pos_iff.mp (by rw [count_oddCycleWord hn]; omega), fun {x y} h ↦ ?_⟩
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [alternatesIn_oddCycleWord_of_lt hn hlt, cycleGraph_adj_iff_of_four_le hn]; simp_all; omega
  · exact absurd rfl h
  · rw [alternatesIn_comm, alternatesIn_oddCycleWord_of_lt hn hgt,
      cycleGraph_adj_iff_of_four_le hn]; simp_all; omega

/-- For $n \ge 4$, `evenCycleWord n` represents the cycle graph `SimpleGraph.cycleGraph n`. -/
theorem represents_evenCycleWord {n : ℕ} (hn : 4 ≤ n) :
    (SimpleGraph.cycleGraph n).Represents (evenCycleWord n) :=
  evenCycleWord_eq_rotate_oddCycleWord hn ▸ (represents_oddCycleWord hn).rotate
    (fun x y ↦ by rw [count_oddCycleWord hn, count_oddCycleWord hn]) (2 * n)

/-- `oddCycleWord n` starts with vertex $0$ ($x_1$). -/
theorem oddCycleWord_prop_one_start {n : ℕ} (hn : 4 ≤ n) :
    SimpleGraph.occPos (oddCycleWord n) ⟨0, by omega⟩ 0 = 0 := by
  rw [occPos_oddCycleWord_zero hn]; simp

/-- `evenCycleWord n` starts with vertex $0$ ($x_1$). -/
theorem evenCycleWord_prop_one_start {n : ℕ} (hn : 4 ≤ n) :
    SimpleGraph.occPos (evenCycleWord n) ⟨0, by omega⟩ 0 = 0 := by
  rw [occPos_evenCycleWord_zero hn]; dsimp only; split_ifs <;> omega

/-- In `oddCycleWord n` ($n \ge 4$), every occurrence of $x_n$ (`n - 1`) strictly precedes the
corresponding occurrence of $x_{n-1}$ (`n - 2`). -/
theorem oddCycleWord_prop_one {n : ℕ} (hn : 4 ≤ n) {c : ℕ} (hc : c < 3) :
    SimpleGraph.occPos (oddCycleWord n) ⟨n - 1, by omega⟩ c <
      SimpleGraph.occPos (oddCycleWord n) ⟨n - 2, by omega⟩ c := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
    [rw [occPos_oddCycleWord_zero hn, occPos_oddCycleWord_zero hn];
     rw [occPos_oddCycleWord_one hn, occPos_oddCycleWord_one hn];
     rw [occPos_oddCycleWord_two hn, occPos_oddCycleWord_two hn]] <;>
    (dsimp only; split_ifs <;> omega)

/-- In `evenCycleWord n` ($n \ge 4$), every occurrence of $x_n$ (`n - 1`) strictly precedes the
corresponding occurrence of $x_{n-1}$ (`n - 2`). -/
theorem evenCycleWord_prop_one {n : ℕ} (hn : 4 ≤ n) {c : ℕ} (hc : c < 3) :
    SimpleGraph.occPos (evenCycleWord n) ⟨n - 1, by omega⟩ c <
      SimpleGraph.occPos (evenCycleWord n) ⟨n - 2, by omega⟩ c := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
    [rw [occPos_evenCycleWord_zero hn, occPos_evenCycleWord_zero hn];
     rw [occPos_evenCycleWord_one hn, occPos_evenCycleWord_one hn];
     rw [occPos_evenCycleWord_two hn, occPos_evenCycleWord_two hn]] <;>
    (dsimp only; split_ifs <;> omega)

/-- In `oddCycleWord n` ($n \ge 4$), the first occurrence of $x_{n-2}$ (`n - 3`) strictly precedes
the second occurrence of $x_n$ (`n - 1`). -/
theorem oddCycleWord_prop_two {n : ℕ} (hn : 4 ≤ n) :
    SimpleGraph.occPos (oddCycleWord n) ⟨n - 3, by omega⟩ 0 <
      SimpleGraph.occPos (oddCycleWord n) ⟨n - 1, by omega⟩ 1 := by
  rw [occPos_oddCycleWord_zero hn, occPos_oddCycleWord_one hn]; dsimp only; split_ifs <;> omega

/-- In `evenCycleWord n` ($n \ge 4$), for $0 \le j \le n - 2$, the second occurrence of $x_{j+2}$
(`j + 1`) strictly precedes the third occurrence of $x_{j+1}$ (`j`). -/
theorem evenCycleWord_prop_two {n j : ℕ} (hn : 4 ≤ n) (hj : j + 1 < n) :
    SimpleGraph.occPos (evenCycleWord n) ⟨j + 1, hj⟩ 1 <
      SimpleGraph.occPos (evenCycleWord n) ⟨j, by omega⟩ 2 := by
  rw [occPos_evenCycleWord_one hn, occPos_evenCycleWord_two hn]; dsimp only; split_ifs <;> omega

/-- In `oddCycleWord n` ($n \ge 4$), every second occurrence strictly precedes every third
occurrence ($x_v^2 < x_u^3$). -/
theorem oddCycleWord_prop_three {n : ℕ} (hn : 4 ≤ n) (u v : Fin n) :
    SimpleGraph.occPos (oddCycleWord n) v 1 < SimpleGraph.occPos (oddCycleWord n) u 2 := by
  rw [occPos_oddCycleWord_one hn, occPos_oddCycleWord_two hn]; split_ifs <;> omega

/-- In `evenCycleWord n` ($n \ge 4$), every first occurrence strictly precedes every second
occurrence ($x_v^1 < x_u^2$). -/
theorem evenCycleWord_prop_three {n : ℕ} (hn : 4 ≤ n) (u v : Fin n) :
    SimpleGraph.occPos (evenCycleWord n) v 0 < SimpleGraph.occPos (evenCycleWord n) u 1 := by
  rw [occPos_evenCycleWord_zero hn, occPos_evenCycleWord_one hn]; split_ifs <;> omega

/-! ### Occurrence-Indexed Substitution and Two-Row Host Infrastructure -/

private def occFlatMapGo {α β : Type*} [DecidableEq α] (f : α → ℕ → List β) :
    List α → (α → ℕ) → List β
  | [], _ => [] | a :: as, cnt =>
    f a (cnt a) ++ occFlatMapGo f as (fun x ↦ if x = a then cnt x + 1 else cnt x)
private abbrev occFlatMap {α β : Type*} [DecidableEq α] (w : List α) (f : α → ℕ → List β) :
    List β := occFlatMapGo f w (fun _ ↦ 0)
private lemma occFlatMapGo_congr_cnt {α β : Type*} [DecidableEq α] (f : α → ℕ → List β) :
    ∀ (w : List α) {cnt₁ cnt₂ : α → ℕ},
      (∀ x ∈ w, cnt₁ x = cnt₂ x) → occFlatMapGo f w cnt₁ = occFlatMapGo f w cnt₂
  | [], _, _, _ => rfl | a :: as, cnt₁, cnt₂, h => by
    have ha := h a List.mem_cons_self; rw [occFlatMapGo, occFlatMapGo, ha]
    exact congrArg (_ ++ ·) (occFlatMapGo_congr_cnt f as (fun x hx ↦ by
      have hx' := h x (List.mem_cons_of_mem a hx); by_cases hxa : x = a <;> simp [hxa, ha, hx']))
private lemma occFlatMapGo_append {α β : Type*} [DecidableEq α] (f : α → ℕ → List β) :
    ∀ (w₁ w₂ : List α) (cnt : α → ℕ), occFlatMapGo f (w₁ ++ w₂) cnt =
      occFlatMapGo f w₁ cnt ++ occFlatMapGo f w₂ (fun x ↦ cnt x + w₁.count x)
  | [], _, _ => by simp [occFlatMapGo] | a :: as, w₂, cnt => by
    simp only [List.cons_append, occFlatMapGo, occFlatMapGo_append f as w₂, List.append_assoc]
    congr 2; refine occFlatMapGo_congr_cnt f w₂ (fun x _ ↦ ?_); by_cases hxa : x = a
    · subst hxa; simp [List.count_cons_self]; omega
    · simp [List.count_cons_of_ne (Ne.symm hxa), hxa]
private lemma occFlatMap_append {α β : Type*} [DecidableEq α] (w₁ w₂ : List α)
    (f : α → ℕ → List β) : occFlatMap (w₁ ++ w₂) f =
      occFlatMap w₁ f ++ occFlatMapGo f w₂ (fun x ↦ w₁.count x) := by
  simpa using occFlatMapGo_append f w₁ w₂ (fun _ ↦ 0)
private lemma occFlatMap_map_injective {α γ β : Type*} [DecidableEq α] [DecidableEq γ]
    {g : α → γ} (hg : Function.Injective g) (w : List α) (f : γ → ℕ → List β) :
    occFlatMap (w.map g) f = occFlatMap w (fun x k ↦ f (g x) k) := by
  suffices ∀ (l : List α) (cnt : γ → ℕ), occFlatMapGo f (l.map g) cnt =
      occFlatMapGo (fun x k ↦ f (g x) k) l (fun x ↦ cnt (g x)) from this w (fun _ ↦ 0)
  intro l; induction l with | nil => intro _; rfl | cons a as ih =>
    intro cnt; simp only [List.map_cons, occFlatMapGo, ih]
    exact congrArg (_ ++ ·) (occFlatMapGo_congr_cnt _ as (fun x _ ↦ by simp [hg.eq_iff]))
private lemma map_occFlatMap {α β γ : Type*} [DecidableEq α] (w : List α) (f : α → ℕ → List β)
    (h : β → γ) : (occFlatMap w f).map h = occFlatMap w (fun a k ↦ (f a k).map h) := by
  suffices ∀ (l : List α) (cnt : α → ℕ), (occFlatMapGo f l cnt).map h =
      occFlatMapGo (fun a k ↦ (f a k).map h) l cnt from this w (fun _ ↦ 0)
  intro l; induction l <;> intro _ <;> simp [occFlatMapGo, *]
private lemma filter_occFlatMap {α β : Type*} [DecidableEq α] (w : List α) (f : α → ℕ → List β)
    (P : α → Bool) (Q : β → Bool) (hdrop : ∀ a k, P a = false → (f a k).filter Q = []) :
    (occFlatMap w f).filter Q = occFlatMap (w.filter P) (fun a k ↦ (f a k).filter Q) := by
  suffices ∀ (l : List α) (cnt : α → ℕ), (occFlatMapGo f l cnt).filter Q =
      occFlatMapGo (fun a k ↦ (f a k).filter Q) (l.filter P) cnt from this w (fun _ ↦ 0)
  intro l; induction l with | nil => intro _; rfl | cons a as ih =>
    intro cnt; rw [occFlatMapGo, List.filter_append, ih, List.filter_cons]; cases hPa : P a
    · rw [hdrop a (cnt a) hPa, List.nil_append]; exact occFlatMapGo_congr_cnt _ _ fun x hx ↦ by
        simp [show x ≠ a from fun h ↦ by have := (List.mem_filter.mp hx).2; simp_all]
    · rfl
private lemma occFlatMapGo_eq_flatMap_of_count_le_one {α β : Type*} [DecidableEq α]
    (f : α → ℕ → List β) : ∀ (l : List α) (cnt : α → ℕ),
      (∀ x ∈ l, l.count x ≤ 1) → occFlatMapGo f l cnt = l.flatMap (fun a ↦ f a (cnt a))
  | [], _, _ => rfl | a :: as, cnt, hle => by
    have hnot : a ∉ as := List.count_eq_zero.mp (by
      have := hle a List.mem_cons_self; rw [List.count_cons_self] at this; omega)
    rw [occFlatMapGo, List.flatMap_cons, occFlatMapGo_congr_cnt f as (cnt₂ := cnt)
        (fun x hx ↦ by simp [show x ≠ a from fun h ↦ hnot (h ▸ hx)]),
      occFlatMapGo_eq_flatMap_of_count_le_one f as cnt (fun x hx ↦
        le_trans List.count_le_count_cons (hle x (List.mem_cons_of_mem a hx)))]
private lemma occFlatMap_split_occPos {α β : Type*} [DecidableEq α] {w : List α} {x : α}
    {c : ℕ} (hc : c < w.count x) (f : α → ℕ → List β) : let p := occPos w x c
    occFlatMap w f = occFlatMap (w.take p) f ++ f x c ++
      occFlatMapGo f (w.drop (p + 1)) (fun y ↦ (w.take p ++ [x]).count y) := by
  intro p; have hp : p < w.length := occPos_lt_length_iff.mpr hc
  obtain ⟨_, hwx, hcnt⟩ := occPos_eq_iff.mp ⟨hp, rfl⟩
  have hw : w = (w.take p ++ [x]) ++ w.drop (p + 1) := by
    rw [List.append_assoc, List.singleton_append, ← hwx, ← List.drop_eq_getElem_cons hp,
      List.take_append_drop]
  conv_lhs => rw [hw]
  rw [occFlatMap_append, occFlatMap_append]; simp [occFlatMapGo, hcnt]
private lemma occFlatMapGo_const {α β : Type*} [DecidableEq α] (g : α → β) :
    ∀ (l : List α) (cnt : α → ℕ), occFlatMapGo (fun a _ ↦ [g a]) l cnt = l.map g
  | [], _ => rfl | _ :: as, cnt => by simp [occFlatMapGo, occFlatMapGo_const g as]
private def cylPost (n : ℕ) (j : Fin n) (occ : ℕ) : List (Fin n) := if hn : 4 ≤ n then
  if occ = 2 ∧ j.val = n - 2 then [⟨n - 2, by omega⟩] else [] else []
private def mkTwoRowStep {n : ℕ} (pre : Fin n → ℕ → List (Fin n)) (j : Fin n) (occ : ℕ) :
    List (Fin 2 × Fin n) :=
  (pre j occ).map (Prod.mk 1) ++ [(0, j)] ++ (cylPost n j occ).map (Prod.mk 1)
private abbrev twoRow {n : ℕ} (w₁ : List (Fin n)) (pre : Fin n → ℕ → List (Fin n)) :
    List (Fin 2 × Fin n) := occFlatMap w₁ (mkTwoRowStep pre)
private lemma getElem_of_eq_append_cons {α : Type*} {w u v : List α} {x : α}
    (hw : w = u ++ x :: v) : ∃ hk : u.length < w.length, w[u.length]'hk = x := by
  subst hw; exact ⟨by simp, by simp⟩
private lemma getElem_eq_of_eq_idx {α : Type*} {w : List α} {i j : ℕ} (h : i = j)
    (hi : i < w.length) (hj : j < w.length) : w[i]'hi = w[j]'hj := by subst h; rfl
private lemma rowSubword_zero_twoRow {n : ℕ} (w₁ : List (Fin n))
    (pre : Fin n → ℕ → List (Fin n)) : rowSubword (twoRow w₁ pre) 0 = w₁ := by
  have hmap (l : List (Fin n)) : (l.map (Prod.mk (1 : Fin 2))).filter (·.1 == 0) = [] := by
    induction l <;> simp [*]
  have hstep (j occ) : (mkTwoRowStep pre j occ).filter (·.1 == 0) = [(0, j)] := by
    simp [mkTwoRowStep, List.filter_append, hmap]
  rw [twoRow, rowSubword_def, filter_occFlatMap w₁ (mkTwoRowStep pre) (fun _ ↦ true) _
    (by intro _ _ h; cases h), List.filter_true]; simp [hstep, occFlatMapGo_const, List.map_map]
private lemma rowSubword_one_twoRow {n : ℕ} (w₁ : List (Fin n)) (pre : Fin n → ℕ → List (Fin n)) :
    rowSubword (twoRow w₁ pre) 1 = occFlatMap w₁ (fun j occ ↦ pre j occ ++ cylPost n j occ) := by
  have h1 (l : List (Fin n)) : ((l.map (Prod.mk (1 : Fin 2))).filter (·.1 == 1)).map Prod.snd =
      l := by induction l <;> simp [*]
  rw [twoRow, rowSubword_def, filter_occFlatMap w₁ (mkTwoRowStep pre) (fun _ ↦ true) _
    (by intro _ _ h; cases h), List.filter_true, map_occFlatMap]
  simp [mkTwoRowStep, List.filter_append, List.map_append, h1]
private lemma occPos_of_three_getElem {α : Type*} [DecidableEq α] {w : List α} {x : α}
    (hcnt : w.count x = 3) {k₀ k₁ k₂ : ℕ} (hk01 : k₀ < k₁) (hk12 : k₁ < k₂) (hk2 : k₂ < w.length)
    (hx0 : w[k₀]'(Nat.lt_trans hk01 (Nat.lt_trans hk12 hk2)) = x)
    (hx1 : w[k₁]'(Nat.lt_trans hk12 hk2) = x) (hx2 : w[k₂]'hk2 = x) :
    occPos w x 0 = k₀ ∧ occPos w x 1 = k₁ ∧ occPos w x 2 = k₂ := by
  have haux (k : ℕ) (hk : k < w.length) (hw : w[k]'hk = x) :
      (w.take k).count x < 3 ∧ occPos w x ((w.take k).count x) = k :=
    have ho := (occPos_eq_iff.mpr ⟨hk, hw, rfl⟩).2
    ⟨by rw [← hcnt]; exact occPos_lt_length_iff.mp (ho.symm ▸ hk), ho⟩
  obtain ⟨hc0, ho0⟩ := haux k₀ _ hx0; obtain ⟨hc1, ho1⟩ := haux k₁ _ hx1
  obtain ⟨_, ho2⟩ := haux k₂ hk2 hx2
  have hlt {a b : ℕ} (hta : (w.take a).count x < 3) (hpa : occPos w x ((w.take a).count x) = a)
      (hpb : occPos w x ((w.take b).count x) = b) (hab : a < b) :
      (w.take a).count x < (w.take b).count x := by
    by_contra hle; exact (Nat.lt_or_eq_of_le (Nat.not_lt.mp hle)).elim
      (fun h ↦ absurd (occPos_strictMono h (by rw [hcnt]; exact hta)) (by omega))
      (fun h ↦ by rw [h, hpa] at hpb; omega)
  have hc01 := hlt hc0 ho0 ho1 hk01; have hc12 := hlt hc1 ho1 ho2 hk12
  exact ⟨(by omega : (w.take k₀).count x = 0) ▸ ho0,
    (by omega : (w.take k₁).count x = 1) ▸ ho1, (by omega : (w.take k₂).count x = 2) ▸ ho2⟩
private def IsHostedAt {n : ℕ} (w₁ : List (Fin n)) (pre : Fin n → ℕ → List (Fin n))
    (i : Fin n) (b : ℕ) (q₀ : Fin n) (c₀ : ℕ) : Prop :=
  c₀ < 3 ∧ (twoRow (w₁.take (occPos w₁ q₀ c₀)) pre).length ≤ occPos (twoRow w₁ pre) (1, i) b ∧
    occPos (twoRow w₁ pre) (1, i) b < occPos (twoRow w₁ pre) (0, q₀) c₀
private lemma exists_pre_index {n : ℕ} {w₁ : List (Fin n)} (hcnt1 : ∀ q, w₁.count q = 3)
    (pre : Fin n → ℕ → List (Fin n)) {i q₀ : Fin n} {c₀ : ℕ} (hc0 : c₀ < 3)
    (hmem : i ∈ pre q₀ c₀) : ∃ (k : ℕ) (hk : k < (twoRow w₁ pre).length),
      (twoRow w₁ pre)[k]'hk = (1, i) ∧ (twoRow (w₁.take (occPos w₁ q₀ c₀)) pre).length ≤ k ∧
        k < occPos (twoRow w₁ pre) (0, q₀) c₀ := by
  have hc0' : c₀ < w₁.count q₀ := (hcnt1 q₀).symm ▸ hc0
  obtain ⟨_, _, htake_q0⟩ := occPos_eq_iff.mp ⟨occPos_lt_length_iff.mpr hc0', rfl⟩
  have hsplit := occFlatMap_split_occPos hc0' (mkTwoRowStep pre); dsimp only at hsplit
  obtain ⟨pre₁, pre₂, hpre_eq⟩ := List.mem_iff_append.mp hmem
  set U₂ := twoRow (w₁.take (occPos w₁ q₀ c₀)) pre; set tail := occFlatMapGo (mkTwoRowStep pre)
    (w₁.drop (occPos w₁ q₀ c₀ + 1)) (fun y ↦ (w₁.take (occPos w₁ q₀ c₀) ++ [q₀]).count y)
  have hcnt_left : (U₂ ++ (pre q₀ c₀).map (Prod.mk 1)).count (0, q₀) = c₀ := by
    have h0 : ((pre q₀ c₀).map (Prod.mk (1 : Fin 2))).count (0, q₀) = 0 := by
      rw [List.count_eq_zero, List.mem_map]; rintro ⟨_, _, h⟩; cases h
    rw [List.count_append, ← count_rowSubword, rowSubword_zero_twoRow, htake_q0, h0, Nat.add_zero]
  have hpos_q0 : occPos (twoRow w₁ pre) (0, q₀) c₀ = U₂.length + (pre q₀ c₀).length := by
    have hsplit' : twoRow w₁ pre = (U₂ ++ (pre q₀ c₀).map (Prod.mk 1)) ++ (0, q₀) ::
        ((cylPost n q₀ c₀).map (Prod.mk 1) ++ tail) := by
      rw [twoRow, hsplit, mkTwoRowStep]
      simp only [U₂, twoRow, tail, List.append_assoc, List.cons_append, List.nil_append]
    rw [hsplit', occPos_append_right (by rw [hcnt_left]), hcnt_left, Nat.sub_self,
      occPos_cons_zero, List.length_append, List.length_map, Nat.add_zero]
  have hsplit_i : twoRow w₁ pre = (U₂ ++ pre₁.map (Prod.mk 1)) ++ (1, i) ::
      (pre₂.map (Prod.mk 1) ++ [(0, q₀)] ++ (cylPost n q₀ c₀).map (Prod.mk 1) ++ tail) := by
    rw [twoRow, hsplit, mkTwoRowStep, hpre_eq]; simp only [U₂, twoRow, tail, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append]
  obtain ⟨hk_len, hget⟩ := getElem_of_eq_append_cons hsplit_i
  have hpre_len : (pre q₀ c₀).length = pre₁.length + 1 + pre₂.length := by
    rw [hpre_eq]; simp; omega
  exact ⟨(U₂ ++ pre₁.map (Prod.mk 1)).length, hk_len, hget, by rw [List.length_append]; omega,
    by rw [hpos_q0, List.length_append, List.length_map]; omega⟩
private lemma exists_last_post_index {n : ℕ} (hn : 4 ≤ n)
    {w₁ : List (Fin n)} (hcnt1 : ∀ q, w₁.count q = 3) (hlen1 : w₁.length = 3 * n)
    (hlast : occPos w₁ ⟨n - 2, by omega⟩ 2 = 3 * n - 1) (pre : Fin n → ℕ → List (Fin n)) :
    ∃ (k : ℕ) (hk : k < (twoRow w₁ pre).length), (twoRow w₁ pre)[k]'hk = (1, ⟨n - 2, by omega⟩) ∧
      ∀ (q : Fin n) (a : ℕ), a < 3 → occPos (twoRow w₁ pre) (0, q) a < k := by
  have hc2 : 2 < w₁.count ⟨n - 2, by omega⟩ := by rw [hcnt1]; omega
  have hsplit := occFlatMap_split_occPos hc2 (mkTwoRowStep pre); dsimp only at hsplit
  have hdrop : w₁.drop (occPos w₁ ⟨n - 2, by omega⟩ 2 + 1) = [] := by
    rw [List.drop_eq_nil_iff, hlast, hlen1]; omega
  set init := twoRow (w₁.take (occPos w₁ ⟨n - 2, by omega⟩ 2)) pre ++
    (pre ⟨n - 2, by omega⟩ 2).map (Prod.mk 1) ++ [(0, ⟨n - 2, by omega⟩)]
  have hw2_end : twoRow w₁ pre = init ++ (1, ⟨n - 2, by omega⟩) :: [] := by
    rw [twoRow, hsplit, hdrop, mkTwoRowStep]
    simp [init, twoRow, cylPost, hn, occFlatMapGo, List.append_assoc]
  obtain ⟨hk, hget⟩ := getElem_of_eq_append_cons hw2_end
  refine ⟨init.length, hk, hget, fun q a ha ↦ ?_⟩
  have ha' : a < (twoRow w₁ pre).count (0, q) := by
    rw [← count_rowSubword, rowSubword_zero_twoRow, hcnt1]; exact ha
  have : (twoRow w₁ pre).length = init.length + 1 := by simp [hw2_end]
  have hlt := occPos_lt_length_iff.mpr ha'; exact lt_of_le_of_ne (by omega) fun heq ↦ by
    cases (getElem_occPos ha').symm.trans ((getElem_eq_of_eq_idx heq hlt hk).trans hget)
private lemma lt_count_take_of_occPos_lt {α : Type*} [DecidableEq α] {w : List α} {x : α}
    {a p : ℕ} (hp : p ≤ w.length) (hlt : occPos w x a < p) : a < (w.take p).count x := by
  by_contra hge; have hpos : (w.take p).length ≤ occPos (w.take p ++ w.drop p) x a := by
    rw [occPos_append_right (by omega)]; omega
  rw [List.take_append_drop, List.length_take_of_le hp] at hpos; omega
private lemma occPos_zero_lt_take_length {n : ℕ} {w₁ : List (Fin n)}
    (pre : Fin n → ℕ → List (Fin n)) {q : Fin n} {a p : ℕ} (hp_le : p ≤ w₁.length)
    (hlt_p : occPos w₁ q a < p) :
    occPos (twoRow w₁ pre) (0, q) a < (twoRow (w₁.take p) pre).length := by
  have hU_cnt : a < (twoRow (w₁.take p) pre).count (0, q) := by
    rw [← count_rowSubword, rowSubword_zero_twoRow]; exact lt_count_take_of_occPos_lt hp_le hlt_p
  conv_lhs => rw [← List.take_append_drop p w₁]
  rw [twoRow, occFlatMap_append, occPos_append_left hU_cnt]; exact occPos_lt_length_iff.mpr hU_cnt
private lemma isHostedAt_occPos_iff {n : ℕ} {w₁ : List (Fin n)} (hcnt1 : ∀ q, w₁.count q = 3)
    {pre : Fin n → ℕ → List (Fin n)} (hcnt2 : ∀ i, (twoRow w₁ pre).count (1, i) = 3)
    {i q₀ : Fin n} {b c₀ : ℕ} (hb : b < 3) (hhost : IsHostedAt w₁ pre i b q₀ c₀)
    (q : Fin n) (a : ℕ) (ha : a < 3) :
    (occPos (twoRow w₁ pre) (0, q) a < occPos (twoRow w₁ pre) (1, i) b ↔
      occPos w₁ q a < occPos w₁ q₀ c₀) ∧
    (occPos (twoRow w₁ pre) (1, i) b < occPos (twoRow w₁ pre) (0, q) a ↔
      occPos w₁ q₀ c₀ ≤ occPos w₁ q a) := by
  obtain ⟨_, hUle, hklt⟩ := hhost; have hrow0 := rowSubword_zero_twoRow w₁ pre
  have hmain : occPos (twoRow w₁ pre) (0, q) a < occPos (twoRow w₁ pre) (1, i) b ↔
      occPos w₁ q a < occPos w₁ q₀ c₀ := ⟨fun hlt ↦ by simpa [hrow0] using
        (occPos_rowSubword_lt_iff (w := twoRow w₁ pre) (r := 0)).mpr (Nat.lt_trans hlt hklt),
     fun hp ↦ Nat.lt_of_lt_of_le
        (occPos_zero_lt_take_length pre (occPos_le_length w₁ q₀ c₀) hp) hUle⟩
  have hne_pos : occPos (twoRow w₁ pre) (0, q) a ≠ occPos (twoRow w₁ pre) (1, i) b := fun heq ↦ by
    have ha' : a < (twoRow w₁ pre).count (0, q) := by
      rw [← count_rowSubword, hrow0, hcnt1]; exact ha
    have hb' : b < (twoRow w₁ pre).count (1, i) := by rw [hcnt2]; exact hb
    cases (getElem_occPos ha').symm.trans ((getElem_eq_of_eq_idx heq
      (occPos_lt_length_iff.mpr ha') (occPos_lt_length_iff.mpr hb')).trans (getElem_occPos hb'))
  exact ⟨hmain, ⟨fun hlt ↦ Nat.le_of_not_lt fun h ↦ absurd (hmain.mpr h) (by omega),
    fun hle ↦ Nat.lt_of_le_of_ne (Nat.le_of_not_lt fun h ↦ absurd (hmain.mp h) (by omega))
      hne_pos.symm⟩⟩
private lemma hosts_of_three_pre {n : ℕ} {w₁ : List (Fin n)} (hcnt1 : ∀ q, w₁.count q = 3)
    {pre : Fin n → ℕ → List (Fin n)} {i q₀ q₁ q₂ : Fin n} {c₀ c₁ c₂ : ℕ}
    (hcnt2 : (twoRow w₁ pre).count (1, i) = 3) (hc0 : c₀ < 3) (hc1 : c₁ < 3) (hc2 : c₂ < 3)
    (hm0 : i ∈ pre q₀ c₀) (hm1 : i ∈ pre q₁ c₁) (hm2 : i ∈ pre q₂ c₂)
    (hp01 : occPos w₁ q₀ c₀ < occPos w₁ q₁ c₁) (hp12 : occPos w₁ q₁ c₁ < occPos w₁ q₂ c₂) :
    IsHostedAt w₁ pre i 0 q₀ c₀ ∧ IsHostedAt w₁ pre i 1 q₁ c₁ ∧ IsHostedAt w₁ pre i 2 q₂ c₂ := by
  obtain ⟨k₀, _, hx0, hU0, hk0_lt⟩ := exists_pre_index hcnt1 pre hc0 hm0
  obtain ⟨k₁, _, hx1, hU1, hk1_lt⟩ := exists_pre_index hcnt1 pre hc1 hm1
  obtain ⟨k₂, hk2_len, hx2, hU2, hk2_lt⟩ := exists_pre_index hcnt1 pre hc2 hm2
  have hk01 := Nat.lt_of_lt_of_le (Nat.lt_trans hk0_lt (occPos_zero_lt_take_length pre
    (occPos_le_length w₁ q₁ c₁) hp01)) hU1; have hk12 := Nat.lt_of_lt_of_le (Nat.lt_trans hk1_lt
    (occPos_zero_lt_take_length pre (occPos_le_length w₁ q₂ c₂) hp12)) hU2
  obtain ⟨ho0, ho1, ho2⟩ := occPos_of_three_getElem hcnt2 hk01 hk12 hk2_len hx0 hx1 hx2
  exact ⟨⟨hc0, ho0 ▸ hU0, ho0 ▸ hk0_lt⟩, ⟨hc1, ho1 ▸ hU1, ho1 ▸ hk1_lt⟩,
    ⟨hc2, ho2 ▸ hU2, ho2 ▸ hk2_lt⟩⟩
private lemma hosts_of_two_pre_last {n : ℕ} (hn : 4 ≤ n) {w₁ : List (Fin n)}
    (hcnt1 : ∀ q, w₁.count q = 3) (hlen1 : w₁.length = 3 * n)
    (hlast : occPos w₁ ⟨n - 2, by omega⟩ 2 = 3 * n - 1) {pre : Fin n → ℕ → List (Fin n)}
    {q₀ q₁ : Fin n} {c₀ c₁ : ℕ} (hcnt2 : (twoRow w₁ pre).count (1, ⟨n - 2, by omega⟩) = 3)
    (hc0 : c₀ < 3) (hc1 : c₁ < 3) (hm0 : (⟨n - 2, by omega⟩ : Fin n) ∈ pre q₀ c₀)
    (hm1 : (⟨n - 2, by omega⟩ : Fin n) ∈ pre q₁ c₁) (hp01 : occPos w₁ q₀ c₀ < occPos w₁ q₁ c₁) :
    IsHostedAt w₁ pre ⟨n - 2, by omega⟩ 0 q₀ c₀ ∧ IsHostedAt w₁ pre ⟨n - 2, by omega⟩ 1 q₁ c₁ ∧
      ∀ (q : Fin n) (a : ℕ), a < 3 → occPos (twoRow w₁ pre) (0, q) a <
        occPos (twoRow w₁ pre) (1, ⟨n - 2, by omega⟩) 2 := by
  obtain ⟨k₀, _, hx0, hU0, hk0_lt⟩ := exists_pre_index hcnt1 pre hc0 hm0
  obtain ⟨k₁, _, hx1, hU1, hk1_lt⟩ := exists_pre_index hcnt1 pre hc1 hm1
  obtain ⟨k₂, hk2_len, hx2, hall2⟩ := exists_last_post_index hn hcnt1 hlen1 hlast pre
  have hk01 := Nat.lt_of_lt_of_le (Nat.lt_trans hk0_lt (occPos_zero_lt_take_length pre
    (occPos_le_length w₁ q₁ c₁) hp01)) hU1; have hk12 := Nat.lt_trans hk1_lt (hall2 q₁ c₁ hc1)
  obtain ⟨ho0, ho1, ho2⟩ := occPos_of_three_getElem hcnt2 hk01 hk12 hk2_len hx0 hx1 hx2
  exact ⟨⟨hc0, ho0 ▸ hU0, ho0 ▸ hk0_lt⟩, ⟨hc1, ho1 ▸ hU1, ho1 ▸ hk1_lt⟩,
    fun q a ha ↦ ho2 ▸ hall2 q a ha⟩

/-! ### Even and Odd Two-Row Substitution Words and Adjacent-Row Alternation -/

private def evenPre (n : ℕ) (j : Fin n) (occ : ℕ) : List (Fin n) :=
  if hn : 4 ≤ n then if occ = 1 then [j] else if occ = 2 then
      if j.val = 0 then [⟨0, by omega⟩, ⟨n - 1, by omega⟩]
      else if j.val ≤ n - 3 then [j, ⟨j.val - 1, by omega⟩] else if j.val = n - 1 then
        [⟨n - 2, by omega⟩, ⟨n - 3, by omega⟩] else [⟨n - 1, by omega⟩]
    else [] else []
private def oddPre (n : ℕ) (j : Fin n) (occ : ℕ) : List (Fin n) :=
  if hn : 4 ≤ n then if occ = 1 then if j.val = 0 then [⟨0, by omega⟩] else if j.val = n - 1
        then [⟨n - 1, by omega⟩] else [j, ⟨j.val - 1, by omega⟩] else if occ = 2 then
      if j.val = n - 1 then [⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩, ⟨0, by omega⟩]
      else if j.val = n - 2 then (List.range (n - 3)).flatMap
        (fun d ↦ if hd : d + 1 < n then [⟨d + 1, hd⟩] else []) ++ [⟨n - 1, by omega⟩]
      else [] else [] else []
private def twoRowEvenWord (n : ℕ) : List (Fin 2 × Fin n) := twoRow (oddCycleWord n) (evenPre n)
private def twoRowOddWord (n : ℕ) : List (Fin 2 × Fin n) := twoRow (evenCycleWord n) (oddPre n)
private lemma fin_mk_ne (n a b : ℕ) (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ := by simp [Fin.ext_iff, hab]
private lemma even_oneDim_eq {n : ℕ} (hn : 4 ≤ n) :
    occFlatMap (oddCycleWord n) (fun j c ↦ evenPre n j c ++ cylPost n j c) = evenCycleWord n := by
  set g : Fin n → ℕ → List (Fin n) := fun j c ↦ evenPre n j c ++ cylPost n j c
  have hg0 (j) : g j 0 = [] := by simp [g, evenPre, cylPost, hn]
  have hg1 (j) : g j 1 = [j] := by simp [g, evenPre, cylPost, hn]
  have hinter : ∀ {m : ℕ}, m ≤ n - 2 →
      occFlatMap (interleavePrefix n hn m) g = permPrefix n m := by
    intro m; induction m with
    | zero => intro _; simp [interleavePrefix, permPrefix, occFlatMapGo, hg0,
        fin_mk_ne n (n - 1) 0 (by omega) (by omega) (by omega)]
    | succ m ih =>
      intro hm
      have hc := count_interleavePrefix hn (⟨m, by omega⟩ : Fin n) (m := m) (by omega)
      have hc1 := count_interleavePrefix hn (⟨m + 1, by omega⟩ : Fin n) (m := m) (by omega)
      rw [interleavePrefix_succ hn hm, permPrefix_succ hm, occFlatMap_append, ih (by omega)]
      simp [occFlatMapGo, hc, hc1, show ¬ (m + 1 < m) by omega, show m + 1 ≠ n - 1 by omega,
        fin_mk_ne n m (m + 1) (by omega) (by omega) (by omega), hg0, hg1]
  have hpartA : occFlatMap (cycleInterleaveBlock n hn) g = cyclePermBlock n hn := by
    rw [cycleInterleaveBlock, cyclePermBlock, occFlatMap_append, hinter le_rfl]
    have hc1 := count_interleavePrefix hn (⟨n - 1, by omega⟩ : Fin n) le_rfl
    have hc2 := count_interleavePrefix hn (⟨n - 2, by omega⟩ : Fin n) le_rfl
    simp [occFlatMapGo, hc1, hc2, show ¬ (n - 1 < n - 2) by omega,
      fin_mk_ne n (n - 2) (n - 1) (by omega) (by omega) (by omega), hg1]
  have hperm : ∀ {m : ℕ}, 1 ≤ m → m ≤ n - 2 →
      (permPrefix n m).flatMap (fun j ↦ g j 2) = interleavePrefix n hn (m - 1) := by
    intro m hm1; induction m with
    | zero => omega
    | succ m ih =>
      intro hm; rcases (by omega : m = 0 ∨ 1 ≤ m) with rfl | hpos
      · rw [permPrefix_succ hm]
        simp [permPrefix, interleavePrefix, g, evenPre, cylPost, hn, show 0 ≠ n - 2 by omega]
      · rw [permPrefix_succ hm, List.flatMap_append, ih hpos (by omega),
          show m + 1 - 1 = (m - 1) + 1 by omega, interleavePrefix_succ hn (by omega)]; congr 1
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, g, evenPre, cylPost, hn,
          ↓reduceDIte, ↓reduceIte, true_and]; split_ifs <;> try (exfalso; omega)
        simp [Fin.ext_iff]; omega
  have hpartB : occFlatMapGo g (cyclePermBlock n hn) (fun _ ↦ 2) = cycleInterleaveBlock n hn := by
    rw [occFlatMapGo_eq_flatMap_of_count_le_one g _ _ (fun x _ ↦ by rw [count_cyclePermBlock hn]),
      cyclePermBlock, List.flatMap_append, hperm (by omega) le_rfl,
      show n - 2 - 1 = n - 3 by omega]
    have hsucc := interleavePrefix_succ hn (m := n - 3) (by omega)
    simp only [show n - 3 + 1 = n - 2 by omega] at hsucc
    have hg_n1 : g ⟨n - 1, by omega⟩ 2 = [⟨n - 2, by omega⟩, ⟨n - 3, by omega⟩] := by
      simp [g, evenPre, cylPost, hn, show (2 : ℕ) ≠ 1 by omega, show n - 1 ≠ 0 by omega,
        show ¬ (n - 1 ≤ n - 3) by omega, show n - 1 ≠ n - 2 by omega]
    have hg_n2 : g ⟨n - 2, by omega⟩ 2 = [⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩] := by
      simp [g, evenPre, cylPost, hn, show (2 : ℕ) ≠ 1 by omega, show n - 2 ≠ 0 by omega,
        show ¬ (n - 2 ≤ n - 3) by omega, show n - 2 ≠ n - 1 by omega]
    rw [cycleInterleaveBlock, hsucc, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hg_n1, hg_n2]; simp [List.append_assoc]
  rw [oddCycleWord_eq_blocks hn, evenCycleWord_eq_blocks hn, occFlatMap_append, hpartA,
    occFlatMapGo_congr_cnt g _ (cnt₂ := fun _ ↦ 2) (fun x _ ↦ count_cycleInterleaveBlock hn x),
    hpartB]
private lemma odd_oneDim_eq {n : ℕ} (hn : 4 ≤ n) :
    occFlatMap (evenCycleWord n) (fun j c ↦ oddPre n j c ++ cylPost n j c) = oddCycleWord n := by
  set g : Fin n → ℕ → List (Fin n) := fun j c ↦ oddPre n j c ++ cylPost n j c
  have hg0 (j) : g j 0 = [] := by simp [g, oddPre, cylPost, hn]
  have hpartA : occFlatMap (cyclePermBlock n hn) g = [] := by
    rw [occFlatMap, occFlatMapGo_eq_flatMap_of_count_le_one g _ _
      (fun x _ ↦ by rw [count_cyclePermBlock hn])]; simp [hg0]
  have hinter : ∀ {m : ℕ}, m ≤ n - 2 →
      occFlatMapGo g (interleavePrefix n hn m) (fun _ ↦ 1) = interleavePrefix n hn m := by
    intro m; induction m with
    | zero => intro _; simp [interleavePrefix, occFlatMapGo, g, oddPre, cylPost, hn,
        show 0 ≠ n - 2 by omega, show n - 1 ≠ 0 by omega, show n - 1 ≠ n - 2 by omega,
        fin_mk_ne n (n - 1) 0 (by omega) (by omega) (by omega)]
    | succ m ih =>
      intro hm; rw [interleavePrefix_succ hn hm, occFlatMapGo_append, ih (by omega)]
      have hc1 : (interleavePrefix n hn m).count ⟨m + 1, by omega⟩ = 0 := by
        rw [count_interleavePrefix hn _ (by omega)]; dsimp only; split_ifs <;> omega
      have hc2 : (interleavePrefix n hn m).count ⟨m, by omega⟩ = 1 := by
        rw [count_interleavePrefix hn _ (by omega)]; dsimp only; split_ifs <;> omega
      simp only [occFlatMapGo, hc1, hc2, fin_mk_ne n m (m + 1) (by omega) (by omega) (by omega),
        ↓reduceIte, List.append_nil]; congr 1
      simp [g, oddPre, cylPost, hn, show m + 1 ≠ n - 1 by omega, show (2 : ℕ) ≠ 1 by omega,
        show m ≠ n - 1 by omega, show m ≠ n - 2 by omega]
  have hshift : ∀ k : ℕ, k ≤ n - 3 → (⟨0, by omega⟩ : Fin n) :: (List.range k).flatMap
      (fun d ↦ if hd : d + 1 < n then [⟨d + 1, hd⟩] else []) = permPrefix n (k + 1) := by
    intro k; induction k with
    | zero => intro _; simp [permPrefix, show 0 < n by omega]
    | succ k ih =>
      intro hk; rw [List.range_succ, List.flatMap_append, ← List.cons_append, ih (by omega),
        permPrefix_succ (m := k + 1) (by omega), List.flatMap_cons, List.flatMap_nil,
        List.append_nil]; split_ifs <;> [rfl; omega]
  have hpartB : occFlatMapGo g (cycleInterleaveBlock n hn) (fun _ ↦ 1) =
      cycleInterleaveBlock n hn ++ cyclePermBlock n hn := by
    rw [cycleInterleaveBlock, occFlatMapGo_append, hinter le_rfl]
    have hc1 : (interleavePrefix n hn (n - 2)).count ⟨n - 1, by omega⟩ = 1 := by
      rw [count_interleavePrefix hn _ le_rfl]; dsimp only; split_ifs <;> omega
    have hc2 : (interleavePrefix n hn (n - 2)).count ⟨n - 2, by omega⟩ = 1 := by
      rw [count_interleavePrefix hn _ le_rfl]; dsimp only; split_ifs <;> omega
    simp only [occFlatMapGo, hc1, hc2,
      fin_mk_ne n (n - 2) (n - 1) (by omega) (by omega) (by omega), ↓reduceIte, List.append_nil]
    have hg_n1 : g ⟨n - 1, by omega⟩ 2 =
        [⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩, ⟨0, by omega⟩] := by
      simp [g, oddPre, cylPost, hn, show (2 : ℕ) ≠ 1 by omega, show n - 1 ≠ n - 2 by omega]
    have hg_n2 : g ⟨n - 2, by omega⟩ 2 = (List.range (n - 3)).flatMap
        (fun d ↦ if hd : d + 1 < n then [⟨d + 1, hd⟩] else []) ++
        [⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩] := by
      simp only [g, oddPre, cylPost, hn, ↓reduceDIte, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte,
        show n - 2 ≠ n - 1 by omega, and_self, List.append_assoc, List.singleton_append]
    have hperm_eq : permPrefix n (n - 2) = (⟨0, by omega⟩ : Fin n) :: (List.range (n - 3)).flatMap
        (fun d ↦ if hd : d + 1 < n then [⟨d + 1, hd⟩] else []) := by
      rw [show n - 2 = (n - 3) + 1 by omega, ← hshift (n - 3) le_rfl]
    rw [hg_n1, hg_n2, cyclePermBlock, hperm_eq]; simp [List.append_assoc]
  rw [evenCycleWord_eq_blocks hn, oddCycleWord_eq_blocks hn, occFlatMap_append, hpartA,
    List.nil_append, occFlatMapGo_congr_cnt g _ (cnt₂ := fun _ ↦ 1)
    (fun x _ ↦ count_cyclePermBlock hn x), hpartB]
private lemma count_twoRow {n : ℕ} {w₁ : List (Fin n)} {pre : Fin n → ℕ → List (Fin n)}
    (h0 : ∀ c, w₁.count c = 3) (h1 : ∀ c, (rowSubword (twoRow w₁ pre) 1).count c = 3)
    (u : Fin 2 × Fin n) : (twoRow w₁ pre).count u = 3 := by
  rcases u with ⟨⟨rv, _⟩, c⟩; rcases (by omega : rv = 0 ∨ rv = 1) with rfl | rfl
  · exact (count_rowSubword _ 0 c).symm.trans (by rw [rowSubword_zero_twoRow, h0])
  · exact (count_rowSubword _ 1 c).symm.trans (h1 c)
private lemma count_twoRowEvenWord {n : ℕ} (hn : 4 ≤ n) (u : Fin 2 × Fin n) :
    (twoRowEvenWord n).count u = 3 := count_twoRow (count_oddCycleWord hn)
  (fun c ↦ by rw [rowSubword_one_twoRow, even_oneDim_eq hn, count_evenCycleWord hn]) u
private lemma count_twoRowOddWord {n : ℕ} (hn : 4 ≤ n) (u : Fin 2 × Fin n) :
    (twoRowOddWord n).count u = 3 := count_twoRow (count_evenCycleWord hn)
  (fun c ↦ by rw [rowSubword_one_twoRow, odd_oneDim_eq hn, count_oddCycleWord hn]) u
private def evenHost1 {n : ℕ} (hn : 4 ≤ n) (i : Fin n) : Fin n := if i.val = n - 1 then
  ⟨0, by omega⟩ else if i.val = n - 2 then ⟨n - 1, by omega⟩ else i
private lemma val_evenHost1 {n : ℕ} (hn : 4 ≤ n) (i : Fin n) : (evenHost1 hn i).val =
    if i.val = n - 1 then 0 else if i.val = n - 2 then n - 1 else i.val := by
  simp only [evenHost1]; split_ifs <;> rfl
private def evenHost2 {n : ℕ} (hn : 4 ≤ n) (i : Fin n) : Fin n := if h : i.val ≤ n - 4 then
    ⟨i.val + 1, by omega⟩ else if i.val = n - 3 then ⟨n - 1, by omega⟩ else ⟨n - 2, by omega⟩
private lemma val_evenHost2 {n : ℕ} (hn : 4 ≤ n) (i : Fin n) : (evenHost2 hn i).val =
    if i.val ≤ n - 4 then i.val + 1 else if i.val = n - 3 then n - 1 else n - 2 := by
  simp only [evenHost2]; split_ifs <;> rfl
private lemma even_hosts {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    IsHostedAt (oddCycleWord n) (evenPre n) i 0 i 1 ∧
      IsHostedAt (oddCycleWord n) (evenPre n) i 1 (evenHost1 hn i) 2 ∧
      (if i.val = n - 2 then ∀ (q : Fin n) (a : ℕ), a < 3 →
          occPos (twoRowEvenWord n) (0, q) a < occPos (twoRowEvenWord n) (1, i) 2
      else IsHostedAt (oddCycleWord n) (evenPre n) i 2 (evenHost2 hn i) 2) := by
  have := i.isLt; have hm0 : i ∈ evenPre n i 1 := by simp [evenPre, hn]
  have hm1 : i ∈ evenPre n (evenHost1 hn i) 2 := by
    simp only [evenHost1, evenPre, hn, ↓reduceDIte, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  have hp01 := oddCycleWord_prop_three hn (evenHost1 hn i) i; by_cases hi_n2 : i.val = n - 2
  · have hi_eq : i = ⟨n - 2, by omega⟩ := Fin.ext hi_n2; rw [hi_eq] at hm0 hm1 hp01 ⊢
    simpa [twoRowEvenWord] using hosts_of_two_pre_last hn (count_oddCycleWord hn)
      (length_oddCycleWord hn) (by rw [occPos_oddCycleWord_two hn]; split_ifs <;> omega)
      (count_twoRowEvenWord hn _) (by omega) (by omega) hm0 hm1 hp01
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi_n2)]
    have hm2 : i ∈ evenPre n (evenHost2 hn i) 2 := by
      simp only [evenHost2, evenPre, hn, ↓reduceDIte, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
      split_ifs <;> simp_all [Fin.ext_iff] <;> omega
    have hp12 : occPos (oddCycleWord n) (evenHost1 hn i) 2 <
        occPos (oddCycleWord n) (evenHost2 hn i) 2 := by
      rw [occPos_oddCycleWord_two hn, occPos_oddCycleWord_two hn, val_evenHost1, val_evenHost2]
      split_ifs <;> omega
    exact hosts_of_three_pre (count_oddCycleWord hn) (count_twoRowEvenWord hn (1, i))
      (by omega) (by omega) (by omega) hm0 hm1 hm2 hp01 hp12
private def oddHost1Col {n : ℕ} (hn : 4 ≤ n) (i : Fin n) : Fin n :=
  if h : i.val ≤ n - 3 then ⟨i.val + 1, by omega⟩ else ⟨n - 1, by omega⟩
private lemma val_oddHost1Col {n : ℕ} (hn : 4 ≤ n) (i : Fin n) : (oddHost1Col hn i).val =
    if i.val ≤ n - 3 then i.val + 1 else n - 1 := by simp only [oddHost1Col]; split_ifs <;> rfl
private def oddHost1Occ (n : ℕ) (i : Fin n) : ℕ := if i.val ≤ n - 3 then 1 else 2
private def oddHost2 {n : ℕ} (hn : 4 ≤ n) (i : Fin n) : Fin n := if i.val = 0 then
  ⟨n - 1, by omega⟩ else ⟨n - 2, by omega⟩
private lemma val_oddHost2 {n : ℕ} (hn : 4 ≤ n) (i : Fin n) : (oddHost2 hn i).val =
    if i.val = 0 then n - 1 else n - 2 := by simp only [oddHost2]; split_ifs <;> rfl
private lemma occPos_lt_oddHost1 {n : ℕ} (hn : 4 ≤ n) (i : Fin n) : occPos (evenCycleWord n) i 1 <
    occPos (evenCycleWord n) (oddHost1Col hn i) (oddHost1Occ n i) := by
  have := i.isLt; by_cases hle : i.val ≤ n - 3
  · have hcol : oddHost1Col hn i = ⟨i.val + 1, by omega⟩ :=
      Fin.ext (by rw [val_oddHost1Col, ite_eq_left_iff.mpr (fun h ↦ absurd hle h)])
    rw [show oddHost1Occ n i = 1 by simp [oddHost1Occ, hle], hcol, occPos_evenCycleWord_one hn,
      occPos_evenCycleWord_one hn]; have h0 : (⟨i.val + 1, by omega⟩ : Fin n).val ≠ 0 := by simp
    have h1 : (⟨i.val + 1, by omega⟩ : Fin n).val ≠ n - 1 := by simp; omega
    simp only [h0, h1, ↓reduceIte]; split_ifs <;> omega
  · have hcol : oddHost1Col hn i = ⟨n - 1, by omega⟩ :=
      Fin.ext (by rw [val_oddHost1Col, ite_eq_right_iff.mpr (fun h ↦ absurd h hle)])
    rw [show oddHost1Occ n i = 2 by simp [oddHost1Occ, hle], hcol, occPos_evenCycleWord_one hn,
      occPos_evenCycleWord_two hn]; dsimp only; split_ifs <;> omega
private lemma odd_hosts {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    IsHostedAt (evenCycleWord n) (oddPre n) i 0 i 1 ∧
      IsHostedAt (evenCycleWord n) (oddPre n) i 1 (oddHost1Col hn i) (oddHost1Occ n i) ∧
      (if i.val = n - 2 then ∀ (q : Fin n) (a : ℕ), a < 3 →
          occPos (twoRowOddWord n) (0, q) a < occPos (twoRowOddWord n) (1, i) 2
      else IsHostedAt (evenCycleWord n) (oddPre n) i 2 (oddHost2 hn i) 2) := by
  have := i.isLt; have hm0 : i ∈ oddPre n i 1 := by
    simp only [oddPre, hn, ↓reduceDIte, ↓reduceIte]; split_ifs <;> simp [Fin.ext_iff] <;> omega
  have hc1 : oddHost1Occ n i < 3 := by simp only [oddHost1Occ]; split_ifs <;> omega
  have hm1 : i ∈ oddPre n (oddHost1Col hn i) (oddHost1Occ n i) := by
    simp only [oddHost1Col, oddHost1Occ, oddPre, hn, ↓reduceDIte]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  have hp01 := occPos_lt_oddHost1 hn i; by_cases hi_n2 : i.val = n - 2
  · have hi_eq : i = ⟨n - 2, by omega⟩ := Fin.ext hi_n2; rw [hi_eq] at hm0 hc1 hm1 hp01 ⊢
    simpa [twoRowOddWord] using hosts_of_two_pre_last hn (count_evenCycleWord hn)
      (length_evenCycleWord hn) (by rw [occPos_evenCycleWord_two hn]; split_ifs <;> omega)
      (count_twoRowOddWord hn _) (by omega) hc1 hm0 hm1 hp01
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi_n2)]
    have hm2 : i ∈ oddPre n (oddHost2 hn i) 2 := by
      by_cases h0 : i.val = 0
      · simp [oddHost2, oddPre, hn, h0, Fin.ext_iff]
      · simp only [oddHost2, h0, ↓reduceIte, oddPre, hn, ↓reduceDIte, show (2 : ℕ) ≠ 1 by omega,
          show n - 2 ≠ n - 1 by omega]
        rcases (by omega : i.val ≤ n - 3 ∨ i.val = n - 1) with hle | hlast
        · exact List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨i.val - 1,
            List.mem_range.mpr (by omega), by split_ifs <;> simp [Fin.ext_iff] <;> omega⟩))
        · simp [Fin.ext_iff, hlast]
    have hp12 : occPos (evenCycleWord n) (oddHost1Col hn i) (oddHost1Occ n i) <
        occPos (evenCycleWord n) (oddHost2 hn i) 2 := by
      by_cases hle : i.val ≤ n - 3
      · rw [show oddHost1Occ n i = 1 by simp [oddHost1Occ, hle], occPos_evenCycleWord_one hn,
          occPos_evenCycleWord_two hn, val_oddHost1Col, val_oddHost2]; split_ifs <;> omega
      · rw [show oddHost1Occ n i = 2 by simp [oddHost1Occ, hle], occPos_evenCycleWord_two hn,
          occPos_evenCycleWord_two hn, val_oddHost1Col, val_oddHost2]; split_ifs <;> omega
    exact hosts_of_three_pre (count_evenCycleWord hn) (count_twoRowOddWord hn (1, i))
      (by omega) hc1 (by omega) hm0 hm1 hm2 hp01 hp12
private lemma alternatesIn_twoRowEvenWord_iff {n : ℕ} (hn : 4 ≤ n) (q i : Fin n) :
    AlternatesIn (twoRowEvenWord n) (0, q) (1, i) ↔ q = i := by
  have := q.isLt; have := i.isLt; have hne : ((0 : Fin 2), q) ≠ (1, i) := by simp
  obtain ⟨hh0, hh1, hh2⟩ := even_hosts hn i
  let ho {b q₀ c₀} (hb : b < 3) (h : IsHostedAt (oddCycleWord n) (evenPre n) i b q₀ c₀) :=
    isHostedAt_occPos_iff (count_oddCycleWord hn) (fun k ↦ count_twoRowEvenWord hn (1, k)) hb h
  have ho0 := ho (by omega) hh0; have ho1 := ho (by omega) hh1
  have hq1_lt_i1 := (ho1 q 1 (by omega)).1.mpr (oddCycleWord_prop_three hn _ q)
  rw [alternatesIn_iff_occPos_three (count_twoRowEvenWord hn _) (count_twoRowEvenWord hn _)]
  refine ⟨?_, fun hqi ↦ ?_⟩
  · rintro ⟨_, ⟨_, hi0_q1, _, hi1_q2, hq2_i2⟩ | ⟨_, _, hbad, _⟩⟩
    · have hle0 := (ho0 q 1 (by omega)).2.mp hi0_q1
      rw [occPos_oddCycleWord_one hn, occPos_oddCycleWord_one hn] at hle0
      by_cases hi_n2 : i.val = n - 2
      · split_ifs at hle0 <;> exact Fin.ext (by omega)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi_n2)] at hh2
        have hle1 := (ho1 q 2 (by omega)).2.mp hi1_q2
        have hlt2 := (ho (by omega) hh2 q 2 (by omega)).1.mp hq2_i2
        rw [occPos_oddCycleWord_two hn, occPos_oddCycleWord_two hn, val_evenHost1] at hle1
        rw [occPos_oddCycleWord_two hn, occPos_oddCycleWord_two hn, val_evenHost2] at hlt2
        split_ifs at hle0 hle1 hlt2 <;> exact Fin.ext (by omega)
    · exact absurd hbad (not_lt_of_gt hq1_lt_i1)
  · subst hqi; have hi1_lt_q2 := (ho1 q 2 (by omega)).2.mpr (by
      rw [occPos_oddCycleWord_two hn, occPos_oddCycleWord_two hn, val_evenHost1]
      split_ifs <;> omega)
    refine ⟨hne, Or.inl ⟨(ho0 q 0 (by omega)).1.mpr (occPos_strictMono (by omega)
        (by rw [count_oddCycleWord hn]; omega)), (ho0 q 1 (by omega)).2.mpr le_rfl, hq1_lt_i1,
      hi1_lt_q2, ?_⟩⟩; by_cases hq_n2 : q.val = n - 2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq_n2 h)] at hh2; exact hh2 q 2 (by omega)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq_n2)] at hh2; refine (ho (by omega) hh2 q 2
        (by omega)).1.mpr (by
          rw [occPos_oddCycleWord_two hn, occPos_oddCycleWord_two hn, val_evenHost2]
          split_ifs <;> omega)
private lemma alternatesIn_twoRowOddWord_iff {n : ℕ} (hn : 4 ≤ n) (q i : Fin n) :
    AlternatesIn (twoRowOddWord n) (0, q) (1, i) ↔ q = i := by
  have := q.isLt; have := i.isLt; have hne : ((0 : Fin 2), q) ≠ (1, i) := by simp
  obtain ⟨hh0, hh1, hh2⟩ := odd_hosts hn i
  let ho {b q₀ c₀} (hb : b < 3) (h : IsHostedAt (evenCycleWord n) (oddPre n) i b q₀ c₀) :=
    isHostedAt_occPos_iff (count_evenCycleWord hn) (fun k ↦ count_twoRowOddWord hn (1, k)) hb h
  have ho0 := ho (by omega) hh0; have ho1 := ho (by omega) hh1
  have hq0_lt_i0 := (ho0 q 0 (by omega)).1.mpr (evenCycleWord_prop_three hn i q)
  rw [alternatesIn_iff_occPos_three (count_twoRowOddWord hn _) (count_twoRowOddWord hn _)]
  refine ⟨?_, fun hqi ↦ ?_⟩
  · rintro ⟨_, ⟨_, hi0_q1, hq1_i1, hi1_q2, hq2_i2⟩ | ⟨hbad, _⟩⟩
    · have hle0 := (ho0 q 1 (by omega)).2.mp hi0_q1
      rw [occPos_evenCycleWord_one hn, occPos_evenCycleWord_one hn] at hle0
      by_cases hi_n2 : i.val = n - 2
      · split_ifs at hle0 <;> exact Fin.ext (by omega)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi_n2)] at hh2
        have hlt1 := (ho1 q 1 (by omega)).1.mp hq1_i1
        have hle1 := (ho1 q 2 (by omega)).2.mp hi1_q2
        have hlt2 := (ho (by omega) hh2 q 2 (by omega)).1.mp hq2_i2
        rw [occPos_evenCycleWord_two hn, occPos_evenCycleWord_two hn, val_oddHost2] at hlt2
        by_cases hle : i.val ≤ n - 3
        · rw [show oddHost1Occ n i = 1 by simp [oddHost1Occ, hle], occPos_evenCycleWord_one hn,
            occPos_evenCycleWord_one hn, val_oddHost1Col] at hlt1
          split_ifs at hle0 hlt1 hlt2 <;> exact Fin.ext (by omega)
        · rw [show oddHost1Occ n i = 2 by simp [oddHost1Occ, hle], occPos_evenCycleWord_two hn,
            occPos_evenCycleWord_two hn, val_oddHost1Col] at hle1
          split_ifs at hle0 hle1 hlt2 <;> exact Fin.ext (by omega)
    · exact absurd hbad (not_lt_of_gt hq0_lt_i0)
  · subst hqi; refine ⟨hne, Or.inl ⟨hq0_lt_i0, (ho0 q 1 (by omega)).2.mpr le_rfl,
      (ho1 q 1 (by omega)).1.mpr (occPos_lt_oddHost1 hn q), (ho1 q 2 (by omega)).2.mpr ?_, ?_⟩⟩
    · by_cases hle : q.val ≤ n - 3
      · rw [show oddHost1Occ n q = 1 by simp [oddHost1Occ, hle], occPos_evenCycleWord_one hn,
          occPos_evenCycleWord_two hn, val_oddHost1Col]; split_ifs <;> omega
      · rw [show oddHost1Occ n q = 2 by simp [oddHost1Occ, hle], occPos_evenCycleWord_two hn,
          occPos_evenCycleWord_two hn, val_oddHost1Col]; split_ifs <;> omega
    · by_cases hq_n2 : q.val = n - 2
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq_n2 h)] at hh2; exact hh2 q 2 (by omega)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq_n2)] at hh2; refine (ho (by omega) hh2 q 2
          (by omega)).1.mpr (by
            rw [occPos_evenCycleWord_two hn, occPos_evenCycleWord_two hn, val_oddHost2]
            split_ifs <;> omega)

/-! ### Recursive Parity-Alternating Cylindric Word and 3-Representability -/

private def cylStep (k n : ℕ) (u : Fin (k + 1) × Fin n) (occ : ℕ) : List (Fin (k + 2) × Fin n) :=
  let pre := if (k + 2) % 2 = 0 then evenPre n else oddPre n
  if u.1 = Fin.last k then (pre u.2 occ).map (Prod.mk (Fin.last (k + 1))) ++
    [(u.1.castSucc, u.2)] ++ (cylPost n u.2 occ).map (Prod.mk (Fin.last (k + 1)))
  else [(u.1.castSucc, u.2)]

/-- Recursive 3-uniform word over $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$ representing the
cylindric grid graph $\mathrm{CGr}_{m,n}$ for $m \ge 1$ and $n \ge 4$. -/
def cylGenWord : (m n : ℕ) → List (Fin m × Fin n)
  | 0, _ => [] | 1, n => (oddCycleWord n).map (Prod.mk 0)
  | k + 2, n => occFlatMap (cylGenWord (k + 1) n) (cylStep k n)

/-- `cylGenWord` on $0$ rows is empty. -/
@[simp] lemma cylGenWord_zero (n : ℕ) : cylGenWord 0 n = [] := by rw [cylGenWord]

/-- `cylGenWord` on $1$ row embeds `oddCycleWord n` into row $0$. -/
@[simp] lemma cylGenWord_one (n : ℕ) : cylGenWord 1 n = (oddCycleWord n).map (Prod.mk 0) := by
  rw [cylGenWord]

private abbrev castRow {k n : ℕ} (u : Fin (k + 1) × Fin n) :
    Fin (k + 2) × Fin n := (u.1.castSucc, u.2)
private lemma castRow_inj {k n : ℕ} : Function.Injective (@castRow k n) := fun _ _ h ↦
  Prod.ext (Fin.castSucc_inj.mp (Prod.mk.inj h).1) (Prod.mk.inj h).2
private lemma filter_lt_occFlatMap (k n : ℕ) (l : List (Fin (k + 1) × Fin n)) :
    (occFlatMap l (cylStep k n)).filter (fun q ↦ decide (q.1.val < k + 1)) = l.map castRow := by
  have hmap (xs : List (Fin n)) : (xs.map (Prod.mk (Fin.last (k + 1)))).filter
      (fun q ↦ decide (q.1.val < k + 1)) = [] := by induction xs <;> simp [*]
  have hcast (u : Fin (k + 1) × Fin n) : [castRow u].filter
      (fun q ↦ decide (q.1.val < k + 1)) = [castRow u] := by
    have := u.1.isLt; simp [castRow, Nat.le_of_lt_succ this]
  have hstep (u occ) : (cylStep k n u occ).filter (fun q ↦ decide (q.1.val < k + 1)) =
      [castRow u] := by
    simp only [cylStep]; split_ifs <;> try exact hcast u
    all_goals rw [List.filter_append, List.filter_append, hmap, hmap]
    all_goals simpa [castRow] using hcast u
  rw [filter_occFlatMap l (cylStep k n) (fun _ ↦ true) _ (by intro _ _ h; cases h),
    List.filter_true]; simp only [hstep, occFlatMapGo_const]
private lemma occPos_castRow_lt_iff {k n : ℕ} (u v : Fin (k + 1) × Fin n) (a b : ℕ) :
    occPos (cylGenWord (k + 2) n) (castRow u) a < occPos (cylGenWord (k + 2) n) (castRow v) b ↔
      occPos (cylGenWord (k + 1) n) u a < occPos (cylGenWord (k + 1) n) v b := by
  rw [← occPos_filter_lt_iff (p := fun q ↦ decide (q.1.val < k + 1)) (by simp [u.1.isLt])
      (by simp [v.1.isLt]), cylGenWord, filter_lt_occFlatMap, occPos_map castRow_inj,
    occPos_map castRow_inj]
private lemma alternatesIn_castRow_iff {k n : ℕ} (u v : Fin (k + 1) × Fin n) :
    AlternatesIn (cylGenWord (k + 2) n) (castRow u) (castRow v) ↔
      AlternatesIn (cylGenWord (k + 1) n) u v := by
  rw [← alternatesIn_filter_iff (p := fun q ↦ decide (q.1.val < k + 1)) (by simp [u.1.isLt])
      (by simp [v.1.isLt]), cylGenWord, filter_lt_occFlatMap, alternatesIn_map_iff castRow_inj]
private lemma filter_eq_map_rowSubword {m n : ℕ} (w : List (Fin m × Fin n)) (r : Fin m) :
    w.filter (fun u ↦ u.1 == r) = (rowSubword w r).map (Prod.mk r) := by
  induction w with | nil => rw [rowSubword_nil]; rfl | cons u us ih =>
    rcases u with ⟨ur, uc⟩; rw [List.filter_cons, rowSubword_cons]; dsimp only
    by_cases h : ur = r <;> [subst h; skip] <;> simp [*, beq_false_of_ne]
private def embedTopTwo (k n : ℕ) (p : Fin 2 × Fin n) : Fin (k + 2) × Fin n :=
  (if p.1 = 0 then (Fin.last k).castSucc else Fin.last (k + 1), p.2)
private lemma embedTopTwo_inj (k n : ℕ) : Function.Injective (embedTopTwo k n) := by
  rintro ⟨⟨r₁, _⟩, c₁⟩ ⟨⟨r₂, _⟩, c₂⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h; dsimp only [embedTopTwo] at h1 h2; subst h2
  rcases (by omega : r₁ = 0 ∨ r₁ = 1) with rfl | rfl <;> rcases (by omega : r₂ = 0 ∨ r₂ = 1)
    with rfl | rfl <;> first | rfl | (exfalso; have hv := congrArg Fin.val h1; simp at hv)
private lemma filter_topTwo_occFlatMap (k n : ℕ) (l : List (Fin (k + 1) × Fin n)) :
    (occFlatMap l (cylStep k n)).filter (fun q ↦ decide (k ≤ q.1.val)) = (twoRow
      (rowSubword l (Fin.last k)) (if k % 2 = 0 then evenPre n else oddPre n)).map
        (embedTopTwo k n) := by
  have hdrop (u : Fin (k + 1) × Fin n) (occ) (hu : (u.1 == Fin.last k) = false) :
      (cylStep k n u occ).filter (fun q ↦ decide (k ≤ q.1.val)) = [] := by
    have hne : u.1 ≠ Fin.last k := beq_eq_false_iff_ne.mp hu
    have hlt : u.1.val < k := by
      have := u.1.isLt; have hne' := Fin.ext_iff.not.mp hne; simp at hne'; omega
    simp [cylStep, hne, show ¬ k ≤ u.1.val by omega]
  have hmod : ((k + 2) % 2 = 0) ↔ (k % 2 = 0) := by omega
  have hmap1 (xs : List (Fin n)) : (xs.map (Prod.mk (Fin.last (k + 1)))).filter
      (fun q ↦ decide (k ≤ q.1.val)) = (xs.map (Prod.mk (1 : Fin 2))).map (embedTopTwo k n) := by
    induction xs <;> simp [embedTopTwo, *]
  rw [twoRow, filter_occFlatMap l (cylStep k n) (fun u ↦ u.1 == Fin.last k) _ hdrop,
    filter_eq_map_rowSubword, occFlatMap_map_injective (fun _ _ h ↦ (Prod.mk.inj h).2),
    map_occFlatMap]; congr 1; funext j occ
  simp only [cylStep, ↓reduceIte, hmod, mkTwoRowStep, List.filter_append, List.map_append, hmap1]
  simp [embedTopTwo]

/-- For $n \ge 4$, row $r$ of `cylGenWord m n` has subword `oddCycleWord n` when $r$ is even and
`evenCycleWord n` when $r$ is odd. -/
theorem rowSubword_cylGenWord : ∀ {m n : ℕ}, 4 ≤ n → ∀ (r : Fin m),
    rowSubword (cylGenWord m n) r = if r.val % 2 = 0 then oddCycleWord n else evenCycleWord n
  | 0, _, _, r => Fin.elim0 r
  | 1, _, _, r => by rw [Subsingleton.elim r 0, cylGenWord_one, rowSubword_map_prodMk_self]; simp
  | k + 2, n, hn, r => by
    rcases (by omega : r.val < k + 1 ∨ r.val = k + 1) with hlt | hlast
    · let r' : Fin (k + 1) := ⟨r.val, hlt⟩
      have hff : (cylGenWord (k + 2) n).filter (·.1 == r) = ((cylGenWord (k + 2) n).filter
          (fun q ↦ decide (q.1.val < k + 1))).filter (·.1 == r) := by
        rw [List.filter_filter]; congr 1; funext q; by_cases hq : q.1 = r <;> simp [hq, hlt]
      rw [rowSubword_def, hff, cylGenWord, filter_lt_occFlatMap, List.filter_map, List.map_map,
        (Fin.ext rfl : r = r'.castSucc), show ((fun q ↦ q.1 == r'.castSucc) ∘ (@castRow k n)) =
          (·.1 == r') by funext x; simp [Fin.castSucc_inj],
        show Prod.snd ∘ (@castRow k n) = Prod.snd from rfl, ← rowSubword_def,
        rowSubword_cylGenWord hn r']; rfl
    · have hr : r = Fin.last (k + 1) := Fin.ext hlast
      have hff : (cylGenWord (k + 2) n).filter (·.1 == r) = ((cylGenWord (k + 2) n).filter
          (fun q ↦ decide (k ≤ q.1.val))).filter (·.1 == r) := by
        rw [List.filter_filter]; congr 1; funext q; by_cases hq : q.1 = r <;> simp [hq, hlast]
      have hpred : ((fun q ↦ q.1 == Fin.last (k + 1)) ∘ embedTopTwo k n) =
          (fun p : Fin 2 × Fin n ↦ p.1 == 1) := by
        funext ⟨⟨rv, _⟩, c⟩; rcases (by omega : rv = 0 ∨ rv = 1) with rfl | rfl
        · change ((embedTopTwo k n (0, c)).1 == Fin.last (k + 1)) = false
          simp [embedTopTwo, Fin.ext_iff]
        · change ((embedTopTwo k n (1, c)).1 == Fin.last (k + 1)) = true; simp [embedTopTwo]
      rw [rowSubword_def, hff, cylGenWord, filter_topTwo_occFlatMap,
        rowSubword_cylGenWord hn (Fin.last k), List.filter_map, hr, hpred, List.map_map,
        show Prod.snd ∘ embedTopTwo k n = Prod.snd by funext _; rfl, ← rowSubword_def]
      by_cases hk : k % 2 = 0
      · simp only [Fin.val_last, hk, show ¬ ((k + 1) % 2 = 0) by omega, ↓reduceIte]
        rw [rowSubword_one_twoRow, even_oneDim_eq hn]
      · simp only [Fin.val_last, hk, show (k + 1) % 2 = 0 by omega, ↓reduceIte]
        rw [rowSubword_one_twoRow, odd_oneDim_eq hn]

/-- Every vertex $u \in \mathrm{Fin}\,m \times \mathrm{Fin}\,n$ appears $3$ times in
`cylGenWord m n` for $n \ge 4$. -/
theorem count_cylGenWord {m n : ℕ} (hn : 4 ≤ n) (u : Fin m × Fin n) :
    (cylGenWord m n).count u = 3 := by
  rw [← count_rowSubword, rowSubword_cylGenWord hn]; split_ifs <;>
    [exact count_oddCycleWord hn u.2; exact count_evenCycleWord hn u.2]

private lemma filter_topTwo_cylGenWord {k n : ℕ} (hn : 4 ≤ n) :
    (cylGenWord (k + 2) n).filter (fun q ↦ decide (k ≤ q.1.val)) =
      (if k % 2 = 0 then twoRowEvenWord n else twoRowOddWord n).map (embedTopTwo k n) := by
  rw [cylGenWord, filter_topTwo_occFlatMap, rowSubword_cylGenWord hn (Fin.last k)]
  by_cases hk : k % 2 = 0 <;> simp [hk, twoRowEvenWord, twoRowOddWord]
private lemma occPos_topTwo_lt_iff {k n : ℕ} (hn : 4 ≤ n) (p₁ p₂ : Fin 2 × Fin n) (a b : ℕ) :
    occPos (cylGenWord (k + 2) n) (embedTopTwo k n p₁) a <
      occPos (cylGenWord (k + 2) n) (embedTopTwo k n p₂) b ↔
    occPos (if k % 2 = 0 then twoRowEvenWord n else twoRowOddWord n) p₁ a <
      occPos (if k % 2 = 0 then twoRowEvenWord n else twoRowOddWord n) p₂ b := by
  have hmem (p : Fin 2 × Fin n) : decide (k ≤ (embedTopTwo k n p).1.val) = true := by
    simp only [embedTopTwo]; split_ifs <;> simp
  rw [← occPos_filter_lt_iff (p := fun q ↦ decide (k ≤ q.1.val)) (hmem p₁) (hmem p₂),
    filter_topTwo_cylGenWord hn, occPos_map (embedTopTwo_inj k n),
    occPos_map (embedTopTwo_inj k n)]
private lemma alternatesIn_topTwo_iff {k n : ℕ} (hn : 4 ≤ n) (p₁ p₂ : Fin 2 × Fin n) :
    AlternatesIn (cylGenWord (k + 2) n) (embedTopTwo k n p₁) (embedTopTwo k n p₂) ↔
    AlternatesIn (if k % 2 = 0 then twoRowEvenWord n else twoRowOddWord n) p₁ p₂ := by
  have hmem (p : Fin 2 × Fin n) : decide (k ≤ (embedTopTwo k n p).1.val) = true := by
    simp only [embedTopTwo]; split_ifs <;> simp
  rw [← alternatesIn_filter_iff (p := fun q ↦ decide (k ≤ q.1.val)) (hmem p₁) (hmem p₂),
    filter_topTwo_cylGenWord hn, alternatesIn_map_iff (embedTopTwo_inj k n)]
private lemma count_filter_of_pos {α : Type*} [DecidableEq α] (l : List α) (Q : α → Bool)
    {x : α} (hx : Q x = true) : (l.filter Q).count x = l.count x := by
  induction l with | nil => rfl | cons a as ih =>
    rw [List.filter_cons]; cases hQa : Q a
    · simp [List.count_cons_of_ne (show a ≠ x from fun h ↦ by simp_all), ih]
    · simp [List.count_cons, ih]
private lemma count_map_of_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {g : α → β} (hg : Function.Injective g) (l : List α) (x : α) :
    (l.map g).count (g x) = l.count x := by
  induction l with | nil => rfl | cons _ _ ih => simp [List.count_cons, hg.eq_iff, ih]
private lemma occPos_castRow_lt_last_of_isHostedAt {k n : ℕ} (hn : 4 ≤ n)
    (u : Fin (k + 1) × Fin n) (a : ℕ) {i q₀ : Fin n} {b c₀ : ℕ}
    (hhost : IsHostedAt (if k % 2 = 0 then oddCycleWord n else evenCycleWord n)
      (if k % 2 = 0 then evenPre n else oddPre n) i b q₀ c₀)
    (hlt : occPos (cylGenWord (k + 1) n) u a <
      occPos (cylGenWord (k + 1) n) (Fin.last k, q₀) c₀) :
    occPos (cylGenWord (k + 2) n) (castRow u) a <
      occPos (cylGenWord (k + 2) n) (Fin.last (k + 1), i) b := by
  obtain ⟨hc0, hU1_le, _⟩ := hhost; set w := cylGenWord (k + 1) n
  set p := occPos w (Fin.last k, q₀) c₀
  have hp_lt : p < w.length := occPos_lt_length_iff.mpr (by rw [count_cylGenWord hn]; exact hc0)
  obtain ⟨_, hwp, htake_cnt⟩ := occPos_eq_iff.mp ⟨hp_lt, rfl⟩
  have hcnt_u : a < (occFlatMap (w.take p) (cylStep k n)).count (castRow u) := by
    rw [← count_filter_of_pos _ (fun q ↦ decide (q.1.val < k + 1)) (by simp [u.1.isLt]),
      filter_lt_occFlatMap, count_map_of_inj castRow_inj]
    exact lt_count_take_of_occPos_lt (le_of_lt hp_lt) hlt
  set w₁ := if k % 2 = 0 then oddCycleWord n else evenCycleWord n
  have hrow_take : rowSubword (w.take p) (Fin.last k) = w₁.take (occPos w₁ q₀ c₀) := by
    have hw_split : w = w.take p ++ (Fin.last k, q₀) :: w.drop (p + 1) :=
      (List.take_append_drop p w).symm.trans (by rw [List.drop_eq_getElem_cons hp_lt, hwp])
    have hw1_split : w₁ = rowSubword (w.take p) (Fin.last k) ++
        q₀ :: rowSubword (w.drop (p + 1)) (Fin.last k) := by
      calc w₁ = rowSubword w (Fin.last k) := (rowSubword_cylGenWord hn (Fin.last k)).symm
        _ = rowSubword (w.take p ++ (Fin.last k, q₀) :: w.drop (p + 1)) (Fin.last k) :=
          by rw [← hw_split]
        _ = _ := by rw [rowSubword_append, rowSubword_cons]; simp
    obtain ⟨hlen1, hget1⟩ := getElem_of_eq_append_cons hw1_split
    have htake1 : w₁.take (rowSubword (w.take p) (Fin.last k)).length =
        rowSubword (w.take p) (Fin.last k) := by rw [hw1_split, List.take_left]
    rw [(occPos_eq_iff.mpr ⟨hlen1, hget1, by rw [htake1, count_rowSubword, htake_cnt]⟩).2, htake1]
  set pre_k := if k % 2 = 0 then evenPre n else oddPre n
  have hcnt_b : (occFlatMap (w.take p) (cylStep k n)).count (Fin.last (k + 1), i) ≤ b := by
    have heq_cnt : (occFlatMap (w.take p) (cylStep k n)).count (Fin.last (k + 1), i) =
        (twoRow (w₁.take (occPos w₁ q₀ c₀)) pre_k).count (1, i) := by
      rw [← count_filter_of_pos _ (fun q ↦ decide (k ≤ q.1.val)) (by simp),
        filter_topTwo_occFlatMap, hrow_take]
      exact count_map_of_inj (embedTopTwo_inj k n) _ (1, i)
    rw [heq_cnt]; by_contra hgt
    have hlt_b : b < (twoRow (w₁.take (occPos w₁ q₀ c₀)) pre_k).count (1, i) := by omega
    have hbad : occPos (twoRow (w₁.take (occPos w₁ q₀ c₀) ++ w₁.drop (occPos w₁ q₀ c₀)) pre_k)
        (1, i) b < (twoRow (w₁.take (occPos w₁ q₀ c₀)) pre_k).length := by
      rw [twoRow, occFlatMap_append, occPos_append_left hlt_b]
      exact occPos_lt_length_iff.mpr hlt_b
    rw [List.take_append_drop] at hbad; omega
  have hw2_split : cylGenWord (k + 2) n = occFlatMap (w.take p) (cylStep k n) ++
      occFlatMapGo (cylStep k n) (w.drop p) (fun y ↦ (w.take p).count y) :=
    (congrArg (occFlatMap · (cylStep k n)) (List.take_append_drop p w).symm).trans
      (occFlatMap_append _ _ _)
  rw [hw2_split, occPos_append_left hcnt_u, occPos_append_right hcnt_b]
  exact Nat.lt_of_lt_of_le (occPos_lt_length_iff.mpr hcnt_u) (Nat.le_add_right _ _)
private lemma occPos_first_zero_le {m n : ℕ} (hn : 4 ≤ n) (r : Fin m) (i : Fin n) :
    occPos (cylGenWord m n) (r, ⟨0, by omega⟩) 0 ≤ occPos (cylGenWord m n) (r, i) 0 := by
  by_contra hgt; have hlt := (occPos_rowSubword_lt_iff (w := cylGenWord m n) (r := r)).mpr
    (Nat.lt_of_not_ge hgt); rw [rowSubword_cylGenWord hn r] at hlt
  split_ifs at hlt <;> [rw [oddCycleWord_prop_one_start hn] at hlt;
    rw [evenCycleWord_prop_one_start hn] at hlt] <;> omega
private lemma prod_castRow_eq {k n : ℕ} {r : Fin (k + 2)} {rv : ℕ} (hrv : rv < k + 1)
    (hr : r.val = rv) (j : Fin n) : (r, j) = castRow (⟨rv, hrv⟩, j) := Prod.ext (Fin.ext hr) rfl
private lemma occPos_row_zero_strictMono :
    ∀ {m n : ℕ} (hn : 4 ≤ n) {r s : Fin m}, r < s →
      occPos (cylGenWord m n) (r, ⟨0, by omega⟩) 0 < occPos (cylGenWord m n) (s, ⟨0, by omega⟩) 0
  | 0, _, _, r, _, _ => Fin.elim0 r | 1, _, _, r, s, hrs => by have : r.val < s.val := hrs; omega
  | k + 2, n, hn, r, s, hrs => by
    have hstep : occPos (cylGenWord (k + 2) n) ((Fin.last k).castSucc, ⟨0, by omega⟩) 0 <
        occPos (cylGenWord (k + 2) n) (Fin.last (k + 1), ⟨0, by omega⟩) 0 := by
      apply (occPos_topTwo_lt_iff (k := k) hn (0, ⟨0, by omega⟩) (1, ⟨0, by omega⟩) 0 0).mpr
      by_cases hk : k % 2 = 0 <;> simp only [hk, ↓reduceIte]
      · exact ((isHostedAt_occPos_iff (count_oddCycleWord hn) (fun x ↦ count_twoRowEvenWord hn
          (1, x)) (by omega) (even_hosts hn ⟨0, by omega⟩).1 ⟨0, by omega⟩ 0 (by omega)).1).mpr
          (occPos_strictMono (by omega) (by rw [count_oddCycleWord hn]; omega))
      · exact ((isHostedAt_occPos_iff (count_evenCycleWord hn) (fun x ↦ count_twoRowOddWord hn
          (1, x)) (by omega) (odd_hosts hn ⟨0, by omega⟩).1 ⟨0, by omega⟩ 0 (by omega)).1).mpr
          (evenCycleWord_prop_three hn _ _)
    have hrs' : r.val < s.val := hrs
    rcases (by omega : s.val < k + 1 ∨ s.val = k + 1) with hslt | hslast
    · rw [prod_castRow_eq (by omega) rfl, prod_castRow_eq hslt rfl]
      exact (occPos_castRow_lt_iff _ _ _ _).mpr (occPos_row_zero_strictMono (m := k + 1) hn hrs')
    · rw [show s = Fin.last (k + 1) from Fin.ext hslast]
      rcases (by omega : r.val = k ∨ r.val < k) with hrk | hrlt
      · rw [show r = (Fin.last k).castSucc from Fin.ext hrk]; exact hstep
      · rw [prod_castRow_eq (by omega) rfl]
        exact Nat.lt_trans ((occPos_castRow_lt_iff _ _ _ _).mpr (occPos_row_zero_strictMono
          (m := k + 1) hn (show (⟨r.val, by omega⟩ : Fin (k + 1)) < Fin.last k from hrlt))) hstep
private lemma occPos_even_row_add_two_exact : ∀ {m n : ℕ} (hn : 4 ≤ n) (r : Fin m),
    r.val % 2 = 0 → ∀ (hr2 : r.val + 2 < m) (j : Fin n), occPos (cylGenWord m n) (r, j) 1 <
      occPos (cylGenWord m n) (⟨r.val + 2, hr2⟩, ⟨0, by omega⟩) 0
  | 0, _, _, r, _, _, _ => Fin.elim0 r | 1, _, _, _, _, _, _ => by omega
  | k + 2, n, hn, r, heven, hr2, j => by
    rcases (by omega : r.val + 2 < k + 1 ∨ r.val + 2 = k + 1) with hlt | heq
    · rw [prod_castRow_eq (by omega) rfl, prod_castRow_eq hlt rfl]
      exact (occPos_castRow_lt_iff _ _ _ _).mpr
        (occPos_even_row_add_two_exact (m := k + 1) hn ⟨r.val, by omega⟩ heven hlt j)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨r.val, by omega⟩
      have hk'_even : k' % 2 = 0 := by omega
      rw [show (r, j) = castRow ((Fin.last k').castSucc, j) from
          Prod.ext (Fin.ext (by simp; omega)) rfl,
        show (⟨r.val + 2, hr2⟩ : Fin (k' + 3)) = Fin.last (k' + 2) from Fin.ext heq]
      refine occPos_castRow_lt_last_of_isHostedAt (k := k' + 1) hn _ 1 (q₀ := ⟨0, by omega⟩)
        (c₀ := 1) (by simp only [show (k' + 1) % 2 ≠ 0 by omega, ↓reduceIte]
                      exact (odd_hosts hn ⟨0, by omega⟩).1) ?_
      change occPos (cylGenWord (k' + 2) n) (embedTopTwo k' n (0, j)) 1 <
        occPos (cylGenWord (k' + 2) n) (embedTopTwo k' n (1, ⟨0, by omega⟩)) 1
      rw [occPos_topTwo_lt_iff hn, ite_eq_left_iff.mpr (fun h ↦ absurd hk'_even h)]
      exact ((isHostedAt_occPos_iff (count_oddCycleWord hn) (fun x ↦ count_twoRowEvenWord hn
        (1, x)) (by omega) (even_hosts hn ⟨0, by omega⟩).2.1 j 1 (by omega)).1).mpr
        (oddCycleWord_prop_three hn _ j)
private lemma occPos_even_row_add_two {m n : ℕ} (hn : 4 ≤ n) {r s : Fin m}
    (heven : r.val % 2 = 0) (hrs : r.val + 2 ≤ s.val) (j i : Fin n) :
    occPos (cylGenWord m n) (r, j) 1 < occPos (cylGenWord m n) (s, i) 0 := by
  have := s.isLt; have hr2 : r.val + 2 < m := by omega
  have hle1 : occPos (cylGenWord m n) (⟨r.val + 2, hr2⟩, ⟨0, by omega⟩) 0 ≤
      occPos (cylGenWord m n) (s, ⟨0, by omega⟩) 0 := by
    rcases (by omega : r.val + 2 = s.val ∨ r.val + 2 < s.val) with heq | hlt
    · rw [show (⟨r.val + 2, hr2⟩ : Fin m) = s from Fin.ext heq]
    · exact le_of_lt (occPos_row_zero_strictMono hn
        (show (⟨r.val + 2, hr2⟩ : Fin m) < s from hlt))
  exact Nat.lt_of_lt_of_le (occPos_even_row_add_two_exact hn r heven hr2 j)
    (le_trans hle1 (occPos_first_zero_le hn s i))
private lemma occPos_odd_succ_n2 :
    ∀ {m n : ℕ} (hn : 4 ≤ n) (r : Fin m), r.val % 2 = 1 → ∀ (hr1 : r.val + 1 < m) (j : Fin n),
      occPos (cylGenWord m n) (r, j) 1 <
        occPos (cylGenWord m n) (⟨r.val + 1, hr1⟩, ⟨n - 2, by omega⟩) 1
  | 0, _, _, r, _, _, _ => Fin.elim0 r | 1, _, _, _, _, hr1, _ => by omega
  | k + 2, n, hn, r, hodd, hr1, j => by
    have := j.isLt; rcases (by omega : r.val + 1 < k + 1 ∨ r.val + 1 = k + 1) with hlt | heq
    · rw [prod_castRow_eq (by omega) rfl, prod_castRow_eq hlt rfl]
      exact (occPos_castRow_lt_iff _ _ _ _).mpr
        (occPos_odd_succ_n2 (m := k + 1) hn ⟨r.val, by omega⟩ hodd hlt j)
    · rw [show (r, j) = embedTopTwo k n (0, j) from
          Prod.ext (Fin.ext (by simp [embedTopTwo]; omega)) rfl,
        show ((⟨r.val + 1, hr1⟩ : Fin (k + 2)), (⟨n - 2, by omega⟩ : Fin n)) =
          embedTopTwo k n (1, ⟨n - 2, by omega⟩) from Prod.ext (Fin.ext heq) rfl,
        occPos_topTwo_lt_iff hn, ite_eq_right_iff.mpr (fun h ↦ by omega)]
      apply ((isHostedAt_occPos_iff (count_evenCycleWord hn) (fun x ↦ count_twoRowOddWord hn
        (1, x)) (by omega) (odd_hosts hn ⟨n - 2, by omega⟩).2.1 j 1 (by omega)).1).mpr
      rw [show oddHost1Occ n ⟨n - 2, by omega⟩ = 2 by simp [oddHost1Occ]; omega,
        occPos_evenCycleWord_one hn, occPos_evenCycleWord_two hn, val_oddHost1Col]
      dsimp only; split_ifs <;> omega
private lemma occPos_odd_row_add_three {m n : ℕ} (hn : 4 ≤ n) {r s : Fin m}
    (hodd : r.val % 2 = 1) (hrs : r.val + 3 ≤ s.val) (j i : Fin n) :
    occPos (cylGenWord m n) (r, j) 1 < occPos (cylGenWord m n) (s, i) 0 := by
  have := s.isLt; exact Nat.lt_trans (occPos_odd_succ_n2 hn r hodd (by omega) j)
    (occPos_even_row_add_two hn (r := ⟨r.val + 1, by omega⟩) (by dsimp only; omega)
      (by dsimp only; omega) _ i)
private lemma cylGenWord_suffix_two : ∀ (k : ℕ) {n : ℕ} (hn : 4 ≤ n),
      ∃ init : List (Fin (k + 2) × Fin n), cylGenWord (k + 2) n = init ++
        [((Fin.last k).castSucc, ⟨n - 2, by omega⟩), (Fin.last (k + 1), ⟨n - 2, by omega⟩)]
  | k, n, hn => by
    have hprev : ∃ init₁ : List (Fin (k + 1) × Fin n),
        cylGenWord (k + 1) n = init₁ ++ [(Fin.last k, ⟨n - 2, by omega⟩)] := by
      cases k with
      | zero => rw [cylGenWord_one, oddCycleWord_eq_blocks hn, cyclePermBlock]
                exact ⟨(cycleInterleaveBlock n hn ++ permPrefix n (n - 2) ++
                  ([⟨n - 1, by omega⟩] : List (Fin n))).map (Prod.mk 0),
                  by simp [List.append_assoc]⟩
      | succ k' => obtain ⟨init₀, h₀⟩ := cylGenWord_suffix_two k' hn
                   exact ⟨init₀ ++ [((Fin.last k').castSucc, ⟨n - 2, by omega⟩)], by simp [h₀]⟩
    obtain ⟨init₁, h₁⟩ := hprev
    have hcnt3 := count_cylGenWord (m := k + 1) hn (Fin.last k, ⟨n - 2, by omega⟩)
    rw [h₁, List.count_append, List.count_singleton_self] at hcnt3
    rw [cylGenWord, h₁, occFlatMap_append]
    simp only [occFlatMapGo, show init₁.count (Fin.last k, ⟨n - 2, by omega⟩) = 2 by omega,
      cylStep, ↓reduceIte, show cylPost n ⟨n - 2, by omega⟩ 2 = [⟨n - 2, by omega⟩] by
        simp [cylPost, hn], List.map_cons, List.map_nil, List.append_nil]
    exact ⟨occFlatMap init₁ (cylStep k n) ++ ((if (k + 2) % 2 = 0 then evenPre n else
      oddPre n) ⟨n - 2, by omega⟩ 2).map (Prod.mk (Fin.last (k + 1))),
      by simp [List.append_assoc]⟩
private lemma occPos_last_two_lt_odd_n2 {k' n : ℕ} (hn : 4 ≤ n) (hk' : k' % 2 = 1)
    {i : Fin n} (hi : i.val ≤ n - 3) :
    occPos (cylGenWord (k' + 3) n) (Fin.last (k' + 2), i) 2 < occPos (cylGenWord (k' + 3) n)
      (((Fin.last k').castSucc).castSucc, ⟨n - 2, by omega⟩) 2 := by
  have := i.isLt; let c2 : Fin n := ⟨n - 2, by omega⟩; let c1 : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨init₀, h₀⟩ := cylGenWord_suffix_two k' hn
  set r₀ : Fin (k' + 2) := (Fin.last k').castSucc
  have hr0_ne : r₀ ≠ Fin.last (k' + 1) := by simp [r₀, Fin.ext_iff]
  have hcnt_last : (init₀ ++ [(r₀, c2)]).count (Fin.last (k' + 1), c2) = 2 := by
    have h3 := count_cylGenWord hn (Fin.last (k' + 1), c2)
    rw [h₀, List.count_append, List.count_cons, List.count_cons, List.count_nil] at h3
    simp only [beq_iff_eq, Prod.mk.injEq, hr0_ne, false_and, ↓reduceIte, c2] at h3
    rw [List.count_append, List.count_singleton]; simp [hr0_ne, c2]; omega
  have hpre : evenPre n c2 2 = [c1] := by
    simp only [evenPre, hn, ↓reduceDIte, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, c2, c1]
    split_ifs <;> first | (exfalso; omega) | rfl
  set tail : List (Fin (k' + 3) × Fin n) := [(r₀.castSucc, c2), (Fin.last (k' + 2), c1),
    ((Fin.last (k' + 1)).castSucc, c2), (Fin.last (k' + 2), c2)]
  set U := occFlatMap init₀ (cylStep (k' + 1) n)
  have hw_eq : cylGenWord (k' + 3) n = U ++ tail := by
    have h₀' : cylGenWord (k' + 2) n = (init₀ ++ [(r₀, c2)]) ++ [(Fin.last (k' + 1), c2)] := by
      simpa [r₀, c2, List.append_assoc] using h₀
    rw [cylGenWord, h₀', occFlatMap_append, occFlatMap_append]
    simp only [U, occFlatMapGo, hcnt_last, cylStep, hr0_ne, ↓reduceIte,
      show (k' + 3) % 2 = 0 by omega, hpre, show cylPost n c2 2 = [c2] by simp [cylPost, hn, c2],
      List.map_cons, List.map_nil, List.append_nil, List.append_assoc, List.cons_append,
      List.nil_append, tail]
  have hti : tail.count (Fin.last (k' + 2), i) = 0 := by
    rw [List.count_eq_zero]; simp [tail, r₀, c1, c2, Fin.ext_iff]; omega
  have hUi : U.count (Fin.last (k' + 2), i) = 3 := by
    have h3 := count_cylGenWord hn (Fin.last (k' + 2), i); rw [hw_eq, List.count_append, hti]
      at h3; omega
  have htr : tail.count (r₀.castSucc, c2) = 1 := by
    simp only [tail, List.count_cons, List.count_nil, beq_iff_eq, Prod.mk.injEq, Fin.ext_iff,
      Fin.val_last, Fin.val_castSucc, r₀, c1, c2]; split_ifs <;> omega
  have hUr : U.count (r₀.castSucc, c2) = 2 := by
    have h3 := count_cylGenWord hn (r₀.castSucc, c2); rw [hw_eq, List.count_append, htr] at h3
    omega
  change occPos (cylGenWord (k' + 3) n) (Fin.last (k' + 2), i) 2 < occPos (cylGenWord (k' + 3) n)
    (r₀.castSucc, c2) 2; rw [hw_eq, occPos_append_left (by omega), occPos_append_right (by omega)]
  exact Nat.lt_of_lt_of_le (occPos_lt_length_iff.mpr (by omega)) (Nat.le_add_right _ _)
private lemma not_alternatesIn_of_three_lt {V : Type*} [DecidableEq V] {w : List V} {u v : V}
    (hu : w.count u = 3) (hv : w.count v = 3)
    (h : occPos w u 1 < occPos w v 0 ∨ occPos w u 2 < occPos w v 1 ∨
      (occPos w u 0 < occPos w v 0 ∧ occPos w v 2 < occPos w u 2)) : ¬ AlternatesIn w u v := by
  have := occPos_strictMono (w := w) (x := u) (by omega : 0 < 1) (by rw [hu]; omega)
  have := occPos_strictMono (w := w) (x := u) (by omega : 1 < 2) (by rw [hu]; omega)
  have := occPos_strictMono (w := w) (x := v) (by omega : 0 < 1) (by rw [hv]; omega)
  have := occPos_strictMono (w := w) (x := v) (by omega : 1 < 2) (by rw [hv]; omega)
  rw [alternatesIn_iff_occPos_three hu hv]; omega
private lemma occPos_odd_add_two_lt_of_hosts {k' n : ℕ} (hn : 4 ≤ n) (hk' : k' % 2 = 1)
    (j q₁ i₀ q₀ : Fin n) (a c₁ b₂ c₀ : ℕ) (ha : a < 3) (hc1 : c₁ < 3)
    (hh_ev : IsHostedAt (oddCycleWord n) (evenPre n) i₀ b₂ q₁ c₁)
    (hh_od : IsHostedAt (evenCycleWord n) (oddPre n) q₁ c₁ q₀ c₀)
    (hord : occPos (evenCycleWord n) j a < occPos (evenCycleWord n) q₀ c₀) :
    occPos (cylGenWord (k' + 3) n) (((Fin.last k').castSucc).castSucc, j) a <
      occPos (cylGenWord (k' + 3) n) (Fin.last (k' + 2), i₀) b₂ := by
  refine occPos_castRow_lt_last_of_isHostedAt (k := k' + 1) hn ((Fin.last k').castSucc, j) a
    (by simp only [show (k' + 1) % 2 = 0 by omega, ↓reduceIte]; exact hh_ev) ?_
  change occPos (cylGenWord (k' + 2) n) (embedTopTwo k' n (0, j)) a <
    occPos (cylGenWord (k' + 2) n) (embedTopTwo k' n (1, q₁)) c₁
  rw [occPos_topTwo_lt_iff hn, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  exact ((isHostedAt_occPos_iff (count_evenCycleWord hn) (fun x ↦ count_twoRowOddWord hn (1, x))
    hc1 hh_od j a ha).1).mpr hord
private lemma occPos_odd_add_two_lt_zero {k' n : ℕ} (hn : 4 ≤ n) (hk' : k' % 2 = 1) (j : Fin n)
    (a : ℕ) (ha : a < 3) (hord : occPos (evenCycleWord n) j a < occPos (evenCycleWord n)
      ⟨1, by omega⟩ 1) : occPos (cylGenWord (k' + 3) n) (((Fin.last k').castSucc).castSucc, j) a <
      occPos (cylGenWord (k' + 3) n) (Fin.last (k' + 2), ⟨0, by omega⟩) 0 := by
  have hh_od := (odd_hosts hn ⟨0, by omega⟩).2.1
  rw [show oddHost1Occ n ⟨0, by omega⟩ = 1 by simp [oddHost1Occ],
    show oddHost1Col hn ⟨0, by omega⟩ = ⟨1, by omega⟩ from
      Fin.ext (by rw [val_oddHost1Col]; dsimp only; split_ifs <;> omega)] at hh_od
  exact occPos_odd_add_two_lt_of_hosts hn hk' j _ _ _ a 1 0 1 ha (by omega)
    (even_hosts hn ⟨0, by omega⟩).1 hh_od hord
private lemma not_alternatesIn_odd_add_two {k' n : ℕ} (hn : 4 ≤ n) (hk' : k' % 2 = 1)
    (j i : Fin n) : ¬ AlternatesIn (cylGenWord (k' + 3) n)
      (((Fin.last k').castSucc).castSucc, j) (Fin.last (k' + 2), i) := by
  have := j.isLt; have := i.isLt; set w' := cylGenWord (k' + 3) n
  refine not_alternatesIn_of_three_lt (count_cylGenWord hn _) (count_cylGenWord hn _) ?_
  have hlast_le (q : Fin n) (a : ℕ)
      (hq : ∀ i' : Fin n, occPos (evenCycleWord n) q a ≤ occPos (evenCycleWord n) i' a) :
      occPos w' (Fin.last (k' + 2), q) a ≤ occPos w' (Fin.last (k' + 2), i) a := by
    by_contra hgt; have hbad := (occPos_rowSubword_lt_iff (w := w')
      (r := Fin.last (k' + 2))).mpr (Nat.lt_of_not_ge hgt)
    rw [rowSubword_cylGenWord hn, ite_eq_right_iff.mpr (fun h ↦ by simp at h; omega)] at hbad
    have := hq i; omega
  rcases (by omega : j.val ≤ n - 3 ∨ j.val = n - 1 ∨
      (j.val = n - 2 ∧ n - 2 ≤ i.val) ∨ (j.val = n - 2 ∧ i.val ≤ n - 3)) with
    hjle | hjn1 | ⟨hjn2, hige⟩ | ⟨hjn2, hile⟩
  · right; left; have hh_ev := (even_hosts hn ⟨0, by omega⟩).2.1
    rw [show evenHost1 hn ⟨0, by omega⟩ = ⟨0, by omega⟩ from
      Fin.ext (by rw [val_evenHost1]; dsimp only; split_ifs <;> omega)] at hh_ev
    have hh_od := (odd_hosts hn ⟨0, by omega⟩).2.2
    simp only [show (0 : ℕ) ≠ n - 2 by omega, ↓reduceIte] at hh_od
    exact Nat.lt_of_lt_of_le (occPos_odd_add_two_lt_of_hosts hn hk' j _ _ _ 2 2 1 2 (by omega)
        (by omega) hh_ev hh_od (by
          rw [occPos_evenCycleWord_two hn, occPos_evenCycleWord_two hn, val_oddHost2]
          dsimp only; split_ifs <;> omega))
      (hlast_le ⟨0, by omega⟩ 1 (fun k ↦ by
        have := k.isLt; rw [occPos_evenCycleWord_one hn, occPos_evenCycleWord_one hn]
        dsimp only; split_ifs <;> omega))
  · left; have hR : occPos (evenCycleWord n) ⟨1, by omega⟩ 1 = n + 2 := by
      rw [occPos_evenCycleWord_one hn]
      simp [show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ n - 1 by omega]
    have hL : occPos (evenCycleWord n) j 1 = n + 1 := by
      rw [occPos_evenCycleWord_one hn, hjn1]; simp [show n - 1 ≠ 0 by omega]
    exact Nat.lt_of_lt_of_le (occPos_odd_add_two_lt_zero hn hk' j 1 (by omega)
      (by rw [hL, hR]; omega)) (occPos_first_zero_le hn (Fin.last (k' + 2)) i)
  · left; have hh_od := (odd_hosts hn i).2.1
    rw [show oddHost1Occ n i = 2 by simp [oddHost1Occ]; omega, show oddHost1Col hn i =
      ⟨n - 1, by omega⟩ from Fin.ext (by rw [val_oddHost1Col]; dsimp only; split_ifs <;> omega)]
      at hh_od
    exact occPos_odd_add_two_lt_of_hosts hn hk' j i i ⟨n - 1, by omega⟩ 1 1 0 2 (by omega)
      (by omega) (even_hosts hn i).1 hh_od (by
        rw [occPos_evenCycleWord_one hn, occPos_evenCycleWord_two hn]
        dsimp only; split_ifs <;> omega)
  · right; right; refine ⟨Nat.lt_of_lt_of_le (occPos_odd_add_two_lt_zero hn hk' j 0 (by omega)
      (evenCycleWord_prop_three hn _ j)) (occPos_first_zero_le hn (Fin.last (k' + 2)) i), ?_⟩
    simpa [w', (Fin.ext hjn2 : j = ⟨n - 2, by omega⟩)] using occPos_last_two_lt_odd_n2 hn hk' hile
private lemma alternatesIn_adj_rows :
    ∀ {m n : ℕ}, 4 ≤ n → ∀ (r : Fin m) (hr1 : r.val + 1 < m) (q i : Fin n),
      AlternatesIn (cylGenWord m n) (r, q) (⟨r.val + 1, hr1⟩, i) ↔ q = i
  | 0, _, _, r, _, _, _ => Fin.elim0 r | 1, _, _, _, hr1, _, _ => by omega
  | k + 2, n, hn, r, hr1, q, i => by
    rcases (by omega : r.val + 1 < k + 1 ∨ r.val + 1 = k + 1) with hlt | heq
    · rw [prod_castRow_eq (by omega) rfl, prod_castRow_eq hlt rfl, alternatesIn_castRow_iff]
      exact alternatesIn_adj_rows (m := k + 1) hn ⟨r.val, by omega⟩ hlt q i
    · rw [show (r, q) = embedTopTwo k n (0, q) from
          Prod.ext (Fin.ext (by simp [embedTopTwo]; omega)) rfl,
        show ((⟨r.val + 1, hr1⟩ : Fin (k + 2)), i) = embedTopTwo k n (1, i) from
          Prod.ext (Fin.ext heq) rfl, alternatesIn_topTwo_iff hn]
      by_cases hk : k % 2 = 0 <;> simp only [hk, ↓reduceIte]
      · exact alternatesIn_twoRowEvenWord_iff hn q i
      · exact alternatesIn_twoRowOddWord_iff hn q i
private lemma not_alternatesIn_odd_add_two_general :
    ∀ {m n : ℕ}, 4 ≤ n → ∀ (r : Fin m), r.val % 2 = 1 → ∀ (hr2 : r.val + 2 < m) (j i : Fin n),
      ¬ AlternatesIn (cylGenWord m n) (r, j) (⟨r.val + 2, hr2⟩, i)
  | 0, _, _, r, _, _, _, _ => Fin.elim0 r | 1, _, _, _, _, hr2, _, _ => by omega
  | k + 2, n, hn, r, hodd, hr2, j, i => by
    rcases (by omega : r.val + 2 < k + 1 ∨ r.val + 2 = k + 1) with hlt | heq
    · rw [prod_castRow_eq (by omega) rfl, prod_castRow_eq hlt rfl, alternatesIn_castRow_iff]
      exact not_alternatesIn_odd_add_two_general (m := k + 1) hn ⟨r.val, by omega⟩ hodd hlt j i
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨r.val, by omega⟩
      rw [show (r, j) = (((Fin.last k').castSucc).castSucc, j) from
          Prod.ext (Fin.ext (by simp; omega)) rfl,
        show ((⟨r.val + 2, hr2⟩ : Fin (k' + 3)), i) = (Fin.last (k' + 2), i) from
          Prod.ext (Fin.ext heq) rfl]; exact not_alternatesIn_odd_add_two hn (by omega) j i
private lemma alternatesIn_cylGenWord_of_row_le {m n : ℕ} (hn : 4 ≤ n)
    {u v : Fin m × Fin n} (huv : u ≠ v) (hle : u.1 ≤ v.1) :
    AlternatesIn (cylGenWord m n) u v ↔ (cylindricGridGraph m n).Adj u v := by
  have hadj_iff (a b : Fin m × Fin n) : (cylindricGridGraph m n).Adj a b ↔
      (a.1 = b.1 ∧ (cycleGraph n).Adj a.2 b.2) ∨
        ((a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val) ∧ a.2 = b.2) := by
    rw [cylindricGridGraph_adj_iff_of_three_le (by omega), gridGraph_adj_iff,
      cycleGraph_adj_iff_of_four_le hn]; tauto
  rw [hadj_iff]; have hle' : u.1.val ≤ v.1.val := hle; have := v.1.isLt
  rcases (by omega : u.1.val = v.1.val ∨ u.1.val + 1 = v.1.val ∨ u.1.val + 2 ≤ v.1.val) with
    heq | hadj_r | hfar
  · have hr : u.1 = v.1 := Fin.ext heq; have hc : u.2 ≠ v.2 := fun h ↦ huv (Prod.ext hr h)
    rcases u with ⟨r, c₁⟩; rcases v with ⟨r₂, c₂⟩; dsimp only at hr hc heq ⊢; subst hr
    rw [← alternatesIn_rowSubword_iff, rowSubword_cylGenWord hn r]
    have hnot : ¬ (r.val + 1 = r.val ∨ r.val + 1 = r.val) := by omega
    simp only [true_and, hnot, false_and, or_false]; split_ifs
    · exact (represents_oddCycleWord hn).alternatesIn_iff hc
    · exact (represents_evenCycleWord hn).alternatesIn_iff hc
  · have hne_r : u.1 ≠ v.1 := fun h ↦ by rw [h] at hadj_r; omega
    rw [show v = (⟨u.1.val + 1, by omega⟩, v.2) from Prod.ext (Fin.ext hadj_r.symm) rfl,
      alternatesIn_adj_rows hn u.1 (by omega) u.2 v.2]; simp [hne_r, hadj_r]
  · have hnot_adj : ¬ ((u.1 = v.1 ∧ (cycleGraph n).Adj u.2 v.2) ∨ ((u.1.val + 1 = v.1.val ∨
        v.1.val + 1 = u.1.val) ∧ u.2 = v.2)) := by
      have : u.1 ≠ v.1 := fun h ↦ by rw [h] at hfar; omega
      simp [this]; omega
    rw [iff_false_intro hnot_adj, iff_false]
    rcases (by omega : u.1.val % 2 = 0 ∨ (u.1.val % 2 = 1 ∧ u.1.val + 3 ≤ v.1.val) ∨
        (u.1.val % 2 = 1 ∧ v.1.val = u.1.val + 2)) with heven | ⟨hodd, h3⟩ | ⟨hodd, h2⟩
    · exact not_alternatesIn_of_three_lt (count_cylGenWord hn u) (count_cylGenWord hn v)
        (Or.inl (occPos_even_row_add_two hn heven hfar u.2 v.2))
    · exact not_alternatesIn_of_three_lt (count_cylGenWord hn u) (count_cylGenWord hn v)
        (Or.inl (occPos_odd_row_add_three hn hodd h3 u.2 v.2))
    · rw [show v = (⟨u.1.val + 2, by omega⟩, v.2) from Prod.ext (Fin.ext h2) rfl]
      exact not_alternatesIn_odd_add_two_general hn u.1 hodd (by omega) u.2 v.2

/-- For $m \ge 1$ and $n \ge 4$, `cylGenWord m n` represents the cylindric grid graph
`cylindricGridGraph m n`. -/
theorem represents_cylGenWord {m n : ℕ} (hm : 1 ≤ m) (hn : 4 ≤ n) :
    (cylindricGridGraph m n).Represents (cylGenWord m n) := by
  cases m with | zero => omega | succ m' =>
    rw [represents_def]
    refine ⟨fun u ↦ List.count_pos_iff.mp (by rw [count_cylGenWord hn]; omega), fun {u v} h ↦ ?_⟩
    rcases le_total u.1 v.1 with hle | hge
    · exact alternatesIn_cylGenWord_of_row_le hn h hle
    · rw [alternatesIn_comm, adj_comm]; exact alternatesIn_cylGenWord_of_row_le hn h.symm hge

/-- Every cylindric grid graph $\mathrm{CGr}_{m,n}$ with $m \ge 1$ and $n \ge 4$ is
$3$-representable. -/
theorem isKRepresentable_cylindricGridGraph_three {m n : ℕ} (hm : 1 ≤ m) (hn : 4 ≤ n) :
    (cylindricGridGraph m n).IsKRepresentable 3 := by rw [isKRepresentable_iff_count]; exact
  ⟨by omega, cylGenWord m n, count_cylGenWord hn, represents_cylGenWord hm hn⟩

end Papers.arxiv_2507_16469
