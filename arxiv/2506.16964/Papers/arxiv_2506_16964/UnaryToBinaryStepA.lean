module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingquan Luo, Guanzhong Li, Lvzhou Li,
   "Space-time tradeoff for sparse quantum state preparation", arXiv:2506.16964,
   https://arxiv.org/abs/2506.16964. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16964.Prelims
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unary-to-Binary Conversion: Step A (Binary-to-Unary Expansion)

This module implements Step A of **Lemma 4** (`lemma:unary2binary2`, `main.tex:257-263`) of
Luo–Li–Li (`arXiv:2506.16964`):

* `b2uStepA`: elementary circuit on `2^n` unary wires `u`, `n` binary wires `b`, and `2^n` clean
  ancilla wires `a`, using size `≤ 93 * 2^n` and depth `≤ 93 * n + 1`, mapping
  `|0^{2^n}⟩_u |x⟩_b |0^{2^n}⟩_a ↦ |e_{val(x)}⟩_u |x⟩_b |0^{2^n}⟩_a`.
-/

public section

namespace Papers.arxiv_2506_16964

open Cslib.Quantum

/-- Exact index of the `v`-th fanout ancilla for bit level `j` (`0 ≤ j < n`, `0 ≤ v < 2^j`). -/
private def u2bAncIdx (j v : ℕ) : ℕ :=
  (2 ^ j - 1) + v

private theorem u2bAncIdx_lt {n j v : ℕ} (hj : j < n) (hv : v < 2 ^ j) :
    u2bAncIdx j v < 2 ^ n := by
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
  have h2 : 2 ^ (j + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hj
  simp only [u2bAncIdx]
  rw [pow_succ'] at h2
  omega

private theorem u2bAncIdx_injective {j₁ j₂ v₁ v₂ : ℕ} (hv₁ : v₁ < 2 ^ j₁) (hv₂ : v₂ < 2 ^ j₂)
    (heq : u2bAncIdx j₁ v₁ = u2bAncIdx j₂ v₂) : j₁ = j₂ ∧ v₁ = v₂ := by
  simp only [u2bAncIdx] at heq
  have hj : j₁ = j₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 1 ≤ 2 ^ j₁ := Nat.one_le_pow j₁ 2 (by omega)
      have h2 : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by omega) hlt
      rw [pow_succ'] at h2; omega
    · have h1 : 1 ≤ 2 ^ j₂ := Nat.one_le_pow j₂ 2 (by omega)
      have h2 : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by omega) hgt
      rw [pow_succ'] at h2; omega
  subst hj
  exact ⟨rfl, by omega⟩

private def b2uFanoutStep {N n : ℕ}
    (b : Fin n ↪ Fin N) (a : Fin (2 ^ n) ↪ Fin N) (j : Fin n) : List (Fin N) :=
  b ⟨n - 1 - j.val, by omega⟩ ::
    (List.finRange (2 ^ j.val)).map fun v =>
      a ⟨u2bAncIdx j.val v.val, u2bAncIdx_lt j.isLt v.isLt⟩

private theorem b2uFanoutStep_nodup {N n : ℕ}
    (b : Fin n ↪ Fin N) (a : Fin (2 ^ n) ↪ Fin N)
    (hba : ∀ i j, b i ≠ a j) (j : Fin n) : (b2uFanoutStep b a j).Nodup := by
  rw [b2uFanoutStep, List.nodup_cons]
  refine ⟨?_, ?_⟩
  · intro hm; obtain ⟨v, _, hv⟩ := List.mem_map.mp hm; exact hba _ _ hv.symm
  · rw [List.nodup_map_iff_inj_on (List.nodup_finRange _)]
    intro v₁ _ v₂ _ heq
    have h1 := a.injective heq
    simp only [Fin.mk.injEq, u2bAncIdx] at h1
    exact Fin.ext (by omega)

/-- Parallel pre-fanout of all `n` binary bits `b (n - 1 - j)` into `2^j` clean ancillas
`a (2^j - 1 + v)` for `v < 2^j`, across all `j < n` simultaneously. -/
private noncomputable def b2uPreFanout {N n : ℕ}
    (b : Fin n ↪ Fin N) (a : Fin (2 ^ n) ↪ Fin N)
    (hba : ∀ i j, b i ≠ a j) : Circuit N :=
  ((List.finRange n).map fun j : Fin n =>
    fanoutZeroTree (b2uFanoutStep b a j) (b2uFanoutStep_nodup b a hba j)).flatten

private theorem isElementary_b2uPreFanout {N n : ℕ}
    (b : Fin n ↪ Fin N) (a : Fin (2 ^ n) ↪ Fin N) (hba : ∀ i j, b i ≠ a j) :
    IsElementary (b2uPreFanout b a hba) := by
  rw [b2uPreFanout, isElementary_flatten]
  intro C hC
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC
  exact isElementary_fanoutZeroTree _ _

private theorem circuitTouches_b2uPreFanout {N n : ℕ}
    (b : Fin n ↪ Fin N) (a : Fin (2 ^ n) ↪ Fin N) (hba : ∀ i j, b i ≠ a j) (w : Fin N) :
    CircuitTouches (b2uPreFanout b a hba) w →
      (∃ i : Fin n, b i = w) ∨ (∃ k : Fin (2 ^ n), a k = w) := by
  intro hw
  rw [b2uPreFanout, circuitTouches_flatten] at hw
  obtain ⟨C, hC, hwC⟩ := hw
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC
  have hm := circuitTouches_fanoutZeroTree _ _ w hwC
  rw [b2uFanoutStep] at hm
  rcases List.mem_cons.mp hm with rfl | hts
  · exact Or.inl ⟨⟨n - 1 - j.val, by omega⟩, rfl⟩
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hts
    exact Or.inr ⟨⟨u2bAncIdx j.val v.val, u2bAncIdx_lt j.isLt v.isLt⟩, rfl⟩

theorem sum_two_pow_finRange (n : ℕ) :
    ((List.finRange n).map fun j : Fin n => 2 ^ j.val).sum = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ_last, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, List.map_map]
    simp only [Function.comp_def, Fin.val_castSucc, Fin.val_last]
    rw [ih, pow_succ']
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    omega

private theorem circuitSize_b2uPreFanout {N n : ℕ}
    (b : Fin n ↪ Fin N) (a : Fin (2 ^ n) ↪ Fin N) (hba : ∀ i j, b i ≠ a j) :
    circuitSize (b2uPreFanout b a hba) = 2 ^ n - 1 := by
  rw [b2uPreFanout, circuitSize_flatten, List.map_map]
  have hfun : (circuitSize ∘ fun j : Fin n =>
      fanoutZeroTree (b2uFanoutStep b a j) (b2uFanoutStep_nodup b a hba j)) =
      fun j : Fin n => 2 ^ j.val := by
    funext j
    simp [circuitSize_fanoutZeroTree, b2uFanoutStep]
  rw [hfun, sum_two_pow_finRange]

private theorem circuitDepth_b2uPreFanout_le {N n : ℕ}
    (b : Fin n ↪ Fin N) (a : Fin (2 ^ n) ↪ Fin N) (hba : ∀ i j, b i ≠ a j) :
    circuitDepth (b2uPreFanout b a hba) ≤ n := by
  rw [b2uPreFanout]
  refine circuitDepth_flatten_le_of_pairwise _ n ?_ ?_
  · rw [List.pairwise_map]
    refine List.Pairwise.imp (fun {j₁ j₂} hne => ?_) (List.nodup_finRange n)
    rw [disjointWires_iff]
    intro w ⟨h1, h2⟩
    have hm1 := circuitTouches_fanoutZeroTree _ _ w h1
    have hm2 := circuitTouches_fanoutZeroTree _ _ w h2
    rw [b2uFanoutStep] at hm1 hm2
    rcases List.mem_cons.mp hm1 with rfl | h1' <;> rcases List.mem_cons.mp hm2 with hEq | h2'
    · have := b.injective hEq.symm
      simp only [Fin.mk.injEq] at this
      exact hne (Fin.ext (by omega))
    · obtain ⟨v₂, _, hv₂⟩ := List.mem_map.mp h2'
      exact hba _ _ hv₂.symm
    · obtain ⟨v₁, _, hv₁⟩ := List.mem_map.mp h1'
      exact hba _ _ (hEq.symm.trans hv₁.symm)
    · obtain ⟨v₁, _, hv₁⟩ := List.mem_map.mp h1'
      obtain ⟨v₂, _, hv₂⟩ := List.mem_map.mp h2'
      have hidx := a.injective (hv₁.trans hv₂.symm)
      simp only [Fin.mk.injEq] at hidx
      exact hne (Fin.ext (u2bAncIdx_injective v₁.isLt v₂.isLt hidx).1)
  · intro C hC
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC
    have hD := circuitDepth_fanoutZeroTree_le
      (b2uFanoutStep b a j) (b2uFanoutStep_nodup b a hba j)
    simp only [b2uFanoutStep, List.length_cons, List.length_map, List.length_finRange] at hD
    have hclog : Nat.clog 2 (2 ^ j.val + 1) ≤ n := by
      rw [Nat.clog_le_iff_le_pow (by omega : 1 < 2)]
      have h1 : 2 ^ j.val + 1 ≤ 2 ^ (j.val + 1) := by
        rw [pow_succ']; have := Nat.one_le_pow j.val 2 (by omega); omega
      exact le_trans h1 (Nat.pow_le_pow_right (by omega) j.isLt)
    exact le_trans hD hclog

private theorem eval_b2uPreFanout {N n : ℕ}
    (b : Fin n ↪ Fin N) (a : Fin (2 ^ n) ↪ Fin N) (hba : ∀ i j, b i ≠ a j)
    (x : Fin N → Bool) (ha0 : ∀ k : Fin (2 ^ n), x (a k) = false) :
    Circuit.eval (b2uPreFanout b a hba) (ket x) =
      ket (fun w =>
        if h : ∃ j : Fin n, ∃ v : Fin (2 ^ j.val),
            a ⟨u2bAncIdx j.val v.val, u2bAncIdx_lt j.isLt v.isLt⟩ = w then
          x (b ⟨n - 1 - (Classical.choose h).val, by omega⟩)
        else x w) := by
  let stepFn : Fin n → Circuit N := fun j =>
    fanoutZeroTree (b2uFanoutStep b a j) (b2uFanoutStep_nodup b a hba j)
  suffices hgen : ∀ (js : List (Fin n)), js.Nodup →
      Circuit.eval (js.map stepFn).flatten (ket x) =
        ket (fun w =>
          if h : ∃ j ∈ js, ∃ v : Fin (2 ^ j.val),
              a ⟨u2bAncIdx j.val v.val, u2bAncIdx_lt j.isLt v.isLt⟩ = w then
            x (b ⟨n - 1 - (Classical.choose h).val, by omega⟩)
          else x w) by
    have hfull := hgen (List.finRange n) (List.nodup_finRange n)
    rw [b2uPreFanout]
    convert hfull using 2
    funext w
    have hiff : (∃ j : Fin n, ∃ v : Fin (2 ^ j.val),
        a ⟨u2bAncIdx j.val v.val, u2bAncIdx_lt j.isLt v.isLt⟩ = w) ↔
        (∃ j ∈ List.finRange n, ∃ v : Fin (2 ^ j.val),
          a ⟨u2bAncIdx j.val v.val, u2bAncIdx_lt j.isLt v.isLt⟩ = w) := by simp
    by_cases h1 : ∃ j : Fin n, ∃ v : Fin (2 ^ j.val),
        a ⟨u2bAncIdx j.val v.val, u2bAncIdx_lt j.isLt v.isLt⟩ = w
    · have h2 := hiff.mp h1
      simp only [h1, h2, ↓reduceDIte]
      obtain ⟨v₁, hv₁⟩ := Classical.choose_spec h1
      obtain ⟨_, v₂, hv₂⟩ := Classical.choose_spec h2
      have hidx := a.injective (hv₁.trans hv₂.symm)
      simp only [Fin.mk.injEq] at hidx
      have hj : (Classical.choose h1).val = (Classical.choose h2).val :=
        (u2bAncIdx_injective v₁.isLt v₂.isLt hidx).1
      congr 2; exact Fin.ext (by simp [hj])
    · have h2 : ¬∃ j ∈ List.finRange n, ∃ v : Fin (2 ^ j.val),
          a ⟨u2bAncIdx j.val v.val, u2bAncIdx_lt j.isLt v.isLt⟩ = w := fun h => h1 (hiff.mpr h)
      simp only [h1, h2, ↓reduceDIte]
  intro js hnd_js
  induction js using List.reverseRecOn with
  | nil => simp
  | append_singleton js j ih =>
    have hnd' : js.Nodup := (List.nodup_append.mp hnd_js).1
    have hj_not : j ∉ js := fun hm => (List.nodup_append.mp hnd_js).2.2 j hm j (by simp) rfl
    rw [List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton,
      Circuit.eval_append, ih hnd']
    set y : Fin N → Bool := fun w =>
      if h : ∃ j' ∈ js, ∃ v : Fin (2 ^ j'.val),
          a ⟨u2bAncIdx j'.val v.val, u2bAncIdx_lt j'.isLt v.isLt⟩ = w then
        x (b ⟨n - 1 - (Classical.choose h).val, by omega⟩)
      else x w
    have hy_root : y (b ⟨n - 1 - j.val, by omega⟩) = x (b ⟨n - 1 - j.val, by omega⟩) := by
      dsimp only [y]
      have hna : ¬∃ j' ∈ js, ∃ v : Fin (2 ^ j'.val),
          a ⟨u2bAncIdx j'.val v.val, u2bAncIdx_lt j'.isLt v.isLt⟩ =
            b ⟨n - 1 - j.val, by omega⟩ := fun ⟨_, _, _, hv⟩ => hba _ _ hv.symm
      simp only [hna, ↓reduceDIte]
    have hy_zero : ∀ w ∈ b2uFanoutStep b a j,
        w ≠ (b2uFanoutStep b a j)[0]'(by simp [b2uFanoutStep]) → y w = false := by
      intro w hw hne
      simp only [b2uFanoutStep, List.getElem_cons_zero] at hw hne
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact absurd rfl hne
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw'
        dsimp only [y]
        have hna : ¬∃ j' ∈ js, ∃ v' : Fin (2 ^ j'.val),
            a ⟨u2bAncIdx j'.val v'.val, u2bAncIdx_lt j'.isLt v'.isLt⟩ =
              a ⟨u2bAncIdx j.val v.val, u2bAncIdx_lt j.isLt v.isLt⟩ := by
          rintro ⟨j', hj', v', hv'⟩
          have hidx := a.injective hv'
          simp only [Fin.mk.injEq] at hidx
          have hjeq := (u2bAncIdx_injective v'.isLt v.isLt hidx).1
          exact hj_not (Fin.ext hjeq ▸ hj')
        simp only [hna, ↓reduceDIte]
        exact ha0 _
    have hev := eval_fanoutZeroTree_of_zero (b2uFanoutStep b a j)
      (b2uFanoutStep_nodup b a hba j) (by simp [b2uFanoutStep]) y hy_zero
    simp only [stepFn]
    rw [hev]
    congr 1; funext w
    by_cases hw_new : ∃ v : Fin (2 ^ j.val),
        a ⟨u2bAncIdx j.val v.val, u2bAncIdx_lt j.isLt v.isLt⟩ = w
    · obtain ⟨v, rfl⟩ := hw_new
      have hmem : a ⟨u2bAncIdx j.val v.val, u2bAncIdx_lt j.isLt v.isLt⟩ ∈
          b2uFanoutStep b a j := by
        rw [b2uFanoutStep]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)
      have hex : ∃ j' ∈ js ++ [j], ∃ v' : Fin (2 ^ j'.val),
          a ⟨u2bAncIdx j'.val v'.val, u2bAncIdx_lt j'.isLt v'.isLt⟩ =
            a ⟨u2bAncIdx j.val v.val, u2bAncIdx_lt j.isLt v.isLt⟩ :=
        ⟨j, by simp, v, rfl⟩
      simp only [hmem, ↓reduceIte]
      simp only [b2uFanoutStep, List.getElem_cons_zero, hy_root, hex, ↓reduceDIte]
      obtain ⟨_, v', hv'⟩ := Classical.choose_spec hex
      have hidx := a.injective hv'
      simp only [Fin.mk.injEq] at hidx
      have hjeq := (u2bAncIdx_injective v'.isLt v.isLt hidx).1
      congr 2; exact Fin.ext (by simp only; rw [hjeq])
    · have hnot_mem : w ∉ (List.finRange (2 ^ j.val)).map fun v' =>
          a ⟨u2bAncIdx j.val v'.val, u2bAncIdx_lt j.isLt v'.isLt⟩ := by
        intro hm; obtain ⟨v', _, hv'⟩ := List.mem_map.mp hm; exact hw_new ⟨v', hv'⟩
      by_cases hwr : w = b ⟨n - 1 - j.val, by omega⟩
      · subst hwr
        have hmem : b ⟨n - 1 - j.val, by omega⟩ ∈ b2uFanoutStep b a j := by
          simp [b2uFanoutStep]
        have hnex : ¬∃ j' ∈ js ++ [j], ∃ v' : Fin (2 ^ j'.val),
            a ⟨u2bAncIdx j'.val v'.val, u2bAncIdx_lt j'.isLt v'.isLt⟩ =
              b ⟨n - 1 - j.val, by omega⟩ := by
          rintro ⟨_, _, _, hv'⟩; exact hba _ _ hv'.symm
        simp only [hmem, ↓reduceIte]
        simp only [b2uFanoutStep, List.getElem_cons_zero, hy_root, hnex, ↓reduceDIte]
      · have hnot_full : w ∉ b2uFanoutStep b a j := by
          simp [b2uFanoutStep, hwr, hnot_mem]
        simp only [hnot_full, ↓reduceIte]
        dsimp only [y]
        have hiff : (∃ j' ∈ js, ∃ v' : Fin (2 ^ j'.val),
            a ⟨u2bAncIdx j'.val v'.val, u2bAncIdx_lt j'.isLt v'.isLt⟩ = w) ↔
            (∃ j' ∈ js ++ [j], ∃ v' : Fin (2 ^ j'.val),
              a ⟨u2bAncIdx j'.val v'.val, u2bAncIdx_lt j'.isLt v'.isLt⟩ = w) := by
          constructor
          · rintro ⟨j', hj', v', hv'⟩; exact ⟨j', List.mem_append_left _ hj', v', hv'⟩
          · rintro ⟨j', hj', v', hv'⟩
            rcases List.mem_append.mp hj' with h1 | h2
            · exact ⟨j', h1, v', hv'⟩
            · rw [List.mem_singleton] at h2; subst h2; exact absurd ⟨v', hv'⟩ hw_new
        by_cases h1 : ∃ j' ∈ js, ∃ v' : Fin (2 ^ j'.val),
            a ⟨u2bAncIdx j'.val v'.val, u2bAncIdx_lt j'.isLt v'.isLt⟩ = w
        · have h2 := hiff.mp h1
          simp only [h1, h2, ↓reduceDIte]
          obtain ⟨_, v₁, hv₁⟩ := Classical.choose_spec h1
          obtain ⟨_, v₂, hv₂⟩ := Classical.choose_spec h2
          have hidx := a.injective (hv₁.trans hv₂.symm)
          simp only [Fin.mk.injEq] at hidx
          have hjeq := (u2bAncIdx_injective v₁.isLt v₂.isLt hidx).1
          congr 2; exact Fin.ext (by simp [hjeq])
        · have h2 : ¬∃ j' ∈ js ++ [j], ∃ v' : Fin (2 ^ j'.val),
              a ⟨u2bAncIdx j'.val v'.val, u2bAncIdx_lt j'.isLt v'.isLt⟩ = w :=
            fun h => h1 (hiff.mpr h)
          simp only [h1, h2, ↓reduceDIte]

private theorem b2uExpand_lt1 {n : ℕ} (j : Fin n) (v : Fin (2 ^ j.val)) : v.val < 2 ^ n := by
  have : 2 ^ j.val ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt j.isLt)
  omega

private theorem b2uExpand_lt2 {n : ℕ} (j : Fin n) (v : Fin (2 ^ j.val)) :
    v.val + 2 ^ j.val < 2 ^ n := by
  have hpow : 2 ^ (j.val + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) j.isLt
  rw [pow_succ'] at hpow; omega

private theorem b2uExpand_hds {N n : ℕ} (u : Fin (2 ^ n) ↪ Fin N)
    (j : Fin n) (v : Fin (2 ^ j.val)) :
    u ⟨v.val + 2 ^ j.val, b2uExpand_lt2 j v⟩ ≠ u ⟨v.val, b2uExpand_lt1 j v⟩ := fun h => by
  have hval := congrArg Fin.val (u.injective h)
  simp only at hval
  have := Nat.one_le_pow j.val 2 (by omega)
  omega

private theorem b2uExpand_hnd {N n : ℕ} (u a : Fin (2 ^ n) ↪ Fin N) (hua : ∀ i j, u i ≠ a j)
    (j : Fin n) (v : Fin (2 ^ j.val)) :
    [u ⟨v.val + 2 ^ j.val, b2uExpand_lt2 j v⟩,
      a ⟨u2bAncIdx j.val v.val, u2bAncIdx_lt j.isLt v.isLt⟩,
      u ⟨v.val, b2uExpand_lt1 j v⟩].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨hua _ _, b2uExpand_hds u j v⟩, (hua _ _).symm⟩

/-- Single cell `(v, j)` of the binary-to-unary expansion: `CCX(a[idx], u[v]; u[v + 2^j])`
followed by `CNOT(u[v + 2^j] → u[v])`. -/
private noncomputable def b2uExpandCell {N n : ℕ}
    (u a : Fin (2 ^ n) ↪ Fin N) (hua : ∀ i j, u i ≠ a j)
    (j : Fin n) (v : Fin (2 ^ j.val)) : Circuit N :=
  ccxCircuit
    (a ⟨u2bAncIdx j.val v.val, u2bAncIdx_lt j.isLt v.isLt⟩)
    (u ⟨v.val, b2uExpand_lt1 j v⟩)
    (u ⟨v.val + 2 ^ j.val, b2uExpand_lt2 j v⟩)
    (b2uExpand_hnd u a hua j v) ++
  [cnotGate (u ⟨v.val + 2 ^ j.val, b2uExpand_lt2 j v⟩)
    (u ⟨v.val, b2uExpand_lt1 j v⟩) (b2uExpand_hds u j v)]

private theorem b2uExpandCell_props {N n : ℕ}
    (u a : Fin (2 ^ n) ↪ Fin N) (hua : ∀ i j, u i ≠ a j)
    (j : Fin n) (v : Fin (2 ^ j.val)) :
    IsElementary (b2uExpandCell u a hua j v) ∧
    (∀ w, CircuitTouches (b2uExpandCell u a hua j v) w →
      w = a ⟨u2bAncIdx j.val v.val, u2bAncIdx_lt j.isLt v.isLt⟩ ∨
      w = u ⟨v.val, b2uExpand_lt1 j v⟩ ∨
      w = u ⟨v.val + 2 ^ j.val, b2uExpand_lt2 j v⟩) ∧
    circuitSize (b2uExpandCell u a hua j v) ≤ 91 := by
  refine ⟨?_, ?_, ?_⟩
  · exact isElementary_append.mpr ⟨isElementary_ccxCircuit _ _ _ _, isElementary_cnotGate _ _ _⟩
  · intro w hw
    rcases (circuitTouches_append _ _ w).mp hw with h1 | h2
    · rcases circuitTouches_ccxCircuit _ _ _ _ w h1 with rfl | rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rw [circuitTouches_cnotGate_iff] at h2
      rcases h2 with rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
  · simp only [b2uExpandCell, circuitSize_append, circuitSize_cons, circuitSize_nil]
    have hccx := circuitSize_ccxCircuit_le
      (a ⟨u2bAncIdx j.val v.val, u2bAncIdx_lt j.isLt v.isLt⟩)
      (u ⟨v.val, b2uExpand_lt1 j v⟩)
      (u ⟨v.val + 2 ^ j.val, b2uExpand_lt2 j v⟩)
      (b2uExpand_hnd u a hua j v)
    omega

/-- One parallel expansion layer `j` (`0 ≤ j < n`) of binary-to-unary conversion. -/
private noncomputable def b2uExpandLayer {N n : ℕ}
    (u a : Fin (2 ^ n) ↪ Fin N) (hua : ∀ i j, u i ≠ a j) (j : Fin n) : Circuit N :=
  ((List.finRange (2 ^ j.val)).map (b2uExpandCell u a hua j)).flatten

private theorem b2uExpandLayer_props {N n : ℕ}
    (u a : Fin (2 ^ n) ↪ Fin N) (hua : ∀ i j, u i ≠ a j) (j : Fin n) :
    IsElementary (b2uExpandLayer u a hua j) ∧
    (∀ w, CircuitTouches (b2uExpandLayer u a hua j) w →
      (∃ i : Fin (2 ^ n), u i = w) ∨ (∃ k : Fin (2 ^ n), a k = w)) ∧
    circuitSize (b2uExpandLayer u a hua j) ≤ 91 * 2 ^ j.val ∧
    circuitDepth (b2uExpandLayer u a hua j) ≤ 91 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [b2uExpandLayer, isElementary_flatten]
    intro C hC; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hC
    exact (b2uExpandCell_props u a hua j v).1
  · intro w hw
    rw [b2uExpandLayer, circuitTouches_flatten] at hw
    obtain ⟨C, hC, hwC⟩ := hw
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hC
    rcases (b2uExpandCell_props u a hua j v).2.1 w hwC with rfl | rfl | rfl
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
  · rw [b2uExpandLayer, circuitSize_flatten, List.map_map]
    have hle : ∀ (L : List (Fin (2 ^ j.val))),
        (L.map (circuitSize ∘ b2uExpandCell u a hua j)).sum ≤ 91 * L.length := by
      intro L
      induction L with
      | nil => simp
      | cons v L ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp_apply]
        have hv := (b2uExpandCell_props u a hua j v).2.2
        omega
    simpa using hle (List.finRange (2 ^ j.val))
  · rw [b2uExpandLayer]
    refine circuitDepth_flatten_le_of_pairwise _ 91 ?_ ?_
    · rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {v₁ v₂} hne => ?_) (List.nodup_finRange _)
      rw [disjointWires_iff]
      intro w ⟨h1, h2⟩
      have h1' := (b2uExpandCell_props u a hua j v₁).2.1 w h1
      have h2' := (b2uExpandCell_props u a hua j v₂).2.1 w h2
      rcases h1' with rfl | rfl | rfl <;> rcases h2' with hEq | hEq | hEq
      · have hidx := a.injective hEq; simp only [Fin.mk.injEq, u2bAncIdx] at hidx
        exact hne (Fin.ext (by omega))
      · exact hua _ _ hEq.symm
      · exact hua _ _ hEq.symm
      · exact hua _ _ hEq
      · have hidx := u.injective hEq; simp only [Fin.mk.injEq] at hidx
        exact hne (Fin.ext hidx)
      · have hidx := u.injective hEq; simp only [Fin.mk.injEq] at hidx
        have := v₁.isLt; omega
      · exact hua _ _ hEq
      · have hidx := u.injective hEq; simp only [Fin.mk.injEq] at hidx
        have := v₂.isLt; omega
      · have hidx := u.injective hEq; simp only [Fin.mk.injEq] at hidx
        exact hne (Fin.ext (by omega))
    · intro C hC
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hC
      exact le_trans (circuitDepth_le_circuitSize _) (b2uExpandCell_props u a hua j v).2.2

private theorem eval_b2uExpandLayer {N n : ℕ}
    (u a : Fin (2 ^ n) ↪ Fin N) (hua : ∀ i j, u i ≠ a j) (j : Fin n)
    (x : Fin N → Bool) (bit : Bool) (cur : ℕ) (hcur : cur < 2 ^ j.val)
    (ha_val : ∀ v : Fin (2 ^ j.val),
      x (a ⟨u2bAncIdx j.val v.val, u2bAncIdx_lt j.isLt v.isLt⟩) = bit)
    (hu_val : ∀ k : Fin (2 ^ n), x (u k) = decide (k.val = cur)) :
    Circuit.eval (b2uExpandLayer u a hua j) (ket x) =
      ket (fun w =>
        if h : ∃ k : Fin (2 ^ n), u k = w then
          decide ((Classical.choose h).val = cur + if bit then 2 ^ j.val else 0)
        else x w) := by
  suffices hgen : ∀ (vs : List (Fin (2 ^ j.val))), vs.Nodup →
      Circuit.eval (vs.map (b2uExpandCell u a hua j)).flatten (ket x) =
        ket (fun w =>
          if h : ∃ v ∈ vs, u ⟨v.val, b2uExpand_lt1 j v⟩ = w then
            if bit then false else decide ((Classical.choose h).val = cur)
          else if h2 : ∃ v ∈ vs, u ⟨v.val + 2 ^ j.val, b2uExpand_lt2 j v⟩ = w then
            if bit then decide ((Classical.choose h2).val = cur) else false
          else x w) by
    have hfull := hgen (List.finRange (2 ^ j.val)) (List.nodup_finRange _)
    rw [b2uExpandLayer]
    convert hfull using 2
    funext w
    by_cases hw : ∃ k : Fin (2 ^ n), u k = w
    · obtain ⟨k, rfl⟩ := hw
      have hexk : ∃ k' : Fin (2 ^ n), u k' = u k := ⟨k, rfl⟩
      have hch : Classical.choose hexk = k := u.injective (Classical.choose_spec hexk)
      simp only [hexk, ↓reduceDIte, hch]
      by_cases hk1 : k.val < 2 ^ j.val
      · have hex1 : ∃ v ∈ List.finRange (2 ^ j.val), u ⟨v.val, b2uExpand_lt1 j v⟩ = u k :=
          ⟨⟨k.val, hk1⟩, List.mem_finRange _, by congr 1⟩
        simp only [hex1, ↓reduceDIte]
        have hv1 : (Classical.choose hex1).val = k.val := by
          have := congrArg Fin.val (u.injective (Classical.choose_spec hex1).2)
          simpa using this
        rw [hv1]
        cases bit
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        · simp only [↓reduceIte]
          exact decide_eq_false (by omega)
      · have hnex1 : ¬∃ v ∈ List.finRange (2 ^ j.val), u ⟨v.val, b2uExpand_lt1 j v⟩ = u k := by
          rintro ⟨v, _, hv⟩
          have hval := congrArg Fin.val (u.injective hv)
          simp only at hval
          have := v.isLt; omega
        simp only [hnex1, ↓reduceDIte]
        by_cases hk2 : k.val < 2 ^ j.val + 2 ^ j.val
        · have hex2 : ∃ v ∈ List.finRange (2 ^ j.val),
              u ⟨v.val + 2 ^ j.val, b2uExpand_lt2 j v⟩ = u k :=
            ⟨⟨k.val - 2 ^ j.val, by omega⟩, List.mem_finRange _, by
              congr 1; apply Fin.ext; simp; omega⟩
          simp only [hex2, ↓reduceDIte]
          have hv2 : (Classical.choose hex2).val + 2 ^ j.val = k.val := by
            have := congrArg Fin.val (u.injective (Classical.choose_spec hex2).2)
            simpa using this
          cases bit
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            exact decide_eq_false (by omega)
          · simp only [↓reduceIte]
            exact decide_eq_decide.mpr (by omega)
        · have hnex2 : ¬∃ v ∈ List.finRange (2 ^ j.val),
              u ⟨v.val + 2 ^ j.val, b2uExpand_lt2 j v⟩ = u k := by
            rintro ⟨v, _, hv⟩
            have hval := congrArg Fin.val (u.injective hv)
            simp only at hval
            have := v.isLt; omega
          simp only [hnex2, ↓reduceDIte, hu_val k]
          cases bit
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          · simp only [↓reduceIte]
            rw [decide_eq_false (by omega), decide_eq_false (by omega)]
    · have hnex1 : ¬∃ v ∈ List.finRange (2 ^ j.val), u ⟨v.val, b2uExpand_lt1 j v⟩ = w :=
        fun ⟨_, _, hv⟩ => hw ⟨_, hv⟩
      have hnex2 : ¬∃ v ∈ List.finRange (2 ^ j.val),
          u ⟨v.val + 2 ^ j.val, b2uExpand_lt2 j v⟩ = w := fun ⟨_, _, hv⟩ => hw ⟨_, hv⟩
      simp only [hw, hnex1, hnex2, ↓reduceDIte]
  intro vs hnd_vs
  induction vs using List.reverseRecOn with
  | nil => simp
  | append_singleton vs v ih =>
    have hnd' : vs.Nodup := (List.nodup_append.mp hnd_vs).1
    have hv_not : v ∉ vs := fun hm => (List.nodup_append.mp hnd_vs).2.2 v hm v (by simp) rfl
    rw [List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton,
      Circuit.eval_append, ih hnd']
    set y : Fin N → Bool := fun w =>
      if h : ∃ v' ∈ vs, u ⟨v'.val, b2uExpand_lt1 j v'⟩ = w then
        if bit then false else decide ((Classical.choose h).val = cur)
      else if h2 : ∃ v' ∈ vs, u ⟨v'.val + 2 ^ j.val, b2uExpand_lt2 j v'⟩ = w then
        if bit then decide ((Classical.choose h2).val = cur) else false
      else x w
    simp only [b2uExpandCell, Circuit.eval_append]
    rw [actsClassically_apply (actsClassically_ccxCircuit _ _ _ _),
      actsClassically_apply (actsClassically_cnotGate _ _ _)]
    set c := a ⟨u2bAncIdx j.val v.val, u2bAncIdx_lt j.isLt v.isLt⟩
    set s := u ⟨v.val, b2uExpand_lt1 j v⟩
    set d := u ⟨v.val + 2 ^ j.val, b2uExpand_lt2 j v⟩
    have hds : d ≠ s := b2uExpand_hds u j v
    have hy_c : y c = bit := by
      have h1 : ¬∃ v' ∈ vs, u ⟨v'.val, b2uExpand_lt1 j v'⟩ = c := fun ⟨_, _, h⟩ => hua _ _ h
      have h2 : ¬∃ v' ∈ vs, u ⟨v'.val + 2 ^ j.val, b2uExpand_lt2 j v'⟩ = c :=
        fun ⟨_, _, h⟩ => hua _ _ h
      dsimp only [y]; simp only [h1, h2, ↓reduceDIte]; exact ha_val v
    have hy_s : y s = decide (v.val = cur) := by
      have h1 : ¬∃ v' ∈ vs, u ⟨v'.val, b2uExpand_lt1 j v'⟩ = s := by
        rintro ⟨v', hv', h⟩
        dsimp only [s] at h
        have hval := congrArg Fin.val (u.injective h)
        simp only at hval
        exact hv_not (Fin.ext hval ▸ hv')
      have h2 : ¬∃ v' ∈ vs, u ⟨v'.val + 2 ^ j.val, b2uExpand_lt2 j v'⟩ = s := by
        rintro ⟨v', _, h⟩
        dsimp only [s] at h
        have hval := congrArg Fin.val (u.injective h)
        simp only at hval
        have := v.isLt; omega
      dsimp only [y]; simp only [h1, h2, ↓reduceDIte]; exact hu_val ⟨v.val, b2uExpand_lt1 j v⟩
    have hy_d : y d = false := by
      have h1 : ¬∃ v' ∈ vs, u ⟨v'.val, b2uExpand_lt1 j v'⟩ = d := by
        rintro ⟨v', _, h⟩
        dsimp only [d] at h
        have hval := congrArg Fin.val (u.injective h)
        simp only at hval
        have := v'.isLt; omega
      have h2 : ¬∃ v' ∈ vs, u ⟨v'.val + 2 ^ j.val, b2uExpand_lt2 j v'⟩ = d := by
        rintro ⟨v', hv', h⟩
        dsimp only [d] at h
        have hval := congrArg Fin.val (u.injective h)
        simp only at hval
        exact hv_not ((Fin.ext (by omega) : v' = v) ▸ hv')
      dsimp only [y]; simp only [h1, h2, ↓reduceDIte]
      rw [show d = u ⟨v.val + 2 ^ j.val, b2uExpand_lt2 j v⟩ from rfl,
        hu_val ⟨v.val + 2 ^ j.val, b2uExpand_lt2 j v⟩]
      exact decide_eq_false (by dsimp only; omega)
    congr 1; funext w
    by_cases hws : w = s
    · subst hws
      have hex1 : ∃ v' ∈ vs ++ [v], u ⟨v'.val, b2uExpand_lt1 j v'⟩ = s := ⟨v, by simp, rfl⟩
      simp only [Function.update_self, Function.update_of_ne hds.symm, hy_c, hy_s, hy_d,
        Bool.false_xor, hex1, ↓reduceDIte]
      have hv_eq : (Classical.choose hex1).val = v.val := by
        have := congrArg Fin.val (u.injective (Classical.choose_spec hex1).2)
        simpa using this
      rw [hv_eq]
      cases bit <;> cases decide (v.val = cur) <;> rfl
    · by_cases hwd : w = d
      · subst hwd
        have hnex1 : ¬∃ v' ∈ vs ++ [v], u ⟨v'.val, b2uExpand_lt1 j v'⟩ = d := by
          rintro ⟨v', _, h⟩
          have hval := congrArg Fin.val (u.injective h)
          simp only at hval
          have := v'.isLt; omega
        have hex2 : ∃ v' ∈ vs ++ [v], u ⟨v'.val + 2 ^ j.val, b2uExpand_lt2 j v'⟩ = d :=
          ⟨v, by simp, rfl⟩
        simp only [Function.update_of_ne hds, Function.update_self, hy_c, hy_s, hy_d,
          Bool.false_xor, hnex1, ↓reduceDIte, hex2]
        have hv_eq : (Classical.choose hex2).val = v.val := by
          have hval := congrArg Fin.val (u.injective (Classical.choose_spec hex2).2)
          simp only at hval; omega
        rw [hv_eq]
        cases bit <;> cases decide (v.val = cur) <;> rfl
      · rw [Function.update_of_ne hws, Function.update_of_ne hwd]
        dsimp only [y]
        have hiff1 : (∃ v' ∈ vs, u ⟨v'.val, b2uExpand_lt1 j v'⟩ = w) ↔
            (∃ v' ∈ vs ++ [v], u ⟨v'.val, b2uExpand_lt1 j v'⟩ = w) := by
          constructor
          · rintro ⟨v', hv', h⟩; exact ⟨v', List.mem_append_left _ hv', h⟩
          · rintro ⟨v', hv', h⟩
            rcases List.mem_append.mp hv' with h1 | h2
            · exact ⟨v', h1, h⟩
            · rw [List.mem_singleton] at h2; subst h2; exact absurd h.symm hws
        have hiff2 : (∃ v' ∈ vs, u ⟨v'.val + 2 ^ j.val, b2uExpand_lt2 j v'⟩ = w) ↔
            (∃ v' ∈ vs ++ [v], u ⟨v'.val + 2 ^ j.val, b2uExpand_lt2 j v'⟩ = w) := by
          constructor
          · rintro ⟨v', hv', h⟩; exact ⟨v', List.mem_append_left _ hv', h⟩
          · rintro ⟨v', hv', h⟩
            rcases List.mem_append.mp hv' with h1 | h2
            · exact ⟨v', h1, h⟩
            · rw [List.mem_singleton] at h2; subst h2; exact absurd h.symm hwd
        by_cases ha1 : ∃ v' ∈ vs, u ⟨v'.val, b2uExpand_lt1 j v'⟩ = w
        · have hb1 := hiff1.mp ha1
          simp only [ha1, hb1, ↓reduceDIte]
          have hv_eq : (Classical.choose ha1).val = (Classical.choose hb1).val := by
            have := congrArg Fin.val
              (u.injective ((Classical.choose_spec ha1).2.trans (Classical.choose_spec hb1).2.symm))
            simpa using this
          rw [hv_eq]
        · have hb1 : ¬∃ v' ∈ vs ++ [v], u ⟨v'.val, b2uExpand_lt1 j v'⟩ = w :=
            fun h => ha1 (hiff1.mpr h)
          simp only [ha1, hb1, ↓reduceDIte]
          by_cases ha2 : ∃ v' ∈ vs, u ⟨v'.val + 2 ^ j.val, b2uExpand_lt2 j v'⟩ = w
          · have hb2 := hiff2.mp ha2
            simp only [ha2, hb2, ↓reduceDIte]
            have hv_eq : (Classical.choose ha2).val = (Classical.choose hb2).val := by
              have hval := congrArg Fin.val (u.injective
                ((Classical.choose_spec ha2).2.trans (Classical.choose_spec hb2).2.symm))
              simp only at hval; omega
            rw [hv_eq]
          · have hb2 : ¬∃ v' ∈ vs ++ [v], u ⟨v'.val + 2 ^ j.val, b2uExpand_lt2 j v'⟩ = w :=
              fun h => ha2 (hiff2.mpr h)
            simp only [ha2, hb2, ↓reduceDIte]

/-- Step A of binary-to-unary conversion:
`|0^{2^n}⟩_u |x⟩_b |0^{2^n}⟩_a ↦ |e_{val(x)}⟩_u |x⟩_b |0^{2^n}⟩_a`. -/
noncomputable def b2uStepA {N n : ℕ}
    (u : Fin (2 ^ n) ↪ Fin N) (b : Fin n ↪ Fin N) (a : Fin (2 ^ n) ↪ Fin N)
    (hua : ∀ i j, u i ≠ a j) (hba : ∀ i j, b i ≠ a j) : Circuit N :=
  let pre := b2uPreFanout b a hba
  let layers := ((List.finRange n).map (b2uExpandLayer u a hua)).flatten
  pre ++ [notGate (u ⟨0, Nat.one_le_pow n 2 (by omega)⟩)] ++ layers ++ dagger pre

theorem b2uStepA_props {N n : ℕ}
    (u : Fin (2 ^ n) ↪ Fin N) (b : Fin n ↪ Fin N) (a : Fin (2 ^ n) ↪ Fin N)
    (hua : ∀ i j, u i ≠ a j) (hba : ∀ i j, b i ≠ a j) :
    IsElementary (b2uStepA u b a hua hba) ∧
    (∀ w, CircuitTouches (b2uStepA u b a hua hba) w →
      (∃ i, u i = w) ∨ (∃ i, b i = w) ∨ (∃ i, a i = w)) ∧
    circuitSize (b2uStepA u b a hua hba) ≤ 93 * 2 ^ n ∧
    circuitDepth (b2uStepA u b a hua hba) ≤ 93 * n + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine isElementary_append.mpr ⟨isElementary_append.mpr ⟨isElementary_append.mpr
      ⟨isElementary_b2uPreFanout b a hba, isElementary_notGate _⟩, ?_⟩,
      isElementary_dagger (isElementary_b2uPreFanout b a hba)⟩
    rw [isElementary_flatten]
    intro C hC; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC
    exact (b2uExpandLayer_props u a hua j).1
  · intro w hw
    rcases (circuitTouches_append _ _ w).mp hw with h1 | h4
    · rcases (circuitTouches_append _ _ w).mp h1 with h12 | h3
      · rcases (circuitTouches_append _ _ w).mp h12 with h1' | h2'
        · rcases circuitTouches_b2uPreFanout b a hba w h1' with hb' | ha'
          · exact Or.inr (Or.inl hb')
          · exact Or.inr (Or.inr ha')
        · rw [circuitTouches_notGate_iff] at h2'; exact Or.inl ⟨_, h2'.symm⟩
      · rw [circuitTouches_flatten] at h3
        obtain ⟨C, hC, hwC⟩ := h3; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC
        rcases (b2uExpandLayer_props u a hua j).2.1 w hwC with hu' | ha'
        · exact Or.inl hu'
        · exact Or.inr (Or.inr ha')
    · rw [circuitTouches_dagger] at h4
      rcases circuitTouches_b2uPreFanout b a hba w h4 with hb' | ha'
      · exact Or.inr (Or.inl hb')
      · exact Or.inr (Or.inr ha')
  · simp only [b2uStepA, circuitSize_append, circuitSize_cons, circuitSize_nil,
      circuitSize_dagger, circuitSize_b2uPreFanout, circuitSize_flatten, List.map_map]
    have hlayers : ((List.finRange n).map (circuitSize ∘ b2uExpandLayer u a hua)).sum ≤
        91 * (2 ^ n - 1) := by
      have hgen : ∀ (L : List (Fin n)),
          (L.map (circuitSize ∘ b2uExpandLayer u a hua)).sum ≤
            91 * (L.map fun j : Fin n => 2 ^ j.val).sum := by
        intro L
        induction L with
        | nil => simp
        | cons j L ih =>
          simp only [List.map_cons, List.sum_cons, Function.comp_apply, mul_add]
          exact Nat.add_le_add (b2uExpandLayer_props u a hua j).2.2.1 ih
      simpa [sum_two_pow_finRange] using hgen (List.finRange n)
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    omega
  · have hpre := circuitDepth_b2uPreFanout_le b a hba
    have hlayers : circuitDepth ((List.finRange n).map (b2uExpandLayer u a hua)).flatten ≤
        91 * n := by
      have hgen : ∀ (js : List (Fin n)),
          circuitDepth (js.map (b2uExpandLayer u a hua)).flatten ≤ 91 * js.length := by
        intro js
        induction js with
        | nil => simp
        | cons j js ih =>
          simp only [List.map_cons, List.flatten_cons, List.length_cons]
          have h1 := (b2uExpandLayer_props u a hua j).2.2.2
          calc circuitDepth (b2uExpandLayer u a hua j ++ (js.map _).flatten)
              ≤ circuitDepth (b2uExpandLayer u a hua j) + circuitDepth (js.map _).flatten :=
                circuitDepth_append_le _ _
            _ ≤ 91 + 91 * js.length := Nat.add_le_add h1 ih
            _ = 91 * (js.length + 1) := by omega
      simpa using hgen (List.finRange n)
    calc circuitDepth (b2uStepA u b a hua hba)
        ≤ circuitDepth (b2uPreFanout b a hba ++
            [notGate (u ⟨0, Nat.one_le_pow n 2 (by omega)⟩)] ++
            ((List.finRange n).map (b2uExpandLayer u a hua)).flatten) +
            circuitDepth (dagger (b2uPreFanout b a hba)) := circuitDepth_append_le _ _
      _ ≤ (circuitDepth (b2uPreFanout b a hba) +
            circuitDepth [notGate (u ⟨0, Nat.one_le_pow n 2 (by omega)⟩)] +
            circuitDepth ((List.finRange n).map (b2uExpandLayer u a hua)).flatten) +
            circuitDepth (b2uPreFanout b a hba) := by
          rw [circuitDepth_dagger]
          refine Nat.add_le_add_right ?_ _
          exact le_trans (circuitDepth_append_le _ _)
            (Nat.add_le_add_right (circuitDepth_append_le _ _) _)
      _ ≤ (n + 1 + 91 * n) + n := by
          have hs := circuitDepth_singleton_le (notGate (u ⟨0, Nat.one_le_pow n 2 (by omega)⟩))
          omega
      _ = 93 * n + 1 := by omega

private theorem nat_mod_two_pow_succ (v m : ℕ) :
    v % 2 ^ (m + 1) = v % 2 ^ m + if v.testBit m then 2 ^ m else 0 := by
  have hpos : 0 < 2 ^ m := by positivity
  have h1 := Nat.div_add_mod v (2 ^ m)
  have h2 := Nat.div_add_mod (v / 2 ^ m) 2
  have hmod1 : v % 2 ^ m < 2 ^ m := Nat.mod_lt v hpos
  have hmod2 : (v / 2 ^ m) % 2 < 2 := Nat.mod_lt _ (by omega)
  have htb : v.testBit m = decide ((v / 2 ^ m) % 2 = 1) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ m) with h | h <;> simp [h]
  rw [htb]
  have hrhs_lt : v % 2 ^ m + 2 ^ m * ((v / 2 ^ m) % 2) < 2 ^ (m + 1) := by
    rw [pow_succ']; nlinarith
  have hv_eq : v = 2 ^ (m + 1) * ((v / 2 ^ m) / 2) + (v % 2 ^ m + 2 ^ m * ((v / 2 ^ m) % 2)) := by
    rw [pow_succ']; nlinarith
  have hmod : v % 2 ^ (m + 1) = v % 2 ^ m + 2 ^ m * ((v / 2 ^ m) % 2) := by
    conv_lhs => rw [hv_eq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrhs_lt]
  rw [hmod]
  have h01 : (v / 2 ^ m) % 2 = 0 ∨ (v / 2 ^ m) % 2 = 1 := by omega
  rcases h01 with h0 | h1'
  · simp [h0]
  · simp [h1']

theorem eval_b2uStepA {N n : ℕ}
    (u : Fin (2 ^ n) ↪ Fin N) (b : Fin n ↪ Fin N) (a : Fin (2 ^ n) ↪ Fin N)
    (hub : ∀ i j, u i ≠ b j) (hua : ∀ i j, u i ≠ a j) (hba : ∀ i j, b i ≠ a j)
    (x : Fin N → Bool) (hu0 : ∀ k, x (u k) = false) (ha0 : ∀ k, x (a k) = false) :
    Circuit.eval (b2uStepA u b a hua hba) (ket x) =
      ket (fun w =>
        if h : ∃ k : Fin (2 ^ n), u k = w then
          decide ((Classical.choose h).val = bitStringToNat (x ∘ b))
        else x w) := by
  let pre := b2uPreFanout b a hba
  let y0 : Fin N → Bool := fun w =>
    if h : ∃ j : Fin n, ∃ v : Fin (2 ^ j.val),
        a ⟨u2bAncIdx j.val v.val, u2bAncIdx_lt j.isLt v.isLt⟩ = w then
      x (b ⟨n - 1 - (Classical.choose h).val, by omega⟩)
    else x w
  have hpre : Circuit.eval pre (ket x) = ket y0 := eval_b2uPreFanout b a hba x ha0
  let y1 : Fin N → Bool := Function.update y0 (u ⟨0, Nat.one_le_pow n 2 (by omega)⟩) true
  have hy0_u : ∀ k : Fin (2 ^ n), y0 (u k) = false := fun k => by
    dsimp only [y0]
    have hna : ¬∃ j : Fin n, ∃ v : Fin (2 ^ j.val),
        a ⟨u2bAncIdx j.val v.val, u2bAncIdx_lt j.isLt v.isLt⟩ = u k :=
      fun ⟨_, _, hv⟩ => hua k _ hv.symm
    simp only [hna, ↓reduceDIte]; exact hu0 k
  have hnot : Circuit.eval [notGate (u ⟨0, Nat.one_le_pow n 2 (by omega)⟩)] (ket y0) = ket y1 := by
    rw [actsClassically_apply (actsClassically_notGate _), hy0_u]
    rfl
  have hy1_u : ∀ k : Fin (2 ^ n), y1 (u k) = decide (k.val = 0) := fun k => by
    dsimp only [y1]
    by_cases hk : k.val = 0
    · have hk0 : k = ⟨0, Nat.one_le_pow n 2 (by omega)⟩ := Fin.ext hk
      rw [hk0]; simp
    · have hne : u k ≠ u ⟨0, Nat.one_le_pow n 2 (by omega)⟩ := fun h =>
        hk (congrArg Fin.val (u.injective h))
      rw [Function.update_of_ne hne, hy0_u, decide_eq_false hk]
  have hy1_a : ∀ (j : Fin n) (v : Fin (2 ^ j.val)),
      y1 (a ⟨u2bAncIdx j.val v.val, u2bAncIdx_lt j.isLt v.isLt⟩) =
        x (b ⟨n - 1 - j.val, by omega⟩) := fun j v => by
    dsimp only [y1]
    rw [Function.update_of_ne (hua _ _).symm]
    dsimp only [y0]
    have hex : ∃ j' : Fin n, ∃ v' : Fin (2 ^ j'.val),
        a ⟨u2bAncIdx j'.val v'.val, u2bAncIdx_lt j'.isLt v'.isLt⟩ =
          a ⟨u2bAncIdx j.val v.val, u2bAncIdx_lt j.isLt v.isLt⟩ := ⟨j, v, rfl⟩
    simp only [hex, ↓reduceDIte]
    obtain ⟨v', hv'⟩ := Classical.choose_spec hex
    have hidx := a.injective hv'
    simp only [Fin.mk.injEq] at hidx
    have hjeq := (u2bAncIdx_injective v'.isLt v.isLt hidx).1
    congr 2; exact Fin.ext (by simp only; rw [hjeq])
  have hprefix : ∀ (m : ℕ) (hm : m ≤ n),
      Circuit.eval (((List.finRange n).take m).map (b2uExpandLayer u a hua)).flatten (ket y1) =
        ket (fun w =>
          if h : ∃ k : Fin (2 ^ n), u k = w then
            decide ((Classical.choose h).val = bitStringToNat (x ∘ b) % 2 ^ m)
          else y1 w) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [List.take_zero, List.map_nil, List.flatten_nil, Circuit.eval_nil,
        pow_zero, Nat.mod_one]
      congr 1; funext w
      split_ifs with h
      · obtain ⟨k, rfl⟩ := h
        have hch : Classical.choose (⟨k, rfl⟩ : ∃ k' : Fin (2 ^ n), u k' = u k) = k :=
          u.injective (Classical.choose_spec (⟨k, rfl⟩ : ∃ k' : Fin (2 ^ n), u k' = u k))
        rw [hch, hy1_u]
      · rfl
    | succ m ih =>
      intro hm
      have hm' : m < (List.finRange n).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hm', List.map_append, List.flatten_append,
        List.map_singleton, List.flatten_singleton, Circuit.eval_append, ih (by omega)]
      have hget : (List.finRange n)[m]'hm' = ⟨m, by omega⟩ := by simp
      rw [hget]
      set cur := bitStringToNat (x ∘ b) % 2 ^ m
      set bit := x (b ⟨n - 1 - m, by omega⟩)
      have hbit_eq : bit = (bitStringToNat (x ∘ b)).testBit m := by
        have htb := congrFun (natToBitString_bitStringToNat (x ∘ b)) ⟨n - 1 - m, by omega⟩
        rw [natToBitString_testBit] at htb
        simp only [Function.comp_apply] at htb
        have heq : n - 1 - (n - 1 - m) = m := by omega
        rw [heq] at htb
        exact htb.symm
      have hmod_step : bitStringToNat (x ∘ b) % 2 ^ (m + 1) =
          cur + if bit then 2 ^ m else 0 := by
        rw [hbit_eq]; exact nat_mod_two_pow_succ (bitStringToNat (x ∘ b)) m
      have hcur_lt : cur < 2 ^ m := Nat.mod_lt _ (by positivity)
      rw [eval_b2uExpandLayer u a hua ⟨m, by omega⟩ _ bit cur hcur_lt
        (fun v => by
          have hnu : ¬∃ k : Fin (2 ^ n),
              u k = a ⟨u2bAncIdx m v.val, u2bAncIdx_lt (by omega) v.isLt⟩ :=
            fun ⟨k, hk⟩ => hua k _ hk
          simp only [hnu, ↓reduceDIte]
          exact hy1_a ⟨m, by omega⟩ v)
        (fun k => by
          have hex : ∃ k' : Fin (2 ^ n), u k' = u k := ⟨k, rfl⟩
          simp only [hex, ↓reduceDIte]
          have hch : Classical.choose hex = k := u.injective (Classical.choose_spec hex)
          rw [hch])]
      congr 1; funext w
      by_cases hw : ∃ k : Fin (2 ^ n), u k = w
      · simp only [hw, ↓reduceDIte, hmod_step]
      · simp only [hw, ↓reduceDIte]
  have hfull := hprefix n le_rfl
  rw [List.take_of_length_le (by simp)] at hfull
  have hmod_full : bitStringToNat (x ∘ b) % 2 ^ n = bitStringToNat (x ∘ b) :=
    Nat.mod_eq_of_lt (bitStringToNat_lt (x ∘ b))
  rw [hmod_full] at hfull
  let S : Finset (Fin N) := (Finset.univ.image b) ∪ (Finset.univ.image a)
  have hS : ∀ w, CircuitTouches pre w → w ∈ S := fun w hw => by
    rcases circuitTouches_b2uPreFanout b a hba w hw with ⟨i, rfl⟩ | ⟨k, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem b (Finset.mem_univ i))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem a (Finset.mem_univ k))
  let y_mid : Fin N → Bool := fun w =>
    if h : ∃ k : Fin (2 ^ n), u k = w then
      decide ((Classical.choose h).val = bitStringToNat (x ∘ b))
    else y1 w
  have hagree : ∀ w ∈ S, y_mid w = y0 w := fun w hw => by
    have hnu : ¬∃ k : Fin (2 ^ n), u k = w := by
      rintro ⟨k, rfl⟩
      rcases Finset.mem_union.mp hw with hb' | ha'
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hb'; exact hub k i hi.symm
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ha'; exact hua k j hj.symm
    dsimp only [y_mid]
    simp only [hnu, ↓reduceDIte]
    dsimp only [y1]
    exact Function.update_of_ne (fun heq => hnu ⟨_, heq.symm⟩) _ _
  have hdag := eval_dagger_of_agree_on_set hS hpre hagree
  simp only [b2uStepA, Circuit.eval_append]
  rw [hpre, hnot, hfull, hdag]
  congr 1; funext w
  by_cases hwS : w ∈ S
  · have hnu : ¬∃ k : Fin (2 ^ n), u k = w := by
      rintro ⟨k, rfl⟩
      rcases Finset.mem_union.mp hwS with hb' | ha'
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hb'; exact hub k i hi.symm
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ha'; exact hua k j hj.symm
    simp [hwS, hnu]
  · simp only [hwS, ↓reduceIte]
    dsimp only [y_mid]
    by_cases hu : ∃ k : Fin (2 ^ n), u k = w
    · simp only [hu, ↓reduceDIte]
    · simp only [hu, ↓reduceDIte]
      dsimp only [y1]
      rw [Function.update_of_ne (fun heq => hu ⟨_, heq.symm⟩)]
      dsimp only [y0]
      have hna : ¬∃ j : Fin n, ∃ v : Fin (2 ^ j.val),
          a ⟨u2bAncIdx j.val v.val, u2bAncIdx_lt j.isLt v.isLt⟩ = w := fun ⟨_, _, hv⟩ =>
        hwS (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hv⟩))
      simp [hna]

end Papers.arxiv_2506_16964
