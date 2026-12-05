module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaisei Kishi, Kazuki Kai, Yuto Nakashima,
   Shunsuke Inenaga, Hideo Bannai, "Nyldon Factorization of Thue-Morse Words and Fibonacci
   Words", arXiv:2507.23659, https://arxiv.org/abs/2507.23659. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Cslib.Foundations.Data.OmegaSequence.Topology
public import Papers.arxiv_2507_23659.Nyldon

import CslibFrontier.Foundations.Data.List.Lex

/-!
# Nyldon Factorization of Finite Fibonacci Words

This module formalizes the Fibonacci word definitions from Section 2 (`main.tex:199-205`) and
all results of Section 3 (`main.tex:214-286`) of `arXiv:2507.23659` over the binary alphabet
`Bool` (`false` represents `a` and `true` represents `b`, with `false < true`):
* `fibWord` (`F_k`), `fibTail` (`H_k = F_k[2..f_k]`), and `infFibWord` (`\mathcal{F}`).
* `fibTail_isNyldon` and `fibTail_lnps` (Lemma `\ref{finbonaccisuffix_nyldon}`, `main.tex:241-244`).
* `nyldonFactorization_fibWord` (Theorem `\ref{thm:NylF_finite-Fib}`, `main.tex:232-234`):
  for every `k ≥ 2`, `NF(F_k) = [a, F_k[2..f_k]]`.
-/

public section

namespace Papers.arxiv_2507_23659

open Cslib Cslib.ωSequence

/-- The `k`-th finite Fibonacci word `F_k` over `{a, b}` (`false = a`, `true = b`), defined by
`F_0 = b`, `F_1 = a`, and `F_k = F_{k-1} · F_{k-2}` for `k ≥ 2` (`main.tex:200-202`). -/
def fibWord : ℕ → List Bool
  | 0 => [true]
  | 1 => [false]
  | k + 2 => fibWord (k + 1) ++ fibWord k

@[simp]
theorem fibWord_zero : fibWord 0 = [true] := by rfl

@[simp]
theorem fibWord_one : fibWord 1 = [false] := by rfl

@[simp]
theorem fibWord_add_two (k : ℕ) : fibWord (k + 2) = fibWord (k + 1) ++ fibWord k := by rfl

/-- The suffix `H_k = F_k[2..f_k]` obtained by deleting the first letter of `F_k`
(`main.tex:239`). -/
def fibTail (k : ℕ) : List Bool := (fibWord k).tail

/-- Every Fibonacci word `F_k` has length at least `k`. -/
theorem le_fibWord_length : ∀ k : ℕ, k ≤ (fibWord k).length
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    have h1 := le_fibWord_length (k + 1)
    have h2 : 1 ≤ (fibWord k).length := by
      cases k with
      | zero => simp
      | succ m =>
        have := le_fibWord_length (m + 1)
        omega
    simp only [fibWord_add_two, List.length_append]
    omega

/-- Every Fibonacci word `F_k` is nonempty. -/
theorem fibWord_ne_nil : ∀ k : ℕ, fibWord k ≠ []
  | 0 => by simp
  | 1 => by simp
  | k + 2 => List.append_ne_nil_of_left_ne_nil (fibWord_ne_nil (k + 1)) _

/-- For every `k ≥ 1`, `F_k` starts with `a` (`false`), i.e., `F_k = a :: H_k`. -/
theorem fibWord_eq_false_cons_fibTail : ∀ {k : ℕ}, 1 ≤ k → fibWord k = false :: fibTail k
  | 0, hk => absurd hk (by omega)
  | 1, _ => rfl
  | k + 2, _ => by
    have ih := fibWord_eq_false_cons_fibTail (k := k + 1) (by omega)
    simp only [fibTail, fibWord_add_two]
    rw [ih, List.cons_append, List.tail_cons]

/-- Recurrence `H_{k+2} = H_{k+1} ++ [a] ++ H_k` for all `k ≥ 1` (`main.tex:262`). -/
theorem fibTail_add_two {k : ℕ} (hk : 1 ≤ k) :
    fibTail (k + 2) = fibTail (k + 1) ++ [false] ++ fibTail k := by
  have h1 := fibWord_eq_false_cons_fibTail (k := k + 1) (by omega)
  have h2 := fibWord_eq_false_cons_fibTail hk
  conv_lhs => simp only [fibTail, fibWord_add_two]
  rw [h1, h2, List.cons_append, List.tail_cons, List.append_assoc, List.singleton_append]

/-- For every `k ≥ 2`, `H_k` starts with `b` (`true`). -/
theorem fibTail_head_true : ∀ {k : ℕ}, 2 ≤ k → ∃ rest, fibTail k = true :: rest
  | 0, hk => absurd hk (by omega)
  | 1, hk => absurd hk (by omega)
  | 2, _ => ⟨[], rfl⟩
  | 3, _ => ⟨[false], rfl⟩
  | k + 4, _ => by
    obtain ⟨rest, hrest⟩ := fibTail_head_true (k := k + 3) (by omega)
    rw [fibTail_add_two (k := k + 2) (by omega), hrest]
    exact ⟨rest ++ [false] ++ fibTail (k + 2), rfl⟩

/-- For every `k ≥ 2`, `H_k` is nonempty. -/
theorem fibTail_ne_nil {k : ℕ} (hk : 2 ≤ k) : fibTail k ≠ [] := by
  obtain ⟨rest, hrest⟩ := fibTail_head_true hk
  rw [hrest]
  exact List.cons_ne_nil true rest

/-- For every `k ≥ 1`, `F_k` is a prefix of `F_{k+1}`. -/
theorem fibWord_prefix_succ {k : ℕ} (hk : 1 ≤ k) : fibWord k <+: fibWord (k + 1) := by
  cases k with
  | zero => omega
  | succ m => exact ⟨fibWord m, rfl⟩

/-- For every `1 ≤ m ≤ n`, `F_m` is a prefix of `F_n`. -/
theorem fibWord_prefix_of_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : fibWord m <+: fibWord n := by
  induction hmn with
  | refl => exact List.prefix_refl _
  | @step k hmk ih => exact ih.trans (fibWord_prefix_succ (le_trans hm hmk))

/-- The infinite Fibonacci word `\mathcal{F} = \lim_{k \to \infty} F_k` (`main.tex:204`). -/
def infFibWord : ωSequence Bool :=
  fun n ↦ (fibWord (n + 1))[n]'(by have := le_fibWord_length (n + 1); omega)

/-- For every `k ≥ 1`, `F_k` is the prefix of length `|F_k|` of `\mathcal{F}`. -/
theorem infFibWord_take_fibWord_length {k : ℕ} (hk : 1 ≤ k) :
    infFibWord.take (fibWord k).length = fibWord k := by
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  rw [ωSequence.take_get i (fibWord k).length infFibWord hi₁]
  change (fibWord (i + 1))[i]'(by have := le_fibWord_length (i + 1); omega) = (fibWord k)[i]
  by_cases hik : i + 1 ≤ k
  · obtain ⟨r, hr⟩ := fibWord_prefix_of_le (by omega) hik
    have hi_lt : i < (fibWord (i + 1)).length := by
      have := le_fibWord_length (i + 1); omega
    simpa [← hr] using (List.getElem_append_left hi_lt (bs := r)).symm
  · obtain ⟨r, hr⟩ := fibWord_prefix_of_le hk (by omega : k ≤ i + 1)
    simpa [← hr] using List.getElem_append_left hi₂ (bs := r)

/-- `\mathcal{F}` is the topological limit of the finite Fibonacci words `F_k` in
`Cslib.ωSequence Bool` (`main.tex:204`). -/
theorem tendsto_fibWord_infFibWord :
    Filter.Tendsto (fun k ↦ fibWord k ++ω ωSequence.const false)
      Filter.atTop (nhds infFibWord) := by
  rw [tendsto_nhds]
  intro s hs hmem
  obtain ⟨ys, n, hinf_cyl, hcyl_sub⟩ := ωSequence.nhds_cylinders hmem hs
  rw [ωSequence.cylinder_def] at hinf_cyl
  change ∀ᶠ k in Filter.atTop, (fibWord k ++ω ωSequence.const false) ∈ s
  rw [Filter.eventually_atTop]
  refine ⟨max n 1, fun k hk => hcyl_sub ?_⟩
  rw [ωSequence.cylinder_def]
  intro i hi
  have hk1 : 1 ≤ k := le_trans (le_max_right n 1) hk
  have hkn : n ≤ k := le_trans (le_max_left n 1) hk
  have hi_lt : i < (fibWord k).length := by
    have := le_fibWord_length k
    omega
  have htake := infFibWord_take_fibWord_length hk1
  have hget : (fibWord k)[i] = infFibWord i := by
    have hi_take : i < (infFibWord.take (fibWord k).length).length := by simp [hi_lt]
    have h1 : (infFibWord.take (fibWord k).length)[i]'hi_take = (fibWord k)[i] := by
      simp [htake]
    rw [ωSequence.take_get i (fibWord k).length infFibWord hi_take] at h1
    exact h1.symm
  rw [ωSequence.get_append_left i (fibWord k) (ωSequence.const false) hi_lt, hget]
  exact hinf_cyl i hi

section FibNyldon

/-- Simultaneous induction proving both parts of Lemma `\ref{finbonaccisuffix_nyldon}`
(`main.tex:241-244`). -/
private theorem fibTail_nyldon_induction :
    ∀ k : ℕ, 2 ≤ k →
      IsNyldon (fibTail k) ∧ IsNyldon (fibTail k ++ [false]) ∧
      (4 ≤ k →
        IsLongestNyldonProperSuffix (fibTail k) (fibTail (k - 2)) ∧
        IsLongestNyldonProperSuffix (fibTail k ++ [false]) (fibTail (k - 2) ++ [false])) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    -- Base cases `k = 2, 3, 4`
    have hb : IsNyldon [true] := isNyldon_singleton true
    have ha : IsNyldon [false] := isNyldon_singleton false
    have hba : IsNyldon [true, false] ∧ IsLongestNyldonProperSuffix [true, false] [false] :=
      isNyldon_and_lnps_of_split_singleton ha (by decide)
    have hbaa : IsNyldon [true, false, false] ∧
        IsLongestNyldonProperSuffix [true, false, false] [false] :=
      isNyldon_and_lnps_of_split_of_lnps hba.1 ha hba.2 (by decide) le_rfl
    have hbaab : IsNyldon [true, false, false, true] ∧
        IsLongestNyldonProperSuffix [true, false, false, true] [true] :=
      isNyldon_and_lnps_of_split_of_lnps hbaa.1 hb hbaa.2 (by decide) (by decide)
    have hbaaba : IsNyldon [true, false, false, true, false] ∧
        IsLongestNyldonProperSuffix [true, false, false, true, false] [true, false] :=
      isNyldon_and_lnps_of_split_of_lnps hbaa.1 hba.1 hbaa.2 (by decide) (by decide)
    match k with
    | 0 => omega
    | 1 => omega
    | 2 =>
      refine ⟨hb, hba.1, fun h4 => absurd h4 (by omega)⟩
    | 3 =>
      refine ⟨hba.1, hbaa.1, fun h4 => absurd h4 (by omega)⟩
    | 4 =>
      refine ⟨hbaab.1, hbaaba.1, fun _ => ⟨hbaab.2, hbaaba.2⟩⟩
    | m + 5 =>
      -- Induction step for `k = m + 5 ≥ 5`
      have ihm4 := ih (m + 4) (by omega) (by omega)
      have ihm3 := ih (m + 3) (by omega) (by omega)
      have hp_ny : IsNyldon (fibTail (m + 4) ++ [false]) := ihm4.2.1
      have hp_lnps : IsLongestNyldonProperSuffix (fibTail (m + 4) ++ [false])
          (fibTail (m + 2) ++ [false]) := (ihm4.2.2 (by omega)).2
      have hs1_ny : IsNyldon (fibTail (m + 3)) := ihm3.1
      have hs2_ny : IsNyldon (fibTail (m + 3) ++ [false]) := ihm3.2.1
      -- `H_{m+3} = (H_{m+2} ++ [a]) ++ H_{m+1}` gives `H_{m+2} ++ [a] ≤ H_{m+3}` and `≤ H_{m+3}·a`
      have hrec3 : fibTail (m + 3) = (fibTail (m + 2) ++ [false]) ++ fibTail (m + 1) :=
        fibTail_add_two (k := m + 1) (by omega)
      have hbound1 : fibTail (m + 2) ++ [false] ≤ fibTail (m + 3) :=
        List.isPrefix_le ⟨fibTail (m + 1), hrec3.symm⟩
      have hbound2 : fibTail (m + 2) ++ [false] ≤ fibTail (m + 3) ++ [false] :=
        List.isPrefix_le ⟨fibTail (m + 1) ++ [false], by rw [← List.append_assoc, ← hrec3]⟩
      -- `H_{m+4} = (H_{m+3} ++ [a]) ++ H_{m+2}` gives `H_{m+3} < H_{m+4} ++ [a]` and
      -- `H_{m+3} ++ [a] < H_{m+4} ++ [a]`
      have hrec4 : fibTail (m + 4) = (fibTail (m + 3) ++ [false]) ++ fibTail (m + 2) :=
        fibTail_add_two (k := m + 2) (by omega)
      have hlt1 : fibTail (m + 3) < fibTail (m + 4) ++ [false] := by
        rw [hrec4, List.append_assoc, List.append_assoc]
        exact lex_lt_append_right (fibTail (m + 3)) (by simp)
      have hlt2 : fibTail (m + 3) ++ [false] < fibTail (m + 4) ++ [false] := by
        rw [hrec4, List.append_assoc]
        exact lex_lt_append_right (fibTail (m + 3) ++ [false]) (by simp)
      -- Apply the master lemma to `H_{m+5} = (H_{m+4} ++ [a]) ++ H_{m+3}`
      have hrec5 : fibTail (m + 5) = (fibTail (m + 4) ++ [false]) ++ fibTail (m + 3) :=
        fibTail_add_two (k := m + 3) (by omega)
      have hmain1 := isNyldon_and_lnps_of_split_of_lnps hp_ny hs1_ny hp_lnps hlt1 hbound1
      rw [← hrec5] at hmain1
      -- Apply the master lemma to `H_{m+5} ++ [a] = (H_{m+4} ++ [a]) ++ (H_{m+3} ++ [a])`
      have hrec5a : fibTail (m + 5) ++ [false] =
          (fibTail (m + 4) ++ [false]) ++ (fibTail (m + 3) ++ [false]) := by
        rw [hrec5, List.append_assoc]
      have hmain2 := isNyldon_and_lnps_of_split_of_lnps hp_ny hs2_ny hp_lnps hlt2 hbound2
      rw [← hrec5a] at hmain2
      exact ⟨hmain1.1, hmain2.1, fun _ => ⟨hmain1.2, hmain2.2⟩⟩

/-- **Lemma 3 (i)** (`\ref{finbonaccisuffix_nyldon}`, `main.tex:241-244`):
For every `k ≥ 2`, both `H_k` and `H_k · a` are Nyldon words. -/
theorem fibTail_isNyldon {k : ℕ} (hk : 2 ≤ k) :
    IsNyldon (fibTail k) ∧ IsNyldon (fibTail k ++ [false]) :=
  ⟨(fibTail_nyldon_induction k hk).1, (fibTail_nyldon_induction k hk).2.1⟩

/-- **Lemma 3 (ii)** (`\ref{finbonaccisuffix_nyldon}`, `main.tex:241-244`):
For every `k ≥ 4`, `lnps(H_k) = H_{k-2}` and `lnps(H_k · a) = H_{k-2} · a`. -/
theorem fibTail_lnps {k : ℕ} (hk : 4 ≤ k) :
    lnps (fibTail k) = fibTail (k - 2) ∧
    lnps (fibTail k ++ [false]) = fibTail (k - 2) ++ [false] := by
  have h := (fibTail_nyldon_induction k (by omega)).2.2 hk
  exact ⟨(lnps_eq_iff h.1.two_le_length).mpr h.1, (lnps_eq_iff h.2.two_le_length).mpr h.2⟩

/-- **Theorem 1** (`\ref{thm:NylF_finite-Fib}`, `main.tex:232-234`):
For every `k ≥ 2`, the Nyldon factorization of the `k`-th Fibonacci word `F_k` is
`[a, F_k[2..f_k]]`. -/
theorem nyldonFactorization_fibWord {k : ℕ} (hk : 2 ≤ k) :
    nyldonFactorization (fibWord k) = [[false], fibTail k] := by
  rw [nyldonFactorization_eq_iff]
  refine IsNyldonFactorization.mk ?_ ?_ ?_
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.singleton_append]
    exact (fibWord_eq_false_cons_fibTail (by omega)).symm
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact isNyldon_singleton false
    · exact (fibTail_isNyldon hk).1
  · rw [List.isChain_pair]
    obtain ⟨rest, hrest⟩ := fibTail_head_true hk
    rw [hrest]
    exact le_of_lt (List.Lex.rel Bool.false_lt_true)

end FibNyldon

end Papers.arxiv_2507_23659
