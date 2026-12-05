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
public import Cslib.Foundations.Data.OmegaSequence.Flatten
public import Cslib.Foundations.Data.OmegaSequence.Topology
public import Papers.arxiv_2507_23659.Nyldon

/-!
# Thue-Morse Words, Morphism, Factorization Property, and Ordering Property

This module formalizes the Thue-Morse definitions from Section 2 (`main.tex:207-214`) and the
sequence definitions, factorization property, and ordering property from Section 5
(`main.tex:360-471`) of `arXiv:2507.23659` over `Bool` (`false = a`, `true = b`):
* `flipWord`, `tau`, `tau2`, `thueMorse` (`TM_k`), `infThueMorse` (`\mathcal{TM}`),
  `tauOmega`, `tau2Omega`.
* `tmFactor` (`w_n`, `main.tex:366-369`), `tmMorphicFactor` (`\tilde{w}_n`,
  Definition `\ref{def:infTM-morphic-fact}`, `main.tex:371-375`), and `tmFactorSeq`.
* `tmFactor_eq_tmMorphicFactor` (Lemma `\ref{lem:Nyl-sequences}`, `main.tex:377-379`).
* `obs_property_w` (Observation `\ref{obs:property-w}`, `main.tex:419-426`).
* `tau2Omega_flatten_tmFactorSeq` (Equation `\eqref{eq:infTM-morphism}`, `main.tex:413-415`) and
  `flatten_tmFactorSeq_eq_infThueMorse`, `tendsto_tmFactor_prod_infThueMorse`
  (Lemma `\ref{lem:factorization-prop}`, `main.tex:430-432`).
* `tmFactor_lt_succ` and `tmFactor_le_succ` (Lemma `\ref{lem:ordering-prop}`, `main.tex:452-454`).
-/

public section

namespace Papers.arxiv_2507_23659

open Cslib Cslib.ωSequence

section FlipAndMorphism

/-- Bit-wise complement `\overline{w}` of a binary word (`main.tex:149`). -/
def flipWord (w : List Bool) : List Bool := w.map (!·)

@[simp]
theorem flipWord_nil : flipWord [] = [] := by rfl

@[simp]
theorem flipWord_cons (c : Bool) (w : List Bool) : flipWord (c :: w) = (!c) :: flipWord w := by rfl

@[simp]
theorem flipWord_append (u v : List Bool) : flipWord (u ++ v) = flipWord u ++ flipWord v := by
  simp [flipWord]

@[simp]
theorem flipWord_length (w : List Bool) : (flipWord w).length = w.length := by
  simp [flipWord]

@[simp]
theorem flipWord_flipWord (w : List Bool) : flipWord (flipWord w) = w := by
  induction w with
  | nil => simp
  | cons c ws ih => simp [ih]

@[simp]
theorem flipWord_dropLast (w : List Bool) : flipWord w.dropLast = (flipWord w).dropLast := by
  simp [flipWord, List.map_dropLast]

/-- The Thue-Morse morphism `\tau` on letters: `\tau(a) = ab`, `\tau(b) = ba`
(`main.tex:212-213`). -/
def tauChar : Bool → List Bool
  | false => [false, true]
  | true => [true, false]

/-- The Thue-Morse morphism `\tau` on finite binary words (`main.tex:212-213`). -/
def tau (w : List Bool) : List Bool := w.flatMap tauChar

/-- The squared Thue-Morse morphism `\tau^2` on finite binary words. -/
def tau2 (w : List Bool) : List Bool := tau (tau w)

@[simp]
theorem tau_nil : tau [] = [] := by rfl

@[simp]
theorem tau_cons (c : Bool) (w : List Bool) : tau (c :: w) = tauChar c ++ tau w := by rfl

@[simp]
theorem tau_append (u v : List Bool) : tau (u ++ v) = tau u ++ tau v :=
  List.flatMap_append

theorem tau_length (w : List Bool) : (tau w).length = 2 * w.length := by
  induction w with
  | nil => simp
  | cons c ws ih =>
    cases c <;> simp [tauChar, ih] <;> omega

theorem tau_flipWord (w : List Bool) : tau (flipWord w) = flipWord (tau w) := by
  induction w with
  | nil => simp
  | cons c ws ih =>
    cases c <;> simp [tauChar, ih]

@[simp]
theorem tau2_nil : tau2 [] = [] := by rfl

@[simp]
theorem tau2_append (u v : List Bool) : tau2 (u ++ v) = tau2 u ++ tau2 v := by
  simp only [tau2, tau_append]

@[simp]
theorem tau2_false : tau2 [false] = [false, true, true, false] := by rfl

@[simp]
theorem tau2_true : tau2 [true] = [true, false, false, true] := by rfl

theorem tau2_cons (c : Bool) (w : List Bool) : tau2 (c :: w) = tau2 [c] ++ tau2 w := by
  have : c :: w = [c] ++ w := rfl
  rw [this, tau2_append]

theorem tau2_length (w : List Bool) : (tau2 w).length = 4 * w.length := by
  simp only [tau2, tau_length]
  omega

theorem tau2_flipWord (w : List Bool) : tau2 (flipWord w) = flipWord (tau2 w) := by
  simp only [tau2, tau_flipWord]

end FlipAndMorphism

section ThueMorseWords

/-- The `k`-th finite Thue-Morse word `TM_k`, defined by `TM_0 = a` and
`TM_k = TM_{k-1} · \overline{TM_{k-1}}` for `k ≥ 1` (`main.tex:207-208`). -/
def thueMorse : ℕ → List Bool
  | 0 => [false]
  | k + 1 => thueMorse k ++ flipWord (thueMorse k)

@[simp]
theorem thueMorse_zero : thueMorse 0 = [false] := by rfl

@[simp]
theorem thueMorse_succ (k : ℕ) : thueMorse (k + 1) = thueMorse k ++ flipWord (thueMorse k) := by
  rfl

/-- Concrete evaluation `TM_1 = ab`. -/
theorem thueMorse_one : thueMorse 1 = [false, true] := by rfl

/-- Concrete evaluation `TM_2 = abba`. -/
theorem thueMorse_two : thueMorse 2 = [false, true, true, false] := by rfl

/-- Concrete evaluation `TM_3 = abbabaab`. -/
theorem thueMorse_three : thueMorse 3 = [false, true, true, false, true, false, false, true] := by
  rfl

/-- Concrete evaluation `TM_4 = abbabaabbaababba`. -/
theorem thueMorse_four :
    thueMorse 4 =
      [false, true, true, false, true, false, false, true,
       true, false, false, true, false, true, true, false] := by rfl

/-- `|TM_k| = 2^k` (`main.tex:210`). -/
@[simp]
theorem thueMorse_length (k : ℕ) : (thueMorse k).length = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [thueMorse_succ, List.length_append, flipWord_length, ih, Nat.pow_succ]
    omega

/-- Every `TM_k` is nonempty. -/
theorem thueMorse_ne_nil (k : ℕ) : thueMorse k ≠ [] := fun h => by
  have := congrArg List.length h
  simp only [thueMorse_length, List.length_nil] at this
  exact Nat.ne_of_gt (Nat.two_pow_pos k) this

/-- Every `TM_k` starts with `a` (`false`). -/
theorem thueMorse_head_false : ∀ k : ℕ, ∃ r, thueMorse k = false :: r
  | 0 => ⟨[], rfl⟩
  | k + 1 => by
    obtain ⟨r, hr⟩ := thueMorse_head_false k
    exact ⟨r ++ flipWord (thueMorse k), by rw [thueMorse_succ, hr, List.cons_append]⟩

/-- Every `\overline{TM_k}` starts with `b` (`true`). -/
theorem flipWord_thueMorse_head_true (k : ℕ) : ∃ r, flipWord (thueMorse k) = true :: r := by
  obtain ⟨r, hr⟩ := thueMorse_head_false k
  exact ⟨flipWord r, by rw [hr, flipWord_cons]; rfl⟩

/-- For `k ≥ 1`, `\overline{TM_k}` has length at least 2 and `\overline{TM_k}'` starts with `b`. -/
theorem flipWord_thueMorse_dropLast_head_true {k : ℕ} (hk : 1 ≤ k) :
    ∃ r, flipWord (thueMorse k).dropLast = true :: r := by
  obtain ⟨r, hr⟩ := flipWord_thueMorse_head_true k
  have hrne : r ≠ [] := by
    intro h
    have := congrArg List.length hr
    simp only [flipWord_length, thueMorse_length, h, List.length_singleton] at this
    have : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
    omega
  rw [flipWord_dropLast, hr, List.dropLast_cons_of_ne_nil hrne]
  exact ⟨r.dropLast, rfl⟩

/-- Even Thue-Morse words end in `a` (`false`) and odd ones end in `b` (`true`). -/
theorem thueMorse_last_parity :
    ∀ k : ℕ,
      thueMorse (2 * k) = (thueMorse (2 * k)).dropLast ++ [false] ∧
      thueMorse (2 * k + 1) = (thueMorse (2 * k + 1)).dropLast ++ [true]
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
    have ih := thueMorse_last_parity k
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have hlast_even : thueMorse (2 * (k + 1)) =
        (thueMorse (2 * (k + 1))).dropLast ++ [false] := by
      have hbody : thueMorse (2 * (k + 1)) =
          (thueMorse (2 * k + 1) ++ flipWord (thueMorse (2 * k + 1)).dropLast) ++ [false] := by
        rw [h2, thueMorse_succ]
        conv_lhs => rhs; rw [ih.2]
        simp only [flipWord_append, flipWord_cons, flipWord_nil, Bool.not_true, List.append_assoc]
      rw [hbody, List.dropLast_concat]
    have hlast_odd : thueMorse (2 * (k + 1) + 1) =
        (thueMorse (2 * (k + 1) + 1)).dropLast ++ [true] := by
      have hbody : thueMorse (2 * (k + 1) + 1) =
          (thueMorse (2 * (k + 1)) ++ flipWord (thueMorse (2 * (k + 1))).dropLast) ++ [true] := by
        rw [thueMorse_succ]
        conv_lhs => rhs; rw [hlast_even]
        simp only [flipWord_append, flipWord_cons, flipWord_nil, Bool.not_false, List.append_assoc]
      rw [hbody, List.dropLast_concat]
    exact ⟨hlast_even, hlast_odd⟩

/-- For every `k`, `\overline{TM_{2k}} = \overline{TM_{2k}'} ++ [b]`. -/
theorem flipWord_thueMorse_even_eq_dropLast_append_true (k : ℕ) :
    flipWord (thueMorse (2 * k)) = flipWord (thueMorse (2 * k)).dropLast ++ [true] := by
  conv_lhs => rw [(thueMorse_last_parity k).1]
  simp only [flipWord_append, flipWord_cons, flipWord_nil, Bool.not_false]

/-- For every `k`, `\tau(TM_k) = TM_{k+1}`. -/
theorem tau_thueMorse (k : ℕ) : tau (thueMorse k) = thueMorse (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [thueMorse_succ, tau_append, tau_flipWord, ih]
    rfl

/-- For every `k`, `\tau^2(TM_k) = TM_{k+2}`. -/
theorem tau2_thueMorse (k : ℕ) : tau2 (thueMorse k) = thueMorse (k + 2) := by
  simp only [tau2, tau_thueMorse]

/-- `TM_k = \tau^k(a)` (`main.tex:214`). -/
theorem thueMorse_eq_tau_iterate (k : ℕ) : thueMorse k = tau^[k] [false] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, tau_thueMorse]

/-- Morphic image of `\overline{TM_{2k}'}`:
`\tau^2(\overline{TM_{2k}'}) ++ baa = \overline{TM_{2k+2}'}`. -/
theorem tau2_flipWord_dropLast_even (k : ℕ) :
    tau2 (flipWord (thueMorse (2 * k)).dropLast) ++ [true, false, false] =
      flipWord (thueMorse (2 * k + 2)).dropLast := by
  have h1 : tau2 (flipWord (thueMorse (2 * k))) = flipWord (thueMorse (2 * k + 2)) := by
    rw [tau2_flipWord, tau2_thueMorse]
  rw [flipWord_thueMorse_even_eq_dropLast_append_true k, tau2_append, tau2_true] at h1
  have h2 : (tau2 (flipWord (thueMorse (2 * k)).dropLast) ++ [true, false, false]) ++ [true] =
      flipWord (thueMorse (2 * k + 2)) := by
    simpa [List.append_assoc] using h1
  have hdrop := congrArg List.dropLast h2
  rw [List.dropLast_concat, ← flipWord_dropLast] at hdrop
  exact hdrop

/-- `TM_k` is a prefix of `TM_{k+1}`. -/
theorem thueMorse_prefix_succ (k : ℕ) : thueMorse k <+: thueMorse (k + 1) :=
  ⟨flipWord (thueMorse k), rfl⟩

/-- For `m ≤ n`, `TM_m` is a prefix of `TM_n`. -/
theorem thueMorse_prefix_of_le {m n : ℕ} (hmn : m ≤ n) : thueMorse m <+: thueMorse n := by
  induction hmn with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (thueMorse_prefix_succ _)

/-- Block decomposition `\overline{TM_{2k+1}} = \overline{TM_{2k}'} ++ [b] ++ TM_{2k}`. -/
theorem flipWord_thueMorse_odd_split (k : ℕ) :
    flipWord (thueMorse (2 * k + 1)) =
      flipWord (thueMorse (2 * k)).dropLast ++ [true] ++ thueMorse (2 * k) := by
  rw [thueMorse_succ, flipWord_append, flipWord_flipWord,
    flipWord_thueMorse_even_eq_dropLast_append_true k]

/-- Block decomposition `TM_{2k+2} = TM_{2k+1} ++ \overline{TM_{2k}'} ++ [b] ++ TM_{2k}`. -/
theorem thueMorse_even_split (k : ℕ) :
    thueMorse (2 * k + 2) =
      thueMorse (2 * k + 1) ++ flipWord (thueMorse (2 * k)).dropLast ++ [true] ++
        thueMorse (2 * k) := by
  rw [thueMorse_succ (2 * k + 1), flipWord_thueMorse_odd_split k]
  simp only [List.append_assoc]

/-- Four-block expansion `TM_{n+2} = A ++ B ++ B ++ A` where `A = TM_n`, `B = \overline{TM_n}`. -/
theorem thueMorse_add_two_blocks (n : ℕ) :
    thueMorse (n + 2) =
      thueMorse n ++ flipWord (thueMorse n) ++ flipWord (thueMorse n) ++ thueMorse n := by
  simp only [thueMorse_succ, flipWord_append, flipWord_flipWord, List.append_assoc]

/-- Four-block expansion `\overline{TM_{n+2}} = B ++ A ++ A ++ B`. -/
theorem flipWord_thueMorse_add_two_blocks (n : ℕ) :
    flipWord (thueMorse (n + 2)) =
      flipWord (thueMorse n) ++ thueMorse n ++ thueMorse n ++ flipWord (thueMorse n) := by
  rw [thueMorse_add_two_blocks]
  simp only [flipWord_append, flipWord_flipWord, List.append_assoc]

/-- Four-block expansion of `\overline{TM_{2k+2}'} = B ++ A ++ A ++ B'`. -/
theorem flipWord_thueMorse_add_two_dropLast_blocks (k : ℕ) :
    flipWord (thueMorse (2 * k + 2)).dropLast =
      flipWord (thueMorse (2 * k)) ++ thueMorse (2 * k) ++ thueMorse (2 * k) ++
        flipWord (thueMorse (2 * k)).dropLast := by
  have h1 := flipWord_thueMorse_add_two_blocks (2 * k)
  have hk2 : 2 * k + 2 = 2 * (k + 1) := by omega
  rw [hk2, flipWord_thueMorse_even_eq_dropLast_append_true (k + 1)] at h1
  conv_rhs at h1 =>
    rhs
    rw [flipWord_thueMorse_even_eq_dropLast_append_true k]
  have h2 :
      flipWord (thueMorse (2 * k + 2)).dropLast ++ [true] =
        (flipWord (thueMorse (2 * k)) ++ thueMorse (2 * k) ++ thueMorse (2 * k) ++
          flipWord (thueMorse (2 * k)).dropLast) ++ [true] := by
    simpa [hk2, List.append_assoc] using h1
  exact List.append_cancel_right h2

/-- `TM_{2k+1}' = TM_{2k} ++ \overline{TM_{2k}'}`. -/
theorem thueMorse_odd_dropLast (k : ℕ) :
    (thueMorse (2 * k + 1)).dropLast =
      thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)).dropLast := by
  have h1 : thueMorse (2 * k + 1) =
      (thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)).dropLast) ++ [true] := by
    rw [thueMorse_succ, flipWord_thueMorse_even_eq_dropLast_append_true k, List.append_assoc]
  rw [h1, List.dropLast_concat]

/-- The infinite Thue-Morse word `\mathcal{TM} = \lim_{k \to \infty} TM_k` (`main.tex:211`). -/
def infThueMorse : ωSequence Bool :=
  fun n ↦ (thueMorse n)[n]'(by rw [thueMorse_length]; exact Nat.lt_two_pow_self)

/-- For every `k`, the prefix of `\mathcal{TM}` of length `2^k` is `TM_k`. -/
theorem infThueMorse_take_two_pow (k : ℕ) : infThueMorse.take (2 ^ k) = thueMorse k := by
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  rw [ωSequence.take_get i (2 ^ k) infThueMorse hi₁]
  change (thueMorse i)[i]'(by rw [thueMorse_length]; exact Nat.lt_two_pow_self) = (thueMorse k)[i]
  by_cases hik : i ≤ k
  · obtain ⟨r, hr⟩ := thueMorse_prefix_of_le hik
    have hi_lt : i < (thueMorse i).length := by rw [thueMorse_length]; exact Nat.lt_two_pow_self
    simpa [← hr] using (List.getElem_append_left hi_lt (bs := r)).symm
  · obtain ⟨r, hr⟩ := thueMorse_prefix_of_le (by omega : k ≤ i)
    simpa [← hr] using List.getElem_append_left hi₂ (bs := r)

/-- The first letter of `\mathcal{TM}` is `a` (`false`). -/
theorem infThueMorse_zero : infThueMorse 0 = false := by rfl

/-- `\mathcal{TM}` is the topological limit of the finite Thue-Morse words `TM_k` in
`Cslib.ωSequence Bool` (`main.tex:211`). -/
theorem tendsto_thueMorse_infThueMorse :
    Filter.Tendsto (fun k ↦ thueMorse k ++ω ωSequence.const false)
      Filter.atTop (nhds infThueMorse) := by
  rw [tendsto_nhds]
  intro s hs hmem
  obtain ⟨ys, n, hinf_cyl, hcyl_sub⟩ := ωSequence.nhds_cylinders hmem hs
  rw [ωSequence.cylinder_def] at hinf_cyl
  change ∀ᶠ k in Filter.atTop, (thueMorse k ++ω ωSequence.const false) ∈ s
  rw [Filter.eventually_atTop]
  refine ⟨n, fun k hk => hcyl_sub ?_⟩
  rw [ωSequence.cylinder_def]
  intro i hi
  have hi_lt : i < (thueMorse k).length := by
    rw [thueMorse_length]
    exact lt_trans (lt_of_lt_of_le hi hk) Nat.lt_two_pow_self
  have htake := infThueMorse_take_two_pow k
  have hi_take : i < (infThueMorse.take (2 ^ k)).length := by
    rw [ωSequence.length_take]
    simpa only [thueMorse_length] using hi_lt
  have hget : (thueMorse k)[i] = infThueMorse i := by
    have h1 : (infThueMorse.take (2 ^ k))[i]'hi_take = (thueMorse k)[i] := by simp [htake]
    rw [ωSequence.take_get i (2 ^ k) infThueMorse hi_take] at h1
    exact h1.symm
  rw [ωSequence.get_append_left i (thueMorse k) (ωSequence.const false) hi_lt, hget]
  exact hinf_cyl i hi

/-- The Thue-Morse morphism `\tau` lifted to infinite words via `Cslib.ωSequence.flatten`. -/
noncomputable def tauOmega (s : ωSequence Bool) : ωSequence Bool :=
  (s.map tauChar).flatten

/-- The squared Thue-Morse morphism `\tau^2` lifted to infinite words. -/
noncomputable def tau2Omega (s : ωSequence Bool) : ωSequence Bool :=
  tauOmega (tauOmega s)

private theorem cumLen_map_tauChar (s : ωSequence Bool) (n : ℕ) :
    (s.map tauChar).cumLen n = 2 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ωSequence.cumLen_succ, ih, ωSequence.get_map]
    cases s n <;> simp [tauChar] <;> omega

/-- Taking the first `2 * n` symbols of `\tau(s)` equals `\tau(s.take n)`. -/
theorem tauOmega_take (s : ωSequence Bool) (n : ℕ) :
    (tauOmega s).take (2 * n) = tau (s.take n) := by
  have hpos : ∀ k, 0 < (s.map tauChar k).length := fun k => by
    rw [ωSequence.get_map]
    cases s k <;> simp [tauChar]
  have h1 := ωSequence.flatten_take hpos n
  rw [cumLen_map_tauChar] at h1
  rw [tauOmega, ← h1, ← ωSequence.map_take n s tauChar]
  exact List.flatMap_def.symm

/-- Taking the first `4 * n` symbols of `\tau^2(s)` equals `\tau^2(s.take n)`. -/
theorem tau2Omega_take (s : ωSequence Bool) (n : ℕ) :
    (tau2Omega s).take (4 * n) = tau2 (s.take n) := by
  have hmul : 4 * n = 2 * (2 * n) := by omega
  rw [hmul, tau2Omega, tauOmega_take, tauOmega_take, tau2]

/-- `\tau(\mathcal{TM}) = \mathcal{TM}`. -/
theorem tauOmega_infThueMorse : tauOmega infThueMorse = infThueMorse := by
  ext i
  have hi : i < 2 ^ (i + 1) := lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by omega)
    (Nat.lt_succ_self i))
  have h2 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ]; omega
  have htake : (tauOmega infThueMorse).take (2 ^ (i + 1)) = infThueMorse.take (2 ^ (i + 1)) := by
    rw [h2, tauOmega_take, infThueMorse_take_two_pow, tau_thueMorse, ← h2,
      infThueMorse_take_two_pow]
  have hi₁ : i < ((tauOmega infThueMorse).take (2 ^ (i + 1))).length := by simp [hi]
  have hi₂ : i < (infThueMorse.take (2 ^ (i + 1))).length := by simp [hi]
  have hget : ((tauOmega infThueMorse).take (2 ^ (i + 1)))[i]'hi₁ =
      (infThueMorse.take (2 ^ (i + 1)))[i]'hi₂ := by simp [htake]
  rwa [ωSequence.take_get i _ _ hi₁, ωSequence.take_get i _ _ hi₂] at hget

/-- `\tau^2(\mathcal{TM}) = \mathcal{TM}`. -/
theorem tau2Omega_infThueMorse : tau2Omega infThueMorse = infThueMorse := by
  simp only [tau2Omega, tauOmega_infThueMorse]

/-- Uniqueness of the fixed point of `\tau^2` starting with `a`: any infinite word `s` with
`s 0 = a` and `\tau^2(s) = s` equals `\mathcal{TM}`. -/
theorem eq_infThueMorse_of_tau2Omega_fixed {s : ωSequence Bool}
    (h0 : s 0 = false) (hfix : tau2Omega s = s) : s = infThueMorse := by
  have htake : ∀ k, s.take (2 ^ (2 * k)) = thueMorse (2 * k) := by
    intro k
    induction k with
    | zero =>
      simp [h0]
    | succ k ih =>
      have hpow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
        rw [Nat.mul_add, Nat.pow_add]; omega
      have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [← hfix, hpow, tau2Omega_take, ih, tau2_thueMorse, ← h2k]
  ext i
  have hi : i < 2 ^ (2 * i) := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by omega) (by omega))
  have hi₁ : i < (s.take (2 ^ (2 * i))).length := by simp [hi]
  have hi₂ : i < (infThueMorse.take (2 ^ (2 * i))).length := by simp [hi]
  have hget : (s.take (2 ^ (2 * i)))[i]'hi₁ = (infThueMorse.take (2 ^ (2 * i)))[i]'hi₂ := by
    simp [htake i, infThueMorse_take_two_pow (2 * i)]
  rwa [ωSequence.take_get i _ _ hi₁, ωSequence.take_get i _ _ hi₂] at hget

end ThueMorseWords

section InfiniteTMFactors

/-- The sequence of words `w_n` (`n ≥ 1`, with `w_0 = []`) defined in Section 5
(`main.tex:366-369`): `w_1 = a`, `w_2 = b`, `w_3 = ba`, `w_4 = baabbaa`, and
`w_n = b · TM_{2n-8} · \overline{TM_{2n-6}} · \overline{TM_{2n-6}'}` for `n ≥ 5`. -/
def tmFactor : ℕ → List Bool
  | 0 => []
  | 1 => [false]
  | 2 => [true]
  | 3 => [true, false]
  | 4 => [true, false, false, true, true, false, false]
  | n + 5 =>
    true :: thueMorse (2 * n + 2) ++ flipWord (thueMorse (2 * n + 4)) ++
      flipWord (thueMorse (2 * n + 4)).dropLast

@[simp]
theorem tmFactor_one : tmFactor 1 = [false] := by rfl

@[simp]
theorem tmFactor_two : tmFactor 2 = [true] := by rfl

@[simp]
theorem tmFactor_three : tmFactor 3 = [true, false] := by rfl

@[simp]
theorem tmFactor_four : tmFactor 4 = [true, false, false, true, true, false, false] := by rfl

/-- The morphically defined sequence `\tilde{w}_n` (`n ≥ 1`, with `\tilde{w}_0 = []`) from
Definition `\ref{def:infTM-morphic-fact}` (`main.tex:371-375`). -/
def tmMorphicFactor : ℕ → List Bool
  | 0 => []
  | 1 => [false]
  | 2 => [true]
  | 3 => [true, false]
  | 4 => [true, false, false, true, true, false, false]
  | 5 => true :: thueMorse 2 ++ flipWord (thueMorse 4) ++ flipWord (thueMorse 4).dropLast
  | n + 6 => (tau2 (tmMorphicFactor (n + 5))).drop 3 ++ [true, false, false]

/-- Closed-form formula for `w_n` when `n ≥ 5` (`main.tex:368`). -/
theorem tmFactor_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    tmFactor n =
      true :: thueMorse (2 * n - 8) ++ flipWord (thueMorse (2 * n - 6)) ++
        flipWord (thueMorse (2 * n - 6)).dropLast := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 2 * (5 + m) - 8 = 2 * m + 2 := by omega
  have h2 : 2 * (5 + m) - 6 = 2 * m + 4 := by omega
  have h3 : 5 + m = m + 5 := by omega
  rw [h1, h2, h3]
  rfl

/-- Morphic step `w_{n+1} = (baa)^{-1} \tau^2(w_n) · baa` for all `n ≥ 5`. -/
theorem tmFactor_succ_morphic {n : ℕ} (hn : 5 ≤ n) :
    tmFactor (n + 1) = (tau2 (tmFactor n)).drop 3 ++ [true, false, false] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hm5 : 5 + m = m + 5 := by omega
  have hm6 : m + 5 + 1 = (m + 1) + 5 := by omega
  rw [hm5, hm6]
  change true :: thueMorse (2 * (m + 1) + 2) ++ flipWord (thueMorse (2 * (m + 1) + 4)) ++
      flipWord (thueMorse (2 * (m + 1) + 4)).dropLast =
    (tau2 (true :: thueMorse (2 * m + 2) ++ flipWord (thueMorse (2 * m + 4)) ++
      flipWord (thueMorse (2 * m + 4)).dropLast)).drop 3 ++ [true, false, false]
  have hcons :
      true :: thueMorse (2 * m + 2) ++ flipWord (thueMorse (2 * m + 4)) ++
        flipWord (thueMorse (2 * m + 4)).dropLast =
      [true] ++ (thueMorse (2 * m + 2) ++ flipWord (thueMorse (2 * m + 4)) ++
        flipWord (thueMorse (2 * m + 4)).dropLast) := by
    simp only [List.cons_append, List.nil_append]
  rw [hcons, tau2_append, tau2_true, tau2_append, tau2_append, tau2_flipWord,
    tau2_thueMorse, tau2_thueMorse]
  have hdrop :
      ([true, false, false, true] ++
        (thueMorse (2 * m + 2 + 2) ++ flipWord (thueMorse (2 * m + 4 + 2)) ++
          tau2 (flipWord (thueMorse (2 * m + 4)).dropLast))).drop 3 =
      true :: (thueMorse (2 * m + 2 + 2) ++ flipWord (thueMorse (2 * m + 4 + 2)) ++
        tau2 (flipWord (thueMorse (2 * m + 4)).dropLast)) := by
    rfl
  rw [hdrop]
  have hlast := tau2_flipWord_dropLast_even (m + 2)
  have he1 : 2 * (m + 2) = 2 * m + 4 := by omega
  have he3 : 2 * m + 2 + 2 = 2 * (m + 1) + 2 := by omega
  have he4 : 2 * m + 4 + 2 = 2 * (m + 1) + 4 := by omega
  rw [he1, he4] at hlast
  simp only [List.cons_append, List.append_assoc]
  rw [hlast, he4, he3]

/-- **Lemma (`\ref{lem:Nyl-sequences}`, `main.tex:377-379`)**:
For every `n ≥ 1`, `w_n = \tilde{w}_n`. -/
theorem tmFactor_eq_tmMorphicFactor : ∀ {n : ℕ}, 1 ≤ n → tmFactor n = tmMorphicFactor n
  | 0, hn => absurd hn (by omega)
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | n + 6, _ => by
    have ih := tmFactor_eq_tmMorphicFactor (n := n + 5) (by omega)
    rw [tmFactor_succ_morphic (n := n + 5) (by omega), ih]
    rfl

/-- **Observation (`\ref{obs:property-w}`, `main.tex:419-426`)**:
Relations between the factors `w_n` and `\tau^2`:
1. `\tau^2(w_1) = w_1 w_2 w_3`,
2. `\tau^2(w_2) · baa = w_4` (i.e. `\tau^2(w_2) = w_4 (baa)^{-1}`),
3. `(baa)^{-1} \tau^2(w_3) \tau^2(w_4) (baa) = w_5`,
4. For every `n ≥ 5`, `b` is a prefix of `w_n` and `baa` is a prefix of `\tau^2(w_n)`. -/
theorem obs_property_w :
    tau2 (tmFactor 1) = tmFactor 1 ++ tmFactor 2 ++ tmFactor 3 ∧
    tau2 (tmFactor 2) ++ [true, false, false] = tmFactor 4 ∧
    (tau2 (tmFactor 3)).drop 3 ++ tau2 (tmFactor 4) ++ [true, false, false] = tmFactor 5 ∧
    ∀ n, 5 ≤ n → [true] <+: tmFactor n ∧ [true, false, false] <+: tau2 (tmFactor n) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hm5 : 5 + m = m + 5 := by omega
  rw [hm5]
  have hhead : ∃ r, tmFactor (m + 5) = true :: r :=
    ⟨thueMorse (2 * m + 2) ++ flipWord (thueMorse (2 * m + 4)) ++
      flipWord (thueMorse (2 * m + 4)).dropLast, rfl⟩
  obtain ⟨r, hr⟩ := hhead
  refine ⟨⟨r, by simpa using hr.symm⟩, ?_⟩
  rw [hr, tau2_cons, tau2_true]
  exact ⟨true :: tau2 r, by simp⟩

/-- Every `w_n` for `n ≥ 1` is nonempty. -/
theorem tmFactor_ne_nil : ∀ {n : ℕ}, 1 ≤ n → tmFactor n ≠ []
  | 0, hn => absurd hn (by omega)
  | 1, _ => by simp [tmFactor]
  | 2, _ => by simp [tmFactor]
  | 3, _ => by simp [tmFactor]
  | 4, _ => by simp [tmFactor]
  | n + 5, _ => List.cons_ne_nil true _

/-- The infinite sequence `(w_1, w_2, w_3, ...)` as a `Cslib.ωSequence (List Bool)`. -/
def tmFactorSeq : ωSequence (List Bool) := fun k ↦ tmFactor (k + 1)

/-- Every factor in `tmFactorSeq` has positive length. -/
theorem tmFactorSeq_pos (k : ℕ) : 0 < (tmFactorSeq k).length :=
  List.length_pos_of_ne_nil (tmFactor_ne_nil (Nat.succ_pos k))

/-- Key finite-prefix identity for Equation `\eqref{eq:infTM-morphism}`:
for every `m ≥ 4`, `\tau^2(w_1 ··· w_m) · baa = w_1 ··· w_{m+1}`. -/
theorem tau2_take_tmFactorSeq_append_baa :
    ∀ m : ℕ, 4 ≤ m →
      tau2 (tmFactorSeq.take m).flatten ++ [true, false, false] =
        (tmFactorSeq.take (m + 1)).flatten := by
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero =>
    change tau2 (tmFactor 1 ++ tmFactor 2 ++ tmFactor 3 ++ tmFactor 4 ++ []) ++
        [true, false, false] =
      tmFactor 1 ++ tmFactor 2 ++ tmFactor 3 ++ tmFactor 4 ++ tmFactor 5 ++ []
    decide
  | succ d ih =>
    have hstep : 4 + (d + 1) = (4 + d) + 1 := by omega
    rw [hstep, ωSequence.take_succ', List.flatten_append, List.flatten_singleton,
      tau2_append, List.append_assoc]
    have hpref : [true, false, false] <+: tau2 (tmFactor (4 + d + 1)) :=
      (obs_property_w.2.2.2 (4 + d + 1) (by omega)).2
    have hsplit : tau2 (tmFactor (4 + d + 1)) =
        [true, false, false] ++ (tau2 (tmFactor (4 + d + 1))).drop 3 := by
      obtain ⟨r, hr⟩ := hpref
      rw [← hr]
      rfl
    change tau2 (tmFactorSeq.take (4 + d)).flatten ++
        (tau2 (tmFactor (4 + d + 1)) ++ [true, false, false]) =
      (tmFactorSeq.take (4 + d + 1 + 1)).flatten
    rw [hsplit, ← List.append_assoc, ← List.append_assoc, ih,
      ωSequence.take_succ' (4 + d + 1), List.flatten_append, List.flatten_singleton,
      List.append_assoc]
    congr 1
    exact (tmFactor_succ_morphic (n := 4 + d + 1) (by omega)).symm

/-- **Equation `\eqref{eq:infTM-morphism}`** (`main.tex:413-415`):
`\tau^2(\prod_{n \ge 1} w_n) = \prod_{n \ge 1} w_n`. -/
theorem tau2Omega_flatten_tmFactorSeq :
    tau2Omega tmFactorSeq.flatten = tmFactorSeq.flatten := by
  ext i
  let m := max 4 (i + 1)
  have hm4 : 4 ≤ m := le_max_left 4 (i + 1)
  have hcum_ge : m ≤ tmFactorSeq.cumLen m := by
    clear hm4
    induction m with
    | zero => simp
    | succ k ih =>
      rw [ωSequence.cumLen_succ]
      have hpos := tmFactorSeq_pos k
      omega
  have hi_lt : i < 4 * tmFactorSeq.cumLen m := by
    have : i + 1 ≤ m := le_max_right 4 (i + 1)
    omega
  have htake1 : (tau2Omega tmFactorSeq.flatten).take (4 * tmFactorSeq.cumLen m) =
      tau2 (tmFactorSeq.take m).flatten := by
    rw [tau2Omega_take, ← ωSequence.flatten_take tmFactorSeq_pos m]
  have hpref_len : (tau2 (tmFactorSeq.take m).flatten).length = 4 * tmFactorSeq.cumLen m := by
    rw [tau2_length, List.length_flatten, ωSequence.map_length_take_sum]
  have htake2 : tmFactorSeq.flatten.take (tmFactorSeq.cumLen (m + 1)) =
      tau2 (tmFactorSeq.take m).flatten ++ [true, false, false] := by
    rw [← ωSequence.flatten_take tmFactorSeq_pos (m + 1),
      tau2_take_tmFactorSeq_append_baa m hm4]
  have hcum_lt : 4 * tmFactorSeq.cumLen m ≤ tmFactorSeq.cumLen (m + 1) := by
    have hlen := congrArg List.length htake2
    simp only [ωSequence.length_take, List.length_append, hpref_len, List.length_cons,
      List.length_nil] at hlen
    omega
  have hi_lhs : i < ((tau2Omega tmFactorSeq.flatten).take (4 * tmFactorSeq.cumLen m)).length := by
    simp [hi_lt]
  have hi_rhs : i < (tmFactorSeq.flatten.take (tmFactorSeq.cumLen (m + 1))).length := by
    simp [lt_of_lt_of_le hi_lt hcum_lt]
  have hi_mid : i < (tau2 (tmFactorSeq.take m).flatten).length := by
    rwa [hpref_len]
  have hlhs : tau2Omega tmFactorSeq.flatten i = (tau2 (tmFactorSeq.take m).flatten)[i]'hi_mid := by
    rw [← ωSequence.take_get i (4 * tmFactorSeq.cumLen m) (tau2Omega tmFactorSeq.flatten) hi_lhs]
    simp [htake1]
  have hrhs : tmFactorSeq.flatten i = (tau2 (tmFactorSeq.take m).flatten)[i]'hi_mid := by
    rw [← ωSequence.take_get i (tmFactorSeq.cumLen (m + 1)) tmFactorSeq.flatten hi_rhs]
    have hget : (tmFactorSeq.flatten.take (tmFactorSeq.cumLen (m + 1)))[i]'hi_rhs =
        (tau2 (tmFactorSeq.take m).flatten ++ [true, false, false])[i]'(by
          simp [List.length_append]; omega) := by
      simp [htake2]
    rw [hget, List.getElem_append_left hi_mid]
  exact hlhs.trans hrhs.symm

/-- **Lemma (`\ref{lem:factorization-prop}`, `main.tex:430-432`)**:
The infinite concatenation `\prod_{n \ge 1} w_n` equals the infinite Thue-Morse word
`\mathcal{TM}`. -/
theorem flatten_tmFactorSeq_eq_infThueMorse : tmFactorSeq.flatten = infThueMorse := by
  apply eq_infThueMorse_of_tau2Omega_fixed
  · have h0 := ωSequence.flatten_get_cumLen tmFactorSeq (n := 0) tmFactorSeq_pos
    simpa [tmFactorSeq, tmFactor] using h0
  · exact tau2Omega_flatten_tmFactorSeq

/-- Topological limit form of Lemma `\ref{lem:factorization-prop}` (`main.tex:430-432`):
`\mathcal{TM} = \lim_{n \to \infty} (w_1 \cdots w_n)` in `Cslib.ωSequence Bool`. -/
theorem tendsto_tmFactor_prod_infThueMorse :
    Filter.Tendsto (fun n ↦ (tmFactorSeq.take n).flatten ++ω ωSequence.const false)
      Filter.atTop (nhds infThueMorse) := by
  rw [tendsto_nhds]
  intro s hs hmem
  obtain ⟨ys, N, hinf_cyl, hcyl_sub⟩ := ωSequence.nhds_cylinders hmem hs
  rw [ωSequence.cylinder_def] at hinf_cyl
  change ∀ᶠ n in Filter.atTop, ((tmFactorSeq.take n).flatten ++ω ωSequence.const false) ∈ s
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => hcyl_sub ?_⟩
  rw [ωSequence.cylinder_def]
  intro i hi
  have hcum_ge : n ≤ tmFactorSeq.cumLen n := by
    clear hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [ωSequence.cumLen_succ]
      have hpos := tmFactorSeq_pos k
      omega
  have hflat : (tmFactorSeq.take n).flatten = infThueMorse.take (tmFactorSeq.cumLen n) := by
    rw [ωSequence.flatten_take tmFactorSeq_pos n, flatten_tmFactorSeq_eq_infThueMorse]
  have hi_lt : i < (tmFactorSeq.take n).flatten.length := by
    rw [hflat, ωSequence.length_take]
    omega
  rw [ωSequence.get_append_left i _ _ hi_lt]
  have hi_take : i < (infThueMorse.take (tmFactorSeq.cumLen n)).length := by
    rwa [← hflat]
  have hget : (tmFactorSeq.take n).flatten[i]'hi_lt =
      (infThueMorse.take (tmFactorSeq.cumLen n))[i]'hi_take := by
    simp [hflat]
  rw [hget, ωSequence.take_get i _ _ hi_take]
  exact hinf_cyl i hi

/-- Inductive split witnessing `w_n = x · a · y` and `w_{n+1} = x · b · z` with `b` prefix of `x`
for every `n ≥ 5` (`main.tex:457-466`). -/
private theorem tmFactor_common_prefix_split :
    ∀ n : ℕ, 5 ≤ n →
      ∃ x y z : List Bool, [true] <+: x ∧
        tmFactor n = x ++ [false] ++ y ∧
        tmFactor (n + 1) = x ++ [true] ++ z := by
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction d with
  | zero =>
    refine ⟨[true, false, true, true, false, true, false, false, true],
      (tmFactor 5).drop 10, (tmFactor 6).drop 10,
      ⟨[false, true, true, false, true, false, false, true], rfl⟩, ?_, ?_⟩
    · decide
    · decide
  | succ d ih =>
    obtain ⟨x, y, z, ⟨xr, hxr⟩, hwn, hwn1⟩ := ih
    have hx_eq : x = true :: xr := by simpa using hxr.symm
    have htau2_x : tau2 x = [true, false, false] ++ (true :: tau2 xr) := by
      rw [hx_eq, tau2_cons, tau2_true]
      rfl
    let X := true :: tau2 xr
    let Y := [true, true, false] ++ tau2 y ++ [true, false, false]
    let Z := [false, false, true] ++ tau2 z ++ [true, false, false]
    refine ⟨X, Y, Z, ⟨tau2 xr, rfl⟩, ?_, ?_⟩
    · have h1 := tmFactor_succ_morphic (n := 5 + d) (by omega)
      rw [hwn, tau2_append, tau2_append, htau2_x, tau2_false] at h1
      have hdrop :
          (([true, false, false] ++ X) ++ [false, true, true, false] ++ tau2 y).drop 3 =
            X ++ [false, true, true, false] ++ tau2 y := by
        simp only [List.append_assoc]
        rfl
      have hstep : 5 + (d + 1) = (5 + d) + 1 := by omega
      rw [hstep, h1, hdrop]
      simp only [Y, List.append_assoc, List.cons_append, List.nil_append]
    · have h2 := tmFactor_succ_morphic (n := 5 + d + 1) (by omega)
      rw [hwn1, tau2_append, tau2_append, htau2_x, tau2_true] at h2
      have hdrop :
          (([true, false, false] ++ X) ++ [true, false, false, true] ++ tau2 z).drop 3 =
            X ++ [true, false, false, true] ++ tau2 z := by
        simp only [List.append_assoc]
        rfl
      have hstep : 5 + (d + 1) + 1 = (5 + d + 1) + 1 := by omega
      rw [hstep, h2, hdrop]
      simp only [Z, List.append_assoc, List.cons_append, List.nil_append]

/-- Strict ordering property: `w_n < w_{n+1}` for every `n ≥ 1`. -/
theorem tmFactor_lt_succ {n : ℕ} (hn : 1 ≤ n) : tmFactor n < tmFactor (n + 1) := by
  match n with
  | 0 => omega
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | m + 5 =>
    obtain ⟨x, y, z, _, h1, h2⟩ := tmFactor_common_prefix_split (m + 5) (by omega)
    rw [h1, h2, List.append_assoc, List.append_assoc, lex_append_left_lt_iff]
    exact List.Lex.rel Bool.false_lt_true

/-- **Lemma (`\ref{lem:ordering-prop}`, `main.tex:452-454`)**:
For every `n ≥ 1`, `w_n ≤ w_{n+1}`. -/
theorem tmFactor_le_succ {n : ℕ} (hn : 1 ≤ n) : tmFactor n ≤ tmFactor (n + 1) :=
  le_of_lt (tmFactor_lt_succ hn)

end InfiniteTMFactors

end Papers.arxiv_2507_23659
