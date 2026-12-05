module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Alweiss, Matthew Bowen, Marcin Sabok,
   "Sums, products, and exponents in two-colorings of the naturals", arXiv:2512.09598,
   https://arxiv.org/abs/2512.09598. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09598.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Thick-Cover Transfer Obstruction for `k ≥ 2`

This module formalizes an explicit two-coloring counterexample (`not_all_thick_transfer_step`)
showing why the final pigeonhole transfer step in Section 3.2's proof of the thick binary cover
lemma fails for `k ≥ 2` (here `k = 2`, `N = 3`). Specifically, we construct a disjoint binary
partition `R ∪ B = Set.univ` of `ℕ+` in which both `R` and `B` are multiplicatively and
additively thick, together with additively thick (hence additively piecewise syndetic) decreasing
subsets `R_seq 3 ⊆ R_seq 2 ⊆ R_seq 1 ⊆ R_seq 0 ⊆ R`, elements `t : Fin 3 → ℕ+`, `a ∈ R_seq 3`,
and `s ∈ R` satisfying all inductive and local-avoidance conditions, yet every valid pigeonhole
choice `r : Fin 4 → ℕ` in `{1, 2}` and every `i < j` with `r i = r j` fails `x + y ∈ B`.
-/

public section

namespace Papers.arxiv_2512_09598

/-! ### Prefix and Segment Product Helpers -/

private def obsPrefixProd {k : ℕ} (y : Fin k → ℕ+) (i : Fin (k + 1)) : ℕ+ :=
  ∏ s : Fin k, if s.1 < i.1 then y s else 1

private def obsSegProd {k : ℕ} (y : Fin k → ℕ+) (a b : ℕ) : ℕ+ :=
  ∏ s : Fin k, if a ≤ s.1 ∧ s.1 < b then y s else 1

private lemma obsPrefixProd_coe {k : ℕ} (y : Fin k → ℕ+) (i : Fin (k + 1)) :
    (obsPrefixProd y i : ℕ) = ∏ s : Fin k, if s.1 < i.1 then (y s : ℕ) else 1 := by
  unfold obsPrefixProd
  change PNat.coeMonoidHom (∏ s : Fin k, if s.1 < i.1 then y s else 1) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  split_ifs <;> rfl

private lemma obsSegProd_coe {k : ℕ} (y : Fin k → ℕ+) (a b : ℕ) :
    (obsSegProd y a b : ℕ) = ∏ s : Fin k, if a ≤ s.1 ∧ s.1 < b then (y s : ℕ) else 1 := by
  unfold obsSegProd
  change PNat.coeMonoidHom (∏ s : Fin k, if a ≤ s.1 ∧ s.1 < b then y s else 1) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  split_ifs <;> rfl

/-! ### Dyadic Block Structure and Disjoint Partition `(obsR, obsB)` -/

private def obsBlk (k : ℕ) : ℕ := 2 ^ (30 + 6 * k + k ^ 2)

private lemma obsBlk_zero : obsBlk 0 = 1073741824 := by
  norm_num [obsBlk]

private lemma obsBlk_pos (k : ℕ) : 0 < obsBlk k := by
  unfold obsBlk
  positivity

private lemma obsBlk_succ (k : ℕ) : obsBlk (k + 1) = 2 ^ (2 * k + 7) * obsBlk k := by
  unfold obsBlk
  have hexp : 30 + 6 * (k + 1) + (k + 1) ^ 2 = (2 * k + 7) + (30 + 6 * k + k ^ 2) := by ring
  rw [hexp, pow_add]

private lemma obsBlk_mul_128_le (k : ℕ) : 128 * obsBlk k ≤ obsBlk (k + 1) := by
  rw [obsBlk_succ]
  have hpow : 128 ≤ 2 ^ (2 * k + 7) := by
    calc
      128 = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ (2 * k + 7) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  exact Nat.mul_le_mul_right (obsBlk k) hpow

private lemma obsBlk_strictMono : StrictMono obsBlk := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have h1 := obsBlk_mul_128_le k
  have hk := obsBlk_pos k
  omega

private lemma le_obsBlk (k : ℕ) : k ≤ obsBlk k := by
  have hexp : k ≤ 30 + 6 * k + k ^ 2 := by omega
  have hpow : k < 2 ^ k := Nat.lt_pow_self (by decide : 1 < 2)
  exact le_trans hpow.le (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp)

private def inEvenObsBlk (x : ℕ) : Prop :=
  ∃ n : ℕ, obsBlk (2 * n) ≤ x ∧ x < obsBlk (2 * n + 1)

private def inOddObsBlk (x : ℕ) : Prop :=
  ∃ n : ℕ, obsBlk (2 * n + 1) ≤ x ∧ x < obsBlk (2 * n + 2)

private lemma obsBlk_interval_disjoint {k m x : ℕ}
    (hk : obsBlk k ≤ x ∧ x < obsBlk (k + 1)) (hm : obsBlk m ≤ x ∧ x < obsBlk (m + 1)) :
    k = m := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : obsBlk (k + 1) ≤ obsBlk m := obsBlk_strictMono.monotone (Nat.succ_le_of_lt hlt)
    omega
  · have hle : obsBlk (m + 1) ≤ obsBlk k := obsBlk_strictMono.monotone (Nat.succ_le_of_lt hgt)
    omega

private lemma not_inEvenObsBlk_of_lt {x : ℕ} (hx : x < obsBlk 0) : ¬ inEvenObsBlk x := by
  rintro ⟨n, hlo, _⟩
  have h0 : obsBlk 0 ≤ obsBlk (2 * n) := obsBlk_strictMono.monotone (Nat.zero_le _)
  omega

private lemma not_inEvenObsBlk_of_inOddObsBlk {x : ℕ} (hx : inOddObsBlk x) : ¬ inEvenObsBlk x := by
  rintro ⟨n, hn⟩
  rcases hx with ⟨m, hm⟩
  have heq := obsBlk_interval_disjoint hm hn
  omega

private lemma not_inOddObsBlk_of_inEvenObsBlk {x : ℕ} (hx : inEvenObsBlk x) : ¬ inOddObsBlk x :=
  fun hodd ↦ not_inEvenObsBlk_of_inOddObsBlk hodd hx

private def obsA : ℕ := 200

private def obsS_nat : ℕ := 10000

private def obsS : ℕ+ := ⟨obsS_nat, by decide⟩

private def obsT : Fin 3 → ℕ+ := ![2, 2, 4]

private lemma obsT_0 : obsT 0 = 2 := rfl
private lemma obsT_1 : obsT 1 = 2 := rfl
private lemma obsT_2 : obsT 2 = 4 := rfl

private lemma obsT_val_eq (m : Fin 3) :
    (obsT m : ℕ) = if m.1 = 0 then 2 else if m.1 = 1 then 2 else 4 := by
  fin_cases m <;> rfl

private lemma obsPrefixProd_val_eq (i : Fin 4) :
    (obsPrefixProd obsT i : ℕ) =
      if i.1 = 0 then 1 else if i.1 = 1 then 2 else if i.1 = 2 then 4 else 16 := by
  fin_cases i <;>
    simp only [obsPrefixProd_coe, Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    norm_num [obsT_0, obsT_1, obsT_2]

private lemma obsPrefixProd_le_16 (i : Fin 4) : (obsPrefixProd obsT i : ℕ) ≤ 16 := by
  rw [obsPrefixProd_val_eq]
  split_ifs <;> omega

private lemma obsPrefixProd_pos (i : Fin 4) : 1 ≤ (obsPrefixProd obsT i : ℕ) :=
  (obsPrefixProd obsT i).pos

private lemma obsSegProd_vals :
    obsSegProd obsT 0 1 = 2 ∧
    obsSegProd obsT 0 2 = 4 ∧
    obsSegProd obsT 0 3 = 16 ∧
    obsSegProd obsT 1 2 = 2 ∧
    obsSegProd obsT 1 3 = 8 ∧
    obsSegProd obsT 2 3 = 4 := by
  simp only [obsSegProd, Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply PNat.eq <;>
    simp [obsT_0, obsT_1, obsT_2]

private lemma obsSegProd_mem_finset {i j : Fin 4} (hij : i < j) :
    (obsSegProd obsT i.1 j.1 : ℕ) ∈ ({2, 4, 8, 16} : Finset ℕ) := by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> simp [obsSegProd_vals]

private lemma obsPrefixProd_dvd_obsSegProd {i j : Fin 4} (hij : i < j) :
    (obsPrefixProd obsT i : ℕ) ∣ (obsSegProd obsT i.1 j.1 : ℕ) ∧
    1 ≤ (obsSegProd obsT i.1 j.1 : ℕ) / (obsPrefixProd obsT i : ℕ) ∧
    (obsSegProd obsT i.1 j.1 : ℕ) / (obsPrefixProd obsT i : ℕ) ≤ 16 := by
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [obsPrefixProd_val_eq, obsSegProd_vals]

private def obsB : Set ℕ+ :=
  {x : ℕ+ |
    ((x : ℕ) < obsBlk 0 ∧
      ((x : ℕ) ∈ ({2, 4, 8, 16} : Finset ℕ) ∨
        (∃ i : Fin 4, (x : ℕ) = (obsPrefixProd obsT i : ℕ) * (obsA + obsS_nat)) ∨
        (∃ i : Fin 4, ∃ d ∈ (Finset.Icc 1 32 : Finset ℕ),
          (x : ℕ) = (obsPrefixProd obsT i : ℕ) * (obsA + d + 2 * obsS_nat)))) ∨
    inEvenObsBlk (x : ℕ)}

private def obsR : Set ℕ+ := obsBᶜ

private lemma obs_disjoint_ranges {i j : Fin 4} {d₁ d₂ : ℕ} (hd₁ : d₁ ≤ 32) (hd₂ : d₂ ≤ 32)
    (heq : (obsPrefixProd obsT i : ℕ) * (obsA + d₁) =
      (obsPrefixProd obsT j : ℕ) * (obsA + d₂)) :
    i = j ∧ d₁ = d₂ := by
  fin_cases i <;> fin_cases j <;>
    simp only [obsPrefixProd_val_eq, obsA] at heq <;>
    norm_num at heq <;>
    first
    | exact ⟨rfl, by omega⟩
    | omega

private lemma obs_rem_lt_obsS {i : Fin 4} {d : ℕ} (hd : d ≤ 32) :
    (obsPrefixProd obsT i : ℕ) * (obsA + d) < obsS_nat := by
  have hP := obsPrefixProd_le_16 i
  have : obsA = 200 := rfl
  have : obsS_nat = 10000 := rfl
  nlinarith

private lemma obs_mod_form {i : Fin 4} {d r : ℕ} (hd : d ≤ 32) :
    ((obsPrefixProd obsT i : ℕ) * (obsA + d + r * obsS_nat)) % obsS_nat =
      (obsPrefixProd obsT i : ℕ) * (obsA + d) := by
  have hlin : (obsPrefixProd obsT i : ℕ) * (obsA + d + r * obsS_nat) =
      (obsPrefixProd obsT i : ℕ) * (obsA + d) + (r * (obsPrefixProd obsT i : ℕ)) * obsS_nat := by
    ring
  rw [hlin, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (obs_rem_lt_obsS hd)]

private lemma obs_div_form {i : Fin 4} {d r : ℕ} (hd : d ≤ 32) :
    ((obsPrefixProd obsT i : ℕ) * (obsA + d + r * obsS_nat)) / obsS_nat =
      r * (obsPrefixProd obsT i : ℕ) := by
  have hlin : (obsPrefixProd obsT i : ℕ) * (obsA + d + r * obsS_nat) =
      (obsPrefixProd obsT i : ℕ) * (obsA + d) + (r * (obsPrefixProd obsT i : ℕ)) * obsS_nat := by
    ring
  rw [hlin, Nat.add_mul_div_right _ _ (by decide : 0 < obsS_nat),
    Nat.div_eq_of_lt (obs_rem_lt_obsS hd), zero_add]

private lemma obsR_of_range {x : ℕ+} (hlo : 200 ≤ (x : ℕ)) (hhi : (x : ℕ) ≤ 5504) :
    x ∈ obsR := by
  intro hxB
  have hlt0 : (x : ℕ) < obsBlk 0 := by rw [obsBlk_zero]; omega
  rcases hxB with ⟨_, hsmall⟩ | heven
  · rcases hsmall with hfin | ⟨i, hi⟩ | ⟨i, d, _, hi⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hfin
      omega
    · have hPi := obsPrefixProd_pos i
      have : obsA = 200 := rfl
      have : obsS_nat = 10000 := rfl
      nlinarith
    · have hPi := obsPrefixProd_pos i
      have : obsA = 200 := rfl
      have : obsS_nat = 10000 := rfl
      nlinarith
  · exact not_inEvenObsBlk_of_lt hlt0 heven

private lemma obsR_of_mod_zero {x : ℕ+} (hlo : obsS_nat ≤ (x : ℕ)) (hhi : (x : ℕ) < obsBlk 0)
    (hmod : (x : ℕ) % obsS_nat = 0) : x ∈ obsR := by
  intro hxB
  rcases hxB with ⟨_, hsmall⟩ | heven
  · rcases hsmall with hfin | ⟨i, hi⟩ | ⟨i, d, hd, hi⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hfin
      have : obsS_nat = 10000 := rfl
      omega
    · have hrem : (x : ℕ) % obsS_nat = (obsPrefixProd obsT i : ℕ) * (obsA + 0) := by
        rw [hi]
        simpa using obs_mod_form (i := i) (d := 0) (r := 1) (by omega)
      rw [hmod] at hrem
      have hPi := obsPrefixProd_pos i
      have : obsA = 200 := rfl
      nlinarith
    · have hd32 : d ≤ 32 := (Finset.mem_Icc.mp hd).2
      have hrem : (x : ℕ) % obsS_nat = (obsPrefixProd obsT i : ℕ) * (obsA + d) := by
        rw [hi]
        exact obs_mod_form (i := i) (d := d) (r := 2) hd32
      rw [hmod] at hrem
      have hPi := obsPrefixProd_pos i
      have : obsA = 200 := rfl
      nlinarith
  · exact not_inEvenObsBlk_of_lt hhi heven

private lemma obsR_of_shift_one {i : Fin 4} {d : ℕ} (hd1 : 1 ≤ d) (hd32 : d ≤ 32)
    {x : ℕ+} (hx : (x : ℕ) = (obsPrefixProd obsT i : ℕ) * (obsA + d + obsS_nat)) :
    x ∈ obsR := by
  intro hxB
  have hlt0 : (x : ℕ) < obsBlk 0 := by
    have hPi := obsPrefixProd_le_16 i
    have : obsA = 200 := rfl
    have : obsS_nat = 10000 := rfl
    rw [obsBlk_zero, hx]
    nlinarith
  have hx_ge : 10200 ≤ (x : ℕ) := by
    have hPi := obsPrefixProd_pos i
    have : obsA = 200 := rfl
    have : obsS_nat = 10000 := rfl
    rw [hx]
    nlinarith
  rcases hxB with ⟨_, hsmall⟩ | heven
  · rcases hsmall with hfin | ⟨j, hj⟩ | ⟨j, d', hd', hj⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hfin
      omega
    · have hmodx : (x : ℕ) % obsS_nat = (obsPrefixProd obsT i : ℕ) * (obsA + d) := by
        rw [hx]
        simpa using obs_mod_form (i := i) (d := d) (r := 1) hd32
      have hmodj : (x : ℕ) % obsS_nat = (obsPrefixProd obsT j : ℕ) * (obsA + 0) := by
        rw [hj]
        simpa using obs_mod_form (i := j) (d := 0) (r := 1) (by omega)
      have hd_eq := (obs_disjoint_ranges hd32 (by omega) (hmodx.symm.trans hmodj)).2
      omega
    · have hd'32 : d' ≤ 32 := (Finset.mem_Icc.mp hd').2
      have hdivx : (x : ℕ) / obsS_nat = 1 * (obsPrefixProd obsT i : ℕ) := by
        rw [hx]
        simpa using obs_div_form (i := i) (d := d) (r := 1) hd32
      have hdivj : (x : ℕ) / obsS_nat = 2 * (obsPrefixProd obsT j : ℕ) := by
        rw [hj]
        exact obs_div_form (i := j) (d := d') (r := 2) hd'32
      have hmodx : (x : ℕ) % obsS_nat = (obsPrefixProd obsT i : ℕ) * (obsA + d) := by
        rw [hx]
        simpa using obs_mod_form (i := i) (d := d) (r := 1) hd32
      have hmodj : (x : ℕ) % obsS_nat = (obsPrefixProd obsT j : ℕ) * (obsA + d') := by
        rw [hj]
        exact obs_mod_form (i := j) (d := d') (r := 2) hd'32
      have hij := (obs_disjoint_ranges hd32 hd'32 (hmodx.symm.trans hmodj)).1
      subst hij
      have hPi := obsPrefixProd_pos i
      omega
  · exact not_inEvenObsBlk_of_lt hlt0 heven

private lemma obsR_of_base_two {i : Fin 4}
    {x : ℕ+} (hx : (x : ℕ) = (obsPrefixProd obsT i : ℕ) * (obsA + 2 * obsS_nat)) :
    x ∈ obsR := by
  intro hxB
  have hlt0 : (x : ℕ) < obsBlk 0 := by
    have hPi := obsPrefixProd_le_16 i
    have : obsA = 200 := rfl
    have : obsS_nat = 10000 := rfl
    rw [obsBlk_zero, hx]
    nlinarith
  have hx_ge : 20200 ≤ (x : ℕ) := by
    have hPi := obsPrefixProd_pos i
    have : obsA = 200 := rfl
    have : obsS_nat = 10000 := rfl
    rw [hx]
    nlinarith
  rcases hxB with ⟨_, hsmall⟩ | heven
  · rcases hsmall with hfin | ⟨j, hj⟩ | ⟨j, d', hd', hj⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hfin
      omega
    · have hdivx : (x : ℕ) / obsS_nat = 2 * (obsPrefixProd obsT i : ℕ) := by
        rw [hx]
        simpa using obs_div_form (i := i) (d := 0) (r := 2) (by omega)
      have hdivj : (x : ℕ) / obsS_nat = 1 * (obsPrefixProd obsT j : ℕ) := by
        rw [hj]
        simpa using obs_div_form (i := j) (d := 0) (r := 1) (by omega)
      have hmodx : (x : ℕ) % obsS_nat = (obsPrefixProd obsT i : ℕ) * (obsA + 0) := by
        rw [hx]
        simpa using obs_mod_form (i := i) (d := 0) (r := 2) (by omega)
      have hmodj : (x : ℕ) % obsS_nat = (obsPrefixProd obsT j : ℕ) * (obsA + 0) := by
        rw [hj]
        simpa using obs_mod_form (i := j) (d := 0) (r := 1) (by omega)
      have hij := (obs_disjoint_ranges (by omega) (by omega) (hmodx.symm.trans hmodj)).1
      subst hij
      have hPi := obsPrefixProd_pos i
      omega
    · have hd'1 : 1 ≤ d' := (Finset.mem_Icc.mp hd').1
      have hd'32 : d' ≤ 32 := (Finset.mem_Icc.mp hd').2
      have hmodx : (x : ℕ) % obsS_nat = (obsPrefixProd obsT i : ℕ) * (obsA + 0) := by
        rw [hx]
        simpa using obs_mod_form (i := i) (d := 0) (r := 2) (by omega)
      have hmodj : (x : ℕ) % obsS_nat = (obsPrefixProd obsT j : ℕ) * (obsA + d') := by
        rw [hj]
        exact obs_mod_form (i := j) (d := d') (r := 2) hd'32
      have hd_eq := (obs_disjoint_ranges (by omega) hd'32 (hmodx.symm.trans hmodj)).2
      omega
  · exact not_inEvenObsBlk_of_lt hlt0 heven

private lemma obsR_of_inOddObsBlk {x : ℕ+} (hx : inOddObsBlk (x : ℕ)) : x ∈ obsR := by
  intro hxB
  rcases hx with ⟨n, hlo, hhi⟩
  have hge0 : obsBlk 0 ≤ (x : ℕ) :=
    le_trans (obsBlk_strictMono.monotone (Nat.zero_le _)) hlo
  rcases hxB with ⟨hlt0, _⟩ | heven
  · omega
  · exact not_inOddObsBlk_of_inEvenObsBlk heven ⟨n, hlo, hhi⟩

private lemma obsB_isThickSet : obsB.IsThickSet := by
  refine Set.isThickSet_iff.mpr fun F ↦ ?_
  let M : ℕ := F.sup (fun f ↦ (f : ℕ)) + 1
  let n : ℕ := M
  have h2n_pow : M < 2 ^ (2 * (2 * n) + 7) := by
    have h1 : M < 2 ^ M := Nat.lt_pow_self (by decide : 1 < 2)
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
  let t : ℕ+ := ⟨obsBlk (2 * n), obsBlk_pos _⟩
  refine ⟨t, fun f hf ↦ Or.inr ⟨n, ?_, ?_⟩⟩
  · have hf1 : 1 ≤ (f : ℕ) := f.pos
    have hmul : obsBlk (2 * n) * 1 ≤ (t : ℕ) * (f : ℕ) :=
      Nat.mul_le_mul_left (obsBlk (2 * n)) hf1
    rw [PNat.mul_coe, mul_comm (f : ℕ) (t : ℕ)]
    omega
  · have hfM : (f : ℕ) < M :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun g : ℕ+ ↦ (g : ℕ)) hf)
    have hlt : (t : ℕ) * (f : ℕ) < 2 ^ (2 * (2 * n) + 7) * obsBlk (2 * n) := by
      rw [mul_comm (2 ^ (2 * (2 * n) + 7))]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left (t : ℕ) hfM.le)
        (Nat.mul_lt_mul_of_pos_left h2n_pow (obsBlk_pos (2 * n)))
    rw [← obsBlk_succ (2 * n)] at hlt
    rw [PNat.mul_coe, mul_comm (f : ℕ) (t : ℕ)]
    exact hlt

private lemma obsR_isThickSet : obsR.IsThickSet := by
  refine Set.isThickSet_iff.mpr fun F ↦ ?_
  let M : ℕ := F.sup (fun f ↦ (f : ℕ)) + 1
  let n : ℕ := M
  have h2n_pow : M < 2 ^ (2 * (2 * n + 1) + 7) := by
    have h1 : M < 2 ^ M := Nat.lt_pow_self (by decide : 1 < 2)
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
  let t : ℕ+ := ⟨obsBlk (2 * n + 1), obsBlk_pos _⟩
  refine ⟨t, fun f hf ↦ obsR_of_inOddObsBlk ⟨n, ?_, ?_⟩⟩
  · have hf1 : 1 ≤ (f : ℕ) := f.pos
    have hmul : obsBlk (2 * n + 1) * 1 ≤ (t : ℕ) * (f : ℕ) :=
      Nat.mul_le_mul_left (obsBlk (2 * n + 1)) hf1
    rw [PNat.mul_coe, mul_comm (f : ℕ) (t : ℕ)]
    omega
  · have hfM : (f : ℕ) < M :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun g : ℕ+ ↦ (g : ℕ)) hf)
    have hlt : (t : ℕ) * (f : ℕ) < 2 ^ (2 * (2 * n + 1) + 7) * obsBlk (2 * n + 1) := by
      rw [mul_comm (2 ^ (2 * (2 * n + 1) + 7))]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left (t : ℕ) hfM.le)
        (Nat.mul_lt_mul_of_pos_left h2n_pow (obsBlk_pos (2 * n + 1)))
    rw [← obsBlk_succ (2 * n + 1)] at hlt
    rw [PNat.mul_coe, mul_comm (f : ℕ) (t : ℕ)]
    exact hlt

private lemma obsB_isAddThickSet : obsB.IsAddThickSet := by
  refine Set.isAddThickSet_iff.mpr fun F ↦ ?_
  let M : ℕ := F.sup (fun f ↦ (f : ℕ)) + 1
  let n : ℕ := M
  have hM_blk : M < obsBlk (2 * n) := by
    have h1 : M < 2 * n + 1 := by omega
    have h2 : 2 * n + 1 ≤ obsBlk (2 * n + 1) := le_obsBlk (2 * n + 1)
    have h3 : 2 * n ≤ obsBlk (2 * n) := le_obsBlk (2 * n)
    omega
  let t : ℕ+ := ⟨obsBlk (2 * n), obsBlk_pos _⟩
  refine ⟨t, fun f hf ↦ Or.inr ⟨n, ?_, ?_⟩⟩
  · have hcoe : ((f + t : ℕ+) : ℕ) = (f : ℕ) + obsBlk (2 * n) := rfl
    omega
  · have hfM : (f : ℕ) < M :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun g : ℕ+ ↦ (g : ℕ)) hf)
    have hmul : 2 * obsBlk (2 * n) ≤ obsBlk (2 * n + 1) := by
      have h1 := obsBlk_mul_128_le (2 * n)
      omega
    have hcoe : ((f + t : ℕ+) : ℕ) = (f : ℕ) + obsBlk (2 * n) := rfl
    omega

private def obsRSeq (m : Fin 4) : Set ℕ+ :=
  {x : ℕ+ |
    (obsA ≤ (x : ℕ) ∧ (x : ℕ) ≤ obsA + 40 * (3 - m.1)) ∨
    (∃ n : ℕ, obsBlk (2 * n + 1) + 40 * m.1 ≤ (x : ℕ) ∧
      (x : ℕ) + 40 * m.1 ≤ 2 * obsBlk (2 * n + 1))}

private lemma obsRSeq_isAddThickSet (m : Fin 4) : (obsRSeq m).IsAddThickSet := by
  refine Set.isAddThickSet_iff.mpr fun F ↦ ?_
  let M : ℕ := F.sup (fun f ↦ (f : ℕ)) + 1
  let n : ℕ := M + 200
  have hM_blk : M + 400 < obsBlk (2 * n + 1) := by
    have h1 : M + 400 < 2 * n + 1 := by omega
    exact lt_of_lt_of_le h1 (le_obsBlk (2 * n + 1))
  let t : ℕ+ := ⟨obsBlk (2 * n + 1) + 40 * m.1, Nat.add_pos_left (obsBlk_pos _) _⟩
  refine ⟨t, fun f hf ↦ Or.inr ⟨n, ?_, ?_⟩⟩
  · have hcoe : ((f + t : ℕ+) : ℕ) = (f : ℕ) + (obsBlk (2 * n + 1) + 40 * m.1) := rfl
    omega
  · have hfM : (f : ℕ) < M :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun g : ℕ+ ↦ (g : ℕ)) hf)
    have hm4 : m.1 ≤ 3 := Nat.le_of_lt_succ m.isLt
    have hcoe : ((f + t : ℕ+) : ℕ) = (f : ℕ) + (obsBlk (2 * n + 1) + 40 * m.1) := rfl
    omega

private lemma obsR_isAddThickSet : obsR.IsAddThickSet := by
  refine (obsRSeq_isAddThickSet 0).mono fun x hx ↦ ?_
  rcases hx with ⟨hlo, hhi⟩ | ⟨n, hlo, hhi⟩
  · exact obsR_of_range (by simpa [obsA] using hlo) (by have : obsA = 200 := rfl; omega)
  · refine obsR_of_inOddObsBlk ⟨n, by omega, ?_⟩
    have h1 := obsBlk_mul_128_le (2 * n + 1)
    have h2 : obsBlk (2 * n + 2) = obsBlk ((2 * n + 1) + 1) := rfl
    have hpos := obsBlk_pos (2 * n + 1)
    omega

private lemma obs_shift_step_bounds {m : Fin 3} {c : Fin 4} (hcm : c.1 ≤ m.1) {l : ℕ}
    (hl1 : 1 ≤ l) (hl2 : l ≤ 2) :
    ∃ d : ℕ, d ≤ 32 ∧
      (l : ℚ) * ((obsSegProd obsT c.1 m.1 : ℕ) : ℚ) / ((obsPrefixProd obsT c : ℕ) : ℚ) *
        ((obsT m : ℕ) : ℚ) = (d : ℚ) := by
  have hseg00 : (obsSegProd obsT 0 0 : ℕ) = 1 := by
    rw [obsSegProd_coe]
    exact Finset.prod_eq_one fun s _ ↦ by simp only [ite_eq_right_iff]; omega
  have hseg11 : (obsSegProd obsT 1 1 : ℕ) = 1 := by
    rw [obsSegProd_coe]
    exact Finset.prod_eq_one fun s _ ↦ by simp only [ite_eq_right_iff]; omega
  have hseg22 : (obsSegProd obsT 2 2 : ℕ) = 1 := by
    rw [obsSegProd_coe]
    exact Finset.prod_eq_one fun s _ ↦ by simp only [ite_eq_right_iff]; omega
  fin_cases m <;> fin_cases c <;> try exact absurd hcm (by decide)
  · refine ⟨2 * l, by omega, ?_⟩
    simp only [obsPrefixProd_val_eq, obsT_val_eq, hseg00, Nat.cast_one]
    norm_num; ring
  · refine ⟨4 * l, by omega, ?_⟩
    simp only [obsPrefixProd_val_eq, obsT_val_eq, obsSegProd_vals, PNat.val_ofNat]
    norm_num; ring
  · refine ⟨l, by omega, ?_⟩
    simp only [obsPrefixProd_val_eq, obsT_val_eq, hseg11]
    norm_num
  · refine ⟨16 * l, by omega, ?_⟩
    simp only [obsPrefixProd_val_eq, obsT_val_eq, obsSegProd_vals, PNat.val_ofNat]
    norm_num; ring
  · refine ⟨4 * l, by omega, ?_⟩
    simp only [obsPrefixProd_val_eq, obsT_val_eq, obsSegProd_vals, PNat.val_ofNat]
    norm_num; ring
  · refine ⟨l, by omega, ?_⟩
    simp only [obsPrefixProd_val_eq, obsT_val_eq, hseg22]
    norm_num

/-- Explicit two-coloring obstruction for the Section 3.2 thick-cover transfer step at `k = 2`
and `N = 3`: there exist multiplicatively and additively thick sets `R, B` partitioning `ℕ+`,
decreasing additively piecewise syndetic sets `R_seq 3 ⊆ R_seq 2 ⊆ R_seq 1 ⊆ R_seq 0 ⊆ R`,
`t : Fin 3 → ℕ+`, `a ∈ R_seq 3`, and `s ∈ R` satisfying every inductive condition `(1)-(3)` and
every local-avoidance and product hypothesis, yet every valid pigeonhole choice `r : Fin 4 → ℕ` in
`{1, 2}` and every `i < j` with `r i = r j` fails `x + y ∈ B` (in fact `x + y ∈ R`). -/
theorem not_all_thick_transfer_step :
    ∃ (R B : Set ℕ+) (R_seq : Fin 4 → Set ℕ+) (t : Fin 3 → ℕ+) (a s : ℕ+),
      R ∪ B = Set.univ ∧ Disjoint R B ∧
      R.IsThickSet ∧ B.IsThickSet ∧ R.IsAddThickSet ∧ B.IsAddThickSet ∧
      (∀ m : Fin 4, (R_seq m).IsAddPiecewiseSyndeticSet) ∧
      (∀ m : Fin 3, R_seq m.succ ⊆ R_seq m.castSucc) ∧
      R_seq 0 ⊆ R ∧
      (∀ i j : Fin 4, i < j → (∏ u : Fin 3, if i.1 ≤ u.1 ∧ u.1 < j.1 then t u else 1) ∈ B) ∧
      (∀ (m : Fin 4) (x : ℕ+),
        x ∈ R_seq m → x * (∏ u : Fin 3, if u.1 < m.1 then t u else 1) ∈ R) ∧
      (∀ (m : Fin 3) (c : Fin 4), c.1 ≤ m.1 → ∀ x ∈ R_seq m.succ,
        ∀ l ∈ (Finset.Icc 1 2 : Finset ℕ),
          x ∈ Set.ratPolyShiftPreimage
            (Polynomial.C ((l : ℚ) *
              (((∏ u : Fin 3, if c.1 ≤ u.1 ∧ u.1 < m.1 then t u else 1 : ℕ+) : ℕ) : ℚ) /
              (((∏ u : Fin 3, if u.1 < c.1 then t u else 1 : ℕ+) : ℕ) : ℚ)) * Polynomial.X)
            (t m) (R_seq m.castSucc)) ∧
      a ∈ R_seq 3 ∧ s ∈ R ∧
      (∀ i : Fin 4, (∏ u : Fin 3, if u.1 < i.1 then t u else 1) * s ∈ R) ∧
      (∀ i : Fin 4, a * (∏ u : Fin 3, if u.1 < i.1 then t u else 1) ^ 2 * s ∈ R) ∧
      (∀ (i j : Fin 4), i < j → ∀ l ∈ (Finset.Icc 1 2 : Finset ℕ),
        let pref := ∏ u : Fin 3, if u.1 < i.1 then t u else 1
        let seg := ∏ u : Fin 3, if i.1 ≤ u.1 ∧ u.1 < j.1 then t u else 1
        ∃ a' ∈ R_seq i,
          ((a' : ℕ) : ℚ) = ((a : ℕ) : ℚ) + (l : ℚ) * ((seg : ℕ) : ℚ) / ((pref : ℕ) : ℚ) ∧
          a' * pref ^ 2 * s ∈ R ∧
          (∃ r' ∈ (Finset.Icc 1 2 : Finset ℕ), pnatAddNatMul (a' * pref) (pref * s) r' ∈ B)) ∧
      (∀ i : Fin 4, ∃ r₀ ∈ (Finset.Icc 1 2 : Finset ℕ),
        pnatAddNatMul (a * (∏ u : Fin 3, if u.1 < i.1 then t u else 1))
          ((∏ u : Fin 3, if u.1 < i.1 then t u else 1) * s) r₀ ∈ B) ∧
      (∀ r : Fin 4 → ℕ,
        (∀ i : Fin 4, r i ∈ (Finset.Icc 1 2 : Finset ℕ) ∧
          pnatAddNatMul (a * (∏ u : Fin 3, if u.1 < i.1 then t u else 1))
            ((∏ u : Fin 3, if u.1 < i.1 then t u else 1) * s) (r i) ∈ B) →
        ∀ i j : Fin 4, i < j → r i = r j →
          let x := pnatAddNatMul (a * (∏ u : Fin 3, if u.1 < i.1 then t u else 1))
            ((∏ u : Fin 3, if u.1 < i.1 then t u else 1) * s) (r i)
          let y := ∏ u : Fin 3, if i.1 ≤ u.1 ∧ u.1 < j.1 then t u else 1
          pnatAddNatMul x y 1 ∈ R ∧ pnatAddNatMul x y 1 ∉ B) := by
  let a : ℕ+ := ⟨obsA, by decide⟩
  refine ⟨obsR, obsB, obsRSeq, obsT, a, obsS,
    Set.compl_union_self _, disjoint_compl_left,
    obsR_isThickSet, obsB_isThickSet, obsR_isAddThickSet, obsB_isAddThickSet,
    fun m ↦ (obsRSeq_isAddThickSet m).isAddPiecewiseSyndeticSet,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m x hx
    have hm3 : m.1 ≤ 2 := Nat.le_of_lt_succ m.isLt
    rcases hx with ⟨hlo, hhi⟩ | ⟨n, hlo, hhi⟩
    · refine Or.inl ⟨hlo, ?_⟩
      simp only [Fin.val_succ, Fin.val_castSucc] at hhi ⊢
      omega
    · refine Or.inr ⟨n, ?_, ?_⟩
      · simp only [Fin.val_succ, Fin.val_castSucc] at hlo ⊢
        omega
      · simp only [Fin.val_succ, Fin.val_castSucc] at hhi ⊢
        omega
  · intro x hx
    rcases hx with ⟨hlo, hhi⟩ | ⟨n, hlo, hhi⟩
    · exact obsR_of_range hlo (by have : obsA = 200 := rfl; omega)
    · refine obsR_of_inOddObsBlk ⟨n, by omega, ?_⟩
      have h1 := obsBlk_mul_128_le (2 * n + 1)
      have h2 : obsBlk (2 * n + 2) = obsBlk ((2 * n + 1) + 1) := rfl
      have hpos := obsBlk_pos (2 * n + 1)
      omega
  · intro i j hij
    have hmem := obsSegProd_mem_finset hij
    change (obsSegProd obsT i.1 j.1 : ℕ) ∈ ({2, 4, 8, 16} : Finset ℕ) at hmem
    have hlt17 : (obsSegProd obsT i.1 j.1 : ℕ) ≤ 16 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega
    refine Or.inl ⟨by rw [obsBlk_zero]; change (obsSegProd obsT i.1 j.1 : ℕ) < 1073741824; omega,
      Or.inl hmem⟩
  · intro m x hx
    have hPm_pos : 1 ≤ (obsPrefixProd obsT m : ℕ) := obsPrefixProd_pos m
    have hPm_le : (obsPrefixProd obsT m : ℕ) ≤ 16 := obsPrefixProd_le_16 m
    have hm3 : m.1 ≤ 3 := Nat.le_of_lt_succ m.isLt
    rcases hx with ⟨hlo, hhi⟩ | ⟨n, hlo, hhi⟩
    · have hx320 : (x : ℕ) ≤ 320 := by
        have : obsA = 200 := rfl
        omega
      refine obsR_of_range ?_ ?_
      · change (obsA : ℕ) ≤ (x : ℕ) * (obsPrefixProd obsT m : ℕ)
        nlinarith
      · change (x : ℕ) * (obsPrefixProd obsT m : ℕ) ≤ 5504
        nlinarith
    · have h40m : 40 * m.1 ≤ 120 := by omega
      have hxm : (x : ℕ) ≤ 2 * obsBlk (2 * n + 1) := by omega
      refine obsR_of_inOddObsBlk ⟨n, ?_, ?_⟩
      · change obsBlk (2 * n + 1) ≤ (x : ℕ) * (obsPrefixProd obsT m : ℕ)
        nlinarith
      · have h1 := obsBlk_mul_128_le (2 * n + 1)
        have h2 : obsBlk (2 * n + 2) = obsBlk ((2 * n + 1) + 1) := rfl
        have hpos := obsBlk_pos (2 * n + 1)
        change (x : ℕ) * (obsPrefixProd obsT m : ℕ) < obsBlk (2 * n + 2)
        nlinarith
  · intro m c hcm x hx l hl
    rcases Finset.mem_Icc.mp hl with ⟨hl1, hl2⟩
    obtain ⟨d, hd32, hdeq⟩ := obs_shift_step_bounds hcm hl1 hl2
    let x' : ℕ+ := ⟨(x : ℕ) + d, Nat.add_pos_left x.pos d⟩
    have hx'_coe : (x' : ℕ) = (x : ℕ) + d := rfl
    have hx' : x' ∈ obsRSeq m.castSucc := by
      have hm2 : m.1 ≤ 2 := Nat.le_of_lt_succ m.isLt
      rcases hx with ⟨hlo, hhi⟩ | ⟨n, hlo, hhi⟩
      · refine Or.inl ⟨?_, ?_⟩
        · omega
        · simp only [Fin.val_castSucc]
          simp only [Fin.val_succ] at hhi
          omega
      · refine Or.inr ⟨n, ?_, ?_⟩
        · simp only [Fin.val_castSucc]
          simp only [Fin.val_succ] at hlo
          omega
        · simp only [Fin.val_castSucc]
          simp only [Fin.val_succ] at hhi
          omega
    refine Set.mem_ratPolyShiftPreimage_iff.mpr ⟨x', hx', ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hx'Q : ((x' : ℕ) : ℚ) = ((x : ℕ) : ℚ) + (d : ℚ) := by exact_mod_cast hx'_coe
    rw [hx'Q]
    change ((x : ℕ) : ℚ) + (d : ℚ) =
      ((x : ℕ) : ℚ) +
        (l : ℚ) * ((obsSegProd obsT c.1 m.1 : ℕ) : ℚ) / ((obsPrefixProd obsT c : ℕ) : ℚ) *
          ((obsT m : ℕ) : ℚ)
    rw [hdeq]
  · exact Or.inl ⟨le_rfl, by simp [a]⟩
  · refine obsR_of_mod_zero (le_refl _) (by rw [obsBlk_zero]; decide) (by decide)
  · intro i
    have hPi1 := obsPrefixProd_pos i
    have hPi16 := obsPrefixProd_le_16 i
    refine obsR_of_mod_zero ?_ ?_ ?_
    · change obsS_nat ≤ (obsPrefixProd obsT i : ℕ) * obsS_nat
      nlinarith
    · rw [obsBlk_zero]
      change (obsPrefixProd obsT i : ℕ) * obsS_nat < 1073741824
      have : obsS_nat = 10000 := rfl
      nlinarith
    · change ((obsPrefixProd obsT i : ℕ) * obsS_nat) % obsS_nat = 0
      exact Nat.mul_mod_left _ _
  · intro i
    have hPi1 := obsPrefixProd_pos i
    have hPi16 := obsPrefixProd_le_16 i
    have hsq1 : 1 ≤ (obsPrefixProd obsT i : ℕ) ^ 2 := Nat.pow_pos hPi1
    have hsq256 : (obsPrefixProd obsT i : ℕ) ^ 2 ≤ 256 := by nlinarith
    have hprod1 : 200 ≤ obsA * (obsPrefixProd obsT i : ℕ) ^ 2 := by
      have : obsA = 200 := rfl
      nlinarith
    have hprod2 : obsA * (obsPrefixProd obsT i : ℕ) ^ 2 ≤ 51200 := by
      have : obsA = 200 := rfl
      nlinarith
    refine obsR_of_mod_zero ?_ ?_ ?_
    · change obsS_nat ≤ obsA * (obsPrefixProd obsT i : ℕ) ^ 2 * obsS_nat
      nlinarith
    · rw [obsBlk_zero]
      change obsA * (obsPrefixProd obsT i : ℕ) ^ 2 * obsS_nat < 1073741824
      have : obsS_nat = 10000 := rfl
      nlinarith
    · change (obsA * (obsPrefixProd obsT i : ℕ) ^ 2 * obsS_nat) % obsS_nat = 0
      exact Nat.mul_mod_left _ _
  · intro i j hij l hl
    rcases Finset.mem_Icc.mp hl with ⟨hl1, hl2⟩
    obtain ⟨hdvd, hq1, hq16⟩ := obsPrefixProd_dvd_obsSegProd hij
    let q : ℕ := (obsSegProd obsT i.1 j.1 : ℕ) / (obsPrefixProd obsT i : ℕ)
    let d : ℕ := l * q
    have hd1 : 1 ≤ d := Nat.mul_pos hl1 hq1
    have hd32 : d ≤ 32 := Nat.mul_le_mul hl2 hq16
    let a' : ℕ+ := ⟨obsA + d, by omega⟩
    have ha'_coe : (a' : ℕ) = obsA + d := rfl
    have ha'_mem : a' ∈ obsRSeq i := by
      have hi2 : i.1 ≤ 2 := by
        have := j.isLt
        have : i.1 < j.1 := hij
        omega
      refine Or.inl ⟨?_, ?_⟩
      · omega
      · omega
    have ha'_eq : ((a' : ℕ) : ℚ) =
        ((a : ℕ) : ℚ) + (l : ℚ) * ((obsSegProd obsT i.1 j.1 : ℕ) : ℚ) /
          ((obsPrefixProd obsT i : ℕ) : ℚ) := by
      have hmul : (obsPrefixProd obsT i : ℕ) * q = (obsSegProd obsT i.1 j.1 : ℕ) :=
        Nat.mul_div_cancel' hdvd
      have hmulQ : ((obsPrefixProd obsT i : ℕ) : ℚ) * (q : ℚ) =
          ((obsSegProd obsT i.1 j.1 : ℕ) : ℚ) := by exact_mod_cast hmul
      have hne : ((obsPrefixProd obsT i : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (obsPrefixProd obsT i).pos.ne'
      have ha'Q : ((a' : ℕ) : ℚ) = ((a : ℕ) : ℚ) + (l : ℚ) * (q : ℚ) := by
        exact_mod_cast ha'_coe
      rw [ha'Q]
      field_simp
      rw [add_mul, mul_assoc, mul_comm (q : ℚ) _, hmulQ]
    have ha'sq_R : a' * (obsPrefixProd obsT i) ^ 2 * obsS ∈ obsR := by
      have hPi1 := obsPrefixProd_pos i
      have hPi16 := obsPrefixProd_le_16 i
      have hsq1 : 1 ≤ (obsPrefixProd obsT i : ℕ) ^ 2 := Nat.pow_pos hPi1
      have hsq256 : (obsPrefixProd obsT i : ℕ) ^ 2 ≤ 256 := by nlinarith
      have hprod1 : 1 ≤ (obsA + d) * (obsPrefixProd obsT i : ℕ) ^ 2 := by
        have : obsA = 200 := rfl
        nlinarith
      have hprod2 : (obsA + d) * (obsPrefixProd obsT i : ℕ) ^ 2 ≤ 232 * 256 := by
        have : obsA = 200 := rfl
        nlinarith
      refine obsR_of_mod_zero ?_ ?_ ?_
      · change obsS_nat ≤ (obsA + d) * (obsPrefixProd obsT i : ℕ) ^ 2 * obsS_nat
        nlinarith
      · rw [obsBlk_zero]
        change (obsA + d) * (obsPrefixProd obsT i : ℕ) ^ 2 * obsS_nat < 1073741824
        have : obsS_nat = 10000 := rfl
        nlinarith
      · change ((obsA + d) * (obsPrefixProd obsT i : ℕ) ^ 2 * obsS_nat) % obsS_nat = 0
        exact Nat.mul_mod_left _ _
    have h2_B :
        pnatAddNatMul (a' * obsPrefixProd obsT i) (obsPrefixProd obsT i * obsS) 2 ∈ obsB := by
      refine Or.inl ⟨?_, Or.inr (Or.inr ⟨i, d, Finset.mem_Icc.mpr ⟨hd1, hd32⟩, ?_⟩)⟩
      · have hPi16 := obsPrefixProd_le_16 i
        rw [obsBlk_zero]
        simp only [coe_pnatAddNatMul, PNat.mul_coe]
        change (obsA + d) * (obsPrefixProd obsT i : ℕ) +
            2 * ((obsPrefixProd obsT i : ℕ) * obsS_nat) < 1073741824
        have : obsA = 200 := rfl
        have : obsS_nat = 10000 := rfl
        nlinarith
      · simp only [coe_pnatAddNatMul, PNat.mul_coe]
        change (obsA + d) * (obsPrefixProd obsT i : ℕ) +
            2 * ((obsPrefixProd obsT i : ℕ) * obsS_nat) =
          (obsPrefixProd obsT i : ℕ) * (obsA + d + 2 * obsS_nat)
        ring
    exact ⟨a', ha'_mem, ha'_eq, ha'sq_R, 2, Finset.mem_Icc.mpr (by decide), h2_B⟩
  · intro i
    refine ⟨1, Finset.mem_Icc.mpr (by decide), Or.inl ⟨?_, Or.inr (Or.inl ⟨i, ?_⟩)⟩⟩
    · have hPi16 := obsPrefixProd_le_16 i
      rw [obsBlk_zero]
      simp only [coe_pnatAddNatMul, PNat.mul_coe]
      change obsA * (obsPrefixProd obsT i : ℕ) +
          1 * ((obsPrefixProd obsT i : ℕ) * obsS_nat) < 1073741824
      have : obsA = 200 := rfl
      have : obsS_nat = 10000 := rfl
      nlinarith
    · simp only [coe_pnatAddNatMul, PNat.mul_coe]
      change obsA * (obsPrefixProd obsT i : ℕ) + 1 * ((obsPrefixProd obsT i : ℕ) * obsS_nat) =
        (obsPrefixProd obsT i : ℕ) * (obsA + obsS_nat)
      ring
  · intro r hr i j hij hrij
    have hr_one : ∀ m : Fin 4, r m = 1 := by
      intro m
      obtain ⟨hm_icc, hm_B⟩ := hr m
      rcases Finset.mem_Icc.mp hm_icc with ⟨hm1, hm2⟩
      have h12 : r m = 1 ∨ r m = 2 := by omega
      rcases h12 with hm_eq | hm_eq
      · exact hm_eq
      · exfalso
        have hR : pnatAddNatMul (a * obsPrefixProd obsT m) (obsPrefixProd obsT m * obsS) 2 ∈
            obsR := by
          refine obsR_of_base_two (i := m) ?_
          simp only [coe_pnatAddNatMul, PNat.mul_coe]
          change obsA * (obsPrefixProd obsT m : ℕ) +
              2 * ((obsPrefixProd obsT m : ℕ) * obsS_nat) =
            (obsPrefixProd obsT m : ℕ) * (obsA + 2 * obsS_nat)
          ring
        rw [hm_eq] at hm_B
        exact hR hm_B
    rw [hr_one i]
    obtain ⟨hdvd, hq1, hq16⟩ := obsPrefixProd_dvd_obsSegProd hij
    let d : ℕ := (obsSegProd obsT i.1 j.1 : ℕ) / (obsPrefixProd obsT i : ℕ)
    have hd32 : d ≤ 32 := by omega
    have hx_R : pnatAddNatMul
        (pnatAddNatMul (a * obsPrefixProd obsT i) (obsPrefixProd obsT i * obsS) 1)
        (obsSegProd obsT i.1 j.1) 1 ∈ obsR := by
      refine obsR_of_shift_one (i := i) hq1 hd32 ?_
      have hmul : (obsPrefixProd obsT i : ℕ) * d = (obsSegProd obsT i.1 j.1 : ℕ) :=
        Nat.mul_div_cancel' hdvd
      simp only [coe_pnatAddNatMul, PNat.mul_coe]
      change obsA * (obsPrefixProd obsT i : ℕ) +
          1 * ((obsPrefixProd obsT i : ℕ) * obsS_nat) +
          1 * (obsSegProd obsT i.1 j.1 : ℕ) =
        (obsPrefixProd obsT i : ℕ) * (obsA + d + obsS_nat)
      rw [← hmul]
      ring
    exact ⟨hx_R, hx_R⟩

end Papers.arxiv_2512_09598
