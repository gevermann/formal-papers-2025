module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katariina Paturi, "Reversibility, balance
   and expansivity of non-uniform cellular automata", arXiv:2507.06896,
   https://arxiv.org/abs/2507.06896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2507_06896.Defs

/-!
# Recurrent Bijective Non-Reversible NUCA Counterexample

This module formalizes Example 1 of `samplepaper.tex`
(`arXiv:2507.06896`, Section 3) strictly under standard Lean axioms:

* `Papers.arxiv_2507_06896.literal_example1_not_recurrent`: disproof showing that the paper's
  literal rule distribution `... w₃ w₂ w₁ w₂ w₃ ...` fails spatial recurrence under every shift.
* `Papers.arxiv_2507_06896.example_recurrent_bijective_not_reversible`: repaired spatially
  recurrent, bijective 1D NUCA over `ZMod 2` that is not reversible.

## Source correspondence

Corresponds to `samplepaper.tex` (`arXiv:2507.06896`, Section 3,
Example 1).

## Formalization notes

In Example 1 (`samplepaper.tex:160-162, 172, 185`), defining `u_n = (f_R)^n g (f_L)^n`,
`w_n = u_1 ... u_n`, and `θ = ... w_3 w_2 w_1 w_2 w_3 ...` yields a non-recurrent distribution
because the 4-cell block `(g, f_L, f_R, g)` occurs uniquely at the central `w_1 w_2` boundary
(`Papers.arxiv_2507_06896.literal_example1_not_recurrent`). Replacing the block order by the
Toeplitz-like interleaving `v_0 = u_1`, `v_{n+1} = v_n u_{n+2} v_n` yields a genuinely spatially
recurrent, bijective, non-reversible example over the same rule set `{f_L, f_R, g}`
(`Papers.arxiv_2507_06896.example_recurrent_bijective_not_reversible`).
-/

public section

namespace Papers.arxiv_2507_06896

/-! ### Example 1: Recurrent bijective NUCA that is not reversible -/

/-- Left-neighbor parity rule `f_L(a, b, c) = a + b` over `ZMod 2`. -/
def exRuleL : GradedLocalRule (ZMod 2) where
  radius := 1
  rule w := w 0 + w 1

/-- Right-neighbor parity rule `f_R(a, b, c) = b + c` over `ZMod 2`. -/
def exRuleR : GradedLocalRule (ZMod 2) where
  radius := 1
  rule w := w 1 + w 2

/-- Identity rule `g(a, b, c) = b` over `ZMod 2`. -/
def exRuleG : GradedLocalRule (ZMod 2) where
  radius := 1
  rule w := w 1

/-- The finite rule set `{f_L, f_R, g}` from Example 1 (`samplepaper.tex:154`). -/
noncomputable def exRuleSet : RuleSet (ZMod 2) := by
  classical
  exact {exRuleL, exRuleR, exRuleG}

private def exHalfSpan : ℕ → ℕ
  | 0 => 0
  | n + 1 => 3 * exHalfSpan n + 2

private lemma exHalfSpan_le (n : ℕ) : n ≤ exHalfSpan n := by
  induction n with
  | zero => simp [exHalfSpan]
  | succ n ih =>
    simp only [exHalfSpan]
    omega

private lemma exHalfSpan_mono {m n : ℕ} (h : m ≤ n) : exHalfSpan m ≤ exHalfSpan n := by
  induction h with
  | refl => exact le_refl _
  | step _ ih =>
    simp only [exHalfSpan]
    omega

private def exBlockOrderAux : ℕ → ℤ → ℕ
  | 0, _ => 1
  | n + 1, k =>
    let L : ℤ := (exHalfSpan n : ℤ)
    if k = -L - 1 ∨ k = L + 1 then n + 2
    else if L + 2 ≤ k then exBlockOrderAux n (k - (2 * L + 2))
    else if k ≤ -L - 2 then exBlockOrderAux n (k + (2 * L + 2))
    else exBlockOrderAux n k

private lemma exBlockOrderAux_pos (n : ℕ) (k : ℤ) : 1 ≤ exBlockOrderAux n k := by
  induction n generalizing k with
  | zero => simp [exBlockOrderAux]
  | succ n ih =>
    simp only [exBlockOrderAux]
    split_ifs <;> simp [ih]

private lemma exBlockOrderAux_stable (n d : ℕ) (k : ℤ) (hk : |k| ≤ (exHalfSpan n : ℤ)) :
    exBlockOrderAux (n + d) k = exBlockOrderAux n k := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hnd : (exHalfSpan n : ℤ) ≤ (exHalfSpan (n + d) : ℤ) :=
      Int.ofNat_le.2 (exHalfSpan_mono (Nat.le_add_right n d))
    have hk' : |k| ≤ (exHalfSpan (n + d) : ℤ) := le_trans hk hnd
    have hL : -(exHalfSpan (n + d) : ℤ) ≤ k ∧ k ≤ (exHalfSpan (n + d) : ℤ) := abs_le.1 hk'
    rw [Nat.add_succ]
    simp only [exBlockOrderAux]
    split_ifs <;> omega

private def exBlockOrder (k : ℤ) : ℕ :=
  exBlockOrderAux k.natAbs k

private lemma exBlockOrder_eq_aux {n : ℕ} {k : ℤ} (hk : |k| ≤ (exHalfSpan n : ℤ)) :
    exBlockOrder k = exBlockOrderAux n k := by
  have hk0 : |k| ≤ (exHalfSpan k.natAbs : ℤ) := by
    have h1 : (k.natAbs : ℤ) ≤ (exHalfSpan k.natAbs : ℤ) := Int.ofNat_le.2 (exHalfSpan_le _)
    have h2 : |k| = (k.natAbs : ℤ) := Int.abs_eq_natAbs k
    omega
  have hmax1 : n + (max n k.natAbs - n) = max n k.natAbs := Nat.add_sub_of_le (le_max_left _ _)
  have hmax2 : k.natAbs + (max n k.natAbs - k.natAbs) = max n k.natAbs :=
    Nat.add_sub_of_le (le_max_right _ _)
  rw [exBlockOrder, ← exBlockOrderAux_stable k.natAbs (max n k.natAbs - k.natAbs) k hk0,
    hmax2, ← hmax1, exBlockOrderAux_stable n (max n k.natAbs - n) k hk]

private lemma exBlockOrder_pos (k : ℤ) : 1 ≤ exBlockOrder k :=
  exBlockOrderAux_pos k.natAbs k

private lemma exBlockOrder_peak (n : ℕ) : exBlockOrder ((exHalfSpan n : ℤ) + 1) = n + 2 := by
  have hL : (exHalfSpan (n + 1) : ℤ) = 3 * (exHalfSpan n : ℤ) + 2 := by
    simp [exHalfSpan, Nat.cast_add, Nat.cast_mul]
  rw [exBlockOrder_eq_aux (n := n + 1) (by rw [abs_of_nonneg (by omega)]; omega)]
  simp [exBlockOrderAux]

private lemma exBlockOrder_shift_right (n : ℕ) (k : ℤ) (hk : |k| ≤ (exHalfSpan n : ℤ)) :
    exBlockOrder (k + (2 * (exHalfSpan n : ℤ) + 2)) = exBlockOrder k := by
  have hL : (exHalfSpan (n + 1) : ℤ) = 3 * (exHalfSpan n : ℤ) + 2 := by
    simp [exHalfSpan, Nat.cast_add, Nat.cast_mul]
  have hk0 : -(exHalfSpan n : ℤ) ≤ k ∧ k ≤ (exHalfSpan n : ℤ) := abs_le.1 hk
  have hk1 : |k + (2 * (exHalfSpan n : ℤ) + 2)| ≤ (exHalfSpan (n + 1) : ℤ) := by
    rw [abs_of_nonneg (by omega)]
    omega
  rw [exBlockOrder_eq_aux hk1, exBlockOrder_eq_aux hk]
  simp only [exBlockOrderAux]
  split_ifs with h1 h2 h3
  · omega
  · congr 1
    ring
  · omega
  · omega

private def exBlockLen (k : ℤ) : ℕ :=
  2 * exBlockOrder k + 1

private lemma exBlockLen_ge_three (k : ℤ) : 3 ≤ exBlockLen k := by
  have := exBlockOrder_pos k
  simp only [exBlockLen]
  omega

private def exBlockPos : ℕ → ℤ
  | 0 => 0
  | n + 1 => exBlockPos n + (exBlockLen (Int.ofNat n) : ℤ)

private def exBlockNeg : ℕ → ℤ
  | 0 => -(exBlockLen (Int.negSucc 0) : ℤ)
  | n + 1 => exBlockNeg n - (exBlockLen (Int.negSucc (n + 1)) : ℤ)

private def exBlockStart : ℤ → ℤ
  | Int.ofNat n => exBlockPos n
  | Int.negSucc n => exBlockNeg n

private lemma exBlockStart_succ (k : ℤ) :
    exBlockStart (k + 1) = exBlockStart k + (exBlockLen k : ℤ) := by
  cases k with
  | ofNat n =>
    have h1 : (Int.ofNat n : ℤ) + 1 = Int.ofNat (n + 1) := rfl
    rw [h1]
    simp [exBlockStart, exBlockPos]
  | negSucc n =>
    cases n with
    | zero =>
      have h1 : (Int.negSucc 0 : ℤ) + 1 = Int.ofNat 0 := rfl
      rw [h1]
      simp [exBlockStart, exBlockPos, exBlockNeg]
    | succ n =>
      have hsucc : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      rw [hsucc]
      simp only [exBlockStart, exBlockNeg]
      omega

private lemma exBlockStart_strictMono : StrictMono exBlockStart := by
  refine strictMono_int_of_lt_succ fun k ↦ ?_
  rw [exBlockStart_succ]
  have := exBlockLen_ge_three k
  omega

private lemma exBlockStart_nat_ge (n : ℕ) : (3 * n : ℤ) ≤ exBlockStart n := by
  induction n with
  | zero => simp [exBlockStart, exBlockPos]
  | succ n ih =>
    have h1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
    rw [h1, exBlockStart_succ]
    have := exBlockLen_ge_three n
    omega

private lemma exBlockStart_neg_le (n : ℕ) : exBlockStart (-(n : ℤ)) ≤ -(3 * (n : ℤ)) := by
  induction n with
  | zero => simp [exBlockStart, exBlockPos]
  | succ n ih =>
    have h1 : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by omega
    have h2 := exBlockStart_succ (-((n + 1 : ℕ) : ℤ))
    rw [h1] at h2
    have := exBlockLen_ge_three (-((n + 1 : ℕ) : ℤ))
    omega

private lemma exists_exBlock (x : ℤ) :
    ∃ k : ℤ, exBlockStart k ≤ x ∧ x < exBlockStart (k + 1) := by
  have h1 : exBlockStart (-(x.natAbs + 1 : ℕ)) ≤ x := by
    have := exBlockStart_neg_le (x.natAbs + 1)
    omega
  have h2 : x < exBlockStart (x.natAbs + 1 : ℕ) := by
    have := exBlockStart_nat_ge (x.natAbs + 1)
    omega
  have hrange : ∀ d : ℕ, exBlockStart (-(x.natAbs + 1 : ℕ)) ≤ x →
      x < exBlockStart (-(x.natAbs + 1 : ℕ) + (d : ℤ)) →
      ∃ k : ℤ, exBlockStart k ≤ x ∧ x < exBlockStart (k + 1) := by
    intro d
    induction d with
    | zero =>
      intro ha hb
      simp only [Nat.cast_zero, add_zero] at hb
      omega
    | succ d ih =>
      intro ha hb
      by_cases hmid : x < exBlockStart (-(x.natAbs + 1 : ℕ) + (d : ℤ))
      · exact ih ha hmid
      · refine ⟨-(x.natAbs + 1 : ℕ) + (d : ℤ), by omega, ?_⟩
        have heq : -(x.natAbs + 1 : ℕ) + (d : ℤ) + 1 =
            -(x.natAbs + 1 : ℕ) + ((d + 1 : ℕ) : ℤ) := by omega
        rw [heq]
        exact hb
  refine hrange (2 * (x.natAbs + 1)) h1 ?_
  have heq : -(x.natAbs + 1 : ℕ) + ((2 * (x.natAbs + 1) : ℕ) : ℤ) = (x.natAbs + 1 : ℕ) := by
    omega
  rw [heq]
  exact h2

private lemma exBlock_unique {k₁ k₂ x : ℤ}
    (h1a : exBlockStart k₁ ≤ x) (h1b : x < exBlockStart (k₁ + 1))
    (h2a : exBlockStart k₂ ≤ x) (h2b : x < exBlockStart (k₂ + 1)) : k₁ = k₂ := by
  by_contra hne
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have : exBlockStart (k₁ + 1) ≤ exBlockStart k₂ := exBlockStart_strictMono.monotone (by omega)
    omega
  · exact hne rfl
  · have : exBlockStart (k₂ + 1) ≤ exBlockStart k₁ := exBlockStart_strictMono.monotone (by omega)
    omega

private noncomputable def exBlockIndex (x : ℤ) : ℤ :=
  Classical.choose (exists_exBlock x)

private lemma exBlockIndex_spec (x : ℤ) :
    exBlockStart (exBlockIndex x) ≤ x ∧ x < exBlockStart (exBlockIndex x + 1) :=
  Classical.choose_spec (exists_exBlock x)

private lemma exBlockIndex_eq_of_mem {k x : ℤ}
    (ha : exBlockStart k ≤ x) (hb : x < exBlockStart (k + 1)) :
    exBlockIndex x = k :=
  exBlock_unique (exBlockIndex_spec x).1 (exBlockIndex_spec x).2 ha hb

private noncomputable def exDist (x : ℤ) : GradedLocalRule (ZMod 2) :=
  let k := exBlockIndex x
  let c := exBlockStart k + (exBlockOrder k : ℤ)
  if x < c then exRuleR
  else if x = c then exRuleG
  else exRuleL

private lemma exDist_mem (x : ℤ) : exDist x ∈ exRuleSet := by
  dsimp only [exDist, exRuleSet]
  split_ifs <;> simp

private lemma exDist_of_lt {k x : ℤ} (ha : exBlockStart k ≤ x)
    (hb : x < exBlockStart k + (exBlockOrder k : ℤ)) :
    exDist x = exRuleR := by
  have hk : exBlockIndex x = k := by
    refine exBlockIndex_eq_of_mem ha ?_
    rw [exBlockStart_succ]
    simp only [exBlockLen]
    omega
  simp only [exDist, hk, hb, ↓reduceIte]

private lemma exDist_center (k : ℤ) :
    exDist (exBlockStart k + (exBlockOrder k : ℤ)) = exRuleG := by
  have hk : exBlockIndex (exBlockStart k + (exBlockOrder k : ℤ)) = k := by
    refine exBlockIndex_eq_of_mem (by omega) ?_
    rw [exBlockStart_succ]
    simp only [exBlockLen]
    omega
  simp only [exDist, hk, lt_irrefl, ↓reduceIte]

private lemma exDist_of_gt {k x : ℤ} (ha : exBlockStart k + (exBlockOrder k : ℤ) < x)
    (hb : x < exBlockStart (k + 1)) :
    exDist x = exRuleL := by
  have hk : exBlockIndex x = k := by
    refine exBlockIndex_eq_of_mem ?_ hb
    omega
  have hnotlt : ¬ x < exBlockStart k + (exBlockOrder k : ℤ) := by omega
  have hne : x ≠ exBlockStart k + (exBlockOrder k : ℤ) := by omega
  simp only [exDist, hk, hnotlt, hne, ↓reduceIte]

private lemma globalTransition_exDist_of_lt {k x : ℤ} (c : ℤ → ZMod 2)
    (ha : exBlockStart k ≤ x) (hb : x < exBlockStart k + (exBlockOrder k : ℤ)) :
    globalTransition exDist c x = c x + c (x + 1) := by
  rw [globalTransition_apply, exDist_of_lt ha hb]
  simp [exRuleR, Dynamics.twoSidedWindow_apply]
  ring_nf

private lemma globalTransition_exDist_center (k : ℤ) (c : ℤ → ZMod 2) :
    globalTransition exDist c (exBlockStart k + (exBlockOrder k : ℤ)) =
      c (exBlockStart k + (exBlockOrder k : ℤ)) := by
  rw [globalTransition_apply, exDist_center]
  simp [exRuleG, Dynamics.twoSidedWindow_apply]

private lemma globalTransition_exDist_of_gt {k x : ℤ} (c : ℤ → ZMod 2)
    (ha : exBlockStart k + (exBlockOrder k : ℤ) < x) (hb : x < exBlockStart (k + 1)) :
    globalTransition exDist c x = c (x - 1) + c x := by
  rw [globalTransition_apply, exDist_of_gt ha hb]
  simp [exRuleL, Dynamics.twoSidedWindow_apply]

private lemma exDist_injective : Function.Injective (globalTransition exDist) := by
  intro c e hce
  funext x
  obtain ⟨k, hxa, hxb⟩ := exists_exBlock x
  let center := exBlockStart k + (exBlockOrder k : ℤ)
  have hcenter : c center = e center := by
    have h0 := congrFun hce center
    rwa [globalTransition_exDist_center, globalTransition_exDist_center] at h0
  rcases lt_trichotomy x center with hlt | rfl | hgt
  · have hleft : ∀ d : ℕ, exBlockStart k ≤ center - (d : ℤ) →
        c (center - (d : ℤ)) = e (center - (d : ℤ)) := by
      intro d
      induction d with
      | zero =>
        intro _
        simpa using hcenter
      | succ d ih =>
        intro hd
        have hd' : exBlockStart k ≤ center - (d : ℤ) := by omega
        have hlt' : center - ((d + 1 : ℕ) : ℤ) < center := by omega
        have h0 := congrFun hce (center - ((d + 1 : ℕ) : ℤ))
        rw [globalTransition_exDist_of_lt c hd hlt',
          globalTransition_exDist_of_lt e hd hlt'] at h0
        have hstep : center - ((d + 1 : ℕ) : ℤ) + 1 = center - (d : ℤ) := by omega
        rw [hstep, ih hd'] at h0
        exact add_right_cancel h0
    have hdiff : center - ((center - x).toNat : ℤ) = x := by omega
    rw [← hdiff]
    exact hleft (center - x).toNat (by omega)
  · exact hcenter
  · have hright : ∀ d : ℕ, center + (d : ℤ) < exBlockStart (k + 1) →
        c (center + (d : ℤ)) = e (center + (d : ℤ)) := by
      intro d
      induction d with
      | zero =>
        intro _
        simpa using hcenter
      | succ d ih =>
        intro hd
        have hd' : center + (d : ℤ) < exBlockStart (k + 1) := by omega
        have hgt' : center < center + ((d + 1 : ℕ) : ℤ) := by omega
        have h0 := congrFun hce (center + ((d + 1 : ℕ) : ℤ))
        rw [globalTransition_exDist_of_gt c hgt' hd,
          globalTransition_exDist_of_gt e hgt' hd] at h0
        have hstep : center + ((d + 1 : ℕ) : ℤ) - 1 = center + (d : ℤ) := by omega
        rw [hstep, ih hd'] at h0
        exact add_left_cancel h0
    have hdiff : center + ((x - center).toNat : ℤ) = x := by omega
    rw [← hdiff]
    exact hright (x - center).toNat (by omega)

private def exLeftPreimage (y : ℤ → ZMod 2) (center : ℤ) : ℕ → ZMod 2
  | 0 => y center
  | d + 1 => y (center - ((d + 1 : ℕ) : ℤ)) + exLeftPreimage y center d

private def exRightPreimage (y : ℤ → ZMod 2) (center : ℤ) : ℕ → ZMod 2
  | 0 => y center
  | d + 1 => y (center + ((d + 1 : ℕ) : ℤ)) + exRightPreimage y center d

private noncomputable def exPreimage (y : ℤ → ZMod 2) (x : ℤ) : ZMod 2 :=
  let k := exBlockIndex x
  let center := exBlockStart k + (exBlockOrder k : ℤ)
  if x ≤ center then exLeftPreimage y center (center - x).toNat
  else exRightPreimage y center (x - center).toNat

private lemma exPreimage_center (y : ℤ → ZMod 2) (k : ℤ) :
    exPreimage y (exBlockStart k + (exBlockOrder k : ℤ)) =
      y (exBlockStart k + (exBlockOrder k : ℤ)) := by
  have hk : exBlockIndex (exBlockStart k + (exBlockOrder k : ℤ)) = k := by
    refine exBlockIndex_eq_of_mem (by omega) ?_
    rw [exBlockStart_succ]
    simp only [exBlockLen]
    omega
  simp [exPreimage, hk, exLeftPreimage]

private lemma exPreimage_left (y : ℤ → ZMod 2) (k : ℤ) (d : ℕ)
    (hd : exBlockStart k ≤ exBlockStart k + (exBlockOrder k : ℤ) - (d : ℤ)) :
    exPreimage y (exBlockStart k + (exBlockOrder k : ℤ) - (d : ℤ)) =
      exLeftPreimage y (exBlockStart k + (exBlockOrder k : ℤ)) d := by
  let center := exBlockStart k + (exBlockOrder k : ℤ)
  have hk : exBlockIndex (center - (d : ℤ)) = k := by
    refine exBlockIndex_eq_of_mem hd ?_
    rw [exBlockStart_succ]
    simp only [exBlockLen]
    omega
  have hle : center - (d : ℤ) ≤ center := by omega
  have htoNat : (center - (center - (d : ℤ))).toNat = d := by omega
  change (if center - (d : ℤ) ≤
      exBlockStart (exBlockIndex (center - (d : ℤ))) +
        (exBlockOrder (exBlockIndex (center - (d : ℤ))) : ℤ) then _ else _) = _
  rw [hk, ite_eq_left_iff.mpr fun h ↦ absurd hle h, htoNat]

private lemma exPreimage_right (y : ℤ → ZMod 2) (k : ℤ) (d : ℕ)
    (hd : exBlockStart k + (exBlockOrder k : ℤ) + (d : ℤ) < exBlockStart (k + 1)) :
    exPreimage y (exBlockStart k + (exBlockOrder k : ℤ) + (d : ℤ)) =
      exRightPreimage y (exBlockStart k + (exBlockOrder k : ℤ)) d := by
  let center := exBlockStart k + (exBlockOrder k : ℤ)
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [exPreimage_center, exRightPreimage]
  · have hk : exBlockIndex (center + (d : ℤ)) = k := by
      refine exBlockIndex_eq_of_mem ?_ hd
      omega
    have hnotle : ¬ center + (d : ℤ) ≤ center := by omega
    have htoNat : (center + (d : ℤ) - center).toNat = d := by omega
    change (if center + (d : ℤ) ≤
        exBlockStart (exBlockIndex (center + (d : ℤ))) +
          (exBlockOrder (exBlockIndex (center + (d : ℤ))) : ℤ) then _ else _) = _
    rw [hk, ite_eq_right_iff.mpr fun h ↦ absurd h hnotle, htoNat]

private lemma exDist_surjective : Function.Surjective (globalTransition exDist) := by
  intro y
  refine ⟨exPreimage y, funext fun x ↦ ?_⟩
  obtain ⟨k, hxa, hxb⟩ := exists_exBlock x
  let center := exBlockStart k + (exBlockOrder k : ℤ)
  rcases lt_trichotomy x center with hlt | rfl | hgt
  · rw [globalTransition_exDist_of_lt (exPreimage y) hxa hlt]
    set d := (center - x).toNat - 1
    have hx : x = center - ((d + 1 : ℕ) : ℤ) := by omega
    have hx1 : x + 1 = center - (d : ℤ) := by omega
    rw [hx1, hx, exPreimage_left y k (d + 1) (by omega), exPreimage_left y k d (by omega)]
    simp only [exLeftPreimage]
    have hchar : ∀ a : ZMod 2, a + a = 0 := fun a ↦ CharTwo.add_self_eq_zero a
    calc y (center - ((d + 1 : ℕ) : ℤ)) + exLeftPreimage y center d + exLeftPreimage y center d
        = y (center - ((d + 1 : ℕ) : ℤ)) +
            (exLeftPreimage y center d + exLeftPreimage y center d) := by ring
      _ = y (center - ((d + 1 : ℕ) : ℤ)) := by rw [hchar, add_zero]
  · rw [globalTransition_exDist_center, exPreimage_center]
  · rw [globalTransition_exDist_of_gt (exPreimage y) hgt hxb]
    set d := (x - center).toNat - 1
    have hx : x = center + ((d + 1 : ℕ) : ℤ) := by omega
    have hx1 : x - 1 = center + (d : ℤ) := by omega
    rw [hx1, hx, exPreimage_right y k d (by omega), exPreimage_right y k (d + 1) (by omega)]
    simp only [exRightPreimage]
    have hchar : ∀ a : ZMod 2, a + a = 0 := fun a ↦ CharTwo.add_self_eq_zero a
    calc exRightPreimage y center d + (y (center + ((d + 1 : ℕ) : ℤ)) + exRightPreimage y center d)
        = y (center + ((d + 1 : ℕ) : ℤ)) +
            (exRightPreimage y center d + exRightPreimage y center d) := by ring
      _ = y (center + ((d + 1 : ℕ) : ℤ)) := by rw [hchar, add_zero]

private lemma exDist_recurrent : IsSpatiallyRecurrent exDist := by
  intro D
  rcases D.eq_empty_or_nonempty with rfl | hD
  · exact ⟨1, one_ne_zero, by simp⟩
  · have hexN : ∃ n : ℕ,
        ∀ x ∈ D, exBlockStart (-(exHalfSpan n : ℤ)) ≤ x ∧
          x < exBlockStart ((exHalfSpan n : ℤ) + 1) := by
      let B := max (D.min' hD).natAbs (D.max' hD).natAbs + 1
      refine ⟨B, fun x hx ↦ ?_⟩
      have hmin : D.min' hD ≤ x := Finset.min'_le D x hx
      have hmax : x ≤ D.max' hD := Finset.le_max' D x hx
      have hspan : (B : ℤ) ≤ (exHalfSpan B : ℤ) := Int.ofNat_le.2 (exHalfSpan_le B)
      have h1 := exBlockStart_neg_le (exHalfSpan B)
      have h2 := exBlockStart_nat_ge (exHalfSpan B + 1)
      have h3 : ((exHalfSpan B + 1 : ℕ) : ℤ) = (exHalfSpan B : ℤ) + 1 := by omega
      rw [h3] at h2
      omega
    obtain ⟨n, hn⟩ := hexN
    let L : ℤ := (exHalfSpan n : ℤ)
    let shiftIdx : ℤ := 2 * L + 2
    let shiftCell : ℤ := exBlockStart (L + 2) - exBlockStart (-L)
    have hshiftCell_pos : 0 < shiftCell := by
      have := exBlockStart_strictMono (show -L < L + 2 by omega)
      omega
    have hshift_eq : ∀ j : ℤ, -L ≤ j → j ≤ L + 1 →
        exBlockStart (j + shiftIdx) = exBlockStart j + shiftCell := by
      intro j hj1 hj2
      have hd : ∃ d : ℕ, j = -L + (d : ℤ) := ⟨(j + L).toNat, by omega⟩
      obtain ⟨d, rfl⟩ := hd
      induction d with
      | zero =>
        simp only [Nat.cast_zero, add_zero]
        have h1 : -L + shiftIdx = L + 2 := by omega
        rw [h1]
        omega
      | succ d ih =>
        have hstep1 : -L + ((d + 1 : ℕ) : ℤ) = (-L + (d : ℤ)) + 1 := by omega
        have hstep2 : -L + ((d + 1 : ℕ) : ℤ) + shiftIdx =
            (-L + (d : ℤ) + shiftIdx) + 1 := by omega
        rw [hstep2, hstep1, exBlockStart_succ, exBlockStart_succ]
        have hord : exBlockOrder (-L + (d : ℤ) + shiftIdx) = exBlockOrder (-L + (d : ℤ)) :=
          exBlockOrder_shift_right n (-L + (d : ℤ)) (abs_le.2 ⟨by omega, by omega⟩)
        have hlen : exBlockLen (-L + (d : ℤ) + shiftIdx) = exBlockLen (-L + (d : ℤ)) := by
          simp [exBlockLen, hord]
        rw [hlen, ih (by omega) (by omega)]
        omega
    refine ⟨shiftCell, ne_of_gt hshiftCell_pos, fun x hx ↦ ?_⟩
    obtain ⟨hxa, hxb⟩ := hn x hx
    obtain ⟨k, hka, hkb⟩ := exists_exBlock x
    have hk_low : -L ≤ k := by
      by_contra hlt
      have : exBlockStart (k + 1) ≤ exBlockStart (-L) :=
        exBlockStart_strictMono.monotone (by omega)
      dsimp only [L] at this
      omega
    have hk_high : k ≤ L := by
      by_contra hgt
      have : exBlockStart (L + 1) ≤ exBlockStart k :=
        exBlockStart_strictMono.monotone (by omega)
      dsimp only [L] at this
      omega
    have hord : exBlockOrder (k + shiftIdx) = exBlockOrder k :=
      exBlockOrder_shift_right n k (abs_le.2 ⟨hk_low, hk_high⟩)
    have hstart1 : exBlockStart (k + shiftIdx) = exBlockStart k + shiftCell :=
      hshift_eq k hk_low (by omega)
    have hstart2 : exBlockStart (k + shiftIdx + 1) = exBlockStart (k + 1) + shiftCell := by
      have heq : k + shiftIdx + 1 = (k + 1) + shiftIdx := by omega
      rw [heq]
      exact hshift_eq (k + 1) (by omega) (by omega)
    let c := exBlockStart k + (exBlockOrder k : ℤ)
    let c' := exBlockStart (k + shiftIdx) + (exBlockOrder (k + shiftIdx) : ℤ)
    have hc' : c' = c + shiftCell := by
      simp only [c, c', hstart1, hord]
      omega
    rcases lt_trichotomy x c with hlt | rfl | hgt
    · rw [exDist_of_lt hka hlt,
        exDist_of_lt (by omega : exBlockStart (k + shiftIdx) ≤ x + shiftCell) (by omega)]
    · rw [exDist_center k, ← hc', exDist_center (k + shiftIdx)]
    · rw [exDist_of_gt hgt hkb,
        exDist_of_gt (by omega : c' < x + shiftCell)
          (by omega : x + shiftCell < exBlockStart (k + shiftIdx + 1))]

private lemma exDist_not_reversible : ¬ IsReversible exDist := by
  rintro ⟨ℛ₂, φ, hφ, hleft, _⟩
  let r : ℕ := maxRadius ℛ₂
  let k : ℤ := (exHalfSpan (2 * r) : ℤ) + 1
  have hk_ord : exBlockOrder k = 2 * r + 2 := exBlockOrder_peak (2 * r)
  let x₀ : ℤ := exBlockStart k + (r : ℤ)
  have hrun : ∀ z ∈ Finset.Icc (x₀ - (r : ℤ)) (x₀ + (r : ℤ)), exDist z = exRuleR := by
    intro z hz
    rw [Finset.mem_Icc] at hz
    refine @exDist_of_lt k z ?_ ?_
    · dsimp only [x₀] at hz
      omega
    · dsimp only [x₀] at hz
      omega
  let c₀ : ℤ → ZMod 2 := fun _ ↦ 0
  let c₁ : ℤ → ZMod 2 := fun _ ↦ 1
  have hagree : ∀ z ∈ cellNeighborhood φ x₀,
      globalTransition exDist c₀ z = globalTransition exDist c₁ z := by
    intro z hz
    rw [mem_cellNeighborhood_iff] at hz
    have hr : (φ x₀).radius ≤ r := radius_le_maxRadius (hφ x₀)
    have hzIcc : z ∈ Finset.Icc (x₀ - (r : ℤ)) (x₀ + (r : ℤ)) := by
      rw [Finset.mem_Icc]
      omega
    rw [globalTransition_apply, globalTransition_apply, hrun z hzIcc]
    simp only [exRuleR, Dynamics.twoSidedWindow_apply, c₀, c₁]
    decide
  have hφeq : globalTransition φ (globalTransition exDist c₀) x₀ =
      globalTransition φ (globalTransition exDist c₁) x₀ :=
    globalTransition_apply_congr φ hagree
  have h0 : (0 : ZMod 2) = 1 := by
    calc (0 : ZMod 2) = c₀ x₀ := rfl
      _ = globalTransition φ (globalTransition exDist c₀) x₀ := (congrFun (hleft c₀) x₀).symm
      _ = globalTransition φ (globalTransition exDist c₁) x₀ := hφeq
      _ = c₁ x₀ := congrFun (hleft c₁) x₀
      _ = 1 := rfl
  exact zero_ne_one h0

/-- There exists a finite rule set `ℛ` over `ZMod 2` and a spatially recurrent rule distribution
`θ : ℤ → GradedLocalRule (ZMod 2)` with values in `ℛ` whose global transition function is
bijective, yet `H_θ` is not reversible. -/
theorem example_recurrent_bijective_not_reversible :
    ∃ (ℛ : RuleSet (ZMod 2)) (θ : ℤ → GradedLocalRule (ZMod 2)),
      (∀ x : ℤ, θ x ∈ ℛ) ∧
      IsSpatiallyRecurrent θ ∧
      Function.Bijective (globalTransition θ) ∧
      ¬ IsReversible θ :=
  ⟨exRuleSet, exDist, exDist_mem, exDist_recurrent,
    ⟨exDist_injective, exDist_surjective⟩, exDist_not_reversible⟩

/-! ### Disproof for the literal Example 1 rule distribution -/

private lemma exRuleL_ne_exRuleR : exRuleL ≠ exRuleR := by
  intro h
  have h0 := congrArg
    (fun r ↦ globalTransition (fun _ ↦ r) (fun z ↦ if z = -1 then 1 else 0) 0) h
  simp only [globalTransition_apply, exRuleL, exRuleR, Dynamics.twoSidedWindow_apply] at h0
  revert h0
  decide

private lemma exRuleL_ne_exRuleG : exRuleL ≠ exRuleG := by
  intro h
  have h0 := congrArg
    (fun r ↦ globalTransition (fun _ ↦ r) (fun z ↦ if z = -1 then 1 else 0) 0) h
  simp only [globalTransition_apply, exRuleL, exRuleG, Dynamics.twoSidedWindow_apply] at h0
  revert h0
  decide

private lemma exRuleR_ne_exRuleG : exRuleR ≠ exRuleG := by
  intro h
  have h0 := congrArg
    (fun r ↦ globalTransition (fun _ ↦ r) (fun z ↦ if z = 1 then 1 else 0) 0) h
  simp only [globalTransition_apply, exRuleR, exRuleG, Dynamics.twoSidedWindow_apply] at h0
  revert h0
  decide

/-- Block `u_n = (f_R)^n g (f_L)^n` (`n : ℕ`) from Example 1 (`samplepaper.tex:160`). -/
def ex1WordU (n : ℕ) : List (GradedLocalRule (ZMod 2)) :=
  List.replicate n exRuleR ++ [exRuleG] ++ List.replicate n exRuleL

/-- Prefix concatenation `w_n = u_1 ... u_n` (`n : ℕ`) from Example 1 (`samplepaper.tex:160`). -/
def ex1WordW (n : ℕ) : List (GradedLocalRule (ZMod 2)) :=
  (List.range n).flatMap fun i ↦ ex1WordU (i + 1)

private lemma ex1WordU_length (n : ℕ) : (ex1WordU n).length = 2 * n + 1 := by
  simp only [ex1WordU, List.length_append, List.length_replicate, List.length_singleton]
  omega

private lemma ex1WordW_succ (n : ℕ) :
    ex1WordW (n + 1) = ex1WordW n ++ ex1WordU (n + 1) := by
  simp only [ex1WordW, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]

private lemma ex1WordW_one : ex1WordW 1 = [exRuleR, exRuleG, exRuleL] := by
  simp [ex1WordW, ex1WordU]

private lemma ex1WordW_two :
    ex1WordW 2 = [exRuleR, exRuleG, exRuleL, exRuleR, exRuleR, exRuleG, exRuleL, exRuleL] := by
  rw [ex1WordW_succ 1, ex1WordW_one]
  simp only [ex1WordU, List.replicate_succ, List.replicate_zero, List.cons_append,
    List.nil_append]

private lemma ex1WordW_three_le {n : ℕ} (hn : 1 ≤ n) : 3 ≤ (ex1WordW n).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [ex1WordW_one]
      decide
    · rw [ex1WordW_succ, List.length_append]
      have := ih (by omega)
      omega

private lemma ex1WordU_mem {n : ℕ} {r : GradedLocalRule (ZMod 2)} (hr : r ∈ ex1WordU n) :
    r ∈ exRuleSet := by
  simp only [ex1WordU, List.mem_append, List.mem_replicate, List.mem_singleton] at hr
  rcases hr with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> simp [exRuleSet]

private lemma ex1WordW_mem {n : ℕ} {r : GradedLocalRule (ZMod 2)} (hr : r ∈ ex1WordW n) :
    r ∈ exRuleSet := by
  simp only [ex1WordW, List.mem_flatMap, List.mem_range] at hr
  obtain ⟨_, _, hi⟩ := hr
  exact ex1WordU_mem hi

private lemma ex1WordU_center {n j : ℕ} (hg : (ex1WordU n)[j]? = some exRuleG) : j = n := by
  have hj_lt : j < (ex1WordU n).length := List.getElem?_eq_some_iff.mp hg |>.1
  rw [ex1WordU_length] at hj_lt
  rcases lt_trichotomy j n with hlt | rfl | hgt
  · have hmem : (ex1WordU n)[j]? = some exRuleR := by
      have h1 : j < (List.replicate n exRuleR ++ [exRuleG]).length := by
        simp only [List.length_append, List.length_replicate, List.length_singleton]
        omega
      dsimp only [ex1WordU]
      rw [List.getElem?_append_left h1, List.getElem?_append_left (by simp [hlt]),
        List.getElem?_replicate, ite_eq_left_iff.mpr (fun hc ↦ absurd hlt hc)]
    rw [hmem] at hg
    exact absurd (Option.some.inj hg) exRuleR_ne_exRuleG
  · rfl
  · have h1 : (List.replicate n exRuleR ++ [exRuleG]).length ≤ j := by
      simp only [List.length_append, List.length_replicate, List.length_singleton]
      omega
    have hlt' : j - (List.replicate n exRuleR ++ [exRuleG]).length < n := by
      simp only [List.length_append, List.length_replicate, List.length_singleton]
      omega
    have hmem : (ex1WordU n)[j]? = some exRuleL := by
      dsimp only [ex1WordU]
      rw [List.getElem?_append_right h1, List.getElem?_replicate,
        ite_eq_left_iff.mpr (fun hc ↦ absurd hlt' hc)]
    rw [hmem] at hg
    exact absurd (Option.some.inj hg) exRuleL_ne_exRuleG

private lemma ex1WordU_at_add_two {n : ℕ} (hn : 2 ≤ n) :
    (ex1WordU n)[n + 2]? = some exRuleL := by
  have h1 : (List.replicate n exRuleR ++ [exRuleG]).length ≤ n + 2 := by
    simp only [List.length_append, List.length_replicate, List.length_singleton]
    omega
  have hlt : n + 2 - (List.replicate n exRuleR ++ [exRuleG]).length < n := by
    simp only [List.length_append, List.length_replicate, List.length_singleton]
    omega
  dsimp only [ex1WordU]
  rw [List.getElem?_append_right h1, List.getElem?_replicate,
    ite_eq_left_iff.mpr (fun hc ↦ absurd hlt hc)]

private lemma ex1WordW_center_unique : ∀ {n i : ℕ}, 1 ≤ n →
    (ex1WordW n)[i]? = some exRuleG →
    if i = 1 then
      n = 1 ∨ (2 ≤ n ∧ (ex1WordW n)[4]? = some exRuleR)
    else
      (ex1WordW n)[i + 2]? = some exRuleL := by
  intro n
  induction n with
  | zero => intro _ hn _; omega
  | succ n ih =>
    intro i hn hg
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [ex1WordW_one] at hg ⊢
      have hi3 : i < 3 := List.getElem?_eq_some_iff.mp hg |>.1
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
        exact absurd hg exRuleR_ne_exRuleG
      · simp only [↓reduceIte]
        exact Or.inl trivial
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hg
        exact absurd hg exRuleL_ne_exRuleG
    · rcases eq_or_ne n 1 with rfl | hn1
      · rw [ex1WordW_two] at hg ⊢
        have hi8 : i < 8 := List.getElem?_eq_some_iff.mp hg |>.1
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
          exact absurd hg exRuleR_ne_exRuleG
        · simp only [↓reduceIte]
          exact Or.inr ⟨by omega, rfl⟩
        · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hg
          exact absurd hg exRuleL_ne_exRuleG
        · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hg
          exact absurd hg exRuleR_ne_exRuleG
        · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hg
          exact absurd hg exRuleR_ne_exRuleG
        · simp only [show (5 : ℕ) ≠ 1 by omega, ↓reduceIte]
          rfl
        · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hg
          exact absurd hg exRuleL_ne_exRuleG
        · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hg
          exact absurd hg exRuleL_ne_exRuleG
      · have hlen_succ : ex1WordW (n + 1) = ex1WordW n ++ ex1WordU (n + 1) := ex1WordW_succ n
        by_cases hi_left : i < (ex1WordW n).length
        · have hg' : (ex1WordW n)[i]? = some exRuleG := by
            rwa [hlen_succ, List.getElem?_append_left hi_left] at hg
          have hrec := ih (by omega) hg'
          by_cases hi1 : i = 1
          · subst hi1
            simp only [↓reduceIte] at hrec ⊢
            rcases hrec with h1 | ⟨_, h4val⟩
            · omega
            · right
              refine ⟨by omega, ?_⟩
              have h4lt : 4 < (ex1WordW n).length := List.getElem?_eq_some_iff.mp h4val |>.1
              rw [hlen_succ, List.getElem?_append_left h4lt, h4val]
          · simp only [hi1, ↓reduceIte] at hrec ⊢
            have hi2lt : i + 2 < (ex1WordW n).length := List.getElem?_eq_some_iff.mp hrec |>.1
            rw [hlen_succ, List.getElem?_append_left hi2lt, hrec]
        · have h3le : 3 ≤ (ex1WordW n).length := ex1WordW_three_le (by omega)
          have hine1 : i ≠ 1 := by omega
          simp only [hine1, ↓reduceIte]
          have hi_le : (ex1WordW n).length ≤ i := Nat.le_of_not_lt hi_left
          have hgU : (ex1WordU (n + 1))[i - (ex1WordW n).length]? = some exRuleG := by
            rwa [hlen_succ, List.getElem?_append_right hi_le] at hg
          have hj_eq : i - (ex1WordW n).length = n + 1 := ex1WordU_center hgU
          have hU2 := ex1WordU_at_add_two (n := n + 1) (by omega)
          have hi2_eq : i + 2 - (ex1WordW n).length = (n + 1) + 2 := by omega
          rw [hlen_succ, List.getElem?_append_right (by omega : (ex1WordW n).length ≤ i + 2),
            hi2_eq, hU2]

private def litSegPos : ℕ → ℤ
  | 0 => 0
  | k + 1 => litSegPos k + ((ex1WordW (k + 1)).length : ℤ)

private def litSegNeg : ℕ → ℤ
  | 0 => -((ex1WordW 2).length : ℤ)
  | k + 1 => litSegNeg k - ((ex1WordW (k + 3)).length : ℤ)

private def litSegStart : ℤ → ℤ
  | Int.ofNat k => litSegPos k
  | Int.negSucc k => litSegNeg k

private lemma litSegStart_succ (k : ℤ) :
    litSegStart (k + 1) = litSegStart k + ((ex1WordW (k.natAbs + 1)).length : ℤ) := by
  cases k with
  | ofNat n =>
    have h1 : (Int.ofNat n : ℤ) + 1 = Int.ofNat (n + 1) := rfl
    rw [h1]
    simp [litSegStart, litSegPos]
  | negSucc n =>
    cases n with
    | zero =>
      have h1 : (Int.negSucc 0 : ℤ) + 1 = Int.ofNat 0 := rfl
      rw [h1]
      simp [litSegStart, litSegPos, litSegNeg]
    | succ n =>
      have hsucc : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      have hnat : (Int.negSucc (n + 1)).natAbs + 1 = n + 3 := rfl
      rw [hsucc, hnat]
      simp only [litSegStart, litSegNeg]
      omega

private lemma litSegStart_strictMono : StrictMono litSegStart := by
  refine strictMono_int_of_lt_succ fun k ↦ ?_
  rw [litSegStart_succ]
  have := ex1WordW_three_le (n := k.natAbs + 1) (by omega)
  omega

private lemma litSegStart_nat_ge (n : ℕ) : (3 * n : ℤ) ≤ litSegStart n := by
  induction n with
  | zero => simp [litSegStart, litSegPos]
  | succ n ih =>
    have h1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
    rw [h1, litSegStart_succ]
    have := ex1WordW_three_le (n := (n : ℤ).natAbs + 1) (by omega)
    omega

private lemma litSegStart_neg_le (n : ℕ) : litSegStart (-(n : ℤ)) ≤ -(3 * (n : ℤ)) := by
  induction n with
  | zero => simp [litSegStart, litSegPos]
  | succ n ih =>
    have h1 : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by omega
    have h2 := litSegStart_succ (-((n + 1 : ℕ) : ℤ))
    rw [h1] at h2
    have := ex1WordW_three_le (n := (-((n + 1 : ℕ) : ℤ)).natAbs + 1) (by omega)
    omega

private lemma exists_litSeg (x : ℤ) :
    ∃ k : ℤ, litSegStart k ≤ x ∧ x < litSegStart (k + 1) := by
  have h1 : litSegStart (-(x.natAbs + 1 : ℕ)) ≤ x := by
    have := litSegStart_neg_le (x.natAbs + 1)
    omega
  have h2 : x < litSegStart (x.natAbs + 1 : ℕ) := by
    have := litSegStart_nat_ge (x.natAbs + 1)
    omega
  have hrange : ∀ d : ℕ, litSegStart (-(x.natAbs + 1 : ℕ)) ≤ x →
      x < litSegStart (-(x.natAbs + 1 : ℕ) + (d : ℤ)) →
      ∃ k : ℤ, litSegStart k ≤ x ∧ x < litSegStart (k + 1) := by
    intro d
    induction d with
    | zero =>
      intro ha hb
      simp only [Nat.cast_zero, add_zero] at hb
      omega
    | succ d ih =>
      intro ha hb
      by_cases hmid : x < litSegStart (-(x.natAbs + 1 : ℕ) + (d : ℤ))
      · exact ih ha hmid
      · refine ⟨-(x.natAbs + 1 : ℕ) + (d : ℤ), by omega, ?_⟩
        have heq : -(x.natAbs + 1 : ℕ) + (d : ℤ) + 1 =
            -(x.natAbs + 1 : ℕ) + ((d + 1 : ℕ) : ℤ) := by omega
        rw [heq]
        exact hb
  refine hrange (2 * (x.natAbs + 1)) h1 ?_
  have heq : -(x.natAbs + 1 : ℕ) + ((2 * (x.natAbs + 1) : ℕ) : ℤ) = (x.natAbs + 1 : ℕ) := by
    omega
  rw [heq]
  exact h2

private lemma litSeg_unique {k₁ k₂ x : ℤ}
    (h1a : litSegStart k₁ ≤ x) (h1b : x < litSegStart (k₁ + 1))
    (h2a : litSegStart k₂ ≤ x) (h2b : x < litSegStart (k₂ + 1)) : k₁ = k₂ := by
  by_contra hne
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have : litSegStart (k₁ + 1) ≤ litSegStart k₂ := litSegStart_strictMono.monotone (by omega)
    omega
  · exact hne rfl
  · have : litSegStart (k₂ + 1) ≤ litSegStart k₁ := litSegStart_strictMono.monotone (by omega)
    omega

private noncomputable def litSegIndex (x : ℤ) : ℤ :=
  Classical.choose (exists_litSeg x)

private lemma litSegIndex_spec (x : ℤ) :
    litSegStart (litSegIndex x) ≤ x ∧ x < litSegStart (litSegIndex x + 1) :=
  Classical.choose_spec (exists_litSeg x)

private lemma litSegIndex_eq_of_mem {k x : ℤ}
    (ha : litSegStart k ≤ x) (hb : x < litSegStart (k + 1)) :
    litSegIndex x = k :=
  litSeg_unique (litSegIndex_spec x).1 (litSegIndex_spec x).2 ha hb

/-- The literal rule distribution `θ = ... w₃ w₂ w₁ w₂ w₃ ...` from Example 1
(`samplepaper.tex:160`), with `w₁ = u₁` placed at `[0, 3)`,
`w₂, w₃, ...` concatenated rightward, and `... w₃, w₂` concatenated leftward ending at `-1`. -/
noncomputable def literalEx1Dist (x : ℤ) : GradedLocalRule (ZMod 2) :=
  let k := litSegIndex x
  ((ex1WordW (k.natAbs + 1))[(x - litSegStart k).toNat]?.getD exRuleG)

private lemma literalEx1Dist_on_seg (k : ℤ) (i : ℕ)
    (hi : i < (ex1WordW (k.natAbs + 1)).length) :
    literalEx1Dist (litSegStart k + (i : ℤ)) =
      (ex1WordW (k.natAbs + 1))[i]?.getD exRuleG := by
  have hk : litSegIndex (litSegStart k + (i : ℤ)) = k := by
    refine litSegIndex_eq_of_mem (by omega) ?_
    rw [litSegStart_succ]
    omega
  have htoNat : (litSegStart k + (i : ℤ) - litSegStart k).toNat = i := by omega
  dsimp only [literalEx1Dist]
  rw [hk, htoNat]

private lemma literalEx1Dist_on_seg_eq {k : ℤ} {i : ℕ} {r : GradedLocalRule (ZMod 2)}
    (hr : (ex1WordW (k.natAbs + 1))[i]? = some r) :
    literalEx1Dist (litSegStart k + (i : ℤ)) = r := by
  have hi : i < (ex1WordW (k.natAbs + 1)).length := List.getElem?_eq_some_iff.mp hr |>.1
  rw [literalEx1Dist_on_seg k i hi, hr, Option.getD_some]

private lemma literalEx1Dist_mem (x : ℤ) : literalEx1Dist x ∈ exRuleSet := by
  obtain ⟨h1, h2⟩ := litSegIndex_spec x
  set k := litSegIndex x
  have hsucc := litSegStart_succ k
  have hlt : (x - litSegStart k).toNat < (ex1WordW (k.natAbs + 1)).length := by omega
  have hx : x = litSegStart k + ((x - litSegStart k).toNat : ℤ) := by omega
  rw [hx, literalEx1Dist_on_seg k _ hlt, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact ex1WordW_mem (List.getElem_mem hlt)

private lemma literalEx1Dist_one : literalEx1Dist 1 = exRuleG := by
  have h1 : (1 : ℤ) = litSegStart 0 + (1 : ℕ) := by simp [litSegStart, litSegPos]
  rw [h1]
  refine literalEx1Dist_on_seg_eq ?_
  rw [show ((0 : ℤ).natAbs + 1 : ℕ) = 1 from rfl, ex1WordW_one]
  rfl

private lemma literalEx1Dist_three : literalEx1Dist 3 = exRuleR := by
  have h3 : (3 : ℤ) = litSegStart 1 + (0 : ℕ) := by
    simp [litSegStart, litSegPos, ex1WordW_one]
  rw [h3]
  refine literalEx1Dist_on_seg_eq ?_
  rw [show ((1 : ℤ).natAbs + 1 : ℕ) = 2 from rfl, ex1WordW_two]
  rfl

private lemma literalEx1Dist_four : literalEx1Dist 4 = exRuleG := by
  have h4 : (4 : ℤ) = litSegStart 1 + (1 : ℕ) := by
    simp [litSegStart, litSegPos, ex1WordW_one]
  rw [h4]
  refine literalEx1Dist_on_seg_eq ?_
  rw [show ((1 : ℤ).natAbs + 1 : ℕ) = 2 from rfl, ex1WordW_two]
  rfl

private lemma literalEx1Dist_pattern_unique {y : ℤ}
    (hy0 : literalEx1Dist y = exRuleG)
    (hy2 : literalEx1Dist (y + 2) = exRuleR)
    (hy3 : literalEx1Dist (y + 3) = exRuleG) : y = 1 := by
  obtain ⟨h1, h2⟩ := litSegIndex_spec y
  set k := litSegIndex y
  have hsucc := litSegStart_succ k
  set i := (y - litSegStart k).toNat
  have hi_lt : i < (ex1WordW (k.natAbs + 1)).length := by omega
  have hy_eq : y = litSegStart k + (i : ℤ) := by omega
  have hgi : (ex1WordW (k.natAbs + 1))[i]? = some exRuleG := by
    rw [hy_eq, literalEx1Dist_on_seg k i hi_lt, List.getElem?_eq_getElem hi_lt,
      Option.getD_some] at hy0
    rw [List.getElem?_eq_getElem hi_lt, hy0]
  have hu := ex1WordW_center_unique (n := k.natAbs + 1) (i := i) (by omega) hgi
  by_cases hi1 : i = 1
  · simp only [hi1, ↓reduceIte] at hu
    rcases hu with hkn | ⟨_, h4val⟩
    · have hk0 : k = 0 := by omega
      have hs0 : litSegStart 0 = 0 := rfl
      rw [hy_eq, hk0, hi1, hs0]
      omega
    · have hy3_eq : y + 3 = litSegStart k + (4 : ℕ) := by omega
      rw [hy3_eq, literalEx1Dist_on_seg_eq h4val] at hy3
      exact absurd hy3 exRuleR_ne_exRuleG
  · simp only [hi1, ↓reduceIte] at hu
    have hy2_eq : y + 2 = litSegStart k + ((i + 2 : ℕ) : ℤ) := by omega
    rw [hy2_eq, literalEx1Dist_on_seg_eq hu] at hy2
    exact absurd hy2 exRuleL_ne_exRuleR

/-- Counterexample to the spatial recurrence claim in Example 1
(`samplepaper.tex:160-162, 172, 185`): the literal distribution
`literalEx1Dist = ... w₃ w₂ w₁ w₂ w₃ ...` takes values in `exRuleSet`, yet is not spatially
recurrent under any origin alignment `intShift m`, because the finite pattern `(g, *, f_R, g)` on
`{1, 3, 4}` occurs only at `w₁ w₂`. -/
theorem literal_example1_not_recurrent :
    (∀ x : ℤ, literalEx1Dist x ∈ exRuleSet) ∧
      ∀ m : ℤ, ¬ IsSpatiallyRecurrent (intShift m literalEx1Dist) := by
  refine ⟨literalEx1Dist_mem, fun m hrec ↦ ?_⟩
  obtain ⟨k, hk, hcopy⟩ := hrec {1 - m, 3 - m, 4 - m}
  have h1 : literalEx1Dist 1 = literalEx1Dist (1 + k) := by
    have h := hcopy (1 - m) (by simp)
    simp only [intShift_apply] at h
    have ha : 1 - m + m = 1 := by omega
    have hb : 1 - m + k + m = 1 + k := by omega
    rwa [ha, hb] at h
  have h3 : literalEx1Dist 3 = literalEx1Dist (3 + k) := by
    have h := hcopy (3 - m) (by simp)
    simp only [intShift_apply] at h
    have ha : 3 - m + m = 3 := by omega
    have hb : 3 - m + k + m = 3 + k := by omega
    rwa [ha, hb] at h
  have h4 : literalEx1Dist 4 = literalEx1Dist (4 + k) := by
    have h := hcopy (4 - m) (by simp)
    simp only [intShift_apply] at h
    have ha : 4 - m + m = 4 := by omega
    have hb : 4 - m + k + m = 4 + k := by omega
    rwa [ha, hb] at h
  have hy0 : literalEx1Dist (1 + k) = exRuleG := h1.symm.trans literalEx1Dist_one
  have hy2 : literalEx1Dist (1 + k + 2) = exRuleR := by
    rw [show 1 + k + 2 = 3 + k by omega]
    exact h3.symm.trans literalEx1Dist_three
  have hy3 : literalEx1Dist (1 + k + 3) = exRuleG := by
    rw [show 1 + k + 3 = 4 + k by omega]
    exact h4.symm.trans literalEx1Dist_four
  have hy := literalEx1Dist_pattern_unique hy0 hy2 hy3
  omega

end Papers.arxiv_2507_06896
