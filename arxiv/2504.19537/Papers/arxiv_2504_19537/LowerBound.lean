module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Becker, Giuseppa Castiglione,
   Giovanna D'Agostino, Alberto Policriti, Nicola Prezza, Antonio Restivo, Brian Riccardi,
   "Universally Wheeler Languages", arXiv:2504.19537, https://arxiv.org/abs/2504.19537. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19537.OVEncodingCorrect
public import Papers.arxiv_2504_19537.OVEncodingTime
public import CslibFrontier.Computability.Complexity.FineGrained.OrthogonalVectors
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import CslibFrontier.Foundations.Data.Nat.LogRpow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional Quadratic Lower Bound for Testing Universally Wheeler Languages (Theorem 2)

This module proves **Theorem 2 (`thm:lower bound`, `main.tex:572-575`)**: testing whether a
minimum trimmed partial DFA over a 3-letter alphabet recognizes a universally Wheeler language
cannot be solved in strongly subquadratic time `O(m^{2 - ε})` (nor `O(L^{2 - ε})` in encoding
length `L`, nor `O((n + m)^{2 - ε} + L)`) under the Orthogonal Vectors Hypothesis (`OVH`), and
hence under `SETH` via `Cslib.Complexity.OVH_of_SETH`.

Following `CslibFrontier.Computability.Complexity.FineGrained.Diameter`, we separate:
* the **unconditional** fine-grained transfer `decidableInTimeO_OV_of_uwMinDFA` (a subquadratic
  decider for `UWMinDFA` yields a subquadratic decider for `OV`),
* the conditional lower bounds under `Cslib.Complexity.OVH` (which is unresolved in
  `CslibFrontier`), and
* the `SETH` corollaries deduced via `Cslib.Complexity.OVH_of_SETH`.

## Main results

* `Papers.arxiv_2504_19537.decidableInTimeO_OV_of_uwMinDFA`
* `Papers.arxiv_2504_19537.not_decidableInTimeO_uwMinDFA_of_OVH`
* `Papers.arxiv_2504_19537.not_decidableInTimeO_uwMinDFA_size_of_OVH`
* `Papers.arxiv_2504_19537.not_decidableInTimeO_uwMinDFA_edges_of_OVH`
* `Papers.arxiv_2504_19537.not_decidableInTimeO_UWMinDFA_of_OVH`
* `Papers.arxiv_2504_19537.not_decidableInTimeO_UWMinDFA_size_of_OVH`
* `Papers.arxiv_2504_19537.not_decidableInTimeO_UWMinDFA_edges_of_OVH`
* `Papers.arxiv_2504_19537.not_decidableInTimeO_uwMinDFA_of_SETH`
* `Papers.arxiv_2504_19537.not_decidableInTimeO_uwMinDFA_size_of_SETH`
* `Papers.arxiv_2504_19537.not_decidableInTimeO_uwMinDFA_edges_of_SETH`
* `Papers.arxiv_2504_19537.not_decidableInTimeO_UWMinDFA_of_SETH`
* `Papers.arxiv_2504_19537.not_decidableInTimeO_UWMinDFA_size_of_SETH`
* `Papers.arxiv_2504_19537.not_decidableInTimeO_UWMinDFA_edges_of_SETH`
-/

public section

namespace Papers.arxiv_2504_19537

open Cslib.Complexity Turing.MultiTapeTM

private theorem computableInO_bool_not :
    ComputableInO not encBool encBool (fun _ => 1) (fun _ => 1) := by
  obtain ⟨d, _, hdeg⟩ := ComputableInPolyTime.bool_not.exists_degree
  obtain ⟨t, s, ⟨c, ht⟩, ⟨c', hs⟩, htm⟩ := Internal.NormalForm.degree hdeg
  have hts := ComputableTidilyInTimeAndSpace.computableInTimeAndSpace htm
  refine ComputableInO.of_bounds hts ((c + c' + 1) * 2 ^ d) (fun b => ?_) (fun b => ?_)
    (fun b => ?_)
  · have h1 := ht b
    simp only [encBool_apply, List.length_singleton] at h1
    exact h1.trans ((Nat.mul_le_mul_right (2 ^ d) (by omega)).trans
      (Nat.le_mul_of_pos_right _ (by omega)))
  · have h1 := hs b
    simp only [encBool_apply, List.length_singleton] at h1
    exact h1.trans ((Nat.mul_le_mul_right (2 ^ d) (by omega)).trans
      (Nat.le_mul_of_pos_right _ (by omega)))
  · simp only [encBool_apply, List.length_singleton]
    have h2 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
    nlinarith

private theorem ov_dim_eq_zero_of_lengths_zero {p : List (List Bool) × List (List Bool)}
    (h : p.1.length + p.2.length = 0) : OV.dim p = 0 := by
  have h1 : p.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
  have h2 : p.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp [OV.dim, h1, h2, listMax]

/-- **Unconditional fine-grained transfer (Theorem 2, `thm:lower bound`, `main.tex:572-575`)**:
any procedure accepting valid minimal trimmed DFAs of universally Wheeler languages and rejecting
valid minimal trimmed DFAs of non-universally-Wheeler languages in time `O(L^{2 - ε})` (in encoded
DFA bit-length `L`) decides `OV` in time `O(N^{2 - min ε 1 / 2} · (d + 1)^e)` for a fixed constant
exponent `e : ℕ`. -/
theorem decidableInTimeO_OV_of_uwMinDFA {ε : ℝ} (hε : 0 < ε) {S : Set EncDFA}
    (hS_yes : ∀ D : EncDFA, D ∈ UWMinDFA → D ∈ S)
    (hS_no : ∀ D : EncDFA, D.IsValid → D.toPDFA.IsMinimalTrimmed →
      ¬ IsUniversallyWheeler D.toPDFA.accepts → D ∉ S)
    (hS : DecidableInTimeO S encDFA fun D => ((encDFA D).length : ℝ) ^ (2 - ε)) :
    ∃ e : ℕ, DecidableInTimeO OV encOV fun p =>
      ((p.1.length + p.2.length : ℕ) : ℝ) ^ (2 - min ε 1 / 2) * (OV.dim p + 1) ^ e := by
  obtain ⟨g, t, c, hg, hgS, ht⟩ := hS.exists_computableInO
  obtain ⟨D, hred⟩ := exists_computableInO_ovToEncDFA
  obtain ⟨cR, hcR⟩ := hred.length_le
  set ε₀ := min ε 1 with hε₀_def
  have hε₀ : 0 < ε₀ := lt_min hε one_pos
  have hε₁ : ε₀ ≤ 1 := min_le_right ε 1
  have hεε : ε₀ ≤ ε := min_le_left ε 1
  obtain ⟨K, hK, hKb⟩ := Nat.exists_size_add_one_pow_le_mul_rpow D (ε := ε₀ / 4) (by positivity)
  have hdec := computableInO_bool_not.comp (hg.comp hred)
  set r : ℝ := 2 - ε₀ / 2 with hr
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  set C₁ : ℝ := cR * (K + 1) + 1 with hC₁
  have hC₁1 : 1 ≤ C₁ := by
    have : (0 : ℝ) ≤ cR * (K + 1) := by positivity
    linarith
  have hbound (p : List (List Bool) × List (List Bool)) :
      ((((encOV p).length + 1) * (OV.dim p + Nat.size (encOV p).length + 1) ^ D +
          t (ovToEncDFA p) : ℕ) : ℝ) ≤
        (K + c * C₁ ^ 2) * (((OV.dim p : ℝ) + 1) ^ (2 * D) *
          (((encOV p).length : ℝ) + 1) ^ r) + c := by
    set X : ℝ := ((encOV p).length : ℝ) + 1 with hX
    set dR : ℝ := (OV.dim p : ℝ) + 1 with hdR
    have hX1 : 1 ≤ X := by linarith [(Nat.cast_nonneg (encOV p).length : (0 : ℝ) ≤ _)]
    have hX0 : 0 < X := by linarith
    have hdR1 : 1 ≤ dR := by linarith [(Nat.cast_nonneg (OV.dim p) : (0 : ℝ) ≤ _)]
    have hdRD1 : 1 ≤ dR ^ D := one_le_pow₀ hdR1
    have hdR_pow : dR ^ D ≤ dR ^ (2 * D) := by
      have : D ≤ 2 * D := by omega
      exact pow_le_pow_right₀ hdR1 this
    have hT : ((((encOV p).length + 1) * (OV.dim p + Nat.size (encOV p).length + 1) ^ D : ℕ) : ℝ) ≤
        K * (dR ^ D * X ^ (1 + ε₀ / 4)) := by
      push_cast
      rw [Real.rpow_add hX0, Real.rpow_one]
      have hsum : (OV.dim p : ℝ) + (Nat.size (encOV p).length : ℝ) + 1 ≤
          dR * ((Nat.size (encOV p).length : ℝ) + 1) := by
        have h0 : (0 : ℝ) ≤ (OV.dim p : ℝ) * (Nat.size (encOV p).length : ℝ) := by positivity
        simp only [dR]; linarith
      have hpow_sum : ((OV.dim p : ℝ) + (Nat.size (encOV p).length : ℝ) + 1) ^ D ≤
          dR ^ D * ((Nat.size (encOV p).length : ℝ) + 1) ^ D := by
        calc _ ≤ (dR * ((Nat.size (encOV p).length : ℝ) + 1)) ^ D :=
              pow_le_pow_left₀ (by positivity) hsum D
          _ = dR ^ D * ((Nat.size (encOV p).length : ℝ) + 1) ^ D := mul_pow _ _ _
      have hs := hKb (encOV p).length
      push_cast at hs
      calc X * ((OV.dim p : ℝ) + (Nat.size (encOV p).length : ℝ) + 1) ^ D
          ≤ X * (dR ^ D * ((Nat.size (encOV p).length : ℝ) + 1) ^ D) := by gcongr
        _ ≤ X * (dR ^ D * (K * X ^ (ε₀ / 4))) := by gcongr
        _ = K * (dR ^ D * (X * X ^ (ε₀ / 4))) := by ring
    have hLG : ((encDFA (ovToEncDFA p)).length : ℝ) + 1 ≤ C₁ * (dR ^ D * X ^ (1 + ε₀ / 4)) := by
      have h' : ((encDFA (ovToEncDFA p)).length : ℝ) ≤
          cR * (((((encOV p).length + 1) *
            (OV.dim p + Nat.size (encOV p).length + 1) ^ D : ℕ) : ℝ) + 1) := by
        exact_mod_cast hcR p
      have hXp : 1 ≤ X ^ (1 + ε₀ / 4) := Real.one_le_rpow hX1 (by positivity)
      have hprod1 : 1 ≤ dR ^ D * X ^ (1 + ε₀ / 4) := by nlinarith
      have hcR0 : (0 : ℝ) ≤ cR := Nat.cast_nonneg cR
      have := mul_le_mul_of_nonneg_left hT hcR0
      nlinarith
    have hpowLG : ((encDFA (ovToEncDFA p)).length : ℝ) ^ (2 - ε) ≤
        (((encDFA (ovToEncDFA p)).length : ℝ) + 1) ^ (2 - ε₀) := by
      have hpos := EncDFA.length_encDFA_pos (ovToEncDFA p)
      have h1 : (1 : ℝ) ≤ (encDFA (ovToEncDFA p)).length := by exact_mod_cast hpos
      calc ((encDFA (ovToEncDFA p)).length : ℝ) ^ (2 - ε)
          ≤ ((encDFA (ovToEncDFA p)).length : ℝ) ^ (2 - ε₀) :=
            Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
        _ ≤ (((encDFA (ovToEncDFA p)).length : ℝ) + 1) ^ (2 - ε₀) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have hLGr : (((encDFA (ovToEncDFA p)).length : ℝ) + 1) ^ (2 - ε₀) ≤
        C₁ ^ 2 * (dR ^ (2 * D) * X ^ r) := by
      calc (((encDFA (ovToEncDFA p)).length : ℝ) + 1) ^ (2 - ε₀)
          ≤ (C₁ * (dR ^ D * X ^ (1 + ε₀ / 4))) ^ (2 - ε₀) :=
            Real.rpow_le_rpow (by positivity) hLG (by linarith)
        _ = C₁ ^ (2 - ε₀) * ((dR ^ D) ^ (2 - ε₀) * X ^ ((1 + ε₀ / 4) * (2 - ε₀))) := by
            rw [Real.mul_rpow (by linarith) (by positivity),
              Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hX0.le]
        _ ≤ C₁ ^ (2 : ℝ) * ((dR ^ D) ^ (2 : ℝ) * X ^ r) := by
            have hCpow : C₁ ^ (2 - ε₀) ≤ C₁ ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hC₁1 (by linarith)
            have hdPow : (dR ^ D) ^ (2 - ε₀) ≤ (dR ^ D) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hdRD1 (by linarith)
            have hXpow : X ^ ((1 + ε₀ / 4) * (2 - ε₀)) ≤ X ^ r :=
              Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith)
            gcongr
        _ = C₁ ^ 2 * (dR ^ (2 * D) * X ^ r) := by
            rw [Real.rpow_two, Real.rpow_two, ← pow_mul, mul_comm D 2]
    have htLG : (t (ovToEncDFA p) : ℝ) ≤ c * (C₁ ^ 2 * (dR ^ (2 * D) * X ^ r)) + c :=
      (ht _).trans (by nlinarith [hpowLG.trans hLGr])
    have hXr : X ^ (1 + ε₀ / 4) ≤ X ^ r := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hTXr : dR ^ D * X ^ (1 + ε₀ / 4) ≤ dR ^ (2 * D) * X ^ r := by gcongr
    push_cast
    push_cast at hT
    nlinarith
  set C₂ : ℝ := K + c * C₁ ^ 2 with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hfinal (p : List (List Bool) × List (List Bool)) :
      ((((encOV p).length + 1) * (OV.dim p + Nat.size (encOV p).length + 1) ^ D +
          t (ovToEncDFA p) + 1 : ℕ) : ℝ) ≤
        (40 * C₂ + c + 1) * (((p.1.length + p.2.length : ℕ) : ℝ) ^ (2 - ε₀ / 2) *
          ((OV.dim p : ℝ) + 1) ^ (2 * D + 2)) + (40 * C₂ + c + 1) := by
    set X : ℝ := ((encOV p).length : ℝ) + 1 with hX
    set dR : ℝ := (OV.dim p : ℝ) + 1 with hdR
    have hX1 : 1 ≤ X := by linarith [(Nat.cast_nonneg (encOV p).length : (0 : ℝ) ≤ _)]
    have hlen := OV.length_encOV_le p
    have hlen' : X ≤ 4 * ((p.1.length + p.2.length : ℕ) : ℝ) * dR + 2 := by
      have : (((encOV p).length + 1 : ℕ) : ℝ) ≤
          ((4 * (p.1.length + p.2.length) * (OV.dim p + 1) + 2 : ℕ) : ℝ) := by exact_mod_cast hlen
      push_cast at this
      simp only [X, dR, Nat.cast_add]
      linarith
    set Y : ℝ := ((p.1.length + p.2.length : ℕ) : ℝ) ^ (2 - ε₀ / 2) * dR ^ (2 * D + 2)
    have hY0 : 0 ≤ Y := by positivity
    have hdXr : dR ^ (2 * D) * X ^ r ≤ 36 * Y + 4 := by
      rcases Nat.eq_zero_or_pos (p.1.length + p.2.length) with hN | hN
      · have hd0 : OV.dim p = 0 := ov_dim_eq_zero_of_lengths_zero hN
        have hdR_eq : dR = 1 := by simp [dR, hd0]
        rw [hN, Nat.cast_zero, mul_zero, zero_mul, zero_add] at hlen'
        rw [hdR_eq, one_pow, one_mul]
        calc X ^ r ≤ (2 : ℝ) ^ (2 : ℝ) :=
              (Real.rpow_le_rpow (by linarith) hlen' (by linarith)).trans
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
          _ = 4 := by norm_num
          _ ≤ 36 * Y + 4 := by linarith
      · have hN1 : (1 : ℝ) ≤ ((p.1.length + p.2.length : ℕ) : ℝ) := by exact_mod_cast hN
        have hd1 : (1 : ℝ) ≤ dR := by
          linarith [(Nat.cast_nonneg (OV.dim p) : (0 : ℝ) ≤ _)]
        have hX6 : X ≤ 6 * (((p.1.length + p.2.length : ℕ) : ℝ) * dR) := by nlinarith
        have hXr : X ^ r ≤ 36 * (((p.1.length + p.2.length : ℕ) : ℝ) ^ r * dR ^ 2) := by
          calc X ^ r ≤ (6 * (((p.1.length + p.2.length : ℕ) : ℝ) * dR)) ^ r :=
                Real.rpow_le_rpow (by linarith) hX6 (by linarith)
            _ = 6 ^ r * (((p.1.length + p.2.length : ℕ) : ℝ) ^ r * dR ^ r) := by
                rw [Real.mul_rpow (by norm_num) (by positivity),
                  Real.mul_rpow (by positivity) (by positivity)]
            _ ≤ 36 * (((p.1.length + p.2.length : ℕ) : ℝ) ^ r * dR ^ 2) := by
                have h6 : (6 : ℝ) ^ r ≤ 36 :=
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans
                    (by norm_num : (6 : ℝ) ^ (2 : ℝ) ≤ 36)
                have hd : dR ^ r ≤ dR ^ 2 := by
                  rw [← Real.rpow_two]
                  exact Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
                gcongr
        have hmul := mul_le_mul_of_nonneg_left hXr (show (0 : ℝ) ≤ dR ^ (2 * D) by positivity)
        have heq : dR ^ (2 * D) * (36 * (((p.1.length + p.2.length : ℕ) : ℝ) ^ r * dR ^ 2)) =
            36 * Y := by
          simp only [Y, r, pow_add]; ring
        linarith
    have := hbound p
    push_cast at this ⊢
    nlinarith
  refine ⟨2 * D + 2,
    (DecidableInTimeO.of_computableInO hdec (fun p => ?_) (fun p => hfinal p)).mono
      (⌈40 * C₂ + c + 1⌉₊) (fun p => ?_) (fun p => by positivity)⟩
  · simp only [Function.comp_apply, Bool.not_eq_true']
    by_cases hp : p ∈ OV
    · have hnotUW : ¬ IsUniversallyWheeler (ovToEncDFA p).toPDFA.accepts := by
        have hnot := (ovToEncDFA_mem_uwMinDFA_iff p).mp hp
        intro hUW
        exact hnot (mem_uwMinDFA_iff.mpr ⟨ovToEncDFA_isValid p, ovToEncDFA_isMinimalTrimmed p,
          hUW⟩)
      have hnotS := hS_no (ovToEncDFA p) (ovToEncDFA_isValid p)
        (ovToEncDFA_isMinimalTrimmed p) hnotUW
      have hgfalse : g (ovToEncDFA p) = false := by
        cases hgv : g (ovToEncDFA p)
        · rfl
        · exact absurd ((hgS (ovToEncDFA p)).mpr hgv) hnotS
      simp [hp, hgfalse]
    · have hmem : ovToEncDFA p ∈ UWMinDFA := by
        by_contra h
        exact hp ((ovToEncDFA_mem_uwMinDFA_iff p).mpr h)
      have htrue : g (ovToEncDFA p) = true := (hgS (ovToEncDFA p)).mp (hS_yes _ hmem)
      simp [hp, htrue]
  · have hC : (40 * C₂ + c + 1) ≤ (⌈40 * C₂ + c + 1⌉₊ : ℝ) := Nat.le_ceil _
    have hY0 : (0 : ℝ) ≤ ((p.1.length + p.2.length : ℕ) : ℝ) ^ (2 - ε₀ / 2) *
        ((OV.dim p : ℝ) + 1) ^ (2 * D + 2) := by positivity
    nlinarith

/-! ### Conditional lower bounds under `OVH` (Theorem 2, `thm:lower bound`) -/

/-- **Theorem 2 (`thm:lower bound`, `main.tex:572-575`, OVH form in encoding length `L`)**: under
`OVH`, for every `ε > 0`, no procedure distinguishing universally Wheeler from non-universally-
Wheeler minimum trimmed DFAs runs within time `O(L^{2 - ε})`. -/
theorem not_decidableInTimeO_uwMinDFA_of_OVH (hOVH : OVH) {ε : ℝ} (hε : 0 < ε)
    {S : Set EncDFA}
    (hS_yes : ∀ D : EncDFA, D ∈ UWMinDFA → D ∈ S)
    (hS_no : ∀ D : EncDFA, D.IsValid → D.toPDFA.IsMinimalTrimmed →
      ¬ IsUniversallyWheeler D.toPDFA.accepts → D ∉ S) :
    ¬ DecidableInTimeO S encDFA fun D => ((encDFA D).length : ℝ) ^ (2 - ε) := by
  intro hS
  obtain ⟨e, hOV⟩ := decidableInTimeO_OV_of_uwMinDFA hε hS_yes hS_no hS
  exact hOVH (min ε 1 / 2) (half_pos (lt_min hε one_pos)) e hOV

/-- **Theorem 2 (`thm:lower bound`, `main.tex:572-575`, OVH form in `(n + m)^{2 - ε} + L`)**:
under `OVH`, for every `ε > 0`, no procedure distinguishing universally Wheeler from
non-universally-Wheeler minimum trimmed DFAs runs within time `O((n + m)^{2 - ε} + L)`. -/
theorem not_decidableInTimeO_uwMinDFA_size_of_OVH (hOVH : OVH) {ε : ℝ} (hε : 0 < ε)
    {S : Set EncDFA}
    (hS_yes : ∀ D : EncDFA, D ∈ UWMinDFA → D ∈ S)
    (hS_no : ∀ D : EncDFA, D.IsValid → D.toPDFA.IsMinimalTrimmed →
      ¬ IsUniversallyWheeler D.toPDFA.accepts → D ∉ S) :
    ¬ DecidableInTimeO S encDFA fun D =>
      ((D.states.length + D.transitions.length : ℕ) : ℝ) ^ (2 - ε) + (encDFA D).length := by
  intro hS
  refine not_decidableInTimeO_uwMinDFA_of_OVH hOVH (lt_min hε one_pos) hS_yes hS_no
    (hS.mono 2 (fun D => ?_) (fun D => Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hle : ((D.states.length + D.transitions.length : ℕ) : ℝ) ≤ (encDFA D).length := by
    exact_mod_cast D.length_states_add_transitions_le
  have hL : (1 : ℝ) ≤ (encDFA D).length := by exact_mod_cast D.length_encDFA_pos
  have hpos : (0 : ℝ) ≤ ((encDFA D).length : ℝ) ^ (2 - min ε 1) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hA : ((D.states.length + D.transitions.length : ℕ) : ℝ) ^ (2 - ε) ≤
      ((encDFA D).length : ℝ) ^ (2 - min ε 1) + 1 := by
    rcases Nat.eq_zero_or_pos (D.states.length + D.transitions.length) with h0 | h0
    · rw [h0, Nat.cast_zero]
      have h₁ : (0 : ℝ) ^ (2 - ε) ≤ 1 := by
        by_cases h2 : 2 - ε = 0 <;> simp [h2, Real.zero_rpow]
      linarith
    · have h1 : (1 : ℝ) ≤ ((D.states.length + D.transitions.length : ℕ) : ℝ) := by exact_mod_cast h0
      have h₁ : ((D.states.length + D.transitions.length : ℕ) : ℝ) ^ (2 - ε) ≤
          ((encDFA D).length : ℝ) ^ (2 - min ε 1) :=
        (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [min_le_left ε 1])).trans
          (Real.rpow_le_rpow (by linarith) hle (by linarith [min_le_right ε 1]))
      linarith
  have hB : ((encDFA D).length : ℝ) ≤ ((encDFA D).length : ℝ) ^ (2 - min ε 1) := by
    have h := Real.rpow_le_rpow_of_exponent_le hL
      (show (1 : ℝ) ≤ 2 - min ε 1 by linarith [min_le_right ε 1])
    rwa [Real.rpow_one] at h
  simp only [Nat.cast_ofNat]
  linarith

/-- **Theorem 2 (`thm:lower bound`, `main.tex:572-575`, OVH form in edge count `m^{2 - ε} + L`)**:
under `OVH`, for every `ε > 0`, no procedure distinguishing universally Wheeler from
non-universally-Wheeler minimum trimmed DFAs runs within time `O(m^{2 - ε} + L)`. -/
theorem not_decidableInTimeO_uwMinDFA_edges_of_OVH (hOVH : OVH) {ε : ℝ} (hε : 0 < ε)
    {S : Set EncDFA}
    (hS_yes : ∀ D : EncDFA, D ∈ UWMinDFA → D ∈ S)
    (hS_no : ∀ D : EncDFA, D.IsValid → D.toPDFA.IsMinimalTrimmed →
      ¬ IsUniversallyWheeler D.toPDFA.accepts → D ∉ S) :
    ¬ DecidableInTimeO S encDFA fun D =>
      (D.transitions.length : ℝ) ^ (2 - ε) + (encDFA D).length := by
  intro hS
  refine not_decidableInTimeO_uwMinDFA_size_of_OVH hOVH (lt_min hε one_pos) hS_yes hS_no
    (hS.mono 1 (fun D => ?_) (fun D => by positivity))
  have hle : (D.transitions.length : ℝ) ≤ ((D.states.length + D.transitions.length : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_left D.transitions.length D.states.length
  have hA : (D.transitions.length : ℝ) ^ (2 - ε) ≤
      ((D.states.length + D.transitions.length : ℕ) : ℝ) ^ (2 - min ε 1) + 1 := by
    rcases Nat.eq_zero_or_pos D.transitions.length with h0 | h0
    · rw [h0, Nat.cast_zero]
      have h₁ : (0 : ℝ) ^ (2 - ε) ≤ 1 := by
        by_cases h2 : 2 - ε = 0 <;> simp [h2, Real.zero_rpow]
      have h₂ : (0 : ℝ) ≤ ((D.states.length + 0 : ℕ) : ℝ) ^ (2 - min ε 1) :=
        Real.rpow_nonneg (Nat.cast_nonneg _) _
      linarith
    · have h1 : (1 : ℝ) ≤ (D.transitions.length : ℝ) := by exact_mod_cast h0
      have h₁ : (D.transitions.length : ℝ) ^ (2 - ε) ≤
          ((D.states.length + D.transitions.length : ℕ) : ℝ) ^ (2 - min ε 1) :=
        (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [min_le_left ε 1])).trans
          (Real.rpow_le_rpow (by linarith) hle (by linarith [min_le_right ε 1]))
      linarith
  simp only [Nat.cast_one, one_mul]
  linarith

/-- Direct `UWMinDFA` lower bound under `OVH` in encoded bit-length `L`. -/
theorem not_decidableInTimeO_UWMinDFA_of_OVH (hOVH : OVH) {ε : ℝ} (hε : 0 < ε) :
    ¬ DecidableInTimeO UWMinDFA encDFA fun D => ((encDFA D).length : ℝ) ^ (2 - ε) :=
  not_decidableInTimeO_uwMinDFA_of_OVH hOVH hε (fun _ h => h)
    (fun _ _ _ hUW hmem => hUW (mem_uwMinDFA_iff.mp hmem).2.2)

/-- Direct `UWMinDFA` lower bound under `OVH` in DFA size `(n + m)^{2 - ε} + L`. -/
theorem not_decidableInTimeO_UWMinDFA_size_of_OVH (hOVH : OVH) {ε : ℝ} (hε : 0 < ε) :
    ¬ DecidableInTimeO UWMinDFA encDFA fun D =>
      ((D.states.length + D.transitions.length : ℕ) : ℝ) ^ (2 - ε) + (encDFA D).length :=
  not_decidableInTimeO_uwMinDFA_size_of_OVH hOVH hε (fun _ h => h)
    (fun _ _ _ hUW hmem => hUW (mem_uwMinDFA_iff.mp hmem).2.2)

/-- Direct `UWMinDFA` lower bound under `OVH` in transition count `m^{2 - ε} + L`. -/
theorem not_decidableInTimeO_UWMinDFA_edges_of_OVH (hOVH : OVH) {ε : ℝ} (hε : 0 < ε) :
    ¬ DecidableInTimeO UWMinDFA encDFA fun D =>
      (D.transitions.length : ℝ) ^ (2 - ε) + (encDFA D).length :=
  not_decidableInTimeO_uwMinDFA_edges_of_OVH hOVH hε (fun _ h => h)
    (fun _ _ _ hUW hmem => hUW (mem_uwMinDFA_iff.mp hmem).2.2)

/-! ### SETH corollaries via `Cslib.Complexity.OVH_of_SETH` (`main.tex:572-575`) -/

/-- **Theorem 2 (`thm:lower bound`, `main.tex:572-575`, SETH form in encoding length `L`)**. -/
theorem not_decidableInTimeO_uwMinDFA_of_SETH (hSETH : SETH) {ε : ℝ} (hε : 0 < ε)
    {S : Set EncDFA}
    (hS_yes : ∀ D : EncDFA, D ∈ UWMinDFA → D ∈ S)
    (hS_no : ∀ D : EncDFA, D.IsValid → D.toPDFA.IsMinimalTrimmed →
      ¬ IsUniversallyWheeler D.toPDFA.accepts → D ∉ S) :
    ¬ DecidableInTimeO S encDFA fun D => ((encDFA D).length : ℝ) ^ (2 - ε) :=
  not_decidableInTimeO_uwMinDFA_of_OVH (OVH_of_SETH hSETH) hε hS_yes hS_no

/-- **Theorem 2 (`thm:lower bound`, `main.tex:572-575`, SETH form in `(n + m)^{2 - ε} + L`)**. -/
theorem not_decidableInTimeO_uwMinDFA_size_of_SETH (hSETH : SETH) {ε : ℝ} (hε : 0 < ε)
    {S : Set EncDFA}
    (hS_yes : ∀ D : EncDFA, D ∈ UWMinDFA → D ∈ S)
    (hS_no : ∀ D : EncDFA, D.IsValid → D.toPDFA.IsMinimalTrimmed →
      ¬ IsUniversallyWheeler D.toPDFA.accepts → D ∉ S) :
    ¬ DecidableInTimeO S encDFA fun D =>
      ((D.states.length + D.transitions.length : ℕ) : ℝ) ^ (2 - ε) + (encDFA D).length :=
  not_decidableInTimeO_uwMinDFA_size_of_OVH (OVH_of_SETH hSETH) hε hS_yes hS_no

/-- **Theorem 2 (`thm:lower bound`, `main.tex:572-575`, SETH form in `m^{2 - ε} + L`)**. -/
theorem not_decidableInTimeO_uwMinDFA_edges_of_SETH (hSETH : SETH) {ε : ℝ} (hε : 0 < ε)
    {S : Set EncDFA}
    (hS_yes : ∀ D : EncDFA, D ∈ UWMinDFA → D ∈ S)
    (hS_no : ∀ D : EncDFA, D.IsValid → D.toPDFA.IsMinimalTrimmed →
      ¬ IsUniversallyWheeler D.toPDFA.accepts → D ∉ S) :
    ¬ DecidableInTimeO S encDFA fun D =>
      (D.transitions.length : ℝ) ^ (2 - ε) + (encDFA D).length :=
  not_decidableInTimeO_uwMinDFA_edges_of_OVH (OVH_of_SETH hSETH) hε hS_yes hS_no

/-- Direct `UWMinDFA` lower bound under `SETH` in encoded bit-length `L`. -/
theorem not_decidableInTimeO_UWMinDFA_of_SETH (hSETH : SETH) {ε : ℝ} (hε : 0 < ε) :
    ¬ DecidableInTimeO UWMinDFA encDFA fun D => ((encDFA D).length : ℝ) ^ (2 - ε) :=
  not_decidableInTimeO_UWMinDFA_of_OVH (OVH_of_SETH hSETH) hε

/-- Direct `UWMinDFA` lower bound under `SETH` in DFA size `(n + m)^{2 - ε} + L`. -/
theorem not_decidableInTimeO_UWMinDFA_size_of_SETH (hSETH : SETH) {ε : ℝ} (hε : 0 < ε) :
    ¬ DecidableInTimeO UWMinDFA encDFA fun D =>
      ((D.states.length + D.transitions.length : ℕ) : ℝ) ^ (2 - ε) + (encDFA D).length :=
  not_decidableInTimeO_UWMinDFA_size_of_OVH (OVH_of_SETH hSETH) hε

/-- Direct `UWMinDFA` lower bound under `SETH` in transition count `m^{2 - ε} + L`. -/
theorem not_decidableInTimeO_UWMinDFA_edges_of_SETH (hSETH : SETH) {ε : ℝ} (hε : 0 < ε) :
    ¬ DecidableInTimeO UWMinDFA encDFA fun D =>
      (D.transitions.length : ℝ) ^ (2 - ε) + (encDFA D).length :=
  not_decidableInTimeO_UWMinDFA_edges_of_OVH (OVH_of_SETH hSETH) hε

end Papers.arxiv_2504_19537
