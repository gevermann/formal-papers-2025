module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Soltanifar, "Descriptions of Cantor
   Sets: A Set-Theoretic Survey and Open Problems", arXiv:2506.13103,
   https://arxiv.org/abs/2506.13103, DOI: https://doi.org/10.69882/adba.chf.2026071. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13103.Representations
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Basic.Real.Basic

/-!
# The Augmented Thick Family and Appendix A

This module formalizes the recursive endpoint construction of the augmented thick family in
Section 3.2 and the interim results of Appendix A of
Mohsen Soltanifar, *Descriptions of Cantor Sets: A Set-Theoretic Survey and Open Problems*
(`arXiv:2506.13103`):

1. **Recursive endpoint construction**:
   For $0 < \alpha \le 1/3$, the middle-$\alpha$ Cantor set $\Gamma_3(\alpha, 2)$ is obtained by
   successively removing $2^{n-1}$ central open intervals of length $\alpha^n$ at stage $n \ge 1$.
   Its retained stage-$n$ intervals $[a_{n,k}(\alpha), b_{n,k}(\alpha)]$ ($1 \le k \le 2^n$) use
   step increment $\Delta_n(\alpha) = \frac{(1 - 3\alpha) + (1 - \alpha)(2\alpha)^n}
   {(1 - 2\alpha)2^n}$.
2. **Appendix A interim results**:
   - Lemma A.1: $\lambda(I_{n,k}(\alpha)) = \frac{(2\alpha)^{n+1} + 2(1 - 3\alpha)}
     {2^{n+1}(1 - 2\alpha)}$.
   - Lemma A.2: $\lambda(I_{n,k}(\alpha)) + \alpha^n = \Delta_n(\alpha)$.
   - Lemma A.3: $[a_{n,k}, b_{n,k}] = [a_{n+1,2k-1}, b_{n+1,2k-1}] \cup
     (b_{n+1,2k-1}, a_{n+1,2k}) \cup [a_{n+1,2k}, b_{n+1,2k}]$.
   - Nested representation and exact Lebesgue measure $\lambda(\Gamma_3(\alpha, 2)) =
     \frac{1 - 3\alpha}{1 - 2\alpha}$.

## Main declarations

- `thickDelta`, `thickLeft`, `thickRight`, `thickStageSet`, `thickCantorSet`: recursive endpoint
  construction of $\Gamma_3(\alpha, 2)$.
- `thick_interval_length`, `volume_thickInterval`, `thick_length_add_gap_eq_delta`,
  `thick_stage_subdivision`: Lemmas A.1, A.2, and A.3.
- `thick_strictOrder`, `thick_subset_Icc`, `thickStageSet_antitone`,
  `thickLeft_mem_thickCantorSet`: ordering, inclusion, antitonicity, and endpoint membership.
- `thickCantorSet_isNestedCantorSet`, `volume_thickStageSet`, `volume_thickCantorSet`: nested
  representation and exact Lebesgue measure $\frac{1 - 3\alpha}{1 - 2\alpha}$.

## Source correspondence

- `preprintarticle.tex`:
  - Section 3.2, Theorem 3: `thickDelta`, `thickLeft`,
    `thickRight`, `thickStageSet`, `thickCantorSet`, `thickCantorSet_isNestedCantorSet`.
  - Appendix A: `volume_thickCantorSet` (item 1), `thick_interval_length`,
    `volume_thickInterval`, `thick_length_add_gap_eq_delta`, `thick_stage_subdivision`.
-/

public section

namespace Papers.arxiv_2506_13103

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal

/-! ### Section 3.2 & Appendix A: Recursive Endpoints of the Augmented Thick Family -/

section ThickFamilyDefinitions

/-- Stage-$n$ recursive endpoint increment
$\Delta_n(\alpha) = \frac{(1 - 3\alpha) + (1 - \alpha)(2\alpha)^n}{(1 - 2\alpha)2^n}$
for the augmented thick family. -/
noncomputable def thickDelta (α : ℝ) (n : ℕ) : ℝ :=
  ((1 - 3 * α) + (1 - α) * (2 * α) ^ n) / ((1 - 2 * α) * (2 : ℝ) ^ n)

lemma thickDelta_def (α : ℝ) (n : ℕ) :
    thickDelta α n = ((1 - 3 * α) + (1 - α) * (2 * α) ^ n) / ((1 - 2 * α) * (2 : ℝ) ^ n) := by
  rfl

/-- Lower endpoint $a_{n, k}(\alpha)$ ($1 \le k \le 2^n$) of the $k$-th stage-$n$ retained closed
interval of $\Gamma_3(\alpha, 2)$. -/
noncomputable def thickLeft (α : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, k =>
    if Odd k then thickLeft α n ((k + 1) / 2)
    else thickLeft α n (k / 2) + thickDelta α (n + 1)

@[simp] lemma thickLeft_zero (α : ℝ) (k : ℕ) : thickLeft α 0 k = 0 := by rfl

@[simp] lemma thickLeft_succ_odd (α : ℝ) (n k : ℕ) (hk : Odd k) :
    thickLeft α (n + 1) k = thickLeft α n ((k + 1) / 2) := by simp [thickLeft, hk]

@[simp] lemma thickLeft_succ_even (α : ℝ) (n k : ℕ) (hk : Even k) :
    thickLeft α (n + 1) k = thickLeft α n (k / 2) + thickDelta α (n + 1) := by
  simp [thickLeft, Nat.not_odd_iff_even.mpr hk]

/-- Upper endpoint $b_{n, k}(\alpha)$ ($1 \le k \le 2^n$) of the $k$-th stage-$n$ retained closed
interval of $\Gamma_3(\alpha, 2)$. -/
noncomputable def thickRight (α : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n + 1, k =>
    if Odd k then thickRight α n ((k + 1) / 2) - thickDelta α (n + 1)
    else thickRight α n (k / 2)

@[simp] lemma thickRight_zero (α : ℝ) (k : ℕ) : thickRight α 0 k = 1 := by rfl

@[simp] lemma thickRight_succ_odd (α : ℝ) (n k : ℕ) (hk : Odd k) :
    thickRight α (n + 1) k = thickRight α n ((k + 1) / 2) - thickDelta α (n + 1) := by
  simp [thickRight, hk]

@[simp] lemma thickRight_succ_even (α : ℝ) (n k : ℕ) (hk : Even k) :
    thickRight α (n + 1) k = thickRight α n (k / 2) := by
  simp [thickRight, Nat.not_odd_iff_even.mpr hk]

/-- Stage-$n$ union $I_n(\alpha) = \bigcup_{k=1}^{2^n} [a_{n,k}(\alpha), b_{n,k}(\alpha)]$. -/
noncomputable def thickStageSet (α : ℝ) (n : ℕ) : Set ℝ :=
  ⋃ k ∈ Finset.Icc 1 (2 ^ n), Icc (thickLeft α n k) (thickRight α n k)

lemma thickStageSet_def (α : ℝ) (n : ℕ) :
    thickStageSet α n = ⋃ k ∈ Finset.Icc 1 (2 ^ n), Icc (thickLeft α n k) (thickRight α n k) := by
  rfl

/-- The **augmented thick family** Cantor set $\Gamma_3(\alpha, 2) = \bigcap_{n=0}^\infty
I_n(\alpha)$ for $0 < \alpha \le 1/3$. -/
noncomputable def thickCantorSet (α : ℝ) : Set ℝ := ⋂ n : ℕ, thickStageSet α n

lemma thickCantorSet_def (α : ℝ) : thickCantorSet α = ⋂ n : ℕ, thickStageSet α n := by rfl

end ThickFamilyDefinitions

/-! ### Appendix A: Interval Lengths, Subdivision, Nested Structure, and Lebesgue Measure -/

section AppendixA

/-- **Lemma A.1**: for $0 < \alpha \le 1/3$, $n \ge 0$, and $1 \le k \le 2^n$,
each stage-$n$ retained interval $[a_{n,k}(\alpha), b_{n,k}(\alpha)]$ has length
$\frac{(2\alpha)^{n+1} + 2(1 - 3\alpha)}{2^{n+1}(1 - 2\alpha)}$. -/
theorem thick_interval_length {α : ℝ} (hα0 : 0 < α) (hα3 : α ≤ 1 / 3) (n k : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ n) :
    thickRight α n k - thickLeft α n k =
      ((2 * α) ^ (n + 1) + 2 * (1 - 3 * α)) / ((2 : ℝ) ^ (n + 1) * (1 - 2 * α)) := by
  have h12 : 1 - 2 * α ≠ 0 := by linarith
  induction n generalizing k with
  | zero =>
    simp only [thickRight_zero, thickLeft_zero, sub_zero, zero_add, pow_one]
    field_simp [h12]
    ring
  | succ n ih =>
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hk2' : k ≤ 2 * 2 ^ n := by simpa [pow_succ'] using hk2
    have hstep :
        thickRight α (n + 1) k - thickLeft α (n + 1) k =
          ((2 * α) ^ (n + 1) + 2 * (1 - 3 * α)) / ((2 : ℝ) ^ (n + 1) * (1 - 2 * α)) -
            thickDelta α (n + 1) := by
      rcases Nat.even_or_odd k with hev | hodd
      · rw [thickRight_succ_even _ _ _ hev, thickLeft_succ_even _ _ _ hev]
        rcases hev with ⟨m, rfl⟩
        have hm1 : 1 ≤ (m + m) / 2 := by omega
        have hm2 : (m + m) / 2 ≤ 2 ^ n := by omega
        have hsub := ih ((m + m) / 2) hm1 hm2
        linarith
      · rw [thickRight_succ_odd _ _ _ hodd, thickLeft_succ_odd _ _ _ hodd]
        have hm1 : 1 ≤ (k + 1) / 2 := by omega
        have hm2 : (k + 1) / 2 ≤ 2 ^ n := by omega
        have hsub := ih ((k + 1) / 2) hm1 hm2
        linarith
    rw [hstep, thickDelta_def]
    have h2n : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    rw [show n + 1 + 1 = (n + 1) + 1 by rfl, pow_succ (2 * α) (n + 1),
      pow_succ (2 : ℝ) (n + 1)]
    field_simp [h12, h2n]
    ring

/-- Lebesgue measure of each stage-$n$ retained interval (`Lemma A.1`). -/
theorem volume_thickInterval {α : ℝ} (hα0 : 0 < α) (hα3 : α ≤ 1 / 3) (n k : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ n) :
    volume (Icc (thickLeft α n k) (thickRight α n k)) =
      ENNReal.ofReal
        (((2 * α) ^ (n + 1) + 2 * (1 - 3 * α)) / ((2 : ℝ) ^ (n + 1) * (1 - 2 * α))) := by
  rw [Real.volume_Icc, thick_interval_length hα0 hα3 n k hk1 hk2]

/-- **Lemma A.2**: for $0 < \alpha \le 1/3$ and $1 \le k \le 2^n$,
$(b_{n,k}(\alpha) - a_{n,k}(\alpha)) + \alpha^n = \Delta_n(\alpha)$. -/
theorem thick_length_add_gap_eq_delta {α : ℝ} (hα0 : 0 < α) (hα3 : α ≤ 1 / 3) (n k : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ n) :
    (thickRight α n k - thickLeft α n k) + α ^ n = thickDelta α n := by
  have h12 : 1 - 2 * α ≠ 0 := by linarith
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [thick_interval_length hα0 hα3 n k hk1 hk2, thickDelta_def, pow_succ (2 * α) n,
    pow_succ (2 : ℝ) n, mul_pow 2 α n]
  field_simp [h12, h2n]
  ring

/-- **Lemma A.3**: parent-child endpoint identities and stage subdivision
$[a_{n,k}, b_{n,k}] = [a_{n+1,2k-1}, b_{n+1,2k-1}] \cup (b_{n+1,2k-1}, a_{n+1,2k}) \cup
[a_{n+1,2k}, b_{n+1,2k}]$ with central deleted gap of length $\alpha^{n+1}$. -/
theorem thick_stage_subdivision {α : ℝ} (hα0 : 0 < α) (hα3 : α ≤ 1 / 3) (n k : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ n) :
    thickLeft α (n + 1) (2 * k - 1) = thickLeft α n k ∧
    thickRight α (n + 1) (2 * k) = thickRight α n k ∧
    thickLeft α (n + 1) (2 * k) - thickRight α (n + 1) (2 * k - 1) = α ^ (n + 1) ∧
    thickLeft α (n + 1) (2 * k - 1) ≤ thickRight α (n + 1) (2 * k - 1) ∧
    thickRight α (n + 1) (2 * k - 1) < thickLeft α (n + 1) (2 * k) ∧
    thickLeft α (n + 1) (2 * k) ≤ thickRight α (n + 1) (2 * k) ∧
    Icc (thickLeft α n k) (thickRight α n k) =
      Icc (thickLeft α (n + 1) (2 * k - 1)) (thickRight α (n + 1) (2 * k - 1)) ∪
        Ioo (thickRight α (n + 1) (2 * k - 1)) (thickLeft α (n + 1) (2 * k)) ∪
        Icc (thickLeft α (n + 1) (2 * k)) (thickRight α (n + 1) (2 * k)) := by
  have hl1 : thickLeft α (n + 1) (2 * k - 1) = thickLeft α n k := by
    rw [thickLeft_succ_odd _ _ _ ⟨k - 1, by omega⟩, show (2 * k - 1 + 1) / 2 = k by omega]
  have hr2 : thickRight α (n + 1) (2 * k) = thickRight α n k := by
    rw [thickRight_succ_even _ _ _ ⟨k, by omega⟩, show (2 * k) / 2 = k by omega]
  have hl2 : thickLeft α (n + 1) (2 * k) = thickLeft α n k + thickDelta α (n + 1) := by
    rw [thickLeft_succ_even _ _ _ ⟨k, by omega⟩, show (2 * k) / 2 = k by omega]
  have hr1 : thickRight α (n + 1) (2 * k - 1) = thickRight α n k - thickDelta α (n + 1) := by
    rw [thickRight_succ_odd _ _ _ ⟨k - 1, by omega⟩, show (2 * k - 1 + 1) / 2 = k by omega]
  have hk2_succ : 2 * k ≤ 2 ^ (n + 1) := by rw [pow_succ']; omega
  have hk_odd_succ : 2 * k - 1 ≤ 2 ^ (n + 1) := by omega
  have hlen2 := thick_length_add_gap_eq_delta hα0 hα3 (n + 1) (2 * k) (by omega) hk2_succ
  have hgap : thickLeft α (n + 1) (2 * k) - thickRight α (n + 1) (2 * k - 1) = α ^ (n + 1) := by
    linarith
  have hlen_odd := thick_interval_length hα0 hα3 (n + 1) (2 * k - 1) (by omega) hk_odd_succ
  have hlen_even := thick_interval_length hα0 hα3 (n + 1) (2 * k) (by omega) hk2_succ
  have hpos_len :
      0 ≤ ((2 * α) ^ (n + 1 + 1) + 2 * (1 - 3 * α)) / ((2 : ℝ) ^ (n + 1 + 1) * (1 - 2 * α)) := by
    have h1 : 0 ≤ 1 - 3 * α := by linarith
    have h2 : 0 < 1 - 2 * α := by linarith
    positivity
  have hle1 : thickLeft α (n + 1) (2 * k - 1) ≤ thickRight α (n + 1) (2 * k - 1) := by linarith
  have hlt : thickRight α (n + 1) (2 * k - 1) < thickLeft α (n + 1) (2 * k) := by
    have : 0 < α ^ (n + 1) := pow_pos hα0 (n + 1)
    linarith
  have hle2 : thickLeft α (n + 1) (2 * k) ≤ thickRight α (n + 1) (2 * k) := by linarith
  refine ⟨hl1, hr2, hgap, hle1, hlt, hle2, ?_⟩
  ext x
  simp only [mem_Icc, mem_Ioo, mem_union]
  constructor
  · intro hx
    rcases le_or_gt x (thickRight α (n + 1) (2 * k - 1)) with h1 | h1
    · left; left; exact ⟨hl1.symm ▸ hx.1, h1⟩
    · rcases lt_or_ge x (thickLeft α (n + 1) (2 * k)) with h2 | h2
      · left; right; exact ⟨h1, h2⟩
      · right; exact ⟨h2, hr2.symm ▸ hx.2⟩
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;> constructor <;> linarith

private lemma thickDelta_nonneg {α : ℝ} (hα0 : 0 < α) (hα3 : α ≤ 1 / 3) (n : ℕ) :
    0 ≤ thickDelta α n := by
  rw [thickDelta_def]
  have h1 : 0 ≤ 1 - 3 * α := by linarith
  have h2 : 0 ≤ 1 - α := by linarith
  have h3 : 0 < 1 - 2 * α := by linarith
  positivity

/-- At every stage `n`, retained intervals `[a_{n,k}(α), b_{n,k}(α)]` are strictly ordered. -/
theorem thick_strictOrder {α : ℝ} (hα0 : 0 < α) (hα3 : α ≤ 1 / 3) (n j k : ℕ)
    (hj1 : 1 ≤ j) (hjk : j < k) (hk2 : k ≤ 2 ^ n) :
    thickRight α n j < thickLeft α n k := by
  induction n generalizing j k with
  | zero => simp at hk2; omega
  | succ n ih =>
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hk2' : k ≤ 2 * 2 ^ n := by simpa [pow_succ'] using hk2
    have hpj1 : 1 ≤ (j + 1) / 2 := by omega
    have hpjk : (j + 1) / 2 ≤ (k + 1) / 2 := by omega
    have hpk2 : (k + 1) / 2 ≤ 2 ^ n := by omega
    have hpj2 : (j + 1) / 2 ≤ 2 ^ n := by omega
    rcases lt_or_eq_of_le hpjk with hplt | hpeq
    · have hr_le : thickRight α (n + 1) j ≤ thickRight α n ((j + 1) / 2) := by
        rcases Nat.even_or_odd j with hev | hodd
        · rw [thickRight_succ_even _ _ _ hev]
          rcases hev with ⟨m, rfl⟩
          rw [show (m + m) / 2 = (m + m + 1) / 2 by omega]
        · rw [thickRight_succ_odd _ _ _ hodd]; linarith [thickDelta_nonneg hα0 hα3 (n + 1)]
      have hl_ge : thickLeft α n ((k + 1) / 2) ≤ thickLeft α (n + 1) k := by
        rcases Nat.even_or_odd k with hev | hodd
        · rw [thickLeft_succ_even _ _ _ hev]
          rcases hev with ⟨m, rfl⟩
          rw [show (m + m) / 2 = (m + m + 1) / 2 by omega]
          linarith [thickDelta_nonneg hα0 hα3 (n + 1)]
        · rw [thickLeft_succ_odd _ _ _ hodd]
      exact lt_of_le_of_lt hr_le (lt_of_lt_of_le (ih _ _ hpj1 hplt hpk2) hl_ge)
    · have hj_odd : Odd j ∧ Even k := by
        rcases Nat.even_or_odd j with ⟨mj, rfl⟩ | ⟨mj, rfl⟩ <;>
          rcases Nat.even_or_odd k with ⟨mk, rfl⟩ | ⟨mk, rfl⟩
        · omega
        · omega
        · exact ⟨⟨mj, by omega⟩, ⟨mk, rfl⟩⟩
        · omega
      rcases hj_odd.1 with ⟨m, rfl⟩
      rcases hj_odd.2 with ⟨mk, rfl⟩
      have hm_eq : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have hmk_eq : mk = m + 1 := by omega
      rw [show 2 * m + 1 = 2 * (m + 1) - 1 by omega, hmk_eq,
        show m + 1 + (m + 1) = 2 * (m + 1) by omega]
      rw [hm_eq] at hpj1 hpj2
      exact (thick_stage_subdivision hα0 hα3 n (m + 1) hpj1 hpj2).2.2.2.2.1

/-- Every stage-$n$ retained interval lies inside `[0, 1]`. -/
theorem thick_subset_Icc {α : ℝ} (hα0 : 0 < α) (hα3 : α ≤ 1 / 3) (n k : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ n) :
    Icc (thickLeft α n k) (thickRight α n k) ⊆ Icc (0 : ℝ) 1 := by
  induction n generalizing k with
  | zero => simp [thickLeft_zero, thickRight_zero]
  | succ n ih =>
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hk2' : k ≤ 2 * 2 ^ n := by simpa [pow_succ'] using hk2
    set p := (k + 1) / 2 with hp_def
    have hp1 : 1 ≤ p := by omega
    have hp2 : p ≤ 2 ^ n := by omega
    have hsub_p := (thick_stage_subdivision hα0 hα3 n p hp1 hp2).2.2.2.2.2.2
    have hsub_k :
        Icc (thickLeft α (n + 1) k) (thickRight α (n + 1) k) ⊆
          Icc (thickLeft α n p) (thickRight α n p) := by
      rw [hsub_p]
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [show m + m = 2 * p by omega]
        exact subset_union_right
      · rw [show 2 * m + 1 = 2 * p - 1 by omega]
        exact subset_union_left.trans subset_union_left
    exact hsub_k.trans (ih p hp1 hp2)

/-- Stage sets `thickStageSet α n` are descending (`I_{n+1}(α) ⊆ I_n(α)`). -/
theorem thickStageSet_antitone {α : ℝ} (hα0 : 0 < α) (hα3 : α ≤ 1 / 3) :
    Antitone (thickStageSet α) := by
  refine antitone_nat_of_succ_le fun n x hx ↦ ?_
  simp only [thickStageSet_def, Finset.mem_Icc, mem_iUnion, exists_prop] at hx ⊢
  rcases hx with ⟨k, ⟨hk1, hk2⟩, hxk⟩
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hk2' : k ≤ 2 * 2 ^ n := by simpa [pow_succ'] using hk2
  have hp1 : 1 ≤ (k + 1) / 2 := by omega
  have hp2 : (k + 1) / 2 ≤ 2 ^ n := by omega
  have hsub_p := (thick_stage_subdivision hα0 hα3 n ((k + 1) / 2) hp1 hp2).2.2.2.2.2.2
  refine ⟨(k + 1) / 2, ⟨hp1, hp2⟩, ?_⟩
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * ((m + m + 1) / 2) by omega] at hxk; rw [hsub_p]
    exact mem_union_right _ hxk
  · rw [show 2 * m + 1 = 2 * ((2 * m + 1 + 1) / 2) - 1 by omega] at hxk; rw [hsub_p]
    exact mem_union_left _ (mem_union_left _ hxk)

/-- Every stage-$n$ left endpoint $a_{n,k}(\alpha)$ ($1 \le k \le 2^n$) lies in
$\Gamma_3(\alpha, 2)$. -/
theorem thickLeft_mem_thickCantorSet {α : ℝ} (hα0 : 0 < α) (hα3 : α ≤ 1 / 3) (n k : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ n) :
    thickLeft α n k ∈ thickCantorSet α := by
  have hdesc : ∀ d : ℕ, ∃ k' : ℕ, 1 ≤ k' ∧ k' ≤ 2 ^ (n + d) ∧
      thickLeft α (n + d) k' = thickLeft α n k := by
    intro d
    induction d with
    | zero => exact ⟨k, hk1, hk2, rfl⟩
    | succ d ih =>
      rcases ih with ⟨k', hk'1, hk'2, h_eq⟩
      refine ⟨2 * k' - 1, by omega, ?_, ?_⟩
      · rw [show n + (d + 1) = (n + d) + 1 by omega, pow_succ']; omega
      · rw [show n + (d + 1) = (n + d) + 1 by omega,
          (thick_stage_subdivision hα0 hα3 (n + d) k' hk'1 hk'2).1, h_eq]
  rw [thickCantorSet_def, mem_iInter]
  intro m
  rcases le_total m n with hmn | hnm
  · refine thickStageSet_antitone hα0 hα3 hmn ?_
    simp only [thickStageSet_def, Finset.mem_Icc, mem_iUnion, mem_Icc, exists_prop]
    have hlen := thick_interval_length hα0 hα3 n k hk1 hk2
    have hpos :
        0 ≤ ((2 * α) ^ (n + 1) + 2 * (1 - 3 * α)) / ((2 : ℝ) ^ (n + 1) * (1 - 2 * α)) := by
      have h1 : 0 ≤ 1 - 3 * α := by linarith
      have h2 : 0 < 1 - 2 * α := by linarith
      positivity
    exact ⟨k, ⟨hk1, hk2⟩, le_rfl, by linarith⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    obtain ⟨k', hk'1, hk'2, h_eq⟩ := hdesc d
    simp only [thickStageSet_def, Finset.mem_Icc, mem_iUnion, mem_Icc, exists_prop]
    have hlen := thick_interval_length hα0 hα3 (n + d) k' hk'1 hk'2
    have hpos :
        0 ≤ ((2 * α) ^ (n + d + 1) + 2 * (1 - 3 * α)) /
          ((2 : ℝ) ^ (n + d + 1) * (1 - 2 * α)) := by
      have h1 : 0 ≤ 1 - 3 * α := by linarith
      have h2 : 0 < 1 - 2 * α := by linarith
      positivity
    exact ⟨k', ⟨hk'1, hk'2⟩, h_eq.le, by linarith⟩

/-- Every augmented thick family set $\Gamma_3(\alpha, 2)$ ($0 < \alpha \le 1/3$) admits a nested
representation (`Section 2.3`, `Section 3.2`). -/
theorem thickCantorSet_isNestedCantorSet {α : ℝ} (hα0 : 0 < α) (hα3 : α ≤ 1 / 3) :
    IsNestedCantorSet (thickCantorSet α) := by
  have h12 : 0 < 1 - 2 * α := by linarith
  have h13 : 0 ≤ 1 - 3 * α := by linarith
  refine ⟨{
    s := fun n ↦ 2 ^ n
    s_zero := rfl
    s_strictMono := fun _ _ hmn ↦ Nat.pow_lt_pow_right (by decide : 1 < 2) hmn
    left := fun n j ↦ thickLeft α n (j + 1)
    right := fun n j ↦ thickRight α n (j + 1)
    left_zero := by simp
    right_zero := by simp
    le_endpoint := fun n j hj ↦ by
      have hlen := thick_interval_length hα0 hα3 n (j + 1) (by omega) (by omega)
      have hpos :
          0 ≤ ((2 * α) ^ (n + 1) + 2 * (1 - 3 * α)) /
            ((2 : ℝ) ^ (n + 1) * (1 - 2 * α)) := by positivity
      linarith
    mem_Icc := fun n j hj ↦ thick_subset_Icc hα0 hα3 n (j + 1) (by omega) (by omega)
    strictOrder := fun n i j hij hj ↦
      thick_strictOrder hα0 hα3 n (i + 1) (j + 1) (by omega) (by omega) (by omega)
    child_subset_parent := fun n k hk ↦ by
      have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have hk' : k < 2 * 2 ^ n := by simpa [pow_succ'] using hk
      refine ⟨k / 2, by omega, ?_⟩
      set q := k / 2 + 1 with hq_def
      have hsub :=
        (thick_stage_subdivision hα0 hα3 n q (by omega) (by omega)).2.2.2.2.2.2
      rw [hsub]
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [show m + m + 1 = 2 * q - 1 by omega]
        exact subset_union_left.trans subset_union_left
      · rw [show 2 * m + 1 + 1 = 2 * q by omega]
        exact subset_union_right
    parent_has_child := fun n j hj ↦ by
      refine ⟨2 * j, by rw [pow_succ']; omega, ?_⟩
      have hsub := (thick_stage_subdivision hα0 hα3 n (j + 1) (by omega)
          (by omega)).2.2.2.2.2.2
      rw [show 2 * j + 1 = 2 * (j + 1) - 1 by omega, hsub]
      exact subset_union_left.trans subset_union_left
    diam_tendsto := fun ε hε ↦ by
      have h2a_lt : 2 * α < 1 := by linarith
      have htend :
          Tendsto (fun n : ℕ ↦ ((2 * α) ^ (n + 1) + 2 * (1 - 3 * α)) /
            ((2 : ℝ) ^ (n + 1) * (1 - 2 * α))) atTop (𝓝 0) := by
        have h_le : ∀ n : ℕ,
            0 ≤ ((2 * α) ^ (n + 1) + 2 * (1 - 3 * α)) /
              ((2 : ℝ) ^ (n + 1) * (1 - 2 * α)) := fun _ ↦ by positivity
        have h_ub : ∀ n : ℕ,
            ((2 * α) ^ (n + 1) + 2 * (1 - 3 * α)) /
              ((2 : ℝ) ^ (n + 1) * (1 - 2 * α)) ≤
              (3 / (2 * (1 - 2 * α))) * (1 / 2 : ℝ) ^ n := by
          intro n
          have hpow1 : (2 * α) ^ (n + 1) ≤ 1 := pow_le_one₀ (by positivity) h2a_lt.le
          have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have hmul : (2 * α) ^ (n + 1) + 2 * (1 - 3 * α) ≤ 3 := by linarith
          calc
            ((2 * α) ^ (n + 1) + 2 * (1 - 3 * α)) / ((2 : ℝ) ^ (n + 1) * (1 - 2 * α))
              ≤ 3 / ((2 : ℝ) ^ (n + 1) * (1 - 2 * α)) :=
                div_le_div_of_nonneg_right hmul (by positivity)
            _ = (3 / (2 * (1 - 2 * α))) * (1 / 2 : ℝ) ^ n := by
                rw [pow_succ (2 : ℝ) n, one_div_pow]
                field_simp [h12.ne', h2n.ne']
        have hgeom :
            Tendsto (fun n : ℕ ↦ (3 / (2 * (1 - 2 * α))) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
            (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (3 / (2 * (1 - 2 * α)))
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom h_le h_ub
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
      refine ⟨N, fun n hn k hk ↦ ?_⟩
      rw [thick_interval_length hα0 hα3 n (k + 1) (by omega) (by omega)]
      have hdist := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      exact hdist
  }, ?_⟩
  ext x
  simp only [thickCantorSet_def, NestedCantorData.limitSet_def, thickStageSet_def,
    NestedCantorData.stageSet_def, mem_iInter, mem_iUnion, Finset.mem_Icc, Finset.mem_range,
    exists_prop]
  constructor
  · intro hx n
    obtain ⟨k, ⟨hk1, hk2⟩, hxk⟩ := hx n
    exact ⟨k - 1, by omega, by rwa [show k - 1 + 1 = k by omega]⟩
  · intro hx n
    obtain ⟨j, hj, hxj⟩ := hx n
    exact ⟨j + 1, ⟨by omega, by omega⟩, hxj⟩

/-- Lebesgue measure of stage-$n$ union $I_n(\alpha)$ equals
$\frac{(2\alpha)^{n+1} + 2(1 - 3\alpha)}{2(1 - 2\alpha)}$. -/
theorem volume_thickStageSet {α : ℝ} (hα0 : 0 < α) (hα3 : α ≤ 1 / 3) (n : ℕ) :
    volume (thickStageSet α n) =
      ENNReal.ofReal (((2 * α) ^ (n + 1) + 2 * (1 - 3 * α)) / (2 * (1 - 2 * α))) := by
  have h12 : 0 < 1 - 2 * α := by linarith
  have h13 : 0 ≤ 1 - 3 * α := by linarith
  have hdisj :
      (Finset.Icc 1 (2 ^ n) : Set ℕ).PairwiseDisjoint
        (fun k ↦ Icc (thickLeft α n k) (thickRight α n k)) := by
    intro j hj k hk hjk
    simp only [Finset.coe_Icc, mem_Icc] at hj hk
    simp only [Function.onFun, Set.disjoint_left]
    intro x hxj hxk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · linarith [thick_strictOrder hα0 hα3 n j k hj.1 hlt hk.2, hxj.2, hxk.1]
    · linarith [thick_strictOrder hα0 hα3 n k j hk.1 hgt hj.2, hxk.2, hxj.1]
  rw [thickStageSet_def, measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Icc)]
  have hcard : (Finset.Icc 1 (2 ^ n)).card = 2 ^ n := by simp
  have hsum :
      ∑ k ∈ Finset.Icc 1 (2 ^ n), volume (Icc (thickLeft α n k) (thickRight α n k)) =
        (2 ^ n : ℕ) •
          ENNReal.ofReal
            (((2 * α) ^ (n + 1) + 2 * (1 - 3 * α)) / ((2 : ℝ) ^ (n + 1) * (1 - 2 * α))) := by
    rw [Finset.sum_congr rfl fun k hk ↦ ?_, Finset.sum_const, hcard]
    simp only [Finset.mem_Icc] at hk
    exact volume_thickInterval hα0 hα3 n k hk.1 hk.2
  rw [hsum, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [pow_succ (2 : ℝ) n]
  field_simp [h12.ne', h2n]

/-- **Appendix A item 1**: for $0 < \alpha \le 1/3$, the augmented thick
family set $\Gamma_3(\alpha, 2)$ has Lebesgue measure $\frac{1 - 3\alpha}{1 - 2\alpha}$. -/
theorem volume_thickCantorSet {α : ℝ} (hα0 : 0 < α) (hα3 : α ≤ 1 / 3) :
    volume (thickCantorSet α) = ENNReal.ofReal ((1 - 3 * α) / (1 - 2 * α)) := by
  have h12 : 0 < 1 - 2 * α := by linarith
  have h2a_lt : 2 * α < 1 := by linarith
  have htend_vol :
      Tendsto (fun n : ℕ ↦ volume (thickStageSet α n)) atTop (𝓝 (volume (thickCantorSet α))) := by
    rw [thickCantorSet_def]
    refine tendsto_measure_iInter_atTop
      (fun _ ↦ (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Icc).nullMeasurableSet)
      (thickStageSet_antitone hα0 hα3) ⟨0, ?_⟩
    rw [volume_thickStageSet hα0 hα3 0]
    exact ENNReal.ofReal_ne_top
  have htend_real :
      Tendsto (fun n : ℕ ↦ ((2 * α) ^ (n + 1) + 2 * (1 - 3 * α)) / (2 * (1 - 2 * α)))
        atTop (𝓝 ((1 - 3 * α) / (1 - 2 * α))) := by
    have hpow : Tendsto (fun n : ℕ ↦ (2 * α) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h2a_lt).comp (tendsto_add_atTop_nat 1)
    have hnum := hpow.add (tendsto_const_nhds (x := 2 * (1 - 3 * α)))
    have hdiv := hnum.div_const (2 * (1 - 2 * α))
    have hlim : (0 + 2 * (1 - 3 * α)) / (2 * (1 - 2 * α)) = (1 - 3 * α) / (1 - 2 * α) := by
      field_simp [h12.ne']
      ring
    rwa [hlim] at hdiv
  have htend_enn :
      Tendsto (fun n : ℕ ↦ volume (thickStageSet α n)) atTop
        (𝓝 (ENNReal.ofReal ((1 - 3 * α) / (1 - 2 * α)))) := by
    simp_rw [volume_thickStageSet hα0 hα3]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real
  exact tendsto_nhds_unique htend_vol htend_enn

end AppendixA

end Papers.arxiv_2506_13103
