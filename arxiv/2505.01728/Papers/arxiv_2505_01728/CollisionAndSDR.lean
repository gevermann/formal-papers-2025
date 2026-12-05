module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linjie Yang, Pingzhi Fan, Zhiguo Ding,
   Jingqiu Gao, "Improved ALOHA-based URA with Index Modulation: Efficient Decoding and
   Analysis", arXiv:2505.01728 (v1), https://arxiv.org/abs/2505.01728. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_01728/README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Spectrum

/-!
# CS Pilot Collision Resolution and Semi-Definite Relaxation (SDR) Detector

This file formalizes Section IV (Eqs. (19)–(27) and Fig. 3) of *Improved ALOHA-based URA with
Index Modulation: Efficient Decoding and Analysis* (`arXiv:2505.01728v1`), covering
compressed-sensing pilot collision resolution across the three sub-slot overlap regimes and the
semi-definite relaxation (SDR) simplified superposed codeword detector (SCD).

## Main declarations

* `noOverlapPairingCost`, `noOverlapPairingCost_nonneg`,
  `noOverlapPairingCost_true_pairing_eq_zero`, `noOverlapPairingCost_cross_pairing_pos`,
  `noOverlapPairingCost_eq_zero_iff`: Hamming-distance pairing objective (Eq. (19), Fig. 3(a))
  for two colliding $K=2$ users over four distinct sub-slots, proving strict minimality of the
  true pairing.
* `partialOverlapCost`, `partialOverlapCost_nonneg`, `partialOverlapCost_true_order_eq_zero`,
  `partialOverlapCost_wrong_pivot_pos`, `partialOverlapCost_eq_zero_iff`: $L_2$
  additive-superposition pairing cost (Eq. (20), Fig. 3(b)) over three sub-slots, proving unique
  identification of the collided sub-slot.
* `completeOverlap_same_support`: complete-overlap support recovery (Fig. 3(c), Eq. (15)) for two
  colliding $K=2$ users sharing the same two sub-slots.
* `stackComplexVec`, `stackComplexMat`, `complex_sqNorm_sub_mulVec_eq_real`,
  `real_sqNorm_sub_mulVec_expand`, `real_ls_eq_homog_add_const`: real stacking of the complex
  BPSK detection problem (Eq. (21)) and quadratic objective expansion.
* `IsSignVec`, `bqpAugMatrix`, `bqpAugMatrix_isSymm`, `bqpAug_quadForm_eq`,
  `bqp_inhomog_eq_homog_inf`: BQP homogenization via a slack variable $c \in \{+1, -1\}$ (Eq. (22))
  and exact minimum equivalence.
* `quadForm_eq_trace_vecMulVec`, `IsSDPRelaxationFeasible`, `vecMulVec_isSDPRelaxationFeasible`,
  `rankOne_psd_unitDiag_iff`, `sdr_le_bqp_min`, `sdr_le_bqp_sInf`, `realSign`, `realSignVec`,
  `gaussian_randomization_sign_feasible`, `gaussian_randomization_bqp_bounds`,
  `gaussian_randomization_best_candidate`: matrix trace lifting (Eq. (23)), equivalence between
  rank-1 unit-diagonal PSD matrices and `c cᵀ` (Eq. (24)), SDR lower bound (Eq. (25)), and sign
  projection feasibility and candidate selection for Gaussian randomization (Eqs. (26)–(27)).

## Source correspondence

* Section IV, Sections IV-A and IV-B, Eqs. (19)–(27), and Fig. 3 (a)–(c) of `arXiv:2505.01728v1`.
* Note that the text below Eq. (21) writes `g_{n_s} ∈ ℝ^{2M}` (omitting the column dimension
  `× N_a^{n_s}`) and Eqs. (23)–(25) write `1 ≤ n ≤ N_a^{n_s}` for the unit-diagonal constraint of
  the `(N_a^{n_s} + 1) × (N_a^{n_s} + 1)` lifted matrix `C`; full unit diagonal `∀ i, C i i = 1`
  over `Fin N ⊕ Unit` is enforced here and required for the rank-1 equivalence in Eq. (24).
-/

public section

namespace Papers.arxiv_2505_01728

open scoped Matrix

/-! ### Section IV-A: CS Pilot Collision Resolution ($K = 2$, Eqs. (20)–(20b), Fig. 3) -/

/-- Pairing cost for the no-overlap CS pilot collision regime with $K = 2$ over four distinct
sub-slots (Eq. (20), Fig. 3(a)):
`hammingDist (c (σ 0)) (c (σ 1)) + hammingDist (c (σ 2)) (c (σ 3))`. -/
def noOverlapPairingCost {L : ℕ} (c : Fin 4 → Fin L → Fin 2)
    (σ : Equiv.Perm (Fin 4)) : ℕ :=
  hammingDist (c (σ 0)) (c (σ 1)) + hammingDist (c (σ 2)) (c (σ 3))

theorem noOverlapPairingCost_def {L : ℕ} (c : Fin 4 → Fin L → Fin 2)
    (σ : Equiv.Perm (Fin 4)) :
    noOverlapPairingCost c σ =
      hammingDist (c (σ 0)) (c (σ 1)) + hammingDist (c (σ 2)) (c (σ 3)) := by rfl

/-- The no-overlap pairing cost is always nonnegative. -/
theorem noOverlapPairingCost_nonneg {L : ℕ} (c : Fin 4 → Fin L → Fin 2)
    (σ : Equiv.Perm (Fin 4)) : 0 ≤ noOverlapPairingCost c σ :=
  Nat.zero_le _

/-- Under exact recovery of the two users' distinct codewords `c1` on sub-slots `{0, 1}` and `c2`
on sub-slots `{2, 3}`, the identity permutation achieves zero pairing cost (Eq. (20)). -/
theorem noOverlapPairingCost_true_pairing_eq_zero {L : ℕ}
    {c : Fin 4 → Fin L → Fin 2} {c1 c2 : Fin L → Fin 2}
    (h0 : c 0 = c1) (h1 : c 1 = c1) (h2 : c 2 = c2) (h3 : c 3 = c2) :
    noOverlapPairingCost c (Equiv.refl (Fin 4)) = 0 := by
  simp [noOverlapPairingCost_def, h0, h1, h2, h3]

/-- Any cross-pairing permutation `σ` matching one sub-slot from `{0, 1}` with one from `{2, 3}`
incurs pairing cost at least `2` whenever `c1 ≠ c2`, so the true pairing strictly minimizes
Eq. (20). -/
theorem noOverlapPairingCost_cross_pairing_pos {L : ℕ}
    {c : Fin 4 → Fin L → Fin 2} {c1 c2 : Fin L → Fin 2}
    (h0 : c 0 = c1) (h1 : c 1 = c1) (h2 : c 2 = c2) (h3 : c 3 = c2)
    (hne : c1 ≠ c2) (σ : Equiv.Perm (Fin 4))
    (hcross :
      (((σ 0 = 0 ∨ σ 0 = 1) ∧ (σ 1 = 2 ∨ σ 1 = 3)) ∨
        ((σ 0 = 2 ∨ σ 0 = 3) ∧ (σ 1 = 0 ∨ σ 1 = 1))) ∧
      (((σ 2 = 0 ∨ σ 2 = 1) ∧ (σ 3 = 2 ∨ σ 3 = 3)) ∨
        ((σ 2 = 2 ∨ σ 2 = 3) ∧ (σ 3 = 0 ∨ σ 3 = 1)))) :
    2 ≤ noOverlapPairingCost c σ := by
  have hd12 : 1 ≤ hammingDist c1 c2 := hammingDist_pos.mpr hne
  have hd21 : 1 ≤ hammingDist c2 c1 := hammingDist_pos.mpr hne.symm
  have pair_ge : ∀ a b : Fin 4,
      (((a = 0 ∨ a = 1) ∧ (b = 2 ∨ b = 3)) ∨
        ((a = 2 ∨ a = 3) ∧ (b = 0 ∨ b = 1))) →
      1 ≤ hammingDist (c a) (c b) := by
    rintro a b (⟨ha | ha, hb | hb⟩ | ⟨ha | ha, hb | hb⟩) <;>
      simp [ha, hb, h0, h1, h2, h3, hd12, hd21]
  rw [noOverlapPairingCost_def]
  exact Nat.add_le_add (pair_ge (σ 0) (σ 1) hcross.1) (pair_ge (σ 2) (σ 3) hcross.2)

private theorem perm_fin4_ne {σ : Equiv.Perm (Fin 4)} {a b : Fin 4} (hab : a ≠ b) :
    σ a ≠ σ b := fun h ↦ hab (σ.injective h)

private theorem perm_fin4_pair {σ : Equiv.Perm (Fin 4)}
    (h : ((σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0)) ∨
         ((σ 0 = 2 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 2))) :
    (((σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0)) ∧
      ((σ 2 = 2 ∧ σ 3 = 3) ∨ (σ 2 = 3 ∧ σ 3 = 2))) ∨
    (((σ 0 = 2 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 2)) ∧
      ((σ 2 = 0 ∧ σ 3 = 1) ∨ (σ 2 = 1 ∧ σ 3 = 0))) := by
  have h02 := perm_fin4_ne (σ := σ) (by decide : (0 : Fin 4) ≠ 2)
  have h03 := perm_fin4_ne (σ := σ) (by decide : (0 : Fin 4) ≠ 3)
  have h12 := perm_fin4_ne (σ := σ) (by decide : (1 : Fin 4) ≠ 2)
  have h13 := perm_fin4_ne (σ := σ) (by decide : (1 : Fin 4) ≠ 3)
  have h23 := perm_fin4_ne (σ := σ) (by decide : (2 : Fin 4) ≠ 3)
  rcases h with (⟨h0, h1⟩ | ⟨h0, h1⟩) | (⟨h0, h1⟩ | ⟨h0, h1⟩)
  · left; exact ⟨Or.inl ⟨h0, h1⟩, by omega⟩
  · left; exact ⟨Or.inr ⟨h0, h1⟩, by omega⟩
  · right; exact ⟨Or.inl ⟨h0, h1⟩, by omega⟩
  · right; exact ⟨Or.inr ⟨h0, h1⟩, by omega⟩

/-- Complete characterization of zero-cost pairings in Eq. (20) when `c1 ≠ c2`: a permutation
achieves cost `0` iff `{σ 0, σ 1}` equals `{0, 1}` or `{2, 3}` (same-user pairing). -/
theorem noOverlapPairingCost_eq_zero_iff {L : ℕ}
    {c : Fin 4 → Fin L → Fin 2} {c1 c2 : Fin L → Fin 2}
    (h0 : c 0 = c1) (h1 : c 1 = c1) (h2 : c 2 = c2) (h3 : c 3 = c2)
    (hne : c1 ≠ c2) (σ : Equiv.Perm (Fin 4)) :
    noOverlapPairingCost c σ = 0 ↔
      (((σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0)) ∨
        ((σ 0 = 2 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 2))) := by
  have h01 := perm_fin4_ne (σ := σ) (by decide : (0 : Fin 4) ≠ 1)
  constructor
  · intro hz
    have h12_eq : c (σ 0) = c (σ 1) :=
      hammingDist_eq_zero.mp (by rw [noOverlapPairingCost_def] at hz; omega)
    have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases hfin4 (σ 0) with h0' | h0' | h0' | h0' <;>
      rcases hfin4 (σ 1) with h1' | h1' | h1' | h1' <;>
      simp only [h0', h1', h0, h1, h2, h3] at h01 h12_eq ⊢
    all_goals first
      | exact absurd rfl h01
      | exact absurd h12_eq hne
      | exact absurd h12_eq.symm hne
      | simp only [true_or, or_true, and_self]
  · intro h
    rcases perm_fin4_pair h with
      ⟨⟨h0', h1'⟩ | ⟨h0', h1'⟩, ⟨h2', h3'⟩ | ⟨h2', h3'⟩⟩ |
      ⟨⟨h0', h1'⟩ | ⟨h0', h1'⟩, ⟨h2', h3'⟩ | ⟨h2', h3'⟩⟩ <;>
      simp [noOverlapPairingCost_def, h0', h1', h2', h3', h0, h1, h2, h3]

/-- Squared Euclidean pairing cost for the partial-overlap CS pilot collision regime with $K = 2$
over three distinct sub-slots (Eq. (20b), Fig. 3(b)). -/
def partialOverlapCost {L : ℕ} (c : Fin 3 → Fin L → ℝ) (σ : Equiv.Perm (Fin 3)) : ℝ :=
  ∑ l : Fin L, (c (σ 0) l + c (σ 1) l - c (σ 2) l) ^ 2

theorem partialOverlapCost_def {L : ℕ} (c : Fin 3 → Fin L → ℝ) (σ : Equiv.Perm (Fin 3)) :
    partialOverlapCost c σ = ∑ l : Fin L, (c (σ 0) l + c (σ 1) l - c (σ 2) l) ^ 2 := by rfl

/-- The partial-overlap cost is always nonnegative. -/
theorem partialOverlapCost_nonneg {L : ℕ} (c : Fin 3 → Fin L → ℝ)
    (σ : Equiv.Perm (Fin 3)) : 0 ≤ partialOverlapCost c σ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Under additive superposition `c 2 = c1 + c2` on the collided sub-slot `2`, the identity
ordering achieves zero partial-overlap cost (Eq. (20b)). -/
theorem partialOverlapCost_true_order_eq_zero {L : ℕ}
    {c : Fin 3 → Fin L → ℝ} {c1 c2 : Fin L → ℝ}
    (h0 : c 0 = c1) (h1 : c 1 = c2) (h2 : c 2 = c1 + c2) :
    partialOverlapCost c (Equiv.refl (Fin 3)) = 0 := by
  simp [partialOverlapCost_def, h0, h1, h2]

private theorem smul_two_ne_zero {L : ℕ} {f : Fin L → ℝ} (hf : f ≠ 0) : (2 : ℝ) • f ≠ 0 :=
  smul_ne_zero (by norm_num) hf

/-- Any permutation placing a non-collided sub-slot in the pivot position `σ 2 ≠ 2` incurs
strictly positive cost whenever `c1 ≠ 0` and `c2 ≠ 0`, uniquely identifying the collided sub-slot
`2` in Eq. (20b). -/
theorem partialOverlapCost_wrong_pivot_pos {L : ℕ}
    {c : Fin 3 → Fin L → ℝ} {c1 c2 : Fin L → ℝ}
    (h0 : c 0 = c1) (h1 : c 1 = c2) (h2 : c 2 = c1 + c2)
    (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0)
    (σ : Equiv.Perm (Fin 3)) (hpivot : σ 2 ≠ 2) :
    0 < partialOverlapCost c σ := by
  have hneq : ∀ {a b : Fin 3}, a ≠ b → σ a ≠ σ b := fun hab h ↦ hab (σ.injective h)
  have h01 := hneq (by decide : (0 : Fin 3) ≠ 1)
  have h02 := hneq (by decide : (0 : Fin 3) ≠ 2)
  have h12 := hneq (by decide : (1 : Fin 3) ≠ 2)
  have hdiff_ne : c (σ 0) + c (σ 1) - c (σ 2) ≠ 0 := by
    have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases hfin3 (σ 2) with h2' | h2' | h2'
    · rcases hfin3 (σ 0) with h0' | h0' | h0' <;> rcases hfin3 (σ 1) with h1' | h1' | h1' <;>
        first | exact absurd (h0'.trans h2'.symm) h02 | exact absurd (h1'.trans h2'.symm) h12 |
          exact absurd (h0'.trans h1'.symm) h01 |
          (rw [h0', h1', h2', h0, h1, h2];
           have heq : c2 + (c1 + c2) - c1 = (2 : ℝ) • c2 := by ext l; simp; ring
           have heq' : (c1 + c2) + c2 - c1 = (2 : ℝ) • c2 := by ext l; simp; ring
           first | (rw [heq]; exact smul_two_ne_zero hc2) |
                   (rw [heq']; exact smul_two_ne_zero hc2))
    · rcases hfin3 (σ 0) with h0' | h0' | h0' <;> rcases hfin3 (σ 1) with h1' | h1' | h1' <;>
        first | exact absurd (h0'.trans h2'.symm) h02 | exact absurd (h1'.trans h2'.symm) h12 |
          exact absurd (h0'.trans h1'.symm) h01 |
          (rw [h0', h1', h2', h0, h1, h2];
           have heq : c1 + (c1 + c2) - c2 = (2 : ℝ) • c1 := by ext l; simp; ring
           have heq' : (c1 + c2) + c1 - c2 = (2 : ℝ) • c1 := by ext l; simp; ring
           first | (rw [heq]; exact smul_two_ne_zero hc1) |
                   (rw [heq']; exact smul_two_ne_zero hc1))
    · exact absurd h2' hpivot
  obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hdiff_ne
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨l₀, Finset.mem_univ l₀, sq_pos_iff.mpr hl₀⟩

/-- Characterization of zero-cost permutations in Eq. (20b) when `c1 ≠ 0` and `c2 ≠ 0`:
`partialOverlapCost c σ = 0` holds if and only if `σ 2 = 2` (identifying the collided slot). -/
theorem partialOverlapCost_eq_zero_iff {L : ℕ}
    {c : Fin 3 → Fin L → ℝ} {c1 c2 : Fin L → ℝ}
    (h0 : c 0 = c1) (h1 : c 1 = c2) (h2 : c 2 = c1 + c2)
    (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (σ : Equiv.Perm (Fin 3)) :
    partialOverlapCost c σ = 0 ↔ σ 2 = 2 := by
  refine ⟨fun hzero ↦ by_contra fun hpivot ↦
      (partialOverlapCost_wrong_pivot_pos h0 h1 h2 hc1 hc2 σ hpivot).ne' hzero, fun h2' ↦ ?_⟩
  have hneq : ∀ {a b : Fin 3}, a ≠ b → σ a ≠ σ b := fun hab h ↦ hab (σ.injective h)
  have h01 := hneq (by decide : (0 : Fin 3) ≠ 1)
  have h02 := hneq (by decide : (0 : Fin 3) ≠ 2)
  have h12 := hneq (by decide : (1 : Fin 3) ≠ 2)
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases hfin3 (σ 0) with h0' | h0' | h0' <;> rcases hfin3 (σ 1) with h1' | h1' | h1' <;>
    first | exact absurd (h0'.trans h1'.symm) h01 | exact absurd (h0'.trans h2'.symm) h02 |
      exact absurd (h1'.trans h2'.symm) h12 |
      simp [partialOverlapCost_def, h0', h1', h2', h0, h1, h2, add_comm]

/-- Complete-overlap support recovery (Fig. 3(c), Eq. (15)): when two colliding $K=2$ users share
the exact same two-slot support `{ns₁, ns₂}` and no other active user selects `ip`, the detected
pilot support `{ns | ip ∈ U ns}` equals `{ns₁, ns₂}` with cardinality `2`. -/
theorem completeOverlap_same_support {nSlot : ℕ} {P : Type*} [DecidableEq P]
    (U : Fin nSlot → Finset P) (ip : P) (ns₁ ns₂ : Fin nSlot) (hne : ns₁ ≠ ns₂)
    (hsupp : ∀ ns, ip ∈ U ns ↔ ns = ns₁ ∨ ns = ns₂) :
    (Finset.univ.filter fun ns ↦ ip ∈ U ns) = {ns₁, ns₂} ∧
      (Finset.univ.filter fun ns ↦ ip ∈ U ns).card = 2 := by
  have heq : (Finset.univ.filter fun ns ↦ ip ∈ U ns) = {ns₁, ns₂} := by
    ext ns; simp [hsupp ns]
  exact ⟨heq, by rw [heq, Finset.card_pair hne]⟩

/-! ### Section IV-B: Complex-to-Real Stacking and BQP Homogenization (Eqs. (21)–(22)) -/

/-- Real stacking of a complex received vector `y : Fin M → ℂ` into
`[Re(y); Im(y)] : Fin M ⊕ Fin M → ℝ` (Section IV-B, Eq. (22)). -/
def stackComplexVec {M : ℕ} (y : Fin M → ℂ) : Fin M ⊕ Fin M → ℝ :=
  Sum.elim (fun m ↦ (y m).re) (fun m ↦ (y m).im)

theorem stackComplexVec_def {M : ℕ} (y : Fin M → ℂ) :
    stackComplexVec y = Sum.elim (fun m ↦ (y m).re) (fun m ↦ (y m).im) := by rfl

@[simp] theorem stackComplexVec_inl {M : ℕ} (y : Fin M → ℂ) (m : Fin M) :
    stackComplexVec y (Sum.inl m) = (y m).re := by rfl

@[simp] theorem stackComplexVec_inr {M : ℕ} (y : Fin M → ℂ) (m : Fin M) :
    stackComplexVec y (Sum.inr m) = (y m).im := by rfl

/-- Real stacking of a complex channel matrix `G : Matrix (Fin M) (Fin N) ℂ` into
`[Re(G); Im(G)] : Matrix (Fin M ⊕ Fin M) (Fin N) ℝ` (Section IV-B, Eq. (22)). -/
def stackComplexMat {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin M ⊕ Fin M) (Fin N) ℝ :=
  Matrix.of fun r n ↦ Sum.casesOn r (fun m ↦ (G m n).re) (fun m ↦ (G m n).im)

theorem stackComplexMat_def {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) :
    stackComplexMat G =
      Matrix.of fun r n ↦ Sum.casesOn r (fun m ↦ (G m n).re) (fun m ↦ (G m n).im) := by rfl

@[simp] theorem stackComplexMat_inl {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (m : Fin M)
    (n : Fin N) : stackComplexMat G (Sum.inl m) n = (G m n).re := by rfl

@[simp] theorem stackComplexMat_inr {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (m : Fin M)
    (n : Fin N) : stackComplexMat G (Sum.inr m) n = (G m n).im := by rfl

/-- Equivalence between the complex Euclidean squared error `‖y - G *ᵥ x‖₂²` (Eq. (21)) and the
real stacked squared error `‖y_real - g_real *ᵥ x‖₂²` for real antipodal vectors `x`. -/
theorem complex_sqNorm_sub_mulVec_eq_real {M N : ℕ}
    (y : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ) (x : Fin N → ℝ) :
    ∑ m : Fin M, ‖y m - (G *ᵥ (fun n ↦ (x n : ℂ))) m‖ ^ 2 =
      ∑ r : Fin M ⊕ Fin M, (stackComplexVec y r - (stackComplexMat G *ᵥ x) r) ^ 2 := by
  have hmul_re : ∀ m : Fin M,
      ((G *ᵥ (fun n ↦ (x n : ℂ))) m).re = (stackComplexMat G *ᵥ x) (Sum.inl m) := fun m ↦ by
    simp [Matrix.mulVec, dotProduct, Complex.re_sum]
  have hmul_im : ∀ m : Fin M,
      ((G *ᵥ (fun n ↦ (x n : ℂ))) m).im = (stackComplexMat G *ᵥ x) (Sum.inr m) := fun m ↦ by
    simp [Matrix.mulVec, dotProduct, Complex.im_sum]
  rw [Fintype.sum_sum_type]
  have hterm : ∀ m : Fin M, ‖y m - (G *ᵥ (fun n ↦ (x n : ℂ))) m‖ ^ 2 =
        (stackComplexVec y (Sum.inl m) - (stackComplexMat G *ᵥ x) (Sum.inl m)) ^ 2 +
        (stackComplexVec y (Sum.inr m) - (stackComplexMat G *ᵥ x) (Sum.inr m)) ^ 2 := fun m ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      hmul_re m, hmul_im m, stackComplexVec_inl, stackComplexVec_inr, sq, sq]
  simp_rw [hterm, Finset.sum_add_distrib]

/-- Expansion of the real least-squares objective into quadratic, linear, and constant terms:
`∑ r, (y r - (g *ᵥ x) r) ^ 2 = x ⬝ᵥ ((gᵀ * g) *ᵥ x) - 2 * (x ⬝ᵥ (gᵀ *ᵥ y)) + y ⬝ᵥ y`
(Eq. (22), line 1). -/
theorem real_sqNorm_sub_mulVec_expand {R N : ℕ}
    (y : Fin R → ℝ) (g : Matrix (Fin R) (Fin N) ℝ) (x : Fin N → ℝ) :
    ∑ r : Fin R, (y r - (g *ᵥ x) r) ^ 2 =
      x ⬝ᵥ ((gᵀ * g) *ᵥ x) - 2 * (x ⬝ᵥ (gᵀ *ᵥ y)) + (y ⬝ᵥ y) := by
  have hquad : (g *ᵥ x) ⬝ᵥ (g *ᵥ x) = x ⬝ᵥ ((gᵀ * g) *ᵥ x) := by
    calc (g *ᵥ x) ⬝ᵥ (g *ᵥ x) = (x ᵥ* gᵀ) ⬝ᵥ (g *ᵥ x) := by rw [Matrix.vecMul_transpose]
      _ = x ⬝ᵥ (gᵀ *ᵥ (g *ᵥ x)) := (Matrix.dotProduct_mulVec x gᵀ (g *ᵥ x)).symm
      _ = x ⬝ᵥ ((gᵀ * g) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
  have hcross : y ⬝ᵥ (g *ᵥ x) = x ⬝ᵥ (gᵀ *ᵥ y) := by
    rw [dotProduct_comm, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
  have hexp : ∑ r : Fin R, (y r - (g *ᵥ x) r) ^ 2 =
      (y ⬝ᵥ y) - 2 * (y ⬝ᵥ (g *ᵥ x)) + (g *ᵥ x) ⬝ᵥ (g *ᵥ x) := by
    have hpt : ∀ r : Fin R, (y r - (g *ᵥ x) r) ^ 2 =
        y r * y r - 2 * (y r * (g *ᵥ x) r) + (g *ᵥ x) r * (g *ᵥ x) r := fun r ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
  rw [hexp, hcross, hquad]; ring

/-- Antipodal binary vector predicate `v ∈ {+1, -1}^ι`. -/
def IsSignVec {ι : Type*} (v : ι → ℝ) : Prop :=
  ∀ i, v i = 1 ∨ v i = -1

theorem isSignVec_def {ι : Type*} (v : ι → ℝ) :
    IsSignVec v = ∀ i, v i = 1 ∨ v i = -1 := by rfl

@[simp] theorem isSignVec_iff {ι : Type*} (v : ι → ℝ) :
    IsSignVec v ↔ ∀ i, v i = 1 ∨ v i = -1 := by rfl

/-- Every coordinate of a sign vector squares to `1`. -/
theorem IsSignVec.sq_eq_one {ι : Type*} {v : ι → ℝ} (hv : IsSignVec v) (i : ι) :
    (v i) ^ 2 = 1 := by
  rcases hv i with h | h <;> rw [h] <;> norm_num

/-- Every sign vector on a nonempty index type is nonzero. -/
theorem IsSignVec.ne_zero {ι : Type*} [Nonempty ι] {v : ι → ℝ} (hv : IsSignVec v) :
    v ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  intro hz
  have hi := congrFun hz i
  simp only [Pi.zero_apply] at hi
  rcases hv i with h | h <;> linarith

/-- Homogenized BQP block matrix
`G̃ = [[A, -b], [-bᵀ, 0]] : Matrix (Fin N ⊕ Unit) (Fin N ⊕ Unit) ℝ` (Eq. (22)). -/
def bqpAugMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) :
    Matrix (Fin N ⊕ Unit) (Fin N ⊕ Unit) ℝ :=
  Matrix.fromBlocks A (Matrix.replicateCol Unit (-b)) (Matrix.replicateRow Unit (-b)) 0

theorem bqpAugMatrix_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) :
    bqpAugMatrix A b =
      Matrix.fromBlocks A (Matrix.replicateCol Unit (-b))
        (Matrix.replicateRow Unit (-b)) 0 := by rfl

@[simp] theorem bqpAugMatrix_apply₁₁ {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (i j : Fin N) : bqpAugMatrix A b (Sum.inl i) (Sum.inl j) = A i j := by rfl

@[simp] theorem bqpAugMatrix_apply₁₂ {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (i : Fin N) (u : Unit) : bqpAugMatrix A b (Sum.inl i) (Sum.inr u) = -b i := by rfl

@[simp] theorem bqpAugMatrix_apply₂₁ {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (u : Unit) (j : Fin N) : bqpAugMatrix A b (Sum.inr u) (Sum.inl j) = -b j := by rfl

@[simp] theorem bqpAugMatrix_apply₂₂ {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (u v : Unit) : bqpAugMatrix A b (Sum.inr u) (Sum.inr v) = 0 := by rfl

/-- Symmetry of `bqpAugMatrix A b` whenever `A` is symmetric. -/
theorem bqpAugMatrix_isSymm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    (b : Fin N → ℝ) : (bqpAugMatrix A b).IsSymm := by
  rw [bqpAugMatrix_def]
  refine Matrix.IsSymm.fromBlocks hA ?_ Matrix.isSymm_zero
  ext ⟨⟩ i; rfl

/-- Homogenization identity for Eq. (22): for any `cd : Fin N → ℝ` and slack sign `c` with
`c ^ 2 = 1`, setting `v = Sum.elim (c • cd) (fun _ ↦ c)` satisfies
`v ⬝ᵥ (bqpAugMatrix A b *ᵥ v) = cd ⬝ᵥ (A *ᵥ cd) - 2 * (cd ⬝ᵥ b)`. -/
theorem bqpAug_quadForm_eq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (cd : Fin N → ℝ) {c : ℝ} (hc : c ^ 2 = 1) :
    let v : Fin N ⊕ Unit → ℝ := Sum.elim (c • cd) (fun _ ↦ c)
    v ⬝ᵥ (bqpAugMatrix A b *ᵥ v) = cd ⬝ᵥ (A *ᵥ cd) - 2 * (cd ⬝ᵥ b) := by
  intro v
  have hvL : v ∘ Sum.inl = c • cd := rfl
  have hvR : v ∘ Sum.inr = fun _ ↦ c := rfl
  have hmul : bqpAugMatrix A b *ᵥ v =
      Sum.elim (c • (A *ᵥ cd) + c • (-b)) (fun _ ↦ c * ((-b) ⬝ᵥ cd)) := by
    rw [bqpAugMatrix_def, Matrix.fromBlocks_mulVec, hvL, hvR]
    congr 1
    · rw [Matrix.mulVec_smul]; congr 1; ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
    · ext ⟨⟩
      rw [Matrix.zero_mulVec, Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec_smul,
        Pi.smul_apply, smul_eq_mul]
      rfl
  rw [Matrix.dotProduct_block, hmul]
  change (c • cd) ⬝ᵥ (c • (A *ᵥ cd) + c • (-b)) +
      (fun _ : Unit ↦ c) ⬝ᵥ (fun _ : Unit ↦ c * ((-b) ⬝ᵥ cd)) =
    cd ⬝ᵥ (A *ᵥ cd) - 2 * (cd ⬝ᵥ b)
  rw [dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_neg,
    smul_dotProduct, dotProduct_pUnit, neg_dotProduct, dotProduct_comm b cd,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hsq1 : c * (c * (cd ⬝ᵥ (A *ᵥ cd))) = cd ⬝ᵥ (A *ᵥ cd) := by
    linear_combination (cd ⬝ᵥ (A *ᵥ cd)) * hc
  have hsq2 : c * -(c * (cd ⬝ᵥ b)) = -(cd ⬝ᵥ b) := by
    linear_combination (-(cd ⬝ᵥ b)) * hc
  have hsq3 : c * (c * -(cd ⬝ᵥ b)) = -(cd ⬝ᵥ b) := by
    linear_combination (-(cd ⬝ᵥ b)) * hc
  rw [hsq1, hsq2, hsq3]; ring

/-- Exact real least-squares to homogenized BQP identity for real stacked matrix `g` and
received vector `y` (Eqs. (21)–(22)):
`∑ r, (y r - (g *ᵥ cd) r) ^ 2 = v ⬝ᵥ (bqpAugMatrix (gᵀ * g) (gᵀ *ᵥ y) *ᵥ v) + y ⬝ᵥ y`. -/
theorem real_ls_eq_homog_add_const {R N : ℕ}
    (y : Fin R → ℝ) (g : Matrix (Fin R) (Fin N) ℝ) (cd : Fin N → ℝ) {c : ℝ} (hc : c ^ 2 = 1) :
    let v : Fin N ⊕ Unit → ℝ := Sum.elim (c • cd) (fun _ ↦ c)
    ∑ r : Fin R, (y r - (g *ᵥ cd) r) ^ 2 =
      v ⬝ᵥ (bqpAugMatrix (gᵀ * g) (gᵀ *ᵥ y) *ᵥ v) + (y ⬝ᵥ y) := by
  intro v
  rw [real_sqNorm_sub_mulVec_expand y g cd, bqpAug_quadForm_eq (gᵀ * g) (gᵀ *ᵥ y) cd hc]

/-- Helper: every sign vector `v : Fin N ⊕ Unit → ℝ` decomposes as
`Sum.elim (c • cd) (fun _ ↦ c)` with `c = v (Sum.inr ())` and `cd = c • (v ∘ Sum.inl)`. -/
private theorem exists_sign_decomp {N : ℕ} {v : Fin N ⊕ Unit → ℝ} (hv : IsSignVec v) :
    ∃ (cd : Fin N → ℝ) (c : ℝ), IsSignVec cd ∧ c ^ 2 = 1 ∧
      v = Sum.elim (c • cd) (fun _ ↦ c) := by
  let c : ℝ := v (Sum.inr ())
  have hc : c ^ 2 = 1 := hv.sq_eq_one (Sum.inr ())
  let cd : Fin N → ℝ := c • (v ∘ Sum.inl)
  have hcd : IsSignVec cd := fun i ↦ by
    rcases hv (Sum.inr ()) with hc1 | hc1 <;> rcases hv (Sum.inl i) with hi1 | hi1 <;>
      simp [cd, c, hc1, hi1]
  refine ⟨cd, c, hcd, hc, ?_⟩
  ext x; rcases x with i | ⟨⟩
  · simp [cd, c, ← mul_assoc, ← sq, hc]
  · simp [c]

/-- Exact equivalence between the inhomogeneous BQP minimum over `cd ∈ {+1, -1}^N` and the
homogenized BQP minimum over `v ∈ {+1, -1}^{N + 1}` (Eq. (22)). -/
theorem bqp_inhomog_eq_homog_inf {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) :
    sInf {val : ℝ | ∃ cd : Fin N → ℝ, IsSignVec cd ∧
        val = cd ⬝ᵥ (A *ᵥ cd) - 2 * (cd ⬝ᵥ b)} =
      sInf {val : ℝ | ∃ v : Fin N ⊕ Unit → ℝ, IsSignVec v ∧
        val = v ⬝ᵥ (bqpAugMatrix A b *ᵥ v)} := by
  apply congrArg sInf; ext val; constructor
  · rintro ⟨cd, hcd, rfl⟩
    let v : Fin N ⊕ Unit → ℝ := Sum.elim ((1 : ℝ) • cd) (fun _ ↦ (1 : ℝ))
    have hv : IsSignVec v := fun x ↦ by
      rcases x with i | ⟨⟩
      · simpa [v] using hcd i
      · simp [v]
    exact ⟨v, hv, (bqpAug_quadForm_eq A b cd (c := 1) (one_pow 2)).symm⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨cd, c, hcd, hc, rfl⟩ := exists_sign_decomp hv
    exact ⟨cd, hcd, bqpAug_quadForm_eq A b cd hc⟩

/-! ### Section IV-B: Matrix Lifting, Rank-1 PSD Equivalence & SDR Lower Bound (Eqs. (23)–(27)) -/

/-- Matrix lifting identity (Eq. (23)): `vᵀ G̃ v = Tr(G̃ v vᵀ)`. -/
theorem quadForm_eq_trace_vecMulVec {ι : Type*} [Fintype ι]
    (Gtilde : Matrix ι ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (Gtilde *ᵥ v) = Matrix.trace (Gtilde * Matrix.vecMulVec v v) := by
  rw [dotProduct_comm, ← Matrix.trace_vecMulVec (Gtilde *ᵥ v) v, Matrix.mul_vecMulVec]

/-- Feasibility predicate for the semi-definite relaxation (Eq. (25) with full unit diagonal):
`C` is positive semidefinite and satisfies `C i i = 1` for every `i`. -/
def IsSDPRelaxationFeasible {ι : Type*} (C : Matrix ι ι ℝ) : Prop :=
  C.PosSemidef ∧ ∀ i, C i i = 1

theorem isSDPRelaxationFeasible_def {ι : Type*} (C : Matrix ι ι ℝ) :
    IsSDPRelaxationFeasible C = (C.PosSemidef ∧ ∀ i, C i i = 1) := by rfl

@[simp] theorem isSDPRelaxationFeasible_iff {ι : Type*} (C : Matrix ι ι ℝ) :
    IsSDPRelaxationFeasible C ↔ C.PosSemidef ∧ ∀ i, C i i = 1 := by rfl

/-- Every sign-vector outer product `v vᵀ` (`v ∈ {+1, -1}^ι`) is SDR-feasible (Eq. (23)/(25)). -/
theorem vecMulVec_isSDPRelaxationFeasible {ι : Type*} [Finite ι]
    {v : ι → ℝ} (hv : IsSignVec v) :
    IsSDPRelaxationFeasible (Matrix.vecMulVec v v) := by
  refine ⟨?_, fun i ↦ ?_⟩
  · simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v
  · rw [Matrix.vecMulVec_apply, ← sq]; exact hv.sq_eq_one i

/-- Helper: a real positive semidefinite matrix of rank `1` factors as `vecMulVec w w`. -/
private theorem posSemidef_rank_one_exists_vecMulVec {ι : Type*} [Fintype ι]
    {C : Matrix ι ι ℝ} (hpsd : C.PosSemidef) (hrank : C.rank = 1) :
    ∃ w : ι → ℝ, C = Matrix.vecMulVec w w := by
  classical
  have hC : C.IsHermitian := hpsd.isHermitian
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, hC.eigenvalues i₀ ≠ 0 := by
    by_contra! hall
    have hcard : C.rank = Fintype.card {i : ι // hC.eigenvalues i ≠ 0} :=
      hC.rank_eq_card_non_zero_eigs
    have : IsEmpty {i : ι // hC.eigenvalues i ≠ 0} := ⟨fun ⟨i, hi⟩ ↦ hi (hall i)⟩
    rw [Fintype.card_eq_zero] at hcard; omega
  have huniq : ∀ j : ι, j ≠ i₀ → hC.eigenvalues j = 0 := fun j hj ↦ by_contra fun hj0 ↦ by
    let f : Fin 2 → {i : ι // hC.eigenvalues i ≠ 0} :=
      fun k ↦ if k = 0 then ⟨i₀, hi₀⟩ else ⟨j, hj0⟩
    have hf : Function.Injective f := fun a b hab ↦ by
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
        rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> try rfl
      · have hv := congrArg Subtype.val hab
        simp only [Fin.isValue, one_ne_zero, ↓reduceIte, f] at hv
        exact absurd hv.symm hj
      · have hv := congrArg Subtype.val hab
        simp only [Fin.isValue, one_ne_zero, ↓reduceIte, f] at hv
        exact absurd hv hj
    have hcard : 2 ≤ C.rank := by
      simpa [hC.rank_eq_card_non_zero_eigs] using Fintype.card_le_of_injective f hf
    omega
  let s : ℝ := Real.sqrt (hC.eigenvalues i₀)
  let U : Matrix ι ι ℝ := hC.eigenvectorUnitary
  refine ⟨fun i ↦ s * U i i₀, ?_⟩
  ext i j
  rw [hC.apply_eq_sum_eigenvalues i j,
    Finset.sum_eq_single i₀ (fun k _ hk ↦ by simp [huniq k hk])
      (fun hi₀' ↦ (hi₀' (Finset.mem_univ i₀)).elim),
    Matrix.vecMulVec_apply]
  have hsq : s * s = hC.eigenvalues i₀ := Real.mul_self_sqrt (hpsd.eigenvalues_nonneg i₀)
  simp only [U, star_trivial, RCLike.ofReal_real_eq_id, id_eq, ← hsq]
  ring

/-- Rank-1 PSD unit-diagonal characterization (Eq. (24)): for a nonempty index set `ι` and real
matrix `C`, `C` is SDR-feasible of rank `1` if and only if `C = v vᵀ` for some
`v ∈ {+1, -1}^ι`. -/
theorem rankOne_psd_unitDiag_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (C : Matrix ι ι ℝ) :
    (IsSDPRelaxationFeasible C ∧ C.rank = 1) ↔
      ∃ v : ι → ℝ, IsSignVec v ∧ C = Matrix.vecMulVec v v := by
  classical
  constructor
  · rintro ⟨⟨hpsd, hdiag⟩, hrank⟩
    obtain ⟨w, rfl⟩ := posSemidef_rank_one_exists_vecMulVec hpsd hrank
    refine ⟨w, fun i ↦ sq_eq_one_iff.mp ?_, rfl⟩
    simpa [Matrix.vecMulVec_apply, sq] using hdiag i
  · rintro ⟨v, hv, rfl⟩
    refine ⟨vecMulVec_isSDPRelaxationFeasible hv, ?_⟩
    have hle : (Matrix.vecMulVec v v).rank ≤ 1 := Matrix.rank_vecMulVec_le v v
    have hpos : 0 < (Matrix.vecMulVec v v).rank := by
      by_contra h0
      have hr0 : (Matrix.vecMulVec v v).rank = 0 := by omega
      rw [Matrix.rank, Submodule.finrank_eq_zero] at hr0
      obtain ⟨i⟩ := ‹Nonempty ι›
      have hmem := LinearMap.mem_range_self (Matrix.vecMulVec v v).mulVecLin (Pi.single i 1)
      rw [hr0, Submodule.mem_bot] at hmem
      have hii := congrFun hmem i
      simp [Matrix.vecMulVec_apply] at hii
      have hsq : v i ^ 2 = 1 := hv.sq_eq_one i
      nlinarith
    omega

/-- Helper: every SDR-feasible matrix has bounded-below trace objective against any matrix
`Gtilde`, since `C.PosSemidef` and `C i i = 1` imply `|C i j| ≤ 1` for all `i, j`. -/
private theorem isSDPRelaxationFeasible_bddBelow {ι : Type*} [Fintype ι]
    (Gtilde : Matrix ι ι ℝ) :
    BddBelow {val : ℝ | ∃ C : Matrix ι ι ℝ,
      IsSDPRelaxationFeasible C ∧ val = Matrix.trace (Gtilde * C)} := by
  classical
  have hentry : ∀ C : Matrix ι ι ℝ, IsSDPRelaxationFeasible C → ∀ i j : ι, |C i j| ≤ 1 := by
    intro C ⟨hpsd, hdiag⟩ i j
    have hquad : ∀ a b : ℝ, 0 ≤ a ^ 2 * C i i + 2 * a * b * C i j + b ^ 2 * C j j := fun a b ↦ by
      let x : ι → ℝ := a • Pi.single i 1 + b • Pi.single j 1
      have hx := hpsd.dotProduct_mulVec_nonneg x
      have hsymm : C j i = C i j := hpsd.isHermitian.isSymm.apply i j
      simp only [star_trivial, x, add_dotProduct, smul_dotProduct, Matrix.mulVec_add,
        Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
        Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply, hsymm] at hx
      linarith
    have hp := hquad 1 1; have hm := hquad 1 (-1)
    rw [hdiag i, hdiag j] at hp hm
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨-(∑ i : ι, ∑ j : ι, |Gtilde j i|), ?_⟩
  rintro val ⟨C, hC, rfl⟩
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j ↦ |Gtilde j i|),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ ↦ neg_le_of_abs_le ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hentry C hC j i)

/-- SDR optimal lower bound (Eq. (25)): the SDP relaxation infimum is less than or equal to the
quadratic objective `vᵀ G̃ v` of every binary sign vector `v ∈ {+1, -1}^ι`. -/
theorem sdr_le_bqp_min {ι : Type*} [Fintype ι]
    (Gtilde : Matrix ι ι ℝ) {v : ι → ℝ} (hv : IsSignVec v) :
    sInf {val : ℝ | ∃ C : Matrix ι ι ℝ,
        IsSDPRelaxationFeasible C ∧ val = Matrix.trace (Gtilde * C)} ≤
      v ⬝ᵥ (Gtilde *ᵥ v) := by
  rw [quadForm_eq_trace_vecMulVec]
  exact csInf_le (isSDPRelaxationFeasible_bddBelow Gtilde)
    ⟨Matrix.vecMulVec v v, vecMulVec_isSDPRelaxationFeasible hv, rfl⟩

/-- The SDR relaxation optimum lower-bounds the homogenized BQP optimum (Eqs. (24)–(25)). -/
theorem sdr_le_bqp_sInf {ι : Type*} [Fintype ι] (Gtilde : Matrix ι ι ℝ) :
    sInf {val : ℝ | ∃ C : Matrix ι ι ℝ,
        IsSDPRelaxationFeasible C ∧ val = Matrix.trace (Gtilde * C)} ≤
      sInf {val : ℝ | ∃ v : ι → ℝ, IsSignVec v ∧ val = v ⬝ᵥ (Gtilde *ᵥ v)} :=
  le_csInf ⟨_, fun _ ↦ 1, fun _ ↦ Or.inl rfl, rfl⟩ fun _ ⟨_, hv, h⟩ ↦
    h ▸ sdr_le_bqp_min Gtilde hv

/-- Elementwise sign projection `sgn(x) = 1` for `0 ≤ x` and `-1` for `x < 0` (Eq. (26)). -/
noncomputable def realSign (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else -1

theorem realSign_def (x : ℝ) : realSign x = if 0 ≤ x then 1 else -1 := by rfl

theorem realSign_of_nonneg {x : ℝ} (hx : 0 ≤ x) : realSign x = 1 :=
  (realSign_def x).trans (ite_eq_left_iff.mpr fun h ↦ (h hx).elim)

theorem realSign_of_neg {x : ℝ} (hx : x < 0) : realSign x = -1 :=
  (realSign_def x).trans (ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hx h).elim)

/-- Sign-projected vector `sgn(w)` for Gaussian randomization candidate selection
(Eqs. (26)–(27)). -/
noncomputable def realSignVec {ι : Type*} (w : ι → ℝ) : ι → ℝ :=
  fun i ↦ realSign (w i)

theorem realSignVec_def {ι : Type*} (w : ι → ℝ) :
    realSignVec w = fun i ↦ realSign (w i) := by rfl

@[simp]
theorem realSignVec_apply {ι : Type*} (w : ι → ℝ) (i : ι) :
    realSignVec w i = realSign (w i) := by rfl

/-- Every Gaussian randomization sign vector `sgn(w)` is a valid binary sign vector (Eq. (26)). -/
theorem gaussian_randomization_sign_feasible {ι : Type*} (w : ι → ℝ) :
    IsSignVec (realSignVec w) := by
  intro i; rw [realSignVec_apply, realSign_def]; split_ifs <;> simp

/-- Every Gaussian randomization candidate `sgn(w)` yields an upper bound on the BQP minimum and
an objective at least the SDR lower bound (Eqs. (25)–(27)). -/
theorem gaussian_randomization_bqp_bounds {ι : Type*} [Fintype ι]
    (Gtilde : Matrix ι ι ℝ) (w : ι → ℝ) :
    sInf {val : ℝ | ∃ C : Matrix ι ι ℝ,
        IsSDPRelaxationFeasible C ∧ val = Matrix.trace (Gtilde * C)} ≤
      (realSignVec w) ⬝ᵥ (Gtilde *ᵥ (realSignVec w)) ∧
    sInf {val : ℝ | ∃ v : ι → ℝ, IsSignVec v ∧ val = v ⬝ᵥ (Gtilde *ᵥ v)} ≤
      (realSignVec w) ⬝ᵥ (Gtilde *ᵥ (realSignVec w)) := by
  have hw := gaussian_randomization_sign_feasible w
  refine ⟨sdr_le_bqp_min Gtilde hw, csInf_le ?_ ⟨realSignVec w, hw, rfl⟩⟩
  refine (isSDPRelaxationFeasible_bddBelow Gtilde).mono ?_
  rintro val ⟨v, hv, rfl⟩
  exact ⟨Matrix.vecMulVec v v, vecMulVec_isSDPRelaxationFeasible hv,
    quadForm_eq_trace_vecMulVec Gtilde v⟩

/-- Best-candidate selection across `K` Gaussian randomization draws (Eq. (27), with `K = 150`
in the paper): whenever `K ≠ 0`, there exists `k⋆ : Fin K` whose sign-projected vector
`realSignVec (w k⋆)` minimizes the quadratic objective across all `K` candidates and stays
sandwiched above both the SDR and BQP optima. -/
theorem gaussian_randomization_best_candidate {K : ℕ} [NeZero K] {ι : Type*} [Fintype ι]
    (Gtilde : Matrix ι ι ℝ) (w : Fin K → ι → ℝ) :
    ∃ kStar : Fin K,
      IsSignVec (realSignVec (w kStar)) ∧
      (∀ k : Fin K,
        (realSignVec (w kStar)) ⬝ᵥ (Gtilde *ᵥ (realSignVec (w kStar))) ≤
          (realSignVec (w k)) ⬝ᵥ (Gtilde *ᵥ (realSignVec (w k)))) ∧
      sInf {val : ℝ | ∃ C : Matrix ι ι ℝ,
          IsSDPRelaxationFeasible C ∧ val = Matrix.trace (Gtilde * C)} ≤
        (realSignVec (w kStar)) ⬝ᵥ (Gtilde *ᵥ (realSignVec (w kStar))) ∧
      sInf {val : ℝ | ∃ v : ι → ℝ, IsSignVec v ∧ val = v ⬝ᵥ (Gtilde *ᵥ v)} ≤
        (realSignVec (w kStar)) ⬝ᵥ (Gtilde *ᵥ (realSignVec (w kStar))) := by
  let obj : Fin K → ℝ := fun k ↦ (realSignVec (w k)) ⬝ᵥ (Gtilde *ᵥ (realSignVec (w k)))
  obtain ⟨kStar, _, hkStar⟩ := Finset.exists_min_image Finset.univ obj Finset.univ_nonempty
  obtain ⟨hsdr, hbqp⟩ := gaussian_randomization_bqp_bounds Gtilde (w kStar)
  exact ⟨kStar, gaussian_randomization_sign_feasible (w kStar),
    fun k ↦ hkStar k (Finset.mem_univ k), hsdr, hbqp⟩

end Papers.arxiv_2505_01728
