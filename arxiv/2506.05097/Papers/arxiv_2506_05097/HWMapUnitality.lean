module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Patra, Bihalan Bhattacharya, "A
   study on Heisenberg-Weyl linear maps", arXiv:2506.05097 (v1),
   https://arxiv.org/abs/2506.05097. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05097.MUBChannels

/-!
# Heisenberg-Weyl Unitality, Commuting Paired Maps, and Channel Definitions

Formalizes Section 4.0 (Proposition 4.1, Remark 4.1, Eq. `\label{product}`, and Theorem 4.1)
and Section 4.1 channel definitions (`\label{GP1}`–`\label{GP}`, lines 802–823) of
`arXiv:2506.05097v1`, and re-exports the Section 2 mutually unbiased basis channel machinery
from `Papers.arxiv_2506_05097.MUBChannels`.

## Main declarations

* `Papers.arxiv_2506_05097.hwObservable_sq_eq_one_of_dvd_two_mul`,
  `Papers.arxiv_2506_05097.isUnitalMap_hwMap_of_sum_eq_one`,
  `Papers.arxiv_2506_05097.isUnitalMap_hwMap`: Proposition 4.1 (`\label{unital}`).
* `Papers.arxiv_2506_05097.hwObservable_four_sq`,
  `Papers.arxiv_2506_05097.hwObservable_fin_four_sq`,
  `Papers.arxiv_2506_05097.hwMap_fin_four_one`,
  `Papers.arxiv_2506_05097.isUnitalMap_hwMap_fin_four_iff`,
  `Papers.arxiv_2506_05097.isUnitalMap_hwMap_fin_four_iff_zero_eq`,
  `Papers.arxiv_2506_05097.exists_unital_hwMap_fin_four_not_symm`: Remark 4.1 ($d = 4$).
* `Papers.arxiv_2506_05097.displacementOp_sandwich_comm`,
  `Papers.arxiv_2506_05097.displacementOp_conj_comm`,
  `Papers.arxiv_2506_05097.pairedHWMap_comm`,
  `Papers.arxiv_2506_05097.pairedHWMap_comm_apply`: Eq. `\label{product}` and Theorem 4.1.
* `Papers.arxiv_2506_05097.hwDirectionPair`,
  `Papers.arxiv_2506_05097.hwPinchingMap`,
  `Papers.arxiv_2506_05097.hwDirectionMap`,
  `Papers.arxiv_2506_05097.hwDirectionMap_eq_smul_hwPinchingMap_sub_id`,
  `Papers.arxiv_2506_05097.hwGeneralizedPauliChannel`,
  `Papers.arxiv_2506_05097.isQuantumChannel_normalized_hwDirectionMap`,
  `Papers.arxiv_2506_05097.isQuantumChannel_hwGeneralizedPauliChannel`: Section 4.1 channels.

## Source correspondence

* `HW_observables.tex` (`arXiv:2506.05097v1`), Section 4.0
  (lines 464–643) and Section 4.1 (lines 802–823).
-/

public section

namespace Papers.arxiv_2506_05097

open scoped Matrix ComplexOrder

/-! ### Proposition 4.1: Unitality of Heisenberg-Weyl linear maps -/

/-- Half-period observables ($d \mid 2 k$ and $d \mid 2 l$, such as $(0, d/2)$, $(d/2, 0)$, and
$(d/2, d/2)$ for even $d$, Section 4 line 488) satisfy $Q_{k,l}^2 = I$. -/
theorem hwObservable_sq_eq_one_of_dvd_two_mul (d : ℕ) [NeZero d] {χ : ℂ} (hχ : IsHWPhase χ)
    {k l : ℤ} (hk : (d : ℤ) ∣ 2 * k) (hl : (d : ℤ) ∣ 2 * l) :
    hwObservable d χ k l ^ 2 = 1 := by
  have hcongr : hwObservable d χ (-k) (-l) ^ 2 = hwObservable d χ k l ^ 2 := by
    apply hwObservable_sq_congr d χ
    · rcases hk with ⟨a, ha⟩; exact ⟨-a, by linarith⟩
    · rcases hl with ⟨b, hb⟩; exact ⟨-b, by linarith⟩
  have hsum := hwObservable_sq_add_neg_sq d hχ k l
  rw [hcongr, ← two_smul ℂ] at hsum
  exact smul_right_injective (Matrix (Fin d) (Fin d) ℂ) two_ne_zero hsum

private def modNeg {d : ℕ} [NeZero d] (a : Fin d) : Fin d :=
  ⟨(d - a.val) % d, Nat.mod_lt _ (NeZero.pos d)⟩

private lemma modNeg_modNeg {d : ℕ} [NeZero d] (a : Fin d) : modNeg (modNeg a) = a := by
  apply Fin.ext; simp only [modNeg]
  by_cases ha : a.val = 0
  · simp [ha]
  · rw [Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos d) (Nat.pos_of_ne_zero ha)),
      Nat.sub_sub_self a.isLt.le, Nat.mod_eq_of_lt a.isLt]

private def modNegEquiv (d : ℕ) [NeZero d] : Fin d ≃ Fin d :=
  ⟨modNeg, modNeg, modNeg_modNeg, modNeg_modNeg⟩

private lemma add_modNeg_mod {d : ℕ} [NeZero d] (a : Fin d) :
    (a.val + (modNeg a).val) % d = 0 := by
  simp only [modNeg]
  by_cases ha : a.val = 0
  · simp [ha]
  · rw [Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos d) (Nat.pos_of_ne_zero ha)),
      Nat.add_sub_of_le a.isLt.le, Nat.mod_self]

private lemma dvd_modNeg_sub_neg {d : ℕ} [NeZero d] (a : Fin d) :
    (d : ℤ) ∣ ((modNeg a).val : ℤ) - -(a.val : ℤ) := by
  rcases Nat.dvd_of_mod_eq_zero (add_modNeg_mod a) with ⟨q, hq⟩
  have hcast : ((a.val : ℤ) + (modNeg a).val) = (d : ℤ) * q := by exact_mod_cast hq
  exact ⟨q, by linarith⟩

/-- **Proposition 4.1** (sum-to-one form, `\label{unital}`, lines 471–491 of
`arXiv:2506.05097v1`): if $p_{k_1, l_1} = p_{k_2, l_2}$ whenever $k_1 + k_2 \equiv 0 \pmod d$ and
$l_1 + l_2 \equiv 0 \pmod d$, and $\sum_{k,l} p_{k,l} = 1$, then the Heisenberg-Weyl linear map
$\Lambda$ is unital. -/
theorem isUnitalMap_hwMap_of_sum_eq_one (d : ℕ) [NeZero d] {χ : ℂ} (hχ : IsHWPhase χ)
    {p : Fin d → Fin d → ℝ}
    (hp_symm : ∀ k₁ l₁ k₂ l₂ : Fin d,
      (k₁.val + k₂.val) % d = 0 → (l₁.val + l₂.val) % d = 0 → p k₁ l₁ = p k₂ l₂)
    (hp_sum : ∑ k : Fin d, ∑ l : Fin d, p k l = 1) :
    IsUnitalMap (hwMap d χ p) := by
  rw [isUnitalMap_iff]
  have h1 : hwMap d χ p 1 =
      ∑ k : Fin d, ∑ l : Fin d, (p k l : ℂ) • (hwObservable d χ k.val l.val ^ 2) := by
    rw [hwMap_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_one, sq]
  have h2 : hwMap d χ p 1 =
      ∑ k : Fin d, ∑ l : Fin d,
        (p k l : ℂ) • (hwObservable d χ (modNeg k).val (modNeg l).val ^ 2) := by
    rw [h1]
    conv_lhs =>
      rw [← (modNegEquiv d).sum_comp]
      arg 2; ext k; rw [← (modNegEquiv d).sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [modNegEquiv, Equiv.coe_fn_mk]
    rw [← hp_symm k l (modNeg k) (modNeg l) (add_modNeg_mod k) (add_modNeg_mod l)]
  have hdouble : (2 : ℂ) • hwMap d χ p 1 = (2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [two_smul]
    conv_lhs => arg 1; rw [h1]
    conv_lhs => arg 2; rw [h2]
    rw [← Finset.sum_add_distrib]
    have hinner : ∀ k : Fin d,
        (∑ l : Fin d, (p k l : ℂ) • (hwObservable d χ k.val l.val ^ 2)) +
          (∑ l : Fin d, (p k l : ℂ) • (hwObservable d χ (modNeg k).val (modNeg l).val ^ 2)) =
          ∑ l : Fin d, (p k l : ℂ) • ((2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
      intro k; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← smul_add, hwObservable_sq_congr d χ (dvd_modNeg_sub_neg k) (dvd_modNeg_sub_neg l),
        hwObservable_sq_add_neg_sq d hχ]
    simp_rw [hinner, ← Finset.sum_smul, ← Complex.ofReal_sum, hp_sum, Complex.ofReal_one, one_smul]
  exact smul_right_injective (Matrix (Fin d) (Fin d) ℂ) two_ne_zero hdouble

/-- **Proposition 4.1** (`\label{unital}`, lines 471–491 of `arXiv:2506.05097v1`): if
$p_{k_1, l_1} = p_{k_2, l_2}$ whenever $k_1 + k_2 \equiv 0 \pmod d$ and
$l_1 + l_2 \equiv 0 \pmod d$, and $p_{0,0} = 1 - \sum_{(k,l) \neq (0,0)} p_{k,l}$, then the
Heisenberg-Weyl linear map $\Lambda$ is unital. -/
theorem isUnitalMap_hwMap (d : ℕ) [NeZero d] {χ : ℂ} (hχ : IsHWPhase χ)
    {p : Fin d → Fin d → ℝ}
    (hp_symm : ∀ k₁ l₁ k₂ l₂ : Fin d,
      (k₁.val + k₂.val) % d = 0 → (l₁.val + l₂.val) % d = 0 → p k₁ l₁ = p k₂ l₂)
    (hp_zero : p ⟨0, NeZero.pos d⟩ ⟨0, NeZero.pos d⟩ =
      1 - ∑ kl ∈ Finset.univ.erase (⟨0, NeZero.pos d⟩, ⟨0, NeZero.pos d⟩), p kl.1 kl.2) :
    IsUnitalMap (hwMap d χ p) := by
  apply isUnitalMap_hwMap_of_sum_eq_one d hχ hp_symm
  have hsplit := Finset.add_sum_erase Finset.univ (fun kl : Fin d × Fin d ↦ p kl.1 kl.2)
    (Finset.mem_univ (⟨0, NeZero.pos d⟩, ⟨0, NeZero.pos d⟩))
  rw [Fintype.sum_prod_type] at hsplit; linarith

/-! ### Remark 4.1: Exact unitality in $d = 4$ and non-necessity of modular symmetry -/

private lemma displacementOp_four_two_mul_eq_neg (k l : ℤ) :
    displacementOp 4 (2 * k) (2 * l) = displacementOp 4 (-(2 * k)) (-(2 * l)) := by
  have hk : (2 * k : ℤ) = -(2 * k) + ((4 : ℕ) : ℤ) * k := by push_cast; ring
  have hl : (2 * l : ℤ) = -(2 * l) + ((4 : ℕ) : ℤ) * l := by push_cast; ring
  have hP : (phaseUnitary 4 ^ (2 * k) : Matrix.unitaryGroup (Fin 4) ℂ) =
      phaseUnitary 4 ^ (-(2 * k)) := by
    conv_lhs => rw [hk]
    rw [zpow_add, zpow_mul, zpow_natCast, phaseUnitary_pow_self 4, one_zpow, mul_one]
  have hS : (shiftUnitary 4 ^ (2 * l) : Matrix.unitaryGroup (Fin 4) ℂ) =
      shiftUnitary 4 ^ (-(2 * l)) := by
    conv_lhs => rw [hl]
    rw [zpow_add, zpow_mul, zpow_natCast, shiftUnitary_pow_self 4, one_zpow, mul_one]
  rw [displacementOp_def, displacementOp_def, hP, hS]; congr 2; push_cast; ring

/-- In dimension $d = 4$, every Heisenberg-Weyl observable squares to the identity:
$Q_{k,l}^2 = I$ for all $k, l \in \mathbb{Z}$ (Remark 4.1, lines 496–502). -/
theorem hwObservable_four_sq {χ : ℂ} (hχ : IsHWPhase χ) (k l : ℤ) :
    hwObservable 4 χ k l ^ 2 = 1 := by
  rw [hwObservable_sq 4 hχ k l, displacementOp_four_two_mul_eq_neg, ← add_smul,
    hχ.sq_add_star_sq, zero_smul, zero_add]

/-- Specialization of `hwObservable_four_sq` to `Fin 4` indices. -/
theorem hwObservable_fin_four_sq {χ : ℂ} (hχ : IsHWPhase χ) (k l : Fin 4) :
    hwObservable 4 χ k.val l.val ^ 2 = 1 :=
  hwObservable_four_sq hχ k.val l.val

/-- Action of $\Lambda$ on $I$ in dimension $d = 4$:
$\Lambda(I) = (\sum_{k,l=0}^3 p_{k,l}) I$ (Section 4, line 502). -/
theorem hwMap_fin_four_one {χ : ℂ} (hχ : IsHWPhase χ) (p : Fin 4 → Fin 4 → ℝ) :
    hwMap 4 χ p 1 = ((∑ k : Fin 4, ∑ l : Fin 4, p k l : ℝ) : ℂ) • 1 := by
  rw [hwMap_apply]
  have hterm : ∀ k l : Fin 4,
      hwObservable 4 χ k.val l.val * 1 * hwObservable 4 χ k.val l.val = 1 := fun k l ↦ by
    rw [mul_one, ← sq, hwObservable_fin_four_sq hχ]
  simp_rw [hterm, ← Finset.sum_smul, ← Complex.ofReal_sum]

/-- Necessary and sufficient condition for unitality of $\Lambda$ in $d = 4$ (Remark 4.1,
line 504): $\Lambda$ is unital if and only if $\sum_{k,l=0}^3 p_{k,l} = 1$. -/
theorem isUnitalMap_hwMap_fin_four_iff {χ : ℂ} (hχ : IsHWPhase χ) (p : Fin 4 → Fin 4 → ℝ) :
    IsUnitalMap (hwMap 4 χ p) ↔ ∑ k : Fin 4, ∑ l : Fin 4, p k l = 1 := by
  rw [isUnitalMap_iff, hwMap_fin_four_one hχ]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Complex.ofReal_one, one_smul]⟩
  have h00 := congr_fun₂ h 0 0
  simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at h00
  exact_mod_cast h00

/-- Equivalent $p_{0,0}$ formulation of Remark 4.1 (line 504). -/
theorem isUnitalMap_hwMap_fin_four_iff_zero_eq {χ : ℂ} (hχ : IsHWPhase χ)
    (p : Fin 4 → Fin 4 → ℝ) :
    IsUnitalMap (hwMap 4 χ p) ↔
      p 0 0 = 1 - ∑ kl ∈ Finset.univ.erase ((0 : Fin 4), (0 : Fin 4)), p kl.1 kl.2 := by
  rw [isUnitalMap_hwMap_fin_four_iff hχ]
  have hsplit := Finset.add_sum_erase Finset.univ (fun kl : Fin 4 × Fin 4 ↦ p kl.1 kl.2)
    (Finset.mem_univ ((0 : Fin 4), (0 : Fin 4)))
  rw [Fintype.sum_prod_type] at hsplit
  constructor <;> intro h <;> linarith

/-- Explicit $d = 4$ witness confirming Remark 4.1 (lines 494–505): Proposition 4.1's modular
symmetry hypothesis is sufficient for unitality of $\Lambda$, not necessary. -/
theorem exists_unital_hwMap_fin_four_not_symm {χ : ℂ} (hχ : IsHWPhase χ) :
    ∃ p : Fin 4 → Fin 4 → ℝ,
      IsUnitalMap (hwMap 4 χ p) ∧
        p 0 0 = 1 - ∑ kl ∈ Finset.univ.erase ((0 : Fin 4), (0 : Fin 4)), p kl.1 kl.2 ∧
        ¬ (∀ k₁ l₁ k₂ l₂ : Fin 4,
            (k₁.val + k₂.val) % 4 = 0 → (l₁.val + l₂.val) % 4 = 0 → p k₁ l₁ = p k₂ l₂) := by
  let p : Fin 4 → Fin 4 → ℝ := fun k l ↦ if k = 0 ∧ l = 1 then 1 else 0
  have hsum : ∑ k : Fin 4, ∑ l : Fin 4, p k l = 1 := by simp only [Fin.sum_univ_four, p]; norm_num
  have hunital : IsUnitalMap (hwMap 4 χ p) := (isUnitalMap_hwMap_fin_four_iff hχ p).mpr hsum
  refine ⟨p, hunital, (isUnitalMap_hwMap_fin_four_iff_zero_eq hχ p).mp hunital, fun hsymm ↦ ?_⟩
  have h01_03 := hsymm 0 1 0 3 (by decide) (by decide)
  norm_num [p] at h01_03

/-! ### Theorem 4.1: Commutativity of symmetric paired Heisenberg-Weyl maps -/

/-- Displacement sandwich commutation identity (Eq. `\label{product}`, lines 607–616 of
`arXiv:2506.05097v1`):
$D_{k,l} D_{k',l'} Y D_{k',l'} D_{k,l} = D_{k',l'} D_{k,l} Y D_{k,l} D_{k',l'}$. -/
theorem displacementOp_sandwich_comm (d : ℕ) [NeZero d] (k l k' l' : ℤ)
    (Y : Matrix (Fin d) (Fin d) ℂ) :
    displacementOp d k l * displacementOp d k' l' * Y *
        displacementOp d k' l' * displacementOp d k l =
      displacementOp d k' l' * displacementOp d k l * Y *
        displacementOp d k l * displacementOp d k' l' := by
  have hassoc (A B C D : Matrix (Fin d) (Fin d) ℂ) :
      A * B * Y * C * D = (A * B) * Y * (C * D) := by simp only [mul_assoc]
  rw [hassoc, hassoc, displacementOp_mul d k l k' l', displacementOp_mul d k' l' k l,
    add_comm k' k, add_comm l' l]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; rw [mul_comm]

private lemma displacementOp_conj_mul (d : ℕ) [NeZero d] (k l k' l' : ℤ)
    (Y : Matrix (Fin d) (Fin d) ℂ) :
    (displacementOp d k l * displacementOp d k' l') * Y *
        (displacementOp d (-k') (-l') * displacementOp d (-k) (-l)) =
      displacementOp d (k + k') (l + l') * Y * displacementOp d (-(k + k')) (-(l + l')) := by
  rw [displacementOp_mul d k l k' l', displacementOp_mul d (-k') (-l') (-k) (-l),
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.exp_add]
  have hzero : Real.pi * Complex.I * ((k : ℂ) * l' - (l : ℂ) * k') / d +
      Real.pi * Complex.I * (((-k' : ℤ) : ℂ) * (-l : ℤ) - ((-l' : ℤ) : ℂ) * (-k : ℤ)) / d = 0 := by
    push_cast; ring
  have hnk : -k' + -k = -(k + k') := by ring
  have hnl : -l' + -l = -(l + l') := by ring
  rw [hzero, Complex.exp_zero, one_smul, hnk, hnl]

/-- Unitary conjugation commutation for displacement operators:
$(D_{k,l} D_{k',l'}) Y (D_{-k',-l'} D_{-k,-l}) =
(D_{k',l'} D_{k,l}) Y (D_{-k,-l} D_{-k',-l'})$. -/
theorem displacementOp_conj_comm (d : ℕ) [NeZero d] (k l k' l' : ℤ)
    (Y : Matrix (Fin d) (Fin d) ℂ) :
    (displacementOp d k l * displacementOp d k' l') * Y *
        (displacementOp d (-k') (-l') * displacementOp d (-k) (-l)) =
      (displacementOp d k' l' * displacementOp d k l) * Y *
        (displacementOp d (-k) (-l) * displacementOp d (-k') (-l')) := by
  rw [displacementOp_conj_mul, displacementOp_conj_mul, add_comm k' k, add_comm l' l]

/-- **Theorem 4.1** (`\label{theorem1}`, lines 510–643 of `arXiv:2506.05097v1`): any two symmetric
paired Heisenberg-Weyl linear maps $\tilde{\Phi}_{k_1, l_1}$ and $\tilde{\Phi}_{k_2, l_2}$ commute
under composition. -/
theorem pairedHWMap_comm (d : ℕ) [NeZero d] {χ : ℂ} (hχ : IsHWPhase χ) (k₁ l₁ k₂ l₂ : ℤ) :
    (pairedHWMap d χ k₁ l₁).comp (pairedHWMap d χ k₂ l₂) =
      (pairedHWMap d χ k₂ l₂).comp (pairedHWMap d χ k₁ l₁) := by
  ext1 Y; simp only [LinearMap.comp_apply]
  rw [pairedHWMap_eq_displacement_sum d hχ k₁ l₁, pairedHWMap_eq_displacement_sum d hχ k₂ l₂ Y,
    pairedHWMap_eq_displacement_sum d hχ k₂ l₂, pairedHWMap_eq_displacement_sum d hχ k₁ l₁ Y]
  simp only [mul_add, add_mul]
  have assoc5 (A B C D E : Matrix (Fin d) (Fin d) ℂ) :
      A * (B * C * D) * E = (A * B) * C * (D * E) := by simp only [mul_assoc]
  simp only [assoc5]
  have h1 := displacementOp_conj_comm d k₁ l₁ k₂ l₂ Y
  have h2 := displacementOp_conj_comm d k₁ l₁ (-k₂) (-l₂) Y
  have h3 := displacementOp_conj_comm d (-k₁) (-l₁) k₂ l₂ Y
  have h4 := displacementOp_conj_comm d (-k₁) (-l₁) (-k₂) (-l₂) Y
  simp only [neg_neg] at h2 h3 h4
  rw [h1, h2, h3, h4]; abel

/-- Pointwise evaluation form of Theorem 4.1 (`pairedHWMap_comm`). -/
theorem pairedHWMap_comm_apply (d : ℕ) [NeZero d] {χ : ℂ} (hχ : IsHWPhase χ)
    (k₁ l₁ k₂ l₂ : ℤ) (Y : Matrix (Fin d) (Fin d) ℂ) :
    pairedHWMap d χ k₁ l₁ (pairedHWMap d χ k₂ l₂ Y) =
      pairedHWMap d χ k₂ l₂ (pairedHWMap d χ k₁ l₁ Y) :=
  LinearMap.congr_fun (pairedHWMap_comm d hχ k₁ l₁ k₂ l₂) Y

/-! ### Section 4.1: Heisenberg-Weyl generalized Pauli channels -/

/-- Canonical index-direction pair $(k_\alpha, l_\alpha) \in \mathbb{Z}^2$ for the $\alpha$-th
Heisenberg-Weyl commuting family ($\alpha \in \mathrm{Fin}(d + 1)$, Section 4.1 lines 804–808):
$(1, 1), \dots, (1, d-1), (1, 0), (0, 1)$. -/
def hwDirectionPair (d : ℕ) (α : Fin (d + 1)) : ℤ × ℤ :=
  if α.val < d - 1 then (1, (α.val + 1 : ℤ)) else if α.val = d - 1 then (1, 0) else (0, 1)

theorem hwDirectionPair_def (d : ℕ) (α : Fin (d + 1)) :
    hwDirectionPair d α =
      if α.val < d - 1 then (1, (α.val + 1 : ℤ))
      else if α.val = d - 1 then (1, 0) else (0, 1) := by rfl

/-- Heisenberg-Weyl pinching map $\Phi_\alpha(X) = \frac{1}{d} \sum_{n=0}^{d-1} Q_{n k_\alpha,
n l_\alpha} X Q_{n k_\alpha, n l_\alpha}$ (Section 4.1, lines 804–808). -/
noncomputable def hwPinchingMap (d : ℕ) [NeZero d] (χ : ℂ) (α : Fin (d + 1)) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun X := (1 / (d : ℂ)) • ∑ n : Fin d,
    hwObservable d χ ((n.val : ℤ) * (hwDirectionPair d α).1)
        ((n.val : ℤ) * (hwDirectionPair d α).2) * X *
      hwObservable d χ ((n.val : ℤ) * (hwDirectionPair d α).1)
        ((n.val : ℤ) * (hwDirectionPair d α).2)
  map_add' _ _ := by simp only [mul_add, add_mul, Finset.sum_add_distrib, smul_add]
  map_smul' _ _ := by
    simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

theorem hwPinchingMap_def (d : ℕ) [NeZero d] (χ : ℂ) (α : Fin (d + 1))
    (X : Matrix (Fin d) (Fin d) ℂ) :
    hwPinchingMap d χ α X = (1 / (d : ℂ)) • ∑ n : Fin d,
      hwObservable d χ ((n.val : ℤ) * (hwDirectionPair d α).1)
          ((n.val : ℤ) * (hwDirectionPair d α).2) * X *
        hwObservable d χ ((n.val : ℤ) * (hwDirectionPair d α).1)
          ((n.val : ℤ) * (hwDirectionPair d α).2) := by rfl

@[simp]
theorem hwPinchingMap_apply (d : ℕ) [NeZero d] (χ : ℂ) (α : Fin (d + 1))
    (X : Matrix (Fin d) (Fin d) ℂ) :
    hwPinchingMap d χ α X = (1 / (d : ℂ)) • ∑ n : Fin d,
      hwObservable d χ ((n.val : ℤ) * (hwDirectionPair d α).1)
          ((n.val : ℤ) * (hwDirectionPair d α).2) * X *
        hwObservable d χ ((n.val : ℤ) * (hwDirectionPair d α).1)
          ((n.val : ℤ) * (hwDirectionPair d α).2) := by rfl

/-- Heisenberg-Weyl direction map $\mathbf{U}_\alpha(X) = \sum_{n=1}^{d-1} Q_{n k_\alpha,
n l_\alpha} X Q_{n k_\alpha, n l_\alpha}$ (Eqs. `\label{GP1}`–`\label{GP3}`, lines 809–817). -/
noncomputable def hwDirectionMap (d : ℕ) [NeZero d] (χ : ℂ) (α : Fin (d + 1)) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun X := ∑ n ∈ Finset.Ico 1 d,
    hwObservable d χ ((n : ℤ) * (hwDirectionPair d α).1)
        ((n : ℤ) * (hwDirectionPair d α).2) * X *
      hwObservable d χ ((n : ℤ) * (hwDirectionPair d α).1)
        ((n : ℤ) * (hwDirectionPair d α).2)
  map_add' _ _ := by simp only [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, Finset.smul_sum]

theorem hwDirectionMap_def (d : ℕ) [NeZero d] (χ : ℂ) (α : Fin (d + 1))
    (X : Matrix (Fin d) (Fin d) ℂ) :
    hwDirectionMap d χ α X = ∑ n ∈ Finset.Ico 1 d,
      hwObservable d χ ((n : ℤ) * (hwDirectionPair d α).1)
          ((n : ℤ) * (hwDirectionPair d α).2) * X *
        hwObservable d χ ((n : ℤ) * (hwDirectionPair d α).1)
          ((n : ℤ) * (hwDirectionPair d α).2) := by rfl

@[simp]
theorem hwDirectionMap_apply (d : ℕ) [NeZero d] (χ : ℂ) (α : Fin (d + 1))
    (X : Matrix (Fin d) (Fin d) ℂ) :
    hwDirectionMap d χ α X = ∑ n ∈ Finset.Ico 1 d,
      hwObservable d χ ((n : ℤ) * (hwDirectionPair d α).1)
          ((n : ℤ) * (hwDirectionPair d α).2) * X *
        hwObservable d χ ((n : ℤ) * (hwDirectionPair d α).1)
          ((n : ℤ) * (hwDirectionPair d α).2) := by rfl

/-- Identity $\mathbf{U}_\alpha = d \Phi_\alpha - \mathcal{I}$ relating Heisenberg-Weyl direction
and pinching maps (Eqs. `\label{GP1}`–`\label{GP3}`, lines 809–817). -/
theorem hwDirectionMap_eq_smul_hwPinchingMap_sub_id (d : ℕ) [NeZero d] {χ : ℂ}
    (hχ : IsHWPhase χ) (α : Fin (d + 1)) :
    hwDirectionMap d χ α = (d : ℂ) • hwPinchingMap d χ α - LinearMap.id := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  ext1 X
  simp only [hwDirectionMap_apply, LinearMap.sub_apply, LinearMap.smul_apply, hwPinchingMap_apply,
    LinearMap.id_apply, smul_smul, mul_one_div_cancel hd, one_smul]
  set f : ℕ → Matrix (Fin d) (Fin d) ℂ := fun n ↦
    hwObservable d χ ((n : ℤ) * (hwDirectionPair d α).1)
        ((n : ℤ) * (hwDirectionPair d α).2) * X *
      hwObservable d χ ((n : ℤ) * (hwDirectionPair d α).1) ((n : ℤ) * (hwDirectionPair d α).2)
  have hrange : insert 0 (Finset.Ico 1 d) = Finset.range d := by
    ext n; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_range]
    have hpos : 0 < d := NeZero.pos d; omega
  have hf0 : f 0 = X := by simp [f, hwObservable_zero_zero d hχ]
  rw [Fin.sum_univ_eq_sum_range f d, ← hrange, Finset.sum_insert (by simp), hf0,
    add_sub_cancel_left]

/-- Heisenberg-Weyl generalized Pauli channel
$\Lambda(X) = p_0 \mathcal{I}(X) + \frac{1}{d-1} \sum_{\alpha=1}^{d+1} p_\alpha
\mathbf{U}_\alpha(X)$ (Eq. `\label{GP}`, line 820). -/
noncomputable def hwGeneralizedPauliChannel (d : ℕ) [NeZero d] (χ : ℂ)
    (p₀ : ℝ) (p : Fin (d + 1) → ℝ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  (p₀ : ℂ) • LinearMap.id +
    (1 / ((d : ℂ) - 1)) • ∑ α : Fin (d + 1), (p α : ℂ) • hwDirectionMap d χ α

theorem hwGeneralizedPauliChannel_def (d : ℕ) [NeZero d] (χ : ℂ)
    (p₀ : ℝ) (p : Fin (d + 1) → ℝ) :
    hwGeneralizedPauliChannel d χ p₀ p =
      (p₀ : ℂ) • LinearMap.id +
        (1 / ((d : ℂ) - 1)) • ∑ α : Fin (d + 1), (p α : ℂ) • hwDirectionMap d χ α := by rfl

@[simp]
theorem hwGeneralizedPauliChannel_apply (d : ℕ) [NeZero d] (χ : ℂ)
    (p₀ : ℝ) (p : Fin (d + 1) → ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    hwGeneralizedPauliChannel d χ p₀ p X =
      (p₀ : ℂ) • X +
        (1 / ((d : ℂ) - 1)) • ∑ α : Fin (d + 1), (p α : ℂ) • hwDirectionMap d χ α X := by
  simp [hwGeneralizedPauliChannel_def, LinearMap.sum_apply]

/-- Each normalized direction map $\frac{1}{d-1} \mathbf{U}_\alpha$ is a quantum channel for
$d \ge 2$ (Section 4.1, line 823). -/
theorem isQuantumChannel_normalized_hwDirectionMap {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : ℂ} (hχ : IsHWPhase χ) (α : Fin (d + 1)) :
    Matrix.IsQuantumChannel ((1 / ((d : ℂ) - 1)) • hwDirectionMap d χ α) := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have hcast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let c : ℝ := 1 / Real.sqrt ((d : ℝ) - 1)
  have hc_sq : (c : ℂ) * (c : ℂ) = 1 / ((d : ℂ) - 1) := by
    have hr : c * c = 1 / ((d : ℝ) - 1) := by
      dsimp only [c]; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hd1_pos.le]
    simpa using congrArg Complex.ofReal hr
  let K : Finset.Ico 1 d → Matrix (Fin d) (Fin d) ℂ := fun n ↦
    (c : ℂ) • hwObservable d χ ((n.val : ℤ) * (hwDirectionPair d α).1)
      ((n.val : ℤ) * (hwDirectionPair d α).2)
  have heq : (1 / ((d : ℂ) - 1)) • hwDirectionMap d χ α = Matrix.krausChannel K := by
    ext1 X
    rw [LinearMap.smul_apply, hwDirectionMap_apply, Matrix.krausChannel_apply, Finset.smul_sum,
      ← Finset.sum_coe_sort (Finset.Ico 1 d)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [K, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      conjTranspose_hwObservable, smul_mul_assoc, mul_smul_comm, smul_smul, hc_sq]
  rw [heq]; apply Matrix.isQuantumChannel_krausChannel
  have hKsq : ∀ n : Finset.Ico 1 d,
      (K n)ᴴ * K n = (1 / ((d : ℂ) - 1)) •
        (hwObservable d χ ((n.val : ℤ) * (hwDirectionPair d α).1)
          ((n.val : ℤ) * (hwDirectionPair d α).2) ^ 2) := fun n ↦ by
    simp only [K, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      conjTranspose_hwObservable, smul_mul_smul, hc_sq, sq]
  have hsum_coe := Finset.sum_coe_sort (Finset.Ico 1 d) (fun m : ℕ ↦
    hwObservable d χ ((m : ℤ) * (hwDirectionPair d α).1)
      ((m : ℤ) * (hwDirectionPair d α).2) ^ 2)
  simp_rw [hKsq, ← Finset.smul_sum]
  rw [hsum_coe, sum_Ico_hwObservable_sq d hχ, Nat.cast_sub (NeZero.pos d), Nat.cast_one, smul_smul]
  have hne : (d : ℂ) - 1 ≠ 0 := by exact_mod_cast hd1_pos.ne'
  rw [one_div_mul_cancel hne, one_smul]

/-- When $(p_0, p_1, \dots, p_{d+1})$ is a probability distribution and $d$ is prime,
`hwGeneralizedPauliChannel d χ p₀ p` is a quantum channel (Section 4.1, line 823). -/
theorem isQuantumChannel_hwGeneralizedPauliChannel (d : ℕ) [Fact (Nat.Prime d)]
    {χ : ℂ} (hχ : IsHWPhase χ) {p₀ : ℝ} {p : Fin (d + 1) → ℝ}
    (hp₀ : 0 ≤ p₀) (hp : ∀ α, 0 ≤ p α) (hsum : p₀ + ∑ α : Fin (d + 1), p α = 1) :
    Matrix.IsQuantumChannel (hwGeneralizedPauliChannel d χ p₀ p) := by
  have hd2 : 2 ≤ d := (Fact.out : Nat.Prime d).two_le
  have hrew : hwGeneralizedPauliChannel d χ p₀ p =
      (p₀ : ℂ) • LinearMap.id +
        ∑ α : Fin (d + 1), (p α : ℂ) • ((1 / ((d : ℂ) - 1)) • hwDirectionMap d χ α) := by
    rw [hwGeneralizedPauliChannel_def, Finset.smul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
  rw [hrew]
  exact isQuantumChannel_smul_id_add_sum
    (fun α ↦ isQuantumChannel_normalized_hwDirectionMap hd2 hχ α) hp₀ hp hsum

end Papers.arxiv_2506_05097
