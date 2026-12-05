module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunghyun Lee, "Multispecies totally
   asymmetric simple exclusion process with long-range swap", arXiv:2509.00830 (v1),
   https://arxiv.org/abs/2509.00830v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00830.Reducibility
public import Papers.arxiv_2509_00830.ThreeParticle
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Cluster Interaction Algebra, Nilpotency, and Cluster Boundary Reduction

Formalizes the cluster interaction algebra and boundary reduction lemmas from Section 3.1.2
("Extension to General $n$") of Eunghyun Lee, *Multispecies totally asymmetric simple exclusion
process with long-range swap* (`arXiv:2509.00830v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_00830.matMForward_mulVec_ket`, `matMSwap_mulVec_ket`,
  `longRangeSwap_braid_eq`: ket actions of $\mathbf{M}_i$, $\mathbf{M}_{ij}$ and
  `\eqref{947pm814}`.
* `Papers.arxiv_2509_00830.lemma_3_6_triple_vanish`, `lemma_3_6_nilpotent_sq`,
  `cor_3_7_triple_vanish`, `cor_3_7_counterexample_l_eq_one`: Lemma 3.6 and repaired Corollary 3.7
  ($2 \le l$) with an explicit $l = 1$ counterexample.
* `Papers.arxiv_2509_00830.recNilpMat`, `lemma_3_8_recNilpMat_sq`, `frakA`, `cor_3_9_sq_zero`,
  `cor_3_9_isUnit`, `cor_3_9_frakA_eq`, `lemma_3_10_frakA_mul_matB'`: Lemmas 3.8, 3.10 and
  Corollary 3.9.
* `Papers.arxiv_2509_00830.blockShiftLeft`, `freeEvolODE`, `pairwiseBC`, `lemma_3_11_kill`,
  `lemma_3_11_shifted_cluster_bc`, `lemma_3_11_cluster_bc`: general-$n$ evolution, pairwise BC,
  and Lemma 3.11.

## Source correspondence

* Section 3.1.2 (`\eqref{815pm814}`, `\eqref{1201am823}`, `\eqref{947pm814}`), Lemmas 3.6–3.11,
  Corollaries 3.7 & 3.9, and Proposition 3.5 hypotheses
  (`Multispecies_totally_asymmetric_exclusion_process_with_long_range_swap.tex:1234-1682`).

## Formalization Notes

* Corollary `\label{1104pm815}` (Corollary 3.7, `lines 1433-1453`) omits $2 \le l$ (and
  $k + 1 \le n - 1$). At $l = 1$ ($n = 3, N = 2, k = 1$), products 1, 2, and 4 are nonzero
  (`cor_3_7_counterexample_l_eq_one`); the sharp repair is `cor_3_7_triple_vanish`.
-/

public section

namespace Papers.arxiv_2509_00830

open Matrix BigOperators Finset TauCeti.BraidGroup

/-! ### Private `rotLeft` / `rotRight` coordinate lemmas -/

private theorem rotLeft_self' {n N : ℕ} (ν : Word n N) (a : ℕ) : rotLeft ν a a = ν := by
  funext k; rw [rotLeft_def]; split_ifs with h1 h2
  exacts [by omega, congrArg ν (Fin.ext h2.1.symm), rfl]

private theorem rotLeft_of_lt {n N : ℕ} (ν : Word n N) {a b : ℕ} (hab : a ≤ b) (k : Fin n)
    (hk : k.1 < a) : rotLeft ν a b k = ν k := by
  rw [rotLeft_def]; split_ifs with h1 h2 <;> [omega; omega; rfl]

private theorem rotLeft_of_ge_lt {n N : ℕ} (ν : Word n N) {a b : ℕ} (k : Fin n)
    (h1 : a ≤ k.1) (h2 : k.1 < b) (hn : k.1 + 1 < n) : rotLeft ν a b k = ν ⟨k.1 + 1, hn⟩ := by
  rw [rotLeft_def]; split_ifs with ha hb; exacts [rfl, by omega, absurd ⟨h1, h2, hn⟩ ha]

private theorem rotLeft_end {n N : ℕ} (ν : Word n N) {a b : ℕ} (ha : a < n) (hb : b < n) :
    rotLeft ν a b ⟨b, hb⟩ = ν ⟨a, ha⟩ := by
  rw [rotLeft_def]; split_ifs with h1 h2; exacts [by dsimp at h1; omega, rfl, absurd ⟨rfl, ha⟩ h2]

private theorem rotLeft_of_gt {n N : ℕ} (ν : Word n N) {a b : ℕ} (k : Fin n) (hk : b < k.1) :
    rotLeft ν a b k = ν k := by
  rw [rotLeft_def]; split_ifs with h1 h2 <;> [omega; omega; rfl]

private theorem rotRight_start {n N : ℕ} (ν : Word n N) {a b : ℕ} (ha : a < n) (hb : b < n) :
    rotRight ν a b ⟨a, ha⟩ = ν ⟨b, hb⟩ := by
  rw [rotRight_def]
  split_ifs with h1 h2; exacts [rfl, by dsimp at h2; omega, absurd ⟨rfl, hb⟩ h1]

private theorem rotRight_of_gt_le {n N : ℕ} (ν : Word n N) {a b : ℕ} (k : Fin n)
    (h1 : a < k.1) (h2 : k.1 ≤ b) : rotRight ν a b k = ν ⟨k.1 - 1, by omega⟩ := by
  rw [rotRight_def]; split_ifs with ha hb; exacts [by omega, rfl, absurd ⟨h1, h2⟩ hb]

private theorem rotRight_of_lt {n N : ℕ} (ν : Word n N) {a b : ℕ} (k : Fin n) (hk : k.1 < a) :
    rotRight ν a b k = ν k := by
  rw [rotRight_def]; split_ifs with h1 h2 <;> [omega; omega; rfl]

private theorem rotRight_of_gt {n N : ℕ} (ν : Word n N) {a b : ℕ} (hab : a ≤ b) (k : Fin n)
    (hk : b < k.1) : rotRight ν a b k = ν k := by
  rw [rotRight_def]; split_ifs with h1 h2 <;> [omega; omega; rfl]

/-! ### Ket actions of `matMForward` and `matMSwap` and braid identity `\eqref{947pm814}` -/

/-- Ket-basis action of $\mathbf{M}_i$ (`\eqref{815pm814}`): cycles species at positions
$0, \dots, i-1$ left when $\nu_0 \le \nu_p$ for $1 \le p \le i - 1$, and vanishes otherwise. -/
theorem matMForward_mulVec_ket {n N : ℕ} (R : Type*) [Semiring R] {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ n) (ν : Word n N) :
    matMForward n N R i *ᵥ ket R ν =
      if ∀ p : Fin n, 1 ≤ p.1 → p.1 ≤ i - 1 → ν ⟨0, by omega⟩ ≤ ν p then
        ket R (rotLeft ν 0 (i - 1))
      else 0 := by
  rw [matMForward_def]
  rcases eq_or_lt_of_le hi1 with rfl | hi_gt
  · simp only [Nat.sub_self, descProd_eq_one_of_lt (matBNat n N R) (by omega : 0 < 1),
      Matrix.one_mulVec, rotLeft_self']
    exact (ite_eq_left_iff.mpr fun h ↦ absurd (fun p hp1 hp2 ↦ by omega) h).symm
  · simpa using descProd_matBNat_mulVec_ket R (lo := 1) (hi := i - 1) le_rfl (by omega)
      (by omega) ν

/-- Ket-basis action of $\mathbf{M}_{ij}$ (`\eqref{1201am823}`): interchanges species at positions
$i - 1$ and $j - 1$ iff $\nu_{j-1} < \nu_{i-1}$ and $\nu_{i-1} \le \nu_p$ for
$i - 1 < p < j - 1$, and vanishes otherwise. -/
theorem matMSwap_mulVec_ket {n N : ℕ} (R : Type*) [Semiring R] {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n) (ν : Word n N) :
    matMSwap n N R i j *ᵥ ket R ν =
      if ν ⟨j - 1, by omega⟩ < ν ⟨i - 1, by omega⟩ ∧
          ∀ p : Fin n, i - 1 < p.1 → p.1 < j - 1 → ν ⟨i - 1, by omega⟩ ≤ ν p then
        ket R (ν ∘ Equiv.swap ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩)
      else 0 := by
  rw [matMSwap_def, ← Matrix.mulVec_mulVec, ascProd_matB'Nat_mulVec_ket R hi (by omega) (by omega)]
  rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with rfl | hij1
  · simp only [Nat.add_sub_cancel, descProd_eq_one_of_lt (matBNat n N R) (by omega : i < i + 1),
      Matrix.one_mulVec]
    have hcond : (∀ p : Fin n, i - 1 ≤ p.1 → p.1 < i → ν ⟨i, by omega⟩ < ν p) ↔
        (ν ⟨i, by omega⟩ < ν ⟨i - 1, by omega⟩ ∧
          ∀ p : Fin n, i - 1 < p.1 → p.1 < i → ν ⟨i - 1, by omega⟩ ≤ ν p) :=
      ⟨fun h ↦ ⟨h ⟨i - 1, by omega⟩ le_rfl (by dsimp; omega), fun p hp1 hp2 ↦ by omega⟩,
        fun ⟨h0, _⟩ p hp1 hp2 ↦ by rwa [show p = ⟨i - 1, by omega⟩ from Fin.ext (by dsimp; omega)]⟩
    have hswap : rotRight ν (i - 1) i = ν ∘ Equiv.swap ⟨i - 1, by omega⟩ ⟨i, by omega⟩ := by
      funext k; simp only [Function.comp_apply]
      by_cases hk1 : k.1 = i - 1
      · rw [show k = ⟨i - 1, by omega⟩ from Fin.ext hk1, Equiv.swap_apply_left]
        exact rotRight_start ν (by omega) (by omega)
      · by_cases hk2 : k.1 = i
        · rw [show k = ⟨i, by omega⟩ from Fin.ext hk2, Equiv.swap_apply_right]
          exact rotRight_of_gt_le ν _ (by dsimp; omega) (by dsimp; omega)
        · rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne hk1) (Fin.ne_of_val_ne hk2)]
          rcases lt_or_gt_of_ne (show k.1 ≠ i - 1 by omega) with hlt | _
          exacts [rotRight_of_lt ν k hlt, rotRight_of_gt ν (by omega) k (by omega)]
    by_cases ha : ∀ p : Fin n, i - 1 ≤ p.1 → p.1 < i → ν ⟨i, by omega⟩ < ν p
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd ha hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd (hcond.mp ha) hn, hswap]
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp ha,
        ite_eq_right_iff.mpr fun hp ↦ absurd (hcond.mpr hp) ha]
  · set ν' := rotRight ν (i - 1) (j - 1)
    have hν'_i : ν' ⟨i, by omega⟩ = ν ⟨i - 1, by omega⟩ :=
      rotRight_of_gt_le ν _ (by dsimp; omega) (by dsimp; omega)
    have hν'_p : ∀ p : Fin n, i + 1 ≤ p.1 → p.1 ≤ j - 1 → ν' p = ν ⟨p.1 - 1, by omega⟩ :=
      fun p _ hp2 ↦ rotRight_of_gt_le ν p (by omega) hp2
    have hcond : ((∀ p : Fin n, i - 1 ≤ p.1 → p.1 < j - 1 → ν ⟨j - 1, by omega⟩ < ν p) ∧
          (∀ p : Fin n, i + 1 ≤ p.1 → p.1 ≤ j - 1 → ν' ⟨i, by omega⟩ ≤ ν' p)) ↔
        (ν ⟨j - 1, by omega⟩ < ν ⟨i - 1, by omega⟩ ∧
          ∀ p : Fin n, i - 1 < p.1 → p.1 < j - 1 → ν ⟨i - 1, by omega⟩ ≤ ν p) := by
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 ⟨i - 1, by omega⟩ le_rfl (by dsimp; omega), fun p hp1 hp2 ↦ ?_⟩,
          fun ⟨hlt, hall⟩ ↦ ⟨fun p hp1 hp2 ↦ ?_, fun p hp1 hp2 ↦ ?_⟩⟩
      · have h2p := h2 ⟨p.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        rw [hν'_i, hν'_p _ (by dsimp; omega) (by dsimp; omega)] at h2p
        rwa [show (⟨p.1 + 1 - 1, by omega⟩ : Fin n) = p from Fin.ext rfl] at h2p
      · rcases eq_or_lt_of_le hp1 with hpeq | hpgt
        exacts [by rwa [show p = ⟨i - 1, by omega⟩ from Fin.ext hpeq.symm],
          lt_of_lt_of_le hlt (hall p hpgt hp2)]
      · rw [hν'_i, hν'_p p hp1 hp2]
        exact hall ⟨p.1 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hswap : rotLeft ν' i (j - 1) = ν ∘ Equiv.swap ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩ := by
      funext k; simp only [Function.comp_apply]
      by_cases hk1 : k.1 = i - 1
      · rw [show k = ⟨i - 1, by omega⟩ from Fin.ext hk1, Equiv.swap_apply_left,
          rotLeft_of_lt ν' (by omega) _ (by dsimp; omega)]
        exact rotRight_start ν (by omega) (by omega)
      · by_cases hk2 : k.1 = j - 1
        · rw [show k = ⟨j - 1, by omega⟩ from Fin.ext hk2, Equiv.swap_apply_right,
            rotLeft_end ν' (by omega) (by omega), hν'_i]
        · rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne hk1) (Fin.ne_of_val_ne hk2)]
          by_cases hklt : k.1 < i - 1
          · rw [rotLeft_of_lt ν' (by omega) k (by omega)]; exact rotRight_of_lt ν k hklt
          · by_cases hkgt : j - 1 < k.1
            · rw [rotLeft_of_gt ν' k hkgt]; exact rotRight_of_gt ν (by omega) k hkgt
            · rw [rotLeft_of_ge_lt ν' k (by omega) (by omega) (by omega)]
              exact rotRight_of_gt_le ν _ (by dsimp; omega) (by dsimp; omega)
    have heqi : (⟨i + 1 - 1, by omega⟩ : Fin n) = ⟨i, by omega⟩ := Fin.ext rfl
    by_cases h1 : ∀ p : Fin n, i - 1 ≤ p.1 → p.1 < j - 1 → ν ⟨j - 1, by omega⟩ < ν p
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn,
        descProd_matBNat_mulVec_ket R (by omega) (by omega) (by omega)]
      simp only [heqi]
      by_cases h2 : ∀ p : Fin n, i + 1 ≤ p.1 → p.1 ≤ j - 1 → ν' ⟨i, by omega⟩ ≤ ν' p
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd (hcond.mp ⟨h1, h2⟩) hn,
          Nat.add_sub_cancel, hswap]
      · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h2,
          ite_eq_right_iff.mpr fun hp ↦ absurd (hcond.mpr hp).2 h2]
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h1, Matrix.mulVec_zero,
        ite_eq_right_iff.mpr fun hp ↦ absurd (hcond.mpr hp).1 h1]

/-- Equation `\eqref{947pm814}`: multi-particle long-range swap braid identity for $n \ge 2$. -/
theorem longRangeSwap_braid_eq {n N : ℕ} (R : Type*) [Semiring R] (hn : 2 ≤ n) :
    ascProd (matB'Nat n N R) 1 (n - 1) * descProd (matBNat n N R) 1 (n - 2) =
      descProd (matBNat n N R) 2 (n - 1) * ascProd (matB'Nat n N R) 1 (n - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simp [descProd_eq_one_of_lt]
  · refine matrix_ext_ket fun ν ↦ ?_
    rw [show (descProd (matBNat n N R) 2 (n - 1) * ascProd (matB'Nat n N R) 1 (n - 1)) *ᵥ
        ket R ν = matMSwap n N R 1 n *ᵥ ket R ν by rw [matMSwap_def],
      ← Matrix.mulVec_mulVec, matMSwap_mulVec_ket R le_rfl (by omega) le_rfl,
      descProd_matBNat_mulVec_ket R le_rfl (by omega) (by omega)]
    by_cases hL : ∀ p : Fin n, 1 ≤ p.1 → p.1 ≤ n - 2 → ν ⟨1 - 1, by omega⟩ ≤ ν p
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hL hn,
        ascProd_matB'Nat_mulVec_ket R le_rfl (by omega) le_rfl]
      set ν₁ := rotLeft ν (1 - 1) (n - 2)
      have hν₁_n1 : ν₁ ⟨n - 1, by omega⟩ = ν ⟨n - 1, by omega⟩ :=
        rotLeft_of_gt ν (a := 0) (b := n - 2) ⟨n - 1, by omega⟩ (by dsimp; omega)
      have hν₁_n2 : ν₁ ⟨n - 2, by omega⟩ = ν ⟨0, by omega⟩ :=
        rotLeft_end ν (a := 0) (b := n - 2) (by omega) (by omega)
      by_cases hR : ν ⟨n - 1, by omega⟩ < ν ⟨1 - 1, by omega⟩ ∧
          ∀ p : Fin n, 1 - 1 < p.1 → p.1 < n - 1 → ν ⟨1 - 1, by omega⟩ ≤ ν p
      · have hcondL :
            ∀ p : Fin n, 1 - 1 ≤ p.1 → p.1 < n - 1 → ν₁ ⟨n - 1, by omega⟩ < ν₁ p := by
          intro p _ hp2; rw [hν₁_n1]
          rcases eq_or_lt_of_le (show p.1 ≤ n - 2 by omega) with hpeq | hplt
          · rw [show p = ⟨n - 2, by omega⟩ from Fin.ext hpeq, hν₁_n2]; exact hR.1
          · have hpν : ν₁ p = ν ⟨p.1 + 1, by omega⟩ :=
              rotLeft_of_ge_lt ν p (by omega) hplt (by omega)
            rw [hpν]
            exact lt_of_lt_of_le hR.1
              (hL ⟨p.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega))
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hcondL hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd hR hn]
        congr 1; funext k; simp only [Function.comp_apply]
        by_cases hk0 : k.1 = 0
        · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0, Equiv.swap_apply_left,
            rotRight_start ν₁ (by omega) (by omega), hν₁_n1]
        · by_cases hkn : k.1 = n - 1
          · rw [show k = ⟨n - 1, by omega⟩ from Fin.ext hkn, Equiv.swap_apply_right,
              rotRight_of_gt_le ν₁ _ (by dsimp; omega) (by dsimp; omega),
              show (⟨n - 1 - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ from Fin.ext rfl, hν₁_n2]
          · rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne hk0) (Fin.ne_of_val_ne hkn),
              rotRight_of_gt_le ν₁ k (by omega) (by omega)]
            dsimp [ν₁]
            rw [rotLeft_of_ge_lt ν _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
            exact congrArg ν (Fin.ext (by dsimp; omega))
      · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hR, ite_eq_right_iff]
        intro h2; exfalso; apply hR
        refine ⟨?_, fun p hp1 hp2 ↦ hL p (by omega) (by omega)⟩
        have h0 := h2 ⟨n - 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        rwa [hν₁_n1, hν₁_n2] at h0
    · have hnR : ¬ (ν ⟨n - 1, by omega⟩ < ν ⟨1 - 1, by omega⟩ ∧
          ∀ p : Fin n, 1 - 1 < p.1 → p.1 < n - 1 → ν ⟨1 - 1, by omega⟩ ≤ ν p) :=
        fun hR ↦ hL fun p hp1 hp2 ↦ hR.2 p (by omega) (by omega)
      rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hL, Matrix.mulVec_zero,
        ite_eq_right_iff.mpr fun hp ↦ absurd hp hnR]

/-! ### Lemma 3.6 and Corollary 3.7 (repaired with $l = 1$ counterexample) -/

private theorem triple_ket_zero {n N : ℕ} {R : Type*} [Semiring R]
    {P Q S : Prop} {iP : Decidable P} {iQ : Decidable Q} {iS : Decidable S}
    {A B C : Matrix (Word n N) (Word n N) R} {ν ν₁ ν₂ ν₃ : Word n N}
    (hC : C *ᵥ ket R ν = @ite _ P iP (ket R ν₁) 0)
    (hB : B *ᵥ ket R ν₁ = @ite _ Q iQ (ket R ν₂) 0)
    (hA : A *ᵥ ket R ν₂ = @ite _ S iS (ket R ν₃) 0)
    (hbot : P → Q → S → False) : (A * B * C) *ᵥ ket R ν = 0 *ᵥ ket R ν := by
  rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hC]
  split_ifs with h1
  · rw [hB]; split_ifs with h2
    · rw [hA]; split_ifs with h3; exacts [False.elim (hbot h1 h2 h3), rfl]
    · rw [Matrix.mulVec_zero]
  · rw [Matrix.mulVec_zero, Matrix.mulVec_zero]

private theorem triple_RL_coords {n N : ℕ} (ν : Word n N) {l k : ℕ}
    (hl : 2 ≤ l) (hlk : l ≤ k + 1) (hkn : k + 1 ≤ n - 1) :
    let ν₁ := rotRight ν (l - 1 - 1) k; let ν₂ := rotLeft ν₁ (l - 1) (k + 1)
    ν₁ ⟨l - 1, by omega⟩ = ν ⟨l - 1 - 1, by omega⟩ ∧
      ν₁ ⟨k + 1, by omega⟩ = ν ⟨k + 1, by omega⟩ ∧
      ν₂ ⟨k, by omega⟩ = ν ⟨k + 1, by omega⟩ ∧ ν₂ ⟨l - 1 - 1, by omega⟩ = ν ⟨k, by omega⟩ := by
  intro ν₁ ν₂
  have h2 : ν₁ ⟨k + 1, by omega⟩ = ν ⟨k + 1, by omega⟩ :=
    rotRight_of_gt ν (by omega) ⟨k + 1, by omega⟩ (by dsimp; omega)
  exact ⟨rotRight_of_gt_le ν ⟨l - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega), h2,
    (rotLeft_of_ge_lt ν₁ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)).trans h2,
    (rotLeft_of_lt ν₁ (by omega) _ (by dsimp; omega)).trans
      (rotRight_start ν (by omega) (by omega))⟩

private theorem triple_LR_coords {n N : ℕ} (ν : Word n N) {l k : ℕ}
    (hl : 2 ≤ l) (hlk : l ≤ k + 1) (hkn : k + 1 ≤ n - 1) :
    let ν₁ := rotLeft ν (l - 1) (k + 1); let ν₂ := rotRight ν₁ (l - 1 - 1) k
    ν₁ ⟨k, by omega⟩ = ν ⟨k + 1, by omega⟩ ∧
      ν₁ ⟨l - 1 - 1, by omega⟩ = ν ⟨l - 1 - 1, by omega⟩ ∧
      ν₂ ⟨l - 1, by omega⟩ = ν ⟨l - 1 - 1, by omega⟩ ∧
      ν₂ ⟨k + 1, by omega⟩ = ν ⟨l - 1, by omega⟩ := by
  intro ν₁ ν₂
  have h2 : ν₁ ⟨l - 1 - 1, by omega⟩ = ν ⟨l - 1 - 1, by omega⟩ :=
    rotLeft_of_lt ν (by omega) ⟨l - 1 - 1, by omega⟩ (by dsimp; omega)
  exact ⟨rotLeft_of_ge_lt ν ⟨k, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega),
    h2, (rotRight_of_gt_le ν₁ _ (by dsimp; omega) (by dsimp; omega)).trans h2,
    (rotRight_of_gt ν₁ (by omega) _ (by dsimp; omega)).trans
      (rotLeft_end ν (by omega) (by omega))⟩

private theorem triple_vanish_ascB'_descB_ascB' {n N : ℕ} (R : Type*) [Semiring R] {l k : ℕ}
    (hl : 2 ≤ l) (hlk : l ≤ k + 1) (hkn : k + 1 ≤ n - 1) :
    ascProd (matB'Nat n N R) (l - 1) k * descProd (matBNat n N R) l (k + 1) *
      ascProd (matB'Nat n N R) (l - 1) k = 0 := by
  refine matrix_ext_ket fun ν ↦ ?_
  let ν₁ := rotRight ν (l - 1 - 1) k; let ν₂ := rotLeft ν₁ (l - 1) (k + 1)
  obtain ⟨c1, c2, c3, c4⟩ := triple_RL_coords ν hl hlk hkn
  refine triple_ket_zero (ν₁ := ν₁) (ν₂ := ν₂)
    (ascProd_matB'Nat_mulVec_ket R (lo := l - 1) (hi := k) (by omega) (by omega) (by omega) ν)
    (descProd_matBNat_mulVec_ket R (lo := l) (hi := k + 1) (by omega) hlk hkn ν₁)
    (ascProd_matB'Nat_mulVec_ket R (lo := l - 1) (hi := k) (by omega) (by omega) (by omega) ν₂)
    fun h1 h2 h3 ↦ by
      have ha := h1 ⟨l - 1 - 1, by omega⟩ le_rfl (by dsimp; omega)
      have hb := h2 ⟨k + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have hc := h3 ⟨l - 1 - 1, by omega⟩ le_rfl (by dsimp; omega)
      dsimp only [ν₂, ν₁] at hb hc; rw [c1, c2] at hb; rw [c3, c4] at hc; omega

/-- Triple vanishing `\eqref{1122pm815}` used in Lemma 3.6:
$(\mathbf{B}'_1 \cdots \mathbf{B}'_k)(\mathbf{B}_{k+1} \cdots \mathbf{B}_2)
(\mathbf{B}'_1 \cdots \mathbf{B}'_k) = \mathbf{0}$ for $1 \le k$, $k + 1 \le n - 1$. -/
theorem lemma_3_6_triple_vanish {n N : ℕ} (R : Type*) [Semiring R] {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ n - 1) :
    ascProd (matB'Nat n N R) 1 k * descProd (matBNat n N R) 2 (k + 1) *
      ascProd (matB'Nat n N R) 1 k = 0 :=
  triple_vanish_ascB'_descB_ascB' R (l := 2) (k := k) le_rfl (by omega) hk2

/-- Lemma 3.6: nilpotency
$(\mathbf{B}_{k+1} \cdots \mathbf{B}_2 \mathbf{B}'_1 \cdots \mathbf{B}'_k)^2 = \mathbf{0}$
for $1 \le k \le n - 2$. -/
theorem lemma_3_6_nilpotent_sq {n N : ℕ} (R : Type*) [Semiring R] {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ n - 1) :
    (descProd (matBNat n N R) 2 (k + 1) * ascProd (matB'Nat n N R) 1 k) ^ 2 = 0 := by
  rw [sq, mul_assoc (descProd (matBNat n N R) 2 (k + 1)), ← mul_assoc (ascProd _ _ _),
    lemma_3_6_triple_vanish R hk1 hk2, mul_zero]

/-- Sharp repair of Corollary 3.7: all four alternating triple products
vanish under $2 \le l \le k + 1 \le n - 1$. -/
theorem cor_3_7_triple_vanish {n N : ℕ} (R : Type*) [Semiring R] {l k : ℕ}
    (hl : 2 ≤ l) (hlk : l ≤ k + 1) (hkn : k + 1 ≤ n - 1) :
    descProd (matBNat n N R) l (k + 1) * ascProd (matB'Nat n N R) (l - 1) k *
        descProd (matBNat n N R) l (k + 1) = 0 ∧
      ascProd (matB'Nat n N R) (l - 1) k * descProd (matBNat n N R) l (k + 1) *
          ascProd (matB'Nat n N R) (l - 1) k = 0 ∧
      descProd (matB'Nat n N R) l (k + 1) * ascProd (matBNat n N R) (l - 1) k *
          descProd (matB'Nat n N R) l (k + 1) = 0 ∧
      ascProd (matBNat n N R) (l - 1) k * descProd (matB'Nat n N R) l (k + 1) *
          ascProd (matBNat n N R) (l - 1) k = 0 := by
  refine ⟨?_, triple_vanish_ascB'_descB_ascB' R hl hlk hkn, ?_, ?_⟩
  · refine matrix_ext_ket fun ν ↦ ?_
    let ν₁ := rotLeft ν (l - 1) (k + 1); let ν₂ := rotRight ν₁ (l - 1 - 1) k
    obtain ⟨c1, c2, c3, c4⟩ := triple_LR_coords ν hl hlk hkn
    refine triple_ket_zero (ν₁ := ν₁) (ν₂ := ν₂)
      (descProd_matBNat_mulVec_ket R (lo := l) (hi := k + 1) (by omega) hlk hkn ν)
      (ascProd_matB'Nat_mulVec_ket R (lo := l - 1) (hi := k) (by omega) (by omega) (by omega) ν₁)
      (descProd_matBNat_mulVec_ket R (lo := l) (hi := k + 1) (by omega) hlk hkn ν₂)
      fun h1 h2 h3 ↦ by
        have ha := h1 ⟨k + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        have hb := h2 ⟨l - 1 - 1, by omega⟩ le_rfl (by dsimp; omega)
        have hc := h3 ⟨k + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        dsimp only [ν₂, ν₁] at hb hc; rw [c1, c2] at hb; rw [c3, c4] at hc; omega
  · refine matrix_ext_ket fun ν ↦ ?_
    let ν₁ := rotLeft ν (l - 1) (k + 1); let ν₂ := rotRight ν₁ (l - 1 - 1) k
    obtain ⟨c1, c2, c3, c4⟩ := triple_LR_coords ν hl hlk hkn
    refine triple_ket_zero (ν₁ := ν₁) (ν₂ := ν₂)
      (descProd_matB'Nat_mulVec_ket R (lo := l) (hi := k + 1) (by omega) hlk hkn ν)
      (ascProd_matBNat_mulVec_ket R (lo := l - 1) (hi := k) (by omega) (by omega) (by omega) ν₁)
      (descProd_matB'Nat_mulVec_ket R (lo := l) (hi := k + 1) (by omega) hlk hkn ν₂)
      fun h1 h2 h3 ↦ by
        have ha := h1 ⟨k + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        have hb := h2 ⟨l - 1 - 1, by omega⟩ le_rfl (by dsimp; omega)
        have hc := h3 ⟨k + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        dsimp only [ν₂, ν₁] at hb hc; rw [c2, c1] at hb; rw [c4, c3] at hc; omega
  · refine matrix_ext_ket fun ν ↦ ?_
    let ν₁ := rotRight ν (l - 1 - 1) k; let ν₂ := rotLeft ν₁ (l - 1) (k + 1)
    obtain ⟨c1, c2, c3, c4⟩ := triple_RL_coords ν hl hlk hkn
    refine triple_ket_zero (ν₁ := ν₁) (ν₂ := ν₂)
      (ascProd_matBNat_mulVec_ket R (lo := l - 1) (hi := k) (by omega) (by omega) (by omega) ν)
      (descProd_matB'Nat_mulVec_ket R (lo := l) (hi := k + 1) (by omega) hlk hkn ν₁)
      (ascProd_matBNat_mulVec_ket R (lo := l - 1) (hi := k) (by omega) (by omega) (by omega) ν₂)
      fun h1 h2 h3 ↦ by
        have ha := h1 ⟨l - 1 - 1, by omega⟩ le_rfl (by dsimp; omega)
        have hb := h2 ⟨k + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        have hc := h3 ⟨l - 1 - 1, by omega⟩ le_rfl (by dsimp; omega)
        dsimp only [ν₂, ν₁] at hb hc; rw [c2, c1] at hb; rw [c4, c3] at hc; omega

/-- Explicit counterexample showing Corollary `\label{1104pm815}` fails at $l = 1$
($n = 3, N = 2, k = 1$): the first, second, and fourth triple products are nonzero. -/
theorem cor_3_7_counterexample_l_eq_one :
    descProd (matBNat 3 2 ℂ) 1 2 * ascProd (matB'Nat 3 2 ℂ) 0 1 *
        descProd (matBNat 3 2 ℂ) 1 2 ≠ 0 ∧
      ascProd (matB'Nat 3 2 ℂ) 0 1 * descProd (matBNat 3 2 ℂ) 1 2 *
          ascProd (matB'Nat 3 2 ℂ) 0 1 ≠ 0 ∧
      ascProd (matBNat 3 2 ℂ) 0 1 * descProd (matB'Nat 3 2 ℂ) 1 2 *
          ascProd (matBNat 3 2 ℂ) 0 1 ≠ 0 := by
  have hB'01 : ascProd (matB'Nat 3 2 ℂ) 0 1 = ascProd (matB'Nat 3 2 ℂ) 1 1 := by
    rw [ascProd_succ_left _ (by omega), matB'Nat_zero, Matrix.one_mul]
  have hB01 : ascProd (matBNat 3 2 ℂ) 0 1 = ascProd (matBNat 3 2 ℂ) 1 1 := by
    rw [ascProd_succ_left _ (by omega), matBNat_zero, Matrix.one_mul]
  have sB12 : descProd (matBNat 3 2 ℂ) 1 2 *ᵥ ket ℂ ![0, 1, 0] = ket ℂ ![1, 0, 0] := by
    rw [descProd_matBNat_mulVec_ket ℂ le_rfl (by omega) (by omega),
      ite_eq_left_iff.mpr fun h ↦ absurd (fun p _ _ ↦ by fin_cases p <;> simp_all) h]
    exact congrArg (ket ℂ) (by funext p; fin_cases p <;> simp [rotLeft_def])
  have sB'1 : ascProd (matB'Nat 3 2 ℂ) 0 1 *ᵥ ket ℂ ![1, 0, 0] = ket ℂ ![0, 1, 0] := by
    rw [hB'01, ascProd_matB'Nat_mulVec_ket ℂ le_rfl le_rfl (by omega),
      ite_eq_left_iff.mpr fun h ↦ absurd (fun p _ _ ↦ by fin_cases p <;> simp_all) h]
    exact congrArg (ket ℂ) (by funext p; fin_cases p <;> simp [rotRight_def])
  have sB01 : ascProd (matBNat 3 2 ℂ) 0 1 *ᵥ ket ℂ ![0, 1, 0] = ket ℂ ![1, 0, 0] := by
    rw [hB01, ascProd_matBNat_mulVec_ket ℂ le_rfl le_rfl (by omega),
      ite_eq_left_iff.mpr fun h ↦ absurd (fun p _ _ ↦ by fin_cases p <;> simp_all) h]
    exact congrArg (ket ℂ) (by funext p; fin_cases p <;> simp [rotRight_def])
  have sB'12 : descProd (matB'Nat 3 2 ℂ) 1 2 *ᵥ ket ℂ ![1, 0, 0] = ket ℂ ![0, 0, 1] := by
    rw [descProd_matB'Nat_mulVec_ket ℂ le_rfl (by omega) (by omega),
      ite_eq_left_iff.mpr fun h ↦ absurd (fun p _ _ ↦ by fin_cases p <;> simp_all) h]
    exact congrArg (ket ℂ) (by funext p; fin_cases p <;> simp [rotLeft_def])
  have sB001 : ascProd (matBNat 3 2 ℂ) 0 1 *ᵥ ket ℂ ![0, 0, 1] = ket ℂ ![0, 0, 1] := by
    rw [hB01, ascProd_matBNat_mulVec_ket ℂ le_rfl le_rfl (by omega),
      ite_eq_left_iff.mpr fun h ↦ absurd (fun p _ _ ↦ by fin_cases p <;> simp_all) h]
    exact congrArg (ket ℂ) (by funext p; fin_cases p <;> simp [rotRight_def])
  have hne : ∀ {M : Matrix (Word 3 2) (Word 3 2) ℂ} (ν π : Word 3 2),
      M *ᵥ ket ℂ ν = ket ℂ π → M ≠ 0 := fun ν π hM h0 ↦ by
    have hz := congrFun (hM ▸ h0 ▸ Matrix.zero_mulVec (ket ℂ ν)) π; simp [ket_apply] at hz
  exact ⟨hne ![0, 1, 0] ![1, 0, 0] (by simp only [← Matrix.mulVec_mulVec, sB12, sB'1]),
    hne ![1, 0, 0] ![0, 1, 0] (by simp only [← Matrix.mulVec_mulVec, sB'1, sB12]),
    hne ![0, 1, 0] ![0, 0, 1] (by simp only [← Matrix.mulVec_mulVec, sB01, sB'12, sB001])⟩

/-! ### Lemma 3.8, Corollary 3.9, and Lemma 3.10 -/

private theorem sq_zero_step_of_triple {α : Type*} [Semiring α] {D A Y : α}
    (h1 : D * A * D = 0) (h2 : A * D * A = 0) : (D * (1 + Y) * A) ^ 2 = (D * Y * A) ^ 2 := by
  rw [sq, sq, mul_add, mul_one, add_mul, add_mul, mul_add, mul_add]
  have t1 : D * A * (D * A) = 0 := by rw [mul_assoc D A, ← mul_assoc A D A, h2, mul_zero]
  have t2 : D * A * (D * Y * A) = 0 := by
    calc D * A * (D * Y * A) = (D * A * D) * (Y * A) := by simp only [mul_assoc]
      _ = 0 := by rw [h1, zero_mul]
  have t3 : D * Y * A * (D * A) = 0 := by rw [mul_assoc (D * Y) A, ← mul_assoc A D A, h2, mul_zero]
  rw [t1, t2, t3, zero_add, zero_add, zero_add]

private theorem collapse_sq_eq {n N : ℕ} {R : Type*} [Semiring R]
    (C : ℕ → Matrix (Word n N) (Word n N) R) {M : ℕ} (hMn : M + 1 ≤ n - 1)
    (hrec : ∀ m, m + 1 ≤ M - 1 →
      C (m + 1) = 1 + matBNat n N R (m + 2) * C m * matB'Nat n N R (m + 1)) :
    ∀ j ≤ M - 1,
      (descProd (matBNat n N R) (j + 2) (M + 1) * C j *
          ascProd (matB'Nat n N R) (j + 1) M) ^ 2 =
        (descProd (matBNat n N R) 2 (M + 1) * C 0 * ascProd (matB'Nat n N R) 1 M) ^ 2 := by
  intro j hj; induction j with
  | zero => rfl
  | succ j ih =>
    have hD := descProd_succ_left (matBNat n N R) (lo := j + 2) (hi := M + 1) (by omega)
    have hA := ascProd_succ_left (matB'Nat n N R) (lo := j + 1) (hi := M) (by omega)
    have htrip := cor_3_7_triple_vanish (n := n) (N := N) R (l := j + 3) (k := M)
      (by omega) (by omega) hMn
    have hstep := sq_zero_step_of_triple
      (Y := matBNat n N R (j + 2) * C j * matB'Nat n N R (j + 1))
      (by simpa [show j + 3 - 1 = j + 2 by omega] using htrip.1)
      (by simpa [show j + 3 - 1 = j + 2 by omega] using htrip.2.1)
    rw [show j + 1 + 2 = j + 3 by omega, show j + 1 + 1 = j + 2 by omega, hrec j hj, hstep]
    simp only [Matrix.mul_assoc]; rw [← hA, ← Matrix.mul_assoc, ← hD, ← Matrix.mul_assoc]
    rw [← Matrix.mul_assoc]
    exact ih (by omega)

/-- Recursive nilpotent matrices $\mathbf{A}_k$ of Lemma 3.8 (`\label{520pm814}`,
`\eqref{1120pm81566}`). -/
def recNilpMat (n N : ℕ) (R : Type*) [Semiring R] : ℕ → Matrix (Word n N) (Word n N) R
  | 0 => 1
  | k + 1 => matBNat n N R (k + 2) * (1 + recNilpMat n N R k) * matB'Nat n N R (k + 1)

@[simp]
theorem recNilpMat_zero (n N : ℕ) (R : Type*) [Semiring R] : recNilpMat n N R 0 = 1 := by rfl

theorem recNilpMat_succ (n N : ℕ) (R : Type*) [Semiring R] (k : ℕ) :
    recNilpMat n N R (k + 1) =
      matBNat n N R (k + 2) * (1 + recNilpMat n N R k) * matB'Nat n N R (k + 1) := by rfl

/-- Lemma 3.8: $(\mathbf{A}_k)^2 = \mathbf{0}$ for $1 \le k \le n - 2$. -/
theorem lemma_3_8_recNilpMat_sq {n N : ℕ} (R : Type*) [Semiring R] {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ n - 1) : (recNilpMat n N R k) ^ 2 = 0 := by
  have hcol := collapse_sq_eq (fun m ↦ (1 : Matrix (Word n N) (Word n N) R) + recNilpMat n N R m)
    (M := k) hk2 (fun m _ ↦ rfl) (k - 1) le_rfl
  have hL : recNilpMat n N R k = descProd (matBNat n N R) (k - 1 + 2) (k + 1) *
      (1 + recNilpMat n N R (k - 1)) * ascProd (matB'Nat n N R) (k - 1 + 1) k := by
    conv_lhs => rw [show k = k - 1 + 1 by omega, recNilpMat_succ]
    rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega, descProd_self, ascProd_self]
  have hsq := lemma_3_6_nilpotent_sq (n := n) (N := N) R hk1 hk2; rw [sq] at hsq
  rw [hL, hcol, recNilpMat_zero, mul_add, mul_one, add_mul, sq]
  simp only [add_mul, mul_add, hsq, add_zero]

/-- Recursive inverse matrices $\mathfrak{A}_k$ of Corollary 3.9 (`\label{1226pm816}`,
`\eqref{1120pm815}`). -/
noncomputable def frakA (n N : ℕ) (R : Type*) [CommRing R] :
    ℕ → Matrix (Word n N) (Word n N) R
  | 0 => 1
  | k + 1 => (1 - matBNat n N R (k + 2) * frakA n N R k * matB'Nat n N R (k + 1))⁻¹

@[simp]
theorem frakA_zero (n N : ℕ) (R : Type*) [CommRing R] : frakA n N R 0 = 1 := by rfl

theorem frakA_succ (n N : ℕ) (R : Type*) [CommRing R] (k : ℕ) :
    frakA n N R (k + 1) =
      (1 - matBNat n N R (k + 2) * frakA n N R k * matB'Nat n N R (k + 1))⁻¹ := by rfl

private theorem one_sub_mul_one_add_of_sq_zero {α : Type*} [Ring α] {x : α} (hx : x ^ 2 = 0) :
    (1 - x) * (1 + x) = 1 := by simp only [sub_mul, mul_add, one_mul, mul_one, ← sq, hx]; abel

private theorem one_add_mul_one_sub_of_sq_zero {α : Type*} [Ring α] {x : α} (hx : x ^ 2 = 0) :
    (1 + x) * (1 - x) = 1 := by simp only [add_mul, mul_sub, one_mul, mul_one, ← sq, hx]; abel

/-- Nilpotency step of Corollary 3.9:
$(\mathbf{B}_{k+2} \mathfrak{A}_k \mathbf{B}'_{k+1})^2 = \mathbf{0}$ for $k + 2 \le n - 1$. -/
theorem cor_3_9_sq_zero {n N : ℕ} (R : Type*) [CommRing R] :
    ∀ {k : ℕ}, k + 2 ≤ n - 1 →
      (matBNat n N R (k + 2) * frakA n N R k * matB'Nat n N R (k + 1)) ^ 2 = 0 := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hkn
    have hcol := collapse_sq_eq (frakA n N R) (M := k + 1) (by omega) (fun m hm ↦ by
      rw [frakA_succ]
      exact Matrix.inv_eq_right_inv (one_sub_mul_one_add_of_sq_zero (ih m (by omega) (by omega))))
      k (by omega)
    rw [← descProd_self (matBNat n N R) (k + 2), ← ascProd_self (matB'Nat n N R) (k + 1),
      hcol, frakA_zero, Matrix.mul_one]
    exact lemma_3_6_nilpotent_sq R (by omega) (by omega)

/-- Invertibility of $\mathbb{I} - \mathbf{B}_{k+2} \mathfrak{A}_k \mathbf{B}'_{k+1}$
for $k + 2 \le n - 1$. -/
theorem cor_3_9_isUnit {n N : ℕ} (R : Type*) [CommRing R] {k : ℕ} (hk : k + 2 ≤ n - 1) :
    IsUnit (1 - matBNat n N R (k + 2) * frakA n N R k * matB'Nat n N R (k + 1)) :=
  let hsq := cor_3_9_sq_zero R (n := n) (N := N) hk
  ⟨⟨_, _, one_sub_mul_one_add_of_sq_zero hsq, one_add_mul_one_sub_of_sq_zero hsq⟩, rfl⟩

/-- Corollary 3.9 (`\label{1226pm816}`, `\eqref{1018pm816}`):
$\mathfrak{A}_k = \mathbb{I} + \mathbf{B}_{k+1}\mathfrak{A}_{k-1}\mathbf{B}'_k$
for $1 \le k \le n - 2$. -/
theorem cor_3_9_frakA_eq {n N : ℕ} (R : Type*) [CommRing R] {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ n - 1) :
    frakA n N R k = 1 + matBNat n N R (k + 1) * frakA n N R (k - 1) * matB'Nat n N R k := by
  conv_lhs => rw [show k = k - 1 + 1 by omega, frakA_succ]
  have hsq := cor_3_9_sq_zero R (n := n) (N := N) (k := k - 1) (by omega)
  simpa only [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] using
    Matrix.inv_eq_right_inv (one_sub_mul_one_add_of_sq_zero hsq)

/-- Identity $\mathbf{M}_{k(k+1)} = \mathbf{B}'_k$. -/
theorem matMSwap_self_succ (n N : ℕ) (R : Type*) [Semiring R] (k : ℕ) :
    matMSwap n N R k (k + 1) = matB'Nat n N R k := by
  rw [matMSwap_def, Nat.add_sub_cancel,
    descProd_eq_one_of_lt (matBNat n N R) (by omega : k < k + 1), ascProd_self, Matrix.one_mul]

/-- Lemma 3.10:
$\mathfrak{A}_{k-1}\mathbf{B}'_k = \sum_{i=1}^k \mathbf{M}_{i(k+1)}$ for $1 \le k \le n - 1$. -/
theorem lemma_3_10_frakA_mul_matB' {n N : ℕ} (R : Type*) [CommRing R] :
    ∀ {k : ℕ}, 1 ≤ k → k ≤ n - 1 →
      frakA n N R (k - 1) * matB'Nat n N R k =
        ∑ i ∈ Finset.Icc 1 k, matMSwap n N R i (k + 1) := by
  intro k hk1 hk2; induction k, hk1 using Nat.le_induction with
  | base => simp [matMSwap_self_succ]
  | succ l hl ih =>
    rw [Nat.add_sub_cancel, cor_3_9_frakA_eq R hl hk2, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_assoc (matBNat n N R (l + 1)) (frakA n N R (l - 1)), ih (by omega),
      Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.mul_assoc]
    rw [Finset.sum_congr rfl (fun i hi ↦ by
        simpa only [Matrix.mul_assoc] using matB_mul_matMSwap_mul_matB' n N R
          (Finset.mem_Icc.mp hi).1 (by have := (Finset.mem_Icc.mp hi).2; omega)),
      ← matMSwap_self_succ n N R (l + 1), Finset.sum_Icc_succ_top (by omega : 1 ≤ l + 1),
      add_comm]

/-! ### Lemma 3.11 and general-$n$ evolution/boundary predicates -/

/-- Block left-shift of coordinates `lo ≤ i.1 ≤ hi` in a position vector $X \in \mathbb{Z}^n$. -/
def blockShiftLeft {n : ℕ} (X : PosVec n) (lo hi : ℕ) : PosVec n :=
  fun i ↦ if lo ≤ i.1 ∧ i.1 ≤ hi then X i - 1 else X i

theorem blockShiftLeft_def {n : ℕ} (X : PosVec n) (lo hi : ℕ) :
    blockShiftLeft X lo hi = fun i ↦ if lo ≤ i.1 ∧ i.1 ≤ hi then X i - 1 else X i := by rfl

@[simp]
theorem blockShiftLeft_apply {n : ℕ} (X : PosVec n) (lo hi : ℕ) (i : Fin n) :
    blockShiftLeft X lo hi i = if lo ≤ i.1 ∧ i.1 ≤ hi then X i - 1 else X i := by rfl

/-- Free non-interacting $n$-particle evolution ODE (`\eqref{514pm817}`). -/
def freeEvolODE {n N : ℕ} (U : PosVec n → ℝ → Matrix (Word n N) (Word n N) ℂ) : Prop :=
  ∀ (X : PosVec n) (t : ℝ),
    HasMatrixDerivAt (fun s ↦ U X s) ((∑ k : Fin n, U (shiftLeftAt X k) t) - (n : ℂ) • U X t) t

@[simp]
theorem freeEvolODE_iff {n N : ℕ} (U : PosVec n → ℝ → Matrix (Word n N) (Word n N) ℂ) :
    freeEvolODE U ↔ ∀ (X : PosVec n) (t : ℝ), HasMatrixDerivAt (fun s ↦ U X s)
      ((∑ k : Fin n, U (shiftLeftAt X k) t) - (n : ℂ) • U X t) t := Iff.rfl

/-- Pairwise two-particle boundary condition `\eqref{122pm816}` for $i = 1, \dots, n - 1$. -/
def pairwiseBC {n N : ℕ} (U : PosVec n → ℝ → Matrix (Word n N) (Word n N) ℂ) : Prop :=
  ∀ (i : Fin (n - 1)) (X : PosVec n) (t : ℝ), X (strandSucc i) = X (strand i) →
    U X t = matBOp n N ℂ i * U (shiftLeftAt X (strand i)) t +
      matB'Op n N ℂ i * U (Function.update X (strandSucc i) (X (strandSucc i) + 1)) t

@[simp]
theorem pairwiseBC_iff {n N : ℕ} (U : PosVec n → ℝ → Matrix (Word n N) (Word n N) ℂ) :
    pairwiseBC U ↔ ∀ (i : Fin (n - 1)) (X : PosVec n) (t : ℝ), X (strandSucc i) = X (strand i) →
      U X t = matBOp n N ℂ i * U (shiftLeftAt X (strand i)) t +
        matB'Op n N ℂ i * U (Function.update X (strandSucc i) (X (strandSucc i) + 1)) t := Iff.rfl

private theorem matB_mul_matMSwap_mulVec_ket {n N : ℕ} (R : Type*) [Semiring R] {i m : ℕ}
    (hi : 1 ≤ i) (him : i ≤ m) (hmn : m + 1 ≤ n - 1) (ν : Word n N) :
    (matBNat n N R (m + 1) * matMSwap n N R i (m + 1)) *ᵥ ket R ν =
      if ν ⟨m, by omega⟩ < ν ⟨i - 1, by omega⟩ ∧
          (∀ p : Fin n, i - 1 < p.1 → p.1 < m → ν ⟨i - 1, by omega⟩ ≤ ν p) ∧
          ν ⟨i - 1, by omega⟩ ≤ ν ⟨m + 1, by omega⟩ then
        ket R ((ν ∘ Equiv.swap ⟨i - 1, by omega⟩ ⟨m, by omega⟩) ∘ transposition ⟨m, by omega⟩)
      else 0 := by
  rw [← Matrix.mulVec_mulVec, matMSwap_mulVec_ket R hi (by omega) (by omega)]
  have hsub : (⟨m + 1 - 1, by omega⟩ : Fin n) = ⟨m, by omega⟩ := Fin.ext rfl
  have hL : Equiv.swap (⟨i - 1, by omega⟩ : Fin n) ⟨m, by omega⟩ ⟨m, by omega⟩ =
      ⟨i - 1, by omega⟩ := Equiv.swap_apply_right _ _
  have hR : Equiv.swap (⟨i - 1, by omega⟩ : Fin n) ⟨m, by omega⟩ ⟨m + 1, by omega⟩ =
      ⟨m + 1, by omega⟩ := Equiv.swap_apply_of_ne_of_ne
    (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
  by_cases h1 : ν ⟨m + 1 - 1, by omega⟩ < ν ⟨i - 1, by omega⟩ ∧
      ∀ p : Fin n, i - 1 < p.1 → p.1 < m + 1 - 1 → ν ⟨i - 1, by omega⟩ ≤ ν p
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn, matBNat_mulVec_ket R (by omega) hmn]
    simp only [hsub, Function.comp_apply, hL, hR]
    by_cases h2 : ν ⟨i - 1, by omega⟩ ≤ ν ⟨m + 1, by omega⟩
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd ⟨h1.1, h1.2, h2⟩ hn]
      simp only [Nat.add_sub_cancel]
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h2,
        ite_eq_right_iff.mpr fun hp ↦ absurd hp.2.2 h2]
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h1, Matrix.mulVec_zero,
      ite_eq_right_iff.mpr fun hp ↦ absurd ⟨hp.1, hp.2.1⟩ h1]

private theorem comp_transp_at {n N : ℕ} (w : Word n N) {m : ℕ} (hm : m + 1 < n) :
    (w ∘ transposition ⟨m, by omega⟩) ⟨m, by omega⟩ = w ⟨m + 1, hm⟩ ∧
      (w ∘ transposition ⟨m, by omega⟩) ⟨m + 1, hm⟩ = w ⟨m, by omega⟩ ∧
      ∀ p : Fin n, p.1 < m → (w ∘ transposition ⟨m, by omega⟩) p = w p := by
  have hs : (⟨m, by omega⟩ : Fin n) = strand ⟨m, by omega⟩ :=
    Fin.ext (val_strand (⟨m, by omega⟩ : Fin (n - 1))).symm
  have hss : (⟨m + 1, hm⟩ : Fin n) = strandSucc ⟨m, by omega⟩ :=
    Fin.ext (val_strandSucc (⟨m, by omega⟩ : Fin (n - 1))).symm
  refine ⟨by dsimp; rw [hs, transposition_apply_strand, hss],
    by dsimp; rw [hss, transposition_apply_strandSucc, hs], fun p hp ↦ ?_⟩
  dsimp; rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne
    (Fin.ne_of_val_ne (by rw [val_strand]; dsimp; omega))
    (Fin.ne_of_val_ne (by rw [val_strandSucc]; dsimp; omega))]

private theorem shifted_pair_zero {n N : ℕ} (R : Type*) [Semiring R] {m i j : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m) (hmn : m + 1 ≤ n - 1) :
    (matBNat n N R (m + 1) * matMSwap n N R i (m + 1)) *
      (matBNat n N R (m + 1) * matMSwap n N R j (m + 1)) = 0 := by
  refine matrix_ext_ket fun ν ↦ ?_
  rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, matB_mul_matMSwap_mulVec_ket R hj1 hjm hmn ν]
  split_ifs with h1
  · rcases h1 with ⟨h1a, _, h1c⟩
    rw [matB_mul_matMSwap_mulVec_ket R hi1 him hmn]; split_ifs with h2
    · exfalso; set w := ν ∘ Equiv.swap ⟨j - 1, by omega⟩ ⟨m, by omega⟩
      obtain ⟨ht1, ht2, ht3⟩ := comp_transp_at w (by omega : m + 1 < n)
      have hp_m : (w ∘ transposition ⟨m, by omega⟩) ⟨m, by omega⟩ = ν ⟨m + 1, by omega⟩ :=
        ht1.trans (by dsimp [w]; rw [Equiv.swap_apply_of_ne_of_ne
          (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))])
      have hp_m1 : (w ∘ transposition ⟨m, by omega⟩) ⟨m + 1, by omega⟩ = ν ⟨j - 1, by omega⟩ :=
        ht2.trans (by dsimp [w]; rw [Equiv.swap_apply_right])
      have hp_j : (w ∘ transposition ⟨m, by omega⟩) ⟨j - 1, by omega⟩ = ν ⟨m, by omega⟩ :=
        (ht3 _ (by dsimp; omega)).trans (by dsimp [w]; rw [Equiv.swap_apply_left])
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hle := h2.2.1 ⟨j - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        rw [hp_j] at hle; rw [hp_m] at h2; omega
      · rw [hp_m, hp_j] at h2; omega
      · have hp_i : (w ∘ transposition ⟨m, by omega⟩) ⟨i - 1, by omega⟩ = ν ⟨i - 1, by omega⟩ :=
          (ht3 _ (by dsimp; omega)).trans (by dsimp [w]; rw [Equiv.swap_apply_of_ne_of_ne
            (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))])
        rw [hp_m, hp_i, hp_m1] at h2; omega
    · rfl
  · rw [Matrix.mulVec_zero]

private theorem shifted_kill_single {n N : ℕ} (R : Type*) [Semiring R] {s m i : ℕ}
    (hi1 : s + 1 ≤ i) (him : i ≤ m) (hmn : m + 1 ≤ n - 1) :
    matBNat n N R (m + 1) * matMSwap n N R i (m + 1) *
      descProd (matBNat n N R) (s + 1) (m + 1) = 0 := by
  refine matrix_ext_ket fun ν ↦ ?_
  rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec,
    descProd_matBNat_mulVec_ket R (by omega) (by omega) hmn]
  simp only [show (⟨s + 1 - 1, by omega⟩ : Fin n) = ⟨s, by omega⟩ from Fin.ext rfl]
  split_ifs with h1
  · rw [matB_mul_matMSwap_mulVec_ket R (by omega) him hmn]; split_ifs with h2
    · exfalso; simp only [Nat.add_sub_cancel] at h2
      have hm1 : rotLeft ν s (m + 1) ⟨m, by omega⟩ = ν ⟨m + 1, by omega⟩ :=
        rotLeft_of_ge_lt ν ⟨m, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      have hi_val : rotLeft ν s (m + 1) ⟨i - 1, by omega⟩ = ν ⟨i, by omega⟩ :=
        (rotLeft_of_ge_lt ν _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)).trans
          (congrArg ν (Fin.ext (by dsimp; omega)))
      rw [hm1, hi_val, rotLeft_end ν (by omega) (by omega)] at h2
      have := h1 ⟨m + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega); omega
    · rfl
  · rw [Matrix.mulVec_zero]

/-- Killing identity from the proof of Lemma 3.11 (`\label{1126pm816}`, line 1664):
$(\mathbf{B}_{k+2} \mathfrak{A}_k \mathbf{B}'_{k+1})(\mathbf{B}_{k+2}\cdots\mathbf{B}_1) =
\mathbf{0}$ for $k + 2 \le n - 1$. -/
theorem lemma_3_11_kill {n N : ℕ} (R : Type*) [CommRing R] {k : ℕ} (hk : k + 2 ≤ n - 1) :
    (matBNat n N R (k + 2) * frakA n N R k * matB'Nat n N R (k + 1)) *
      descProd (matBNat n N R) 1 (k + 2) = 0 := by
  have h10 := lemma_3_10_frakA_mul_matB' R (n := n) (N := N) (k := k + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at h10
  rw [Matrix.mul_assoc (matBNat n N R (k + 2)), h10, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_eq_zero fun i hi ↦ shifted_kill_single R (s := 0) (m := k + 1)
    (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 hk

private theorem pairwiseBC_shiftStep {n N : ℕ}
    (U : PosVec n → ℝ → Matrix (Word n N) (Word n N) ℂ) (hbc : pairwiseBC U)
    {j : ℕ} (hj : j + 1 < n) (X : PosVec n)
    (hX : X ⟨j + 1, hj⟩ = X ⟨j, by omega⟩ + 1) (t : ℝ) :
    U (shiftLeftAt X ⟨j + 1, hj⟩) t =
      matBNat n N ℂ (j + 1) * U (shiftLeftAt (shiftLeftAt X ⟨j + 1, hj⟩) ⟨j, by omega⟩) t +
        matB'Nat n N ℂ (j + 1) * U X t := by
  set X' := shiftLeftAt X ⟨j + 1, hj⟩
  have hidx : (⟨j + 1, hj⟩ : Fin n) = strandSucc ⟨j, by omega⟩ :=
    Fin.ext (val_strandSucc (⟨j, by omega⟩ : Fin (n - 1))).symm
  have hidx0 : (⟨j, by omega⟩ : Fin n) = strand ⟨j, by omega⟩ :=
    Fin.ext (val_strand (⟨j, by omega⟩ : Fin (n - 1))).symm
  have hX'eq : X' (strandSucc ⟨j, by omega⟩) = X' (strand ⟨j, by omega⟩) := by
    dsimp [X']; rw [← hidx, ← hidx0, shiftLeftAt_same,
      shiftLeftAt_of_ne _ (Fin.ne_of_val_ne (by dsimp; omega)), hX]; omega
  have hupd : Function.update X' (strandSucc ⟨j, by omega⟩)
      (X' (strandSucc ⟨j, by omega⟩) + 1) = X := by
    rw [← hidx]; funext q; by_cases hq : q = ⟨j + 1, hj⟩ <;> simp [X', hq]
  have hbc0 := hbc ⟨j, by omega⟩ X' t hX'eq
  have h1 : matBNat n N ℂ (j + 1) = matBOp n N ℂ ⟨j, by omega⟩ :=
    matBNat_eq_matBOp ℂ (by omega) (by omega)
  have h2 : matB'Nat n N ℂ (j + 1) = matB'Op n N ℂ ⟨j, by omega⟩ :=
    matB'Nat_eq_matB'Op ℂ (by omega) (by omega)
  rwa [hupd, ← hidx0, ← h1, ← h2] at hbc0

/-- Shifted cluster boundary reduction (generalization of Lemma 3.11, `\eqref{305pm816}`):
reduces `U (shiftLeftAt X ⟨s + l, _⟩) t` when `X` has a consecutive block on `s .. s + l`. -/
theorem lemma_3_11_shifted_cluster_bc {n N : ℕ}
    (U : PosVec n → ℝ → Matrix (Word n N) (Word n N) ℂ)
    (hbc : pairwiseBC U) {s l : ℕ} (hl : 1 ≤ l) (hsl : s + l < n)
    (X : PosVec n) (x : ℤ)
    (hX : ∀ (m : ℕ) (hm : m ≤ l), X ⟨s + m, by omega⟩ = x + m) (t : ℝ) :
    U (shiftLeftAt X ⟨s + l, hsl⟩) t =
      descProd (matBNat n N ℂ) (s + 1) (s + l) * U (blockShiftLeft X s (s + l)) t +
        (∑ i ∈ Finset.Icc (s + 1) (s + l), matMSwap n N ℂ i (s + l + 1)) * U X t := by
  induction l, hl using Nat.le_induction generalizing X with
  | base =>
    have hX0 : X ⟨s, by omega⟩ = x := by simpa using hX 0 (Nat.zero_le 1)
    have hbc0 := pairwiseBC_shiftStep U hbc hsl X
      (by rw [hX 1 le_rfl, hX0]; push_cast; ring) t
    have hshift : shiftLeftAt (shiftLeftAt X ⟨s + 1, hsl⟩) ⟨s, by omega⟩ =
        blockShiftLeft X s (s + 1) := by
      funext j; dsimp [blockShiftLeft]
      by_cases hj1 : j = ⟨s, by omega⟩
      · subst hj1; rw [shiftLeftAt_same, shiftLeftAt_of_ne _ (Fin.ne_of_val_ne (by dsimp; omega))]
        simp
      · by_cases hj2 : j = ⟨s + 1, hsl⟩
        · subst hj2; rw [shiftLeftAt_of_ne _ (Fin.ne_of_val_ne (by dsimp; omega)),
            shiftLeftAt_same]; simp
        · rw [shiftLeftAt_of_ne _ hj1, shiftLeftAt_of_ne _ hj2]
          simp [show ¬ (s ≤ j.1 ∧ j.1 ≤ s + 1) from fun ⟨ha, hb⟩ ↦
            (lt_or_eq_of_le ha).elim (fun _ ↦ hj2 (Fin.ext (by dsimp; omega)))
              (fun h ↦ hj1 (Fin.ext h.symm))]
    rw [hshift] at hbc0; simpa [descProd_self, Finset.Icc_self, matMSwap_self_succ] using hbc0
  | succ k hk ih =>
    set X' := shiftLeftAt X ⟨s + (k + 1), hsl⟩
    have hXk1 : X ⟨s + k + 1, by omega⟩ = X ⟨s + k, by omega⟩ + 1 := by
      rw [show (⟨s + k + 1, by omega⟩ : Fin n) = ⟨s + (k + 1), hsl⟩ from
        Fin.ext (by dsimp; omega), hX (k + 1) le_rfl, hX k (by omega)]
      push_cast; ring
    have hbc0 := pairwiseBC_shiftStep U hbc (j := s + k) (by omega) X hXk1 t
    have hX'def : shiftLeftAt X ⟨s + k + 1, by omega⟩ = X' :=
      congrArg (shiftLeftAt X) (Fin.ext (by dsimp; omega))
    rw [hX'def] at hbc0
    have hX'm : ∀ (m : ℕ) (hm : m ≤ k), X' ⟨s + m, by omega⟩ = x + m := fun m hm ↦ by
      dsimp [X']
      rw [shiftLeftAt_of_ne _ (Fin.ne_of_val_ne (by dsimp; omega))]
      exact hX m (by omega)
    have hih := ih (by omega) X' hX'm
    have hblock : blockShiftLeft X' s (s + k) = blockShiftLeft X s (s + (k + 1)) := by
      funext j; dsimp [blockShiftLeft, X']
      by_cases hj : j = ⟨s + (k + 1), hsl⟩
      · subst hj; simp
      · rw [shiftLeftAt_of_ne _ hj]
        simp [show (s ≤ j.1 ∧ j.1 ≤ s + k) ↔ (s ≤ j.1 ∧ j.1 ≤ s + (k + 1)) from
          ⟨fun ⟨ha, _⟩ ↦ ⟨ha, by omega⟩,
            fun ⟨ha, _⟩ ↦ ⟨ha, by have : j.1 ≠ s + (k + 1) := fun h ↦ hj (Fin.ext h); omega⟩⟩]
    rw [hblock] at hih
    set S := ∑ i ∈ Finset.Icc (s + 1) (s + k), matMSwap n N ℂ i (s + k + 1)
    set K := matBNat n N ℂ (s + k + 1) * S
    have hKsq : K ^ 2 = 0 := by
      rw [sq]; simp only [K, S, Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun i hi ↦
        shifted_pair_zero (n := n) (N := N) ℂ (m := s + k) (i := i) (j := j)
          (by have := (Finset.mem_Icc.mp hi).1; omega) (Finset.mem_Icc.mp hi).2
          (by have := (Finset.mem_Icc.mp hj).1; omega) (Finset.mem_Icc.mp hj).2 (by omega)
    have hKkill : K * descProd (matBNat n N ℂ) (s + 1) (s + (k + 1)) = 0 := by
      rw [show s + (k + 1) = s + k + 1 by omega]; simp only [K, S, Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_eq_zero fun i hi ↦
        shifted_kill_single ℂ (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 (by omega)
    have hKB' : (1 + K) * matB'Nat n N ℂ (s + k + 1) =
        ∑ i ∈ Finset.Icc (s + 1) (s + (k + 1)), matMSwap n N ℂ i (s + (k + 1) + 1) := by
      rw [Matrix.add_mul, Matrix.one_mul]
      have hsum : K * matB'Nat n N ℂ (s + k + 1) =
          ∑ i ∈ Finset.Icc (s + 1) (s + k), matMSwap n N ℂ i (s + k + 2) := by
        simp only [K, S, Matrix.mul_sum, Matrix.sum_mul]
        exact Finset.sum_congr rfl fun i hi ↦ matB_mul_matMSwap_mul_matB' n N ℂ
          (by have := (Finset.mem_Icc.mp hi).1; omega)
          (by have := (Finset.mem_Icc.mp hi).2; omega)
      rw [hsum, ← matMSwap_self_succ n N ℂ (s + k + 1), show s + (k + 1) = s + k + 1 by omega,
        Finset.sum_Icc_succ_top (by omega : s + 1 ≤ s + k + 1), add_comm]
    have hdesc : matBNat n N ℂ (s + k + 1) * descProd (matBNat n N ℂ) (s + 1) (s + k) =
        descProd (matBNat n N ℂ) (s + 1) (s + (k + 1)) := by
      simpa [Nat.add_assoc] using
        (descProd_succ_right (matBNat n N ℂ) (lo := s + 1) (hi := s + k) (by omega)).symm
    have hlin : (1 - K) * U X' t =
        descProd (matBNat n N ℂ) (s + 1) (s + (k + 1)) * U (blockShiftLeft X s (s + (k + 1))) t +
          matB'Nat n N ℂ (s + k + 1) * U X t := by
      rw [Matrix.sub_mul, Matrix.one_mul]; conv_lhs => arg 1; rw [hbc0, hih]
      rw [Matrix.mul_add, ← Matrix.mul_assoc, hdesc, ← Matrix.mul_assoc]; simp only [K]; abel
    calc U X' t = (1 + K) * ((1 - K) * U X' t) := by
            rw [← Matrix.mul_assoc, one_add_mul_one_sub_of_sq_zero hKsq, Matrix.one_mul]
      _ = _ := by
            rw [hlin, Matrix.mul_add, ← Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul,
              hKkill, add_zero, ← Matrix.mul_assoc, hKB']

/-- Lemma 3.11 (`\label{1126pm816}`, `\eqref{305pm816}`): cluster boundary reduction for an
initial consecutive block $(x, x + 1, \dots, x + l)$. -/
theorem lemma_3_11_cluster_bc {n N : ℕ}
    (U : PosVec n → ℝ → Matrix (Word n N) (Word n N) ℂ)
    (hbc : pairwiseBC U) {l : ℕ} (hl : 1 ≤ l) (hln : l < n)
    (X : PosVec n) (x : ℤ)
    (hX : ∀ (m : ℕ) (hm : m ≤ l), X ⟨m, by omega⟩ = x + m) (t : ℝ) :
    U (shiftLeftAt X ⟨l, hln⟩) t =
      descProd (matBNat n N ℂ) 1 l * U (blockShiftLeft X 0 l) t +
        (∑ i ∈ Finset.Icc 1 l, matMSwap n N ℂ i (l + 1)) * U X t := by
  simpa using lemma_3_11_shifted_cluster_bc U hbc (s := 0) hl (by omega) X x
    (fun m hm ↦ by simpa [Nat.zero_add] using hX m hm) t

end Papers.arxiv_2509_00830
