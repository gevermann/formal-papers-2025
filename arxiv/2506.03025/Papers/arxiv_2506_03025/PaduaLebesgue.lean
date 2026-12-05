module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovico Bruni Bruno, Francesco Dell'Accio,
   Wolfgang Erb, Federico Nudo, "Bivariate polynomial histopolation techniques on Padua, Fekete
   and Leja triangles", arXiv:2506.03025, https://arxiv.org/abs/2506.03025v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03025.PaduaNodes
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Asymptotic `O((ln m)²)` Bound on the Padua Nodal Lebesgue Constant

Proof of the `O((ln m)²)` bound (`m ≥ 2`) for the nodal Lebesgue constant
`paduaNodalLebesgueConst` on `[-1, 1]²` under standard Lean axioms, using trigonometric kernel
summation bounds on the Clenshaw–Curtis parity grid.

## Main declarations

* `Papers.arxiv_2506_03025.paduaLebesgueConstFactor`, `paduaLebesgueConstFactor_def`,
  `paduaLebesgueConstFactor_pos`: explicit positive factor (`20000`) for the logarithmic bound.
* `paduaNodalLebesgueConst_le`, `exists_paduaNodalLebesgueConst_le_mul_log_sq`:
  explicit and existential `O((ln m)²)` upper bounds on `paduaNodalLebesgueConst m` for `m ≥ 2`.

## Source correspondence

* `paper.tex` (`arXiv:2506.03025v1`): Section 2.2
  (`O((ln m)²)` Lebesgue constant bound for the Padua points).
-/

@[expose] public section

namespace Papers.arxiv_2506_03025

open scoped BigOperators

private lemma two_mul_sin_mul_cos (x y : ℝ) :
    2 * Real.sin x * Real.cos y = Real.sin (y + x) - Real.sin (y - x) := by
  rw [Real.sin_add, Real.sin_sub]; ring

private noncomputable def trigKernelBound (M s : ℝ) : ℝ := if |s| ≤ 1 / M then M else 1 / |s|
private noncomputable def tkb (m : ℕ) (s : ℝ) : ℝ := trigKernelBound (m + 1 : ℝ) (Real.sin s)
private lemma trigKernelBound_nonneg {M : ℝ} (hM : 0 < M) (s : ℝ) : 0 ≤ trigKernelBound M s := by
  dsimp [trigKernelBound]; split_ifs <;> positivity
private lemma tkb_nonneg (m : ℕ) (s : ℝ) : 0 ≤ tkb m s :=
  trigKernelBound_nonneg (by positivity : (0 : ℝ) < m + 1) _
private lemma tkb_neg (m : ℕ) (s : ℝ) : tkb m (-s) = tkb m s := by simp [tkb, trigKernelBound]
private lemma trigKernelBound_le_self {M : ℝ} (hM : 0 < M) (s : ℝ) : trigKernelBound M s ≤ M := by
  dsimp [trigKernelBound]; split_ifs with h
  · exact le_rfl
  · have ht := lt_of_not_ge h
    exact (div_le_iff₀ (lt_trans (by positivity) ht)).mpr (by rw [div_lt_iff₀ hM] at ht; linarith)
private lemma trigKernelBound_le_inv_abs {M s : ℝ} (hM : 0 < M) (hs : s ≠ 0) :
    trigKernelBound M s ≤ 1 / |s| := by
  dsimp [trigKernelBound]; split_ifs with h
  · exact (le_div_iff₀ (abs_pos.mpr hs)).mpr (by rw [le_div_iff₀ hM] at h; linarith)
  · exact le_rfl

private lemma abs_sum_cos_le_tkb {m N : ℕ} (hNM : N ≤ m + 1) (γ δ : ℝ) :
    |∑ k ∈ Finset.range N, Real.cos ((k : ℝ) * γ + δ)| ≤ tkb m (γ / 2) := by
  have hNM' : (N : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast hNM
  dsimp only [tkb, trigKernelBound]; split_ifs with hs
  · exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
      Real.abs_cos_le_one _)).trans (by simpa using hNM')
  · have hs_pos : 0 < |Real.sin (γ / 2)| := lt_of_le_of_lt (by positivity) (lt_of_not_ge hs)
    have htel : 2 * Real.sin (γ / 2) * ∑ k ∈ Finset.range N, Real.cos ((k : ℝ) * γ + δ) =
        Real.sin (((N : ℝ) - 1 / 2) * γ + δ) - Real.sin (-(1 / 2 : ℝ) * γ + δ) := by
      rw [Finset.mul_sum]
      have ht : ∀ k : ℕ, 2 * Real.sin (γ / 2) * Real.cos ((k : ℝ) * γ + δ) =
          Real.sin (((k + 1 : ℕ) : ℝ) * γ - γ / 2 + δ) - Real.sin ((k : ℝ) * γ - γ / 2 + δ) :=
        fun k ↦ by rw [two_mul_sin_mul_cos, Nat.cast_add, Nat.cast_one]; congr 2 <;> ring
      simp_rw [ht, Finset.sum_range_sub (fun k : ℕ ↦ Real.sin ((k : ℝ) * γ - γ / 2 + δ))]
      congr 2 <;> push_cast <;> ring
    have hbd : 2 * |Real.sin (γ / 2)| *
        |∑ k ∈ Finset.range N, Real.cos ((k : ℝ) * γ + δ)| ≤ 2 := by
      rw [show 2 * |Real.sin (γ / 2)| * |∑ k ∈ Finset.range N, Real.cos ((k : ℝ) * γ + δ)| =
          |2 * Real.sin (γ / 2) * ∑ k ∈ Finset.range N, Real.cos ((k : ℝ) * γ + δ)| by
        rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)], htel]
      exact (abs_sub _ _).trans ((add_le_add (Real.abs_sin_le_one _)
        (Real.abs_sin_le_one _)).trans_eq (by norm_num))
    rw [le_div_iff₀ hs_pos]; linarith

private lemma abs_sum_sin_le_tkb {m N : ℕ} (hNM : N ≤ m + 1) (γ δ : ℝ) :
    |∑ k ∈ Finset.range N, Real.sin ((k : ℝ) * γ + δ)| ≤ tkb m (γ / 2) := by
  have heq : ∑ k ∈ Finset.range N, Real.sin ((k : ℝ) * γ + δ) =
      ∑ k ∈ Finset.range N, Real.cos ((k : ℝ) * γ + (δ - Real.pi / 2)) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← add_sub_assoc, Real.cos_sub_pi_div_two]
  rw [heq]; exact abs_sum_cos_le_tkb hNM γ (δ - Real.pi / 2)

private noncomputable def phiSum (m : ℕ) (α β : ℝ) : ℝ :=
  ∑ idx : PaduaIndex m, Real.cos ((idx.1.1 : ℝ) * α + (idx.1.2 : ℝ) * β)
private lemma phiSum_eq_diag (m : ℕ) (α β : ℝ) : phiSum m α β =
    ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
      Real.cos (((k - j : ℕ) : ℝ) * α + (j : ℝ) * β) := by
  rw [phiSum, Finset.sum_sigma']
  exact Finset.sum_bij (fun idx _ ↦ ⟨idx.1.1 + idx.1.2, idx.1.2⟩)
    (fun idx _ ↦ by
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]; dsimp; have := idx.2; omega)
    (fun idx₁ _ idx₂ _ heq ↦ Subtype.ext (Prod.ext (by
      have h1 := congrArg Sigma.fst heq; have h2 := congrArg Sigma.snd heq; dsimp at h1 h2; omega)
      (congrArg Sigma.snd heq)))
    (fun p hp ↦ by
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
      exact ⟨⟨(p.1 - p.2, p.2), by omega⟩, Finset.mem_univ _,
        Sigma.ext (by dsimp; omega) (by simp)⟩) (fun idx _ ↦ by dsimp; rw [Nat.add_sub_cancel])
private lemma phiSum_eq_rows (m : ℕ) (α β : ℝ) : phiSum m α β =
    ∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m + 1 - j),
      Real.cos ((i : ℝ) * α + (j : ℝ) * β) := by
  rw [phiSum, Finset.sum_sigma']
  exact Finset.sum_bij (fun idx _ ↦ ⟨idx.1.2, idx.1.1⟩)
    (fun idx _ ↦ by
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]; dsimp; have := idx.2; omega)
    (fun _ _ _ _ heq ↦ Subtype.ext (Prod.ext (congrArg Sigma.snd heq) (congrArg Sigma.fst heq)))
    (fun p hp ↦ by
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
      exact ⟨⟨(p.2, p.1), by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma abs_phiSum_le (m : ℕ) (α β : ℝ) :
    |phiSum m α β| ≤ tkb m ((α - β) / 2) * (tkb m (α / 2) + tkb m (β / 2)) := by
  have hm1 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  by_cases hs : |Real.sin ((α - β) / 2)| ≤ 1 / (m + 1 : ℝ)
  · have hB : tkb m ((α - β) / 2) = (m + 1 : ℝ) := by
      dsimp [tkb, trigKernelBound]; rw [ite_eq_left_iff.mpr fun h ↦ (h hs).elim]
    rw [hB, phiSum_eq_rows]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ ↦ tkb m (α / 2)) fun j hj ↦
        abs_sum_cos_le_tkb (by have := Finset.mem_range.mp hj; omega) α _).trans ?_)
    simpa [mul_add] using mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (a := tkb m (α / 2)) (tkb_nonneg m (β / 2))) hm1.le
  · have hs_pos : 0 < |Real.sin ((α - β) / 2)| := lt_of_le_of_lt (by positivity) (lt_of_not_ge hs)
    have hB : tkb m ((α - β) / 2) = 1 / |Real.sin ((α - β) / 2)| := by
      dsimp [tkb, trigKernelBound]; rw [ite_eq_right_iff.mpr fun h ↦ (hs h).elim]
    rw [hB, phiSum_eq_diag]
    have htel : 2 * Real.sin ((α - β) / 2) * ∑ k ∈ Finset.range (m + 1),
        ∑ j ∈ Finset.range (k + 1), Real.cos (((k - j : ℕ) : ℝ) * α + (j : ℝ) * β) =
        (∑ k ∈ Finset.range (m + 1), Real.sin ((k : ℝ) * α + (α - β) / 2)) -
          (∑ k ∈ Finset.range (m + 1), Real.sin ((k : ℝ) * β - (α - β) / 2)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      have ht : ∀ j ∈ Finset.range (k + 1),
          2 * Real.sin ((α - β) / 2) * Real.cos (((k - j : ℕ) : ℝ) * α + (j : ℝ) * β) =
            Real.sin ((k : ℝ) * α - ((j : ℝ) - 1 / 2) * (α - β)) -
              Real.sin ((k : ℝ) * α - (((j + 1 : ℕ) : ℝ) - 1 / 2) * (α - β)) := fun j hj ↦ by
        rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), Nat.cast_add, Nat.cast_one,
          two_mul_sin_mul_cos]; congr 2 <;> ring
      rw [Finset.sum_congr rfl ht,
        Finset.sum_range_sub' (fun j : ℕ ↦ Real.sin ((k : ℝ) * α - ((j : ℝ) - 1 / 2) * (α - β))),
        Nat.cast_zero, Nat.cast_add, Nat.cast_one]; congr 1 <;> congr 1 <;> ring
    have hbd_all : 2 * |Real.sin ((α - β) / 2)| *
        |∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
          Real.cos (((k - j : ℕ) : ℝ) * α + (j : ℝ) * β)| ≤ tkb m (α / 2) + tkb m (β / 2) := by
      rw [show 2 * |Real.sin ((α - β) / 2)| * |∑ k ∈ Finset.range (m + 1),
            ∑ j ∈ Finset.range (k + 1), Real.cos (((k - j : ℕ) : ℝ) * α + (j : ℝ) * β)| =
          |2 * Real.sin ((α - β) / 2) * ∑ k ∈ Finset.range (m + 1),
            ∑ j ∈ Finset.range (k + 1), Real.cos (((k - j : ℕ) : ℝ) * α + (j : ℝ) * β)| by
        rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)], htel]
      exact (abs_sub _ _).trans (add_le_add (abs_sum_sin_le_tkb (m := m) le_rfl α ((α - β) / 2))
        (by simpa [sub_eq_add_neg] using abs_sum_sin_le_tkb (m := m) le_rfl β (-((α - β) / 2))))
    have hpos : 0 ≤ |Real.sin ((α - β) / 2)| *
        |∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
          Real.cos (((k - j : ℕ) : ℝ) * α + (j : ℝ) * β)| :=
      mul_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [one_div_mul_eq_div, le_div_iff₀ hs_pos, mul_comm]; linarith

private noncomputable def psiSum (m : ℕ) (α β : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (phiSum m α β + phiSum m α (-β))
private lemma psiSum_eq (m : ℕ) (α β : ℝ) : psiSum m α β =
    ∑ idx : PaduaIndex m, Real.cos ((idx.1.1 : ℝ) * α) * Real.cos ((idx.1.2 : ℝ) * β) := by
  rw [psiSum, phiSum, phiSum, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun idx _ ↦ by
    rw [mul_neg, ← sub_eq_add_neg, Real.cos_add, Real.cos_sub]; ring
private lemma abs_psiSum_le (m : ℕ) (α β : ℝ) : |psiSum m α β| ≤ (1 / 2 : ℝ) *
    (tkb m ((α - β) / 2) + tkb m ((α + β) / 2)) * (tkb m (α / 2) + tkb m (β / 2)) := by
  rw [psiSum, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 := abs_phiSum_le m α β; have h2 := abs_phiSum_le m α (-β)
  rw [show (α - -β) / 2 = (α + β) / 2 by ring, neg_div, tkb_neg] at h2
  have hle := abs_add_le (phiSum m α β) (phiSum m α (-β)); nlinarith

private noncomputable def paduaKernelMajorant (m : ℕ) (θ φ θa φb : ℝ) : ℝ :=
  |psiSum m (θ + θa) (φ + φb)| + |psiSum m (θ + θa) (φ - φb)| +
    |psiSum m (θ - θa) (φ + φb)| + |psiSum m (θ - θa) (φ - φb)| +
    (tkb m ((φ + φb) / 2) + tkb m ((φ - φb) / 2) +
      tkb m ((θ + θa) / 2) + tkb m ((θ - θa) / 2) + 2)
private lemma paduaKernelMajorant_nonneg (m : ℕ) (θ φ θa φb : ℝ) :
    0 ≤ paduaKernelMajorant m θ φ θa φb := by
  dsimp [paduaKernelMajorant]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (abs_nonneg _)) (abs_nonneg _)) (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (tkb_nonneg m _) (tkb_nonneg m _)) (tkb_nonneg m _)) (tkb_nonneg m _)) (by norm_num))
private lemma sum_paduaIndex_fst_zero (m : ℕ) (f : ℕ → ℝ) :
    ∑ idx : PaduaIndex m, (if idx.1.1 = 0 then (1 : ℝ) else 0) * f idx.1.2 =
      ∑ j ∈ Finset.range (m + 1), f j := by
  rw [show ∑ idx : PaduaIndex m, (if idx.1.1 = 0 then (1 : ℝ) else 0) * f idx.1.2 =
      ∑ idx ∈ Finset.univ.filter (fun idx : PaduaIndex m ↦ idx.1.1 = 0), f idx.1.2 by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun idx _ ↦ by split_ifs <;> simp]
  exact Finset.sum_bij (fun idx _ ↦ idx.1.2)
    (fun idx h ↦ Finset.mem_range.mpr (by have := idx.2; have := (Finset.mem_filter.mp h).2; omega))
    (fun idx₁ h₁ idx₂ h₂ heq ↦ Subtype.ext (Prod.ext (by
      have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; omega) heq))
    (fun j hj ↦ ⟨⟨(0, j), by rw [Finset.mem_range] at hj; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩) (fun _ _ ↦ rfl)
private lemma sum_paduaIndex_eq_ite_val (m : ℕ) (a : PaduaIndex m) (c : ℝ) :
    ∑ idx : PaduaIndex m, (if idx.1.1 = a.1.1 ∧ idx.1.2 = a.1.2 then c else 0) = c := by
  have hif : ∀ idx : PaduaIndex m, (if idx.1.1 = a.1.1 ∧ idx.1.2 = a.1.2 then c else 0) =
      if idx = a then c else 0 := fun idx ↦ by
    by_cases h : idx.1.1 = a.1.1 ∧ idx.1.2 = a.1.2
    · simp [show idx = a from Subtype.ext (Prod.ext h.1 h.2)]
    · simp [h, show idx ≠ a from fun heq ↦ h ⟨congrArg (fun p : PaduaIndex m ↦ p.1.1) heq,
        congrArg (fun p : PaduaIndex m ↦ p.1.2) heq⟩]
  rw [Finset.sum_congr rfl fun idx _ ↦ hif idx, Finset.sum_ite_eq' Finset.univ a (fun _ ↦ c)]
  exact ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ _)).elim

private lemma paduaKernel_abs_le {m : ℕ} (hm : 1 ≤ m) (θ φ θa φb : ℝ) :
    |∑ idx : PaduaIndex m, (lobattoDiagWt (m + 1) idx.1.1 * lobattoDiagWt m idx.1.2)⁻¹ *
        Real.cos ((idx.1.1 : ℝ) * θa) * Real.cos ((idx.1.2 : ℝ) * φb) *
        Real.cos ((idx.1.1 : ℝ) * θ) * Real.cos ((idx.1.2 : ℝ) * φ)| ≤
      paduaKernelMajorant m θ φ θa φb := by
  let eps0 : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 2
  let d0 : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
  have heps_wt : ∀ idx : PaduaIndex m,
      (lobattoDiagWt (m + 1) idx.1.1 * lobattoDiagWt m idx.1.2)⁻¹ =
        eps0 idx.1.1 * eps0 idx.1.2 - (if idx.1.1 = 0 ∧ idx.1.2 = m then (1 : ℝ) else 0) := by
    intro idx; have h := idx.2; rw [lobattoDiagWt_def, lobattoDiagWt_def]; dsimp [eps0]
    by_cases hi0 : idx.1.1 = 0 <;> by_cases hjm : idx.1.2 = m <;> by_cases hj0 : idx.1.2 = 0
    all_goals try omega
    all_goals simp [hi0, hjm, hj0, show idx.1.1 ≠ m + 1 by omega, show m ≠ 0 by omega,
      show 0 ≠ m by omega]
    norm_num
  have hT_prod : ∀ (n : ℕ) (u v : ℝ), eps0 n * Real.cos ((n : ℝ) * u) * Real.cos ((n : ℝ) * v) =
      (Real.cos ((n : ℝ) * (u + v)) + Real.cos ((n : ℝ) * (u - v))) - d0 n := fun n u v ↦ by
    dsimp [eps0, d0]; by_cases hn : n = 0
    · subst hn; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (hn h).elim, ite_eq_right_iff.mpr fun h ↦ (hn h).elim,
        show (n : ℝ) * (u + v) = (n : ℝ) * u + (n : ℝ) * v by ring,
        show (n : ℝ) * (u - v) = (n : ℝ) * u - (n : ℝ) * v by ring, Real.cos_add, Real.cos_sub]
      ring
  have hterm : ∀ idx : PaduaIndex m,
      (lobattoDiagWt (m + 1) idx.1.1 * lobattoDiagWt m idx.1.2)⁻¹ *
        Real.cos ((idx.1.1 : ℝ) * θa) * Real.cos ((idx.1.2 : ℝ) * φb) *
        Real.cos ((idx.1.1 : ℝ) * θ) * Real.cos ((idx.1.2 : ℝ) * φ) =
      (Real.cos ((idx.1.1 : ℝ) * (θ + θa)) + Real.cos ((idx.1.1 : ℝ) * (θ - θa)) - d0 idx.1.1) *
        (Real.cos ((idx.1.2 : ℝ) * (φ + φb)) + Real.cos ((idx.1.2 : ℝ) * (φ - φb)) - d0 idx.1.2) -
        (if idx.1.1 = 0 ∧ idx.1.2 = m then
          Real.cos ((m : ℝ) * φ) * Real.cos ((m : ℝ) * φb) else 0) := by
    rintro ⟨⟨i, j⟩, hij⟩; have hw := heps_wt ⟨(i, j), hij⟩; dsimp at hw ⊢
    by_cases h0m : i = 0 ∧ j = m
    · have hB := hT_prod m φ φb; rw [hw]
      simp only [h0m.1, h0m.2, eps0, d0, ↓reduceIte, and_self, show m ≠ 0 by omega,
        Nat.cast_zero, zero_mul, Real.cos_zero] at hB ⊢; linarith
    · have hA := hT_prod i θ θa; have hB := hT_prod j φ φb
      rw [hw, ite_eq_right_iff.mpr fun h ↦ (h0m h).elim,
        ite_eq_right_iff.mpr fun h ↦ (h0m h).elim, sub_zero, ← hA, ← hB]; ring
  have hd0j : ∑ idx : PaduaIndex m,
      d0 idx.1.1 * (Real.cos ((idx.1.2 : ℝ) * (φ + φb)) + Real.cos ((idx.1.2 : ℝ) * (φ - φb))) =
      ∑ j ∈ Finset.range (m + 1),
        (Real.cos ((j : ℝ) * (φ + φb)) + Real.cos ((j : ℝ) * (φ - φb))) :=
    sum_paduaIndex_fst_zero m fun j ↦ Real.cos ((j : ℝ) * (φ + φb)) + Real.cos ((j : ℝ) * (φ - φb))
  have hd0i : ∑ idx : PaduaIndex m,
      d0 idx.1.2 * (Real.cos ((idx.1.1 : ℝ) * (θ + θa)) + Real.cos ((idx.1.1 : ℝ) * (θ - θa))) =
      ∑ i ∈ Finset.range (m + 1),
        (Real.cos ((i : ℝ) * (θ + θa)) + Real.cos ((i : ℝ) * (θ - θa))) := by
    rw [← sum_paduaIndex_fst_zero m fun i ↦
        Real.cos ((i : ℝ) * (θ + θa)) + Real.cos ((i : ℝ) * (θ - θa))]
    exact Fintype.sum_equiv (Equiv.subtypeEquiv (Equiv.prodComm ℕ ℕ) fun _ ↦ by simp [add_comm])
      _ _ fun _ ↦ rfl
  have hd00 : |∑ idx : PaduaIndex m, d0 idx.1.1 * d0 idx.1.2 -
      ∑ idx : PaduaIndex m, (if idx.1.1 = 0 ∧ idx.1.2 = m then
        Real.cos ((m : ℝ) * φ) * Real.cos ((m : ℝ) * φb) else 0)| ≤ 2 := by
    rw [show ∑ idx : PaduaIndex m, d0 idx.1.1 * d0 idx.1.2 = 1 by
      simp_rw [show ∀ idx : PaduaIndex m, d0 idx.1.1 * d0 idx.1.2 =
          if idx.1.1 = 0 ∧ idx.1.2 = 0 then (1 : ℝ) else 0 from fun idx ↦ by
        dsimp [d0]; by_cases h1 : idx.1.1 = 0 <;> by_cases h2 : idx.1.2 = 0 <;> simp [h1, h2]]
      exact sum_paduaIndex_eq_ite_val m ⟨(0, 0), by omega⟩ 1,
      sum_paduaIndex_eq_ite_val m ⟨(0, m), by omega⟩
        (Real.cos ((m : ℝ) * φ) * Real.cos ((m : ℝ) * φb))]
    refine (abs_sub _ _).trans ?_; rw [abs_one, abs_mul]
    nlinarith [Real.abs_cos_le_one ((m : ℝ) * φ), Real.abs_cos_le_one ((m : ℝ) * φb),
      abs_nonneg (Real.cos ((m : ℝ) * φ)), abs_nonneg (Real.cos ((m : ℝ) * φb))]
  rw [show ∑ idx : PaduaIndex m, (lobattoDiagWt (m + 1) idx.1.1 * lobattoDiagWt m idx.1.2)⁻¹ *
        Real.cos ((idx.1.1 : ℝ) * θa) * Real.cos ((idx.1.2 : ℝ) * φb) *
        Real.cos ((idx.1.1 : ℝ) * θ) * Real.cos ((idx.1.2 : ℝ) * φ) =
      (psiSum m (θ + θa) (φ + φb) + psiSum m (θ + θa) (φ - φb) +
        psiSum m (θ - θa) (φ + φb) + psiSum m (θ - θa) (φ - φb)) -
      (∑ j ∈ Finset.range (m + 1), Real.cos ((j : ℝ) * (φ + φb) + 0) +
        ∑ j ∈ Finset.range (m + 1), Real.cos ((j : ℝ) * (φ - φb) + 0)) -
      (∑ i ∈ Finset.range (m + 1), Real.cos ((i : ℝ) * (θ + θa) + 0) +
        ∑ i ∈ Finset.range (m + 1), Real.cos ((i : ℝ) * (θ - θa) + 0)) +
      (∑ idx : PaduaIndex m, d0 idx.1.1 * d0 idx.1.2 -
        ∑ idx : PaduaIndex m, (if idx.1.1 = 0 ∧ idx.1.2 = m then
          Real.cos ((m : ℝ) * φ) * Real.cos ((m : ℝ) * φb) else 0)) by
    simp only [hterm, fun a b c d e f : ℝ ↦ (by ring : (a + b - e) * (c + d - f) =
        a * c + a * d + b * c + b * d - e * (c + d) - f * (a + b) + e * f),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← psiSum_eq]
    rw [hd0j, hd0i]; simp only [Finset.sum_add_distrib, add_zero]; ring]
  have htri : ∀ a b c d e f g h' k : ℝ, |a + b + c + d - (e + f) - (g + h') + k| ≤
      |a| + |b| + |c| + |d| + (|e| + |f| + |g| + |h'| + |k|) := fun a b c d e f g h' k ↦
    ((abs_add_le _ k).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_add_le _ d).trans (add_le_add ((abs_add_le _ c).trans
        (add_le_add (abs_add_le a b) le_rfl)) le_rfl)) (abs_add_le e f)))
      (abs_add_le g h'))) le_rfl)).trans_eq (by ring)
  have h1 := abs_sum_cos_le_tkb (m := m) le_rfl (φ + φb) 0
  have h2 := abs_sum_cos_le_tkb (m := m) le_rfl (φ - φb) 0
  have h3 := abs_sum_cos_le_tkb (m := m) le_rfl (θ + θa) 0
  have h4 := abs_sum_cos_le_tkb (m := m) le_rfl (θ - θa) 0
  dsimp [paduaKernelMajorant]; exact (htri _ _ _ _ _ _ _ _ _).trans (by linarith)

private lemma sum_trigKernelBound_shifted_piece {N : ℕ} (hN : 1 ≤ N) {M : ℝ} (hMN : (N : ℝ) ≤ M)
    (u t : Fin (N + 1) → ℝ) (S : Finset (Fin (N + 1)))
    (ht_mem : ∀ r ∈ S, t r ∈ Set.Icc 0 (Real.pi / 2))
    (hsin : ∀ r ∈ S, |Real.sin (u r)| = Real.sin (t r))
    (hsep : ∀ r₁ ∈ S, ∀ r₂ ∈ S, r₁ ≠ r₂ → Real.pi / (2 * (N : ℝ)) ≤ |t r₁ - t r₂|) :
    ∑ r ∈ S, trigKernelBound M (Real.sin (u r)) ≤ M + (N : ℝ) * (1 + Real.log (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hM_pos : 0 < M := lt_of_lt_of_le hN_pos hMN
  set δ : ℝ := Real.pi / (2 * (N : ℝ)); have hδ_pos : 0 < δ := by positivity
  let κ : Fin (N + 1) → ℕ := fun r ↦ Nat.floor (t r / δ)
  have hκ_inj : Set.InjOn κ S := fun r₁ hr₁ r₂ hr₂ heq ↦ by
    by_contra hne
    have := Nat.floor_le (div_nonneg (ht_mem r₁ hr₁).1 hδ_pos.le)
    have := Nat.lt_floor_add_one (t r₁ / δ)
    have := Nat.floor_le (div_nonneg (ht_mem r₂ hr₂).1 hδ_pos.le)
    have := Nat.lt_floor_add_one (t r₂ / δ)
    have hd : |t r₁ / δ - t r₂ / δ| < 1 := abs_lt.mpr
      ⟨by linarith [show (κ r₁ : ℝ) = κ r₂ by exact_mod_cast heq],
       by linarith [show (κ r₁ : ℝ) = κ r₂ by exact_mod_cast heq]⟩
    rw [← sub_div, abs_div, abs_of_pos hδ_pos, div_lt_one hδ_pos] at hd
    linarith [hsep r₁ hr₁ r₂ hr₂ hne]
  have hκ_le : ∀ r ∈ S, κ r ≤ N := fun r hr ↦ Nat.lt_succ_iff.mp ((Nat.floor_lt
    (div_nonneg (ht_mem r hr).1 hδ_pos.le)).mpr (by
      push_cast; exact lt_of_le_of_lt ((div_le_iff₀ hδ_pos).mpr (by
        rw [show (N : ℝ) * δ = Real.pi / 2 by dsimp [δ]; field_simp [hN_pos.ne']]
        exact (ht_mem r hr).2)) (lt_add_one _)))
  let Szero := S.filter fun r ↦ κ r = 0; let Spos := S.filter fun r ↦ 1 ≤ κ r
  have hsplit : S = Szero ∪ Spos := by
    ext r; simp only [Szero, Spos, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hr ↦ if h : κ r = 0 then Or.inl ⟨hr, h⟩ else Or.inr ⟨hr, Nat.pos_of_ne_zero h⟩,
      fun h ↦ h.elim And.left And.left⟩
  have hS0_bd : ∑ r ∈ Szero, trigKernelBound M (Real.sin (u r)) ≤ M :=
    (Finset.sum_le_sum fun _ _ ↦ trigKernelBound_le_self hM_pos _).trans (by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_of_le_one_left hM_pos.le (by
        exact_mod_cast Finset.card_le_one.mpr fun a ha b hb ↦ hκ_inj (Finset.mem_filter.mp ha).1
          (Finset.mem_filter.mp hb).1 (by rw [(Finset.mem_filter.mp ha).2,
            (Finset.mem_filter.mp hb).2])))
  have hSp_bd : ∑ r ∈ Spos, trigKernelBound M (Real.sin (u r)) ≤
      (N : ℝ) * (1 + Real.log (N : ℝ)) := by
    have hSp_term : ∀ r ∈ Spos, trigKernelBound M (Real.sin (u r)) ≤ (N : ℝ) * (κ r : ℝ)⁻¹ := by
      intro r hr; have hrS := (Finset.mem_filter.mp hr).1; have hκ1 := (Finset.mem_filter.mp hr).2
      have hκ_pos : (0 : ℝ) < (κ r : ℝ) := Nat.cast_pos.mpr hκ1
      have ht_ge : (κ r : ℝ) * δ ≤ t r := (le_div_iff₀ hδ_pos).mp (Nat.floor_le
        (div_nonneg (ht_mem r hrS).1 hδ_pos.le))
      have hsin_ge : (κ r : ℝ) / (N : ℝ) ≤ |Real.sin (u r)| := by
        rw [hsin r hrS]; have := Real.mul_le_sin (ht_mem r hrS).1 (ht_mem r hrS).2
        have hmul : (κ r : ℝ) / (N : ℝ) = 2 / Real.pi * ((κ r : ℝ) * δ) := by
          dsimp [δ]; field_simp [Real.pi_ne_zero, hN_pos.ne']
        linarith [mul_le_mul_of_nonneg_left ht_ge (by positivity : 0 ≤ 2 / Real.pi)]
      have hs_pos : 0 < |Real.sin (u r)| := lt_of_lt_of_le (by positivity) hsin_ge
      refine (trigKernelBound_le_inv_abs hM_pos (abs_pos.mp hs_pos)).trans ?_
      rw [one_div, inv_le_iff_one_le_mul₀ hs_pos]
      exact le_trans (le_of_eq (by field_simp [hN_pos.ne', hκ_pos.ne']))
        (mul_le_mul_of_nonneg_left hsin_ge (by positivity))
    refine (Finset.sum_le_sum hSp_term).trans ?_; rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hN_pos.le
    have himg : ∑ r ∈ Spos, (κ r : ℝ)⁻¹ ≤ ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ := by
      rw [← Finset.sum_image (f := fun k : ℕ ↦ (k : ℝ)⁻¹) fun a ha b hb ↦
        hκ_inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ by positivity)
      rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hr).2, hκ_le r (Finset.mem_filter.mp hr).1⟩
    have hharm := harmonic_le_one_add_log N; rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hharm
    simp only [Rat.cast_inv, Rat.cast_natCast] at hharm; linarith
  have := Finset.sum_union_inter (s₁ := Szero) (s₂ := Spos)
    (f := fun r ↦ trigKernelBound M (Real.sin (u r)))
  have := Finset.sum_nonneg (s := Szero ∩ Spos) fun r _ ↦
    trigKernelBound_nonneg hM_pos (Real.sin (u r))
  rw [hsplit]; linarith

private lemma sum_trigKernelBound_strip {N : ℕ} (hN : 1 ≤ N) {M : ℝ} (hMN : (N : ℝ) ≤ M)
    (u w : Fin (N + 1) → ℝ) (S : Finset (Fin (N + 1)))
    (hw_mem : ∀ r ∈ S, w r ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hsin : ∀ r ∈ S, |Real.sin (u r)| = |Real.sin (w r)|)
    (hsep : ∀ r₁ ∈ S, ∀ r₂ ∈ S, r₁ ≠ r₂ → Real.pi / (2 * (N : ℝ)) ≤ |w r₁ - w r₂|) :
    ∑ r ∈ S, trigKernelBound M (Real.sin (u r)) ≤
      2 * M + 2 * (N : ℝ) * (1 + Real.log (N : ℝ)) := by
  have hM_pos : 0 < M := lt_of_lt_of_le (Nat.cast_pos.mpr hN) hMN
  let Spos := S.filter fun r ↦ 0 ≤ w r; let Sneg := S.filter fun r ↦ w r < 0
  have hsplit : S = Spos ∪ Sneg := by
    ext r; simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hr ↦ (le_or_gt 0 (w r)).elim (fun h ↦ Or.inl ⟨hr, h⟩) (fun h ↦ Or.inr ⟨hr, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hBp := sum_trigKernelBound_shifted_piece hN hMN u w Spos
    (fun r hr ↦ ⟨(Finset.mem_filter.mp hr).2, (hw_mem r (Finset.mem_filter.mp hr).1).2⟩)
    (fun r hr ↦ (hsin r (Finset.mem_filter.mp hr).1).trans (abs_of_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi (Finset.mem_filter.mp hr).2
        (by linarith [(hw_mem r (Finset.mem_filter.mp hr).1).2, Real.pi_pos]))))
    (fun r₁ hr₁ r₂ hr₂ ↦ hsep r₁ (Finset.mem_filter.mp hr₁).1 r₂ (Finset.mem_filter.mp hr₂).1)
  have hBn := sum_trigKernelBound_shifted_piece hN hMN u (fun r ↦ -w r) Sneg
    (fun r hr ↦ ⟨by linarith [(Finset.mem_filter.mp hr).2],
      by linarith [(hw_mem r (Finset.mem_filter.mp hr).1).1]⟩)
    (fun r hr ↦ (hsin r (Finset.mem_filter.mp hr).1).trans (by
      rw [← abs_neg (Real.sin (w r)), ← Real.sin_neg]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith [(Finset.mem_filter.mp hr).2])
        (by linarith [(hw_mem r (Finset.mem_filter.mp hr).1).1, Real.pi_pos]))))
    (fun r₁ hr₁ r₂ hr₂ hne ↦ by
      rw [show -w r₁ - -w r₂ = -(w r₁ - w r₂) by ring, abs_neg]
      exact hsep r₁ (Finset.mem_filter.mp hr₁).1 r₂ (Finset.mem_filter.mp hr₂).1 hne)
  have := Finset.sum_union_inter (s₁ := Spos) (s₂ := Sneg)
    (f := fun r ↦ trigKernelBound M (Real.sin (u r)))
  have := Finset.sum_nonneg (s := Spos ∩ Sneg) fun r _ ↦
    trigKernelBound_nonneg hM_pos (Real.sin (u r))
  rw [hsplit]; linarith

private lemma sum_trigKernelBound_shifted_le {N : ℕ} (hN : 1 ≤ N) {M : ℝ} (hMN : (N : ℝ) ≤ M)
    (ψ s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∑ r : Fin (N + 1), trigKernelBound M (Real.sin (ψ + s * (r : ℝ) * Real.pi / (2 * (N : ℝ)))) ≤
      4 * M + 4 * (N : ℝ) * (1 + Real.log (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hM_pos : 0 < M := lt_of_lt_of_le hN_pos hMN
  let k : ℤ := Int.floor (ψ / Real.pi); let ψ₁ : ℝ := ψ - (k : ℝ) * Real.pi
  have hψ₁_0 : 0 ≤ ψ₁ := by
    have := Int.floor_le (ψ / Real.pi); rw [le_div_iff₀ Real.pi_pos] at this; dsimp [ψ₁]; linarith
  have hψ₁_pi : ψ₁ < Real.pi := by
    have := Int.lt_floor_add_one (ψ / Real.pi); rw [div_lt_iff₀ Real.pi_pos] at this
    dsimp [ψ₁]; linarith
  let u : Fin (N + 1) → ℝ := fun r ↦ ψ₁ + s * (r : ℝ) * Real.pi / (2 * (N : ℝ))
  simp_rw [show ∀ r : Fin (N + 1),
      trigKernelBound M (Real.sin (ψ + s * (r : ℝ) * Real.pi / (2 * (N : ℝ)))) =
        trigKernelBound M (Real.sin (u r)) from fun r ↦ by
    rw [show ψ + s * (r : ℝ) * Real.pi / (2 * (N : ℝ)) = u r + (k : ℝ) * Real.pi by
        dsimp [u, ψ₁]; ring, Real.sin_add_int_mul_pi]
    dsimp [trigKernelBound]; simp [abs_mul]]
  have hu_mem : ∀ r : Fin (N + 1), -(Real.pi / 2) ≤ u r ∧ u r ≤ 3 * Real.pi / 2 := fun r ↦ by
    have hr : (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp r.isLt
    rcases hs with rfl | rfl
    · have h1 : 0 ≤ 1 * (r : ℝ) * Real.pi / (2 * (N : ℝ)) := by positivity
      have h2 : 1 * (r : ℝ) * Real.pi / (2 * (N : ℝ)) ≤ Real.pi / 2 := by
        rw [one_mul, div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
      dsimp [u]; exact ⟨by linarith [Real.pi_pos], by linarith⟩
    · have h1 : -(Real.pi / 2) ≤ (-1 : ℝ) * (r : ℝ) * Real.pi / (2 * (N : ℝ)) := by
        rw [neg_one_mul, neg_mul, neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      have h2 : (-1 : ℝ) * (r : ℝ) * Real.pi / (2 * (N : ℝ)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos]) (by positivity)
      dsimp [u]; exact ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hsep_u : ∀ r₁ r₂ : Fin (N + 1), r₁ ≠ r₂ → Real.pi / (2 * (N : ℝ)) ≤ |u r₁ - u r₂| :=
    fun r₁ r₂ hne ↦ by
      have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
      have hr1 : (1 : ℝ) ≤ |(r₁ : ℝ) - r₂| := by
        exact_mod_cast Int.one_le_abs
          (sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hne)))
      have hδ_pos : 0 < Real.pi / (2 * (N : ℝ)) := div_pos Real.pi_pos (mul_pos two_pos hN_pos)
      rw [show u r₁ - u r₂ = s * ((r₁ : ℝ) - r₂) * (Real.pi / (2 * (N : ℝ))) by dsimp [u]; ring,
        abs_mul, abs_mul, hs1, one_mul, abs_of_pos hδ_pos]
      exact le_mul_of_one_le_left hδ_pos.le hr1
  let A := Finset.univ.filter fun r : Fin (N + 1) ↦ u r ≤ Real.pi / 2
  let B := Finset.univ.filter fun r : Fin (N + 1) ↦ Real.pi / 2 < u r
  have hsplit : (Finset.univ : Finset (Fin (N + 1))) = A ∪ B := by
    ext r; simp only [A, B, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]; exact le_or_gt (u r) (Real.pi / 2)
  have hBA := sum_trigKernelBound_strip hN hMN u u A
    (fun r hr ↦ ⟨(hu_mem r).1, (Finset.mem_filter.mp hr).2⟩) (fun _ _ ↦ rfl)
    (fun r₁ _ r₂ _ ↦ hsep_u r₁ r₂)
  have hBB := sum_trigKernelBound_strip hN hMN u (fun r ↦ u r - Real.pi) B
    (fun r hr ↦ ⟨by linarith [(Finset.mem_filter.mp hr).2], by linarith [(hu_mem r).2]⟩)
    (fun r _ ↦ by
      rw [show u r = (u r - Real.pi) + (1 : ℤ) * Real.pi by ring, Real.sin_add_int_mul_pi]; simp)
    (fun r₁ _ r₂ _ hne ↦ by
      rw [show (u r₁ - Real.pi) - (u r₂ - Real.pi) = u r₁ - u r₂ by ring]; exact hsep_u r₁ r₂ hne)
  have := Finset.sum_union_inter (s₁ := A) (s₂ := B)
    (f := fun r ↦ trigKernelBound M (Real.sin (u r)))
  have := Finset.sum_nonneg (s := A ∩ B) fun r _ ↦
    trigKernelBound_nonneg hM_pos (Real.sin (u r))
  rw [hsplit]; linarith

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg] at hexp
  have := (le_inv_comm₀ (by positivity : (0 : ℝ) < 1 / 2) (Real.exp_pos (1 / 2 : ℝ))).mp hexp
  exact (Real.le_log_iff_exp_le zero_lt_two).mpr (by linarith)

private lemma padua_1d_grid_bound {m N : ℕ} (hm : 2 ≤ m) (hN1 : 1 ≤ N) (hN_le : N ≤ m + 1)
    (hMN2 : m + 1 ≤ 2 * N) (ψ s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∑ r : Fin (N + 1), trigKernelBound (m + 1 : ℝ)
        (Real.sin (ψ + s * (r : ℝ) * Real.pi / (2 * (N : ℝ)))) ≤
      32 * (N : ℝ) * Real.log (m : ℝ) := by
  have hlogm_ge : (1 / 2 : ℝ) ≤ Real.log (m : ℝ) :=
    half_le_log_two.trans (Real.log_le_log zero_lt_two (by exact_mod_cast hm))
  have hlogN_le : Real.log (N : ℝ) ≤ 2 * Real.log (m : ℝ) := by
    have hNm : (N : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * m)
    have h2m : Real.log (2 * (m : ℝ)) = Real.log 2 + Real.log (m : ℝ) :=
      Real.log_mul two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    have hlog2_le : Real.log 2 ≤ Real.log (m : ℝ) :=
      Real.log_le_log zero_lt_two (by exact_mod_cast hm)
    exact (Real.log_le_log (Nat.cast_pos.mpr hN1) hNm).trans (by linarith)
  have hbd := sum_trigKernelBound_shifted_le hN1 (by exact_mod_cast hN_le : (N : ℝ) ≤ m + 1) ψ s hs
  have hmN : (m + 1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hMN2
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

private lemma padua_1d_grid_bound_a {m : ℕ} (hm : 2 ≤ m) (ψ s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∑ a : Fin (m + 2), tkb m ((ψ + s * ((a.1 : ℝ) * Real.pi / (m + 1 : ℝ))) / 2) ≤
      32 * (m + 1 : ℝ) * Real.log (m : ℝ) := by
  dsimp [tkb]; simp_rw [show ∀ a : Fin (m + 2),
      (ψ + s * ((a.1 : ℝ) * Real.pi / (m + 1 : ℝ))) / 2 =
        ψ / 2 + s * (a : ℝ) * Real.pi / (2 * ((m + 1 : ℕ) : ℝ)) from fun _ ↦ by
    push_cast; field_simp]
  simpa [Nat.cast_add, Nat.cast_one] using
    padua_1d_grid_bound hm (by omega : 1 ≤ m + 1) le_rfl (by omega) (ψ / 2) s hs

private lemma padua_1d_grid_bound_b {m : ℕ} (hm : 2 ≤ m) (ψ s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∑ b : Fin (m + 1), tkb m ((ψ + s * ((b.1 : ℝ) * Real.pi / (m : ℝ))) / 2) ≤
      32 * (m : ℝ) * Real.log (m : ℝ) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp [tkb]; simp_rw [show ∀ b : Fin (m + 1),
      (ψ + s * ((b.1 : ℝ) * Real.pi / (m : ℝ))) / 2 =
        ψ / 2 + s * (b : ℝ) * Real.pi / (2 * (m : ℝ)) from fun _ ↦ by field_simp [hmR]]
  exact padua_1d_grid_bound hm (by omega : 1 ≤ m) (by omega) (by omega) (ψ / 2) s hs

private lemma padua_cross_sum_le {m : ℕ} (hm : 2 ≤ m) (θ φ s₁ s₂ s₃ : ℝ)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) (hs₃ : s₃ = 1 ∨ s₃ = -1) :
    ∑ a : Fin (m + 2), ∑ b : Fin (m + 1),
      tkb m (((θ + s₁ * ((a : ℝ) * Real.pi / (m + 1 : ℝ))) +
          s₃ * (φ + s₂ * ((b : ℝ) * Real.pi / (m : ℝ)))) / 2) *
        (tkb m ((θ + s₁ * ((a : ℝ) * Real.pi / (m + 1 : ℝ))) / 2) +
          tkb m ((φ + s₂ * ((b : ℝ) * Real.pi / (m : ℝ))) / 2)) ≤
      2048 * (m : ℝ) * (m + 1 : ℝ) * (Real.log (m : ℝ)) ^ 2 := by
  have hs32 : s₃ * s₂ = 1 ∨ s₃ * s₂ = -1 := by
    rcases hs₃ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  let U : Fin (m + 2) → ℝ := fun a ↦ θ + s₁ * ((a : ℝ) * Real.pi / (m + 1 : ℝ))
  let V : Fin (m + 1) → ℝ := fun b ↦ φ + s₂ * ((b : ℝ) * Real.pi / (m : ℝ))
  change ∑ a : Fin (m + 2), ∑ b : Fin (m + 1),
      tkb m ((U a + s₃ * V b) / 2) * (tkb m (U a / 2) + tkb m (V b / 2)) ≤ _
  have hc1 : ∑ a : Fin (m + 2), ∑ b : Fin (m + 1), tkb m ((U a + s₃ * V b) / 2) * tkb m (U a / 2) ≤
      1024 * (m : ℝ) * (m + 1 : ℝ) * (Real.log (m : ℝ)) ^ 2 := by
    simp_rw [← Finset.sum_mul]
    refine (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (by
      simp_rw [show ∀ b : Fin (m + 1), (U a + s₃ * V b) / 2 =
          ((U a + s₃ * φ) + (s₃ * s₂) * ((b : ℝ) * Real.pi / (m : ℝ))) / 2 from fun _ ↦ by
        dsimp [V]; ring]
      exact padua_1d_grid_bound_b hm _ (s₃ * s₂) hs32) (tkb_nonneg m _)).trans ?_
    rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (padua_1d_grid_bound_a hm θ s₁ hs₁)
      (by positivity)).trans_eq (by ring)
  have hc2 : ∑ a : Fin (m + 2), ∑ b : Fin (m + 1), tkb m ((U a + s₃ * V b) / 2) * tkb m (V b / 2) ≤
      1024 * (m : ℝ) * (m + 1 : ℝ) * (Real.log (m : ℝ)) ^ 2 := by
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
    refine (Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right (by
      simp_rw [show ∀ a : Fin (m + 2), (U a + s₃ * V b) / 2 =
          ((θ + s₃ * V b) + s₁ * ((a : ℝ) * Real.pi / (m + 1 : ℝ))) / 2 from fun _ ↦ by
        dsimp [U]; ring]
      exact padua_1d_grid_bound_a hm _ s₁ hs₁) (tkb_nonneg m _)).trans ?_
    rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (padua_1d_grid_bound_b hm φ s₂ hs₂)
      (by positivity)).trans_eq (by ring)
  simp_rw [mul_add, Finset.sum_add_distrib]; exact (add_le_add hc1 hc2).trans_eq (by ring)

private lemma sum_psiSum_grid_le {m : ℕ} (hm : 2 ≤ m) (θ φ s₁ s₂ : ℝ)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    ∑ a : Fin (m + 2), ∑ b : Fin (m + 1),
        |psiSum m (θ + s₁ * ((a : ℝ) * Real.pi / (m + 1 : ℝ)))
          (φ + s₂ * ((b : ℝ) * Real.pi / (m : ℝ)))| ≤
      2048 * (m : ℝ) * (m + 1 : ℝ) * (Real.log (m : ℝ)) ^ 2 := by
  have hm1 := padua_cross_sum_le hm θ φ s₁ s₂ (-1) hs₁ hs₂ (Or.inr rfl)
  have hp1 := padua_cross_sum_le hm θ φ s₁ s₂ 1 hs₁ hs₂ (Or.inl rfl)
  let U : Fin (m + 2) → ℝ := fun a ↦ θ + s₁ * ((a : ℝ) * Real.pi / (m + 1 : ℝ))
  let V : Fin (m + 1) → ℝ := fun b ↦ φ + s₂ * ((b : ℝ) * Real.pi / (m : ℝ))
  change ∑ a : Fin (m + 2), ∑ b : Fin (m + 1), |psiSum m (U a) (V b)| ≤ _
  calc ∑ a : Fin (m + 2), ∑ b : Fin (m + 1), |psiSum m (U a) (V b)|
      ≤ ∑ a : Fin (m + 2), ∑ b : Fin (m + 1), (1 / 2 : ℝ) *
          (tkb m ((U a + (-1) * V b) / 2) + tkb m ((U a + 1 * V b) / 2)) *
          (tkb m (U a / 2) + tkb m (V b / 2)) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
          simpa [sub_eq_add_neg, one_mul, neg_one_mul] using abs_psiSum_le m (U a) (V b)
    _ = (1 / 2 : ℝ) * ((∑ a : Fin (m + 2), ∑ b : Fin (m + 1),
          tkb m ((U a + (-1) * V b) / 2) * (tkb m (U a / 2) + tkb m (V b / 2))) +
        (∑ a : Fin (m + 2), ∑ b : Fin (m + 1),
          tkb m ((U a + 1 * V b) / 2) * (tkb m (U a / 2) + tkb m (V b / 2)))) := by
        simp_rw [mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib]
    _ ≤ 2048 * (m : ℝ) * (m + 1 : ℝ) * (Real.log (m : ℝ)) ^ 2 := by
        dsimp [U, V] at hm1 hp1 ⊢; linarith

private lemma paduaNodalLebesgueConst_aux {m : ℕ} (hm : 2 ≤ m) :
    paduaNodalLebesgueConst m (by omega) ≤ 20000 * (Real.log m) ^ 2 := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hlogm_ge : (1 / 2 : ℝ) ≤ Real.log (m : ℝ) :=
    half_le_log_two.trans (Real.log_le_log zero_lt_two (by exact_mod_cast hm))
  rw [paduaNodalLebesgueConst_def]; refine csSup_le (paduaSquare_nonempty.image _) ?_
  rintro _ ⟨x, hx, rfl⟩; have hx' := mem_paduaSquare_iff.mp hx
  set θ := Real.arccos (x 0); set φ := Real.arccos (x 1)
  have hx0 : x 0 = Real.cos θ := (Real.cos_arccos hx'.1.1 hx'.1.2).symm
  have hx1 : x 1 = Real.cos φ := (Real.cos_arccos hx'.2.1 hx'.2.2).symm
  let F : Fin (m + 2) → Fin (m + 1) → ℝ := fun a b ↦
    paduaKernelMajorant m θ φ ((a.1 : ℝ) * Real.pi / (m + 1 : ℝ)) ((b.1 : ℝ) * Real.pi / (m : ℝ))
  have hnode_le : ∀ ν : PaduaIndex m,
      |evalVec2 ((isUnisolvent_paduaNode hm1).nodalBasis ν : MvPolynomial (Fin 2) ℝ) x| ≤
        (2 / ((m + 1 : ℝ) * (m : ℝ))) *
          F ⟨paduaGridA m ν, paduaGridA_lt m ν⟩ ⟨paduaGridB m ν, paduaGridB_lt m ν⟩ := fun ν ↦ by
    have hwa := lobattoWt_pos (m + 1) ⟨paduaGridA m ν, paduaGridA_lt m ν⟩
    have hwb := lobattoWt_pos m ⟨paduaGridB m ν, paduaGridB_lt m ν⟩
    rw [coe_nodalBasis_paduaNode hm1 ν, evalVec2_paduaLagrangePoly, abs_mul,
      abs_of_pos (by positivity)]
    have hwt : (2 / ((m + 1 : ℝ) * (m : ℝ))) *
        lobattoWt (m + 1) ⟨paduaGridA m ν, paduaGridA_lt m ν⟩ *
        lobattoWt m ⟨paduaGridB m ν, paduaGridB_lt m ν⟩ ≤ 2 / ((m + 1 : ℝ) * (m : ℝ)) := by
      rw [mul_assoc]; exact mul_le_of_le_one_right (by positivity) (by
        simpa using mul_le_mul (lobattoWt_le_one (m + 1) _)
          (lobattoWt_le_one m _) hwb.le zero_le_one)
    refine mul_le_mul hwt ?_ (abs_nonneg _) (by positivity)
    rw [show ∑ idx : PaduaIndex m,
        (lobattoDiagWt (m + 1) idx.1.1 * lobattoDiagWt m idx.1.2)⁻¹ *
          evalVec2 (cheb2D idx.1.1 idx.1.2) (paduaNode m ν) *
          evalVec2 (cheb2D idx.1.1 idx.1.2) x =
        ∑ idx : PaduaIndex m, (lobattoDiagWt (m + 1) idx.1.1 * lobattoDiagWt m idx.1.2)⁻¹ *
          Real.cos ((idx.1.1 : ℝ) * ((paduaGridA m ν : ℝ) * Real.pi / (m + 1 : ℝ))) *
          Real.cos ((idx.1.2 : ℝ) * ((paduaGridB m ν : ℝ) * Real.pi / (m : ℝ))) *
          Real.cos ((idx.1.1 : ℝ) * θ) * Real.cos ((idx.1.2 : ℝ) * φ) from
        Finset.sum_congr rfl fun idx _ ↦ by
          rw [evalVec2_cheb2D, evalVec2_cheb2D, hx0, hx1, paduaNode_zero_eq_cos_grid,
            paduaNode_one_eq_cos_grid hm1, Polynomial.Chebyshev.T_real_cos,
            Polynomial.Chebyshev.T_real_cos, Polynomial.Chebyshev.T_real_cos,
            Polynomial.Chebyshev.T_real_cos]; push_cast; ring]
    exact paduaKernel_abs_le hm1 θ φ _ _
  have hsum_inj : ∑ ν : PaduaIndex m,
      F ⟨paduaGridA m ν, paduaGridA_lt m ν⟩ ⟨paduaGridB m ν, paduaGridB_lt m ν⟩ ≤
      ∑ a : Fin (m + 2), ∑ b : Fin (m + 1), F a b := by
    let g : PaduaIndex m → Fin (m + 2) × Fin (m + 1) := fun ν ↦
      (⟨paduaGridA m ν, paduaGridA_lt m ν⟩, ⟨paduaGridB m ν, paduaGridB_lt m ν⟩)
    have hginj : Function.Injective g := paduaGridAB_injective m
    calc ∑ ν : PaduaIndex m, F (g ν).1 (g ν).2
        = ∑ p ∈ Finset.univ.image g, F p.1 p.2 :=
          (Finset.sum_image (f := fun p : Fin (m + 2) × Fin (m + 1) ↦ F p.1 p.2)
            fun _ _ _ _ h ↦ hginj h).symm
      _ ≤ ∑ p : Fin (m + 2) × Fin (m + 1), F p.1 p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ paduaKernelMajorant_nonneg _ _ _ _ _
      _ = ∑ a : Fin (m + 2), ∑ b : Fin (m + 1), F a b := Fintype.sum_prod_type _
  have h1D_b : ∀ s₂ : ℝ, s₂ = 1 ∨ s₂ = -1 →
      ∑ a : Fin (m + 2), ∑ b : Fin (m + 1), tkb m ((φ + s₂ * ((b : ℝ) * Real.pi / (m : ℝ))) / 2) ≤
        64 * (m : ℝ) * (m + 1 : ℝ) * Real.log (m : ℝ) := fun s₂ hs₂ ↦ by
    have hm2 : ((m + 2 : ℕ) : ℝ) ≤ 2 * (m + 1 : ℝ) := by
      exact_mod_cast (by omega : m + 2 ≤ 2 * (m + 1))
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    calc ((m + 2 : ℕ) : ℝ) * ∑ b : Fin (m + 1),
          tkb m ((φ + s₂ * ((b : ℝ) * Real.pi / (m : ℝ))) / 2)
        ≤ (2 * (m + 1 : ℝ)) * (32 * (m : ℝ) * Real.log (m : ℝ)) :=
          mul_le_mul hm2 (padua_1d_grid_bound_b hm φ s₂ hs₂)
            (Finset.sum_nonneg fun _ _ ↦ tkb_nonneg m _) (by positivity)
      _ = 64 * (m : ℝ) * (m + 1 : ℝ) * Real.log (m : ℝ) := by ring
  have h1D_a : ∀ s₁ : ℝ, s₁ = 1 ∨ s₁ = -1 →
      ∑ a : Fin (m + 2), ∑ b : Fin (m + 1),
          tkb m ((θ + s₁ * ((a : ℝ) * Real.pi / (m + 1 : ℝ))) / 2) ≤
        64 * (m : ℝ) * (m + 1 : ℝ) * Real.log (m : ℝ) := fun s₁ hs₁ ↦ by
    have hm1' : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ 2 * m)
    rw [Finset.sum_comm]; simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    calc ((m + 1 : ℕ) : ℝ) * ∑ a : Fin (m + 2),
          tkb m ((θ + s₁ * ((a : ℝ) * Real.pi / (m + 1 : ℝ))) / 2)
        ≤ (2 * (m : ℝ)) * (32 * (m + 1 : ℝ) * Real.log (m : ℝ)) :=
          mul_le_mul hm1' (padua_1d_grid_bound_a hm θ s₁ hs₁)
            (Finset.sum_nonneg fun _ _ ↦ tkb_nonneg m _) (by positivity)
      _ = 64 * (m : ℝ) * (m + 1 : ℝ) * Real.log (m : ℝ) := by ring
  have hconst : ∑ _a : Fin (m + 2), ∑ _b : Fin (m + 1), (2 : ℝ) ≤ 4 * (m : ℝ) * (m + 1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have : ((m + 2 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : m + 2 ≤ 2 * m)
    push_cast at this ⊢; nlinarith
  have hpp := sum_psiSum_grid_le hm θ φ 1 1 (Or.inl rfl) (Or.inl rfl)
  have hpm := sum_psiSum_grid_le hm θ φ 1 (-1) (Or.inl rfl) (Or.inr rfl)
  have hmp := sum_psiSum_grid_le hm θ φ (-1) 1 (Or.inr rfl) (Or.inl rfl)
  have hmm := sum_psiSum_grid_le hm θ φ (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  have hb1 := h1D_b 1 (Or.inl rfl); have hb2 := h1D_b (-1) (Or.inr rfl)
  have ha1 := h1D_a 1 (Or.inl rfl); have ha2 := h1D_a (-1) (Or.inr rfl)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at hpp hpm hmp hmm hb1 hb2 ha1 ha2
  have hF_sum : ∑ a : Fin (m + 2), ∑ b : Fin (m + 1), F a b ≤
      9000 * (m : ℝ) * (m + 1 : ℝ) * (Real.log (m : ℝ)) ^ 2 := by
    dsimp only [F, paduaKernelMajorant]; simp_rw [Finset.sum_add_distrib]
    have hlog_sq : Real.log (m : ℝ) ≤ 2 * (Real.log (m : ℝ)) ^ 2 := by nlinarith
    have h1_sq : (1 : ℝ) ≤ 4 * (Real.log (m : ℝ)) ^ 2 := by nlinarith
    have hprod_pos : 0 ≤ (m : ℝ) * (m + 1 : ℝ) := by positivity
    nlinarith
  rw [paduaNodalLebesgueFunction_def]
  calc ∑ ν : PaduaIndex m,
          |evalVec2 ((isUnisolvent_paduaNode hm1).nodalBasis ν : MvPolynomial (Fin 2) ℝ) x|
      ≤ (2 / ((m + 1 : ℝ) * (m : ℝ))) * ∑ ν : PaduaIndex m,
          F ⟨paduaGridA m ν, paduaGridA_lt m ν⟩ ⟨paduaGridB m ν, paduaGridB_lt m ν⟩ := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun ν _ ↦ hnode_le ν
    _ ≤ (2 / ((m + 1 : ℝ) * (m : ℝ))) *
          (9000 * (m : ℝ) * (m + 1 : ℝ) * (Real.log (m : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (hsum_inj.trans hF_sum) (by positivity)
    _ ≤ 20000 * (Real.log (m : ℝ)) ^ 2 := by
        rw [show (2 / ((m + 1 : ℝ) * (m : ℝ))) *
            (9000 * (m : ℝ) * (m + 1 : ℝ) * (Real.log (m : ℝ)) ^ 2) =
          18000 * (Real.log (m : ℝ)) ^ 2 by field_simp [hm_pos.ne', hm1_pos.ne']; ring]
        nlinarith [sq_nonneg (Real.log (m : ℝ))]

/-- Explicit positive constant factor for the `O((ln m)²)` bound on the Padua nodal Lebesgue
constant. -/
def paduaLebesgueConstFactor : ℝ := 20000
theorem paduaLebesgueConstFactor_def : paduaLebesgueConstFactor = 20000 := rfl
theorem paduaLebesgueConstFactor_pos : 0 < paduaLebesgueConstFactor := by
  rw [paduaLebesgueConstFactor_def]; norm_num

/-- Explicit quadratic-logarithmic upper bound on the Padua nodal Lebesgue constant for `m ≥ 2`. -/
theorem paduaNodalLebesgueConst_le {m : ℕ} (hm : 2 ≤ m) :
    paduaNodalLebesgueConst m (by omega) ≤ paduaLebesgueConstFactor * (Real.log m) ^ 2 :=
  (paduaNodalLebesgueConst_aux hm).trans (by rw [paduaLebesgueConstFactor_def])

/-- Asymptotic `O((ln m)²)` bound on the nodal Lebesgue constant of the Padua points. -/
theorem exists_paduaNodalLebesgueConst_le_mul_log_sq :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, (hm : 2 ≤ m) →
      paduaNodalLebesgueConst m (by omega) ≤ K * (Real.log m) ^ 2 :=
  ⟨paduaLebesgueConstFactor, paduaLebesgueConstFactor_pos, fun _ hm ↦ paduaNodalLebesgueConst_le hm⟩

end Papers.arxiv_2506_03025
end
