module
/- Source paper attribution (adapted work):
   Title: "On the weak uniform Diophantine exponent of a real number"
     (Russian original: "О слабой равномерной диофантовой экспоненте вещественного числа")
   Author: Oleg N. German (О. Н. Герман)
   Copyright © 2025 Oleg N. German
   Source: https://arxiv.org/abs/2507.03554 (arXiv:2507.03554v1, submitted 2025-07-04)
   License: Creative Commons Attribution 4.0 International (CC BY 4.0)
   License URL: https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: Provided without warranties of any kind (see CC BY 4.0, Section 5).
   Adaptation notice: Adapted into an AI-generated Lean 4 formalization from the source preprint;
     no endorsement by the original author or licensor is implied. -/

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2507_03554.Minima

import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Lagrange

/-!
# Klein Polygon Vertices and Upper Bounds for $\hat{\hat\omega}$ (`arXiv:2507.03554v1`, §§5.2–5.3)

This module formalizes Equation (11) from Section 5.2 and all of Section 5.3 of
`arXiv:2507.03554v1`:

- **Section 5.2, Equation (11)** (`\label{eq:vertices}`, `weak_exp_real_number.tex:L583-590`):
  complete characterization of all nonzero relative minima of $\Lambda_\theta$ ($\theta \in
  \mathbb{R} \setminus \mathbb{Q},\ \theta > 1$) as the images under $A_\theta$ of
  $\pm(1, 0), \pm(0, 1), \pm(q_k, p_k), \pm(p_k, -q_k)$ ($k \ge 0$).
- **Section 5.3, Lemma 3** (`\label{l:the_next_hyperbolic_minimum_is_large}`,
  `weak_exp_real_number.tex:L752-758`):
  for irrational $\theta > 1$ and any sequence $(\mathbf{z}_k)_{k \ge 1}$ of successive hyperbolic
  minima of $\Lambda_\theta$,
  $|\mathbf{z}_{k+1}| > \frac{4}{3} \varphi^{k-2} \Pi(\mathbf{z}_k)^{-2}$
  for every $k \ge 2$.
- **Section 5.3, Unnumbered Corollary** (`\label{eq:upper_bound_for_hat_hat_omega}`,
  `weak_exp_real_number.tex:L810-817`): for every irrational $\theta > 1$ (and by symmetry every
  irrational $\theta \in \mathbb{R}$), $\hat{\hat\omega}(\Lambda_\theta) \le \frac{1}{2}$ and
  $\hat{\hat\omega}(\theta) \le 2$.
-/

@[expose] public section

namespace Papers.arxiv_2507_03554

open Filter Topology

/-! ### Section 5.2: Klein polygon vertices and relative minima of $\Lambda_\theta$ -/

/-- Negation invariance of `IsRelativeMinimum`. -/
@[simp]
theorem isRelativeMinimum_neg_iff {d : ℕ} {Λ : Submodule ℤ (Fin d → ℝ)} {z : Fin d → ℝ} :
    IsRelativeMinimum Λ (-z) ↔ IsRelativeMinimum Λ z := by
  suffices h : ∀ {v : Fin d → ℝ}, IsRelativeMinimum Λ v → IsRelativeMinimum Λ (-v) by
    exact ⟨fun hn ↦ by simpa using h hn, h⟩
  intro v ⟨hvΛ, hv_min⟩
  refine ⟨Λ.neg_mem hvΛ, ?_⟩
  rintro ⟨w, hwΛ, hw0, hle, hsum⟩
  refine hv_min ⟨w, hwΛ, hw0, ?_, ?_⟩
  · intro i
    simpa using hle i
  · simpa using hsum

/-- $90^\circ$-rotation invariance of `IsRelativeMinimum` on $\Lambda_\theta$. -/
@[simp]
theorem isRelativeMinimum_rot90_thetaLattice_iff {θ : ℝ} {z : Fin 2 → ℝ} :
    IsRelativeMinimum (thetaLattice θ) (rot90 z) ↔ IsRelativeMinimum (thetaLattice θ) z := by
  suffices h : ∀ {v : Fin 2 → ℝ},
      IsRelativeMinimum (thetaLattice θ) v → IsRelativeMinimum (thetaLattice θ) (rot90 v) by
    refine ⟨fun hr ↦ ?_, h⟩
    have hr2 := h hr
    rwa [rot90_rot90, isRelativeMinimum_neg_iff] at hr2
  intro v ⟨hvΛ, hv_min⟩
  refine ⟨rot90_mem_thetaLattice_iff.mpr hvΛ, ?_⟩
  rintro ⟨w, hwΛ, hw0, hle, hsum⟩
  refine hv_min ⟨-rot90 w, (thetaLattice θ).neg_mem (rot90_mem_thetaLattice_iff.mpr hwΛ),
    neg_ne_zero.mpr (rot90_eq_zero_iff.not.mpr hw0), ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa using hle 1
    · simpa using hle 0
  · simp only [Fin.sum_univ_two, Pi.neg_apply, abs_neg, rot90_zero_apply,
      rot90_one_apply] at hsum ⊢
    linarith

/-- Predicate describing the Klein-polygon vertex set in **Equation (11)** (`\label{eq:vertices}`,
`weak_exp_real_number.tex:L583-590`): images under $A_\theta$ of
$\pm(1, 0), \pm(0, 1), \pm(q_k, p_k), \pm(p_k, -q_k)$ ($k \ge 0$). -/
def IsKleinVertexThetaLattice (θ : ℝ) (z : Fin 2 → ℝ) : Prop :=
  z = thetaLatticeVec θ 1 0 ∨ z = -thetaLatticeVec θ 1 0 ∨
  z = thetaLatticeVec θ 0 1 ∨ z = -thetaLatticeVec θ 0 1 ∨
  ∃ k : ℕ,
    z = convergentLatticeVec θ k ∨ z = -convergentLatticeVec θ k ∨
    z = thetaLatticeVec θ (θ.convergent k).num (-((θ.convergent k).den : ℤ)) ∨
    z = -thetaLatticeVec θ (θ.convergent k).num (-((θ.convergent k).den : ℤ))

theorem thetaLatticeVec_one_zero_isKleinVertex (θ : ℝ) :
    IsKleinVertexThetaLattice θ (thetaLatticeVec θ 1 0) :=
  Or.inl rfl

theorem convergentLatticeVec_isKleinVertex (θ : ℝ) (k : ℕ) :
    IsKleinVertexThetaLattice θ (convergentLatticeVec θ k) :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨k, Or.inl rfl⟩)))

theorem rot90_convergentLatticeVec_eq (θ : ℝ) (k : ℕ) :
    rot90 (convergentLatticeVec θ k) =
      -thetaLatticeVec θ (θ.convergent k).num (-((θ.convergent k).den : ℤ)) := by
  ext i
  fin_cases i
  · simp
    ring
  · simp
    ring

@[simp]
theorem isKleinVertexThetaLattice_neg_iff {θ : ℝ} {z : Fin 2 → ℝ} :
    IsKleinVertexThetaLattice θ (-z) ↔ IsKleinVertexThetaLattice θ z := by
  suffices h : ∀ {v : Fin 2 → ℝ},
      IsKleinVertexThetaLattice θ v → IsKleinVertexThetaLattice θ (-v) by
    exact ⟨fun hn ↦ by simpa using h hn, h⟩
  rintro v (rfl | rfl | rfl | rfl | ⟨k, rfl | rfl | rfl | rfl⟩)
  · exact Or.inr (Or.inl rfl)
  · rw [neg_neg]; exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · rw [neg_neg]; exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, Or.inr (Or.inl rfl)⟩)))
  · rw [neg_neg]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, Or.inl rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, Or.inr (Or.inr (Or.inr rfl))⟩)))
  · rw [neg_neg]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, Or.inr (Or.inr (Or.inl rfl))⟩)))

@[simp]
theorem isKleinVertexThetaLattice_rot90_iff {θ : ℝ} {z : Fin 2 → ℝ} :
    IsKleinVertexThetaLattice θ (rot90 z) ↔ IsKleinVertexThetaLattice θ z := by
  suffices h : ∀ {v : Fin 2 → ℝ},
      IsKleinVertexThetaLattice θ v → IsKleinVertexThetaLattice θ (rot90 v) by
    refine ⟨fun hr ↦ ?_, h⟩
    have hr2 := h hr
    rwa [rot90_rot90, isKleinVertexThetaLattice_neg_iff] at hr2
  have h10 : rot90 (thetaLatticeVec θ 1 0) = thetaLatticeVec θ 0 1 := by
    rw [rot90_thetaLatticeVec]; simp
  have h01 : rot90 (thetaLatticeVec θ 0 1) = -thetaLatticeVec θ 1 0 := by
    ext i; fin_cases i <;> simp
  rintro v (rfl | rfl | rfl | rfl | ⟨k, rfl | rfl | rfl | rfl⟩)
  · rw [h10]; exact Or.inr (Or.inr (Or.inl rfl))
  · rw [rot90_neg, h10]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · rw [h01]; exact Or.inr (Or.inl rfl)
  · rw [rot90_neg, h01, neg_neg]; exact Or.inl rfl
  · rw [rot90_convergentLatticeVec_eq]
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, Or.inr (Or.inr (Or.inr rfl))⟩)))
  · rw [rot90_neg, rot90_convergentLatticeVec_eq, neg_neg]
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, Or.inr (Or.inr (Or.inl rfl))⟩)))
  · have hpk : thetaLatticeVec θ (θ.convergent k).num (-((θ.convergent k).den : ℤ)) =
        -rot90 (convergentLatticeVec θ k) := by
      rw [rot90_convergentLatticeVec_eq, neg_neg]
    rw [hpk, rot90_neg, rot90_rot90, neg_neg]
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, Or.inl rfl⟩)))
  · have hpk : -thetaLatticeVec θ (θ.convergent k).num (-((θ.convergent k).den : ℤ)) =
        rot90 (convergentLatticeVec θ k) := (rot90_convergentLatticeVec_eq θ k).symm
    rw [hpk, rot90_rot90]
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, Or.inr (Or.inl rfl)⟩)))

/-- For irrational $\theta \in \mathbb{R}$, every convergent satisfies $|q_k\theta - p_k| < 1$. -/
theorem abs_den_convergent_mul_sub_num_lt_one {θ : ℝ} (hθ : Irrational θ) (k : ℕ) :
    |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)| < 1 := by
  have hid := Real.den_convergent_mul_abs_err_add_eq_one (hθ.not_of_terminatedAt k)
  have hqk_pos : (0 : ℝ) < ((θ.convergent k).den : ℝ) := Nat.cast_pos.mpr (θ.convergent k).pos
  have hqk1_ge1 : (1 : ℝ) ≤ ((θ.convergent (k + 1)).den : ℝ) :=
    by exact_mod_cast (θ.convergent (k + 1)).pos
  have herr1_pos :
      0 < |((θ.convergent (k + 1)).den : ℝ) * θ - ((θ.convergent (k + 1)).num : ℝ)| := by
    rw [abs_pos, sub_ne_zero]
    intro heq
    have hne_den : ((θ.convergent (k + 1)).den : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (θ.convergent (k + 1)).den_nz
    apply hθ.ne_rat (θ.convergent (k + 1))
    rw [Rat.cast_def, eq_div_iff hne_den, mul_comm]
    exact heq
  have hle : |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)| ≤
      ((θ.convergent (k + 1)).den : ℝ) *
        |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)| :=
    le_mul_of_one_le_left (abs_nonneg _) hqk1_ge1
  have hprod_pos : 0 < ((θ.convergent k).den : ℝ) *
      |((θ.convergent (k + 1)).den : ℝ) * θ - ((θ.convergent (k + 1)).num : ℝ)| :=
    mul_pos hqk_pos herr1_pos
  linarith

/-- For irrational $\theta > 1$, every convergent satisfies $1 \le q_k \le p_k$. -/
theorem den_le_num_convergent_of_one_lt {θ : ℝ} (hθ : Irrational θ) (hθ1 : 1 < θ) (k : ℕ) :
    ((θ.convergent k).den : ℤ) ≤ (θ.convergent k).num := by
  have hlt := abs_den_convergent_mul_sub_num_lt_one hθ k
  have hq1 : (1 : ℝ) ≤ ((θ.convergent k).den : ℝ) := by exact_mod_cast (θ.convergent k).pos
  have hgt : (((θ.convergent k).den : ℤ) : ℝ) - 1 < ((θ.convergent k).num : ℝ) := by
    rw [Int.cast_natCast]
    nlinarith [(abs_lt.mp hlt).2]
  have hilt : ((θ.convergent k).den : ℤ) - 1 < (θ.convergent k).num := by exact_mod_cast hgt
  omega

/-- Explicit formula for $\|\mathbf{v}_k\|$ when $\theta > 1$ is irrational:
$\|\mathbf{v}_k\| = q_k + p_k\theta > 2q_k$. -/
theorem norm_convergentLatticeVec_eq {θ : ℝ} (hθ : Irrational θ) (hθ1 : 1 < θ) (k : ℕ) :
    ‖convergentLatticeVec θ k‖ =
      ((θ.convergent k).den : ℝ) + ((θ.convergent k).num : ℝ) * θ := by
  have hlt1 := abs_den_convergent_mul_sub_num_lt_one hθ k
  have hpq := den_le_num_convergent_of_one_lt hθ hθ1 k
  have hq1 : (1 : ℝ) ≤ ((θ.convergent k).den : ℝ) := by exact_mod_cast (θ.convergent k).pos
  have hp_ge_q : ((θ.convergent k).den : ℝ) ≤ ((θ.convergent k).num : ℝ) := by exact_mod_cast hpq
  have hv1_gt : 2 < ((θ.convergent k).den : ℝ) + ((θ.convergent k).num : ℝ) * θ := by nlinarith
  rw [norm_fin_two, convergentLatticeVec_zero_apply, convergentLatticeVec_one_apply,
    abs_of_pos (by linarith : 0 < ((θ.convergent k).den : ℝ) + ((θ.convergent k).num : ℝ) * θ)]
  exact max_eq_right (by linarith)

theorem theta_lt_norm_convergentLatticeVec {θ : ℝ} (hθ : Irrational θ) (hθ1 : 1 < θ) (k : ℕ) :
    θ < ‖convergentLatticeVec θ k‖ := by
  rw [norm_convergentLatticeVec_eq hθ hθ1 k]
  have hpq := den_le_num_convergent_of_one_lt hθ hθ1 k
  have hq1 : (1 : ℝ) ≤ ((θ.convergent k).den : ℝ) := by exact_mod_cast (θ.convergent k).pos
  have hp1 : (1 : ℝ) ≤ ((θ.convergent k).num : ℝ) :=
    le_trans hq1 (by exact_mod_cast hpq)
  nlinarith

/-- Strict monotonicity of $k \mapsto \|\mathbf{v}_k\|$ for irrational $\theta > 1$. -/
theorem strictMono_norm_convergentLatticeVec {θ : ℝ} (hθ : Irrational θ) (hθ1 : 1 < θ) :
    StrictMono (fun k : ℕ ↦ ‖convergentLatticeVec θ k‖) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [norm_convergentLatticeVec_eq hθ hθ1 k, norm_convergentLatticeVec_eq hθ hθ1 (k + 1)]
  have hmono_q : (θ.convergent k).den ≤ (θ.convergent (k + 1)).den :=
    Real.monotone_den_convergent θ k.le_succ
  have hid := Real.den_convergent_mul_abs_err_add_eq_one (hθ.not_of_terminatedAt k)
  have hqk_ge1 : (1 : ℝ) ≤ ((θ.convergent k).den : ℝ) := by exact_mod_cast (θ.convergent k).pos
  have hqk1_ge1 : (1 : ℝ) ≤ ((θ.convergent (k + 1)).den : ℝ) :=
    by exact_mod_cast (θ.convergent (k + 1)).pos
  have hsum_err :
      |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)| +
        |((θ.convergent (k + 1)).den : ℝ) * θ - ((θ.convergent (k + 1)).num : ℝ)| ≤ 1 := by
    have h1 := le_mul_of_one_le_left
      (abs_nonneg (((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ))) hqk1_ge1
    have h2 := le_mul_of_one_le_left
      (abs_nonneg (((θ.convergent (k + 1)).den : ℝ) * θ - ((θ.convergent (k + 1)).num : ℝ)))
      hqk_ge1
    linarith
  rcases eq_or_lt_of_le hmono_q with hq_eq | hq_lt
  · have hk0 : k = 0 := by
      by_contra hk_ne
      have hfib := Real.fib_succ_le_den_convergent hθ (k + 1)
      rw [show k + 1 + 1 = k + 2 by omega] at hfib
      have hfib3 : 2 ≤ Nat.fib (k + 2) :=
        (show 2 ≤ Nat.fib 3 by decide).trans (Nat.fib_mono (by omega))
      have hq2 : 2 ≤ (θ.convergent k).den := by omega
      have hq2R : (2 : ℝ) ≤ ((θ.convergent k).den : ℝ) := by exact_mod_cast hq2
      rw [← hq_eq] at hid
      have hsum_half :
          |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)| +
            |((θ.convergent (k + 1)).den : ℝ) * θ - ((θ.convergent (k + 1)).num : ℝ)| ≤
              1 / 2 := by
        rw [← hq_eq]
        nlinarith [abs_nonneg (((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)),
          abs_nonneg (((θ.convergent k).den : ℝ) * θ - ((θ.convergent (k + 1)).num : ℝ))]
      have hdiff_lt1 :
          |(((θ.convergent (k + 1)).num - (θ.convergent k).num : ℤ) : ℝ)| < 1 := by
        rw [← hq_eq] at hsum_half
        have htri : |((θ.convergent (k + 1)).num : ℝ) - ((θ.convergent k).num : ℝ)| ≤
            |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)| +
              |((θ.convergent k).den : ℝ) * θ - ((θ.convergent (k + 1)).num : ℝ)| := by
          calc |((θ.convergent (k + 1)).num : ℝ) - ((θ.convergent k).num : ℝ)|
              = |(((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)) -
                  (((θ.convergent k).den : ℝ) * θ - ((θ.convergent (k + 1)).num : ℝ))| := by
                ring_nf
            _ ≤ _ := abs_sub _ _
        push_cast
        linarith
      have hp_eq : (θ.convergent (k + 1)).num = (θ.convergent k).num := by
        have h0 := int_eq_zero_of_abs_cast_lt_one hdiff_lt1
        omega
      have hlt_err := Real.abs_den_convergent_succ_mul_sub_num_lt (hθ.not_of_terminatedAt k)
      rw [← hq_eq, hp_eq] at hlt_err
      exact lt_irrefl _ hlt_err
    subst hk0
    have hq0 : (θ.convergent 0).den = 1 := by simp [Real.convergent_zero]
    have hq1_eq1 : (θ.convergent 1).den = 1 := hq_eq.symm.trans hq0
    have hdet := Real.num_convergent_mul_den_sub (hθ.not_of_terminatedAt 0)
    simp only [zero_add] at hdet
    rw [hq0, hq1_eq1] at hdet
    have hp1_eq : (θ.convergent 1).num = (θ.convergent 0).num + 1 := by omega
    rw [hq0, hq1_eq1, hp1_eq]
    push_cast
    linarith
  · have hq_diff : (1 : ℝ) ≤ ((θ.convergent (k + 1)).den : ℝ) - ((θ.convergent k).den : ℝ) := by
      have h1 : (θ.convergent k).den + 1 ≤ (θ.convergent (k + 1)).den := hq_lt
      have hcast : (((θ.convergent k).den + 1 : ℕ) : ℝ) ≤ ((θ.convergent (k + 1)).den : ℝ) :=
        Nat.cast_le.mpr h1
      push_cast at hcast
      linarith
    have hp_gt : ((θ.convergent k).num : ℝ) < ((θ.convergent (k + 1)).num : ℝ) := by
      have htri : (((θ.convergent (k + 1)).den : ℝ) - ((θ.convergent k).den : ℝ)) * θ -
          (((θ.convergent (k + 1)).num : ℝ) - ((θ.convergent k).num : ℝ)) ≤
          |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)| +
            |((θ.convergent (k + 1)).den : ℝ) * θ - ((θ.convergent (k + 1)).num : ℝ)| := by
        calc (((θ.convergent (k + 1)).den : ℝ) - ((θ.convergent k).den : ℝ)) * θ -
              (((θ.convergent (k + 1)).num : ℝ) - ((θ.convergent k).num : ℝ))
            = (((θ.convergent (k + 1)).den : ℝ) * θ - ((θ.convergent (k + 1)).num : ℝ)) -
                (((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)) := by ring
          _ ≤ |((θ.convergent (k + 1)).den : ℝ) * θ - ((θ.convergent (k + 1)).num : ℝ)| +
                |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)| := by
            linarith [le_abs_self (((θ.convergent (k + 1)).den : ℝ) * θ -
              ((θ.convergent (k + 1)).num : ℝ)),
              neg_le_abs (((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ))]
          _ = _ := add_comm _ _
      nlinarith
    have hq_lt_R : ((θ.convergent k).den : ℝ) < ((θ.convergent (k + 1)).den : ℝ) :=
      Nat.cast_lt.mpr hq_lt
    nlinarith

/-- Every basis vector $\pm A_\theta(1, 0)$ is a relative minimum of $\Lambda_\theta$ for
$\theta > 1$. -/
theorem isRelativeMinimum_thetaLatticeVec_one_zero {θ : ℝ} (hθ1 : 1 < θ) :
    IsRelativeMinimum (thetaLattice θ) (thetaLatticeVec θ 1 0) := by
  refine ⟨thetaLatticeVec_mem θ 1 0, ?_⟩
  rintro ⟨w, hwΛ, hw0, hle, hsum⟩
  obtain ⟨u, v, rfl⟩ := mem_thetaLattice_iff.mp hwΛ
  have huv : ¬(u = 0 ∧ v = 0) := by rwa [ne_eq, thetaLatticeVec_eq_zero_iff θ u v] at hw0
  have hle0 := hle 0
  have hle1 := hle 1
  simp only [thetaLatticeVec_zero_apply, thetaLatticeVec_one_apply, Int.cast_one, mul_one,
    Int.cast_zero, sub_zero, mul_zero, add_zero, abs_of_pos (by linarith : 0 < θ), abs_one]
    at hle0 hle1
  have hsq_id : ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) * (θ ^ 2 + 1) =
      (θ * (u : ℝ) - (v : ℝ)) ^ 2 + ((u : ℝ) + θ * (v : ℝ)) ^ 2 := by ring
  have hsq_rhs : (θ * (u : ℝ) - (v : ℝ)) ^ 2 + ((u : ℝ) + θ * (v : ℝ)) ^ 2 ≤ θ ^ 2 + 1 := by
    nlinarith [abs_le.mp hle0, abs_le.mp hle1]
  have huv_sq_R : (u : ℝ) ^ 2 + (v : ℝ) ^ 2 ≤ 1 := by
    nlinarith [show 0 < θ ^ 2 + 1 by positivity]
  have huv_sq : u ^ 2 + v ^ 2 ≤ 1 := by exact_mod_cast huv_sq_R
  have hu_b : -1 ≤ u ∧ u ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hv_b : -1 ≤ v ∧ v ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  simp only [Fin.sum_univ_two, thetaLatticeVec_zero_apply, thetaLatticeVec_one_apply,
    Int.cast_one, mul_one, Int.cast_zero, sub_zero, mul_zero, add_zero,
    abs_of_pos (by linarith : 0 < θ), abs_one] at hsum
  rcases (show u = -1 ∨ u = 0 ∨ u = 1 by omega) with rfl | rfl | rfl <;>
    rcases (show v = -1 ∨ v = 0 ∨ v = 1 by omega) with rfl | rfl | rfl
  · norm_num at huv_sq
  · simp [abs_of_pos (by linarith : 0 < θ)] at hsum
  · norm_num at huv_sq
  · simp [abs_of_pos (by linarith : 0 < θ)] at hle1; linarith
  · exact huv ⟨rfl, rfl⟩
  · simp [abs_of_pos (by linarith : 0 < θ)] at hle1; linarith
  · norm_num at huv_sq
  · simp [abs_of_pos (by linarith : 0 < θ)] at hsum
  · norm_num at huv_sq

/-- Every convergent vector $\mathbf{v}_k = (q_k\theta - p_k, q_k + p_k\theta)$ is a relative
minimum of $\Lambda_\theta$ for irrational $\theta > 1$. -/
theorem isRelativeMinimum_convergentLatticeVec {θ : ℝ} (hθ : Irrational θ) (hθ1 : 1 < θ)
    (k : ℕ) :
    IsRelativeMinimum (thetaLattice θ) (convergentLatticeVec θ k) := by
  refine ⟨convergentLatticeVec_mem θ k, ?_⟩
  rintro ⟨w₀, hw₀Λ, hw₀0, hle₀, hsum₀⟩
  obtain ⟨u₀, v₀, rfl⟩ := mem_thetaLattice_iff.mp hw₀Λ
  let sgn : ℤ := if 0 ≤ u₀ then 1 else -1
  let u : ℤ := sgn * u₀
  let v : ℤ := sgn * v₀
  have hsgn_abs : |(sgn : ℝ)| = 1 := by
    dsimp [sgn]; split_ifs <;> norm_num
  have hu_nonneg : 0 ≤ u := by
    dsimp [u, sgn]; split_ifs with h <;> omega
  have huv_ne : ¬(u = 0 ∧ v = 0) := by
    have hu₀v₀ : ¬(u₀ = 0 ∧ v₀ = 0) := by
      rwa [ne_eq, thetaLatticeVec_eq_zero_iff θ u₀ v₀] at hw₀0
    dsimp [u, v, sgn]
    split_ifs <;> omega
  have hle_0 : |θ * (u : ℝ) - (v : ℝ)| ≤
      |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)| := by
    have h0 := hle₀ 0
    simp only [thetaLatticeVec_zero_apply, convergentLatticeVec_zero_apply] at h0
    have heq : |θ * (u : ℝ) - (v : ℝ)| = |θ * (u₀ : ℝ) - (v₀ : ℝ)| := by
      dsimp [u, v]
      push_cast
      rw [show θ * ((sgn : ℝ) * (u₀ : ℝ)) - (sgn : ℝ) * (v₀ : ℝ) =
        (sgn : ℝ) * (θ * (u₀ : ℝ) - (v₀ : ℝ)) by ring, abs_mul, hsgn_abs, one_mul]
    rwa [heq]
  have hle_1 : |(u : ℝ) + θ * (v : ℝ)| ≤
      ((θ.convergent k).den : ℝ) + ((θ.convergent k).num : ℝ) * θ := by
    have h1 := hle₀ 1
    have hpq := den_le_num_convergent_of_one_lt hθ hθ1 k
    have hq_pos : (1 : ℝ) ≤ ((θ.convergent k).den : ℝ) := by exact_mod_cast (θ.convergent k).pos
    have hp_pos : (1 : ℝ) ≤ ((θ.convergent k).num : ℝ) :=
      le_trans hq_pos (by exact_mod_cast hpq)
    have hv1_pos : 0 < ((θ.convergent k).den : ℝ) + ((θ.convergent k).num : ℝ) * θ := by nlinarith
    simp only [thetaLatticeVec_one_apply, convergentLatticeVec_one_apply, abs_of_pos hv1_pos] at h1
    have heq : |(u : ℝ) + θ * (v : ℝ)| = |(u₀ : ℝ) + θ * (v₀ : ℝ)| := by
      dsimp [u, v]
      push_cast
      rw [show (sgn : ℝ) * (u₀ : ℝ) + θ * ((sgn : ℝ) * (v₀ : ℝ)) =
        (sgn : ℝ) * ((u₀ : ℝ) + θ * (v₀ : ℝ)) by ring, abs_mul, hsgn_abs, one_mul]
    rwa [heq]
  have hsum_lt :
      |θ * (u : ℝ) - (v : ℝ)| + |(u : ℝ) + θ * (v : ℝ)| <
        |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)| +
          |((θ.convergent k).den : ℝ) + ((θ.convergent k).num : ℝ) * θ| := by
    simp only [Fin.sum_univ_two, thetaLatticeVec_zero_apply, thetaLatticeVec_one_apply,
      convergentLatticeVec_zero_apply, convergentLatticeVec_one_apply] at hsum₀
    have heq0 : |θ * (u : ℝ) - (v : ℝ)| = |θ * (u₀ : ℝ) - (v₀ : ℝ)| := by
      dsimp [u, v]; push_cast
      rw [show θ * ((sgn : ℝ) * (u₀ : ℝ)) - (sgn : ℝ) * (v₀ : ℝ) =
        (sgn : ℝ) * (θ * (u₀ : ℝ) - (v₀ : ℝ)) by ring, abs_mul, hsgn_abs, one_mul]
    have heq1 : |(u : ℝ) + θ * (v : ℝ)| = |(u₀ : ℝ) + θ * (v₀ : ℝ)| := by
      dsimp [u, v]; push_cast
      rw [show (sgn : ℝ) * (u₀ : ℝ) + θ * ((sgn : ℝ) * (v₀ : ℝ)) =
        (sgn : ℝ) * ((u₀ : ℝ) + θ * (v₀ : ℝ)) by ring, abs_mul, hsgn_abs, one_mul]
    linarith
  have herr_lt1 := abs_den_convergent_mul_sub_num_lt_one hθ k
  -- Step 1: u ≥ 1 (if u = 0 then |v| ≥ 1 > |q_k θ - p_k|).
  have hu_pos : 1 ≤ u := by
    rcases eq_or_lt_of_le hu_nonneg with hu0 | hup
    · exfalso
      have hv_ne : v ≠ 0 := fun hv0 ↦ huv_ne ⟨hu0.symm, hv0⟩
      have hv1 : (1 : ℝ) ≤ |(v : ℝ)| := by exact_mod_cast (Int.one_le_abs hv_ne)
      have h0 : |(v : ℝ)| ≤ |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)| := by
        simpa [← hu0] using hle_0
      linarith
    · omega
  -- Step 2: v ≥ 1 since |θ u - v| < 1 and θ u > 1.
  have hv_pos : 1 ≤ v := by
    have huR : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_pos
    have hlt_uv : |θ * (u : ℝ) - (v : ℝ)| < 1 := lt_of_le_of_lt hle_0 herr_lt1
    have hv_gt0 : ((0 : ℤ) : ℝ) < (v : ℝ) := by
      simp only [Int.cast_zero]
      nlinarith [(abs_lt.mp hlt_uv).2]
    have hilt : 0 < v := Int.cast_lt.mp hv_gt0
    omega
  -- Step 3: u ≤ q_k (if u ≥ q_k + 1 then v ≤ p_k - 1, forcing θ u - v > 1 > |q_k θ - p_k|).
  have hu_le_q : u ≤ ((θ.convergent k).den : ℤ) := by
    by_contra! hu_gt
    have hu_ge : (((θ.convergent k).den : ℤ) : ℝ) + 1 ≤ (u : ℝ) := by
      exact_mod_cast (show ((θ.convergent k).den : ℤ) + 1 ≤ u by omega)
    rw [Int.cast_natCast] at hu_ge
    have huv_pos : 0 < (u : ℝ) + θ * (v : ℝ) := by
      have huR : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_pos
      have hvR : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_pos
      nlinarith
    rw [abs_of_pos huv_pos] at hle_1
    have hv_lt_p : (v : ℝ) < ((θ.convergent k).num : ℝ) := by nlinarith
    have hv_lt_pZ : v < (θ.convergent k).num := Int.cast_lt.mp hv_lt_p
    have hv_le_pm1 : (v : ℝ) ≤ ((θ.convergent k).num : ℝ) - 1 := by
      have hZ : v ≤ (θ.convergent k).num - 1 := by omega
      exact_mod_cast hZ
    have hdiff_gt1 : 1 < θ * (u : ℝ) - (v : ℝ) := by
      nlinarith [(abs_lt.mp herr_lt1).1]
    have habs_gt1 : 1 < |θ * (u : ℝ) - (v : ℝ)| := lt_of_lt_of_le hdiff_gt1 (le_abs_self _)
    linarith
  -- Step 4: compare (u, v) against (q_k, p_k) for k = 0 vs k ≥ 1.
  rcases eq_or_ne k 0 with rfl | hk_ne
  · have hq0 : (θ.convergent 0).den = 1 := by simp [Real.convergent_zero]
    have hp0 : (θ.convergent 0).num = ⌊θ⌋ := by simp [Real.convergent_zero]
    have hu_eq1 : u = 1 := by rw [hq0] at hu_le_q; omega
    have huv_pos : 0 < (1 : ℝ) + θ * (v : ℝ) := by
      have hvR : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_pos
      nlinarith
    simp only [hu_eq1, hq0, hp0, Nat.cast_one, one_mul, mul_one,
      Int.cast_one] at hle_0 hle_1 hsum_lt
    rw [abs_of_pos huv_pos] at hle_1
    have hv_le_fl : v ≤ ⌊θ⌋ := by
      have hvR : (v : ℝ) ≤ (⌊θ⌋ : ℝ) := by nlinarith
      exact Int.cast_le.mp hvR
    rcases eq_or_lt_of_le hv_le_fl with hv_eq | hv_lt
    · rw [hv_eq, mul_comm θ] at hsum_lt
      exact lt_irrefl _ hsum_lt
    · have hv_le_m1 : (v : ℝ) ≤ (⌊θ⌋ : ℝ) - 1 := by
        have hZ : v ≤ ⌊θ⌋ - 1 := by omega
        exact_mod_cast hZ
      have hfr_nonneg : 0 ≤ θ - (⌊θ⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le θ)
      rw [abs_of_nonneg hfr_nonneg] at hle_0
      have hgt : θ - (⌊θ⌋ : ℝ) < |θ - (v : ℝ)| := by
        calc θ - (⌊θ⌋ : ℝ) < θ - (v : ℝ) := by linarith
          _ ≤ |θ - (v : ℝ)| := le_abs_self _
      linarith
  · have hbest := hθ.isBestApproxSecondKind_convergent_of_one_le (Nat.pos_of_ne_zero hk_ne)
    let q' : ℕ := u.toNat
    have hq'_cast : (q' : ℤ) = u := Int.toNat_of_nonneg (by omega)
    have hq'_R : (q' : ℝ) = (u : ℝ) := by exact_mod_cast hq'_cast
    have hq'1 : 1 ≤ q' := by omega
    have hq'_le : q' ≤ (θ.convergent k).den := by omega
    rcases eq_or_lt_of_le hq'_le with hq_eq | hq_lt
    · have hu_eq : u = ((θ.convergent k).den : ℤ) := by rw [← hq'_cast, hq_eq]
      rcases eq_or_ne v (θ.convergent k).num with hv_eq | hv_ne
      · rw [hu_eq, hv_eq] at hsum_lt
        simp only [Int.cast_natCast, mul_comm θ] at hsum_lt
        rw [add_comm (((θ.convergent k).den : ℝ))] at hsum_lt
        exact lt_irrefl _ hsum_lt
      · have hstrict := hbest.2.1 v hv_ne
        rw [hu_eq, Int.cast_natCast, mul_comm θ] at hle_0
        linarith
    · have hstrict := hbest.2.2 q' hq'1 hq_lt v
      rw [← hq'_R, mul_comm θ] at hle_0
      linarith

/-- First-quadrant reduction for Equation (11): any relative minimum $A_\theta(x, y)$ with
$x \ge 1, y \ge 1$ ($\theta > 1$) is a convergent vector $\mathbf{v}_k$. -/
private theorem exists_eq_convergentLatticeVec_of_pos_pos {θ : ℝ}
    (hθ1 : 1 < θ) {x y : ℤ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hrel : IsRelativeMinimum (thetaLattice θ) (thetaLatticeVec θ x y)) :
    ∃ k : ℕ, thetaLatticeVec θ x y = convergentLatticeVec θ k := by
  have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hz1_pos : 0 < (x : ℝ) + θ * (y : ℝ) := by nlinarith
  have herr_lt1 : |θ * (x : ℝ) - (y : ℝ)| < 1 := by
    by_contra! hge1
    refine hrel.2 ⟨thetaLatticeVec θ 0 1, thetaLatticeVec_mem θ 0 1, ?_, ?_, ?_⟩
    · rw [ne_eq, thetaLatticeVec_eq_zero_iff]; omega
    · intro i
      fin_cases i
      · simpa using hge1
      · simp only [Fin.mk_one, thetaLatticeVec_one_apply, Int.cast_zero, zero_add, Int.cast_one,
          mul_one, abs_of_pos (by linarith : 0 < θ), abs_of_pos hz1_pos]
        nlinarith
    · simp only [Fin.sum_univ_two, thetaLatticeVec_zero_apply, thetaLatticeVec_one_apply,
        Int.cast_zero, mul_zero, zero_sub, abs_neg, Int.cast_one, abs_one, zero_add, mul_one,
        abs_of_pos (by linarith : 0 < θ), abs_of_pos hz1_pos]
      nlinarith
  rcases eq_or_lt_of_le hx with hx1 | hx_gt1
  · subst hx1
    simp only [Int.cast_one, mul_one] at herr_lt1
    have hy_bounds : ⌊θ⌋ ≤ y ∧ y ≤ ⌊θ⌋ + 1 := by
      have h1 : θ - 1 < (y : ℝ) := by linarith [(abs_lt.mp herr_lt1).2]
      have h2 : (y : ℝ) < θ + 1 := by linarith [(abs_lt.mp herr_lt1).1]
      have hlt_hi : y < ⌊θ⌋ + 2 := by
        have hfl_le : (⌊θ⌋ : ℝ) ≤ θ := Int.floor_le θ
        have hfr_lt : θ < (⌊θ⌋ : ℝ) + 1 := Int.lt_floor_add_one θ
        have hR : (y : ℝ) < ((⌊θ⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
        exact Int.cast_lt.mp hR
      have hgt_lo : ⌊θ⌋ - 1 < y := by
        have hfl_le : (⌊θ⌋ : ℝ) ≤ θ := Int.floor_le θ
        have hR : ((⌊θ⌋ - 1 : ℤ) : ℝ) < (y : ℝ) := by push_cast; linarith
        exact Int.cast_lt.mp hR
      omega
    rcases (show y = ⌊θ⌋ ∨ y = ⌊θ⌋ + 1 by omega) with rfl | rfl
    · refine ⟨0, ?_⟩
      rw [convergentLatticeVec_def]
      simp [Real.convergent_zero]
    · have hfl_pos : 1 ≤ ⌊θ⌋ := Int.le_floor.mpr (by norm_num; linarith)
      have hflR : (1 : ℝ) ≤ (⌊θ⌋ : ℝ) := by exact_mod_cast hfl_pos
      have hfr_gt_half : 1 / 2 < θ - (⌊θ⌋ : ℝ) := by
        by_contra! hle_half
        refine hrel.2 ⟨thetaLatticeVec θ 1 ⌊θ⌋, thetaLatticeVec_mem θ 1 ⌊θ⌋, ?_, ?_, ?_⟩
        · rw [ne_eq, thetaLatticeVec_eq_zero_iff]; omega
        · intro i
          fin_cases i
          · simp only [Fin.zero_eta, thetaLatticeVec_zero_apply, Int.cast_one, mul_one,
              Int.cast_add]
            rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le θ)),
              show θ - ((⌊θ⌋ : ℝ) + 1) = (θ - (⌊θ⌋ : ℝ)) - 1 by ring,
              abs_of_nonpos (by linarith [Int.lt_floor_add_one θ])]
            linarith
          · simp only [Fin.mk_one, thetaLatticeVec_one_apply, Int.cast_one, Int.cast_add,
              abs_of_pos (by nlinarith : 0 < (1 : ℝ) + θ * (⌊θ⌋ : ℝ)),
              abs_of_pos (by nlinarith : 0 < (1 : ℝ) + θ * ((⌊θ⌋ : ℝ) + 1))]
            nlinarith
        · simp only [Fin.sum_univ_two, thetaLatticeVec_zero_apply, thetaLatticeVec_one_apply,
            Int.cast_one, mul_one, Int.cast_add,
            abs_of_nonneg (sub_nonneg.mpr (Int.floor_le θ)),
            abs_of_pos (by nlinarith : 0 < (1 : ℝ) + θ * (⌊θ⌋ : ℝ)),
            abs_of_pos (by nlinarith : 0 < (1 : ℝ) + θ * ((⌊θ⌋ : ℝ) + 1))]
          rw [show θ - ((⌊θ⌋ : ℝ) + 1) = (θ - (⌊θ⌋ : ℝ)) - 1 by ring,
            abs_of_nonpos (by linarith [Int.lt_floor_add_one θ])]
          nlinarith
      have hbest : Real.IsBestApproxSecondKind θ (⌊θ⌋ + 1) 1 := by
        rw [Real.isBestApproxSecondKind_one_iff]
        intro p' hp'
        have herr_half : |θ - ((⌊θ⌋ + 1 : ℤ) : ℝ)| < 1 / 2 := by
          push_cast
          rw [show θ - ((⌊θ⌋ : ℝ) + 1) = (θ - (⌊θ⌋ : ℝ)) - 1 by ring,
            abs_of_nonpos (by linarith [Int.lt_floor_add_one θ])]
          linarith
        have h1 : (1 : ℝ) ≤ |((⌊θ⌋ + 1 - p' : ℤ) : ℝ)| :=
          by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hp'.symm)
        have htri : |((⌊θ⌋ + 1 : ℤ) : ℝ) - (p' : ℝ)| ≤
            |θ - ((⌊θ⌋ + 1 : ℤ) : ℝ)| + |θ - (p' : ℝ)| := by
          calc |((⌊θ⌋ + 1 : ℤ) : ℝ) - (p' : ℝ)|
              = |(θ - (p' : ℝ)) - (θ - ((⌊θ⌋ + 1 : ℤ) : ℝ))| := by ring_nf
            _ ≤ |θ - (p' : ℝ)| + |θ - ((⌊θ⌋ + 1 : ℤ) : ℝ)| := abs_sub _ _
            _ = _ := add_comm _ _
        push_cast at h1 htri herr_half ⊢
        linarith
      obtain ⟨k, hp_eq, hq_eq⟩ := hbest.exists_eq_convergent
      refine ⟨k, ?_⟩
      rw [convergentLatticeVec_def]
      simp [← hp_eq, ← hq_eq]
  · let q : ℕ := x.toNat
    have hq_cast : (q : ℤ) = x := Int.toNat_of_nonneg (by omega)
    have hq_R : (q : ℝ) = (x : ℝ) := by exact_mod_cast hq_cast
    have h_lt_den : ∀ q' : ℕ, 1 ≤ q' → q' < q → ∀ p' : ℤ,
        |(q : ℝ) * θ - (y : ℝ)| < |(q' : ℝ) * θ - (p' : ℝ)| := by
      intro q' hq'1 hq'lt p'
      by_contra! hle_err
      rw [hq_R, mul_comm (x : ℝ) θ] at hle_err
      have hq'R : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq'1
      have hq'_le_xm1 : (q' : ℝ) ≤ (x : ℝ) - 1 := by
        have hZ : (q' : ℤ) ≤ x - 1 := by omega
        exact_mod_cast hZ
      have hp'_pos : 1 ≤ p' := by
        have hlt1 : |(q' : ℝ) * θ - (p' : ℝ)| < 1 := lt_of_le_of_lt hle_err herr_lt1
        have hgt0 : ((0 : ℤ) : ℝ) < (p' : ℝ) := by
          simp only [Int.cast_zero]; nlinarith [(abs_lt.mp hlt1).2]
        have hilt : 0 < p' := Int.cast_lt.mp hgt0
        omega
      have hp'_le_y : p' ≤ y := by
        have hp'_lt : (p' : ℝ) < ((y + 1 : ℤ) : ℝ) := by
          push_cast
          have h1 := (abs_le.mp hle_err).1
          by_cases hsign : 0 ≤ θ * (x : ℝ) - (y : ℝ)
          · rw [abs_of_nonneg hsign] at h1 herr_lt1
            nlinarith
          · rw [abs_of_neg (lt_of_not_ge hsign)] at h1 herr_lt1
            nlinarith
        have hilt : p' < y + 1 := Int.cast_lt.mp hp'_lt
        omega
      have hp'R : (1 : ℝ) ≤ (p' : ℝ) := by exact_mod_cast hp'_pos
      have hp'yR : (p' : ℝ) ≤ (y : ℝ) := by exact_mod_cast hp'_le_y
      have hw1_pos : 0 < (q' : ℝ) + θ * (p' : ℝ) := by nlinarith
      refine hrel.2 ⟨thetaLatticeVec θ (q' : ℤ) p', thetaLatticeVec_mem θ (q' : ℤ) p', ?_, ?_, ?_⟩
      · rw [ne_eq, thetaLatticeVec_eq_zero_iff]; omega
      · intro i
        fin_cases i
        · simpa [mul_comm θ] using hle_err
        · simp only [Fin.mk_one, thetaLatticeVec_one_apply, Int.cast_natCast,
            abs_of_pos hw1_pos, abs_of_pos hz1_pos]
          nlinarith
      · simp only [Fin.sum_univ_two, thetaLatticeVec_zero_apply, thetaLatticeVec_one_apply,
          Int.cast_natCast, abs_of_pos hw1_pos, abs_of_pos hz1_pos]
        rw [mul_comm θ (q' : ℝ)]
        nlinarith
    have herr_half : |(q : ℝ) * θ - (y : ℝ)| < 1 / 2 := by
      have h1 := h_lt_den 1 le_rfl (by omega) (round θ)
      rw [Nat.cast_one] at h1
      have hdist : |(1 : ℝ) * θ - (round θ : ℝ)| ≤ 1 / 2 := by
        simpa [Real.distInt_def] using Real.distInt_le_half θ
      linarith
    have hbest : Real.IsBestApproxSecondKind θ y q := by
      refine ⟨by omega, fun p' hp' ↦ ?_, h_lt_den⟩
      have h1 : (1 : ℝ) ≤ |((y - p' : ℤ) : ℝ)| :=
        by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hp'.symm)
      have htri :
          |(y : ℝ) - (p' : ℝ)| ≤ |(q : ℝ) * θ - (y : ℝ)| + |(q : ℝ) * θ - (p' : ℝ)| := by
        calc |(y : ℝ) - (p' : ℝ)|
            = |((q : ℝ) * θ - (p' : ℝ)) - ((q : ℝ) * θ - (y : ℝ))| := by ring_nf
          _ ≤ |(q : ℝ) * θ - (p' : ℝ)| + |(q : ℝ) * θ - (y : ℝ)| := abs_sub _ _
          _ = _ := add_comm _ _
      push_cast at h1
      linarith
    obtain ⟨k, hp_eq, hq_eq⟩ := hbest.exists_eq_convergent
    refine ⟨k, ?_⟩
    have hx_eq : x = ((θ.convergent k).den : ℤ) := by rw [← hq_cast, hq_eq]
    rw [convergentLatticeVec_def]
    simp [hx_eq, ← hp_eq]

/-- **Equation (11)** (`\label{eq:vertices}`, `weak_exp_real_number.tex:L583-590`): for irrational
$\theta > 1$ and any nonzero $\mathbf{z} \in \Lambda_\theta$, $\mathbf{z}$ is a relative minimum of
$\Lambda_\theta$ if and only if $\mathbf{z}$ belongs to the Klein-polygon vertex set
`IsKleinVertexThetaLattice θ z` (i.e., the images under $A_\theta$ of
$\pm(1, 0), \pm(0, 1), \pm(q_k, p_k), \pm(p_k, -q_k)$ for $k \ge 0$). -/
theorem isRelativeMinimum_thetaLattice_iff {θ : ℝ} (hθ : Irrational θ) (hθ1 : 1 < θ)
    {z : Fin 2 → ℝ} (hz_ne : z ≠ 0) :
    IsRelativeMinimum (thetaLattice θ) z ↔ IsKleinVertexThetaLattice θ z := by
  constructor
  · intro hrel
    obtain ⟨x, y, rfl⟩ := mem_thetaLattice_iff.mp hrel.1
    have hxy : ¬(x = 0 ∧ y = 0) := by rwa [ne_eq, thetaLatticeVec_eq_zero_iff θ x y] at hz_ne
    rcases eq_or_ne x 0 with rfl | hx_ne
    · have hy_ne : y ≠ 0 := fun hy0 ↦ hxy ⟨rfl, hy0⟩
      have hy_abs1 : |y| = 1 := by
        by_contra hne1
        have hy_ge2 : (2 : ℝ) ≤ |(y : ℝ)| := by
          have h1 : 1 ≤ |y| := Int.one_le_abs hy_ne
          have h2 : 2 ≤ |y| := by omega
          exact_mod_cast h2
        refine hrel.2 ⟨thetaLatticeVec θ 0 1, thetaLatticeVec_mem θ 0 1, ?_, ?_, ?_⟩
        · rw [ne_eq, thetaLatticeVec_eq_zero_iff]; omega
        · intro i
          fin_cases i
          · simp only [Fin.zero_eta, thetaLatticeVec_zero_apply, Int.cast_zero, mul_zero, zero_sub,
              abs_neg, Int.cast_one, abs_one]
            linarith
          · simp only [Fin.mk_one, thetaLatticeVec_one_apply, Int.cast_zero, zero_add,
              Int.cast_one, mul_one, abs_mul, abs_of_pos (by linarith : 0 < θ)]
            nlinarith
        · simp only [Fin.sum_univ_two, thetaLatticeVec_zero_apply, thetaLatticeVec_one_apply,
            Int.cast_zero, mul_zero, zero_sub, abs_neg, Int.cast_one, abs_one, zero_add, mul_one,
            abs_mul, abs_of_pos (by linarith : 0 < θ)]
          nlinarith
      rcases (show y = 1 ∨ y = -1 by
          have hb := abs_le.mp (le_of_eq hy_abs1); omega) with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · have hneg : thetaLatticeVec θ 0 (-1) = -thetaLatticeVec θ 0 1 := by
          ext i; fin_cases i <;> simp
        rw [hneg]
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rcases eq_or_ne y 0 with rfl | hy_ne
      · have hrot_rel : IsRelativeMinimum (thetaLattice θ) (thetaLatticeVec θ 0 x) := by
          have hr := isRelativeMinimum_rot90_thetaLattice_iff.mpr hrel
          rwa [rot90_thetaLatticeVec, neg_zero] at hr
        have hx_abs1 : |x| = 1 := by
          by_contra hne1
          have hx_ge2 : (2 : ℝ) ≤ |(x : ℝ)| := by
            have h1 : 1 ≤ |x| := Int.one_le_abs hx_ne
            have h2 : 2 ≤ |x| := by omega
            exact_mod_cast h2
          refine hrot_rel.2 ⟨thetaLatticeVec θ 0 1, thetaLatticeVec_mem θ 0 1, ?_, ?_, ?_⟩
          · rw [ne_eq, thetaLatticeVec_eq_zero_iff]; omega
          · intro i
            fin_cases i
            · simp only [Fin.zero_eta, thetaLatticeVec_zero_apply, Int.cast_zero, mul_zero,
                zero_sub, abs_neg, Int.cast_one, abs_one]
              linarith
            · simp only [Fin.mk_one, thetaLatticeVec_one_apply, Int.cast_zero, zero_add,
                Int.cast_one, mul_one, abs_mul, abs_of_pos (by linarith : 0 < θ)]
              nlinarith
          · simp only [Fin.sum_univ_two, thetaLatticeVec_zero_apply, thetaLatticeVec_one_apply,
              Int.cast_zero, mul_zero, zero_sub, abs_neg, Int.cast_one, abs_one, zero_add, mul_one,
              abs_mul, abs_of_pos (by linarith : 0 < θ)]
            nlinarith
        rcases (show x = 1 ∨ x = -1 by
            have hb := abs_le.mp (le_of_eq hx_abs1); omega) with rfl | rfl
        · exact Or.inl rfl
        · have hneg : thetaLatticeVec θ (-1) 0 = -thetaLatticeVec θ 1 0 := by
            ext i; fin_cases i <;> simp
          rw [hneg]
          exact Or.inr (Or.inl rfl)
      · have hneg_vec : ∀ a b : ℤ, -thetaLatticeVec θ a b = thetaLatticeVec θ (-a) (-b) := by
          intro a b
          ext i
          fin_cases i
          · simp
            ring
          · simp
            ring
        rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos <;>
          rcases lt_or_gt_of_ne hy_ne with hy_neg | hy_pos
        · have hrel' : IsRelativeMinimum (thetaLattice θ) (thetaLatticeVec θ (-x) (-y)) := by
            rw [← hneg_vec]; exact isRelativeMinimum_neg_iff.mpr hrel
          obtain ⟨k, hk⟩ := exists_eq_convergentLatticeVec_of_pos_pos hθ1 (by omega) (by omega)
            hrel'
          rw [← isKleinVertexThetaLattice_neg_iff, hneg_vec, hk]
          exact convergentLatticeVec_isKleinVertex θ k
        · have hrel_rot : IsRelativeMinimum (thetaLattice θ) (thetaLatticeVec θ y (-x)) := by
            have hr := isRelativeMinimum_neg_iff.mpr
              (isRelativeMinimum_rot90_thetaLattice_iff.mpr hrel)
            rwa [rot90_thetaLatticeVec, hneg_vec, neg_neg] at hr
          obtain ⟨k, hk⟩ := exists_eq_convergentLatticeVec_of_pos_pos hθ1 (by omega) (by omega)
            hrel_rot
          rw [← isKleinVertexThetaLattice_rot90_iff, ← isKleinVertexThetaLattice_neg_iff,
            rot90_thetaLatticeVec, hneg_vec, neg_neg, hk]
          exact convergentLatticeVec_isKleinVertex θ k
        · have hrel_rot : IsRelativeMinimum (thetaLattice θ) (thetaLatticeVec θ (-y) x) := by
            have hr := isRelativeMinimum_rot90_thetaLattice_iff.mpr hrel
            rwa [rot90_thetaLatticeVec] at hr
          obtain ⟨k, hk⟩ := exists_eq_convergentLatticeVec_of_pos_pos hθ1 (by omega) (by omega)
            hrel_rot
          rw [← isKleinVertexThetaLattice_rot90_iff, rot90_thetaLatticeVec, hk]
          exact convergentLatticeVec_isKleinVertex θ k
        · obtain ⟨k, hk⟩ := exists_eq_convergentLatticeVec_of_pos_pos hθ1 (by omega) (by omega)
            hrel
          rw [hk]
          exact convergentLatticeVec_isKleinVertex θ k
  · have h10 := isRelativeMinimum_thetaLatticeVec_one_zero hθ1
    have h01 : IsRelativeMinimum (thetaLattice θ) (thetaLatticeVec θ 0 1) := by
      have hr := isRelativeMinimum_rot90_thetaLattice_iff.mpr h10
      rwa [rot90_thetaLatticeVec, neg_zero] at hr
    rintro (rfl | rfl | rfl | rfl | ⟨k, rfl | rfl | rfl | rfl⟩)
    · exact h10
    · exact isRelativeMinimum_neg_iff.mpr h10
    · exact h01
    · exact isRelativeMinimum_neg_iff.mpr h01
    · exact isRelativeMinimum_convergentLatticeVec hθ hθ1 k
    · exact isRelativeMinimum_neg_iff.mpr (isRelativeMinimum_convergentLatticeVec hθ hθ1 k)
    · have hpk : thetaLatticeVec θ (θ.convergent k).num (-((θ.convergent k).den : ℤ)) =
          -rot90 (convergentLatticeVec θ k) := by
        rw [rot90_convergentLatticeVec_eq, neg_neg]
      rw [hpk, isRelativeMinimum_neg_iff, isRelativeMinimum_rot90_thetaLattice_iff]
      exact isRelativeMinimum_convergentLatticeVec hθ hθ1 k
    · rw [← rot90_convergentLatticeVec_eq, isRelativeMinimum_rot90_thetaLattice_iff]
      exact isRelativeMinimum_convergentLatticeVec hθ hθ1 k

/-! ### Section 5.3: Lemma 3 and upper bounds for $\hat{\hat\omega}$ -/

private theorem two_mul_goldenRatio_pow_lt_three_fib :
    ∀ m : ℕ, 2 ≤ m → 2 * Real.goldenRatio ^ m < 3 * (Nat.fib (m + 1) : ℝ) := by
  intro m hm
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = j + 2 := ⟨m - 2, by omega⟩
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | _ | j
    · have hlt2 := Real.goldenRatio_lt_two
      have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
      have hfib3 : (Nat.fib 3 : ℝ) = 2 := by norm_num
      rw [show 0 + 2 = 2 from rfl, show 2 + 1 = 3 from rfl, hsq, hfib3]
      linarith
    · have hsqrt5 : √5 < 5 / 2 := by
        have hsq : (√5) ^ 2 < (5 / 2 : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
          norm_num
        nlinarith [Real.sqrt_nonneg 5]
      have hphi_lt : Real.goldenRatio < 7 / 4 := by
        rw [Real.goldenRatio]
        linarith
      have hcube : Real.goldenRatio ^ 3 = 2 * Real.goldenRatio + 1 := by
        calc Real.goldenRatio ^ 3 = Real.goldenRatio ^ 2 * Real.goldenRatio := by ring
          _ = (Real.goldenRatio + 1) * Real.goldenRatio := by rw [Real.goldenRatio_sq]
          _ = Real.goldenRatio ^ 2 + Real.goldenRatio := by ring
          _ = 2 * Real.goldenRatio + 1 := by rw [Real.goldenRatio_sq]; ring
      have hfib4 : (Nat.fib 4 : ℝ) = 3 := by norm_num
      rw [show 1 + 2 = 3 from rfl, show 3 + 1 = 4 from rfl, hcube, hfib4]
      linarith
    · have ih0 := ih j (by omega) (by omega)
      have ih1 := ih (j + 1) (by omega) (by omega)
      rw [show j + 2 + 1 = j + 3 by omega] at ih0
      rw [show j + 1 + 2 = j + 3 by omega, show j + 3 + 1 = j + 4 by omega] at ih1
      have hpow : Real.goldenRatio ^ (j + 4) =
          Real.goldenRatio ^ (j + 3) + Real.goldenRatio ^ (j + 2) := by
        calc Real.goldenRatio ^ (j + 4) = Real.goldenRatio ^ (j + 2) * Real.goldenRatio ^ 2 := by
              ring
          _ = Real.goldenRatio ^ (j + 2) * (Real.goldenRatio + 1) := by rw [Real.goldenRatio_sq]
          _ = Real.goldenRatio ^ (j + 3) + Real.goldenRatio ^ (j + 2) := by ring
      have hfib : (Nat.fib (j + 5) : ℝ) = (Nat.fib (j + 4) : ℝ) + (Nat.fib (j + 3) : ℝ) := by
        have hn : Nat.fib (j + 3 + 2) = Nat.fib (j + 3) + Nat.fib (j + 3 + 1) :=
          Nat.fib_add_two
        rw [show j + 3 + 2 = j + 5 by omega, show j + 3 + 1 = j + 4 by omega] at hn
        rw [hn, add_comm]
        push_cast
        rfl
      rw [show j + 1 + 1 + 2 = j + 4 by omega, show j + 4 + 1 = j + 5 by omega, hpow, hfib]
      linarith

private theorem goldenRatio_pow_mul_lt_three_mul_den {θ : ℝ} (hθ : Irrational θ) (n : ℕ) :
    (((θ.convergent n).den : ℝ) + ((θ.convergent (n + 1)).den : ℝ)) * Real.goldenRatio ^ n <
      3 * ((θ.convergent n).den : ℝ) * ((θ.convergent (n + 1)).den : ℝ) := by
  rcases n with _ | _ | m
  · have hq0 : ((θ.convergent 0).den : ℝ) = 1 := by simp [Real.convergent_zero]
    have hq1 : (1 : ℝ) ≤ ((θ.convergent 1).den : ℝ) := by exact_mod_cast (θ.convergent 1).pos
    rw [hq0, pow_zero]
    linarith
  · have hsqrt5 : √5 < 13 / 5 := by
      have hsq : (√5) ^ 2 < (13 / 5 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
        norm_num
      nlinarith [Real.sqrt_nonneg 5]
    have hphi : Real.goldenRatio < 9 / 5 := by rw [Real.goldenRatio]; linarith
    have hq1_pos : 1 ≤ (θ.convergent 1).den := (θ.convergent 1).pos
    have hq2_ge2 : 2 ≤ (θ.convergent 2).den :=
      (show 2 ≤ Nat.fib 3 by decide).trans (Real.fib_succ_le_den_convergent hθ 2)
    have hq2R : (2 : ℝ) ≤ ((θ.convergent 2).den : ℝ) := by exact_mod_cast hq2_ge2
    have hmono : ((θ.convergent 1).den : ℝ) ≤ ((θ.convergent 2).den : ℝ) :=
      Nat.cast_le.mpr (Real.monotone_den_convergent θ (Nat.le_succ 1))
    rw [pow_one]
    rcases eq_or_lt_of_le hq1_pos with hq1_eq | hq1_gt
    · have hq1R : ((θ.convergent 1).den : ℝ) = 1 := by exact_mod_cast hq1_eq.symm
      rw [hq1R]
      nlinarith
    · have hq1R : (2 : ℝ) ≤ ((θ.convergent 1).den : ℝ) :=
        by exact_mod_cast (show 2 ≤ (θ.convergent 1).den by omega)
      nlinarith
  · have h2lt := two_mul_goldenRatio_pow_lt_three_fib (m + 2) (by omega)
    have hfib_le : (Nat.fib (m + 3) : ℝ) ≤ ((θ.convergent (m + 2)).den : ℝ) :=
      Nat.cast_le.mpr (Real.fib_succ_le_den_convergent hθ (m + 2))
    have hmono : ((θ.convergent (m + 2)).den : ℝ) ≤ ((θ.convergent (m + 3)).den : ℝ) :=
      Nat.cast_le.mpr (Real.monotone_den_convergent θ (Nat.le_succ (m + 2)))
    have hq_pos : 0 < ((θ.convergent (m + 3)).den : ℝ) :=
      Nat.cast_pos.mpr (θ.convergent (m + 3)).pos
    have hlt_qn : 2 * Real.goldenRatio ^ (m + 2) < 3 * ((θ.convergent (m + 2)).den : ℝ) :=
      lt_of_lt_of_le h2lt (by linarith)
    have hphi_pos : 0 < Real.goldenRatio ^ (m + 2) := pow_pos Real.goldenRatio_pos _
    calc (((θ.convergent (m + 2)).den : ℝ) + ((θ.convergent (m + 3)).den : ℝ)) *
            Real.goldenRatio ^ (m + 2)
        ≤ (2 * ((θ.convergent (m + 3)).den : ℝ)) * Real.goldenRatio ^ (m + 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hphi_pos.le
      _ = (2 * Real.goldenRatio ^ (m + 2)) * ((θ.convergent (m + 3)).den : ℝ) := by ring
      _ < (3 * ((θ.convergent (m + 2)).den : ℝ)) * ((θ.convergent (m + 3)).den : ℝ) :=
          mul_lt_mul_of_pos_right hlt_qn hq_pos
      _ = 3 * ((θ.convergent (m + 2)).den : ℝ) * ((θ.convergent (m + 3)).den : ℝ) := by ring

/-- Identification of the norms and geometric means of successive hyperbolic minima of
$\Lambda_\theta$ ($\theta > 1$ irrational): for every $j \ge 2$, there exists a convergent index
$n \in \mathbb{N}$ such that $\|\mathbf{z}_j\| = \|\mathbf{v}_n\|$ and
$\Pi(\mathbf{z}_j) = \Pi(\mathbf{v}_n)$. -/
theorem exists_convergent_norm_geomMeanAbs_of_successive {θ : ℝ} (hθ : Irrational θ) (hθ1 : 1 < θ)
    {z : ℕ → Fin 2 → ℝ} (hz : IsSuccessiveHyperbolicMinimaSeq (thetaLattice θ) z)
    {j : ℕ} (hj : 2 ≤ j) :
    ∃ n : ℕ, ‖z j‖ = ‖convergentLatticeVec θ n‖ ∧
      geomMeanAbs (z j) = geomMeanAbs (convergentLatticeVec θ n) := by
  have h10_norm : ‖thetaLatticeVec θ 1 0‖ = θ := by
    rw [norm_fin_two, thetaLatticeVec_zero_apply, thetaLatticeVec_one_apply]
    simp only [Int.cast_one, mul_one, Int.cast_zero, sub_zero, mul_zero, add_zero,
      abs_of_pos (by linarith : 0 < θ), abs_one]
    exact max_eq_left hθ1.le
  have h01_norm : ‖thetaLatticeVec θ 0 1‖ = θ := by
    have hr := norm_rot90 (thetaLatticeVec θ 1 0)
    rwa [rot90_thetaLatticeVec, neg_zero, h10_norm] at hr
  have hθ_le_z1 : θ ≤ ‖z 1‖ := by
    have hrel1 : IsRelativeMinimum (thetaLattice θ) (z 1) :=
      ((hz.1 1 le_rfl).2).isRelativeMinimum_thetaLattice hθ
    have hk1 := (isRelativeMinimum_thetaLattice_iff hθ hθ1 (hz.1 1 le_rfl).1).mp hrel1
    rcases hk1 with h | h | h | h | ⟨n, h | h | h | h⟩
    · rw [h, h10_norm]
    · rw [h, norm_neg, h10_norm]
    · rw [h, h01_norm]
    · rw [h, norm_neg, h01_norm]
    · rw [h]; exact (theta_lt_norm_convergentLatticeVec hθ hθ1 n).le
    · rw [h, norm_neg]; exact (theta_lt_norm_convergentLatticeVec hθ hθ1 n).le
    · have hpk : thetaLatticeVec θ (θ.convergent n).num (-((θ.convergent n).den : ℤ)) =
          -rot90 (convergentLatticeVec θ n) := by
        rw [rot90_convergentLatticeVec_eq, neg_neg]
      rw [h, hpk, norm_neg, norm_rot90]
      exact (theta_lt_norm_convergentLatticeVec hθ hθ1 n).le
    · have hpk : -thetaLatticeVec θ (θ.convergent n).num (-((θ.convergent n).den : ℤ)) =
          rot90 (convergentLatticeVec θ n) := (rot90_convergentLatticeVec_eq θ n).symm
      rw [h, hpk, norm_rot90]
      exact (theta_lt_norm_convergentLatticeVec hθ hθ1 n).le
  have hzj_gt_θ : θ < ‖z j‖ :=
    lt_of_le_of_lt hθ_le_z1 (hz.strictMono_norm le_rfl (by omega : 1 < j))
  have hrel : IsRelativeMinimum (thetaLattice θ) (z j) :=
    ((hz.1 j (by omega)).2).isRelativeMinimum_thetaLattice hθ
  have hk_vert := (isRelativeMinimum_thetaLattice_iff hθ hθ1 (hz.1 j (by omega)).1).mp hrel
  rcases hk_vert with h | h | h | h | ⟨n, h | h | h | h⟩
  · exfalso; rw [h, h10_norm] at hzj_gt_θ; exact lt_irrefl _ hzj_gt_θ
  · exfalso; rw [h, norm_neg, h10_norm] at hzj_gt_θ; exact lt_irrefl _ hzj_gt_θ
  · exfalso; rw [h, h01_norm] at hzj_gt_θ; exact lt_irrefl _ hzj_gt_θ
  · exfalso; rw [h, norm_neg, h01_norm] at hzj_gt_θ; exact lt_irrefl _ hzj_gt_θ
  · exact ⟨n, by rw [h], by rw [h]⟩
  · exact ⟨n, by rw [h, norm_neg], by rw [h, geomMeanAbs_neg]⟩
  · have hpk : thetaLatticeVec θ (θ.convergent n).num (-((θ.convergent n).den : ℤ)) =
        -rot90 (convergentLatticeVec θ n) := by
      rw [rot90_convergentLatticeVec_eq, neg_neg]
    exact ⟨n, by rw [h, hpk, norm_neg, norm_rot90],
      by rw [h, hpk, geomMeanAbs_neg, geomMeanAbs_rot90]⟩
  · have hpk : -thetaLatticeVec θ (θ.convergent n).num (-((θ.convergent n).den : ℤ)) =
        rot90 (convergentLatticeVec θ n) := (rot90_convergentLatticeVec_eq θ n).symm
    exact ⟨n, by rw [h, hpk, norm_rot90], by rw [h, hpk, geomMeanAbs_rot90]⟩

/-- **Lemma 3** (`\label{l:the_next_hyperbolic_minimum_is_large}`,
`weak_exp_real_number.tex:L752-758`): for every
irrational $\theta > 1$, every sequence $(\mathbf{z}_k)_{k \ge 1}$ of successive hyperbolic minima
of $\Lambda_\theta$, and every $k \ge 2$,
$|\mathbf{z}_{k+1}| > \frac{4}{3} \varphi^{k-2} \Pi(\mathbf{z}_k)^{-2}$, where
$\varphi = \frac{1 + \sqrt{5}}{2}$. -/
theorem next_hyperbolic_minimum_gt {θ : ℝ} (hθ : Irrational θ) (hθ1 : 1 < θ)
    {z : ℕ → Fin 2 → ℝ} (hz : IsSuccessiveHyperbolicMinimaSeq (thetaLattice θ) z)
    (k : ℕ) (hk : 2 ≤ k) :
    (4 / 3 : ℝ) * Real.goldenRatio ^ (k - 2) * geomMeanAbs (z k) ^ (-2 : ℝ) < ‖z (k + 1)‖ := by
  classical
  have hex_m : ∀ m : ℕ, ∃ n : ℕ, ‖z (m + 2)‖ = ‖convergentLatticeVec θ n‖ ∧
      geomMeanAbs (z (m + 2)) = geomMeanAbs (convergentLatticeVec θ n) :=
    fun m ↦ exists_convergent_norm_geomMeanAbs_of_successive hθ hθ1 hz (by omega)
  let idx : ℕ → ℕ := fun m ↦ Classical.choose (hex_m m)
  have hidx_spec : ∀ m : ℕ, ‖z (m + 2)‖ = ‖convergentLatticeVec θ (idx m)‖ ∧
      geomMeanAbs (z (m + 2)) = geomMeanAbs (convergentLatticeVec θ (idx m)) :=
    fun m ↦ Classical.choose_spec (hex_m m)
  have hstrict_v := strictMono_norm_convergentLatticeVec hθ hθ1
  have hidx_strict : ∀ m : ℕ, idx m < idx (m + 1) := by
    intro m
    have hlt_z : ‖z (m + 2)‖ < ‖z (m + 3)‖ := hz.2.1 (m + 2) (by omega)
    rw [(hidx_spec m).1, show m + 3 = (m + 1) + 2 by omega, (hidx_spec (m + 1)).1] at hlt_z
    by_contra! hle_idx
    exact not_le_of_gt hlt_z (hstrict_v.monotone hle_idx)
  have hidx_ge : ∀ m : ℕ, m ≤ idx m := by
    intro m
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hlt := hidx_strict m
      omega
  let m : ℕ := k - 2
  have hm_eq : m + 2 = k := by omega
  have hm1_eq : (m + 1) + 2 = k + 1 := by omega
  let n : ℕ := idx m
  have hn_ge_m : m ≤ n := hidx_ge m
  have hn1_le : n + 1 ≤ idx (m + 1) := hidx_strict m
  have hnorm_zk1_gt : 2 * ((θ.convergent (n + 1)).den : ℝ) < ‖z (k + 1)‖ := by
    have hge_vn1 : ‖convergentLatticeVec θ (n + 1)‖ ≤ ‖z (k + 1)‖ := by
      rw [← hm1_eq, (hidx_spec (m + 1)).1]
      exact hstrict_v.monotone hn1_le
    have hpq := den_le_num_convergent_of_one_lt hθ hθ1 (n + 1)
    have hq_pos : (1 : ℝ) ≤ ((θ.convergent (n + 1)).den : ℝ) :=
      by exact_mod_cast (θ.convergent (n + 1)).pos
    have hp_ge_q : ((θ.convergent (n + 1)).den : ℝ) ≤ ((θ.convergent (n + 1)).num : ℝ) :=
      by exact_mod_cast hpq
    have hvn1_gt : 2 * ((θ.convergent (n + 1)).den : ℝ) < ‖convergentLatticeVec θ (n + 1)‖ := by
      rw [norm_convergentLatticeVec_eq hθ hθ1 (n + 1)]
      nlinarith
    exact lt_of_lt_of_le hvn1_gt hge_vn1
  have hpi_sq_gt :
      2 * ((θ.convergent n).den : ℝ) /
          (((θ.convergent n).den : ℝ) + ((θ.convergent (n + 1)).den : ℝ)) <
        geomMeanAbs (z k) ^ 2 := by
    rw [← hm_eq, (hidx_spec m).2, geomMeanAbs_sq_two, convergentLatticeVec_zero_apply,
      convergentLatticeVec_one_apply]
    have hpq := den_le_num_convergent_of_one_lt hθ hθ1 n
    have hqn_pos : (0 : ℝ) < ((θ.convergent n).den : ℝ) :=
      Nat.cast_pos.mpr (θ.convergent n).pos
    have hqn1_pos : (0 : ℝ) < ((θ.convergent (n + 1)).den : ℝ) :=
      Nat.cast_pos.mpr (θ.convergent (n + 1)).pos
    have hp_ge_q : ((θ.convergent n).den : ℝ) ≤ ((θ.convergent n).num : ℝ) :=
      by exact_mod_cast hpq
    have hv1_gt : 2 * ((θ.convergent n).den : ℝ) <
        ((θ.convergent n).den : ℝ) + ((θ.convergent n).num : ℝ) * θ := by nlinarith
    have herr_gt := Real.one_div_lt_abs_sub_convergent hθ n
    have herr_mul :
        1 / (((θ.convergent n).den : ℝ) + ((θ.convergent (n + 1)).den : ℝ)) <
          |((θ.convergent n).den : ℝ) * θ - ((θ.convergent n).num : ℝ)| := by
      have hmul := mul_lt_mul_of_pos_left herr_gt hqn_pos
      have hlhs : ((θ.convergent n).den : ℝ) *
          (1 / (((θ.convergent n).den : ℝ) *
            (((θ.convergent n).den : ℝ) + ((θ.convergent (n + 1)).den : ℝ)))) =
          1 / (((θ.convergent n).den : ℝ) + ((θ.convergent (n + 1)).den : ℝ)) := by
        field_simp [hqn_pos.ne']
      have hrhs : ((θ.convergent n).den : ℝ) * |θ - (θ.convergent n : ℝ)| =
          |((θ.convergent n).den : ℝ) * θ - ((θ.convergent n).num : ℝ)| := by
        calc ((θ.convergent n).den : ℝ) * |θ - (θ.convergent n : ℝ)|
            = |((θ.convergent n).den : ℝ)| * |θ - (θ.convergent n : ℝ)| := by
              rw [abs_of_pos hqn_pos]
          _ = |((θ.convergent n).den : ℝ) * (θ - (θ.convergent n : ℝ))| := (abs_mul _ _).symm
          _ = |((θ.convergent n).den : ℝ) * θ - ((θ.convergent n).num : ℝ)| := by
              rw [Rat.cast_def, mul_sub, mul_div_cancel₀ _ hqn_pos.ne']
      rwa [hlhs, hrhs] at hmul
    rw [show idx m = n from rfl,
      abs_of_pos (by linarith : 0 < ((θ.convergent n).den : ℝ) + ((θ.convergent n).num : ℝ) * θ)]
    calc 2 * ((θ.convergent n).den : ℝ) /
            (((θ.convergent n).den : ℝ) + ((θ.convergent (n + 1)).den : ℝ))
        = (1 / (((θ.convergent n).den : ℝ) + ((θ.convergent (n + 1)).den : ℝ))) *
            (2 * ((θ.convergent n).den : ℝ)) := by ring
      _ < |((θ.convergent n).den : ℝ) * θ - ((θ.convergent n).num : ℝ)| *
            (((θ.convergent n).den : ℝ) + ((θ.convergent n).num : ℝ) * θ) :=
          mul_lt_mul'' herr_mul hv1_gt (by positivity) (by positivity)
  have hqn_pos : (0 : ℝ) < ((θ.convergent n).den : ℝ) := Nat.cast_pos.mpr (θ.convergent n).pos
  have hqn1_pos : (0 : ℝ) < ((θ.convergent (n + 1)).den : ℝ) :=
    Nat.cast_pos.mpr (θ.convergent (n + 1)).pos
  have hpi_pos : 0 < geomMeanAbs (z k) :=
    geomMeanAbs_pos_of_mem_thetaLattice hθ (hz.1 k (by omega)).2.1 (hz.1 k (by omega)).1
  have hprod_gt :
      (4 / 3 : ℝ) * Real.goldenRatio ^ (k - 2) < ‖z (k + 1)‖ * geomMeanAbs (z k) ^ 2 := by
    have hfib_ineq := goldenRatio_pow_mul_lt_three_mul_den hθ n
    have hphi_mono : Real.goldenRatio ^ (k - 2) ≤ Real.goldenRatio ^ n :=
      pow_le_pow_right₀ Real.one_lt_goldenRatio.le hn_ge_m
    have hdiv_gt :
        (4 / 3 : ℝ) * Real.goldenRatio ^ n <
          (2 * ((θ.convergent (n + 1)).den : ℝ)) *
            (2 * ((θ.convergent n).den : ℝ) /
              (((θ.convergent n).den : ℝ) + ((θ.convergent (n + 1)).den : ℝ))) := by
      rw [mul_div_assoc', lt_div_iff₀ (by positivity)]
      linarith
    have hmul_gt :
        (2 * ((θ.convergent (n + 1)).den : ℝ)) *
            (2 * ((θ.convergent n).den : ℝ) /
              (((θ.convergent n).den : ℝ) + ((θ.convergent (n + 1)).den : ℝ))) <
          ‖z (k + 1)‖ * geomMeanAbs (z k) ^ 2 :=
      mul_lt_mul'' hnorm_zk1_gt hpi_sq_gt (by positivity) (by positivity)
    calc (4 / 3 : ℝ) * Real.goldenRatio ^ (k - 2)
        ≤ (4 / 3 : ℝ) * Real.goldenRatio ^ n := by linarith
      _ < ‖z (k + 1)‖ * geomMeanAbs (z k) ^ 2 := lt_trans hdiv_gt hmul_gt
  have hrpow_inv : geomMeanAbs (z k) ^ (-2 : ℝ) = (geomMeanAbs (z k) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hpi_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hrpow_inv, ← div_eq_mul_inv, div_lt_iff₀ (pow_pos hpi_pos 2)]
  exact hprod_gt

/-- **Unnumbered Corollary** (`\label{eq:upper_bound_for_hat_hat_omega}`,
`weak_exp_real_number.tex:L810-817`): for every irrational $\theta > 1$,
$\hat{\hat\omega}(\Lambda_\theta) \le \frac{1}{2}$ and $\hat{\hat\omega}(\theta) \le 2$. -/
theorem weakUniform_upper_bounds_of_one_lt {θ : ℝ} (hθ : Irrational θ) (hθ1 : 1 < θ) :
    weakUniformLatticeExponent (thetaLattice θ) ≤ ((1 / 2 : ℝ) : EReal) ∧
      weakUniformDiophantineExponent θ ≤ 2 := by
  let _ : DiscreteTopology (thetaLattice θ) := discreteTopology_thetaLattice θ
  let _ : IsZLattice ℝ (thetaLattice θ) := isZLattice_thetaLattice θ
  have hlat_le : weakUniformLatticeExponent (thetaLattice θ) ≤ ((1 / 2 : ℝ) : EReal) := by
    by_cases hsmall : ∀ ε > (0 : ℝ), ∃ w ∈ thetaLattice θ, w ≠ 0 ∧ geomMeanAbs w < ε
    · have hne : ∃ w ∈ thetaLattice θ, w ≠ 0 :=
        ⟨thetaLatticeVec θ 1 0, thetaLatticeVec_mem θ 1 0,
          by rw [ne_eq, thetaLatticeVec_eq_zero_iff]; omega⟩
      obtain ⟨z, hz⟩ := exists_isSuccessiveHyperbolicMinimaSeq (thetaLattice θ) hne
        (fun w hw hw0 ↦ geomMeanAbs_pos_of_mem_thetaLattice hθ hw hw0) hsmall
      rw [weakUniformLatticeExponent_eq_sSup_successiveHyperbolicMinima (thetaLattice θ) hz hsmall]
      refine erealSup_le fun γ ⟨K, _, hK⟩ ↦ EReal.coe_le_coe_iff.mpr ?_
      by_contra! hγ_gt
      let k : ℕ := max K 2
      have hk_K : K ≤ k := le_max_left K 2
      have hk2 : 2 ≤ k := le_max_right K 2
      have hlemma3 := next_hyperbolic_minimum_gt hθ hθ1 hz k hk2
      have hpi_le := hK k hk_K
      have hzk1_gt1 : 1 < ‖z (k + 1)‖ := by
        obtain ⟨n, hn_eq, -⟩ :=
          exists_convergent_norm_geomMeanAbs_of_successive hθ hθ1 hz (by omega : 2 ≤ k + 1)
        rw [hn_eq]
        exact lt_trans hθ1 (theta_lt_norm_convergentLatticeVec hθ hθ1 n)
      have hzk1_pos : 0 < ‖z (k + 1)‖ := lt_trans zero_lt_one hzk1_gt1
      have hpi_pos : 0 < geomMeanAbs (z k) :=
        geomMeanAbs_pos_of_mem_thetaLattice hθ (hz.1 k (by omega)).2.1 (hz.1 k (by omega)).1
      have hpi_lt_half : geomMeanAbs (z k) < ‖z (k + 1)‖ ^ (-(1 / 2 : ℝ)) :=
        lt_of_le_of_lt hpi_le (Real.rpow_lt_rpow_of_exponent_lt hzk1_gt1 (by linarith))
      have hsq_lt : geomMeanAbs (z k) ^ 2 < ‖z (k + 1)‖⁻¹ := by
        have h1 : geomMeanAbs (z k) ^ 2 < (‖z (k + 1)‖ ^ (-(1 / 2 : ℝ))) ^ 2 :=
          pow_lt_pow_left₀ hpi_lt_half hpi_pos.le (by omega)
        have h2 : (‖z (k + 1)‖ ^ (-(1 / 2 : ℝ))) ^ 2 = ‖z (k + 1)‖⁻¹ := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hzk1_pos.le]
          rw [show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by push_cast; ring, Real.rpow_neg_one]
        rwa [h2] at h1
      have hnorm_lt : ‖z (k + 1)‖ < geomMeanAbs (z k) ^ (-2 : ℝ) := by
        have hrpow_inv : geomMeanAbs (z k) ^ (-2 : ℝ) = (geomMeanAbs (z k) ^ 2)⁻¹ := by
          rw [Real.rpow_neg hpi_pos.le,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [hrpow_inv]
        exact (lt_inv_comm₀ hzk1_pos (pow_pos hpi_pos 2)).mpr hsq_lt
      have hphi_ge1 : 1 ≤ Real.goldenRatio ^ (k - 2) :=
        one_le_pow₀ Real.one_lt_goldenRatio.le
      have hgt1 : geomMeanAbs (z k) ^ (-2 : ℝ) <
          (4 / 3 : ℝ) * Real.goldenRatio ^ (k - 2) * geomMeanAbs (z k) ^ (-2 : ℝ) := by
        have h43 : 1 < (4 / 3 : ℝ) * Real.goldenRatio ^ (k - 2) := by linarith
        exact lt_mul_of_one_lt_left (Real.rpow_pos_of_pos hpi_pos _) h43
      linarith
    · have hex_eps : ∃ ε > (0 : ℝ), ∀ w ∈ thetaLattice θ, w ≠ 0 → ε ≤ geomMeanAbs w := by
        by_contra hno
        apply hsmall
        intro ε hε
        by_contra hnw
        exact hno ⟨ε, hε, fun w hw hw0 ↦ not_lt.mp fun hlt ↦ hnw ⟨w, hw, hw0, hlt⟩⟩
      obtain ⟨ε, hε_pos, hε⟩ := hex_eps
      have hzero := (regularLatticeExponent_eq_zero_of_geomMeanAbs_bddBelow_pos
        (thetaLattice θ) hε_pos hε).2
      rw [hzero]
      exact EReal.coe_le_coe_iff.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine ⟨hlat_le, ?_⟩
  rw [(weakUniformLatticeExponent_thetaLattice_eq hθ1).2]
  induction hw : weakUniformLatticeExponent (thetaLattice θ) using EReal.rec with
  | bot =>
    have h0 := zero_le_weakUniformLatticeExponent (thetaLattice θ)
    rw [hw] at h0
    exact absurd h0 (not_le_of_gt (EReal.bot_lt_coe 0))
  | top =>
    rw [hw] at hlat_le
    exact absurd (top_le_iff.mp hlat_le) (EReal.coe_ne_top _)
  | coe b =>
    rw [hw] at hlat_le
    have hb_le : b ≤ 1 / 2 := EReal.coe_le_coe_iff.mp hlat_le
    change ((2 : ℝ) : EReal) * (b : EReal) + ((1 : ℝ) : EReal) ≤ ((2 : ℝ) : EReal)
    rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

/-- Global extension of `weakUniform_upper_bounds_of_one_lt` to **all** irrational
$\theta \in \mathbb{R}$ via negation, inversion, and integer-shift symmetries:
$\hat{\hat\omega}(\Lambda_\theta) \le \frac{1}{2}$ and $\hat{\hat\omega}(\theta) \le 2$. -/
theorem weakUniform_upper_bounds_of_irrational {θ : ℝ} (hθ : Irrational θ) :
    weakUniformLatticeExponent (thetaLattice θ) ≤ ((1 / 2 : ℝ) : EReal) ∧
      weakUniformDiophantineExponent θ ≤ 2 := by
  have hlat_pos : ∀ {α : ℝ}, Irrational α → 0 < α →
      weakUniformLatticeExponent (thetaLattice α) ≤ ((1 / 2 : ℝ) : EReal) := by
    intro α hα hα_pos
    rcases lt_trichotomy 1 α with hgt1 | rfl | hlt1
    · exact (weakUniform_upper_bounds_of_one_lt hα hgt1).1
    · exact absurd ⟨1, by norm_num⟩ hα
    · have hinv_gt1 : 1 < α⁻¹ := (one_lt_inv₀ hα_pos).mpr hlt1
      rw [← weakUniformLatticeExponent_thetaLattice_inv hα_pos.ne']
      exact (weakUniform_upper_bounds_of_one_lt hα.inv hinv_gt1).1
  refine ⟨?_, ?_⟩
  · rcases lt_trichotomy 0 θ with hpos | rfl | hneg
    · exact hlat_pos hθ hpos
    · exact absurd ⟨0, by norm_num⟩ hθ
    · rw [← weakUniformLatticeExponent_thetaLattice_neg]
      exact hlat_pos hθ.neg (neg_pos.mpr hneg)
  · let m : ℤ := 2 - ⌊θ⌋
    have hshift_gt1 : 1 < θ + (m : ℝ) := by
      have hfl : (⌊θ⌋ : ℝ) ≤ θ := Int.floor_le θ
      dsimp [m]
      push_cast
      linarith
    have hshift_irr : Irrational (θ + (m : ℝ)) := by
      simpa using hθ.add_intCast m
    rw [← weakUniformDiophantineExponent_add_intCast θ m]
    exact (weakUniform_upper_bounds_of_one_lt hshift_irr hshift_gt1).2

end Papers.arxiv_2507_03554
