module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Greenfeld, Terence Tao, "Some
   variants of the periodic tiling conjecture", arXiv:2505.06757,
   https://arxiv.org/abs/2505.06757. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06757.NormalizedIrrationality
public import PaperLib.Combinatorics.IntegerTiling.Decidability
public import PaperLib.Dynamics.Torus.KroneckerClosure

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Periodicity and Decidability of Planar Multi-Tilings (`arXiv:2505.06757v1`)

This module formalizes Section 9.4 ("Reducing to a finite number of constraints") and the main
planar multi-tiling results of Rachel Greenfeld and Terence Tao, *Some variants of the periodic
tiling conjecture* (`arXiv:2505.06757v1`): Theorem 1.9, its specialization to
level-$k$ multi-tilings (`ptc_variants.tex:301`), Corollary 1.10,
and the connection to Questions 1.11–1.12 (`ptc_variants.tex:311-319`). All declarations in this
module hold under standard Lean axioms.

## Source correspondence

* `ptc_variants.tex:1193-1233`:
  `equidArg`, `F_equid`, `Lambda_equid`, `Phi_mem_Lambda_equid`,
  `equidIndicatorCond_of_mem_Lambda_equid`, `isLocallyDefinableLinIneq_Lambda_equid`.
* `ptc_variants.tex:1235-1269`:
  `sliceArg`, `S'_wbax`, `Lambda'_wb`, `Phi_mem_Lambda'_wb`,
  `slicedMemOmega_of_mem_Lambda'_wb`, `isLocallyDefinableLinIneq_Lambda'_wb`.
* `ptc_variants.tex:298-307, 1270`:
  `planar_indicator_periodic_tiling`, `planar_level_k_periodic_tiling`,
  `planar_indicator_tiling_decidable`.

## Formalization notes

* `ptc_variants.tex:1204, 1208`: the paper writes $\tilde{\Phi}(\overline{\alpha}_{w,x_0,i})$
  instead of the integer coefficient $\overline{\alpha}_{w,x_0,i}$ (as correctly written at
  `ptc_variants.tex:1247`).
* `ptc_variants.tex:1213-1215, 1256-1260`: because $\Phi(e_0) = 1$, the $i = 0$ coordinate
  $y \Phi(e_0) \bmod 1$ is identically $0$ for all $y \in \mathbb{Z}$, so the orbit is dense in
  $(\mathbb{R}/\mathbb{Z})^d$ ($i = 1, \dots, d$) rather than $(\mathbb{R}/\mathbb{Z})^{d+1}$
  (`sec9_4_torus_zero_coord_counterexample`). Since $\overline{\alpha}_{w,x_0,0} \in \mathbb{Z}$,
  the $i = 0$ term vanishes modulo $1$ and defining `F_equid` and `S'_wbax` on
  $(\mathbb{R}/\mathbb{Z})^d$ repairs the proof cleanly.
* `ptc_variants.tex:1167`: `sec9_3_stray_sub_x_counterexample` witnesses that subtracting $x$ in the
  coset membership condition `(a - h) w + b w^* - x \in x_0 + q\mathbb{Z}^2` is false in general.
-/

public section

namespace Papers.arxiv_2505_06757

open AddCommGroup (IsLatticePeriodicFun IsLatticePeriodicSet isLatticePeriodicFun_iff
  isLatticePeriodicSet_iff)

/-! ### 1. Kronecker Approximation and Fractional-Part Continuity Helpers -/

private lemma hom1_eval_coord {d : ℕ} (Φ' : Hom1 d ℝ) (v : Fin (d + 1) → ℚ) :
    Φ'.1 v = (v 0 : ℝ) + ∑ i : Fin d, (v i.succ : ℝ) * Φ'.1 (Pi.single i.succ 1) := by
  have h := congrArg (fun Ψ : Hom1 d ℝ ↦ Ψ.1 v) ((hom1Equiv d ℝ).left_inv Φ')
  change ((hom1Equiv d ℝ).symm (hom1Equiv d ℝ Φ')).1 v = Φ'.1 v at h
  rw [hom1Equiv_symm_apply] at h
  simp only [hom1Equiv_apply] at h
  exact h.symm

private lemma isNonResonantModZ_Phi
    {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} (D : IrrationalityData S' q) :
    UnitAddTorus.IsNonResonantModZ (fun i : Fin D.d ↦ D.Φ.1 (Pi.single i.succ 1)) := by
  rw [UnitAddTorus.isNonResonantModZ_iff]
  intro c hc m hsum
  let v : Fin (D.d + 1) → ℚ := Fin.cons (-m : ℚ) (fun i ↦ (c i : ℚ))
  have hΦv : D.Φ.1 v = 0 := by
    rw [hom1_eval_coord]
    simp only [v, Fin.cons_zero, Fin.cons_succ, Rat.cast_neg, Rat.cast_intCast]
    linarith
  have hv0 : v = 0 := D.Φ_injective (hΦv.trans (map_zero D.Φ.1).symm)
  apply hc; ext i
  have hi : v i.succ = 0 := congrFun hv0 i.succ
  simp only [v, Fin.cons_succ, Int.cast_eq_zero] at hi
  exact hi

private lemma exists_nat_approx_modZ {d : ℕ} {γ : Fin d → ℝ}
    (hγ : UnitAddTorus.IsNonResonantModZ γ) (p : Fin d → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (z : Fin d → ℤ), ∀ i : Fin d, |((m : ℝ) * γ i + (z i : ℝ)) - p i| < δ := by
  let U : Set (Fin d → ℝ) := Metric.ball p δ
  have hV_open : IsOpen (UnitAddTorus.torusMk '' U) :=
    UnitAddTorus.isOpenQuotientMap_torusMk.isOpenMap U Metric.isOpen_ball
  have hV_nonempty : (UnitAddTorus.torusMk '' U).Nonempty :=
    ⟨UnitAddTorus.torusMk p, p, Metric.mem_ball_self hδ, rfl⟩
  have hdense := UnitAddTorus.denseRange_nsmul_torusMk_of_isNonResonantModZ hγ
  obtain ⟨m, u, hu, hm⟩ := hdense.exists_mem_open hV_open hV_nonempty
  have hmul : m • UnitAddTorus.torusMk γ = UnitAddTorus.torusMk (fun i ↦ (m : ℝ) * γ i) := by
    rw [← UnitAddTorus.torusMkAddMonoidHom_apply, ← map_nsmul,
      UnitAddTorus.torusMkAddMonoidHom_apply]
    congr 1; ext i; simp [nsmul_eq_mul]
  rw [hmul] at hm
  obtain ⟨z, hz⟩ := UnitAddTorus.torusMk_eq_iff.mp hm.symm
  refine ⟨m, z, fun i ↦ ?_⟩
  have hdist : dist u p < δ := Metric.mem_ball.mp hu
  have hi : dist (u i) (p i) < δ := lt_of_le_of_lt (dist_le_pi_dist u p i) hdist
  simpa [hz, Real.dist_eq] using hi

private lemma fract_eq_sub_floor_of_abs_lt {t₀ t : ℝ} (h0 : Int.fract t₀ ≠ 0)
    (ht : |t - t₀| < min (t₀ - (⌊t₀⌋ : ℝ)) ((⌊t₀⌋ : ℝ) + 1 - t₀)) :
    Int.fract t = t - (⌊t₀⌋ : ℝ) := by
  have hle : (⌊t₀⌋ : ℝ) ≤ t₀ := Int.floor_le t₀
  have hlt1 : t₀ < (⌊t₀⌋ : ℝ) + 1 := Int.lt_floor_add_one t₀
  have hpos : (⌊t₀⌋ : ℝ) < t₀ :=
    lt_of_le_of_ne hle fun h ↦ h0 (by simp [Int.fract, h])
  have habs := abs_lt.mp ht
  have hfl : ⌊t⌋ = ⌊t₀⌋ := Int.floor_eq_iff.mpr
    ⟨by linarith [min_le_left (t₀ - (⌊t₀⌋ : ℝ)) ((⌊t₀⌋ : ℝ) + 1 - t₀)],
     by linarith [min_le_right (t₀ - (⌊t₀⌋ : ℝ)) ((⌊t₀⌋ : ℝ) + 1 - t₀)]⟩
  rw [Int.fract, hfl]

private lemma exists_pos_forall_ball_fract_near {t₀ ε : ℝ} (h0 : Int.fract t₀ ≠ 0) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, |t - t₀| < η → |Int.fract t - Int.fract t₀| < ε := by
  have hle : (⌊t₀⌋ : ℝ) ≤ t₀ := Int.floor_le t₀
  have hlt1 : t₀ < (⌊t₀⌋ : ℝ) + 1 := Int.lt_floor_add_one t₀
  have hpos : (⌊t₀⌋ : ℝ) < t₀ :=
    lt_of_le_of_ne hle fun h ↦ h0 (by simp [Int.fract, h])
  let η₁ : ℝ := min (t₀ - (⌊t₀⌋ : ℝ)) ((⌊t₀⌋ : ℝ) + 1 - t₀)
  have hη₁ : 0 < η₁ := lt_min (by linarith) (by linarith)
  refine ⟨min η₁ ε, lt_min hη₁ hε, fun t ht ↦ ?_⟩
  rw [fract_eq_sub_floor_of_abs_lt h0 (lt_of_lt_of_le ht (min_le_left _ _)),
    show Int.fract t₀ = t₀ - (⌊t₀⌋ : ℝ) from rfl,
    show t - (⌊t₀⌋ : ℝ) - (t₀ - (⌊t₀⌋ : ℝ)) = t - t₀ by ring]
  exact lt_of_lt_of_le ht (min_le_right _ _)

/-! ### 2. Section 9.4: Torus Functions $F_{x_0}$, $S'_{w,b}$ and Sets $\Lambda_{x_0}$ -/

/-- Argument inside the fractional part of $F_{x_0}$ (`ptc_variants.tex:1203-1204`, with the $i=0$
integer term omitted since it vanishes modulo $1$). -/
noncomputable def equidArg
    {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} (D : IrrationalityData S' q)
    (x₀ w : ℤ × ℤ) (r s : Fin D.d → ℝ) (Φ' : Hom1 D.d ℝ) : ℝ :=
  (∑ i : Fin D.d, (D.αBar w x₀ i.succ : ℝ) * ((w.1 : ℝ) * s i - (w.2 : ℝ) * r i)) +
    Φ'.1 (D.βBar w x₀)

/-- Piecewise continuous function $F_{x_0}$ on $(\mathbb{R}/\mathbb{Z})^d \times
(\mathbb{R}/\mathbb{Z})^d \times \mathrm{Hom}_1(\mathbb{Q}^{d+1}, \mathbb{R})$
(`ptc_variants.tex:1202-1204`). -/
noncomputable def F_equid
    {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} (D : IrrationalityData S' q)
    (x₀ : ℤ × ℤ) (r s : Fin D.d → ℝ) (Φ' : Hom1 D.d ℝ) : ℝ :=
  ∑ w ∈ D.equidDirs x₀, Int.fract (equidArg D x₀ w r s Φ')

/-- Set $\Lambda_{x_0} \subset \mathrm{Hom}_1(\mathbb{Q}^{d+1}, \mathbb{R})$ of maps obeying
$F_{x_0}(r, s, \tilde{\Phi}) \in \{1, 2\}$ off the jump locus (`ptc_variants.tex:1218-1223`). -/
def Lambda_equid
    {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} (D : IrrationalityData S' q)
    (x₀ : ℤ × ℤ) : Set (Hom1 D.d ℝ) :=
  {Φ' | ∀ r ∈ Set.pi Set.univ (fun _ : Fin D.d ↦ Set.Ico (0 : ℝ) 1),
    ∀ s ∈ Set.pi Set.univ (fun _ : Fin D.d ↦ Set.Ico (0 : ℝ) 1),
    (∀ w ∈ D.equidDirs x₀, Int.fract (equidArg D x₀ w r s Φ') ≠ 0) →
    F_equid D x₀ r s Φ' = 1 ∨ F_equid D x₀ r s Φ' = 2}

/-- Argument inside the fractional part of $S'_{w,b,a,x}$ (`ptc_variants.tex:1247`, with the $i=0$
integer term omitted since it vanishes modulo $1$). -/
noncomputable def sliceArg
    {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} (D : IrrationalityData S' q)
    (w : ℤ × ℤ) (b : ℤ) (x₀ : ℤ × ℤ) (Φ' : Hom1 D.d ℝ) (p : Fin D.d → ℝ) : ℝ :=
  (∑ i : Fin D.d, (D.αBar w x₀ i.succ : ℝ) * p i) +
    Φ'.1 (fun i ↦ (D.αBar w x₀ i : ℚ)) * (kShift D w b x₀ : ℝ) + Φ'.1 (D.βBar w x₀)

/-- Compactified slice entry $S'_{w,b,a,x}(\tilde{\Phi}, p)$ (`ptc_variants.tex:1244-1248`). -/
noncomputable def S'_wbax
    {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} (D : IrrationalityData S' q)
    (w : ℤ × ℤ) (b a : ℤ) (x : ℤ × ℤ) (Φ' : Hom1 D.d ℝ) (p : Fin D.d → ℝ) : ℝ := by
  classical
  exact Φ'.1 (D.gBar w x (a • w + b • dualVec w + x)) -
    ∑ x₀ ∈ D.nf.equidCosets.filter (fun x₀ ↦ w ∈ D.equidDirs x₀),
      ∑ h ∈ (hSupport f w x).filter (fun h ↦ (a - h) • w + b • dualVec w ∈ planarCoset q x₀),
        (f (x + h • w) : ℝ) * Int.fract (sliceArg D w b x₀ Φ' p)

/-- Set $\Lambda'_{w,b} \subset \mathrm{Hom}_1(\mathbb{Q}^{d+1}, \mathbb{R})$ of maps obeying
$S'_{w,b}(\tilde{\Phi}, p) \in \Omega_{w,b}$ off the jump locus (`ptc_variants.tex:1258-1261`). -/
def Lambda'_wb
    {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} (D : IrrationalityData S' q)
    (w : ℤ × ℤ) (b : ℤ) : Set (Hom1 D.d ℝ) :=
  {Φ' | ∀ p ∈ Set.pi Set.univ (fun _ : Fin D.d ↦ Set.Ico (0 : ℝ) 1),
    (∀ x₀ ∈ D.nf.equidCosets.filter (fun x₀ ↦ w ∈ D.equidDirs x₀),
      Int.fract (sliceArg D w b x₀ Φ' p) ≠ 0) →
    ∃ t ∈ Ω_wb D w b, ∀ idx : stdBox q ×ˢ f.support,
      S'_wbax D w b idx.1.1 idx.1.2 Φ' p = (t idx : ℝ)}

private lemma equidArg_add_int
    {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} (D : IrrationalityData S' q)
    (x₀ w : ℤ × ℤ) (r s : Fin D.d → ℝ) (zr zs : Fin D.d → ℤ) (Φ' : Hom1 D.d ℝ) :
    ∃ z : ℤ, equidArg D x₀ w (fun i ↦ r i + (zr i : ℝ)) (fun i ↦ s i + (zs i : ℝ)) Φ' =
      equidArg D x₀ w r s Φ' + (z : ℝ) := by
  refine ⟨∑ i : Fin D.d, D.αBar w x₀ i.succ * (w.1 * zs i - w.2 * zr i), ?_⟩
  simp only [equidArg, Int.cast_sum, Int.cast_mul, Int.cast_sub]
  have hsum : (∑ i : Fin D.d, (D.αBar w x₀ i.succ : ℝ) *
        ((w.1 : ℝ) * (s i + (zs i : ℝ)) - (w.2 : ℝ) * (r i + (zr i : ℝ)))) =
      (∑ i : Fin D.d, (D.αBar w x₀ i.succ : ℝ) * ((w.1 : ℝ) * s i - (w.2 : ℝ) * r i)) +
      (∑ i : Fin D.d, (D.αBar w x₀ i.succ : ℝ) *
        ((w.1 : ℝ) * (zs i : ℝ) - (w.2 : ℝ) * (zr i : ℝ))) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

private lemma equidArg_orbit_eq_add_int
    {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} (D : IrrationalityData S' q)
    (x₀ w y : ℤ × ℤ) (Φ' : Hom1 D.d ℝ) :
    ∃ z : ℤ,
      Φ'.1 (fun i ↦ (D.αBar w x₀ i : ℚ)) * (wedge w y : ℝ) + Φ'.1 (D.βBar w x₀) =
        equidArg D x₀ w (fun i ↦ (y.1 : ℝ) * Φ'.1 (Pi.single i.succ 1))
          (fun i ↦ (y.2 : ℝ) * Φ'.1 (Pi.single i.succ 1)) Φ' + (z : ℝ) := by
  refine ⟨D.αBar w x₀ 0 * wedge w y, ?_⟩
  rw [hom1_eval_coord Φ' (fun i ↦ (D.αBar w x₀ i : ℚ)), equidArg, wedge_apply]
  simp only [Rat.cast_intCast, Int.cast_mul, Int.cast_sub, add_mul, Finset.sum_mul]
  rw [show (∑ i : Fin D.d, (D.αBar w x₀ i.succ : ℝ) * Φ'.1 (Pi.single i.succ 1) *
      ((w.1 : ℝ) * (y.2 : ℝ) - (w.2 : ℝ) * (y.1 : ℝ))) =
      ∑ i : Fin D.d, (D.αBar w x₀ i.succ : ℝ) *
        ((w.1 : ℝ) * ((y.2 : ℝ) * Φ'.1 (Pi.single i.succ 1)) -
         (w.2 : ℝ) * ((y.1 : ℝ) * Φ'.1 (Pi.single i.succ 1))) from
    Finset.sum_congr rfl fun i _ ↦ by ring]
  ring

private lemma sliceArg_add_int
    {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} (D : IrrationalityData S' q)
    (w : ℤ × ℤ) (b : ℤ) (x₀ : ℤ × ℤ) (Φ' : Hom1 D.d ℝ) (p : Fin D.d → ℝ) (zp : Fin D.d → ℤ) :
    ∃ z : ℤ, sliceArg D w b x₀ Φ' (fun i ↦ p i + (zp i : ℝ)) =
      sliceArg D w b x₀ Φ' p + (z : ℝ) := by
  refine ⟨∑ i : Fin D.d, D.αBar w x₀ i.succ * zp i, ?_⟩
  simp only [sliceArg, Int.cast_sum, Int.cast_mul]
  have hsum : (∑ i : Fin D.d, (D.αBar w x₀ i.succ : ℝ) * (p i + (zp i : ℝ))) =
      (∑ i : Fin D.d, (D.αBar w x₀ i.succ : ℝ) * p i) +
      (∑ i : Fin D.d, (D.αBar w x₀ i.succ : ℝ) * (zp i : ℝ)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

private lemma sliceArg_orbit_eq_add_int
    {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} (D : IrrationalityData S' q)
    (w : ℤ × ℤ) (b : ℤ) (x₀ : ℤ × ℤ) (Φ' : Hom1 D.d ℝ) (m : ℤ) :
    ∃ z : ℤ,
      Φ'.1 (fun i ↦ (D.αBar w x₀ i : ℚ)) * ((m + kShift D w b x₀ : ℤ) : ℝ) + Φ'.1 (D.βBar w x₀) =
        sliceArg D w b x₀ Φ' (fun i ↦ (m : ℝ) * Φ'.1 (Pi.single i.succ 1)) + (z : ℝ) := by
  refine ⟨D.αBar w x₀ 0 * m, ?_⟩
  have hα := hom1_eval_coord Φ' (fun i ↦ (D.αBar w x₀ i : ℚ))
  simp only [Rat.cast_intCast] at hα
  rw [sliceArg]; push_cast
  have hmul : Φ'.1 (fun i ↦ (D.αBar w x₀ i : ℚ)) * (m : ℝ) =
      (D.αBar w x₀ 0 : ℝ) * (m : ℝ) +
        ∑ i : Fin D.d, (D.αBar w x₀ i.succ : ℝ) * ((m : ℝ) * Φ'.1 (Pi.single i.succ 1)) := by
    rw [hα, add_mul, Finset.sum_mul]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-! ### 3. Density Membership of $\Phi$ and Reverse Reduction for $\Phi^{\mathbb{Q}}$ -/

/-- $\Phi \in \Lambda_{x_0}$ for every equidistributed coset $x_0 \in \Sigma_{\mathrm{e}}$
(`ptc_variants.tex:1213-1223`). -/
theorem Phi_mem_Lambda_equid
    {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} (D : IrrationalityData S' q)
    {x₀ : ℤ × ℤ} (hx₀ : x₀ ∈ D.nf.equidCosets) :
    D.Φ ∈ Lambda_equid D x₀ := by
  intro r _ s _ hnojump
  by_contra hnot
  push Not at hnot
  let ε : ℝ := min |F_equid D x₀ r s D.Φ - 1| |F_equid D x₀ r s D.Φ - 2|
  have hε : 0 < ε := lt_min (abs_pos.mpr (sub_ne_zero.mpr hnot.1))
    (abs_pos.mpr (sub_ne_zero.mpr hnot.2))
  let N : ℝ := ((D.equidDirs x₀).card : ℝ) + 1
  have hN : 0 < N := by positivity
  have hδ_ex : ∀ w ∈ D.equidDirs x₀, ∃ δ : ℝ, 0 < δ ∧
      ∀ r' s' : Fin D.d → ℝ, (∀ i, |r' i - r i| < δ) → (∀ i, |s' i - s i| < δ) →
        |Int.fract (equidArg D x₀ w r' s' D.Φ) - Int.fract (equidArg D x₀ w r s D.Φ)| < ε / N := by
    intro w hw
    obtain ⟨η, hη, hfr⟩ := exists_pos_forall_ball_fract_near (hnojump w hw) (div_pos hε hN)
    let C : ℝ := 1 + ∑ i : Fin D.d, |(D.αBar w x₀ i.succ : ℝ)| * (|(w.1 : ℝ)| + |(w.2 : ℝ)|)
    have hC : 0 < C := by
      have hs : 0 ≤ ∑ i : Fin D.d, |(D.αBar w x₀ i.succ : ℝ)| * (|(w.1 : ℝ)| + |(w.2 : ℝ)|) :=
        Finset.sum_nonneg fun i _ ↦ by positivity
      linarith
    refine ⟨η / C, div_pos hη hC, fun r' s' hr' hs' ↦ hfr _ ?_⟩
    have hdiff : equidArg D x₀ w r' s' D.Φ - equidArg D x₀ w r s D.Φ =
        ∑ i : Fin D.d, (D.αBar w x₀ i.succ : ℝ) *
          ((w.1 : ℝ) * (s' i - s i) - (w.2 : ℝ) * (r' i - r i)) := by
      simp only [equidArg, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdiff]
    calc |∑ i : Fin D.d, (D.αBar w x₀ i.succ : ℝ) *
            ((w.1 : ℝ) * (s' i - s i) - (w.2 : ℝ) * (r' i - r i))|
        ≤ ∑ i : Fin D.d, |(D.αBar w x₀ i.succ : ℝ) *
            ((w.1 : ℝ) * (s' i - s i) - (w.2 : ℝ) * (r' i - r i))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin D.d, |(D.αBar w x₀ i.succ : ℝ)| * (|(w.1 : ℝ)| + |(w.2 : ℝ)|) * (η / C) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc |(w.1 : ℝ) * (s' i - s i) - (w.2 : ℝ) * (r' i - r i)|
                ≤ |(w.1 : ℝ) * (s' i - s i)| + |(w.2 : ℝ) * (r' i - r i)| := abs_sub _ _
              _ = |(w.1 : ℝ)| * |s' i - s i| + |(w.2 : ℝ)| * |r' i - r i| := by
                    rw [abs_mul, abs_mul]
              _ ≤ |(w.1 : ℝ)| * (η / C) + |(w.2 : ℝ)| * (η / C) :=
                    add_le_add (mul_le_mul_of_nonneg_left (hs' i).le (abs_nonneg _))
                      (mul_le_mul_of_nonneg_left (hr' i).le (abs_nonneg _))
              _ = (|(w.1 : ℝ)| + |(w.2 : ℝ)|) * (η / C) := by ring
      _ = (C - 1) * (η / C) := by rw [← Finset.sum_mul]; dsimp [C]; ring
      _ < C * (η / C) := mul_lt_mul_of_pos_right (by linarith) (div_pos hη hC)
      _ = η := mul_div_cancel₀ η hC.ne'
  choose δw hδw_pos hδw_spec using fun w : D.equidDirs x₀ ↦ hδ_ex w.1 w.2
  let δ : ℝ := (D.equidDirs x₀).attach.inf'
    (by
      have hcard := D.equidDirs_card x₀ hx₀
      have hne : (D.equidDirs x₀).Nonempty := Finset.card_pos.mp (by omega)
      exact hne.attach) δw
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun w _ ↦ hδw_pos w
  have hγ := isNonResonantModZ_Phi D
  obtain ⟨m₁, z₁, hm₁⟩ := exists_nat_approx_modZ hγ r hδ_pos
  obtain ⟨m₂, z₂, hm₂⟩ := exists_nat_approx_modZ hγ s hδ_pos
  let r' : Fin D.d → ℝ := fun i ↦ (m₁ : ℝ) * D.Φ.1 (Pi.single i.succ 1) + (z₁ i : ℝ)
  let s' : Fin D.d → ℝ := fun i ↦ (m₂ : ℝ) * D.Φ.1 (Pi.single i.succ 1) + (z₂ i : ℝ)
  have hclose : |F_equid D x₀ r' s' D.Φ - F_equid D x₀ r s D.Φ| < ε := by
    rw [F_equid, F_equid, ← Finset.sum_sub_distrib]
    calc |∑ w ∈ D.equidDirs x₀, (Int.fract (equidArg D x₀ w r' s' D.Φ) -
            Int.fract (equidArg D x₀ w r s D.Φ))|
        ≤ ∑ w ∈ D.equidDirs x₀, |Int.fract (equidArg D x₀ w r' s' D.Φ) -
            Int.fract (equidArg D x₀ w r s D.Φ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w ∈ D.equidDirs x₀, (ε / N) := by
            refine Finset.sum_le_sum fun w hw ↦ ?_
            have hle : δ ≤ δw ⟨w, hw⟩ := Finset.inf'_le δw (Finset.mem_attach _ ⟨w, hw⟩)
            exact (hδw_spec ⟨w, hw⟩ r' s' (fun i ↦ lt_of_lt_of_le (hm₁ i) hle)
              (fun i ↦ lt_of_lt_of_le (hm₂ i) hle)).le
      _ = ((D.equidDirs x₀).card : ℝ) * (ε / N) := by simp
      _ < N * (ε / N) := mul_lt_mul_of_pos_right (by dsimp [N]; linarith) (div_pos hε hN)
      _ = ε := mul_div_cancel₀ ε hN.ne'
  have hval : F_equid D x₀ r' s' D.Φ = 1 ∨ F_equid D x₀ r' s' D.Φ = 2 := by
    have heq : F_equid D x₀ r' s' D.Φ = ∑ w ∈ D.equidDirs x₀,
        Int.fract (D.Φ.1 (fun i ↦ (D.αBar w x₀ i : ℚ)) * (wedge w ((m₁ : ℤ), (m₂ : ℤ)) : ℝ) +
          D.Φ.1 (D.βBar w x₀)) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      obtain ⟨zA, hzA⟩ := equidArg_add_int D x₀ w
        (fun i ↦ (m₁ : ℝ) * D.Φ.1 (Pi.single i.succ 1))
        (fun i ↦ (m₂ : ℝ) * D.Φ.1 (Pi.single i.succ 1)) z₁ z₂ D.Φ
      obtain ⟨zB, hzB⟩ := equidArg_orbit_eq_add_int D x₀ w ((m₁ : ℤ), (m₂ : ℤ)) D.Φ
      have hr's' : equidArg D x₀ w r' s' D.Φ =
          equidArg D x₀ w (fun i ↦ ((m₁ : ℤ) : ℝ) * D.Φ.1 (Pi.single i.succ 1))
            (fun i ↦ ((m₂ : ℤ) : ℝ) * D.Φ.1 (Pi.single i.succ 1)) D.Φ + (zA : ℝ) := by
        simpa [r', s'] using hzA
      rw [hr's', Int.fract_add_intCast, hzB, Int.fract_add_intCast]
    rw [heq]
    exact (equidIndicatorCond_iff.mp (equidIndicatorCond_Phi D)) x₀ hx₀ ((m₁ : ℤ), (m₂ : ℤ))
  rcases hval with h1 | h2
  · rw [h1, abs_sub_comm] at hclose
    exact not_lt_of_ge (min_le_left _ _) hclose
  · rw [h2, abs_sub_comm] at hclose
    exact not_lt_of_ge (min_le_right _ _) hclose

/-- $\Phi \in \Lambda'_{w,b}$ for every $w \in W$ and $b \in [q]$ (`ptc_variants.tex:1256-1261`). -/
theorem Phi_mem_Lambda'_wb
    {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} (D : IrrationalityData S' q)
    {w : ℤ × ℤ} (hw : w ∈ S'.W) {b : ℤ} (hb : b ∈ stdBox q) :
    D.Φ ∈ Lambda'_wb D w b := by
  classical
  intro p _ hnojump
  by_contra hnot
  push Not at hnot
  have hΩ_ne : (Ω_wb D w b).Nonempty := by
    obtain ⟨t, ht, _⟩ := (slicedMemOmega_iff.mp (slicedMemOmega_Phi D)) w hw b hb 0
    exact ⟨t, ht⟩
  have hsep : ∀ t ∈ Ω_wb D w b, ∃ idx : stdBox q ×ˢ f.support,
      0 < |S'_wbax D w b idx.1.1 idx.1.2 D.Φ p - (t idx : ℝ)| := fun t ht ↦ by
    obtain ⟨idx, hidx⟩ := hnot t ht
    exact ⟨idx, abs_pos.mpr (sub_ne_zero.mpr hidx)⟩
  choose idx_t hidx_pos using fun t : Ω_wb D w b ↦ hsep t.1 t.2
  let ε : ℝ := (Ω_wb D w b).attach.inf' hΩ_ne.attach fun t ↦
    |S'_wbax D w b (idx_t t).1.1 (idx_t t).1.2 D.Φ p - (t.1 (idx_t t) : ℝ)|
  have hε : 0 < ε := (Finset.lt_inf'_iff _).mpr fun t _ ↦ hidx_pos t
  let E : Finset (ℤ × ℤ) := D.nf.equidCosets.filter (fun x₀ ↦ w ∈ D.equidDirs x₀)
  let Mf : ℝ := 1 + ∑ idx ∈ (stdBox q ×ˢ f.support).attach,
    ∑ x₀ ∈ E, ∑ h ∈ (hSupport f w idx.1.2).filter
      (fun h ↦ (idx.1.1 - h) • w + b • dualVec w ∈ planarCoset q x₀),
      |(f (idx.1.2 + h • w) : ℝ)|
  have hMf : 0 < Mf := by
    have hs : 0 ≤ ∑ idx ∈ (stdBox q ×ˢ f.support).attach,
      ∑ x₀ ∈ E, ∑ h ∈ (hSupport f w idx.1.2).filter
        (fun h ↦ (idx.1.1 - h) • w + b • dualVec w ∈ planarCoset q x₀),
        |(f (idx.1.2 + h • w) : ℝ)| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hδ_ex : ∀ x₀ ∈ E, ∃ δ : ℝ, 0 < δ ∧
      ∀ p' : Fin D.d → ℝ, (∀ i, |p' i - p i| < δ) →
        |Int.fract (sliceArg D w b x₀ D.Φ p') - Int.fract (sliceArg D w b x₀ D.Φ p)| < ε / Mf := by
    intro x₀ hx₀
    obtain ⟨η, hη, hfr⟩ := exists_pos_forall_ball_fract_near (hnojump x₀ hx₀) (div_pos hε hMf)
    let C : ℝ := 1 + ∑ i : Fin D.d, |(D.αBar w x₀ i.succ : ℝ)|
    have hC : 0 < C := by
      have hs : 0 ≤ ∑ i : Fin D.d, |(D.αBar w x₀ i.succ : ℝ)| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    refine ⟨η / C, div_pos hη hC, fun p' hp' ↦ hfr _ ?_⟩
    have hdiff : sliceArg D w b x₀ D.Φ p' - sliceArg D w b x₀ D.Φ p =
        ∑ i : Fin D.d, (D.αBar w x₀ i.succ : ℝ) * (p' i - p i) := by
      simp only [sliceArg]
      rw [show (∑ i : Fin D.d, (D.αBar w x₀ i.succ : ℝ) * p' i) +
            D.Φ.1 (fun i ↦ (D.αBar w x₀ i : ℚ)) * (kShift D w b x₀ : ℝ) + D.Φ.1 (D.βBar w x₀) -
            ((∑ i : Fin D.d, (D.αBar w x₀ i.succ : ℝ) * p i) +
            D.Φ.1 (fun i ↦ (D.αBar w x₀ i : ℚ)) * (kShift D w b x₀ : ℝ) + D.Φ.1 (D.βBar w x₀)) =
          (∑ i : Fin D.d, (D.αBar w x₀ i.succ : ℝ) * p' i) -
            (∑ i : Fin D.d, (D.αBar w x₀ i.succ : ℝ) * p i) by ring,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdiff]
    calc |∑ i : Fin D.d, (D.αBar w x₀ i.succ : ℝ) * (p' i - p i)|
        ≤ ∑ i : Fin D.d, |(D.αBar w x₀ i.succ : ℝ) * (p' i - p i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin D.d, |(D.αBar w x₀ i.succ : ℝ)| * (η / C) := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hp' i).le (abs_nonneg _)
      _ = (C - 1) * (η / C) := by rw [← Finset.sum_mul]; dsimp [C]; ring
      _ < C * (η / C) := mul_lt_mul_of_pos_right (by linarith) (div_pos hη hC)
      _ = η := mul_div_cancel₀ η hC.ne'
  choose δx hδx_pos hδx_spec using fun x₀ : E ↦ hδ_ex x₀.1 x₀.2
  have hδ_all : ∃ δ : ℝ, 0 < δ ∧ ∀ x₀ : E, δ ≤ δx x₀ := by
    by_cases hE : E.Nonempty
    · refine ⟨E.attach.inf' hE.attach δx, (Finset.lt_inf'_iff _).mpr fun x₀ _ ↦ hδx_pos x₀,
        fun x₀ ↦ Finset.inf'_le δx (Finset.mem_attach _ x₀)⟩
    · refine ⟨1, zero_lt_one, fun x₀ ↦ False.elim (hE ⟨x₀.1, x₀.2⟩)⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hδ_all
  obtain ⟨m, z, hm⟩ := exists_nat_approx_modZ (isNonResonantModZ_Phi D) p hδ_pos
  let p' : Fin D.d → ℝ := fun i ↦ (m : ℝ) * D.Φ.1 (Pi.single i.succ 1) + (z i : ℝ)
  have hclose : ∀ idx : stdBox q ×ˢ f.support,
      |S'_wbax D w b idx.1.1 idx.1.2 D.Φ p' - S'_wbax D w b idx.1.1 idx.1.2 D.Φ p| < ε := by
    intro idx
    have hsub : S'_wbax D w b idx.1.1 idx.1.2 D.Φ p' - S'_wbax D w b idx.1.1 idx.1.2 D.Φ p =
        -∑ x₀ ∈ E, ∑ h ∈ (hSupport f w idx.1.2).filter
          (fun h ↦ (idx.1.1 - h) • w + b • dualVec w ∈ planarCoset q x₀),
          (f (idx.1.2 + h • w) : ℝ) *
            (Int.fract (sliceArg D w b x₀ D.Φ p') - Int.fract (sliceArg D w b x₀ D.Φ p)) := by
      simp only [S'_wbax, E]; rw [sub_sub_sub_cancel_left, ← neg_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun h _ ↦ by ring
    rw [hsub, abs_neg]
    calc |∑ x₀ ∈ E, ∑ h ∈ (hSupport f w idx.1.2).filter
            (fun h ↦ (idx.1.1 - h) • w + b • dualVec w ∈ planarCoset q x₀),
            (f (idx.1.2 + h • w) : ℝ) *
              (Int.fract (sliceArg D w b x₀ D.Φ p') - Int.fract (sliceArg D w b x₀ D.Φ p))|
        ≤ ∑ x₀ ∈ E, |∑ h ∈ (hSupport f w idx.1.2).filter
            (fun h ↦ (idx.1.1 - h) • w + b • dualVec w ∈ planarCoset q x₀),
            (f (idx.1.2 + h • w) : ℝ) *
              (Int.fract (sliceArg D w b x₀ D.Φ p') - Int.fract (sliceArg D w b x₀ D.Φ p))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x₀ ∈ E, ∑ h ∈ (hSupport f w idx.1.2).filter
            (fun h ↦ (idx.1.1 - h) • w + b • dualVec w ∈ planarCoset q x₀),
            |(f (idx.1.2 + h • w) : ℝ)| * (ε / Mf) := by
            refine Finset.sum_le_sum fun x₀ hx₀ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
            refine Finset.sum_le_sum fun h _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hδx_spec ⟨x₀, hx₀⟩ p'
              fun i ↦ lt_of_lt_of_le (hm i) (hδ_le ⟨x₀, hx₀⟩)).le (abs_nonneg _)
      _ = (∑ x₀ ∈ E, ∑ h ∈ (hSupport f w idx.1.2).filter
            (fun h ↦ (idx.1.1 - h) • w + b • dualVec w ∈ planarCoset q x₀),
            |(f (idx.1.2 + h • w) : ℝ)|) * (ε / Mf) := by
            simp_rw [← Finset.sum_mul]
      _ < Mf * (ε / Mf) := by
            refine mul_lt_mul_of_pos_right ?_ (div_pos hε hMf)
            have hle_sum :
                (∑ x₀ ∈ E, ∑ h ∈ (hSupport f w idx.1.2).filter
                  (fun h ↦ (idx.1.1 - h) • w + b • dualVec w ∈ planarCoset q x₀),
                  |(f (idx.1.2 + h • w) : ℝ)|) ≤
                ∑ j ∈ (stdBox q ×ˢ f.support).attach,
                  ∑ x₀ ∈ E, ∑ h ∈ (hSupport f w j.1.2).filter
                    (fun h ↦ (j.1.1 - h) • w + b • dualVec w ∈ planarCoset q x₀),
                    |(f (j.1.2 + h • w) : ℝ)| :=
              Finset.single_le_sum
                (f := fun j : {x // x ∈ stdBox q ×ˢ f.support} ↦
                  ∑ x₀ ∈ E, ∑ h ∈ (hSupport f w j.1.2).filter
                    (fun h ↦ (j.1.1 - h) • w + b • dualVec w ∈ planarCoset q x₀),
                    |(f (j.1.2 + h • w) : ℝ)|)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
                (Finset.mem_attach _ idx)
            dsimp [Mf]; exact lt_add_of_pos_of_le zero_lt_one hle_sum
      _ = ε := mul_div_cancel₀ ε hMf.ne'
  obtain ⟨t, htΩ, hteq⟩ := (slicedMemOmega_iff.mp (slicedMemOmega_Phi D)) w hw b hb (m : ℤ)
  have hS'_eq : ∀ idx : stdBox q ×ˢ f.support,
      S'_wbax D w b idx.1.1 idx.1.2 D.Φ p' = (t idx : ℝ) := by
    intro idx
    rw [← hteq idx, S_wb_apply, S_wbax_eq]; simp only [S'_wbax]
    congr 1; refine Finset.sum_congr (by congr) fun x₀ _ ↦ ?_
    refine Finset.sum_congr (by congr) fun h _ ↦ ?_
    congr 1
    obtain ⟨zA, hzA⟩ := sliceArg_add_int D w b x₀ D.Φ
      (fun i ↦ (m : ℝ) * D.Φ.1 (Pi.single i.succ 1)) z
    obtain ⟨zB, hzB⟩ := sliceArg_orbit_eq_add_int D w b x₀ D.Φ (m : ℤ)
    have hp'_arg : sliceArg D w b x₀ D.Φ p' =
        sliceArg D w b x₀ D.Φ (fun i ↦ ((m : ℤ) : ℝ) * D.Φ.1 (Pi.single i.succ 1)) + (zA : ℝ) := by
      simpa [p'] using hzA
    rw [hp'_arg, Int.fract_add_intCast, hzB, Int.fract_add_intCast]
  have hlt := hclose (idx_t ⟨t, htΩ⟩)
  rw [hS'_eq (idx_t ⟨t, htΩ⟩), abs_sub_comm] at hlt
  have hge : ε ≤ |S'_wbax D w b (idx_t ⟨t, htΩ⟩).1.1 (idx_t ⟨t, htΩ⟩).1.2 D.Φ p -
      (t (idx_t ⟨t, htΩ⟩) : ℝ)| :=
    Finset.inf'_le (fun t' : Ω_wb D w b ↦
      |S'_wbax D w b (idx_t t').1.1 (idx_t t').1.2 D.Φ p - (t'.1 (idx_t t') : ℝ)|)
      (Finset.mem_attach _ ⟨t, htΩ⟩)
  exact not_lt_of_ge hge hlt

/-- Reverse reduction for `(a)` (`ptc_variants.tex:1224-1228`): any non-degenerate
$\Phi^{\mathbb{Q}}$ in every $\Lambda_{x_0}$ satisfies `EquidIndicatorCond`. -/
theorem equidIndicatorCond_of_mem_Lambda_equid
    {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} (D : IrrationalityData S' q)
    {ΦQ : Hom1 D.d ℚ} (hnd : IsNonDegenerate D ΦQ)
    (hΛ : ∀ x₀ ∈ D.nf.equidCosets, hom1RatToReal ΦQ ∈ Lambda_equid D x₀) :
    EquidIndicatorCond D (hom1RatToReal ΦQ) := by
  rw [equidIndicatorCond_iff]
  intro x₀ hx₀ y
  let r : Fin D.d → ℝ := fun i ↦ Int.fract ((y.1 : ℝ) * (ΦQ.1 (Pi.single i.succ 1) : ℝ))
  let s : Fin D.d → ℝ := fun i ↦ Int.fract ((y.2 : ℝ) * (ΦQ.1 (Pi.single i.succ 1) : ℝ))
  have hr : r ∈ Set.pi Set.univ (fun _ : Fin D.d ↦ Set.Ico (0 : ℝ) 1) :=
    fun i _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hs : s ∈ Set.pi Set.univ (fun _ : Fin D.d ↦ Set.Ico (0 : ℝ) 1) :=
    fun i _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hshift : ∀ w : ℤ × ℤ, ∃ z : ℤ,
      equidArg D x₀ w r s (hom1RatToReal ΦQ) =
        ((hom1RatToReal ΦQ).1 (fun i ↦ (D.αBar w x₀ i : ℚ)) * (wedge w y : ℝ) +
          (hom1RatToReal ΦQ).1 (D.βBar w x₀)) + (z : ℝ) := fun w ↦ by
    obtain ⟨zA, hzA⟩ := equidArg_add_int D x₀ w
      (fun i ↦ (y.1 : ℝ) * (hom1RatToReal ΦQ).1 (Pi.single i.succ 1))
      (fun i ↦ (y.2 : ℝ) * (hom1RatToReal ΦQ).1 (Pi.single i.succ 1))
      (fun i ↦ -⌊(y.1 : ℝ) * (ΦQ.1 (Pi.single i.succ 1) : ℝ)⌋)
      (fun i ↦ -⌊(y.2 : ℝ) * (ΦQ.1 (Pi.single i.succ 1) : ℝ)⌋) (hom1RatToReal ΦQ)
    obtain ⟨zB, hzB⟩ := equidArg_orbit_eq_add_int D x₀ w y (hom1RatToReal ΦQ)
    refine ⟨zA - zB, ?_⟩
    have hrs : equidArg D x₀ w r s (hom1RatToReal ΦQ) =
        equidArg D x₀ w
          (fun i ↦ (y.1 : ℝ) * (hom1RatToReal ΦQ).1 (Pi.single i.succ 1) +
            ((-⌊(y.1 : ℝ) * (ΦQ.1 (Pi.single i.succ 1) : ℝ)⌋ : ℤ) : ℝ))
          (fun i ↦ (y.2 : ℝ) * (hom1RatToReal ΦQ).1 (Pi.single i.succ 1) +
            ((-⌊(y.2 : ℝ) * (ΦQ.1 (Pi.single i.succ 1) : ℝ)⌋ : ℤ) : ℝ))
          (hom1RatToReal ΦQ) := by
      congr 1 <;> (ext i; simp [r, s, Int.fract, sub_eq_add_neg])
    rw [hrs, hzA]; push_cast; linarith
  have hnojump : ∀ w ∈ D.equidDirs x₀, Int.fract (equidArg D x₀ w r s (hom1RatToReal ΦQ)) ≠ 0 := by
    intro w hw h0
    obtain ⟨z, hz⟩ := hshift w
    rw [hz, Int.fract_add_intCast, Int.fract, sub_eq_zero] at h0
    have hq_eq : ΦQ.1 (D.βBar w x₀) =
        ((-wedge w y : ℤ) : ℚ) * ΦQ.1 (fun i ↦ (D.αBar w x₀ i : ℚ)) +
          (⌊(hom1RatToReal ΦQ).1 (fun i ↦ (D.αBar w x₀ i : ℚ)) * (wedge w y : ℝ) +
            (hom1RatToReal ΦQ).1 (D.βBar w x₀)⌋ : ℚ) := by
      apply Rat.cast_injective (α := ℝ)
      simp only [hom1RatToReal_apply] at h0 ⊢
      push_cast; linarith
    exact (isNonDegenerate_iff.mp hnd) x₀ hx₀ w hw (-wedge w y) _ hq_eq
  have hF := hΛ x₀ hx₀ r hr s hs hnojump
  have hFeq : F_equid D x₀ r s (hom1RatToReal ΦQ) = ∑ w ∈ D.equidDirs x₀,
      Int.fract ((hom1RatToReal ΦQ).1 (fun i ↦ (D.αBar w x₀ i : ℚ)) * (wedge w y : ℝ) +
        (hom1RatToReal ΦQ).1 (D.βBar w x₀)) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    obtain ⟨z, hz⟩ := hshift w
    rw [hz, Int.fract_add_intCast]
  rwa [hFeq] at hF

/-- Reverse reduction for `(b)` (`ptc_variants.tex:1262-1266`): any non-degenerate
$\Phi^{\mathbb{Q}}$ in every $\Lambda'_{w,b}$ satisfies `SlicedMemOmega`. -/
theorem slicedMemOmega_of_mem_Lambda'_wb
    {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} (D : IrrationalityData S' q)
    {ΦQ : Hom1 D.d ℚ} (hnd : IsNonDegenerate D ΦQ)
    (hΛ' : ∀ w ∈ S'.W, ∀ b ∈ stdBox q, hom1RatToReal ΦQ ∈ Lambda'_wb D w b) :
    SlicedMemOmega D (hom1RatToReal ΦQ) := by
  classical
  rw [slicedMemOmega_iff]
  intro w hw b hb m
  let p : Fin D.d → ℝ := fun i ↦ Int.fract ((m : ℝ) * (ΦQ.1 (Pi.single i.succ 1) : ℝ))
  have hp : p ∈ Set.pi Set.univ (fun _ : Fin D.d ↦ Set.Ico (0 : ℝ) 1) :=
    fun i _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hshift : ∀ x₀ : ℤ × ℤ, ∃ z : ℤ,
      sliceArg D w b x₀ (hom1RatToReal ΦQ) p =
        ((hom1RatToReal ΦQ).1 (fun i ↦ (D.αBar w x₀ i : ℚ)) * ((m + kShift D w b x₀ : ℤ) : ℝ) +
          (hom1RatToReal ΦQ).1 (D.βBar w x₀)) + (z : ℝ) := fun x₀ ↦ by
    obtain ⟨zA, hzA⟩ := sliceArg_add_int D w b x₀ (hom1RatToReal ΦQ)
      (fun i ↦ (m : ℝ) * (hom1RatToReal ΦQ).1 (Pi.single i.succ 1))
      (fun i ↦ -⌊(m : ℝ) * (ΦQ.1 (Pi.single i.succ 1) : ℝ)⌋)
    obtain ⟨zB, hzB⟩ := sliceArg_orbit_eq_add_int D w b x₀ (hom1RatToReal ΦQ) m
    refine ⟨zA - zB, ?_⟩
    have hp_eq : sliceArg D w b x₀ (hom1RatToReal ΦQ) p =
        sliceArg D w b x₀ (hom1RatToReal ΦQ)
          (fun i ↦ (m : ℝ) * (hom1RatToReal ΦQ).1 (Pi.single i.succ 1) +
            ((-⌊(m : ℝ) * (ΦQ.1 (Pi.single i.succ 1) : ℝ)⌋ : ℤ) : ℝ)) := by
      congr 1; ext i; simp [p, Int.fract, sub_eq_add_neg]
    rw [hp_eq, hzA, sub_eq_add_neg]; push_cast
    have hzB' :
        (hom1RatToReal ΦQ).1 (fun i ↦ (D.αBar w x₀ i : ℚ)) * ((m : ℝ) + (kShift D w b x₀ : ℝ)) +
          (hom1RatToReal ΦQ).1 (D.βBar w x₀) =
        sliceArg D w b x₀ (hom1RatToReal ΦQ)
          (fun i ↦ (m : ℝ) * (hom1RatToReal ΦQ).1 (Pi.single i.succ 1)) + (zB : ℝ) := by
      simpa using hzB
    linarith
  have hnojump : ∀ x₀ ∈ D.nf.equidCosets.filter (fun x₀ ↦ w ∈ D.equidDirs x₀),
      Int.fract (sliceArg D w b x₀ (hom1RatToReal ΦQ) p) ≠ 0 := by
    intro x₀ hx₀ h0
    obtain ⟨hx₀e, hwe⟩ := Finset.mem_filter.mp hx₀
    obtain ⟨z, hz⟩ := hshift x₀
    rw [hz, Int.fract_add_intCast, Int.fract, sub_eq_zero] at h0
    have hq_eq : ΦQ.1 (D.βBar w x₀) =
        ((-(m + kShift D w b x₀) : ℤ) : ℚ) * ΦQ.1 (fun i ↦ (D.αBar w x₀ i : ℚ)) +
          (⌊(hom1RatToReal ΦQ).1 (fun i ↦ (D.αBar w x₀ i : ℚ)) *
            ((m + kShift D w b x₀ : ℤ) : ℝ) + (hom1RatToReal ΦQ).1 (D.βBar w x₀)⌋ : ℚ) := by
      apply Rat.cast_injective (α := ℝ)
      simp only [hom1RatToReal_apply] at h0 ⊢
      push_cast at h0 ⊢; linarith
    exact (isNonDegenerate_iff.mp hnd) x₀ hx₀e w hwe (-(m + kShift D w b x₀)) _ hq_eq
  obtain ⟨t, htΩ, hteq⟩ := hΛ' w hw b hb p hp hnojump
  refine ⟨t, htΩ, fun idx ↦ ?_⟩
  rw [← hteq idx, S_wb_apply, S_wbax_eq]; simp only [S'_wbax]
  congr 1; refine Finset.sum_congr (by congr) fun x₀ _ ↦ ?_
  refine Finset.sum_congr (by congr) fun h _ ↦ ?_
  congr 1
  obtain ⟨z, hz⟩ := hshift x₀
  rw [hz, Int.fract_add_intCast]

/-! ### 4. Local $\mathcal{L}$-Definability of $\Lambda_{x_0}$ and $\Lambda'_{w,b}$ -/

private lemma fin_sum_append_split {a b : ℕ} (f : Fin (a + b) → ℝ) :
    ∑ k : Fin (a + b), f k = (∑ i : Fin a, f (Fin.castAdd b i)) + ∑ j : Fin b, f (Fin.natAdd a j) :=
  Fin.sum_univ_add f

/-- $\Lambda_{x_0}$ is locally definable in $\mathcal{L}$ (`ptc_variants.tex:1230-1231`). -/
theorem isLocallyDefinableLinIneq_Lambda_equid
    {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} (D : IrrationalityData S' q)
    (x₀ : ℤ × ℤ) :
    IsLocallyDefinableLinIneq
      (fun x : Fin D.d → ℝ ↦ (hom1Equiv D.d ℝ).symm x ∈ Lambda_equid D x₀) := by
  classical
  let d : ℕ := D.d
  let r : ℕ := (D.equidDirs x₀).card
  let e : Fin r ≃ D.equidDirs x₀ := (Fintype.equivFinOfCardEq (by simp [r])).symm
  let A : Fin r → Fin (d + (d + d)) → ℚ := fun k idx ↦
    Fin.addCases (fun i ↦ D.βBar (e k).1 x₀ i.succ)
      (Fin.addCases (fun i ↦ -((D.αBar (e k).1 x₀ i.succ : ℚ) * ((e k).1.2 : ℚ)))
        (fun i ↦ (D.αBar (e k).1 x₀ i.succ : ℚ) * ((e k).1.1 : ℚ))) idx
  let c : Fin r → ℚ := fun k ↦ D.βBar (e k).1 x₀ 0
  have harg : ∀ (x : Fin d → ℝ) (u : Fin (d + d) → ℝ) (k : Fin r),
      (c k : ℝ) + ∑ idx : Fin (d + (d + d)), (A k idx : ℝ) * Fin.append x u idx =
        equidArg D x₀ (e k).1 (fun i ↦ u (Fin.castAdd d i)) (fun i ↦ u (Fin.natAdd d i))
          ((hom1Equiv d ℝ).symm x) := by
    intro x u k
    rw [fin_sum_append_split, fin_sum_append_split]
    simp only [A, c, equidArg, hom1Equiv_symm_apply, Fin.append_left, Fin.append_right,
      Fin.addCases_left, Fin.addCases_right, Rat.cast_neg, Rat.cast_mul, Rat.cast_intCast]
    have hsplit : (∑ i : Fin d, (D.αBar (e k).1 x₀ i.succ : ℝ) *
        (((e k).1.1 : ℝ) * u (Fin.natAdd d i) - ((e k).1.2 : ℝ) * u (Fin.castAdd d i))) =
        (∑ i : Fin d, -((D.αBar (e k).1 x₀ i.succ : ℝ) * ((e k).1.2 : ℝ)) * u (Fin.castAdd d i)) +
        ∑ i : Fin d, (D.αBar (e k).1 x₀ i.succ : ℝ) * ((e k).1.1 : ℝ) * u (Fin.natAdd d i) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit]; ring
  let sumCoeff : Fin ((d + (d + d)) + r) → ℚ := Fin.addCases (fun _ ↦ 0) (fun _ ↦ 1)
  have hG_def : IsLocallyDefinableLinIneq (fun z : Fin ((d + (d + d)) + r) → ℝ ↦
      (∀ k : Fin r, z (Fin.natAdd (d + (d + d)) k) ≠ 0) →
      (∑ k : Fin r, z (Fin.natAdd (d + (d + d)) k) = 1 ∨
       ∑ k : Fin r, z (Fin.natAdd (d + (d + d)) k) = 2)) := by
    have hpre : IsLocallyDefinableLinIneq (fun z : Fin ((d + (d + d)) + r) → ℝ ↦
        ∀ k : Fin r, z (Fin.natAdd (d + (d + d)) k) ≠ 0) :=
      isLocallyDefinableLinIneq_finite_all _ fun k ↦
        (isLocallyDefinableLinIneq_affineAtom
          (Pi.single (Fin.natAdd (d + (d + d)) k) 1) 0 .ne 0).congr fun z ↦ by
            simp only [LinRelOp.eval_ne, Rat.cast_zero, zero_add]
            rw [Finset.sum_eq_single (Fin.natAdd (d + (d + d)) k)
              (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h]) (by simp)]
            simp
    have hsum_eq : ∀ (b : ℚ), IsLocallyDefinableLinIneq (fun z : Fin ((d + (d + d)) + r) → ℝ ↦
        ∑ k : Fin r, z (Fin.natAdd (d + (d + d)) k) = (b : ℝ)) := fun b ↦
      (isLocallyDefinableLinIneq_affineAtom sumCoeff 0 .eq b).congr fun z ↦ by
        simp [sumCoeff, fin_sum_append_split]
    exact hpre.imp (((hsum_eq 1).congr (fun _ ↦ by norm_num)).or
      ((hsum_eq 2).congr (fun _ ↦ by norm_num)))
  have hinner := isLocallyDefinableLinIneq_subst_fract A c hG_def
  refine (isLocallyDefinableLinIneq_forall_mem_Ico_pi hinner).congr fun x ↦ ?_
  constructor
  · intro h r_vec hr s_vec hs hnj
    let u : Fin (d + d) → ℝ := Fin.append r_vec s_vec
    have hu : u ∈ Set.pi Set.univ (fun _ : Fin (d + d) ↦ Set.Ico (0 : ℝ) 1) := fun j _ ↦ by
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
      · simpa only [u, Fin.append_left] using hr i trivial
      · change Fin.append r_vec s_vec (Fin.natAdd d i) ∈ Set.Ico (0 : ℝ) 1
        rw [Fin.append_right]; exact hs i trivial
    have hstep := h u hu
    simp only [Fin.append_right, harg] at hstep
    have hru : (fun i : Fin d ↦ u (Fin.castAdd d i)) = r_vec := funext fun i ↦ Fin.append_left _ _ i
    have hsu : (fun i : Fin d ↦ u (Fin.natAdd d i)) = s_vec := funext fun i ↦ Fin.append_right _ _ i
    rw [hru, hsu] at hstep
    have hsum_e : ∑ k : Fin r,
          Int.fract (equidArg D x₀ (e k).1 r_vec s_vec ((hom1Equiv d ℝ).symm x)) =
        F_equid D x₀ r_vec s_vec ((hom1Equiv d ℝ).symm x) := by
      rw [F_equid, ← Finset.sum_attach (D.equidDirs x₀)]
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [hsum_e] at hstep
    exact hstep fun k ↦ hnj (e k).1 (e k).2
  · intro h u hu
    simp only [Fin.append_right, harg]
    intro hnj
    have hr : (fun i : Fin d ↦ u (Fin.castAdd d i)) ∈
        Set.pi Set.univ (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1) := fun i _ ↦ hu _ trivial
    have hs : (fun i : Fin d ↦ u (Fin.natAdd d i)) ∈
        Set.pi Set.univ (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1) := fun i _ ↦ hu _ trivial
    have hsum_e : ∑ k : Fin r, Int.fract (equidArg D x₀ (e k).1
          (fun i ↦ u (Fin.castAdd d i)) (fun i ↦ u (Fin.natAdd d i)) ((hom1Equiv d ℝ).symm x)) =
        F_equid D x₀ (fun i ↦ u (Fin.castAdd d i)) (fun i ↦ u (Fin.natAdd d i))
          ((hom1Equiv d ℝ).symm x) := by
      rw [F_equid, ← Finset.sum_attach (D.equidDirs x₀)]
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [hsum_e]
    refine h _ hr _ hs fun w hw ↦ ?_
    simpa [Equiv.apply_symm_apply] using hnj (e.symm ⟨w, hw⟩)

/-- $\Lambda'_{w,b}$ is locally definable in $\mathcal{L}$ (`ptc_variants.tex:1268`). -/
theorem isLocallyDefinableLinIneq_Lambda'_wb
    {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} (D : IrrationalityData S' q)
    (w : ℤ × ℤ) (b : ℤ) :
    IsLocallyDefinableLinIneq
      (fun x : Fin D.d → ℝ ↦ (hom1Equiv D.d ℝ).symm x ∈ Lambda'_wb D w b) := by
  classical
  let d : ℕ := D.d
  let E : Finset (ℤ × ℤ) := D.nf.equidCosets.filter (fun x₀ ↦ w ∈ D.equidDirs x₀)
  let r : ℕ := E.card
  let e : Fin r ≃ E := (Fintype.equivFinOfCardEq (by simp [r])).symm
  let A : Fin r → Fin (d + d) → ℚ := fun k idx ↦
    Fin.addCases
      (fun i ↦ (D.αBar w (e k).1 i.succ : ℚ) * (kShift D w b (e k).1 : ℚ) + D.βBar w (e k).1 i.succ)
      (fun i ↦ (D.αBar w (e k).1 i.succ : ℚ)) idx
  let c : Fin r → ℚ := fun k ↦
    (D.αBar w (e k).1 0 : ℚ) * (kShift D w b (e k).1 : ℚ) + D.βBar w (e k).1 0
  have harg : ∀ (x p : Fin d → ℝ) (k : Fin r),
      (c k : ℝ) + ∑ idx : Fin (d + d), (A k idx : ℝ) * Fin.append x p idx =
        sliceArg D w b (e k).1 ((hom1Equiv d ℝ).symm x) p := by
    intro x p k
    rw [fin_sum_append_split]
    simp only [A, c, sliceArg, hom1Equiv_symm_apply, Fin.append_left, Fin.append_right,
      Fin.addCases_left, Fin.addCases_right, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast]
    rw [add_mul, Finset.sum_mul, show (∑ i : Fin d,
        ((D.αBar w (e k).1 i.succ : ℝ) * (kShift D w b (e k).1 : ℝ) +
          (D.βBar w (e k).1 i.succ : ℝ)) * x i) =
        (∑ i : Fin d, (D.αBar w (e k).1 i.succ : ℝ) * x i * (kShift D w b (e k).1 : ℝ)) +
        (∑ i : Fin d, (D.βBar w (e k).1 i.succ : ℝ) * x i) by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
    ring
  let coeffF (idx : stdBox q ×ˢ f.support) (k : Fin r) : ℚ :=
    ∑ h ∈ (hSupport f w idx.1.2).filter
      (fun h ↦ (idx.1.1 - h) • w + b • dualVec w ∈ planarCoset q (e k).1),
      (f (idx.1.2 + h • w) : ℚ)
  let rowA (idx : stdBox q ×ˢ f.support) : Fin ((d + d) + r) → ℚ :=
    Fin.addCases
      (Fin.addCases (fun i ↦ D.gBar w idx.1.2 (idx.1.1 • w + b • dualVec w + idx.1.2) i.succ)
        (fun _ ↦ 0))
      (fun k ↦ -coeffF idx k)
  let rowC (idx : stdBox q ×ˢ f.support) : ℚ :=
    D.gBar w idx.1.2 (idx.1.1 • w + b • dualVec w + idx.1.2) 0
  have hrow : ∀ (x p : Fin d → ℝ) (fr : Fin r → ℝ) (idx : stdBox q ×ˢ f.support),
      (rowC idx : ℝ) + ∑ j : Fin ((d + d) + r),
          (rowA idx j : ℝ) * Fin.append (Fin.append x p) fr j =
        ((hom1Equiv d ℝ).symm x).1 (D.gBar w idx.1.2 (idx.1.1 • w + b • dualVec w + idx.1.2)) -
          ∑ k : Fin r, (coeffF idx k : ℝ) * fr k := by
    intro x p fr idx
    rw [fin_sum_append_split, fin_sum_append_split]
    simp only [rowA, rowC, hom1Equiv_symm_apply, Fin.append_left, Fin.append_right,
      Fin.addCases_left, Fin.addCases_right, Rat.cast_zero, zero_mul, Finset.sum_const_zero,
      add_zero, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]
    ring
  have hG_def : IsLocallyDefinableLinIneq (fun z : Fin ((d + d) + r) → ℝ ↦
      (∀ k : Fin r, z (Fin.natAdd (d + d) k) ≠ 0) →
      ∃ t ∈ Ω_wb D w b, ∀ idx : stdBox q ×ˢ f.support,
        (rowC idx : ℝ) + ∑ j : Fin ((d + d) + r), (rowA idx j : ℝ) * z j = (t idx : ℝ)) := by
    have hpre : IsLocallyDefinableLinIneq (fun z : Fin ((d + d) + r) → ℝ ↦
        ∀ k : Fin r, z (Fin.natAdd (d + d) k) ≠ 0) :=
      isLocallyDefinableLinIneq_finite_all _ fun k ↦
        (isLocallyDefinableLinIneq_affineAtom (Pi.single (Fin.natAdd (d + d) k) 1) 0 .ne 0).congr
          fun z ↦ by
            simp only [LinRelOp.eval_ne, Rat.cast_zero, zero_add]
            rw [Finset.sum_eq_single (Fin.natAdd (d + d) k)
              (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h]) (by simp)]
            simp
    have hpost : IsLocallyDefinableLinIneq (fun z : Fin ((d + d) + r) → ℝ ↦
        ∃ t ∈ Ω_wb D w b, ∀ idx : stdBox q ×ˢ f.support,
          (rowC idx : ℝ) + ∑ j : Fin ((d + d) + r), (rowA idx j : ℝ) * z j = (t idx : ℝ)) :=
      isLocallyDefinableLinIneq_finset_exists (Ω_wb D w b) _ fun t _ ↦
        isLocallyDefinableLinIneq_finite_all _ fun idx ↦
          (isLocallyDefinableLinIneq_affineAtom (rowA idx) (rowC idx) .eq (t idx : ℚ)).congr
            fun z ↦ by simp
    exact hpre.imp hpost
  have hinner := isLocallyDefinableLinIneq_subst_fract A c hG_def
  refine (isLocallyDefinableLinIneq_forall_mem_Ico_pi hinner).congr fun x ↦ ?_
  refine forall_congr' fun p ↦ imp_congr_right fun _ ↦ ?_
  simp only [Fin.append_right, harg]
  have hS'_eq : ∀ idx : stdBox q ×ˢ f.support,
      (rowC idx : ℝ) + ∑ j : Fin ((d + d) + r), (rowA idx j : ℝ) *
          Fin.append (Fin.append x p)
            (fun k ↦ Int.fract (sliceArg D w b (e k).1 ((hom1Equiv d ℝ).symm x) p)) j =
        S'_wbax D w b idx.1.1 idx.1.2 ((hom1Equiv d ℝ).symm x) p := by
    intro idx
    rw [hrow]; simp only [S'_wbax]; congr 1
    rw [← Finset.sum_attach E]
    refine Fintype.sum_equiv e
      (fun k : Fin r ↦ (coeffF idx k : ℝ) *
        Int.fract (sliceArg D w b (e k).1 ((hom1Equiv d ℝ).symm x) p))
      (fun x₀ : E ↦ ∑ h ∈ (hSupport f w idx.1.2).filter
        (fun h ↦ (idx.1.1 - h) • w + b • dualVec w ∈ planarCoset q x₀.1),
        (f (idx.1.2 + h • w) : ℝ) *
          Int.fract (sliceArg D w b x₀.1 ((hom1Equiv d ℝ).symm x) p)) fun k ↦ ?_
    simp only [coeffF, Rat.cast_sum, Rat.cast_intCast, Finset.sum_mul]
  simp_rw [hS'_eq]
  refine imp_congr ?_ Iff.rfl
  exact ⟨fun h x₀ hx₀ ↦ by simpa [Equiv.apply_symm_apply] using h (e.symm ⟨x₀, hx₀⟩),
    fun h k ↦ h (e k).1 (e k).2⟩

/-! ### 5. Theorem 1.9, Level-$k$ Multi-Tilings, and Corollary 1.10 -/

/-- Theorem 1.9 (`\label{main-3}`, `ptc_variants.tex:298-299, 1270`): if
$f \in \ell^\infty(\mathbb{Z}^2, \mathbb{Z})_{\mathrm{c}}$ and
$g \in \ell^\infty(\mathbb{Z}^2, \mathbb{Z})_{\mathrm{p}}$ admit an indicator solution
$f * \mathbf{1}_A = g$, then they admit a periodic indicator solution $f * \mathbf{1}_{A'} = g$. -/
theorem planar_indicator_periodic_tiling
    (f : (ℤ × ℤ) →₀ ℤ) {g : BoundedFun (ℤ × ℤ) ℤ}
    (hg : g ∈ periodicSubgroup (ℤ × ℤ) ℤ) {A : Set (ℤ × ℤ)}
    (hsol : convLp f (indicatorLp (ℤ × ℤ) ℤ A) = g) :
    ∃ A' : Set (ℤ × ℤ),
      indicatorLp (ℤ × ℤ) ℤ A' ∈ periodicSubgroup (ℤ × ℤ) ℤ ∧
      convLp f (indicatorLp (ℤ × ℤ) ℤ A') = g := by
  classical
  by_cases hf : f = 0
  · subst hf
    refine ⟨∅, ?_, ?_⟩
    · rw [mem_periodicSubgroup_iff, isLatticePeriodicFun_iff]
      refine ⟨⊤, inferInstance, fun x _ _ ↦ by simp⟩
    · rw [← hsol]; ext x; rw [convLp_zero_left]; simp
  obtain ⟨A', S', hev⟩ := exists_irrationalityData hf hg hsol
  obtain ⟨q, hq, hDq⟩ := eventuallyDivisible_iff.mp hev
  obtain ⟨D⟩ := hDq q hq (dvd_refl q)
  let pairs : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    D.nf.equidCosets.biUnion fun x₀ ↦ (D.equidDirs x₀).image (fun w ↦ (x₀, w))
  let J : ℕ := pairs.card
  let eP : Fin J ≃ pairs := (Fintype.equivFinOfCardEq (by simp [J])).symm
  let α : Fin J → Fin (D.d + 1) → ℚ := fun j i ↦ (D.αBar (eP j).1.2 (eP j).1.1 i : ℚ)
  let β : Fin J → Fin (D.d + 1) → ℚ := fun j ↦ D.βBar (eP j).1.2 (eP j).1.1
  have hind : ∀ j : Fin J, LinearIndependent ℚ ![α j, β j, Pi.single 0 1] := fun j ↦ by
    obtain ⟨x₀, hx₀, hx_im⟩ := Finset.mem_biUnion.mp (eP j).2
    obtain ⟨w, hw, hpair⟩ := Finset.mem_image.mp hx_im
    have h1 : (eP j).1.1 = x₀ := congrArg Prod.fst hpair.symm
    have h2 : (eP j).1.2 = w := congrArg Prod.snd hpair.symm
    simpa [α, β, h1, h2] using D.equid_linIndep x₀ hx₀ w hw
  let P : Hom1 D.d ℝ → Prop := fun Φ' ↦
    (∀ x₀ ∈ D.nf.equidCosets, Φ' ∈ Lambda_equid D x₀) ∧
    (∀ w ∈ S'.W, ∀ b ∈ stdBox q, Φ' ∈ Lambda'_wb D w b)
  have hP_def : IsLocallyDefinableLinIneq (fun x : Fin D.d → ℝ ↦ P ((hom1Equiv D.d ℝ).symm x)) :=
    (isLocallyDefinableLinIneq_finset_all D.nf.equidCosets _ fun x₀ _ ↦
      isLocallyDefinableLinIneq_Lambda_equid D x₀).and
      (isLocallyDefinableLinIneq_finset_all S'.W _ fun w _ ↦
        isLocallyDefinableLinIneq_finset_all (stdBox q) _ fun b _ ↦
          isLocallyDefinableLinIneq_Lambda'_wb D w b)
  have hP_Phi : P D.Φ :=
    ⟨fun x₀ hx₀ ↦ Phi_mem_Lambda_equid D hx₀, fun w hw b hb ↦ Phi_mem_Lambda'_wb D hw hb⟩
  obtain ⟨ΦQ, hΦQ_P, hΦQ_nd⟩ :=
    exists_rat_hom1_nondeg D.d J α β hind hP_def ⟨D.Φ, D.Φ_injective, hP_Phi⟩
  have hnd : IsNonDegenerate D ΦQ := by
    rw [isNonDegenerate_iff]
    intro x₀ hx₀ w hw m n
    have hmem : (x₀, w) ∈ pairs :=
      Finset.mem_biUnion.mpr ⟨x₀, hx₀, Finset.mem_image.mpr ⟨w, hw, rfl⟩⟩
    have hj := hΦQ_nd (eP.symm ⟨(x₀, w), hmem⟩) m n
    simpa [α, β, Equiv.apply_symm_apply] using hj
  have hΦQ_eq : (hom1Equiv D.d ℝ).symm (fun i ↦ (ΦQ.1 (Pi.single i.succ 1) : ℝ)) =
      hom1RatToReal ΦQ :=
    Subtype.ext (LinearMap.ext fun v ↦
      (hom1_ratCast_apply ΦQ v).trans (hom1RatToReal_apply ΦQ v).symm)
  rw [hΦQ_eq] at hΦQ_P
  exact exists_periodic_indicator_of_rat_hom1 D ΦQ
    (equidIndicatorCond_of_mem_Lambda_equid D hnd hΦQ_P.1)
    (slicedMemOmega_of_mem_Lambda'_wb D hnd hΦQ_P.2)

private lemma isLatticePeriodicSet_of_indicatorLp_mem {A : Set (ℤ × ℤ)}
    (h : indicatorLp (ℤ × ℤ) ℤ A ∈ periodicSubgroup (ℤ × ℤ) ℤ) :
    IsLatticePeriodicSet (ℤ × ℤ) A := by
  rw [mem_periodicSubgroup_iff, isLatticePeriodicFun_iff] at h
  rw [isLatticePeriodicSet_iff]
  obtain ⟨Γ, hΓ, hper⟩ := h
  refine ⟨Γ, hΓ, fun x γ hγ ↦ ?_⟩
  have heq := hper x γ hγ
  simp only [indicatorLp_apply] at heq
  by_cases h1 : x + γ ∈ A <;> by_cases h2 : x ∈ A <;> simp [h1, h2] at heq ⊢

/-- Specialization of Theorem 1.9 (`ptc_variants.tex:301`) to level-$k$ multi-tilings
$\mathbf{1}_F * \mathbf{1}_A = k$ in $\mathbb{Z}^2$ for any finite tile $F \subset \mathbb{Z}^2$
and $k \in \mathbb{N}$. -/
theorem planar_level_k_periodic_tiling
    (F : Finset (ℤ × ℤ)) (k : ℕ) {A : Set (ℤ × ℤ)}
    (hsol : ∀ x : ℤ × ℤ, ∑ y ∈ F, A.indicator (1 : ℤ × ℤ → ℤ) (x - y) = (k : ℤ)) :
    ∃ A' : Set (ℤ × ℤ),
      IsLatticePeriodicSet (ℤ × ℤ) A' ∧
      ∀ x : ℤ × ℤ, ∑ y ∈ F, A'.indicator (1 : ℤ × ℤ → ℤ) (x - y) = (k : ℤ) := by
  classical
  let f : (ℤ × ℤ) →₀ ℤ := Finsupp.indicator F fun _ _ ↦ (1 : ℤ)
  let g : BoundedFun (ℤ × ℤ) ℤ := mkBoundedFun (fun _ ↦ (k : ℤ)) (k : ℝ) (fun _ ↦ by simp)
  have hfsupp : f.support = F := by ext y; simp [f, Finsupp.indicator_apply]
  have hg_per : g ∈ periodicSubgroup (ℤ × ℤ) ℤ := by
    rw [mem_periodicSubgroup_iff, isLatticePeriodicFun_iff]
    exact ⟨⊤, inferInstance, fun x γ _ ↦ by rw [mkBoundedFun_apply, mkBoundedFun_apply]⟩
  have hconv_eq : ∀ B : Set (ℤ × ℤ), convLp f (indicatorLp (ℤ × ℤ) ℤ B) = g ↔
      ∀ x : ℤ × ℤ, ∑ y ∈ F, B.indicator (1 : ℤ × ℤ → ℤ) (x - y) = (k : ℤ) := fun B ↦ by
    have hone : (1 : ℤ × ℤ → ℤ) = fun _ ↦ 1 := rfl
    constructor
    · intro h x
      have hx := congrArg (fun φ : BoundedFun (ℤ × ℤ) ℤ ↦ φ x) h
      simp only [convLp_apply, g, mkBoundedFun_apply, hfsupp] at hx
      rw [← hx]; refine Finset.sum_congr rfl fun y hy ↦ ?_
      simp [f, Finsupp.indicator_apply, hy, indicatorLp_apply, hone]
    · intro h; ext x
      simp only [convLp_apply, g, mkBoundedFun_apply, hfsupp]
      rw [← h x]; refine Finset.sum_congr rfl fun y hy ↦ ?_
      simp [f, Finsupp.indicator_apply, hy, indicatorLp_apply, hone]
  obtain ⟨A', hA'_per, hA'_sol⟩ :=
    planar_indicator_periodic_tiling f hg_per ((hconv_eq A).mpr hsol)
  exact ⟨A', isLatticePeriodicSet_of_indicatorLp_mem hA'_per, (hconv_eq A').mp hA'_sol⟩

/-- Corollary 1.10 (`\label{cor:decidability-3}`, `ptc_variants.tex:305-307`): multi-tilings in
$\mathbb{Z}^2$ are decidable. Combined with `AddCommGroup.exists_planarConvolutionInput_eq`,
this provides a halting decision procedure for every finitely supported
$f : \mathbb{Z}^2 \to_0 \mathbb{Z}$ and lattice-periodic $g : \mathbb{Z}^2 \to \mathbb{Z}$. -/
theorem planar_indicator_tiling_decidable :
    ComputablePred fun inp : AddCommGroup.PlanarConvolutionInput ↦
      AddCommGroup.HasPlanarIndicatorConvEq inp.evalFinsupp inp.evalPeriodic := by
  refine AddCommGroup.computablePred_exists_indicator_conv_eq_of_forall_periodic fun inp h ↦ ?_
  classical
  obtain ⟨A, hA⟩ := AddCommGroup.hasPlanarIndicatorConvEq_iff.mp h
  have hg_per_fn : IsLatticePeriodicFun (ℤ × ℤ) inp.evalPeriodic :=
    inp.isLatticePeriodicFun_evalPeriodic
  have hg_bd : ∃ C : ℝ, ∀ x : ℤ × ℤ, ‖inp.evalPeriodic x‖ ≤ C := by
    let B : Finset (ℤ × ℤ) :=
      Finset.Ico (0 : ℤ) (inp.q : ℤ) ×ˢ Finset.Ico (0 : ℤ) (inp.q : ℤ)
    refine ⟨∑ z ∈ B, ‖inp.evalPeriodic z‖, fun x ↦ ?_⟩
    have hq_pos : (0 : ℤ) < (inp.q : ℤ) := by exact_mod_cast inp.q.pos
    let z : ℤ × ℤ := (x.1 % (inp.q : ℤ), x.2 % (inp.q : ℤ))
    have hz_mem : z ∈ B := Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hq_pos.ne', Int.emod_lt_of_pos _ hq_pos⟩,
       Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hq_pos.ne', Int.emod_lt_of_pos _ hq_pos⟩⟩
    have hzx : inp.evalPeriodic x = inp.evalPeriodic z := by
      have hx_eq : x = z + (inp.q : ℤ) • (x.1 / (inp.q : ℤ), x.2 / (inp.q : ℤ)) := by
        ext <;> simp only [z, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] <;> exact (Int.emod_add_mul_ediv _ _).symm
      rw [hx_eq, inp.evalPeriodic_add_zsmul]
    rw [hzx]
    exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hz_mem
  obtain ⟨C, hC⟩ := hg_bd
  let g : BoundedFun (ℤ × ℤ) ℤ := mkBoundedFun inp.evalPeriodic C hC
  have hg_mem : g ∈ periodicSubgroup (ℤ × ℤ) ℤ := by
    rw [mem_periodicSubgroup_iff]
    simpa [g, mkBoundedFun_apply] using hg_per_fn
  have hone : (1 : ℤ × ℤ → ℤ) = fun _ ↦ 1 := rfl
  have hsol : convLp inp.evalFinsupp (indicatorLp (ℤ × ℤ) ℤ A) = g := by
    ext x
    simpa [convLp_apply, g, mkBoundedFun_apply, indicatorLp_apply, hone] using hA x
  obtain ⟨A', hA'_per, hA'_sol⟩ := planar_indicator_periodic_tiling inp.evalFinsupp hg_mem hsol
  rw [AddCommGroup.hasPeriodicPlanarIndicatorConvEq_iff]
  refine ⟨A', isLatticePeriodicSet_of_indicatorLp_mem hA'_per, fun x ↦ ?_⟩
  have hx := congrArg (fun φ : BoundedFun (ℤ × ℤ) ℤ ↦ φ x) hA'_sol
  simpa [convLp_apply, g, mkBoundedFun_apply, indicatorLp_apply, hone] using hx

/-- Open Question 1.11 (`ptc_variants.tex:311`): canonical decidability question for bounded integer
solutions to $f * a = g$ in $\mathbb{Z}^2$, exported from `PaperLib`. -/
abbrev PlanarBoundedIntConvDecidableQuestion : Prop :=
  AddCommGroup.PlanarBoundedIntConvDecidableConjecture

/-- Open Question 1.12 (`ptc_variants.tex:318`): canonical higher-dimensional integer-valued
periodic tiling question in $\mathbb{Z}^d$, exported from `PaperLib`. -/
abbrev HighDimIntegerPeriodicTilingQuestion (d : ℕ) : Prop :=
  AddCommGroup.IntegerPeriodicTilingConjectureFor (Fin d → ℤ)

/-! ### 6. Counterexamples to Section 9.3–9.4 Formalization Notes -/

/-- Counterexample to the $(\mathbb{R}/\mathbb{Z})^{d+1}$ density claim in
`ptc_variants.tex:1213-1215, 1256-1260`: for every $\Phi \in \mathrm{Hom}_1(\mathbb{Q}^{d+1},
\mathbb{R})$ and $y \in \mathbb{Z}$, the $0$-th coordinate $y \Phi(e_0) = y$ is an integer, so its
fractional part is identically $0$ and never equals $1/2$. -/
theorem sec9_4_torus_zero_coord_counterexample {d : ℕ} (Φ : Hom1 d ℝ) (y : ℤ) :
    Int.fract ((y : ℝ) * Φ.1 (Pi.single 0 1)) = 0 ∧
      Int.fract ((y : ℝ) * Φ.1 (Pi.single 0 1)) ≠ (1 / 2 : ℝ) := by
  rw [Φ.2, mul_one, Int.fract_intCast]
  exact ⟨rfl, by norm_num⟩

/-- Counterexample to the stray $- x$ in the summation condition of `ptc_variants.tex:1167`:
for $q = 2$, $w = (1, 0)$, $a = b = h = 0$, $x = (1, 0)$, and $x_0 = (0, 0)$,
$(a - h) w + b w^* \in x_0 + q\mathbb{Z}^2$ whereas
$(a - h) w + b w^* - x \notin x_0 + q\mathbb{Z}^2$. -/
theorem sec9_3_stray_sub_x_counterexample :
    let q : ℕ := 2
    let w : ℤ × ℤ := (1, 0)
    let x : ℤ × ℤ := (1, 0)
    let x₀ : ℤ × ℤ := (0, 0)
    ((0 - 0 : ℤ) • w + (0 : ℤ) • dualVec w) ∈ planarCoset q x₀ ∧
      ((0 - 0 : ℤ) • w + (0 : ℤ) • dualVec w - x) ∉ planarCoset q x₀ := by
  refine ⟨mem_planarCoset_iff.mpr ⟨(0, 0), by ext <;> simp⟩, fun h ↦ ?_⟩
  obtain ⟨k, hk⟩ := mem_planarCoset_iff.mp h
  have h1 := congrArg Prod.fst hk
  simp only [sub_self, zero_smul, zero_add, zero_sub, Prod.fst_neg, Prod.fst_add,
    Prod.smul_fst, smul_eq_mul] at h1
  omega

end Papers.arxiv_2505_06757
