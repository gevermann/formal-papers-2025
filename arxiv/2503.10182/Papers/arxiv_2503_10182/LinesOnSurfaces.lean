module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Shkolnikov, Peter Petrov, "$PSL_2$
   tropicalization and lines on surfaces", arXiv:2503.10182, https://arxiv.org/abs/2503.10182.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10182.GenericWitnesses
public import Papers.arxiv_2503_10182.QuadricLines
public import Papers.arxiv_2503_10182.Surfaces
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Generic Surfaces of Degree $> 3$ and Absence of `VAL`-Contained Lines

This module formalizes Section 6 ("Lines on surfaces") of Shkolnikov–Petrov (`arXiv:2503.10182`),
combining the line classification of Section 4, the surface valuation bounds of Section 5, and the
universal resultant/discriminant nonvanishing of `GenericWitnesses` to prove **Theorem 5**:

- **Zariski-Open & Dense Genericity Locus** (`genericSurfaceCoeffs`, `coeffToPolys`,
  `isClosed_compl_genericSurfaceCoeffs`, `zariskiClosure_genericSurfaceCoeffs`,
  `genericSurfaceCoeffs_nonempty`): for every $n \ge 2$ and $\delta \in \{0, 1\}$ ($d = 2n + \delta
  > 3$), `genericSurfaceCoeffs n δ` is a nonempty Zariski-open, Zariski-dense subset of the
  coefficient space `CoeffIdx n δ → ℂ` on which every $f_j$ is homogeneous of degree $2j + \delta$
  and not divisible by $\det$.
- **Theorem 5** (`no_line_val_subset_evenSurface`, `no_line_val_subset_oddSurface`,
  `no_line_val_subset_surface`, and `no_line_subset_surface`): for every $d > 3$, every generic
  coefficient tuple $c \in \mathrm{genericSurfaceCoeffs}(n, \delta)$, and every projective line
  $L \subset \mathbb{K}P^3$, $\mathrm{VAL}(L) \not\subseteq \mathrm{VAL}(S_d)$ (and hence
  $L \not\subseteq S_d$).
- **Joint Non-Vacuity** (`surfaceLocus_coeffToPolys_nonempty`, `exists_generic_surface_and_line`):
  every generic surface $S_d$ ($d > 3$) is nonempty and coexists with projective lines in
  $\mathbb{K}P^3$.
-/

namespace Papers.arxiv_2503_10182

open Matrix Polynomial
open scoped LinearAlgebra.Projectivization

public section

/-! ### Part 1: Zariski-Open, Dense Generic Surface Coefficient Locus -/

/-- The Zariski-open locus of generic coefficient tuples in `CoeffIdx n δ → ℂ` where the universal
discriminant polynomial `genericDiscPoly n δ` does not vanish. -/
@[expose] def genericSurfaceCoeffs (n δ : ℕ) : Set (CoeffIdx n δ → ℂ) :=
  { c | MvPolynomial.aeval c (genericDiscPoly n δ) ≠ 0 }

/-- Assemble the homogeneous defining polynomials $f_0, \dots, f_n$ on $\mathrm{Mat}_2(\mathbb{C})$
from a coefficient vector `c : CoeffIdx n δ → ℂ`. -/
noncomputable def coeffToPolys (n δ : ℕ) (c : CoeffIdx n δ → ℂ) (j : Fin (n + 1)) :
    MvPolynomial (Fin 2 × Fin 2) ℂ :=
  mkHomogPoly (2 * j.1 + δ) (fun α => c ⟨j, α⟩)

/-- The complement of `genericSurfaceCoeffs n δ` is Zariski-closed (hence `genericSurfaceCoeffs n δ`
is Zariski-open). -/
theorem isClosed_compl_genericSurfaceCoeffs (n δ : ℕ) :
    (MvPolynomial.zariskiClosure ℂ).IsClosed (genericSurfaceCoeffs n δ)ᶜ := by
  have heq : (genericSurfaceCoeffs n δ)ᶜ =
      MvPolynomial.zeroLocus ℂ (Ideal.span ({genericDiscPoly n δ} : Set _)) := by
    ext c
    rw [MvPolynomial.zeroLocus_span]
    change ¬ (MvPolynomial.aeval c (genericDiscPoly n δ) ≠ 0) ↔
      ∀ p ∈ ({genericDiscPoly n δ} : Set _), MvPolynomial.aeval c p = 0
    simp
  rw [heq]
  exact MvPolynomial.zariskiClosure_isClosed_zeroLocus _

/-- For every $n \ge 2$, `genericSurfaceCoeffs n δ` is Zariski-dense in `CoeffIdx n δ → ℂ`. -/
theorem zariskiClosure_genericSurfaceCoeffs (n δ : ℕ) (hn : 2 ≤ n) :
    MvPolynomial.zariskiClosure ℂ (genericSurfaceCoeffs n δ) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro x
  rw [MvPolynomial.mem_zariskiClosure_iff]
  intro p hp
  have hpD : p * genericDiscPoly n δ = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [map_zero, ← MvPolynomial.coe_aeval_eq_eval]
    change MvPolynomial.aeval y (p * genericDiscPoly n δ) = 0
    rw [map_mul]
    by_cases hy : y ∈ genericSurfaceCoeffs n δ
    · rw [hp y hy, zero_mul]
    · have hy0 : MvPolynomial.aeval y (genericDiscPoly n δ) = 0 := by
        change ¬ (MvPolynomial.aeval y (genericDiscPoly n δ) ≠ 0) at hy
        exact not_not.mp hy
      rw [hy0, mul_zero]
  have hp0 : p = 0 := (mul_eq_zero.mp hpD).resolve_right (genericDiscPoly_ne_zero n δ hn)
  simp [hp0]

/-- For every $n \ge 2$, `genericSurfaceCoeffs n δ` is nonempty. -/
theorem genericSurfaceCoeffs_nonempty (n δ : ℕ) (hn : 2 ≤ n) :
    (genericSurfaceCoeffs n δ).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro hemp
  have hcl := zariskiClosure_genericSurfaceCoeffs n δ hn
  rw [hemp, MvPolynomial.zariskiClosure_empty] at hcl
  exact Set.notMem_empty (0 : CoeffIdx n δ → ℂ) (hcl ▸ Set.mem_univ _)

/-- Each polynomial `coeffToPolys n δ c j` is homogeneous of degree `2 * j + δ`. -/
theorem isHomogeneous_coeffToPolys (n δ : ℕ) (c : CoeffIdx n δ → ℂ) (j : Fin (n + 1)) :
    (coeffToPolys n δ c j).IsHomogeneous (2 * j.1 + δ) :=
  isHomogeneous_mkHomogPoly (2 * j.1 + δ) (fun α => c ⟨j, α⟩)

/-- For every generic coefficient tuple `c ∈ genericSurfaceCoeffs n δ`, none of the polynomials
`coeffToPolys n δ c j` is divisible by `detPoly`. -/
theorem not_detPoly_dvd_coeffToPolys {n δ : ℕ} {c : CoeffIdx n δ → ℂ}
    (hc : c ∈ genericSurfaceCoeffs n δ) (j : Fin (n + 1)) :
    ¬ (detPoly ∣ coeffToPolys n δ c j) := by
  unfold coeffToPolys
  apply not_detPoly_dvd_of_pullbackBihomog_ne_zero
  have hgen := (aeval_genericDiscPoly_ne_zero_implies_isGeneric n δ hc).1
  cases j using Fin.cases with
  | zero =>
    intro h0
    exact hgen.1 (congrFun (congrFun h0 0) 0)
  | succ k =>
    have hdisc : binFormDisc ((2 * k.succ.1 + δ) * (2 * (2 * k.succ.1 + δ) - 2))
        (bihomogVDisc (pullbackBihomog (2 * k.succ.1 + δ) (fun α => c ⟨k.succ, α⟩))) ≠ 0 :=
      hgen.2.1 k
    have hfib := (card_roots_ge_sub_one_of_binFormDisc_bihomogVDisc_ne_zero
      (by lia) (by lia) _ hdisc 1 0 (by simp)).1
    intro h0
    apply hfib
    ext r
    rw [bihomogFiber_apply, h0]
    simp [binFormEval_def]

/-! ### Part 2: Cone-Piece Exclusion and Ruling-Fiber Root Lemmas -/

private def sigmaAll (n : ℕ) (f : Fin (n + 1) → MvPolynomial (Fin 2 × Fin 2) ℂ) :
    Set ConePoint :=
  sigmaInf (f ⟨n, Nat.lt_succ_self n⟩) ∪ sigmaRegOdd n f ∪
    sigmaCrit n f ∪ sigmaZero (f ⟨0, Nat.zero_lt_succ n⟩)

private theorem sigmaRegEven_subset_sigmaRegOdd (n : ℕ)
    (f : Fin (n + 1) → MvPolynomial (Fin 2 × Fin 2) ℂ) :
    sigmaRegEven n f ⊆ sigmaRegOdd n f := by
  rintro z (⟨j, h, s, _, hjn, hlo, hhi, hq, rfl⟩ | ⟨h, s, hgt, hq, rfl⟩)
  · exact Or.inl ⟨j, h, s, hjn, hlo, hhi, hq, rfl⟩
  · exact Or.inr ⟨h, s, hgt, hq, rfl⟩

private theorem base_mem_sigmaAll {n : ℕ} {f : Fin (n + 1) → MvPolynomial (Fin 2 × Fin 2) ℂ}
    {q : QuadricC} (h : ConePoint.base q ∈ sigmaAll n f) :
    q ∈ quadricCurve (f ⟨n, Nat.lt_succ_self n⟩) := by
  rcases h with (((⟨q', hq', heq⟩ | hreg) | hcrit) | ⟨_, _, heq⟩)
  · cases heq; exact hq'
  · rcases hreg with ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩ <;> cases heq
  · rcases hcrit with ⟨_, _, _, ⟨_, _, _, heq⟩ | ⟨_, _, _, heq⟩⟩ <;> cases heq
  · cases heq
private theorem cyl_int_mem_sigmaAll {n : ℕ} {f : Fin (n + 1) → MvPolynomial (Fin 2 × Fin 2) ℂ}
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {s : CircleBundle}
    (h : ConePoint.cyl ⟨(k : ℝ), Nat.cast_pos.mpr hk1⟩ s ∈ sigmaAll n f) :
    let f_prev := f ⟨k - 1, by lia⟩
    let f_curr := f ⟨k, by lia⟩
    (∃ q : QuadricC, q ∉ quadricCurve f_prev ∧ q ∉ quadricCurve f_curr ∧
      s = critSection f_prev f_curr q) ∨
    (circleBundleProj s ∈ quadricCurve f_prev ∧ circleBundleProj s ∈ quadricCurve f_curr) := by
  intro f_prev f_curr
  rcases h with (((⟨_, _, heq⟩ | hreg) | ⟨j, hj1, hjn, hcj⟩) | ⟨_, _, heq⟩)
  · cases heq
  · rcases hreg with ⟨j, h', s', _, hlo, hhi, _, heq⟩ | ⟨h', s', hgt, _, heq⟩
    · injection heq with hh _
      have hk_eq : h'.1 = (k : ℝ) := congrArg Subtype.val hh.symm
      rw [hk_eq] at hlo hhi
      have h1 : j.1 < k := Nat.cast_lt.mp hlo
      have h2 : k < j.1 + 1 := Nat.cast_lt.mp hhi
      lia
    · injection heq with hh _
      have hk_eq : h'.1 = (k : ℝ) := congrArg Subtype.val hh.symm
      rw [hk_eq] at hgt
      have h1 : n < k := Nat.cast_lt.mp hgt
      lia
  · rcases hcj with ⟨q, hnp, hnc, heq⟩ | ⟨s', hp, hc, heq⟩
    · injection heq with hh hs
      have hjk : k = j := Nat.cast_injective (congrArg Subtype.val hh)
      subst hjk
      exact Or.inl ⟨q, hnp, hnc, hs⟩
    · injection heq with hh hs
      have hjk : k = j := Nat.cast_injective (congrArg Subtype.val hh)
      subst hjk
      subst hs
      exact Or.inr ⟨hp, hc⟩
  · cases heq

private theorem cyl_int_gap_iff {n : ℕ} {f : Fin (n + 1) → MvPolynomial (Fin 2 × Fin 2) ℂ}
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {s : CircleBundle}
    (h : ConePoint.cyl ⟨(k : ℝ), Nat.cast_pos.mpr hk1⟩ s ∈ sigmaAll n f) :
    circleBundleProj s ∈ quadricCurve (f ⟨k - 1, by lia⟩) ↔
      circleBundleProj s ∈ quadricCurve (f ⟨k, by lia⟩) := by
  rcases cyl_int_mem_sigmaAll hk1 hkn h with ⟨q, hnp, hnc, hs⟩ | ⟨hp, hc⟩
  · rw [hs, circleBundleProj_critSection]
    exact ⟨fun h1 => (hnp h1).elim, fun h2 => (hnc h2).elim⟩
  · exact ⟨fun _ => hc, fun _ => hp⟩

private theorem mem_quadricCurve_adj_of_fiber_subset {n : ℕ}
    {f : Fin (n + 1) → MvPolynomial (Fin 2 × Fin 2) ℂ}
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {p : QuadricC}
    (hfib : ∀ s : CircleBundle, circleBundleProj s = p →
      ConePoint.cyl ⟨(k : ℝ), Nat.cast_pos.mpr hk1⟩ s ∈ sigmaAll n f) :
    p ∈ quadricCurve (f ⟨k - 1, by lia⟩) ∧ p ∈ quadricCurve (f ⟨k, by lia⟩) := by
  let B := p.1.rep
  have hB : B ≠ 0 := p.1.rep_ne_zero
  have hdet : B.det = 0 := (mem_quadric_iff p.1).mp p.2
  have hIB : Complex.I • B ≠ 0 := smul_ne_zero Complex.I_ne_zero hB
  have hIdet : (Complex.I • B).det = 0 := by
    rw [Matrix.det_smul, Fintype.card_fin, hdet, mul_zero]
  let s₁ := circleBundleMk B hB hdet
  let s₂ := circleBundleMk (Complex.I • B) hIB hIdet
  have hp₁ : circleBundleProj s₁ = p := by
    rw [circleBundleProj_mk]
    exact Subtype.ext (Projectivization.mk_rep p.1)
  have hp₂ : circleBundleProj s₂ = p := by
    rw [circleBundleProj_mk]
    apply Subtype.ext
    dsimp only []
    conv_rhs => rw [← Projectivization.mk_rep p.1]
    rw [Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 Complex.I Complex.I_ne_zero, rfl⟩
  have hs_ne : s₁ ≠ s₂ := fun heq => by
    obtain ⟨r, hr, hrB⟩ := (circleBundleMk_eq_iff hB hdet hIB hIdet).mp heq
    have hex : ∃ i₀ j₀ : Fin 2, B i₀ j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hB (Matrix.ext fun i j => hall i j)
    rcases hex with ⟨i₀, j₀, hij⟩
    have hent := congrFun (congrFun hrB i₀) j₀
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, ← mul_assoc] at hent
    have hmul : (r : ℂ) * Complex.I = 1 :=
      mul_right_cancel₀ hij (hent.trans (one_mul _).symm)
    have him := congrArg Complex.im hmul
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, zero_mul, add_zero, Complex.one_im] at him
    exact hr him
  rcases cyl_int_mem_sigmaAll hk1 hkn (hfib s₁ hp₁) with ⟨q₁, _, _, hs₁_eq⟩ | ⟨h1, h2⟩
  · rcases cyl_int_mem_sigmaAll hk1 hkn (hfib s₂ hp₂) with ⟨q₂, _, _, hs₂_eq⟩ | ⟨h1, h2⟩
    · have hq₁ : q₁ = p := by
        rw [← hp₁, hs₁_eq, circleBundleProj_critSection]
      have hq₂ : q₂ = p := by
        rw [← hp₂, hs₂_eq, circleBundleProj_critSection]
      subst hq₁
      subst hq₂
      exact (hs_ne (hs₁_eq.trans hs₂_eq.symm)).elim
    · rw [← hp₂]; exact ⟨h1, h2⟩
  · rw [← hp₁]; exact ⟨h1, h2⟩

private theorem cyl_open_pred_mem_sigmaAll {n : ℕ} (hn : 2 ≤ n)
    {f : Fin (n + 1) → MvPolynomial (Fin 2 × Fin 2) ℂ}
    {r : ℚ} (hr : 0 < r) (hlo : ((n - 1 : ℕ) : ℚ) < r) (hhi : r < (n : ℚ))
    {s : CircleBundle}
    (h : ConePoint.cyl ⟨(r : ℝ), Rat.cast_pos.mpr hr⟩ s ∈ sigmaAll n f) :
    circleBundleProj s ∈ quadricCurve (f ⟨n - 1, by lia⟩) := by
  have hloR : ((n - 1 : ℕ) : ℝ) < (r : ℝ) := by exact_mod_cast hlo
  have hhiR : (r : ℝ) < (n : ℝ) := by exact_mod_cast hhi
  rcases h with (((⟨_, _, heq⟩ | hreg) | ⟨j, _, _, hcj⟩) | ⟨_, _, heq⟩)
  · cases heq
  · rcases hreg with ⟨j, h', s', _, hjlo, hjhi, hq, heq⟩ | ⟨h', s', hgt, _, heq⟩
    · injection heq with hh hs
      subst hs
      have hr_eq : h'.1 = (r : ℝ) := congrArg Subtype.val hh.symm
      rw [hr_eq] at hjlo hjhi
      have h1 : j.1 < n := Nat.cast_lt.mp (hjlo.trans hhiR)
      have h2 : n - 1 < j.1 + 1 := Nat.cast_lt.mp (hloR.trans hjhi)
      have hj_eq : j = ⟨n - 1, by lia⟩ := Fin.ext (by lia)
      rwa [← hj_eq]
    · injection heq with hh _
      have hr_eq : h'.1 = (r : ℝ) := congrArg Subtype.val hh.symm
      linarith
  · exfalso
    have hj_eq : (r : ℝ) = (j : ℝ) := by
      rcases hcj with ⟨_, _, _, heq⟩ | ⟨_, _, _, heq⟩ <;>
        exact congrArg Subtype.val (ConePoint.cyl.inj heq).1
    rw [hj_eq] at hloR hhiR
    have h1 : n - 1 < j := Nat.cast_lt.mp hloR
    have h2 : j < n := Nat.cast_lt.mp hhiR
    lia
  · cases heq

private theorem cyl_open_gt_mem_sigmaAll {n : ℕ}
    {f : Fin (n + 1) → MvPolynomial (Fin 2 × Fin 2) ℂ}
    {r : ℚ} (hr : 0 < r) (hgt : (n : ℚ) < r) {s : CircleBundle}
    (h : ConePoint.cyl ⟨(r : ℝ), Rat.cast_pos.mpr hr⟩ s ∈ sigmaAll n f) :
    circleBundleProj s ∈ quadricCurve (f ⟨n, Nat.lt_succ_self n⟩) := by
  have hgtR : (n : ℝ) < (r : ℝ) := by exact_mod_cast hgt
  rcases h with (((⟨_, _, heq⟩ | hreg) | ⟨j, _, hjn, hcj⟩) | ⟨_, _, heq⟩)
  · cases heq
  · rcases hreg with ⟨j, h', s', hjn1, _, hjhi, _, heq⟩ | ⟨h', s', _, hq, heq⟩
    · injection heq with hh _
      have hr_eq : h'.1 = (r : ℝ) := congrArg Subtype.val hh.symm
      rw [hr_eq] at hjhi
      have h1 : n < j.1 + 1 := Nat.cast_lt.mp (hgtR.trans hjhi)
      lia
    · injection heq with _ hs
      subst hs
      exact hq
  · exfalso
    have hj_eq : (r : ℝ) = (j : ℝ) := by
      rcases hcj with ⟨_, _, _, heq⟩ | ⟨_, _, _, heq⟩ <;>
        exact congrArg Subtype.val (ConePoint.cyl.inj heq).1
    rw [hj_eq] at hgtR
    have h1 : n < j := Nat.cast_lt.mp hgtR
    lia
  · cases heq

private theorem binForm_ne_zero_not_cofinite2 {m : ℕ} {H : Fin (m + 1) → ℂ} (hH : H ≠ 0)
    (w₁ w₂ : ℙ ℂ (Fin 2 → ℂ)) :
    ¬ (∀ w : ℙ ℂ (Fin 2 → ℂ), w ≠ w₁ → w ≠ w₂ → w ∈ binFormRoots H) := by
  classical
  intro hall
  have hp0 : toPoly H ≠ 0 := mt (toPoly_eq_zero_iff H).mp hH
  let wt : ℕ → ℙ ℂ (Fin 2 → ℂ) := fun k =>
    Projectivization.mk ℂ ![(k : ℂ), 1] (fun h => one_ne_zero (congrFun h 1))
  have hwt_inj : Function.Injective wt := fun a b hab => by
    rw [Projectivization.mk_eq_mk_iff] at hab
    obtain ⟨c, hc⟩ := hab
    have hc1 : (c : ℂ) = 1 := by
      simpa [Units.smul_def, Pi.smul_apply, smul_eq_mul] using congrFun hc 1
    have hc0 : (b : ℂ) = (a : ℂ) := by
      simpa [Units.smul_def, Pi.smul_apply, smul_eq_mul, hc1] using congrFun hc 0
    exact Nat.cast_injective hc0.symm
  let U := Finset.range (m + 3)
  let S := U.filter fun k => wt k ≠ w₁ ∧ wt k ≠ w₂
  let E₁ := U.filter fun k => wt k = w₁
  let E₂ := U.filter fun k => wt k = w₂
  have hE₁ : E₁.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
    hwt_inj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have hE₂ : E₂.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
    hwt_inj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have hU_sub : U ⊆ S ∪ E₁ ∪ E₂ := fun k hk => by
    by_cases h1 : wt k = w₁
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, h1⟩))
    · by_cases h2 : wt k = w₂
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, h2⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, h1, h2⟩))
  have hU_card : m + 3 ≤ S.card + 2 := by
    have h1 := (Finset.card_le_card hU_sub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le S E₁
    rw [Finset.card_range] at h1
    lia
  let Sc : Finset ℂ := S.image (Nat.cast : ℕ → ℂ)
  have hSc_card : Sc.card = S.card := Finset.card_image_of_injective _ Nat.cast_injective
  have hSc_sub : Sc ⊆ (toPoly H).roots.toFinset := fun z hz => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨_, hk1, hk2⟩ := Finset.mem_filter.mp hk
    have hmem := hall (wt k) hk1 hk2
    have hv0 : (![(k : ℂ), 1] : Fin 2 → ℂ) 0 = (k : ℂ) := rfl
    have hv1 : (![(k : ℂ), 1] : Fin 2 → ℂ) 1 = 1 := rfl
    rw [binFormEval_mk_eq_zero_iff, hv0, hv1, binFormEval_one] at hmem
    exact Multiset.mem_toFinset.mpr ((mem_roots hp0).mpr hmem)
  have hSc_le : Sc.card ≤ m :=
    (((Finset.card_le_card hSc_sub).trans (Multiset.toFinset_card_le _)).trans
      (Polynomial.card_roots' _)).trans (natDegree_toPoly_le H)
  lia
private theorem vec2_or_ne_zero {v : Fin 2 → ℂ} (hv : v ≠ 0) : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
  by_contra h
  push Not at h
  exact hv (by ext i; fin_cases i <;> simp [h.1, h.2])

private theorem vec2_pair_ne_zero {v : Fin 2 → ℂ} (hv : v ≠ 0) : (v 0, v 1) ≠ (0, 0) := by
  intro h
  rcases vec2_or_ne_zero hv with h0 | h1
  · exact h0 (Prod.mk.inj h).1
  · exact h1 (Prod.mk.inj h).2

private theorem segreEquiv_mem_quadricCurve_ruling1_iff (n δ : ℕ) (c : CoeffIdx n δ → ℂ)
    (j : Fin (n + 1)) (u w : ℙ ℂ (Fin 2 → ℂ)) :
    segreEquiv (u, w) ∈ quadricCurve (coeffToPolys n δ c j) ↔
      w ∈ binFormRoots
        (bihomogFiber (pullbackBihomog (2 * j.1 + δ) (fun α => c ⟨j, α⟩))
          (u.rep 0) (u.rep 1)) := by
  change evalMat (segreEquiv (u, w)).1.rep (coeffToPolys n δ c j) = 0 ↔ _
  conv_lhs => rw [← Projectivization.mk_rep u, ← Projectivization.mk_rep w]
  rw [evalMat_segreEquiv_eq_zero_iff (isHomogeneous_coeffToPolys n δ c j)
    u.rep_ne_zero w.rep_ne_zero]
  unfold coeffToPolys
  rw [evalMat_outerProd_eq_binFormEval_ruling1, mem_binFormRoots]
  have hfib : (fun r => binFormEval
      (transposeBihomog (pullbackBihomog (2 * j.1 + δ) (fun α => c ⟨j, α⟩)) r)
      (u.rep 0) (u.rep 1)) =
      bihomogFiber (pullbackBihomog (2 * j.1 + δ) (fun α => c ⟨j, α⟩))
        (u.rep 0) (u.rep 1) := by
    ext r; rw [bihomogFiber_apply]; congr 1; ext i; simp
  rw [hfib]

private theorem segreEquiv_mem_quadricCurve_ruling2_iff (n δ : ℕ) (c : CoeffIdx n δ → ℂ)
    (j : Fin (n + 1)) (w v : ℙ ℂ (Fin 2 → ℂ)) :
    segreEquiv (w, v) ∈ quadricCurve (coeffToPolys n δ c j) ↔
      w ∈ binFormRoots
        (bihomogFiber (transposeBihomog (pullbackBihomog (2 * j.1 + δ) (fun α => c ⟨j, α⟩)))
          (v.rep 0) (v.rep 1)) := by
  change evalMat (segreEquiv (w, v)).1.rep (coeffToPolys n δ c j) = 0 ↔ _
  conv_lhs => rw [← Projectivization.mk_rep w, ← Projectivization.mk_rep v]
  rw [evalMat_segreEquiv_eq_zero_iff (isHomogeneous_coeffToPolys n δ c j)
    w.rep_ne_zero v.rep_ne_zero]
  unfold coeffToPolys
  rw [evalMat_outerProd_eq_binFormEval_ruling2, mem_binFormRoots]
  have hfib : (fun i => binFormEval
      (pullbackBihomog (2 * j.1 + δ) (fun α => c ⟨j, α⟩) i)
      (v.rep 0) (v.rep 1)) =
      bihomogFiber (transposeBihomog (pullbackBihomog (2 * j.1 + δ) (fun α => c ⟨j, α⟩)))
        (v.rep 0) (v.rep 1) := by
    ext i; rw [bihomogFiber_apply]; congr 1; ext r; simp
  rw [hfib]

private theorem binFormEval_deg_zero {d : ℕ} (hd : d = 0) {H : Fin (d + 1) → ℂ} (v₀ v₁ : ℂ) :
    binFormEval H v₀ v₁ = H 0 := by
  subst hd
  rw [binFormEval_def, Fin.sum_univ_one]
  simp

private theorem no_triple_point_on_quadric {n δ : ℕ} (hn : 2 ≤ n)
    {c : CoeffIdx n δ → ℂ} (hc : c ∈ genericSurfaceCoeffs n δ) {p : QuadricC}
    (hp0 : p ∈ quadricCurve (coeffToPolys n δ c ⟨n - 2, by lia⟩))
    (hp1 : p ∈ quadricCurve (coeffToPolys n δ c ⟨n - 1, by lia⟩))
    (hp2 : p ∈ quadricCurve (coeffToPolys n δ c ⟨n, Nat.lt_succ_self n⟩)) :
    False := by
  have hG := (aeval_genericDiscPoly_ne_zero_implies_isGeneric n δ hc).1
  let uv := segreEquiv.symm p
  have hp_eq : segreEquiv (uv.1, uv.2) = p := segreEquiv.apply_symm_apply p
  rw [← hp_eq, segreEquiv_mem_quadricCurve_ruling1_iff, mem_binFormRoots] at hp0 hp1 hp2
  let G := fun j => pullbackBihomog (2 * j.1 + δ) (fun α => c ⟨j, α⟩)
  let j₀ : Fin (n + 1) := ⟨n - 2, by lia⟩
  let j₁ : Fin (n + 1) := ⟨n - 1, by lia⟩
  let j₂ : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have hu_or := vec2_or_ne_zero uv.1.rep_ne_zero
  have hv_or := vec2_or_ne_zero uv.2.rep_ne_zero
  by_cases hm₀ : 1 ≤ 2 * j₀.1 + δ
  · have hres := (hG.2.2.2.2.2 hm₀).1
    have h02_z : binFormEval (bihomogVRes (G j₀) (G j₂)) (uv.1.rep 0) (uv.1.rep 1) = 0 := by
      rw [binFormEval_bihomogVRes]
      by_contra hne
      exact binFormRes_ne_zero_implies_no_common_root (Or.inl (by lia)) _ _ hne
        (uv.2.rep 0) (uv.2.rep 1) hv_or ⟨hp0, hp2⟩
    have h12_z : binFormEval (bihomogVRes (G j₁) (G j₂)) (uv.1.rep 0) (uv.1.rep 1) = 0 := by
      rw [binFormEval_bihomogVRes]
      by_contra hne
      exact binFormRes_ne_zero_implies_no_common_root (Or.inl (by dsimp [j₁]; lia)) _ _ hne
        (uv.2.rep 0) (uv.2.rep 1) hv_or ⟨hp1, hp2⟩
    have hd02 : (2 * j₀.1 + δ) * (2 * j₂.1 + δ) + (2 * j₂.1 + δ) * (2 * j₀.1 + δ) ≠ 0 := by
      have : 1 ≤ (2 * j₀.1 + δ) * (2 * j₂.1 + δ) := Nat.mul_pos hm₀ (by dsimp [j₂]; lia)
      lia
    exact binFormRes_ne_zero_implies_no_common_root (Or.inl hd02) _ _ hres
      (uv.1.rep 0) (uv.1.rep 1) hu_or ⟨h02_z, h12_z⟩
  · have hj₀_eq : j₀ = 0 := Fin.ext (by dsimp [j₀] at hm₀ ⊢; lia)
    have hδ0 : δ = 0 := by dsimp [j₀] at hm₀; lia
    have hp0' : binFormEval (bihomogFiber (G j₀) (uv.1.rep 0) (uv.1.rep 1))
        (uv.2.rep 0) (uv.2.rep 1) = 0 := hp0
    subst hδ0
    rw [hj₀_eq, binFormEval_deg_zero (by simp), bihomogFiber_apply,
      binFormEval_deg_zero (by simp)] at hp0'
    exact hG.1 hp0'

private theorem oriented_not_cofinite2 {n δ : ℕ}
    {G : (j : Fin (n + 1)) → Fin (2 * j.1 + δ + 1) → Fin (2 * j.1 + δ + 1) → ℂ}
    (hG : IsGenericOrientedTuple n δ G) {u : Fin 2 → ℂ} (hu : u ≠ 0)
    (k : Fin n) (w₁ w₂ : ℙ ℂ (Fin 2 → ℂ)) :
    ¬ (∀ w : ℙ ℂ (Fin 2 → ℂ), w ≠ w₁ → w ≠ w₂ →
      w ∈ binFormRoots (bihomogFiber (G k.succ) (u 0) (u 1))) := by
  have hfib_ne := (card_roots_ge_sub_one_of_binFormDisc_bihomogVDisc_ne_zero
    (by lia) (by lia) (G k.succ) (hG.2.1 k) (u 0) (u 1) (vec2_pair_ne_zero hu)).1
  exact binForm_ne_zero_not_cofinite2 hfib_ne w₁ w₂

private theorem oriented_r_eq_n_contradiction {n δ : ℕ} (hn : 2 ≤ n)
    {G : (j : Fin (n + 1)) → Fin (2 * j.1 + δ + 1) → Fin (2 * j.1 + δ + 1) → ℂ}
    (hG : IsGenericOrientedTuple n δ G) {u : Fin 2 → ℂ} (hu : u ≠ 0)
    (w₁ w₂ : ℙ ℂ (Fin 2 → ℂ)) :
    let j₁ : Fin (n + 1) := ⟨n - 1, by lia⟩
    let j₂ : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    ¬ (∀ w : ℙ ℂ (Fin 2 → ℂ), w ≠ w₁ → w ≠ w₂ →
      (w ∈ binFormRoots (bihomogFiber (G j₁) (u 0) (u 1)) ↔
        w ∈ binFormRoots (bihomogFiber (G j₂) (u 0) (u 1)))) := by
  intro j₁ j₂ hgap
  set R₁ := binFormRoots (bihomogFiber (G j₁) (u 0) (u 1))
  set R₂ := binFormRoots (bihomogFiber (G j₂) (u 0) (u 1))
  have hsub : R₂ ⊆ insert w₁ (insert w₂ (R₁ ∩ R₂)) := fun w hw2 => by
    rcases eq_or_ne w w₁ with rfl | hw1_eq
    · exact Set.mem_insert w _
    · rcases eq_or_ne w w₂ with rfl | hw2_eq
      · exact Set.mem_insert_of_mem w₁ (Set.mem_insert w _)
      · exact Set.mem_insert_of_mem w₁
          (Set.mem_insert_of_mem w₂ ⟨(hgap w hw1_eq hw2_eq).mpr hw2, hw2⟩)
  have hk₂ : (⟨n - 1, by lia⟩ : Fin n).succ = j₂ := Fin.ext (by dsimp [j₂]; lia)
  have hd₂ : binFormDisc ((2 * j₂.1 + δ) * (2 * (2 * j₂.1 + δ) - 2)) (bihomogVDisc (G j₂)) ≠ 0 :=
    hk₂ ▸ hG.2.1 ⟨n - 1, by lia⟩
  have hR₂_ge : 2 * j₂.1 + δ - 1 ≤ R₂.ncard :=
    (card_roots_ge_sub_one_of_binFormDisc_bihomogVDisc_ne_zero
      (by dsimp [j₂]; lia) (by dsimp [j₂]; lia) (G j₂) hd₂
      (u 0) (u 1) (vec2_pair_ne_zero hu)).2
  have hR₂_fin : R₂.Finite := Set.finite_of_ncard_pos (by dsimp [j₂] at hR₂_ge; lia)
  have hsup_fin : (insert w₁ (insert w₂ (R₁ ∩ R₂))).Finite :=
    ((hR₂_fin.subset Set.inter_subset_right).insert w₂).insert w₁
  have hle_sup : R₂.ncard ≤ (R₁ ∩ R₂).ncard + 2 := by
    have h1 := Set.ncard_le_ncard hsub hsup_fin
    have h2 := Set.ncard_insert_le w₁ (insert w₂ (R₁ ∩ R₂))
    have h3 := Set.ncard_insert_le w₂ (R₁ ∩ R₂)
    lia
  by_cases hvres : binFormEval (bihomogVRes (G j₁) (G j₂)) (u 0) (u 1) = 0
  · have hdj₂ : (2 * j₂.1 + δ) * (2 * (2 * j₂.1 + δ) - 2) ≠ 0 :=
      (Nat.mul_pos (by dsimp [j₂]; lia) (by dsimp [j₂]; lia)).ne'
    have hno4 := binFormRes_ne_zero_implies_no_common_root
      (Or.inl hdj₂) _ _ hG.2.2.2.1 (u 0) (u 1) (vec2_or_ne_zero hu)
    have hdisc_fib : binFormDisc (2 * j₂.1 + δ) (bihomogFiber (G j₂) (u 0) (u 1)) ≠ 0 := by
      rw [← binFormEval_bihomogVDisc]
      exact fun hd0 => hno4 ⟨hd0, hvres⟩
    have hR₂_eq : R₂.ncard = 2 * j₂.1 + δ :=
      card_binFormRoots_eq_of_binFormDisc_ne_zero (by dsimp [j₂]; lia) _ hdisc_fib
    have h12_le : (R₁ ∩ R₂).ncard ≤ 1 :=
      card_common_roots_le_one_of_binFormDisc_bihomogVRes_ne_zero
        (by dsimp [j₁]; lia) (by dsimp [j₁]; lia) (by dsimp [j₂]; lia) (by dsimp [j₂]; lia)
        (G j₁) (G j₂) hG.2.2.1 (u 0) (u 1) (vec2_pair_ne_zero hu)
    dsimp [j₂] at hR₂_eq
    lia
  · rw [binFormEval_bihomogVRes] at hvres
    have hemp : R₁ ∩ R₂ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w ⟨hw1, hw2⟩ =>
      binFormRes_ne_zero_implies_no_common_root (Or.inl (by dsimp [j₁]; lia)) _ _ hvres
        (w.rep 0) (w.rep 1) (vec2_or_ne_zero w.rep_ne_zero)
        ⟨(mem_binFormRoots _ w).mp hw1, (mem_binFormRoots _ w).mp hw2⟩
    rw [hemp, Set.ncard_empty] at hle_sup
    dsimp [j₂] at hR₂_ge
    lia
private theorem oriented_r_eq_pred_secant_contradiction {n δ : ℕ} (hn : 2 ≤ n)
    {G : (j : Fin (n + 1)) → Fin (2 * j.1 + δ + 1) → Fin (2 * j.1 + δ + 1) → ℂ}
    (hG : IsGenericOrientedTuple n δ G) {u : Fin 2 → ℂ} (hu : u ≠ 0)
    {w₁ w₂ : ℙ ℂ (Fin 2 → ℂ)} (hw_ne : w₁ ≠ w₂) :
    let j₁ : Fin (n + 1) := ⟨n - 1, by lia⟩
    let j₂ : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    ¬ (w₁ ∈ binFormRoots (bihomogFiber (G j₁) (u 0) (u 1)) ∧
        w₁ ∈ binFormRoots (bihomogFiber (G j₂) (u 0) (u 1)) ∧
        w₂ ∈ binFormRoots (bihomogFiber (G j₁) (u 0) (u 1)) ∧
        w₂ ∈ binFormRoots (bihomogFiber (G j₂) (u 0) (u 1))) := by
  intro j₁ j₂ ⟨h11, h12, h21, h22⟩
  set R₁ := binFormRoots (bihomogFiber (G j₁) (u 0) (u 1))
  set R₂ := binFormRoots (bihomogFiber (G j₂) (u 0) (u 1))
  have hk₂ : (⟨n - 1, by lia⟩ : Fin n).succ = j₂ := Fin.ext (by dsimp [j₂]; lia)
  have hd₂ : binFormDisc ((2 * j₂.1 + δ) * (2 * (2 * j₂.1 + δ) - 2)) (bihomogVDisc (G j₂)) ≠ 0 :=
    hk₂ ▸ hG.2.1 ⟨n - 1, by lia⟩
  have hR₂_ge := (card_roots_ge_sub_one_of_binFormDisc_bihomogVDisc_ne_zero
    (by dsimp [j₂]; lia) (by dsimp [j₂]; lia) (G j₂) hd₂ (u 0) (u 1) (vec2_pair_ne_zero hu)).2
  have hR₂_fin : R₂.Finite := Set.finite_of_ncard_pos (by dsimp [j₂] at hR₂_ge; lia)
  have h12_fin : (R₁ ∩ R₂).Finite := hR₂_fin.subset Set.inter_subset_right
  have hpair_sub : ({w₁, w₂} : Set (ℙ ℂ (Fin 2 → ℂ))) ⊆ R₁ ∩ R₂ := fun w hw => by
    rcases Set.mem_insert_iff.mp hw with rfl | hw2
    · exact ⟨h11, h12⟩
    · rw [Set.mem_singleton_iff.mp hw2]; exact ⟨h21, h22⟩
  have hge2 : 2 ≤ (R₁ ∩ R₂).ncard :=
    calc 2 = ({w₁, w₂} : Set (ℙ ℂ (Fin 2 → ℂ))).ncard := (Set.ncard_pair hw_ne).symm
      _ ≤ (R₁ ∩ R₂).ncard := Set.ncard_le_ncard hpair_sub h12_fin
  have hle1 : (R₁ ∩ R₂).ncard ≤ 1 :=
    card_common_roots_le_one_of_binFormDisc_bihomogVRes_ne_zero
      (by dsimp [j₁]; lia) (by dsimp [j₁]; lia) (by dsimp [j₂]; lia) (by dsimp [j₂]; lia)
      (G j₁) (G j₂) hG.2.2.1 (u 0) (u 1) (vec2_pair_ne_zero hu)
  lia

private theorem oriented_r_eq_pred_tangent_contradiction {n δ : ℕ} (hn : 2 ≤ n)
    {G : (j : Fin (n + 1)) → Fin (2 * j.1 + δ + 1) → Fin (2 * j.1 + δ + 1) → ℂ}
    (hG : IsGenericOrientedTuple n δ G) {u : Fin 2 → ℂ} (hu : u ≠ 0)
    (w₁ : ℙ ℂ (Fin 2 → ℂ)) :
    let j₀ : Fin (n + 1) := ⟨n - 2, by lia⟩
    let j₁ : Fin (n + 1) := ⟨n - 1, by lia⟩
    let j₂ : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    ¬ (w₁ ∈ binFormRoots (bihomogFiber (G j₁) (u 0) (u 1)) ∧
        w₁ ∈ binFormRoots (bihomogFiber (G j₂) (u 0) (u 1)) ∧
        ∀ w : ℙ ℂ (Fin 2 → ℂ), w ≠ w₁ →
          (w ∈ binFormRoots (bihomogFiber (G j₀) (u 0) (u 1)) ↔
            w ∈ binFormRoots (bihomogFiber (G j₁) (u 0) (u 1)))) := by
  intro j₀ j₁ j₂ ⟨h11, h12, hgap⟩
  set R₀ := binFormRoots (bihomogFiber (G j₀) (u 0) (u 1))
  set R₁ := binFormRoots (bihomogFiber (G j₁) (u 0) (u 1))
  have hvres12 : binFormEval (bihomogVRes (G j₁) (G j₂)) (u 0) (u 1) = 0 := by
    rw [binFormEval_bihomogVRes]
    by_contra hne
    exact binFormRes_ne_zero_implies_no_common_root (Or.inl (by dsimp [j₁]; lia)) _ _ hne
      (w₁.rep 0) (w₁.rep 1) (vec2_or_ne_zero w₁.rep_ne_zero)
      ⟨(mem_binFormRoots _ w₁).mp h11, (mem_binFormRoots _ w₁).mp h12⟩
  have hdj₁ : (2 * j₁.1 + δ) * (2 * (2 * j₁.1 + δ) - 2) ≠ 0 :=
    (Nat.mul_pos (by dsimp [j₁]; lia) (by dsimp [j₁]; lia)).ne'
  have hno5 := binFormRes_ne_zero_implies_no_common_root
    (Or.inl hdj₁) _ _ hG.2.2.2.2.1 (u 0) (u 1) (vec2_or_ne_zero hu)
  have hdisc1 : binFormDisc (2 * j₁.1 + δ) (bihomogFiber (G j₁) (u 0) (u 1)) ≠ 0 := by
    rw [← binFormEval_bihomogVDisc]
    exact fun hd0 => hno5 ⟨hd0, hvres12⟩
  have hR₁_eq : R₁.ncard = 2 * j₁.1 + δ :=
    card_binFormRoots_eq_of_binFormDisc_ne_zero (by dsimp [j₁]; lia) _ hdisc1
  have hdisj01 : ∀ w : ℙ ℂ (Fin 2 → ℂ), ¬ (w ∈ R₀ ∧ w ∈ R₁) := by
    intro w ⟨hw0, hw1⟩
    by_cases hm₀ : 1 ≤ 2 * j₀.1 + δ
    · have hres01 := (hG.2.2.2.2.2 hm₀).2
      have hd01 : (2 * j₀.1 + δ) * (2 * j₁.1 + δ) + (2 * j₁.1 + δ) * (2 * j₀.1 + δ) ≠ 0 := by
        have : 1 ≤ (2 * j₀.1 + δ) * (2 * j₁.1 + δ) := Nat.mul_pos hm₀ (by dsimp [j₁]; lia)
        lia
      have h01_ne : binFormEval (bihomogVRes (G j₀) (G j₁)) (u 0) (u 1) ≠ 0 := fun hz =>
        binFormRes_ne_zero_implies_no_common_root (Or.inl hd01) _ _ hres01
          (u 0) (u 1) (vec2_or_ne_zero hu) ⟨hz, hvres12⟩
      rw [binFormEval_bihomogVRes] at h01_ne
      exact binFormRes_ne_zero_implies_no_common_root (Or.inl (by lia)) _ _ h01_ne
        (w.rep 0) (w.rep 1) (vec2_or_ne_zero w.rep_ne_zero)
        ⟨(mem_binFormRoots _ w).mp hw0, (mem_binFormRoots _ w).mp hw1⟩
    · have hj₀_eq : j₀ = 0 := Fin.ext (by dsimp [j₀] at hm₀ ⊢; lia)
      have hδ0 : δ = 0 := by dsimp [j₀] at hm₀; lia
      have hw0' : w ∈ binFormRoots (bihomogFiber (G j₀) (u 0) (u 1)) := hw0
      subst hδ0
      rw [hj₀_eq, mem_binFormRoots, binFormEval_deg_zero (by simp), bihomogFiber_apply,
        binFormEval_deg_zero (by simp)] at hw0'
      exact hG.1 hw0'
  have hsub1 : R₁ ⊆ {w₁} := fun w hw1 => by
    rw [Set.mem_singleton_iff]
    by_contra hne
    exact hdisj01 w ⟨(hgap w hne).mpr hw1, hw1⟩
  have hle1 : R₁.ncard ≤ 1 := by
    rw [← Set.ncard_singleton w₁]
    exact Set.ncard_le_ncard hsub1 (Set.finite_singleton w₁)
  dsimp [j₁] at hR₁_eq
  lia

private theorem ruling_embed_data {n δ : ℕ} {c : CoeffIdx n δ → ℂ}
    (hc : c ∈ genericSurfaceCoeffs n δ)
    (l : Projectivization.Subspace ℂ (Mat2 ℂ)) (hl : IsProjLine ℂ l)
    (hsub : (l : Set CP3) ⊆ quadric ℂ) :
    ∃ (embed : ℙ ℂ (Fin 2 → ℂ) → QuadricC)
      (G : (j : Fin (n + 1)) → Fin (2 * j.1 + δ + 1) → Fin (2 * j.1 + δ + 1) → ℂ)
      (u : Fin 2 → ℂ),
      Function.Injective embed ∧
      (∀ q : QuadricC, q.1 ∈ l ↔ ∃ w, embed w = q) ∧
      IsGenericOrientedTuple n δ G ∧
      u ≠ 0 ∧
      (∀ (j : Fin (n + 1)) (w : ℙ ℂ (Fin 2 → ℂ)),
        embed w ∈ quadricCurve (coeffToPolys n δ c j) ↔
          w ∈ binFormRoots (bihomogFiber (G j) (u 0) (u 1))) := by
  obtain ⟨hG1, hG2⟩ := aeval_genericDiscPoly_ne_zero_implies_isGeneric n δ hc
  rcases line_subset_quadric_eq_ruling l hl hsub with ⟨u₀, hu₀⟩ | ⟨v₀, hv₀⟩
  · refine ⟨fun w => segreEquiv (u₀, w),
      fun j => pullbackBihomog (2 * j.1 + δ) (fun α => c ⟨j, α⟩),
      u₀.rep, ?_, ?_, hG1, u₀.rep_ne_zero, ?_⟩
    · intro w₁ w₂ heq
      exact (Prod.mk.inj (segreEquiv.injective heq)).2
    · intro q; rw [hu₀ q, mem_rulingLine1_iff]
    · intro j w; exact segreEquiv_mem_quadricCurve_ruling1_iff n δ c j u₀ w
  · refine ⟨fun w => segreEquiv (w, v₀),
      fun j => transposeBihomog (pullbackBihomog (2 * j.1 + δ) (fun α => c ⟨j, α⟩)),
      v₀.rep, ?_, ?_, hG2, v₀.rep_ne_zero, ?_⟩
    · intro w₁ w₂ heq
      exact (Prod.mk.inj (segreEquiv.injective heq)).1
    · intro q; rw [hv₀ q, mem_rulingLine2_iff]
    · intro j w; exact segreEquiv_mem_quadricCurve_ruling2_iff n δ c j w v₀
private theorem cyl_rat_natCast_eq (k : ℕ) {hkq : 0 < (k : ℚ)} {hk : 1 ≤ k} (s : CircleBundle) :
    ConePoint.cyl ⟨((k : ℚ) : ℝ), Rat.cast_pos.mpr hkq⟩ s =
      ConePoint.cyl ⟨(k : ℝ), Nat.cast_pos.mpr hk⟩ s := by
  congr 1

private theorem ray_pred_and_top_contradiction {n δ : ℕ} (hn : 2 ≤ n)
    {c : CoeffIdx n δ → ℂ} (hc : c ∈ genericSurfaceCoeffs n δ) {p : QuadricC}
    (hfib_pred : ∀ s : CircleBundle, circleBundleProj s = p →
      ConePoint.cyl ⟨((n - 1 : ℕ) : ℝ), Nat.cast_pos.mpr (by lia)⟩ s ∈
        sigmaAll n (coeffToPolys n δ c))
    (hfib_top : ∀ s : CircleBundle, circleBundleProj s = p →
      ConePoint.cyl ⟨(n : ℝ), Nat.cast_pos.mpr (by lia)⟩ s ∈
        sigmaAll n (coeffToPolys n δ c)) :
    False := by
  obtain ⟨hp0, hp1⟩ :=
    mem_quadricCurve_adj_of_fiber_subset (k := n - 1) (by lia) (by lia) hfib_pred
  obtain ⟨_, hp2⟩ :=
    mem_quadricCurve_adj_of_fiber_subset (k := n) (by lia) le_rfl hfib_top
  have hidx0 : (⟨n - 1 - 1, by lia⟩ : Fin (n + 1)) = ⟨n - 2, by lia⟩ := Fin.ext (by dsimp; lia)
  rw [hidx0] at hp0
  exact no_triple_point_on_quadric hn hc hp0 hp1 hp2

private theorem no_line_val_subset_sigmaAll {n δ : ℕ} (hn : 2 ≤ n)
    {c : CoeffIdx n δ → ℂ} (hc : c ∈ genericSurfaceCoeffs n δ)
    (L : Projectivization.Subspace PuiseuxC (Mat2 PuiseuxC)) (hL : IsProjLine PuiseuxC L) :
    ¬ (VAL '' (L : Set KP3) ⊆ sigmaAll n (coeffToPolys n δ c)) := by
  intro hsub_val
  let f := coeffToPolys n δ c
  have hlt_pred_n : ((n - 1 : ℕ) : ℚ) < (n : ℚ) := by exact_mod_cast (by lia : n - 1 < n)
  have hpos_pred : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) := by exact_mod_cast (by lia : 0 < n - 1)
  have hpos_n : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by lia : 0 < n)
  rcases val_image_projLine_classification L hL with
    ⟨l, hl, hl_sub, hval⟩ |
    ⟨r, hr, l, p, σ, hl, hl_sub, hp_l, hσ, hval⟩ |
    ⟨l, p, _, _, hval⟩ |
    ⟨r, hr, l, p, q, σ, hl, hl_sub, hpq, hp_l, hq_l, hσ, hval⟩ |
    ⟨l, p, q, _, _, _, hval⟩
  · rw [hval] at hsub_val
    obtain ⟨embed, G, u, _, hl_iff, hG, hu, hcurve⟩ := ruling_embed_data hc l hl hl_sub
    let w₀ : ℙ ℂ (Fin 2 → ℂ) := Projectivization.mk ℂ ![1, 0] (fun h => one_ne_zero (congrFun h 0))
    let k₂ : Fin n := ⟨n - 1, by lia⟩
    have hk₂ : k₂.succ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp [k₂]; lia)
    refine oriented_not_cofinite2 hG hu k₂ w₀ w₀ fun w _ _ => ?_
    rw [hk₂, ← hcurve]
    exact base_mem_sigmaAll (hsub_val ⟨embed w, (hl_iff _).mpr ⟨w, rfl⟩, rfl⟩)
  · rw [hval] at hsub_val
    obtain ⟨embed, G, u, hembed_inj, hl_iff, hG, hu, hcurve⟩ := ruling_embed_data hc l hl hl_sub
    obtain ⟨w₁, rfl⟩ := (hl_iff p).mp hp_l
    rcases lt_trichotomy r ((n - 1 : ℕ) : ℚ) with hlt_pred | rfl | hgt_pred
    · exact ray_pred_and_top_contradiction hn hc
        (fun s hs => by
          rw [← cyl_rat_natCast_eq (n - 1) (hkq := hpos_pred) (hk := by lia)]
          exact hsub_val (Or.inr (Or.inl ⟨((n - 1 : ℕ) : ℚ), hlt_pred, s, hs, rfl⟩)))
        (fun s hs => by
          rw [← cyl_rat_natCast_eq n (hkq := hpos_n) (hk := by lia)]
          exact hsub_val (Or.inr (Or.inl ⟨(n : ℚ), hlt_pred.trans hlt_pred_n, s, hs, rfl⟩)))
    · have hp_adj := mem_quadricCurve_adj_of_fiber_subset (f := f) (k := n) (by lia) le_rfl
        fun s hs => by
          rw [← cyl_rat_natCast_eq n (hkq := hpos_n) (hk := by lia)]
          exact hsub_val (Or.inr (Or.inl ⟨(n : ℚ), hlt_pred_n, s, hs, rfl⟩))
      refine oriented_r_eq_pred_tangent_contradiction hn hG hu w₁
        ⟨(hcurve _ w₁).mp hp_adj.1, (hcurve _ w₁).mp hp_adj.2, fun w hw => ?_⟩
      have hne_p : embed w ≠ embed w₁ := fun h => hw (hembed_inj h)
      have hmem : ConePoint.cyl ⟨((n - 1 : ℕ) : ℝ), Nat.cast_pos.mpr (by lia)⟩
          (σ (embed w)) ∈ sigmaAll n f := by
        rw [← cyl_rat_natCast_eq (n - 1) (hkq := hr) (hk := by lia)]
        exact hsub_val (Or.inl ⟨embed w, (hl_iff _).mpr ⟨w, rfl⟩, hne_p, rfl⟩)
      have hgap := cyl_int_gap_iff (k := n - 1) (by lia) (by lia) hmem
      rw [hσ (embed w) ((hl_iff _).mpr ⟨w, rfl⟩) hne_p] at hgap
      have hidx0 : (⟨n - 1 - 1, by lia⟩ : Fin (n + 1)) = ⟨n - 2, by lia⟩ :=
        Fin.ext (by dsimp; lia)
      rw [hidx0, hcurve, hcurve] at hgap
      exact hgap
    · rcases lt_trichotomy r (n : ℚ) with hlt_n | rfl | hgt_n
      · let k₁ : Fin n := ⟨n - 2, by lia⟩
        have hk₁ : k₁.succ = ⟨n - 1, by lia⟩ := Fin.ext (by dsimp [k₁]; lia)
        refine oriented_not_cofinite2 hG hu k₁ w₁ w₁ fun w hw _ => ?_
        have hne_p : embed w ≠ embed w₁ := fun h => hw (hembed_inj h)
        have hmem := cyl_open_pred_mem_sigmaAll hn hr hgt_pred hlt_n
          (hsub_val (Or.inl ⟨embed w, (hl_iff _).mpr ⟨w, rfl⟩, hne_p, rfl⟩))
        rw [hσ (embed w) ((hl_iff _).mpr ⟨w, rfl⟩) hne_p, hcurve] at hmem
        rwa [hk₁]
      · refine oriented_r_eq_n_contradiction hn hG hu w₁ w₁ fun w hw _ => ?_
        have hne_p : embed w ≠ embed w₁ := fun h => hw (hembed_inj h)
        have hmem : ConePoint.cyl ⟨(n : ℝ), Nat.cast_pos.mpr (by lia)⟩
            (σ (embed w)) ∈ sigmaAll n f := by
          rw [← cyl_rat_natCast_eq n (hkq := hr) (hk := by lia)]
          exact hsub_val (Or.inl ⟨embed w, (hl_iff _).mpr ⟨w, rfl⟩, hne_p, rfl⟩)
        have hgap := cyl_int_gap_iff (k := n) (by lia) le_rfl hmem
        rw [hσ (embed w) ((hl_iff _).mpr ⟨w, rfl⟩) hne_p, hcurve, hcurve] at hgap
        exact hgap
      · let k₂ : Fin n := ⟨n - 1, by lia⟩
        have hk₂ : k₂.succ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp [k₂]; lia)
        refine oriented_not_cofinite2 hG hu k₂ w₁ w₁ fun w hw _ => ?_
        have hne_p : embed w ≠ embed w₁ := fun h => hw (hembed_inj h)
        have hmem := cyl_open_gt_mem_sigmaAll hr hgt_n
          (hsub_val (Or.inl ⟨embed w, (hl_iff _).mpr ⟨w, rfl⟩, hne_p, rfl⟩))
        rw [hσ (embed w) ((hl_iff _).mpr ⟨w, rfl⟩) hne_p, hcurve] at hmem
        rwa [hk₂]
  · rw [hval] at hsub_val
    exact ray_pred_and_top_contradiction hn hc
      (fun s hs => by
        rw [← cyl_rat_natCast_eq (n - 1) (hkq := hpos_pred) (hk := by lia)]
        exact hsub_val (Or.inr (Or.inl ⟨((n - 1 : ℕ) : ℚ), hpos_pred, s, hs, rfl⟩)))
      (fun s hs => by
        rw [← cyl_rat_natCast_eq n (hkq := hpos_n) (hk := by lia)]
        exact hsub_val (Or.inr (Or.inl ⟨(n : ℚ), hpos_n, s, hs, rfl⟩)))
  · rw [hval] at hsub_val
    obtain ⟨embed, G, u, hembed_inj, hl_iff, hG, hu, hcurve⟩ := ruling_embed_data hc l hl hl_sub
    obtain ⟨w₁, rfl⟩ := (hl_iff p).mp hp_l
    obtain ⟨w₂, rfl⟩ := (hl_iff q).mp hq_l
    have hw_ne : w₁ ≠ w₂ := fun h => hpq (congrArg embed h)
    rcases lt_trichotomy r ((n - 1 : ℕ) : ℚ) with hlt_pred | rfl | hgt_pred
    · exact ray_pred_and_top_contradiction hn hc
        (fun s hs => by
          rw [← cyl_rat_natCast_eq (n - 1) (hkq := hpos_pred) (hk := by lia)]
          exact hsub_val (Or.inr (Or.inl ⟨((n - 1 : ℕ) : ℚ), hlt_pred, s, Or.inl hs, rfl⟩)))
        (fun s hs => by
          rw [← cyl_rat_natCast_eq n (hkq := hpos_n) (hk := by lia)]
          exact hsub_val (Or.inr (Or.inl ⟨(n : ℚ), hlt_pred.trans hlt_pred_n, s, Or.inl hs, rfl⟩)))
    · have hp_adj := mem_quadricCurve_adj_of_fiber_subset (f := f) (k := n) (by lia) le_rfl
        fun s hs => by
          rw [← cyl_rat_natCast_eq n (hkq := hpos_n) (hk := by lia)]
          exact hsub_val (Or.inr (Or.inl ⟨(n : ℚ), hlt_pred_n, s, Or.inl hs, rfl⟩))
      have hq_adj := mem_quadricCurve_adj_of_fiber_subset (f := f) (k := n) (by lia) le_rfl
        fun s hs => by
          rw [← cyl_rat_natCast_eq n (hkq := hpos_n) (hk := by lia)]
          exact hsub_val (Or.inr (Or.inl ⟨(n : ℚ), hlt_pred_n, s, Or.inr hs, rfl⟩))
      exact oriented_r_eq_pred_secant_contradiction hn hG hu hw_ne
        ⟨(hcurve _ w₁).mp hp_adj.1, (hcurve _ w₁).mp hp_adj.2,
          (hcurve _ w₂).mp hq_adj.1, (hcurve _ w₂).mp hq_adj.2⟩
    · rcases lt_trichotomy r (n : ℚ) with hlt_n | rfl | hgt_n
      · let k₁ : Fin n := ⟨n - 2, by lia⟩
        have hk₁ : k₁.succ = ⟨n - 1, by lia⟩ := Fin.ext (by dsimp [k₁]; lia)
        refine oriented_not_cofinite2 hG hu k₁ w₁ w₂ fun w hw1 hw2 => ?_
        have hne_p : embed w ≠ embed w₁ := fun h => hw1 (hembed_inj h)
        have hne_q : embed w ≠ embed w₂ := fun h => hw2 (hembed_inj h)
        have hmem := cyl_open_pred_mem_sigmaAll hn hr hgt_pred hlt_n
          (hsub_val (Or.inl ⟨embed w, (hl_iff _).mpr ⟨w, rfl⟩, hne_p, hne_q, rfl⟩))
        rw [hσ (embed w) ((hl_iff _).mpr ⟨w, rfl⟩) hne_p hne_q, hcurve] at hmem
        rwa [hk₁]
      · refine oriented_r_eq_n_contradiction hn hG hu w₁ w₂ fun w hw1 hw2 => ?_
        have hne_p : embed w ≠ embed w₁ := fun h => hw1 (hembed_inj h)
        have hne_q : embed w ≠ embed w₂ := fun h => hw2 (hembed_inj h)
        have hmem : ConePoint.cyl ⟨(n : ℝ), Nat.cast_pos.mpr (by lia)⟩
            (σ (embed w)) ∈ sigmaAll n f := by
          rw [← cyl_rat_natCast_eq n (hkq := hr) (hk := by lia)]
          exact hsub_val (Or.inl ⟨embed w, (hl_iff _).mpr ⟨w, rfl⟩, hne_p, hne_q, rfl⟩)
        have hgap := cyl_int_gap_iff (k := n) (by lia) le_rfl hmem
        rw [hσ (embed w) ((hl_iff _).mpr ⟨w, rfl⟩) hne_p hne_q, hcurve, hcurve] at hgap
        exact hgap
      · let k₂ : Fin n := ⟨n - 1, by lia⟩
        have hk₂ : k₂.succ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp [k₂]; lia)
        refine oriented_not_cofinite2 hG hu k₂ w₁ w₂ fun w hw1 hw2 => ?_
        have hne_p : embed w ≠ embed w₁ := fun h => hw1 (hembed_inj h)
        have hne_q : embed w ≠ embed w₂ := fun h => hw2 (hembed_inj h)
        have hmem := cyl_open_gt_mem_sigmaAll hr hgt_n
          (hsub_val (Or.inl ⟨embed w, (hl_iff _).mpr ⟨w, rfl⟩, hne_p, hne_q, rfl⟩))
        rw [hσ (embed w) ((hl_iff _).mpr ⟨w, rfl⟩) hne_p hne_q, hcurve] at hmem
        rwa [hk₂]
  · rw [hval] at hsub_val
    exact ray_pred_and_top_contradiction hn hc
      (fun s hs => by
        rw [← cyl_rat_natCast_eq (n - 1) (hkq := hpos_pred) (hk := by lia)]
        exact hsub_val (Or.inr (Or.inl ⟨((n - 1 : ℕ) : ℚ), hpos_pred, s, Or.inl hs, rfl⟩)))
      (fun s hs => by
        rw [← cyl_rat_natCast_eq n (hkq := hpos_n) (hk := by lia)]
        exact hsub_val (Or.inr (Or.inl ⟨(n : ℚ), hpos_n, s, Or.inl hs, rfl⟩)))
/-! ### Part 3: Theorem 5 and Joint Non-Vacuity -/

/-- **Theorem 5 (Parameterized Form)**: For every $n \ge 2$, $\delta \in
\{0, 1\}$ ($d = 2n + \delta > 3$), every generic coefficient tuple $c \in
\mathrm{genericSurfaceCoeffs}(n, \delta)$, and every projective line $L \subset \mathbb{K}P^3$,
$\mathrm{VAL}(L) \not\subseteq \mathrm{VAL}(S_d)$. -/
theorem no_line_val_subset_genericSurface {n δ : ℕ} (hn : 2 ≤ n) (hδ : δ = 0 ∨ δ = 1)
    {c : CoeffIdx n δ → ℂ} (hc : c ∈ genericSurfaceCoeffs n δ)
    (L : Projectivization.Subspace PuiseuxC (Mat2 PuiseuxC)) (hL : IsProjLine PuiseuxC L) :
    ¬ (VAL '' (L : Set KP3) ⊆ VAL '' surfaceLocus n (coeffToPolys n δ c)) := by
  intro hsub
  apply no_line_val_subset_sigmaAll hn hc L hL
  refine hsub.trans ?_
  rcases hδ with rfl | rfl
  · refine (val_image_evenSurface_subset n (coeffToPolys n 0 c)
      (fun j => by simpa using isHomogeneous_coeffToPolys n 0 c j)
      (not_detPoly_dvd_coeffToPolys hc)).trans ?_
    intro z hz
    rcases hz with (hz_inf | hz_reg) | hz_crit
    · exact Or.inl (Or.inl (Or.inl hz_inf))
    · exact Or.inl (Or.inl (Or.inr (sigmaRegEven_subset_sigmaRegOdd n _ hz_reg)))
    · exact Or.inl (Or.inr hz_crit)
  · exact val_image_oddSurface_subset n (coeffToPolys n 1 c)
      (isHomogeneous_coeffToPolys n 1 c) (not_detPoly_dvd_coeffToPolys hc)

/-- **Theorem 5**: Let $d > 3$ be a natural number and let $S_d$ be the
degree-$d$ surface ($n = \lfloor d / 2 \rfloor$, $\delta = d \bmod 2$) defined as in Theorem 3
($d$ even) or Theorem 4 ($d$ odd) from any generic coefficient tuple $c \in
\mathrm{genericSurfaceCoeffs}(d / 2, d \bmod 2)$. Then there exists no projective line
$L \subset \mathbb{K}P^3$ such that $\mathrm{VAL}(L) \subseteq \mathrm{VAL}(S_d)$. -/
theorem no_line_val_subset_surface {d : ℕ} (hd : 3 < d)
    {c : CoeffIdx (d / 2) (d % 2) → ℂ} (hc : c ∈ genericSurfaceCoeffs (d / 2) (d % 2))
    (L : Projectivization.Subspace PuiseuxC (Mat2 PuiseuxC)) (hL : IsProjLine PuiseuxC L) :
    ¬ (VAL '' (L : Set KP3) ⊆
      VAL '' surfaceLocus (d / 2) (coeffToPolys (d / 2) (d % 2) c)) :=
  no_line_val_subset_genericSurface (by lia) (by lia) hc L hL

/-- Immediate algebraic corollary of **Theorem 5**: no generic surface $S_d$ of degree $d > 3$ in
the family of Theorems 3–4 contains a projective line $L \subset \mathbb{K}P^3$. -/
theorem no_line_subset_surface {d : ℕ} (hd : 3 < d)
    {c : CoeffIdx (d / 2) (d % 2) → ℂ} (hc : c ∈ genericSurfaceCoeffs (d / 2) (d % 2))
    (L : Projectivization.Subspace PuiseuxC (Mat2 PuiseuxC)) (hL : IsProjLine PuiseuxC L) :
    ¬ ((L : Set KP3) ⊆ surfaceLocus (d / 2) (coeffToPolys (d / 2) (d % 2) c)) :=
  fun hsub => no_line_val_subset_surface hd hc L hL (Set.image_mono hsub)

private theorem evalMat_map_algebraMap (B : Mat2 ℂ) (p : MvPolynomial (Fin 2 × Fin 2) ℂ) :
    evalMat (B.map (algebraMap ℂ PuiseuxC)) p = algebraMap ℂ PuiseuxC (evalMat B p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [evalMat_C]
  | add p q hp hq => simp [evalMat_add, hp, hq]
  | mul_X p idx hp => simp [evalMat_mul, evalMat_X, hp]

/-- Every generic surface `surfaceLocus n (coeffToPolys n δ c)` ($n \ge 2$) is nonempty. -/
theorem surfaceLocus_coeffToPolys_nonempty {n δ : ℕ} (hn : 2 ≤ n)
    {c : CoeffIdx n δ → ℂ} (hc : c ∈ genericSurfaceCoeffs n δ) :
    (surfaceLocus n (coeffToPolys n δ c)).Nonempty := by
  have hG := (aeval_genericDiscPoly_ne_zero_implies_isGeneric n δ hc).1
  let j₂ : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have hk₂ : (⟨n - 1, by lia⟩ : Fin n).succ = j₂ := Fin.ext (by dsimp [j₂]; lia)
  have hd₂ : binFormDisc ((2 * j₂.1 + δ) * (2 * (2 * j₂.1 + δ) - 2))
      (bihomogVDisc (pullbackBihomog (2 * j₂.1 + δ) (fun α => c ⟨j₂, α⟩))) ≠ 0 :=
    hk₂ ▸ hG.2.1 ⟨n - 1, by lia⟩
  have hR₂_ge := (card_roots_ge_sub_one_of_binFormDisc_bihomogVDisc_ne_zero
    (by dsimp [j₂]; lia) (by dsimp [j₂]; lia) _ hd₂ 1 0 (by simp)).2
  have hne_zero : (binFormRoots
      (bihomogFiber (pullbackBihomog (2 * j₂.1 + δ) (fun α => c ⟨j₂, α⟩)) 1 0)).ncard ≠ 0 := by
    dsimp [j₂] at hR₂_ge; lia
  obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero hne_zero
  let u₀ : Fin 2 → ℂ := ![1, 0]
  have hu₀ : u₀ ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  let B : Mat2 ℂ := outerProd u₀ w.rep
  have hB_ne : B ≠ 0 := outerProd_ne_zero hu₀ w.rep_ne_zero
  have hB_det : B.det = 0 := det_outerProd u₀ w.rep
  have hB_ev : evalMat B (coeffToPolys n δ c j₂) = 0 := by
    unfold coeffToPolys
    rw [evalMat_outerProd_eq_binFormEval_ruling1]
    have hfib : (fun r => binFormEval
        (transposeBihomog (pullbackBihomog (2 * j₂.1 + δ) (fun α => c ⟨j₂, α⟩)) r) 1 0) =
        bihomogFiber (pullbackBihomog (2 * j₂.1 + δ) (fun α => c ⟨j₂, α⟩)) 1 0 := by
      ext r; rw [bihomogFiber_apply]; congr 1; ext i; simp
    change binFormEval (fun r => binFormEval _ 1 0) (w.rep 0) (w.rep 1) = 0
    rw [hfib]
    exact (mem_binFormRoots _ w).mp hw
  let A : Mat2 PuiseuxC := B.map (algebraMap ℂ PuiseuxC)
  have hA_ne : A ≠ 0 := fun h0 => hB_ne (Matrix.ext fun i j => by
    have hij : (algebraMap ℂ PuiseuxC) (B i j) = (algebraMap ℂ PuiseuxC) 0 := by
      rw [map_zero]; exact congrFun (congrFun h0 i) j
    exact (algebraMap ℂ PuiseuxC).injective hij)
  have hA_det : A.det = 0 := by
    simp only [A, Matrix.det_fin_two, Matrix.map_apply, ← map_mul, ← map_sub]
    rw [← Matrix.det_fin_two, hB_det, map_zero]
  refine ⟨Projectivization.mk PuiseuxC A hA_ne, ?_⟩
  rw [mem_surfaceLocus_mk_iff (isHomogeneous_coeffToPolys n δ c) hA_ne, surfacePolyEval_def]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hjn : j = j₂
  · rw [hjn, evalMat_map_algebraMap, hB_ev, map_zero, mul_zero]
  · have hlt : j.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ j.2)
      (fun h => hjn (Fin.ext h))
    rw [hA_det, zero_pow (by lia : n - j.1 ≠ 0), mul_zero, zero_mul]

/-- Joint non-vacuity witness for **Theorem 5**: for every $d > 3$, there exist a generic
coefficient tuple $c \in \mathrm{genericSurfaceCoeffs}(d / 2, d \bmod 2)$ (with nonempty surface
$S_d$) and a projective line $L \subset \mathbb{K}P^3$. -/
theorem exists_generic_surface_and_line {d : ℕ} (hd : 3 < d) :
    ∃ (c : CoeffIdx (d / 2) (d % 2) → ℂ)
      (L : Projectivization.Subspace PuiseuxC (Mat2 PuiseuxC)),
      c ∈ genericSurfaceCoeffs (d / 2) (d % 2) ∧
        (surfaceLocus (d / 2) (coeffToPolys (d / 2) (d % 2) c)).Nonempty ∧
        IsProjLine PuiseuxC L := by
  obtain ⟨c, hc⟩ := genericSurfaceCoeffs_nonempty (d / 2) (d % 2) (by lia)
  let M₁ : Mat2 PuiseuxC := Matrix.of ![![1, 0], ![0, 0]]
  let M₂ : Mat2 PuiseuxC := Matrix.of ![![0, 1], ![0, 0]]
  have hli : ∀ c₁ c₂ : PuiseuxC, c₁ • M₁ + c₂ • M₂ = 0 → c₁ = 0 ∧ c₂ = 0 := fun c₁ c₂ h =>
    ⟨by simpa [M₁, M₂] using congrFun (congrFun h 0) 0,
      by simpa [M₁, M₂] using congrFun (congrFun h 0) 1⟩
  exact ⟨c, spanLine2 M₁ M₂, hc, surfaceLocus_coeffToPolys_nonempty (by lia) hc,
    isProjLine_spanLine2 hli⟩

end

end Papers.arxiv_2503_10182
