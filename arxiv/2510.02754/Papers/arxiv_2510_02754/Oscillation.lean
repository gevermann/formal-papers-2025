module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Xiao-Hui Li, Zhen Liang, Huo-Jun
   Ruan, "Box dimension of the graphs of recurrent fractal interpolation functions",
   arXiv:2510.02754, https://arxiv.org/abs/2510.02754. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02754.ThetaSets
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.UniformSpace.Compact

/-!
# Oscillation Sums and Convergence to Total Variation

Formalizes oscillation $O(h, U)$ and oscillation sums $O_{T,p}(h, [a,b])$, grid interval
subdivision identities on $I_{r,i}^{m+1}$, and convergence of $O_{T,p}(h, [a,b])$ to total
variation $\mathrm{Var}(h, [a,b])$ (`lem:VarOinfty`).

## Main declarations

- `Papers.arxiv_2510_02754.oscillation`, `Papers.arxiv_2510_02754.oscSum`
- `Papers.arxiv_2510_02754.GenAffineRFIF.gridLeft`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.gridRight`
- `Papers.arxiv_2510_02754.tendsto_oscSum_eq_eVariationOn`

## Source correspondence

- `RFIF-JLLR-1002.tex`:
  - Section 4.1 (`L946-L961`): `oscillation`, `oscSum`, `lem:VarOinfty`
-/

public section

namespace Papers.arxiv_2510_02754

open Bornology Filter Metric Set
open scoped ENNReal NNReal Topology

section OscillationAndSum

/-- Oscillation $O(h, U) = \sup_{x', x'' \in U} |h(x') - h(x'')|$ of `h : ℝ → ℝ` on `U`. -/
noncomputable def oscillation (h : ℝ → ℝ) (U : Set ℝ) : ℝ :=
  sSup { d : ℝ | ∃ x' ∈ U, ∃ x'' ∈ U, d = |h x' - h x''| }

/-- Definitional unfolding of `oscillation`. -/
lemma oscillation_def (h : ℝ → ℝ) (U : Set ℝ) :
    oscillation h U = sSup { d : ℝ | ∃ x' ∈ U, ∃ x'' ∈ U, d = |h x' - h x''| } := by
  rfl

/-- Nonnegativity of `oscillation`. -/
theorem oscillation_nonneg (h : ℝ → ℝ) (U : Set ℝ) : 0 ≤ oscillation h U := by
  rw [oscillation_def]
  refine Real.sSup_nonneg ?_
  rintro d ⟨x', _, x'', _, rfl⟩
  exact abs_nonneg _

/-- Empty domain gives zero oscillation. -/
@[simp]
theorem oscillation_empty (h : ℝ → ℝ) : oscillation h ∅ = 0 := by
  rw [oscillation_def]
  simp

/-- Subsingleton domain gives zero oscillation. -/
theorem oscillation_subsingleton {h : ℝ → ℝ} {U : Set ℝ} (hU : U.Subsingleton) :
    oscillation h U = 0 := by
  refine le_antisymm ?_ (oscillation_nonneg h U)
  rw [oscillation_def]
  refine Real.sSup_le ?_ le_rfl
  rintro d ⟨x', hx', x'', hx'', rfl⟩
  rw [hU hx' hx'', sub_self, abs_zero]

/-- Upper bound criterion for `oscillation`: if $|h(x') - h(x'')| \le C$ on $U$ and $0 \le C$,
then $O(h, U) \le C$. -/
theorem oscillation_le_of_forall_le {h : ℝ → ℝ} {U : Set ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ x' ∈ U, ∀ x'' ∈ U, |h x' - h x''| ≤ C) : oscillation h U ≤ C := by
  rw [oscillation_def]
  refine Real.sSup_le ?_ hC
  rintro d ⟨x', hx', x'', hx'', rfl⟩
  exact hle x' hx' x'' hx''

private lemma bddAbove_oscSet_of_forall_le {h : ℝ → ℝ} {U : Set ℝ} {C : ℝ}
    (hle : ∀ x' ∈ U, ∀ x'' ∈ U, |h x' - h x''| ≤ C) :
    BddAbove { d : ℝ | ∃ x' ∈ U, ∃ x'' ∈ U, d = |h x' - h x''| } :=
  ⟨C, by rintro _ ⟨x', hx', x'', hx'', rfl⟩; exact hle x' hx' x'' hx''⟩

/-- Compactness and continuity imply boundedness of pairwise differences on `U`. -/
theorem bddAbove_oscSet_of_isCompact {h : ℝ → ℝ} {U : Set ℝ} (hU : IsCompact U)
    (hh : ContinuousOn h U) :
    BddAbove { d : ℝ | ∃ x' ∈ U, ∃ x'' ∈ U, d = |h x' - h x''| } := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simp [bddAbove_empty]
  obtain ⟨x_max, _, hmax⟩ := hU.exists_isMaxOn hne hh.abs
  refine bddAbove_oscSet_of_forall_le (C := 2 * |h x_max|) fun x' hx' x'' hx'' ↦ ?_
  calc |h x' - h x''| ≤ |h x'| + |h x''| := abs_sub _ _
    _ ≤ |h x_max| + |h x_max| := add_le_add (hmax hx') (hmax hx'')
    _ = 2 * |h x_max| := (two_mul _).symm

/-- Bounded variation implies boundedness of pairwise differences on `U`. -/
theorem bddAbove_oscSet_of_boundedVariationOn {h : ℝ → ℝ} {U : Set ℝ}
    (hbv : BoundedVariationOn h U) :
    BddAbove { d : ℝ | ∃ x' ∈ U, ∃ x'' ∈ U, d = |h x' - h x''| } :=
  bddAbove_oscSet_of_forall_le fun _ hx' _ hx'' ↦
    Real.dist_eq _ _ ▸ hbv.dist_le hx' hx''

/-- Pointwise difference bound $|h(x') - h(x'')| \le O(h, U)$ on compact sets where `h` is
continuous. -/
theorem abs_sub_le_oscillation {h : ℝ → ℝ} {U : Set ℝ} (hU : IsCompact U) (hh : ContinuousOn h U)
    {x' x'' : ℝ} (hx' : x' ∈ U) (hx'' : x'' ∈ U) :
    |h x' - h x''| ≤ oscillation h U :=
  le_csSup (bddAbove_oscSet_of_isCompact hU hh) ⟨x', hx', x'', hx'', rfl⟩

/-- Monotonicity of `oscillation` in the domain set under compactness and continuity. -/
theorem oscillation_mono {h : ℝ → ℝ} {U V : Set ℝ} (hV : IsCompact V) (hh : ContinuousOn h V)
    (hUV : U ⊆ V) : oscillation h U ≤ oscillation h V := by
  refine oscillation_le_of_forall_le (oscillation_nonneg h V) fun x' hx' x'' hx'' ↦ ?_
  exact abs_sub_le_oscillation hV hh (hUV hx') (hUV hx'')

/-- Monotonicity of `oscillation` in the domain set under bounded variation on the superset. -/
theorem oscillation_mono_of_boundedVariationOn {h : ℝ → ℝ} {U V : Set ℝ}
    (hbv : BoundedVariationOn h V) (hUV : U ⊆ V) : oscillation h U ≤ oscillation h V := by
  refine oscillation_le_of_forall_le (oscillation_nonneg h V) fun x' hx' x'' hx'' ↦ ?_
  exact le_csSup (bddAbove_oscSet_of_boundedVariationOn hbv) ⟨x', hUV hx', x'', hUV hx'', rfl⟩

/-- Oscillation is bounded by total variation on any set of bounded variation. -/
theorem oscillation_le_eVariationOn {h : ℝ → ℝ} {U : Set ℝ} (hbv : BoundedVariationOn h U) :
    oscillation h U ≤ (eVariationOn h U).toReal :=
  oscillation_le_of_forall_le ENNReal.toReal_nonneg fun _ hx' _ hx'' ↦
    Real.dist_eq _ _ ▸ hbv.dist_le hx' hx''

/-- On a closed interval `[a, b]`, `oscillation h (Icc a b)` equals `h x_max - h x_min` for
attained extrema `x_min, x_max ∈ Icc a b`. -/
theorem oscillation_Icc_eq_sub_min_max {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hh : ContinuousOn h (Icc a b)) :
    ∃ x_min ∈ Icc a b, ∃ x_max ∈ Icc a b,
      IsMinOn h (Icc a b) x_min ∧ IsMaxOn h (Icc a b) x_max ∧
        oscillation h (Icc a b) = h x_max - h x_min := by
  have hne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
  obtain ⟨x_min, hmin_mem, hmin⟩ := isCompact_Icc.exists_isMinOn hne hh
  obtain ⟨x_max, hmax_mem, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hh
  refine ⟨x_min, hmin_mem, x_max, hmax_mem, hmin, hmax, le_antisymm ?_ ?_⟩
  · refine oscillation_le_of_forall_le (sub_nonneg.mpr (hmin hmax_mem)) fun x' hx' x'' hx'' ↦ ?_
    rw [abs_le]
    exact ⟨(neg_sub (h x_max) (h x_min)).symm ▸ sub_le_sub (hmin hx') (hmax hx''),
      sub_le_sub (hmax hx') (hmin hx'')⟩
  · exact (le_abs_self _).trans (abs_sub_le_oscillation isCompact_Icc hh hmax_mem hmin_mem)

/-- Subadditivity of oscillation across a split point `v ∈ [u, w]`. -/
theorem oscillation_Icc_le_add {h : ℝ → ℝ} {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w)
    (hh : ContinuousOn h (Icc u w)) :
    oscillation h (Icc u w) ≤ oscillation h (Icc u v) + oscillation h (Icc v w) := by
  have hcont1 : ContinuousOn h (Icc u v) := hh.mono (Icc_subset_Icc_right hvw)
  have hcont2 : ContinuousOn h (Icc v w) := hh.mono (Icc_subset_Icc_left huv)
  have hv1 : v ∈ Icc u v := right_mem_Icc.mpr huv
  have hv2 : v ∈ Icc v w := left_mem_Icc.mpr hvw
  refine oscillation_le_of_forall_le
    (add_nonneg (oscillation_nonneg h _) (oscillation_nonneg h _)) fun x' hx' x'' hx'' ↦ ?_
  rcases le_total x' v with hx'1 | hx'2 <;> rcases le_total x'' v with hx''1 | hx''2
  · exact (abs_sub_le_oscillation isCompact_Icc hcont1 ⟨hx'.1, hx'1⟩ ⟨hx''.1, hx''1⟩).trans
      (le_add_of_nonneg_right (oscillation_nonneg h _))
  · calc |h x' - h x''|
        ≤ |h x' - h v| + |h v - h x''| := abs_sub_le _ _ _
      _ ≤ oscillation h (Icc u v) + oscillation h (Icc v w) :=
        add_le_add
          (abs_sub_le_oscillation isCompact_Icc hcont1 ⟨hx'.1, hx'1⟩ hv1)
          (abs_sub_le_oscillation isCompact_Icc hcont2 hv2 ⟨hx''2, hx''.2⟩)
  · calc |h x' - h x''|
        ≤ |h x' - h v| + |h v - h x''| := abs_sub_le _ _ _
      _ ≤ oscillation h (Icc v w) + oscillation h (Icc u v) :=
        add_le_add
          (abs_sub_le_oscillation isCompact_Icc hcont2 ⟨hx'2, hx'.2⟩ hv2)
          (abs_sub_le_oscillation isCompact_Icc hcont1 hv1 ⟨hx''.1, hx''1⟩)
      _ = oscillation h (Icc u v) + oscillation h (Icc v w) := add_comm _ _
  · exact (abs_sub_le_oscillation isCompact_Icc hcont2 ⟨hx'2, hx'.2⟩ ⟨hx''2, hx''.2⟩).trans
      (le_add_of_nonneg_left (oscillation_nonneg h _))

private lemma oscillation_Icc_le_sum_fin {h : ℝ → ℝ} {p : ℕ → ℝ} (hp : Monotone p) {k : ℕ}
    (hk : 1 ≤ k) (hh : ContinuousOn h (Icc (p 0) (p k))) :
    oscillation h (Icc (p 0) (p k)) ≤
      ∑ i : Fin k, oscillation h (Icc (p i.1) (p (i.1 + 1))) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    have hle1 : p 0 ≤ p k := hp (Nat.zero_le k)
    have hle2 : p k ≤ p (k + 1) := hp (Nat.le_succ k)
    have hh_k : ContinuousOn h (Icc (p 0) (p k)) := hh.mono (Icc_subset_Icc_right hle2)
    calc oscillation h (Icc (p 0) (p (k + 1)))
        ≤ oscillation h (Icc (p 0) (p k)) + oscillation h (Icc (p k) (p (k + 1))) :=
          oscillation_Icc_le_add hle1 hle2 hh
      _ ≤ (∑ i : Fin k, oscillation h (Icc (p i.1) (p (i.1 + 1)))) +
            oscillation h (Icc (p k) (p (k + 1))) :=
          add_le_add (ih hkpos hh_k) le_rfl
      _ = (∑ i : Fin k, oscillation h (Icc (p i.castSucc.1) (p (i.castSucc.1 + 1)))) +
            oscillation h (Icc (p (Fin.last k).1) (p ((Fin.last k).1 + 1))) := by
          simp

/-- Oscillation sum $O_{T, p}(h, [a, b])$ of `h` on `[a, b]` at level `p` with base `T`. -/
noncomputable def oscSum (T p : ℕ) (h : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∑ ℓ : Fin (T ^ p),
    oscillation h
      (Icc (a + (ℓ.1 : ℝ) / (T ^ p : ℝ) * (b - a))
           (a + ((ℓ.1 : ℝ) + 1) / (T ^ p : ℝ) * (b - a)))

/-- Definitional unfolding of `oscSum`. -/
lemma oscSum_def (T p : ℕ) (h : ℝ → ℝ) (a b : ℝ) :
    oscSum T p h a b =
      ∑ ℓ : Fin (T ^ p),
        oscillation h
          (Icc (a + (ℓ.1 : ℝ) / (T ^ p : ℝ) * (b - a))
               (a + ((ℓ.1 : ℝ) + 1) / (T ^ p : ℝ) * (b - a))) := by
  rfl

/-- At `p = 0`, `oscSum T 0 h a b = oscillation h (Icc a b)`. -/
@[simp]
theorem oscSum_zero (T : ℕ) (h : ℝ → ℝ) (a b : ℝ) :
    oscSum T 0 h a b = oscillation h (Icc a b) := by
  rw [oscSum_def]
  have h1 : T ^ 0 = 1 := pow_zero T
  rw [Fintype.sum_eq_single (⟨0, h1 ▸ Nat.zero_lt_one⟩ : Fin (T ^ 0))]
  · simp
  · intro ⟨i, hi⟩ hne
    exfalso; rw [h1] at hi; exact hne (Fin.ext (by omega))

/-- Nonnegativity of `oscSum`. -/
theorem oscSum_nonneg (T p : ℕ) (h : ℝ → ℝ) (a b : ℝ) : 0 ≤ oscSum T p h a b := by
  rw [oscSum_def]
  exact Finset.sum_nonneg fun _ _ ↦ oscillation_nonneg h _

/-- Subdivision identity splitting $O_{T, m+p}(h, [a, b])$ into $T^m$ blocks of level $p$. -/
theorem oscSum_Icc_subinterval_split {T : ℕ} (hT : 0 < T) (m p : ℕ) (h : ℝ → ℝ) (a b : ℝ) :
    oscSum T (m + p) h a b =
      ∑ ℓ : Fin (T ^ m),
        oscSum T p h
          (a + (ℓ.1 : ℝ) / (T ^ m : ℝ) * (b - a))
          (a + ((ℓ.1 : ℝ) + 1) / (T ^ m : ℝ) * (b - a)) := by
  rw [oscSum_def]; simp only [oscSum_def]
  have heq : T ^ (m + p) = T ^ m * T ^ p := pow_add T m p
  have hTp_pos : 0 < T ^ p := pow_pos hT p
  let e : Fin (T ^ m) × Fin (T ^ p) ≃ Fin (T ^ (m + p)) :=
    { toFun := fun p₀ ↦ ⟨p₀.1.1 * T ^ p + p₀.2.1, by
        rw [heq]; nlinarith [p₀.1.isLt, p₀.2.isLt]⟩
      invFun := fun q ↦ (⟨q.1 / T ^ p, (Nat.div_lt_iff_lt_mul hTp_pos).mpr (heq ▸ q.isLt)⟩,
        ⟨q.1 % T ^ p, Nat.mod_lt q.1 hTp_pos⟩)
      left_inv := fun ⟨ℓ₀, k₀⟩ ↦ Prod.ext
        (Fin.ext (by
          change (ℓ₀.1 * T ^ p + k₀.1) / T ^ p = ℓ₀.1
          rw [Nat.mul_comm, Nat.mul_add_div hTp_pos, Nat.div_eq_of_lt k₀.isLt, add_zero]))
        (Fin.ext (by
          change (ℓ₀.1 * T ^ p + k₀.1) % T ^ p = k₀.1
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k₀.isLt]))
      right_inv := fun q ↦ Fin.ext (by
        change (q.1 / T ^ p) * T ^ p + q.1 % T ^ p = q.1
        rw [mul_comm, Nat.div_add_mod]) }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hTm : (T ^ m : ℝ) ≠ 0 := by positivity
  have hTp : (T ^ p : ℝ) ≠ 0 := by positivity
  have hTmp : ((T ^ (m + p) : ℕ) : ℝ) ≠ 0 := by positivity
  have hval : ((e (ℓ, k)).1 : ℝ) = (ℓ.1 : ℝ) * (T ^ p : ℝ) + (k.1 : ℝ) := by
    change ((ℓ.1 * T ^ p + k.1 : ℕ) : ℝ) = _; push_cast; rfl
  have hpow_cast : ((T ^ (m + p) : ℕ) : ℝ) = (T ^ m : ℝ) * (T ^ p : ℝ) := by exact_mod_cast heq
  have h1 : a + ((e (ℓ, k)).1 : ℝ) / ((T ^ (m + p) : ℕ) : ℝ) * (b - a) =
      a + (ℓ.1 : ℝ) / (T ^ m : ℝ) * (b - a) +
        (k.1 : ℝ) / (T ^ p : ℝ) *
          (a + ((ℓ.1 : ℝ) + 1) / (T ^ m : ℝ) * (b - a) -
            (a + (ℓ.1 : ℝ) / (T ^ m : ℝ) * (b - a))) := by
    rw [hval, hpow_cast]; field_simp; ring
  have h2 : a + (((e (ℓ, k)).1 : ℝ) + 1) / ((T ^ (m + p) : ℕ) : ℝ) * (b - a) =
      a + (ℓ.1 : ℝ) / (T ^ m : ℝ) * (b - a) +
        ((k.1 : ℝ) + 1) / (T ^ p : ℝ) *
          (a + ((ℓ.1 : ℝ) + 1) / (T ^ m : ℝ) * (b - a) -
            (a + (ℓ.1 : ℝ) / (T ^ m : ℝ) * (b - a))) := by
    rw [hval, hpow_cast]; field_simp; ring
  push_cast at h1 h2 ⊢; rw [h1, h2]

/-- Subdivision identity $O_{T, p+1}(h, [a, b]) = \sum_\ell O_{T, 1}(h, J_\ell)$. -/
theorem oscSum_succ_eq_sum {T : ℕ} (hT : 0 < T) (p : ℕ) (h : ℝ → ℝ) (a b : ℝ) :
    oscSum T (p + 1) h a b =
      ∑ ℓ : Fin (T ^ p),
        oscSum T 1 h
          (a + (ℓ.1 : ℝ) / (T ^ p : ℝ) * (b - a))
          (a + ((ℓ.1 : ℝ) + 1) / (T ^ p : ℝ) * (b - a)) :=
  oscSum_Icc_subinterval_split hT p 1 h a b

/-- Single-step monotonicity $O_{T, p}(h, [a, b]) \le O_{T, p+1}(h, [a, b])$. -/
theorem oscSum_succ {T : ℕ} (hT : 0 < T) {p : ℕ} {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hh : ContinuousOn h (Icc a b)) : oscSum T p h a b ≤ oscSum T (p + 1) h a b := by
  rw [oscSum_succ_eq_sum hT p h a b, oscSum_def]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  let u := a + (ℓ.1 : ℝ) / (T ^ p : ℝ) * (b - a)
  let v := a + ((ℓ.1 : ℝ) + 1) / (T ^ p : ℝ) * (b - a)
  have hTp_pos : (0 : ℝ) < (T ^ p : ℝ) := pow_pos (Nat.cast_pos.mpr hT) p
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have huv : u ≤ v := by dsimp [u, v]; gcongr; linarith
  have hsub_Icc : Icc u v ⊆ Icc a b := by
    refine Icc_subset_Icc ?_ ?_
    · dsimp [u]
      have h0 : 0 ≤ (ℓ.1 : ℝ) / (T ^ p : ℝ) * (b - a) := by positivity [sub_nonneg.mpr hab]
      linarith
    · dsimp [v]
      have hℓ1 : ((ℓ.1 : ℝ) + 1) / (T ^ p : ℝ) ≤ 1 := by
        rw [div_le_one hTp_pos]; exact_mod_cast ℓ.isLt
      have := mul_le_mul_of_nonneg_right hℓ1 (sub_nonneg.mpr hab)
      linarith
  let pt : ℕ → ℝ := fun i ↦ u + (i : ℝ) / (T : ℝ) * (v - u)
  have hpt_mono : Monotone pt := fun i j hij ↦ by
    dsimp [pt]
    have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    have : 0 ≤ v - u := sub_nonneg.mpr huv
    gcongr
  have hpt0 : pt 0 = u := by simp [pt]
  have hptT : pt T = v := by dsimp [pt]; rw [div_self hT_pos.ne', one_mul, add_sub_cancel]
  have hle := oscillation_Icc_le_sum_fin hpt_mono hT (by rw [hpt0, hptT]; exact hh.mono hsub_Icc)
  rw [hpt0, hptT] at hle
  refine hle.trans_eq ?_
  rw [oscSum_def]
  let e : Fin T ≃ Fin (T ^ 1) := finCongr (pow_one T).symm
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_val : (e.symm k).1 = k.1 := rfl
  simp only [pt, u, v, pow_one, hk_val, Nat.cast_add, Nat.cast_one]

/-- Monotonicity of $O_{T, p}(h, [a, b])$ in the level $p$. -/
theorem oscSum_mono_p {T : ℕ} (hT : 0 < T) {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hh : ContinuousOn h (Icc a b)) {p q : ℕ} (hpq : p ≤ q) :
    oscSum T p h a b ≤ oscSum T q h a b := by
  induction q with
  | zero => rw [Nat.eq_zero_of_le_zero hpq]
  | succ q ih =>
    rcases Nat.eq_or_lt_of_le hpq with rfl | hlt
    · rfl
    · exact (ih (Nat.le_of_lt_succ hlt)).trans (oscSum_succ hT hab hh)

/-- Unconditional upper bound of `oscSum` by total variation in `ℝ≥0∞`. -/
theorem ennreal_ofReal_oscSum_le_eVariationOn (T p : ℕ) (h : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ENNReal.ofReal (oscSum T p h a b) ≤ eVariationOn h (Icc a b) := by
  rcases eq_or_ne (eVariationOn h (Icc a b)) ⊤ with htop | hbv
  · rw [htop]; exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal hbv, oscSum_def]
  let pt : ℕ → ℝ := fun k ↦ a + (k : ℝ) / (T ^ p : ℝ) * (b - a)
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [← oscSum_def, oscSum_zero]; exact oscillation_le_eVariationOn hbv
    · have h0p : 0 ^ p = 0 := zero_pow hp.ne'
      simp [h0p, ENNReal.toReal_nonneg]
  have hTp_pos : (0 : ℝ) < (T ^ p : ℝ) := pow_pos (Nat.cast_pos.mpr hT) p
  have hpt_mono : Monotone pt := fun i j hij ↦ by
    dsimp [pt]
    have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    have : 0 ≤ b - a := sub_nonneg.mpr hab
    gcongr
  have hsum_ev :
      ∑ k ∈ Finset.range (T ^ p), eVariationOn h (Icc (pt k) (pt (k + 1))) =
        eVariationOn h (Icc a b) := by
    have h0 : pt 0 = a := by simp [pt]
    have hn : pt (T ^ p) = b := by
      dsimp [pt]; rw [Nat.cast_pow, div_self hTp_pos.ne', one_mul, add_sub_cancel]
    simpa [h0, hn] using eVariationOn.sum' h hpt_mono (n := T ^ p)
  have hsub : ∀ ℓ : Fin (T ^ p), Icc (pt ℓ.1) (pt (ℓ.1 + 1)) ⊆ Icc a b := fun ℓ ↦ by
    refine Icc_subset_Icc ?_ ?_
    · dsimp [pt]
      have : 0 ≤ (ℓ.1 : ℝ) / (T ^ p : ℝ) * (b - a) := by positivity [sub_nonneg.mpr hab]
      linarith
    · dsimp [pt]; push_cast
      have hℓ1 : ((ℓ.1 : ℝ) + 1) / (T ^ p : ℝ) ≤ 1 := by
        rw [div_le_one hTp_pos]; exact_mod_cast ℓ.isLt
      have := mul_le_mul_of_nonneg_right hℓ1 (sub_nonneg.mpr hab)
      linarith
  have hbv_sub : ∀ ℓ ∈ Finset.range (T ^ p),
      eVariationOn h (Icc (pt ℓ) (pt (ℓ + 1))) ≠ ⊤ := fun ℓ hℓ ↦
    ne_top_of_le_ne_top hbv (eVariationOn.mono h (hsub ⟨ℓ, Finset.mem_range.mp hℓ⟩))
  have hosc_pt : ∑ ℓ : Fin (T ^ p),
        oscillation h (Icc (a + (ℓ.1 : ℝ) / (T ^ p : ℝ) * (b - a))
          (a + ((ℓ.1 : ℝ) + 1) / (T ^ p : ℝ) * (b - a))) =
      ∑ ℓ : Fin (T ^ p), oscillation h (Icc (pt ℓ.1) (pt (ℓ.1 + 1))) := by
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp only [pt, Nat.cast_add, Nat.cast_one]
  rw [hosc_pt]
  calc ∑ ℓ : Fin (T ^ p), oscillation h (Icc (pt ℓ.1) (pt (ℓ.1 + 1)))
      ≤ ∑ ℓ : Fin (T ^ p), (eVariationOn h (Icc (pt ℓ.1) (pt (ℓ.1 + 1)))).toReal :=
        Finset.sum_le_sum fun ℓ _ ↦
          oscillation_le_eVariationOn (ne_top_of_le_ne_top hbv (eVariationOn.mono h (hsub ℓ)))
    _ = ∑ ℓ ∈ Finset.range (T ^ p), (eVariationOn h (Icc (pt ℓ) (pt (ℓ + 1)))).toReal := by
        rw [Fin.sum_univ_eq_sum_range (fun ℓ ↦ (eVariationOn h (Icc (pt ℓ) (pt (ℓ + 1)))).toReal)]
    _ = (∑ ℓ ∈ Finset.range (T ^ p), eVariationOn h (Icc (pt ℓ) (pt (ℓ + 1)))).toReal := by
        rw [ENNReal.toReal_sum hbv_sub]
    _ = (eVariationOn h (Icc a b)).toReal := by rw [hsum_ev]

/-- Real upper bound $O_{T, p}(h, [a, b]) \le \mathrm{Var}(h, [a, b])$ for bounded-variation
functions. -/
theorem oscSum_le_eVariationOn (T p : ℕ) (h : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hbv : BoundedVariationOn h (Icc a b)) :
    oscSum T p h a b ≤ (eVariationOn h (Icc a b)).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hbv).mp (ennreal_ofReal_oscSum_le_eVariationOn T p h hab)

end OscillationAndSum

section GridOscillationHelpers

namespace GenAffineRFIF

/-- Left endpoint of `g.gridInterval r m i`. -/
noncomputable def gridLeft (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) : ℝ :=
  g.x (g.gridOwner r m i).castSucc + (g.gridOffset r m i : ℝ) * g.gridLen r m

/-- Right endpoint of `g.gridInterval r m i`. -/
noncomputable def gridRight (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) : ℝ :=
  g.x (g.gridOwner r m i).castSucc + ((g.gridOffset r m i : ℝ) + 1) * g.gridLen r m

/-- Definitional unfolding of `gridLeft`. -/
lemma gridLeft_def (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) :
    g.gridLeft r m i =
      g.x (g.gridOwner r m i).castSucc + (g.gridOffset r m i : ℝ) * g.gridLen r m := by
  rfl

/-- Definitional unfolding of `gridRight`. -/
lemma gridRight_def (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) :
    g.gridRight r m i =
      g.x (g.gridOwner r m i).castSucc + ((g.gridOffset r m i : ℝ) + 1) * g.gridLen r m := by
  rfl

/-- Representation of `gridInterval` as `Icc (gridLeft) (gridRight)`. -/
theorem gridInterval_eq_Icc (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) :
    g.gridInterval r m i = Icc (g.gridLeft r m i) (g.gridRight r m i) := by
  rw [g.gridInterval_def r m i, gridLeft_def, gridRight_def]

/-- Strict ordering `gridLeft < gridRight`. -/
theorem gridLeft_lt_gridRight (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) : g.gridLeft r m i < g.gridRight r m i := by
  rw [gridLeft_def, gridRight_def]; linarith [g.gridLen_pos r m]

/-- Length formula `gridRight - gridLeft = gridLen`. -/
theorem gridRight_sub_gridLeft (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) : g.gridRight r m i - g.gridLeft r m i = g.gridLen r m := by
  rw [gridLeft_def, gridRight_def]; ring

/-- Left endpoint of a child grid interval. -/
theorem gridLeft_gridChild (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) (c : Fin (g.period r)) :
    g.gridLeft r (m + 1) (g.gridChild r m i c) =
      g.gridLeft r m i + (c.1 : ℝ) / (g.period r : ℝ) * (g.gridRight r m i - g.gridLeft r m i) := by
  have hT_ne : (g.period r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (g.period_pos r)).ne'
  have hlen : g.gridLen r m = (g.period r : ℝ) * g.gridLen r (m + 1) := by
    rw [g.gridLen_succ, mul_div_cancel₀ _ hT_ne]
  rw [g.gridRight_sub_gridLeft r m i, gridLeft_def, gridLeft_def,
    g.gridOwner_gridChild, g.gridOffset_gridChild, Nat.cast_add, Nat.cast_mul, hlen]
  field_simp; ring

/-- Right endpoint of a child grid interval. -/
theorem gridRight_gridChild (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) (c : Fin (g.period r)) :
    g.gridRight r (m + 1) (g.gridChild r m i c) =
      g.gridLeft r m i +
        ((c.1 : ℝ) + 1) / (g.period r : ℝ) * (g.gridRight r m i - g.gridLeft r m i) := by
  have hT_ne : (g.period r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (g.period_pos r)).ne'
  have hlen : g.gridLen r m = (g.period r : ℝ) * g.gridLen r (m + 1) := by
    rw [g.gridLen_succ, mul_div_cancel₀ _ hT_ne]
  rw [g.gridRight_sub_gridLeft r m i, gridRight_def, gridLeft_def,
    g.gridOwner_gridChild, g.gridOffset_gridChild, Nat.cast_add, Nat.cast_mul, hlen]
  field_simp; ring

/-- Characterization of level-`(m+2)` grid intervals contained in $I_{r, i}^{m+1}$ as children. -/
theorem gridInterval_succ_subset_iff_exists_gridChild (g : GenAffineRFIF) (r : Fin g.sccCount)
    (m : ℕ) (i : Fin (g.gridCount r m)) (i' : Fin (g.gridCount r (m + 1))) :
    g.gridInterval r (m + 1) i' ⊆ g.gridInterval r m i ↔
      ∃ c : Fin (g.period r), i' = g.gridChild r m i c := by
  constructor
  · intro hsub
    obtain ⟨i₀, c, rfl⟩ := g.exists_gridChild_eq r m i'
    refine ⟨c, ?_⟩
    by_cases heq : i₀ = i
    · subst heq; rfl
    · exfalso
      obtain ⟨z, hz⟩ := g.gridInterval_interior_nonempty r (m + 1) (g.gridChild r m i₀ c)
      have hemp := g.gridInterval_disjoint_interior r m heq
      rw [interior_inter] at hemp
      exact (hemp ▸ ⟨interior_mono (g.gridInterval_gridChild_subset r m i₀ c) hz,
        interior_mono hsub hz⟩ : z ∈ (∅ : Set ℝ))
  · rintro ⟨c, rfl⟩
    exact g.gridInterval_gridChild_subset r m i c

/-- Subdivision of $O_{T_r, p+1}(h, I_{r, i}^{m+1})$ into child intervals $I_{r, i'}^{m+2}$. -/
theorem oscSum_gridInterval_succ (g : GenAffineRFIF) (r : Fin g.sccCount) (m p : ℕ)
    (h : ℝ → ℝ) (i : Fin (g.gridCount r m)) :
    oscSum (g.period r) (p + 1) h (g.gridLeft r m i) (g.gridRight r m i) =
      ∑ c : Fin (g.period r),
        oscSum (g.period r) p h
          (g.gridLeft r (m + 1) (g.gridChild r m i c))
          (g.gridRight r (m + 1) (g.gridChild r m i c)) := by
  have hadd := oscSum_Icc_subinterval_split (g.period_pos r) 1 p h
    (g.gridLeft r m i) (g.gridRight r m i)
  rw [Nat.add_comm 1 p] at hadd
  rw [hadd]
  let e : Fin (g.period r) ≃ Fin (g.period r ^ 1) := finCongr (pow_one _).symm
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hc : (e.symm c).1 = c.1 := rfl
  simp only [pow_one, hc, g.gridLeft_gridChild, g.gridRight_gridChild]

/-- Filtered-sum form of `oscSum_gridInterval_succ`. -/
theorem oscSum_gridInterval_succ_filter (g : GenAffineRFIF) (r : Fin g.sccCount) (m p : ℕ)
    (h : ℝ → ℝ) (i : Fin (g.gridCount r m)) :
    oscSum (g.period r) (p + 1) h (g.gridLeft r m i) (g.gridRight r m i) =
      ∑ i' ∈ by
          classical
          exact Finset.univ.filter fun j : Fin (g.gridCount r (m + 1)) ↦
            g.gridInterval r (m + 1) j ⊆ g.gridInterval r m i,
        oscSum (g.period r) p h (g.gridLeft r (m + 1) i') (g.gridRight r (m + 1) i') := by
  classical
  rw [g.oscSum_gridInterval_succ r m p h i]
  have himg : Finset.univ.image (fun c : Fin (g.period r) ↦ g.gridChild r m i c) =
      Finset.univ.filter fun j : Fin (g.gridCount r (m + 1)) ↦
        g.gridInterval r (m + 1) j ⊆ g.gridInterval r m i := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
      g.gridInterval_succ_subset_iff_exists_gridChild r m i j]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩
  rw [← himg, Finset.sum_image]
  intro c₁ _ c₂ _ heq
  exact (Prod.mk.inj (g.gridChild_injective r m (a₁ := (i, c₁)) (a₂ := (i, c₂)) heq)).2

end GenAffineRFIF

end GridOscillationHelpers

section TotalVariationLimit

theorem exists_mem_grid_Icc {T : ℕ} (hT : 0 < T) (p : ℕ) {a b x : ℝ} (hab : a < b)
    (hx : x ∈ Icc a b) :
    ∃ k : Fin (T ^ p),
      x ∈ Icc (a + (k.1 : ℝ) / (T ^ p : ℝ) * (b - a))
              (a + ((k.1 : ℝ) + 1) / (T ^ p : ℝ) * (b - a)) := by
  have hTp : 0 < T ^ p := pow_pos hT p
  have hTp_r : (0 : ℝ) < (T ^ p : ℝ) := by positivity
  let step : ℝ := (b - a) / (T ^ p : ℝ)
  have hstep : 0 < step := div_pos (sub_pos.mpr hab) hTp_r
  let k := min ⌊(x - a) / step⌋₊ (T ^ p - 1)
  have hk_lt : k < T ^ p := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hTp zero_lt_one)
  refine ⟨⟨k, hk_lt⟩, ?_⟩
  have hx0 : 0 ≤ (x - a) / step := div_nonneg (sub_nonneg.mpr hx.1) hstep.le
  have hmul : ∀ t : ℝ, t / (T ^ p : ℝ) * (b - a) = t * step := fun t ↦ by
    dsimp [step]; rw [div_mul_eq_mul_div, mul_div_assoc]
  rw [mem_Icc, hmul, hmul]; dsimp only
  rcases le_or_gt (T ^ p - 1) ⌊(x - a) / step⌋₊ with hge | hlt
  · have hk_eq : k = T ^ p - 1 := min_eq_right hge
    have hlo : ((T : ℝ) ^ p - 1) * step ≤ x - a := by
      have h1 : ((T ^ p - 1 : ℕ) : ℝ) ≤ (x - a) / step :=
        le_trans (by exact_mod_cast hge) (Nat.floor_le hx0)
      have h2 := (le_div_iff₀ hstep).mp h1
      rwa [Nat.cast_sub hTp, Nat.cast_pow, Nat.cast_one] at h2
    have hfull : (T : ℝ) ^ p * step = b - a := by dsimp [step]; exact mul_div_cancel₀ _ hTp_r.ne'
    have hk_r : (k : ℝ) = (T : ℝ) ^ p - 1 := by
      rw [hk_eq, Nat.cast_sub hTp, Nat.cast_pow, Nat.cast_one]
    rw [hk_r]
    exact ⟨by linarith, by rw [sub_add_cancel, hfull]; linarith [hx.2]⟩
  · have hk_eq : k = ⌊(x - a) / step⌋₊ := min_eq_left hlt.le
    have hlo := (le_div_iff₀ hstep).mp (Nat.floor_le hx0)
    have hhi := (div_lt_iff₀ hstep).mp (Nat.lt_floor_add_one ((x - a) / step))
    rw [hk_eq]
    exact ⟨by linarith, by linarith⟩

theorem grid_Icc_subset_Icc {T p : ℕ} (hT : 0 < T) {a b : ℝ} (hab : a ≤ b)
    (k : Fin (T ^ p)) :
    Icc (a + (k.1 : ℝ) / (T ^ p : ℝ) * (b - a))
        (a + ((k.1 : ℝ) + 1) / (T ^ p : ℝ) * (b - a)) ⊆ Icc a b := by
  have hTp_r : (0 : ℝ) < (T ^ p : ℝ) := pow_pos (Nat.cast_pos.mpr hT) p
  refine Icc_subset_Icc ?_ ?_
  · have : 0 ≤ (k.1 : ℝ) / (T ^ p : ℝ) * (b - a) := by positivity [sub_nonneg.mpr hab]
    linarith
  · have hk1 : ((k.1 : ℝ) + 1) / (T ^ p : ℝ) ≤ 1 := by
      rw [div_le_one hTp_r]; exact_mod_cast k.isLt
    have := mul_le_mul_of_nonneg_right hk1 (sub_nonneg.mpr hab)
    linarith

private lemma sum_Ico_sub_eq {F : ℕ → ℝ} {m n : ℕ} (h : m ≤ n) :
    ∑ k ∈ Finset.Ico m n, (F (k + 1) - F k) = F n - F m := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ k hmk ih => rw [Finset.sum_Ico_succ_top hmk, ih]; ring

/-- **Lemma `lem:VarOinfty`** (`L959-L961`): for any continuous `h` on `[a, b]` ($a < b$) and
integer base $T \ge 2$, $\lim_{p \to \infty} O_{T,p}(h, [a,b]) = \mathrm{Var}(h, [a,b])$
in $[0, \infty]$. -/
theorem tendsto_oscSum_eq_eVariationOn {T : ℕ} (hT : 2 ≤ T) {h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hh : ContinuousOn h (Icc a b)) :
    Tendsto (fun p ↦ ENNReal.ofReal (oscSum T p h a b)) atTop
      (𝓝 (eVariationOn h (Icc a b))) := by
  have hTpos : 0 < T := by omega
  rw [tendsto_order]
  refine ⟨fun v hv ↦ ?_, fun u hu ↦ ?_⟩
  · have hstrict : ∃ (n : ℕ) (u : ℕ → ℝ), StrictMonoOn u (Iic n) ∧ (∀ i ≤ n, u i ∈ Icc a b) ∧
        v < ∑ i ∈ Finset.range n, edist (h (u (i + 1))) (h (u i)) := by
      rw [eVariationOn.eVariationOn_eq_strictMonoOn, lt_iSup_iff] at hv
      rcases hv with ⟨⟨n, u, hum, hu_mem⟩, hlt⟩
      exact ⟨n, u, hum, fun i hi ↦ hu_mem i hi, hlt⟩
    rcases hstrict with ⟨n, u, hu_mono, hu_mem, hv_lt⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp at hv_lt
    have hv_ne_top : v ≠ ⊤ := ne_top_of_lt (hv_lt.trans_le
      ((eVariationOn.sum_le_of_monotoneOn_Iic
        (fun x hx y hy hxy ↦ hu_mono.monotoneOn hx hy hxy) hu_mem).trans le_top))
    let S : ℝ := ∑ i ∈ Finset.range n, |h (u (i + 1)) - h (u i)|
    have hS_enn : (∑ i ∈ Finset.range n, edist (h (u (i + 1))) (h (u i))) = ENNReal.ofReal S := by
      dsimp only [S]
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [edist_dist, Real.dist_eq]
    rw [hS_enn] at hv_lt
    have hv_real : v.toReal < S := (ENNReal.lt_ofReal_iff_toReal_lt hv_ne_top).mp hv_lt
    let δ_val : ℝ := (S - v.toReal) / (3 * (n : ℝ))
    have hδ_pos : 0 < δ_val := by dsimp [δ_val]; positivity
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous hh
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := huc δ_val hδ_pos
    let gaps : Finset ℝ := (Finset.range n).image fun i ↦ u (i + 1) - u i
    have hg_ne : gaps.Nonempty :=
      ⟨u 1 - u 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn_pos, rfl⟩⟩
    let η : ℝ := gaps.min' hg_ne
    have hη_pos : 0 < η := (Finset.lt_min'_iff _ _).mpr fun d hd ↦ by
      rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
      have hi' := Finset.mem_range.mp hi
      exact sub_pos.mpr (hu_mono (by simp only [mem_Iic]; omega) (by simp only [mem_Iic]; omega)
        (Nat.lt_succ_self i))
    have htend : Tendsto (fun p : ℕ ↦ (b - a) / (T : ℝ) ^ p) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (by omega : 1 < T)))
    obtain ⟨P, hP⟩ := eventually_atTop.mp (htend.eventually_lt_const (lt_min hη_pos hδ_uc_pos))
    refine eventually_atTop.mpr ⟨P, fun p hp ↦ ?_⟩
    let step : ℝ := (b - a) / (T : ℝ) ^ p
    have hstep_η : step < η := (hP p hp).trans_le (min_le_left _ _)
    have hstep_uc : step < δ_uc := (hP p hp).trans_le (min_le_right _ _)
    have hstep_pos : 0 < step := div_pos (sub_pos.mpr hab) (pow_pos (Nat.cast_pos.mpr hTpos) p)
    let g : ℕ → ℝ := fun k ↦ a + (k : ℝ) * step
    have hg_eq : ∀ k : ℕ, g k = a + (k : ℝ) / (T ^ p : ℝ) * (b - a) := fun k ↦ by
      dsimp [g, step]; rw [div_mul_eq_mul_div, mul_div_assoc]
    let J : Fin (T ^ p) → Set ℝ := fun k ↦ Icc (g k.1) (g (k.1 + 1))
    have hJ_eq : ∀ k : Fin (T ^ p),
        J k = Icc (a + (k.1 : ℝ) / (T ^ p : ℝ) * (b - a))
                  (a + ((k.1 : ℝ) + 1) / (T ^ p : ℝ) * (b - a)) := fun k ↦ by
      dsimp [J]; rw [hg_eq k.1, hg_eq (k.1 + 1)]; push_cast; rfl
    have hJ_sub : ∀ k : Fin (T ^ p), J k ⊆ Icc a b := fun k ↦
      (hJ_eq k).symm ▸ grid_Icc_subset_Icc hTpos hab.le k
    have hex : ∀ i : Fin (n + 1), ∃ k : Fin (T ^ p), u i.1 ∈ J k := fun i ↦ by
      obtain ⟨k, hk⟩ := exists_mem_grid_Icc hTpos p hab (hu_mem i.1 (Nat.lt_succ_iff.mp i.2))
      exact ⟨k, (hJ_eq k).symm ▸ hk⟩
    choose ℓ hℓ_mem using hex
    have hℓ_mono : ∀ i : Fin n, (ℓ i.castSucc).1 < (ℓ i.succ).1 := fun i ↦ by
      by_contra hnot
      have hge : (ℓ i.succ).1 ≤ (ℓ i.castSucc).1 := not_lt.mp hnot
      have hmem1 := hℓ_mem i.castSucc
      have hmem2 := hℓ_mem i.succ
      have hgap : η ≤ u (i.1 + 1) - u i.1 := Finset.min'_le _ _
        (Finset.mem_image.mpr ⟨i.1, Finset.mem_range.mpr i.isLt, rfl⟩)
      rcases eq_or_lt_of_le hge with heq | hgt
      · rw [Fin.ext heq] at hmem2
        dsimp [J, g] at hmem1 hmem2; push_cast at hmem1 hmem2
        have hstep_eq : a + (((ℓ i.castSucc).1 : ℝ) + 1) * step =
            a + ((ℓ i.castSucc).1 : ℝ) * step + step := by ring
        linarith [hmem1.1, hmem1.2, hmem2.1, hmem2.2]
      · have hcast : ((ℓ i.succ).1 + 1 : ℝ) ≤ ((ℓ i.castSucc).1 : ℝ) := by exact_mod_cast hgt
        dsimp [J, g] at hmem1 hmem2; push_cast at hmem1 hmem2
        have hlt_u : u (i.1 + 1) ≤ u i.1 := by nlinarith [hmem1.1, hmem2.2]
        linarith
    have htri_pt : ∀ i : Fin (n + 1), |h (u i.1) - h (g (ℓ i).1)| < δ_val := fun i ↦ by
      have hmem := hℓ_mem i; dsimp [J, g] at hmem; push_cast at hmem
      refine hδ_uc (u i.1) (hu_mem i.1 (Nat.lt_succ_iff.mp i.2)) (g (ℓ i).1)
        (hJ_sub (ℓ i) (left_mem_Icc.mpr (by dsimp [g]; push_cast; linarith [hmem.1, hmem.2]))) ?_
      rw [Real.dist_eq, abs_of_nonneg (by dsimp [g]; linarith [hmem.1])]
      dsimp [g]; linarith [hmem.2]
    let F : ℕ → ℝ := fun k ↦
      oscillation h (Icc (a + (k : ℝ) / (T ^ p : ℝ) * (b - a))
        (a + ((k : ℝ) + 1) / (T ^ p : ℝ) * (b - a)))
    have htele : ∀ i : Fin n,
        |h (g (ℓ i.succ).1) - h (g (ℓ i.castSucc).1)| ≤
          ∑ k ∈ Finset.Ico (ℓ i.castSucc).1 (ℓ i.succ).1, F k := fun i ↦ by
      have h_abs : |h (g (ℓ i.succ).1) - h (g (ℓ i.castSucc).1)| ≤
          ∑ k ∈ Finset.Ico (ℓ i.castSucc).1 (ℓ i.succ).1, |h (g (k + 1)) - h (g k)| := by
        rw [← sum_Ico_sub_eq (F := fun k ↦ h (g k)) (hℓ_mono i).le]
        exact Finset.abs_sum_le_sum_abs _ _
      refine h_abs.trans (Finset.sum_le_sum fun k hk ↦ ?_)
      let kf : Fin (T ^ p) := ⟨k, (Finset.mem_Ico.mp hk).2.trans (ℓ i.succ).isLt⟩
      have hg_le : g k ≤ g (k + 1) := by dsimp [g]; push_cast; linarith
      change _ ≤ F k; dsimp [F]; rw [← hJ_eq kf]
      exact abs_sub_le_oscillation isCompact_Icc (hh.mono (hJ_sub kf))
        (right_mem_Icc.mpr hg_le) (left_mem_Icc.mpr hg_le)
    have hmono_pt : ∀ u₁ u₂ : Fin (n + 1), u₁ ≤ u₂ → (ℓ u₁).1 ≤ (ℓ u₂).1 := fun u₁ u₂ hu₁₂ ↦ by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hu₁₂
      have hrec : ∀ m : ℕ, (hm : u₁.1 + m < n + 1) →
          (ℓ u₁).1 ≤ (ℓ ⟨u₁.1 + m, hm⟩).1 := fun m ↦ by
        induction m with
        | zero => intro hm; simp
        | succ m ih =>
          intro hm
          exact (ih (by omega)).trans (hℓ_mono ⟨u₁.1 + m, by omega⟩).le
      have hfin : (⟨u₁.1 + d, hd ▸ u₂.isLt⟩ : Fin (n + 1)) = u₂ := Fin.ext hd.symm
      exact hfin ▸ hrec d (hd ▸ u₂.isLt)
    have hdisj : ∀ i j : Fin n, i ≠ j →
        Disjoint (Finset.Ico (ℓ i.castSucc).1 (ℓ i.succ).1)
          (Finset.Ico (ℓ j.castSucc).1 (ℓ j.succ).1) := fun i j hij ↦ by
      wlog hlt : i < j generalizing i j
      · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      have hle_ij := hmono_pt i.succ j.castSucc (Nat.succ_le_of_lt hlt)
      rw [Finset.disjoint_left]; intro k hk1 hk2; rw [Finset.mem_Ico] at hk1 hk2; omega
    have hsum_Ico_le :
        ∑ i : Fin n, ∑ k ∈ Finset.Ico (ℓ i.castSucc).1 (ℓ i.succ).1, F k ≤
          ∑ k ∈ Finset.range (T ^ p), F k := by
      rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ hdisj i j hij)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
        (fun _ _ _ ↦ oscillation_nonneg h _)
      rcases Finset.mem_biUnion.mp hk with ⟨i, _, hki⟩
      exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hki).2.trans (ℓ i.succ).isLt)
    have hosc_eq : oscSum T p h a b = ∑ k ∈ Finset.range (T ^ p), F k := by
      rw [oscSum_def, Fin.sum_univ_eq_sum_range F]
    have hosc_bound : S < oscSum T p h a b + 2 * (n : ℝ) * δ_val := calc
      S = ∑ i : Fin n, |h (u (i.1 + 1)) - h (u i.1)| := by
          dsimp [S]; rw [Fin.sum_univ_eq_sum_range (fun i ↦ |h (u (i + 1)) - h (u i)|)]
      _ < ∑ i : Fin n, (|h (g (ℓ i.succ).1) - h (g (ℓ i.castSucc).1)| + 2 * δ_val) := by
          refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ fun i _ ↦ ?_
          have h1 := htri_pt i.castSucc; rw [Fin.val_castSucc] at h1
          have h2 := htri_pt i.succ; rw [Fin.val_succ] at h2
          have htri : |h (u (i.1 + 1)) - h (u i.1)| ≤
              |h (u (i.1 + 1)) - h (g (ℓ i.succ).1)| +
              |h (g (ℓ i.succ).1) - h (g (ℓ i.castSucc).1)| +
              |h (u i.1) - h (g (ℓ i.castSucc).1)| := by
            calc |h (u (i.1 + 1)) - h (u i.1)|
                ≤ |h (u (i.1 + 1)) - h (g (ℓ i.succ).1)| +
                    |h (g (ℓ i.succ).1) - h (u i.1)| := abs_sub_le _ _ _
              _ ≤ |h (u (i.1 + 1)) - h (g (ℓ i.succ).1)| +
                    (|h (g (ℓ i.succ).1) - h (g (ℓ i.castSucc).1)| +
                     |h (g (ℓ i.castSucc).1) - h (u i.1)|) :=
                    add_le_add le_rfl (abs_sub_le _ _ _)
              _ = _ := by rw [abs_sub_comm (h (g (ℓ i.castSucc).1)) (h (u i.1))]; ring
          linarith
      _ = (∑ i : Fin n, |h (g (ℓ i.succ).1) - h (g (ℓ i.castSucc).1)|) + 2 * (n : ℝ) * δ_val := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      _ ≤ oscSum T p h a b + 2 * (n : ℝ) * δ_val := by
          rw [hosc_eq]
          exact add_le_add ((Finset.sum_le_sum fun i _ ↦ htele i).trans hsum_Ico_le) le_rfl
    have hv_lt_osc : v.toReal < oscSum T p h a b := by
      have h2n : 2 * (n : ℝ) * δ_val = (2 / 3) * (S - v.toReal) := by
        dsimp [δ_val]; have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_pos).ne'; field_simp
      linarith
    rw [← ENNReal.ofReal_toReal hv_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hv_lt_osc)).mpr
      hv_lt_osc
  · exact eventually_atTop.mpr ⟨0, fun p _ ↦
      (ennreal_ofReal_oscSum_le_eVariationOn T p h hab.le).trans_lt hu⟩

end TotalVariationLimit

end Papers.arxiv_2510_02754
