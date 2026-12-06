module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpita Mal, "Joint numerical radius of
   Tuples: Extreme points, subdifferential set and Gateaux derivative", arXiv:2507.04700,
   https://arxiv.org/abs/2507.04700v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04700.Subdifferential

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Birkhoff–James Orthogonality and Hilbert Space Specializations for `(L(X)^d, w_p(·))`

Formalization of Section 3 (Corollaries 3.5–3.9) of Arpita Mal,
*Joint numerical radius of Tuples: Extreme points, subdifferential set and Gateaux derivative*
(`arXiv:2507.04700v1`, lines 396–466).

## Main declarations

* `Papers.arxiv_2507_04700.isBirkhoffOrthogonal_subspace_iff` (Corollary 3.5):
  characterization of Birkhoff–James orthogonality `T ⊥_{BJ} V` to a subspace `V ≤ Z`.
* `Papers.arxiv_2507_04700.isBirkhoffOrthogonal_coord_iff` (Corollary 3.6):
  characterization of coordinate-wise scalar perturbation orthogonality `w_p(T + λ S) ≥ w_p(T)`.
* `Papers.arxiv_2507_04700.isBirkhoffOrthogonal_subspace_p2_iff` (Corollary 3.7):
  specialization of Corollary 3.5 to `p = 2`.
* `Papers.arxiv_2507_04700.supportingSet_hilbert_p2`,
  `Papers.arxiv_2507_04700.rightGateaux_hilbert_p2`,
  `Papers.arxiv_2507_04700.isGreatest_rightGateaux_hilbert_p2`,
  `Papers.arxiv_2507_04700.leftGateaux_hilbert_p2`,
  `Papers.arxiv_2507_04700.isLeast_leftGateaux_hilbert_p2` (Corollary 3.8):
  Hilbert space `p = 2` subdifferential and one-sided Gâteaux derivatives.
* `Papers.arxiv_2507_04700.isBirkhoffOrthogonal_hilbert_p2_iff` (Corollary 3.9):
  Hilbert space `p = 2` Birkhoff–James orthogonality to a subspace `V ≤ Z`.
* `Papers.arxiv_2507_04700.isBirkhoffOrthogonal_subspace_witness`: non-degenerate
  joint-hypothesis witness on `EuclideanSpace ℂ (Fin 2)` with `d = 2` and `p = 2`.

## Source correspondence

Read against `subdiff.tex` (Section 3, lines 396–466):
* Lines 398–414: `isBirkhoffOrthogonal_subspace_iff`.
* Lines 418–425: `isBirkhoffOrthogonal_coord_iff`.
* Lines 429–436: `isBirkhoffOrthogonal_subspace_p2_iff`.
* Lines 440–455: `supportingSet_hilbert_p2`, `rightGateaux_hilbert_p2`,
  `isGreatest_rightGateaux_hilbert_p2`, `leftGateaux_hilbert_p2`,
  `isLeast_leftGateaux_hilbert_p2`.
* Lines 458–465: `isBirkhoffOrthogonal_hilbert_p2_iff`.

## Formalization notes

Corollary 3.8 omits the hypothesis `T ≠ 0` (equivalently `w_2(T) ≠ 0`),
which is required so that `w_2(T)^{-1}` is nonzero. See `Papers/arxiv_2507_04700/README.md`
(`## Formalization Notes`).
-/

namespace Papers.arxiv_2507_04700

public section

open scoped InnerProductSpace
open ContinuousLinearMap

section OrthogonalityAndHilbert

variable (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedSpace.IsNumericalRadiusNorm 𝕜 X] {d : ℕ} {p : ℝ} [Fact (1 < p)]

/-- **Corollary 3.5 (Birkhoff–James orthogonality to a subspace)**:
When `dim X < ∞`, `V ≤ JointNumRadTuple 𝕜 X d p`, and `T ∉ V`, `w_p(T + S) ≥ w_p(T)` for all
`S ∈ V` if and only if there exist `n`, `t_j > 0` with `∑ t_j = 1`, `x_j ∈ E_X`, `x_j* ∈ E_{X*}`,
and `(x_j, x_j*) ∈ M_{w_p}(T)` such that
`∑_j ∑_i t_j conj(x_j*(T_i x_j)) |x_j*(T_i x_j)|^{p-2} x_j*(S_i x_j) = 0` for all `S ∈ V`. -/
theorem isBirkhoffOrthogonal_subspace_iff [FiniteDimensional 𝕜 X] [Nontrivial X] [NeZero d]
    (V : Submodule 𝕜 (JointNumRadTuple 𝕜 X d p))
    {T : JointNumRadTuple 𝕜 X d p} (hTV : T ∉ V) :
    (∀ S ∈ V, ‖T‖ ≤ ‖T + S‖) ↔
      ∃ (n : ℕ) (t : Fin n → ℝ) (x : Fin n → X) (xStar : Fin n → StrongDual 𝕜 X)
        (_ : ∀ j : Fin n, (x j, xStar j) ∈ attainingSet 𝕜 T),
        (∀ j : Fin n, 0 < t j) ∧ (∑ j : Fin n, t j = 1) ∧
        (∀ j : Fin n, x j ∈ unitBallExt 𝕜 X) ∧
        (∀ j : Fin n, xStar j ∈ dualUnitBallExt 𝕜 X) ∧
        ∀ S ∈ V, ∑ j : Fin n, ∑ i : Fin d,
          (t j : 𝕜) * (star (xStar j (T.toTuple i (x j))) *
            ((‖xStar j (T.toTuple i (x j))‖ ^ (p - 2) : ℝ) : 𝕜) *
            xStar j (S.toTuple i (x j))) = 0 := by
  have hT_ne : T ≠ 0 := fun h0 ↦ hTV (h0 ▸ V.zero_mem)
  have hT_pos : 0 < ‖T‖ := (norm_pos_iff (a := T)).mpr hT_ne
  have hTp1_pos : 0 < ‖T‖ ^ (p - 1) := Real.rpow_pos_of_pos hT_pos _
  constructor
  · intro horth
    have hV_closed : IsClosed (V : Set (JointNumRadTuple 𝕜 X d p)) :=
      Submodule.isClosed_of_finiteDimensional V
    let _ : NormedAddCommGroup (JointNumRadTuple 𝕜 X d p ⧸ V) :=
      Submodule.Quotient.normedAddCommGroup V
    let _ : NormedSpace 𝕜 (JointNumRadTuple 𝕜 X d p ⧸ V) :=
      Submodule.Quotient.normedSpace V 𝕜
    let qCLM : JointNumRadTuple 𝕜 X d p →L[𝕜] (JointNumRadTuple 𝕜 X d p ⧸ V) :=
      LinearMap.mkContinuous (Submodule.mkQ V) 1 fun x ↦ by
        simpa using Submodule.Quotient.norm_mk_le (S := V) x
    have hq_ne : Submodule.mkQ V T ≠ 0 :=
      mt (Submodule.Quotient.mk_eq_zero V).mp hTV
    obtain ⟨φ₀, hφ₀_norm, hφ₀_val⟩ :=
      exists_dual_vector 𝕜 (Submodule.mkQ V T) (norm_ne_zero_iff.mpr hq_ne)
    let g : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p) := φ₀.comp qCLM
    have hq_norm_eq : ‖Submodule.mkQ V T‖ = ‖T‖ := by
      refine le_antisymm (Submodule.Quotient.norm_mk_le (S := V) T) ?_
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨m, hm_eq, hm_lt⟩ := Submodule.Quotient.norm_mk_lt (Submodule.mkQ V T) hε
      have hm_sub : m - T ∈ V :=
        (Submodule.Quotient.eq V).mp (hm_eq.trans (Submodule.mkQ_apply V T))
      have hle : ‖T‖ ≤ ‖m‖ := by
        simpa [add_sub_cancel] using horth (m - T) hm_sub
      exact hle.trans hm_lt.le
    have hg_supp : g ∈ supportingSet 𝕜 T := by
      rw [mem_supportingSet_iff]
      refine ⟨le_antisymm ?_ ?_, ?_⟩
      · calc ‖g‖ ≤ ‖φ₀‖ * ‖qCLM‖ := φ₀.opNorm_comp_le qCLM
          _ ≤ 1 * 1 := mul_le_mul hφ₀_norm.le
                (LinearMap.mkContinuous_norm_le _ zero_le_one _)
                (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · have hop := g.le_opNorm T
        have hgT : g T = (‖T‖ : 𝕜) := by
          change φ₀ (Submodule.mkQ V T) = (‖T‖ : 𝕜)
          rw [hφ₀_val, hq_norm_eq]
        rw [hgT, RCLike.norm_ofReal, abs_of_nonneg hT_pos.le] at hop
        nlinarith
      · change φ₀ (Submodule.mkQ V T) = (‖T‖ : 𝕜)
        rw [hφ₀_val, hq_norm_eq]
    have hgV : ∀ S ∈ V, g S = 0 := fun S hS ↦ by
      change φ₀ (Submodule.mkQ V S) = 0
      rw [(Submodule.mkQ_apply V S).trans ((Submodule.Quotient.mk_eq_zero V).mpr hS), map_zero]
    rw [supportingSet_eq_convexHull_subdiffGeneratorSet 𝕜 hT_ne,
      mem_convexHull_iff_exists_fintype] at hg_supp
    obtain ⟨ι, _, w, f, hw_nn, hw_sum, hf_mem, hg_eq⟩ := hg_supp
    classical
    let ι' := {k : ι // 0 < w k}
    let e : Fin (Fintype.card ι') ≃ ι' := (Fintype.equivFin ι').symm
    let n : ℕ := Fintype.card ι'
    let t : Fin n → ℝ := fun j ↦ w (e j).1
    have ht_pos : ∀ j : Fin n, 0 < t j := fun j ↦ (e j).2
    have ht_sum : ∑ j : Fin n, t j = 1 := by
      rw [Equiv.sum_comp e (fun k : ι' ↦ w k.1), ← hw_sum]
      refine Finset.sum_of_injOn Subtype.val Subtype.val_injective.injOn
        (fun _ _ ↦ Finset.mem_univ _) (fun k _ hk ↦ ?_) (fun _ _ ↦ rfl)
      by_contra hne
      have hpos : 0 < w k := lt_of_le_of_ne (hw_nn k) (Ne.symm hne)
      exact hk ⟨⟨k, hpos⟩, Finset.mem_univ _, rfl⟩
    have hf_sub : ∀ j : Fin n, f (e j).1 ∈ subdiffGeneratorSet 𝕜 T := fun j ↦ hf_mem (e j).1
    choose x xStar hatt hx_ext hxStar_ext hf_repr using hf_sub
    refine ⟨n, t, x, xStar, hatt, ht_pos, ht_sum, hx_ext, hxStar_ext, fun S hS ↦ ?_⟩
    have hgS : g S = 0 := hgV S hS
    rw [← hg_eq] at hgS
    have hsum_eq : ∑ j : Fin n, t j • f (e j).1 = ∑ k : ι, w k • f k := by
      rw [Equiv.sum_comp e (fun k : ι' ↦ w k.1 • f k.1)]
      refine Finset.sum_of_injOn Subtype.val Subtype.val_injective.injOn
        (fun _ _ ↦ Finset.mem_univ _) (fun k _ hk ↦ ?_) (fun _ _ ↦ rfl)
      have hw0 : w k = 0 := by
        by_contra hne
        have hpos : 0 < w k := lt_of_le_of_ne (hw_nn k) (Ne.symm hne)
        exact hk ⟨⟨k, hpos⟩, Finset.mem_univ _, rfl⟩
      simp [hw0]
    rw [← hsum_eq, sum_apply] at hgS
    simp only [smul_apply, RCLike.real_smul_eq_coe_mul, hf_repr, rankOneTupleFunctional_apply,
      smul_eq_mul, Finset.mul_sum] at hgS
    have hfactor : (((‖T‖ ^ (p - 1))⁻¹ : ℝ) : 𝕜) *
        ∑ j : Fin n, ∑ i : Fin d, (t j : 𝕜) *
          (star (xStar j (T.toTuple i (x j))) *
            ((‖xStar j (T.toTuple i (x j))‖ ^ (p - 2) : ℝ) : 𝕜) *
            xStar j (S.toTuple i (x j))) = 0 := by
      rw [Finset.mul_sum]
      calc ∑ j : Fin n, (((‖T‖ ^ (p - 1))⁻¹ : ℝ) : 𝕜) *
            ∑ i : Fin d, (t j : 𝕜) *
              (star (xStar j (T.toTuple i (x j))) *
                ((‖xStar j (T.toTuple i (x j))‖ ^ (p - 2) : ℝ) : 𝕜) *
                xStar j (S.toTuple i (x j)))
          = ∑ j : Fin n, ∑ i : Fin d, (t j : 𝕜) *
              ((((‖T‖ ^ (p - 1))⁻¹ : ℝ) : 𝕜) *
                (star (xStar j (T.toTuple i (x j))) *
                  ((‖xStar j (T.toTuple i (x j))‖ ^ (p - 2) : ℝ) : 𝕜) *
                  xStar j (S.toTuple i (x j)))) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 := hgS
    exact mul_left_cancel₀ (RCLike.ofReal_ne_zero.mpr (inv_ne_zero hTp1_pos.ne'))
      (hfactor.trans (mul_zero _).symm)
  · rintro ⟨n, t, x, xStar, hatt, ht_pos, ht_sum, hx_ext, hxStar_ext, horth⟩ S hS
    let f_j : Fin n → StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p) := fun j ↦
      (((‖T‖ ^ (p - 1))⁻¹ : ℝ) : 𝕜) •
        rankOneTupleFunctional (p := p) 𝕜
          (fun i : Fin d ↦ star (xStar j (T.toTuple i (x j))) *
            ((‖xStar j (T.toTuple i (x j))‖ ^ (p - 2) : ℝ) : 𝕜))
          ((mem_attainingSet_iff 𝕜).mp (hatt j)).1
    let f : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p) := ∑ j : Fin n, t j • f_j j
    have hf_supp : f ∈ supportingSet 𝕜 T := by
      have hf_co : f ∈ convexHull ℝ (subdiffGeneratorSet 𝕜 T) := by
        rw [mem_convexHull_iff_exists_fintype]
        exact ⟨Fin n, inferInstance, t, f_j, fun j ↦ (ht_pos j).le, ht_sum,
          fun j ↦ ⟨x j, xStar j, hatt j, hx_ext j, hxStar_ext j, rfl⟩, rfl⟩
      rwa [← supportingSet_eq_convexHull_subdiffGeneratorSet 𝕜 hT_ne] at hf_co
    have hfS : f S = 0 := by
      simp only [f, f_j, sum_apply, smul_apply, rankOneTupleFunctional_apply,
        RCLike.real_smul_eq_coe_mul, smul_eq_mul, Finset.mul_sum]
      calc ∑ j : Fin n, ∑ i : Fin d, (t j : 𝕜) *
            ((((‖T‖ ^ (p - 1))⁻¹ : ℝ) : 𝕜) *
              (star (xStar j (T.toTuple i (x j))) *
                ((‖xStar j (T.toTuple i (x j))‖ ^ (p - 2) : ℝ) : 𝕜) *
                xStar j (S.toTuple i (x j))))
          = (((‖T‖ ^ (p - 1))⁻¹ : ℝ) : 𝕜) *
              ∑ j : Fin n, ∑ i : Fin d, (t j : 𝕜) *
                (star (xStar j (T.toTuple i (x j))) *
                  ((‖xStar j (T.toTuple i (x j))‖ ^ (p - 2) : ℝ) : 𝕜) *
                  xStar j (S.toTuple i (x j))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 := by rw [horth S hS, mul_zero]
    rw [mem_supportingSet_iff] at hf_supp
    calc ‖T‖ = ‖(‖T‖ : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_of_nonneg hT_pos.le]
      _ = ‖f (T + S)‖ := by rw [map_add, hf_supp.2, hfS, add_zero]
      _ ≤ ‖f‖ * ‖T + S‖ := f.le_opNorm (T + S)
      _ = 1 * ‖T + S‖ := by rw [hf_supp.1]
      _ = ‖T + S‖ := one_mul _

/-- **Corollary 3.6 (coordinate-wise scalar perturbation orthogonality)**:
When `dim X < ∞` and `T ∉ { (λ_1 S_1, ..., λ_d S_d) | λ ∈ 𝕜^d }`, `w_p(T + λ S) ≥ w_p(T)` for
all `λ : Fin d → 𝕜` if and only if for every `1 ≤ i ≤ d`,
`∑_{j=1}^n t_j conj(x_j*(T_i x_j)) |x_j*(T_i x_j)|^{p-2} x_j*(S_i x_j) = 0`. -/
theorem isBirkhoffOrthogonal_coord_iff [FiniteDimensional 𝕜 X] [Nontrivial X] [NeZero d]
    {T S : JointNumRadTuple 𝕜 X d p}
    (hT : T ∉ ({U : JointNumRadTuple 𝕜 X d p |
      ∃ lam : Fin d → 𝕜, U = ⟨fun i ↦ lam i • S.toTuple i⟩} : Set _)) :
    (∀ lam : Fin d → 𝕜, ‖T‖ ≤ ‖T + ⟨fun i ↦ lam i • S.toTuple i⟩‖) ↔
      ∃ (n : ℕ) (t : Fin n → ℝ) (x : Fin n → X) (xStar : Fin n → StrongDual 𝕜 X)
        (_ : ∀ j : Fin n, (x j, xStar j) ∈ attainingSet 𝕜 T),
        (∀ j : Fin n, 0 < t j) ∧ (∑ j : Fin n, t j = 1) ∧
        (∀ j : Fin n, x j ∈ unitBallExt 𝕜 X) ∧
        (∀ j : Fin n, xStar j ∈ dualUnitBallExt 𝕜 X) ∧
        ∀ i : Fin d, ∑ j : Fin n,
          (t j : 𝕜) * (star (xStar j (T.toTuple i (x j))) *
            ((‖xStar j (T.toTuple i (x j))‖ ^ (p - 2) : ℝ) : 𝕜) *
            xStar j (S.toTuple i (x j))) = 0 := by
  let V : Submodule 𝕜 (JointNumRadTuple 𝕜 X d p) :=
    { carrier := {U | ∃ lam : Fin d → 𝕜, U = ⟨fun i ↦ lam i • S.toTuple i⟩}
      add_mem' := by
        rintro _ _ ⟨lam₁, rfl⟩ ⟨lam₂, rfl⟩
        refine ⟨lam₁ + lam₂, ?_⟩
        ext i w
        simp [add_smul]
      zero_mem' := ⟨0, by ext i w; simp⟩
      smul_mem' := by
        rintro c _ ⟨lam, rfl⟩
        refine ⟨c • lam, ?_⟩
        ext i w
        simp [mul_smul] }
  have hiff := isBirkhoffOrthogonal_subspace_iff 𝕜 (V := V) hT
  have hV_iff : (∀ lam : Fin d → 𝕜, ‖T‖ ≤ ‖T + ⟨fun i ↦ lam i • S.toTuple i⟩‖) ↔
      (∀ U ∈ V, ‖T‖ ≤ ‖T + U‖) :=
    ⟨fun h _ ⟨lam, hU⟩ ↦ hU ▸ h lam, fun h lam ↦ h _ ⟨lam, rfl⟩⟩
  refine hV_iff.trans (hiff.trans ⟨?_, ?_⟩)
  · rintro ⟨n, t, x, xStar, hatt, ht_pos, ht_sum, hx_ext, hxStar_ext, horth⟩
    refine ⟨n, t, x, xStar, hatt, ht_pos, ht_sum, hx_ext, hxStar_ext, fun i ↦ ?_⟩
    have hV_single : (⟨Pi.single i (S.toTuple i)⟩ : JointNumRadTuple 𝕜 X d p) ∈ V := by
      refine ⟨Pi.single i 1, ?_⟩
      ext k w
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    have hsum := horth ⟨Pi.single i (S.toTuple i)⟩ hV_single
    refine Eq.trans ?_ hsum
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  · rintro ⟨n, t, x, xStar, hatt, ht_pos, ht_sum, hx_ext, hxStar_ext, horth⟩
    refine ⟨n, t, x, xStar, hatt, ht_pos, ht_sum, hx_ext, hxStar_ext, ?_⟩
    rintro _ ⟨lam, rfl⟩
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hterm : ∑ j : Fin n, (t j : 𝕜) *
        (star (xStar j (T.toTuple i (x j))) *
          ((‖xStar j (T.toTuple i (x j))‖ ^ (p - 2) : ℝ) : 𝕜) *
          xStar j ((lam i • S.toTuple i) (x j))) =
        lam i * ∑ j : Fin n, (t j : 𝕜) *
          (star (xStar j (T.toTuple i (x j))) *
            ((‖xStar j (T.toTuple i (x j))‖ ^ (p - 2) : ℝ) : 𝕜) *
            xStar j (S.toTuple i (x j))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [smul_apply, map_smul, smul_eq_mul]
      ring
    rw [hterm, horth i, mul_zero]

/-- **Corollary 3.7 (Birkhoff–James orthogonality to a subspace for `p = 2`)**. -/
theorem isBirkhoffOrthogonal_subspace_p2_iff [FiniteDimensional 𝕜 X] [Nontrivial X] [NeZero d]
    (V : Submodule 𝕜 (JointNumRadTuple 𝕜 X d 2))
    {T : JointNumRadTuple 𝕜 X d 2} (hTV : T ∉ V) :
    let _ : Fact (1 < (2 : ℝ)) := ⟨by norm_num⟩
    (∀ S ∈ V, ‖T‖ ≤ ‖T + S‖) ↔
      ∃ (n : ℕ) (t : Fin n → ℝ) (x : Fin n → X) (xStar : Fin n → StrongDual 𝕜 X)
        (_ : ∀ j : Fin n, (x j, xStar j) ∈ attainingSet 𝕜 T),
        (∀ j : Fin n, 0 < t j) ∧ (∑ j : Fin n, t j = 1) ∧
        (∀ j : Fin n, x j ∈ unitBallExt 𝕜 X) ∧
        (∀ j : Fin n, xStar j ∈ dualUnitBallExt 𝕜 X) ∧
        ∀ S ∈ V, ∑ j : Fin n, ∑ i : Fin d,
          (t j : 𝕜) * (star (xStar j (T.toTuple i (x j))) * xStar j (S.toTuple i (x j))) = 0 := by
  intro _
  rw [isBirkhoffOrthogonal_subspace_iff 𝕜 (V := V) hTV]
  simp

private lemma hilbert_unit_mem_extreme {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [NormedSpace.IsNumericalRadiusNorm 𝕜 H]
    [FiniteDimensional 𝕜 H] [Nontrivial H] [NeZero d]
    {y : H} (hy : ‖y‖ = 1) :
    y ∈ unitBallExt 𝕜 H ∧ innerSL 𝕜 y ∈ dualUnitBallExt 𝕜 H := by
  let _ : Module ℝ H := Module.compHom H (algebraMap ℝ 𝕜)
  have : Fact (1 < (2 : ℝ)) := ⟨by norm_num⟩
  have hq0 : 0 < Real.conjExponent 2 := by
    linarith [one_lt_conjExponent (Fact.out (p := 1 < (2 : ℝ)))]
  have hyy : (y, innerSL 𝕜 y) ∈ piSet 𝕜 H :=
    (mem_piSet_innerProductSpace_iff 𝕜).mpr ⟨hy, rfl⟩
  have hhilb := dualUnitBallExt_hilbert (𝕜 := 𝕜) (H := H) (d := d) (p := 2)
  let α₀ : Fin d → 𝕜 := Pi.single (0 : Fin d) 1
  have hα₀ : lpNorm (Real.conjExponent 2) α₀ = 1 := by
    rw [lpNorm_def, Finset.sum_eq_single (0 : Fin d)]
    · simp [α₀]
    · intro i _ hi
      simp [α₀, hi, Real.zero_rpow hq0.ne']
    · intro hmem
      exact absurd (Finset.mem_univ (0 : Fin d)) hmem
  have hmem_ext :
      rankOneTupleFunctional (p := 2) 𝕜 α₀ hyy ∈
        dualUnitBallExt 𝕜 (JointNumRadTuple 𝕜 H d 2) := by
    rw [hhilb]
    exact ⟨α₀, y, hy, hα₀, rfl⟩
  have hud := dualUnitBallExt_subset_udSet hmem_ext
  rw [udSet_def] at hud
  obtain ⟨α, z, zStar, hzz, hα_lp, hz_ext, hzStar_ext, hrepr⟩ := hud
  have hzStar_eq : zStar = innerSL 𝕜 z :=
    ((mem_piSet_innerProductSpace_iff 𝕜).mp hzz).2
  have hlam : ∃ lam : 𝕜, ‖lam‖ = 1 ∧ z = lam • y := by
    let S₀ : H →L[𝕜] H := (innerSL 𝕜 y).smulRight y
    let U₀ : JointNumRadTuple 𝕜 H d 2 := ⟨Pi.single 0 S₀⟩
    have happ := DFunLike.congr_fun hrepr U₀
    simp only [U₀, rankOneTupleFunctional_apply, Pi.single_apply, α₀] at happ
    rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0] at happ
    · simp only [↓reduceIte, S₀, ContinuousLinearMap.smulRight_apply, one_mul,
        innerSL_apply_apply, map_smul, smul_eq_mul, hzStar_eq] at happ
      have hyy_inner : ⟪y, y⟫_𝕜 = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hy, RCLike.ofReal_one, one_pow]
      rw [hyy_inner, mul_one] at happ
      have hz_norm : ‖z‖ = 1 := ((mem_piSet_iff 𝕜 H).mp hzz).1
      have hα0_le : ‖α 0‖ ≤ 1 :=
        (norm_apply_le_lpNorm hq0 α 0).trans_eq hα_lp
      have hyz_le : ‖⟪y, z⟫_𝕜‖ ≤ 1 := by
        calc ‖⟪y, z⟫_𝕜‖ ≤ ‖y‖ * ‖z‖ := norm_inner_le_norm y z
          _ = 1 * 1 := by rw [hy, hz_norm]
          _ = 1 := one_mul 1
      have hzy_le : ‖⟪z, y⟫_𝕜‖ ≤ 1 := by
        calc ‖⟪z, y⟫_𝕜‖ ≤ ‖z‖ * ‖y‖ := norm_inner_le_norm z y
          _ = 1 * 1 := by rw [hz_norm, hy]
          _ = 1 := one_mul 1
      have hprod_norm : ‖α 0‖ * (‖⟪y, z⟫_𝕜‖ * ‖⟪z, y⟫_𝕜‖) = 1 := by
        have := congrArg norm happ
        simpa [norm_mul] using this.symm
      have hyz_norm1 : ‖⟪y, z⟫_𝕜‖ = 1 := by
        refine le_antisymm hyz_le ?_
        have hprod2 : ‖⟪y, z⟫_𝕜‖ * ‖⟪z, y⟫_𝕜‖ = 1 := by
          nlinarith [norm_nonneg (α 0), norm_nonneg ⟪y, z⟫_𝕜, norm_nonneg ⟪z, y⟫_𝕜,
            mul_nonneg (norm_nonneg ⟪y, z⟫_𝕜) (norm_nonneg ⟪z, y⟫_𝕜)]
        nlinarith [norm_nonneg ⟪y, z⟫_𝕜, norm_nonneg ⟪z, y⟫_𝕜]
      have hcs : ‖⟪y, z⟫_𝕜‖ = ‖y‖ * ‖z‖ := by rw [hyz_norm1, hy, hz_norm, mul_one]
      obtain ⟨c, hc_ne, hc⟩ := (norm_inner_eq_norm_iff (by intro h0; simp [h0] at hy)
        (by intro h0; simp [h0] at hz_norm)).mp hcs
      have hc_norm : ‖c‖ = 1 := by
        have := congrArg norm hc
        simpa [norm_smul, hy, hz_norm] using this.symm
      exact ⟨c, hc_norm, hc⟩
    · intro k _ hk; simp [hk]
    · intro hmem; exact absurd (Finset.mem_univ (0 : Fin d)) hmem
    · intro k _ hk; simp [hk]
    · intro hmem; exact absurd (Finset.mem_univ (0 : Fin d)) hmem
  obtain ⟨lam, hlam, rfl⟩ := hlam
  have hinner_smul : innerSL 𝕜 (lam • y) = star lam • innerSL 𝕜 y := by
    ext w
    simp [innerSL_apply_apply, RCLike.star_def, smul_eq_mul]
  rw [hzStar_eq, hinner_smul] at hzStar_ext
  have hy_unit : y ∈ unitBallExt 𝕜 H := by
    rw [unitBallExt_def] at hz_ext ⊢
    refine ⟨by simp [hy], fun u hu v hv hopen ↦ ?_⟩
    rw [openSegment_eq_image] at hopen
    obtain ⟨s, hs, hcomb⟩ := hopen
    rw [mem_closedBall_zero_iff] at hu hv
    have hopen_lam : lam • y ∈ openSegment ℝ (lam • u) (lam • v) := by
      rw [openSegment_eq_image]
      refine ⟨s, hs, ?_⟩
      have h1 := congrArg (lam • ·) hcomb
      have hlsmul : ∀ (r : ℝ) (w : H), lam • (r • w) = r • (lam • w) := fun r w ↦ by
        change lam • (algebraMap ℝ 𝕜 r • w) = algebraMap ℝ 𝕜 r • (lam • w)
        rw [smul_smul, mul_comm, ← smul_smul]
      simpa [smul_add, hlsmul] using h1
    have hlu_eq := (mem_extremePoints_iff_left.mp hz_ext).2 (lam • u)
      (by rw [mem_closedBall_zero_iff, norm_smul, hlam, one_mul]; exact hu)
      (lam • v)
      (by rw [mem_closedBall_zero_iff, norm_smul, hlam, one_mul]; exact hv)
      hopen_lam
    have hmul := congrArg (star lam • ·) hlu_eq
    have h1 : star lam * lam = 1 := by
      rw [RCLike.star_def, RCLike.conj_mul, hlam]
      norm_num
    rwa [smul_smul, smul_smul, h1, one_smul, one_smul] at hmul
  have hyStar_unit : innerSL 𝕜 y ∈ dualUnitBallExt 𝕜 H := by
    rw [dualUnitBallExt_def] at hzStar_ext ⊢
    refine ⟨by simp [hy], fun uStar huStar vStar hvStar hopen ↦ ?_⟩
    rw [openSegment_eq_image] at hopen
    obtain ⟨s, hs, hcomb⟩ := hopen
    rw [mem_closedBall_zero_iff] at huStar hvStar
    have hopen_star : star lam • innerSL 𝕜 y ∈
        openSegment ℝ (star lam • uStar) (star lam • vStar) := by
      rw [openSegment_eq_image]
      refine ⟨s, hs, ?_⟩
      ext w
      have happ := DFunLike.congr_fun hcomb w
      simp only [add_apply, smul_apply, RCLike.real_smul_eq_coe_mul, smul_eq_mul] at happ ⊢
      calc ((1 - s : ℝ) : 𝕜) * (star lam * uStar w) + (s : 𝕜) * (star lam * vStar w)
          = star lam * (((1 - s : ℝ) : 𝕜) * uStar w + (s : 𝕜) * vStar w) := by ring
        _ = star lam * innerSL 𝕜 y w := by rw [happ]
    have hsu_eq := (mem_extremePoints_iff_left.mp hzStar_ext).2 (star lam • uStar)
      (by rw [mem_closedBall_zero_iff, norm_smul, norm_star, hlam, one_mul]; exact huStar)
      (star lam • vStar)
      (by rw [mem_closedBall_zero_iff, norm_smul, norm_star, hlam, one_mul]; exact hvStar)
      hopen_star
    have hmul := congrArg (lam • ·) hsu_eq
    have h1 : lam * star lam = 1 := by
      rw [RCLike.star_def, RCLike.mul_conj, hlam]
      norm_num
    rwa [smul_smul, smul_smul, h1, one_smul, one_smul] at hmul
  exact ⟨hy_unit, hyStar_unit⟩

/-- **Corollary 3.8 (Hilbert space `p = 2` subdifferential)**:
For a finite-dimensional inner product space `H` and `T ≠ 0` in `(L(H)^d, w_2(·))`,
`J_{w_2}(T) = co { w_2(T)^{-1} (⟪T_1 x, x⟫ (innerSL 𝕜 x) ⊗ x, ..., ⟪T_d x, x⟫ (innerSL 𝕜 x) ⊗ x) }`,
where `⟪T_i x, x⟫ = conj(⟪x, T_i x⟫) = conj((innerSL 𝕜 x)(T_i x))`. -/
theorem supportingSet_hilbert_p2 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [NormedSpace.IsNumericalRadiusNorm 𝕜 H]
    [FiniteDimensional 𝕜 H] [Nontrivial H] [NeZero d]
    {T : JointNumRadTuple 𝕜 H d 2} (hT : T ≠ 0) :
    let _ : Fact (1 < (2 : ℝ)) := ⟨by norm_num⟩
    supportingSet 𝕜 T =
      convexHull ℝ {f | ∃ (x : H) (hx : ‖x‖ = 1),
        lpNorm 2 (fun i : Fin d ↦ ⟪T.toTuple i x, x⟫_𝕜) = ‖T‖ ∧
        f = ((‖T‖⁻¹ : ℝ) : 𝕜) •
          rankOneTupleFunctional (p := 2) 𝕜
            (fun i : Fin d ↦ ⟪T.toTuple i x, x⟫_𝕜)
            ((mem_piSet_innerProductSpace_iff 𝕜).mpr ⟨hx, rfl⟩)} := by
  intro _
  rw [supportingSet_p2 𝕜 hT]
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, xStar, hatt, _, _, rfl⟩
    have hatt_mem := (mem_attainingSet_iff 𝕜).mp hatt
    obtain ⟨hx, rfl⟩ := (mem_piSet_innerProductSpace_iff 𝕜).mp hatt_mem.1
    refine ⟨x, hx, ?_, ?_⟩
    · have hlp := hatt_mem.2
      simp only [innerSL_apply_apply] at hlp
      rw [← hlp, lpNorm_def, lpNorm_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_inner_symm]
    · congr 2
      ext i
      simp [innerSL_apply_apply, inner_conj_symm]
  · rintro ⟨x, hx, hatt_eq, rfl⟩
    have hxx : (x, innerSL 𝕜 x) ∈ piSet 𝕜 H :=
      (mem_piSet_innerProductSpace_iff 𝕜).mpr ⟨hx, rfl⟩
    have hatt : (x, innerSL 𝕜 x) ∈ attainingSet 𝕜 T := by
      rw [mem_attainingSet_iff]
      refine ⟨hxx, ?_⟩
      simp only [innerSL_apply_apply]
      rw [← hatt_eq, lpNorm_def, lpNorm_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_inner_symm]
    have hxx_ext := hilbert_unit_mem_extreme 𝕜 (d := d) hx
    refine ⟨x, innerSL 𝕜 x, hatt, hxx_ext.1, hxx_ext.2, ?_⟩
    congr 2
    ext i
    simp [innerSL_apply_apply, inner_conj_symm]

private lemma hilbert_p2_re_image_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [NormedSpace.IsNumericalRadiusNorm 𝕜 H]
    [FiniteDimensional 𝕜 H] [Nontrivial H] [NeZero d]
    {T : JointNumRadTuple 𝕜 H d 2} (hT : T ≠ 0) (S : JointNumRadTuple 𝕜 H d 2) :
    let _ : Fact (1 < (2 : ℝ)) := ⟨by norm_num⟩
    (fun f : StrongDual 𝕜 (JointNumRadTuple 𝕜 H d 2) ↦ RCLike.re (f S)) ''
      supportingSet 𝕜 T =
      convexHull ℝ ((‖T‖⁻¹ * ·) '' {μ | ∃ (x : H) (_hx : ‖x‖ = 1),
        lpNorm 2 (fun i : Fin d ↦ ⟪T.toTuple i x, x⟫_𝕜) = ‖T‖ ∧
        μ = ∑ i : Fin d, RCLike.re (star ⟪T.toTuple i x, x⟫_𝕜 * ⟪S.toTuple i x, x⟫_𝕜)}) := by
  intro _
  let L : StrongDual 𝕜 (JointNumRadTuple 𝕜 H d 2) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ RCLike.re (g S)
      map_add' := fun g₁ g₂ ↦ by simp
      map_smul' := fun r g ↦ by simp [RCLike.real_smul_eq_coe_mul] }
  change L '' supportingSet 𝕜 T = _
  rw [supportingSet_hilbert_p2 𝕜 hT, L.image_convexHull]
  congr 1
  ext y
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨x, hx, hatt, rfl⟩, rfl⟩
    refine ⟨∑ i : Fin d, RCLike.re (star ⟪T.toTuple i x, x⟫_𝕜 * ⟪S.toTuple i x, x⟫_𝕜),
      ⟨x, hx, hatt, rfl⟩, ?_⟩
    simp only [smul_apply, rankOneTupleFunctional_apply, smul_eq_mul,
      innerSL_apply_apply, Finset.mul_sum, map_sum, RCLike.re_ofReal_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have hst : star (⟪T.toTuple i x, x⟫_𝕜 * ⟪x, S.toTuple i x⟫_𝕜) =
        star ⟪T.toTuple i x, x⟫_𝕜 * ⟪S.toTuple i x, x⟫_𝕜 := by
      rw [star_mul, RCLike.star_def, inner_conj_symm, mul_comm]
    rw [← hst, RCLike.star_def, RCLike.conj_re]
  · rintro ⟨_, ⟨x, hx, hatt, rfl⟩, rfl⟩
    refine ⟨((‖T‖⁻¹ : ℝ) : 𝕜) •
        rankOneTupleFunctional (p := 2) 𝕜
          (fun i : Fin d ↦ ⟪T.toTuple i x, x⟫_𝕜)
          ((mem_piSet_innerProductSpace_iff 𝕜).mpr ⟨hx, rfl⟩),
      ⟨x, hx, hatt, rfl⟩, ?_⟩
    simp only [smul_apply, rankOneTupleFunctional_apply, smul_eq_mul,
      innerSL_apply_apply, Finset.mul_sum, map_sum, RCLike.re_ofReal_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have hst : star (⟪T.toTuple i x, x⟫_𝕜 * ⟪x, S.toTuple i x⟫_𝕜) =
        star ⟪T.toTuple i x, x⟫_𝕜 * ⟪S.toTuple i x, x⟫_𝕜 := by
      rw [star_mul, RCLike.star_def, inner_conj_symm, mul_comm]
    rw [← hst, RCLike.star_def, RCLike.conj_re]

/-- **Corollary 3.8 (Hilbert space `p = 2` right-hand Gâteaux derivative)**. -/
theorem rightGateaux_hilbert_p2 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [NormedSpace.IsNumericalRadiusNorm 𝕜 H]
    [FiniteDimensional 𝕜 H] [Nontrivial H] [NeZero d]
    {T : JointNumRadTuple 𝕜 H d 2} (hT : T ≠ 0) (S : JointNumRadTuple 𝕜 H d 2) :
    let _ : Fact (1 < (2 : ℝ)) := ⟨by norm_num⟩
    rightGateaux 𝕜 T S =
      ‖T‖⁻¹ * sSup {μ | ∃ (x : H) (_hx : ‖x‖ = 1),
        lpNorm 2 (fun i : Fin d ↦ ⟪T.toTuple i x, x⟫_𝕜) = ‖T‖ ∧
        μ = ∑ i : Fin d, RCLike.re (star ⟪T.toTuple i x, x⟫_𝕜 * ⟪S.toTuple i x, x⟫_𝕜)} := by
  intro _
  have hT_pos : 0 < ‖T‖ := (norm_pos_iff (a := T)).mpr hT
  have himg := hilbert_p2_re_image_eq 𝕜 hT S
  dsimp only at himg
  exact rightGateaux_eq_mul_sSup_of_image_eq 𝕜 hT (inv_pos.mpr hT_pos) himg

/-- **Corollary 3.8 (attainment of Hilbert space `p = 2` right-hand Gâteaux
derivative)**. -/
theorem isGreatest_rightGateaux_hilbert_p2 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [NormedSpace.IsNumericalRadiusNorm 𝕜 H]
    [FiniteDimensional 𝕜 H] [Nontrivial H] [NeZero d]
    {T : JointNumRadTuple 𝕜 H d 2} (hT : T ≠ 0) (S : JointNumRadTuple 𝕜 H d 2) :
    let _ : Fact (1 < (2 : ℝ)) := ⟨by norm_num⟩
    IsGreatest ((‖T‖⁻¹ * ·) '' {μ | ∃ (x : H) (_hx : ‖x‖ = 1),
      lpNorm 2 (fun i : Fin d ↦ ⟪T.toTuple i x, x⟫_𝕜) = ‖T‖ ∧
      μ = ∑ i : Fin d, RCLike.re (star ⟪T.toTuple i x, x⟫_𝕜 * ⟪S.toTuple i x, x⟫_𝕜)})
      (rightGateaux 𝕜 T S) := by
  intro _
  have himg := hilbert_p2_re_image_eq 𝕜 hT S
  dsimp only at himg
  exact isGreatest_of_image_eq 𝕜 hT himg

/-- **Corollary 3.8 (Hilbert space `p = 2` left-hand Gâteaux derivative)**. -/
theorem leftGateaux_hilbert_p2 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [NormedSpace.IsNumericalRadiusNorm 𝕜 H]
    [FiniteDimensional 𝕜 H] [Nontrivial H] [NeZero d]
    {T : JointNumRadTuple 𝕜 H d 2} (hT : T ≠ 0) (S : JointNumRadTuple 𝕜 H d 2) :
    let _ : Fact (1 < (2 : ℝ)) := ⟨by norm_num⟩
    leftGateaux 𝕜 T S =
      ‖T‖⁻¹ * sInf {μ | ∃ (x : H) (_hx : ‖x‖ = 1),
        lpNorm 2 (fun i : Fin d ↦ ⟪T.toTuple i x, x⟫_𝕜) = ‖T‖ ∧
        μ = ∑ i : Fin d, RCLike.re (star ⟪T.toTuple i x, x⟫_𝕜 * ⟪S.toTuple i x, x⟫_𝕜)} := by
  intro _
  have hT_pos : 0 < ‖T‖ := (norm_pos_iff (a := T)).mpr hT
  have himg := hilbert_p2_re_image_eq 𝕜 hT S
  dsimp only at himg
  exact leftGateaux_eq_mul_sInf_of_image_eq 𝕜 hT (inv_pos.mpr hT_pos) himg

/-- **Corollary 3.8 (attainment of Hilbert space `p = 2` left-hand Gâteaux
derivative)**. -/
theorem isLeast_leftGateaux_hilbert_p2 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [NormedSpace.IsNumericalRadiusNorm 𝕜 H]
    [FiniteDimensional 𝕜 H] [Nontrivial H] [NeZero d]
    {T : JointNumRadTuple 𝕜 H d 2} (hT : T ≠ 0) (S : JointNumRadTuple 𝕜 H d 2) :
    let _ : Fact (1 < (2 : ℝ)) := ⟨by norm_num⟩
    IsLeast ((‖T‖⁻¹ * ·) '' {μ | ∃ (x : H) (_hx : ‖x‖ = 1),
      lpNorm 2 (fun i : Fin d ↦ ⟪T.toTuple i x, x⟫_𝕜) = ‖T‖ ∧
      μ = ∑ i : Fin d, RCLike.re (star ⟪T.toTuple i x, x⟫_𝕜 * ⟪S.toTuple i x, x⟫_𝕜)})
      (leftGateaux 𝕜 T S) := by
  intro _
  have himg := hilbert_p2_re_image_eq 𝕜 hT S
  dsimp only at himg
  exact isLeast_of_image_eq 𝕜 hT himg

/-- **Corollary 3.9 (Birkhoff–James orthogonality to a subspace in a Hilbert
space for `p = 2`)**: When `dim H < ∞`, `V ≤ JointNumRadTuple 𝕜 H d 2`, and `T ∉ V`,
`w_2(T + S) ≥ w_2(T)` for all `S ∈ V` if and only if there exist `n`, `t_j > 0` with `∑ t_j = 1`,
and unit vectors `x_j ∈ S_H` with `(∑_i |⟪T_i x_j, x_j⟫|^2)^{1/2} = w_2(T)` such that
`∑_j ∑_i t_j conj(⟪T_i x_j, x_j⟫) ⟪S_i x_j, x_j⟫ = 0` for all `S ∈ V`. -/
theorem isBirkhoffOrthogonal_hilbert_p2_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [NormedSpace.IsNumericalRadiusNorm 𝕜 H]
    [FiniteDimensional 𝕜 H] [Nontrivial H] [NeZero d]
    (V : Submodule 𝕜 (JointNumRadTuple 𝕜 H d 2))
    {T : JointNumRadTuple 𝕜 H d 2} (hTV : T ∉ V) :
    let _ : Fact (1 < (2 : ℝ)) := ⟨by norm_num⟩
    (∀ S ∈ V, ‖T‖ ≤ ‖T + S‖) ↔
      ∃ (n : ℕ) (t : Fin n → ℝ) (x : Fin n → H),
        (∀ j : Fin n, 0 < t j) ∧ (∑ j : Fin n, t j = 1) ∧
        (∀ j : Fin n, ‖x j‖ = 1) ∧
        (∀ j : Fin n, lpNorm 2 (fun i : Fin d ↦ ⟪T.toTuple i (x j), x j⟫_𝕜) = ‖T‖) ∧
        ∀ S ∈ V, ∑ j : Fin n, ∑ i : Fin d,
          (t j : 𝕜) * (star ⟪T.toTuple i (x j), x j⟫_𝕜 * ⟪S.toTuple i (x j), x j⟫_𝕜) = 0 := by
  intro _
  have hiff : (∀ S ∈ V, ‖T‖ ≤ ‖T + S‖) ↔ _ :=
    isBirkhoffOrthogonal_subspace_p2_iff 𝕜 (V := V) hTV
  rw [hiff]
  constructor
  · rintro ⟨n, t, x, xStar, hatt, ht_pos, ht_sum, _, _, horth⟩
    have hx_spec : ∀ j : Fin n, ‖x j‖ = 1 ∧ xStar j = innerSL 𝕜 (x j) := fun j ↦
      (mem_piSet_innerProductSpace_iff 𝕜).mp ((mem_attainingSet_iff 𝕜).mp (hatt j)).1
    refine ⟨n, t, x, ht_pos, ht_sum, fun j ↦ (hx_spec j).1, fun j ↦ ?_, fun S hS ↦ ?_⟩
    · have hlp := ((mem_attainingSet_iff 𝕜).mp (hatt j)).2
      rw [(hx_spec j).2] at hlp
      simp only [innerSL_apply_apply] at hlp
      rw [← hlp, lpNorm_def, lpNorm_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_inner_symm]
    · have hsum := horth S hS
      have hconj_sum := congrArg star hsum
      rw [star_zero] at hconj_sum
      refine Eq.trans ?_ hconj_sum
      simp only [star_sum, star_mul, RCLike.star_def, RCLike.conj_ofReal]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(hx_spec j).2]
      simp only [innerSL_apply_apply, inner_conj_symm]
      ring
  · rintro ⟨n, t, x, ht_pos, ht_sum, hx_norm, hatt_eq, horth⟩
    refine ⟨n, t, x, fun j ↦ innerSL 𝕜 (x j),
      fun j ↦ (mem_attainingSet_iff 𝕜).mpr
        ⟨(mem_piSet_innerProductSpace_iff 𝕜).mpr ⟨hx_norm j, rfl⟩, ?_⟩,
      ht_pos, ht_sum, fun j ↦ (hilbert_unit_mem_extreme 𝕜 (d := d) (hx_norm j)).1,
      fun j ↦ (hilbert_unit_mem_extreme 𝕜 (d := d) (hx_norm j)).2, fun S hS ↦ ?_⟩
    · simp only [innerSL_apply_apply]
      rw [← hatt_eq j, lpNorm_def, lpNorm_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_inner_symm]
    · have hsum := horth S hS
      have hconj_sum := congrArg star hsum
      rw [star_zero] at hconj_sum
      refine Eq.trans ?_ hconj_sum
      simp only [star_sum, star_mul, RCLike.star_def, RCLike.conj_ofReal,
        innerSL_apply_apply, inner_conj_symm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring

end OrthogonalityAndHilbert

/-- Non-degenerate joint-hypothesis witness instantiating `isBirkhoffOrthogonal_subspace_iff`
and `isBirkhoffOrthogonal_hilbert_p2_iff` on `H = EuclideanSpace ℂ (Fin 2)` with `d = 2` and
`p = 2`: `V := span ℂ {(0, id)} ≠ ⊥`, `T := (id, 0) ∉ V`, and `w_2(T + S) ≥ w_2(T)` for all
`S ∈ V`. -/
theorem isBirkhoffOrthogonal_subspace_witness :
    let _ : Fact (1 < (2 : ℝ)) := ⟨by norm_num⟩
    let H := EuclideanSpace ℂ (Fin 2)
    let T : JointNumRadTuple ℂ H 2 2 := ⟨![ContinuousLinearMap.id ℂ H, 0]⟩
    let S₀ : JointNumRadTuple ℂ H 2 2 := ⟨![0, ContinuousLinearMap.id ℂ H]⟩
    let V : Submodule ℂ (JointNumRadTuple ℂ H 2 2) := Submodule.span ℂ {S₀}
    V ≠ ⊥ ∧ T ∉ V ∧ (∀ S ∈ V, ‖T‖ ≤ ‖T + S‖) := by
  intro _ H T S₀ V
  let e₀ : H := EuclideanSpace.single 0 (1 : ℂ)
  have he₀ : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀, EuclideanSpace.single]
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    simp [h0] at he₀
  have hS₀_ne : S₀ ≠ 0 := by
    intro h0
    have happ := congrArg (fun U : JointNumRadTuple ℂ H 2 2 ↦ U.toTuple 1 e₀) h0
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, id_apply,
      JointNumRadTuple.toTuple_zero, Pi.zero_apply, zero_apply, S₀] at happ
    exact he₀_ne happ
  have hV_ne : V ≠ ⊥ := by
    intro hbot
    have hmem : S₀ ∈ V := Submodule.subset_span (Set.mem_singleton S₀)
    rw [hbot, Submodule.mem_bot] at hmem
    exact hS₀_ne hmem
  have hTV : T ∉ V := by
    intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have happ := congrArg (fun U : JointNumRadTuple ℂ H 2 2 ↦ U.toTuple 0 e₀) hc
    simp only [Fin.isValue, JointNumRadTuple.toTuple_smul, Pi.smul_apply, Matrix.cons_val_zero,
      smul_zero, zero_apply, id_apply, S₀, T] at happ
    exact he₀_ne happ.symm
  have hT_le : ‖T‖ ≤ 1 := by
    rw [JointNumRadTuple.norm_def,
      jointNumericalRadius_le_iff ℂ (by norm_num) T.toTuple zero_le_one]
    rintro ⟨x, xStar⟩ hxx
    obtain ⟨_, _, hxx1⟩ := (mem_piSet_iff ℂ H).mp hxx
    rw [lpNorm_def, Fin.sum_univ_two]
    simp [T, hxx1]
  refine ⟨hV_ne, hTV, fun S hS ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hS
  have hxx₀ : (e₀, innerSL ℂ e₀) ∈ piSet ℂ H :=
    (mem_piSet_innerProductSpace_iff ℂ).mpr ⟨he₀, rfl⟩
  have hle_lp :
      lpNorm 2 (fun i : Fin 2 ↦ (innerSL ℂ e₀) ((T + c • S₀).toTuple i e₀)) ≤
        ‖T + c • S₀‖ := by
    rw [JointNumRadTuple.norm_def]
    exact lpNorm_pair_le_jointNumericalRadius ℂ (by norm_num) (T + c • S₀).toTuple hxx₀
  have h0_le :
      ‖(innerSL ℂ e₀) ((T + c • S₀).toTuple 0 e₀)‖ ≤
        lpNorm 2 (fun i : Fin 2 ↦ (innerSL ℂ e₀) ((T + c • S₀).toTuple i e₀)) :=
    norm_apply_le_lpNorm (p := 2) (by norm_num)
      (fun i : Fin 2 ↦ (innerSL ℂ e₀) ((T + c • S₀).toTuple i e₀)) 0
  have heval0 : (innerSL ℂ e₀) ((T + c • S₀).toTuple 0 e₀) = 1 := by
    simp only [JointNumRadTuple.toTuple_add, JointNumRadTuple.toTuple_smul, Pi.add_apply,
      Pi.smul_apply, T, S₀, Matrix.cons_val_zero, smul_zero, add_zero,
      ContinuousLinearMap.id_apply, innerSL_apply_apply]
    rw [inner_self_eq_norm_sq_to_K, he₀, RCLike.ofReal_one, one_pow]
  have h1_le : 1 ≤ ‖T + c • S₀‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖(innerSL ℂ e₀) ((T + c • S₀).toTuple 0 e₀)‖ := by rw [heval0]
      _ ≤ ‖T + c • S₀‖ := h0_le.trans hle_lp
  exact hT_le.trans h1_le

end

end Papers.arxiv_2507_04700
