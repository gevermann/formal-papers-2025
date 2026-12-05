module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Updike, Nicholas Bohlsen, Hong Qin,
   Nathaniel Fisch, "On Minimizing Phase Space Energies", arXiv:2503.07965 (v1),
   https://arxiv.org/abs/2503.07965v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_07965.AppendixRestackingGrid

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

/-!
# Constructive Hamiltonian Box Restacking and Dyadic Permutations

This module develops the constructive compactly supported Hamiltonian box-restacking algorithm
(`exists_hamDiff_permute_trimmedBoxes`) and the discontinuous dyadic cell-permutation equivalence
(`dyadicPermEquiv`) needed for Section 1 (`2nd_draft.tex`, lines 92–95) and Appendix Section 4.2
(`2nd_draft.tex`, lines 309–317) of Updike, Bohlsen, Qin, and Fisch (`arXiv:2503.07965v1`,
*On Minimizing Phase Space Energies*). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_07965.exists_hamDiff_permute_trimmedBoxes`: for `1 ≤ n`, any dyadic level
  `k`, any finite set of lattice cells `Λ`, and any permutation `σ : Equiv.Perm Λ`, constructs a
  `δ`-independent compact support box `K` and (for every `0 < δ` with `2 * δ < dyadicStep k`) a
  compactly supported Hamiltonian diffeomorphism `φ` fixing `Kᶜ` pointwise that rigidly translates
  each `trimmedDyadicCell n k δ m` onto `trimmedDyadicCell n k δ (σ m)`.
* `Papers.arxiv_2503_07965.dyadicPermFun` and
  `Papers.arxiv_2503_07965.dyadicPermEquiv`: volume-preserving measurable equivalence permuting
  half-open dyadic cells `dyadicCell n k m` (`m ∈ Λ`) by rigid translation.

## Source correspondence

* Section 1 (`2nd_draft.tex`, lines 92–95) & Section 4.2 (`2nd_draft.tex`, lines 313–317):
  `exists_hamDiff_permute_trimmedBoxes`.
* Section 4.2 (`2nd_draft.tex`, lines 309–310): `dyadicPermEquiv`.

## Formalization Notes

* In Section 4.2 (`2nd_draft.tex`, line 315), the trimmed-cube collar width `δ` is positive with
  `2 * δ < dyadicStep k`, repairing the sign typo `δ = exp(1 / h)` documented in
  `Papers.arxiv_2503_07965.AppendixRestackingGrid`.
-/

public section

open Filter Matrix MeasureTheory Set
open scoped BigOperators ContDiff NNReal ENNReal Topology

namespace Papers.arxiv_2503_07965

/-! ### 1. Single-Coordinate Rigid Box Translation by Compactly Supported Hamiltonian Flow -/

/-- Closed `δ`-independent support cube `[-h (B + 1), h (B + 1)]^{2n}` for lattice moves bounded by
`B`. -/
private noncomputable def boxSupport (n k B : ℕ) : Set (PhaseSpace n) :=
  Set.pi Set.univ fun _ ↦
    Icc (-dyadicStep k * ((B : ℝ) + 1)) (dyadicStep k * ((B : ℝ) + 1))

private lemma isCompact_boxSupport (n k B : ℕ) : IsCompact (boxSupport n k B) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma boxSupport_mono {n k B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    boxSupport n k B₁ ⊆ boxSupport n k B₂ := by
  intro z hz i _
  obtain ⟨hlo, hhi⟩ := hz i (mem_univ i)
  have hB' : (B₁ : ℝ) ≤ (B₂ : ℝ) := by exact_mod_cast hB
  have hd : 0 ≤ dyadicStep k * ((B₂ : ℝ) - (B₁ : ℝ)) :=
    mul_nonneg (dyadicStep_nonneg k) (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma notMem_boxSupport_of_gt {n k B : ℕ} {δ : ℝ} (_hδ : 0 < δ)
    {m : Fin n ⊕ Fin n → ℤ} {i : Fin n ⊕ Fin n} (hgt : (B : ℤ) < m i)
    {z : PhaseSpace n} (hz : z ∈ trimmedDyadicCell n k δ m) :
    z ∉ boxSupport n k B := by
  intro hmem
  have hhi := (hmem i (mem_univ i)).2
  have hlo := (mem_trimmedDyadicCell_iff.mp hz i).1
  have hle : ((B : ℝ) + 1) ≤ (m i : ℝ) := by exact_mod_cast hgt
  have hmul : dyadicStep k * ((B : ℝ) + 1) ≤ dyadicStep k * (m i : ℝ) :=
    mul_le_mul_of_nonneg_left hle (dyadicStep_nonneg k)
  linarith

/-- Rigid cell translation predicate on `trimmedDyadicCell n k δ a`. -/
private def translateOnCell {n : ℕ} (k : ℕ) (δ : ℝ) (a b : Fin n ⊕ Fin n → ℤ)
    (φ : PhaseSpace n → PhaseSpace n) : Prop :=
  ∀ z ∈ trimmedDyadicCell n k δ a, φ z = z + (dyadicVertex k b - dyadicVertex k a)

lemma add_sub_dyadicVertex_mem_trimmedDyadicCell {n k : ℕ} {δ : ℝ}
    {a b : Fin n ⊕ Fin n → ℤ} {z : PhaseSpace n} (hz : z ∈ trimmedDyadicCell n k δ a) :
    z + (dyadicVertex k b - dyadicVertex k a) ∈ trimmedDyadicCell n k δ b := by
  rw [mem_trimmedDyadicCell_iff] at hz ⊢
  intro i
  obtain ⟨hlo, hhi⟩ := hz i
  simp only [Pi.add_apply, Pi.sub_apply, dyadicVertex_apply]
  exact ⟨by linarith, by linarith⟩

private lemma translateOnCell_id {n k : ℕ} {δ : ℝ} (a : Fin n ⊕ Fin n → ℤ) :
    translateOnCell k δ a a (id : PhaseSpace n → PhaseSpace n) := by
  intro z _; simp

private lemma translateOnCell_of_eq_self {n k : ℕ} {δ : ℝ} {a : Fin n ⊕ Fin n → ℤ}
    {φ : PhaseSpace n → PhaseSpace n} (h : ∀ z ∈ trimmedDyadicCell n k δ a, φ z = z) :
    translateOnCell k δ a a φ := by
  intro z hz; simp [h z hz]

private lemma translateOnCell_comp {n k : ℕ} {δ : ℝ} {a b c : Fin n ⊕ Fin n → ℤ}
    {φ₂ φ₁ : PhaseSpace n → PhaseSpace n}
    (h₂ : translateOnCell k δ b c φ₂) (h₁ : translateOnCell k δ a b φ₁) :
    translateOnCell k δ a c (φ₂ ∘ φ₁) := by
  intro z hz
  rw [Function.comp_apply, h₁ z hz, h₂ _ (add_sub_dyadicVertex_mem_trimmedDyadicCell hz)]
  abel

private lemma translateOnCell_symm {n k : ℕ} {δ : ℝ} {a b : Fin n ⊕ Fin n → ℤ}
    {φ : PhaseSpace n → PhaseSpace n} (hbij : Function.Bijective φ)
    (hφ : translateOnCell k δ a b φ) :
    translateOnCell k δ b a (Equiv.ofBijective φ hbij).symm := by
  intro w hw
  let z := w + (dyadicVertex k a - dyadicVertex k b)
  have hz : z ∈ trimmedDyadicCell n k δ a := add_sub_dyadicVertex_mem_trimmedDyadicCell hw
  have hφz : φ z = w := by rw [hφ z hz]; dsimp [z]; abel
  have hinv : (Equiv.ofBijective φ hbij).symm w = z := by
    rw [← hφz, Equiv.ofBijective_symm_apply_apply φ hbij z]
  rw [hinv]

/-- Single-coordinate rigid translation of a `δ`-trimmed dyadic cube along coordinate `j` to target
index `t_target`, constructed via a smooth compactly supported cutoff of a linear Hamiltonian in the
conjugate coordinate. All cells outside the swept integer segment `[min (m j) t_target,
max (m j) t_target]` along `j` are fixed pointwise, and the Hamiltonian flow equals `id` outside the
`δ`-independent box `boxSupport n k B`. -/
private lemma exists_hamDiff_translate_box_coord (n k B : ℕ) {δ : ℝ} (_hδ : 0 < δ)
    (_h2δ : 2 * δ < dyadicStep k) (m : Fin n ⊕ Fin n → ℤ) (j : Fin n ⊕ Fin n) (t_target : ℤ)
    (hmB : ∀ i, |m i| ≤ (B : ℤ)) (htB : |t_target| ≤ (B : ℤ)) :
    ∃ φ : PhaseSpace n → PhaseSpace n,
      IsCompactlySupportedHamDiff n φ ∧
      (∀ z ∉ boxSupport n k B, φ z = z) ∧
      translateOnCell k δ m (Function.update m j t_target) φ ∧
      ∀ c : Fin n ⊕ Fin n → ℤ,
        ¬((∀ i ≠ j, c i = m i) ∧ min (m j) t_target ≤ c j ∧ c j ≤ max (m j) t_target) →
        translateOnCell k δ c c φ := by
  let V := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  let ω₀ := TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
  let eP := phaseSpaceProdEquiv n
  let h := dyadicStep k
  have hh : 0 < h := dyadicStep_pos k
  let lo_j : ℤ := min (m j) t_target
  let hi_j : ℤ := max (m j) t_target
  let K₀ : Set (PhaseSpace n) := Set.pi Set.univ fun i ↦
    if i = j then Icc (h * (lo_j : ℝ) + δ) (h * ((hi_j : ℝ) + 1) - δ)
    else Icc (h * (m i : ℝ) + δ) (h * ((m i : ℝ) + 1) - δ)
  let U₀ : Set (PhaseSpace n) := Set.pi Set.univ fun i ↦
    if i = j then Ioo (h * (lo_j : ℝ) + δ / 2) (h * ((hi_j : ℝ) + 1) - δ / 2)
    else Ioo (h * (m i : ℝ) + δ / 2) (h * ((m i : ℝ) + 1) - δ / 2)
  let C₀ : Set (PhaseSpace n) := Set.pi Set.univ fun i ↦
    if i = j then Icc (h * (lo_j : ℝ)) (h * ((hi_j : ℝ) + 1))
    else Icc (h * (m i : ℝ)) (h * ((m i : ℝ) + 1))
  have hK₀ : IsCompact K₀ := isCompact_univ_pi fun i ↦ by split_ifs <;> exact isCompact_Icc
  have hU₀ : IsOpen U₀ := isOpen_set_pi finite_univ fun i _ ↦ by split_ifs <;> exact isOpen_Ioo
  have hC₀ : IsCompact C₀ := isCompact_univ_pi fun i ↦ by split_ifs <;> exact isCompact_Icc
  have hKU₀ : K₀ ⊆ U₀ := fun z hz i _ ↦ by
    have hzi := hz i (mem_univ i); dsimp at hzi ⊢
    split_ifs at hzi ⊢ <;> exact ⟨by linarith [hzi.1], by linarith [hzi.2]⟩
  have hUC₀ : U₀ ⊆ C₀ := fun z hz i _ ↦ by
    have hzi := hz i (mem_univ i); dsimp at hzi ⊢
    split_ifs at hzi ⊢ <;> exact ⟨by linarith [hzi.1], by linarith [hzi.2]⟩
  have hC₀_box : C₀ ⊆ boxSupport n k B := by
    intro z hz i _
    have hzi := hz i (mem_univ i); dsimp at hzi ⊢
    split_ifs at hzi with hij
    · have hloB : -(B : ℤ) ≤ lo_j := le_min (abs_le.mp (hmB j)).1 (abs_le.mp htB).1
      have hhiB : hi_j ≤ (B : ℤ) := max_le (abs_le.mp (hmB j)).2 (abs_le.mp htB).2
      have hloB' : -(B : ℝ) ≤ (lo_j : ℝ) := by exact_mod_cast hloB
      have hhiB' : (hi_j : ℝ) ≤ (B : ℝ) := by exact_mod_cast hhiB
      have h1 : -h * ((B : ℝ) + 1) ≤ h * (lo_j : ℝ) := by nlinarith [hh.le, hloB']
      have h2 : h * ((hi_j : ℝ) + 1) ≤ h * ((B : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hh.le
      exact ⟨h1.trans hzi.1, hzi.2.trans h2⟩
    · obtain ⟨hm_lo, hm_hi⟩ := abs_le.mp (hmB i)
      have hm_lo' : -(B : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hm_lo
      have hm_hi' : (m i : ℝ) ≤ (B : ℝ) := by exact_mod_cast hm_hi
      have h1 : -h * ((B : ℝ) + 1) ≤ h * (m i : ℝ) := by nlinarith [hh.le, hm_lo']
      have h2 : h * ((m i : ℝ) + 1) ≤ h * ((B : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hh.le
      exact ⟨h1.trans hzi.1, hzi.2.trans h2⟩
  let K_V : Set V := eP '' K₀
  let U_V : Set V := eP.symm ⁻¹' U₀
  let S_V : Set V := eP '' C₀
  have hK_V : IsCompact K_V := hK₀.image eP.continuous
  have hU_V : IsOpen U_V := hU₀.preimage eP.symm.continuous
  have hS_V : IsCompact S_V := hC₀.image eP.continuous
  have hKUV : K_V ⊆ U_V := by
    rintro _ ⟨z, hz, rfl⟩; change eP.symm (eP z) ∈ U₀; rw [eP.symm_apply_apply]; exact hKU₀ hz
  have hUSV : U_V ⊆ S_V := fun w hw ↦ ⟨eP.symm w, hUC₀ hw, eP.apply_symm_apply w⟩
  obtain ⟨ψ, hψ_smooth, _, hK_int, _, hψ_tsupp⟩ := IsCompact.exists_contDiff_cutoff hK_V hU_V hKUV
  let m' := Function.update m j t_target
  let Δ_vec : PhaseSpace n := dyadicVertex k m' - dyadicVertex k m
  let v : V := eP Δ_vec
  let L : V →L[ℝ] ℝ := (innerSL ℝ (-v.2)).coprod (innerSL ℝ v.1)
  let α : ℝ → ℝ := fun t ↦ Real.smoothTransition (2 * t - 1 / 2)
  have hα_smooth : ContDiff ℝ ∞ α :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have ⟨hα_diff, hdα_smooth⟩ := contDiff_infty_iff_deriv.mp hα_smooth
  let G : V → ℝ := fun w ↦ ψ w * L w
  have hG_smooth : ContDiff ℝ ∞ G := hψ_smooth.mul L.contDiff
  let H : ℝ → V → ℝ := fun t w ↦ deriv α t * G w
  have hH_smooth : ContDiff ℝ ∞ (Function.uncurry H) :=
    (hdα_smooth.comp contDiff_fst).mul (hG_smooth.comp contDiff_snd)
  have hG_zero : ∀ w ∉ S_V, G w = 0 := fun w hw ↦ by
    have hw_tsupp : w ∉ tsupport ψ := fun ht ↦ hw (hUSV (hψ_tsupp ht))
    simp [G, image_eq_zero_of_notMem_tsupport hw_tsupp]
  have hsupp_S : ∀ t w, w ∉ S_V → H t w = 0 := fun t w hw ↦ by simp [H, hG_zero w hw]
  have hsupp_t : ∀ t w, t ∉ Icc (0 : ℝ) 1 → H t w = 0 := by
    intro t w ht
    have hd0 : deriv α t = 0 := by
      rcases not_and_or.mp (show ¬(0 ≤ t ∧ t ≤ 1) from ht) with ht0 | ht1
      · push Not at ht0
        have hev : α =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds ht0] with u hu
          exact Real.smoothTransition.zero_of_nonpos (by linarith [mem_Iio.mp hu])
        rw [hev.deriv_eq, deriv_const]
      · push Not at ht1
        have hev : α =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds ht1] with u hu
          exact Real.smoothTransition.one_of_one_le (by linarith [mem_Ioi.mp hu])
        rw [hev.deriv_eq, deriv_const]
    simp [H, hd0]
  obtain ⟨K_lip, hX⟩ :=
    exists_lipschitzWith_suspension_of_compact_time_space hH_smooth hS_V hsupp_S hsupp_t
  let φ : PhaseSpace n → PhaseSpace n :=
    fun z ↦ eP.symm (ω₀.timeDependentHamiltonianFlow H hX 0 1 (eP z))
  have hφ_ham : IsCompactlySupportedHamDiff n φ :=
    (isCompactlySupportedHamDiff_def n φ).mpr
      ⟨H, S_V, K_lip, hX, hH_smooth, hS_V, hsupp_S, fun _ ↦ rfl⟩
  have hφ_id_not_C₀ : ∀ z ∉ C₀, φ z = z := by
    intro z hz
    have hzS : eP z ∉ S_V := by
      rintro ⟨z', hz', heq⟩; exact hz (eP.injective heq ▸ hz')
    have hy : ∀ u : ℝ, HasDerivAt (fun _ : ℝ ↦ eP z) (ω₀.hamiltonianVectorField (H u) (eP z)) u :=
      fun u ↦ by
        have hev : H u =ᶠ[𝓝 (eP z)] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (hS_V.isClosed.isOpen_compl.mem_nhds hzS) (hsupp_S u)
        rw [ω₀.hamiltonianVectorField_congr_of_eventuallyEq hev, ω₀.hamiltonianVectorField_const,
          Pi.zero_apply]
        exact hasDerivAt_const u (eP z)
    dsimp [φ]
    rw [← ω₀.eq_timeDependentHamiltonianFlow H hX hy 0 1, eP.symm_apply_apply]
  refine ⟨φ, hφ_ham, fun z hz ↦ hφ_id_not_C₀ z fun hc ↦ hz (hC₀_box hc), ?_, ?_⟩
  · intro z hz
    let y : ℝ → V := fun t ↦ eP z + α t • v
    have hy_mem : ∀ t : ℝ, y t ∈ K_V := by
      intro t
      refine ⟨z + α t • Δ_vec, fun i _ ↦ ?_, by simp [y, v, map_add, map_smul]⟩
      have hα0 : 0 ≤ α t := Real.smoothTransition.nonneg _
      have hα1 : α t ≤ 1 := Real.smoothTransition.le_one _
      obtain ⟨hz_lo, hz_hi⟩ := mem_trimmedDyadicCell_iff.mp hz i
      dsimp only
      split_ifs with hij
      · subst hij
        have hlo_m : (lo_j : ℝ) ≤ (m i : ℝ) := by exact_mod_cast min_le_left (m i) t_target
        have hlo_t : (lo_j : ℝ) ≤ (t_target : ℝ) := by exact_mod_cast min_le_right (m i) t_target
        have hhi_m : (m i : ℝ) ≤ (hi_j : ℝ) := by exact_mod_cast le_max_left (m i) t_target
        have hhi_t : (t_target : ℝ) ≤ (hi_j : ℝ) := by exact_mod_cast le_max_right (m i) t_target
        have hΔ : Δ_vec i = h * (t_target : ℝ) - h * (m i : ℝ) := by
          simp [Δ_vec, m', dyadicVertex_apply, h]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hΔ, mem_Icc]
        have hconv : z i + α t * (h * (t_target : ℝ) - h * (m i : ℝ)) =
            (1 - α t) * z i + α t * (z i + h * ((t_target : ℝ) - (m i : ℝ))) := by ring
        rw [hconv]
        have hend_lo : h * (lo_j : ℝ) + δ ≤ z i + h * ((t_target : ℝ) - (m i : ℝ)) := by
          nlinarith [hh.le]
        have hend_hi : z i + h * ((t_target : ℝ) - (m i : ℝ)) ≤ h * ((hi_j : ℝ) + 1) - δ := by
          nlinarith [hh.le]
        have hbeg_lo : h * (lo_j : ℝ) + δ ≤ z i := by nlinarith [hh.le]
        have hbeg_hi : z i ≤ h * ((hi_j : ℝ) + 1) - δ := by nlinarith [hh.le]
        exact ⟨by nlinarith, by nlinarith⟩
      · have hΔ : Δ_vec i = 0 := by simp [Δ_vec, m', hij, dyadicVertex_apply]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hΔ, mul_zero, add_zero, mem_Icc]
        exact ⟨hz_lo, hz_hi⟩
    have hy_deriv : ∀ t : ℝ, HasDerivAt y (ω₀.hamiltonianVectorField (H t) (y t)) t := by
      intro t
      have hψ1 : ψ =ᶠ[𝓝 (y t)] fun _ ↦ (1 : ℝ) := by
        filter_upwards [isOpen_interior.mem_nhds (hK_int (hy_mem t))] with w hw
        exact interior_subset hw
      have hGL : G =ᶠ[𝓝 (y t)] L := by
        filter_upwards [hψ1] with w hw; simp [G, hw]
      have hfderiv : HasFDerivAt G ((innerSL ℝ (-v.2)).coprod (innerSL ℝ v.1)) (y t) :=
        L.hasFDerivAt.congr_of_eventuallyEq hGL
      have hXG : ω₀.hamiltonianVectorField G (y t) = v := by
        rw [TauCeti.stdSymplecticForm_hamiltonianVectorField hfderiv, neg_neg, Prod.mk.eta]
      have hXH : ω₀.hamiltonianVectorField (H t) (y t) = deriv α t • v := by
        change ω₀.hamiltonianVectorField (fun w ↦ deriv α t * G w) (y t) = _
        rw [ω₀.hamiltonianVectorField_const_mul, hXG]
      rw [hXH]
      have hadd : HasDerivAt (fun u : ℝ ↦ eP z + α u • v) (0 + deriv α t • v) t :=
        (hasDerivAt_const t (eP z)).add (((hα_diff t).hasDerivAt).smul_const v)
      simpa only [zero_add] using hadd
    have hode := ω₀.eq_timeDependentHamiltonianFlow H hX hy_deriv 0 1
    have hα0 : α 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have hα1 : α 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hy0 : y 0 = eP z := by simp [y, hα0]
    have hy1 : y 1 = eP (z + Δ_vec) := by simp [y, v, hα1, map_add]
    rw [hy0, hy1] at hode
    dsimp [φ]
    rw [← hode, eP.symm_apply_apply]
  · intro c hc
    refine translateOnCell_of_eq_self fun z hz ↦ hφ_id_not_C₀ z fun hzC ↦ hc ?_
    refine ⟨fun i hij ↦ ?_, ?_, ?_⟩
    · have hC : z i ∈ Icc (h * (m i : ℝ)) (h * ((m i : ℝ) + 1)) := by
        simpa [C₀, hij] using hzC i (mem_univ i)
      obtain ⟨hz_lo, hz_hi⟩ := mem_trimmedDyadicCell_iff.mp hz i
      have h1 : (c i : ℝ) < (m i : ℝ) + 1 :=
        (mul_lt_mul_iff_right₀ hh).mp (by linarith [hC.2])
      have h2 : (m i : ℝ) < (c i : ℝ) + 1 :=
        (mul_lt_mul_iff_right₀ hh).mp (by linarith [hC.1])
      have h1' : c i < m i + 1 := by exact_mod_cast h1
      have h2' : m i < c i + 1 := by exact_mod_cast h2
      omega
    · have hC : z j ∈ Icc (h * (lo_j : ℝ)) (h * ((hi_j : ℝ) + 1)) := by
        simpa [C₀] using hzC j (mem_univ j)
      obtain ⟨_, hz_hi⟩ := mem_trimmedDyadicCell_iff.mp hz j
      have h1 : (lo_j : ℝ) < (c j : ℝ) + 1 :=
        (mul_lt_mul_iff_right₀ hh).mp (by linarith [hC.1])
      have h1' : lo_j < c j + 1 := by exact_mod_cast h1
      omega
    · have hC : z j ∈ Icc (h * (lo_j : ℝ)) (h * ((hi_j : ℝ) + 1)) := by
        simpa [C₀] using hzC j (mem_univ j)
      obtain ⟨hz_lo, _⟩ := mem_trimmedDyadicCell_iff.mp hz j
      have h1 : (c j : ℝ) < (hi_j : ℝ) + 1 :=
        (mul_lt_mul_iff_right₀ hh).mp (by linarith [hC.2])
      have h1' : c j < hi_j + 1 := by exact_mod_cast h1
      omega

/-! ### 2. Constructive Collision-Free Box Permutation (`exists_hamDiff_permute_trimmedBoxes`) -/

/-- Diagonal parking slot `(q₀ := M + 1 + r, p₀ := M + 1 + r, others := 0)` outside `[-M, M]^{2n}`
used for collision-free box evacuation and transpositions when `1 ≤ n`. -/
private def diagSlot {n : ℕ} (hn : 1 ≤ n) (M r : ℕ) : Fin n ⊕ Fin n → ℤ :=
  fun i ↦ if i = Sum.inl ⟨0, hn⟩ ∨ i = Sum.inr ⟨0, hn⟩ then (M : ℤ) + 1 + (r : ℤ) else 0

private def zeroCoordsList {n : ℕ} (L : List (Fin n ⊕ Fin n)) (cur : Fin n ⊕ Fin n → ℤ) :
    Fin n ⊕ Fin n → ℤ :=
  L.foldl (fun acc i ↦ Function.update acc i 0) cur

private lemma zeroCoordsList_apply {n : ℕ} (L : List (Fin n ⊕ Fin n)) (cur : Fin n ⊕ Fin n → ℤ)
    (j : Fin n ⊕ Fin n) :
    zeroCoordsList L cur j = if j ∈ L then 0 else cur j := by
  induction L generalizing cur with
  | nil => simp [zeroCoordsList]
  | cons i tl ih =>
    simp only [zeroCoordsList, List.foldl_cons, List.mem_cons]
    change zeroCoordsList tl (Function.update cur i 0) j = _
    rw [ih]
    by_cases htl : j ∈ tl
    · simp [htl]
    · by_cases hij : j = i
      · subst hij; simp [htl]
      · simp [htl, hij]

private lemma exists_hamDiff_zero_coords {n : ℕ} (hn : 1 ≤ n) (k B : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (h2δ : 2 * δ < dyadicStep k) (top_c : ℤ)
    (L : List (Fin n ⊕ Fin n)) (hL : ∀ i ∈ L, i ≠ Sum.inr ⟨0, hn⟩)
    (cur : Fin n ⊕ Fin n → ℤ) (hp₀ : cur (Sum.inr ⟨0, hn⟩) = top_c)
    (hcurB : ∀ i, |cur i| ≤ (B : ℤ)) :
    ∃ φ : PhaseSpace n → PhaseSpace n,
      IsCompactlySupportedHamDiff n φ ∧
      (∀ z ∉ boxSupport n k B, φ z = z) ∧
      translateOnCell k δ cur (zeroCoordsList L cur) φ ∧
      ∀ c : Fin n ⊕ Fin n → ℤ, c (Sum.inr ⟨0, hn⟩) ≠ top_c → translateOnCell k δ c c φ := by
  induction L generalizing cur with
  | nil =>
    exact ⟨id, isCompactlySupportedHamDiff_id n, fun _ _ ↦ rfl, translateOnCell_id cur,
      fun c _ ↦ translateOnCell_id c⟩
  | cons i tl ih =>
    have hi_ne : i ≠ Sum.inr ⟨0, hn⟩ := hL i List.mem_cons_self
    obtain ⟨φ₁, hφ₁, hsupp₁, hmove₁, hfix₁⟩ :=
      exists_hamDiff_translate_box_coord n k B hδ h2δ cur i 0 hcurB (by simp)
    let cur' := Function.update cur i 0
    have hp₀' : cur' (Sum.inr ⟨0, hn⟩) = top_c := by
      dsimp [cur']; rw [Function.update_of_ne hi_ne.symm, hp₀]
    have hcurB' : ∀ coord, |cur' coord| ≤ (B : ℤ) := fun coord ↦ by
      dsimp [cur']
      by_cases hc : coord = i
      · subst hc; simp
      · rw [Function.update_of_ne hc]; exact hcurB coord
    obtain ⟨φ₂, hφ₂, hsupp₂, hmove₂, hfix₂⟩ :=
      ih (fun j hj ↦ hL j (List.mem_cons_of_mem i hj)) cur' hp₀' hcurB'
    refine ⟨φ₂ ∘ φ₁, isCompactlySupportedHamDiff_comp hφ₂ hφ₁, fun z hz ↦ ?_,
      translateOnCell_comp hmove₂ hmove₁, fun c hc ↦ ?_⟩
    · simp only [Function.comp_apply, hsupp₁ z hz, hsupp₂ z hz]
    · refine translateOnCell_comp (hfix₂ c hc) (hfix₁ c fun hbad ↦ ?_)
      exact hc (hbad.1 (Sum.inr ⟨0, hn⟩) hi_ne.symm ▸ hp₀)

/-- Inductive top-to-bottom evacuation of any finite set `S` of cells in `[-M, M]^{2n}` onto the
diagonal parking slots `diagSlot hn M r` (`r < S.card`) inside `boxSupport n k (M + S.card)`. -/
private lemma exists_hamDiff_evacuate {n : ℕ} (hn : 1 ≤ n) (k M s : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (h2δ : 2 * δ < dyadicStep k)
    (S : Finset (Fin n ⊕ Fin n → ℤ)) (hcard : S.card = s)
    (hSB : ∀ m ∈ S, ∀ i, |m i| ≤ (M : ℤ)) :
    ∃ (e : S ≃ Fin s) (φ : PhaseSpace n → PhaseSpace n),
      IsCompactlySupportedHamDiff n φ ∧
      (∀ z ∉ boxSupport n k (M + s), φ z = z) ∧
      ∀ m : S, translateOnCell k δ m.1 (diagSlot hn M (e m).1) φ := by
  induction s generalizing S with
  | zero =>
    have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS0
    exact ⟨Equiv.equivOfIsEmpty _ _, id, isCompactlySupportedHamDiff_id n,
      fun _ _ ↦ rfl, fun m ↦ False.elim (Finset.notMem_empty m.1 m.2)⟩
  | succ s' ih =>
    let q₀ : Fin n ⊕ Fin n := Sum.inl ⟨0, hn⟩
    let p₀ : Fin n ⊕ Fin n := Sum.inr ⟨0, hn⟩
    have hqp : q₀ ≠ p₀ := Sum.inl_ne_inr
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m_top, hm_top, hmax_p₀⟩ := S.exists_max_image (fun m ↦ m p₀) hne
    let S' := S.erase m_top
    have hcard' : S'.card = s' := by rw [Finset.card_erase_of_mem hm_top, hcard]; rfl
    let B := M + (s' + 1)
    let top_c : ℤ := (M : ℤ) + 1 + (s' : ℤ)
    have htopB : |top_c| ≤ (B : ℤ) := by
      rw [abs_of_nonneg (by positivity)]; dsimp [top_c, B]; omega
    have hm_topB : ∀ i, |m_top i| ≤ (B : ℤ) := fun i ↦
      (hSB m_top hm_top i).trans (by dsimp [B]; omega)
    obtain ⟨φ₁, hφ₁, hsupp₁, hmove₁, hfix₁⟩ :=
      exists_hamDiff_translate_box_coord n k B hδ h2δ m_top p₀ top_c hm_topB htopB
    let m₁ := Function.update m_top p₀ top_c
    have hm₁B : ∀ i, |m₁ i| ≤ (B : ℤ) := fun i ↦ by
      by_cases hi : i = p₀
      · subst hi; simpa [m₁] using htopB
      · simpa [m₁, hi] using hm_topB i
    obtain ⟨φ₂, hφ₂, hsupp₂, hmove₂, hfix₂⟩ :=
      exists_hamDiff_translate_box_coord n k B hδ h2δ m₁ q₀ top_c hm₁B htopB
    let m₂ := Function.update m₁ q₀ top_c
    have hm₂B : ∀ i, |m₂ i| ≤ (B : ℤ) := fun i ↦ by
      by_cases hi : i = q₀
      · subst hi; simpa [m₂] using htopB
      · simpa [m₂, hi] using hm₁B i
    have hm₂_p₀ : m₂ p₀ = top_c := by simp [m₂, m₁, hqp.symm]
    let L := (Finset.univ.filter fun i : Fin n ⊕ Fin n ↦ i ≠ q₀ ∧ i ≠ p₀).toList
    have hL : ∀ i ∈ L, i ≠ p₀ := fun i hi ↦
      (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2.2
    obtain ⟨φ₃, hφ₃, hsupp₃, hmove₃, hfix₃⟩ :=
      exists_hamDiff_zero_coords hn k B hδ h2δ top_c L hL m₂ hm₂_p₀ hm₂B
    have hzero_eq : zeroCoordsList L m₂ = diagSlot hn M s' := by
      ext i
      rw [zeroCoordsList_apply]
      by_cases hi : i = q₀ ∨ i = p₀
      · have hnotL : i ∉ L := by
          intro hmem
          have hf := (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2
          rcases hi with rfl | rfl
          · exact hf.1 rfl
          · exact hf.2 rfl
        have h1 : (if i ∈ L then (0 : ℤ) else m₂ i) = m₂ i := by
          by_cases h : i ∈ L <;> [exact absurd h hnotL; simp [h]]
        have h2 : diagSlot hn M s' i = (M : ℤ) + 1 + (s' : ℤ) := by
          dsimp [diagSlot]
          by_cases h : i = Sum.inl ⟨0, hn⟩ ∨ i = Sum.inr ⟨0, hn⟩ <;> [simp [h]; exact absurd hi h]
        rw [h1, h2]
        rcases hi with rfl | rfl
        · simp [m₂, top_c]
        · exact hm₂_p₀
      · have hinL : i ∈ L :=
          Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_or.mp hi⟩)
        have h1 : (if i ∈ L then (0 : ℤ) else m₂ i) = 0 := by
          by_cases h : i ∈ L <;> [simp [h]; exact absurd hinL h]
        have h2 : diagSlot hn M s' i = 0 := by
          dsimp [diagSlot]
          by_cases h : i = Sum.inl ⟨0, hn⟩ ∨ i = Sum.inr ⟨0, hn⟩ <;> [exact absurd h hi; simp [h]]
        rw [h1, h2]
    let φ_top := φ₃ ∘ φ₂ ∘ φ₁
    have hφ_top : IsCompactlySupportedHamDiff n φ_top :=
      isCompactlySupportedHamDiff_comp hφ₃ (isCompactlySupportedHamDiff_comp hφ₂ hφ₁)
    have hsupp_top : ∀ z ∉ boxSupport n k B, φ_top z = z := fun z hz ↦ by
      simp only [φ_top, Function.comp_apply, hsupp₁ z hz, hsupp₂ z hz, hsupp₃ z hz]
    have hmove_top : translateOnCell k δ m_top (diagSlot hn M s') φ_top := by
      rw [← hzero_eq]
      exact translateOnCell_comp hmove₃ (translateOnCell_comp hmove₂ hmove₁)
    have hfix_S' : ∀ m ∈ S', translateOnCell k δ m m φ_top := by
      intro m hmS'
      obtain ⟨hm_ne, hmS⟩ := Finset.mem_erase.mp hmS'
      have hmp₀_le : m p₀ ≤ m_top p₀ := hmax_p₀ m hmS
      have hmp₀_lt : m p₀ < top_c := by
        have h1 : m p₀ ≤ (M : ℤ) := (abs_le.mp (hSB m hmS p₀)).2
        dsimp [top_c]; omega
      have h1 : translateOnCell k δ m m φ₁ := by
        refine hfix₁ m fun ⟨heq, hlo, _⟩ ↦ hm_ne ?_
        have hmin : min (m_top p₀) top_c = m_top p₀ :=
          min_eq_left (le_trans (abs_le.mp (hSB m_top hm_top p₀)).2 (by dsimp [top_c]; omega))
        rw [hmin] at hlo
        ext i
        by_cases hi : i = p₀
        · subst hi; omega
        · exact heq i hi
      have h2 : translateOnCell k δ m m φ₂ := by
        refine hfix₂ m fun ⟨heq, _, _⟩ ↦ hmp₀_lt.ne ?_
        rw [heq p₀ hqp.symm]; simp [m₁]
      have h3 : translateOnCell k δ m m φ₃ := hfix₃ m hmp₀_lt.ne
      exact translateOnCell_comp h3 (translateOnCell_comp h2 h1)
    obtain ⟨e', φ_rest, hφ_rest, hsupp_rest, hmove_rest⟩ :=
      ih S' hcard' fun m hm ↦ hSB m (Finset.erase_subset m_top S hm)
    have hrest_fix_slot :
        translateOnCell k δ (diagSlot hn M s') (diagSlot hn M s') φ_rest := by
      refine translateOnCell_of_eq_self fun z hz ↦ hsupp_rest z ?_
      refine notMem_boxSupport_of_gt hδ (i := q₀) ?_ hz
      simp [diagSlot, q₀]
    let e : S ≃ Fin (s' + 1) :=
      { toFun := fun x ↦
          if hx : x.1 = m_top then Fin.last s'
          else (e' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).castSucc
        invFun := fun r ↦
          if hr : r = Fin.last s' then ⟨m_top, hm_top⟩
          else ⟨(e'.symm (r.castPred hr)).1,
            Finset.erase_subset m_top S (e'.symm (r.castPred hr)).2⟩
        left_inv := fun x ↦ by
          dsimp only
          split_ifs
          · exact Subtype.ext (by symm; assumption)
          · contradiction
          · exact False.elim ((Fin.castSucc_lt_last _).ne (by assumption))
          · exact Subtype.ext (by simp)
        right_inv := fun r ↦ by
          dsimp only
          split_ifs
          · symm; assumption
          · contradiction
          · exact False.elim ((Finset.mem_erase.mp (e'.symm _).2).1 (by assumption))
          · simp }
    refine ⟨e, φ_rest ∘ φ_top, isCompactlySupportedHamDiff_comp hφ_rest hφ_top,
      fun z hz ↦ ?_, fun x ↦ ?_⟩
    · have hz' : z ∉ boxSupport n k (M + s') := fun h ↦
        hz (boxSupport_mono (by omega : M + s' ≤ B) h)
      simp only [Function.comp_apply, hsupp_top z hz, hsupp_rest z hz']
    · by_cases hx : x.1 = m_top
      · have he : (e x).1 = s' := by simp [e, hx]
        rw [he, hx]
        exact translateOnCell_comp hrest_fix_slot hmove_top
      · have hx' : x.1 ∈ S' := Finset.mem_erase.mpr ⟨hx, x.2⟩
        have he : (e x).1 = (e' ⟨x.1, hx'⟩).1 := by simp [e, hx]
        rw [he]
        exact translateOnCell_comp (hmove_rest ⟨x.1, hx'⟩) (hfix_S' x.1 hx')

/-- Collision-free 5-move transposition swapping `diagSlot hn M r₁` and `diagSlot hn M r₂`
(`r₁ ≠ r₂`, `r₁, r₂ < s`) via parking lane `M + s + 1` while fixing all other `diagSlot hn M r`. -/
private lemma exists_hamDiff_swap_diagSlots {n : ℕ} (hn : 1 ≤ n) (k M s : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (h2δ : 2 * δ < dyadicStep k) (r₁ r₂ : Fin s) (hne : r₁ ≠ r₂) :
    ∃ φ : PhaseSpace n → PhaseSpace n,
      IsCompactlySupportedHamDiff n φ ∧
      (∀ z ∉ boxSupport n k (M + s + 1), φ z = z) ∧
      ∀ r : Fin s, translateOnCell k δ (diagSlot hn M r.1)
        (diagSlot hn M (Equiv.swap r₁ r₂ r).1) φ := by
  let q₀ : Fin n ⊕ Fin n := Sum.inl ⟨0, hn⟩
  let p₀ : Fin n ⊕ Fin n := Sum.inr ⟨0, hn⟩
  have hqp : q₀ ≠ p₀ := Sum.inl_ne_inr
  let B := M + s + 1
  let top_c : ℤ := (M : ℤ) + (s : ℤ) + 1
  let c₁ : ℤ := (M : ℤ) + 1 + (r₁.1 : ℤ)
  let c₂ : ℤ := (M : ℤ) + 1 + (r₂.1 : ℤ)
  have hr₁_lt := r₁.2
  have hr₂_lt := r₂.2
  have hc_ne : c₁ ≠ c₂ := by
    intro h; apply hne; apply Fin.ext; dsimp [c₁, c₂] at h; omega
  have hslotB : ∀ r : Fin s, ∀ i, |diagSlot hn M r.1 i| ≤ (B : ℤ) := fun r i ↦ by
    have hr := r.2
    simp only [diagSlot]
    split_ifs
    · rw [abs_of_nonneg (by positivity)]; dsimp [B]; omega
    · simp
  have htopB : |top_c| ≤ (B : ℤ) := by rw [abs_of_nonneg (by positivity)]; dsimp [top_c, B]; omega
  have hc₁B : |c₁| ≤ (B : ℤ) := by rw [abs_of_nonneg (by positivity)]; dsimp [c₁, B]; omega
  have hc₂B : |c₂| ≤ (B : ℤ) := by rw [abs_of_nonneg (by positivity)]; dsimp [c₂, B]; omega
  let D := fun r : Fin s ↦ diagSlot hn M r.1
  let P₁ := Function.update (D r₁) p₀ top_c
  let P₂ := Function.update P₁ q₀ c₂
  let Q₁ := Function.update (D r₂) q₀ c₁
  have hP₁_eq_P₂ : Function.update P₂ p₀ c₂ = D r₂ := by
    ext i
    by_cases hiq : i = q₀
    · subst hiq; simp [P₂, P₁, D, diagSlot, q₀, hqp, c₂]
    · by_cases hip : i = p₀
      · subst hip; simp [P₂, D, diagSlot, p₀, c₂]
      · simp [P₂, P₁, D, diagSlot, hiq, hip, q₀, p₀]
  have hQ₁_eq_Dr₁ : Function.update Q₁ p₀ c₁ = D r₁ := by
    ext i
    by_cases hiq : i = q₀
    · subst hiq; simp [Q₁, D, diagSlot, q₀, hqp, c₁]
    · by_cases hip : i = p₀
      · subst hip; simp [Q₁, D, diagSlot, p₀, c₁]
      · simp [Q₁, D, diagSlot, hiq, hip, q₀, p₀]
  have hP₁B : ∀ i, |P₁ i| ≤ (B : ℤ) := fun i ↦ by
    by_cases h : i = p₀ <;> [simpa [P₁, h] using htopB; simpa [P₁, h] using hslotB r₁ i]
  have hP₂B : ∀ i, |P₂ i| ≤ (B : ℤ) := fun i ↦ by
    by_cases h : i = q₀ <;> [simpa [P₂, h] using hc₂B; simpa [P₂, h] using hP₁B i]
  have hQ₁B : ∀ i, |Q₁ i| ≤ (B : ℤ) := fun i ↦ by
    by_cases h : i = q₀ <;> [simpa [Q₁, h] using hc₁B; simpa [Q₁, h] using hslotB r₂ i]
  obtain ⟨φ₁, hφ₁, hs₁, hm₁, hf₁⟩ :=
    exists_hamDiff_translate_box_coord n k B hδ h2δ (D r₁) p₀ top_c (hslotB r₁) htopB
  obtain ⟨φ₂, hφ₂, hs₂, hm₂, hf₂⟩ :=
    exists_hamDiff_translate_box_coord n k B hδ h2δ P₁ q₀ c₂ hP₁B hc₂B
  obtain ⟨φ₃, hφ₃, hs₃, hm₃, hf₃⟩ :=
    exists_hamDiff_translate_box_coord n k B hδ h2δ (D r₂) q₀ c₁ (hslotB r₂) hc₁B
  obtain ⟨φ₄, hφ₄, hs₄, hm₄, hf₄⟩ :=
    exists_hamDiff_translate_box_coord n k B hδ h2δ Q₁ p₀ c₁ hQ₁B hc₁B
  obtain ⟨φ₅, hφ₅, hs₅, hm₅, hf₅⟩ :=
    exists_hamDiff_translate_box_coord n k B hδ h2δ P₂ p₀ c₂ hP₂B hc₂B
  let φ := φ₅ ∘ φ₄ ∘ φ₃ ∘ φ₂ ∘ φ₁
  have hφ : IsCompactlySupportedHamDiff n φ :=
    isCompactlySupportedHamDiff_comp hφ₅ (isCompactlySupportedHamDiff_comp hφ₄
      (isCompactlySupportedHamDiff_comp hφ₃ (isCompactlySupportedHamDiff_comp hφ₂ hφ₁)))
  refine ⟨φ, hφ, fun z hz ↦ by
    simp only [φ, Function.comp_apply, hs₁ z hz, hs₂ z hz, hs₃ z hz, hs₄ z hz, hs₅ z hz], ?_⟩
  intro r
  by_cases hr₁ : r = r₁
  · subst hr₁
    rw [Equiv.swap_apply_left]
    have h3 : translateOnCell k δ P₂ P₂ φ₃ := hf₃ P₂ fun ⟨heq, _, _⟩ ↦ by
      have h := heq p₀ hqp.symm
      change P₂ p₀ = D r₂ p₀ at h
      have hP₂ : P₂ p₀ = top_c := by simp [P₂, P₁, hqp.symm]
      have hDr₂ : D r₂ p₀ = c₂ := by simp [D, diagSlot, p₀, c₂]
      rw [hP₂, hDr₂] at h; dsimp [top_c, c₂] at h; omega
    have h4 : translateOnCell k δ P₂ P₂ φ₄ := hf₄ P₂ fun ⟨heq, _, _⟩ ↦ by
      have h := heq q₀ hqp
      change P₂ q₀ = Q₁ q₀ at h
      have hP₂ : P₂ q₀ = c₂ := by simp [P₂]
      have hQ₁ : Q₁ q₀ = c₁ := by simp [Q₁]
      rw [hP₂, hQ₁] at h; exact hc_ne.symm h
    have h5 : translateOnCell k δ P₂ (D r₂) φ₅ := hP₁_eq_P₂ ▸ hm₅
    exact translateOnCell_comp h5 (translateOnCell_comp h4
      (translateOnCell_comp h3 (translateOnCell_comp hm₂ hm₁)))
  · by_cases hr₂ : r = r₂
    · subst hr₂
      rw [Equiv.swap_apply_right]
      have h1 : translateOnCell k δ (D r) (D r) φ₁ := hf₁ (D r) fun ⟨heq, _, _⟩ ↦ by
        have h := heq q₀ hqp
        change D r q₀ = D r₁ q₀ at h
        have hDr₂ : D r q₀ = c₂ := by simp [D, diagSlot, q₀, c₂]
        have hDr₁ : D r₁ q₀ = c₁ := by simp [D, diagSlot, q₀, c₁]
        rw [hDr₂, hDr₁] at h; exact hc_ne.symm h
      have h2 : translateOnCell k δ (D r) (D r) φ₂ := hf₂ (D r) fun ⟨heq, _, _⟩ ↦ by
        have h := heq p₀ hqp.symm
        change D r p₀ = P₁ p₀ at h
        have hDr₂ : D r p₀ = c₂ := by simp [D, diagSlot, p₀, c₂]
        have hP₁ : P₁ p₀ = top_c := by simp [P₁]
        rw [hDr₂, hP₁] at h; dsimp [top_c, c₂] at h; omega
      have h4 : translateOnCell k δ Q₁ (D r₁) φ₄ := hQ₁_eq_Dr₁ ▸ hm₄
      have h5 : translateOnCell k δ (D r₁) (D r₁) φ₅ := hf₅ (D r₁) fun ⟨heq, _, _⟩ ↦ by
        have h := heq q₀ hqp
        change D r₁ q₀ = P₂ q₀ at h
        have hDr₁ : D r₁ q₀ = c₁ := by simp [D, diagSlot, q₀, c₁]
        have hP₂ : P₂ q₀ = c₂ := by simp [P₂]
        rw [hDr₁, hP₂] at h; exact hc_ne h
      exact translateOnCell_comp h5 (translateOnCell_comp h4
        (translateOnCell_comp hm₃ (translateOnCell_comp h2 h1)))
    · rw [Equiv.swap_apply_of_ne_of_ne hr₁ hr₂]
      have hcr_ne₁ : (M : ℤ) + 1 + (r.1 : ℤ) ≠ c₁ := by
        intro h; apply hr₁; apply Fin.ext; dsimp [c₁] at h; omega
      have hcr_ne₂ : (M : ℤ) + 1 + (r.1 : ℤ) ≠ c₂ := by
        intro h; apply hr₂; apply Fin.ext; dsimp [c₂] at h; omega
      have hDrq : D r q₀ = (M : ℤ) + 1 + (r.1 : ℤ) := by simp [D, diagSlot, q₀]
      have hDrp : D r p₀ = (M : ℤ) + 1 + (r.1 : ℤ) := by simp [D, diagSlot, p₀]
      have h1 : translateOnCell k δ (D r) (D r) φ₁ := hf₁ (D r) fun ⟨heq, _, _⟩ ↦ by
        have h := heq q₀ hqp
        change D r q₀ = D r₁ q₀ at h
        have hDr₁ : D r₁ q₀ = c₁ := by simp [D, diagSlot, q₀, c₁]
        rw [hDrq, hDr₁] at h; exact hcr_ne₁ h
      have h2 : translateOnCell k δ (D r) (D r) φ₂ := hf₂ (D r) fun ⟨heq, _, _⟩ ↦ by
        have h := heq p₀ hqp.symm
        change D r p₀ = P₁ p₀ at h
        have hP₁ : P₁ p₀ = top_c := by simp [P₁]
        have hr_lt := r.2
        rw [hDrp, hP₁] at h; dsimp [top_c] at h; omega
      have h3 : translateOnCell k δ (D r) (D r) φ₃ := hf₃ (D r) fun ⟨heq, _, _⟩ ↦ by
        have h := heq p₀ hqp.symm
        change D r p₀ = D r₂ p₀ at h
        have hDr₂ : D r₂ p₀ = c₂ := by simp [D, diagSlot, p₀, c₂]
        rw [hDrp, hDr₂] at h; exact hcr_ne₂ h
      have h4 : translateOnCell k δ (D r) (D r) φ₄ := hf₄ (D r) fun ⟨heq, _, _⟩ ↦ by
        have h := heq q₀ hqp
        change D r q₀ = Q₁ q₀ at h
        have hQ₁ : Q₁ q₀ = c₁ := by simp [Q₁]
        rw [hDrq, hQ₁] at h; exact hcr_ne₁ h
      have h5 : translateOnCell k δ (D r) (D r) φ₅ := hf₅ (D r) fun ⟨heq, _, _⟩ ↦ by
        have h := heq q₀ hqp
        change D r q₀ = P₂ q₀ at h
        have hP₂ : P₂ q₀ = c₂ := by simp [P₂]
        rw [hDrq, hP₂] at h; exact hcr_ne₂ h
      exact translateOnCell_comp h5 (translateOnCell_comp h4
        (translateOnCell_comp h3 (translateOnCell_comp h2 h1)))

private lemma exists_hamDiff_perm_diagSlots {n : ℕ} (hn : 1 ≤ n) (k M s : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (h2δ : 2 * δ < dyadicStep k) (τ : Equiv.Perm (Fin s)) :
    ∃ φ : PhaseSpace n → PhaseSpace n,
      IsCompactlySupportedHamDiff n φ ∧
      (∀ z ∉ boxSupport n k (M + s + 1), φ z = z) ∧
      ∀ r : Fin s, translateOnCell k δ (diagSlot hn M r.1) (diagSlot hn M (τ r).1) φ := by
  refine Equiv.Perm.swap_induction_on τ ?_ ?_
  · exact ⟨id, isCompactlySupportedHamDiff_id n, fun _ _ ↦ rfl,
      fun r ↦ translateOnCell_id (diagSlot hn M r.1)⟩
  · intro f r₁ r₂ hne ⟨φ_f, hφ_f, hs_f, hm_f⟩
    obtain ⟨φ_sw, hφ_sw, hs_sw, hm_sw⟩ :=
      exists_hamDiff_swap_diagSlots hn k M s hδ h2δ r₁ r₂ hne
    refine ⟨φ_sw ∘ φ_f, isCompactlySupportedHamDiff_comp hφ_sw hφ_f,
      fun z hz ↦ by simp [hs_f z hz, hs_sw z hz],
      fun r ↦ translateOnCell_comp (hm_sw (f r)) (hm_f r)⟩

/-- Constructive compactly supported Hamiltonian box permutation (`2nd_draft.tex`, Section 4.2,
lines 313–317): for `1 ≤ n`, any dyadic level `k`, any finite set of lattice cells `Λ`, and any
permutation `σ : Equiv.Perm Λ`, there exists a `δ`-independent compact set `K` such that for every
collar width `0 < δ` with `2 * δ < dyadicStep k`, some compactly supported Hamiltonian
diffeomorphism `φ` fixes `Kᶜ` pointwise and rigidly translates each `trimmedDyadicCell n k δ m`
onto `trimmedDyadicCell n k δ (σ m)`. -/
theorem exists_hamDiff_permute_trimmedBoxes {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (Λ : Finset (Fin n ⊕ Fin n → ℤ)) (σ : Equiv.Perm Λ) :
    ∃ K : Set (PhaseSpace n), IsCompact K ∧
      ∀ {δ : ℝ}, 0 < δ → 2 * δ < dyadicStep k →
        ∃ φ : PhaseSpace n → PhaseSpace n,
          IsCompactlySupportedHamDiff n φ ∧
          (∀ z ∉ K, φ z = z) ∧
          ∀ m : Λ, ∀ z ∈ trimmedDyadicCell n k δ m.1,
            φ z = z + (dyadicVertex k (σ m).1 - dyadicVertex k m.1) := by
  let M : ℕ := Λ.sup fun m ↦ Finset.univ.sup fun i ↦ (m i).natAbs
  have hΛM : ∀ m ∈ Λ, ∀ i, |m i| ≤ (M : ℤ) := by
    intro m hm i
    have h1 : (m i).natAbs ≤ Finset.univ.sup fun j ↦ (m j).natAbs :=
      Finset.le_sup (f := fun j ↦ (m j).natAbs) (Finset.mem_univ i)
    have h2 : (Finset.univ.sup fun j ↦ (m j).natAbs) ≤ M :=
      Finset.le_sup (f := fun m' ↦ Finset.univ.sup fun j ↦ (m' j).natAbs) hm
    have h3 : ((m i).natAbs : ℤ) ≤ (M : ℤ) := by exact_mod_cast h1.trans h2
    rwa [Int.natCast_natAbs] at h3
  let B := M + Λ.card + 1
  refine ⟨boxSupport n k B, isCompact_boxSupport n k B, fun {δ} hδ h2δ ↦ ?_⟩
  obtain ⟨e, φ_evac, hφ_evac, hs_evac, hm_evac⟩ :=
    exists_hamDiff_evacuate hn k M Λ.card hδ h2δ Λ rfl hΛM
  have hs_evac' : ∀ z ∉ boxSupport n k B, φ_evac z = z := fun z hz ↦
    hs_evac z fun h ↦ hz (boxSupport_mono (by dsimp [B]; omega) h)
  let τ : Equiv.Perm (Fin Λ.card) := e.symm.trans (σ.trans e)
  obtain ⟨φ_τ, hφ_τ, hs_τ, hm_τ⟩ :=
    exists_hamDiff_perm_diagSlots hn k M Λ.card hδ h2δ τ
  let φ_uned := (Equiv.ofBijective φ_evac hφ_evac.bijective).symm
  have hφ_uned : IsCompactlySupportedHamDiff n φ_uned := hφ_evac.symm
  have hs_uned : ∀ z ∉ boxSupport n k B, φ_uned z = z := fun z hz ↦ by
    have h := hs_evac' z hz
    dsimp [φ_uned]
    conv_lhs => rw [← h]
    exact Equiv.ofBijective_symm_apply_apply φ_evac hφ_evac.bijective z
  refine ⟨φ_uned ∘ φ_τ ∘ φ_evac,
    isCompactlySupportedHamDiff_comp hφ_uned (isCompactlySupportedHamDiff_comp hφ_τ hφ_evac),
    fun z hz ↦ by simp [hs_evac' z hz, hs_τ z hz, hs_uned z hz], fun m ↦ ?_⟩
  have hτ_eq : τ (e m) = e (σ m) := by simp [τ]
  have h1 : translateOnCell k δ m.1 (diagSlot hn M (e m).1) φ_evac := hm_evac m
  have h2 : translateOnCell k δ (diagSlot hn M (e m).1) (diagSlot hn M (e (σ m)).1) φ_τ := by
    simpa [hτ_eq] using hm_τ (e m)
  have h3 : translateOnCell k δ (diagSlot hn M (e (σ m)).1) (σ m).1 φ_uned :=
    translateOnCell_symm hφ_evac.bijective (hm_evac (σ m))
  exact translateOnCell_comp h3 (translateOnCell_comp h2 h1)

/-! ### 3. Piecewise-Translation Dyadic Equivalence and Lattice Helpers -/

/-- Piecewise-translation bijection permuting half-open dyadic cells `dyadicCell n k m` (`m ∈ Λ`)
and fixing `(⋃ m ∈ Λ, dyadicCell n k m)ᶜ`. -/
noncomputable def dyadicPermFun {n : ℕ} (k : ℕ) (Λ : Finset (Fin n ⊕ Fin n → ℤ))
    (σ : Equiv.Perm Λ) (z : PhaseSpace n) : PhaseSpace n :=
  if hm : dyadicCellIndex k z ∈ Λ then
    z + (dyadicVertex k (σ ⟨dyadicCellIndex k z, hm⟩).1 - dyadicVertex k (dyadicCellIndex k z))
  else z

lemma add_sub_dyadicVertex_mem_dyadicCell {n k : ℕ} {a b : Fin n ⊕ Fin n → ℤ}
    {z : PhaseSpace n} (hz : z ∈ dyadicCell n k a) :
    z + (dyadicVertex k b - dyadicVertex k a) ∈ dyadicCell n k b := by
  rw [mem_dyadicCell_iff] at hz ⊢
  intro i
  obtain ⟨hlo, hhi⟩ := hz i
  simp only [Pi.add_apply, Pi.sub_apply, dyadicVertex_apply]
  exact ⟨by linarith, by linarith⟩

lemma dyadicPermFun_eq_on_cell {n k : ℕ} {Λ : Finset (Fin n ⊕ Fin n → ℤ)}
    (σ : Equiv.Perm Λ) (m : Λ) {z : PhaseSpace n} (hz : z ∈ dyadicCell n k m.1) :
    dyadicPermFun k Λ σ z = z + (dyadicVertex k (σ m).1 - dyadicVertex k m.1) := by
  have hidx : dyadicCellIndex k z = m.1 := mem_dyadicCell_iff_eq_dyadicCellIndex.mp hz
  simp [dyadicPermFun, hidx, m.2]

lemma dyadicPermFun_eq_self {n k : ℕ} {Λ : Finset (Fin n ⊕ Fin n → ℤ)}
    (σ : Equiv.Perm Λ) {z : PhaseSpace n} (hz : dyadicCellIndex k z ∉ Λ) :
    dyadicPermFun k Λ σ z = z := by
  simp [dyadicPermFun, hz]

private lemma dyadicPermFun_symm_comp {n k : ℕ} (Λ : Finset (Fin n ⊕ Fin n → ℤ))
    (σ : Equiv.Perm Λ) (z : PhaseSpace n) :
    dyadicPermFun k Λ σ.symm (dyadicPermFun k Λ σ z) = z := by
  by_cases hm : dyadicCellIndex k z ∈ Λ
  · let m : Λ := ⟨dyadicCellIndex k z, hm⟩
    have hz : z ∈ dyadicCell n k m.1 := mem_dyadicCell_iff_eq_dyadicCellIndex.mpr rfl
    have hw : dyadicPermFun k Λ σ z ∈ dyadicCell n k (σ m).1 := by
      rw [dyadicPermFun_eq_on_cell σ m hz]
      exact add_sub_dyadicVertex_mem_dyadicCell hz
    rw [dyadicPermFun_eq_on_cell σ.symm (σ m) hw, dyadicPermFun_eq_on_cell σ m hz]
    simp only [Equiv.symm_apply_apply]
    abel
  · rw [dyadicPermFun_eq_self σ hm, dyadicPermFun_eq_self σ.symm hm]

private lemma measurable_dyadicPermFun {n k : ℕ} (Λ : Finset (Fin n ⊕ Fin n → ℤ))
    (σ : Equiv.Perm Λ) : Measurable (dyadicPermFun k Λ σ) := by
  have heq : dyadicPermFun k Λ σ = fun z ↦
      z + ∑ m ∈ Λ.attach, (dyadicCell n k m.1).indicator
        (fun _ ↦ dyadicVertex k (σ m).1 - dyadicVertex k m.1) z := by
    ext z i
    by_cases hm : dyadicCellIndex k z ∈ Λ
    · let m₀ : Λ := ⟨dyadicCellIndex k z, hm⟩
      have hz₀ : z ∈ dyadicCell n k m₀.1 := mem_dyadicCell_iff_eq_dyadicCellIndex.mpr rfl
      rw [dyadicPermFun_eq_on_cell σ m₀ hz₀, Finset.sum_eq_single m₀]
      · simp [indicator_of_mem hz₀]
      · intro b _ hb
        have hnot : z ∉ dyadicCell n k b.1 := fun hzb ↦
          hb (Subtype.ext (mem_dyadicCell_iff_eq_dyadicCellIndex.mp hzb).symm)
        simp [indicator_of_notMem hnot]
      · intro hnot; exact False.elim (hnot (Finset.mem_attach _ m₀))
    · rw [dyadicPermFun_eq_self σ hm, Finset.sum_eq_zero]
      · simp
      · intro b _
        have hnot : z ∉ dyadicCell n k b.1 := fun hzb ↦
          hm (mem_dyadicCell_iff_eq_dyadicCellIndex.mp hzb ▸ b.2)
        simp [indicator_of_notMem hnot]
  rw [heq]
  exact measurable_id.add (Finset.measurable_sum _ fun m _ ↦
    measurable_const.indicator (measurableSet_dyadicCell n k m.1))

/-- Volume-preserving measurable equivalence induced by permuting the half-open dyadic cells in `Λ`
by rigid translations. -/
noncomputable def dyadicPermEquiv {n : ℕ} (k : ℕ) (Λ : Finset (Fin n ⊕ Fin n → ℤ))
    (σ : Equiv.Perm Λ) : MeasurePreservingEquiv n := by
  let e : PhaseSpace n ≃ᵐ PhaseSpace n :=
    { toFun := dyadicPermFun k Λ σ
      invFun := dyadicPermFun k Λ σ.symm
      left_inv := dyadicPermFun_symm_comp Λ σ
      right_inv := fun z ↦ by simpa using dyadicPermFun_symm_comp Λ σ.symm z
      measurable_toFun := measurable_dyadicPermFun Λ σ
      measurable_invFun := measurable_dyadicPermFun Λ σ.symm }
  refine ⟨e, e.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply e.measurable hs]
  let U : Set (PhaseSpace n) := ⋃ m ∈ Λ, dyadicCell n k m
  have hU : MeasurableSet U :=
    Finset.measurableSet_biUnion Λ fun m _ ↦ measurableSet_dyadicCell n k m
  have hdiff : e ⁻¹' s \ U = s \ U := by
    ext z
    simp only [Set.mem_sdiff, mem_preimage]
    refine ⟨fun ⟨hzs, hzU⟩ ↦ ?_, fun ⟨hzs, hzU⟩ ↦ ?_⟩
    · have hnot : dyadicCellIndex k z ∉ Λ := fun hm ↦
        hzU (mem_biUnion hm (mem_dyadicCell_iff_eq_dyadicCellIndex.mpr rfl))
      exact ⟨by simpa [e, dyadicPermFun_eq_self σ hnot] using hzs, hzU⟩
    · have hnot : dyadicCellIndex k z ∉ Λ := fun hm ↦
        hzU (mem_biUnion hm (mem_dyadicCell_iff_eq_dyadicCellIndex.mpr rfl))
      exact ⟨by simpa [e, dyadicPermFun_eq_self σ hnot] using hzs, hzU⟩
  have hinter : e ⁻¹' s ∩ U = ⋃ m ∈ Λ.attach, e ⁻¹' s ∩ dyadicCell n k m.1 := by
    ext z; simp [U, mem_iUnion]
  have hinter_s : s ∩ U = ⋃ m ∈ Λ.attach, s ∩ dyadicCell n k m.1 := by
    ext z; simp [U, mem_iUnion]
  have hdisj₁ : (Λ.attach : Set Λ).PairwiseDisjoint fun m ↦ e ⁻¹' s ∩ dyadicCell n k m.1 :=
    fun m₁ _ m₂ _ hne ↦ (pairwiseDisjoint_dyadicCell n k (Subtype.coe_ne_coe.mpr hne)).mono
      inter_subset_right inter_subset_right
  have hdisj₂ : (Λ.attach : Set Λ).PairwiseDisjoint fun m ↦ s ∩ dyadicCell n k m.1 :=
    fun m₁ _ m₂ _ hne ↦ (pairwiseDisjoint_dyadicCell n k (Subtype.coe_ne_coe.mpr hne)).mono
      inter_subset_right inter_subset_right
  have hcell_vol : ∀ m : Λ,
      volume (e ⁻¹' s ∩ dyadicCell n k m.1) = volume (s ∩ dyadicCell n k (σ m).1) := by
    intro m
    let v := dyadicVertex k (σ m).1 - dyadicVertex k m.1
    have hset : e ⁻¹' s ∩ dyadicCell n k m.1 =
        (fun z ↦ z + v) ⁻¹' (s ∩ dyadicCell n k (σ m).1) := by
      ext z
      simp only [mem_inter_iff, mem_preimage]
      refine ⟨fun ⟨hzs, hzm⟩ ↦ ?_, fun ⟨hzs, hzm⟩ ↦ ?_⟩
      · have hez : e z = z + v := dyadicPermFun_eq_on_cell σ m hzm
        exact ⟨hez ▸ hzs, add_sub_dyadicVertex_mem_dyadicCell hzm⟩
      · have hzm' : z ∈ dyadicCell n k m.1 := by
          have h := add_sub_dyadicVertex_mem_dyadicCell (b := m.1) hzm
          have heq : z + v + (dyadicVertex k m.1 - dyadicVertex k (σ m).1) = z := by
            dsimp [v]; abel
          rwa [heq] at h
        have hez : e z = z + v := dyadicPermFun_eq_on_cell σ m hzm'
        exact ⟨hez.symm ▸ hzs, hzm'⟩
    rw [hset, measure_preimage_add_right]
  have hsplit₁ := measure_inter_add_sdiff (μ := volume) (e ⁻¹' s) hU
  have hsplit₂ := measure_inter_add_sdiff (μ := volume) s hU
  have hsum_eq :
      (∑ m : Λ, volume (e ⁻¹' s ∩ dyadicCell n k m.1)) =
        ∑ m : Λ, volume (s ∩ dyadicCell n k m.1) := by
    simp_rw [hcell_vol]
    exact Equiv.sum_comp σ fun m ↦ volume (s ∩ dyadicCell n k m.1)
  rw [← hsplit₁, ← hsplit₂, hdiff, hinter, hinter_s,
    measure_biUnion_finset hdisj₁ (fun m _ ↦ (hs.preimage e.measurable).inter
      (measurableSet_dyadicCell n k m.1)),
    measure_biUnion_finset hdisj₂ (fun m _ ↦ hs.inter (measurableSet_dyadicCell n k m.1)),
    Finset.sum_attach Λ (fun m ↦ volume (e ⁻¹' s ∩ dyadicCell n k m)),
    Finset.sum_attach Λ (fun m ↦ volume (s ∩ dyadicCell n k m))]
  rw [Finset.sum_coe_sort Λ (fun m ↦ volume (e ⁻¹' _ ∩ dyadicCell n k m)),
    Finset.sum_coe_sort Λ (fun m ↦ volume (s ∩ dyadicCell n k m))] at hsum_eq
  rw [hsum_eq]

@[simp]
lemma dyadicPermEquiv_symm_apply {n : ℕ} (k : ℕ) (Λ : Finset (Fin n ⊕ Fin n → ℤ))
    (σ : Equiv.Perm Λ) (z : PhaseSpace n) :
    (dyadicPermEquiv k Λ σ).1.symm z = dyadicPermFun k Λ σ.symm z := by rfl

lemma dist_dyadicVertex_lt_dyadicStep {n k : ℕ} {m : Fin n ⊕ Fin n → ℤ}
    {z : PhaseSpace n} (hz : z ∈ dyadicCell n k m) :
    dist z (dyadicVertex k m) < dyadicStep k := by
  rw [dist_pi_lt_iff (dyadicStep_pos k)]
  intro i
  obtain ⟨hlo, hhi⟩ := mem_dyadicCell_iff.mp hz i
  rw [Real.dist_eq, dyadicVertex_apply, abs_lt]
  exact ⟨by linarith, by linarith⟩

lemma tendsto_setIntegral_compl_cube_zero {n : ℕ} {F : PhaseSpace n → ℝ}
    (hF : Integrable F) :
    Tendsto (fun R : ℕ ↦
      ∫ z in (Set.pi Set.univ fun _ : Fin n ⊕ Fin n ↦ Ico (-(R : ℝ)) (R : ℝ))ᶜ, F z)
      atTop (𝓝 0) := by
  let Q : ℕ → Set (PhaseSpace n) :=
    fun R ↦ (Set.pi Set.univ fun _ : Fin n ⊕ Fin n ↦ Ico (-(R : ℝ)) (R : ℝ))ᶜ
  have hQ_meas : ∀ R, MeasurableSet (Q R) :=
    fun R ↦ (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).compl
  change Tendsto (fun R : ℕ ↦ ∫ z in Q R, F z) atTop (𝓝 0)
  simp_rw [← integral_indicator (hQ_meas _)]
  have hlim : ∀ z : PhaseSpace n, Tendsto (fun R : ℕ ↦ (Q R).indicator F z) atTop (𝓝 0) := by
    intro z
    obtain ⟨R₀, hR₀⟩ := exists_nat_gt ‖z‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop R₀] with R hR
    have hz_in : z ∈ Set.pi Set.univ fun _ : Fin n ⊕ Fin n ↦ Ico (-(R : ℝ)) (R : ℝ) := by
      intro i _
      have hi : |z i| ≤ ‖z‖ := norm_le_pi_norm z i
      have hR' : (R₀ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      exact ⟨by linarith [abs_le.mp hi], by linarith [abs_le.mp hi]⟩
    exact (indicator_of_notMem (not_not.mpr hz_in) F).symm
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (fun z ↦ ‖F z‖)
    (fun R ↦ hF.aestronglyMeasurable.indicator (hQ_meas R)) hF.norm
    (fun R ↦ Filter.Eventually.of_forall fun z ↦ by
      rw [norm_indicator_eq_indicator_norm]
      exact indicator_le_self' (fun _ _ ↦ norm_nonneg _) z)
    (Filter.Eventually.of_forall hlim)

lemma dyadicApproxDist_eq_finset_sum {n k L₀ : ℕ} {f₀ : PhaseSpace n → ℝ}
    (hf_supp_sub : tsupport f₀ ⊆ Set.pi Set.univ fun _ : Fin n ⊕ Fin n ↦ Ico (-(L₀ : ℝ)) (L₀ : ℝ)) :
    dyadicApproxDist k f₀ =
      fun w ↦ ∑ m ∈ dyadicCubeGrid n k L₀,
        (dyadicCell n k m).indicator (fun _ ↦ f₀ (dyadicVertex k m)) w := by
  ext w
  by_cases hm : dyadicCellIndex k w ∈ dyadicCubeGrid n k L₀
  · rw [dyadicApproxDist_apply, Finset.sum_eq_single (dyadicCellIndex k w)]
    · exact (indicator_of_mem (mem_dyadicCell_iff_eq_dyadicCellIndex.mpr rfl)
        (fun _ ↦ f₀ (dyadicVertex k (dyadicCellIndex k w)))).symm
    · intro b _ hb
      exact indicator_of_notMem
        (fun hwb ↦ hb (mem_dyadicCell_iff_eq_dyadicCellIndex.mp hwb).symm)
        (fun _ ↦ f₀ (dyadicVertex k b))
    · intro hnot; exact False.elim (hnot hm)
  · rw [Finset.sum_eq_zero]
    · have hv_not : dyadicVertex k (dyadicCellIndex k w) ∉ tsupport f₀ := fun hs ↦ by
        have hv_QL := hf_supp_sub hs
        rw [← biUnion_dyadicCubeGrid_eq_pi_Ico n k L₀, mem_iUnion₂] at hv_QL
        obtain ⟨m', hm', hvm'⟩ := hv_QL
        have hv_mem : dyadicVertex k (dyadicCellIndex k w) ∈
            dyadicCell n k (dyadicCellIndex k w) := by
          rw [mem_dyadicCell_iff]
          exact fun _ ↦
            ⟨by simp [dyadicVertex_apply], by simp [dyadicVertex_apply, dyadicStep_pos k]⟩
        have heq := (mem_dyadicCell_iff_eq_dyadicCellIndex.mp hv_mem).symm.trans
          (mem_dyadicCell_iff_eq_dyadicCellIndex.mp hvm')
        exact hm (heq ▸ hm')
      simp [dyadicApproxDist_apply, image_eq_zero_of_notMem_tsupport hv_not]
    · intro b hb
      exact indicator_of_notMem
        (fun hwb ↦ hm (mem_dyadicCell_iff_eq_dyadicCellIndex.mp hwb ▸ hb)) _

lemma integrable_dyadicApproxDist {n k L₀ : ℕ} {f₀ : PhaseSpace n → ℝ}
    (hf_supp_sub : tsupport f₀ ⊆ Set.pi Set.univ fun _ : Fin n ⊕ Fin n ↦ Ico (-(L₀ : ℝ)) (L₀ : ℝ)) :
    Integrable (dyadicApproxDist k f₀) := by
  rw [dyadicApproxDist_eq_finset_sum hf_supp_sub]
  refine Finset.induction_on (dyadicCubeGrid n k L₀) (by simp) fun m s hm_not ih ↦ ?_
  have heq : (fun w ↦ ∑ m' ∈ insert m s,
        (dyadicCell n k m').indicator (fun _ ↦ f₀ (dyadicVertex k m')) w) =
      fun w ↦ (dyadicCell n k m).indicator (fun _ ↦ f₀ (dyadicVertex k m)) w +
        ∑ m' ∈ s, (dyadicCell n k m').indicator (fun _ ↦ f₀ (dyadicVertex k m')) w := by
    ext w; rw [Finset.sum_insert hm_not]
  rw [heq]
  exact ((integrable_indicator_iff (measurableSet_dyadicCell n k m)).mpr
    (integrableOn_const (by rw [volume_dyadicCell]; exact ENNReal.ofReal_ne_top))).add ih

end Papers.arxiv_2503_07965
