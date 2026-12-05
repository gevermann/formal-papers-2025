module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imre Bárány and Jeck Lim, "Balancing games on unbounded sets", arXiv:2512.03273 (2025-12-02),
https://arxiv.org/abs/2512.03273. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_03273.SpecialGameDefs
public import Papers.arxiv_2512_03273.VClosed

/-!
# Pusher's Lower Bounds for the Special Balancing Game (`arXiv:2512.03273`, Section 4.1)

This module formalizes Section 4.1 of Imre Bárány and Jeck Lim, *"Balancing games on unbounded
sets"* (`arXiv:2512.03273`), establishing Pusher's lower bounds on the threshold `M : ℝ` for the
special balancing game `G(specialGameVectors n, coordUpperSet n M)` in all dimensions `n ≥ 2`:

- **Integer lattice reduction (`main.tex:329`)**: `intLattice n` in `Fin n → ℝ`, closure of any
  subset `T' ⊆ intLattice n` (`isClosed_subset_intLattice`), and `V`-closedness preservation under
  intersecting with `intLattice n`.
- **Supporting hyperplane & extreme-point argument (`main.tex:329-351`)**: intersecting any
  `V`-closed set `0 ∈ T ⊆ K_M` with `intLattice n`, using
  `exists_isMaxOn_of_recessionCone_lt_zero` on `φ y = ∑ i, y i`, restricting to the compact convex
  maximizing slice `C' = {y ∈ C | ∑ i, y i = s}` in `[-((n - 1) * ⌊M⌋), ⌊M⌋]^n`, and applying
  `th_vclos_pi` at an extreme point of `C'` to deduce
  `2^(n - 2) - (1 / 2) * choose (n - 1) (n / 2) ≤ ⌊M⌋`.
- **Three-regime lower bounds and Pusher winning strategies (`main.tex:160-170, 326, 347-351`)**:
  `pusher_lower_bound_not_pow2`, `pusher_lower_bound_odd`, `pusher_lower_bound_pow2` (via parity of
  `(1 / 2) * choose n (n / 2)` from `odd_choose_half_div_two_iff`), and
  `pusherWins_specialGame_of_lt` via `pusherWins_iff_not_exists_isVClosed`.

## Main declarations

- `Papers.arxiv_2512_03273.intLattice`, `Papers.arxiv_2512_03273.intLattice_def`,
  `Papers.arxiv_2512_03273.mem_intLattice_iff`,
  `Papers.arxiv_2512_03273.specialGameVectors_subset_intLattice`,
  `Papers.arxiv_2512_03273.isClosed_subset_intLattice`.
- `Papers.arxiv_2512_03273.pusher_floor_bound`.
- `Papers.arxiv_2512_03273.pusher_lower_bound_not_pow2`,
  `Papers.arxiv_2512_03273.pusher_lower_bound_odd`,
  `Papers.arxiv_2512_03273.pusher_lower_bound_pow2`.
- `Papers.arxiv_2512_03273.pusherWins_specialGame_of_lt_odd`,
  `Papers.arxiv_2512_03273.pusherWins_specialGame_of_lt_not_pow2`,
  `Papers.arxiv_2512_03273.pusherWins_specialGame_of_lt_pow2`,
  `Papers.arxiv_2512_03273.pusherWins_specialGame_of_lt`.

## Source correspondence

Formalizes Section 4.1 (`main.tex:324-351`) and the Pusher side of `\label{th:bgame}`
(`main.tex:160-170`) of `main.tex` for arbitrary real `M : ℝ` and
`2 ≤ n`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03273

open Function Set Finset Filter Topology
open scoped Pointwise

/-! ### Integer lattice `ℤ^n` in `Fin n → ℝ` and closedness of subsets -/

section IntegerLattice

/-- The standard integer lattice `ℤ^n` embedded as an additive subgroup of `Fin n → ℝ`. -/
def intLattice (n : ℕ) : AddSubgroup (Fin n → ℝ) where
  carrier := {x : Fin n → ℝ | ∃ z : Fin n → ℤ, ∀ i, x i = (z i : ℝ)}
  zero_mem' := ⟨0, fun _ ↦ by simp⟩
  add_mem' := by
    rintro x y ⟨zx, hx⟩ ⟨zy, hy⟩
    exact ⟨zx + zy, fun i ↦ by simp [hx i, hy i]⟩
  neg_mem' := by
    rintro x ⟨zx, hx⟩
    exact ⟨-zx, fun i ↦ by simp [hx i]⟩

/-- Definitional unfolding of `intLattice`. -/
theorem intLattice_def (n : ℕ) :
    (intLattice n : Set (Fin n → ℝ)) =
      {x : Fin n → ℝ | ∃ z : Fin n → ℤ, ∀ i, x i = (z i : ℝ)} := by
  ext x; rfl

/-- Membership characterization for `intLattice`. -/
@[simp, grind =]
theorem mem_intLattice_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ intLattice n ↔ ∃ z : Fin n → ℤ, ∀ i, x i = (z i : ℝ) := Iff.rfl

/-- Every vector in `specialGameVectors n` lies in `intLattice n`. -/
theorem specialGameVectors_subset_intLattice (n : ℕ) :
    (specialGameVectors n : Set (Fin n → ℝ)) ⊆ (intLattice n : Set (Fin n → ℝ)) := by
  intro v hv
  have hv' := (mem_specialGameVectors_iff.mp (Finset.mem_coe.mp hv)).1
  have hm1 : (-1 : ℝ) ≠ 1 := by norm_num
  refine ⟨fun i ↦ if v i = 1 then 1 else -1, fun i ↦ ?_⟩
  rcases hv' i with hi | hi
  · simp [hi]
  · simp [hi, hm1]

/-- Every subset `T' ⊆ intLattice n` is closed in `Fin n → ℝ` (`main.tex:329`). -/
theorem isClosed_subset_intLattice {n : ℕ} {T' : Set (Fin n → ℝ)}
    (hT' : T' ⊆ (intLattice n : Set (Fin n → ℝ))) : IsClosed T' := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  by_cases hxL : x ∈ intLattice n
  · obtain ⟨zx, hzx⟩ := mem_intLattice_iff.mp hxL
    let U : Set (Fin n → ℝ) := ⋂ i : Fin n, {y : Fin n → ℝ | |y i - x i| < 1 / 2}
    refine ⟨U, ?_, ?_, ?_⟩
    · intro y hyU hyT'
      obtain ⟨zy, hzy⟩ := mem_intLattice_iff.mp (hT' hyT')
      have hy_eq : y = x := by
        ext i
        have hi : |y i - x i| < 1 / 2 := by
          simpa [U] using Set.mem_iInter.mp hyU i
        rw [hzy i, hzx i] at hi ⊢
        have hlt : |(zy i : ℝ) - (zx i : ℝ)| < 1 := by linarith
        have hltZ : |zy i - zx i| < 1 := by exact_mod_cast hlt
        rcases abs_lt.mp hltZ with ⟨h1, h2⟩
        have hz_eq : zy i = zx i := by omega
        rw [hz_eq]
      exact hx (hy_eq ▸ hyT')
    · exact isOpen_iInter_of_finite fun i ↦
        isOpen_lt (continuous_abs.comp ((continuous_apply i).sub continuous_const)) continuous_const
    · simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, sub_self, abs_zero]
      norm_num
  · have hni : ∃ i : Fin n, x i ∉ Set.range ((↑) : ℤ → ℝ) := by
      by_contra hall
      push Not at hall
      choose z hz using hall
      exact hxL ⟨z, fun i ↦ (hz i).symm⟩
    obtain ⟨i, hi⟩ := hni
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp
      Real.isClosed_range_intCast.isOpen_compl (x i) hi
    let U : Set (Fin n → ℝ) := {y : Fin n → ℝ | |y i - x i| < δ}
    refine ⟨U, ?_, ?_, ?_⟩
    · intro y hyU hyT'
      obtain ⟨zy, hzy⟩ := mem_intLattice_iff.mp (hT' hyT')
      have hy_ball : y i ∈ Metric.ball (x i) δ := by
        simpa [U, Metric.mem_ball, Real.dist_eq] using hyU
      exact hball hy_ball ⟨zy i, (hzy i).symm⟩
    · exact isOpen_lt (continuous_abs.comp ((continuous_apply i).sub continuous_const))
        continuous_const
    · simpa [U] using hδ_pos

end IntegerLattice

/-! ### Floor bound and extreme-point argument (`main.tex:328-351`) -/

section PusherStrategyProof

private lemma mem_extremePoints_of_le_max_slice {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (φ : E →ₗ[ℝ] ℝ) {s : ℝ} (hC_le : ∀ y ∈ C, φ y ≤ s) {x : E}
    (hx : x ∈ ({y ∈ C | φ y = s}).extremePoints ℝ) : x ∈ C.extremePoints ℝ := by
  rw [mem_extremePoints_iff_forall_segment] at hx ⊢
  refine ⟨hx.1.1, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | ha_pos
  · exact Or.inr (by simpa [show b = 1 by linarith] using hcomb)
  · rcases hb.eq_or_lt with rfl | hb_pos
    · exact Or.inl (by simpa [show a = 1 by linarith] using hcomb)
    · have hφ : a * φ x₁ + b * φ x₂ = s := by
        have h := congrArg φ hcomb
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
        linarith [hx.1.2]
      have has : a * s + b * s = s := by rw [← add_mul, hab, one_mul]
      exact hx.2 x₁ ⟨hx₁, by nlinarith [hC_le x₁ hx₁, hC_le x₂ hx₂]⟩ x₂
        ⟨hx₂, by nlinarith [hC_le x₁ hx₁, hC_le x₂ hx₂]⟩
        ⟨a, b, ha_pos.le, hb_pos.le, hab, hcomb⟩

private noncomputable def sumCoordsDual (n : ℕ) : StrongDual ℝ (Fin n → ℝ) :=
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ ∑ i : Fin n, y i
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun c y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; rfl }
  ⟨φ, φ.continuous_of_finiteDimensional⟩

private lemma sumCoordsDual_apply {n : ℕ} (y : Fin n → ℝ) :
    sumCoordsDual n y = ∑ i : Fin n, y i := rfl

private lemma sum_le_filter_pos {α : Type*} (V W : Finset α) (hWV : W ⊆ V) (f : α → ℝ) :
    ∑ v ∈ W, f v ≤ ∑ v ∈ V.filter (fun v ↦ 0 < f v), f v := by
  classical
  let Vp := V.filter (fun v ↦ 0 < f v)
  have hsplit : ∑ v ∈ W, f v = (∑ v ∈ W ∩ Vp, f v) + ∑ v ∈ W \ Vp, f v :=
    (Finset.sum_inter_add_sum_sdiff W Vp f).symm
  have hnonpos : ∑ v ∈ W \ Vp, f v ≤ 0 := Finset.sum_nonpos fun v hv ↦ by
    rw [Finset.mem_sdiff] at hv
    by_contra hlt
    push Not at hlt
    exact hv.2 (Finset.mem_filter.mpr ⟨hWV hv.1, hlt⟩)
  have hinter : ∑ v ∈ W ∩ Vp, f v ≤ ∑ v ∈ Vp, f v :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun v hv _ ↦
      (Finset.mem_filter.mp hv).2.le
  linarith

/-- Core Section 4.1 floor bound (`main.tex:329-351`): for `2 ≤ n` and arbitrary `M : ℝ`, if
there exists a `(specialGameVectors n)`-closed set `T` with `0 ∈ T ⊆ coordUpperSet n M`, then
`(2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2 ≤ (⌊M⌋ : ℝ)`. -/
theorem pusher_floor_bound {n : ℕ} (hn : 2 ≤ n) {M : ℝ}
    (hT : ∃ T : Set (Fin n → ℝ), IsVClosed (specialGameVectors n : Set (Fin n → ℝ)) T ∧
      (0 : Fin n → ℝ) ∈ T ∧ T ⊆ coordUpperSet n M) :
    (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2 ≤ (⌊M⌋ : ℝ) := by
  classical
  obtain ⟨T, hTv, h0T, hTM⟩ := hT
  let M₀ : ℝ := (⌊M⌋ : ℝ)
  let T' : Set (Fin n → ℝ) := T ∩ (intLattice n : Set (Fin n → ℝ))
  have hT'v : IsVClosed (specialGameVectors n : Set (Fin n → ℝ)) T' :=
    hTv.inter_addSubgroup (specialGameVectors_subset_intLattice n)
  have hT'c : IsClosed T' := isClosed_subset_intLattice Set.inter_subset_right
  have h0T' : (0 : Fin n → ℝ) ∈ T' := ⟨h0T, (intLattice n).zero_mem⟩
  have hT'M₀ : T' ⊆ coordUpperSet n M₀ := by
    intro y ⟨hyT, hyL⟩
    rw [mem_coordUpperSet_iff]
    intro i
    obtain ⟨z, hz⟩ := mem_intLattice_iff.mp hyL
    have hyM : (z i : ℝ) ≤ M := hz i ▸ mem_coordUpperSet_iff.mp (hTM hyT) i
    have hz_le : z i ≤ ⌊M⌋ := Int.le_floor.mpr hyM
    have hcast : (z i : ℝ) ≤ M₀ := Int.cast_le.mpr hz_le
    rwa [hz i]
  have hM₀_nn : 0 ≤ M₀ := by simpa using mem_coordUpperSet_iff.mp (hT'M₀ h0T') ⟨0, by omega⟩
  let C : Set (Fin n → ℝ) := _root_.closure (convexHull ℝ T')
  have hC_conv : Convex ℝ C := (convex_convexHull ℝ T').closure
  have h0C : (0 : Fin n → ℝ) ∈ C := subset_closure (subset_convexHull ℝ T' h0T')
  have hCM₀ : C ⊆ coordUpperSet n M₀ :=
    closure_minimal (convexHull_min hT'M₀ (convex_coordUpperSet n M₀))
      (isClosed_coordUpperSet n M₀)
  have hrec_lt : ∀ r ∈ Set.recessionCone ℝ C, r ≠ 0 → sumCoordsDual n r < 0 := by
    intro r hr hr0
    have hr_nonpos : ∀ i : Fin n, r i ≤ 0 := by
      intro i
      by_contra hpos
      push Not at hpos
      let t : ℝ := (M₀ + 1) / r i
      have ht_nn : 0 ≤ t := div_nonneg (by linarith) hpos.le
      have htr : t • r ∈ C := by
        simpa using Set.mem_recessionCone.mp hr 0 h0C t ht_nn
      have htri : t * r i ≤ M₀ := by simpa using mem_coordUpperSet_iff.mp (hCM₀ htr) i
      have hmul : t * r i = M₀ + 1 := div_mul_cancel₀ _ hpos.ne'
      linarith
    have hex_neg : ∃ j : Fin n, r j < 0 := by
      by_contra hall
      push Not at hall
      exact hr0 (funext fun j ↦ le_antisymm (hr_nonpos j) (hall j))
    obtain ⟨j, hj⟩ := hex_neg
    have hsplit : r j + ∑ i ∈ Finset.univ.erase j, r i = sumCoordsDual n r := by
      rw [sumCoordsDual_apply]
      exact Finset.add_sum_erase Finset.univ r (Finset.mem_univ j)
    have hrest : ∑ i ∈ Finset.univ.erase j, r i ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ hr_nonpos i
    linarith
  obtain ⟨p₀, hp₀C, hp₀_max⟩ := exists_isMaxOn_of_recessionCone_lt_zero hC_conv isClosed_closure
    h0C (sumCoordsDual n) hrec_lt
  let s : ℝ := sumCoordsDual n p₀
  have hs_nn : 0 ≤ s := by
    simpa [s, sumCoordsDual_apply] using hp₀_max 0 h0C
  let C' : Set (Fin n → ℝ) := {y ∈ C | sumCoordsDual n y = s}
  have hC'_ne : C'.Nonempty := ⟨p₀, hp₀C, rfl⟩
  have hC'_cl : IsClosed C' :=
    isClosed_closure.inter (isClosed_eq (sumCoordsDual n).continuous continuous_const)
  have hC'_conv : Convex ℝ C' :=
    hC_conv.inter ((convex_singleton s).linear_preimage (sumCoordsDual n).toLinearMap)
  have hC'_box : ∀ y ∈ C', ∀ i : Fin n,
      y i ∈ Set.Icc (-((n - 1 : ℕ) : ℝ) * M₀) M₀ := by
    intro y ⟨hyC, hys⟩ i
    refine ⟨?_, mem_coordUpperSet_iff.mp (hCM₀ hyC) i⟩
    have hsplit : y i + ∑ j ∈ Finset.univ.erase i, y j = s := by
      simpa [sumCoordsDual_apply] using
        (Finset.add_sum_erase Finset.univ y (Finset.mem_univ i)).trans hys
    have hrest : ∑ j ∈ Finset.univ.erase i, y j ≤ ((n - 1 : ℕ) : ℝ) * M₀ := by
      calc ∑ j ∈ Finset.univ.erase i, y j
          ≤ ∑ _ ∈ Finset.univ.erase i, M₀ :=
            Finset.sum_le_sum fun j _ ↦ mem_coordUpperSet_iff.mp (hCM₀ hyC) j
        _ = ((n - 1 : ℕ) : ℝ) * M₀ := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
              nsmul_eq_mul]
    linarith
  have hC'_bdd : Bornology.IsBounded C' := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)]
    refine ⟨((n - 1 : ℕ) : ℝ) * M₀, fun y hy ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    obtain ⟨hlo, hhi⟩ := hC'_box y hy i
    have hM₀_le : M₀ ≤ ((n - 1 : ℕ) : ℝ) * M₀ := by
      have hn1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
      nlinarith
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, hhi.trans hM₀_le⟩
  have hC'_noline : ∀ x v : Fin n → ℝ, v ≠ 0 → ¬ ∀ t : ℝ, x + t • v ∈ C' := by
    intro x v hv0 hline
    obtain ⟨B, hB⟩ := Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ) |>.mp hC'_bdd
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let t : ℝ := (‖x‖ + max B 0 + 1) / ‖v‖
    have hmem : ‖x + t • v‖ ≤ B := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hB (hline t)
    have hnorm : ‖t • v‖ = ‖x‖ + max B 0 + 1 := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by positivity) hv_pos.le)]
      exact div_mul_cancel₀ _ hv_pos.ne'
    have htri : ‖t • v‖ ≤ ‖x + t • v‖ + ‖x‖ := by
      calc ‖t • v‖ = ‖(x + t • v) - x‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖x + t • v‖ + ‖x‖ := norm_sub_le _ _
    linarith [le_max_left B 0]
  obtain ⟨x, hxC'⟩ := (nonempty_extremePoints_iff_no_line hC'_ne hC'_cl hC'_conv).mpr hC'_noline
  have hxC : x ∈ C.extremePoints ℝ :=
    mem_extremePoints_of_le_max_slice (sumCoordsDual n).toLinearMap hp₀_max hxC'
  obtain ⟨t, hxt, hsubC⟩ := th_vclos_pi (isNonParallel_specialGameVectors hn) hT'c hT'v hxC
  have hsubM₀ : t +ᵥ Convex.subsetSums (specialGameVectors n) id ⊆ coordUpperSet n M₀ :=
    hsubC.trans hCM₀
  have ht0 : t ⟨0, by omega⟩ ≤ M₀ - (2 : ℝ) ^ (n - 1) := by
    have hsum_mem : (∑ v ∈ specialGameVectors n, v) ∈ Convex.subsetSums (specialGameVectors n) id :=
      Convex.mem_subsetSums_iff.mpr ⟨specialGameVectors n, Finset.Subset.rfl, rfl⟩
    have hle := mem_coordUpperSet_iff.mp (hsubM₀ ⟨_, hsum_mem, rfl⟩) ⟨0, by omega⟩
    simp only [vadd_eq_add, Pi.add_apply] at hle
    rw [sum_specialGameVectors_zero (by omega)] at hle
    linarith
  have hti : ∀ i : Fin n, i ≠ ⟨0, by omega⟩ → t i ≤ M₀ - (2 : ℝ) ^ (n - 2) := by
    intro i hi
    let W := (specialGameVectors n).filter (fun v ↦ v i = 1)
    have hW_mem : (∑ v ∈ W, v) ∈ Convex.subsetSums (specialGameVectors n) id :=
      Convex.mem_subsetSums_iff.mpr ⟨W, Finset.filter_subset _ _, rfl⟩
    have hle := mem_coordUpperSet_iff.mp (hsubM₀ ⟨_, hW_mem, rfl⟩) i
    simp only [vadd_eq_add, Pi.add_apply] at hle
    have hW_coord : (∑ v ∈ W, v) i = (2 : ℝ) ^ (n - 2) := by
      rw [Finset.sum_apply, Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2,
        Finset.sum_const, card_specialGameVectors_filter_coord_eq_one hn hi, nsmul_eq_mul, mul_one]
      push_cast; rfl
    rw [hW_coord] at hle
    linarith
  have hsum_t : ∑ i : Fin n, t i ≤
      (M₀ - (2 : ℝ) ^ (n - 1)) + ((n - 1 : ℕ) : ℝ) * (M₀ - (2 : ℝ) ^ (n - 2)) := by
    rw [← Finset.add_sum_erase Finset.univ t (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
    have hrest : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), t i ≤
        ((n - 1 : ℕ) : ℝ) * (M₀ - (2 : ℝ) ^ (n - 2)) := by
      calc ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), t i
          ≤ ∑ _ ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), (M₀ - (2 : ℝ) ^ (n - 2)) :=
            Finset.sum_le_sum fun i hi ↦ hti i (Finset.mem_erase.mp hi).1
        _ = ((n - 1 : ℕ) : ℝ) * (M₀ - (2 : ℝ) ^ (n - 2)) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
              nsmul_eq_mul]
    linarith
  obtain ⟨u, hu, htu⟩ := Set.mem_vadd_set.mp hxt
  obtain ⟨W, hWV, rfl⟩ := Convex.mem_subsetSums_iff.mp hu
  have hx_eq : x = t + ∑ v ∈ W, id v := by simpa [vadd_eq_add] using htu.symm
  have hsum_u : ∑ i : Fin n, (∑ v ∈ W, id v) i ≤
      ∑ v ∈ (specialGameVectors n).filter (fun v ↦ 0 < ∑ k, v k), (∑ k, v k) := by
    simp_rw [id_eq, Finset.sum_apply]
    rw [Finset.sum_comm]
    exact sum_le_filter_pos (specialGameVectors n) W hWV (fun v ↦ ∑ k, v k)
  have hsum_x : 0 ≤ ∑ i : Fin n, t i + ∑ i : Fin n, (∑ v ∈ W, id v) i := by
    have hxs : ∑ i : Fin n, x i = s := hxC'.1.2
    rw [hx_eq] at hxs
    simp only [Pi.add_apply, Finset.sum_add_distrib] at hxs
    linarith
  have hr := two_mul_sum_pos_specialGameVectors (by omega : 1 ≤ n)
  have hpow : (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) := by
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have : 1 ≤ n := by omega
    rw [Nat.cast_sub this, Nat.cast_one]
  rw [hn1] at hsum_t
  have hcomb : 0 ≤ (n : ℝ) * (2 * M₀ - 2 * (2 : ℝ) ^ (n - 2) +
      (Nat.choose (n - 1) (n / 2) : ℝ)) := by
    nlinarith [hsum_x, hsum_t, hsum_u, hr, hpow]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hdiv : 0 ≤ 2 * M₀ - 2 * (2 : ℝ) ^ (n - 2) + (Nat.choose (n - 1) (n / 2) : ℝ) :=
    nonneg_of_mul_nonneg_right hcomb hn_pos
  linarith

end PusherStrategyProof

/-! ### Lower bounds and Pusher winning strategies (`main.tex:160-170, 326, 347-351`) -/

section LowerBounds

/-- Generic Section 4.1 lower bound (`main.tex:347-349`): if there exists a
`(specialGameVectors n)`-closed set `T` with `0 ∈ T ⊆ coordUpperSet n M` (`2 ≤ n`), then
`(2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2 ≤ M`. -/
theorem pusher_lower_bound_not_pow2 {n : ℕ} (hn : 2 ≤ n) {M : ℝ}
    (hT : ∃ T : Set (Fin n → ℝ), IsVClosed (specialGameVectors n : Set (Fin n → ℝ)) T ∧
      (0 : Fin n → ℝ) ∈ T ∧ T ⊆ coordUpperSet n M) :
    (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2 ≤ M :=
  (pusher_floor_bound hn hT).trans (Int.floor_le M)

/-- Odd-dimension lower bound (`main.tex:163-164, 348`): for odd `n ≥ 2` (equivalently `n ≥ 3`),
if there exists a `(specialGameVectors n)`-closed set `T` with `0 ∈ T ⊆ coordUpperSet n M`, then
`(2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / 2 ≤ M`. -/
theorem pusher_lower_bound_odd {n : ℕ} (hodd : Odd n) (hn : 2 ≤ n) {M : ℝ}
    (hT : ∃ T : Set (Fin n → ℝ), IsVClosed (specialGameVectors n : Set (Fin n → ℝ)) T ∧
      (0 : Fin n → ℝ) ∈ T ∧ T ⊆ coordUpperSet n M) :
    (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / 2 ≤ M := by
  have hdiv : n / 2 = (n - 1) / 2 := by
    obtain ⟨m, rfl⟩ := hodd
    omega
  rw [← hdiv]
  exact pusher_lower_bound_not_pow2 hn hT

/-- Power-of-two lower bound (`main.tex:167-168, 351`): for `n = 2 ^ k` with `2 ≤ n` (i.e.
`k ≥ 1`), if there exists a `(specialGameVectors n)`-closed set `T` with
`0 ∈ T ⊆ coordUpperSet n M`, then
`(2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2 + 1 / 2 ≤ M`. -/
theorem pusher_lower_bound_pow2 {n : ℕ} (hn : 2 ≤ n) (hpow : ∃ k : ℕ, n = 2 ^ k) {M : ℝ}
    (hT : ∃ T : Set (Fin n → ℝ), IsVClosed (specialGameVectors n : Set (Fin n → ℝ)) T ∧
      (0 : Fin n → ℝ) ∈ T ∧ T ⊆ coordUpperSet n M) :
    (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2 + 1 / 2 ≤ M := by
  have hfl := pusher_floor_bound hn hT
  have heven : Even n := by
    obtain ⟨k, rfl⟩ := hpow
    rcases k with _ | k
    · exfalso; omega
    · rw [pow_succ']; exact even_two_mul _
  have hmul : 2 * Nat.choose (n - 1) (n / 2) = Nat.choose n (n / 2) :=
    two_mul_choose_pred_half heven hn
  have hodd_ch : Odd (Nat.choose (n - 1) (n / 2)) := by
    have h := (odd_choose_half_div_two_iff heven (by omega)).mpr hpow
    rwa [← hmul, Nat.mul_div_cancel_left _ (by decide)] at h
  obtain ⟨m, hm⟩ := hodd_ch
  have hcast : (Nat.choose (n - 1) (n / 2) : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
  rw [hcast] at hfl ⊢
  let K : ℤ := (2 : ℤ) ^ (n - 2) - (m : ℤ)
  have hK_lt : (K : ℝ) < (⌊M⌋ : ℝ) + 1 := by
    have hKr : (K : ℝ) = (2 : ℝ) ^ (n - 2) - (m : ℝ) := by push_cast [K]; rfl
    linarith
  have hK_le : K ≤ ⌊M⌋ := Int.lt_add_one_iff.mp (by exact_mod_cast hK_lt)
  have hKr_le : (K : ℝ) ≤ (⌊M⌋ : ℝ) := by exact_mod_cast hK_le
  have hM : (K : ℝ) ≤ M := hKr_le.trans (Int.floor_le M)
  have hKr : (K : ℝ) = (2 : ℝ) ^ (n - 2) - (m : ℝ) := by push_cast [K]; rfl
  linarith

/-- Pusher winning strategy in `G(specialGameVectors n, coordUpperSet n M)` for odd `n ≥ 2`
when `M < 2^(n - 2) - (1 / 2) * choose (n - 1) ((n - 1) / 2)` (`main.tex:163-164`). -/
theorem pusherWins_specialGame_of_lt_odd {n : ℕ} (hodd : Odd n) (hn : 2 ≤ n) {M : ℝ}
    (hM : M < (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / 2) :
    ∃ P : PusherStrategy (specialGameVectors n : Set (Fin n → ℝ)),
      PusherWins (specialGameVectors n : Set (Fin n → ℝ)) (coordUpperSet n M) P :=
  (pusherWins_iff_not_exists_isVClosed _ _).mpr fun hT ↦
    not_lt_of_ge (pusher_lower_bound_odd hodd hn hT) hM

/-- Pusher winning strategy in `G(specialGameVectors n, coordUpperSet n M)` when
`M < 2^(n - 2) - (1 / 2) * choose (n - 1) (n / 2)` (`main.tex:165-166`). -/
theorem pusherWins_specialGame_of_lt_not_pow2 {n : ℕ} (hn : 2 ≤ n) {M : ℝ}
    (hM : M < (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2) :
    ∃ P : PusherStrategy (specialGameVectors n : Set (Fin n → ℝ)),
      PusherWins (specialGameVectors n : Set (Fin n → ℝ)) (coordUpperSet n M) P :=
  (pusherWins_iff_not_exists_isVClosed _ _).mpr fun hT ↦
    not_lt_of_ge (pusher_lower_bound_not_pow2 hn hT) hM

/-- Pusher winning strategy in `G(specialGameVectors n, coordUpperSet n M)` when `n = 2 ^ k`
(`2 ≤ n`) and `M < 2^(n - 2) - (1 / 2) * choose (n - 1) (n / 2) + 1 / 2` (`main.tex:167-168`). -/
theorem pusherWins_specialGame_of_lt_pow2 {n : ℕ} (hn : 2 ≤ n) (hpow : ∃ k : ℕ, n = 2 ^ k)
    {M : ℝ} (hM : M < (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2 + 1 / 2) :
    ∃ P : PusherStrategy (specialGameVectors n : Set (Fin n → ℝ)),
      PusherWins (specialGameVectors n : Set (Fin n → ℝ)) (coordUpperSet n M) P :=
  (pusherWins_iff_not_exists_isVClosed _ _).mpr fun hT ↦
    not_lt_of_ge (pusher_lower_bound_pow2 hn hpow hT) hM

/-- Combined Section 4.1 Pusher winning-strategy theorem (`main.tex:160-169, 326`): for every
`n ≥ 2` and `M : ℝ` below the respective critical value in Theorem `th:bgame` (odd `n`, even
non-power-of-two `n`, and power-of-two `n`), Pusher has a winning strategy in
`G(specialGameVectors n, coordUpperSet n M)`. -/
theorem pusherWins_specialGame_of_lt {n : ℕ} (hn : 2 ≤ n) {M : ℝ} :
    (Odd n → M < (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / 2 →
      ∃ P : PusherStrategy (specialGameVectors n : Set (Fin n → ℝ)),
        PusherWins (specialGameVectors n : Set (Fin n → ℝ)) (coordUpperSet n M) P) ∧
    (Even n → ¬ (∃ k : ℕ, n = 2 ^ k) →
      M < (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2 →
      ∃ P : PusherStrategy (specialGameVectors n : Set (Fin n → ℝ)),
        PusherWins (specialGameVectors n : Set (Fin n → ℝ)) (coordUpperSet n M) P) ∧
    ((∃ k : ℕ, n = 2 ^ k) →
      M < (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2 + 1 / 2 →
      ∃ P : PusherStrategy (specialGameVectors n : Set (Fin n → ℝ)),
        PusherWins (specialGameVectors n : Set (Fin n → ℝ)) (coordUpperSet n M) P) :=
  ⟨fun hodd hM ↦ pusherWins_specialGame_of_lt_odd hodd hn hM,
   fun _ _ hM ↦ pusherWins_specialGame_of_lt_not_pow2 hn hM,
   fun hpow hM ↦ pusherWins_specialGame_of_lt_pow2 hn hpow hM⟩

end LowerBounds

end Papers.arxiv_2512_03273
