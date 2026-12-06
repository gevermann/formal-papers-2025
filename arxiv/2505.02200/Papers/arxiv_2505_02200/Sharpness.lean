module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, "Automatic boundedness of
   some operators between ordered and topological vector spaces", arXiv:2505.02200v2,
   https://arxiv.org/abs/2505.02200. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.AutomaticContinuity
public import Papers.arxiv_2505_02200.AutomaticBoundedness

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Sharpness Examples for Automatic Boundedness in Ordered Banach Spaces

Formalization of the three sharpness remarks following Theorem 2.5 in Emelyanov
(`arXiv:2505.02200v2`, Section 2, lines 264–267):

1. **Norm completeness is essential**: on the incomplete normed Riesz space `c_{00} = WithLp ⊤
   (ℕ →₀ ℝ)` with the supremum norm (whose positive cone is closed and generating), the operator
   `T x = (∑ k, x_k) • e_0` is order-to-norm bounded (`IsOrderToTopBounded T`), yet unbounded.
2. **The generating-cone condition is essential**: on the Banach space `ℓ² = lp (fun _ : ℕ ↦ ℝ) 2`
   equipped with the closed trivial cone `{0}`, every linear operator is order-to-norm bounded, yet
   there exists an unbounded linear operator.
3. **Closedness of the positive cone is essential**: on the Banach space `ℓ²` ordered by the
   non-closed generating cone `{0} ∪ {x | 0 < φ x}` induced by an unbounded linear functional `φ`,
   the rank-one operator `T = φ.smulRight e_0` is order-to-norm bounded, yet unbounded.

## Main declarations

- `exists_isOrderToTopBounded_not_normBounded_c00`
- `exists_isOrderToTopBounded_not_normBounded_trivial_cone`
- `exists_isOrderToTopBounded_not_normBounded_nonclosed_cone`

## Source correspondence

- Sharpness remarks after Theorem 2.5 (`autho-cont-in-OBS-arXiv-11-03-2026.tex`, lines 264–267).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_02200

open Bornology Filter Metric Set Topology

section SharpnessTheorem1

open scoped Finsupp

/-- Sharpness of norm completeness: on `c_{00} = WithLp ⊤ (ℕ →₀ ℝ)` with the supremum norm (which
is incomplete and has a closed generating positive cone), the linear operator
`T x = (∑ k, x k) • e_0` is order-to-norm bounded (`IsOrderToTopBounded`), yet not norm-bounded.
-/
theorem exists_isOrderToTopBounded_not_normBounded_c00 :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : PartialOrder X) (_ : IsOrderedAddMonoid X) (_ : PosSMulMono ℝ X)
      (T : X →ₗ[ℝ] X),
      ¬ CompleteSpace X ∧ IsClosed {x : X | 0 ≤ x} ∧ IsGeneratingCone X ∧
        IsOrderToTopBounded T ∧ ¬ (∃ C : ℝ, ∀ x : X, ‖T x‖ ≤ C * ‖x‖) := by
  let X := WithLp ⊤ (ℕ →₀ ℝ)
  let instPO : PartialOrder X :=
    PartialOrder.lift (WithLp.ofLp (p := ⊤)) (WithLp.ofLp_injective ⊤)
  let instOAM : IsOrderedAddMonoid X :=
    { add_le_add_left := fun a b hab c ↦ by
        change a.ofLp ≤ b.ofLp at hab
        change (a + c).ofLp ≤ (b + c).ofLp
        rw [WithLp.ofLp_add, WithLp.ofLp_add]
        exact add_le_add_left hab c.ofLp }
  let instPSM : PosSMulMono ℝ X :=
    { smul_le_smul_of_nonneg_left := fun r hr a b hab ↦ by
        change a.ofLp ≤ b.ofLp at hab
        change (r • a).ofLp ≤ (r • b).ofLp
        rw [WithLp.ofLp_smul, WithLp.ofLp_smul]
        exact smul_le_smul_of_nonneg_left hab hr }
  let sumAll : X →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x.ofLp.sum fun _ r ↦ r
      map_add' := fun x y ↦ by
        change (x.ofLp + y.ofLp).sum _ = _
        exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        change (c • x.ofLp).sum _ = c * _
        rw [Finsupp.sum_smul_index (fun _ ↦ rfl), Finsupp.mul_sum] }
  let e0 : X := WithLp.toLp ⊤ (Finsupp.single 0 (1 : ℝ))
  let T : X →ₗ[ℝ] X := sumAll.smulRight e0
  have he0_norm : ‖e0‖ = 1 :=
    (Finsupp.norm_withLp_top_single 0 (1 : ℝ)).trans norm_one
  refine ⟨X, inferInstance, inferInstance, instPO, instOAM, instPSM, T,
    Finsupp.not_completeSpace_withLp_top_nat, ?_, ?_, ?_, ?_⟩
  · have heq : {x : X | 0 ≤ x} = ⋂ i : ℕ, {x : X | 0 ≤ x.ofLp i} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      change (0 : X).ofLp ≤ x.ofLp ↔ _
      rw [WithLp.ofLp_zero, Finsupp.le_def]
      rfl
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_le continuous_const ?_
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    refine Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {y} hy ↦ ?_⟩
    rw [Real.dist_eq]
    have hle : |y.ofLp i - x.ofLp i| ≤ ‖y - x‖ := by
      have hi : |y.ofLp i - x.ofLp i| = (‖(y - x).ofLp i‖₊ : ℝ) := by
        rw [WithLp.ofLp_sub, Finsupp.coe_sub, Pi.sub_apply]
        simp [Real.norm_eq_abs]
      rw [hi, Finsupp.norm_withLp_top_eq_sup]
      by_cases hmem : i ∈ (y - x).ofLp.support
      · exact_mod_cast Finset.le_sup (f := fun k ↦ ‖(y - x).ofLp k‖₊) hmem
      · have h0 : (y - x).ofLp i = 0 := Finsupp.notMem_support_iff.mp hmem
        simp [h0]
    exact hle.trans_lt (dist_eq_norm y x ▸ hy)
  · intro x
    refine ⟨WithLp.toLp ⊤ x.ofLp⁺, WithLp.toLp ⊤ x.ofLp⁻, ?_, ?_, ?_⟩
    · change (0 : ℕ →₀ ℝ) ≤ x.ofLp⁺; exact posPart_nonneg _
    · change (0 : ℕ →₀ ℝ) ≤ x.ofLp⁻; exact negPart_nonneg _
    · apply WithLp.ofLp_injective ⊤
      rw [WithLp.ofLp_sub, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
      exact (posPart_sub_negPart x.ofLp).symm
  · refine isOrderToTopBounded_iff.mpr fun a b _ ↦ ?_
    refine (NormedSpace.isVonNBounded_iff' ℝ).mpr ⟨max |sumAll a| |sumAll b|, ?_⟩
    rintro _ ⟨y, ⟨hay, hyb⟩, rfl⟩
    have hay_le : ∀ k : ℕ, a.ofLp k ≤ y.ofLp k := hay
    have hyb_le : ∀ k : ℕ, y.ofLp k ≤ b.ofLp k := hyb
    let S : Finset ℕ := a.ofLp.support ∪ b.ofLp.support
    have hy_supp : y.ofLp.support ⊆ S := fun k hk ↦ by
      by_contra hkS
      have ha0 : a.ofLp k = 0 :=
        Finsupp.notMem_support_iff.mp fun h ↦ hkS (Finset.mem_union_left _ h)
      have hb0 : b.ofLp k = 0 :=
        Finsupp.notMem_support_iff.mp fun h ↦ hkS (Finset.mem_union_right _ h)
      have hy0 : y.ofLp k = 0 :=
        le_antisymm ((hyb_le k).trans_eq hb0) (ha0.symm.trans_le (hay_le k))
      exact Finsupp.mem_support_iff.mp hk hy0
    have h1 : sumAll a ≤ sumAll y := by
      change a.ofLp.sum (fun _ r ↦ r) ≤ y.ofLp.sum (fun _ r ↦ r)
      rw [Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (fun _ _ ↦ rfl),
        Finsupp.sum_of_support_subset _ hy_supp _ (fun _ _ ↦ rfl)]
      exact Finset.sum_le_sum fun k _ ↦ hay_le k
    have h2 : sumAll y ≤ sumAll b := by
      change y.ofLp.sum (fun _ r ↦ r) ≤ b.ofLp.sum (fun _ r ↦ r)
      rw [Finsupp.sum_of_support_subset _ hy_supp _ (fun _ _ ↦ rfl),
        Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (fun _ _ ↦ rfl)]
      exact Finset.sum_le_sum fun k _ ↦ hyb_le k
    have habs : |sumAll y| ≤ max |sumAll a| |sumAll b| := by
      rw [abs_le]
      exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le (sumAll a)).trans h1),
        h2.trans ((le_abs_self (sumAll b)).trans (le_max_right _ _))⟩
    dsimp only [T]
    rw [LinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs, he0_norm, mul_one]
    exact habs
  · rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max C 0)
    let sn : X := ∑ k ∈ Finset.range (n + 1), WithLp.toLp ⊤ (Finsupp.single k (1 : ℝ))
    have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → ℕ →₀ ℝ) (j : ℕ),
        (∑ k ∈ s, f k) j = ∑ k ∈ s, f k j := fun s f j ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Finsupp.coe_add, Pi.add_apply, ih, Finset.sum_insert has]
    have hsn_coord : ∀ j : ℕ, sn.ofLp j = if j < n + 1 then 1 else 0 := fun j ↦ by
      dsimp only [sn]
      rw [WithLp.ofLp_sum, hsum_apply]
      simp only [Finsupp.single_apply]
      by_cases hj : j < n + 1
      · simp only [hj, ↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro hmem; exact absurd (Finset.mem_range.mpr hj) hmem
      · simp only [hj, ↓reduceIte]
        exact Finset.sum_eq_zero fun k hk ↦ by
          have hklt : k < n + 1 := Finset.mem_range.mp hk
          have hkj : k ≠ j := fun h ↦ hj (h ▸ hklt)
          simp [hkj]
    have hsn_norm : ‖sn‖ ≤ 1 := by
      rw [Finsupp.norm_withLp_top_eq_sup]
      norm_cast
      refine Finset.sup_le fun j _ ↦ ?_
      rw [hsn_coord j]
      split_ifs <;> simp
    have hsum_sn : sumAll sn = (n : ℝ) + 1 := by
      dsimp only [sn]
      rw [map_sum]
      have hsingle : ∀ k : ℕ, sumAll (WithLp.toLp ⊤ (Finsupp.single k (1 : ℝ))) = 1 := fun k ↦ by
        dsimp only [sumAll, LinearMap.coe_mk, AddHom.coe_mk]
        simp
      simp [hsingle]
    have hTsn_norm : ‖T sn‖ = (n : ℝ) + 1 := by
      dsimp only [T]
      rw [LinearMap.smulRight_apply, hsum_sn, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), he0_norm, mul_one]
    have hle := hC sn
    rw [hTsn_norm] at hle
    have hCmax : C * ‖sn‖ ≤ max C 0 * 1 := by
      calc C * ‖sn‖ ≤ max C 0 * ‖sn‖ :=
            mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg sn)
        _ ≤ max C 0 * 1 := mul_le_mul_of_nonneg_left hsn_norm (le_max_right C 0)
    linarith

private lemma exists_lp2_unbounded_functional :
    ∃ (v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2) (φ : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] ℝ),
      (∀ k : ℕ, ‖v k‖ = 1) ∧ ∀ k : ℕ, φ (v k) = k := by
  classical
  let X := lp (fun _ : ℕ ↦ ℝ) 2
  let v : ℕ → X := fun k ↦ lp.single 2 k (1 : ℝ)
  have hv_inj : Function.Injective v := fun m n hmn ↦ by
    have h1 : (v m) m = (v n) m := congr_arg (fun z : X ↦ z m) hmn
    by_cases h : m = n
    · exact h
    · simp [v, lp.single_apply, Ne.symm h] at h1
  have hv_linind : LinearIndepOn ℝ id (Set.range v) := by
    rw [linearIndepOn_iff]
    intro l hl hsum
    have hfin_eval : ∀ (k : ℕ) (s : Finset X) (g : X → X),
        (∑ q ∈ s, g q) k = ∑ q ∈ s, (g q) k := fun k s g ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.sum_insert has, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert has]
    refine Finsupp.ext fun p ↦ ?_
    by_cases hp : p ∈ l.support
    · obtain ⟨k, rfl⟩ := (Finsupp.mem_supported ℝ l).mp hl hp
      have h0 : (Finsupp.linearCombination ℝ id l) k = 0 := by
        rw [hsum]; rfl
      rw [Finsupp.linearCombination_apply, Finsupp.sum, hfin_eval k] at h0
      have hsum_k : (∑ q ∈ l.support, (l q • q) k) = l (v k) := by
        rw [Finset.sum_eq_single (v k)]
        · dsimp only [v]
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply,
            Pi.single_eq_same, mul_one]
        · intro q hq hne
          obtain ⟨m, rfl⟩ := (Finsupp.mem_supported ℝ l).mp hl hq
          have hmk : m ≠ k := fun h ↦ hne (congrArg v h)
          dsimp only [v]
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply,
            Pi.single_eq_of_ne hmk.symm, mul_zero]
        · exact fun hnot ↦ absurd hp hnot
      rw [Finsupp.zero_apply]
      exact hsum_k.symm.trans (by simpa only [id_eq] using h0)
    · exact Finsupp.notMem_support_iff.mp hp
  let b := Module.Basis.extend hv_linind
  let φ : X →ₗ[ℝ] ℝ := b.constr ℝ fun i ↦
    if h : ∃ k : ℕ, (i : X) = v k then ((Classical.choose h : ℕ) : ℝ) else 0
  have hv_norm : ∀ k : ℕ, ‖v k‖ = 1 := fun k ↦ by
    simp [v, lp.norm_single (by positivity : (0 : ENNReal) < 2)]
  have hφ_vk : ∀ k : ℕ, φ (v k) = k := fun k ↦ by
    have hmem : v k ∈ Set.range v := ⟨k, rfl⟩
    let idx : hv_linind.extend (Set.subset_univ _) := ⟨v k, hv_linind.subset_extend _ hmem⟩
    have hb_eq : b idx = v k := Module.Basis.extend_apply_self hv_linind idx
    have hcalc : φ (b idx) =
        if h : ∃ m : ℕ, (idx : X) = v m then ((Classical.choose h : ℕ) : ℝ) else 0 :=
      Module.Basis.constr_basis b ℝ _ idx
    rw [hb_eq] at hcalc
    rw [hcalc]
    have hex : ∃ m : ℕ, (idx : X) = v m := ⟨k, rfl⟩
    rw [dite_eq_left hex]
    exact congr_arg Nat.cast (hv_inj (Classical.choose_spec hex)).symm
  exact ⟨v, φ, hv_norm, hφ_vk⟩

/-- Sharpness of the generating-cone hypothesis: on the Banach space `lp (fun _ : ℕ ↦ ℝ) 2`
equipped with the trivial cone `{0}` (`x ≤ y ↔ x = y`, which is closed), every linear operator is
order-to-norm bounded (`IsOrderToTopBounded`), yet there exists an unbounded linear operator. -/
theorem exists_isOrderToTopBounded_not_normBounded_trivial_cone :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : PartialOrder X) (_ : IsOrderedAddMonoid X) (_ : PosSMulMono ℝ X)
      (T : X →ₗ[ℝ] X),
      IsClosed {x : X | 0 ≤ x} ∧ ¬ IsGeneratingCone X ∧
        IsOrderToTopBounded T ∧ ¬ (∃ C : ℝ, ∀ x : X, ‖T x‖ ≤ C * ‖x‖) := by
  let X := lp (fun _ : ℕ ↦ ℝ) 2
  let instPO : PartialOrder X :=
    { le := fun x y ↦ x = y
      le_refl := fun _ ↦ rfl
      le_trans := fun _ _ _ h1 h2 ↦ h1.trans h2
      le_antisymm := fun _ _ h1 _ ↦ h1 }
  let instOAM : IsOrderedAddMonoid X :=
    { add_le_add_left := fun _ _ hab c ↦ congr_arg (· + c) hab }
  let instPSM : PosSMulMono ℝ X :=
    { smul_le_smul_of_nonneg_left := fun r _ _ _ hab ↦ congr_arg (r • ·) hab }
  obtain ⟨v, φ, hv_norm, hφ_vk⟩ := exists_lp2_unbounded_functional
  let T : X →ₗ[ℝ] X := φ.smulRight (v 0)
  refine ⟨X, inferInstance, inferInstance, inferInstance, instPO, instOAM, instPSM, T,
    ?_, ?_, ?_, ?_⟩
  · have heq : {x : X | 0 ≤ x} = {(0 : X)} := by
      ext x
      exact eq_comm
    rw [heq]
    exact isClosed_singleton
  · intro hgen
    obtain ⟨y, z, hy0, hz0, hdiff⟩ := hgen (v 0)
    have hy : (0 : X) = y := hy0
    have hz : (0 : X) = z := hz0
    rw [← hy, ← hz, sub_zero] at hdiff
    have hv0_norm := hv_norm 0
    rw [hdiff] at hv0_norm
    norm_num at hv0_norm
  · refine isOrderToTopBounded_iff.mpr fun a b hab ↦ ?_
    have hab' : a = b := hab
    subst hab'
    have hsub : T '' Icc a a ⊆ {T a} := by
      rintro _ ⟨y, ⟨hya, hay⟩, rfl⟩
      have hya' : y = a := le_antisymm hay hya
      rw [hya']
      rfl
    exact (Bornology.isVonNBounded_singleton (T a)).subset hsub
  · rintro ⟨C, hC⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (max C 0)
    have hTvk_norm : ‖T (v k)‖ = k := by
      dsimp only [T]
      rw [LinearMap.smulRight_apply, hφ_vk k, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Nat.cast_nonneg k), hv_norm 0, mul_one]
    have hle := hC (v k)
    rw [hTvk_norm, hv_norm k, mul_one] at hle
    linarith [le_max_left C 0]

/-- Sharpness of closedness of the positive cone: on the Banach space `lp (fun _ : ℕ ↦ ℝ) 2`
ordered by the non-closed generating cone `{0} ∪ {x | 0 < φ x}` associated with an unbounded
linear functional `φ`, the operator `T = φ.smulRight e_0` is order-to-norm bounded, yet
unbounded. -/
theorem exists_isOrderToTopBounded_not_normBounded_nonclosed_cone :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : PartialOrder X) (_ : IsOrderedAddMonoid X) (_ : PosSMulMono ℝ X)
      (T : X →ₗ[ℝ] X),
      ¬ IsClosed {x : X | 0 ≤ x} ∧ IsGeneratingCone X ∧
        IsOrderToTopBounded T ∧ ¬ (∃ C : ℝ, ∀ x : X, ‖T x‖ ≤ C * ‖x‖) := by
  let X := lp (fun _ : ℕ ↦ ℝ) 2
  obtain ⟨v, φ, hv_norm, hφ_vk⟩ := exists_lp2_unbounded_functional
  let K : Set X := {0} ∪ {x : X | 0 < φ x}
  have hK0 : (0 : X) ∈ K := Set.mem_union_left _ rfl
  have hK_add : ∀ {x y : X}, x ∈ K → y ∈ K → x + y ∈ K := by
    intro x y hx hy
    rcases hx with hx0 | hx
    · rw [Set.mem_singleton_iff.mp hx0, zero_add]
      exact hy
    · rcases hy with hy0 | hy
      · rw [Set.mem_singleton_iff.mp hy0, add_zero]
        exact Set.mem_union_right _ hx
      · refine Set.mem_union_right _ ?_
        change 0 < φ (x + y)
        rw [map_add]
        exact add_pos hx hy
  have hK_smul : ∀ {r : ℝ}, 0 ≤ r → ∀ {x : X}, x ∈ K → r • x ∈ K := by
    intro r hr x hx
    rcases eq_or_lt_of_le hr with rfl | hrpos
    · rw [zero_smul]; exact hK0
    · rcases hx with hx0 | hx
      · rw [Set.mem_singleton_iff.mp hx0, smul_zero]; exact hK0
      · refine Set.mem_union_right _ ?_
        change 0 < φ (r • x)
        rw [map_smul, smul_eq_mul]
        exact mul_pos hrpos hx
  have hK_pointed : ∀ {x : X}, x ∈ K → -x ∈ K → x = 0 := by
    intro x hx hnx
    rcases hx with hx0 | hx
    · exact Set.mem_singleton_iff.mp hx0
    · rcases hnx with h0 | hnx
      · exact neg_eq_zero.mp (Set.mem_singleton_iff.mp h0)
      · change 0 < φ (-x) at hnx
        rw [map_neg] at hnx
        have hx' : 0 < φ x := hx
        linarith
  have hK_nonneg_phi : ∀ {x : X}, x ∈ K → 0 ≤ φ x := by
    intro x hx
    rcases hx with hx0 | hx
    · rw [Set.mem_singleton_iff.mp hx0, map_zero]
    · exact hx.le
  let instPO : PartialOrder X :=
    { le := fun x y ↦ y - x ∈ K
      le_refl := fun x ↦ by simpa using hK0
      le_trans := fun x y z hxy hyz ↦ by
        have heq : z - x = (z - y) + (y - x) := by abel
        rw [heq]
        exact hK_add hyz hxy
      le_antisymm := fun x y hxy hyx ↦ by
        have hneg : -(y - x) = x - y := neg_sub y x
        exact (sub_eq_zero.mp (hK_pointed hxy (hneg.symm ▸ hyx))).symm }
  let instOAM : IsOrderedAddMonoid X :=
    { add_le_add_left := fun a b hab c ↦ by
        change b - a ∈ K at hab
        change (b + c) - (a + c) ∈ K
        simpa [add_sub_add_right_eq_sub] using hab }
  let instPSM : PosSMulMono ℝ X :=
    { smul_le_smul_of_nonneg_left := fun r hr a b hab ↦ by
        change b - a ∈ K at hab
        change r • b - r • a ∈ K
        rw [← smul_sub]
        exact hK_smul hr hab }
  let T : X →ₗ[ℝ] X := φ.smulRight (v 0)
  refine ⟨X, inferInstance, inferInstance, inferInstance, instPO, instOAM, instPSM, T,
    ?_, ?_, ?_, ?_⟩
  · intro hcl
    let w0 : X := -(v 1)
    let u : ℕ → X := fun k ↦ w0 + ((2 : ℝ) / ((k : ℝ) + 1)) • v (k + 1)
    have hu_mem : ∀ k : ℕ, u k ∈ {x : X | 0 ≤ x} := fun k ↦ by
      change u k - 0 ∈ K
      rw [sub_zero]
      refine Set.mem_union_right _ ?_
      change 0 < φ (w0 + ((2 : ℝ) / ((k : ℝ) + 1)) • v (k + 1))
      rw [map_add, map_smul, smul_eq_mul, hφ_vk (k + 1)]
      dsimp only [w0]
      rw [map_neg, hφ_vk 1]
      push_cast
      have hkpos : (k : ℝ) + 1 ≠ 0 := by positivity
      rw [div_mul_cancel₀ _ hkpos]
      norm_num
    have hu_tendsto : Tendsto u atTop (𝓝 w0) := by
      have hdiff_norm : Tendsto (fun k : ℕ ↦ ‖u k - w0‖) atTop (𝓝 0) := by
        have heq : (fun k : ℕ ↦ ‖u k - w0‖) = fun k : ℕ ↦ (2 : ℝ) / ((k : ℝ) + 1) := by
          ext k
          dsimp only [u]
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
            hv_norm (k + 1), mul_one]
        rw [heq]
        simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      exact tendsto_iff_norm_sub_tendsto_zero.mpr hdiff_norm
    have hw0_mem : w0 ∈ {x : X | 0 ≤ x} :=
      hcl.mem_of_tendsto hu_tendsto (Eventually.of_forall hu_mem)
    have hw0K : w0 ∈ K := by
      change w0 - 0 ∈ K at hw0_mem
      rwa [sub_zero] at hw0_mem
    have hphi_w0 : 0 ≤ φ w0 := hK_nonneg_phi hw0K
    dsimp only [w0] at hphi_w0
    rw [map_neg, hφ_vk 1] at hphi_w0
    norm_num at hphi_w0
  · intro x
    let c : ℝ := max 0 (-φ x) + 1
    have hc : 0 < c := by positivity
    refine ⟨x + c • v 1, c • v 1, ?_, ?_, ?_⟩
    · change (x + c • v 1) - 0 ∈ K
      rw [sub_zero]
      refine Set.mem_union_right _ ?_
      change 0 < φ (x + c • v 1)
      rw [map_add, map_smul, smul_eq_mul, hφ_vk 1, Nat.cast_one, mul_one]
      have hmax : -φ x ≤ max 0 (-φ x) := le_max_right 0 (-φ x)
      dsimp only [c]
      linarith
    · change c • v 1 - 0 ∈ K
      rw [sub_zero]
      refine Set.mem_union_right _ ?_
      change 0 < φ (c • v 1)
      rw [map_smul, smul_eq_mul, hφ_vk 1, Nat.cast_one, mul_one]
      exact hc
    · abel
  · refine isOrderToTopBounded_iff.mpr fun a b _ ↦ ?_
    refine (NormedSpace.isVonNBounded_iff' ℝ).mpr ⟨max |φ a| |φ b|, ?_⟩
    rintro _ ⟨y, ⟨hay, hyb⟩, rfl⟩
    have h1 : φ a ≤ φ y := by
      have hphi := hK_nonneg_phi hay
      rw [map_sub, sub_nonneg] at hphi
      exact hphi
    have h2 : φ y ≤ φ b := by
      have hphi := hK_nonneg_phi hyb
      rw [map_sub, sub_nonneg] at hphi
      exact hphi
    have habs : |φ y| ≤ max |φ a| |φ b| := by
      rw [abs_le]
      exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le (φ a)).trans h1),
        h2.trans ((le_abs_self (φ b)).trans (le_max_right _ _))⟩
    dsimp only [T]
    rw [LinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs, hv_norm 0, mul_one]
    exact habs
  · rintro ⟨C, hC⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (max C 0)
    have hTvk_norm : ‖T (v k)‖ = k := by
      dsimp only [T]
      rw [LinearMap.smulRight_apply, hφ_vk k, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Nat.cast_nonneg k), hv_norm 0, mul_one]
    have hle := hC (v k)
    rw [hTvk_norm, hv_norm k, mul_one] at hle
    linarith [le_max_left C 0]

end SharpnessTheorem1

end Papers.arxiv_2505_02200
