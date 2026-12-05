module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Howes, "Limit profiles and cutoff
   for the Burnside process on Sylow double cosets", arXiv:2511.01058,
   https://arxiv.org/abs/2511.01058, DOI: https://doi.org/10.1007/s10959-026-01488-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_01058.MixingBounds

/-!
# Section 7: Coset Monotonicity, Abelian Conjugacy Types, and Open Conjectures

This module formalizes Section 7 of Howes (`arXiv:2511.01058v1`):

* Coset-monotone Markov kernels and the explicit coset-monotone lift
  `liftedBinomialKernel` of `binomialAbsorbingMatrix`.
* Subgroup conjugacy classes `SubgroupConjType` and the conjugacy-type invariant
  `interConjTypeMap H σ = [H ∩ σ⁻¹ H σ]`.
* Confirmation of Remark 7.1(1) and `\label{conj:lump}` in the Abelian regime (`k < p`):
  `interConjTypeMap` determines `sylowCosetLog`, and `sylowBurnsideMatrix` is strongly lumpable
  under `interConjTypeMap`.
* Exact `Prop` formalizations of Conjecture 7.2 and Conjecture 7.3 in the general non-Abelian
  regime.

## Main declarations

In `Papers.arxiv_2511_01058`:
* `IsCosetMonotoneKernel`, `liftedBinomialKernel`, `isCosetMonotoneKernel_liftedBinomialKernel`.
* `subgroupConjSetoid`, `SubgroupConjType`, `interConjTypeMap`,
  `interConjTypeMap_eq_iff_doubleCosetSizeLog_eq`, `interConjTypeMap_eq_iff_sylowCosetLog_eq`,
  `isStronglyLumpable_interConjTypeMap_abelian`.
* `SylowLumpingNonAbelianConjecture`, `MostSylowDoubleCosetsLargeConjecture`.

## Source correspondence

`main.tex` (`arXiv:2511.01058v1`):
* `\label{ques:monotone}`: `IsCosetMonotoneKernel`, `liftedBinomialKernel`,
  `isCosetMonotoneKernel_liftedBinomialKernel`.
* Remark 7.1(1): `interConjTypeMap_eq_iff_doubleCosetSizeLog_eq`,
  `interConjTypeMap_eq_iff_sylowCosetLog_eq`, `isStronglyLumpable_interConjTypeMap_abelian`.
* `\label{conj:lump}`: `SylowLumpingNonAbelianConjecture`.
* `\label{conj:most-large}`: `MostSylowDoubleCosetsLargeConjecture`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix Pointwise Topology
open Filter

namespace Papers.arxiv_2511_01058

/-! ### 1. Coset-monotone Markov kernels (`ques:monotone`) -/

section CosetMonotone

/-- Coset monotonicity: a transition kernel `Q` on `G` is
*coset-monotone* with respect to `H` if `Q(σ, τ) > 0` implies `|H σ H| ≤ |H τ H|`. -/
def IsCosetMonotoneKernel {G : Type*} [Group G] (H : Subgroup G) (Q : Matrix G G ℝ) : Prop :=
  ∀ σ τ : G, 0 < Q σ τ →
    Nat.card (DoubleCoset.doubleCoset σ (H : Set G) H) ≤
      Nat.card (DoubleCoset.doubleCoset τ (H : Set G) H)

theorem isCosetMonotoneKernel_def {G : Type*} [Group G] (H : Subgroup G) (Q : Matrix G G ℝ) :
    IsCosetMonotoneKernel H Q =
      (∀ σ τ : G, 0 < Q σ τ →
        Nat.card (DoubleCoset.doubleCoset σ (H : Set G) H) ≤
          Nat.card (DoubleCoset.doubleCoset τ (H : Set G) H)) := rfl

@[simp, grind =]
theorem isCosetMonotoneKernel_iff {G : Type*} [Group G] (H : Subgroup G) (Q : Matrix G G ℝ) :
    IsCosetMonotoneKernel H Q ↔
      ∀ σ τ : G, 0 < Q σ τ →
        Nat.card (DoubleCoset.doubleCoset σ (H : Set G) H) ≤
          Nat.card (DoubleCoset.doubleCoset τ (H : Set G) H) := Iff.rfl

/-- Lift of the lumped absorbing binomial matrix `binomialAbsorbingMatrix p k` onto
`Equiv.Perm (Fin (p * k))`, dispersing evenly over each target log-size fiber. -/
noncomputable def liftedBinomialKernel (p k : ℕ) :
    Matrix (Equiv.Perm (Fin (p * k))) (Equiv.Perm (Fin (p * k))) ℝ := Matrix.of fun σ τ ↦
  let a := sylowCosetLogIccEquiv k (doubleCosetLogMap p k σ)
  let b := sylowCosetLogIccEquiv k (doubleCosetLogMap p k τ)
  binomialAbsorbingMatrix p k a b /
    ((Finset.univ.filter fun ρ : Equiv.Perm (Fin (p * k)) ↦
      doubleCosetSizeLog p k ρ = doubleCosetSizeLog p k τ).card : ℝ)

theorem liftedBinomialKernel_apply (p k : ℕ) (σ τ : Equiv.Perm (Fin (p * k))) :
    liftedBinomialKernel p k σ τ =
      binomialAbsorbingMatrix p k (sylowCosetLogIccEquiv k (doubleCosetLogMap p k σ))
          (sylowCosetLogIccEquiv k (doubleCosetLogMap p k τ)) /
        ((Finset.univ.filter fun ρ : Equiv.Perm (Fin (p * k)) ↦
          doubleCosetSizeLog p k ρ = doubleCosetSizeLog p k τ).card : ℝ) := rfl

/-- `liftedBinomialKernel p k` is a genuine coset-monotone stochastic kernel for `p ≥ 5`. -/
theorem isCosetMonotoneKernel_liftedBinomialKernel (p k : ℕ) [hp : Fact p.Prime]
    (hp5 : 5 ≤ p) :
    ProbabilityTheory.IsStochasticMatrix (liftedBinomialKernel p k) ∧
      IsCosetMonotoneKernel (sylowBlockSubgroup p k) (liftedBinomialKernel p k) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [ProbabilityTheory.isStochasticMatrix_iff]
    refine ⟨fun σ τ ↦ ?_, fun σ ↦ ?_⟩
    · rw [liftedBinomialKernel_apply]
      exact div_nonneg (binomialAbsorbingMatrix_nonneg_of_prime p k _ _) (Nat.cast_nonneg _)
    · simp_rw [liftedBinomialKernel_apply]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := (Finset.univ : Finset (sylowCosetLogIcc k)))
        (g := doubleCosetLogMap p k) (fun _ _ ↦ Finset.mem_univ _)]
      have hterm (b : sylowCosetLogIcc k) :
          (∑ τ ∈ Finset.univ.filter (fun τ ↦ doubleCosetLogMap p k τ = b),
            binomialAbsorbingMatrix p k (sylowCosetLogIccEquiv k (doubleCosetLogMap p k σ))
                (sylowCosetLogIccEquiv k (doubleCosetLogMap p k τ)) /
              ((Finset.univ.filter fun ρ : Equiv.Perm (Fin (p * k)) ↦
                doubleCosetSizeLog p k ρ = doubleCosetSizeLog p k τ).card : ℝ)) =
            binomialAbsorbingMatrix p k (sylowCosetLogIccEquiv k (doubleCosetLogMap p k σ))
              (sylowCosetLogIccEquiv k b) := by
        obtain ⟨τ₀, hτ₀⟩ := doubleCosetLogMap_surjective p k hp5 b
        have hfil_eq : (Finset.univ.filter fun τ : Equiv.Perm (Fin (p * k)) ↦
            doubleCosetLogMap p k τ = b) =
            Finset.univ.filter fun ρ : Equiv.Perm (Fin (p * k)) ↦
              doubleCosetSizeLog p k ρ = b.1 := by ext τ; simp [Subtype.ext_iff]
        have hcard_pos : 0 < (Finset.univ.filter fun ρ : Equiv.Perm (Fin (p * k)) ↦
            doubleCosetSizeLog p k ρ = b.1).card :=
          Finset.card_pos.mpr ⟨τ₀, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, congrArg Subtype.val hτ₀⟩⟩
        rw [hfil_eq, Finset.sum_congr rfl fun τ hτ ↦ ?_]
        · rw [Finset.sum_const, nsmul_eq_mul,
            mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hcard_pos.ne')]
        · have hτ' : doubleCosetSizeLog p k τ = b.1 := (Finset.mem_filter.mp hτ).2
          have hlog : doubleCosetLogMap p k τ = b := Subtype.ext hτ'
          rw [hlog, hτ']
      rw [Finset.sum_congr rfl fun b _ ↦ hterm b]
      exact (Fintype.sum_equiv (sylowCosetLogIccEquiv k) _ _ fun _ ↦ rfl).trans
        (sum_binomialAbsorbingMatrix_row_of_prime p k _)
  · intro σ τ hpos
    rw [liftedBinomialKernel_apply] at hpos
    have hQpos : 0 < binomialAbsorbingMatrix p k
        (sylowCosetLogIccEquiv k (doubleCosetLogMap p k σ))
        (sylowCosetLogIccEquiv k (doubleCosetLogMap p k τ)) :=
      pos_of_mul_pos_left hpos (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hle : doubleCosetSizeLog p k σ ≤ doubleCosetSizeLog p k τ :=
      (binomialAbsorbingMatrix_pos_iff p k _ _).mp hQpos
    rw [card_doubleCoset_sylowBlockSubgroup, card_doubleCoset_sylowBlockSubgroup]
    exact Nat.pow_le_pow_right hp.out.pos hle

end CosetMonotone

/-! ### 2. Conjugacy-type invariant and Abelian confirmation (`conj:lump`) -/

section AbelianConjugacyType

/-- Subgroup conjugacy equivalence relation inside `Equiv.Perm (Fin n)`. -/
def subgroupConjSetoid (n : ℕ) : Setoid (Subgroup (Equiv.Perm (Fin n))) where
  r K₁ K₂ := ∃ u : Equiv.Perm (Fin n), K₂ = MulAut.conj u • K₁
  iseqv :=
    { refl := fun K ↦ ⟨1, by ext x; simp⟩
      symm := by
        rintro K₁ K₂ ⟨u, rfl⟩
        refine ⟨u⁻¹, Subgroup.ext fun x ↦ ?_⟩
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv,
          Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
          MulAut.smul_def, MulAut.conj_apply, MulAut.conj_apply, inv_inv]
        simp [mul_assoc]
      trans := by
        rintro K₁ K₂ K₃ ⟨u, rfl⟩ ⟨v, rfl⟩
        refine ⟨v * u, Subgroup.ext fun x ↦ ?_⟩
        simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
          MulAut.conj_apply, inv_inv, mul_inv_rev, mul_assoc] }

/-- Quotient of subgroups of `S_n` up to `S_n`-conjugacy. -/
abbrev SubgroupConjType (n : ℕ) : Type := Quotient (subgroupConjSetoid n)

/-- Conjugacy-type invariant `T(σ) = [H ∩ σ⁻¹ H σ]` on `S_n`. -/
noncomputable def interConjTypeMap {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n)))
    (σ : Equiv.Perm (Fin n)) : SubgroupConjType n :=
  Quotient.mk (subgroupConjSetoid n) (H ⊓ (MulAut.conj σ⁻¹ • H))

theorem interConjTypeMap_def {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n)))
    (σ : Equiv.Perm (Fin n)) :
    interConjTypeMap H σ = Quotient.mk (subgroupConjSetoid n) (H ⊓ (MulAut.conj σ⁻¹ • H)) := rfl

private lemma finset_perm_extension (k : ℕ) {s t : Finset (Fin k)} (hcard : s.card = t.card) :
    ∃ φ : Equiv.Perm (Fin k), ∀ x, x ∈ s ↔ φ x ∈ t := by
  classical
  have hs_c : (Finset.univ \ s).card = (Finset.univ \ t).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s),
      Finset.card_sdiff_of_subset (Finset.subset_univ t), hcard]
  let e1 : ↥s ≃ ↥t := Finset.equivOfCardEq hcard
  let e2 : ↥(Finset.univ \ s) ≃ ↥(Finset.univ \ t) := Finset.equivOfCardEq hs_c
  let toFun : Fin k → Fin k := fun x ↦
    if hx : x ∈ s then (e1 ⟨x, hx⟩).1
    else (e2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1
  let invFun : Fin k → Fin k := fun y ↦
    if hy : y ∈ t then (e1.symm ⟨y, hy⟩).1
    else (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).1
  refine ⟨⟨toFun, invFun, ?_, ?_⟩, fun x ↦ ?_⟩
  · intro x; dsimp only [toFun, invFun]
    by_cases hx : x ∈ s
    · rw [dite_eq_left hx, dite_eq_left (e1 ⟨x, hx⟩).2]
      exact congrArg Subtype.val (e1.symm_apply_apply ⟨x, hx⟩)
    · have hnot : (e2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1 ∉ t :=
        (Finset.mem_sdiff.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).2).2
      rw [dite_eq_right hx, dite_eq_right hnot]
      exact congrArg Subtype.val (e2.symm_apply_apply _)
  · intro y; dsimp only [toFun, invFun]
    by_cases hy : y ∈ t
    · rw [dite_eq_left hy, dite_eq_left (e1.symm ⟨y, hy⟩).2]
      exact congrArg Subtype.val (e1.apply_symm_apply ⟨y, hy⟩)
    · have hnot : (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).1 ∉ s :=
        (Finset.mem_sdiff.mp (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).2).2
      rw [dite_eq_right hy, dite_eq_right hnot]
      exact congrArg Subtype.val (e2.apply_symm_apply _)
  · change x ∈ s ↔ toFun x ∈ t
    dsimp only [toFun]
    by_cases hx : x ∈ s
    · rw [dite_eq_left hx]; exact iff_of_true hx (e1 ⟨x, hx⟩).2
    · rw [dite_eq_right hx]
      exact iff_of_false hx
        (Finset.mem_sdiff.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).2).2

/-- **Remark 7.1(1)**: in the Abelian case (`n = p * k`, `p` prime), the conjugacy type of
`sylowBlockSubgroup p k ⊓ σ⁻¹ H σ` in `S_{pk}` is determined by `doubleCosetSizeLog p k σ`. -/
theorem interConjTypeMap_eq_iff_doubleCosetSizeLog_eq (p k : ℕ) [hp : Fact p.Prime]
    (σ τ : Equiv.Perm (Fin (p * k))) :
    interConjTypeMap (sylowBlockSubgroup p k) σ = interConjTypeMap (sylowBlockSubgroup p k) τ ↔
      doubleCosetSizeLog p k σ = doubleCosetSizeLog p k τ := by
  have hnz : NeZero p := ⟨hp.out.ne_zero⟩
  have hleσ : (blockConjSet p k σ).card ≤ k :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
  have hleτ : (blockConjSet p k τ).card ≤ k :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
  constructor
  · intro h
    obtain ⟨u, hu⟩ := Quotient.exact h
    have hcard : Nat.card ↥(sylowBlockSubgroup p k ⊓ (MulAut.conj τ⁻¹ • sylowBlockSubgroup p k)) =
        Nat.card ↥(sylowBlockSubgroup p k ⊓ (MulAut.conj σ⁻¹ • sylowBlockSubgroup p k)) := by
      rw [hu]
      refine Nat.card_congr
        ⟨fun g ↦ ⟨u⁻¹ * g.1 * u, ?_⟩, fun g ↦ ⟨u * g.1 * u⁻¹, ?_⟩,
          fun g ↦ Subtype.ext (by simp [mul_assoc]), fun g ↦ Subtype.ext (by simp [mul_assoc])⟩
      · have hg := Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp g.2
        rwa [← map_inv, MulAut.smul_def, MulAut.conj_apply, inv_inv] at hg
      · rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
          MulAut.conj_apply, inv_inv]
        simpa [mul_assoc] using g.2
    have hstab : (2 * k - doubleCosetSizeLog p k σ) = (2 * k - doubleCosetSizeLog p k τ) := by
      have h1 := card_inter_conj_sylowBlockSubgroup p k σ
      have h2 := card_inter_conj_sylowBlockSubgroup p k τ
      rw [← hcard, h2] at h1
      have hlog : (blockConjSet p k σ).card = (blockConjSet p k τ).card :=
        Nat.pow_right_injective hp.out.two_le h1.symm
      rw [doubleCosetSizeLog_def, doubleCosetSizeLog_def] at *; omega
    have hσ := doubleCosetSizeLog_mem_Icc p k σ
    have hτ := doubleCosetSizeLog_mem_Icc p k τ
    omega
  · intro hlog
    have hcard : (blockConjSet p k σ).card = (blockConjSet p k τ).card := by
      rw [doubleCosetSizeLog_def, doubleCosetSizeLog_def] at hlog; omega
    obtain ⟨φ, hφ⟩ := finset_perm_extension k hcard
    let uEquiv : Fin k × Fin p ≃ Fin k × Fin p := Equiv.prodCongr φ (Equiv.refl (Fin p))
    let u : Equiv.Perm (Fin (p * k)) := (blockEquiv p k).symm.trans (uEquiv.trans (blockEquiv p k))
    have hu_block (j : Fin k) (i : Fin p) :
        u (blockEquiv p k (j, i)) = blockEquiv p k (φ j, i) := by
      simp [u, uEquiv]
    have hu_conj (v : Fin k → Multiplicative (ZMod p)) :
        u * blockShiftHom p k v * u⁻¹ = blockShiftHom p k (fun j' ↦ v (φ.symm j')) := by
      ext x
      obtain ⟨⟨j', i⟩, rfl⟩ := (blockEquiv p k).surjective x
      have hu_inv : u⁻¹ (blockEquiv p k (j', i)) = blockEquiv p k (φ.symm j', i) := by
        apply u.injective
        change (u * u⁻¹) (blockEquiv p k (j', i)) = u (blockEquiv p k (φ.symm j', i))
        rw [mul_inv_cancel, Equiv.Perm.one_apply, hu_block, φ.apply_symm_apply]
      simp only [Equiv.Perm.mul_apply, hu_inv, blockShiftHom_apply_blockEquiv, hu_block,
        φ.apply_symm_apply]
    have hu_conj_on (v : ↥(blockConjSet p k σ) → Multiplicative (ZMod p)) :
        u * blockShiftHomOn p k (blockConjSet p k σ) v * u⁻¹ =
          blockShiftHomOn p k (blockConjSet p k τ)
            (fun j' ↦ v ⟨φ.symm j'.1, by rw [hφ, φ.apply_symm_apply]; exact j'.2⟩) := by
      simp only [blockShiftHomOn_def, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk,
        hu_conj]
      refine congrArg (blockShiftHom p k) (funext fun j' ↦ ?_)
      by_cases hj' : j' ∈ blockConjSet p k τ
      · have hpre : φ.symm j' ∈ blockConjSet p k σ := by rw [hφ, φ.apply_symm_apply]; exact hj'
        rw [dite_eq_left hj', dite_eq_left hpre]
      · have hpre : φ.symm j' ∉ blockConjSet p k σ := by
          intro hc; rw [hφ, φ.apply_symm_apply] at hc; exact hj' hc
        rw [dite_eq_right hj', dite_eq_right hpre]
    apply Quotient.sound
    refine ⟨u, Subgroup.ext fun g ↦ ?_⟩
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
      MulAut.conj_apply, inv_inv, inter_conj_eq_range_blockShiftHomOn,
      inter_conj_eq_range_blockShiftHomOn]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨fun j ↦ w ⟨φ j.1, (hφ j.1).mp j.2⟩, ?_⟩
      apply (MulAut.conj u).injective
      rw [MulAut.conj_apply, MulAut.conj_apply, ← hw]
      have hlhs := hu_conj_on (fun j ↦ w ⟨φ j.1, (hφ j.1).mp j.2⟩)
      calc
        u * blockShiftHomOn p k (blockConjSet p k σ) (fun j ↦ w ⟨φ j.1, (hφ j.1).mp j.2⟩) * u⁻¹
          = blockShiftHomOn p k (blockConjSet p k τ) (fun j' ↦
              w ⟨φ (φ.symm j'.1),
                (hφ _).mp (by rw [hφ, φ.apply_symm_apply]; exact j'.2)⟩) := hlhs
        _ = blockShiftHomOn p k (blockConjSet p k τ) w := by
              congr 1; ext j'; exact congrArg w (Subtype.ext (φ.apply_symm_apply j'.1))
        _ = u * (u⁻¹ * blockShiftHomOn p k (blockConjSet p k τ) w * u) * u⁻¹ := by group
    · rintro ⟨v, hv⟩
      refine ⟨fun j' ↦ v ⟨φ.symm j'.1, by rw [hφ, φ.apply_symm_apply]; exact j'.2⟩, ?_⟩
      calc
        blockShiftHomOn p k (blockConjSet p k τ)
            (fun j' ↦ v ⟨φ.symm j'.1, by rw [hφ, φ.apply_symm_apply]; exact j'.2⟩)
            = u * blockShiftHomOn p k (blockConjSet p k σ) v * u⁻¹ := (hu_conj_on v).symm
        _ = g := by rw [hv]; group

/-- **Remark 7.1(1)** for an arbitrary Sylow `p`-subgroup `P` (`k < p`): the conjugacy type of
`P ∩ σ⁻¹ P σ` in `S_{pk}` is determined by `sylowCosetLog p k P σ`. -/
theorem interConjTypeMap_eq_iff_sylowCosetLog_eq (p k : ℕ) [Fact p.Prime] (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) (σ τ : Equiv.Perm (Fin (p * k))) :
    interConjTypeMap (P : Subgroup _) σ = interConjTypeMap (P : Subgroup _) τ ↔
      sylowCosetLog p k P σ = sylowCosetLog p k P τ := by
  obtain ⟨u, hu⟩ := exists_sylow_conj_eq p k hk P
  have hconj (x : Equiv.Perm (Fin (p * k))) :
      interConjTypeMap (P : Subgroup _) x =
        interConjTypeMap (sylowBlockSubgroup p k) (u⁻¹ * x * u) := by
    apply Quotient.sound
    refine ⟨u⁻¹, Subgroup.ext fun g ↦ ?_⟩
    simp only [hu, Subgroup.mem_inf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
      MulAut.smul_def, MulAut.conj_apply, inv_inv, mul_inv_rev]
    constructor
    · rintro ⟨hg1, hg2⟩
      refine ⟨by simpa [mul_assoc] using hg1, ?_⟩
      simpa [mul_assoc] using hg2
    · rintro ⟨hg1, hg2⟩
      refine ⟨by simpa [mul_assoc] using hg1, ?_⟩
      simpa [mul_assoc] using hg2
  rw [hconj σ, hconj τ, interConjTypeMap_eq_iff_doubleCosetSizeLog_eq,
    hu, sylowCosetLog_conj_sylowBlockSubgroup, sylowCosetLog_conj_sylowBlockSubgroup]

/-- Confirmation of `conj:lump` in the Abelian case (`k < p`): `sylowBurnsideMatrix p k P` is
strongly lumpable under `interConjTypeMap P`. -/
theorem isStronglyLumpable_interConjTypeMap_abelian (p k : ℕ) [Fact p.Prime] (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) :
    let _ := Classical.decEq (SubgroupConjType (p * k))
    ProbabilityTheory.IsStronglyLumpable
      (sylowBurnsideMatrix p k (P : Subgroup _)) (interConjTypeMap (P : Subgroup _)) := by
  intro _ σ₁ σ₂ hconj y
  have hlog : sylowCosetLogMap p k hk P σ₁ = sylowCosetLogMap p k hk P σ₂ :=
    Subtype.ext ((interConjTypeMap_eq_iff_sylowCosetLog_eq p k hk P σ₁ σ₂).mp hconj)
  let bSet := Finset.univ.filter fun b : sylowCosetLogIcc k ↦
    ∃ τ : Equiv.Perm (Fin (p * k)), sylowCosetLogMap p k hk P τ = b ∧
      interConjTypeMap (P : Subgroup _) τ = y
  have hsplit (s : Equiv.Perm (Fin (p * k))) :
      ∑ τ ∈ Finset.univ.filter (fun τ ↦ interConjTypeMap (P : Subgroup _) τ = y),
          sylowBurnsideMatrix p k (P : Subgroup _) s τ =
        ∑ b ∈ bSet, ∑ τ ∈ Finset.univ.filter (fun τ ↦ sylowCosetLogMap p k hk P τ = b),
          sylowBurnsideMatrix p k (P : Subgroup _) s τ := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter
        (fun τ ↦ interConjTypeMap (P : Subgroup _) τ = y)) (t := bSet)
        (g := sylowCosetLogMap p k hk P) (fun τ hτ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨τ, rfl, (Finset.mem_filter.mp hτ).2⟩⟩)]
    refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr (by
      ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hτb⟩; exact hτb
      · intro hτb
        obtain ⟨τ₀, hτ₀b, hτ₀y⟩ := (Finset.mem_filter.mp hb).2
        have hτeq : sylowCosetLog p k P τ = sylowCosetLog p k P τ₀ :=
          congrArg Subtype.val (hτb.trans hτ₀b.symm)
        exact ⟨((interConjTypeMap_eq_iff_sylowCosetLog_eq p k hk P τ τ₀).mpr hτeq).trans hτ₀y,
          hτb⟩) fun _ _ ↦ rfl
  rw [hsplit σ₁, hsplit σ₂]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [sum_sylowBurnsideMatrix_fiber_sylow_eq, sum_sylowBurnsideMatrix_fiber_sylow_eq, hlog]

end AbelianConjugacyType

/-! ### 3. Open non-Abelian conjectures (`conj:lump` and `conj:most-large`) -/

section NonAbelianConjectures

/-- **Conjecture 7.2**: in the general (non-Abelian) case `S_n`, the
Sylow--Burnside process `burnsideMatrix (P × P) S_n` lumps under `interConjTypeMap P` recording
the conjugacy type of `P ∩ σ⁻¹ P σ`. -/
def SylowLumpingNonAbelianConjecture : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (P : Sylow p (Equiv.Perm (Fin n))),
    let _ : Fintype ↥(P : Subgroup (Equiv.Perm (Fin n))) := Fintype.ofFinite _
    let _ := Classical.decEq (SubgroupConjType n)
    ProbabilityTheory.IsStronglyLumpable
      (ProbabilityTheory.burnsideMatrix
        (↥(P : Subgroup (Equiv.Perm (Fin n))) × ↥(P : Subgroup (Equiv.Perm (Fin n))))
        (Equiv.Perm (Fin n)))
      (interConjTypeMap (P : Subgroup (Equiv.Perm (Fin n))))

theorem sylowLumpingNonAbelianConjecture_def :
    SylowLumpingNonAbelianConjecture =
      (∀ (p n : ℕ) [Fact p.Prime] (P : Sylow p (Equiv.Perm (Fin n))),
        let _ : Fintype ↥(P : Subgroup (Equiv.Perm (Fin n))) := Fintype.ofFinite _
        let _ := Classical.decEq (SubgroupConjType n)
        ProbabilityTheory.IsStronglyLumpable
          (ProbabilityTheory.burnsideMatrix
            (↥(P : Subgroup (Equiv.Perm (Fin n))) × ↥(P : Subgroup (Equiv.Perm (Fin n))))
            (Equiv.Perm (Fin n)))
          (interConjTypeMap (P : Subgroup (Equiv.Perm (Fin n))))) := rfl

/-- **Conjecture 7.3**: as `p_m → ∞` and `n_m → ∞`, the fraction
`Z₀ / Z` of Sylow `p_m`-double cosets in `S_{n_m}` having maximal size `|P_m|^2 = p_m^{2m}`
converges to `1`. -/
noncomputable def MostSylowDoubleCosetsLargeConjecture : Prop :=
  ∀ {p n : ℕ → ℕ} [∀ m, Fact (p m).Prime]
    (P : ∀ m, Sylow (p m) (Equiv.Perm (Fin (n m)))),
    Tendsto p atTop atTop → Tendsto n atTop atTop →
    Tendsto (fun m ↦
      let H : Subgroup (Equiv.Perm (Fin (n m))) := P m
      let Z := Nat.card (DoubleCoset.Quotient (H : Set (Equiv.Perm (Fin (n m)))) (H : Set _))
      let Z₀ := Nat.card { q : DoubleCoset.Quotient (H : Set (Equiv.Perm (Fin (n m))))
          (H : Set _) //
        Nat.card (DoubleCoset.quotToDoubleCoset H H q) = (Nat.card ↥H) ^ 2 }
      (Z₀ : ℝ) / (Z : ℝ)) atTop (𝓝 1)

theorem mostSylowDoubleCosetsLargeConjecture_def :
    MostSylowDoubleCosetsLargeConjecture =
      (∀ {p n : ℕ → ℕ} [∀ m, Fact (p m).Prime]
        (P : ∀ m, Sylow (p m) (Equiv.Perm (Fin (n m)))),
        Tendsto p atTop atTop → Tendsto n atTop atTop →
        Tendsto (fun m ↦
          let H : Subgroup (Equiv.Perm (Fin (n m))) := P m
          let Z := Nat.card (DoubleCoset.Quotient (H : Set (Equiv.Perm (Fin (n m)))) (H : Set _))
          let Z₀ := Nat.card { q : DoubleCoset.Quotient (H : Set (Equiv.Perm (Fin (n m))))
              (H : Set _) //
            Nat.card (DoubleCoset.quotToDoubleCoset H H q) = (Nat.card ↥H) ^ 2 }
          (Z₀ : ℝ) / (Z : ℝ)) atTop (𝓝 1)) := rfl

end NonAbelianConjectures

end Papers.arxiv_2511_01058
