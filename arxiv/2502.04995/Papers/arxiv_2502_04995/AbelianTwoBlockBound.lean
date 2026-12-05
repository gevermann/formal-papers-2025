module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Arnault, Philippe Gaborit, Wouter
   Rozendaal, Nicolas Saussay, Gilles Zémor, "A Variant of the Bravyi–Terhal Bound for Arbitrary
   Boundary Conditions", arXiv:2502.04995, https://arxiv.org/abs/2502.04995, DOI:
   https://doi.org/10.1109/tit.2025.3629670. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04995.AbelianTwoBlockDefs
public import Papers.arxiv_2502_04995.BravyiTerhalBound

import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Minimum Distance Upper Bound for Abelian 2BGA Codes and Witnesses

Formalization of Section 4 (Theorem 4.1) of Arnault–Gaborit–Rozendaal–
Saussay–Zémor, *A Variant of the Bravyi–Terhal Bound for Arbitrary Boundary Conditions*
(`arXiv:2502.04995`), together with:

* `one_le_latticeHermite`: lower bound $1 \le \gamma_D$ from $\mathbb{Z}^D \subset \mathbb{R}^D$.
* `abelian2BGA_minDist_lt`: Theorem 4.1 under `a ≠ 0`, `b ≠ 0`,
  and `0 < numLogicalQubits` (where $D = w - 2 \ge 2$ holds automatically; note that the
  condition $n^{1/D} \ge 8\sqrt{\gamma_D}$ of `main.tex` is mathematically superfluous here and
  therefore omitted, strengthening the conclusion).
* `abelian2BGA_minDist_lt_of_weight_ge_three`: full extension of Theorem 4.1 to all stabilizer
  weights $w \ge 3$ ($D = w - 2 \ge 1$), including single-block (`a = 0` or `b = 0`) and zero
  logical-qubit cases.
* `lemma_4_2_disproof`: cross-group refutation of literal Lemma 4.2 when `b = 0`.
* `toricCode_joint_witness`: joint non-vacuity witness instantiating Theorem 4.1 on Kitaev's
  $10 \times 10$ toric code (`Multiplicative (ZMod 10 × ZMod 10)`, length `200`).

## Source correspondence

* `main.tex`: Section 4 (Theorem 4.1),
  Section 1.1 (`Kitaev's toric codes`).

## Formalization notes

* Lemma 4.2 (`main.tex`) omits `b ≠ 0` (see `AbelianTwoBlockDefs.lean` and `lemma_4_2_disproof`).
* Theorem 4.1 (`main.tex`) writes `"of length n"` where
  $n = |G|$ is half the total code length $2n$ (as stated in the abstract, Section 1.3,
  Section 2.2, and the proof of Theorem 4.1), tacitly assumes $w \ge 4$ ($D = w - 2 \ge 1$)
  and $k > 0$ (`a ≠ 0 ∧ b ≠ 0` for the Bravyi–Terhal reduction), and includes the redundant
  threshold $n^{1/D} \ge 8\sqrt{\gamma_D}$ (already implied by the Singleton bound when
  $n^{1/D} < 8\sqrt{\gamma_D}$ since $2(\sqrt{D} + 4) > 8$).
-/

public section

noncomputable section

open Finset Matrix MeasureTheory Module Submodule
open scoped BigOperators

namespace Papers.arxiv_2502_04995

open InformationTheory.Coding

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide

/-! ### 1. Lower bound `1 ≤ γ_D` for the Hermite constant (`D ≥ 1`) -/

section HermiteLowerBound

/-- For every `D ≥ 1`, the dimension-$D$ Hermite constant satisfies `1 ≤ γ_D`. -/
theorem one_le_latticeHermite {D : ℕ} (hD : 0 < D) : (1 : ℝ) ≤ ZLattice.latticeHermite D := by
  let b := EuclideanSpace.basisFun (Fin D) ℝ
  let L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin D)) := Submodule.span ℤ (Set.range b)
  have hcov : ZLattice.covolume L₀ volume = 1 := by
    have hsq := ZLattice.covolume_span_sq_eq_det_gram b.toBasis
    have hset : Set.range b.toBasis = Set.range b := by simp [OrthonormalBasis.coe_toBasis]
    have hgram : Matrix.gram ℝ (⇑b.toBasis) = 1 := by
      ext i j
      simp only [Matrix.gram_apply, OrthonormalBasis.coe_toBasis, Matrix.one_apply]
      split_ifs with hij
      · subst hij; simp
      · simp [hij]
    rw [hset, hgram, Matrix.det_one] at hsq
    change ZLattice.covolume L₀ volume ^ 2 = 1 at hsq
    exact (pow_eq_one_iff_of_nonneg (ZLattice.covolume_pos L₀ volume).le two_ne_zero).mp hsq
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) := by
    simpa [finrank_euclideanSpace_fin] using hD
  obtain ⟨v, hvL, hv0, hv_eq⟩ := ZLattice.exists_mem_norm_sq_eq_hermiteInvariant_mul L₀ hdim
  have hv_span : v ∈ Submodule.span ℤ (Set.range b.toBasis) := by
    simpa [L₀, OrthonormalBasis.coe_toBasis] using hvL
  rw [Module.Basis.mem_span_iff_repr_mem] at hv_span
  have hcoord : ∀ i : Fin D, ∃ k : ℤ, (k : ℝ) = b.toBasis.repr v i := fun i ↦ by
    simpa [eq_intCast] using hv_span i
  choose k hk using hcoord
  have hk_ne : ∃ i₀ : Fin D, k i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv0
    apply b.toBasis.repr.injective
    ext i
    rw [← hk i, hall i, Int.cast_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  obtain ⟨i₀, hi₀⟩ := hk_ne
  have hv_apply : ∀ i : Fin D, v i = (k i : ℝ) := fun i ↦ by
    have h1 : b.toBasis.repr v i = b.repr v i := rfl
    have h2 : b.repr v i = v i := by
      change (EuclideanSpace.basisFun (Fin D) ℝ).repr v i = v i
      simp
    rw [hk i, h1, h2]
  have hv_norm_sq : 1 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hi₀_sq : (1 : ℝ) ≤ ‖v i₀‖ ^ 2 := by
      rw [hv_apply i₀, Real.norm_eq_abs, sq_abs]
      have h1 : (1 : ℤ) ≤ k i₀ ^ 2 := by nlinarith [sq_pos_iff.mpr hi₀]
      exact_mod_cast h1
    exact hi₀_sq.trans (Finset.single_le_sum (f := fun i ↦ ‖v i‖ ^ 2)
      (fun i _ ↦ sq_nonneg _) (mem_univ i₀))
  have hinv_ge : 1 ≤ ZLattice.hermiteInvariant L₀ := by
    rw [hcov, Real.one_rpow, mul_one] at hv_eq
    linarith
  exact hinv_ge.trans (by
    simpa [finrank_euclideanSpace_fin] using ZLattice.hermiteInvariant_le_latticeHermite L₀)

end HermiteLowerBound

/-! ### 2. Main distance upper bound for Abelian 2BGA codes (Theorem 4.1) -/

section QuantumUpperBound

private theorem abelian2BGA_one_mem_supp_minDist_lt
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {a b : G → ZMod 2} (ha1 : a 1 = 1) (hb1 : b 1 = 1)
    (hk : 0 < (abelian2BGACode a b).toStabilizerCode.numLogicalQubits) :
    ((abelian2BGACode a b).toStabilizerCode.minDist : ℝ) <
      2 * Real.sqrt (ZLattice.latticeHermite (suppDim a b)) *
        (Real.sqrt (suppDim a b) + 4) *
        (Fintype.card G : ℝ) ^ (((suppDim a b : ℝ) - 1) / (suppDim a b)) := by
  let D : ℕ := suppDim a b
  have hD2 : 2 ≤ D := two_le_suppDim_of_one_mem_supp_of_pos_numLogicalQubits a b ha1 hb1 hk
  have hD : 0 < D := by omega
  let H := psiSubgroup a b
  let C₀ := abelian2BGACode (restrictA a b) (restrictB a b)
  obtain ⟨-, hnum, hmin, -, -⟩ := abelian2BGA_equiv_replicate_subgroup a b
  have hk₀ : 0 < C₀.toStabilizerCode.numLogicalQubits := by
    by_contra hk0
    have hz : C₀.toStabilizerCode.numLogicalQubits = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hz, mul_zero] at hnum
    omega
  let n' : ℕ := Fintype.card H
  let n : ℕ := Fintype.card G
  have hn'_pos : 0 < n' := Fintype.card_pos
  have hn_pos : 0 < n := Fintype.card_pos
  have hn'_le : n' ≤ n := by
    have hmul := Subgroup.card_mul_index H
    have hidx_pos : 0 < H.index := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero, Nat.card_eq_fintype_card] at hmul
      exact hn_pos.ne' hmul.symm
    calc n' = Nat.card H := (Nat.card_eq_fintype_card).symm
      _ ≤ Nat.card H * H.index := Nat.le_mul_of_pos_right _ hidx_pos
      _ = Nat.card G := hmul
      _ = n := Nat.card_eq_fintype_card
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hhpos : 0 < ZLattice.latticeHermite D := ZLattice.latticeHermite_pos hD
  have hsqrtH_pos : 0 < Real.sqrt (ZLattice.latticeHermite D) := Real.sqrt_pos.mpr hhpos
  have hexp_nonneg : (0 : ℝ) ≤ ((D : ℝ) - 1) / (D : ℝ) := by
    have h1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    exact div_nonneg (by linarith) hD_pos.le
  rw [hmin]
  by_cases hn' : 8 * Real.sqrt (ZLattice.latticeHermite D) ≤
      (n' : ℝ) ^ ((1 : ℝ) / (D : ℝ))
  · have hbt := bravyiTerhal_bound (D := D) (m := 2) hD (by decide)
      (kerPsiLattice a b) (kerPsiLattice_le_zLattice a b)
      C₀.toStabilizerCode (abelian2BGAQubitVertex a b)
      (fun q ↦ (latticeQuotientVertices_def _).symm ▸ abelian2BGAQubitVertex_mem a b q)
      (fun v hv ↦ by
        rw [latticeQuotientVertices_def] at hv
        rw [Set.ncard_def]
        exact (card_fiber_abelian2BGAQubitVertex a b hv).le)
      (abelian2BGAGen (restrictA a b) (restrictB a b))
      (stabilizer_abelian2BGACode_eq_closure (restrictA a b) (restrictB a b))
      (ρ := 1) zero_lt_one
      (fun g hg ↦ by
        obtain ⟨c, -, hball⟩ := (abelian2BGA_subgroup_geometrically_local a b).2.2 g hg
        exact ⟨c, hball⟩)
      (by rw [latticeQuotientVertices_def, natCard_kerPsiQuot a b]; simpa only [mul_one] using hn')
    rw [latticeQuotientVertices_def, natCard_kerPsiQuot a b] at hbt
    have hrpow_le : (n' : ℝ) ^ (((D : ℝ) - 1) / (D : ℝ)) ≤
        (n : ℝ) ^ (((D : ℝ) - 1) / (D : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg n') (by exact_mod_cast hn'_le) hexp_nonneg
    have hfac_nonneg : 0 ≤ (2 : ℝ) * Real.sqrt (ZLattice.latticeHermite D) *
        (Real.sqrt (D : ℝ) + 4) := by positivity
    calc (C₀.toStabilizerCode.minDist : ℝ)
        < (2 : ℝ) * Real.sqrt (ZLattice.latticeHermite D) *
            (Real.sqrt (D : ℝ) + 4 * 1) * (n' : ℝ) ^ (((D : ℝ) - 1) / (D : ℝ)) := hbt
      _ = (2 : ℝ) * Real.sqrt (ZLattice.latticeHermite D) *
            (Real.sqrt (D : ℝ) + 4) * (n' : ℝ) ^ (((D : ℝ) - 1) / (D : ℝ)) := by ring
      _ ≤ (2 : ℝ) * Real.sqrt (ZLattice.latticeHermite D) *
            (Real.sqrt (D : ℝ) + 4) * (n : ℝ) ^ (((D : ℝ) - 1) / (D : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow_le hfac_nonneg
  · have hn'_lt : (n' : ℝ) ^ ((1 : ℝ) / (D : ℝ)) < 8 * Real.sqrt (ZLattice.latticeHermite D) :=
      lt_of_not_ge hn'
    have hcs := C₀.minDist_le_min_rank_add_one hk₀
    have hrank_lt : C₀.hX.rank < n' := by
      have hsub := hk₀
      rw [CSSCode.numLogicalQubits_toStabilizerCode,
        ← rank_hX_eq_rank_hZ_abelian2BGA (restrictA a b) (restrictB a b),
        card_qubit_abelian2BGA] at hsub
      change 0 < 2 * n' - C₀.hX.rank - C₀.hX.rank at hsub
      omega
    have hdist_le_n' : (C₀.toStabilizerCode.minDist : ℝ) ≤ (n' : ℝ) := by
      exact_mod_cast hcs.trans (by omega : min C₀.hX.rank C₀.hZ.rank + 1 ≤ n')
    have hn'_real_pos : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr hn'_pos
    have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hn'_split : (n' : ℝ) = (n' : ℝ) ^ ((1 : ℝ) / (D : ℝ)) *
        (n' : ℝ) ^ (((D : ℝ) - 1) / (D : ℝ)) := by
      rw [← Real.rpow_add hn'_real_pos]
      have hsum : (1 : ℝ) / (D : ℝ) + ((D : ℝ) - 1) / (D : ℝ) = 1 := by
        field_simp [hD_pos.ne']
        ring
      rw [hsum, Real.rpow_one]
    have hrpow_pos : 0 < (n' : ℝ) ^ (((D : ℝ) - 1) / (D : ℝ)) :=
      Real.rpow_pos_of_pos hn'_real_pos _
    have hrpow_le : (n' : ℝ) ^ (((D : ℝ) - 1) / (D : ℝ)) ≤
        (n : ℝ) ^ (((D : ℝ) - 1) / (D : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg n') (by exact_mod_cast hn'_le) hexp_nonneg
    have hsqrtD_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
    have hrpow_n_pos : 0 < (n : ℝ) ^ (((D : ℝ) - 1) / (D : ℝ)) :=
      Real.rpow_pos_of_pos hn_real_pos _
    have h8_lt : 8 * Real.sqrt (ZLattice.latticeHermite D) <
        2 * Real.sqrt (ZLattice.latticeHermite D) * (Real.sqrt (D : ℝ) + 4) := by
      nlinarith [hsqrtH_pos, hsqrtD_pos]
    calc (C₀.toStabilizerCode.minDist : ℝ)
        ≤ (n' : ℝ) := hdist_le_n'
      _ = (n' : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * (n' : ℝ) ^ (((D : ℝ) - 1) / (D : ℝ)) := hn'_split
      _ < (8 * Real.sqrt (ZLattice.latticeHermite D)) *
            (n' : ℝ) ^ (((D : ℝ) - 1) / (D : ℝ)) :=
          mul_lt_mul_of_pos_right hn'_lt hrpow_pos
      _ ≤ (8 * Real.sqrt (ZLattice.latticeHermite D)) *
            (n : ℝ) ^ (((D : ℝ) - 1) / (D : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ < (2 * Real.sqrt (ZLattice.latticeHermite D) * (Real.sqrt (D : ℝ) + 4)) *
            (n : ℝ) ^ (((D : ℝ) - 1) / (D : ℝ)) :=
          mul_lt_mul_of_pos_right h8_lt hrpow_n_pos

/-- **Theorem 4.1 (strengthened)**: for any Abelian 2BGA code of
length `2 * |G|` with `a ≠ 0`, `b ≠ 0`, `0 < numLogicalQubits`, and generator row weight
`w = (supp a).card + (supp b).card`, letting `D = w - 2` (`2 ≤ D`), the minimum distance
satisfies `d < 2√(γ_D)(√D + 4)|G|^((D - 1)/D)` (unconditionally, without requiring the
superfluous threshold `|G|^(1/D) ≥ 8√(γ_D)`). -/
theorem abelian2BGA_minDist_lt {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {a b : G → ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0)
    (hk : 0 < (abelian2BGACode a b).toStabilizerCode.numLogicalQubits) :
    ((abelian2BGACode a b).toStabilizerCode.minDist : ℝ) <
      2 * Real.sqrt (ZLattice.latticeHermite ((supp a).card + (supp b).card - 2)) *
        (Real.sqrt (((supp a).card + (supp b).card - 2 : ℕ) : ℝ) + 4) *
        (Fintype.card G : ℝ) ^
          (((((supp a).card + (supp b).card - 2 : ℕ) : ℝ) - 1) /
            (((supp a).card + (supp b).card - 2 : ℕ) : ℝ)) := by
  obtain ⟨a', b', ha'1, hb'1, hca, hcb, ⟨e⟩⟩ := abelian2BGA_equiv_one_mem_supp ha hb
  have hD_eq : suppDim a' b' = (supp a).card + (supp b).card - 2 := by
    have hsum := card_supp_add_eq_suppDim_add_two ha'1 hb'1
    omega
  have hk' : 0 < (abelian2BGACode a' b').toStabilizerCode.numLogicalQubits := by
    rwa [← e.numLogicalQubits_eq]
  rw [e.minDist_eq, ← hD_eq]
  exact abelian2BGA_one_mem_supp_minDist_lt ha'1 hb'1 hk'

private lemma minDist_le_one_of_snd_zero {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (a : G → ZMod 2) (hk : 0 < (abelian2BGACode a 0).toStabilizerCode.numLogicalQubits) :
    (abelian2BGACode a 0).toStabilizerCode.minDist ≤ 1 := by
  let C := abelian2BGACode a 0
  let AT := (groupAlgMatrix a).transpose
  let elimR : (G → ZMod 2) →ₗ[ZMod 2] (G ⊕ G → ZMod 2) :=
    { toFun := Sum.elim 0
      map_add' := fun u v ↦ by ext q; rcases q with j | j <;> simp
      map_smul' := fun c u ↦ by ext q; rcases q with j | j <;> simp }
  have hinj : Function.Injective elimR := fun u v h ↦ funext fun j ↦
    congrFun h (Sum.inr j)
  have hmap_gen : AT.generatedBy.map elimR = C.hZ.generatedBy := by
    rw [Matrix.generatedBy_eq_span_rows, Matrix.generatedBy_eq_span_rows, Submodule.map_span]
    congr 1
    ext w
    simp only [Set.mem_image, Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨i, funext fun q ↦ ?_⟩
      rcases q with j | j <;> simp [elimR, C, AT]
    · rintro ⟨i, rfl⟩
      refine ⟨AT.row i, ⟨i, rfl⟩, funext fun q ↦ ?_⟩
      rcases q with j | j <;> simp [elimR, C, AT]
  have hrank_eq : AT.rank = C.hZ.rank := by
    rw [← Matrix.finrank_generatedBy, ← Matrix.finrank_generatedBy, ← hmap_gen]
    let eqv : AT.generatedBy ≃ₗ[ZMod 2] (AT.generatedBy.map elimR) :=
      { toFun := fun ⟨v, hv⟩ ↦ ⟨elimR v, Submodule.mem_map_of_mem hv⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨fun j ↦ w (Sum.inr j), by
          rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
          simpa [elimR] using hu⟩
        map_add' := fun _ _ ↦ Subtype.ext (by ext q; simp)
        map_smul' := fun _ _ ↦ Subtype.ext (by ext q; simp)
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext j; simp [elimR])
        right_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (by
          rcases Submodule.mem_map.mp hw with ⟨u, _, rfl⟩
          ext q; rcases q with j | j <;> simp [elimR]) }
    exact eqv.finrank_eq
  have hrank_lt : AT.rank < Fintype.card G := by
    have hsub : 0 < C.toStabilizerCode.numLogicalQubits := hk
    have hrx : C.hX.rank = C.hZ.rank := rank_hX_eq_rank_hZ_abelian2BGA a 0
    rw [CSSCode.numLogicalQubits_toStabilizerCode, ← hrx, card_qubit_abelian2BGA] at hsub
    rw [hrank_eq]
    omega
  have hlt_top : AT.generatedBy < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hfr := congrArg (fun S : Submodule (ZMod 2) (G → ZMod 2) ↦
      Module.finrank (ZMod 2) S) htop
    rw [Matrix.finrank_generatedBy, finrank_top, Module.finrank_fintype_fun_eq_card] at hfr
    omega
  have hex_single : ∃ g₀ : G, Pi.single g₀ (1 : ZMod 2) ∉ AT.generatedBy := by
    by_contra hall
    push Not at hall
    apply hlt_top.ne
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ g : G, v g • Pi.single g (1 : ZMod 2) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    exact AT.generatedBy.sum_mem fun g _ ↦ AT.generatedBy.smul_mem (v g) (hall g)
  obtain ⟨g₀, hg₀⟩ := hex_single
  let z : G ⊕ G → ZMod 2 := elimR (Pi.single g₀ (1 : ZMod 2))
  have hz_chk : C.hX *ᵥ z = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.zero_apply]
    have h1 : (∑ j : G, C.hX i (Sum.inl j) * z (Sum.inl j)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [z, elimR]
    have h2 : (∑ j : G, C.hX i (Sum.inr j) * z (Sum.inr j)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [C]
    rw [h1, h2, add_zero]
  have hz_not : z ∉ C.hZ.generatedBy := by
    intro hmem
    rw [← hmap_gen, Submodule.mem_map] at hmem
    obtain ⟨u, hu, hu_eq⟩ := hmem
    exact hg₀ (hinj hu_eq ▸ hu)
  have hz_wt : hammingNorm z = 1 := by
    have hfilter : (Finset.univ.filter fun q : G ⊕ G ↦ z q ≠ 0) = {Sum.inr g₀} := by
      ext q
      rcases q with j | j
      · simp [z, elimR]
      · by_cases hj : j = g₀ <;> simp [z, elimR, hj]
    simp only [hammingNorm, hfilter, Finset.card_singleton]
  have hdistX : C.distX ≤ 1 := by
    rw [CSSCode.distX_def]
    exact Nat.sInf_le ⟨z, hz_chk, hz_not, hz_wt⟩
  rw [C.minDist_toStabilizerCode hk]
  exact (min_le_left _ _).trans hdistX

/-- **Extended Theorem 4.1 for all weights `w ≥ 3`**: holds without requiring `a ≠ 0 ∧ b ≠ 0` or
`0 < numLogicalQubits`, covering single-block codes (`a = 0` or `b = 0`) and `k = 0`
(unconditionally, without the superfluous threshold `|G|^(1/D) ≥ 8√(γ_D)`). -/
theorem abelian2BGA_minDist_lt_of_weight_ge_three
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {a b : G → ZMod 2} (hw : 3 ≤ (supp a).card + (supp b).card) :
    ((abelian2BGACode a b).toStabilizerCode.minDist : ℝ) <
      2 * Real.sqrt (ZLattice.latticeHermite ((supp a).card + (supp b).card - 2)) *
        (Real.sqrt (((supp a).card + (supp b).card - 2 : ℕ) : ℝ) + 4) *
        (Fintype.card G : ℝ) ^
          (((((supp a).card + (supp b).card - 2 : ℕ) : ℝ) - 1) /
            (((supp a).card + (supp b).card - 2 : ℕ) : ℝ)) := by
  let D : ℕ := (supp a).card + (supp b).card - 2
  have hD : 0 < D := by omega
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hgamma_ge : 1 ≤ ZLattice.latticeHermite D := one_le_latticeHermite hD
  have hsqrtG_ge : 1 ≤ Real.sqrt (ZLattice.latticeHermite D) := by
    simpa using Real.sqrt_le_sqrt hgamma_ge
  have hsqrtD_ge : 1 ≤ Real.sqrt (D : ℝ) := by
    have h1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    simpa using Real.sqrt_le_sqrt h1
  have hn_ge1 : (1 : ℝ) ≤ (Fintype.card G : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := G))
  have hexp_nonneg : (0 : ℝ) ≤ ((D : ℝ) - 1) / (D : ℝ) := by
    have h1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    exact div_nonneg (by linarith) hD_pos.le
  have hrpow_ge1 : (1 : ℝ) ≤ (Fintype.card G : ℝ) ^ (((D : ℝ) - 1) / (D : ℝ)) :=
    Real.one_le_rpow hn_ge1 hexp_nonneg
  have hrhs_gt1 : (1 : ℝ) < 2 * Real.sqrt (ZLattice.latticeHermite D) *
      (Real.sqrt (D : ℝ) + 4) * (Fintype.card G : ℝ) ^ (((D : ℝ) - 1) / (D : ℝ)) := by
    have h1 : (10 : ℝ) ≤ 2 * Real.sqrt (ZLattice.latticeHermite D) * (Real.sqrt (D : ℝ) + 4) := by
      nlinarith
    nlinarith
  rcases Nat.eq_zero_or_pos (abelian2BGACode a b).toStabilizerCode.numLogicalQubits with hk0 | hk
  · rw [StabilizerCode.minDist_eq_zero_of_numLogicalQubits_eq_zero hk0]
    simpa only [CharP.cast_eq_zero] using zero_lt_one.trans hrhs_gt1
  · by_cases ha : a = 0
    · subst ha
      have heq : CSSCodeEquiv (abelian2BGACode (0 : G → ZMod 2) b) (abelian2BGACode b 0) :=
        CSSCodeEquiv.of_submatrix (Equiv.refl G) (Equiv.refl G) (Equiv.sumComm G G)
          (by ext i q; rcases q with j | j <;> simp)
          (by ext i q; rcases q with j | j <;> simp)
      have hk' : 0 < (abelian2BGACode b 0).toStabilizerCode.numLogicalQubits := by
        rwa [← heq.numLogicalQubits_eq]
      have hd1 : (abelian2BGACode (0 : G → ZMod 2) b).toStabilizerCode.minDist ≤ 1 := by
        rw [heq.minDist_eq]
        exact minDist_le_one_of_snd_zero b hk'
      have hd1_real : ((abelian2BGACode (0 : G → ZMod 2) b).toStabilizerCode.minDist : ℝ) ≤ 1 := by
        exact_mod_cast hd1
      exact hd1_real.trans_lt hrhs_gt1
    · by_cases hb : b = 0
      · subst hb
        have hd1_real : ((abelian2BGACode a 0).toStabilizerCode.minDist : ℝ) ≤ 1 := by
          exact_mod_cast minDist_le_one_of_snd_zero a hk
        exact hd1_real.trans_lt hrhs_gt1
      · exact abelian2BGA_minDist_lt ha hb hk

end QuantumUpperBound

/-! ### 3. Cross-group counterexample to Lemma 4.2 without the both-blocks-nonzero hypothesis -/

section Lemma42Errata

private lemma card_local_fiber_le_two_of_snd_zero
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (a : G → ZMod 2) (q₀ : G ⊕ G) :
    Nat.card {x : ZMod 2 × ZMod 2 //
      ∃ v ∈ (abelian2BGACode a 0).toStabilizerCode.symplecticSubspace, v q₀ = x} ≤ 2 := by
  let S : Set (ZMod 2 × ZMod 2) :=
    {x : ZMod 2 × ZMod 2 |
      ∃ v ∈ (abelian2BGACode a 0).toStabilizerCode.symplecticSubspace, v q₀ = x}
  rcases q₀ with g₀ | g₀
  · let T : Finset (ZMod 2 × ZMod 2) :=
      {((0 : ZMod 2), (0 : ZMod 2)), ((1 : ZMod 2), (0 : ZMod 2))}
    have hsub : S ⊆ (T : Set (ZMod 2 × ZMod 2)) := by
      rintro x ⟨v, hv, rfl⟩
      rw [CSSCode.mem_symplecticSubspace_toStabilizerCode_iff] at hv
      obtain ⟨c, hc⟩ := Matrix.mem_generatedBy_iff.mp hv.2
      have hsnd : (v (Sum.inl g₀)).2 = 0 := by
        have he := congrFun hc (Sum.inl g₀)
        rw [← he]
        simp [Matrix.vecMul, dotProduct]
      rcases zmod2_cases (v (Sum.inl g₀)).1 with hf | hf <;>
        simp [T, Prod.ext_iff, hf, hsnd]
    have hT : Nat.card T ≤ 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      exact (Finset.card_insert_le _ _).trans (by decide)
    exact (Nat.card_le_card_of_injective
      (fun x : S ↦ (⟨x.1, hsub x.2⟩ : T))
      (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))).trans hT
  · let T : Finset (ZMod 2 × ZMod 2) :=
      {((0 : ZMod 2), (0 : ZMod 2)), ((0 : ZMod 2), (1 : ZMod 2))}
    have hsub : S ⊆ (T : Set (ZMod 2 × ZMod 2)) := by
      rintro x ⟨v, hv, rfl⟩
      rw [CSSCode.mem_symplecticSubspace_toStabilizerCode_iff] at hv
      obtain ⟨c, hc⟩ := Matrix.mem_generatedBy_iff.mp hv.1
      have hfst : (v (Sum.inr g₀)).1 = 0 := by
        have he := congrFun hc (Sum.inr g₀)
        rw [← he]
        simp [Matrix.vecMul, dotProduct]
      rcases zmod2_cases (v (Sum.inr g₀)).2 with hs | hs <;>
        simp [T, Prod.ext_iff, hfst, hs]
    have hT : Nat.card T ≤ 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      exact (Finset.card_insert_le _ _).trans (by decide)
    exact (Nat.card_le_card_of_injective
      (fun x : S ↦ (⟨x.1, hsub x.2⟩ : T))
      (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))).trans hT

/-- **Cross-group disproof of literal Lemma 4.2**: the nontrivial Abelian 2BGA code on
`G = Multiplicative (ZMod 2)` with `a = 1`, `b = 0` (`k = 2`) is not locally Clifford (nor CSS)
equivalent to ANY Abelian 2BGA code with `a' 1 = 1` and `b' 1 = 1` over ANY finite abelian
group `G'`. -/
theorem lemma_4_2_disproof :
    let G₀ := Multiplicative (ZMod 2)
    let a₀ : G₀ → ZMod 2 := fun _ ↦ 1
    let b₀ : G₀ → ZMod 2 := 0
    a₀ ≠ 0 ∧
    (abelian2BGACode a₀ b₀).toStabilizerCode.numLogicalQubits = 2 ∧
    ∀ {G' : Type*} [CommGroup G'] [Fintype G'] [DecidableEq G']
      (a' b' : G' → ZMod 2), a' 1 = 1 → b' 1 = 1 →
      ¬ LocalCliffordStabilizerEquiv (abelian2BGACode a₀ b₀).toStabilizerCode
          (abelian2BGACode a' b').toStabilizerCode ∧
      ¬ Nonempty (CSSCodeEquiv (abelian2BGACode a₀ b₀) (abelian2BGACode a' b')) := by
  obtain ⟨ha₀, hk₀, -, -⟩ := lemma_4_2_counterexample
  refine ⟨ha₀, hk₀, ?_⟩
  intro G' _ _ _ a' b' ha'1 hb'1
  let G₀ := Multiplicative (ZMod 2)
  let a₀ : G₀ → ZMod 2 := fun _ ↦ 1
  let b₀ : G₀ → ZMod 2 := 0
  have hno_lc : ¬ LocalCliffordStabilizerEquiv (abelian2BGACode a₀ b₀).toStabilizerCode
      (abelian2BGACode a' b').toStabilizerCode := by
    rw [localCliffordStabilizerEquiv_iff]
    rintro ⟨π, σ, hmap⟩
    let q₀ : G₀ ⊕ G₀ := Sum.inl 1
    let q' : G' ⊕ G' := π q₀
    let g' : G' := match q' with | Sum.inl g => g | Sum.inr g => g
    let vx : G' ⊕ G' → ZMod 2 × ZMod 2 := fun q ↦ ((abelian2BGACode a' b').hX g' q, 0)
    let vz : G' ⊕ G' → ZMod 2 × ZMod 2 := fun q ↦ (0, (abelian2BGACode a' b').hZ g' q)
    have hvx_mem : vx ∈ (abelian2BGACode a' b').toStabilizerCode.symplecticSubspace := by
      rw [CSSCode.mem_symplecticSubspace_toStabilizerCode_iff]
      exact ⟨(abelian2BGACode a' b').hX.row_mem_generatedBy g',
        (abelian2BGACode a' b').hZ.generatedBy.zero_mem⟩
    have hvz_mem : vz ∈ (abelian2BGACode a' b').toStabilizerCode.symplecticSubspace := by
      rw [CSSCode.mem_symplecticSubspace_toStabilizerCode_iff]
      exact ⟨(abelian2BGACode a' b').hX.generatedBy.zero_mem,
        (abelian2BGACode a' b').hZ.row_mem_generatedBy g'⟩
    have hvx_q' : vx q' = (1, 0) := by
      rcases hq' : q' with g | g <;> simp [vx, g', hq', ha'1, hb'1]
    have hvz_q' : vz q' = (0, 1) := by
      rcases hq' : q' with g | g <;> simp [vz, g', hq', ha'1, hb'1]
    have hall : ∀ p : ZMod 2 × ZMod 2, ∃ w ∈
        (abelian2BGACode a' b').toStabilizerCode.symplecticSubspace, w q' = p := by
      rintro ⟨p1, p2⟩
      rcases zmod2_cases p1 with rfl | rfl <;> rcases zmod2_cases p2 with rfl | rfl
      · exact ⟨0, (abelian2BGACode a' b').toStabilizerCode.symplecticSubspace.zero_mem, rfl⟩
      · exact ⟨vz, hvz_mem, hvz_q'⟩
      · exact ⟨vx, hvx_mem, hvx_q'⟩
      · refine ⟨vx + vz,
          (abelian2BGACode a' b').toStabilizerCode.symplecticSubspace.add_mem hvx_mem hvz_mem, ?_⟩
        simp [hvx_q', hvz_q']
    let S₀ := {x : ZMod 2 × ZMod 2 | ∃ v ∈
      (abelian2BGACode a₀ b₀).toStabilizerCode.symplecticSubspace, v q₀ = x}
    have hle2 : Nat.card S₀ ≤ 2 := card_local_fiber_le_two_of_snd_zero a₀ q₀
    let f : (ZMod 2 × ZMod 2) → S₀ := fun p ↦ by
      classical
      let w := Classical.choose (hall p)
      have hw : w ∈ (abelian2BGACode a' b').toStabilizerCode.symplecticSubspace ∧ w q' = p :=
        Classical.choose_spec (hall p)
      let v : G₀ ⊕ G₀ → ZMod 2 × ZMod 2 := fun q ↦ (σ q).symm (w (π q))
      have hv_mem : v ∈ (abelian2BGACode a₀ b₀).toStabilizerCode.symplecticSubspace := by
        rw [hmap v]
        have heq : (fun q₂ ↦ σ (π.symm q₂) (v (π.symm q₂))) = w := by
          ext q₂ <;> simp [v]
        exact (by rw [heq]; exact hw.1)
      exact ⟨v q₀, v, hv_mem, rfl⟩
    have hfinj : Function.Injective f := by
      intro p₁ p₂ heq
      have hv := congrArg Subtype.val heq
      dsimp only [f] at hv
      have h1 := (Classical.choose_spec (hall p₁)).2
      have h2 := (Classical.choose_spec (hall p₂)).2
      have hsig := congrArg (σ q₀) hv
      simp only [AddEquiv.apply_symm_apply] at hsig
      change Classical.choose (hall p₁) (π q₀) = Classical.choose (hall p₂) (π q₀) at hsig
      rw [← h1, ← h2]
      exact hsig
    have hcard4 : 4 ≤ Nat.card S₀ := by
      have hc : Nat.card (ZMod 2 × ZMod 2) = 4 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]
      rw [← hc]
      exact Nat.card_le_card_of_injective f hfinj
    omega
  exact ⟨hno_lc, fun ⟨e⟩ ↦ hno_lc (LocalCliffordStabilizerEquiv.of_cssCodeEquiv e)⟩

end Lemma42Errata

/-! ### 4. Joint non-vacuity witness: Kitaev's $10 \times 10$ toric code -/

section KitaevToricWitness

/-- Cyclic $10 \times 10$ abelian group $\mathbb{Z}_{10} \times \mathbb{Z}_{10}$ for Kitaev's
toric code as an Abelian 2BGA code (Section 1.1). -/
abbrev ToricGroup := Multiplicative (ZMod 10 × ZMod 10)

/-- Group-algebra element $a = 1 + x$ along the first cycle of `ToricGroup`. -/
def toricA (g : ToricGroup) : ZMod 2 :=
  if g = 1 ∨ g = Multiplicative.ofAdd ((1, 0) : ZMod 10 × ZMod 10) then 1 else 0

/-- Group-algebra element $b = 1 + y$ along the second cycle of `ToricGroup`. -/
def toricB (g : ToricGroup) : ZMod 2 :=
  if g = 1 ∨ g = Multiplicative.ofAdd ((0, 1) : ZMod 10 × ZMod 10) then 1 else 0

/-- **Joint non-vacuity witness (Kitaev $10 \times 10$ toric code)**: satisfies all hypotheses of
Theorem 4.1 (`abelian2BGA_minDist_lt`) simultaneously (`a ≠ 0`, `b ≠ 0`, `0 < numLogicalQubits`,
`w = 4`, `D = 2`, and `100^(1/2) ≥ 8√γ₂`) and yields the explicit bound
`d < 2√γ₂(√2 + 4) · 10`. -/
theorem toricCode_joint_witness :
    let C := abelian2BGACode toricA toricB
    Fintype.card ToricGroup = 100 ∧
    toricA ≠ 0 ∧ toricB ≠ 0 ∧
    (supp toricA).card + (supp toricB).card = 4 ∧
    0 < C.toStabilizerCode.numLogicalQubits ∧
    8 * Real.sqrt (ZLattice.latticeHermite ((supp toricA).card + (supp toricB).card - 2)) ≤
      (Fintype.card ToricGroup : ℝ) ^
        ((1 : ℝ) / (((supp toricA).card + (supp toricB).card - 2 : ℕ) : ℝ)) ∧
    (C.toStabilizerCode.minDist : ℝ) <
      2 * Real.sqrt (ZLattice.latticeHermite 2) * (Real.sqrt 2 + 4) *
        (100 : ℝ) ^ ((1 : ℝ) / 2) := by
  let C := abelian2BGACode toricA toricB
  have hcard : Fintype.card ToricGroup = 100 := by
    rw [Fintype.card_congr (Multiplicative.toAdd (α := ZMod 10 × ZMod 10)),
      Fintype.card_prod, ZMod.card]
  have ha1 : toricA 1 = 1 := by simp [toricA]
  have hb1 : toricB 1 = 1 := by simp [toricB]
  have ha_ne : toricA ≠ 0 := fun h ↦ one_ne_zero (ha1.symm.trans (congrFun h 1))
  have hb_ne : toricB ≠ 0 := fun h ↦ one_ne_zero (hb1.symm.trans (congrFun h 1))
  let gx : ToricGroup := Multiplicative.ofAdd ((1, 0) : ZMod 10 × ZMod 10)
  let gy : ToricGroup := Multiplicative.ofAdd ((0, 1) : ZMod 10 × ZMod 10)
  have hgx_ne : gx ≠ 1 := by decide
  have hgy_ne : gy ≠ 1 := by decide
  have hsuppA : supp toricA = {1, gx} := by
    ext g
    simp only [mem_supp_iff, Finset.mem_insert, Finset.mem_singleton, toricA, gx]
    split_ifs with h <;> simp [h]
  have hsuppB : supp toricB = {1, gy} := by
    ext g
    simp only [mem_supp_iff, Finset.mem_insert, Finset.mem_singleton, toricB, gy]
    split_ifs with h <;> simp [h]
  have hwt : (supp toricA).card + (supp toricB).card = 4 := by
    rw [hsuppA, hsuppB, Finset.card_pair hgx_ne.symm, Finset.card_pair hgy_ne.symm]
  have hk_pos : 0 < C.toStabilizerCode.numLogicalQubits := by
    let z : ToricGroup ⊕ ToricGroup → ZMod 2 :=
      Sum.elim (fun g ↦ if (Multiplicative.toAdd g).2 = 0 then 1 else 0) 0
    have hz_chk : C.hX *ᵥ z = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.zero_apply, C,
        hX_abelian2BGACode_inl, hX_abelian2BGACode_inr, groupAlgMatrix_apply]
      have h2 : (∑ j : ToricGroup, toricB (i * j⁻¹) * z (Sum.inr j)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [z]
      rw [h2, add_zero]
      have hne_pair : i ≠ gx⁻¹ * i := by
        intro h
        have h1 : (1 : ToricGroup) = gx⁻¹ := by
          calc (1 : ToricGroup) = i * i⁻¹ := (mul_inv_cancel i).symm
            _ = (gx⁻¹ * i) * i⁻¹ := by nth_rw 1 [h]
            _ = gx⁻¹ := by rw [mul_assoc, mul_inv_cancel, mul_one]
        exact hgx_ne (inv_eq_one.mp h1.symm)
      have hsub : (∑ j : ToricGroup, toricA (i * j⁻¹) * z (Sum.inl j)) =
          ∑ j ∈ ({i, gx⁻¹ * i} : Finset ToricGroup), toricA (i * j⁻¹) * z (Sum.inl j) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hzero : toricA (i * j⁻¹) = 0 := by
          simp only [toricA, ite_eq_right_iff, one_ne_zero, imp_false, not_or]
          refine ⟨fun h1 ↦ hj.1 (eq_of_mul_inv_eq_one h1).symm, fun h2 ↦ hj.2 ?_⟩
          have h3 : i * gx⁻¹ = j := by
            calc i * gx⁻¹ = i * (Multiplicative.ofAdd ((1, 0) : ZMod 10 × ZMod 10))⁻¹ := rfl
              _ = i * (i * j⁻¹)⁻¹ := by rw [← h2]
              _ = j := by rw [_root_.mul_inv_rev, inv_inv, mul_comm j i⁻¹, ← mul_assoc,
                  mul_inv_cancel, one_mul]
          rw [← h3, mul_comm]
        rw [hzero, zero_mul]
      have hpair : ∑ j ∈ ({i, gx⁻¹ * i} : Finset ToricGroup), toricA (i * j⁻¹) * z (Sum.inl j) =
          toricA 1 * z (Sum.inl i) + toricA gx * z (Sum.inl (gx⁻¹ * i)) := by
        rw [Finset.sum_pair hne_pair, mul_inv_cancel, _root_.mul_inv_rev, inv_inv,
          ← mul_assoc, mul_inv_cancel, one_mul]
      have h1 : (∑ j : ToricGroup, toricA (i * j⁻¹) * z (Sum.inl j)) =
          toricA 1 * z (Sum.inl i) + toricA gx * z (Sum.inl (gx⁻¹ * i)) := hsub.trans hpair
      rw [h1, ha1, one_mul, show toricA gx = 1 by simp [toricA, gx], one_mul]
      have hy_eq : (Multiplicative.toAdd (gx⁻¹ * i)).2 = (Multiplicative.toAdd i).2 := by
        rw [toAdd_mul, toAdd_inv]
        simp [gx]
      by_cases hy0 : (Multiplicative.toAdd i).2 = 0
      · have hy1 : (Multiplicative.toAdd (gx⁻¹ * i)).2 = 0 := hy_eq.trans hy0
        simp only [z, Sum.elim_inl, hy0, hy1, ↓reduceIte]
        exact zmod2_add_self 1
      · have hy1 : (Multiplicative.toAdd (gx⁻¹ * i)).2 ≠ 0 := hy_eq ▸ hy0
        simp only [z, Sum.elim_inl, hy0, hy1, ↓reduceIte, add_zero]
    let Φ : (ToricGroup ⊕ ToricGroup → ZMod 2) →+ ZMod 2 :=
      { toFun := fun v ↦ ∑ y : ZMod 10, v (Sum.inl (Multiplicative.ofAdd (0, y)))
        map_zero' := by simp
        map_add' := fun u v ↦ by simp [Finset.sum_add_distrib] }
    have hΦ_z : Φ z = 1 := by
      change (∑ y : ZMod 10, z (Sum.inl (Multiplicative.ofAdd (0, y)))) = 1
      rw [Finset.sum_eq_single (0 : ZMod 10)]
      · simp [z]
      · intro y _ hy; simp [z, hy]
      · intro h; exact (h (mem_univ _)).elim
    have hΦ_row : ∀ r : ToricGroup, Φ (C.hZ.row r) = 0 := fun r ↦ by
      change (∑ y : ZMod 10, C.hZ.row r (Sum.inl (Multiplicative.ofAdd (0, y)))) = 0
      simp only [Matrix.row_apply, C, hZ_abelian2BGACode_inl, groupAlgMatrix_apply]
      let p := Multiplicative.toAdd r
      have hr_eq : r = Multiplicative.ofAdd p := rfl
      by_cases hpx : p.1 = 0
      · have hset : (∑ y : ZMod 10, toricB (Multiplicative.ofAdd (0, y) * r⁻¹)) =
            toricB 1 + toricB gy := by
          have h10 : p.2 ≠ p.2 + 1 := by
            intro h; have h0 : (0 : ZMod 10) = 1 := by linear_combination h
            revert h0; decide
          have heq : ∀ y : ZMod 10,
              Multiplicative.ofAdd (0, y) * r⁻¹ =
                Multiplicative.ofAdd ((0, y - p.2) : ZMod 10 × ZMod 10) := fun y ↦ by
            apply Multiplicative.toAdd.injective
            rw [hr_eq, toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd]
            ext
            · change 0 + -p.1 = 0
              rw [hpx, neg_zero, add_zero]
            · change y + -p.2 = y - p.2
              rw [sub_eq_add_neg]
          simp_rw [heq]
          have hsub : Finset.sum Finset.univ
              (fun y : ZMod 10 ↦ toricB (Multiplicative.ofAdd (0, y - p.2))) =
              Finset.sum {p.2, p.2 + 1}
                (fun y : ZMod 10 ↦ toricB (Multiplicative.ofAdd (0, y - p.2))) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
            simp only [toricB, ite_eq_right_iff, one_ne_zero, imp_false, not_or]
            refine ⟨fun h ↦ hy.1 ?_, fun h ↦ hy.2 ?_⟩
            · have h2 := congrArg Prod.snd (congrArg Multiplicative.toAdd h)
              change y - p.2 = 0 at h2; linear_combination h2
            · have h2 := congrArg Prod.snd (congrArg Multiplicative.toAdd h)
              change y - p.2 = 1 at h2; linear_combination h2
          rw [hsub, Finset.sum_pair h10, sub_self, add_sub_cancel_left]
          rfl
        rw [hset, hb1, show toricB gy = 1 by simp [toricB, gy]]
        decide
      · refine Finset.sum_eq_zero fun y _ ↦ ?_
        simp only [toricB, ite_eq_right_iff, one_ne_zero, imp_false, not_or]
        refine ⟨fun h ↦ hpx ?_, fun h ↦ hpx ?_⟩
        · have h1 := congrArg Prod.fst (congrArg Multiplicative.toAdd h)
          rw [hr_eq, toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd, toAdd_one] at h1
          change 0 + -p.1 = 0 at h1; linear_combination -h1
        · have h1 := congrArg Prod.fst (congrArg Multiplicative.toAdd h)
          rw [hr_eq, toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd] at h1
          change 0 + -p.1 = 0 at h1; linear_combination -h1
    have hz_not : z ∉ C.hZ.generatedBy := by
      intro hz_mem
      rw [Matrix.generatedBy_eq_span_rows] at hz_mem
      have hΦ0 : Φ z = 0 := Submodule.span_induction (fun _ ⟨r, hr⟩ ↦ hr ▸ hΦ_row r)
        (map_zero Φ) (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
        (fun c x _ hx ↦ by rcases zmod2_cases c with rfl | rfl <;> simp [hx])
        hz_mem
      exact one_ne_zero (hΦ_z.symm.trans hΦ0)
    have hlt : C.hZ.generatedBy < C.hX.checkedBy :=
      lt_of_le_of_ne (Matrix.generatedBy_le_checkedBy_iff.mpr C.orth) fun heq ↦
        hz_not (heq ▸ Matrix.mem_checkedBy_iff.mpr hz_chk)
    have hfin_lt : Module.finrank (ZMod 2) C.hZ.generatedBy <
        Module.finrank (ZMod 2) C.hX.checkedBy :=
      Submodule.finrank_lt_finrank_of_lt hlt
    rw [Matrix.finrank_generatedBy, Matrix.finrank_checkedBy] at hfin_lt
    rw [CSSCode.numLogicalQubits_toStabilizerCode]
    omega
  have hhermite_le : ZLattice.latticeHermite 2 ≤ 3 / 2 := by
    have h := ZLattice.latticeHermite_le_one_add_div_four 2
    linarith
  have hcond : 8 * Real.sqrt (ZLattice.latticeHermite 2) ≤
      (Fintype.card ToricGroup : ℝ) ^ ((1 : ℝ) / 2) := by
    have hsq : (8 * Real.sqrt (ZLattice.latticeHermite 2)) ^ 2 ≤ 10 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (ZLattice.latticeHermite_pos (by decide)).le]
      linarith
    have hle10 : 8 * Real.sqrt (ZLattice.latticeHermite 2) ≤ 10 :=
      le_of_sq_le_sq hsq (by norm_num)
    have hrpow : (Fintype.card ToricGroup : ℝ) ^ ((1 : ℝ) / 2) = 10 := by
      rw [hcard, ← Real.sqrt_eq_rpow, Nat.cast_ofNat, show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    linarith
  have hD2 : (supp toricA).card + (supp toricB).card - 2 = 2 := by omega
  have hcond' :
      8 * Real.sqrt (ZLattice.latticeHermite ((supp toricA).card + (supp toricB).card - 2)) ≤
        (Fintype.card ToricGroup : ℝ) ^
          ((1 : ℝ) / (((supp toricA).card + (supp toricB).card - 2 : ℕ) : ℝ)) := by
    rw [hD2]
    exact hcond
  have hbound := abelian2BGA_minDist_lt ha_ne hb_ne hk_pos
  have hbound' : (C.toStabilizerCode.minDist : ℝ) <
      2 * Real.sqrt (ZLattice.latticeHermite 2) * (Real.sqrt 2 + 4) *
        (100 : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [hD2, hcard] at hbound
    simpa only [Nat.cast_ofNat, show ((2 : ℝ) - 1) / 2 = (1 : ℝ) / 2 by norm_num] using hbound
  exact ⟨hcard, ha_ne, hb_ne, hwt, hk_pos, hcond', hbound'⟩

end KitaevToricWitness

end Papers.arxiv_2502_04995
