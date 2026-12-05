module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Arnault, Philippe Gaborit, Nicolas
   Saussay, "On the Generalization of Kitaev Codes as Generalized Bicycle Codes",
   arXiv:2504.18360 (v1), https://arxiv.org/abs/2504.18360. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18360.Application

/-!
# Exact Parameters of Regular and Optimized Kitaev Codes as Generalized Bicycle Codes

This module formalizes the two infinite Kitaev code families in Section IV (`main.tex` lines
678–682) of François Arnault, Philippe Gaborit, and Nicolas Saussay, *On the Generalization of
Kitaev Codes as Generalized Bicycle Codes* (`arXiv:2504.18360v1`):

1. **Regular Kitaev toric codes** (`main.tex` line 679):
   for every $m \ge 1$, the Generalized Bicycle code $GB(1 + x, 1 + x^m, m^2)$ has exact quantum
   code parameters $[|2m^2, 2, m|]$ (`regularKitaev_parameters`, via
   `shortestVector_gbEuclideanLattice_sq`, `le_regularKitaev_minDistance`, and
   `regularKitaev_minDistance_le`).
2. **Optimized Kitaev codes** (`main.tex` line 681):
   for every $t \ge 0$ with $d = 2t + 1$ and $n = (d^2 + 1)/2 = 2t^2 + 2t + 1$, the Generalized
   Bicycle code
   $$GB(1 + x^{2t^2 + 1}, x + x^{2t^2}, 2t^2 + 2t + 1)$$
   is permutation-equivalent to $GB(1 + x, 1 + x^{2t + 1}, 2t^2 + 2t + 1)$
   (`optimizedKitaevCode_permEquiv_stdGBCode`) and has exact quantum code parameters
   $[|d^2 + 1, 2, d|]$ (`optimizedKitaevCode_parameters`).

## Source correspondence

* Regular Kitaev toric codes (`main.tex` line 679) ↔ `shortestVector_gbEuclideanLattice_sq`,
  `regularKitaev_minDistance`, `regularKitaev_parameters`.
* Optimized Kitaev codes (`main.tex` line 681) ↔ `optimizedKitaevHalfLength`,
  `two_mul_optimizedKitaevHalfLength`, `optimizedKitaevHalfLength_dvd_one_add_sq`,
  `optimizedKitaevCode`, `optimizedKitaevCode_permEquiv_stdGBCode`,
  `optimizedKitaevCode_minDistance`, `optimizedKitaevCode_parameters`.
-/

public section

namespace Papers.arxiv_2504_18360

open Matrix Polynomial InformationTheory
open PaperLib

/-! ### Section 1: Orthogonality Helper Between `zStabilizer` and `zCode` -/

private theorem dotProduct_eq_zero_of_mem_zStabilizer_of_mem_zCode
    {mX mZ ι : Type*} [Fintype mX] [Fintype mZ] [Fintype ι]
    {Q : CSSCode (ZMod 2) mX mZ ι} {v z : ι → ZMod 2}
    (hv : v ∈ Q.zStabilizer) (hz : z ∈ Q.zCode) :
    dotProduct v z = 0 := by
  obtain ⟨u, rfl⟩ := Q.mem_zStabilizer_iff.mp hv
  have hhz : Q.hZ *ᵥ z = 0 := Q.mem_zCode_iff.mp hz
  rw [← dotProduct_mulVec, hhz, dotProduct_zero]

/-! ### Section 2: Regular Kitaev Toric Codes `[|2m², 2, m|]` (`main.tex` line 679) -/

/-- The lattice vector `(0, m)` belongs to the regular Kitaev lattice `gbLattice (m ^ 2) m`
(`main.tex` line 679). -/
theorem zero_natCast_mem_gbLattice_sq (m : ℕ) :
    ((0 : ℤ), (m : ℤ)) ∈ gbLattice (m ^ 2) (m : ℤ) := by
  rw [mem_gbLattice_iff_dvd]
  exact ⟨1, by push_cast; ring⟩

/-- Every non-zero vector `p` in the regular Kitaev lattice `gbLattice (m ^ 2) m` has squared
Euclidean norm at least `m ^ 2` (`main.tex` line 679). -/
theorem sq_le_euclidNormSq_of_mem_gbLattice_sq {m : ℕ} (hm : 1 ≤ m) {p : ℤ × ℤ}
    (hp : p ∈ gbLattice (m ^ 2) (m : ℤ)) (hne : p ≠ 0) :
    m ^ 2 ≤ euclidNormSq p := by
  obtain ⟨u, v, rfl⟩ := (mem_gbLattice_iff_exists_basis (m ^ 2) (m : ℤ) p).mp hp
  have h1 : ((m ^ 2 : ℕ) : ℤ) * u - (m : ℤ) * v = (m : ℤ) * ((m : ℤ) * u - v) := by
    push_cast; ring
  by_cases hfst : ((m ^ 2 : ℕ) : ℤ) * u - (m : ℤ) * v = 0
  · have hm0 : (m : ℤ) ≠ 0 := by omega
    have huv : (m : ℤ) * u - v = 0 := by
      rw [h1, mul_eq_zero] at hfst
      exact hfst.resolve_left hm0
    have hv : v = (m : ℤ) * u := by linarith
    have hvne : v ≠ 0 := fun hv0 ↦ hne (Prod.ext hfst hv0)
    have hune : u ≠ 0 := fun hu0 ↦ hvne (by simp [hv, hu0])
    have hu_pos : 1 ≤ u.natAbs := Int.natAbs_pos.mpr hune
    have hv_abs : m ≤ v.natAbs := by
      rw [hv, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right m hu_pos
    calc
      m ^ 2 ≤ v.natAbs ^ 2 := Nat.pow_le_pow_left hv_abs 2
      _ ≤ (((m ^ 2 : ℕ) : ℤ) * u - (m : ℤ) * v).natAbs ^ 2 + v.natAbs ^ 2 := Nat.le_add_left _ _
      _ = euclidNormSq (((m ^ 2 : ℕ) : ℤ) * u - (m : ℤ) * v, v) := (euclidNormSq_mk _ _).symm
  · have hwne : (m : ℤ) * u - v ≠ 0 := fun hw0 ↦ hfst (by rw [h1, hw0, mul_zero])
    have hw_pos : 1 ≤ ((m : ℤ) * u - v).natAbs := Int.natAbs_pos.mpr hwne
    have hfst_abs : m ≤ (((m ^ 2 : ℕ) : ℤ) * u - (m : ℤ) * v).natAbs := by
      rw [h1, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right m hw_pos
    calc
      m ^ 2 ≤ (((m ^ 2 : ℕ) : ℤ) * u - (m : ℤ) * v).natAbs ^ 2 := Nat.pow_le_pow_left hfst_abs 2
      _ ≤ (((m ^ 2 : ℕ) : ℤ) * u - (m : ℤ) * v).natAbs ^ 2 + v.natAbs ^ 2 := Nat.le_add_right _ _
      _ = euclidNormSq (((m ^ 2 : ℕ) : ℤ) * u - (m : ℤ) * v, v) := (euclidNormSq_mk _ _).symm

/-- For `1 ≤ m`, the shortest non-zero vector norm
`EuclideanLattice.shortestVector (gbEuclideanLattice (m ^ 2) m)` of the regular Kitaev toric
code lattice is `m` (`main.tex` line 679). -/
@[simp]
theorem shortestVector_gbEuclideanLattice_sq {m : ℕ} (hm : 1 ≤ m) :
    EuclideanLattice.shortestVector (gbEuclideanLattice (m ^ 2) (m : ℤ)) = (m : ℝ) := by
  have : NeZero (m ^ 2) := ⟨pow_ne_zero 2 (by omega)⟩
  apply le_antisymm
  · have hne : ((0 : ℤ), (m : ℤ)) ≠ 0 := by
      intro h; have h2 : (m : ℤ) = 0 := congrArg Prod.snd h; omega
    have hle := shortestVector_gbEuclideanLattice_le (zero_natCast_mem_gbLattice_sq m) hne
    rw [norm_z2ToEuclidean] at hle
    simpa [Real.sqrt_sq (Nat.cast_nonneg m)] using hle
  · have hge := sqrt_le_shortestVector_gbEuclideanLattice_of_forall_le_sq
      (n := m ^ 2) (α := (m : ℤ)) (m := m ^ 2)
      (fun _ hp hne ↦ sq_le_euclidNormSq_of_mem_gbLattice_sq hm hp hne)
    simpa [Real.sqrt_sq (Nat.cast_nonneg m)] using hge

/-- Lower bound `m ≤ (stdGBCode (m ^ 2) m).minDistance` for every `m ≥ 1` (`main.tex` line 679). -/
theorem le_regularKitaev_minDistance {m : ℕ} [NeZero (m ^ 2)] (hm : 1 ≤ m) :
    m ≤ (stdGBCode (m ^ 2) m).minDistance := by
  by_cases hm1 : m = 1
  · subst hm1
    exact (stdGBCode (1 ^ 2) 1).minDistance_pos (by rw [stdGBCode_logicalDim]; omega)
  · have hm2 : 2 ≤ m := by omega
    have hlt : m < m ^ 2 := by nlinarith
    have h1 : 1 < m ^ 2 := by nlinarith
    have hle := shortestVector_le_stdGBCode_minDistance_of_lt h1 hm hlt
    rw [shortestVector_gbEuclideanLattice_sq hm] at hle
    exact_mod_cast hle

private def singleZMod2 (n : ℕ) (a : ZMod n) : ZMod n → ZMod 2 :=
  Pi.single (M := fun _ ↦ ZMod 2) a 1

private def regularKitaevLogicalWord (m : ℕ) : GBEdge (m ^ 2) → ZMod 2 :=
  Sum.elim (fun _ ↦ 0)
    (fun k ↦ if ZMod.castHom (dvd_pow_self m (by decide : 2 ≠ 0)) (ZMod m) k = 0 then 1 else 0)

private theorem regularKitaevLogicalWord_mem_xCode {m : ℕ} [NeZero (m ^ 2)] :
    regularKitaevLogicalWord m ∈ (stdGBCode (m ^ 2) m).xCode := by
  rw [CSSCode.mem_xCode_iff, stdGBCode_def, gbCode_hX, gbHX_mulVec]
  ext i
  have h1 : (circulantMatrix (m ^ 2) (1 + X) *ᵥ
      (regularKitaevLogicalWord m ∘ Sum.inl)) i = 0 := by
    have h := circulantMatrix_one_add_X_pow_mulVec (m ^ 2) 1 (fun _ : ZMod (m ^ 2) ↦ (0 : ZMod 2)) i
    simpa [regularKitaevLogicalWord] using h
  have h2 : (circulantMatrix (m ^ 2) (1 + X ^ m) *ᵥ
      (regularKitaevLogicalWord m ∘ Sum.inr)) i = 0 := by
    rw [circulantMatrix_one_add_X_pow_mulVec]
    set π := ZMod.castHom (dvd_pow_self m (by decide : 2 ≠ 0)) (ZMod m)
    have hshift : π (i - (m : ZMod (m ^ 2))) = π i := by
      rw [map_sub, map_natCast, ZMod.natCast_self, sub_zero]
    change (if π i = 0 then (1 : ZMod 2) else 0) +
        (if π (i - (m : ZMod (m ^ 2))) = 0 then 1 else 0) = 0
    rw [hshift, CharTwo.add_self_eq_zero]
  change (circulantMatrix (m ^ 2) (1 + X) *ᵥ (regularKitaevLogicalWord m ∘ Sum.inl)) i +
      (circulantMatrix (m ^ 2) (1 + X ^ m) *ᵥ (regularKitaevLogicalWord m ∘ Sum.inr)) i = 0
  rw [h1, h2, add_zero]

private theorem regularKitaevLogicalWord_notMem_zStabilizer {m : ℕ} [NeZero (m ^ 2)] (hm : 1 ≤ m) :
    regularKitaevLogicalWord m ∉ (stdGBCode (m ^ 2) m).zStabilizer := by
  have : NeZero m := ⟨by omega⟩
  let zL : ZMod (m ^ 2) → ZMod 2 := singleZMod2 (m ^ 2) 0
  let zR : ZMod (m ^ 2) → ZMod 2 :=
    ∑ j : Fin m, singleZMod2 (m ^ 2) (-(j.1 : ZMod (m ^ 2)))
  let z : GBEdge (m ^ 2) → ZMod 2 := Sum.elim zL zR
  have hz_mem : z ∈ (stdGBCode (m ^ 2) m).zCode := by
    rw [CSSCode.mem_zCode_iff, stdGBCode_def, gbCode_hZ, gbHZ_mulVec]
    ext i
    have hL : ((circulantMatrix (m ^ 2) (1 + X ^ m)).transpose *ᵥ zL) i =
        singleZMod2 (m ^ 2) 0 i + singleZMod2 (m ^ 2) (-(m : ZMod (m ^ 2))) i := by
      rw [circulantMatrix_one_add_X_pow_transpose_mulVec]
      simp only [zL, singleZMod2, Pi.single_apply, add_eq_zero_iff_eq_neg]
    have hR : ((circulantMatrix (m ^ 2) (1 + X)).transpose *ᵥ zR) i =
        singleZMod2 (m ^ 2) 0 i + singleZMod2 (m ^ 2) (-(m : ZMod (m ^ 2))) i := by
      have h1 := circulantMatrix_one_add_X_pow_transpose_mulVec (m ^ 2) 1 zR i
      rw [pow_one, Nat.cast_one] at h1
      rw [h1]
      have hsum : ∀ k : ℕ,
          (∑ j ∈ Finset.range k,
            (singleZMod2 (m ^ 2) (-(j : ZMod (m ^ 2))) i +
              singleZMod2 (m ^ 2) (-(j : ZMod (m ^ 2))) (i + 1))) =
          singleZMod2 (m ^ 2) 0 i + singleZMod2 (m ^ 2) (-(k : ZMod (m ^ 2))) i := by
        intro k
        induction k with
        | zero => simp [CharTwo.add_self_eq_zero]
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          have hstep : singleZMod2 (m ^ 2) (-(k : ZMod (m ^ 2))) (i + 1) =
              singleZMod2 (m ^ 2) (-((k + 1 : ℕ) : ZMod (m ^ 2))) i := by
            simp only [singleZMod2, Pi.single_apply, Nat.cast_add, Nat.cast_one]
            congr 1
            exact propext ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
          rw [hstep]
          have hc : singleZMod2 (m ^ 2) (-(k : ZMod (m ^ 2))) i +
              singleZMod2 (m ^ 2) (-(k : ZMod (m ^ 2))) i = 0 :=
            CharTwo.add_self_eq_zero _
          linear_combination hc
      have hzR_range : zR i + zR (i + 1) =
          ∑ j ∈ Finset.range m,
            (singleZMod2 (m ^ 2) (-(j : ZMod (m ^ 2))) i +
              singleZMod2 (m ^ 2) (-(j : ZMod (m ^ 2))) (i + 1)) := by
        simp only [zR, Finset.sum_apply, ← Finset.sum_add_distrib]
        exact Fin.sum_univ_eq_sum_range
          (fun j ↦ singleZMod2 (m ^ 2) (-(j : ZMod (m ^ 2))) i +
            singleZMod2 (m ^ 2) (-(j : ZMod (m ^ 2))) (i + 1)) m
      rw [hzR_range, hsum m]
    change ((circulantMatrix (m ^ 2) (1 + X ^ m)).transpose *ᵥ zL) i +
        ((circulantMatrix (m ^ 2) (1 + X)).transpose *ᵥ zR) i = 0
    rw [hL, hR, CharTwo.add_self_eq_zero]
  intro hstab
  have hdot0 := dotProduct_eq_zero_of_mem_zStabilizer_of_mem_zCode hstab hz_mem
  have hdot1 : dotProduct (regularKitaevLogicalWord m) z = 1 := by
    rw [dotProduct, Fintype.sum_sum_type]
    have hL0 : ∑ k : ZMod (m ^ 2), regularKitaevLogicalWord m (Sum.inl k) * z (Sum.inl k) = 0 := by
      simp [regularKitaevLogicalWord]
    rw [hL0, zero_add]
    have hR : ∑ k : ZMod (m ^ 2), regularKitaevLogicalWord m (Sum.inr k) * z (Sum.inr k) =
        ∑ j : Fin m, regularKitaevLogicalWord m (Sum.inr (-(j.1 : ZMod (m ^ 2)))) := by
      simp only [z, Sum.elim_inr, zR, singleZMod2, Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Pi.single_apply]
    rw [hR]
    set π := ZMod.castHom (dvd_pow_self m (by decide : 2 ≠ 0)) (ZMod m)
    have hterm : ∀ j : Fin m,
        regularKitaevLogicalWord m (Sum.inr (-(j.1 : ZMod (m ^ 2)))) =
          if j = ⟨0, hm⟩ then 1 else 0 := by
      intro j
      change (if π (-(j.1 : ZMod (m ^ 2))) = 0 then (1 : ZMod 2) else 0) =
        if j = ⟨0, hm⟩ then 1 else 0
      have hπ : π (-(j.1 : ZMod (m ^ 2))) = 0 ↔ j = ⟨0, hm⟩ := by
        rw [map_neg, map_natCast, neg_eq_zero, ZMod.natCast_eq_zero_iff]
        constructor
        · intro hdvd
          apply Fin.ext
          by_contra hjne
          exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hjne) hdvd) (not_le.mpr j.2)
        · rintro rfl; simp
      simp only [hπ]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' (Finset.univ : Finset (Fin m)) (⟨0, hm⟩ : Fin m) (fun _ ↦ (1 : ZMod 2))]
    simp
  exact one_ne_zero (hdot1.symm.trans hdot0)

private theorem hammingNorm_regularKitaevLogicalWord {m : ℕ} [NeZero (m ^ 2)] (hm : 1 ≤ m) :
    hammingNorm (regularKitaevLogicalWord m) = m := by
  have : NeZero m := ⟨by omega⟩
  rw [hammingNorm]
  set π := ZMod.castHom (dvd_pow_self m (by decide : 2 ≠ 0)) (ZMod m)
  have hcard : (Finset.univ.filter fun e : GBEdge (m ^ 2) ↦
      regularKitaevLogicalWord m e ≠ 0).card =
      (Finset.univ.filter fun k : ZMod (m ^ 2) ↦ π k = 0).card := by
    refine Finset.card_bij (fun e _ ↦ match e with | Sum.inl k => k | Sum.inr k => k)
      (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_) (fun k hk ↦ ?_)
    · rcases e with k | k
      · exact False.elim ((Finset.mem_filter.mp he).2 rfl)
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ k, ?_⟩
        have he' : (if π k = 0 then (1 : ZMod 2) else 0) ≠ 0 := (Finset.mem_filter.mp he).2
        by_contra hne
        simp [hne] at he'
    · rcases e₁ with k₁ | k₁ <;> rcases e₂ with k₂ | k₂
      · exact False.elim ((Finset.mem_filter.mp he₁).2 rfl)
      · exact False.elim ((Finset.mem_filter.mp he₁).2 rfl)
      · exact False.elim ((Finset.mem_filter.mp he₂).2 rfl)
      · exact congrArg Sum.inr heq
    · refine ⟨Sum.inr k, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change (if π k = 0 then (1 : ZMod 2) else 0) ≠ 0
      simp [(Finset.mem_filter.mp hk).2]
  rw [hcard]
  have hbij : (Finset.univ.filter fun k : ZMod (m ^ 2) ↦ π k = 0).card =
      (Finset.univ : Finset (Fin m)).card := by
    refine Finset.card_bij (fun k _ ↦ ⟨k.val / m, ?_⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_) (fun j _ ↦ ?_)
    · exact Nat.div_lt_of_lt_mul (by simpa [sq] using ZMod.val_lt k)
    · have h1 : m ∣ k₁.val := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁
        have h' : (k₁.val : ZMod m) = 0 := by
          simpa [π, ZMod.natCast_zmod_val] using hk₁
        exact (ZMod.natCast_eq_zero_iff _ _).mp h'
      have h2 : m ∣ k₂.val := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₂
        have h' : (k₂.val : ZMod m) = 0 := by
          simpa [π, ZMod.natCast_zmod_val] using hk₂
        exact (ZMod.natCast_eq_zero_iff _ _).mp h'
      have hdiv : k₁.val / m = k₂.val / m := congrArg Fin.val heq
      have hval : k₁.val = k₂.val := by
        rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, hdiv]
      exact ZMod.val_injective (m ^ 2) hval
    · refine ⟨((j.1 * m : ℕ) : ZMod (m ^ 2)), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero]
      · apply Fin.ext
        have hlt : j.1 * m < m ^ 2 := by
          rw [sq]
          exact Nat.mul_lt_mul_of_pos_right j.2 hm
        change ((j.1 * m : ℕ) : ZMod (m ^ 2)).val / m = j.1
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ hm]
  rw [hbij, Finset.card_fin]

/-- Upper bound `(stdGBCode (m ^ 2) m).minDistance ≤ m` for every `m ≥ 1` (`main.tex` line 679). -/
theorem regularKitaev_minDistance_le {m : ℕ} [NeZero (m ^ 2)] (hm : 1 ≤ m) :
    (stdGBCode (m ^ 2) m).minDistance ≤ m := by
  have hmem : regularKitaevLogicalWord m ∈ (stdGBCode (m ^ 2) m).nontrivialLogicalSet :=
    (stdGBCode (m ^ 2) m).mem_nontrivialLogicalSet_iff.mpr
      (Or.inr ((stdGBCode (m ^ 2) m).mem_nontrivialZLogicalSet_iff.mpr
        ⟨regularKitaevLogicalWord_mem_xCode, regularKitaevLogicalWord_notMem_zStabilizer hm⟩))
  exact ((stdGBCode (m ^ 2) m).minDistance_le hmem).trans_eq
    (hammingNorm_regularKitaevLogicalWord hm)

/-- Exact minimum distance of the regular Kitaev toric code `GB(1 + x, 1 + x^m, m^2)` for all
`m ≥ 1`: `d = m` (`main.tex` line 679). -/
@[simp]
theorem regularKitaev_minDistance {m : ℕ} [NeZero (m ^ 2)] (hm : 1 ≤ m) :
    (stdGBCode (m ^ 2) m).minDistance = m :=
  le_antisymm (regularKitaev_minDistance_le hm) (le_regularKitaev_minDistance hm)

/-- **Regular Kitaev Toric Code Parameters `[|2m², 2, m|]`** (`main.tex` Section IV, line 679):
for every `m ≥ 1`, `GB(1 + x, 1 + x^m, m^2)` has length `2 * m ^ 2`, dimension `2`, and exact
minimum distance `m`. -/
theorem regularKitaev_parameters {m : ℕ} [NeZero (m ^ 2)] (hm : 1 ≤ m) :
    Fintype.card (ZMod (m ^ 2) ⊕ ZMod (m ^ 2)) = 2 * m ^ 2 ∧
      (stdGBCode (m ^ 2) m).logicalDim = 2 ∧
      (stdGBCode (m ^ 2) m).minDistance = m :=
  ⟨by rw [Fintype.card_sum, ZMod.card]; omega, stdGBCode_logicalDim (m ^ 2) m,
    regularKitaev_minDistance hm⟩

/-! ### Section 3: Optimized Kitaev Codes `[|d² + 1, 2, d|]` (`main.tex` line 681) -/

/-- The half-length `n = (d² + 1) / 2 = 2t² + 2t + 1` of the optimized Kitaev code for odd
distance `d = 2t + 1` (`main.tex` line 681). -/
@[expose] def optimizedKitaevHalfLength (t : ℕ) : ℕ := 2 * t ^ 2 + 2 * t + 1

theorem optimizedKitaevHalfLength_def (t : ℕ) :
    optimizedKitaevHalfLength t = 2 * t ^ 2 + 2 * t + 1 := by rfl

instance instNeZeroOptimizedKitaevHalfLength (t : ℕ) : NeZero (optimizedKitaevHalfLength t) :=
  ⟨by rw [optimizedKitaevHalfLength_def]; omega⟩

/-- For `d = 2t + 1`, the optimized Kitaev half-length `n = 2t² + 2t + 1` satisfies
`2 * n = d ^ 2 + 1` (`main.tex` line 681). -/
theorem two_mul_optimizedKitaevHalfLength (t : ℕ) :
    2 * optimizedKitaevHalfLength t = (2 * t + 1) ^ 2 + 1 := by
  rw [optimizedKitaevHalfLength_def]; ring

/-- For `d = 2t + 1`, `optimizedKitaevHalfLength t` divides `1 + (2t + 1)²`
(`main.tex` line 681). -/
theorem optimizedKitaevHalfLength_dvd_one_add_sq (t : ℕ) :
    optimizedKitaevHalfLength t ∣ 1 + (2 * t + 1) ^ 2 :=
  ⟨2, by rw [optimizedKitaevHalfLength_def]; ring⟩

/-- The lattice `gbEuclideanLattice (2t² + 2t + 1) (2t + 1)` satisfies
`√(2t² + 2t + 1) ≤ λ(𝕃)` (`main.tex` line 681). -/
theorem sqrt_le_shortestVector_optimizedKitaev (t : ℕ) :
    Real.sqrt (optimizedKitaevHalfLength t) ≤
      EuclideanLattice.shortestVector
        (gbEuclideanLattice (optimizedKitaevHalfLength t) ((2 * t + 1 : ℕ) : ℤ)) :=
  sqrt_le_shortestVector_gbEuclideanLattice (by omega)
    (optimizedKitaevHalfLength_dvd_one_add_sq t)

/-- The optimized Kitaev Generalized Bicycle code
`GB(1 + x^{2t² + 1}, x + x^{2t²}, (d² + 1) / 2)` for `d = 2t + 1` (`main.tex` line 681). -/
noncomputable def optimizedKitaevCode (t : ℕ) :
    CSSCode (ZMod 2) (ZMod (optimizedKitaevHalfLength t)) (ZMod (optimizedKitaevHalfLength t))
      (ZMod (optimizedKitaevHalfLength t) ⊕ ZMod (optimizedKitaevHalfLength t)) :=
  gbCode (optimizedKitaevHalfLength t) (1 + X ^ (2 * t ^ 2 + 1)) (X + X ^ (2 * t ^ 2))

theorem optimizedKitaevCode_def (t : ℕ) :
    optimizedKitaevCode t =
      gbCode (optimizedKitaevHalfLength t) (1 + X ^ (2 * t ^ 2 + 1)) (X + X ^ (2 * t ^ 2)) :=
  by rfl

private theorem modByMonic_X_pow_sub_one_of_lt {n : ℕ} [NeZero n] {P : (ZMod 2)[X]}
    (hP : P.degree < (n : WithBot ℕ)) :
    P %ₘ (X ^ n - 1) = P := by
  have hmon : (X ^ n - 1 : (ZMod 2)[X]).Monic := Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)
  refine (Polynomial.modByMonic_eq_self_iff hmon).mpr ?_
  have hdegM : (X ^ n - 1 : (ZMod 2)[X]).degree = n := by
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero]
    have : (1 : (ZMod 2)[X]) = Polynomial.C 1 := (map_one Polynomial.C).symm
    rw [this, Polynomial.natDegree_X_pow_sub_C]
  rwa [hdegM]

private theorem add_mul_modByMonic_X_pow_sub_one {n : ℕ} [NeZero n] (P Q : (ZMod 2)[X]) :
    (P + (X ^ n - 1) * Q) %ₘ (X ^ n - 1) = P %ₘ (X ^ n - 1) := by
  have hmon : (X ^ n - 1 : (ZMod 2)[X]).Monic := Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)
  rw [Polynomial.add_modByMonic,
    (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mpr (dvd_mul_right _ _), add_zero]

private noncomputable def optimizedKitaev_permEquiv_shift (t : ℕ) (ht : 1 ≤ t) :
    CSSCode.PermEquiv (optimizedKitaevCode t)
      (gbCode (optimizedKitaevHalfLength t) (1 + X ^ (2 * t ^ 2 + 1))
        (1 + X ^ (2 * t ^ 2 - 1))) := by
  set n := optimizedKitaevHalfLength t
  have hn : n = 2 * t ^ 2 + 2 * t + 1 := rfl
  have h1 : 1 ≤ 2 * t ^ 2 := by nlinarith
  have hA : ((1 + X ^ (2 * t ^ 2 + 1) : (ZMod 2)[X]) * X ^ 0) %ₘ (X ^ n - 1) =
      1 + X ^ (2 * t ^ 2 + 1) := by
    rw [pow_zero, mul_one]
    refine modByMonic_X_pow_sub_one_of_lt ?_
    calc
      (1 + X ^ (2 * t ^ 2 + 1) : (ZMod 2)[X]).degree
          ≤ max (1 : (ZMod 2)[X]).degree (X ^ (2 * t ^ 2 + 1) : (ZMod 2)[X]).degree :=
        Polynomial.degree_add_le _ _
      _ < (n : WithBot ℕ) := by
        rw [max_lt_iff, Polynomial.degree_X_pow]
        exact ⟨lt_of_le_of_lt Polynomial.degree_one_le (WithBot.coe_lt_coe.mpr (by nlinarith)),
          WithBot.coe_lt_coe.mpr (by nlinarith)⟩
  have hB : ((1 + X ^ (2 * t ^ 2 - 1) : (ZMod 2)[X]) * X ^ 1) %ₘ (X ^ n - 1) =
      X + X ^ (2 * t ^ 2) := by
    have hmul : (1 + X ^ (2 * t ^ 2 - 1) : (ZMod 2)[X]) * X ^ 1 = X + X ^ (2 * t ^ 2) := by
      rw [pow_one, add_mul, one_mul, ← pow_succ, Nat.sub_add_cancel h1]
    rw [hmul]
    refine modByMonic_X_pow_sub_one_of_lt ?_
    calc
      (X + X ^ (2 * t ^ 2) : (ZMod 2)[X]).degree
          ≤ max (X : (ZMod 2)[X]).degree (X ^ (2 * t ^ 2) : (ZMod 2)[X]).degree :=
        Polynomial.degree_add_le _ _
      _ < (n : WithBot ℕ) := by
        rw [max_lt_iff, Polynomial.degree_X, Polynomial.degree_X_pow]
        exact ⟨WithBot.coe_lt_coe.mpr (by nlinarith), WithBot.coe_lt_coe.mpr (by nlinarith)⟩
  have e := gbCode_permEquiv_mul_X_pow_mod n (1 + X ^ (2 * t ^ 2 + 1))
    (1 + X ^ (2 * t ^ 2 - 1)) 0 1
  rw [hA, hB] at e
  exact e

private noncomputable def optimizedKitaev_permEquiv_comp (t : ℕ) (ht : 1 ≤ t) :
    CSSCode.PermEquiv
      (gbCode (optimizedKitaevHalfLength t) (1 + X ^ (2 * t ^ 2 + 1))
        (1 + X ^ (2 * t ^ 2 - 1)))
      (gbCode (optimizedKitaevHalfLength t) (1 + X) (1 + X ^ (2 * t ^ 2))) := by
  set n := optimizedKitaevHalfLength t
  have hn : n = 2 * t ^ 2 + 2 * t + 1 := rfl
  have h1 : 1 ≤ 2 * t ^ 2 := by nlinarith
  have hcop_k : Nat.Coprime (t + 1) n := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.dvd_one]
    have hd1 : Nat.gcd (t + 1) n ∣ (t + 1) * (2 * t ^ 2 + 1) :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have hd2 : Nat.gcd (t + 1) n ∣ t * n :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) t
    have hbez : (t + 1) * (2 * t ^ 2 + 1) = t * n + 1 := by rw [hn]; ring
    rw [hbez] at hd1
    exact (Nat.dvd_add_right hd2).mp hd1
  have hcomp1 : (1 + X ^ (2 * t ^ 2 + 1) : (ZMod 2)[X]).comp (X ^ (t + 1)) =
      1 + X ^ ((t + 1) * (2 * t ^ 2 + 1)) := by
    simp [Polynomial.add_comp, Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← pow_mul]
  have hcomp2 : (1 + X ^ (2 * t ^ 2 - 1) : (ZMod 2)[X]).comp (X ^ (t + 1)) =
      1 + X ^ ((t + 1) * (2 * t ^ 2 - 1)) := by
    simp [Polynomial.add_comp, Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← pow_mul]
  have hmod1 : ((1 + X ^ (2 * t ^ 2 + 1) : (ZMod 2)[X]).comp (X ^ (t + 1))) %ₘ (X ^ n - 1) =
      1 + X := by
    rw [hcomp1]
    have hbez : (t + 1) * (2 * t ^ 2 + 1) = t * n + 1 := by rw [hn]; ring
    have hpow : (X ^ n - 1 : (ZMod 2)[X]) ∣ X ^ (t * n) - 1 := by
      rw [mul_comm, pow_mul]
      simpa using sub_dvd_pow_sub_pow (X ^ n : (ZMod 2)[X]) 1 t
    obtain ⟨Q, hQ⟩ := hpow
    have heq : (1 + X ^ ((t + 1) * (2 * t ^ 2 + 1)) : (ZMod 2)[X]) =
        (1 + X) + (X ^ n - 1) * (X * Q) := by
      rw [hbez, pow_add, pow_one]; linear_combination X * hQ
    rw [heq, add_mul_modByMonic_X_pow_sub_one]
    refine modByMonic_X_pow_sub_one_of_lt ?_
    calc
      (1 + X : (ZMod 2)[X]).degree ≤ max (1 : (ZMod 2)[X]).degree (X : (ZMod 2)[X]).degree :=
        Polynomial.degree_add_le _ _
      _ < (n : WithBot ℕ) := by
        rw [max_lt_iff, Polynomial.degree_X]
        exact ⟨lt_of_le_of_lt Polynomial.degree_one_le (WithBot.coe_lt_coe.mpr (by nlinarith)),
          WithBot.coe_lt_coe.mpr (by nlinarith)⟩
  have hmod2 : ((1 + X ^ (2 * t ^ 2 - 1) : (ZMod 2)[X]).comp (X ^ (t + 1))) %ₘ (X ^ n - 1) =
      1 + X ^ (2 * t ^ 2) := by
    rw [hcomp2]
    have hbez : (t + 1) * (2 * t ^ 2 - 1) = (t - 1) * n + 2 * t ^ 2 := by
      zify [h1, ht]; rw [hn]; push_cast; ring
    have hpow : (X ^ n - 1 : (ZMod 2)[X]) ∣ X ^ ((t - 1) * n) - 1 := by
      rw [mul_comm, pow_mul]
      simpa using sub_dvd_pow_sub_pow (X ^ n : (ZMod 2)[X]) 1 (t - 1)
    obtain ⟨Q, hQ⟩ := hpow
    have heq : (1 + X ^ ((t + 1) * (2 * t ^ 2 - 1)) : (ZMod 2)[X]) =
        (1 + X ^ (2 * t ^ 2)) + (X ^ n - 1) * (X ^ (2 * t ^ 2) * Q) := by
      rw [hbez, pow_add]; linear_combination X ^ (2 * t ^ 2) * hQ
    rw [heq, add_mul_modByMonic_X_pow_sub_one]
    refine modByMonic_X_pow_sub_one_of_lt ?_
    calc
      (1 + X ^ (2 * t ^ 2) : (ZMod 2)[X]).degree
          ≤ max (1 : (ZMod 2)[X]).degree (X ^ (2 * t ^ 2) : (ZMod 2)[X]).degree :=
        Polynomial.degree_add_le _ _
      _ < (n : WithBot ℕ) := by
        rw [max_lt_iff, Polynomial.degree_X_pow]
        exact ⟨lt_of_le_of_lt Polynomial.degree_one_le (WithBot.coe_lt_coe.mpr (by nlinarith)),
          WithBot.coe_lt_coe.mpr (by nlinarith)⟩
  have e := gbCode_permEquiv_comp_pow_mod n (1 + X ^ (2 * t ^ 2 + 1))
    (1 + X ^ (2 * t ^ 2 - 1)) hcop_k
  rw [hmod1, hmod2] at e
  exact e

private noncomputable def optimizedKitaev_permEquiv_flip (t : ℕ) (ht : 1 ≤ t) :
    CSSCode.PermEquiv
      (gbCode (optimizedKitaevHalfLength t) (1 + X) (1 + X ^ (2 * t ^ 2)))
      (stdGBCode (optimizedKitaevHalfLength t) (2 * t + 1)) := by
  set n := optimizedKitaevHalfLength t
  have hn : n = 2 * t ^ 2 + 2 * t + 1 := rfl
  have hA : ((1 + X : (ZMod 2)[X]) * X ^ 0) %ₘ (X ^ n - 1) = 1 + X := by
    rw [pow_zero, mul_one]
    refine modByMonic_X_pow_sub_one_of_lt ?_
    calc
      (1 + X : (ZMod 2)[X]).degree ≤ max (1 : (ZMod 2)[X]).degree (X : (ZMod 2)[X]).degree :=
        Polynomial.degree_add_le _ _
      _ < (n : WithBot ℕ) := by
        rw [max_lt_iff, Polynomial.degree_X]
        exact ⟨lt_of_le_of_lt Polynomial.degree_one_le (WithBot.coe_lt_coe.mpr (by nlinarith)),
          WithBot.coe_lt_coe.mpr (by nlinarith)⟩
  have hB : ((1 + X ^ (2 * t + 1) : (ZMod 2)[X]) * X ^ (2 * t ^ 2)) %ₘ (X ^ n - 1) =
      1 + X ^ (2 * t ^ 2) := by
    have hsum : (2 * t + 1) + 2 * t ^ 2 = n := by rw [hn]; ring
    have heq : (1 + X ^ (2 * t + 1) : (ZMod 2)[X]) * X ^ (2 * t ^ 2) =
        (1 + X ^ (2 * t ^ 2)) + (X ^ n - 1) * 1 := by
      rw [add_mul, one_mul, ← pow_add, hsum]; ring
    rw [heq, add_mul_modByMonic_X_pow_sub_one]
    refine modByMonic_X_pow_sub_one_of_lt ?_
    calc
      (1 + X ^ (2 * t ^ 2) : (ZMod 2)[X]).degree
          ≤ max (1 : (ZMod 2)[X]).degree (X ^ (2 * t ^ 2) : (ZMod 2)[X]).degree :=
        Polynomial.degree_add_le _ _
      _ < (n : WithBot ℕ) := by
        rw [max_lt_iff, Polynomial.degree_X_pow]
        exact ⟨lt_of_le_of_lt Polynomial.degree_one_le (WithBot.coe_lt_coe.mpr (by nlinarith)),
          WithBot.coe_lt_coe.mpr (by nlinarith)⟩
  have e := gbCode_permEquiv_mul_X_pow_mod n (1 + X) (1 + X ^ (2 * t + 1)) 0 (2 * t ^ 2)
  rw [hA, hB] at e
  rw [stdGBCode_def]
  exact e

/-- For every `t : ℕ`, the optimized Kitaev code
`GB(1 + x^{2t² + 1}, x + x^{2t²}, 2t² + 2t + 1)` is permutation-equivalent to the canonical
`(2, 2)`-GB code `stdGBCode (2t² + 2t + 1) (2t + 1)` (`main.tex` Proposition 2.1 & line 681). -/
noncomputable def optimizedKitaevCode_permEquiv_stdGBCode (t : ℕ) :
    CSSCode.PermEquiv (optimizedKitaevCode t)
      (stdGBCode (optimizedKitaevHalfLength t) (2 * t + 1)) := by
  by_cases ht : t = 0
  · subst ht
    have hEq : optimizedKitaevCode 0 = stdGBCode (optimizedKitaevHalfLength 0) 1 := by
      rw [optimizedKitaevCode_def, stdGBCode_def]
      congr 1 <;> simp [add_comm]
    rw [hEq]
    exact CSSCode.PermEquiv.refl _
  · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht
    exact ((optimizedKitaev_permEquiv_shift t ht1).trans
      (optimizedKitaev_permEquiv_comp t ht1)).trans
      (optimizedKitaev_permEquiv_flip t ht1)

/-- Every non-zero vector `p` in the optimized Kitaev lattice
`gbLattice (2t² + 2t + 1) (2t + 1)` has `L¹` norm at least `2t + 1` (`main.tex` line 681). -/
theorem optimizedKitaev_le_l1Norm_of_mem_gbLattice (t : ℕ) {p : ℤ × ℤ}
    (hp : p ∈ gbLattice (optimizedKitaevHalfLength t) ((2 * t + 1 : ℕ) : ℤ)) (hne : p ≠ 0) :
    2 * t + 1 ≤ l1Norm p := by
  obtain ⟨u, v, rfl⟩ :=
    (mem_gbLattice_iff_exists_basis (optimizedKitaevHalfLength t) ((2 * t + 1 : ℕ) : ℤ) p).mp hp
  set a : ℤ := u * ((t : ℤ) + 1) - v
  set b : ℤ := -u * (t : ℤ) + v
  have hfst : ((optimizedKitaevHalfLength t : ℕ) : ℤ) * u - ((2 * t + 1 : ℕ) : ℤ) * v =
      a * ((t : ℤ) + 1) - b * (t : ℤ) := by
    rw [optimizedKitaevHalfLength_def]; push_cast; ring
  have hsnd : v = a * (t : ℤ) + b * ((t : ℤ) + 1) := by ring
  set x : ℤ := a * ((t : ℤ) + 1) - b * (t : ℤ)
  set y : ℤ := a * (t : ℤ) + b * ((t : ℤ) + 1)
  have hnormSq : (euclidNormSq (x, y) : ℤ) =
      (a ^ 2 + b ^ 2) * (optimizedKitaevHalfLength t : ℤ) := by
    rw [natCast_euclidNormSq_int, optimizedKitaevHalfLength_def]; push_cast; ring
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hne
    rw [hfst, hsnd]
    have hx0 : x = 0 := by dsimp only [x]; rw [h0.1, h0.2]; ring
    have hy0 : y = 0 := by dsimp only [y]; rw [h0.1, h0.2]; ring
    exact Prod.ext hx0 hy0
  have hl1_sq : (euclidNormSq (x, y) : ℤ) ≤ ((l1Norm (x, y) : ℕ) : ℤ) ^ 2 := by
    rw [natCast_euclidNormSq_int, l1Norm_mk]
    push_cast
    nlinarith [sq_abs x, sq_abs y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  rw [hfst, hsnd]
  change 2 * t + 1 ≤ l1Norm (x, y)
  by_cases h2 : 2 ≤ a ^ 2 + b ^ 2
  · have hbound : ((2 * t + 1 : ℕ) : ℤ) ^ 2 < ((l1Norm (x, y) : ℕ) : ℤ) ^ 2 := by
      have hn : 2 * (optimizedKitaevHalfLength t : ℤ) = ((2 * t + 1 : ℕ) : ℤ) ^ 2 + 1 := by
        rw [optimizedKitaevHalfLength_def]; push_cast; ring
      have hn_pos : (0 : ℤ) ≤ (optimizedKitaevHalfLength t : ℤ) := Int.natCast_nonneg _
      nlinarith
    have hlt : ((2 * t + 1 : ℕ) : ℤ) < (l1Norm (x, y) : ℤ) := by nlinarith
    omega
  · have hsum1 : a ^ 2 + b ^ 2 = 1 := by
      rcases hab_ne with ha | hb
      · have ha1 : 1 ≤ a ^ 2 := by rcases lt_or_gt_of_ne ha with h | h <;> nlinarith
        have hb0 : 0 ≤ b ^ 2 := sq_nonneg b
        omega
      · have hb1 : 1 ≤ b ^ 2 := by rcases lt_or_gt_of_ne hb with h | h <;> nlinarith
        have ha0 : 0 ≤ a ^ 2 := sq_nonneg a
        omega
    have ha1 : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg b]
    have hb1 : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
    have ha_r : a = -1 ∨ a = 0 ∨ a = 1 := by
      by_cases hle : a ≤ -2
      · exfalso; nlinarith
      · by_cases hge : 2 ≤ a
        · exfalso; nlinarith
        · omega
    have hb_r : b = -1 ∨ b = 0 ∨ b = 1 := by
      by_cases hle : b ≤ -2
      · exfalso; nlinarith
      · by_cases hge : 2 ≤ b
        · exfalso; nlinarith
        · omega
    have hcases : (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
      rcases ha_r with ha | ha | ha <;> rcases hb_r with hb | hb | hb <;>
        (rw [ha, hb] at hsum1; first | (norm_num at hsum1; done) | simp [ha, hb])
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      · simp only [x, y, ha, hb, l1Norm_mk, one_mul, zero_mul, neg_mul, sub_zero, zero_sub,
          add_zero, zero_add, Int.natAbs_neg, Int.natAbs_natCast]
        have ht1 : ((t : ℤ) + 1).natAbs = t + 1 := by
          rw [show (t : ℤ) + 1 = ((t + 1 : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
        rw [ht1]
        omega

private theorem edgeXor_card_le_length {n α : ℕ} (C : GWalk n α) :
    C.edgeXor.card ≤ C.length := by
  rw [C.edgeXor_def, ← C.edges_length, C.edges_def]
  induction GWalk.edgesAux n α C.start C.steps with
  | nil => simp
  | cons e es ih =>
    rw [List.foldr_cons, List.length_cons]
    set S : Finset (GBEdge n) := es.foldr (fun e S ↦ symmDiff {e} S) ∅
    have hle : (symmDiff ({e} : Finset (GBEdge n)) S).card ≤
        ({e} : Finset (GBEdge n)).card + S.card :=
      (Finset.card_le_card fun x hx ↦ Finset.symmDiff_subset_union hx).trans
        (Finset.card_union_le _ _)
    simp only [Finset.card_singleton] at hle
    omega

private theorem dotProduct_edgeVec_sumElim_one_zero {n α : ℕ} [NeZero n] (C : GWalk n α) :
    dotProduct C.edgeVec (Sum.elim (fun _ : ZMod n ↦ (1 : ZMod 2)) (fun _ ↦ 0)) =
      ((C.stepCount .posOne + C.stepCount .negOne : ℕ) : ZMod 2) := by
  let z₁ : GBEdge n → ZMod 2 := Sum.elim (fun _ : ZMod n ↦ (1 : ZMod 2)) (fun _ ↦ 0)
  have hind : ∀ S : Finset (GBEdge n),
      dotProduct (indicatorVec S) z₁ = ((S.filter (fun e ↦ e.isLeft = true)).card : ZMod 2) := by
    intro S
    rw [dotProduct]
    simp_rw [indicatorVec_apply]
    calc
      ∑ e : GBEdge n, (if e ∈ S then (1 : ZMod 2) else 0) * z₁ e
          = ∑ e ∈ S, z₁ e := by
        simp [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem]
      _ = ∑ e ∈ S, if e.isLeft = true then (1 : ZMod 2) else 0 := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        cases e <;> simp [z₁]
      _ = ((S.filter (fun e ↦ e.isLeft = true)).card : ZMod 2) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
  have hstep_z1 : ∀ (x : ZMod n) (ds : List StepDir),
      dotProduct (indicatorVec ((GWalk.edgesAux n α x ds).foldr
          (fun e S ↦ symmDiff {e} S) ∅)) z₁ =
        ((ds.count .posOne + ds.count .negOne : ℕ) : ZMod 2) := by
    intro x ds
    induction ds generalizing x with
    | nil => simp [indicatorVec_empty]
    | cons d ds ih =>
      rw [GWalk.edgesAux_cons, List.foldr_cons, indicatorVec_symmDiff, add_dotProduct, ih]
      have hsingle : dotProduct (indicatorVec {stepEdge n α x d}) z₁ =
          if d = .posOne ∨ d = .negOne then (1 : ZMod 2) else 0 := by
        rw [hind]
        cases d <;> simp [Finset.filter_singleton, Sum.isLeft]
      rw [hsingle]
      cases d <;> simp <;> ring
  rw [C.edgeVec_def, C.edgeXor_def, C.edges_def, C.stepCount_def, C.stepCount_def]
  exact hstep_z1 C.start C.steps

private theorem dotProduct_edgeVec_sumElim_zero_one {n α : ℕ} [NeZero n] (C : GWalk n α) :
    dotProduct C.edgeVec (Sum.elim (fun _ : ZMod n ↦ (0 : ZMod 2)) (fun _ ↦ 1)) =
      ((C.stepCount .posAlpha + C.stepCount .negAlpha : ℕ) : ZMod 2) := by
  let z₂ : GBEdge n → ZMod 2 := Sum.elim (fun _ : ZMod n ↦ (0 : ZMod 2)) (fun _ ↦ 1)
  have hind : ∀ S : Finset (GBEdge n),
      dotProduct (indicatorVec S) z₂ = ((S.filter (fun e ↦ e.isRight = true)).card : ZMod 2) := by
    intro S
    rw [dotProduct]
    simp_rw [indicatorVec_apply]
    calc
      ∑ e : GBEdge n, (if e ∈ S then (1 : ZMod 2) else 0) * z₂ e
          = ∑ e ∈ S, z₂ e := by
        simp [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem]
      _ = ∑ e ∈ S, if e.isRight = true then (1 : ZMod 2) else 0 := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        cases e <;> simp [z₂]
      _ = ((S.filter (fun e ↦ e.isRight = true)).card : ZMod 2) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
  have hstep_z2 : ∀ (x : ZMod n) (ds : List StepDir),
      dotProduct (indicatorVec ((GWalk.edgesAux n α x ds).foldr
          (fun e S ↦ symmDiff {e} S) ∅)) z₂ =
        ((ds.count .posAlpha + ds.count .negAlpha : ℕ) : ZMod 2) := by
    intro x ds
    induction ds generalizing x with
    | nil => simp [indicatorVec_empty]
    | cons d ds ih =>
      rw [GWalk.edgesAux_cons, List.foldr_cons, indicatorVec_symmDiff, add_dotProduct, ih]
      have hsingle : dotProduct (indicatorVec {stepEdge n α x d}) z₂ =
          if d = .posAlpha ∨ d = .negAlpha then (1 : ZMod 2) else 0 := by
        rw [hind]
        cases d <;> simp [Finset.filter_singleton, Sum.isRight]
      rw [hsingle]
      cases d <;> simp <;> ring
  rw [C.edgeVec_def, C.edgeXor_def, C.edges_def, C.stepCount_def, C.stepCount_def]
  exact hstep_z2 C.start C.steps

/-- Exact minimum distance of `stdGBCode (2t² + 2t + 1) (2t + 1)`: `d = 2t + 1` for all `t : ℕ`
(`main.tex` line 681). -/
@[simp]
theorem stdGBCode_optimizedKitaev_minDistance (t : ℕ) :
    (stdGBCode (optimizedKitaevHalfLength t) (2 * t + 1)).minDistance = 2 * t + 1 := by
  by_cases ht : t = 0
  · subst ht
    apply le_antisymm
    · have hmem := sumElim_one_zero_mem_stdGBCode_nontrivialZLogical 1 1
      have hlog : Sum.elim (fun _ : ZMod 1 ↦ (1 : ZMod 2)) (fun _ : ZMod 1 ↦ (0 : ZMod 2)) ∈
          (stdGBCode 1 1).nontrivialLogicalSet :=
        (stdGBCode 1 1).mem_nontrivialLogicalSet_iff.mpr (Or.inr hmem)
      have hwt : hammingNorm
          (Sum.elim (fun _ : ZMod 1 ↦ (1 : ZMod 2)) (fun _ : ZMod 1 ↦ (0 : ZMod 2))) = 1 := by
        decide
      exact ((stdGBCode 1 1).minDistance_le hlog).trans_eq hwt
    · exact (stdGBCode 1 1).minDistance_pos (by rw [stdGBCode_logicalDim]; omega)
  · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht
    set n := optimizedKitaevHalfLength t
    have hn : n = 2 * t ^ 2 + 2 * t + 1 := rfl
    have hn1 : 1 < n := by nlinarith
    have hα1 : 1 ≤ 2 * t + 1 := by omega
    have hα2 : 2 * t + 1 < n := by nlinarith
    apply le_antisymm
    · let C : GWalk n (2 * t + 1) :=
        ⟨0, List.replicate (t + 1) .posOne ++ List.replicate t .posAlpha⟩
      have hC_len : C.length = 2 * t + 1 := by
        simp [C, GWalk.length_def]; omega
      have hC_c1 : C.stepCount .posOne = t + 1 := by
        simp [C, GWalk.stepCount_def, List.count_replicate]
      have hC_cm1 : C.stepCount .negOne = 0 := by
        simp [C, GWalk.stepCount_def, List.count_replicate]
      have hC_ca : C.stepCount .posAlpha = t := by
        simp [C, GWalk.stepCount_def, List.count_replicate]
      have hC_cma : C.stepCount .negAlpha = 0 := by
        simp [C, GWalk.stepCount_def, List.count_replicate]
      have hC_end : C.z2Endpoint = ((t + 1 : ℤ), (t : ℤ)) := by
        rw [C.z2Endpoint_eq_stepCount_sub, hC_c1, hC_cm1, hC_ca, hC_cma]
        push_cast; simp
      have hC_closed : C.IsClosed := by
        rw [← C.z2Endpoint_mem_gbLattice_iff_isClosed, hC_end, mem_gbLattice_iff_dvd]
        exact ⟨1, by rw [hn]; push_cast; ring⟩
      have hC_xCode : C.edgeVec ∈ (stdGBCode n (2 * t + 1)).xCode :=
        C.edgeVec_mem_xCode_of_isClosed hn1 hα1 hα2 hC_closed
      have hC_notStab : C.edgeVec ∉ (stdGBCode n (2 * t + 1)).zStabilizer := by
        intro hstab
        have hdot1 : dotProduct C.edgeVec
            (Sum.elim (fun _ : ZMod n ↦ (1 : ZMod 2)) (fun _ ↦ 0)) = 0 :=
          dotProduct_eq_zero_of_mem_zStabilizer_of_mem_zCode hstab
            (sumElim_one_zero_mem_stdGBCode_zCode n (2 * t + 1))
        have hdot2 : dotProduct C.edgeVec
            (Sum.elim (fun _ : ZMod n ↦ (0 : ZMod 2)) (fun _ ↦ 1)) = 0 :=
          dotProduct_eq_zero_of_mem_zStabilizer_of_mem_zCode hstab
            (sumElim_zero_one_mem_stdGBCode_zCode n (2 * t + 1))
        rw [dotProduct_edgeVec_sumElim_one_zero, hC_c1, hC_cm1, add_zero] at hdot1
        rw [dotProduct_edgeVec_sumElim_zero_one, hC_ca, hC_cma, add_zero] at hdot2
        have hsum : ((t + 1 : ℕ) : ZMod 2) + ((t : ℕ) : ZMod 2) = 0 := by
          rw [hdot1, hdot2, add_zero]
        have h1 : ((t + 1 : ℕ) : ZMod 2) + ((t : ℕ) : ZMod 2) = 1 := by
          push_cast
          have : (t : ZMod 2) + (t : ZMod 2) = 0 := CharTwo.add_self_eq_zero _
          linear_combination this
        exact one_ne_zero (h1.symm.trans hsum)
      have hC_log : C.edgeVec ∈ (stdGBCode n (2 * t + 1)).nontrivialLogicalSet :=
        (stdGBCode n (2 * t + 1)).mem_nontrivialLogicalSet_iff.mpr
          (Or.inr ((stdGBCode n (2 * t + 1)).mem_nontrivialZLogicalSet_iff.mpr
            ⟨hC_xCode, hC_notStab⟩))
      have hwt : hammingNorm C.edgeVec ≤ 2 * t + 1 := by
        rw [← card_edgeSupport_eq_hammingNorm, C.edgeVec_def, edgeSupport_indicatorVec]
        exact (edgeXor_card_le_length C).trans_eq hC_len
      exact ((stdGBCode n (2 * t + 1)).minDistance_le hC_log).trans hwt
    · have hdim : 0 < (stdGBCode n (2 * t + 1)).logicalDim := by
        rw [stdGBCode_logicalDim]; omega
      obtain ⟨v, hv, hvw⟩ := (stdGBCode n (2 * t + 1)).exists_hammingNorm_eq_zMinDistance hdim
      rw [stdGBCode_def, gbCode_minDistance_eq_zMinDistance, ← stdGBCode_def, ← hvw]
      obtain ⟨p, hp_lat, hp_ne, hp_l1⟩ :=
        exists_mem_gbLattice_l1Norm_le_hammingNorm_of_mem_stdGBCode_nontrivialZLogical
          hn1 hα1 hα2 hv
      exact (optimizedKitaev_le_l1Norm_of_mem_gbLattice t hp_lat hp_ne).trans hp_l1

/-- Exact minimum distance of `optimizedKitaevCode t`: `d = 2t + 1` for all `t : ℕ`
(`main.tex` line 681). -/
@[simp]
theorem optimizedKitaevCode_minDistance (t : ℕ) :
    (optimizedKitaevCode t).minDistance = 2 * t + 1 := by
  rw [(optimizedKitaevCode_permEquiv_stdGBCode t).minDistance_eq,
    stdGBCode_optimizedKitaev_minDistance]

/-- Logical dimension of `optimizedKitaevCode t`: `k = 2` for all `t : ℕ` (`main.tex` line 681). -/
@[simp]
theorem optimizedKitaevCode_logicalDim (t : ℕ) :
    (optimizedKitaevCode t).logicalDim = 2 := by
  rw [(optimizedKitaevCode_permEquiv_stdGBCode t).logicalDim_eq, stdGBCode_logicalDim]

/-- **Optimized Kitaev Code Parameters `[|d² + 1, 2, d|]`** (`main.tex` Section IV, line 681):
for every `t : ℕ`, with `d = 2t + 1`, the Generalized Bicycle code
`GB(1 + x^{2t² + 1}, x + x^{2t²}, (d² + 1) / 2)` has length `d² + 1`, dimension `2`, and exact
minimum distance `d`. -/
theorem optimizedKitaevCode_parameters (t : ℕ) :
    Fintype.card (ZMod (optimizedKitaevHalfLength t) ⊕ ZMod (optimizedKitaevHalfLength t)) =
        (2 * t + 1) ^ 2 + 1 ∧
      (optimizedKitaevCode t).logicalDim = 2 ∧
      (optimizedKitaevCode t).minDistance = 2 * t + 1 :=
  ⟨by rw [Fintype.card_sum, ZMod.card, ← two_mul, two_mul_optimizedKitaevHalfLength],
    optimizedKitaevCode_logicalDim t, optimizedKitaevCode_minDistance t⟩

end Papers.arxiv_2504_18360
