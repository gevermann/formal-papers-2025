module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "Two-color partitions with evens in one color", arXiv:2512.23391v1,
   https://arxiv.org/abs/2512.23391, DOI: https://doi.org/10.1142/S1793042126500995. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23391.ModSixteenIdentities
public import Papers.arxiv_2512_23391.SmallValues

/-!
# Disproofs and Repaired Combinatorial Corollaries for `F0` and `F1`

Combinatorial generating-series bridge, literal Corollaries 1 and 2, refutations at `n = 6` and
`n = 3`, impossibility of any pure two-color
congruence for `F_0(6)`, and repaired overlined combinatorial counterparts for `arXiv:2512.23391`
by George E. Andrews and Mohamed El Bachraoui.

## Main declarations

- Literal Corollaries 1 & 2 and disproofs: `IsCor1Literal`, `cor1LiteralSet`,
  `cor1LiteralCount`, `exists_mem_cor1LiteralSet`, `cor1LiteralCount_six`, `literal_corF0_false`,
  `not_forall_F0_eq_cor1LiteralCount`, `IsCor2Literal`, `cor2LiteralSet`, `cor2LiteralCount`,
  `exists_mem_cor2LiteralSet`, `cor2LiteralCount_three`, `literal_corF1_false`,
  `not_forall_F1_eq_cor2LiteralCount`.
- Impossibility theorem: `no_pure_twoColor_congruence_for_F0_card_le`,
  `no_pure_twoColor_congruence_for_F0`.
- Repaired Corollaries 1 & 2: `IsRepairedCor1`, `repairedCor1Set`, `repairedCor1Count`,
  `exists_mem_repairedCor1Set`, `F0_eq_repairedCor1Count`, `IsRepairedCor2`, `repairedCor2Set`,
  `repairedCor2Count`, `exists_mem_repairedCor2Set`, `F1_eq_repairedCor2Count`.

## Source correspondence (`GEA-MEL_2-color_even1colr.tex`)

- §1: literal Corollaries 1–2, refutations at
  `n = 6` and `n = 3`, impossibility theorem, and repaired overlined interpretations.

## Formalization Notes

Corollaries 1 and 2 (`GEA-MEL_2-color_even1colr.tex:128-145`) fail at `n = 6` (`24 ≠ 22`)
and `n = 3` (`4 ≠ 2`), and at `n = 0` for Corollary 2 (`n - 1 = -1` must count as `0`), as
consequences of the sign errors in Theorems 1 and 2 (formalized in `ModSixteenIdentities`). No
pure two-color restriction on even parts can give `F_0(6) = 24`; the repaired count allows red
parts `≡ 6, 10 (mod 16)` (resp. `≡ 2, 14 (mod 16)`) with optional overlining of the first blue
occurrence.
-/

public section

namespace Papers.arxiv_2512_23391

open PowerSeries (X)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

attribute [local grind →] TwoColorPartition.parts_pos
/-! ### Combinatorial Generating-Series Bridge and Mod-16 Splitting -/

section CombinatorialBridge

private def redPartSizes {n : ℕ} (π : TwoColorPartition n) : Multiset ℕ :=
  (π.parts.filter fun x ↦ x.color = .red).map ColoredPart.size

private def overlinedRedSet (R O : ℕ → Prop) [DecidablePred R] [DecidablePred O] (n : ℕ) :
    Finset (TwoColorPartition n × Finset ℕ) :=
  (Finset.univ ×ˢ (Finset.range (n + 1)).powerset).filter fun p ↦
    (∀ x ∈ p.1.parts, ¬ R x.size → x.color = .blue) ∧
      p.2 ⊆ (redPartSizes p.1).toFinset.filter O

private theorem mem_overlinedRedSet {R O : ℕ → Prop} [DecidablePred R] [DecidablePred O]
    {n : ℕ} {p : TwoColorPartition n × Finset ℕ} :
    p ∈ overlinedRedSet R O n ↔
      (∀ x ∈ p.1.parts, ¬ R x.size → x.color = .blue) ∧
        p.2 ⊆ (redPartSizes p.1).toFinset.filter O := by
  simp only [overlinedRedSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_powerset, and_iff_right_iff_imp]
  intro ⟨_, hsub⟩ m hm
  rw [Finset.mem_range]
  have hm' := Finset.mem_filter.mp (hsub hm)
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hm'.1)
  exact Nat.lt_succ_of_le (TwoColorPartition.le_of_mem_parts (Multiset.mem_of_mem_filter hx))

private theorem card_overlinedRedSet_congr {R₁ R₂ O₁ O₂ : ℕ → Prop}
    [DecidablePred R₁] [DecidablePred R₂] [DecidablePred O₁] [DecidablePred O₂]
    (hR : ∀ m, R₁ m ↔ R₂ m) (hO : ∀ m, O₁ m ↔ O₂ m) (n : ℕ) :
    (overlinedRedSet R₁ O₁ n).card = (overlinedRedSet R₂ O₂ n).card := by
  have heq : overlinedRedSet R₁ O₁ n = overlinedRedSet R₂ O₂ n := by
    ext ⟨π, S⟩
    rw [mem_overlinedRedSet, mem_overlinedRedSet]
    refine and_congr (forall₂_congr fun x _ ↦ imp_congr (not_congr (hR x.size)) Iff.rfl) ?_
    simp only [Finset.subset_iff, Finset.mem_filter]
    exact forall_congr' fun m ↦ imp_congr Iff.rfl (and_congr Iff.rfl (hO m))
  exact congrArg Finset.card heq

private def overlinedRedWeight (R O : ℕ → Prop) [DecidablePred R] [DecidablePred O]
    (i _ : ℕ) : ℤ :=
  if R i then (if O i then 2 else 1) else 0

private theorem sigma_overlined_ext {R O : ℕ → Prop} [DecidablePred O]
    {n : ℕ} {x y : Σ k : Fin (n + 1), Nat.Partition k.1 ×
      Σ r : {r : Nat.Partition (n - k.1) // ∀ m ∈ r.parts, R m},
        ↥((r.1.parts.toFinset.filter O).powerset)}
    (h1 : x.1 = y.1) (h2 : x.2.1.parts = y.2.1.parts) (h3 : x.2.2.1.1.parts = y.2.2.1.1.parts)
    (h4 : x.2.2.2.1 = y.2.2.2.1) : x = y := by
  rcases x with ⟨k₁, b₁, ⟨⟨r₁, hr₁⟩, ⟨S₁, hS₁⟩⟩⟩
  rcases y with ⟨k₂, b₂, ⟨⟨r₂, hr₂⟩, ⟨S₂, hS₂⟩⟩⟩
  dsimp at h1 h2 h3 h4
  subst h1
  have hb : b₁ = b₂ := Nat.Partition.ext h2
  have hr : r₁ = r₂ := Nat.Partition.ext h3
  subst hb; subst hr; subst h4; rfl

private theorem card_overlinedRedSet_eq_coeff (R O : ℕ → Prop) [DecidablePred R] [DecidablePred O]
    (n : ℕ) :
    ((overlinedRedSet R O n).card : ℤ) =
      (Nat.Partition.partitionSeries ℤ *
        Nat.Partition.genFun (overlinedRedWeight R O)).coeff n := by
  let T := Σ k : Fin (n + 1), Nat.Partition k.1 ×
    Σ r : {r : Nat.Partition (n - k.1) // ∀ m ∈ r.parts, R m},
      ↥((r.1.parts.toFinset.filter O).powerset)
  let e : {p : TwoColorPartition n × Finset ℕ // p ∈ overlinedRedSet R O n} ≃ T :=
    { toFun := fun x ↦
        let hp := mem_overlinedRedSet.mp x.2
        let y := twoColorPartitionEquiv n x.1.1
        ⟨y.1, y.2.1, ⟨y.2.2, fun m hm ↦ by
          by_contra hR
          have hm' : m ∈ redPartSizes x.1.1 := by
            simpa [y, redPartSizes] using hm
          obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hm'
          have hcol := (Multiset.mem_filter.mp hz).2
          have hblue := hp.1 z (Multiset.mem_of_mem_filter hz) hR
          rw [hcol] at hblue; exact absurd hblue (by decide)⟩,
          ⟨x.1.2, Finset.mem_powerset.mpr (by
            simpa [y, redPartSizes] using hp.2)⟩⟩
      invFun := fun y ↦
        let π := (twoColorPartitionEquiv n).symm ⟨y.1, y.2.1, y.2.2.1.1⟩
        ⟨⟨π, y.2.2.2.1⟩, mem_overlinedRedSet.mpr ⟨fun x hx hR ↦ by
          rw [twoColorPartitionEquiv_symm_apply_parts] at hx
          rcases Multiset.mem_add.mp hx with hx | hx
          · obtain ⟨m, _, rfl⟩ := Multiset.mem_map.mp hx; rfl
          · obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hx
            exact absurd (y.2.2.1.2 m hm) hR, by
          have hred : redPartSizes π = y.2.2.1.1.parts := by
            change ((π.parts.filter fun x ↦ x.color = .red).map ColoredPart.size) = _
            rw [← twoColorPartitionEquiv_apply_snd_snd_parts,
              (twoColorPartitionEquiv n).apply_symm_apply]
          rw [hred]
          exact Finset.mem_powerset.mp y.2.2.2.2⟩⟩
      left_inv := fun x ↦ Subtype.ext (Prod.ext ((twoColorPartitionEquiv n).left_inv x.1.1) rfl)
      right_inv := fun y ↦ by
        obtain ⟨k, b, ⟨r, hr⟩, ⟨S, hS⟩⟩ := y
        have ha := (twoColorPartitionEquiv n).apply_symm_apply ⟨k, b, r⟩
        refine sigma_overlined_ext ?_ ?_ ?_ rfl
        · change (twoColorPartitionEquiv n ((twoColorPartitionEquiv n).symm ⟨k, b, r⟩)).1 = k
          rw [ha]
        · change ((twoColorPartitionEquiv n
            ((twoColorPartitionEquiv n).symm ⟨k, b, r⟩)).2.1).parts = b.parts
          rw [ha]
        · change ((twoColorPartitionEquiv n
            ((twoColorPartitionEquiv n).symm ⟨k, b, r⟩)).2.2).parts = r.parts
          rw [ha] }
  have hcard : (overlinedRedSet R O n).card =
      ∑ k : Fin (n + 1), Fintype.card (Nat.Partition k.1) *
        ∑ r : Nat.Partition (n - k.1),
          if ∀ m ∈ r.parts, R m then 2 ^ (r.parts.toFinset.filter O).card else 0 := by
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.card_prod, Fintype.card_sigma]
    simp only [Fintype.card_coe, Finset.card_powerset]
    have hsub : (∑ x : {r : Nat.Partition (n - k.1) // ∀ m ∈ r.parts, R m},
          2 ^ (x.1.parts.toFinset.filter O).card) =
        ∑ r : Nat.Partition (n - k.1),
          if ∀ m ∈ r.parts, R m then 2 ^ (r.parts.toFinset.filter O).card else 0 := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun r : Nat.Partition (n - k.1) ↦
          ∀ m ∈ r.parts, R m) (by simp)
        (fun r : Nat.Partition (n - k.1) ↦ 2 ^ (r.parts.toFinset.filter O).card),
        Finset.sum_filter]
    rw [hsub]
  rw [hcard, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (Nat.Partition.partitionSeries ℤ).coeff i *
      (Nat.Partition.genFun (overlinedRedWeight R O)).coeff j) n,
    ← Fin.sum_univ_eq_sum_range _ (n + 1)]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.Partition.coeff_partitionSeries, Nat.Partition.coeff_genFun]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hr : ∀ m ∈ r.parts, R m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h, Finsupp.prod, Multiset.toFinsupp_support]
    have hprod : ∏ i ∈ r.parts.toFinset, overlinedRedWeight R O i (r.parts.toFinsupp i) =
        ∏ i ∈ r.parts.toFinset, (if O i then (2 : ℤ) else 1) :=
      Finset.prod_congr rfl fun i hi ↦ by
        simp [overlinedRedWeight, hr i (Multiset.mem_toFinset.mp hi)]
    rw [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
    push Not at hr
    obtain ⟨i, hi, hRi⟩ := hr
    refine (Finset.prod_eq_zero (i := i) ?_ ?_).symm
    · rw [Multiset.toFinsupp_support, Multiset.mem_toFinset]; exact hi
    · simp [overlinedRedWeight, hRi]

private theorem genFun_overlinedRedWeight_mul_tprod (R O : ℕ → Prop) [DecidablePred R]
    [DecidablePred O] :
    Nat.Partition.genFun (overlinedRedWeight R O) *
        (∏' i : ℕ, if R (i + 1) then 1 - (X : ℤ⟦X⟧) ^ (i + 1) else 1) =
      ∏' i : ℕ, if R (i + 1) ∧ O (i + 1) then 1 + (X : ℤ⟦X⟧) ^ (i + 1) else 1 := by
  rw [Nat.Partition.genFun_eq_tprod, PowerSeries.tprod_mul_tprod]
  · refine congrArg tprod (funext fun i ↦ ?_)
    by_cases hR : R (i + 1)
    · set q : ℤ⟦X⟧ := (X : ℤ⟦X⟧) ^ (i + 1)
      have hq : PowerSeries.constantCoeff q = 0 := by simp [q]
      have hs := PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero hq
      have hgeom :=
        PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hq
      have htail : (∑' j : ℕ, q ^ (j + 1)) = (∑' j : ℕ, q ^ j) - 1 := by
        have h0 := hs.tsum_eq_zero_add
        rw [pow_zero] at h0
        exact eq_sub_of_add_eq' h0.symm
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hR h]
      have hqpow : ∀ j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)) = q ^ (j + 1) :=
        fun j ↦ pow_mul _ _ _
      by_cases hO : O (i + 1)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hR, hO⟩ h]
        have hw : ∀ j, overlinedRedWeight R O (i + 1) (j + 1) = 2 := fun j ↦ by
          simp [overlinedRedWeight, hR, hO]
        simp_rw [hqpow, hw, Algebra.smul_def, map_ofNat]
        have hs1 : Summable fun j : ℕ ↦ q ^ (j + 1) := hs.comp_injective Nat.succ_injective
        rw [(hs1.hasSum.mul_left (2 : ℤ⟦X⟧)).tsum_eq, htail]
        calc (1 + 2 * ((∑' j : ℕ, q ^ j) - 1)) * (1 - q)
            = 2 * ((∑' j : ℕ, q ^ j) * (1 - q)) - (1 - q) := by ring
          _ = 1 + q := by rw [hgeom]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hO]
        have hw : ∀ j, overlinedRedWeight R O (i + 1) (j + 1) = 1 := fun j ↦ by
          simp [overlinedRedWeight, hR, hO]
        simp_rw [hqpow, hw, Algebra.smul_def, map_one, one_mul]
        have h0 := hs.tsum_eq_zero_add
        rw [pow_zero] at h0
        rw [← h0, hgeom]
    · have hw : ∀ j, overlinedRedWeight R O (i + 1) (j + 1) = 0 := fun j ↦ by
        simp [overlinedRedWeight, hR]
      simp_rw [hw, Algebra.smul_def, map_zero, zero_mul, tsum_zero, add_zero]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hR,
        ite_eq_right_iff.mpr fun h ↦ absurd h.1 hR, mul_one]
  · intro d; refine ⟨d, fun i hi ↦ ?_⟩
    rw [add_sub_cancel_left, PowerSeries.X_pow_dvd_iff]
    intro k hk
    have hs := (Nat.Partition.summable_genFun_term (overlinedRedWeight R O) i).hasSum
    rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff] at hs
    rw [← (hs k).tsum_eq]
    exact (tsum_congr (g := fun _ ↦ (0 : ℤ)) fun j ↦ by
      rw [Algebra.smul_def, eq_intCast, PowerSeries.coeff_intCast_mul, PowerSeries.coeff_X_pow,
        ite_eq_right_iff.mpr fun h ↦ by nlinarith, mul_zero]).trans tsum_zero
  · intro d; refine ⟨d, fun i hi ↦ ?_⟩
    split_ifs
    · rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))
    · simp

private theorem tprod_ite_mod16 (s : ℤ) (f : ℕ → Prop) [DecidablePred f]
    (hf : ∀ m, f (m % 16) ↔ f m) :
    (∏' i : ℕ, if f (i + 1) then 1 + s • (X : ℤ⟦X⟧) ^ (i + 1) else 1) =
      ∏ r ∈ Finset.range 16,
        if f (r + 1) then ∏' n : ℕ, (1 + s • (X : ℤ⟦X⟧) ^ (16 * n + (r + 1))) else 1 := by
  rw [PowerSeries.tprod_eq_prod_range_tprod_mul_add (NeZero.ne 16)]
  · refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hper : ∀ n : ℕ, f (16 * n + r + 1) ↔ f (r + 1) := fun n ↦ by
      rw [← hf (16 * n + r + 1), ← hf (r + 1), show 16 * n + r + 1 = 16 * n + (r + 1) by omega,
        Nat.mul_add_mod]
    by_cases hr : f (r + 1)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h]
      exact congrArg tprod (funext fun n ↦ by
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ((hper n).mpr hr) h, add_assoc])
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
      rw [congrArg tprod (funext fun n ↦ ite_eq_right_iff.mpr fun h ↦
        absurd ((hper n).mp h) hr), tprod_one]
  · intro d; refine ⟨d, fun i hi ↦ ?_⟩
    split_ifs
    · rw [add_sub_cancel_left, zsmul_eq_mul]
      exact dvd_mul_of_dvd_right (pow_dvd_pow (X : ℤ⟦X⟧) (by omega)) (s : ℤ⟦X⟧)
    · simp

private theorem tprod_ite_mod16_sub (f : ℕ → Prop) [DecidablePred f]
    (hf : ∀ m, f (m % 16) ↔ f m) :
    (∏' i : ℕ, if f (i + 1) then (1 - (X : ℤ⟦X⟧) ^ (i + 1)) else 1) =
      ∏ r ∈ Finset.range 16,
        if f (r + 1) then ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * n + (r + 1))) else 1 := by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using tprod_ite_mod16 (-1) f hf

private theorem tprod_ite_mod16_add (f : ℕ → Prop) [DecidablePred f]
    (hf : ∀ m, f (m % 16) ↔ f m) :
    (∏' i : ℕ, if f (i + 1) then (1 + (X : ℤ⟦X⟧) ^ (i + 1)) else 1) =
      ∏ r ∈ Finset.range 16,
        if f (r + 1) then ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (16 * n + (r + 1))) else 1 := by
  simpa only [one_smul] using tprod_ite_mod16 1 f hf

private theorem prod_range_16 {M : Type*} [CommMonoid M] (g : ℕ → M) :
    ∏ r ∈ Finset.range 16, g r =
      g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 *
        g 8 * g 9 * g 10 * g 11 * g 12 * g 13 * g 14 * g 15 := by
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]

private theorem tprod_even_split_mod16 :
    (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (n + 1)))) =
      (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * n + 2))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * n + 4))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * n + 6))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * n + 8))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * n + 10))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * n + 12))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * n + 14))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * (n + 1)))) := by
  have hf : ∀ (r : ℕ) (k : ℕ → ℕ), (∀ n : ℕ, 2 * (8 * n + r + 1) = k n) →
      (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (8 * n + r + 1)))) =
        ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (k n)) := fun r k hk ↦
    congrArg tprod (funext fun n ↦ by rw [hk n])
  rw [PowerSeries.tprod_eq_prod_range_tprod_mul_add (NeZero.ne 8)]
  · simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    rw [hf 0 (fun n ↦ 16 * n + 2) (fun n ↦ by omega),
      hf 1 (fun n ↦ 16 * n + 4) (fun n ↦ by omega),
      hf 2 (fun n ↦ 16 * n + 6) (fun n ↦ by omega),
      hf 3 (fun n ↦ 16 * n + 8) (fun n ↦ by omega),
      hf 4 (fun n ↦ 16 * n + 10) (fun n ↦ by omega),
      hf 5 (fun n ↦ 16 * n + 12) (fun n ↦ by omega),
      hf 6 (fun n ↦ 16 * n + 14) (fun n ↦ by omega),
      hf 7 (fun n ↦ 16 * (n + 1)) (fun n ↦ by omega)]
  · intro d; refine ⟨d, fun i hi ↦ ?_⟩
    rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))

private theorem tprod_even_not_dvd16_mul :
    (∏' i : ℕ, if Even (i + 1) ∧ ¬ 16 ∣ (i + 1) then
        1 - (X : ℤ⟦X⟧) ^ (i + 1) else 1) *
      (∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * (k + 1)))) =
      ∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (k + 1))) := by
  rw [tprod_ite_mod16_sub (fun m ↦ Even m ∧ ¬ 16 ∣ m) (fun m ↦ by
      simp [Nat.even_iff, Nat.dvd_iff_mod_eq_zero,
        Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16)]),
    prod_range_16, tprod_even_split_mod16]
  simp only [Nat.even_iff, Nat.dvd_iff_mod_eq_zero]
  norm_num

private theorem tprod_even_not_six_ten_mul :
    (∏' i : ℕ, if Even (i + 1) ∧ ¬ ((i + 1) % 16 = 6 ∨ (i + 1) % 16 = 10 ∨
        (i + 1) % 16 = 0) then 1 - (X : ℤ⟦X⟧) ^ (i + 1) else 1) *
      ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * (n + 1)))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * n + 6))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * n + 10)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (n + 1))) := by
  rw [tprod_ite_mod16_sub (fun m ↦ Even m ∧ ¬ (m % 16 = 6 ∨ m % 16 = 10 ∨ m % 16 = 0))
      (fun m ↦ by simp [Nat.even_iff, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16)]),
    prod_range_16, tprod_even_split_mod16]
  simp only [Nat.even_iff]
  norm_num; ring

private theorem tprod_even_not_two_fourteen_mul :
    (∏' i : ℕ, if Even (i + 1) ∧ ¬ ((i + 1) % 16 = 2 ∨ (i + 1) % 16 = 14 ∨
        (i + 1) % 16 = 0) then 1 - (X : ℤ⟦X⟧) ^ (i + 1) else 1) *
      ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * (n + 1)))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * n + 2))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * n + 14)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (n + 1))) := by
  rw [tprod_ite_mod16_sub (fun m ↦ Even m ∧ ¬ (m % 16 = 2 ∨ m % 16 = 14 ∨ m % 16 = 0))
      (fun m ↦ by simp [Nat.even_iff, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16)]),
    prod_range_16, tprod_even_split_mod16]
  simp only [Nat.even_iff]
  norm_num; ring

private theorem tprod_mod16_six_ten_add :
    (∏' i : ℕ, if (Even (i + 1) ∧ ¬ 16 ∣ (i + 1)) ∧
        ((i + 1) % 16 = 6 ∨ (i + 1) % 16 = 10) then 1 + (X : ℤ⟦X⟧) ^ (i + 1) else 1) =
      (∏' k : ℕ, (1 + (X : ℤ⟦X⟧) ^ (16 * k + 6))) *
        (∏' k : ℕ, (1 + (X : ℤ⟦X⟧) ^ (16 * k + 10))) := by
  rw [tprod_ite_mod16_add
      (fun m ↦ (Even m ∧ ¬ 16 ∣ m) ∧ (m % 16 = 6 ∨ m % 16 = 10))
      (fun m ↦ by
        simp [Nat.even_iff, Nat.dvd_iff_mod_eq_zero,
          Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16)]),
    prod_range_16]
  simp only [Nat.even_iff, Nat.dvd_iff_mod_eq_zero]
  norm_num

private theorem tprod_mod16_two_fourteen_add :
    (∏' i : ℕ, if (Even (i + 1) ∧ ¬ 16 ∣ (i + 1)) ∧
        ((i + 1) % 16 = 2 ∨ (i + 1) % 16 = 14) then 1 + (X : ℤ⟦X⟧) ^ (i + 1) else 1) =
      (∏' k : ℕ, (1 + (X : ℤ⟦X⟧) ^ (16 * k + 2))) *
        (∏' k : ℕ, (1 + (X : ℤ⟦X⟧) ^ (16 * k + 14))) := by
  rw [tprod_ite_mod16_add
      (fun m ↦ (Even m ∧ ¬ 16 ∣ m) ∧ (m % 16 = 2 ∨ m % 16 = 14))
      (fun m ↦ by
        simp [Nat.even_iff, Nat.dvd_iff_mod_eq_zero,
          Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16)]),
    prod_range_16]
  simp only [Nat.even_iff, Nat.dvd_iff_mod_eq_zero]
  norm_num

private theorem overlinedRedSeries_mul_denom_eq (R O : ℕ → Prop) [DecidablePred R]
    [DecidablePred O] {E F : ℤ⟦X⟧}
    (hR : (∏' i : ℕ, if R (i + 1) then 1 - (X : ℤ⟦X⟧) ^ (i + 1) else 1) * E =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (n + 1))))
    (hO : (∏' i : ℕ, if R (i + 1) ∧ O (i + 1) then 1 + (X : ℤ⟦X⟧) ^ (i + 1) else 1) = F) :
    (PowerSeries.mk fun n ↦ ((overlinedRedSet R O n).card : ℤ)) *
        ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (n + 1)))) ^ 2) =
      F * E := by
  have hS : (PowerSeries.mk fun n ↦ ((overlinedRedSet R O n).card : ℤ)) =
      Nat.Partition.partitionSeries ℤ *
        Nat.Partition.genFun (overlinedRedWeight R O) := by
    ext n; rw [PowerSeries.coeff_mk, card_overlinedRedSet_eq_coeff]
  have hgen := genFun_overlinedRedWeight_mul_tprod R O
  calc (PowerSeries.mk fun n ↦ ((overlinedRedSet R O n).card : ℤ)) *
        ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (n + 1)))) ^ 2)
      = (Nat.Partition.partitionSeries ℤ *
          ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))) *
            (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (n + 1)))))) *
          (Nat.Partition.genFun (overlinedRedWeight R O) *
            (∏' i : ℕ, if R (i + 1) then 1 - (X : ℤ⟦X⟧) ^ (i + 1) else 1)) * E := by
        rw [hS, sq (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (n + 1))))]
        nth_rw 1 [← hR]; ring
    _ = F * E := by
        rw [← PowerSeries.expand_pentagonalSeries_eq_tprod (R := ℤ) (NeZero.ne 2),
          PowerSeries.tprod_one_sub_odd_mul_expand_two,
          Nat.Partition.partitionSeries_mul_pentagonalSeries, hgen, hO, one_mul]

private theorem coeff_six_eq_of_unit_mul_dvd {D U E : ℤ⟦X⟧} {d : ℕ}
    (hU : PowerSeries.constantCoeff U = 1) (hDU : D * U = E)
    (hEd : X ^ d ∣ E) : X ^ d ∣ D ∧ D.coeff d = E.coeff d := by
  have hUi : IsUnit U := PowerSeries.isUnit_iff_constantCoeff.mpr (hU ▸ isUnit_one)
  have hD : D = E * Ring.inverse U := eq_ringInverse_mul_of_mul_eq hUi hDU
  have hDd : X ^ d ∣ D := hD ▸ dvd_mul_of_dvd_left hEd _
  refine ⟨hDd, ?_⟩
  have hc : ∀ k < d, D.coeff k = 0 := fun k hk ↦ PowerSeries.X_pow_dvd_iff.mp hDd k hk
  rw [← hDU, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ D.coeff i * U.coeff j) d, Finset.sum_range_succ,
    Finset.sum_eq_zero (fun k hk ↦ by rw [hc k (Finset.mem_range.mp hk), zero_mul]),
    zero_add, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, hU, mul_one]

private theorem card_filter_color_blue_eq_overlined (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    (Finset.univ.filter fun π : TwoColorPartition n ↦
        ∀ x ∈ π.parts, (Odd x.size ∨ P x.size) → x.color = .blue).card =
      (overlinedRedSet (fun m ↦ Even m ∧ ¬ P m) (fun _ ↦ False) n).card := by
  refine Finset.card_bij (fun π _ ↦ (π, ∅)) ?_ (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1) ?_
  · intro π hπ
    rw [mem_overlinedRedSet]
    refine ⟨fun x hx hnot ↦ ?_, Finset.empty_subset _⟩
    apply (Finset.mem_filter.mp hπ).2 x hx
    by_contra hnone
    push Not at hnone
    exact hnot ⟨hnone.1, hnone.2⟩
  · rintro ⟨π, S⟩ hp
    obtain ⟨hπ, hS⟩ := mem_overlinedRedSet.mp hp
    have hSe : S = ∅ := by simpa using hS
    subst hSe
    refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx hcond ↦ hπ x hx ?_⟩, rfl⟩
    intro ⟨he, hn⟩
    rcases hcond with ho | hm
    · exact absurd ho (Nat.not_odd_iff_even.mpr he)
    · exact hn hm

end CombinatorialBridge

/-! ### Literal Corollaries 1 & 2, Disproofs, Non-Vacuity, and Impossibility -/

section LiteralCorollaries

/-- Literal Corollary 1 predicate: odd parts and parts
`≡ 6, 10, 0 (mod 16)` appear only in blue. -/
def IsCor1Literal {n : ℕ} (π : TwoColorPartition n) : Prop :=
  ∀ x ∈ π.parts, (Odd x.size ∨ x.size % 16 = 6 ∨ x.size % 16 = 10 ∨ x.size % 16 = 0) →
    x.color = .blue

theorem IsCor1Literal_def {n : ℕ} (π : TwoColorPartition n) :
    IsCor1Literal π ↔
      ∀ x ∈ π.parts, (Odd x.size ∨ x.size % 16 = 6 ∨ x.size % 16 = 10 ∨ x.size % 16 = 0) →
        x.color = .blue := by
  dsimp [IsCor1Literal]; rfl

@[simp, grind =]
theorem isCor1Literal_iff {n : ℕ} {π : TwoColorPartition n} :
    IsCor1Literal π ↔
      ∀ x ∈ π.parts, (Odd x.size ∨ x.size % 16 = 6 ∨ x.size % 16 = 10 ∨ x.size % 16 = 0) →
        x.color = .blue := by
  dsimp [IsCor1Literal]; rfl

instance instDecidableIsCor1Literal {n : ℕ} (π : TwoColorPartition n) :
    Decidable (IsCor1Literal π) :=
  inferInstanceAs (Decidable (∀ x ∈ π.parts,
    (Odd x.size ∨ x.size % 16 = 6 ∨ x.size % 16 = 10 ∨ x.size % 16 = 0) → x.color = .blue))

/-- Finite set of two-color partitions of `n` satisfying `IsCor1Literal`. -/
def cor1LiteralSet (n : ℕ) : Finset (TwoColorPartition n) :=
  Finset.univ.filter IsCor1Literal

theorem cor1LiteralSet_def (n : ℕ) : cor1LiteralSet n = Finset.univ.filter IsCor1Literal := by
  dsimp [cor1LiteralSet]

@[simp, grind =]
theorem mem_cor1LiteralSet {n : ℕ} {π : TwoColorPartition n} :
    π ∈ cor1LiteralSet n ↔ IsCor1Literal π := by
  simp [cor1LiteralSet_def]

/-- Counting function for literal Corollary 1. -/
def cor1LiteralCount (n : ℕ) : ℕ := (cor1LiteralSet n).card

theorem cor1LiteralCount_def (n : ℕ) : cor1LiteralCount n = (cor1LiteralSet n).card := by
  dsimp [cor1LiteralCount]

/-- Non-vacuity witness for `cor1LiteralSet` at `n = 6` with an unrestricted even red part `2` and
a blue part `4`. -/
theorem exists_mem_cor1LiteralSet :
    ∃ π : TwoColorPartition 6, π ∈ cor1LiteralSet 6 ∧ π.parts ≠ 0 := by
  refine ⟨TwoColorPartition.ofList 6 [⟨2, .red⟩, ⟨4, .blue⟩] (by decide) (by decide), ?_, ?_⟩
  · rw [mem_cor1LiteralSet, isCor1Literal_iff]
    intro x hx hcond
    simp only [TwoColorPartition.ofList_parts, Multiset.mem_coe, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exfalso; rcases hcond with h | h | h | h <;> simp_all [Nat.odd_iff]
    · rfl
  · simp

/-- Literal Corollary 2 predicate: odd parts and parts
`≡ 2, 14, 0 (mod 16)` appear only in blue. -/
def IsCor2Literal {m : ℕ} (π : TwoColorPartition m) : Prop :=
  ∀ x ∈ π.parts, (Odd x.size ∨ x.size % 16 = 2 ∨ x.size % 16 = 14 ∨ x.size % 16 = 0) →
    x.color = .blue

theorem IsCor2Literal_def {m : ℕ} (π : TwoColorPartition m) :
    IsCor2Literal π ↔
      ∀ x ∈ π.parts, (Odd x.size ∨ x.size % 16 = 2 ∨ x.size % 16 = 14 ∨ x.size % 16 = 0) →
        x.color = .blue := by
  dsimp [IsCor2Literal]; rfl

@[simp, grind =]
theorem isCor2Literal_iff {m : ℕ} {π : TwoColorPartition m} :
    IsCor2Literal π ↔
      ∀ x ∈ π.parts, (Odd x.size ∨ x.size % 16 = 2 ∨ x.size % 16 = 14 ∨ x.size % 16 = 0) →
        x.color = .blue := by
  dsimp [IsCor2Literal]; rfl

instance instDecidableIsCor2Literal {m : ℕ} (π : TwoColorPartition m) :
    Decidable (IsCor2Literal π) :=
  inferInstanceAs (Decidable (∀ x ∈ π.parts,
    (Odd x.size ∨ x.size % 16 = 2 ∨ x.size % 16 = 14 ∨ x.size % 16 = 0) → x.color = .blue))

/-- Finite set for literal Corollary 2: partitions of `n - 1` when `0 < n`, and `∅` when
`n = 0`. -/
def cor2LiteralSet (n : ℕ) : Finset (TwoColorPartition (n - 1)) :=
  if n = 0 then ∅ else Finset.univ.filter IsCor2Literal

theorem cor2LiteralSet_def (n : ℕ) :
    cor2LiteralSet n = if n = 0 then ∅ else Finset.univ.filter IsCor2Literal := by
  dsimp [cor2LiteralSet]

@[simp]
theorem cor2LiteralSet_zero : cor2LiteralSet 0 = ∅ := by simp [cor2LiteralSet_def]

@[simp, grind =]
theorem mem_cor2LiteralSet {n : ℕ} {π : TwoColorPartition (n - 1)} :
    π ∈ cor2LiteralSet n ↔ 0 < n ∧ IsCor2Literal π := by
  cases n with
  | zero => simp [cor2LiteralSet_def]
  | succ k => simp [cor2LiteralSet_def]

/-- Counting function for literal Corollary 2. -/
def cor2LiteralCount (n : ℕ) : ℕ := (cor2LiteralSet n).card

theorem cor2LiteralCount_def (n : ℕ) : cor2LiteralCount n = (cor2LiteralSet n).card := by
  dsimp [cor2LiteralCount]

@[simp]
theorem cor2LiteralCount_zero : cor2LiteralCount 0 = 0 := by simp [cor2LiteralCount_def]

/-- Non-vacuity witness for `cor2LiteralSet` at `n = 5` (`n - 1 = 4`) with an unrestricted red
part `4`. -/
theorem exists_mem_cor2LiteralSet :
    ∃ π : TwoColorPartition (5 - 1), π ∈ cor2LiteralSet 5 ∧ π.parts ≠ 0 := by
  refine ⟨TwoColorPartition.ofList 4 [⟨4, .red⟩] (by decide) (by decide), ?_, ?_⟩
  · rw [mem_cor2LiteralSet]; refine ⟨by decide, fun x hx hcond ↦ ?_⟩
    simp only [TwoColorPartition.ofList_parts, Multiset.mem_coe, List.mem_singleton] at hx
    subst hx; rcases hcond with h | h | h | h <;> simp_all [Nat.odd_iff]
  · simp

private theorem cor1LiteralCount_eq_overlined (n : ℕ) :
    cor1LiteralCount n = (overlinedRedSet
      (fun m ↦ Even m ∧ ¬ (m % 16 = 6 ∨ m % 16 = 10 ∨ m % 16 = 0))
      (fun _ ↦ False) n).card := by
  rw [cor1LiteralCount_def, cor1LiteralSet_def]
  exact card_filter_color_blue_eq_overlined (fun m ↦ m % 16 = 6 ∨ m % 16 = 10 ∨ m % 16 = 0) n

private theorem cor2LiteralCount_succ_eq_overlined (k : ℕ) :
    cor2LiteralCount (k + 1) = (overlinedRedSet
      (fun m ↦ Even m ∧ ¬ (m % 16 = 2 ∨ m % 16 = 14 ∨ m % 16 = 0))
      (fun _ ↦ False) k).card := by
  rw [cor2LiteralCount_def, cor2LiteralSet_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k)]
  exact card_filter_color_blue_eq_overlined (fun m ↦ m % 16 = 2 ∨ m % 16 = 14 ∨ m % 16 = 0) k

/-- Exact evaluation `cor1LiteralCount 6 = 22` (whereas `F_0(6) = 24`). -/
theorem cor1LiteralCount_six : cor1LiteralCount 6 = 22 := by
  let R₁ : ℕ → Prop := fun m ↦ Even m ∧ ¬ (m % 16 = 6 ∨ m % 16 = 10 ∨ m % 16 = 0)
  let O₁ : ℕ → Prop := fun _ ↦ False
  let S : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ ((overlinedRedSet R₁ O₁ n).card : ℤ)
  let U : ℤ⟦X⟧ := (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))) *
    (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (n + 1)))) ^ 2
  let P : ℤ⟦X⟧ := (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * (n + 1)))) *
    (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (16 * n + 6))) *
    (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (16 * n + 10)))
  let Q : ℤ⟦X⟧ := (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * (n + 1)))) *
    (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * n + 6))) *
    (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * n + 10)))
  have hR1 : (∏' i : ℕ, if R₁ (i + 1) then 1 - (X : ℤ⟦X⟧) ^ (i + 1) else 1) * Q =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (n + 1))) := tprod_even_not_six_ten_mul
  have hO1 : (∏' i : ℕ, if R₁ (i + 1) ∧ O₁ (i + 1) then 1 + (X : ℤ⟦X⟧) ^ (i + 1) else 1) =
      1 := by simp [O₁]
  have hSU : S * U = Q := by
    have hmul := overlinedRedSeries_mul_denom_eq R₁ O₁ hR1 hO1
    rw [one_mul] at hmul; exact hmul
  have hdiff : (f0Series ℤ - S) * U = P - Q := by
    rw [sub_mul, f0Series_mul_tprod_eq, hSU]
  have hdvd : X ^ 6 ∣ P - Q := by
    have hsub := dvd_sub
      (dvd_trans (pow_dvd_pow (X : ℤ⟦X⟧) (by decide : 6 ≤ 7)) X_pow_7_dvd_repaired_rhs1)
      (dvd_trans (pow_dvd_pow (X : ℤ⟦X⟧) (by decide : 6 ≤ 7)) X_pow_7_dvd_literal_rhs1)
    rw [show (P - (1 + (X : ℤ⟦X⟧) ^ 6)) - (Q - (1 - (X : ℤ⟦X⟧) ^ 6)) =
        P - Q - 2 * (X : ℤ⟦X⟧) ^ 6 by ring] at hsub
    simpa using dvd_add hsub (dvd_mul_left ((X : ℤ⟦X⟧) ^ 6) 2)
  have hc := (coeff_six_eq_of_unit_mul_dvd tprod_mod_denom_constantCoeff hdiff hdvd).2
  dsimp only [S, P, Q] at hc
  rw [map_sub, map_sub, coeff_f0Series, F0_six,
    coeff_eq_of_X_pow_dvd_sub X_pow_7_dvd_repaired_rhs1,
    coeff_eq_of_X_pow_dvd_sub X_pow_7_dvd_literal_rhs1] at hc
  simp only [PowerSeries.coeff_mk, map_add, map_sub, PowerSeries.coeff_one,
    PowerSeries.coeff_X_pow] at hc
  norm_num at hc
  rw [cor1LiteralCount_eq_overlined 6,
    card_overlinedRedSet_congr (R₂ := R₁) (O₂ := O₁) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) 6]
  omega

/-- **Disproof of literal Corollary 1** at `n = 6`: `24 ≠ 22`. -/
theorem literal_corF0_false : F0 6 ≠ cor1LiteralCount 6 := by
  rw [F0_six, cor1LiteralCount_six]; decide

/-- Literal Corollary 1 fails as a universal statement in `n`. -/
theorem not_forall_F0_eq_cor1LiteralCount : ¬ ∀ n : ℕ, F0 n = cor1LiteralCount n :=
  fun h ↦ literal_corF0_false (h 6)

/-- Exact evaluation `cor2LiteralCount 3 = 2` (whereas `F_1(3) = 4`). -/
theorem cor2LiteralCount_three : cor2LiteralCount 3 = 2 := by
  let R₂ : ℕ → Prop := fun m ↦ Even m ∧ ¬ (m % 16 = 2 ∨ m % 16 = 14 ∨ m % 16 = 0)
  let O₂ : ℕ → Prop := fun _ ↦ False
  let S : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ ((overlinedRedSet R₂ O₂ n).card : ℤ)
  let U : ℤ⟦X⟧ := (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))) *
    (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (n + 1)))) ^ 2
  let P : ℤ⟦X⟧ := (X : ℤ⟦X⟧) * (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * (n + 1)))) *
    (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (16 * n + 2))) *
    (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (16 * n + 14)))
  let Q₀ : ℤ⟦X⟧ := (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * (n + 1)))) *
    (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * n + 2))) *
    (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * n + 14)))
  let Q : ℤ⟦X⟧ := (X : ℤ⟦X⟧) * (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * (n + 1)))) *
    (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * n + 2))) *
    (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * n + 14)))
  have hR2 : (∏' i : ℕ, if R₂ (i + 1) then 1 - (X : ℤ⟦X⟧) ^ (i + 1) else 1) * Q₀ =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (n + 1))) := tprod_even_not_two_fourteen_mul
  have hO2 : (∏' i : ℕ, if R₂ (i + 1) ∧ O₂ (i + 1) then 1 + (X : ℤ⟦X⟧) ^ (i + 1) else 1) =
      1 := by simp [O₂]
  have hXSU : ((X : ℤ⟦X⟧) * S) * U = Q := by
    have hSU := overlinedRedSeries_mul_denom_eq R₂ O₂ hR2 hO2
    rw [one_mul] at hSU
    dsimp only [S, U, Q₀, Q] at hSU ⊢
    rw [mul_assoc (X : ℤ⟦X⟧) S U, hSU]; ring
  have hdiff : (f1Series ℤ - (X : ℤ⟦X⟧) * S) * U = P - Q := by
    rw [sub_mul, f1Series_mul_tprod_eq, hXSU]
  have hdvd : X ^ 3 ∣ P - Q := by
    have hsub := dvd_sub
      (dvd_trans (pow_dvd_pow (X : ℤ⟦X⟧) (by decide : 3 ≤ 4)) X_pow_4_dvd_repaired_rhs2)
      (dvd_trans (pow_dvd_pow (X : ℤ⟦X⟧) (by decide : 3 ≤ 4)) X_pow_4_dvd_literal_rhs2)
    rw [show (P - ((X : ℤ⟦X⟧) + (X : ℤ⟦X⟧) ^ 3)) - (Q - ((X : ℤ⟦X⟧) - (X : ℤ⟦X⟧) ^ 3)) =
        P - Q - 2 * (X : ℤ⟦X⟧) ^ 3 by ring] at hsub
    simpa using dvd_add hsub (dvd_mul_left ((X : ℤ⟦X⟧) ^ 3) 2)
  have hc := (coeff_six_eq_of_unit_mul_dvd tprod_mod_denom_constantCoeff hdiff hdvd).2
  have hXS : ((X : ℤ⟦X⟧) * S).coeff 3 = S.coeff 2 := by
    rw [← pow_one (X : ℤ⟦X⟧), PowerSeries.coeff_X_pow_mul']; simp
  dsimp only [S, P, Q] at hc hXS
  rw [map_sub, map_sub, coeff_f1Series, F1_three, hXS,
    coeff_eq_of_X_pow_dvd_sub X_pow_4_dvd_repaired_rhs2,
    coeff_eq_of_X_pow_dvd_sub X_pow_4_dvd_literal_rhs2] at hc
  simp only [PowerSeries.coeff_mk, map_add, map_sub, PowerSeries.coeff_X,
    PowerSeries.coeff_X_pow] at hc
  norm_num at hc
  rw [cor2LiteralCount_succ_eq_overlined 2,
    card_overlinedRedSet_congr (R₂ := R₂) (O₂ := O₂) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) 2]
  omega

/-- **Disproof of literal Corollary 2** at `n = 3`: `4 ≠ 2`. -/
theorem literal_corF1_false : F1 3 ≠ cor2LiteralCount 3 := by
  rw [F1_three, cor2LiteralCount_three]; decide

/-- Literal Corollary 2 fails as a universal statement in `n`. -/
theorem not_forall_F1_eq_cor2LiteralCount : ¬ ∀ n : ℕ, F1 n = cor2LiteralCount n :=
  fun h ↦ literal_corF1_false (h 3)

/-- No pure two-color restriction on even part sizes (with all odd parts restricted to blue)
can count `F_0(6) = 24`: any such family at `n = 6` has cardinality at most `23`. -/
theorem no_pure_twoColor_congruence_for_F0_card_le (S : ℕ → Prop) [DecidablePred S] :
    (Finset.univ.filter fun π : TwoColorPartition 6 ↦
      ∀ x ∈ π.parts, (Odd x.size ∨ S x.size) → x.color = .blue).card ≤ 23 := by
  have hsub : (Finset.univ.filter fun π : TwoColorPartition 6 ↦
      ∀ x ∈ π.parts, (Odd x.size ∨ S x.size) → x.color = .blue) ⊆
      Finset.univ.filter fun π : TwoColorPartition 6 ↦
        ∀ x ∈ π.parts, (Odd x.size ∨ False) → x.color = .blue := by
    intro π hπ
    rw [Finset.mem_filter] at hπ ⊢
    exact ⟨Finset.mem_univ _, fun x hx h ↦ hπ.2 x hx (Or.inl (h.resolve_right False.elim))⟩
  refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
  have hbij := (card_filter_color_blue_eq_overlined (fun _ ↦ False) 6).trans
    (card_overlinedRedSet_congr (R₂ := Even) (O₂ := fun _ ↦ False)
      (fun m ↦ by simp) (fun _ ↦ Iff.rfl) 6)
  rw [hbij]
  let G : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ ((overlinedRedSet Even (fun _ ↦ False) n).card : ℤ)
  let U : ℤ⟦X⟧ := (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))) *
    (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (n + 1)))) ^ 2
  let P : ℤ⟦X⟧ := (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * (n + 1)))) *
    (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (16 * n + 6))) *
    (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (16 * n + 10)))
  have hEven : (∏' i : ℕ, if Even (i + 1) then 1 - (X : ℤ⟦X⟧) ^ (i + 1) else 1) * 1 =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (n + 1))) := by
    rw [mul_one, PowerSeries.tprod_eq_prod_range_tprod_mul_add (NeZero.ne 2)]
    · simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      have h0 : (∏' n : ℕ, if Even (2 * n + 0 + 1) then 1 - (X : ℤ⟦X⟧) ^ (2 * n + 0 + 1)
          else 1) = 1 := by
        rw [congrArg tprod (funext fun n ↦ ite_eq_right_iff.mpr fun h ↦ by
          rw [Nat.even_iff] at h; omega), tprod_one]
      have h1 : (∏' n : ℕ, if Even (2 * n + 1 + 1) then 1 - (X : ℤ⟦X⟧) ^ (2 * n + 1 + 1)
          else 1) = ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (n + 1))) :=
        congrArg tprod (funext fun n ↦ by
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (by rw [Nat.even_iff]; omega) h,
            show 2 * n + 1 + 1 = 2 * (n + 1) by omega])
      rw [h0, h1, one_mul]
    · intro d; refine ⟨d, fun i hi ↦ ?_⟩
      split_ifs
      · rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))
      · simp
  have hO : (∏' i : ℕ, if Even (i + 1) ∧ False then 1 + (X : ℤ⟦X⟧) ^ (i + 1) else 1) =
      1 := by simp
  have hGU : G * U = 1 := by
    have hmul := overlinedRedSeries_mul_denom_eq Even (fun _ ↦ False) hEven hO
    rw [mul_one] at hmul; exact hmul
  have hdiff : (f0Series ℤ - G) * U = P - 1 := by
    rw [sub_mul, f0Series_mul_tprod_eq, hGU]
  have hdvd : X ^ 6 ∣ P - 1 := by
    have h7 := dvd_trans (pow_dvd_pow (X : ℤ⟦X⟧) (by decide : 6 ≤ 7)) X_pow_7_dvd_repaired_rhs1
    rw [show P - (1 + (X : ℤ⟦X⟧) ^ 6) = (P - 1) - (X : ℤ⟦X⟧) ^ 6 by ring] at h7
    simpa using dvd_add h7 (dvd_refl ((X : ℤ⟦X⟧) ^ 6))
  have hc := (coeff_six_eq_of_unit_mul_dvd tprod_mod_denom_constantCoeff hdiff hdvd).2
  dsimp only [G, P] at hc
  rw [map_sub, map_sub, coeff_f0Series, F0_six,
    coeff_eq_of_X_pow_dvd_sub X_pow_7_dvd_repaired_rhs1] at hc
  simp only [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow] at hc
  norm_num at hc
  omega

/-- Impossibility theorem for `F_0(6)`: no predicate `S : ℕ → Prop` selecting which even part
sizes are restricted to blue yields `F_0(6) = 24`. -/
theorem no_pure_twoColor_congruence_for_F0 (S : ℕ → Prop) [DecidablePred S] :
    (Finset.univ.filter fun π : TwoColorPartition 6 ↦
      ∀ x ∈ π.parts, (Odd x.size ∨ S x.size) → x.color = .blue).card ≠ F0 6 := by
  have hle := no_pure_twoColor_congruence_for_F0_card_le S
  rw [F0_six]; omega

end LiteralCorollaries

/-! ### Repaired Overlined Combinatorial Corollaries 1 & 2 -/

section RepairedCorollaries

private theorem blue_odd_or_dvd16_iff {n : ℕ} (π : TwoColorPartition n) :
    (∀ x ∈ π.parts, (Odd x.size ∨ 16 ∣ x.size) → x.color = .blue) ↔
      (∀ x ∈ π.parts, ¬ (Even x.size ∧ ¬ 16 ∣ x.size) → x.color = .blue) := by
  constructor
  · intro h x hx hnot
    apply h x hx
    by_contra hnone; push Not at hnone
    exact hnot ⟨hnone.1, hnone.2⟩
  · intro h x hx hcond
    apply h x hx
    rintro ⟨he, hd⟩
    rcases hcond with ho | hd'
    · exact absurd ho (Nat.not_odd_iff_even.mpr he)
    · exact hd hd'

private def swapColor : PartColor → PartColor
  | .red => .blue
  | .blue => .red

private theorem swapColor_swapColor (c : PartColor) : swapColor (swapColor c) = c := by
  cases c <;> rfl

private theorem swapColor_eq_red_iff (c : PartColor) : swapColor c = .red ↔ c = .blue := by
  cases c <;> decide

private theorem swapColor_eq_blue_iff (c : PartColor) : swapColor c = .blue ↔ c = .red := by
  cases c <;> decide

private def swapColorOn (O : ℕ → Prop) [DecidablePred O] (x : ColoredPart) : ColoredPart :=
  if O x.size then ⟨x.size, swapColor x.color⟩ else x

private theorem swapColorOn_size (O : ℕ → Prop) [DecidablePred O] (x : ColoredPart) :
    (swapColorOn O x).size = x.size := by
  dsimp [swapColorOn]; split_ifs <;> rfl

private theorem swapColorOn_idem (O : ℕ → Prop) [DecidablePred O] (x : ColoredPart) :
    swapColorOn O (swapColorOn O x) = x := by
  dsimp [swapColorOn]
  by_cases h : O x.size
  · simp [h, swapColor_swapColor]
  · simp [h]

private def swapPartitionOn (O : ℕ → Prop) [DecidablePred O] {n : ℕ}
    (π : TwoColorPartition n) : TwoColorPartition n where
  parts := π.parts.map (swapColorOn O)
  parts_pos hx := by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    simpa [swapColorOn_size] using π.parts_pos hy
  parts_sum := by
    rw [Multiset.map_map]
    have hcomp : ColoredPart.size ∘ swapColorOn O = ColoredPart.size :=
      funext (swapColorOn_size O)
    rw [hcomp, π.parts_sum]

private theorem swapPartitionOn_idem (O : ℕ → Prop) [DecidablePred O] {n : ℕ}
    (π : TwoColorPartition n) : swapPartitionOn O (swapPartitionOn O π) = π := by
  refine TwoColorPartition.ext ?_
  dsimp [swapPartitionOn]
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id π.parts]
  exact Multiset.map_congr rfl fun x _ ↦ swapColorOn_idem O x

private def overlinedBlueSet (R O : ℕ → Prop) [DecidablePred R] [DecidablePred O] (n : ℕ) :
    Finset (TwoColorPartition n × Finset ℕ) :=
  (Finset.univ ×ˢ (Finset.range (n + 1)).powerset).filter fun p ↦
    (∀ x ∈ p.1.parts, ¬ R x.size → x.color = .blue) ∧
      p.2 ⊆ ((p.1.parts.filter fun x ↦ x.color = .blue).map ColoredPart.size).toFinset.filter O

private theorem mem_overlinedBlueSet {R O : ℕ → Prop} [DecidablePred R] [DecidablePred O]
    {n : ℕ} {p : TwoColorPartition n × Finset ℕ} :
    p ∈ overlinedBlueSet R O n ↔
      (∀ x ∈ p.1.parts, ¬ R x.size → x.color = .blue) ∧
        p.2 ⊆
          ((p.1.parts.filter fun x ↦ x.color = .blue).map ColoredPart.size).toFinset.filter O := by
  simp only [overlinedBlueSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_powerset, and_iff_right_iff_imp]
  intro ⟨_, hsub⟩ m hm
  rw [Finset.mem_range]
  have hm' := Finset.mem_filter.mp (hsub hm)
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hm'.1)
  exact Nat.lt_succ_of_le (TwoColorPartition.le_of_mem_parts (Multiset.mem_of_mem_filter hx))

private theorem swap_mem_overlinedRed_of_mem_overlinedBlue {R O : ℕ → Prop} [DecidablePred R]
    [DecidablePred O] (hOR : ∀ m, O m → R m) {n : ℕ} {p : TwoColorPartition n × Finset ℕ}
    (hp : p ∈ overlinedBlueSet R O n) :
    (swapPartitionOn O p.1, p.2) ∈ overlinedRedSet R O n := by
  obtain ⟨hπ, hS⟩ := mem_overlinedBlueSet.mp hp
  rw [mem_overlinedRedSet]
  refine ⟨fun y hy hR ↦ ?_, fun m hm ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    rw [swapColorOn_size] at hR
    have hO : ¬ O x.size := fun h ↦ hR (hOR _ h)
    simpa [swapColorOn, hO] using hπ x hx hR
  · have hm' := Finset.mem_filter.mp (hS hm)
    obtain ⟨x, hx, hsz⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hm'.1)
    have hmem := Multiset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ?_, hm'.2⟩
    refine Multiset.mem_map.mpr ⟨swapColorOn O x, Multiset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Multiset.mem_map.mpr ⟨x, hmem.1, rfl⟩
    · have hOx : O x.size := hsz ▸ hm'.2
      simpa [swapColorOn, hOx, swapColor_eq_red_iff] using hmem.2
    · rw [swapColorOn_size, hsz]

private theorem swap_mem_overlinedBlue_of_mem_overlinedRed {R O : ℕ → Prop} [DecidablePred R]
    [DecidablePred O] (hOR : ∀ m, O m → R m) {n : ℕ} {q : TwoColorPartition n × Finset ℕ}
    (hq : q ∈ overlinedRedSet R O n) :
    (swapPartitionOn O q.1, q.2) ∈ overlinedBlueSet R O n := by
  obtain ⟨hπ, hS⟩ := mem_overlinedRedSet.mp hq
  rw [mem_overlinedBlueSet]
  refine ⟨fun y hy hR ↦ ?_, fun m hm ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    rw [swapColorOn_size] at hR
    have hO : ¬ O x.size := fun h ↦ hR (hOR _ h)
    simpa [swapColorOn, hO] using hπ x hx hR
  · have hm' := Finset.mem_filter.mp (hS hm)
    obtain ⟨x, hx, hsz⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hm'.1)
    have hmem := Multiset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ?_, hm'.2⟩
    refine Multiset.mem_map.mpr ⟨swapColorOn O x, Multiset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Multiset.mem_map.mpr ⟨x, hmem.1, rfl⟩
    · have hOx : O x.size := hsz ▸ hm'.2
      simpa [swapColorOn, hOx, swapColor_eq_blue_iff] using hmem.2
    · rw [swapColorOn_size, hsz]

private theorem card_overlinedBlueSet_eq_overlinedRedSet {R O : ℕ → Prop} [DecidablePred R]
    [DecidablePred O] (hOR : ∀ m, O m → R m) (n : ℕ) :
    (overlinedBlueSet R O n).card = (overlinedRedSet R O n).card := by
  refine Finset.card_bij (fun p _ ↦ (swapPartitionOn O p.1, p.2))
    (fun p hp ↦ swap_mem_overlinedRed_of_mem_overlinedBlue hOR hp) ?_ ?_
  · intro p₁ _ p₂ _ h
    have hp := Prod.ext_iff.mp h
    have h1 : p₁.1 = p₂.1 := by
      have hs := congrArg (swapPartitionOn O) hp.1
      simpa [swapPartitionOn_idem] using hs
    exact Prod.ext h1 hp.2
  · intro q hq
    refine ⟨(swapPartitionOn O q.1, q.2),
      swap_mem_overlinedBlue_of_mem_overlinedRed hOR hq, ?_⟩
    exact Prod.ext (swapPartitionOn_idem O q.1) rfl

/-- Repaired Corollary 1 predicate: odd parts and parts `16 ∣ x.size` occur only in blue, and `S`
is a set of distinct blue part sizes `≡ 6, 10 (mod 16)` whose first occurrences are overlined. -/
def IsRepairedCor1 {n : ℕ} (π : TwoColorPartition n) (S : Finset ℕ) : Prop :=
  (∀ x ∈ π.parts, (Odd x.size ∨ 16 ∣ x.size) → x.color = .blue) ∧
    S ⊆ ((π.parts.filter fun x ↦ x.color = .blue).map ColoredPart.size).toFinset.filter
      fun m ↦ m % 16 = 6 ∨ m % 16 = 10

theorem IsRepairedCor1_def {n : ℕ} (π : TwoColorPartition n) (S : Finset ℕ) :
    IsRepairedCor1 π S ↔
      (∀ x ∈ π.parts, (Odd x.size ∨ 16 ∣ x.size) → x.color = .blue) ∧
        S ⊆ ((π.parts.filter fun x ↦ x.color = .blue).map ColoredPart.size).toFinset.filter
          fun m ↦ m % 16 = 6 ∨ m % 16 = 10 := by
  dsimp [IsRepairedCor1]; rfl

@[grind =]
theorem isRepairedCor1_iff {n : ℕ} {π : TwoColorPartition n} {S : Finset ℕ} :
    IsRepairedCor1 π S ↔
      (∀ x ∈ π.parts, (Odd x.size ∨ 16 ∣ x.size) → x.color = .blue) ∧
        S ⊆ ((π.parts.filter fun x ↦ x.color = .blue).map ColoredPart.size).toFinset.filter
          fun m ↦ m % 16 = 6 ∨ m % 16 = 10 := by
  dsimp [IsRepairedCor1]; rfl

instance instDecidableIsRepairedCor1 {n : ℕ} (π : TwoColorPartition n) (S : Finset ℕ) :
    Decidable (IsRepairedCor1 π S) :=
  inferInstanceAs (Decidable
    ((∀ x ∈ π.parts, (Odd x.size ∨ 16 ∣ x.size) → x.color = .blue) ∧
      S ⊆ ((π.parts.filter fun x ↦ x.color = .blue).map ColoredPart.size).toFinset.filter
        fun m ↦ m % 16 = 6 ∨ m % 16 = 10))

/-- Repaired Corollary 1 finite family at `n`. -/
def repairedCor1Set (n : ℕ) : Finset (TwoColorPartition n × Finset ℕ) :=
  (Finset.univ ×ˢ (Finset.range (n + 1)).powerset).filter fun p ↦ IsRepairedCor1 p.1 p.2

theorem repairedCor1Set_def (n : ℕ) :
    repairedCor1Set n =
      (Finset.univ ×ˢ (Finset.range (n + 1)).powerset).filter fun p ↦ IsRepairedCor1 p.1 p.2 := by
  dsimp [repairedCor1Set]

@[simp, grind =]
theorem mem_repairedCor1Set {n : ℕ} {p : TwoColorPartition n × Finset ℕ} :
    p ∈ repairedCor1Set n ↔ IsRepairedCor1 p.1 p.2 := by
  simp only [repairedCor1Set_def, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    true_and, Finset.mem_powerset, and_iff_right_iff_imp]
  intro h m hm
  rw [Finset.mem_range]
  have hm' := Finset.mem_filter.mp (h.2 hm)
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hm'.1)
  exact Nat.lt_succ_of_le (TwoColorPartition.le_of_mem_parts (Multiset.mem_of_mem_filter hx))

/-- Counting function for repaired Corollary 1. -/
def repairedCor1Count (n : ℕ) : ℕ := (repairedCor1Set n).card

theorem repairedCor1Count_def (n : ℕ) : repairedCor1Count n = (repairedCor1Set n).card := by
  dsimp [repairedCor1Count]

/-- Non-vacuity witness for `repairedCor1Set` at `n = 6` with an overlined blue `6`. -/
theorem exists_mem_repairedCor1Set :
    ∃ p : TwoColorPartition 6 × Finset ℕ, p ∈ repairedCor1Set 6 ∧ p.2 = {6} := by
  refine ⟨(TwoColorPartition.ofList 6 [⟨6, .blue⟩] (by decide) (by decide), {6}), ?_, rfl⟩
  rw [mem_repairedCor1Set, isRepairedCor1_iff]
  refine ⟨fun x hx hcond ↦ ?_, ?_⟩
  · simp only [TwoColorPartition.ofList_parts, Multiset.mem_coe, List.mem_singleton] at hx
    subst hx; rfl
  · intro m hm
    simp only [Finset.mem_singleton] at hm
    subst hm; simp [TwoColorPartition.ofList_parts]

/-- **Repaired Corollary 1**: `F_0(n)` equals `repairedCor1Count n` for every `n : ℕ`. -/
theorem F0_eq_repairedCor1Count (n : ℕ) : F0 n = repairedCor1Count n := by
  let R₁ : ℕ → Prop := fun m ↦ Even m ∧ ¬ 16 ∣ m
  let O₁ : ℕ → Prop := fun m ↦ m % 16 = 6 ∨ m % 16 = 10
  have hOR₁ : ∀ m, O₁ m → R₁ m := fun m hm ↦ by
    dsimp [O₁, R₁] at hm ⊢
    rw [Nat.even_iff, Nat.dvd_iff_mod_eq_zero]
    omega
  have heq : repairedCor1Set n = overlinedBlueSet R₁ O₁ n := by
    ext ⟨π, S⟩
    rw [mem_repairedCor1Set, mem_overlinedBlueSet, isRepairedCor1_iff]
    exact and_congr (blue_odd_or_dvd16_iff π) Iff.rfl
  let G : ℤ⟦X⟧ := PowerSeries.mk fun k ↦ ((overlinedRedSet R₁ O₁ k).card : ℤ)
  let U : ℤ⟦X⟧ := (∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * k + 1))) *
    (∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (k + 1)))) ^ 2
  have hR1 : (∏' i : ℕ, if R₁ (i + 1) then 1 - (X : ℤ⟦X⟧) ^ (i + 1) else 1) *
      (∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * (k + 1)))) =
      ∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (k + 1))) := tprod_even_not_dvd16_mul
  have hO1 : (∏' i : ℕ, if R₁ (i + 1) ∧ O₁ (i + 1) then 1 + (X : ℤ⟦X⟧) ^ (i + 1) else 1) =
      (∏' k : ℕ, (1 + (X : ℤ⟦X⟧) ^ (16 * k + 6))) *
        (∏' k : ℕ, (1 + (X : ℤ⟦X⟧) ^ (16 * k + 10))) := tprod_mod16_six_ten_add
  have hGU : G * U = f0Series ℤ * U := by
    have hmul := overlinedRedSeries_mul_denom_eq R₁ O₁ hR1 hO1
    dsimp only [G, U]
    rw [f0Series_mul_tprod_eq, hmul]
    ring
  have hGf := eq_ringInverse_mul_of_mul_eq (isUnit_tprod_mod_denom (R := ℤ)) hGU
  dsimp only [U] at hGf
  rw [mul_assoc, Ring.mul_inverse_cancel _ (isUnit_tprod_mod_denom (R := ℤ)), mul_one] at hGf
  have hc := congrArg (PowerSeries.coeff n) hGf
  rw [PowerSeries.coeff_mk, coeff_f0Series] at hc
  rw [repairedCor1Count_def, heq, card_overlinedBlueSet_eq_overlinedRedSet hOR₁ n]
  exact Int.ofNat.inj hc.symm

/-- Repaired Corollary 2 predicate: on `TwoColorPartition m`, odd parts and parts `16 ∣ x.size`
occur only in blue, and `S` marks distinct blue parts `≡ 2, 14 (mod 16)` with optional overline.
-/
def IsRepairedCor2 {m : ℕ} (π : TwoColorPartition m) (S : Finset ℕ) : Prop :=
  (∀ x ∈ π.parts, (Odd x.size ∨ 16 ∣ x.size) → x.color = .blue) ∧
    S ⊆ ((π.parts.filter fun x ↦ x.color = .blue).map ColoredPart.size).toFinset.filter
      fun r ↦ r % 16 = 2 ∨ r % 16 = 14

theorem IsRepairedCor2_def {m : ℕ} (π : TwoColorPartition m) (S : Finset ℕ) :
    IsRepairedCor2 π S ↔
      (∀ x ∈ π.parts, (Odd x.size ∨ 16 ∣ x.size) → x.color = .blue) ∧
        S ⊆ ((π.parts.filter fun x ↦ x.color = .blue).map ColoredPart.size).toFinset.filter
          fun r ↦ r % 16 = 2 ∨ r % 16 = 14 := by
  dsimp [IsRepairedCor2]; rfl

@[grind =]
theorem isRepairedCor2_iff {m : ℕ} {π : TwoColorPartition m} {S : Finset ℕ} :
    IsRepairedCor2 π S ↔
      (∀ x ∈ π.parts, (Odd x.size ∨ 16 ∣ x.size) → x.color = .blue) ∧
        S ⊆ ((π.parts.filter fun x ↦ x.color = .blue).map ColoredPart.size).toFinset.filter
          fun r ↦ r % 16 = 2 ∨ r % 16 = 14 := by
  dsimp [IsRepairedCor2]; rfl

instance instDecidableIsRepairedCor2 {m : ℕ} (π : TwoColorPartition m) (S : Finset ℕ) :
    Decidable (IsRepairedCor2 π S) :=
  inferInstanceAs (Decidable
    ((∀ x ∈ π.parts, (Odd x.size ∨ 16 ∣ x.size) → x.color = .blue) ∧
      S ⊆ ((π.parts.filter fun x ↦ x.color = .blue).map ColoredPart.size).toFinset.filter
        fun r ↦ r % 16 = 2 ∨ r % 16 = 14))

/-- Repaired Corollary 2 finite family: partitions of `n - 1` with overlined blue parts when
`0 < n`, and `∅` when `n = 0`. -/
def repairedCor2Set (n : ℕ) : Finset (TwoColorPartition (n - 1) × Finset ℕ) :=
  if n = 0 then ∅
  else (Finset.univ ×ˢ (Finset.range n).powerset).filter fun p ↦ IsRepairedCor2 p.1 p.2

theorem repairedCor2Set_def (n : ℕ) :
    repairedCor2Set n = if n = 0 then ∅
      else (Finset.univ ×ˢ (Finset.range n).powerset).filter fun p ↦ IsRepairedCor2 p.1 p.2 := by
  dsimp [repairedCor2Set]

@[simp]
theorem repairedCor2Set_zero : repairedCor2Set 0 = ∅ := by simp [repairedCor2Set_def]

@[simp, grind =]
theorem mem_repairedCor2Set {n : ℕ} {p : TwoColorPartition (n - 1) × Finset ℕ} :
    p ∈ repairedCor2Set n ↔ 0 < n ∧ IsRepairedCor2 p.1 p.2 := by
  cases n with
  | zero => simp [repairedCor2Set_def]
  | succ k =>
    simp only [repairedCor2Set_def, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_powerset,
      Nat.succ_pos, and_iff_right_iff_imp]
    intro h m hm
    rw [Finset.mem_range]
    have hm' := Finset.mem_filter.mp (h.2 hm)
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hm'.1)
    exact Nat.lt_succ_of_le (TwoColorPartition.le_of_mem_parts (Multiset.mem_of_mem_filter hx))

/-- Counting function for repaired Corollary 2. -/
def repairedCor2Count (n : ℕ) : ℕ := (repairedCor2Set n).card

theorem repairedCor2Count_def (n : ℕ) : repairedCor2Count n = (repairedCor2Set n).card := by
  dsimp [repairedCor2Count]

@[simp]
theorem repairedCor2Count_zero : repairedCor2Count 0 = 0 := by simp [repairedCor2Count_def]

/-- Non-vacuity witness for `repairedCor2Set` at `n = 3` (`n - 1 = 2`) with an overlined blue
`2`. -/
theorem exists_mem_repairedCor2Set :
    ∃ p : TwoColorPartition (3 - 1) × Finset ℕ, p ∈ repairedCor2Set 3 ∧ p.2 = {2} := by
  refine ⟨(TwoColorPartition.ofList 2 [⟨2, .blue⟩] (by decide) (by decide), {2}), ?_, rfl⟩
  rw [mem_repairedCor2Set, isRepairedCor2_iff]
  refine ⟨by decide, fun x hx hcond ↦ ?_, ?_⟩
  · simp only [TwoColorPartition.ofList_parts, Multiset.mem_coe, List.mem_singleton] at hx
    subst hx; rfl
  · intro m hm
    simp only [Finset.mem_singleton] at hm
    subst hm; simp [TwoColorPartition.ofList_parts]

/-- **Repaired Corollary 2**: `F_1(n)` equals `repairedCor2Count n` for every `n : ℕ`. -/
theorem F1_eq_repairedCor2Count (n : ℕ) : F1 n = repairedCor2Count n := by
  cases n with
  | zero => rw [F1_zero, repairedCor2Count_zero]
  | succ m =>
    let R₂ : ℕ → Prop := fun k ↦ Even k ∧ ¬ 16 ∣ k
    let O₂ : ℕ → Prop := fun k ↦ k % 16 = 2 ∨ k % 16 = 14
    have hOR₂ : ∀ k, O₂ k → R₂ k := fun k hk ↦ by
      dsimp [O₂, R₂] at hk ⊢
      rw [Nat.even_iff, Nat.dvd_iff_mod_eq_zero]
      omega
    have heq : repairedCor2Set (m + 1) = overlinedBlueSet R₂ O₂ m := by
      ext ⟨π, S⟩
      rw [mem_repairedCor2Set, mem_overlinedBlueSet, isRepairedCor2_iff]
      simp only [Nat.succ_pos, true_and]
      exact and_congr (blue_odd_or_dvd16_iff π) Iff.rfl
    let G : ℤ⟦X⟧ := PowerSeries.mk fun k ↦ ((overlinedRedSet R₂ O₂ k).card : ℤ)
    let U : ℤ⟦X⟧ := (∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * k + 1))) *
      (∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (k + 1)))) ^ 2
    have hR2 : (∏' i : ℕ, if R₂ (i + 1) then 1 - (X : ℤ⟦X⟧) ^ (i + 1) else 1) *
        (∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * (k + 1)))) =
        ∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (k + 1))) := tprod_even_not_dvd16_mul
    have hO2 : (∏' i : ℕ, if R₂ (i + 1) ∧ O₂ (i + 1) then 1 + (X : ℤ⟦X⟧) ^ (i + 1) else 1) =
        (∏' k : ℕ, (1 + (X : ℤ⟦X⟧) ^ (16 * k + 2))) *
          (∏' k : ℕ, (1 + (X : ℤ⟦X⟧) ^ (16 * k + 14))) := tprod_mod16_two_fourteen_add
    have hXGU : ((X : ℤ⟦X⟧) * G) * U = f1Series ℤ * U := by
      have hmul := overlinedRedSeries_mul_denom_eq R₂ O₂ hR2 hO2
      dsimp only [G, U]
      rw [f1Series_mul_tprod_eq, mul_assoc (X : ℤ⟦X⟧) G U, hmul]
      ring
    have hGf := eq_ringInverse_mul_of_mul_eq (isUnit_tprod_mod_denom (R := ℤ)) hXGU
    dsimp only [U] at hGf
    rw [mul_assoc, Ring.mul_inverse_cancel _ (isUnit_tprod_mod_denom (R := ℤ)), mul_one] at hGf
    have hc := congrArg (PowerSeries.coeff (m + 1)) hGf
    have hXG : ((X : ℤ⟦X⟧) * G).coeff (m + 1) = G.coeff m := by
      rw [← pow_one (X : ℤ⟦X⟧), PowerSeries.coeff_X_pow_mul']; simp
    rw [hXG, PowerSeries.coeff_mk, coeff_f1Series] at hc
    rw [repairedCor2Count_def, congrArg Finset.card heq,
      card_overlinedBlueSet_eq_overlinedRedSet hOR₂ m]
    exact Int.ofNat.inj hc.symm

end RepairedCorollaries

end Papers.arxiv_2512_23391
