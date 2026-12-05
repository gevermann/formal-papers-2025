module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sela Fried, Toufik Mansour, Mark Shattuck,
   "Counting k-ary words by number of adjacency differences of a prescribed size",
   arXiv:2504.03013, https://arxiv.org/abs/2504.03013. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03013.SetPartitionsGFDecomp

/-!
# Generating Function $P_k(x; q)$ and the $s = 1$ Remark

This module proves the section product formula, the closed product and field-inverse forms of
$P_k(x; q)$ for $s \ge 2$ and $k \ge s + 1$, its specialization at $q = 1$ recovering the Stirling
column generating function, and the adjusted $s = 1$ formula with its equality to the
Mansour--Shattuck formula (Section 4 of `main.tex`,
`arXiv:2504.03013`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_03013

open scoped Polynomial PowerSeries

private theorem smul_X_eq_C_mul_X {R : Type*} [CommSemiring R] (c : R) :
    c • (PowerSeries.X : R⟦X⟧) = PowerSeries.C c * PowerSeries.X := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_C_mul]

/-! ## Section product formula and main generating function for $s \ge 2$ -/

private theorem prod_Icc_decomp {M : Type*} [CommMonoid M] {k s k' k'' : ℕ}
    (hs : 1 ≤ s) (hk'1 : 1 ≤ k') (hk'' : 1 ≤ k'') (hk : k = k' + s * k'')
    (f : ℕ → M) :
    (∏ j ∈ Finset.Icc (s + 1) (k - 1), f j) =
      (∏ l ∈ Finset.Icc 1 (k'' - 1), ∏ i ∈ Finset.Icc 1 s, f (l * s + i)) *
        (∏ r ∈ Finset.Icc 1 (k' - 1), f (k'' * s + r)) := by
  have hsplit : Finset.Icc (s + 1) (k - 1) =
      Finset.Icc (s + 1) (k'' * s) ∪ Finset.Icc (k'' * s + 1) (k - 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union]
    have hmul : s * k'' = k'' * s := mul_comm s k''
    have hle : s ≤ k'' * s := Nat.le_mul_of_pos_left s hk''
    omega
  have hdisj : Disjoint (Finset.Icc (s + 1) (k'' * s)) (Finset.Icc (k'' * s + 1) (k - 1)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_Icc] at hj1 hj2
    omega
  rw [hsplit, Finset.prod_union hdisj]
  congr 1
  · rw [← Finset.prod_product']
    symm
    refine Finset.prod_bij (fun p _ ↦ p.1 * s + p.2)
      (fun p hp ↦ by
        simp only [Finset.mem_product, Finset.mem_Icc] at hp ⊢
        rcases hp with ⟨⟨hl1, hl2⟩, ⟨hi1, hi2⟩⟩
        have h1 : s + 1 ≤ p.1 * s + p.2 := by nlinarith
        have h2 : p.1 * s + p.2 ≤ k'' * s := by
          have : (p.1 + 1) * s ≤ k'' * s := Nat.mul_le_mul_right s (by omega)
          nlinarith
        exact ⟨h1, h2⟩)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        simp only [Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
        have hdiv1 : (p₁.1 * s + p₁.2 - 1) / s = p₁.1 := by
          have : p₁.1 * s + p₁.2 - 1 = (p₁.2 - 1) + p₁.1 * s := by omega
          rw [this, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt (by omega), zero_add]
        have hdiv2 : (p₂.1 * s + p₂.2 - 1) / s = p₂.1 := by
          have : p₂.1 * s + p₂.2 - 1 = (p₂.2 - 1) + p₂.1 * s := by omega
          rw [this, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt (by omega), zero_add]
        have h1 : p₁.1 = p₂.1 := by rw [← hdiv1, ← hdiv2, heq]
        rw [h1] at heq
        exact Prod.ext h1 (by omega))
      (fun j hj ↦ by
        simp only [Finset.mem_Icc] at hj
        let l := (j - 1) / s
        let i := (j - 1) % s + 1
        have hdm : s * l + (j - 1) % s = j - 1 := Nat.div_add_mod (j - 1) s
        have hmod : (j - 1) % s < s := Nat.mod_lt _ hs
        have hl1 : 1 ≤ l := by
          have : s ≤ j - 1 := by omega
          exact (Nat.le_div_iff_mul_le hs).mpr (by omega)
        have hl2 : l ≤ k'' - 1 := by
          have hlt : j - 1 < k'' * s := by omega
          have hdivlt : l < k'' := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          omega
        refine ⟨(l, i), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hl1, hl2⟩,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
        dsimp only [l, i]
        have hmul : (j - 1) / s * s = s * l := mul_comm _ _
        omega)
      (fun _ _ ↦ rfl)
  · symm
    refine Finset.prod_bij (fun r _ ↦ k'' * s + r)
      (fun r hr ↦ by
        simp only [Finset.mem_Icc] at hr ⊢
        have hmul : s * k'' = k'' * s := mul_comm s k''
        omega)
      (fun _ _ _ _ heq ↦ by omega)
      (fun j hj ↦ by
        simp only [Finset.mem_Icc] at hj
        have hmul : s * k'' = k'' * s := mul_comm s k''
        exact ⟨j - k'' * s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ ↦ rfl)

/-- Section product formula for $P_k(x; q)$ in denominator-free form over any commutative ring. -/
theorem gfpartite2_prod (R : Type*) [CommRing R] {k s k' k'' : ℕ}
    (hs : 2 ≤ s) (hk'1 : 1 ≤ k') (hk'' : 1 ≤ k'') (hk : k = k' + s * k'')
    (q : R) :
    (∏ j ∈ Finset.Icc 1 s, (1 - (j : R) • PowerSeries.X)) * partitionAscGenFun R k s q =
      PowerSeries.X ^ k * (1 + PowerSeries.C (q - 1) * PowerSeries.X) * sectionE R k s q *
        (∏ l ∈ Finset.Icc 1 (k'' - 1), ∏ i ∈ Finset.Icc 1 s, sectionEPrime R (l * s + i) s q) *
        (∏ r ∈ Finset.Icc 1 (k' - 1), sectionEPrime R (k'' * s + r) s q) := by
  have hsk : s + 1 ≤ k := by nlinarith
  rw [prod_one_sub_mul_partitionAscGenFun_eq_sectionE R hs hsk q,
    prod_Icc_decomp (by omega : 1 ≤ s) hk'1 hk'' hk (fun j ↦ sectionEPrime R j s q)]
  ring

/-- Section product formula for $P_k(x; q)$ in inverse form over a field $K$. -/
theorem gfpartite2_field (K : Type*) [Field K] {k s k' k'' : ℕ}
    (hs : 2 ≤ s) (hk'1 : 1 ≤ k') (hk'' : 1 ≤ k'') (hk : k = k' + s * k'')
    (q : K) :
    partitionAscGenFun K k s q =
      PowerSeries.X ^ k * (1 + PowerSeries.C (q - 1) * PowerSeries.X) * sectionE K k s q *
        (∏ j ∈ Finset.Icc 1 s, (1 - (j : K) • PowerSeries.X))⁻¹ *
        (∏ l ∈ Finset.Icc 1 (k'' - 1), ∏ i ∈ Finset.Icc 1 s, sectionEPrime K (l * s + i) s q) *
        (∏ r ∈ Finset.Icc 1 (k' - 1), sectionEPrime K (k'' * s + r) s q) := by
  have hc1 : PowerSeries.constantCoeff
      (∏ j ∈ Finset.Icc 1 s, (1 - (j : K) • (PowerSeries.X : K⟦X⟧))) ≠ 0 := by
    rw [map_prod]
    have : (∏ j ∈ Finset.Icc 1 s,
        PowerSeries.constantCoeff (1 - (j : K) • (PowerSeries.X : K⟦X⟧))) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by simp [smul_X_eq_C_mul_X]
    rw [this]
    exact one_ne_zero
  have hprod := gfpartite2_prod K hs hk'1 hk'' hk q
  calc
    partitionAscGenFun K k s q
        = ((∏ j ∈ Finset.Icc 1 s, (1 - (j : K) • PowerSeries.X))⁻¹ *
            (∏ j ∈ Finset.Icc 1 s, (1 - (j : K) • PowerSeries.X))) *
            partitionAscGenFun K k s q := by
          rw [PowerSeries.inv_mul_cancel _ hc1, one_mul]
    _ = (∏ j ∈ Finset.Icc 1 s, (1 - (j : K) • PowerSeries.X))⁻¹ *
          ((∏ j ∈ Finset.Icc 1 s, (1 - (j : K) • PowerSeries.X)) *
            partitionAscGenFun K k s q) := by ring
    _ = _ := by rw [hprod]; ring

private theorem partDenomD_mul_sectionEPrime_of_decomp {R : Type*} [CommRing R] {s l i : ℕ}
    (hs : 1 ≤ s) (hl : 1 ≤ l) (hi1 : 1 ≤ i) (his : i ≤ s) (q : R) :
    partDenomD R (l * s + i) s q * sectionEPrime R (l * s + i) s q =
      (1 + PowerSeries.C (1 - q) * PowerSeries.X) *
        (1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (if i = s then l + 2 else l + 1)) := by
  let z : R⟦X⟧ := PowerSeries.C (1 - q) * PowerSeries.X
  have hnegz : -z = PowerSeries.C (q - 1) * PowerSeries.X := by
    dsimp only [z]
    rw [map_sub, map_sub, map_one]
    ring
  have hdecomp : l * s + i = i + s * l := by ring
  have hE := partDenomD_mul_sectionE (R := R) hs hi1 his hdecomp q
  rw [sectionEPrime_def, ← mul_assoc, hE]
  have hdet_eq :
      (1 + z) * (1 + (-z) *
        (matB R⟦X⟧ (l * s + i - s + 1) s (Fin.last (l * s + i - s)) z).det) =
      1 - (-z) ^ (if i = s then l + 2 else l + 1) := by
    by_cases his_eq : i = s
    · rw [his_eq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hlast : (matB R⟦X⟧ (l * s + s - s + 1) s (Fin.last (l * s + s - s)) z).det =
          (matB R⟦X⟧ (l * s + 1) s ⟨l * s + 1 - 1, by omega⟩ z).det := by
        have hm : l * s + s - s = l * s := by omega
        rw [hm]
        rfl
      rw [hlast]
      have hB := one_add_mul_det_matB_diag (R := R⟦X⟧) l 1 hs le_rfl hs z
      calc
        (1 + z) * (1 + (-z) * (matB R⟦X⟧ (l * s + 1) s ⟨l * s + 1 - 1, by omega⟩ z).det)
            = (1 + z) + (-z) * ((1 + z) *
                (matB R⟦X⟧ (l * s + 1) s ⟨l * s + 1 - 1, by omega⟩ z).det) := by ring
        _ = (1 + z) + (-z) * (1 - (-z) ^ (l + 1)) := by rw [hB]
        _ = 1 - (-z) ^ (l + 2) := by rw [pow_succ']; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h his_eq)]
      have hsub : l * s + i - s = (l - 1) * s + i := by
        have : l * s = (l - 1) * s + s := by
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
        omega
      have hlast : (matB R⟦X⟧ (l * s + i - s + 1) s (Fin.last (l * s + i - s)) z).det =
          (matB R⟦X⟧ ((l - 1) * s + (i + 1)) s ⟨(l - 1) * s + (i + 1) - 1, by omega⟩ z).det := by
        rw [hsub]
        rfl
      rw [hlast]
      have hB := one_add_mul_det_matB_diag (R := R⟦X⟧) (l - 1) (i + 1) hs (by omega) (by omega) z
      have hl1 : l - 1 + 1 = l := by omega
      rw [hl1] at hB
      calc
        (1 + z) * (1 + (-z) *
            (matB R⟦X⟧ ((l - 1) * s + (i + 1)) s ⟨(l - 1) * s + (i + 1) - 1, by omega⟩ z).det)
            = (1 + z) + (-z) * ((1 + z) *
                (matB R⟦X⟧ ((l - 1) * s + (i + 1)) s
                  ⟨(l - 1) * s + (i + 1) - 1, by omega⟩ z).det) := by ring
        _ = (1 + z) + (-z) * (1 - (-z) ^ l) := by rw [hB]
        _ = 1 - (-z) ^ (l + 1) := by rw [pow_succ']; ring
  change (1 + z) ^ 2 * (1 + PowerSeries.C (q - 1) * PowerSeries.X *
      (matB R⟦X⟧ (l * s + i - s + 1) s (Fin.last (l * s + i - s)) z).det) =
    (1 + z) * (1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (if i = s then l + 2 else l + 1))
  rw [← hnegz, sq, mul_assoc, hdet_eq]

/-- Product form of the generating function $P_k(x; q)$ over any commutative ring $R$, correcting
the extra parenthesis typo `(1+(1-q))x)` in the source statement to `(1+(1-q)x)`. -/
theorem partitionAscGenFun_prod_formula (R : Type*) [CommRing R] {k s k' k'' : ℕ}
    (hs : 2 ≤ s) (hk'1 : 1 ≤ k') (hk's : k' ≤ s) (hk'' : 1 ≤ k'') (hk : k = k' + s * k'')
    (q : R) :
    (∏ j ∈ Finset.Icc 1 s, (1 - (j : R) • PowerSeries.X)) *
      (∏ j ∈ Finset.Icc (s + 1) k, partDenomD R j s q) * partitionAscGenFun R k s q =
      PowerSeries.X ^ k * (1 + PowerSeries.C (q - 1) * PowerSeries.X) *
        (1 + PowerSeries.C (1 - q) * PowerSeries.X) ^ (k - s + 1) *
        (1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (k'' + 1)) ^ (k' - 1) *
        ∏ l ∈ Finset.Icc 1 (k'' - 1),
          ((1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (l + 1)) ^ (s - 1) *
            (1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (l + 2))) := by
  have hsk : s + 1 ≤ k := by nlinarith
  have hD_split :
      (∏ j ∈ Finset.Icc (s + 1) k, partDenomD R j s q) =
        partDenomD R k s q *
          (∏ l ∈ Finset.Icc 1 (k'' - 1), ∏ i ∈ Finset.Icc 1 s, partDenomD R (l * s + i) s q) *
          (∏ r ∈ Finset.Icc 1 (k' - 1), partDenomD R (k'' * s + r) s q) := by
    have hlast : Finset.Icc (s + 1) k = insert k (Finset.Icc (s + 1) (k - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hlast, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega),
      prod_Icc_decomp (by omega : 1 ≤ s) hk'1 hk'' hk (fun j ↦ partDenomD R j s q),
      mul_assoc]
  have hgf2 := gfpartite2_prod R hs hk'1 hk'' hk q
  have hEk := partDenomD_mul_sectionE (R := R) (by omega : 1 ≤ s) hk'1 hk's hk q
  have hblock1 :
      (∏ l ∈ Finset.Icc 1 (k'' - 1), ∏ i ∈ Finset.Icc 1 s, partDenomD R (l * s + i) s q) *
        (∏ l ∈ Finset.Icc 1 (k'' - 1), ∏ i ∈ Finset.Icc 1 s, sectionEPrime R (l * s + i) s q) =
      (1 + PowerSeries.C (1 - q) * PowerSeries.X) ^ ((k'' - 1) * s) *
        ∏ l ∈ Finset.Icc 1 (k'' - 1),
          ((1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (l + 1)) ^ (s - 1) *
            (1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (l + 2))) := by
    rw [← Finset.prod_mul_distrib]
    have hinner : ∀ l ∈ Finset.Icc 1 (k'' - 1),
        (∏ i ∈ Finset.Icc 1 s, partDenomD R (l * s + i) s q) *
          (∏ i ∈ Finset.Icc 1 s, sectionEPrime R (l * s + i) s q) =
        (1 + PowerSeries.C (1 - q) * PowerSeries.X) ^ s *
          ((1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (l + 1)) ^ (s - 1) *
            (1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (l + 2))) := by
      intro l hl
      simp only [Finset.mem_Icc] at hl
      rw [← Finset.prod_mul_distrib]
      have hterm :
          (∏ i ∈ Finset.Icc 1 s,
            partDenomD R (l * s + i) s q * sectionEPrime R (l * s + i) s q) =
          ∏ i ∈ Finset.Icc 1 s,
            ((1 + PowerSeries.C (1 - q) * PowerSeries.X) *
              (1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^
                (if i = s then l + 2 else l + 1))) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        simp only [Finset.mem_Icc] at hi
        exact partDenomD_mul_sectionEPrime_of_decomp (by omega : 1 ≤ s) hl.1 hi.1 hi.2 q
      rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
      congr 1
      have hIs : Finset.Icc 1 s = insert s (Finset.Icc 1 (s - 1)) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIs, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hrest :
          (∏ i ∈ Finset.Icc 1 (s - 1),
            (1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (if i = s then l + 2 else l + 1))) =
          (1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (l + 1)) ^ (s - 1) := by
        calc
          (∏ i ∈ Finset.Icc 1 (s - 1),
              (1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (if i = s then l + 2 else l + 1)))
              = ∏ _i ∈ Finset.Icc 1 (s - 1),
                  (1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (l + 1)) := by
                refine Finset.prod_congr rfl fun i hi ↦ ?_
                simp only [Finset.mem_Icc] at hi
                rw [ite_eq_right_iff.mpr (by omega)]
          _ = (1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (l + 1)) ^ (s - 1) := by
                rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
      rw [hrest, mul_comm]
    rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
      Nat.add_sub_cancel, ← pow_mul, mul_comm s (k'' - 1)]
  have hblock2 :
      (∏ r ∈ Finset.Icc 1 (k' - 1), partDenomD R (k'' * s + r) s q) *
        (∏ r ∈ Finset.Icc 1 (k' - 1), sectionEPrime R (k'' * s + r) s q) =
      (1 + PowerSeries.C (1 - q) * PowerSeries.X) ^ (k' - 1) *
        (1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (k'' + 1)) ^ (k' - 1) := by
    rw [← Finset.prod_mul_distrib]
    have hterm :
        (∏ r ∈ Finset.Icc 1 (k' - 1),
          partDenomD R (k'' * s + r) s q * sectionEPrime R (k'' * s + r) s q) =
        ∏ _r ∈ Finset.Icc 1 (k' - 1),
          ((1 + PowerSeries.C (1 - q) * PowerSeries.X) *
            (1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (k'' + 1))) := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      simp only [Finset.mem_Icc] at hr
      rw [partDenomD_mul_sectionEPrime_of_decomp (by omega : 1 ≤ s) hk'' hr.1 (by omega) q,
        ite_eq_right_iff.mpr (by omega)]
    rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Nat.card_Icc,
      Nat.add_sub_cancel]
  have hexp : 2 + (k'' - 1) * s + (k' - 1) = k - s + 1 := by
    have hmul : (k'' - 1) * s + s = k'' * s := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
    have hcomm : s * k'' = k'' * s := mul_comm s k''
    omega
  calc
    (∏ j ∈ Finset.Icc 1 s, (1 - (j : R) • PowerSeries.X)) *
        (∏ j ∈ Finset.Icc (s + 1) k, partDenomD R j s q) * partitionAscGenFun R k s q
        = (∏ j ∈ Finset.Icc (s + 1) k, partDenomD R j s q) *
            ((∏ j ∈ Finset.Icc 1 s, (1 - (j : R) • PowerSeries.X)) *
              partitionAscGenFun R k s q) := by ring
    _ = PowerSeries.X ^ k * (1 + PowerSeries.C (q - 1) * PowerSeries.X) *
          (partDenomD R k s q * sectionE R k s q) *
          ((∏ l ∈ Finset.Icc 1 (k'' - 1), ∏ i ∈ Finset.Icc 1 s, partDenomD R (l * s + i) s q) *
            (∏ l ∈ Finset.Icc 1 (k'' - 1),
              ∏ i ∈ Finset.Icc 1 s, sectionEPrime R (l * s + i) s q)) *
          ((∏ r ∈ Finset.Icc 1 (k' - 1), partDenomD R (k'' * s + r) s q) *
            (∏ r ∈ Finset.Icc 1 (k' - 1), sectionEPrime R (k'' * s + r) s q)) := by
          rw [hgf2, hD_split]; ring
    _ = PowerSeries.X ^ k * (1 + PowerSeries.C (q - 1) * PowerSeries.X) *
          ((1 + PowerSeries.C (1 - q) * PowerSeries.X) ^ 2 *
            (1 + PowerSeries.C (1 - q) * PowerSeries.X) ^ ((k'' - 1) * s) *
            (1 + PowerSeries.C (1 - q) * PowerSeries.X) ^ (k' - 1)) *
          (1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (k'' + 1)) ^ (k' - 1) *
          ∏ l ∈ Finset.Icc 1 (k'' - 1),
            ((1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (l + 1)) ^ (s - 1) *
              (1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (l + 2))) := by
          rw [hEk, hblock1, hblock2]; ring
    _ = PowerSeries.X ^ k * (1 + PowerSeries.C (q - 1) * PowerSeries.X) *
          (1 + PowerSeries.C (1 - q) * PowerSeries.X) ^ (k - s + 1) *
          (1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (k'' + 1)) ^ (k' - 1) *
          ∏ l ∈ Finset.Icc 1 (k'' - 1),
            ((1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (l + 1)) ^ (s - 1) *
              (1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (l + 2))) := by
          rw [← pow_add, ← pow_add, hexp]

/-- Inverse form of the generating function $P_k(x; q)$ over a field $K$. -/
theorem partitionAscGenFun_eq_field (K : Type*) [Field K] {k s k' k'' : ℕ}
    (hs : 2 ≤ s) (hk'1 : 1 ≤ k') (hk's : k' ≤ s) (hk'' : 1 ≤ k'') (hk : k = k' + s * k'')
    (q : K) :
    partitionAscGenFun K k s q =
      PowerSeries.X ^ k * (1 + PowerSeries.C (q - 1) * PowerSeries.X) *
        (1 + PowerSeries.C (1 - q) * PowerSeries.X) ^ (k - s + 1) *
        (1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (k'' + 1)) ^ (k' - 1) *
        (∏ j ∈ Finset.Icc 1 s, (1 - (j : K) • PowerSeries.X))⁻¹ *
        (∏ l ∈ Finset.Icc 1 (k'' - 1),
          ((1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (l + 1)) ^ (s - 1) *
            (1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (l + 2)))) *
        ∏ j ∈ Finset.Icc (s + 1) k, sectionD K j s q := by
  have hc1 : PowerSeries.constantCoeff
      (∏ j ∈ Finset.Icc 1 s, (1 - (j : K) • (PowerSeries.X : K⟦X⟧))) ≠ 0 := by
    rw [map_prod]
    have : (∏ j ∈ Finset.Icc 1 s,
        PowerSeries.constantCoeff (1 - (j : K) • (PowerSeries.X : K⟦X⟧))) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by simp [smul_X_eq_C_mul_X]
    rw [this]
    exact one_ne_zero
  have hcD : ∀ j ∈ Finset.Icc (s + 1) k,
      PowerSeries.constantCoeff (partDenomD K j s q) ≠ 0 := fun j _ ↦ by
    rw [constantCoeff_partDenomD]
    exact one_ne_zero
  have hDinv : (∏ j ∈ Finset.Icc (s + 1) k, sectionD K j s q) *
      (∏ j ∈ Finset.Icc (s + 1) k, partDenomD K j s q) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j hj ↦ ?_
    rw [sectionD_def]
    exact PowerSeries.inv_mul_cancel _ (hcD j hj)
  have hprod := partitionAscGenFun_prod_formula K hs hk'1 hk's hk'' hk q
  calc
    partitionAscGenFun K k s q
        = (∏ j ∈ Finset.Icc 1 s, (1 - (j : K) • PowerSeries.X))⁻¹ *
            (∏ j ∈ Finset.Icc (s + 1) k, sectionD K j s q) *
            ((∏ j ∈ Finset.Icc 1 s, (1 - (j : K) • PowerSeries.X)) *
              (∏ j ∈ Finset.Icc (s + 1) k, partDenomD K j s q) *
              partitionAscGenFun K k s q) := by
          have h1 : (∏ j ∈ Finset.Icc 1 s, (1 - (j : K) • (PowerSeries.X : K⟦X⟧)))⁻¹ *
              (∏ j ∈ Finset.Icc 1 s, (1 - (j : K) • (PowerSeries.X : K⟦X⟧))) = 1 :=
            PowerSeries.inv_mul_cancel _ hc1
          calc
            partitionAscGenFun K k s q
                = 1 * 1 * partitionAscGenFun K k s q := by ring
            _ = ((∏ j ∈ Finset.Icc 1 s, (1 - (j : K) • PowerSeries.X))⁻¹ *
                  (∏ j ∈ Finset.Icc 1 s, (1 - (j : K) • PowerSeries.X))) *
                ((∏ j ∈ Finset.Icc (s + 1) k, sectionD K j s q) *
                  (∏ j ∈ Finset.Icc (s + 1) k, partDenomD K j s q)) *
                partitionAscGenFun K k s q := by rw [h1, hDinv]
            _ = _ := by ring
    _ = _ := by rw [hprod]; ring

/-- Specialization of $P_k(x; q)$ at $q = 1$ recovers the Stirling column generating identity
$\bigl(\prod_{j=1}^k (1 - j x)\bigr) \sum_{n \ge 0} S(n, k) x^n = x^k$. -/
theorem partitionAscGenFun_one_spec (R : Type*) [CommRing R] {k s k' k'' : ℕ}
    (hs : 2 ≤ s) (hk'1 : 1 ≤ k') (hk's : k' ≤ s) (hk'' : 1 ≤ k'') (hk : k = k' + s * k'') :
    (∏ j ∈ Finset.Icc 1 k, (1 - (j : R) • PowerSeries.X)) *
        PowerSeries.stirlingSecondOrdSeries R k =
      PowerSeries.X ^ k := by
  have h := partitionAscGenFun_prod_formula R hs hk'1 hk's hk'' hk (1 : R)
  have hD1 : ∀ j ∈ Finset.Icc (s + 1) k,
      partDenomD R j s 1 = 1 - (j : R) • PowerSeries.X := by
    intro j _
    rw [partDenomD_def, wordAscDenom_def, smul_X_eq_C_mul_X]
    dsimp only
    simp [pow_succ']
  have hIcc : (∏ j ∈ Finset.Icc 1 s, (1 - (j : R) • PowerSeries.X)) *
      (∏ j ∈ Finset.Icc (s + 1) k, partDenomD R j s 1) =
      ∏ j ∈ Finset.Icc 1 k, (1 - (j : R) • PowerSeries.X) := by
    rw [Finset.prod_congr rfl hD1, ← Finset.prod_union]
    · congr 1
      ext j
      simp only [Finset.mem_union, Finset.mem_Icc]
      have : s + 1 ≤ k := by nlinarith
      omega
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_Icc] at hj1 hj2
      omega
  rw [hIcc, partitionAscGenFun_one] at h
  simpa [pow_succ'] using h

/-! ## The $s = 1$ Remark and equality with Mansour--Shattuck -/

/-- Inverse form of the adjusted $s = 1$ generating function $P_k(x; q)$ over a field $K$, for
$k \ge 2$. -/
theorem partitionAscGenFun_s1_field (K : Type*) [Field K] {k : ℕ} (hk : 2 ≤ k) (q : K) :
    partitionAscGenFun K k 1 q =
      PowerSeries.C q * PowerSeries.X ^ k * sectionE K k 1 q * (1 - PowerSeries.X)⁻¹ *
        ∏ j ∈ Finset.Icc 2 (k - 1), (PowerSeries.C (q - 1) + sectionEPrime K j 1 q) := by
  have hc : PowerSeries.constantCoeff (1 - (PowerSeries.X : K⟦X⟧)) ≠ 0 := by simp
  have hprod := one_sub_X_mul_partitionAscGenFun_s1 K hk q
  calc
    partitionAscGenFun K k 1 q
        = ((1 - PowerSeries.X)⁻¹ * (1 - PowerSeries.X)) * partitionAscGenFun K k 1 q := by
          rw [PowerSeries.inv_mul_cancel _ hc, one_mul]
    _ = (1 - PowerSeries.X)⁻¹ * ((1 - PowerSeries.X) * partitionAscGenFun K k 1 q) := by ring
    _ = _ := by rw [hprod]; ring

private theorem s1_partDenomD_ring_alg {R : Type*} [CommRing R] (x cq cj : R) (p : R) :
    (1 + (1 - cq) * x) ^ 2 - x * (cj * (1 + (1 - cq) * x) + (1 - cq) * x + (cq - 1) * x * p) =
      1 - (cj - 2 + 2 * cq) * x - (cj + 1 - 1 + cq) * (1 - cq) * x ^ 2 +
        (1 * (1 + (1 - cq) * x) - 1) * x * p := by
  ring

private theorem s1_sectionEPrime_ring_alg {R : Type*} [CommRing R] (x cq cj p : R) :
    (1 + (1 - cq) * x) * (1 - x * (cj + cq)) + x * (1 - (cq - 1) * x * p) =
      1 - (cj - 2 + 2 * cq) * x - (cj + 1 - 1 + cq) * (1 - cq) * x ^ 2 +
        (1 * (1 + (1 - cq) * x) - 1) * x * p := by
  ring

private theorem s1_z_facts {R : Type*} [CommRing R] [Nontrivial R] (q : R) :
    -(PowerSeries.C (1 - q) * PowerSeries.X) = PowerSeries.C (q - 1) * PowerSeries.X ∧
      1 - PowerSeries.C (q - 1) * PowerSeries.X = 1 + PowerSeries.C (1 - q) * PowerSeries.X ∧
      PowerSeries.constantCoeff (1 + PowerSeries.C (1 - q) * PowerSeries.X) ≠ 0 := by
  have hneg : -(PowerSeries.C (1 - q) * PowerSeries.X) = PowerSeries.C (q - 1) * PowerSeries.X := by
    rw [map_sub, map_sub, map_one]; ring
  exact ⟨hneg, by rw [← hneg]; ring, by simp⟩

private theorem s1_sectionE_eq_ms1 (K : Type*) [Field K] {k : ℕ} (hk : 2 ≤ k) (q : K) :
    sectionE K k 1 q =
      (1 - PowerSeries.X *
        ∑ i ∈ Finset.Icc 1 k,
          (1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ i) *
            (1 - PowerSeries.C (q - 1) * PowerSeries.X)⁻¹)⁻¹ := by
  let z : K⟦X⟧ := PowerSeries.C (1 - q) * PowerSeries.X
  obtain ⟨hnegz, h1z, hc1z⟩ := s1_z_facts q
  let denom : K⟦X⟧ := 1 - PowerSeries.X *
    ∑ i ∈ Finset.Icc 1 k, (1 - (-z) ^ i) * (1 + z)⁻¹
  have hcdenom : PowerSeries.constantCoeff denom ≠ 0 := by
    dsimp only [denom]; simp
  have hgeom : (1 + z) * (∑ i ∈ Finset.Icc 1 k, (-z) ^ i) = (-z) - (-z) ^ (k + 1) := by
    have hre : (1 + z) = 1 - (-z) := by ring
    rw [hre, sub_mul, one_mul, Finset.mul_sum]
    have hshift :
        (∑ i ∈ Finset.Icc 1 k, (-z) * (-z) ^ i) = ∑ i ∈ Finset.Icc 2 (k + 1), (-z) ^ i := by
      refine Finset.sum_bij (fun i _ ↦ i + 1)
        (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
        (fun _ _ _ _ heq ↦ by omega)
        (fun j hj ↦ by
          simp only [Finset.mem_Icc] at hj
          exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun i _ ↦ (pow_succ' (-z) i).symm)
    rw [hshift]
    have h1 : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, h2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), pow_one]
    ring
  have hmul_denom : (1 + z) ^ 2 * denom = partDenomD K k 1 q := by
    have hsum1 :
        (1 + z) * (∑ i ∈ Finset.Icc 1 k, (1 - (-z) ^ i) * (1 + z)⁻¹) =
          ∑ i ∈ Finset.Icc 1 k, (1 - (-z) ^ i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc
        (1 + z) * ((1 - (-z) ^ i) * (1 + z)⁻¹)
            = (1 - (-z) ^ i) * ((1 + z) * (1 + z)⁻¹) := by ring
        _ = 1 - (-z) ^ i := by rw [PowerSeries.mul_inv_cancel _ hc1z, mul_one]
    have hsum2 :
        (1 + z) * (∑ i ∈ Finset.Icc 1 k, (1 - (-z) ^ i)) =
          (k : K⟦X⟧) * (1 + z) + z + (-z) ^ (k + 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul, mul_one, mul_sub, hgeom]
      ring
    have hdecomp : k = 1 + 1 * (k - 1) := by omega
    rw [partDenomD_eq_of_decomp le_rfl le_rfl le_rfl hdecomp q]
    have hksub : k - 1 + 1 = k := by omega
    rw [hksub]
    have hstep1 :
        (1 + z) ^ 2 * denom =
          (1 + z) ^ 2 - PowerSeries.X * ((k : K⟦X⟧) * (1 + z) + z + (-z) ^ (k + 1)) := by
      dsimp only [denom]
      calc
        (1 + z) ^ 2 * (1 - PowerSeries.X *
              ∑ i ∈ Finset.Icc 1 k, (1 - (-z) ^ i) * (1 + z)⁻¹)
            = (1 + z) ^ 2 - PowerSeries.X *
                ((1 + z) * ((1 + z) *
                  ∑ i ∈ Finset.Icc 1 k, (1 - (-z) ^ i) * (1 + z)⁻¹)) := by ring
        _ = (1 + z) ^ 2 - PowerSeries.X * ((k : K⟦X⟧) * (1 + z) + z + (-z) ^ (k + 1)) := by
              rw [hsum1, hsum2]
    rw [hstep1, pow_succ' (-z) k, hnegz]
    dsimp only [z]
    have halg := s1_partDenomD_ring_alg (PowerSeries.X : K⟦X⟧) (PowerSeries.C q)
      (k : K⟦X⟧) ((PowerSeries.C (q - 1) * PowerSeries.X) ^ k)
    simp only [Nat.cast_one, map_add, map_sub, map_mul, map_ofNat, map_one,
      map_natCast] at halg ⊢
    exact halg
  have hE := partDenomD_mul_sectionE (R := K) le_rfl le_rfl le_rfl
    (by omega : k = 1 + 1 * (k - 1)) q
  have hE' : partDenomD K k 1 q * sectionE K k 1 q = (1 + z) ^ 2 := hE
  have h1z2 : PowerSeries.constantCoeff ((1 + z) ^ 2) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero 2 hc1z
  have hEq : denom * sectionE K k 1 q = 1 := by
    have hmul : (1 + z) ^ 2 * (denom * sectionE K k 1 q) = (1 + z) ^ 2 * 1 := by
      calc
        (1 + z) ^ 2 * (denom * sectionE K k 1 q)
            = ((1 + z) ^ 2 * denom) * sectionE K k 1 q := by ring
        _ = partDenomD K k 1 q * sectionE K k 1 q := by rw [hmul_denom]
        _ = (1 + z) ^ 2 * 1 := by rw [hE', mul_one]
    calc
      denom * sectionE K k 1 q
          = (((1 + z) ^ 2)⁻¹ * (1 + z) ^ 2) * (denom * sectionE K k 1 q) := by
            rw [PowerSeries.inv_mul_cancel _ h1z2, one_mul]
      _ = ((1 + z) ^ 2)⁻¹ * ((1 + z) ^ 2 * (denom * sectionE K k 1 q)) := by ring
      _ = (((1 + z) ^ 2)⁻¹ * (1 + z) ^ 2) * 1 := by rw [hmul]; ring
      _ = 1 := by rw [PowerSeries.inv_mul_cancel _ h1z2, one_mul]
  have hgoal : sectionE K k 1 q = denom⁻¹ := by
    calc
      sectionE K k 1 q = (denom⁻¹ * denom) * sectionE K k 1 q := by
            rw [PowerSeries.inv_mul_cancel _ hcdenom, one_mul]
      _ = denom⁻¹ * (denom * sectionE K k 1 q) := by ring
      _ = denom⁻¹ := by rw [hEq, mul_one]
  rw [hgoal]
  dsimp only [denom, z]
  simp only [h1z, hnegz]

private theorem s1_factor_one_eq_ms1 (K : Type*) [Field K] (q : K) :
    PowerSeries.C q * (1 - PowerSeries.X)⁻¹ =
      PowerSeries.C (q - 1) +
        (1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ 2) *
          (1 - PowerSeries.X * PowerSeries.C ((1 : K) + q) +
            PowerSeries.X *
              ((1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ 2) *
                (1 - PowerSeries.C (q - 1) * PowerSeries.X)⁻¹))⁻¹ := by
  let z : K⟦X⟧ := PowerSeries.C (1 - q) * PowerSeries.X
  obtain ⟨hnegz, h1z, hc1z⟩ := s1_z_facts q
  have hc1x : PowerSeries.constantCoeff (1 - (PowerSeries.X : K⟦X⟧)) ≠ 0 := by simp
  have hquot : (1 - (-z) ^ 2) * (1 + z)⁻¹ = 1 - z := by
    have hfac : 1 - (-z) ^ 2 = (1 - z) * (1 + z) := by ring
    rw [hfac, mul_assoc, PowerSeries.mul_inv_cancel _ hc1z, mul_one]
  have hden :
      1 - PowerSeries.X * PowerSeries.C ((1 : K) + q) +
        PowerSeries.X * ((1 - (-z) ^ 2) * (1 + z)⁻¹) =
      (1 - PowerSeries.X) * (1 + z) := by
    rw [hquot]
    dsimp only [z]
    simp only [map_add, map_sub, map_one]
    ring
  have hcden : PowerSeries.constantCoeff ((1 - (PowerSeries.X : K⟦X⟧)) * (1 + z)) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hc1x hc1z
  have hfrac : (1 - (-z) ^ 2) * ((1 - PowerSeries.X) * (1 + z))⁻¹ =
      (1 - z) * (1 - PowerSeries.X)⁻¹ := by
    have hmul : ((1 - PowerSeries.X) * (1 + z)) * ((1 - z) * (1 - PowerSeries.X)⁻¹) =
        1 - (-z) ^ 2 := by
      calc
        ((1 - PowerSeries.X) * (1 + z)) * ((1 - z) * (1 - PowerSeries.X)⁻¹)
            = ((1 - PowerSeries.X) * (1 - PowerSeries.X)⁻¹) * ((1 + z) * (1 - z)) := by ring
        _ = 1 - (-z) ^ 2 := by rw [PowerSeries.mul_inv_cancel _ hc1x]; ring
    calc
      (1 - (-z) ^ 2) * ((1 - PowerSeries.X) * (1 + z))⁻¹
          = (((1 - PowerSeries.X) * (1 + z)) * ((1 - z) * (1 - PowerSeries.X)⁻¹)) *
              ((1 - PowerSeries.X) * (1 + z))⁻¹ := by rw [hmul]
      _ = ((1 - z) * (1 - PowerSeries.X)⁻¹) *
            (((1 - PowerSeries.X) * (1 + z)) * ((1 - PowerSeries.X) * (1 + z))⁻¹) := by ring
      _ = (1 - z) * (1 - PowerSeries.X)⁻¹ := by rw [PowerSeries.mul_inv_cancel _ hcden, mul_one]
  rw [h1z, ← hnegz, hden, hfrac]
  have hadd : PowerSeries.C (q - 1) * (1 - PowerSeries.X) + (1 - z) = PowerSeries.C q := by
    dsimp only [z]
    simp only [map_sub, map_one]
    ring
  calc
    PowerSeries.C q * (1 - PowerSeries.X)⁻¹
        = (PowerSeries.C (q - 1) * (1 - PowerSeries.X) + (1 - z)) * (1 - PowerSeries.X)⁻¹ := by
          rw [hadd]
    _ = PowerSeries.C (q - 1) * ((1 - PowerSeries.X) * (1 - PowerSeries.X)⁻¹) +
          (1 - z) * (1 - PowerSeries.X)⁻¹ := by ring
    _ = PowerSeries.C (q - 1) + (1 - z) * (1 - PowerSeries.X)⁻¹ := by
          rw [PowerSeries.mul_inv_cancel _ hc1x, mul_one]

private theorem s1_sectionEPrime_eq_ms1 (K : Type*) [Field K] {j : ℕ} (hj : 2 ≤ j) (q : K) :
    sectionEPrime K j 1 q =
      (1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (j + 1)) *
        (1 - PowerSeries.X * PowerSeries.C ((j : K) + q) +
          PowerSeries.X *
            ((1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (j + 1)) *
              (1 - PowerSeries.C (q - 1) * PowerSeries.X)⁻¹))⁻¹ := by
  let z : K⟦X⟧ := PowerSeries.C (1 - q) * PowerSeries.X
  obtain ⟨hnegz, h1z, hc1z⟩ := s1_z_facts q
  let denom : K⟦X⟧ :=
    1 - PowerSeries.X * PowerSeries.C ((j : K) + q) +
      PowerSeries.X * ((1 - (-z) ^ (j + 1)) * (1 + z)⁻¹)
  have hcdenom : PowerSeries.constantCoeff denom ≠ 0 := by
    dsimp only [denom]; simp
  have hmul_denom : (1 + z) * denom = partDenomD K j 1 q := by
    have hdecomp : j = 1 + 1 * (j - 1) := by omega
    rw [partDenomD_eq_of_decomp le_rfl le_rfl le_rfl hdecomp q]
    have hjsub : j - 1 + 1 = j := by omega
    rw [hjsub]
    have hstep1 :
        (1 + z) * denom =
          (1 + z) * (1 - PowerSeries.X * PowerSeries.C ((j : K) + q)) +
            PowerSeries.X * (1 - (-z) ^ (j + 1)) := by
      dsimp only [denom]
      calc
        (1 + z) * (1 - PowerSeries.X * PowerSeries.C ((j : K) + q) +
              PowerSeries.X * ((1 - (-z) ^ (j + 1)) * (1 + z)⁻¹))
            = (1 + z) * (1 - PowerSeries.X * PowerSeries.C ((j : K) + q)) +
                PowerSeries.X * (1 - (-z) ^ (j + 1)) * ((1 + z) * (1 + z)⁻¹) := by ring
        _ = (1 + z) * (1 - PowerSeries.X * PowerSeries.C ((j : K) + q)) +
              PowerSeries.X * (1 - (-z) ^ (j + 1)) := by
              rw [PowerSeries.mul_inv_cancel _ hc1z, mul_one]
    rw [hstep1, pow_succ', hnegz]
    dsimp only [z]
    have halg := s1_sectionEPrime_ring_alg (PowerSeries.X : K⟦X⟧) (PowerSeries.C q)
      (PowerSeries.C (j : K)) ((PowerSeries.C (q - 1) * PowerSeries.X) ^ j)
    simp only [Nat.cast_one, map_add, map_sub, map_mul, map_ofNat, map_one] at halg ⊢
    exact halg
  have hEp := partDenomD_mul_sectionEPrime_of_decomp (R := K) (s := 1) (l := j - 1) (i := 1)
    le_rfl (by omega) le_rfl le_rfl q
  have hjl : (j - 1) * 1 + 1 = j := by omega
  have hjl2 : j - 1 + 2 = j + 1 := by omega
  rw [hjl, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hjl2] at hEp
  have hEp' : partDenomD K j 1 q * sectionEPrime K j 1 q = (1 + z) * (1 - (-z) ^ (j + 1)) := by
    rw [hnegz]; exact hEp
  have hEq : denom * sectionEPrime K j 1 q = 1 - (-z) ^ (j + 1) := by
    have hmul : (1 + z) * (denom * sectionEPrime K j 1 q) = (1 + z) * (1 - (-z) ^ (j + 1)) := by
      rw [← mul_assoc, hmul_denom, hEp']
    calc
      denom * sectionEPrime K j 1 q
          = ((1 + z)⁻¹ * (1 + z)) * (denom * sectionEPrime K j 1 q) := by
            rw [PowerSeries.inv_mul_cancel _ hc1z, one_mul]
      _ = (1 + z)⁻¹ * ((1 + z) * (denom * sectionEPrime K j 1 q)) := by ring
      _ = ((1 + z)⁻¹ * (1 + z)) * (1 - (-z) ^ (j + 1)) := by rw [hmul]; ring
      _ = 1 - (-z) ^ (j + 1) := by rw [PowerSeries.inv_mul_cancel _ hc1z, one_mul]
  have hgoal : sectionEPrime K j 1 q = (1 - (-z) ^ (j + 1)) * denom⁻¹ := by
    calc
      sectionEPrime K j 1 q = (denom⁻¹ * denom) * sectionEPrime K j 1 q := by
            rw [PowerSeries.inv_mul_cancel _ hcdenom, one_mul]
      _ = denom⁻¹ * (denom * sectionEPrime K j 1 q) := by ring
      _ = (1 - (-z) ^ (j + 1)) * denom⁻¹ := by rw [hEq]; ring
  rw [hgoal]
  dsimp only [denom, z]
  simp only [h1z, hnegz]

/-- Equality of the adjusted $s = 1$ generating function $P_k(x; q)$ with the Mansour--Shattuck
formula over any field $K$ for $k \ge 2$. -/
theorem partitionAscGenFun_s1_eq_ms1 (K : Type*) [Field K] {k : ℕ} (hk : 2 ≤ k) (q : K) :
    partitionAscGenFun K k 1 q =
      PowerSeries.X ^ k *
        (1 - PowerSeries.X *
          ∑ i ∈ Finset.Icc 1 k,
            (1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ i) *
              (1 - PowerSeries.C (q - 1) * PowerSeries.X)⁻¹)⁻¹ *
        ∏ j ∈ Finset.Icc 1 (k - 1),
          (PowerSeries.C (q - 1) +
            (1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (j + 1)) *
              (1 - PowerSeries.X * PowerSeries.C ((j : K) + q) +
                PowerSeries.X *
                  ((1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (j + 1)) *
                    (1 - PowerSeries.C (q - 1) * PowerSeries.X)⁻¹))⁻¹) := by
  rw [partitionAscGenFun_s1_field K hk q, s1_sectionE_eq_ms1 K hk q]
  have hI : Finset.Icc 1 (k - 1) = insert 1 (Finset.Icc 2 (k - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hI, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), Nat.cast_one]
  have hrest :
      (∏ j ∈ Finset.Icc 2 (k - 1), (PowerSeries.C (q - 1) + sectionEPrime K j 1 q)) =
      ∏ j ∈ Finset.Icc 2 (k - 1),
        (PowerSeries.C (q - 1) +
          (1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (j + 1)) *
            (1 - PowerSeries.X * PowerSeries.C ((j : K) + q) +
              PowerSeries.X *
                ((1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (j + 1)) *
                  (1 - PowerSeries.C (q - 1) * PowerSeries.X)⁻¹))⁻¹) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    rw [s1_sectionEPrime_eq_ms1 K hj.1 q]
  rw [hrest, ← s1_factor_one_eq_ms1 K q]
  ring

end Papers.arxiv_2504_03013
