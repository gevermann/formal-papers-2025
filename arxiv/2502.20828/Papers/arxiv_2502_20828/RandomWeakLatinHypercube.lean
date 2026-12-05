module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Nagel, "On the $L_2$-discrepancy of
   Latin hypercubes", arXiv:2502.20828, https://arxiv.org/abs/2502.20828v1, DOI:
   https://doi.org/10.1007/s00605-025-02065-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20828.RandomWeakLatinHypercubeEnsemble
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Random Weak Latin Hypercubes and Expected Periodic $L_2$-Discrepancy

Expected periodic $\mathcal{T}$-energy and expected squared periodic $L_2$-discrepancy over
uniform random weak $M$-Latin hypercubes and over coordinate-permutation orbits, together with
asymptotically sharp upper bounds on $L_2^{\mathrm{per}}$ and $L_2^{\mathrm{extr}}$ for $d \ge 4$
and the $O_d(N^{(d-2)/(d-1)})$ rate bound for all $d \ge 3$.

## Main declarations

* `Papers.arxiv_2502_20828.energyDiagSum`,
  `Papers.arxiv_2502_20828.energyDiagSum_discrepancyEtp`,
  `Papers.arxiv_2502_20828.periodicEnergy_weakLHGraph_eq`,
  `Papers.arxiv_2502_20828.expectation_periodicEnergy_permWeakLH`,
  `Papers.arxiv_2502_20828.expectation_periodicEnergy_weakLH`:
  diagonal energy sum $\Delta = \sum_{m=0}^{M-1} \eta_2^{\mathrm{p}}(m/M, m/M)$ and exact
  expected periodic $\mathcal{T}$-energy
  $M^{d-2} \bigl(\frac{(\Delta - T)^d}{(M-1)^{d-1}} + T^d\bigr)$.
* `Papers.arxiv_2502_20828.expectation_l2PeriodicDiscrepancySq_permWeakLH`,
  `Papers.arxiv_2502_20828.expectation_l2PeriodicDiscrepancySq_weakLH`:
  exact expected squared periodic $L_2$-discrepancy over random weak $M$-Latin hypercubes and
  coordinate-permutation orbits.
* `Papers.arxiv_2502_20828.upperBoundErr`, `Papers.arxiv_2502_20828.extremeUpperBoundErr`,
  `Papers.arxiv_2502_20828.tendsto_upperBoundErr`,
  `Papers.arxiv_2502_20828.tendsto_extremeUpperBoundErr`,
  `Papers.arxiv_2502_20828.exists_weakLatinHypercube_discrepancy_le`,
  `Papers.arxiv_2502_20828.exists_config_weakLatinHypercube_discrepancy_le`,
  `Papers.arxiv_2502_20828.exists_permWeakLH_discrepancy_le`,
  `Papers.arxiv_2502_20828.exists_const_weakLatinHypercube_periodic_le`:
  explicit $o(1)$ relative error sequences and existence of weak $M$-Latin hypercubes achieving the
  asymptotic periodic and extreme $L_2$-discrepancy upper bounds.
* `Papers.arxiv_2502_20828.weakLH_three_two_expectations`,
  `Papers.arxiv_2502_20828.weakLH_four_two_witness`:
  concrete non-vacuity evaluations and witnesses at $(d, M) = (3, 2)$ and $(d, M) = (4, 2)$.

## Source correspondence

* `sn-article.tex` (`arXiv:2502.20828v1`, Section 4):
  - `\label{thm:expectation_energy}` (`lines 1119-1152`): `energyDiagSum`,
    `expectation_periodicEnergy_permWeakLH`, `expectation_periodicEnergy_weakLH`.
  - `\label{cor:expectation_discrepancy}` (`lines 1156-1172`):
    `expectation_l2PeriodicDiscrepancySq_weakLH`, `upperBoundErr`, `extremeUpperBoundErr`,
    `tendsto_upperBoundErr`, `tendsto_extremeUpperBoundErr`,
    `exists_weakLatinHypercube_discrepancy_le`, `exists_config_weakLatinHypercube_discrepancy_le`.
  - Coordinate-permutation remark (`lines 1173-1183`):
    `expectation_l2PeriodicDiscrepancySq_permWeakLH`, `exists_permWeakLH_discrepancy_le`.
  - Asymptotic rate remark for $d \ge 3$ (`line 1185`):
    `exists_const_weakLatinHypercube_periodic_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_20828

open MeasureTheory Set Filter NumberTheory.Discrepancy
open scoped BigOperators Topology

private lemma sub_one_ne_zero_of_two_le' {M : ℕ} (hM : 2 ≤ M) : (M : ℝ) - 1 ≠ 0 := by
  have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  linarith

/-! ### 1. Expected Periodic $\mathcal{T}$-Energy -/

/-- Diagonal sum $\Delta := \sum_{m=0}^{M-1} \eta_2^{\mathrm{p}}(m/M, m/M)$ of the two-point
periodic potential on the discretized torus. -/
noncomputable def energyDiagSum (etp : ℝ → ℝ → ℝ) (M : ℕ) : ℝ :=
  ∑ m : Fin M, etp ((m : ℝ) / (M : ℝ)) ((m : ℝ) / (M : ℝ))

theorem energyDiagSum_def (etp : ℝ → ℝ → ℝ) (M : ℕ) :
    energyDiagSum etp M = ∑ m : Fin M, etp ((m : ℝ) / (M : ℝ)) ((m : ℝ) / (M : ℝ)) := rfl

/-- Exact diagonal sum $\Delta = M / 2$ for the $L_2$-discrepancy energy triple. -/
theorem energyDiagSum_discrepancyEtp (M : ℕ) :
    energyDiagSum discrepancyEtp M = (M : ℝ) / 2 := by
  simp [energyDiagSum_def, discrepancyEtp_apply, div_eq_mul_inv]

/-- Expresses `periodicEnergy etp d M` of the indicator of `weakLHPointSet (weakLHGraph hd F)` as
a double sum over `m, n : Fin (d - 1) → Fin M`. -/
theorem periodicEnergy_weakLHGraph_eq {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    (etp : ℝ → ℝ → ℝ) (F : (Fin (d - 1) → Fin M) → Fin M) :
    periodicEnergy etp d M
        (by classical exact Set.indicator (weakLHPointSet (weakLHGraph hd F) : Set (Fin d → ℝ)) 1) =
      ∑ m : Fin (d - 1) → Fin M, ∑ n : Fin (d - 1) → Fin M,
        (∏ j : Fin (d - 1), etp (torusCoord M (m j)) (torusCoord M (n j))) *
          etp (torusCoord M (F m)) (torusCoord M (F n)) := by
  classical
  let g (u : Fin (d - 1) → Fin M) : Fin d → Fin M := fun i ↦
    Fin.snoc (α := fun _ ↦ Fin M) u (F u) (i.cast (Nat.sub_add_cancel hd).symm)
  have hg_inj : Function.Injective g := fun _ _ h ↦ funext fun j ↦ by
    have hj := congrFun h (j.castSucc.cast (Nat.sub_add_cancel hd))
    have hcast : ((j.castSucc.cast (Nat.sub_add_cancel hd)).cast
        (Nat.sub_add_cancel hd).symm) = j.castSucc := Fin.ext rfl
    dsimp only [g] at hj; rwa [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc] at hj
  have hfac (u v : Fin (d - 1) → Fin M) :
      etpVec etp (torusPoint M (g u)) (torusPoint M (g v)) =
        (∏ j : Fin (d - 1), etp (torusCoord M (u j)) (torusCoord M (v j))) *
          etp (torusCoord M (F u)) (torusCoord M (F v)) := by
    rw [etpVec_apply, ← (finCongr (Nat.sub_add_cancel hd)).prod_comp, Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [finCongr_apply, torusPoint_apply, g]
      have hc : ((j.castSucc.cast (Nat.sub_add_cancel hd)).cast
          (Nat.sub_add_cancel hd).symm) = j.castSucc := Fin.ext rfl
      rw [hc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    · simp only [finCongr_apply, torusPoint_apply, g]
      have hc : (((Fin.last (d - 1)).cast (Nat.sub_add_cancel hd)).cast
          (Nat.sub_add_cancel hd).symm) = Fin.last (d - 1) := Fin.ext rfl
      rw [hc, Fin.snoc_last, Fin.snoc_last]
  rw [periodicEnergy_def, sum_discretizedTorus hM]
  simp_rw [sum_discretizedTorus hM, Set.indicator_apply, Finset.mem_coe,
    torusPoint_mem_weakLHPointSet hM, Pi.one_apply]
  have hsum1 (x : Fin d → Fin M) :
      (∑ y : Fin d → Fin M,
          (if x ∈ weakLHGraph hd F then (1 : ℝ) else 0) *
            (if y ∈ weakLHGraph hd F then 1 else 0) *
            etpVec etp (torusPoint M x) (torusPoint M y)) =
        if x ∈ weakLHGraph hd F then
          ∑ n : Fin (d - 1) → Fin M, etpVec etp (torusPoint M x) (torusPoint M (g n))
        else 0 := by
    by_cases hx : x ∈ weakLHGraph hd F
    · simp only [hx, ↓reduceIte, one_mul]
      have hite : (∑ y : Fin d → Fin M,
            (if y ∈ weakLHGraph hd F then (1 : ℝ) else 0) *
              etpVec etp (torusPoint M x) (torusPoint M y)) =
          ∑ y ∈ weakLHGraph hd F, etpVec etp (torusPoint M x) (torusPoint M y) := by
        calc _ = ∑ y : Fin d → Fin M,
                if y ∈ weakLHGraph hd F then etpVec etp (torusPoint M x) (torusPoint M y) else 0 :=
              Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
          _ = _ := by
              rw [← Finset.sum_filter,
                show (Finset.univ.filter fun y ↦ y ∈ weakLHGraph hd F) = weakLHGraph hd F by
                  ext y; simp]
      rw [hite, weakLHGraph_def, Finset.sum_image fun _ _ _ _ h ↦ hg_inj h]
    · simp [hx]
  simp_rw [hsum1, ← Finset.sum_filter]
  rw [show (Finset.univ.filter fun x ↦ x ∈ weakLHGraph hd F) = weakLHGraph hd F by ext x; simp,
    weakLHGraph_def, Finset.sum_image fun _ _ _ _ h ↦ hg_inj h]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ hfac m n

private lemma sum_hammingPairProb_mul_etp {M : ℕ} (hM : 2 ≤ M)
    {etp : ℝ → ℝ → ℝ} (hetp : IsEnergyTriple etp) (δ : ℕ) :
    ∑ p : Fin M, ∑ q : Fin M,
        hammingPairProb M δ p q * etp (torusCoord M p) (torusCoord M q) =
      (-(1 / ((M : ℝ) - 1))) ^ δ * ((energyDiagSum etp M - energyRowSum etp M) / (M : ℝ)) +
        energyRowSum etp M / (M : ℝ) := by
  have hM1 : 1 ≤ M := by omega
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hM1_ne : (M : ℝ) - 1 ≠ 0 := sub_one_ne_zero_of_two_le' hM
  have hden : ((M : ℝ) - 1) ^ δ ≠ 0 := pow_ne_zero _ hM1_ne
  have hprob (p q : Fin M) :
      hammingPairProb M δ p q =
        (((M : ℝ) - 1) ^ δ - (-1 : ℝ) ^ δ) / ((M : ℝ) ^ 2 * ((M : ℝ) - 1) ^ δ) +
          if p = q then (-1 : ℝ) ^ δ / ((M : ℝ) * ((M : ℝ) - 1) ^ δ) else 0 := by
    rw [hammingPairProb_eq_natPow hM]
    split_ifs
    · field_simp [hM0, hden]; ring
    · ring
  simp_rw [hprob, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  have htot : ∑ p : Fin M, ∑ q : Fin M, etp (torusCoord M p) (torusCoord M q) =
      (M : ℝ) * energyRowSum etp M := by
    simp_rw [torusCoord_apply, hetp.rowSum_eq hM1, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hdiag : (∑ p : Fin M, ∑ q : Fin M,
      (if p = q then (-1 : ℝ) ^ δ / ((M : ℝ) * ((M : ℝ) - 1) ^ δ) else 0) *
        etp (torusCoord M p) (torusCoord M q)) =
      ((-1 : ℝ) ^ δ / ((M : ℝ) * ((M : ℝ) - 1) ^ δ)) * energyDiagSum etp M := by
    rw [energyDiagSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single p]
    · simp [torusCoord_apply]
    · intro q _ hqp; simp [hqp.symm]
    · exact fun hnot ↦ (hnot (Finset.mem_univ p)).elim
  rw [htot, hdiag, show -(1 / ((M : ℝ) - 1)) = (-1 : ℝ) / ((M : ℝ) - 1) by ring, div_pow]
  field_simp [hM0, hden]; ring

private lemma prod_sum_etp_factor {k M : ℕ} (w : Fin M → Fin M → ℝ) :
    (∑ m : Fin k → Fin M, ∑ n : Fin k → Fin M, ∏ j : Fin k, w (m j) (n j)) =
      (∑ a : Fin M, ∑ b : Fin M, w a b) ^ k := by
  let piProd : (Fin k → Fin M × Fin M) ≃ (Fin k → Fin M) × (Fin k → Fin M) :=
    { toFun := fun f ↦ (fun j ↦ (f j).1, fun j ↦ (f j).2)
      invFun := fun p j ↦ (p.1 j, p.2 j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.sum_prod_type']
  calc ∑ p : (Fin k → Fin M) × (Fin k → Fin M), ∏ j : Fin k, w (p.1 j) (p.2 j)
      = ∑ f : Fin k → Fin M × Fin M, ∏ j : Fin k, w (f j).1 (f j).2 :=
        (Fintype.sum_equiv piProd _ _ fun _ ↦ rfl).symm
    _ = ∏ _j : Fin k, ∑ ab : Fin M × Fin M, w ab.1 ab.2 :=
        (Fintype.prod_sum fun _ (ab : Fin M × Fin M) ↦ w ab.1 ab.2).symm
    _ = (∑ a : Fin M, ∑ b : Fin M, w a b) ^ k := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Fintype.sum_prod_type' fun a b ↦ w a b]

private lemma prod_sum_etp_weighted_eq {k M : ℕ} (hM : 2 ≤ M)
    {etp : ℝ → ℝ → ℝ} (hetp : IsEnergyTriple etp) :
    (∑ m : Fin k → Fin M, ∑ n : Fin k → Fin M,
        (∏ j : Fin k, etp (torusCoord M (m j)) (torusCoord M (n j))) *
          (-(1 / ((M : ℝ) - 1))) ^ hammingDist m n) =
      ((M : ℝ) * (energyDiagSum etp M - energyRowSum etp M) / ((M : ℝ) - 1)) ^ k := by
  have hM1 : 1 ≤ M := by omega
  have hM1_ne : (M : ℝ) - 1 ≠ 0 := sub_one_ne_zero_of_two_le' hM
  let c : ℝ := -(1 / ((M : ℝ) - 1))
  have hham (m n : Fin k → Fin M) :
      (-(1 / ((M : ℝ) - 1))) ^ hammingDist m n =
        ∏ j : Fin k, (if m j = n j then 1 else c) := by
    have h1 : ∏ j : Fin k, (if m j = n j then (1 : ℝ) else c) =
        ∏ j : Fin k, (if m j ≠ n j then c else 1) :=
      Finset.prod_congr rfl fun j _ ↦ by
        by_cases h : m j = n j
        · simp [h]
        · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim,
            ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]
    rw [h1, ← Finset.prod_filter, Finset.prod_const]; rfl
  simp_rw [hham, ← Finset.prod_mul_distrib]
  rw [prod_sum_etp_factor (fun a b ↦ etp (torusCoord M a) (torusCoord M b) *
    if a = b then 1 else c)]
  congr 1
  have hrew (a b : Fin M) :
      etp (torusCoord M a) (torusCoord M b) * (if a = b then 1 else c) =
        c * etp (torusCoord M a) (torusCoord M b) +
          (if a = b then (1 - c) * etp (torusCoord M a) (torusCoord M b) else 0) := by
    split_ifs <;> ring
  simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
  have htot : ∑ a : Fin M, ∑ b : Fin M, etp (torusCoord M a) (torusCoord M b) =
      (M : ℝ) * energyRowSum etp M := by
    simp_rw [torusCoord_apply, hetp.rowSum_eq hM1, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hdiag : (∑ a : Fin M, ∑ b : Fin M,
      (if a = b then (1 - c) * etp (torusCoord M a) (torusCoord M b) else 0)) =
      (1 - c) * energyDiagSum etp M := by
    rw [energyDiagSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp [torusCoord_apply]
    · intro b _ hba; simp [hba.symm]
    · exact fun hnot ↦ (hnot (Finset.mem_univ a)).elim
  rw [htot, hdiag]; dsimp only [c]; field_simp [hM1_ne]; ring

private lemma prod_sum_etp_unweighted_eq {k M : ℕ} (hM : 1 ≤ M)
    {etp : ℝ → ℝ → ℝ} (hetp : IsEnergyTriple etp) :
    (∑ m : Fin k → Fin M, ∑ n : Fin k → Fin M,
        ∏ j : Fin k, etp (torusCoord M (m j)) (torusCoord M (n j))) =
      ((M : ℝ) * energyRowSum etp M) ^ k := by
  rw [prod_sum_etp_factor (fun a b ↦ etp (torusCoord M a) (torusCoord M b))]
  congr 1
  simp_rw [torusCoord_apply, hetp.rowSum_eq hM, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- Expected periodic $\mathcal{T}$-energy over uniform coordinate permutations
`σ : Fin d → Equiv.Perm (Fin M)` acting on ANY fixed weak $M$-Latin hypercube `H₀` ($d \ge 2$,
$M \ge 2$):
$\mathbb{E}_\sigma[E_{\mathcal{T}}^{\mathrm{per}}(\sigma \cdot \mathcal{H}_0)] =
M^{d-2} \bigl(\frac{(\Delta - T)^d}{(M-1)^{d-1}} + T^d\bigr)$. -/
theorem expectation_periodicEnergy_permWeakLH {d M : ℕ} (hd : 2 ≤ d) (hM : 2 ≤ M)
    {etp : ℝ → ℝ → ℝ} (hetp : IsEnergyTriple etp)
    {H₀ : Finset (Fin d → Fin M)} (hH₀ : IsWeakLatinHypercube H₀) :
    (∑ σ : Fin d → Equiv.Perm (Fin M),
        periodicEnergy etp d M
          (by classical exact
            Set.indicator (weakLHPointSet (permWeakLH σ H₀) : Set (Fin d → ℝ)) 1)) /
      (Fintype.card (Fin d → Equiv.Perm (Fin M)) : ℝ) =
    (M : ℝ) ^ (d - 2) *
      ((energyDiagSum etp M - energyRowSum etp M) ^ d / ((M : ℝ) - 1) ^ (d - 1) +
        energyRowSum etp M ^ d) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hM1 : 1 ≤ M := by omega
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hM1_ne : (M : ℝ) - 1 ≠ 0 := sub_one_ne_zero_of_two_le' hM
  let F₀ := ((weakLHEquivFun hd1).symm ⟨H₀, hH₀⟩).1
  have hF₀ : IsWeakLatinHypercubeFun F₀ := ((weakLHEquivFun hd1).symm ⟨H₀, hH₀⟩).2
  have hH₀_eq : H₀ = weakLHGraph hd1 F₀ :=
    (congrArg Subtype.val ((weakLHEquivFun hd1).right_inv ⟨H₀, hH₀⟩)).symm
  let S_perm := (Fin (d - 1) → Equiv.Perm (Fin M)) × Equiv.Perm (Fin M)
  have hcard_eq : (Fintype.card (Fin d → Equiv.Perm (Fin M)) : ℝ) = (Fintype.card S_perm : ℝ) := by
    exact_mod_cast Fintype.card_congr (permSplitEquiv hd1)
  have hsum_eq :
      (∑ σ : Fin d → Equiv.Perm (Fin M),
        periodicEnergy etp d M
          (Set.indicator (weakLHPointSet (permWeakLH σ H₀) : Set (Fin d → ℝ)) 1)) =
      ∑ τπ : S_perm,
        periodicEnergy etp d M
          (Set.indicator
            (weakLHPointSet (weakLHGraph hd1 (permWeakLHFun τπ.1 τπ.2 F₀)) : Set (Fin d → ℝ)) 1) :=
    Fintype.sum_equiv (permSplitEquiv hd1) _ _ fun σ ↦ by
      rw [hH₀_eq, permWeakLH_weakLHGraph hd1 σ F₀, permSplitEquiv_def]
  rw [hcard_eq, hsum_eq]
  simp_rw [periodicEnergy_weakLHGraph_eq hd1 hM1 etp]
  have hswap1 :
      (∑ τπ : S_perm, ∑ m : Fin (d - 1) → Fin M, ∑ n : Fin (d - 1) → Fin M,
        (∏ j : Fin (d - 1), etp (torusCoord M (m j)) (torusCoord M (n j))) *
          etp (torusCoord M (permWeakLHFun τπ.1 τπ.2 F₀ m))
            (torusCoord M (permWeakLHFun τπ.1 τπ.2 F₀ n))) / (Fintype.card S_perm : ℝ) =
      ∑ m : Fin (d - 1) → Fin M, ∑ n : Fin (d - 1) → Fin M,
        (∏ j : Fin (d - 1), etp (torusCoord M (m j)) (torusCoord M (n j))) *
          ((∑ τπ : S_perm,
              etp (torusCoord M (permWeakLHFun τπ.1 τπ.2 F₀ m))
                (torusCoord M (permWeakLHFun τπ.1 τπ.2 F₀ n))) /
            (Fintype.card S_perm : ℝ)) := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := S_perm)), ← Finset.mul_sum]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun n _ ↦ mul_div_assoc _ _ _
  rw [hswap1]
  have hinner_pq (m n : Fin (d - 1) → Fin M) :
      (∑ τπ : S_perm,
          etp (torusCoord M (permWeakLHFun τπ.1 τπ.2 F₀ m))
            (torusCoord M (permWeakLHFun τπ.1 τπ.2 F₀ n))) /
        (Fintype.card S_perm : ℝ) =
      ∑ p : Fin M, ∑ q : Fin M,
        hammingPairProb M (hammingDist m n) p q * etp (torusCoord M p) (torusCoord M q) := by
    have hpart : (Finset.univ : Finset S_perm) =
        (Finset.univ : Finset (Fin M × Fin M)).biUnion (fun pq ↦
          Finset.univ.filter fun τπ : S_perm ↦
            permWeakLHFun τπ.1 τπ.2 F₀ m = pq.1 ∧ permWeakLHFun τπ.1 τπ.2 F₀ n = pq.2) := by
      ext τπ; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      exact ⟨(permWeakLHFun τπ.1 τπ.2 F₀ m, permWeakLHFun τπ.1 τπ.2 F₀ n), rfl, rfl⟩
    have hdisj : ((Finset.univ : Finset (Fin M × Fin M)) : Set (Fin M × Fin M)).PairwiseDisjoint
        (fun pq ↦ Finset.univ.filter fun τπ : S_perm ↦
          permWeakLHFun τπ.1 τπ.2 F₀ m = pq.1 ∧ permWeakLHFun τπ.1 τπ.2 F₀ n = pq.2) :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
        hne (Prod.ext ((Finset.mem_filter.mp h₁).2.1.symm.trans (Finset.mem_filter.mp h₂).2.1)
          ((Finset.mem_filter.mp h₁).2.2.symm.trans (Finset.mem_filter.mp h₂).2.2))
    conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
    rw [Finset.sum_div, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hconst : (∑ τπ ∈ Finset.univ.filter (fun τπ : S_perm ↦
          permWeakLHFun τπ.1 τπ.2 F₀ m = p ∧ permWeakLHFun τπ.1 τπ.2 F₀ n = q),
        etp (torusCoord M (permWeakLHFun τπ.1 τπ.2 F₀ m))
          (torusCoord M (permWeakLHFun τπ.1 τπ.2 F₀ n))) =
        ((Finset.univ.filter fun τπ : S_perm ↦
          permWeakLHFun τπ.1 τπ.2 F₀ m = p ∧ permWeakLHFun τπ.1 τπ.2 F₀ n = q).card : ℝ) *
          etp (torusCoord M p) (torusCoord M q) := by
      calc _ = ∑ _τπ ∈ Finset.univ.filter (fun τπ : S_perm ↦
              permWeakLHFun τπ.1 τπ.2 F₀ m = p ∧ permWeakLHFun τπ.1 τπ.2 F₀ n = q),
            etp (torusCoord M p) (torusCoord M q) :=
              Finset.sum_congr rfl fun τπ hτπ ↦ by
                rcases (Finset.mem_filter.mp hτπ).2 with ⟨hp, hq⟩; rw [hp, hq]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst, mul_div_right_comm, ← permWeakLHPairProb_def F₀ m n p q,
      permWeakLHPairProb_eq_hammingPairProb hM hF₀ m n p q]
  simp_rw [hinner_pq, sum_hammingPairProb_mul_etp hM hetp]
  have hlin :
      (∑ m : Fin (d - 1) → Fin M, ∑ n : Fin (d - 1) → Fin M,
        (∏ j : Fin (d - 1), etp (torusCoord M (m j)) (torusCoord M (n j))) *
          ((-(1 / ((M : ℝ) - 1))) ^ hammingDist m n *
              ((energyDiagSum etp M - energyRowSum etp M) / (M : ℝ)) +
            energyRowSum etp M / (M : ℝ))) =
      (∑ m : Fin (d - 1) → Fin M, ∑ n : Fin (d - 1) → Fin M,
          (∏ j : Fin (d - 1), etp (torusCoord M (m j)) (torusCoord M (n j))) *
            (-(1 / ((M : ℝ) - 1))) ^ hammingDist m n) *
        ((energyDiagSum etp M - energyRowSum etp M) / (M : ℝ)) +
      (∑ m : Fin (d - 1) → Fin M, ∑ n : Fin (d - 1) → Fin M,
          ∏ j : Fin (d - 1), etp (torusCoord M (m j)) (torusCoord M (n j))) *
        (energyRowSum etp M / (M : ℝ)) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, Finset.sum_mul]
  rw [hlin, prod_sum_etp_weighted_eq hM hetp, prod_sum_etp_unweighted_eq hM1 hetp]
  have hpowM : (M : ℝ) ^ (d - 1) = (M : ℝ) ^ (d - 2) * (M : ℝ) := by
    rw [← pow_succ, show d - 2 + 1 = d - 1 by omega]
  have hpowD : (energyDiagSum etp M - energyRowSum etp M) ^ d =
      (energyDiagSum etp M - energyRowSum etp M) *
        (energyDiagSum etp M - energyRowSum etp M) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ']
  have hpowT : energyRowSum etp M ^ d = energyRowSum etp M * energyRowSum etp M ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ']
  have hden1 : ((M : ℝ) - 1) ^ (d - 1) ≠ 0 := pow_ne_zero _ hM1_ne
  rw [div_pow, mul_pow, mul_pow, hpowM, hpowD, hpowT]
  field_simp [hM0, hden1]

/-- Expected periodic $\mathcal{T}$-energy as $\mathcal{H}$ runs uniformly over all $d$-dimensional
weak $M$-Latin hypercubes ($d \ge 2$, $M \ge 2$):
$\mathbb{E}_{\mathcal{H}}[E_{\mathcal{T}}^{\mathrm{per}}(\mathcal{H})] =
M^{d-2} \bigl(\frac{(\Delta - T)^d}{(M-1)^{d-1}} + T^d\bigr)$. -/
theorem expectation_periodicEnergy_weakLH {d M : ℕ} (hd : 2 ≤ d) (hM : 2 ≤ M)
    {etp : ℝ → ℝ → ℝ} (hetp : IsEnergyTriple etp) :
    (∑ H ∈ weakLHFinset d M,
        periodicEnergy etp d M
          (by classical exact Set.indicator (weakLHPointSet H : Set (Fin d → ℝ)) 1)) /
      ((weakLHFinset d M).card : ℝ) =
    (M : ℝ) ^ (d - 2) *
      ((energyDiagSum etp M - energyRowSum etp M) ^ d / ((M : ℝ) - 1) ^ (d - 1) +
        energyRowSum etp M ^ d) := by
  classical
  have hcard_pos : (0 : ℝ) < ((weakLHFinset d M).card : ℝ) := by
    exact_mod_cast card_weakLHFinset_pos (by omega) (by omega)
  have hperm_pos : (0 : ℝ) < (Fintype.card (Fin d → Equiv.Perm (Fin M)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  let E (H : Finset (Fin d → Fin M)) : ℝ :=
    periodicEnergy etp d M (Set.indicator (weakLHPointSet H : Set (Fin d → ℝ)) 1)
  have havg : (∑ H ∈ weakLHFinset d M, E H) =
      (∑ σ : Fin d → Equiv.Perm (Fin M), ∑ H ∈ weakLHFinset d M, E (permWeakLH σ H)) /
        (Fintype.card (Fin d → Equiv.Perm (Fin M)) : ℝ) := by
    simp_rw [sum_weakLHFinset_permWeakLH]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hperm_pos.ne']
  change (∑ H ∈ weakLHFinset d M, E H) / ((weakLHFinset d M).card : ℝ) = _
  rw [havg, Finset.sum_comm, Finset.sum_div]
  have hcongr : ∑ H ∈ weakLHFinset d M,
        (∑ σ : Fin d → Equiv.Perm (Fin M), E (permWeakLH σ H)) /
          (Fintype.card (Fin d → Equiv.Perm (Fin M)) : ℝ) =
      ∑ _H ∈ weakLHFinset d M,
        (M : ℝ) ^ (d - 2) *
          ((energyDiagSum etp M - energyRowSum etp M) ^ d / ((M : ℝ) - 1) ^ (d - 1) +
            energyRowSum etp M ^ d) :=
    Finset.sum_congr rfl fun H hH ↦
      expectation_periodicEnergy_permWeakLH hd hM hetp (mem_weakLHFinset.mp hH)
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard_pos.ne']

/-! ### 2. Expected Periodic $L_2$-Discrepancy and Simultaneous Upper Bounds -/

private lemma periodicDiscrepancy_from_energy {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    {H : Finset (Fin d → Fin M)} (hH : IsWeakLatinHypercube H) :
    weightedL2PeriodicDiscrepancySq (weakLHPointSet H) (fun _ ↦ 1) =
      -((M : ℝ) ^ (d - 1)) ^ 2 / (3 : ℝ) ^ d +
        periodicEnergy discrepancyEtp d M
          (by classical exact Set.indicator (weakLHPointSet H : Set (Fin d → ℝ)) 1) := by
  classical
  rw [weightedL2PeriodicDiscrepancySq_eq_indicator_subset
      (weakLHPointSet_subset_discretizedTorus H),
    weightedL2PeriodicDiscrepancySq_discretizedTorus_eq hM]
  have hsum : (∑ x ∈ discretizedTorus d M,
        Set.indicator (weakLHPointSet H : Set (Fin d → ℝ)) (1 : (Fin d → ℝ) → ℝ) x) =
      (M : ℝ) ^ (d - 1) := by
    rw [sum_discretizedTorus hM]
    have hite : (∑ m : Fin d → Fin M,
          Set.indicator (weakLHPointSet H : Set (Fin d → ℝ)) (1 : (Fin d → ℝ) → ℝ)
            (torusPoint M m)) =
        ∑ _m ∈ H, (1 : ℝ) := by
      simp_rw [Set.indicator_apply, Finset.mem_coe, torusPoint_mem_weakLHPointSet hM,
        Pi.one_apply, ← Finset.sum_filter]
      rw [show (Finset.univ.filter fun m ↦ m ∈ H) = H by ext m; simp]
    rw [hite, Finset.sum_const, nsmul_eq_mul, mul_one, hH.card_eq hd, Nat.cast_pow]
  rw [hsum]

private lemma periodicDiscrepancySq_weakLH_one {d : ℕ} (hd : 1 ≤ d)
    {H : Finset (Fin d → Fin 1)} (hH : IsWeakLatinHypercube H) :
    weightedL2PeriodicDiscrepancySq (weakLHPointSet H) (fun _ ↦ 1) =
      (((1 : ℝ) - 1) * ((1 : ℝ) + 1) ^ d + (2 * (1 : ℝ) ^ 2 + 1) ^ d -
          (2 : ℝ) ^ d * (1 : ℝ) ^ (2 * d)) / ((6 : ℝ) ^ d * (1 : ℝ) ^ 2) := by
  classical
  let F := ((weakLHEquivFun hd).symm ⟨H, hH⟩).1
  have hH_eq : H = weakLHGraph hd F :=
    (congrArg Subtype.val ((weakLHEquivFun hd).right_inv ⟨H, hH⟩)).symm
  rw [periodicDiscrepancy_from_energy hd (le_refl 1) hH, hH_eq,
    periodicEnergy_weakLHGraph_eq hd (le_refl 1) discrepancyEtp F]
  have hcoord (x : Fin 1) : torusCoord 1 x = 0 := by
    simp [torusCoord_apply, Subsingleton.elim x 0]
  have hetp (x y : Fin 1) : discrepancyEtp (torusCoord 1 x) (torusCoord 1 y) = 1 / 2 := by
    rw [hcoord, hcoord, discrepancyEtp_apply]; norm_num
  simp_rw [hetp, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum : (∑ _m : Fin (d - 1) → Fin 1, ∑ _n : Fin (d - 1) → Fin 1,
        (1 / 2 : ℝ) ^ (d - 1) * (1 / 2)) = (1 / 2 : ℝ) ^ d := by
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      one_pow, one_nsmul, one_nsmul, ← pow_succ, Nat.sub_add_cancel hd]
  rw [hsum, one_div_pow]
  have h6 : (6 : ℝ) ^ d = (2 : ℝ) ^ d * (3 : ℝ) ^ d := by rw [← mul_pow]; norm_num
  have h2 : (2 : ℝ) ^ d ≠ 0 := by positivity
  have h3 : (3 : ℝ) ^ d ≠ 0 := by positivity
  rw [h6]; field_simp [h2, h3]; ring

private lemma discrepancy_energy_rhs_simplify {d M : ℕ} (hd : 2 ≤ d) (hM : 2 ≤ M) :
    -((M : ℝ) ^ (d - 1)) ^ 2 / (3 : ℝ) ^ d +
      (M : ℝ) ^ (d - 2) *
        ((energyDiagSum discrepancyEtp M - energyRowSum discrepancyEtp M) ^ d /
            ((M : ℝ) - 1) ^ (d - 1) +
          energyRowSum discrepancyEtp M ^ d) =
    (((M : ℝ) - 1) * ((M : ℝ) + 1) ^ d + (2 * (M : ℝ) ^ 2 + 1) ^ d -
        (2 : ℝ) ^ d * (M : ℝ) ^ (2 * d)) / ((6 : ℝ) ^ d * (M : ℝ) ^ 2) := by
  have hM1 : 1 ≤ M := by omega
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hM1_ne : (M : ℝ) - 1 ≠ 0 := sub_one_ne_zero_of_two_le' hM
  have hden1 : ((M : ℝ) - 1) ^ (d - 1) ≠ 0 := pow_ne_zero _ hM1_ne
  have h6d : (6 : ℝ) ^ d ≠ 0 := by positivity
  have h3d : (3 : ℝ) ^ d ≠ 0 := by positivity
  rw [energyDiagSum_discrepancyEtp M, energyRowSum_discrepancyEtp hM1]
  have hdiff : (M : ℝ) / 2 - (2 * (M : ℝ) ^ 2 + 1) / (6 * (M : ℝ)) =
      ((M : ℝ) - 1) * ((M : ℝ) + 1) / (6 * (M : ℝ)) := by field_simp [hM0]; ring
  have hpow1 : ((M : ℝ) ^ (d - 1)) ^ 2 = (M : ℝ) ^ (2 * d - 2) := by
    rw [← pow_mul]; congr 1; omega
  have hpow2 : (6 * (M : ℝ)) ^ d = (6 : ℝ) ^ d * ((M : ℝ) ^ (d - 2) * (M : ℝ) ^ 2) := by
    rw [mul_pow, ← pow_add, Nat.sub_add_cancel hd]
  have hpow3 : ((M : ℝ) - 1) ^ d = ((M : ℝ) - 1) * ((M : ℝ) - 1) ^ (d - 1) := by
    conv_lhs => rw [show d = d - 1 + 1 by omega, pow_succ']
  have hpow4 : (M : ℝ) ^ (2 * d) = (M : ℝ) ^ (2 * d - 2) * (M : ℝ) ^ 2 := by
    rw [← pow_add, show 2 * d - 2 + 2 = 2 * d by omega]
  have h6eq : (6 : ℝ) ^ d = (2 : ℝ) ^ d * (3 : ℝ) ^ d := by
    rw [← mul_pow]; norm_num
  have hMd2 : (M : ℝ) ^ (d - 2) ≠ 0 := by positivity
  rw [hdiff, hpow1, div_pow, mul_pow, hpow3, div_pow, hpow2, hpow4]
  field_simp [hM0, hden1, h6d, h3d, hMd2]
  rw [h6eq]; ring

/-- Expected squared periodic $L_2$-discrepancy over uniform coordinate permutations
`σ : Fin d → Equiv.Perm (Fin M)` acting on any fixed weak $M$-Latin hypercube `H₀` ($d \ge 2$,
$M \ge 1$):
$\mathbb{E}_\sigma[L_2^{\mathrm{per}}(\sigma \cdot \mathcal{H}_0)^2] =
\frac{(M-1)(M+1)^d + (2M^2+1)^d - 2^d M^{2d}}{6^d M^2}$. -/
theorem expectation_l2PeriodicDiscrepancySq_permWeakLH {d M : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M)
    {H₀ : Finset (Fin d → Fin M)} (hH₀ : IsWeakLatinHypercube H₀) :
    (∑ σ : Fin d → Equiv.Perm (Fin M),
        weightedL2PeriodicDiscrepancySq (weakLHPointSet (permWeakLH σ H₀)) (fun _ ↦ 1)) /
      (Fintype.card (Fin d → Equiv.Perm (Fin M)) : ℝ) =
    (((M : ℝ) - 1) * ((M : ℝ) + 1) ^ d + (2 * (M : ℝ) ^ 2 + 1) ^ d -
        (2 : ℝ) ^ d * (M : ℝ) ^ (2 * d)) / ((6 : ℝ) ^ d * (M : ℝ) ^ 2) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hperm_pos : (0 : ℝ) < (Fintype.card (Fin d → Equiv.Perm (Fin M)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rcases eq_or_lt_of_le hM with rfl | hM2
  · have hconst : ∀ σ : Fin d → Equiv.Perm (Fin 1),
        weightedL2PeriodicDiscrepancySq (weakLHPointSet (permWeakLH σ H₀)) (fun _ ↦ 1) =
          (((1 : ℝ) - 1) * ((1 : ℝ) + 1) ^ d + (2 * (1 : ℝ) ^ 2 + 1) ^ d -
              (2 : ℝ) ^ d * (1 : ℝ) ^ (2 * d)) / ((6 : ℝ) ^ d * (1 : ℝ) ^ 2) :=
      fun σ ↦ periodicDiscrepancySq_weakLH_one hd1 (isWeakLatinHypercube_permWeakLH σ hH₀)
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hperm_pos.ne']
    norm_num
  · have hrew : (∑ σ : Fin d → Equiv.Perm (Fin M),
          weightedL2PeriodicDiscrepancySq (weakLHPointSet (permWeakLH σ H₀)) (fun _ ↦ 1)) =
        ∑ σ : Fin d → Equiv.Perm (Fin M),
          (-((M : ℝ) ^ (d - 1)) ^ 2 / (3 : ℝ) ^ d +
            periodicEnergy discrepancyEtp d M
              (Set.indicator (weakLHPointSet (permWeakLH σ H₀) : Set (Fin d → ℝ)) 1)) :=
      Finset.sum_congr rfl fun σ _ ↦
        periodicDiscrepancy_from_energy hd1 hM (isWeakLatinHypercube_permWeakLH σ hH₀)
    rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div,
      mul_div_cancel_left₀ _ hperm_pos.ne',
      expectation_periodicEnergy_permWeakLH hd hM2 isEnergyTriple_discrepancyEtp hH₀,
      discrepancy_energy_rhs_simplify hd hM2]

/-- Expected squared periodic $L_2$-discrepancy as $\mathcal{H}$ runs uniformly over all
$d$-dimensional weak $M$-Latin hypercubes ($d \ge 2$, $M \ge 1$):
$\mathbb{E}_{\mathcal{H}}[L_2^{\mathrm{per}}(\mathcal{H})^2] =
\frac{(M-1)(M+1)^d + (2M^2+1)^d - 2^d M^{2d}}{6^d M^2}$. -/
theorem expectation_l2PeriodicDiscrepancySq_weakLH {d M : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M) :
    (∑ H ∈ weakLHFinset d M,
        weightedL2PeriodicDiscrepancySq (weakLHPointSet H) (fun _ ↦ 1)) /
      ((weakLHFinset d M).card : ℝ) =
    (((M : ℝ) - 1) * ((M : ℝ) + 1) ^ d + (2 * (M : ℝ) ^ 2 + 1) ^ d -
        (2 : ℝ) ^ d * (M : ℝ) ^ (2 * d)) / ((6 : ℝ) ^ d * (M : ℝ) ^ 2) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hcard_pos : (0 : ℝ) < ((weakLHFinset d M).card : ℝ) := by
    exact_mod_cast card_weakLHFinset_pos hd1 hM
  rcases eq_or_lt_of_le hM with rfl | hM2
  · have hconst : ∑ H ∈ weakLHFinset d 1,
          weightedL2PeriodicDiscrepancySq (weakLHPointSet H) (fun _ ↦ 1) =
        ∑ _H ∈ weakLHFinset d 1,
          (((1 : ℝ) - 1) * ((1 : ℝ) + 1) ^ d + (2 * (1 : ℝ) ^ 2 + 1) ^ d -
              (2 : ℝ) ^ d * (1 : ℝ) ^ (2 * d)) / ((6 : ℝ) ^ d * (1 : ℝ) ^ 2) :=
      Finset.sum_congr rfl fun _ hH ↦
        periodicDiscrepancySq_weakLH_one hd1 (mem_weakLHFinset.mp hH)
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard_pos.ne']
    norm_num
  · have hrew : (∑ H ∈ weakLHFinset d M,
          weightedL2PeriodicDiscrepancySq (weakLHPointSet H) (fun _ ↦ 1)) =
        ∑ H ∈ weakLHFinset d M,
          (-((M : ℝ) ^ (d - 1)) ^ 2 / (3 : ℝ) ^ d +
            periodicEnergy discrepancyEtp d M
              (Set.indicator (weakLHPointSet H : Set (Fin d → ℝ)) 1)) :=
      Finset.sum_congr rfl fun _ hH ↦
        periodicDiscrepancy_from_energy hd1 hM (mem_weakLHFinset.mp hH)
    rw [hrew, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_div,
      mul_div_cancel_left₀ _ hcard_pos.ne',
      expectation_periodicEnergy_weakLH hd hM2 isEnergyTriple_discrepancyEtp,
      discrepancy_energy_rhs_simplify hd hM2]

/-- Explicit $o(1)$ relative error sequence for the random weak Latin hypercube periodic
$L_2$-discrepancy upper bound ($d \ge 4$): satisfies
$(1 + \mathrm{upperBoundErr}(d, M))^2 \cdot \frac{d}{2 \cdot 3^d} M^{2d-4} =
\mathbb{E}_{\mathcal{H}}[L_2^{\mathrm{per}}(\mathcal{H})^2]$ for all $M \ge 1$. -/
noncomputable def upperBoundErr (d M : ℕ) : ℝ :=
  if M = 0 then 0
  else
    Real.sqrt ((((2 * (M : ℝ) ^ 2 + 1) ^ d - (2 * (M : ℝ) ^ 2) ^ d) +
        ((M : ℝ) - 1) * ((M : ℝ) + 1) ^ d) /
      ((M : ℝ) ^ (2 * d - 2) * ((2 : ℝ) ^ (d - 1) * (d : ℝ)))) - 1

theorem upperBoundErr_def (d M : ℕ) :
    upperBoundErr d M =
      if M = 0 then 0
      else
        Real.sqrt ((((2 * (M : ℝ) ^ 2 + 1) ^ d - (2 * (M : ℝ) ^ 2) ^ d) +
            ((M : ℝ) - 1) * ((M : ℝ) + 1) ^ d) /
          ((M : ℝ) ^ (2 * d - 2) * ((2 : ℝ) ^ (d - 1) * (d : ℝ)))) - 1 := rfl

/-- Explicit $o(1)$ relative error sequence for the random weak Latin hypercube extreme
$L_2$-discrepancy upper bound ($d \ge 4$): satisfies
$(1 + \mathrm{extremeUpperBoundErr}(d, M))^2 \cdot \frac{d}{12^d} M^{2d-4} =
2^{-d}\bigl(\mathbb{E}_{\mathcal{H}}[L_2^{\mathrm{per}}(\mathcal{H})^2] -
\frac{(2M^2+1)^d + (M^2-1)^d - (1+2^d)M^{2d}}{6^d M^2}\bigr)$ for all $M \ge 1$. -/
noncomputable def extremeUpperBoundErr (d M : ℕ) : ℝ :=
  if M = 0 then 0
  else
    Real.sqrt (((M : ℝ) ^ (2 * d) - ((M : ℝ) ^ 2 - 1) ^ d +
        ((M : ℝ) - 1) * ((M : ℝ) + 1) ^ d) /
      ((d : ℝ) * (M : ℝ) ^ (2 * d - 2))) - 1

theorem extremeUpperBoundErr_def (d M : ℕ) :
    extremeUpperBoundErr d M =
      if M = 0 then 0
      else
        Real.sqrt (((M : ℝ) ^ (2 * d) - ((M : ℝ) ^ 2 - 1) ^ d +
            ((M : ℝ) - 1) * ((M : ℝ) + 1) ^ d) /
          ((d : ℝ) * (M : ℝ) ^ (2 * d - 2))) - 1 := rfl

private lemma poly_diff_limit {d : ℕ} (hd : 1 ≤ d) (c s : ℝ) :
    Tendsto (fun M : ℕ ↦
        ((c * (M : ℝ) ^ 2 + s) ^ d - (c * (M : ℝ) ^ 2) ^ d) /
          ((M : ℝ) ^ (2 * d - 2) * (c ^ (d - 1) * (d : ℝ) * s)))
      atTop (𝓝 (if c ^ (d - 1) * (d : ℝ) * s = 0 then 0 else 1)) := by
  by_cases hcs : c ^ (d - 1) * (d : ℝ) * s = 0
  · simp [hcs]
  · simp only [hcs, ↓reduceIte]
    have hinv2 : Tendsto (fun M : ℕ ↦ (1 : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    let P (t : ℝ) : ℝ := ∑ j ∈ Finset.range d,
      (Nat.choose d j : ℝ) * c ^ j * s ^ (d - j) * t ^ (d - 1 - j)
    have hP_cont : Continuous P := by fun_prop
    have hP0 : P 0 = c ^ (d - 1) * (d : ℝ) * s := by
      dsimp only [P]
      rw [Finset.sum_eq_single (d - 1)]
      · have hch : Nat.choose d (d - 1) = d := by
          conv_lhs =>
            rw [← Nat.choose_symm (Nat.sub_le d 1), Nat.sub_sub_self hd, Nat.choose_one_right]
        rw [Nat.sub_self, pow_zero, mul_one, Nat.sub_sub_self hd, pow_one, hch]; ring
      · intro j hj _
        have hjlt : j < d - 1 := by rw [Finset.mem_range] at hj; omega
        rw [zero_pow (by omega : 0 < d - 1 - j).ne', mul_zero]
      · exact fun hnot ↦ (hnot (Finset.mem_range.mpr (by omega))).elim
    have hPtend : Tendsto (fun M : ℕ ↦ P ((1 : ℝ) / (M : ℝ) ^ 2) / (c ^ (d - 1) * (d : ℝ) * s))
        atTop (𝓝 1) := by
      have h1 := ((hP_cont.tendsto 0).comp hinv2).div_const (c ^ (d - 1) * (d : ℝ) * s)
      rwa [hP0, div_self hcs] at h1
    refine hPtend.congr' (eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
    have hM0 : (M : ℝ) ≠ 0 := by positivity
    have hbin : (c * (M : ℝ) ^ 2 + s) ^ d - (c * (M : ℝ) ^ 2) ^ d =
        ∑ j ∈ Finset.range d, (Nat.choose d j : ℝ) * (c * (M : ℝ) ^ 2) ^ j * s ^ (d - j) := by
      have hb := add_pow (c * (M : ℝ) ^ 2) s d
      rw [Finset.sum_range_succ] at hb
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one] at hb
      have hsum_eq : (∑ x ∈ Finset.range d, (c * (M : ℝ) ^ 2) ^ x * s ^ (d - x) *
            (Nat.choose d x : ℝ)) =
          ∑ j ∈ Finset.range d, (Nat.choose d j : ℝ) * (c * (M : ℝ) ^ 2) ^ j * s ^ (d - j) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    have hP_eq : P ((1 : ℝ) / (M : ℝ) ^ 2) * (M : ℝ) ^ (2 * d - 2) =
        ∑ j ∈ Finset.range d, (Nat.choose d j : ℝ) * (c * (M : ℝ) ^ 2) ^ j * s ^ (d - j) := by
      dsimp only [P]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < d := Finset.mem_range.mp hj
      have hexp : 2 * (d - 1 - j) + 2 * j = 2 * d - 2 := by omega
      rw [one_div, inv_pow, ← pow_mul, mul_pow, ← pow_mul]
      calc (Nat.choose d j : ℝ) * c ^ j * s ^ (d - j) * ((M : ℝ) ^ (2 * (d - 1 - j)))⁻¹ *
              (M : ℝ) ^ (2 * d - 2)
          = (Nat.choose d j : ℝ) * c ^ j * s ^ (d - j) *
              (((M : ℝ) ^ (2 * (d - 1 - j)))⁻¹ *
                ((M : ℝ) ^ (2 * (d - 1 - j)) * (M : ℝ) ^ (2 * j))) := by
            rw [← pow_add, hexp]; ring
        _ = (Nat.choose d j : ℝ) * (c ^ j * (M : ℝ) ^ (2 * j)) * s ^ (d - j) := by
            rw [inv_mul_cancel_left₀ (pow_ne_zero _ hM0)]; ring
    have hMpow_ne : (M : ℝ) ^ (2 * d - 2) ≠ 0 := pow_ne_zero _ hM0
    dsimp only
    rw [hbin, ← hP_eq, show P (1 / (M : ℝ) ^ 2) * (M : ℝ) ^ (2 * d - 2) /
        ((M : ℝ) ^ (2 * d - 2) * (c ^ (d - 1) * (d : ℝ) * s)) =
      P (1 / (M : ℝ) ^ 2) / (c ^ (d - 1) * (d : ℝ) * s) by
        field_simp [hMpow_ne]]

private lemma cross_term_limit {d : ℕ} (hd : 4 ≤ d) (a : ℝ) :
    Tendsto (fun M : ℕ ↦
        (((M : ℝ) - 1) * ((M : ℝ) + 1) ^ d) / ((M : ℝ) ^ (2 * d - 2) * a)) atTop (𝓝 0) := by
  by_cases ha : a = 0
  · simp [ha]
  · have hinv : Tendsto (fun M : ℕ ↦ (1 : ℝ) / (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hfac : Tendsto (fun M : ℕ ↦
        (1 - (1 : ℝ) / (M : ℝ)) * (1 + (1 : ℝ) / (M : ℝ)) ^ d *
          ((1 : ℝ) / (M : ℝ)) ^ (d - 3) / a) atTop (𝓝 0) := by
      have hpos : 0 < d - 3 := by omega
      have hpow0 : Tendsto (fun M : ℕ ↦ ((1 : ℝ) / (M : ℝ)) ^ (d - 3)) atTop (𝓝 0) := by
        simpa [zero_pow hpos.ne'] using hinv.pow (d - 3)
      have h1 : Tendsto (fun M : ℕ ↦
          ((1 : ℝ) - (1 : ℝ) / (M : ℝ)) * ((1 : ℝ) + (1 : ℝ) / (M : ℝ)) ^ d) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul
          (((tendsto_const_nhds (x := (1 : ℝ))).add hinv).pow d)
      simpa using (h1.mul hpow0).div_const a
    refine hfac.congr' (eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
    have hM0 : (M : ℝ) ≠ 0 := by positivity
    have h1a : 1 - (1 : ℝ) / (M : ℝ) = ((M : ℝ) - 1) / (M : ℝ) := by field_simp [hM0]
    have h1b : 1 + (1 : ℝ) / (M : ℝ) = ((M : ℝ) + 1) / (M : ℝ) := by field_simp [hM0]
    have hMpow : (M : ℝ) * (M : ℝ) ^ d * (M : ℝ) ^ (d - 3) = (M : ℝ) ^ (2 * d - 2) := by
      rw [← pow_succ', ← pow_add, show d + 1 + (d - 3) = 2 * d - 2 by omega]
    rw [h1a, h1b, div_pow, one_div_pow]
    field_simp [hM0, ha]; rw [← hMpow]; ring

/-- For every dimension $d \ge 4$, the periodic error sequence `upperBoundErr d M` tends to $0$ as
$M \to \infty$. -/
theorem tendsto_upperBoundErr {d : ℕ} (hd : 4 ≤ d) :
    Tendsto (upperBoundErr d) atTop (𝓝 0) := by
  have hd1 : 1 ≤ d := by omega
  have hne : (2 : ℝ) ^ (d - 1) * (d : ℝ) * 1 ≠ 0 := by positivity
  have hterm1 : Tendsto (fun M : ℕ ↦
      ((2 * (M : ℝ) ^ 2 + 1) ^ d - (2 * (M : ℝ) ^ 2) ^ d) /
        ((M : ℝ) ^ (2 * d - 2) * ((2 : ℝ) ^ (d - 1) * (d : ℝ)))) atTop (𝓝 1) := by
    have h := poly_diff_limit hd1 2 1
    rw [ite_eq_right_iff.mpr fun hc ↦ (hne hc).elim, mul_one] at h
    exact h
  have hterm2 := cross_term_limit hd ((2 : ℝ) ^ (d - 1) * (d : ℝ))
  have hsum : Tendsto (fun M : ℕ ↦
      (((2 * (M : ℝ) ^ 2 + 1) ^ d - (2 * (M : ℝ) ^ 2) ^ d) +
          ((M : ℝ) - 1) * ((M : ℝ) + 1) ^ d) /
        ((M : ℝ) ^ (2 * d - 2) * ((2 : ℝ) ^ (d - 1) * (d : ℝ)))) atTop (𝓝 1) := by
    simpa [add_div] using hterm1.add hterm2
  have hcont : Tendsto (fun M : ℕ ↦
      Real.sqrt ((((2 * (M : ℝ) ^ 2 + 1) ^ d - (2 * (M : ℝ) ^ 2) ^ d) +
          ((M : ℝ) - 1) * ((M : ℝ) + 1) ^ d) /
        ((M : ℝ) ^ (2 * d - 2) * ((2 : ℝ) ^ (d - 1) * (d : ℝ)))) - 1) atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 1).comp hsum |>.sub_const 1
  refine hcont.congr' (eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
  simp [upperBoundErr_def, show M ≠ 0 by omega]

/-- For every dimension $d \ge 4$, the extreme error sequence `extremeUpperBoundErr d M` tends to
$0$ as $M \to \infty$. -/
theorem tendsto_extremeUpperBoundErr {d : ℕ} (hd : 4 ≤ d) :
    Tendsto (extremeUpperBoundErr d) atTop (𝓝 0) := by
  have hd1 : 1 ≤ d := by omega
  have hne : (1 : ℝ) ^ (d - 1) * (d : ℝ) * (-1 : ℝ) ≠ 0 := by
    rw [one_pow, one_mul, mul_neg_one, neg_ne_zero]; positivity
  have hterm1' : Tendsto (fun M : ℕ ↦
      ((M : ℝ) ^ (2 * d) - ((M : ℝ) ^ 2 - 1) ^ d) / ((d : ℝ) * (M : ℝ) ^ (2 * d - 2)))
      atTop (𝓝 1) := by
    have h := poly_diff_limit hd1 1 (-1)
    rw [ite_eq_right_iff.mpr fun hc ↦ (hne hc).elim] at h
    refine h.congr fun M ↦ ?_
    have hpow : ((M : ℝ) ^ 2) ^ d = (M : ℝ) ^ (2 * d) := by rw [← pow_mul, mul_comm 2 d]
    rw [one_pow, one_mul, one_mul, ← sub_eq_add_neg, hpow]
    ring
  have hterm2 : Tendsto (fun M : ℕ ↦
      (((M : ℝ) - 1) * ((M : ℝ) + 1) ^ d) / ((d : ℝ) * (M : ℝ) ^ (2 * d - 2))) atTop (𝓝 0) := by
    simpa [mul_comm (d : ℝ)] using cross_term_limit hd (d : ℝ)
  have hsum : Tendsto (fun M : ℕ ↦
      ((M : ℝ) ^ (2 * d) - ((M : ℝ) ^ 2 - 1) ^ d + ((M : ℝ) - 1) * ((M : ℝ) + 1) ^ d) /
        ((d : ℝ) * (M : ℝ) ^ (2 * d - 2))) atTop (𝓝 1) := by
    simpa [add_div] using hterm1'.add hterm2
  have hcont : Tendsto (fun M : ℕ ↦
      Real.sqrt (((M : ℝ) ^ (2 * d) - ((M : ℝ) ^ 2 - 1) ^ d +
          ((M : ℝ) - 1) * ((M : ℝ) + 1) ^ d) /
        ((d : ℝ) * (M : ℝ) ^ (2 * d - 2))) - 1) atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 1).comp hsum |>.sub_const 1
  refine hcont.congr' (eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
  simp [extremeUpperBoundErr_def, show M ≠ 0 by omega]

private lemma upperBoundErr_sq_identity {d M : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M) :
    (((M : ℝ) - 1) * ((M : ℝ) + 1) ^ d + (2 * (M : ℝ) ^ 2 + 1) ^ d -
        (2 : ℝ) ^ d * (M : ℝ) ^ (2 * d)) / ((6 : ℝ) ^ d * (M : ℝ) ^ 2) =
      (d : ℝ) / (2 * (3 : ℝ) ^ d) * (1 + upperBoundErr d M) ^ 2 * (M : ℝ) ^ (2 * d - 4) ∧
    0 ≤ 1 + upperBoundErr d M := by
  have hne0 : M ≠ 0 := by omega
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have h6d : (6 : ℝ) ^ d = (2 : ℝ) ^ d * (3 : ℝ) ^ d := by rw [← mul_pow]; norm_num
  have h2pow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    conv_lhs => rw [show d = d - 1 + 1 by omega, pow_succ']
  have hMpow : (M : ℝ) ^ (2 * d - 2) = (M : ℝ) ^ (2 * d - 4) * (M : ℝ) ^ 2 := by
    rw [← pow_add, show 2 * d - 4 + 2 = 2 * d - 2 by omega]
  have h2M2 : (2 * (M : ℝ) ^ 2) ^ d = (2 : ℝ) ^ d * (M : ℝ) ^ (2 * d) := by
    rw [mul_pow, ← pow_mul, mul_comm 2 d]
  have hrad_nonneg : 0 ≤ (((2 * (M : ℝ) ^ 2 + 1) ^ d - (2 * (M : ℝ) ^ 2) ^ d) +
        ((M : ℝ) - 1) * ((M : ℝ) + 1) ^ d) /
      ((M : ℝ) ^ (2 * d - 2) * ((2 : ℝ) ^ (d - 1) * (d : ℝ))) := by
    refine div_nonneg (add_nonneg ?_ ?_) (by positivity)
    · exact sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) (by linarith) d)
    · refine mul_nonneg ?_ (by positivity)
      have : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
      linarith
  have h1err : 1 + upperBoundErr d M =
      Real.sqrt ((((2 * (M : ℝ) ^ 2 + 1) ^ d - (2 * (M : ℝ) ^ 2) ^ d) +
          ((M : ℝ) - 1) * ((M : ℝ) + 1) ^ d) /
        ((M : ℝ) ^ (2 * d - 2) * ((2 : ℝ) ^ (d - 1) * (d : ℝ)))) := by
    simp [upperBoundErr_def, hne0]
  refine ⟨?_, h1err ▸ Real.sqrt_nonneg _⟩
  rw [h1err, Real.sq_sqrt hrad_nonneg]
  have h3d : (3 : ℝ) ^ d ≠ 0 := by positivity
  have h2d1 : (2 : ℝ) ^ (d - 1) ≠ 0 := by positivity
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  rw [h6d, ← h2M2, h2pow, hMpow]
  field_simp [hM0, h3d, h2d1, hd_ne]; ring

private lemma extreme_sq_le_of_periodic_sq_le {d M : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M)
    {H : Finset (Fin d → Fin M)} (hH : IsWeakLatinHypercube H)
    (hper : weightedL2PeriodicDiscrepancySq (weakLHPointSet H) (fun _ ↦ 1) ≤
      (((M : ℝ) - 1) * ((M : ℝ) + 1) ^ d + (2 * (M : ℝ) ^ 2 + 1) ^ d -
        (2 : ℝ) ^ d * (M : ℝ) ^ (2 * d)) / ((6 : ℝ) ^ d * (M : ℝ) ^ 2)) :
    weightedL2ExtremeDiscrepancySq (weakLHPointSet H) (fun _ ↦ 1) ≤
      (d : ℝ) / (12 : ℝ) ^ d * (1 + extremeUpperBoundErr d M) ^ 2 * (M : ℝ) ^ (2 * d - 4) ∧
    0 ≤ 1 + extremeUpperBoundErr d M := by
  have hne0 : M ≠ 0 := by omega
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hid := weightedL2Periodic_sub_extreme_of_weakLatinHypercube hd hM hH
  have h2Le : (2 : ℝ) ^ d * weightedL2ExtremeDiscrepancySq (weakLHPointSet H) (fun _ ↦ 1) ≤
      ((M : ℝ) ^ (2 * d) - ((M : ℝ) ^ 2 - 1) ^ d + ((M : ℝ) - 1) * ((M : ℝ) + 1) ^ d) /
        ((6 : ℝ) ^ d * (M : ℝ) ^ 2) := by
    have halg : (((M : ℝ) - 1) * ((M : ℝ) + 1) ^ d + (2 * (M : ℝ) ^ 2 + 1) ^ d -
          (2 : ℝ) ^ d * (M : ℝ) ^ (2 * d)) / ((6 : ℝ) ^ d * (M : ℝ) ^ 2) -
        ((2 * (M : ℝ) ^ 2 + 1) ^ d + ((M : ℝ) ^ 2 - 1) ^ d -
          (1 + (2 : ℝ) ^ d) * (M : ℝ) ^ (2 * d)) / ((6 : ℝ) ^ d * (M : ℝ) ^ 2) =
        ((M : ℝ) ^ (2 * d) - ((M : ℝ) ^ 2 - 1) ^ d + ((M : ℝ) - 1) * ((M : ℝ) + 1) ^ d) /
          ((6 : ℝ) ^ d * (M : ℝ) ^ 2) := by ring
    linarith
  have hrad_nonneg : 0 ≤ ((M : ℝ) ^ (2 * d) - ((M : ℝ) ^ 2 - 1) ^ d +
        ((M : ℝ) - 1) * ((M : ℝ) + 1) ^ d) / ((d : ℝ) * (M : ℝ) ^ (2 * d - 2)) := by
    refine div_nonneg (add_nonneg ?_ ?_) (by positivity)
    · have hM2 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM; nlinarith
      have hp := pow_le_pow_left₀ (by linarith) (by linarith : (M : ℝ) ^ 2 - 1 ≤ (M : ℝ) ^ 2) d
      rw [← pow_mul] at hp
      have hcomm : (M : ℝ) ^ (2 * d) = (M : ℝ) ^ (d * 2) := by rw [mul_comm]
      linarith
    · refine mul_nonneg ?_ (by positivity)
      have : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
      linarith
  have h1err : 1 + extremeUpperBoundErr d M =
      Real.sqrt (((M : ℝ) ^ (2 * d) - ((M : ℝ) ^ 2 - 1) ^ d +
          ((M : ℝ) - 1) * ((M : ℝ) + 1) ^ d) / ((d : ℝ) * (M : ℝ) ^ (2 * d - 2))) := by
    simp [extremeUpperBoundErr_def, hne0]
  refine ⟨?_, h1err ▸ Real.sqrt_nonneg _⟩
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  rw [← mul_le_mul_iff_right₀ h2pos]
  refine h2Le.trans_eq ?_
  rw [h1err, Real.sq_sqrt hrad_nonneg]
  have h12 : (12 : ℝ) ^ d = (2 : ℝ) ^ d * (6 : ℝ) ^ d := by rw [← mul_pow]; norm_num
  have hMpow : (M : ℝ) ^ (2 * d - 2) = (M : ℝ) ^ (2 * d - 4) * (M : ℝ) ^ 2 := by
    rw [← pow_add, show 2 * d - 4 + 2 = 2 * d - 2 by omega]
  have h6d : (6 : ℝ) ^ d ≠ 0 := by positivity
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  rw [h12, hMpow]
  field_simp [hM0, h6d, hd_ne, h2pos.ne']

private lemma rpow_card_weakLH_eq {d M : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M)
    {H : Finset (Fin d → Fin M)} (hH : IsWeakLatinHypercube H) :
    ((weakLHPointSet H).card : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) = (M : ℝ) ^ (d - 2) := by
  have hd1 : 1 ≤ d := by omega
  have hd_ne : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [card_weakLHPointSet hM, hH.card_eq hd1, Nat.cast_pow, ← Real.rpow_natCast (M : ℝ) (d - 1),
    ← Real.rpow_natCast (M : ℝ) (d - 2), ← Real.rpow_mul (by positivity)]
  congr 1; rw [Nat.cast_sub hd1, Nat.cast_sub hd]; push_cast; field_simp [hd_ne]

private lemma unsquared_bounds_of_periodic_sq_le {d M : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M)
    {H : Finset (Fin d → Fin M)} (hH : IsWeakLatinHypercube H)
    (hper : weightedL2PeriodicDiscrepancySq (weakLHPointSet H) (fun _ ↦ 1) ≤
      (((M : ℝ) - 1) * ((M : ℝ) + 1) ^ d + (2 * (M : ℝ) ^ 2 + 1) ^ d -
        (2 : ℝ) ^ d * (M : ℝ) ^ (2 * d)) / ((6 : ℝ) ^ d * (M : ℝ) ^ 2)) :
    weightedL2PeriodicDiscrepancy (weakLHPointSet H) (fun _ ↦ 1) ≤
      ((d : ℝ) / (2 * (3 : ℝ) ^ d)) ^ (1 / 2 : ℝ) * (1 + upperBoundErr d M) *
        ((weakLHPointSet H).card : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) ∧
    weightedL2ExtremeDiscrepancy (weakLHPointSet H) (fun _ ↦ 1) ≤
      ((d : ℝ) / (12 : ℝ) ^ d) ^ (1 / 2 : ℝ) * (1 + extremeUpperBoundErr d M) *
        ((weakLHPointSet H).card : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) := by
  rcases upperBoundErr_sq_identity hd hM with ⟨hid_per, hnonneg_per⟩
  rcases extreme_sq_le_of_periodic_sq_le hd hM hH hper with ⟨hsq_ext, hnonneg_ext⟩
  rw [rpow_card_weakLH_eq hd hM hH, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hpow : ((M : ℝ) ^ (d - 2)) ^ 2 = (M : ℝ) ^ (2 * d - 4) := by
    rw [← pow_mul]; congr 1; omega
  constructor
  · rw [weightedL2PeriodicDiscrepancy_def]
    have hrhs_nonneg :
        0 ≤ Real.sqrt ((d : ℝ) / (2 * (3 : ℝ) ^ d)) * (1 + upperBoundErr d M) *
          (M : ℝ) ^ (d - 2) :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hnonneg_per) (by positivity)
    rw [← Real.sqrt_sq hrhs_nonneg]
    refine Real.sqrt_le_sqrt (hper.trans_eq ?_)
    rw [hid_per, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hpow]
  · rw [weightedL2ExtremeDiscrepancy_def]
    have hrhs_nonneg :
        0 ≤ Real.sqrt ((d : ℝ) / (12 : ℝ) ^ d) * (1 + extremeUpperBoundErr d M) *
          (M : ℝ) ^ (d - 2) :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hnonneg_ext) (by positivity)
    rw [← Real.sqrt_sq hrhs_nonneg]
    refine Real.sqrt_le_sqrt (hsq_ext.trans_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hpow]

private lemma exists_le_avg {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    ∃ x ∈ s, f x ≤ (∑ y ∈ s, f y) / (s.card : ℝ) := by
  obtain ⟨x, hx, hmin⟩ := s.exists_min_image f hs
  refine ⟨x, hx, ?_⟩
  have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  rw [le_div_iff₀ hpos]
  calc f x * (s.card : ℝ) = ∑ _y ∈ s, f x := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ y ∈ s, f y := Finset.sum_le_sum fun y hy ↦ hmin y hy

/-- Simultaneous upper bound on periodic and extreme $L_2$-discrepancy: for every $d \ge 4$ and
$M \ge 1$, there exists a single weak $M$-Latin hypercube `H` ($N = \#X(\mathcal{H}) = M^{d-1}$)
satisfying both
$L_2^{\mathrm{per}}(X) \le \bigl(\frac{d}{2 \cdot 3^d}\bigr)^{1/2}
(1 + \mathrm{upperBoundErr}(d, M)) N^{\frac{d-2}{d-1}}$
and
$L_2^{\mathrm{extr}}(X) \le \bigl(\frac{d}{12^d}\bigr)^{1/2}
(1 + \mathrm{extremeUpperBoundErr}(d, M)) N^{\frac{d-2}{d-1}}$, with both error sequences
tending to $0$ as $M \to \infty$. -/
theorem exists_weakLatinHypercube_discrepancy_le {d M : ℕ} (hd : 4 ≤ d) (hM : 1 ≤ M) :
    ∃ H : Finset (Fin d → Fin M), IsWeakLatinHypercube H ∧
      weightedL2PeriodicDiscrepancy (weakLHPointSet H) (fun _ ↦ 1) ≤
        ((d : ℝ) / (2 * (3 : ℝ) ^ d)) ^ (1 / 2 : ℝ) * (1 + upperBoundErr d M) *
          ((weakLHPointSet H).card : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) ∧
      weightedL2ExtremeDiscrepancy (weakLHPointSet H) (fun _ ↦ 1) ≤
        ((d : ℝ) / (12 : ℝ) ^ d) ^ (1 / 2 : ℝ) * (1 + extremeUpperBoundErr d M) *
          ((weakLHPointSet H).card : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨H, hHmem, hle⟩ := exists_le_avg (weakLHFinset d M)
    (weakLHFinset_nonempty (by omega) hM)
    (fun H ↦ weightedL2PeriodicDiscrepancySq (weakLHPointSet H) (fun _ ↦ 1))
  rw [expectation_l2PeriodicDiscrepancySq_weakLH hd2 hM] at hle
  have hH := mem_weakLHFinset.mp hHmem
  exact ⟨H, hH, unsquared_bounds_of_periodic_sq_le hd2 hM hH hle⟩

/-- Unweighted point-configuration version of `exists_weakLatinHypercube_discrepancy_le`: for
$d \ge 4$ and $M \ge 1$, there exists a weak $M$-Latin hypercube `H` and an injective point
configuration `P : Fin (M ^ (d - 1)) → Fin d → ℝ` enumerating `weakLHPointSet H` that
simultaneously satisfies both periodic and extreme $L_2$-discrepancy upper bounds. -/
theorem exists_config_weakLatinHypercube_discrepancy_le {d M : ℕ} [DecidableEq (Fin d → ℝ)]
    (hd : 4 ≤ d) (hM : 1 ≤ M) :
    ∃ (H : Finset (Fin d → Fin M)) (P : Fin (M ^ (d - 1)) → Fin d → ℝ),
      IsWeakLatinHypercube H ∧ Function.Injective P ∧
      Finset.univ.image P = weakLHPointSet H ∧
      l2PeriodicDiscrepancy P ≤
        ((d : ℝ) / (2 * (3 : ℝ) ^ d)) ^ (1 / 2 : ℝ) * (1 + upperBoundErr d M) *
          ((M ^ (d - 1) : ℕ) : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) ∧
      l2ExtremeDiscrepancy P ≤
        ((d : ℝ) / (12 : ℝ) ^ d) ^ (1 / 2 : ℝ) * (1 + extremeUpperBoundErr d M) *
          ((M ^ (d - 1) : ℕ) : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) := by
  obtain ⟨H, hH, hper, hext⟩ := exists_weakLatinHypercube_discrepancy_le hd hM
  have hd1 : 1 ≤ d := by omega
  have hcard : (weakLHPointSet H).card = M ^ (d - 1) := by
    rw [card_weakLHPointSet hM, hH.card_eq hd1]
  let e : Fin (M ^ (d - 1)) ≃ weakLHPointSet H :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let P : Fin (M ^ (d - 1)) → Fin d → ℝ := fun k ↦ (e k).1
  have hP_inj : Function.Injective P := Subtype.val_injective.comp e.injective
  have hP_img : Finset.univ.image P = weakLHPointSet H := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, P]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (e k).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  refine ⟨H, P, hH, hP_inj, hP_img, ?_, ?_⟩
  · rw [← weightedL2PeriodicDiscrepancy_image_one hP_inj, hP_img, ← hcard]; exact hper
  · rw [← weightedL2ExtremeDiscrepancy_image_one hP_inj, hP_img, ← hcard]; exact hext

/-- Coordinate-permutation existence: for any fixed weak $M$-Latin hypercube `H₀` ($d \ge 4$,
$M \ge 1$), there exist coordinate permutations `σ : Fin d → Equiv.Perm (Fin M)` such that
`permWeakLH σ H₀` simultaneously achieves both asymptotic periodic and extreme $L_2$-discrepancy
upper bounds. -/
theorem exists_permWeakLH_discrepancy_le {d M : ℕ} (hd : 4 ≤ d) (hM : 1 ≤ M)
    {H₀ : Finset (Fin d → Fin M)} (hH₀ : IsWeakLatinHypercube H₀) :
    ∃ σ : Fin d → Equiv.Perm (Fin M),
      weightedL2PeriodicDiscrepancy (weakLHPointSet (permWeakLH σ H₀)) (fun _ ↦ 1) ≤
        ((d : ℝ) / (2 * (3 : ℝ) ^ d)) ^ (1 / 2 : ℝ) * (1 + upperBoundErr d M) *
          ((weakLHPointSet (permWeakLH σ H₀)).card : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) ∧
      weightedL2ExtremeDiscrepancy (weakLHPointSet (permWeakLH σ H₀)) (fun _ ↦ 1) ≤
        ((d : ℝ) / (12 : ℝ) ^ d) ^ (1 / 2 : ℝ) * (1 + extremeUpperBoundErr d M) *
          ((weakLHPointSet (permWeakLH σ H₀)).card : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨σ, _, hle⟩ := exists_le_avg (Finset.univ : Finset (Fin d → Equiv.Perm (Fin M)))
    Finset.univ_nonempty
    (fun σ ↦ weightedL2PeriodicDiscrepancySq (weakLHPointSet (permWeakLH σ H₀)) (fun _ ↦ 1))
  rw [Finset.card_univ, expectation_l2PeriodicDiscrepancySq_permWeakLH hd2 hM hH₀] at hle
  exact ⟨σ, unsquared_bounds_of_periodic_sq_le hd2 hM (isWeakLatinHypercube_permWeakLH σ hH₀) hle⟩

/-- Asymptotic $N^{\frac{d-2}{d-1}}$ upper-bound rate for all dimensions $d \ge 3$ (including
$d = 3$, where the $(M - 1)(M + 1)^3$ term is also of order $M^4 = M^{2d-2}$): there exists a
constant $C_d > 0$ depending only on $d$ such that for every $M \ge 1$, some weak $M$-Latin
hypercube `H` satisfies
$L_2^{\mathrm{per}}(X(\mathcal{H})) \le C_d \cdot (\#X(\mathcal{H}))^{\frac{d-2}{d-1}}$. -/
theorem exists_const_weakLatinHypercube_periodic_le {d : ℕ} (hd : 3 ≤ d) :
    ∃ C > (0 : ℝ), ∀ M : ℕ, 1 ≤ M →
      ∃ H : Finset (Fin d → Fin M), IsWeakLatinHypercube H ∧
        weightedL2PeriodicDiscrepancy (weakLHPointSet H) (fun _ ↦ 1) ≤
          C * ((weakLHPointSet H).card : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hconv : Tendsto (fun M : ℕ ↦ 1 + upperBoundErr d M) atTop
      (𝓝 (Real.sqrt (1 + if d = 3 then 1 / 12 else 0))) := by
    by_cases hd3 : d = 3
    · subst hd3
      simp only [↓reduceIte]
      have hinv : Tendsto (fun M : ℕ ↦ (1 : ℝ) / (M : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hne : (2 : ℝ) ^ (3 - 1) * ((3 : ℕ) : ℝ) * 1 ≠ 0 := by positivity
      have hterm1 : Tendsto (fun M : ℕ ↦
          ((2 * (M : ℝ) ^ 2 + 1) ^ 3 - (2 * (M : ℝ) ^ 2) ^ 3) /
            ((M : ℝ) ^ (2 * 3 - 2) * ((2 : ℝ) ^ (3 - 1) * ((3 : ℕ) : ℝ)))) atTop (𝓝 1) := by
        have h := poly_diff_limit (by decide : 1 ≤ 3) 2 1
        rw [ite_eq_right_iff.mpr fun hc ↦ (hne hc).elim, mul_one] at h
        exact h
      have hterm2 : Tendsto (fun M : ℕ ↦
          (((M : ℝ) - 1) * ((M : ℝ) + 1) ^ 3) /
            ((M : ℝ) ^ (2 * 3 - 2) * ((2 : ℝ) ^ (3 - 1) * ((3 : ℕ) : ℝ))))
          atTop (𝓝 (1 / 12 : ℝ)) := by
        have hfac : Tendsto (fun M : ℕ ↦
            (1 - (1 : ℝ) / (M : ℝ)) * (1 + (1 : ℝ) / (M : ℝ)) ^ 3 / 12)
            atTop (𝓝 (1 / 12 : ℝ)) := by
          have h1 : Tendsto (fun M : ℕ ↦
              ((1 : ℝ) - (1 : ℝ) / (M : ℝ)) * ((1 : ℝ) + (1 : ℝ) / (M : ℝ)) ^ 3)
              atTop (𝓝 1) := by
            simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul
              (((tendsto_const_nhds (x := (1 : ℝ))).add hinv).pow 3)
          simpa using h1.div_const 12
        refine hfac.congr' (eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
        have hM0 : (M : ℝ) ≠ 0 := by positivity
        field_simp [hM0]; ring
      have hsum := hterm1.add hterm2
      have hcont := (Real.continuous_sqrt.tendsto _).comp hsum
      refine hcont.congr' (eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
      simp [upperBoundErr_def, show M ≠ 0 by omega, add_div]
    · have hd4 : 4 ≤ d := by omega
      simp only [hd3, ↓reduceIte, add_zero, Real.sqrt_one]
      simpa using tendsto_const_nhds.add (tendsto_upperBoundErr hd4)
  have hlim_lt : Real.sqrt (1 + if d = 3 then 1 / 12 else 0) < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    split_ifs <;> norm_num
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hconv.eventually (gt_mem_nhds hlim_lt))
  let Bset : Finset ℝ := (Finset.range (M₀ + 1)).image (fun M ↦ |1 + upperBoundErr d M|)
  let Bmax : ℝ := Bset.max' (Finset.Nonempty.image ⟨0, Finset.mem_range.mpr (by omega)⟩ _)
  let K : ℝ := max 2 Bmax
  let C : ℝ := ((d : ℝ) / (2 * (3 : ℝ) ^ d)) ^ (1 / 2 : ℝ) * K + 1
  have hK_ge (M : ℕ) : 1 + upperBoundErr d M ≤ K := by
    by_cases hle : M ≤ M₀
    · have hmem : M ∈ Finset.range (M₀ + 1) := Finset.mem_range.mpr (by omega)
      calc 1 + upperBoundErr d M ≤ |1 + upperBoundErr d M| := le_abs_self _
        _ ≤ Bmax := Finset.le_max' Bset _ (Finset.mem_image_of_mem _ hmem)
        _ ≤ K := le_max_right _ _
    · exact (hM₀ M (by omega)).le.trans (le_max_left _ _)
  have hK_pos : 0 ≤ K := le_trans (by norm_num) (le_max_left 2 Bmax)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun M hM ↦ ?_⟩
  obtain ⟨H, hHmem, hle⟩ := exists_le_avg (weakLHFinset d M)
    (weakLHFinset_nonempty hd1 hM)
    (fun H ↦ weightedL2PeriodicDiscrepancySq (weakLHPointSet H) (fun _ ↦ 1))
  rw [expectation_l2PeriodicDiscrepancySq_weakLH hd2 hM] at hle
  have hH := mem_weakLHFinset.mp hHmem
  have hper := (unsquared_bounds_of_periodic_sq_le hd2 hM hH hle).1
  refine ⟨H, hH, hper.trans ?_⟩
  gcongr
  calc ((d : ℝ) / (2 * (3 : ℝ) ^ d)) ^ (1 / 2 : ℝ) * (1 + upperBoundErr d M)
      ≤ ((d : ℝ) / (2 * (3 : ℝ) ^ d)) ^ (1 / 2 : ℝ) * K := by gcongr; exact hK_ge M
    _ ≤ C := by dsimp only [C]; linarith

/-! ### 3. Concrete Non-Vacuity Witnesses -/

/-- Concrete evaluation at $(d, M) = (3, 2)$: the two-point probability `weakLHPairProb` at
Hamming distance $\delta = 1$ equals $0$ for equal outputs and $\frac{1}{2}$ for distinct outputs,
and the expected squared periodic $L_2$-discrepancy over `weakLHFinset 3 2` equals
$\frac{61}{216}$. -/
theorem weakLH_three_two_expectations :
    weakLHPairProb (d := 3) (M := 2) (fun _ ↦ 0) (fun i ↦ if i = 0 then 1 else 0) 0 0 = 0 ∧
    weakLHPairProb (d := 3) (M := 2) (fun _ ↦ 0) (fun i ↦ if i = 0 then 1 else 0) 0 1 = 1 / 2 ∧
    (∑ H ∈ weakLHFinset 3 2,
        weightedL2PeriodicDiscrepancySq (weakLHPointSet H) (fun _ ↦ 1)) /
      ((weakLHFinset 3 2).card : ℝ) = 61 / 216 := by
  have hdist : hammingDist (fun _ : Fin (3 - 1) ↦ (0 : Fin 2))
      (fun i : Fin (3 - 1) ↦ if i = 0 then (1 : Fin 2) else 0) = 1 := by
    change (Finset.univ.filter fun i : Fin 2 ↦ (0 : Fin 2) ≠ if i = 0 then 1 else 0).card = 1
    rw [Finset.card_eq_one]
    exact ⟨0, by ext i; fin_cases i <;> simp⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [weakLHPairProb_eq_hammingPairProb (by decide), hdist, hammingPairProb_def]
    simp only [↓reduceIte, Nat.cast_ofNat]
    norm_num
  · rw [weakLHPairProb_eq_hammingPairProb (by decide), hdist, hammingPairProb_def]
    simp only [Fin.isValue, zero_ne_one, ↓reduceIte, Nat.cast_ofNat, pow_one]
    norm_num
  · rw [expectation_l2PeriodicDiscrepancySq_weakLH (by decide) (by decide)]
    norm_num

/-- Concrete intended-domain witness in dimension $d = 4$, grid size $M = 2$ ($N = 8$ points in
$[0, 1)^4$): exact expected squared periodic $L_2$-discrepancy $\frac{1273}{2592}$ and simultaneous
periodic and extreme $L_2$-discrepancy upper-bound inhabitants via coordinate permutations of the
cyclic weak $2$-Latin hypercube. -/
theorem weakLH_four_two_witness :
    (∑ H ∈ weakLHFinset 4 2,
        weightedL2PeriodicDiscrepancySq (weakLHPointSet H) (fun _ ↦ 1)) /
      ((weakLHFinset 4 2).card : ℝ) = 1273 / 2592 ∧
    ∃ σ : Fin 4 → Equiv.Perm (Fin 2),
      let H := permWeakLH σ (cyclicWeakLH (d := 4) (M := 2) (by decide) (by decide) 0)
      IsWeakLatinHypercube H ∧
      (weakLHPointSet H).card = 8 ∧
      weightedL2PeriodicDiscrepancy (weakLHPointSet H) (fun _ ↦ 1) ≤
        ((4 : ℝ) / (2 * (3 : ℝ) ^ 4)) ^ (1 / 2 : ℝ) * (1 + upperBoundErr 4 2) *
          (8 : ℝ) ^ (((4 : ℝ) - 2) / ((4 : ℝ) - 1)) ∧
      weightedL2ExtremeDiscrepancy (weakLHPointSet H) (fun _ ↦ 1) ≤
        ((4 : ℝ) / (12 : ℝ) ^ 4) ^ (1 / 2 : ℝ) * (1 + extremeUpperBoundErr 4 2) *
          (8 : ℝ) ^ (((4 : ℝ) - 2) / ((4 : ℝ) - 1)) := by
  refine ⟨?_, ?_⟩
  · rw [expectation_l2PeriodicDiscrepancySq_weakLH (by decide) (by decide)]
    norm_num
  · have hH₀ := isWeakLatinHypercube_cyclicWeakLH (d := 4) (M := 2) (by decide) (by decide) 0
    obtain ⟨σ, hper, hext⟩ := exists_permWeakLH_discrepancy_le (d := 4) (M := 2)
      (by decide) (by decide) hH₀
    have hH : IsWeakLatinHypercube
        (permWeakLH σ (cyclicWeakLH (d := 4) (M := 2) (by decide) (by decide) 0)) :=
      isWeakLatinHypercube_permWeakLH σ hH₀
    have hcard : (weakLHPointSet
        (permWeakLH σ (cyclicWeakLH (d := 4) (M := 2) (by decide) (by decide) 0))).card = 8 := by
      rw [card_weakLHPointSet (by decide), hH.card_eq (by decide)]
      norm_num
    refine ⟨σ, hH, hcard, ?_, ?_⟩
    · simpa [hcard] using hper
    · simpa [hcard] using hext

end Papers.arxiv_2502_20828
