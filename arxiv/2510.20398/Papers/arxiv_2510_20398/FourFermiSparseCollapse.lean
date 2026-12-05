module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delporte, Giacomo La Scala, Naoki
   Sasakura, Reiko Toriumi, "Real eigenvalue/vector distributions of random real antisymmetric
   tensors", arXiv:2510.20398 (v1), https://arxiv.org/abs/2510.20398v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20398.FourFermiSparseRuns

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Interval

/-!
# Operator Collapse Soundness and Bucketed Join Proofs

Proves single-monomial Gaussian contraction soundness (`collapseMon_eval_eq`), matching-signature
bucket join soundness and invariants (`joinCollapsed_sound`, `joinCollapsed_pairwise`,
`joinCollapsed_inv`), and full two-pointer signature-bucketed multiplication soundness
(`collapseMulBuckets_sound`, `collapseMulBuckets_pairwise`, `collapseMulBuckets_inv`).

## Main declarations

* `dropsDegTwo_pairsDiffOp`, `dropsDegTwo_toffsDiffOp`, `dropsDegTwo_freeDiffOp`,
  `pairs_toffs_comm_free`.
* `collapseMon_eval_eq`.
* `joinCollapsed_sound`, `joinCollapsed_pairwise`, `joinCollapsed_inv`.
* `collapseMulBuckets_sound`, `collapseMulBuckets_pairwise`, `collapseMulBuckets_inv`.
-/

public section

namespace Papers.arxiv_2510_20398

section OperatorCollapseAndSoundness

noncomputable section

private lemma intNegTwoPowFac_zero : intNegTwoPowFac 0 = 1 := by
  rw [intNegTwoPowFac_def]; simp

private lemma intEvenPairFactor_zero : intEvenPairFactor 0 = 1 := by
  rw [intEvenPairFactor_def]; simp

private lemma addPolyFuel_forall_local {α : Type*} (cmp : α → α → Ordering) (Q : α → Prop) :
    ∀ (fuel : ℕ) (as bs : List (α × ℤ)),
      (∀ t ∈ as, Q t.1) → (∀ t ∈ bs, Q t.1) →
      ∀ t ∈ addPolyFuel cmp fuel as bs, Q t.1
  | 0, [], _, _, hbs => by simpa [addPolyFuel] using hbs
  | 0, _ :: _, _, has, _ => by simpa [addPolyFuel] using has
  | fuel + 1, [], _, _, hbs => by simpa [addPolyFuel] using hbs
  | fuel + 1, (_, _) :: _, [], has, _ => by simpa [addPolyFuel] using has
  | fuel + 1, (k₁, c₁) :: as', (k₂, c₂) :: bs', has, hbs => by
    dsimp only [addPolyFuel]
    have hk₁ : Q k₁ := has _ (List.mem_cons_self ..)
    have hk₂ : Q k₂ := hbs _ (List.mem_cons_self ..)
    have has' : ∀ t ∈ as', Q t.1 := fun t ht ↦ has t (List.mem_cons_of_mem _ ht)
    have hbs' : ∀ t ∈ bs', Q t.1 := fun t ht ↦ hbs t (List.mem_cons_of_mem _ ht)
    cases cmp k₁ k₂ with
    | lt =>
      intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
      · exact hk₁
      · exact addPolyFuel_forall_local cmp Q fuel as' ((k₂, c₂) :: bs') has' hbs t ht'
    | gt =>
      intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
      · exact hk₂
      · exact addPolyFuel_forall_local cmp Q fuel ((k₁, c₁) :: as') bs' has hbs' t ht'
    | eq =>
      split_ifs
      · exact addPolyFuel_forall_local cmp Q fuel as' bs' has' hbs'
      · intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
        · exact hk₁
        · exact addPolyFuel_forall_local cmp Q fuel as' bs' has' hbs' t ht'

private lemma addPolyFuel_pairwise_local {α : Type*} (cmp : α → α → Ordering)
    (heq : ∀ a b, cmp a b = .eq → a = b)
    (hlt_gt : ∀ a b, cmp a b = .lt ↔ cmp b a = .gt)
    (hlt_trans : ∀ a b c, cmp a b = .lt → cmp b c = .lt → cmp a c = .lt) :
    ∀ (fuel : ℕ) (as bs : List (α × ℤ)),
      as.Pairwise (fun x y ↦ cmp x.1 y.1 = .lt) →
      bs.Pairwise (fun x y ↦ cmp x.1 y.1 = .lt) →
      (addPolyFuel cmp fuel as bs).Pairwise (fun x y ↦ cmp x.1 y.1 = .lt)
  | 0, [], bs, _, hbs => by simpa [addPolyFuel] using hbs
  | 0, _ :: _, _, has, _ => by simpa [addPolyFuel] using has
  | fuel + 1, [], bs, _, hbs => by simpa [addPolyFuel] using hbs
  | fuel + 1, (k₁, c₁) :: as', [], has, _ => by simpa [addPolyFuel] using has
  | fuel + 1, (k₁, c₁) :: as', (k₂, c₂) :: bs', has, hbs => by
    dsimp only [addPolyFuel]
    have hasp := List.pairwise_cons.mp has
    have hbsp := List.pairwise_cons.mp hbs
    rcases hc : cmp k₁ k₂ with _ | _ | _
    · refine List.pairwise_cons.mpr ⟨addPolyFuel_forall_local cmp (fun k ↦ cmp k₁ k = .lt)
        fuel as' ((k₂, c₂) :: bs') hasp.1 (fun t ht ↦ ?_),
        addPolyFuel_pairwise_local cmp heq hlt_gt hlt_trans fuel as' ((k₂, c₂) :: bs')
          hasp.2 hbs⟩
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact hc
      · exact hlt_trans k₁ k₂ t.1 hc (hbsp.1 t ht')
    · have hk : k₁ = k₂ := heq k₁ k₂ hc
      subst hk; split_ifs
      · exact addPolyFuel_pairwise_local cmp heq hlt_gt hlt_trans fuel as' bs' hasp.2 hbsp.2
      · refine List.pairwise_cons.mpr ⟨addPolyFuel_forall_local cmp (fun k ↦ cmp k₁ k = .lt)
          fuel as' bs' hasp.1 hbsp.1,
          addPolyFuel_pairwise_local cmp heq hlt_gt hlt_trans fuel as' bs' hasp.2 hbsp.2⟩
    · have hc' : cmp k₂ k₁ = .lt := (hlt_gt k₂ k₁).mpr hc
      refine List.pairwise_cons.mpr ⟨addPolyFuel_forall_local cmp (fun k ↦ cmp k₂ k = .lt)
        fuel ((k₁, c₁) :: as') bs' (fun t ht ↦ ?_) hbsp.1,
        addPolyFuel_pairwise_local cmp heq hlt_gt hlt_trans fuel ((k₁, c₁) :: as') bs'
          has hbsp.2⟩
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact hc'
      · exact hlt_trans k₂ k₁ t.1 hc' (hasp.1 t ht')

private lemma addPolyBy_pairwise_local {α : Type*} (cmp : α → α → Ordering)
    (heq : ∀ a b, cmp a b = .eq → a = b)
    (hlt_gt : ∀ a b, cmp a b = .lt ↔ cmp b a = .gt)
    (hlt_trans : ∀ a b c, cmp a b = .lt → cmp b c = .lt → cmp a c = .lt)
    {as bs : List (α × ℤ)}
    (has : as.Pairwise (fun x y ↦ cmp x.1 y.1 = .lt))
    (hbs : bs.Pairwise (fun x y ↦ cmp x.1 y.1 = .lt)) :
    (addPolyBy cmp as bs).Pairwise (fun x y ↦ cmp x.1 y.1 = .lt) :=
  addPolyFuel_pairwise_local cmp heq hlt_gt hlt_trans _ as bs has hbs

private lemma monToMvR_split_var {R : Type*} [CommRing R] (u : ℕ) :
    ∀ l : List ℕ, (monToMvR l : MvPolynomial ℕ R) =
      MvPolynomial.X u ^ l.count u * monToMvR (l.filter (· != u))
  | [] => by simp
  | a :: as => by
    rw [monToMvR_cons, monToMvR_split_var u as, List.count_cons, List.filter_cons]
    by_cases hau : a = u
    · subst hau; simp [pow_succ]; ring
    · have hne : (a != u) = true := bne_iff_ne.mpr hau
      have hbeq : (a == u) = false := beq_false_of_ne hau
      rw [ite_eq_left hne, monToMvR_cons, hbeq]; simp; ring

private lemma filter_ge_split_pair {R : Type*} [CommRing R] (k : ℕ) (m : List ℕ) :
    (monToMvR (m.filter (2 * k ≤ ·)) : MvPolynomial ℕ R) =
      MvPolynomial.X (2 * k) ^ (m.filter (2 * k ≤ ·)).count (2 * k) *
        MvPolynomial.X (2 * k + 1) ^ (m.filter (2 * k ≤ ·)).count (2 * k + 1) *
        monToMvR (m.filter (2 * (k + 1) ≤ ·)) := by
  have hcnt : ((m.filter (2 * k ≤ ·)).filter (· != 2 * k)).count (2 * k + 1) =
      (m.filter (2 * k ≤ ·)).count (2 * k + 1) := by
    induction m with
    | nil => simp
    | cons a as ih =>
      rw [List.filter_cons]
      by_cases hle : 2 * k ≤ a
      · rw [ite_eq_left (decide_eq_true hle), List.filter_cons]
        by_cases hne : a ≠ 2 * k
        · rw [ite_eq_left (bne_iff_ne.mpr hne), List.count_cons, List.count_cons, ih]
        · rw [ite_eq_right (by simp [hne]), List.count_cons, ih]
          simp [show a ≠ 2 * k + 1 by omega]
      · rw [ite_eq_right (by simp [hle]), ih]
  have h1 := monToMvR_split_var (R := R) (2 * k) (m.filter (2 * k ≤ ·))
  have h2 := monToMvR_split_var (R := R) (2 * k + 1)
    ((m.filter (2 * k ≤ ·)).filter (· != 2 * k))
  have hfilt : (((m.filter (2 * k ≤ ·)).filter (· != 2 * k)).filter (· != 2 * k + 1)) =
      m.filter (2 * (k + 1) ≤ ·) := by
    simp only [List.filter_filter]; congr 1; funext x
    by_cases h : 2 * (k + 1) ≤ x
    · have h1' : 2 * k ≤ x := by omega
      have h2' : x ≠ 2 * k := by omega
      have h3' : x ≠ 2 * k + 1 := by omega
      simp [h, h1', h2', h3']
    · have h' : ¬ 2 * k ≤ x ∨ x = 2 * k ∨ x = 2 * k + 1 := by omega
      rcases h' with h1' | rfl | rfl
      · simp [h, h1']
      · simp [h]
      · simp [h]
  rw [h1, h2, hcnt, hfilt, mul_assoc]

private lemma filter_ge_split_single {R : Type*} [CommRing R] (k : ℕ) (m : List ℕ) :
    (monToMvR (m.filter (k ≤ ·)) : MvPolynomial ℕ R) =
      MvPolynomial.X k ^ (m.filter (k ≤ ·)).count k *
        monToMvR (m.filter (k + 1 ≤ ·)) := by
  have h1 := monToMvR_split_var (R := R) k (m.filter (k ≤ ·))
  have hfilt : (m.filter (k ≤ ·)).filter (· != k) = m.filter (k + 1 ≤ ·) := by
    rw [List.filter_filter]; congr 1; funext x
    by_cases h : k + 1 ≤ x
    · simp [h, show k ≤ x by omega, show x ≠ k by omega]
    · have h' : ¬ k ≤ x ∨ x = k := by omega
      rcases h' with h1' | rfl
      · simp [h, h1']
      · simp [h]
  rw [h1, hfilt]

private lemma sum_comp_apply {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (s : Finset ι) (f : ι → M →ₗ[R] M) (g : M →ₗ[R] M) :
    (∑ i ∈ s, f i) ∘ₗ g = ∑ i ∈ s, f i ∘ₗ g := by
  ext x; simp

private lemma comp_sum_apply {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (g : M →ₗ[R] M) (s : Finset ι) (f : ι → M →ₗ[R] M) :
    g ∘ₗ (∑ i ∈ s, f i) = ∑ i ∈ s, g ∘ₗ f i := by
  ext x; simp

private lemma evalZeroLt_pderiv_lin_comm {R : Type*} [CommRing R] {k u : ℕ} (hku : k ≤ u)
    (P : MvPolynomial ℕ R) :
    (MvPolynomial.pderiv u).toLinearMap (evalZeroLt k P) =
      evalZeroLt k ((MvPolynomial.pderiv u).toLinearMap P) :=
  evalZeroLt_pderiv_comm hku P

/-- `pairsDiffOp p c` satisfies `DropsDegTwo`. -/
theorem dropsDegTwo_pairsDiffOp (p : ℕ) {R : Type*} [CommRing R] (c : R) :
    DropsDegTwo (pairsDiffOp p (R := R) c) := by
  rw [pairsDiffOp_def]
  exact dropsDegTwo_smul _ (dropsDegTwo_sum _ _ fun _ _ ↦ dropsDegTwo_pderiv_comp _ _)

/-- `toffsDiffOp p c` satisfies `DropsDegTwo`. -/
theorem dropsDegTwo_toffsDiffOp (p : ℕ) {R : Type*} [CommRing R] (c : R) :
    DropsDegTwo (toffsDiffOp p (R := R) c) := by
  rw [toffsDiffOp_def]
  exact dropsDegTwo_smul _ (dropsDegTwo_sum _ _ fun _ _ ↦ dropsDegTwo_pderiv_comp _ _)

/-- `freeDiffOp p c` satisfies `DropsDegTwo`. -/
theorem dropsDegTwo_freeDiffOp (p : ℕ) {R : Type*} [CommRing R] (c : R) :
    DropsDegTwo (freeDiffOp p (R := R) c) := by
  rw [freeDiffOp_def]
  exact dropsDegTwo_smul _ (dropsDegTwo_listSum _ fun D hD ↦ by
    simp only [List.mem_map] at hD; rcases hD with ⟨ij, _, rfl⟩; exact dropsDegTwo_pderiv_comp _ _)

private lemma pairsRangeOp_comm_toffs (k nt twoNp : ℕ) {R : Type*} [CommRing R] (c : R) :
    ((-2 * c) • ∑ r ∈ Finset.range k,
        ((MvPolynomial.pderiv (2 * r)).toLinearMap ∘ₗ
          (MvPolynomial.pderiv (2 * r + 1)).toLinearMap :
          MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R)) ∘ₗ
      (c • ∑ l ∈ Finset.range nt,
        (MvPolynomial.pderiv (twoNp + l)).toLinearMap ∘ₗ
          (MvPolynomial.pderiv (twoNp + l)).toLinearMap) =
      (c • ∑ l ∈ Finset.range nt,
        (MvPolynomial.pderiv (twoNp + l)).toLinearMap ∘ₗ
          (MvPolynomial.pderiv (twoNp + l)).toLinearMap) ∘ₗ
      ((-2 * c) • ∑ r ∈ Finset.range k,
        (MvPolynomial.pderiv (2 * r)).toLinearMap ∘ₗ
          (MvPolynomial.pderiv (2 * r + 1)).toLinearMap) := by
  rw [LinearMap.smul_comp, LinearMap.comp_smul]
  conv_rhs => rw [LinearMap.smul_comp, LinearMap.comp_smul]
  rw [smul_comm (-2 * c) c]; congr 1; congr 1
  rw [sum_comp_apply]
  conv_rhs => rw [sum_comp_apply]
  simp_rw [comp_sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦
    pderiv_comp_comm (σ := ℕ) (R := R) _ _ _ _

/-- `pairsDiffOp p c + toffsDiffOp p c` commutes with `freeDiffOp p c`. -/
theorem pairs_toffs_comm_free (p : ℕ) {R : Type*} [CommRing R] (c : R) :
    (pairsDiffOp p (R := R) c + toffsDiffOp p c) ∘ₗ freeDiffOp p c =
      freeDiffOp p c ∘ₗ (pairsDiffOp p c + toffsDiffOp p c) := by
  let D1 := pairsDiffOp p (R := R) c + toffsDiffOp p c
  have hcomm_atom (u v : ℕ) :
      D1 ∘ₗ ((MvPolynomial.pderiv u).toLinearMap ∘ₗ (MvPolynomial.pderiv v).toLinearMap) =
        ((MvPolynomial.pderiv u).toLinearMap ∘ₗ (MvPolynomial.pderiv v).toLinearMap) ∘ₗ D1 := by
    dsimp only [D1]; rw [pairsDiffOp_def, toffsDiffOp_def, LinearMap.add_comp, LinearMap.comp_add]
    congr 1
    · rw [LinearMap.smul_comp, LinearMap.comp_smul, sum_comp_apply, comp_sum_apply]
      congr 1; refine Finset.sum_congr rfl fun _ _ ↦ pderiv_comp_comm (σ := ℕ) (R := R) _ _ _ _
    · rw [LinearMap.smul_comp, LinearMap.comp_smul, sum_comp_apply, comp_sum_apply]
      congr 1; refine Finset.sum_congr rfl fun _ _ ↦ pderiv_comp_comm (σ := ℕ) (R := R) _ _ _ _
  have hsum_comm : ∀ ls : List (MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R),
      (∀ E ∈ ls, D1 ∘ₗ E = E ∘ₗ D1) → D1 ∘ₗ ls.sum = ls.sum ∘ₗ D1 := fun ls hls ↦ by
    induction ls with
    | nil => simp
    | cons E ls ih =>
      rw [List.sum_cons]
      refine LinearMap.ext fun x ↦ ?_
      have h1 := LinearMap.congr_fun (hls E (List.mem_cons_self ..)) x
      have h2 := LinearMap.congr_fun (ih fun E' hE' ↦ hls E' (List.mem_cons_of_mem _ hE')) x
      simp only [LinearMap.comp_apply, LinearMap.add_apply] at h1 h2 ⊢
      rw [map_add, h1, h2]
  rw [freeDiffOp_def, LinearMap.comp_smul, LinearMap.smul_comp]; congr 1
  refine hsum_comm _ fun E hE ↦ ?_
  simp only [List.mem_map] at hE; rcases hE with ⟨ij, _, rfl⟩; exact hcomm_atom _ _

private lemma pairsPrefix_collapse {R : Type*} [CommRing R] [Algebra ℚ R] (c : R) (N : ℕ)
    (m : List ℕ) (hm : m.length ≤ N) :
    ∀ k : ℕ,
      let D := (-2 * c) • ∑ r ∈ Finset.range k,
        ((MvPolynomial.pderiv (2 * r)).toLinearMap ∘ₗ
          (MvPolynomial.pderiv (2 * r + 1)).toLinearMap :
          MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R)
      evalZeroLt (2 * k) (expDiffOp D N (monToMvR m)) =
        if ∀ r ∈ Finset.range k, m.count (2 * r) = m.count (2 * r + 1) then
          (∏ r ∈ Finset.range k,
              (intNegTwoPowFac (m.count (2 * r)) : MvPolynomial ℕ R) *
                MvPolynomial.C (c ^ m.count (2 * r))) *
            monToMvR (m.filter (2 * k ≤ ·))
        else 0
  | 0 => by
    intro D
    dsimp only [D]
    rw [Finset.range_zero, Finset.sum_empty, smul_zero, Nat.mul_zero,
      evalZeroLt_zero, expDiffOp_zero_op]
    simp
  | k + 1 => by
    intro D
    let Dk : MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R :=
      (-2 * c) • ∑ r ∈ Finset.range k,
        (MvPolynomial.pderiv (2 * r)).toLinearMap ∘ₗ (MvPolynomial.pderiv (2 * r + 1)).toLinearMap
    let Ds : MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R :=
      (-2 * c) • ((MvPolynomial.pderiv (2 * k)).toLinearMap ∘ₗ
        (MvPolynomial.pderiv (2 * k + 1)).toLinearMap)
    have hD_eq : D = Ds + Dk := by
      dsimp only [D, Ds, Dk]; rw [Finset.sum_range_succ, smul_add, add_comm]
    have hDs_drop : DropsDegTwo Ds := dropsDegTwo_smul _ (dropsDegTwo_pderiv_comp _ _)
    have hDk_drop : DropsDegTwo Dk :=
      dropsDegTwo_smul _ (dropsDegTwo_sum _ _ fun _ _ ↦ dropsDegTwo_pderiv_comp _ _)
    have hcomm : Ds ∘ₗ Dk = Dk ∘ₗ Ds := by
      dsimp only [Ds, Dk]
      rw [LinearMap.smul_comp, LinearMap.comp_smul]
      conv_rhs => rw [LinearMap.smul_comp, LinearMap.comp_smul]
      rw [comp_sum_apply, sum_comp_apply]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun _ _ ↦ pderiv_comp_comm (σ := ℕ) (R := R) _ _ _ _
    have hdeg : (monToMvR m : MvPolynomial ℕ R).totalDegree ≤ 2 * N + 1 :=
      (monToMvR_totalDegree_le m).trans (by omega)
    rw [hD_eq, expDiffOp_add hDs_drop hDk_drop hcomm hdeg]
    have hstep : evalZeroLt (2 * (k + 1)) (expDiffOp Ds N (expDiffOp Dk N (monToMvR m))) =
        evalZeroAt (2 * k) (evalZeroAt (2 * k + 1)
          (evalZeroLt (2 * k) (expDiffOp Ds N (expDiffOp Dk N (monToMvR m))))) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, evalZeroLt_step, evalZeroLt_step,
        evalZeroAt_comm]
    have hDs_comm : ∀ P : MvPolynomial ℕ R,
        Ds (evalZeroLt (2 * k) P) = evalZeroLt (2 * k) (Ds P) := fun P ↦ by
      dsimp only [Ds]; simp only [LinearMap.smul_apply, LinearMap.comp_apply]
      rw [map_smul, evalZeroLt_pderiv_lin_comm (by omega : 2 * k ≤ 2 * k + 1),
        evalZeroLt_pderiv_lin_comm (by omega : 2 * k ≤ 2 * k)]
    rw [hstep, evalZeroLt_comm_expDiffOp Ds hDs_comm]
    have ih := pairsPrefix_collapse c N m hm k
    dsimp only at ih; rw [ih]
    by_cases hprev : ∀ r ∈ Finset.range k, m.count (2 * r) = m.count (2 * r + 1)
    · rw [ite_eq_left hprev, filter_ge_split_pair (R := R) k m]
      let pref : MvPolynomial ℕ R := ∏ r ∈ Finset.range k,
        (intNegTwoPowFac (m.count (2 * r)) : MvPolynomial ℕ R) *
          MvPolynomial.C (c ^ m.count (2 * r))
      let tailM : List ℕ := m.filter (2 * (k + 1) ≤ ·)
      let rest : MvPolynomial ℕ R := pref * monToMvR tailM
      have hreord : pref * (MvPolynomial.X (2 * k) ^ (m.filter (2 * k ≤ ·)).count (2 * k) *
            MvPolynomial.X (2 * k + 1) ^ (m.filter (2 * k ≤ ·)).count (2 * k + 1) *
            monToMvR tailM) =
          MvPolynomial.X (2 * k) ^ m.count (2 * k) *
            MvPolynomial.X (2 * k + 1) ^ m.count (2 * k + 1) * rest := by
        rw [count_filter_ge _ _ (by omega), count_filter_ge _ _ (by omega)]
        dsimp only [rest]; ring
      rw [hreord]
      have hC_pref : ∃ r : R, pref = MvPolynomial.C r := by
        refine ⟨∏ i ∈ Finset.range k,
            (intNegTwoPowFac (m.count (2 * i)) : R) * c ^ m.count (2 * i), ?_⟩
        simp only [pref, map_prod, map_mul]; rfl
      have hnot_u : (2 * k) ∉ tailM := by
        simp only [tailM, List.mem_filter, decide_eq_true_eq, not_and]; intro _ h; omega
      have hnot_v : (2 * k + 1) ∉ tailM := by
        simp only [tailM, List.mem_filter, decide_eq_true_eq, not_and]; intro _ h; omega
      have hp_rest_u : MvPolynomial.pderiv (2 * k) rest = 0 := by
        rcases hC_pref with ⟨r, hr⟩; dsimp only [rest]
        rw [hr, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
          pderiv_monToMvR_eq_zero _ _ hnot_u]; simp
      have hp_rest_v : MvPolynomial.pderiv (2 * k + 1) rest = 0 := by
        rcases hC_pref with ⟨r, hr⟩; dsimp only [rest]
        rw [hr, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
          pderiv_monToMvR_eq_zero _ _ hnot_v]; simp
      have hz_rest_u : evalZeroAt (2 * k) rest = rest := by
        rcases hC_pref with ⟨r, hr⟩; dsimp only [rest]
        rw [hr, map_mul,
          show evalZeroAt (2 * k) (MvPolynomial.C r) = MvPolynomial.C r from AlgHom.commutes _ r,
          evalZeroAt_monToMvR_of_notMem _ hnot_u]
      have hz_rest_v : evalZeroAt (2 * k + 1) rest = rest := by
        rcases hC_pref with ⟨r, hr⟩; dsimp only [rest]
        rw [hr, map_mul,
          show evalZeroAt (2 * k + 1) (MvPolynomial.C r) = MvPolynomial.C r from
            AlgHom.commutes _ r,
          evalZeroAt_monToMvR_of_notMem _ hnot_v]
      have hminN : Nat.min (m.count (2 * k)) (m.count (2 * k + 1)) ≤ N :=
        le_trans (Nat.min_le_left _ _) (le_trans List.count_le_length hm)
      have hpe := pairOp_single_eval c (2 * k) (2 * k + 1) (by omega)
        (m.count (2 * k)) (m.count (2 * k + 1)) N hminN rest
        hp_rest_u hp_rest_v hz_rest_u hz_rest_v
      dsimp only at hpe; change evalZeroAt (2 * k) (evalZeroAt (2 * k + 1) (expDiffOp Ds N _)) = _
      rw [hpe]
      by_cases hcur : m.count (2 * k) = m.count (2 * k + 1)
      · have hall : ∀ r ∈ Finset.range (k + 1), m.count (2 * r) = m.count (2 * r + 1) := by
          intro r hr; rcases Nat.lt_or_eq_of_le (Finset.mem_range_succ_iff.mp hr) with hlt | rfl
          · exact hprev r (Finset.mem_range.mpr hlt)
          · exact hcur
        rw [ite_eq_left hcur, ite_eq_left hall, Finset.prod_range_succ]
        dsimp only [rest, pref, tailM]; ring
      · have hall : ¬ ∀ r ∈ Finset.range (k + 1), m.count (2 * r) = m.count (2 * r + 1) :=
          fun h ↦ hcur (h k (Finset.mem_range.mpr (Nat.lt_succ_self _)))
        rw [ite_eq_right hcur, ite_eq_right hall]
    · rw [ite_eq_right hprev, expDiffOp_zero_poly, map_zero, map_zero]
      have hall : ¬ ∀ r ∈ Finset.range (k + 1), m.count (2 * r) = m.count (2 * r + 1) :=
        fun h ↦ hprev fun r hr ↦
          h r (Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega))
      rw [ite_eq_right hall]

private lemma toffsPrefix_collapse {R : Type*} [CommRing R] [Algebra ℚ R] (c : R) (N twoNp : ℕ)
    (m : List ℕ) (hm : m.length ≤ N) :
    ∀ l : ℕ,
      let D := c • ∑ i ∈ Finset.range l,
        ((MvPolynomial.pderiv (twoNp + i)).toLinearMap ∘ₗ
          (MvPolynomial.pderiv (twoNp + i)).toLinearMap :
          MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R)
      evalZeroLt (twoNp + l) (expDiffOp D N (monToMvR (m.filter (twoNp ≤ ·)))) =
        if ∀ i ∈ Finset.range l, m.count (twoNp + i) % 2 = 0 then
          (∏ i ∈ Finset.range l,
              (intEvenPairFactor (m.count (twoNp + i) / 2) : MvPolynomial ℕ R) *
                MvPolynomial.C (c ^ (m.count (twoNp + i) / 2))) *
            monToMvR (m.filter (twoNp + l ≤ ·))
        else 0
  | 0 => by
    intro D
    simp only [D, Nat.add_zero, Finset.range_zero, Finset.sum_empty, smul_zero,
      expDiffOp_zero_op, Finset.notMem_empty, IsEmpty.forall_iff,
      Finset.prod_empty, one_mul]
    exact evalZeroLt_monToMvR_of_ge _ fun v hv ↦ by
      simpa using (List.mem_filter.mp hv).2
  | l + 1 => by
    intro D
    let Dl : MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R :=
      c • ∑ i ∈ Finset.range l,
        (MvPolynomial.pderiv (twoNp + i)).toLinearMap ∘ₗ
          (MvPolynomial.pderiv (twoNp + i)).toLinearMap
    let Ds : MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R :=
      c • ((MvPolynomial.pderiv (twoNp + l)).toLinearMap ∘ₗ
        (MvPolynomial.pderiv (twoNp + l)).toLinearMap)
    have hD_eq : D = Ds + Dl := by
      dsimp only [D, Ds, Dl]; rw [Finset.sum_range_succ, smul_add, add_comm]
    have hDs_drop : DropsDegTwo Ds := dropsDegTwo_smul _ (dropsDegTwo_pderiv_comp _ _)
    have hDl_drop : DropsDegTwo Dl :=
      dropsDegTwo_smul _ (dropsDegTwo_sum _ _ fun _ _ ↦ dropsDegTwo_pderiv_comp _ _)
    have hcomm : Ds ∘ₗ Dl = Dl ∘ₗ Ds := by
      dsimp only [Ds, Dl]
      rw [LinearMap.smul_comp, LinearMap.comp_smul]
      conv_rhs => rw [LinearMap.smul_comp, LinearMap.comp_smul]
      rw [comp_sum_apply, sum_comp_apply]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun _ _ ↦ pderiv_comp_comm (σ := ℕ) (R := R) _ _ _ _
    have hdeg : (monToMvR (m.filter (twoNp ≤ ·)) : MvPolynomial ℕ R).totalDegree ≤ 2 * N + 1 :=
      (monToMvR_totalDegree_le _).trans (le_trans (List.length_filter_le _ _) (by omega))
    rw [hD_eq, expDiffOp_add hDs_drop hDl_drop hcomm hdeg]
    have hstep : evalZeroLt (twoNp + (l + 1))
          (expDiffOp Ds N (expDiffOp Dl N (monToMvR (m.filter (twoNp ≤ ·))))) =
        evalZeroAt (twoNp + l) (evalZeroLt (twoNp + l)
          (expDiffOp Ds N (expDiffOp Dl N (monToMvR (m.filter (twoNp ≤ ·)))))) := by
      rw [show twoNp + (l + 1) = (twoNp + l) + 1 by omega, evalZeroLt_step]
    have hDs_comm : ∀ P : MvPolynomial ℕ R,
        Ds (evalZeroLt (twoNp + l) P) = evalZeroLt (twoNp + l) (Ds P) := fun P ↦ by
      dsimp only [Ds]; simp only [LinearMap.smul_apply, LinearMap.comp_apply]
      rw [map_smul, evalZeroLt_pderiv_lin_comm (le_rfl : twoNp + l ≤ twoNp + l),
        evalZeroLt_pderiv_lin_comm (le_rfl : twoNp + l ≤ twoNp + l)]
    rw [hstep, evalZeroLt_comm_expDiffOp Ds hDs_comm]
    have ih := toffsPrefix_collapse c N twoNp m hm l
    dsimp only at ih; rw [ih]
    by_cases hprev : ∀ i ∈ Finset.range l, m.count (twoNp + i) % 2 = 0
    · rw [ite_eq_left hprev, filter_ge_split_single (R := R) (twoNp + l) m]
      let pref : MvPolynomial ℕ R := ∏ i ∈ Finset.range l,
        (intEvenPairFactor (m.count (twoNp + i) / 2) : MvPolynomial ℕ R) *
          MvPolynomial.C (c ^ (m.count (twoNp + i) / 2))
      let tailM : List ℕ := m.filter (twoNp + l + 1 ≤ ·)
      let rest : MvPolynomial ℕ R := pref * monToMvR tailM
      have hreord : pref * (MvPolynomial.X (twoNp + l) ^ (m.filter (twoNp + l ≤ ·)).count
            (twoNp + l) * monToMvR tailM) =
          MvPolynomial.X (twoNp + l) ^ m.count (twoNp + l) * rest := by
        rw [count_filter_ge _ _ le_rfl]; dsimp only [rest]; ring
      rw [hreord]
      have hC_pref : ∃ r : R, pref = MvPolynomial.C r := by
        refine ⟨∏ i ∈ Finset.range l,
            (intEvenPairFactor (m.count (twoNp + i) / 2) : R) * c ^ (m.count (twoNp + i) / 2), ?_⟩
        simp only [pref, map_prod, map_mul]; rfl
      have hnot_v : (twoNp + l) ∉ tailM := by
        simp only [tailM, List.mem_filter, decide_eq_true_eq, not_and]; intro _ h; omega
      have hp_rest : MvPolynomial.pderiv (twoNp + l) rest = 0 := by
        rcases hC_pref with ⟨r, hr⟩; dsimp only [rest]
        rw [hr, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
          pderiv_monToMvR_eq_zero _ _ hnot_v]; simp
      have hz_rest : evalZeroAt (twoNp + l) rest = rest := by
        rcases hC_pref with ⟨r, hr⟩; dsimp only [rest]
        rw [hr, map_mul,
          show evalZeroAt (twoNp + l) (MvPolynomial.C r) = MvPolynomial.C r from
            AlgHom.commutes _ r,
          evalZeroAt_monToMvR_of_notMem _ hnot_v]
      have hcntN : m.count (twoNp + l) ≤ 2 * N + 1 :=
        le_trans List.count_le_length (by omega)
      have hdse := diagSelfOp_single_eval c (twoNp + l) (m.count (twoNp + l)) N hcntN rest
        hp_rest hz_rest
      dsimp only at hdse; change evalZeroAt (twoNp + l) (expDiffOp Ds N _) = _
      rw [hdse]
      by_cases hcur : m.count (twoNp + l) % 2 = 0
      · have hall : ∀ i ∈ Finset.range (l + 1), m.count (twoNp + i) % 2 = 0 := by
          intro i hi; rcases Nat.lt_or_eq_of_le (Finset.mem_range_succ_iff.mp hi) with hlt | rfl
          · exact hprev i (Finset.mem_range.mpr hlt)
          · exact hcur
        rw [ite_eq_left hcur, ite_eq_left hall, Finset.prod_range_succ]
        dsimp only [rest, pref, tailM]
        rw [show twoNp + (l + 1) = twoNp + l + 1 by omega]; ring
      · have hall : ¬ ∀ i ∈ Finset.range (l + 1), m.count (twoNp + i) % 2 = 0 :=
          fun h ↦ hcur (h l (Finset.mem_range.mpr (Nat.lt_succ_self _)))
        rw [ite_eq_right hcur, ite_eq_right hall]
    · rw [ite_eq_right hprev, expDiffOp_zero_poly, map_zero]
      have hall : ¬ ∀ i ∈ Finset.range (l + 1), m.count (twoNp + i) % 2 = 0 :=
        fun h ↦ hprev fun i hi ↦
          h i (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
      rw [ite_eq_right hall]

/-- Exact soundness of `collapseMon` against
`evalZeroLt offLim ∘ expDiffOp (pairsDiffOp + toffsDiffOp)`. -/
theorem collapseMon_eval_eq {R : Type*} [CommRing R] [Algebra ℚ R] (p N : ℕ) (c : R)
    (m : List ℕ) (cf : ℤ) (hm : m.Pairwise (· ≤ ·)) (hlen : m.length ≤ N) :
    let np := (pairsNat p).length
    let nt := (toffNat p).length
    let twoNp := 2 * np
    let offLim := twoNp + nt
    evalZeroLt offLim (expDiffOp (pairsDiffOp p c + toffsDiffOp p c) N
        ((cf : MvPolynomial ℕ R) * monToMvR m)) =
      match collapseMon twoNp offLim m cf with
      | none => 0
      | some term => ydsToMvR offLim c [term] := by
  intro np nt twoNp offLim
  have hdeg : ((cf : MvPolynomial ℕ R) * monToMvR m).totalDegree ≤ 2 * N + 1 := by
    have hcf : (cf : MvPolynomial ℕ R).totalDegree = 0 := by
      rw [← map_intCast (MvPolynomial.C : R →+* MvPolynomial ℕ R)]
      exact MvPolynomial.totalDegree_C _
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [hcf, zero_add]; exact (monToMvR_totalDegree_le m).trans (by omega))
  have hcomm := pairsRangeOp_comm_toffs (R := R) np nt twoNp c
  rw [← pairsDiffOp_def, ← toffsDiffOp_def] at hcomm
  rw [add_comm (pairsDiffOp p c) (toffsDiffOp p c),
    expDiffOp_add (dropsDegTwo_toffsDiffOp p c) (dropsDegTwo_pairsDiffOp p c) hcomm.symm hdeg]
  have hsmul1 : expDiffOp (pairsDiffOp p (R := R) c) N ((cf : MvPolynomial ℕ R) * monToMvR m) =
      (cf : R) • expDiffOp (pairsDiffOp p c) N (monToMvR m) := by
    rw [show (cf : MvPolynomial ℕ R) * monToMvR m = (cf : R) • monToMvR m by
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_intCast],
      expDiffOp_smul]
  rw [hsmul1, expDiffOp_smul, map_smul]
  have hzero_split : ∀ P : MvPolynomial ℕ R,
      evalZeroLt offLim P = evalZeroLt offLim (evalZeroLt twoNp P) := fun P ↦ by
    induction P using MvPolynomial.induction_on with
    | C r => simp
    | add P Q hP hQ => simp [map_add, hP, hQ]
    | mul_X P w hP =>
      rw [map_mul, map_mul, map_mul, hP, evalZeroLt_X]
      congr 1; by_cases hw : w < twoNp
      · simp [hw, show w < offLim by omega]
      · simp [hw]
  have htoffs_comm : ∀ P : MvPolynomial ℕ R,
      toffsDiffOp p c (evalZeroLt twoNp P) = evalZeroLt twoNp (toffsDiffOp p c P) := fun P ↦ by
    rw [toffsDiffOp_def]; simp only [LinearMap.smul_apply, LinearMap.sum_apply,
      LinearMap.comp_apply, map_smul, map_sum]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [evalZeroLt_pderiv_lin_comm (by omega : twoNp ≤ twoNp + l),
      evalZeroLt_pderiv_lin_comm (by omega : twoNp ≤ twoNp + l)]
  rw [hzero_split, evalZeroLt_comm_expDiffOp (toffsDiffOp p c) htoffs_comm]
  have hp_eval := pairsPrefix_collapse c N m hlen np
  dsimp only at hp_eval
  have hp_lhs : evalZeroLt (2 * np) (expDiffOp (pairsDiffOp p (R := R) c) N (monToMvR m)) =
      if ∀ r ∈ Finset.range np, m.count (2 * r) = m.count (2 * r + 1) then
        (∏ r ∈ Finset.range np,
            (intNegTwoPowFac (m.count (2 * r)) : MvPolynomial ℕ R) *
              MvPolynomial.C (c ^ m.count (2 * r))) *
          monToMvR (m.filter (2 * np ≤ ·))
      else 0 := by
    rw [pairsDiffOp_def]; exact hp_eval
  rw [show twoNp = 2 * np by rfl, hp_lhs]
  have hcp := collapsePairsRun_spec np 0 0 0 0 cf m hm (fun _ _ ↦ by simp) (fun h ↦ by simp at h)
  dsimp only at hcp
  have hp_cond : (∀ r ∈ Finset.Ico 0 np,
      (if r = 0 then 0 else 0) + m.count (2 * r) = (if r = 0 then 0 else 0) + m.count (2 * r + 1)) ↔
      (∀ r ∈ Finset.range np, m.count (2 * r) = m.count (2 * r + 1)) := by
    simp [Finset.mem_range]
  rw [collapseMon_def]
  by_cases hpc : ∀ r ∈ Finset.range np, m.count (2 * r) = m.count (2 * r + 1)
  · rw [ite_eq_left hpc]
    rw [ite_eq_left (hp_cond.mpr hpc), zero_add] at hcp
    rw [hcp]; dsimp only
    let y1 := ∑ r ∈ Finset.Ico 0 np, ((if r = 0 then 0 else 0) + m.count (2 * r))
    let c1 := cf * ∏ r ∈ Finset.Ico 0 np,
      intNegTwoPowFac ((if r = 0 then 0 else 0) + m.count (2 * r))
    let pref1 : MvPolynomial ℕ R := ∏ r ∈ Finset.range np,
      (intNegTwoPowFac (m.count (2 * r)) : MvPolynomial ℕ R) *
        MvPolynomial.C (c ^ m.count (2 * r))
    have hC1 : ∃ z1 : R, pref1 = MvPolynomial.C z1 := by
      refine ⟨∏ r ∈ Finset.range np, (intNegTwoPowFac (m.count (2 * r)) : R) * c ^ m.count (2 * r),
        ?_⟩
      simp only [pref1, map_prod, map_mul]; rfl
    rcases hC1 with ⟨z1, hz1⟩
    rw [show (∏ r ∈ Finset.range np,
          (intNegTwoPowFac (m.count (2 * r)) : MvPolynomial ℕ R) *
            MvPolynomial.C (c ^ m.count (2 * r))) = MvPolynomial.C z1 from hz1,
      show MvPolynomial.C z1 * monToMvR (m.filter (2 * np ≤ ·)) =
        z1 • monToMvR (m.filter (2 * np ≤ ·)) by rw [Algebra.smul_def, MvPolynomial.algebraMap_eq],
      expDiffOp_smul, map_smul]
    have ht_eval := toffsPrefix_collapse c N (2 * np) m hlen nt
    dsimp only at ht_eval
    have ht_lhs : evalZeroLt (2 * np + nt) (expDiffOp (toffsDiffOp p c) N
          (monToMvR (m.filter (2 * np ≤ ·)))) =
        if ∀ i ∈ Finset.range nt, m.count (2 * np + i) % 2 = 0 then
          (∏ i ∈ Finset.range nt,
              (intEvenPairFactor (m.count (2 * np + i) / 2) : MvPolynomial ℕ R) *
                MvPolynomial.C (c ^ (m.count (2 * np + i) / 2))) *
            monToMvR (m.filter (2 * np + nt ≤ ·))
        else 0 := by
      rw [toffsDiffOp_def]; exact ht_eval
    rw [show offLim = 2 * np + nt by rfl, ht_lhs]
    have hco := collapseOffsRun_spec (2 * np + nt) 0 0 y1 c1 (m.filter (2 * np ≤ ·))
      (filter_pairwise _ _ hm) (fun _ _ ↦ Nat.zero_le _) (fun h ↦ absurd rfl h)
    dsimp only at hco
    have hco_cond : (∀ w ∈ Finset.Ico 0 (2 * np + nt),
        ((if w = 0 then 0 else 0) + (m.filter (2 * np ≤ ·)).count w) % 2 = 0) ↔
        (∀ i ∈ Finset.range nt, m.count (2 * np + i) % 2 = 0) := by
      constructor
      · intro h i hi
        have hi' := Finset.mem_range.mp hi
        have h0 := h (2 * np + i) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        simp only [ite_self, zero_add, count_filter_ge _ _ (by omega : 2 * np ≤ 2 * np + i)] at h0
        exact h0
      · intro h w hw
        have hw' := Finset.mem_Ico.mp hw
        by_cases hw2 : 2 * np ≤ w
        · have h0 := h (w - 2 * np) (Finset.mem_range.mpr (by omega))
          rw [show 2 * np + (w - 2 * np) = w by omega] at h0
          simp only [ite_self, zero_add, count_filter_ge _ _ hw2]; exact h0
        · have hcz : (m.filter (2 * np ≤ ·)).count w = 0 :=
            List.count_eq_zero.mpr fun hm0 ↦ hw2 (by simpa using (List.mem_filter.mp hm0).2)
          simp [hcz]
    by_cases htc : ∀ i ∈ Finset.range nt, m.count (2 * np + i) % 2 = 0
    · rw [ite_eq_left htc]; rw [ite_eq_left (hco_cond.mpr htc)] at hco; rw [hco]; dsimp only
      let y2 := y1 + ∑ w ∈ Finset.Ico 0 (2 * np + nt),
        ((if w = 0 then 0 else 0) + (m.filter (2 * np ≤ ·)).count w) / 2
      let c2 := c1 * ∏ w ∈ Finset.Ico 0 (2 * np + nt), intEvenPairFactor
        (((if w = 0 then 0 else 0) + (m.filter (2 * np ≤ ·)).count w) / 2)
      let ds := (m.filter (2 * np ≤ ·)).filter (2 * np + nt ≤ ·)
      have hy_eq : y2 = (∑ r ∈ Finset.range np, m.count (2 * r)) +
          ∑ i ∈ Finset.range nt, m.count (2 * np + i) / 2 := by
        dsimp only [y2, y1]
        have hy1 : (∑ r ∈ Finset.Ico 0 np, ((if r = 0 then 0 else 0) + m.count (2 * r))) =
            ∑ r ∈ Finset.range np, m.count (2 * r) := by
          rw [Finset.range_eq_Ico]; refine Finset.sum_congr rfl fun r _ ↦ by simp
        have hy2 : (∑ w ∈ Finset.Ico 0 (2 * np + nt),
              ((if w = 0 then 0 else 0) + (m.filter (2 * np ≤ ·)).count w) / 2) =
            ∑ i ∈ Finset.range nt, m.count (2 * np + i) / 2 := by
          have hico : Finset.Ico 0 (2 * np + nt) =
              Finset.Ico 0 (2 * np) ∪ Finset.Ico (2 * np) (2 * np + nt) := by
            ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
          have hdisj : Disjoint (Finset.Ico 0 (2 * np)) (Finset.Ico (2 * np) (2 * np + nt)) :=
            Finset.disjoint_left.mpr fun x h1 h2 ↦ by simp only [Finset.mem_Ico] at h1 h2; omega
          have hz0 : ∑ w ∈ Finset.Ico 0 (2 * np),
              ((if w = 0 then 0 else 0) + (m.filter (2 * np ≤ ·)).count w) / 2 = 0 :=
            Finset.sum_eq_zero fun w hw ↦ by
              have hw' := (Finset.mem_Ico.mp hw).2
              have hcz : (m.filter (2 * np ≤ ·)).count w = 0 :=
                List.count_eq_zero.mpr fun hm0 ↦ by
                  have := (List.mem_filter.mp hm0).2; simp at this; omega
              simp [hcz]
          rw [hico, Finset.sum_union hdisj, hz0, zero_add, Finset.sum_Ico_eq_sum_range,
            show 2 * np + nt - 2 * np = nt by omega]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [count_filter_ge _ _ (by omega : 2 * np ≤ 2 * np + i)]
        rw [hy1, hy2]
      have hc2_eq : (c2 : R) =
          (cf : R) * (∏ r ∈ Finset.range np, (intNegTwoPowFac (m.count (2 * r)) : R)) *
            ∏ i ∈ Finset.range nt, (intEvenPairFactor (m.count (2 * np + i) / 2) : R) := by
        dsimp only [c2, c1]; push_cast
        have hp1 : (∏ r ∈ Finset.Ico 0 np,
              (intNegTwoPowFac ((if r = 0 then 0 else 0) + m.count (2 * r)) : R)) =
            ∏ r ∈ Finset.range np, (intNegTwoPowFac (m.count (2 * r)) : R) := by
          rw [Finset.range_eq_Ico]; refine Finset.prod_congr rfl fun r _ ↦ by simp
        have hp2 : (∏ w ∈ Finset.Ico 0 (2 * np + nt),
              (intEvenPairFactor (((if w = 0 then 0 else 0) +
                (m.filter (2 * np ≤ ·)).count w) / 2) : R)) =
            ∏ i ∈ Finset.range nt, (intEvenPairFactor (m.count (2 * np + i) / 2) : R) := by
          have hico : Finset.Ico 0 (2 * np + nt) =
              Finset.Ico 0 (2 * np) ∪ Finset.Ico (2 * np) (2 * np + nt) := by
            ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
          have hdisj : Disjoint (Finset.Ico 0 (2 * np)) (Finset.Ico (2 * np) (2 * np + nt)) :=
            Finset.disjoint_left.mpr fun x h1 h2 ↦ by simp only [Finset.mem_Ico] at h1 h2; omega
          have h10 : ∏ w ∈ Finset.Ico 0 (2 * np),
              (intEvenPairFactor (((if w = 0 then 0 else 0) +
                (m.filter (2 * np ≤ ·)).count w) / 2) : R) = 1 :=
            Finset.prod_eq_one fun w hw ↦ by
              have hw' := (Finset.mem_Ico.mp hw).2
              have hcz : (m.filter (2 * np ≤ ·)).count w = 0 :=
                List.count_eq_zero.mpr fun hm0 ↦ by
                  have := (List.mem_filter.mp hm0).2; simp at this; omega
              simp [hcz, intEvenPairFactor_zero]
          rw [hico, Finset.prod_union hdisj, h10, one_mul, Finset.prod_Ico_eq_prod_range,
            show 2 * np + nt - 2 * np = nt by omega]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp [count_filter_ge _ _ (by omega : 2 * np ≤ 2 * np + i)]
        rw [hp1, hp2, mul_assoc]
      have hds_map : (ds.map (· - (2 * np + nt))).map (2 * np + nt + ·) =
          m.filter (2 * np + nt ≤ ·) := by
        have hds_eq : ds = m.filter (2 * np + nt ≤ ·) := by
          dsimp only [ds]; rw [List.filter_filter]; congr 1; funext x
          by_cases hx : 2 * np + nt ≤ x
          · simp [hx, show 2 * np ≤ x by omega]
          · simp [hx]
        rw [hds_eq, List.map_map]
        calc (m.filter (2 * np + nt ≤ ·)).map (fun x ↦ 2 * np + nt + (x - (2 * np + nt)))
            = (m.filter (2 * np + nt ≤ ·)).map id := by
              refine List.map_congr_left fun x hx ↦ ?_
              have hle : 2 * np + nt ≤ x := by simpa using (List.mem_filter.mp hx).2
              exact Nat.add_sub_cancel' hle
          _ = m.filter (2 * np + nt ≤ ·) := List.map_id _
      have hlhs_simp : (cf : R) • z1 • ((∏ i ∈ Finset.range nt,
            (intEvenPairFactor (m.count (2 * np + i) / 2) : MvPolynomial ℕ R) *
              MvPolynomial.C (c ^ (m.count (2 * np + i) / 2))) *
            monToMvR (m.filter (2 * np + nt ≤ ·))) =
          (c2 : MvPolynomial ℕ R) * MvPolynomial.C (c ^ y2) *
            monToMvR (m.filter (2 * np + nt ≤ ·)) := by
        have hz1_eq : z1 = (∏ r ∈ Finset.range np, (intNegTwoPowFac (m.count (2 * r)) : R)) *
            c ^ (∑ r ∈ Finset.range np, m.count (2 * r)) :=
          MvPolynomial.C_injective (σ := ℕ) R <| by
          rw [← hz1]
          dsimp only [pref1]
          rw [Finset.prod_mul_distrib, map_mul]
          congr 1
          · simp only [← map_intCast (MvPolynomial.C : R →+* MvPolynomial ℕ R), ← map_prod]
          · rw [← map_prod, Finset.prod_pow_eq_pow_sum]
        have hz2_eq : (∏ i ∈ Finset.range nt,
              (intEvenPairFactor (m.count (2 * np + i) / 2) : MvPolynomial ℕ R) *
                MvPolynomial.C (c ^ (m.count (2 * np + i) / 2))) =
            MvPolynomial.C ((∏ i ∈ Finset.range nt,
              (intEvenPairFactor (m.count (2 * np + i) / 2) : R)) *
              c ^ (∑ i ∈ Finset.range nt, m.count (2 * np + i) / 2)) := by
          rw [Finset.prod_mul_distrib, map_mul]
          congr 1
          · simp only [← map_intCast (MvPolynomial.C : R →+* MvPolynomial ℕ R), ← map_prod]
          · rw [← map_prod, Finset.prod_pow_eq_pow_sum]
        rw [hz1_eq, hz2_eq]
        simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul]
        congr 1
        rw [← map_intCast (MvPolynomial.C : R →+* MvPolynomial ℕ R), ← map_mul, hc2_eq, hy_eq,
          pow_add]
        congr 1; ring
      rw [hlhs_simp]
      by_cases hc2 : c2 = 0
      · rw [show (if (c2 == 0) = true then (none : Option ((ℕ × List ℕ) × ℤ))
              else some ((y2, ds.map (· - (2 * np + nt))), c2)) = none from
            ite_eq_left (beq_iff_eq.mpr hc2), hc2]
        simp
      · have hbc : (c2 == 0) = false := beq_false_of_ne hc2
        rw [show (if (c2 == 0) = true then (none : Option ((ℕ × List ℕ) × ℤ))
              else some ((y2, ds.map (· - (2 * np + nt))), c2)) =
            some ((y2, ds.map (· - (2 * np + nt))), c2) from ite_eq_right (by simp [hbc])]
        dsimp only
        rw [ydsToMvR_def, evalList_cons, evalList_nil, add_zero, hds_map,
          ← map_intCast (MvPolynomial.C : R →+* MvPolynomial ℕ R), mul_assoc]
    · rw [ite_eq_right htc, smul_zero, smul_zero]
      rw [ite_eq_right (mt hco_cond.mp htc)] at hco
      rw [hco]
  · rw [ite_eq_right hpc, expDiffOp_zero_poly, map_zero, smul_zero]
    rw [ite_eq_right (mt hp_cond.mp hpc)] at hcp
    rw [hcp]

private lemma ydsToMvR_addPolyBy {R : Type*} [CommRing R] (offLim : ℕ) (c : R)
    (as bs : List ((ℕ × List ℕ) × ℤ)) :
    ydsToMvR offLim c (addPolyBy cmpYDs as bs) = ydsToMvR offLim c as + ydsToMvR offLim c bs := by
  simp only [ydsToMvR_def]
  exact evalList_addPolyBy cmpYDs (fun a b h ↦ (cmpYDs_eq_iff a b).mp h) _ as bs

/-- Strict `cmpYDs`-sortedness of `joinCollapsed`. -/
theorem joinCollapsed_pairwise (twoNp offLim : ℕ) (bP bQ : List (List ℕ × ℤ)) :
    (joinCollapsed twoNp offLim bP bQ).Pairwise (fun x y ↦ cmpYDs x.1 y.1 = .lt) := by
  rw [joinCollapsed_def]
  refine mergeSortPolyBy_pairwise cmpYDs (fun a b h ↦ (cmpYDs_eq_iff a b).mp h)
    cmpYDs_lt_gt cmpYDs_lt_trans _ fun row hrow ↦ ?_
  rcases List.mem_map.mp hrow with ⟨⟨m₁, c₁⟩, _, rfl⟩
  refine mergeSortPolyBy_pairwise cmpYDs (fun a b h ↦ (cmpYDs_eq_iff a b).mp h)
    cmpYDs_lt_gt cmpYDs_lt_trans _ fun S hS ↦ ?_
  rw [List.mem_filterMap] at hS
  rcases hS with ⟨⟨m₂, c₂⟩, _, hm₂⟩
  dsimp only at hm₂
  cases hcm : collapseMon twoNp offLim (mergeMon m₁ m₂) (c₁ * c₂) with
  | none => rw [hcm] at hm₂; cases hm₂
  | some term =>
    rw [hcm] at hm₂; injection hm₂ with hm₂'
    subst hm₂'; exact List.pairwise_singleton _ _

/-- Sortedness and monomial-length invariants preserved by `joinCollapsed`. -/
theorem joinCollapsed_inv (np offLim N₁ N₂ : ℕ) (hoff : 2 * np ≤ offLim)
    {bP bQ : List (List ℕ × ℤ)}
    (hmP : ∀ t ∈ bP, t.1.Pairwise (· ≤ ·) ∧ t.1.length ≤ N₁)
    (hmQ : ∀ t ∈ bQ, t.1.Pairwise (· ≤ ·) ∧ t.1.length ≤ N₂) :
    ∀ t ∈ joinCollapsed (2 * np) offLim bP bQ, t.1.2.Pairwise (· ≤ ·) ∧ t.1.2.length ≤ N₁ + N₂ := by
  rw [joinCollapsed_def]
  refine mergeSortPolyBy_forall cmpYDs
    (fun k ↦ k.2.Pairwise (· ≤ ·) ∧ k.2.length ≤ N₁ + N₂) _ fun row hrow ↦ ?_
  rcases List.mem_map.mp hrow with ⟨⟨m₁, c₁⟩, hm₁, rfl⟩
  refine mergeSortPolyBy_forall cmpYDs
    (fun k ↦ k.2.Pairwise (· ≤ ·) ∧ k.2.length ≤ N₁ + N₂) _ fun S hS ↦ ?_
  rw [List.mem_filterMap] at hS
  rcases hS with ⟨⟨m₂, c₂⟩, hm₂, hm_res⟩
  dsimp only at hm_res
  cases hcm : collapseMon (2 * np) offLim (mergeMon m₁ m₂) (c₁ * c₂) with
  | none => rw [hcm] at hm_res; cases hm_res
  | some term =>
    rw [hcm] at hm_res; injection hm_res with hseq; subst hseq
    intro t ht; simp only [List.mem_singleton] at ht; subst ht
    have hsorted := mergeMon_sorted (as := m₁) (hmQ (m₂, c₂) hm₂).1
    have hlen : (mergeMon m₁ m₂).length ≤ N₁ + N₂ := by
      rw [mergeMon_length]; exact Nat.add_le_add (hmP (m₁, c₁) hm₁).2 (hmQ (m₂, c₂) hm₂).2
    have hci := collapseMon_inv np offLim hoff (mergeMon m₁ m₂) (c₁ * c₂) hsorted hcm
    exact ⟨hci.1, le_trans hci.2 hlen⟩

/-- Soundness of `joinCollapsed` for multiplying and collapsing two buckets. -/
theorem joinCollapsed_sound {R : Type*} [CommRing R] [Algebra ℚ R] (p N₁ N₂ N : ℕ)
    (hN : N₁ + N₂ ≤ N) (c : R) {bP bQ : List (List ℕ × ℤ)}
    (hmP : ∀ t ∈ bP, t.1.Pairwise (· ≤ ·) ∧ t.1.length ≤ N₁)
    (hmQ : ∀ t ∈ bQ, t.1.Pairwise (· ≤ ·) ∧ t.1.length ≤ N₂) :
    let np := (pairsNat p).length
    let offLim := 2 * np + (toffNat p).length
    ydsToMvR offLim c (joinCollapsed (2 * np) offLim bP bQ) =
      evalZeroLt offLim (expDiffOp (pairsDiffOp p c + toffsDiffOp p c) N
        (polyToMvR bP * polyToMvR bQ)) := by
  intro np offLim
  let D : MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R := pairsDiffOp p c + toffsDiffOp p c
  have hrow_eq : ∀ (m₁ : List ℕ) (c₁ : ℤ), (m₁, c₁) ∈ bP →
      ydsToMvR offLim c (mergeSortPolyBy cmpYDs (bQ.filterMap fun (m₂, c₂) ↦
        match collapseMon (2 * np) offLim (mergeMon m₁ m₂) (c₁ * c₂) with
        | none => none
        | some term => some [term])) =
        evalZeroLt offLim (expDiffOp D N (((c₁ : MvPolynomial ℕ R) * monToMvR m₁) *
          polyToMvR bQ)) := by
    intro m₁ c₁ hm₁
    rw [ydsToMvR_def, evalList_mergeSortPolyBy cmpYDs (fun a b h ↦ (cmpYDs_eq_iff a b).mp h)]
    have hq_rec : ∀ (l : List (List ℕ × ℤ)),
        (∀ t ∈ l, t.1.Pairwise (· ≤ ·) ∧ t.1.length ≤ N₂) →
        ((l.filterMap fun (m₂, c₂) ↦
          match collapseMon (2 * np) offLim (mergeMon m₁ m₂) (c₁ * c₂) with
          | none => none
          | some term => some [term]).map
            (evalList (fun yd ↦ MvPolynomial.C (c ^ yd.1) *
              monToMvR (yd.2.map (offLim + ·))))).sum =
          evalZeroLt offLim (expDiffOp D N (((c₁ : MvPolynomial ℕ R) * monToMvR m₁) *
            polyToMvR l)) := by
      intro l hl
      induction l with
      | nil => simp [polyToMvR_def, expDiffOp_zero_poly]
      | cons kv l ih =>
        rcases kv with ⟨m₂, c₂⟩
        have hkv := hl (m₂, c₂) (List.mem_cons_self ..)
        have hl' : ∀ t ∈ l, t.1.Pairwise (· ≤ ·) ∧ t.1.length ≤ N₂ :=
          fun t ht ↦ hl t (List.mem_cons_of_mem _ ht)
        have hstep := collapseMon_eval_eq (R := R) p N c (mergeMon m₁ m₂) (c₁ * c₂)
          (mergeMon_sorted hkv.1) (by
            rw [mergeMon_length]; exact le_trans (Nat.add_le_add (hmP _ hm₁).2 hkv.2) hN)
        have hmul_mon : ((c₁ * c₂ : ℤ) : MvPolynomial ℕ R) * monToMvR (mergeMon m₁ m₂) =
            ((c₁ : MvPolynomial ℕ R) * monToMvR m₁) * ((c₂ : MvPolynomial ℕ R) * monToMvR m₂) := by
          rw [Int.cast_mul, monToMvR_mergeMon]; ring
        rw [hmul_mon] at hstep
        have hrhs_add : evalZeroLt offLim (expDiffOp D N (((c₁ : MvPolynomial ℕ R) * monToMvR m₁) *
              polyToMvR ((m₂, c₂) :: l))) =
            evalZeroLt offLim (expDiffOp D N (((c₁ : MvPolynomial ℕ R) * monToMvR m₁) *
              ((c₂ : MvPolynomial ℕ R) * monToMvR m₂))) +
            evalZeroLt offLim (expDiffOp D N (((c₁ : MvPolynomial ℕ R) * monToMvR m₁) *
              polyToMvR l)) := by
          rw [polyToMvR_def ((m₂, c₂) :: l), evalList_cons, ← polyToMvR_def l, mul_add,
            expDiffOp_sum, map_add]
        rw [hrhs_add, ← ih hl']
        rw [List.filterMap_cons]
        dsimp only
        dsimp only at hstep
        cases hcm : collapseMon (2 * np) offLim (mergeMon m₁ m₂) (c₁ * c₂) with
        | none =>
          rw [hcm] at hstep; dsimp only at hstep; rw [hstep, zero_add]
        | some term =>
          rw [hcm] at hstep; dsimp only at hstep
          rw [List.map_cons, List.sum_cons, ← ydsToMvR_def, hstep]
    exact hq_rec bQ hmQ
  rw [joinCollapsed_def, ydsToMvR_def,
    evalList_mergeSortPolyBy cmpYDs (fun a b h ↦ (cmpYDs_eq_iff a b).mp h), List.map_map]
  have hp_rec : ∀ (l : List (List ℕ × ℤ)), (∀ t ∈ l, t ∈ bP) →
      (l.map (Function.comp (evalList (fun yd ↦ MvPolynomial.C (c ^ yd.1) *
        monToMvR (yd.2.map (offLim + ·)))) fun (m₁, c₁) ↦
          mergeSortPolyBy cmpYDs (bQ.filterMap fun (m₂, c₂) ↦
            match collapseMon (2 * np) offLim (mergeMon m₁ m₂) (c₁ * c₂) with
            | none => none
            | some term => some [term]))).sum =
        evalZeroLt offLim (expDiffOp D N (polyToMvR l * polyToMvR bQ)) := by
    intro l hl
    induction l with
    | nil => simp [polyToMvR_def, expDiffOp_zero_poly]
    | cons kv l ih =>
      rcases kv with ⟨m₁, c₁⟩
      have h1 := hrow_eq m₁ c₁ (hl (m₁, c₁) (List.mem_cons_self ..))
      have ih' := ih fun t ht ↦ hl t (List.mem_cons_of_mem _ ht)
      rw [List.map_cons, List.sum_cons, Function.comp_apply, ← ydsToMvR_def, h1, ih',
        ← map_add, ← expDiffOp_sum, polyToMvR_def ((m₁, c₁) :: l), evalList_cons,
        ← polyToMvR_def l, add_mul]
  exact hp_rec bP fun _ h ↦ h

private lemma bucket_cross_zero {R : Type*} [CommRing R] [Algebra ℚ R] (p N₁ N₂ N : ℕ)
    (hN : N₁ + N₂ ≤ N) (c : R) {s₁ s₂ : MonSig} (hne : s₁ ≠ s₂)
    {bP bQ : List (List ℕ × ℤ)}
    (hsP : ∀ t ∈ bP, t.1.Pairwise (· ≤ ·) ∧ t.1.length ≤ N₁ ∧
      monSig (2 * (pairsNat p).length) (2 * (pairsNat p).length + (toffNat p).length) t.1 = s₁)
    (hsQ : ∀ t ∈ bQ, t.1.Pairwise (· ≤ ·) ∧ t.1.length ≤ N₂ ∧
      negSig (monSig (2 * (pairsNat p).length)
        (2 * (pairsNat p).length + (toffNat p).length) t.1) = s₂) :
    let np := (pairsNat p).length
    let offLim := 2 * np + (toffNat p).length
    evalZeroLt offLim (expDiffOp (pairsDiffOp p c + toffsDiffOp p c) N
      (polyToMvR bP * polyToMvR bQ)) = 0 := by
  intro np offLim
  have hnone : ∀ (m₁ : List ℕ) (c₁ : ℤ) (m₂ : List ℕ) (c₂ : ℤ),
      (m₁, c₁) ∈ bP → (m₂, c₂) ∈ bQ →
      collapseMon (2 * np) offLim (mergeMon m₁ m₂) (c₁ * c₂) = none := by
    intro m₁ c₁ m₂ c₂ hm₁ hm₂
    have hp1 := hsP _ hm₁; have hp2 := hsQ _ hm₂
    have hdiff : monSig (2 * np) offLim m₁ ≠ negSig (monSig (2 * np) offLim m₂) := by
      rw [hp1.2.2, hp2.2.2]; exact hne
    have hfail : ¬ ((∀ r < np, (mergeMon m₁ m₂).count (2 * r) =
          (mergeMon m₁ m₂).count (2 * r + 1)) ∧
        (∀ v, 2 * np ≤ v → v < offLim → (mergeMon m₁ m₂).count v % 2 = 0)) := by
      rw [← monSig_eq_negSig_iff np offLim (by omega) hp1.1 hp2.1]; exact hdiff
    have hfail' : (∃ r < np, (mergeMon m₁ m₂).count (2 * r) ≠
          (mergeMon m₁ m₂).count (2 * r + 1)) ∨
        (∃ v, 2 * np ≤ v ∧ v < offLim ∧ (mergeMon m₁ m₂).count v % 2 ≠ 0) := by
      by_contra hcon; apply hfail; refine ⟨fun r hr ↦ ?_, fun v hv1 hv2 ↦ ?_⟩
      · by_contra hne'; exact hcon (Or.inl ⟨r, hr, hne'⟩)
      · by_contra hne'; exact hcon (Or.inr ⟨v, hv1, hv2, hne'⟩)
    exact collapseMon_eq_none_of_ne np offLim (by omega) (mergeMon m₁ m₂) (c₁ * c₂)
      (mergeMon_sorted hp2.1) hfail'
  rw [← joinCollapsed_sound p N₁ N₂ N hN c
    (fun t ht ↦ ⟨(hsP t ht).1, (hsP t ht).2.1⟩) (fun t ht ↦ ⟨(hsQ t ht).1, (hsQ t ht).2.1⟩)]
  rw [joinCollapsed_def, ydsToMvR_def,
    evalList_mergeSortPolyBy cmpYDs (fun a b h ↦ (cmpYDs_eq_iff a b).mp h)]
  refine List.sum_eq_zero fun y hy ↦ ?_
  rcases List.mem_map.mp hy with ⟨r, hr, rfl⟩
  rcases List.mem_map.mp hr with ⟨⟨m₁, c₁⟩, hm₁, rfl⟩
  have hzero_list : mergeSortPolyBy cmpYDs (bQ.filterMap fun (m₂, c₂) ↦
      match collapseMon (2 * np) offLim (mergeMon m₁ m₂) (c₁ * c₂) with
      | none => none
      | some term => some [term]) = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun t ht ↦ ?_
    exact mergeSortPolyBy_forall cmpYDs (fun _ ↦ False) _ (fun S hS ↦ by
      rw [List.mem_filterMap] at hS
      rcases hS with ⟨⟨m₂, c₂⟩, hm₂, hres⟩
      dsimp only at hres
      rw [hnone m₁ c₁ m₂ c₂ hm₁ hm₂] at hres
      cases hres) t ht
  exact (congrArg (evalList _) hzero_list).trans (evalList_nil _)

private lemma collapseMulBucketsFuel_pairwise (twoNp offLim : ℕ) :
    ∀ (fuel : ℕ) (ps qs : List (MonSig × List (List ℕ × ℤ))),
      (collapseMulBucketsFuel twoNp offLim fuel ps qs).Pairwise
        (fun x y ↦ cmpYDs x.1 y.1 = .lt)
  | 0, ps, qs => by rw [collapseMulBucketsFuel_zero]; exact List.Pairwise.nil
  | fuel + 1, [], qs => by rw [collapseMulBucketsFuel_succ_nil]; exact List.Pairwise.nil
  | fuel + 1, p0 :: ps', [] => by
    rw [collapseMulBucketsFuel_succ_cons_nil]; exact List.Pairwise.nil
  | fuel + 1, (s₁, bP) :: ps', (s₂, bQ) :: qs' => by
    rw [collapseMulBucketsFuel_succ_cons_cons]
    rcases cmpSig s₁ s₂ with _ | _ | _
    · exact collapseMulBucketsFuel_pairwise twoNp offLim fuel ps' ((s₂, bQ) :: qs')
    · exact addPolyBy_pairwise_local cmpYDs (fun a b h ↦ (cmpYDs_eq_iff a b).mp h)
        cmpYDs_lt_gt cmpYDs_lt_trans (joinCollapsed_pairwise twoNp offLim bP bQ)
        (collapseMulBucketsFuel_pairwise twoNp offLim fuel ps' qs')
    · exact collapseMulBucketsFuel_pairwise twoNp offLim fuel ((s₁, bP) :: ps') qs'

/-- Strict `cmpYDs`-sortedness of `collapseMulBuckets`. -/
theorem collapseMulBuckets_pairwise (twoNp offLim : ℕ)
    (ps qs : List (MonSig × List (List ℕ × ℤ))) :
    (collapseMulBuckets twoNp offLim ps qs).Pairwise (fun x y ↦ cmpYDs x.1 y.1 = .lt) := by
  rw [collapseMulBuckets_def]
  exact collapseMulBucketsFuel_pairwise twoNp offLim (ps.length + qs.length) ps qs

private lemma collapseMulBucketsFuel_inv (np offLim N₁ N₂ : ℕ) (hoff : 2 * np ≤ offLim) :
    ∀ (fuel : ℕ) (ps qs : List (MonSig × List (List ℕ × ℤ))),
      (∀ b ∈ ps, ∀ t ∈ b.2, t.1.Pairwise (· ≤ ·) ∧ t.1.length ≤ N₁) →
      (∀ b ∈ qs, ∀ t ∈ b.2, t.1.Pairwise (· ≤ ·) ∧ t.1.length ≤ N₂) →
      ∀ t ∈ collapseMulBucketsFuel (2 * np) offLim fuel ps qs,
        t.1.2.Pairwise (· ≤ ·) ∧ t.1.2.length ≤ N₁ + N₂
  | 0, ps, qs, _, _ => by rw [collapseMulBucketsFuel_zero]; simp
  | fuel + 1, [], qs, _, _ => by rw [collapseMulBucketsFuel_succ_nil]; simp
  | fuel + 1, p0 :: ps', [], _, _ => by rw [collapseMulBucketsFuel_succ_cons_nil]; simp
  | fuel + 1, (s₁, bP) :: ps', (s₂, bQ) :: qs', hps, hqs => by
    rw [collapseMulBucketsFuel_succ_cons_cons]
    have hps' : ∀ b ∈ ps', ∀ t ∈ b.2, t.1.Pairwise (· ≤ ·) ∧ t.1.length ≤ N₁ :=
      fun b hb ↦ hps b (List.mem_cons_of_mem _ hb)
    have hqs' : ∀ b ∈ qs', ∀ t ∈ b.2, t.1.Pairwise (· ≤ ·) ∧ t.1.length ≤ N₂ :=
      fun b hb ↦ hqs b (List.mem_cons_of_mem _ hb)
    rcases cmpSig s₁ s₂ with _ | _ | _
    · exact collapseMulBucketsFuel_inv np offLim N₁ N₂ hoff fuel ps' ((s₂, bQ) :: qs') hps' hqs
    · exact addPolyFuel_forall_local cmpYDs
        (fun k ↦ k.2.Pairwise (· ≤ ·) ∧ k.2.length ≤ N₁ + N₂) _
        (joinCollapsed (2 * np) offLim bP bQ) (collapseMulBucketsFuel (2 * np) offLim fuel ps' qs')
        (fun t ht ↦ joinCollapsed_inv np offLim N₁ N₂ hoff
          (hps _ (List.mem_cons_self ..)) (hqs _ (List.mem_cons_self ..)) t ht)
        (collapseMulBucketsFuel_inv np offLim N₁ N₂ hoff fuel ps' qs' hps' hqs')
    · exact collapseMulBucketsFuel_inv np offLim N₁ N₂ hoff fuel ((s₁, bP) :: ps') qs' hps hqs'

/-- Sortedness and monomial-length invariants preserved by `collapseMulBuckets`. -/
theorem collapseMulBuckets_inv (np offLim N₁ N₂ : ℕ) (hoff : 2 * np ≤ offLim)
    {ps qs : List (MonSig × List (List ℕ × ℤ))}
    (hps : ∀ b ∈ ps, ∀ t ∈ b.2, t.1.Pairwise (· ≤ ·) ∧ t.1.length ≤ N₁)
    (hqs : ∀ b ∈ qs, ∀ t ∈ b.2, t.1.Pairwise (· ≤ ·) ∧ t.1.length ≤ N₂) :
    ∀ t ∈ collapseMulBuckets (2 * np) offLim ps qs,
      t.1.2.Pairwise (· ≤ ·) ∧ t.1.2.length ≤ N₁ + N₂ := by
  rw [collapseMulBuckets_def]
  exact collapseMulBucketsFuel_inv np offLim N₁ N₂ hoff (ps.length + qs.length) ps qs hps hqs

private lemma collapseMulBucketsFuel_sound {R : Type*} [CommRing R] [Algebra ℚ R]
    (p N₁ N₂ N : ℕ) (hN : N₁ + N₂ ≤ N) (c : R) :
    ∀ (fuel : ℕ) (ps qs : List (MonSig × List (List ℕ × ℤ))),
      ps.length + qs.length ≤ fuel →
      ps.Pairwise (fun a b ↦ cmpSig a.1 b.1 = .lt) →
      qs.Pairwise (fun a b ↦ cmpSig a.1 b.1 = .lt) →
      (∀ b ∈ ps, ∀ t ∈ b.2, t.1.Pairwise (· ≤ ·) ∧ t.1.length ≤ N₁ ∧
        monSig (2 * (pairsNat p).length)
          (2 * (pairsNat p).length + (toffNat p).length) t.1 = b.1) →
      (∀ b ∈ qs, ∀ t ∈ b.2, t.1.Pairwise (· ≤ ·) ∧ t.1.length ≤ N₂ ∧
        negSig (monSig (2 * (pairsNat p).length)
          (2 * (pairsNat p).length + (toffNat p).length) t.1) = b.1) →
      let np := (pairsNat p).length
      let offLim := 2 * np + (toffNat p).length
      ydsToMvR offLim c (collapseMulBucketsFuel (2 * np) offLim fuel ps qs) =
        evalZeroLt offLim (expDiffOp (pairsDiffOp p c + toffsDiffOp p c) N
          ((ps.map fun b ↦ (polyToMvR b.2 : MvPolynomial ℕ R)).sum *
            (qs.map fun b ↦ (polyToMvR b.2 : MvPolynomial ℕ R)).sum))
  | 0, ps, qs, hlen, _, _, _, _ => by
    have hps : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hqs : qs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hps; subst hqs; intro np offLim
    rw [collapseMulBucketsFuel_zero, ydsToMvR_def, evalList_nil]
    simp [expDiffOp_zero_poly]
  | fuel + 1, [], qs, _, _, _, _, _ => by
    intro np offLim; rw [collapseMulBucketsFuel_succ_nil, ydsToMvR_def, evalList_nil]
    simp [expDiffOp_zero_poly]
  | fuel + 1, p0 :: ps', [], _, _, _, _, _ => by
    intro np offLim; rw [collapseMulBucketsFuel_succ_cons_nil, ydsToMvR_def, evalList_nil]
    simp [expDiffOp_zero_poly]
  | fuel + 1, (s₁, bP) :: ps', (s₂, bQ) :: qs', hlen, hp_pw, hq_pw, hps, hqs => by
    intro np offLim
    let D : MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R := pairsDiffOp p c + toffsDiffOp p c
    have hps_pw' := (List.pairwise_cons.mp hp_pw).2
    have hps_lt := (List.pairwise_cons.mp hp_pw).1
    have hqs_pw' := (List.pairwise_cons.mp hq_pw).2
    have hqs_lt := (List.pairwise_cons.mp hq_pw).1
    have hps' : ∀ b ∈ ps', ∀ t ∈ b.2, t.1.Pairwise (· ≤ ·) ∧ t.1.length ≤ N₁ ∧
        monSig (2 * np) offLim t.1 = b.1 := fun b hb ↦ hps b (List.mem_cons_of_mem _ hb)
    have hqs' : ∀ b ∈ qs', ∀ t ∈ b.2, t.1.Pairwise (· ≤ ·) ∧ t.1.length ≤ N₂ ∧
        negSig (monSig (2 * np) offLim t.1) = b.1 := fun b hb ↦ hqs b (List.mem_cons_of_mem _ hb)
    have hbP := hps (s₁, bP) (List.mem_cons_self ..)
    have hbQ := hqs (s₂, bQ) (List.mem_cons_self ..)
    have hcol_zero : ∀ (s : MonSig) (b : List (List ℕ × ℤ)),
        (∀ t ∈ b, t.1.Pairwise (· ≤ ·) ∧ t.1.length ≤ N₂ ∧
          negSig (monSig (2 * np) offLim t.1) = s) →
        ∀ l : List (MonSig × List (List ℕ × ℤ)),
        (∀ x ∈ l, cmpSig x.1 s ≠ .eq ∧
          ∀ t ∈ x.2, t.1.Pairwise (· ≤ ·) ∧ t.1.length ≤ N₁ ∧ monSig (2 * np) offLim t.1 = x.1) →
        evalZeroLt offLim (expDiffOp D N ((l.map fun u ↦ (polyToMvR u.2 : MvPolynomial ℕ R)).sum *
          polyToMvR b)) = 0 := by
      intro s b hb l hl; induction l with
      | nil => simp [expDiffOp_zero_poly]
      | cons x l ihl =>
        have hx := hl x (List.mem_cons_self ..)
        have hne : x.1 ≠ s := fun heq ↦ hx.1 ((cmpSig_eq_iff _ _).mpr heq)
        have h0 := bucket_cross_zero p N₁ N₂ N hN c hne hx.2 hb
        have h1 := ihl fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
        rw [List.map_cons, List.sum_cons, add_mul, expDiffOp_sum, map_add, h0, h1, zero_add]
    have hrow_zero : ∀ (s : MonSig) (b : List (List ℕ × ℤ)),
        (∀ t ∈ b, t.1.Pairwise (· ≤ ·) ∧ t.1.length ≤ N₁ ∧ monSig (2 * np) offLim t.1 = s) →
        ∀ l : List (MonSig × List (List ℕ × ℤ)),
        (∀ x ∈ l, cmpSig s x.1 ≠ .eq ∧
          ∀ t ∈ x.2, t.1.Pairwise (· ≤ ·) ∧ t.1.length ≤ N₂ ∧
            negSig (monSig (2 * np) offLim t.1) = x.1) →
        evalZeroLt offLim (expDiffOp D N (polyToMvR b *
          (l.map fun u ↦ (polyToMvR u.2 : MvPolynomial ℕ R)).sum)) = 0 := by
      intro s b hb l hl; induction l with
      | nil => simp [expDiffOp_zero_poly]
      | cons x l ihl =>
        have hx := hl x (List.mem_cons_self ..)
        have hne : s ≠ x.1 := fun heq ↦ hx.1 ((cmpSig_eq_iff _ _).mpr heq)
        have h0 := bucket_cross_zero p N₁ N₂ N hN c hne hb hx.2
        have h1 := ihl fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
        rw [List.map_cons, List.sum_cons, mul_add, expDiffOp_sum, map_add, h0, h1, zero_add]
    rw [collapseMulBucketsFuel_succ_cons_cons]
    rcases hc : cmpSig s₁ s₂ with _ | _ | _
    · have ih := collapseMulBucketsFuel_sound p N₁ N₂ N hN c fuel ps' ((s₂, bQ) :: qs')
        (by simp only [List.length_cons] at hlen ⊢; omega) hps_pw' hq_pw hps' hqs
      dsimp only at ih; rw [ih]
      have hkill : evalZeroLt offLim (expDiffOp D N ((polyToMvR bP : MvPolynomial ℕ R) *
          (((s₂, bQ) :: qs').map fun b ↦ (polyToMvR b.2 : MvPolynomial ℕ R)).sum)) = 0 := by
        refine hrow_zero s₁ bP hbP ((s₂, bQ) :: qs') fun x hx ↦ ⟨?_, hqs x hx⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · rw [hc]; decide
        · rw [cmpSig_lt_trans _ _ _ hc (hqs_lt x hx')]; decide
      have hsplit : ((((s₁, bP) :: ps').map fun b ↦ (polyToMvR b.2 : MvPolynomial ℕ R)).sum) =
          polyToMvR bP + (ps'.map fun b ↦ (polyToMvR b.2 : MvPolynomial ℕ R)).sum := by
        simp only [List.map_cons, List.sum_cons]
      rw [hsplit, add_mul, expDiffOp_sum, map_add, hkill, zero_add]
    · have hs_eq : s₁ = s₂ := (cmpSig_eq_iff s₁ s₂).mp hc
      subst hs_eq
      have ih := collapseMulBucketsFuel_sound p N₁ N₂ N hN c fuel ps' qs'
        (by simp only [List.length_cons] at hlen ⊢; omega) hps_pw' hqs_pw' hps' hqs'
      dsimp only at ih
      rw [ydsToMvR_addPolyBy, ih, joinCollapsed_sound p N₁ N₂ N hN c
        (fun t ht ↦ ⟨(hbP t ht).1, (hbP t ht).2.1⟩) (fun t ht ↦ ⟨(hbQ t ht).1, (hbQ t ht).2.1⟩)]
      have hkill1 : evalZeroLt offLim (expDiffOp D N ((polyToMvR bP : MvPolynomial ℕ R) *
          (qs'.map fun b ↦ (polyToMvR b.2 : MvPolynomial ℕ R)).sum)) = 0 :=
        hrow_zero s₁ bP hbP qs' fun x hx ↦ ⟨by rw [hqs_lt x hx]; decide, hqs' x hx⟩
      have hkill2 : evalZeroLt offLim (expDiffOp D N
          ((ps'.map fun b ↦ (polyToMvR b.2 : MvPolynomial ℕ R)).sum *
            (polyToMvR bQ : MvPolynomial ℕ R))) = 0 :=
        hcol_zero s₁ bQ hbQ ps' fun x hx ↦
          ⟨by rw [(cmpSig_lt_gt s₁ x.1).mp (hps_lt x hx)]; decide, hps' x hx⟩
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, add_mul, mul_add, mul_add,
        expDiffOp_sum, expDiffOp_sum, expDiffOp_sum, map_add, map_add, map_add, hkill1, hkill2]
      ring
    · have ih := collapseMulBucketsFuel_sound p N₁ N₂ N hN c fuel ((s₁, bP) :: ps') qs'
        (by simp only [List.length_cons] at hlen ⊢; omega) hp_pw hqs_pw' hps hqs'
      dsimp only at ih; rw [ih]
      have hc' : cmpSig s₂ s₁ = .lt := (cmpSig_lt_gt s₂ s₁).mpr hc
      have hkill : evalZeroLt offLim (expDiffOp D N
          ((((s₁, bP) :: ps').map fun b ↦ (polyToMvR b.2 : MvPolynomial ℕ R)).sum *
            (polyToMvR bQ : MvPolynomial ℕ R))) = 0 := by
        refine hcol_zero s₂ bQ hbQ ((s₁, bP) :: ps') fun x hx ↦ ⟨?_, hps x hx⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · rw [hc]; decide
        · rw [(cmpSig_lt_gt s₂ x.1).mp (cmpSig_lt_trans _ _ _ hc' (hps_lt x hx'))]; decide
      have hsplit : ((((s₂, bQ) :: qs').map fun b ↦ (polyToMvR b.2 : MvPolynomial ℕ R)).sum) =
          polyToMvR bQ + (qs'.map fun b ↦ (polyToMvR b.2 : MvPolynomial ℕ R)).sum := by
        simp only [List.map_cons, List.sum_cons]
      rw [hsplit, mul_add, expDiffOp_sum, map_add, hkill, zero_add]

/-- Full soundness of `collapseMulBuckets` over `MonSig`-sorted buckets `ps, qs`. -/
theorem collapseMulBuckets_sound {R : Type*} [CommRing R] [Algebra ℚ R] (p N₁ N₂ N : ℕ)
    (hN : N₁ + N₂ ≤ N) (c : R) (ps qs : List (MonSig × List (List ℕ × ℤ)))
    (hp_pw : ps.Pairwise (fun a b ↦ cmpSig a.1 b.1 = .lt))
    (hq_pw : qs.Pairwise (fun a b ↦ cmpSig a.1 b.1 = .lt))
    (hps : ∀ b ∈ ps, ∀ t ∈ b.2, t.1.Pairwise (· ≤ ·) ∧ t.1.length ≤ N₁ ∧
      monSig (2 * (pairsNat p).length)
        (2 * (pairsNat p).length + (toffNat p).length) t.1 = b.1)
    (hqs : ∀ b ∈ qs, ∀ t ∈ b.2, t.1.Pairwise (· ≤ ·) ∧ t.1.length ≤ N₂ ∧
      negSig (monSig (2 * (pairsNat p).length)
        (2 * (pairsNat p).length + (toffNat p).length) t.1) = b.1) :
    let np := (pairsNat p).length
    let offLim := 2 * np + (toffNat p).length
    ydsToMvR offLim c (collapseMulBuckets (2 * np) offLim ps qs) =
      evalZeroLt offLim (expDiffOp (pairsDiffOp p c + toffsDiffOp p c) N
        ((ps.map fun b ↦ (polyToMvR b.2 : MvPolynomial ℕ R)).sum *
          (qs.map fun b ↦ (polyToMvR b.2 : MvPolynomial ℕ R)).sum)) := by
  intro np offLim; rw [collapseMulBuckets_def]
  exact collapseMulBucketsFuel_sound p N₁ N₂ N hN c (ps.length + qs.length) ps qs le_rfl
    hp_pw hq_pw hps hqs

end

end OperatorCollapseAndSoundness

end Papers.arxiv_2510_20398
