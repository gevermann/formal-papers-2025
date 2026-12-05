module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Raunig, "Almost-invariant elements of
   group actions on Lip$_0$ spaces", arXiv:2506.06770, https://arxiv.org/abs/2506.06770v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomáš Raunig,
"Almost-invariant elements of group actions on Lip_0 spaces", arXiv:2506.06770 (v1),
https://arxiv.org/abs/2506.06770v1. Original paper copyright (c) 2025 Tomáš Raunig, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See Papers/arxiv_2506_06770/README.md.
-/

public import Papers.arxiv_2506_06770.MetricAndWord
public import Papers.arxiv_2506_06770.AlmostInvariant
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Contracting Orbits and Approximation by Invariant Lipschitz Functions

This module formalizes the contracting-orbit rigidity results for almost-invariant pointed
Lipschitz maps in `LipZeroMap M o ℝ` ($\mathrm{Lip}_0(M)$) under isometric group actions, all
scoped inside `namespace Papers.arxiv_2506_06770`:

1. **Cyclic groups not bi-Lipschitz equivalent to `ℤ`**: any `δ`-almost-invariant map
   `f : LipZeroMap G 1 ℝ` on a cyclic group `G` equipped with a left-invariant pseudometric
   not bi-Lipschitz equivalent to `(ℤ, |·|)` satisfies `‖f‖ ≤ δ`.
2. **Orbit-cocycle restriction to subgroups**: pulling back a `δ`-almost-invariant map along an
   orbit `H → M`, `h ↦ h • y`, produces a `δ`-almost-invariant map on `H` with respect to the
   left-invariant orbit pseudometric `dist (h₁ • y) (h₂ • y)` and norm bounded by `‖f‖`.
3. **Groups with no cyclic subgroup bi-Lipschitz equivalent to `ℤ`**: any `δ`-almost-invariant
   map `f : LipZeroMap G 1 ℝ` satisfies `‖f‖ ≤ δ`.
4. **Isometric actions with contracting cyclic orbits and separated orbit closures**: if no
   two-sided cyclic orbit `ℤ → M`, `n ↦ (g ^ n) • x`, is bi-Lipschitz equivalent to `ℤ`, and
   `D ⊆ M` is a basepoint-containing cross-section of orbit closures (or a fundamental domain)
   satisfying `dist x y ≤ α * d(closure (G • x), closure (G • y))` with `1 ≤ α`, then every
   `δ`-almost-invariant `f : LipZeroMap M o ℝ` lies within `(2 * α + 1) * δ` of a `G`-invariant
   map `fBar : LipZeroMap M o ℝ`.

## Main declarations

* `Papers.arxiv_2506_06770.norm_le_of_isCyclic_of_not_areBiLipschitzEquiv_int`.
* `Papers.arxiv_2506_06770.orbitPseudoMetricSpace`,
  `Papers.arxiv_2506_06770.orbitPseudoMetricSpace_dist`,
  `Papers.arxiv_2506_06770.orbitPseudoMetricSpace_isIsometricSMul`,
  `Papers.arxiv_2506_06770.orbitCocycleMap`,
  `Papers.arxiv_2506_06770.orbitCocycleMap_apply`,
  `Papers.arxiv_2506_06770.norm_orbitCocycleMap_le`,
  `Papers.arxiv_2506_06770.isAlmostInvariant_orbitCocycleMap`.
* `Papers.arxiv_2506_06770.norm_le_of_forall_zpowers_not_areBiLipschitzEquiv_int`.
* `Papers.arxiv_2506_06770.not_areBiLipschitzEquiv_zpowers_orbit_int`,
  `Papers.arxiv_2506_06770.setInfDist`,
  `Papers.arxiv_2506_06770.setInfDist_def`,
  `Papers.arxiv_2506_06770.setInfDist_nonneg`,
  `Papers.arxiv_2506_06770.setInfDist_le_dist`,
  `Papers.arxiv_2506_06770.setInfDist_closure`,
  `Papers.arxiv_2506_06770.exists_isInvariant_norm_sub_le_of_closure_orbit`,
  `Papers.arxiv_2506_06770.exists_isInvariant_norm_sub_le_of_fundamentalDomain`.

## Source correspondence

Corresponds to `clanek.tex` (`arXiv:2506.06770v1`):
* `\label{lma:badZ}` — `norm_le_of_isCyclic_of_not_areBiLipschitzEquiv_int`.
* `\label{lma:restrictionOfDeltaInv}` — `orbitPseudoMetricSpace`,
  `orbitPseudoMetricSpace_isIsometricSMul`, `orbitCocycleMap`, `norm_orbitCocycleMap_le`,
  `isAlmostInvariant_orbitCocycleMap`.
* `\label{lma:badGroup}` — `norm_le_of_forall_zpowers_not_areBiLipschitzEquiv_int`.
* `\label{thm:badGroup}` and fundamental-domain remark (`clanek.tex:865`) —
  `not_areBiLipschitzEquiv_zpowers_orbit_int`, `setInfDist`,
  `exists_isInvariant_norm_sub_le_of_closure_orbit` (using the two-sided cyclic orbit
  `Set.range fun n : ℤ ↦ (g ^ n) • x` matching the cyclic-subgroup step in the proof),
  `exists_isInvariant_norm_sub_le_of_fundamentalDomain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_06770

open Metric Set
open scoped NNReal Pointwise

/-! ### 1. Cyclic Groups Not Bi-Lipschitz Equivalent to `ℤ` -/

section CyclicGroups

private lemma dist_pow_one_le {G : Type*} [Group G] [PseudoMetricSpace G]
    [IsIsometricSMul G G] (g : G) (n : ℕ) :
    dist (g ^ n) 1 ≤ (n : ℝ) * dist g 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Nat.cast_succ, add_mul, one_mul]
    calc dist (g * g ^ n) 1
      _ ≤ dist (g * g ^ n) g + dist g 1 := dist_triangle _ _ _
      _ = dist (g ^ n) 1 + dist g 1 := by
        have h := dist_smul g (g ^ n) (1 : G)
        simpa [smul_eq_mul] using h
      _ ≤ (n : ℝ) * dist g 1 + dist g 1 := by linarith

private lemma dist_zpow_one_le {G : Type*} [Group G] [PseudoMetricSpace G]
    [IsIsometricSMul G G] (g : G) (k : ℤ) :
    dist (g ^ k) 1 ≤ |(k : ℝ)| * dist g 1 := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
    rw [abs_of_nonneg (Nat.cast_nonneg n)]
    exact dist_pow_one_le g n
  | negSucc n =>
    rw [zpow_negSucc, Int.cast_negSucc, abs_neg, abs_of_nonneg (Nat.cast_nonneg (n + 1))]
    have hinv : dist (g ^ (n + 1))⁻¹ 1 = dist (g ^ (n + 1)) 1 := by
      have h := dist_smul (g ^ (n + 1)) (g ^ (n + 1))⁻¹ (1 : G)
      simp only [smul_eq_mul, mul_inv_cancel, mul_one] at h
      rw [dist_comm] at h
      exact h.symm
    rw [hinv]
    simpa [Nat.cast_succ] using dist_pow_one_le g (n + 1)

private lemma dist_zpow_zpow_le {G : Type*} [Group G] [PseudoMetricSpace G]
    [IsIsometricSMul G G] (g : G) (m n : ℤ) :
    dist (g ^ m) (g ^ n) ≤ |(m : ℝ) - (n : ℝ)| * dist g 1 := by
  have hshift : dist (g ^ m) (g ^ n) = dist (g ^ (m - n)) 1 := by
    have h := dist_smul (g ^ n)⁻¹ (g ^ m) (g ^ n)
    simp only [smul_eq_mul, inv_mul_cancel] at h
    rw [← zpow_neg, ← zpow_add, neg_add_eq_sub] at h
    exact h.symm
  rw [hshift]
  simpa using dist_zpow_one_le g (m - n)

private lemma surjective_zpow_of_generator {G : Type*} [Group G] (g₀ : G)
    (hg₀ : ∀ x : G, x ∈ Subgroup.zpowers g₀) :
    Function.Surjective (fun z : ℤ ↦ g₀ ^ z) := by
  intro x
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg₀ x)
  exact ⟨z, rfl⟩

private lemma injective_zpow_of_infinite {G : Type*} [Group G] [Infinite G] (g₀ : G)
    (hg₀ : ∀ x : G, x ∈ Subgroup.zpowers g₀) :
    Function.Injective (fun z : ℤ ↦ g₀ ^ z) := by
  intro z₁ z₂ heq
  dsimp only at heq
  by_contra hne
  have hsub : g₀ ^ (z₁ - z₂) = 1 := by
    rw [zpow_sub, heq, mul_inv_cancel]
  set d : ℕ := (z₁ - z₂).natAbs
  have hd_pos : 0 < d := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have hgd : g₀ ^ d = 1 := by
    rcases le_total 0 (z₁ - z₂) with h0 | h0
    · have hc : (d : ℤ) = z₁ - z₂ := Int.natAbs_of_nonneg h0
      rw [← zpow_natCast, hc, hsub]
    · have hc : (d : ℤ) = -(z₁ - z₂) := Int.ofNat_natAbs_of_nonpos h0
      rw [← zpow_natCast, hc, zpow_neg, hsub, inv_one]
  have hrange : Set.univ ⊆ Set.range (fun r : Fin d ↦ g₀ ^ (r : ℕ)) := by
    intro x _
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg₀ x)
    have hd_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd_pos.ne'
    have hrem_nn : 0 ≤ m % (d : ℤ) := Int.emod_nonneg m hd_ne
    have hrem_lt : m % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos m (by exact_mod_cast hd_pos)
    refine ⟨⟨(m % (d : ℤ)).toNat, ?_⟩, ?_⟩
    · exact Int.ofNat_lt.mp (by rwa [Int.toNat_of_nonneg hrem_nn])
    · dsimp only
      have hdecomp : m = (d : ℤ) * (m / (d : ℤ)) + m % (d : ℤ) :=
        (Int.mul_ediv_add_emod m (d : ℤ)).symm
      conv_rhs => rw [hdecomp, zpow_add, zpow_mul, zpow_natCast, hgd, one_zpow, one_mul]
      rw [← zpow_natCast, Int.toNat_of_nonneg hrem_nn]
  have hfin : Finite G :=
    Finite.of_surjective (fun r : Fin d ↦ g₀ ^ (r : ℕ)) fun x ↦ hrange (Set.mem_univ x)
  exact not_finite G

/-- If `G` is a cyclic group with a left-invariant pseudometric not bi-Lipschitz equivalent to
`(ℤ, |·|)`, then every `δ`-almost-invariant `f : LipZeroMap G 1 ℝ` satisfies `‖f‖ ≤ δ`. -/
theorem norm_le_of_isCyclic_of_not_areBiLipschitzEquiv_int {G : Type*} [Group G] [IsCyclic G]
    [PseudoMetricSpace G] [IsIsometricSMul G G] (hG : ¬ AreBiLipschitzEquiv G ℤ)
    {δ : ℝ} (hδ : 0 < δ) {f : LipZeroMap G 1 ℝ} (hf : IsAlmostInvariant G δ f) :
    ‖f‖ ≤ δ := by
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := G)
  by_cases hd0 : dist g₀ 1 = 0
  · refine (LipZeroMap.norm_le_iff hδ.le).mpr fun x y ↦ ?_
    obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg₀ x)
    obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg₀ y)
    have hxy0 : dist (g₀ ^ a) (g₀ ^ b) = 0 :=
      le_antisymm ((dist_zpow_zpow_le g₀ a b).trans (by rw [hd0, mul_zero])) dist_nonneg
    rw [hxy0, mul_zero, norm_le_zero_iff, sub_eq_zero]
    have hdiff := f.norm_sub_apply_le (g₀ ^ a) (g₀ ^ b)
    rw [hxy0, mul_zero, norm_le_zero_iff, sub_eq_zero] at hdiff
    exact hdiff
  · have hd_pos : 0 < dist g₀ 1 := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
    by_contra hnot
    push Not at hnot
    set ε : ℝ := (‖f‖ - δ) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hδ_lt : δ + ε < ‖f‖ := by dsimp [ε]; linarith
    have hnot_lip : ¬ ∀ x y : G, ‖f x - f y‖ ≤ (δ + ε) * dist x y := by
      rw [← LipZeroMap.norm_le_iff (by linarith)]
      exact not_le_of_gt hδ_lt
    push Not at hnot_lip
    obtain ⟨x₀, y₀, hxy₀⟩ := hnot_lip
    rw [Real.norm_eq_abs] at hxy₀
    have hex_pair : ∃ x y : G, (δ + ε) * dist x y < f x - f y := by
      rcases le_total 0 (f x₀ - f y₀) with hpos | hneg
      · exact ⟨x₀, y₀, by rwa [abs_of_nonneg hpos] at hxy₀⟩
      · refine ⟨y₀, x₀, ?_⟩
        rw [dist_comm, abs_of_nonpos hneg, neg_sub] at hxy₀
        exact hxy₀
    obtain ⟨x, y, hxy⟩ := hex_pair
    have hdxy_pos : 0 < dist x y := by
      by_contra hle
      have hdxy0 : dist x y = 0 := le_antisymm (not_lt.mp hle) dist_nonneg
      have hlip := f.norm_sub_apply_le x y
      rw [hdxy0, mul_zero, Real.norm_eq_abs] at hlip
      rw [hdxy0, mul_zero] at hxy
      linarith [abs_nonneg (f x - f y), le_abs_self (f x - f y)]
    obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg₀ x)
    obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg₀ y)
    set k : ℤ := a - b
    set h : G := g₀ ^ k
    have hyh : g₀ ^ b * h = g₀ ^ a := by
      dsimp [h, k]
      rw [← zpow_add, add_sub_cancel]
    have hdh1 : dist h 1 = dist (g₀ ^ a) (g₀ ^ b) := by
      have hl := dist_smul (g₀ ^ b) h 1
      simpa [smul_eq_mul, hyh, dist_comm] using hl.symm
    have hdh1_pos : 0 < dist h 1 := by rwa [hdh1]
    have hk_ne : k ≠ 0 := by
      intro hk0
      have hh1 : h = 1 := by simp [h, hk0]
      rw [hh1, dist_self] at hdh1_pos
      exact lt_irrefl 0 hdh1_pos
    set α : ℝ := ε * dist h 1
    have hα : 0 < α := mul_pos hε hdh1_pos
    have hstep : ∀ n : ℕ, α < f (h ^ (n + 1)) - f (h ^ n) := by
      intro n
      have hinv := hf.abs_smul_sub_sub_le (h ^ n * (g₀ ^ b)⁻¹) (g₀ ^ a) (g₀ ^ b)
      have hmul1 : (h ^ n * (g₀ ^ b)⁻¹) • (g₀ ^ a) = h ^ (n + 1) := by
        simp only [smul_eq_mul, ← hyh, mul_assoc, inv_mul_cancel_left, ← pow_succ]
      have hmul2 : (h ^ n * (g₀ ^ b)⁻¹) • (g₀ ^ b) = h ^ n := by
        simp only [smul_eq_mul, mul_assoc, inv_mul_cancel, mul_one]
      rw [hmul1, hmul2, ← hdh1] at hinv
      have habs : (f (g₀ ^ a) - f (g₀ ^ b)) - (f (h ^ (n + 1)) - f (h ^ n)) ≤
          |(f (h ^ (n + 1)) - f (g₀ ^ a)) - (f (h ^ n) - f (g₀ ^ b))| := by
        calc (f (g₀ ^ a) - f (g₀ ^ b)) - (f (h ^ (n + 1)) - f (h ^ n))
          _ = -((f (h ^ (n + 1)) - f (g₀ ^ a)) - (f (h ^ n) - f (g₀ ^ b))) := by ring
          _ ≤ |(f (h ^ (n + 1)) - f (g₀ ^ a)) - (f (h ^ n) - f (g₀ ^ b))| := neg_le_abs _
      rw [← hdh1] at hxy
      dsimp [α]
      linarith
    have hgrowth : ∀ n : ℕ, (n : ℝ) * α ≤ f (h ^ n) := by
      intro n
      induction n with
      | zero => simp [f.map_basepoint]
      | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul]
        linarith [hstep n]
    by_cases hsep : ∀ u v : G, dist u v = 0 → u = v
    · by_cases hinf : Infinite G
      · have hinj : Function.Injective (fun z : ℤ ↦ g₀ ^ z) :=
          injective_zpow_of_infinite g₀ hg₀
        have hsurj : Function.Surjective (fun z : ℤ ↦ g₀ ^ z) :=
          surjective_zpow_of_generator g₀ hg₀
        let e : ℤ ≃ G := Equiv.ofBijective (fun z : ℤ ↦ g₀ ^ z) ⟨hinj, hsurj⟩
        let K₂ : ℝ≥0 := ⟨dist g₀ 1, dist_nonneg⟩
        have hupper : ∀ z₁ z₂ : ℤ, dist (e z₁) (e z₂) ≤ (K₂ : ℝ) * dist z₁ z₂ := by
          intro z₁ z₂
          dsimp [e, K₂]
          rw [Int.dist_eq, mul_comm]
          exact dist_zpow_zpow_le g₀ z₁ z₂
        let M : ℕ := Nat.ceil (‖f‖ * (k.natAbs : ℝ) / α)
        let K₁ : ℝ≥0 := ⟨(M : ℝ) + 1, by positivity⟩
        have hnot_bilip : ¬ ∀ z₁ z₂ : ℤ, dist z₁ z₂ ≤ (K₁ : ℝ) * dist (e z₁) (e z₂) ∧
            dist (e z₁) (e z₂) ≤ (K₂ : ℝ) * dist z₁ z₂ := by
          rw [← biLipschitzWith_iff_dist]
          intro hbi
          exact hG (AreBiLipschitzEquiv.symm ⟨K₁, K₂, e, hbi⟩)
        have hnot_low : ¬ ∀ z₁ z₂ : ℤ, dist z₁ z₂ ≤ (K₁ : ℝ) * dist (e z₁) (e z₂) :=
          fun hlow_all ↦ hnot_bilip fun z₁ z₂ ↦ ⟨hlow_all z₁ z₂, hupper z₁ z₂⟩
        push Not at hnot_low
        obtain ⟨z₁, z₂, hlow⟩ := hnot_low
        change ((M : ℝ) + 1) * dist (g₀ ^ z₁) (g₀ ^ z₂) < dist z₁ z₂ at hlow
        set m : ℕ := (z₁ - z₂).natAbs
        have hdist_z : dist z₁ z₂ = (m : ℝ) := by
          rw [Int.dist_eq]
          dsimp [m]
          rcases le_total 0 (z₁ - z₂) with h0 | h0
          · have hc : (m : ℤ) = z₁ - z₂ := Int.natAbs_of_nonneg h0
            have hcr : (m : ℝ) = (z₁ : ℝ) - (z₂ : ℝ) := by exact_mod_cast hc
            rw [← hcr, abs_of_nonneg (Nat.cast_nonneg m)]
          · have hc : (m : ℤ) = -(z₁ - z₂) := Int.ofNat_natAbs_of_nonpos h0
            have hcr : (m : ℝ) = -((z₁ : ℝ) - (z₂ : ℝ)) := by exact_mod_cast hc
            rw [abs_of_nonpos (by linarith), ← hcr]
        have hdist_gm : dist (g₀ ^ z₁) (g₀ ^ z₂) = dist (g₀ ^ m) 1 := by
          have hs := dist_smul (g₀ ^ z₂)⁻¹ (g₀ ^ z₁) (g₀ ^ z₂)
          simp only [smul_eq_mul, inv_mul_cancel] at hs
          rw [← zpow_neg, ← zpow_add, neg_add_eq_sub] at hs
          rw [← hs]
          rcases le_total 0 (z₁ - z₂) with h0 | h0
          · have hc : (m : ℤ) = z₁ - z₂ := Int.natAbs_of_nonneg h0
            rw [← zpow_natCast, hc]
          · have hc : (m : ℤ) = -(z₁ - z₂) := Int.ofNat_natAbs_of_nonpos h0
            have hinv : dist (g₀ ^ (z₁ - z₂)) 1 = dist (g₀ ^ (-(z₁ - z₂))) 1 := by
              have hi := dist_smul (g₀ ^ (-(z₁ - z₂))) (g₀ ^ (z₁ - z₂)) 1
              simp only [smul_eq_mul, mul_one, ← zpow_add, neg_add_cancel, zpow_zero] at hi
              rw [dist_comm] at hi
              exact hi.symm
            rw [hinv, ← zpow_natCast, hc]
        rw [hdist_z, hdist_gm] at hlow
        have hm_pos : 0 < (m : ℝ) :=
          lt_of_le_of_lt (mul_nonneg (by positivity) dist_nonneg) hlow
        have hhm_dist : dist (h ^ m) 1 ≤ (k.natAbs : ℝ) * dist (g₀ ^ m) 1 := by
          have hpow : h ^ m = g₀ ^ (k * (m : ℤ)) := by
            dsimp [h]
            rw [← zpow_natCast, ← zpow_mul]
          rw [hpow]
          rcases le_total 0 k with hk0' | hk0'
          · have hkc : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk0'
            have hpow' : g₀ ^ (k * (m : ℤ)) = (g₀ ^ m) ^ k.natAbs := by
              rw [← pow_mul, ← zpow_natCast, Nat.cast_mul, hkc, mul_comm]
            rw [hpow']
            exact dist_pow_one_le (g₀ ^ m) k.natAbs
          · have hkc : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos hk0'
            have hpow' : g₀ ^ (k * (m : ℤ)) = ((g₀ ^ m) ^ k.natAbs)⁻¹ := by
              rw [← pow_mul, ← zpow_natCast, Nat.cast_mul, hkc, ← zpow_neg]
              congr 1; ring
            rw [hpow']
            have hinv := dist_smul ((g₀ ^ m) ^ k.natAbs) ((g₀ ^ m) ^ k.natAbs)⁻¹ 1
            simp only [smul_eq_mul, mul_inv_cancel, mul_one] at hinv
            rw [dist_comm] at hinv
            rw [← hinv]
            exact dist_pow_one_le (g₀ ^ m) k.natAbs
        have hf_hm : (m : ℝ) * α ≤ ‖f‖ * ((k.natAbs : ℝ) * dist (g₀ ^ m) 1) := by
          calc (m : ℝ) * α
            _ ≤ f (h ^ m) := hgrowth m
            _ ≤ |f (h ^ m) - f 1| := by
              rw [f.map_basepoint, sub_zero]
              exact le_abs_self _
            _ ≤ ‖f‖ * dist (h ^ m) 1 := by
              simpa [Real.norm_eq_abs] using f.norm_sub_apply_le (h ^ m) 1
            _ ≤ ‖f‖ * ((k.natAbs : ℝ) * dist (g₀ ^ m) 1) :=
              mul_le_mul_of_nonneg_left hhm_dist (norm_nonneg f)
        have hM_lt : ‖f‖ * (k.natAbs : ℝ) < ((M : ℝ) + 1) * α := by
          have hceil : ‖f‖ * (k.natAbs : ℝ) / α ≤ (M : ℝ) := Nat.le_ceil _
          have hmul := (div_le_iff₀ hα).mp hceil
          linarith
        have h1 : ((M : ℝ) + 1) * ((m : ℝ) * α) ≤
            ((M : ℝ) + 1) * (‖f‖ * ((k.natAbs : ℝ) * dist (g₀ ^ m) 1)) :=
          mul_le_mul_of_nonneg_left hf_hm (by positivity)
        have h2 : ((M : ℝ) + 1) * (‖f‖ * ((k.natAbs : ℝ) * dist (g₀ ^ m) 1)) =
            (‖f‖ * (k.natAbs : ℝ)) * (((M : ℝ) + 1) * dist (g₀ ^ m) 1) := by ring
        have h3 : (‖f‖ * (k.natAbs : ℝ)) * (((M : ℝ) + 1) * dist (g₀ ^ m) 1) ≤
            (‖f‖ * (k.natAbs : ℝ)) * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hlow.le (mul_nonneg (norm_nonneg f) (Nat.cast_nonneg _))
        have h4 : (‖f‖ * (k.natAbs : ℝ)) * (m : ℝ) < (((M : ℝ) + 1) * α) * (m : ℝ) :=
          mul_lt_mul_of_pos_right hM_lt hm_pos
        linarith [show ((M : ℝ) + 1) * ((m : ℝ) * α) = (((M : ℝ) + 1) * α) * (m : ℝ) by ring]
      · have hfin : Finite G := not_infinite_iff_finite.mp hinf
        have hfin_ord : IsOfFinOrder h := isOfFinOrder_of_finite h
        have hord_pos : 0 < orderOf h := orderOf_pos_iff.mpr hfin_ord
        have hord_pow : h ^ orderOf h = 1 := pow_orderOf_eq_one h
        have hg := hgrowth (orderOf h)
        rw [hord_pow, f.map_basepoint] at hg
        have hpos : 0 < (orderOf h : ℝ) * α := mul_pos (Nat.cast_pos.mpr hord_pos) hα
        linarith
    · push Not at hsep
      obtain ⟨u, v, huv0, huv_ne⟩ := hsep
      set z : G := u⁻¹ * v
      have hz_ne : z ≠ 1 := by
        intro hz1
        apply huv_ne
        calc u = u * 1 := (mul_one u).symm
          _ = u * (u⁻¹ * v) := by rw [← hz1]
          _ = v := mul_inv_cancel_left u v
      have hdz1 : dist z 1 = 0 := by
        have hl := dist_smul u z 1
        simp only [smul_eq_mul, mul_one] at hl
        rw [dist_comm] at hl
        have huv' : dist u (u * z) = 0 := by
          simpa [z, mul_inv_cancel_left] using huv0
        exact hl.symm.trans huv'
      obtain ⟨m, hm_eq⟩ := Subgroup.mem_zpowers_iff.mp (hg₀ z)
      have hm_ne : m ≠ 0 := by
        intro hm0
        rw [hm0, zpow_zero] at hm_eq
        exact hz_ne hm_eq.symm
      set j : ℕ := m.natAbs
      have hj_pos : 0 < j := Int.natAbs_pos.mpr hm_ne
      have hgj_dist : dist (g₀ ^ j) 1 = 0 := by
        rcases le_total 0 m with hm0 | hm0
        · have hc : (j : ℤ) = m := Int.natAbs_of_nonneg hm0
          rw [← zpow_natCast, hc, hm_eq, hdz1]
        · have hc : (j : ℤ) = -m := Int.ofNat_natAbs_of_nonpos hm0
          rw [← zpow_natCast, hc, zpow_neg, hm_eq]
          have hi := dist_smul z z⁻¹ 1
          simp only [smul_eq_mul, mul_inv_cancel, mul_one] at hi
          rw [dist_comm] at hi
          exact hi.symm.trans hdz1
      have hhj_dist : dist (h ^ j) 1 = 0 := by
        have hpow : h ^ j = g₀ ^ (k * (j : ℤ)) := by
          dsimp [h]
          rw [← zpow_natCast, ← zpow_mul]
        rw [hpow]
        rcases le_total 0 k with hk0' | hk0'
        · have hkc : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk0'
          have hpow' : g₀ ^ (k * (j : ℤ)) = (g₀ ^ j) ^ k.natAbs := by
            rw [← pow_mul, ← zpow_natCast, Nat.cast_mul, hkc, mul_comm]
          rw [hpow']
          exact le_antisymm ((dist_pow_one_le (g₀ ^ j) k.natAbs).trans (by rw [hgj_dist, mul_zero]))
            dist_nonneg
        · have hkc : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos hk0'
          have hpow' : g₀ ^ (k * (j : ℤ)) = ((g₀ ^ j) ^ k.natAbs)⁻¹ := by
            rw [← pow_mul, ← zpow_natCast, Nat.cast_mul, hkc, ← zpow_neg]
            congr 1; ring
          rw [hpow']
          have hi := dist_smul ((g₀ ^ j) ^ k.natAbs) ((g₀ ^ j) ^ k.natAbs)⁻¹ 1
          simp only [smul_eq_mul, mul_inv_cancel, mul_one] at hi
          rw [dist_comm] at hi
          rw [← hi]
          exact le_antisymm ((dist_pow_one_le (g₀ ^ j) k.natAbs).trans (by rw [hgj_dist, mul_zero]))
            dist_nonneg
      have hf_hj : (j : ℝ) * α ≤ 0 := by
        calc (j : ℝ) * α
          _ ≤ f (h ^ j) := hgrowth j
          _ ≤ |f (h ^ j) - f 1| := by
            rw [f.map_basepoint, sub_zero]
            exact le_abs_self _
          _ ≤ ‖f‖ * dist (h ^ j) 1 := by
            simpa [Real.norm_eq_abs] using f.norm_sub_apply_le (h ^ j) 1
          _ = 0 := by rw [hhj_dist, mul_zero]
      have hpos : 0 < (j : ℝ) * α := mul_pos (Nat.cast_pos.mpr hj_pos) hα
      linarith

end CyclicGroups

/-! ### 2. Orbit-Cocycle Restriction to Subgroups -/

section OrbitRestriction

/-- The left-invariant pseudometric on a subgroup `H ≤ G` induced by the orbit map
`h ↦ h.1 • y` into a pseudometric `G`-space `M`. -/
@[expose, instance_reducible]
def orbitPseudoMetricSpace {G : Type*} {M : Type*} [PseudoMetricSpace M] [Group G]
    [MulAction G M] (H : Subgroup G) (y : M) : PseudoMetricSpace H :=
  PseudoMetricSpace.induced (fun h : H ↦ h.1 • y) inferInstance

/-- The distance between `h₁, h₂ : H` under `orbitPseudoMetricSpace H y` is
`dist (h₁.1 • y) (h₂.1 • y)`. -/
@[simp]
theorem orbitPseudoMetricSpace_dist {G : Type*} {M : Type*} [PseudoMetricSpace M] [Group G]
    [MulAction G M] (H : Subgroup G) (y : M) (h₁ h₂ : H) :
    @dist H (orbitPseudoMetricSpace H y).toDist h₁ h₂ = dist (h₁.1 • y) (h₂.1 • y) := rfl

/-- Left multiplication on `H` is isometric for `orbitPseudoMetricSpace H y` whenever `G` acts by
isometries on `M`. -/
theorem orbitPseudoMetricSpace_isIsometricSMul {G : Type*} {M : Type*} [PseudoMetricSpace M]
    [Group G] [MulAction G M] [IsIsometricSMul G M] (H : Subgroup G) (y : M) :
    @IsIsometricSMul (M := H) (X := H) (orbitPseudoMetricSpace H y).toPseudoEMetricSpace _ :=
  @IsIsometricSMul.mk (M := H) (X := H) (orbitPseudoMetricSpace H y).toPseudoEMetricSpace _
    fun k h₁ h₂ ↦ by
      change @edist H (orbitPseudoMetricSpace H y).toEDist (k • h₁) (k • h₂) =
        @edist H (orbitPseudoMetricSpace H y).toEDist h₁ h₂
      rw [@edist_dist H (orbitPseudoMetricSpace H y),
        @edist_dist H (orbitPseudoMetricSpace H y),
        orbitPseudoMetricSpace_dist, orbitPseudoMetricSpace_dist]
      exact congrArg ENNReal.ofReal (by
        simp only [smul_eq_mul, Subgroup.coe_mul, mul_smul, dist_smul])

/-- Restriction of `f : LipZeroMap M o ℝ` to `H` along the shifted orbit `h ↦ (g * h.1) • y`,
centered at `g • y` so that it vanishes at `1 : H`. -/
@[expose]
noncomputable def orbitCocycleMap {G : Type*} {M : Type*} [PseudoMetricSpace M] {o : M} [Group G]
    [MulAction G M] [IsIsometricSMul G M] (H : Subgroup G) (y : M) (g : G)
    (f : LipZeroMap M o ℝ) :
    @LipZeroMap H (orbitPseudoMetricSpace H y) 1 ℝ _ _ :=
  let _ : PseudoMetricSpace H := orbitPseudoMetricSpace H y
  LipZeroMap.mkOfLipschitzWith
    (fun h : H ↦ f ((g * h.1) • y) - f (g • y))
    (K := ‖f‖₊)
    (lipschitzWith_iff_dist_le_mul.mpr fun h₁ h₂ ↦ by
      rw [Real.dist_eq, sub_sub_sub_cancel_right, ← Real.norm_eq_abs, coe_nnNorm]
      calc ‖f ((g * h₁.1) • y) - f ((g * h₂.1) • y)‖
        _ ≤ ‖f‖ * dist ((g * h₁.1) • y) ((g * h₂.1) • y) := f.norm_sub_apply_le _ _
        _ = ‖f‖ * dist (g • (h₁.1 • y)) (g • (h₂.1 • y)) := by simp only [mul_smul]
        _ = ‖f‖ * dist (h₁.1 • y) (h₂.1 • y) := by rw [dist_smul])
    (by simp)

/-- Pointwise evaluation of `orbitCocycleMap H y g f`. -/
@[simp]
theorem orbitCocycleMap_apply {G : Type*} {M : Type*} [PseudoMetricSpace M] {o : M} [Group G]
    [MulAction G M] [IsIsometricSMul G M] (H : Subgroup G) (y : M) (g : G)
    (f : LipZeroMap M o ℝ) (h : H) :
    orbitCocycleMap H y g f h = f ((g * h.1) • y) - f (g • y) := rfl

/-- The Lipschitz seminorm of `orbitCocycleMap H y g f` is at most `‖f‖`. -/
theorem norm_orbitCocycleMap_le {G : Type*} {M : Type*} [PseudoMetricSpace M] {o : M}
    [Group G] [MulAction G M] [IsIsometricSMul G M] (H : Subgroup G) (y : M) (g : G)
    (f : LipZeroMap M o ℝ) :
    @norm (@LipZeroMap H (orbitPseudoMetricSpace H y) 1 ℝ _ _)
      (@LipZeroMap.instNormedAddCommGroup H (orbitPseudoMetricSpace H y) 1 ℝ _ _).toNorm
      (orbitCocycleMap H y g f) ≤ ‖f‖ := by
  let _ : PseudoMetricSpace H := orbitPseudoMetricSpace H y
  refine (LipZeroMap.norm_le_iff (norm_nonneg f)).mpr fun h₁ h₂ ↦ ?_
  simp only [orbitCocycleMap_apply, sub_sub_sub_cancel_right, orbitPseudoMetricSpace_dist]
  calc ‖f ((g * h₁.1) • y) - f ((g * h₂.1) • y)‖
    _ ≤ ‖f‖ * dist ((g * h₁.1) • y) ((g * h₂.1) • y) := f.norm_sub_apply_le _ _
    _ = ‖f‖ * dist (g • (h₁.1 • y)) (g • (h₂.1 • y)) := by simp only [mul_smul]
    _ = ‖f‖ * dist (h₁.1 • y) (h₂.1 • y) := by rw [dist_smul]

/-- If `f : LipZeroMap M o ℝ` is `δ`-almost-invariant under `G`, then `orbitCocycleMap H y g f`
is `δ`-almost-invariant under `H` equipped with `orbitPseudoMetricSpace H y`. -/
theorem isAlmostInvariant_orbitCocycleMap {G : Type*} {M : Type*} [PseudoMetricSpace M]
    {o : M} [Group G] [MulAction G M] [IsIsometricSMul G M] (H : Subgroup G) (y : M) (g : G)
    {δ : ℝ} {f : LipZeroMap M o ℝ} (hf : IsAlmostInvariant G δ f) :
    @IsAlmostInvariant H (M := H) (orbitPseudoMetricSpace H y) 1 ℝ _ _ _ _
      (orbitPseudoMetricSpace_isIsometricSMul H y) δ (orbitCocycleMap H y g f) := by
  let _ : PseudoMetricSpace H := orbitPseudoMetricSpace H y
  let _ : IsIsometricSMul H H := orbitPseudoMetricSpace_isIsometricSMul H y
  refine (isAlmostInvariant_iff_forall_abs_smul_sub_sub_le hf.nonneg).mpr fun k h₁ h₂ ↦ ?_
  simp only [orbitCocycleMap_apply, orbitPseudoMetricSpace_dist, sub_sub_sub_cancel_right]
  have h1 : (g * (k • h₁).1) • y = (g * k.1 * g⁻¹) • ((g * h₁.1) • y) := by
    simp only [smul_eq_mul, Subgroup.coe_mul, mul_smul, inv_smul_smul]
  have h2 : (g * (k • h₂).1) • y = (g * k.1 * g⁻¹) • ((g * h₂.1) • y) := by
    simp only [smul_eq_mul, Subgroup.coe_mul, mul_smul, inv_smul_smul]
  rw [h1, h2]
  calc |(f ((g * k.1 * g⁻¹) • ((g * h₁.1) • y)) - f ((g * h₁.1) • y)) -
        (f ((g * k.1 * g⁻¹) • ((g * h₂.1) • y)) - f ((g * h₂.1) • y))|
    _ ≤ δ * dist ((g * h₁.1) • y) ((g * h₂.1) • y) :=
      hf.abs_smul_sub_sub_le (g * k.1 * g⁻¹) ((g * h₁.1) • y) ((g * h₂.1) • y)
    _ = δ * dist (g • (h₁.1 • y)) (g • (h₂.1 • y)) := by simp only [mul_smul]
    _ = δ * dist (h₁.1 • y) (h₂.1 • y) := by rw [dist_smul]

end OrbitRestriction

/-! ### 3. Groups with No Cyclic Subgroup Bi-Lipschitz Equivalent to `ℤ` -/

section BadGroups

/-- If `G` is a group equipped with a left-invariant pseudometric such that no cyclic subgroup
`Subgroup.zpowers g` is bi-Lipschitz equivalent to `(ℤ, |·|)`, then every `δ`-almost-invariant
`f : LipZeroMap G 1 ℝ` satisfies `‖f‖ ≤ δ`. -/
theorem norm_le_of_forall_zpowers_not_areBiLipschitzEquiv_int {G : Type*} [Group G]
    [PseudoMetricSpace G] [IsIsometricSMul G G]
    (hG : ∀ g : G, ¬ AreBiLipschitzEquiv (Subgroup.zpowers g) ℤ)
    {δ : ℝ} (hδ : 0 < δ) {f : LipZeroMap G 1 ℝ} (hf : IsAlmostInvariant G δ f) :
    ‖f‖ ≤ δ := by
  refine (LipZeroMap.norm_le_iff hδ.le).mpr fun g h ↦ ?_
  set H : Subgroup G := Subgroup.zpowers (g⁻¹ * h)
  let _ : IsIsometricSMul H H :=
    ⟨fun k k₁ k₂ ↦ by
      simp only [edist_dist, Subtype.dist_eq, smul_eq_mul, Subgroup.coe_mul]
      exact congrArg ENNReal.ofReal (dist_smul k.1 k₁.1 k₂.1)⟩
  let f' : LipZeroMap H 1 ℝ :=
    LipZeroMap.mkOfLipschitzWith
      (fun k : H ↦ f (g * k.1) - f g)
      (K := ‖f‖₊)
      (lipschitzWith_iff_dist_le_mul.mpr fun k₁ k₂ ↦ by
        rw [Real.dist_eq, sub_sub_sub_cancel_right, ← Real.norm_eq_abs, coe_nnNorm]
        calc ‖f (g * k₁.1) - f (g * k₂.1)‖
          _ ≤ ‖f‖ * dist (g * k₁.1) (g * k₂.1) := f.norm_sub_apply_le _ _
          _ = ‖f‖ * dist k₁ k₂ := congrArg (‖f‖ * ·) (dist_smul g k₁.1 k₂.1))
      (by simp)
  have hf'_inv : IsAlmostInvariant H δ f' := by
    refine (isAlmostInvariant_iff_forall_abs_smul_sub_sub_le hδ.le).mpr fun k k₁ k₂ ↦ ?_
    change |(f (g * (k * k₁).1) - f g - (f (g * k₁.1) - f g)) -
      (f (g * (k * k₂).1) - f g - (f (g * k₂.1) - f g))| ≤ δ * dist k₁ k₂
    simp only [sub_sub_sub_cancel_right]
    have h1 : g * (k * k₁).1 = (g * k.1 * g⁻¹) • (g * k₁.1) := by
      simp only [smul_eq_mul, Subgroup.coe_mul, mul_assoc, inv_mul_cancel_left]
    have h2 : g * (k * k₂).1 = (g * k.1 * g⁻¹) • (g * k₂.1) := by
      simp only [smul_eq_mul, Subgroup.coe_mul, mul_assoc, inv_mul_cancel_left]
    rw [h1, h2]
    calc |(f ((g * k.1 * g⁻¹) • (g * k₁.1)) - f (g * k₁.1)) -
          (f ((g * k.1 * g⁻¹) • (g * k₂.1)) - f (g * k₂.1))|
      _ ≤ δ * dist (g * k₁.1) (g * k₂.1) :=
        hf.abs_smul_sub_sub_le (g * k.1 * g⁻¹) (g * k₁.1) (g * k₂.1)
      _ = δ * dist k₁ k₂ := congrArg (δ * ·) (dist_smul g k₁.1 k₂.1)
  have hnorm_f' : ‖f'‖ ≤ δ :=
    norm_le_of_isCyclic_of_not_areBiLipschitzEquiv_int (hG (g⁻¹ * h)) hδ hf'_inv
  let z : H := ⟨g⁻¹ * h, Subgroup.mem_zpowers (g⁻¹ * h)⟩
  have hfz : f' 1 - f' z = f g - f h := by
    change (f (g * 1) - f g) - (f (g * (g⁻¹ * h)) - f g) = f g - f h
    simp only [mul_one, mul_inv_cancel_left]
    ring
  have hdz1 : dist (1 : H) z = dist g h := by
    change dist (1 : G) (g⁻¹ * h) = dist g h
    have hl := dist_smul g (1 : G) (g⁻¹ * h)
    simpa [smul_eq_mul, mul_one, mul_inv_cancel_left] using hl.symm
  calc ‖f g - f h‖
    _ = ‖f' 1 - f' z‖ := by rw [hfz]
    _ ≤ ‖f'‖ * dist (1 : H) z := f'.norm_sub_apply_le 1 z
    _ ≤ δ * dist g h := by
      rw [hdz1]
      exact mul_le_mul_of_nonneg_right hnorm_f' dist_nonneg

end BadGroups

/-! ### 4. Isometric Actions with Contracting Cyclic Orbits -/

section ContractingOrbits

/-- If the two-sided cyclic orbit `Set.range (fun n : ℤ ↦ (g ^ n) • y)` in a metric space `M` is
not bi-Lipschitz equivalent to `ℤ`, then `Subgroup.zpowers g` equipped with
`orbitPseudoMetricSpace (Subgroup.zpowers g) y` is not bi-Lipschitz equivalent to `ℤ`. -/
theorem not_areBiLipschitzEquiv_zpowers_orbit_int {G : Type*} {M : Type*} [MetricSpace M]
    [Group G] [MulAction G M] (g : G) (y : M)
    (horb : ¬ AreBiLipschitzEquiv (Set.range fun n : ℤ ↦ (g ^ n) • y) ℤ) :
    ¬ @AreBiLipschitzEquiv (Subgroup.zpowers g) ℤ
      (orbitPseudoMetricSpace (Subgroup.zpowers g) y) _ := by
  let _ : PseudoMetricSpace (Subgroup.zpowers g) :=
    orbitPseudoMetricSpace (Subgroup.zpowers g) y
  intro hbi
  have hinj : Function.Injective
      (fun a : Subgroup.zpowers g ↦
        (⟨a.1 • y, by
          obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp a.2
          exact ⟨n, hn ▸ rfl⟩⟩ :
          Set.range fun n : ℤ ↦ (g ^ n) • y)) := by
    intro a b hab
    have hd : dist a b = 0 := by
      rw [orbitPseudoMetricSpace_dist]
      exact dist_eq_zero.mpr (Subtype.ext_iff.mp hab)
    exact hbi.eq_of_dist_eq_zero a b hd
  have hsurj : Function.Surjective
      (fun a : Subgroup.zpowers g ↦
        (⟨a.1 • y, by
          obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp a.2
          exact ⟨n, hn ▸ rfl⟩⟩ :
          Set.range fun n : ℤ ↦ (g ^ n) • y)) := by
    rintro ⟨_, ⟨n, rfl⟩⟩
    exact ⟨⟨g ^ n, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩⟩, rfl⟩
  let e : Subgroup.zpowers g ≃ Set.range (fun n : ℤ ↦ (g ^ n) • y) :=
    Equiv.ofBijective _ ⟨hinj, hsurj⟩
  have hisom : Isometry e := Isometry.of_dist_eq fun a b ↦ rfl
  let eIso : Subgroup.zpowers g ≃ᵢ Set.range (fun n : ℤ ↦ (g ^ n) • y) :=
    { toEquiv := e, isometry_toFun := hisom }
  exact horb ((AreBiLipschitzEquiv.ofIsometryEquiv eIso).symm.trans hbi)

/-- Infimum distance `inf { dist u v | u ∈ s, v ∈ t }` between two subsets `s, t : Set M`. -/
@[expose]
noncomputable def setInfDist {M : Type*} [PseudoMetricSpace M] (s t : Set M) : ℝ :=
  sInf {r : ℝ | ∃ u ∈ s, ∃ v ∈ t, r = dist u v}

/-- Definitional unfolding of `setInfDist`. -/
theorem setInfDist_def {M : Type*} [PseudoMetricSpace M] (s t : Set M) :
    setInfDist s t = sInf {r : ℝ | ∃ u ∈ s, ∃ v ∈ t, r = dist u v} := rfl

/-- `setInfDist s t` is always nonnegative. -/
theorem setInfDist_nonneg {M : Type*} [PseudoMetricSpace M] (s t : Set M) :
    0 ≤ setInfDist s t := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨u, _, v, _, rfl⟩
  exact dist_nonneg

/-- `setInfDist s t` is bounded above by `dist u v` for any `u ∈ s` and `v ∈ t`. -/
theorem setInfDist_le_dist {M : Type*} [PseudoMetricSpace M] {s t : Set M} {u v : M}
    (hu : u ∈ s) (hv : v ∈ t) : setInfDist s t ≤ dist u v := by
  refine csInf_le ⟨0, ?_⟩ ⟨u, hu, v, hv, rfl⟩
  rintro _ ⟨u', _, v', _, rfl⟩
  exact dist_nonneg

/-- Taking closures of both sets leaves `setInfDist` unchanged. -/
theorem setInfDist_closure {M : Type*} [PseudoMetricSpace M] (s t : Set M) :
    setInfDist (closure s) (closure t) = setInfDist s t := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [setInfDist]
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp [setInfDist]
  apply le_antisymm
  · obtain ⟨u, hu⟩ := hs
    obtain ⟨v, hv⟩ := ht
    refine le_csInf ⟨dist u v, u, hu, v, hv, rfl⟩ ?_
    rintro _ ⟨u', hu', v', hv', rfl⟩
    exact setInfDist_le_dist (subset_closure hu') (subset_closure hv')
  · obtain ⟨u, hu⟩ := hs
    obtain ⟨v, hv⟩ := ht
    refine le_csInf ⟨dist u v, u, subset_closure hu, v, subset_closure hv, rfl⟩ ?_
    rintro _ ⟨u', hu', v', hv', rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨u₀, hu₀, hdu⟩ := Metric.mem_closure_iff.mp hu' (ε / 2) (half_pos hε)
    obtain ⟨v₀, hv₀, hdv⟩ := Metric.mem_closure_iff.mp hv' (ε / 2) (half_pos hε)
    calc setInfDist s t
      _ ≤ dist u₀ v₀ := setInfDist_le_dist hu₀ hv₀
      _ ≤ dist u₀ u' + dist u' v' + dist v' v₀ := dist_triangle4 u₀ u' v' v₀
      _ = dist u' u₀ + dist u' v' + dist v' v₀ := by rw [dist_comm u₀ u']
      _ ≤ ε / 2 + dist u' v' + ε / 2 := by linarith
      _ = dist u' v' + ε := by ring

private lemma mem_closure_orbit_symm {G : Type*} {M : Type*} [PseudoMetricSpace M]
    [Group G] [MulAction G M] [IsIsometricSMul G M] {x y : M}
    (hy : y ∈ closure (MulAction.orbit G x)) : x ∈ closure (MulAction.orbit G y) := by
  rw [Metric.mem_closure_iff] at hy ⊢
  intro ε hε
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := hy ε hε
  refine ⟨g⁻¹ • y, ⟨g⁻¹, rfl⟩, ?_⟩
  rw [dist_comm] at hg
  simpa [smul_smul] using (dist_smul g⁻¹ (g • x) y).trans_lt hg

private lemma smul_mem_closure_orbit {G : Type*} {M : Type*} [PseudoMetricSpace M]
    [Group G] [MulAction G M] [IsIsometricSMul G M] {x y : M}
    (hy : y ∈ closure (MulAction.orbit G x)) (g : G) :
    g • y ∈ closure (MulAction.orbit G x) := by
  rw [Metric.mem_closure_iff] at hy ⊢
  intro ε hε
  obtain ⟨_, ⟨h, rfl⟩, hh⟩ := hy ε hε
  refine ⟨(g * h) • x, ⟨g * h, rfl⟩, ?_⟩
  rw [mul_smul]
  simpa [dist_comm] using (dist_smul g y (h • x)).trans_lt hh

private lemma closure_orbit_subset_of_mem {G : Type*} {M : Type*} [PseudoMetricSpace M]
    [Group G] [MulAction G M] [IsIsometricSMul G M] {x y : M}
    (hy : y ∈ closure (MulAction.orbit G x)) :
    closure (MulAction.orbit G y) ⊆ closure (MulAction.orbit G x) := by
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨g, rfl⟩
  exact smul_mem_closure_orbit hy g

private lemma closure_orbit_eq_of_mem {G : Type*} {M : Type*} [PseudoMetricSpace M]
    [Group G] [MulAction G M] [IsIsometricSMul G M] {x₁ x₂ y : M}
    (hy₁ : y ∈ closure (MulAction.orbit G x₁))
    (hy₂ : y ∈ closure (MulAction.orbit G x₂)) :
    closure (MulAction.orbit G x₁) = closure (MulAction.orbit G x₂) := by
  apply le_antisymm
  · exact (closure_orbit_subset_of_mem (mem_closure_orbit_symm hy₁)).trans
      (closure_orbit_subset_of_mem hy₂)
  · exact (closure_orbit_subset_of_mem (mem_closure_orbit_symm hy₂)).trans
      (closure_orbit_subset_of_mem hy₁)

private lemma not_areBiLipschitzEquiv_zpowers_top_orbit_int {G : Type*} {M : Type*} [MetricSpace M]
    [Group G] [MulAction G M] (y : M)
    (horb : ∀ (g : G) (x : M), ¬ AreBiLipschitzEquiv (Set.range fun n : ℤ ↦ (g ^ n) • x) ℤ)
    (k : (⊤ : Subgroup G)) :
    ¬ @AreBiLipschitzEquiv (Subgroup.zpowers k) ℤ
      (@Subtype.pseudoMetricSpace (⊤ : Subgroup G) (orbitPseudoMetricSpace (⊤ : Subgroup G) y) _)
      _ := by
  let _ : PseudoMetricSpace (⊤ : Subgroup G) := orbitPseudoMetricSpace (⊤ : Subgroup G) y
  let _ : PseudoMetricSpace (Subgroup.zpowers k.1) :=
    orbitPseudoMetricSpace (Subgroup.zpowers k.1) y
  have h1 : ¬ AreBiLipschitzEquiv (Subgroup.zpowers k.1) ℤ :=
    not_areBiLipschitzEquiv_zpowers_orbit_int k.1 y (horb k.1 y)
  let e : Subgroup.zpowers k ≃ Subgroup.zpowers k.1 :=
    { toFun := fun a ↦ ⟨a.1.1, by
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp a.2
        exact Subgroup.mem_zpowers_iff.mpr ⟨n, congrArg Subtype.val hn⟩⟩
      invFun := fun a ↦ ⟨⟨a.1, trivial⟩, by
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp a.2
        exact Subgroup.mem_zpowers_iff.mpr ⟨n, Subtype.ext hn⟩⟩
      left_inv := fun a ↦ by ext; rfl
      right_inv := fun a ↦ by ext; rfl }
  have hisom : Isometry e := Isometry.of_dist_eq fun a b ↦ rfl
  let eIso : Subgroup.zpowers k ≃ᵢ Subgroup.zpowers k.1 :=
    { toEquiv := e, isometry_toFun := hisom }
  intro hbi
  exact h1 ((AreBiLipschitzEquiv.ofIsometryEquiv eIso).symm.trans hbi)

/-- If `G` acts by isometries on a pointed metric space `(M, o)` such that no two-sided cyclic
orbit `ℤ → M`, `n ↦ (g ^ n) • x`, is bi-Lipschitz equivalent to `ℤ`, and `D ⊆ M` is a
basepoint-containing cross-section of orbit closures satisfying
`dist x y ≤ α * setInfDist (closure (G • x)) (closure (G • y))` for `1 ≤ α`, then every
`δ`-almost-invariant `f : LipZeroMap M o ℝ` can be approximated within `(2 * α + 1) * δ` by a
`G`-invariant `fBar : LipZeroMap M o ℝ`. -/
theorem exists_isInvariant_norm_sub_le_of_closure_orbit {G : Type*} {M : Type*} [MetricSpace M]
    {o : M} [Group G] [MulAction G M] [IsIsometricSMul G M]
    (horb : ∀ (g : G) (x : M), ¬ AreBiLipschitzEquiv (Set.range fun n : ℤ ↦ (g ^ n) • x) ℤ)
    {α : ℝ} {D : Set M} (hα : 1 ≤ α) (hoD : o ∈ D)
    (hdisj : ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
      closure (MulAction.orbit G x) ≠ closure (MulAction.orbit G y))
    (hcov : (⋃ x ∈ D, closure (MulAction.orbit G x)) = Set.univ)
    (hsepD : ∀ x ∈ D, ∀ y ∈ D,
      dist x y ≤ α * setInfDist (closure (MulAction.orbit G x)) (closure (MulAction.orbit G y)))
    {δ : ℝ} (hδ : 0 < δ) {f : LipZeroMap M o ℝ} (hf : IsAlmostInvariant G δ f) :
    ∃ fBar : LipZeroMap M o ℝ, IsInvariant G fBar ∧ ‖f - fBar‖ ≤ (2 * α + 1) * δ := by
  have hex_rep : ∀ y : M, ∃ x ∈ D, y ∈ closure (MulAction.orbit G x) := by
    intro y
    have hy : y ∈ ⋃ x ∈ D, closure (MulAction.orbit G x) := by rw [hcov]; exact Set.mem_univ y
    simpa only [Set.mem_iUnion, exists_prop] using hy
  let rep : M → M := fun y ↦ Classical.choose (hex_rep y)
  have hrep_D : ∀ y : M, rep y ∈ D := fun y ↦ (Classical.choose_spec (hex_rep y)).1
  have hrep_mem : ∀ y : M, y ∈ closure (MulAction.orbit G (rep y)) :=
    fun y ↦ (Classical.choose_spec (hex_rep y)).2
  have hrep_eq : ∀ {y x : M}, x ∈ D → y ∈ closure (MulAction.orbit G x) → rep y = x := by
    intro y x hxD hyx
    by_contra hne
    exact hdisj (rep y) (hrep_D y) x hxD hne (closure_orbit_eq_of_mem (hrep_mem y) hyx)
  have hrep_o : rep o = o :=
    hrep_eq hoD (subset_closure (MulAction.mem_orbit_self o))
  have hrep_smul : ∀ (g : G) (y : M), rep (g • y) = rep y := by
    intro g y
    exact hrep_eq (hrep_D y) (smul_mem_closure_orbit (hrep_mem y) g)
  have hα_nn : 0 ≤ α := by linarith
  let fBar : LipZeroMap M o ℝ :=
    LipZeroMap.mkOfLipschitzWith
      (fun y : M ↦ f (rep y))
      (K := Real.toNNReal α * ‖f‖₊)
      (lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
        rw [Real.dist_eq, ← Real.norm_eq_abs, NNReal.coe_mul,
          Real.coe_toNNReal α hα_nn, coe_nnNorm]
        have hinf : setInfDist (closure (MulAction.orbit G (rep u)))
            (closure (MulAction.orbit G (rep v))) ≤ dist u v :=
          setInfDist_le_dist (hrep_mem u) (hrep_mem v)
        have hdrep : dist (rep u) (rep v) ≤ α * dist u v :=
          (hsepD (rep u) (hrep_D u) (rep v) (hrep_D v)).trans
            (mul_le_mul_of_nonneg_left hinf hα_nn)
        calc ‖f (rep u) - f (rep v)‖
          _ ≤ ‖f‖ * dist (rep u) (rep v) := f.norm_sub_apply_le _ _
          _ ≤ ‖f‖ * (α * dist u v) := mul_le_mul_of_nonneg_left hdrep (norm_nonneg f)
          _ = α * ‖f‖ * dist u v := by ring)
      (by simp [hrep_o, f.map_basepoint])
  have hfBar_inv : IsInvariant G fBar :=
    isInvariant_of_forall_apply_smul fun g y ↦ by
      change f (rep (g • y)) = f (rep y)
      rw [hrep_smul]
  have horbit_bound : ∀ (g h : G) (x y : M), x ∈ D → y ∈ D →
      |(f - fBar) (g • x) - (f - fBar) (h • y)| ≤
        (2 * α + 1) * δ * dist (g • x) (h • y) := by
    intro g h x y hxD hyD
    have hfgx : (f - fBar) (g • x) = f (g • x) - f x := by
      rw [LipZeroMap.sub_apply]
      change f (g • x) - f (rep (g • x)) = f (g • x) - f x
      rw [hrep_eq hxD (subset_closure ⟨g, rfl⟩)]
    have hfhy : (f - fBar) (h • y) = f (h • y) - f y := by
      rw [LipZeroMap.sub_apply]
      change f (h • y) - f (rep (h • y)) = f (h • y) - f y
      rw [hrep_eq hyD (subset_closure ⟨h, rfl⟩)]
    rw [hfgx, hfhy]
    have hterm1 : |(f (g • x) - f x) - (f (g • y) - f y)| ≤ δ * dist x y :=
      hf.abs_smul_sub_sub_le g x y
    have hterm2 : |f (g • y) - f (h • y)| ≤ δ * dist (g • y) (h • y) := by
      let _ : PseudoMetricSpace (⊤ : Subgroup G) := orbitPseudoMetricSpace (⊤ : Subgroup G) y
      let _ : IsIsometricSMul (⊤ : Subgroup G) (⊤ : Subgroup G) :=
        orbitPseudoMetricSpace_isIsometricSMul (⊤ : Subgroup G) y
      have htop_inv : IsAlmostInvariant (⊤ : Subgroup G) δ
          (orbitCocycleMap (⊤ : Subgroup G) y (1 : G) f) :=
        isAlmostInvariant_orbitCocycleMap (⊤ : Subgroup G) y (1 : G) hf
      have htop_norm : ‖orbitCocycleMap (⊤ : Subgroup G) y (1 : G) f‖ ≤ δ :=
        norm_le_of_forall_zpowers_not_areBiLipschitzEquiv_int
          (not_areBiLipschitzEquiv_zpowers_top_orbit_int y horb) hδ htop_inv
      have hdiff :=
        (orbitCocycleMap (⊤ : Subgroup G) y (1 : G) f).norm_sub_apply_le ⟨g, trivial⟩ ⟨h, trivial⟩
      simp only [orbitCocycleMap_apply, one_mul, sub_sub_sub_cancel_right, Real.norm_eq_abs,
        orbitPseudoMetricSpace_dist] at hdiff
      exact hdiff.trans (mul_le_mul_of_nonneg_right htop_norm dist_nonneg)
    have hdxy : dist x y ≤ α * dist (g • x) (h • y) :=
      (hsepD x hxD y hyD).trans (mul_le_mul_of_nonneg_left
        (setInfDist_le_dist (subset_closure ⟨g, rfl⟩) (subset_closure ⟨h, rfl⟩)) hα_nn)
    have hdgyhy : dist (g • y) (h • y) ≤ (α + 1) * dist (g • x) (h • y) := by
      calc dist (g • y) (h • y)
        _ ≤ dist (g • y) (g • x) + dist (g • x) (h • y) := dist_triangle _ _ _
        _ = dist x y + dist (g • x) (h • y) := by rw [dist_smul, dist_comm y x]
        _ ≤ α * dist (g • x) (h • y) + dist (g • x) (h • y) := by linarith
        _ = (α + 1) * dist (g • x) (h • y) := by ring
    calc |(f (g • x) - f x) - (f (h • y) - f y)|
      _ = |((f (g • x) - f x) - (f (g • y) - f y)) + (f (g • y) - f (h • y))| := by
        congr 1; ring
      _ ≤ |(f (g • x) - f x) - (f (g • y) - f y)| + |f (g • y) - f (h • y)| := abs_add_le _ _
      _ ≤ δ * dist x y + δ * dist (g • y) (h • y) := add_le_add hterm1 hterm2
      _ ≤ δ * (α * dist (g • x) (h • y)) + δ * ((α + 1) * dist (g • x) (h • y)) :=
        add_le_add (mul_le_mul_of_nonneg_left hdxy hδ.le)
          (mul_le_mul_of_nonneg_left hdgyhy hδ.le)
      _ = (2 * α + 1) * δ * dist (g • x) (h • y) := by ring
  refine ⟨fBar, hfBar_inv, (LipZeroMap.norm_le_iff (by positivity)).mpr fun u v ↦ ?_⟩
  rw [Real.norm_eq_abs]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set C : ℝ := ‖f - fBar‖ + (2 * α + 1) * δ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  set η : ℝ := ε / (2 * C)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := Metric.mem_closure_iff.mp (hrep_mem u) η hη
  obtain ⟨_, ⟨h, rfl⟩, hh⟩ := Metric.mem_closure_iff.mp (hrep_mem v) η hη
  have h1 : |(f - fBar) u - (f - fBar) (g • rep u)| ≤ ‖f - fBar‖ * η := by
    calc |(f - fBar) u - (f - fBar) (g • rep u)|
      _ ≤ ‖f - fBar‖ * dist u (g • rep u) := by
        simpa [Real.norm_eq_abs] using (f - fBar).norm_sub_apply_le u (g • rep u)
      _ ≤ ‖f - fBar‖ * η := mul_le_mul_of_nonneg_left hg.le (norm_nonneg _)
  have h2 : |(f - fBar) (h • rep v) - (f - fBar) v| ≤ ‖f - fBar‖ * η := by
    calc |(f - fBar) (h • rep v) - (f - fBar) v|
      _ ≤ ‖f - fBar‖ * dist (h • rep v) v := by
        simpa [Real.norm_eq_abs] using (f - fBar).norm_sub_apply_le (h • rep v) v
      _ = ‖f - fBar‖ * dist v (h • rep v) := by rw [dist_comm]
      _ ≤ ‖f - fBar‖ * η := mul_le_mul_of_nonneg_left hh.le (norm_nonneg _)
  have h3 : |(f - fBar) (g • rep u) - (f - fBar) (h • rep v)| ≤
      (2 * α + 1) * δ * dist (g • rep u) (h • rep v) :=
    horbit_bound g h (rep u) (rep v) (hrep_D u) (hrep_D v)
  have hd_tri : dist (g • rep u) (h • rep v) ≤ dist u v + 2 * η := by
    calc dist (g • rep u) (h • rep v)
      _ ≤ dist (g • rep u) u + dist u v + dist v (h • rep v) :=
        dist_triangle4 (g • rep u) u v (h • rep v)
      _ = dist u (g • rep u) + dist u v + dist v (h • rep v) := by rw [dist_comm]
      _ ≤ η + dist u v + η := by linarith
      _ = dist u v + 2 * η := by ring
  have hCη : 2 * (‖f - fBar‖ + (2 * α + 1) * δ) * η ≤ ε := by
    have hle : ‖f - fBar‖ + (2 * α + 1) * δ ≤ C := by dsimp [C]; linarith
    calc 2 * (‖f - fBar‖ + (2 * α + 1) * δ) * η
      _ ≤ (2 * C) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
      _ = ε := mul_div_cancel₀ ε (by positivity)
  calc |(f - fBar) u - (f - fBar) v|
    _ ≤ |(f - fBar) u - (f - fBar) (g • rep u)| +
        |(f - fBar) (g • rep u) - (f - fBar) (h • rep v)| +
        |(f - fBar) (h • rep v) - (f - fBar) v| :=
      dist_triangle4 ((f - fBar) u) ((f - fBar) (g • rep u)) ((f - fBar) (h • rep v))
        ((f - fBar) v)
    _ ≤ ‖f - fBar‖ * η + (2 * α + 1) * δ * dist (g • rep u) (h • rep v) +
        ‖f - fBar‖ * η := by linarith
    _ ≤ ‖f - fBar‖ * η + (2 * α + 1) * δ * (dist u v + 2 * η) + ‖f - fBar‖ * η := by
      gcongr
    _ = (2 * α + 1) * δ * dist u v + 2 * (‖f - fBar‖ + (2 * α + 1) * δ) * η := by ring
    _ ≤ (2 * α + 1) * δ * dist u v + ε := by linarith

/-- Fundamental-domain variant: if `D ⊆ M` is an exact fundamental domain (`o ∈ D`, disjoint
orbits `MulAction.orbit G x ≠ MulAction.orbit G y` for distinct `x, y ∈ D`, and
`⋃ x ∈ D, MulAction.orbit G x = Set.univ`) satisfying
`dist x y ≤ α * setInfDist (MulAction.orbit G x) (MulAction.orbit G y)` for `1 ≤ α`, and no
two-sided cyclic orbit is bi-Lipschitz equivalent to `ℤ`, then every `δ`-almost-invariant
`f : LipZeroMap M o ℝ` lies within `(2 * α + 1) * δ` of a `G`-invariant
`fBar : LipZeroMap M o ℝ`. -/
theorem exists_isInvariant_norm_sub_le_of_fundamentalDomain {G : Type*} {M : Type*}
    [MetricSpace M] {o : M} [Group G] [MulAction G M] [IsIsometricSMul G M]
    (horb : ∀ (g : G) (x : M), ¬ AreBiLipschitzEquiv (Set.range fun n : ℤ ↦ (g ^ n) • x) ℤ)
    {α : ℝ} {D : Set M} (hα : 1 ≤ α) (hoD : o ∈ D)
    (hcov : (⋃ x ∈ D, MulAction.orbit G x) = Set.univ)
    (hsepD : ∀ x ∈ D, ∀ y ∈ D,
      dist x y ≤ α * setInfDist (MulAction.orbit G x) (MulAction.orbit G y))
    {δ : ℝ} (hδ : 0 < δ) {f : LipZeroMap M o ℝ} (hf : IsAlmostInvariant G δ f) :
    ∃ fBar : LipZeroMap M o ℝ, IsInvariant G fBar ∧ ‖f - fBar‖ ≤ (2 * α + 1) * δ := by
  have hα_nn : 0 ≤ α := by linarith
  have hsep_cl : ∀ x ∈ D, ∀ y ∈ D,
      dist x y ≤
        α * setInfDist (closure (MulAction.orbit G x)) (closure (MulAction.orbit G y)) :=
    fun x hx y hy ↦ by rw [setInfDist_closure]; exact hsepD x hx y hy
  have hdisj_cl : ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
      closure (MulAction.orbit G x) ≠ closure (MulAction.orbit G y) := by
    intro x hx y hy hne heq
    have hinf0 :
        setInfDist (closure (MulAction.orbit G x)) (closure (MulAction.orbit G y)) = 0 := by
      refine le_antisymm ?_ (setInfDist_nonneg _ _)
      have hmem_y : x ∈ closure (MulAction.orbit G y) :=
        heq ▸ subset_closure (MulAction.mem_orbit_self x)
      simpa using setInfDist_le_dist (subset_closure (MulAction.mem_orbit_self x)) hmem_y
    have hd0 : dist x y = 0 :=
      le_antisymm ((hsep_cl x hx y hy).trans (by rw [hinf0, mul_zero])) dist_nonneg
    exact hne (dist_eq_zero.mp hd0)
  have hcov_cl : (⋃ x ∈ D, closure (MulAction.orbit G x)) = Set.univ := by
    refine Set.eq_univ_of_subset ?_ hcov
    exact Set.iUnion₂_mono fun x _ ↦ subset_closure
  exact exists_isInvariant_norm_sub_le_of_closure_orbit horb hα hoD hdisj_cl hcov_cl hsep_cl hδ hf

end ContractingOrbits

end Papers.arxiv_2506_06770
