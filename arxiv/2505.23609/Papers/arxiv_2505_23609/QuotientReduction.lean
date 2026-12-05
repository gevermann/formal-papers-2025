module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armando Bellante, Martin Plávala,
   Alessandro Luongo, "The Generalized Skew Spectrum of Graphs", arXiv:2505.23609 (v1),
   https://arxiv.org/abs/2505.23609. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.RepresentationTheory.Symmetric.SubgroupFourierSparsity
public import Papers.arxiv_2505_23609.Defs

/-!
# Active-Subset, Quotient, and Seven-Double-Coset Reductions

Formalizes Section 4.1 (`paper.tex:509–540`) active-subset and quotient reduction theorems for
`kSpectrum` and `reducedKSpectrum`, together with two-sided $(H, H)$-coset covariance and the
exact seven-double-coset reduction at $k = 3$ on $S_n$ ($n \ge 4$), proved under standard Lean
axioms.
-/

public section
open scoped BigOperators InnerProductSpace
namespace Papers.arxiv_2505_23609
open Equiv (Perm)
open Representation

/-! ### Shared Congruence Helpers and Quotient Reduction -/
section QuotientAndDoubleCosetReduction

/-- Congruence lemma for `kSpectrumRFactor` when two `kSpectrumRFun` functions agree pointwise. -/
theorem kSpectrumRFactor_congr_rfun {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] {k₁ k₂ d : ℕ} (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂)
    (f : G → Fin d → ℂ) (G₁ : Fin (k₁ - 2) → G) (G₂ : Fin (k₂ - 2) → G)
    (I₁ : Fin k₁ → Fin d) (I₂ : Fin k₂ → Fin d)
    (hr : ∀ g : G,
      kSpectrumRFun k₁ d hk₁ f G₁ (fun l ↦ I₁ ⟨l.1, by omega⟩) g =
      kSpectrumRFun k₂ d hk₂ f G₂ (fun l ↦ I₂ ⟨l.1, by omega⟩) g)
    (ρ : Representation ℂ G V) :
    kSpectrumRFactor k₁ d hk₁ f G₁ (fun l ↦ I₁ ⟨l.1, by omega⟩) ρ =
      kSpectrumRFactor k₂ d hk₂ f G₂ (fun l ↦ I₂ ⟨l.1, by omega⟩) ρ := by
  ext v; simp only [kSpectrumRFactor_def, normalizedFourierTransform_apply]
  exact congrArg _ (Fintype.sum_congr _ _ fun g ↦ by rw [hr g])

/-- Congruence lemma for `kSpectrum` when last orbit indices match and `kSpectrumRFun` agrees. -/
theorem kSpectrum_congr_rfun {G V : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {k₁ k₂ d : ℕ} (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂) (f : G → Fin d → ℂ)
    (G₁ : Fin (k₁ - 2) → G) (G₂ : Fin (k₂ - 2) → G)
    (I₁ : Fin k₁ → Fin d) (I₂ : Fin k₂ → Fin d)
    (hlast : I₁ ⟨k₁ - 1, by omega⟩ = I₂ ⟨k₂ - 1, by omega⟩)
    (hr : ∀ g : G,
      kSpectrumRFun k₁ d hk₁ f G₁ (fun l ↦ I₁ ⟨l.1, by omega⟩) g =
      kSpectrumRFun k₂ d hk₂ f G₂ (fun l ↦ I₂ ⟨l.1, by omega⟩) g)
    (ρ : Representation ℂ G V) :
    kSpectrum k₁ d hk₁ f G₁ ρ I₁ = kSpectrum k₂ d hk₂ f G₂ ρ I₂ := by
  have hlast' : (fun g ↦ f g (I₁ ⟨k₁ - 1, by omega⟩)) =
      fun g ↦ f g (I₂ ⟨k₂ - 1, by omega⟩) := funext fun g ↦ congrArg (f g) hlast
  rw [kSpectrum_def, kSpectrum_def, hlast',
    kSpectrumRFactor_congr_rfun hk₁ hk₂ f G₁ G₂ I₁ I₂ hr ρ]

/-- Congruence lemma for `reducedKSpectrum` when last orbit indices match and `kSpectrumRFun`
agrees. -/
theorem reducedKSpectrum_congr_rfun {G V : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {k₁ k₂ d : ℕ} (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂) (f : G → Fin d → ℂ)
    (G₁ : Fin (k₁ - 2) → G) (G₂ : Fin (k₂ - 2) → G)
    (I₁ : Fin k₁ → Fin d) (I₂ : Fin k₂ → Fin d)
    (hlast : I₁ ⟨k₁ - 1, by omega⟩ = I₂ ⟨k₂ - 1, by omega⟩)
    (hr : ∀ g : G,
      kSpectrumRFun k₁ d hk₁ f G₁ (fun l ↦ I₁ ⟨l.1, by omega⟩) g =
      kSpectrumRFun k₂ d hk₂ f G₂ (fun l ↦ I₂ ⟨l.1, by omega⟩) g)
    (ρ : Representation ℂ G V) (H : Subgroup G) [Fintype H] :
    reducedKSpectrum k₁ d hk₁ f G₁ ρ H I₁ = reducedKSpectrum k₂ d hk₂ f G₂ ρ H I₂ := by
  have hlast' : (fun g ↦ f g (I₁ ⟨k₁ - 1, by omega⟩)) =
      fun g ↦ f g (I₂ ⟨k₂ - 1, by omega⟩) := funext fun g ↦ congrArg (f g) hlast
  rw [reducedKSpectrum_def, reducedKSpectrum_def, reducedKSpectrumRFactor_def,
    reducedKSpectrumRFactor_def, hlast',
    kSpectrumRFactor_congr_rfun hk₁ hk₂ f G₁ G₂ I₁ I₂ hr ρ]

private lemma kSpectrumRFun_eq_of_quotient_eq {G : Type*} [Group G]
    (k d : ℕ) (hk : 2 ≤ k) (f : G → Fin d → ℂ) (H : Subgroup G)
    (hf : ∀ (g : G) (h : H) (i : Fin d), f (g * h.1) i = f g i)
    {Gtuple₁ Gtuple₂ : Fin (k - 2) → G}
    (hcos : ∀ l : Fin (k - 2), (Gtuple₁ l : G ⧸ H) = (Gtuple₂ l : G ⧸ H))
    (J : Fin (k - 1) → Fin d) (g : G) :
    kSpectrumRFun k d hk f Gtuple₁ J g = kSpectrumRFun k d hk f Gtuple₂ J g := by
  rw [kSpectrumRFun_apply, kSpectrumRFun_apply]; congr 1
  refine Fintype.prod_congr _ _ fun l ↦ ?_
  have hmem : (Gtuple₁ l)⁻¹ * Gtuple₂ l ∈ H :=
    QuotientGroup.leftRel_apply.mp (Quotient.exact' (hcos l))
  have hrel : Gtuple₂ l = Gtuple₁ l * (⟨(Gtuple₁ l)⁻¹ * Gtuple₂ l, hmem⟩ : H).1 :=
    (mul_inv_cancel_left (Gtuple₁ l) (Gtuple₂ l)).symm
  rw [hrel, ← mul_assoc, hf]

/-- Quotient reduction of `kSpectrum`: if `f` is right-`finTwoLastStabilizer n`-invariant,
`kSpectrum` depends on `Gtuple` only through its left cosets in
`Perm (Fin n) ⧸ Perm.finTwoLastStabilizer n`. -/
theorem kSpectrum_eq_of_quotient_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {n : ℕ} (k d : ℕ) (hk : 2 ≤ k)
    {f : Perm (Fin n) → Fin d → ℂ} (hf : IsRightTwoLastInvariant f)
    {Gtuple₁ Gtuple₂ : Fin (k - 2) → Perm (Fin n)}
    (hcos : ∀ l : Fin (k - 2),
      (Gtuple₁ l : Perm (Fin n) ⧸ Perm.finTwoLastStabilizer n) =
        (Gtuple₂ l : Perm (Fin n) ⧸ Perm.finTwoLastStabilizer n))
    (ρ : Representation ℂ (Perm (Fin n)) V) (I : Fin k → Fin d) :
    kSpectrum k d hk f Gtuple₁ ρ I = kSpectrum k d hk f Gtuple₂ ρ I :=
  kSpectrum_congr_rfun hk hk f Gtuple₁ Gtuple₂ I I rfl
    (kSpectrumRFun_eq_of_quotient_eq k d hk f (Perm.finTwoLastStabilizer n)
      (fun g h i ↦ congrFun (isRightTwoLastInvariant_iff.mp hf g h) i) hcos _) ρ

/-- Quotient reduction of `reducedKSpectrum` for right-`finTwoLastStabilizer n`-invariant
signals. -/
theorem reducedKSpectrum_eq_of_quotient_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {n : ℕ} (k d : ℕ) (hk : 2 ≤ k)
    {f : Perm (Fin n) → Fin d → ℂ} (hf : IsRightTwoLastInvariant f)
    {Gtuple₁ Gtuple₂ : Fin (k - 2) → Perm (Fin n)}
    (hcos : ∀ l : Fin (k - 2),
      (Gtuple₁ l : Perm (Fin n) ⧸ Perm.finTwoLastStabilizer n) =
        (Gtuple₂ l : Perm (Fin n) ⧸ Perm.finTwoLastStabilizer n))
    (ρ : Representation ℂ (Perm (Fin n)) V) (H : Subgroup (Perm (Fin n))) [Fintype H]
    (I : Fin k → Fin d) :
    reducedKSpectrum k d hk f Gtuple₁ ρ H I = reducedKSpectrum k d hk f Gtuple₂ ρ H I :=
  reducedKSpectrum_congr_rfun hk hk f Gtuple₁ Gtuple₂ I I rfl
    (kSpectrumRFun_eq_of_quotient_eq k d hk f (Perm.finTwoLastStabilizer n)
      (fun g h i ↦ congrFun (isRightTwoLastInvariant_iff.mp hf g h) i) hcos _) ρ H

/-- Outside `Nat.Partition.twoLastActiveSet n` ($n \ge 4$), `kSpectrum` vanishes identically
for every right-`finTwoLastStabilizer n`-invariant multi-orbit signal. -/
theorem kSpectrum_eq_zero_of_not_mem_twoLastActiveSet {n : ℕ} (hn : 4 ≤ n)
    (k d : ℕ) (hk : 2 ≤ k) {f : Perm (Fin n) → Fin d → ℂ} (hf : IsRightTwoLastInvariant f)
    (Gtuple : Fin (k - 2) → Perm (Fin n)) {lam : n.Partition}
    (hlam : lam ∉ Nat.Partition.twoLastActiveSet n) (I : Fin k → Fin d) :
    kSpectrum k d hk f Gtuple lam.spechtUnitaryRep I = 0 := by
  have hf_last := isRightTwoLastInvariant_iff.mp
    (isRightTwoLastInvariant_pi_iff.mp hf (I ⟨k - 1, by omega⟩))
  rw [kSpectrum_def,
    Nat.Partition.normalizedFourierTransform_spechtUnitaryRep_eq_zero_of_not_mem_twoLastActiveSet
      hn lam hlam _ hf_last, LinearMap.comp_zero]

/-- Outside `Nat.Partition.twoLastActiveSet n` ($n \ge 4$), `reducedKSpectrum` vanishes
identically for every right-`finTwoLastStabilizer n`-invariant multi-orbit signal. -/
theorem reducedKSpectrum_eq_zero_of_not_mem_twoLastActiveSet {n : ℕ} (hn : 4 ≤ n)
    (k d : ℕ) (hk : 2 ≤ k) {f : Perm (Fin n) → Fin d → ℂ} (hf : IsRightTwoLastInvariant f)
    (Gtuple : Fin (k - 2) → Perm (Fin n)) {lam : n.Partition}
    (hlam : lam ∉ Nat.Partition.twoLastActiveSet n) (H : Subgroup (Perm (Fin n))) [Fintype H]
    (I : Fin k → Fin d) :
    reducedKSpectrum k d hk f Gtuple lam.spechtUnitaryRep H I = 0 := by
  have hf_last := isRightTwoLastInvariant_iff.mp
    (isRightTwoLastInvariant_pi_iff.mp hf (I ⟨k - 1, by omega⟩))
  rw [reducedKSpectrum_def,
    Nat.Partition.normalizedFourierTransform_spechtUnitaryRep_eq_zero_of_not_mem_twoLastActiveSet
      hn lam hlam _ hf_last, LinearMap.comp_zero]

/-- Explicit reconstruction of every `(Gtuple, lam, I)` entry of `kSpectrum` from the active
partition subset `Nat.Partition.twoLastActiveSet n` and canonical left-coset representatives. -/
theorem kSpectrum_eq_ite_active_quotientOut {n : ℕ} (hn : 4 ≤ n) (k d : ℕ) (hk : 2 ≤ k)
    {f : Perm (Fin n) → Fin d → ℂ} (hf : IsRightTwoLastInvariant f)
    (Gtuple : Fin (k - 2) → Perm (Fin n)) (lam : n.Partition) (I : Fin k → Fin d) :
    kSpectrum k d hk f Gtuple lam.spechtUnitaryRep I =
      if lam ∈ Nat.Partition.twoLastActiveSet n then
        kSpectrum k d hk f
          (fun l ↦ Quotient.out (Gtuple l : Perm (Fin n) ⧸ Perm.finTwoLastStabilizer n))
          lam.spechtUnitaryRep I
      else 0 := by
  split_ifs with hlam
  · exact kSpectrum_eq_of_quotient_eq k d hk hf
      (fun l ↦ (Quotient.out_eq' (Gtuple l :
        Perm (Fin n) ⧸ Perm.finTwoLastStabilizer n)).symm)
      lam.spechtUnitaryRep I
  · exact kSpectrum_eq_zero_of_not_mem_twoLastActiveSet hn k d hk hf Gtuple hlam I

/-- Explicit reconstruction of every `(Gtuple, lam, I)` entry of `reducedKSpectrum` from the
active partition subset and canonical left-coset representatives. -/
theorem reducedKSpectrum_eq_ite_active_quotientOut {n : ℕ} (hn : 4 ≤ n) (k d : ℕ)
    (hk : 2 ≤ k) {f : Perm (Fin n) → Fin d → ℂ} (hf : IsRightTwoLastInvariant f)
    (Gtuple : Fin (k - 2) → Perm (Fin n)) (lam : n.Partition)
    (H : Subgroup (Perm (Fin n))) [Fintype H] (I : Fin k → Fin d) :
    reducedKSpectrum k d hk f Gtuple lam.spechtUnitaryRep H I =
      if lam ∈ Nat.Partition.twoLastActiveSet n then
        reducedKSpectrum k d hk f
          (fun l ↦ Quotient.out (Gtuple l : Perm (Fin n) ⧸ Perm.finTwoLastStabilizer n))
          lam.spechtUnitaryRep H I
      else 0 := by
  split_ifs with hlam
  · exact reducedKSpectrum_eq_of_quotient_eq k d hk hf
      (fun l ↦ (Quotient.out_eq' (Gtuple l :
        Perm (Fin n) ⧸ Perm.finTwoLastStabilizer n)).symm)
      lam.spechtUnitaryRep H I
  · exact reducedKSpectrum_eq_zero_of_not_mem_twoLastActiveSet hn k d hk hf Gtuple hlam H I

/-- Uniqueness and determination of the Multi-Orbit $k$-Spectrum ($n \ge 4, k \ge 2$) for
right-`finTwoLastStabilizer n`-invariant signals by `Nat.Partition.twoLastActiveSet n` and
canonical left-coset representatives of `Perm (Fin n) ⧸ Perm.finTwoLastStabilizer n`. -/
theorem kSpectrum_determined_by_active_subset {n : ℕ} (hn : 4 ≤ n) (k d : ℕ) (hk : 2 ≤ k)
    {f₁ f₂ : Perm (Fin n) → Fin d → ℂ}
    (hf₁ : IsRightTwoLastInvariant f₁) (hf₂ : IsRightTwoLastInvariant f₂) :
    (∀ (lam : n.Partition) (Gtuple : Fin (k - 2) → Perm (Fin n)) (I : Fin k → Fin d),
      kSpectrum k d hk f₁ Gtuple lam.spechtUnitaryRep I =
        kSpectrum k d hk f₂ Gtuple lam.spechtUnitaryRep I) ↔
      (∀ lam ∈ Nat.Partition.twoLastActiveSet n,
        ∀ (Q : Fin (k - 2) → Perm (Fin n) ⧸ Perm.finTwoLastStabilizer n) (I : Fin k → Fin d),
          kSpectrum k d hk f₁ (fun l ↦ Quotient.out (Q l)) lam.spechtUnitaryRep I =
            kSpectrum k d hk f₂ (fun l ↦ Quotient.out (Q l)) lam.spechtUnitaryRep I) := by
  refine ⟨fun hall lam _ Q I ↦ hall lam _ I, fun hact lam Gtuple I ↦ ?_⟩
  rw [kSpectrum_eq_ite_active_quotientOut hn k d hk hf₁ Gtuple lam I,
    kSpectrum_eq_ite_active_quotientOut hn k d hk hf₂ Gtuple lam I]
  split_ifs with hlam
  · exact hact lam hlam _ I
  · rfl

/-- Uniqueness and determination of `reducedKSpectrum` ($n \ge 4, k \ge 2$) by
`Nat.Partition.twoLastActiveSet n` and canonical left-coset representatives. -/
theorem reducedKSpectrum_determined_by_active_subset {n : ℕ} (hn : 4 ≤ n) (k d : ℕ)
    (hk : 2 ≤ k) {f₁ f₂ : Perm (Fin n) → Fin d → ℂ}
    (hf₁ : IsRightTwoLastInvariant f₁) (hf₂ : IsRightTwoLastInvariant f₂)
    (H : Subgroup (Perm (Fin n))) [Fintype H] :
    (∀ (lam : n.Partition) (Gtuple : Fin (k - 2) → Perm (Fin n)) (I : Fin k → Fin d),
      reducedKSpectrum k d hk f₁ Gtuple lam.spechtUnitaryRep H I =
        reducedKSpectrum k d hk f₂ Gtuple lam.spechtUnitaryRep H I) ↔
      (∀ lam ∈ Nat.Partition.twoLastActiveSet n,
        ∀ (Q : Fin (k - 2) → Perm (Fin n) ⧸ Perm.finTwoLastStabilizer n) (I : Fin k → Fin d),
          reducedKSpectrum k d hk f₁ (fun l ↦ Quotient.out (Q l)) lam.spechtUnitaryRep H I =
            reducedKSpectrum k d hk f₂ (fun l ↦ Quotient.out (Q l))
              lam.spechtUnitaryRep H I) := by
  refine ⟨fun hall lam _ Q I ↦ hall lam _ I, fun hact lam Gtuple I ↦ ?_⟩
  rw [reducedKSpectrum_eq_ite_active_quotientOut hn k d hk hf₁ Gtuple lam H I,
    reducedKSpectrum_eq_ite_active_quotientOut hn k d hk hf₂ Gtuple lam H I]
  split_ifs with hlam
  · exact hact lam hlam _ I
  · rfl

private lemma three_rFun_mul_left_mul_right {G : Type*} [Group G] (d : ℕ)
    (f : G → Fin d → ℂ) (H : Subgroup G)
    (hf : ∀ (g : G) (h : H) (i : Fin d), f (g * h.1) i = f g i)
    (g₁ : G) (hL hR : H) (J : Fin 2 → Fin d) (g : G) :
    kSpectrumRFun 3 d (by decide) f (fun _ ↦ hL.1 * g₁ * hR.1) J g =
      kSpectrumRFun 3 d (by decide) f (fun _ ↦ g₁) J (g * hL.1) := by
  rw [kSpectrumRFun_apply, kSpectrumRFun_apply, Fin.prod_univ_one, Fin.prod_univ_one]
  have h1 : f g (J ⟨3 - 2, by omega⟩) = f (g * hL.1) (J ⟨3 - 2, by omega⟩) := (hf g hL _).symm
  have h2 : f (g * (hL.1 * g₁ * hR.1)) (J ⟨(0 : Fin 1).1, by omega⟩) =
      f (g * hL.1 * g₁) (J ⟨(0 : Fin 1).1, by omega⟩) := by
    rw [show g * (hL.1 * g₁ * hR.1) = (g * hL.1 * g₁) * hR.1 by group, hf]
  rw [h1, h2]

/-- Two-sided $(H, H)$-coset covariance of `kSpectrum 3` for right-$H$-invariant signals:
left-multiplying $g_1$ by $h_L \in H$ and right-multiplying by $h_R \in H$ acts by
left-composition with $\rho(h_L)$. -/
theorem threeSpectrum_mul_left_mul_right {G V : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (d : ℕ) (f : G → Fin d → ℂ) (H : Subgroup G)
    (hf : ∀ (g : G) (h : H) (i : Fin d), f (g * h.1) i = f g i)
    (g₁ : G) (hL hR : H) (ρ : Representation ℂ G V)
    (hunit : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ) (I : Fin 3 → Fin d) :
    kSpectrum 3 d (by decide) f (fun _ ↦ hL.1 * g₁ * hR.1) ρ I =
      ρ hL.1 ∘ₗ kSpectrum 3 d (by decide) f (fun _ ↦ g₁) ρ I := by
  let J : Fin 2 → Fin d := fun l ↦ I ⟨l.1, by omega⟩
  have hrFactor : kSpectrumRFactor 3 d (by decide) f (fun _ ↦ hL.1 * g₁ * hR.1) J ρ =
      kSpectrumRFactor 3 d (by decide) f (fun _ ↦ g₁) J ρ ∘ₗ ρ hL.1⁻¹ := by
    ext v
    simp only [kSpectrumRFactor_def, normalizedFourierTransform_apply, LinearMap.comp_apply]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight hL.1) _ _ fun g ↦ ?_
    simp only [Equiv.coe_mulRight, three_rFun_mul_left_mul_right d f H hf g₁ hL hR J g,
      ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_right]
  rw [kSpectrum_def, kSpectrum_def, hrFactor, LinearMap.adjoint_comp, LinearMap.comp_assoc]
  congr 1
  rw [eq_comm, LinearMap.eq_adjoint_iff]
  intro u v
  have h := hunit hL.1⁻¹ (ρ hL.1 u) v
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h
  exact h.symm

/-- Exact $(H, H)$-double-coset invariance of `reducedKSpectrum 3` for right-$H$-invariant
signals. -/
theorem reducedThreeSpectrum_eq_of_doubleCoset_eq {G V : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (d : ℕ) (f : G → Fin d → ℂ) (H : Subgroup G) [Fintype H]
    (hf : ∀ (g : G) (h : H) (i : Fin d), f (g * h.1) i = f g i)
    {g₁ g₂ : G} (hdbl : ∃ hL hR : H, g₂ = hL.1 * g₁ * hR.1)
    (ρ : Representation ℂ G V) (hunit : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ)
    (I : Fin 3 → Fin d) :
    reducedKSpectrum 3 d (by decide) f (fun _ ↦ g₁) ρ H I =
      reducedKSpectrum 3 d (by decide) f (fun _ ↦ g₂) ρ H I := by
  obtain ⟨hL, hR, rfl⟩ := hdbl
  rw [reducedKSpectrum_eq_subgroupTrivialProjector_comp 3 d (by decide) f
      (fun _ ↦ g₁) ρ hunit H I,
    reducedKSpectrum_eq_subgroupTrivialProjector_comp 3 d (by decide) f
      (fun _ ↦ hL.1 * g₁ * hR.1) ρ hunit H I,
    threeSpectrum_mul_left_mul_right d f H hf g₁ hL hR ρ hunit I,
    ← LinearMap.comp_assoc, subgroupTrivialProjector_comp_rep]

/-- Seven-double-coset reduction of the $3$-Spectrum and reduced $3$-Spectrum on $S_n$
($n \ge 4$): every $g_1 \in S_n$ lies in a unique double coset of `Perm.doubleCosetRep n hn r`
($r \in \mathrm{Fin}\,7$), recovering `kSpectrum 3` up to left-action by `h₁` and leaving
`reducedKSpectrum 3` literally constant on each double coset; consequently both `kSpectrum 3`
and `reducedKSpectrum 3` are uniquely determined by the $7$ double-coset representatives and
the $4$ active partitions in `Nat.Partition.twoLastActiveSet n`. -/
theorem threeSpectrum_determined_by_seven_doubleCosets {n d : ℕ} (hn : 4 ≤ n)
    {f₁ f₂ : Perm (Fin n) → Fin d → ℂ}
    (hf₁ : IsRightTwoLastInvariant f₁) (hf₂ : IsRightTwoLastInvariant f₂) :
    (∀ g₁ : Perm (Fin n), ∃! r : Fin 7,
      ∃ h₁ h₂ : Perm.finTwoLastStabilizer n,
        g₁ = h₁.1 * Perm.doubleCosetRep n hn r * h₂.1 ∧
        (∀ (lam : n.Partition) (I : Fin 3 → Fin d),
          kSpectrum 3 d (by decide) f₁ (fun _ ↦ g₁) lam.spechtUnitaryRep I =
            lam.spechtUnitaryRep h₁.1 ∘ₗ kSpectrum 3 d (by decide) f₁
              (fun _ ↦ Perm.doubleCosetRep n hn r) lam.spechtUnitaryRep I ∧
          reducedKSpectrum 3 d (by decide) f₁ (fun _ ↦ g₁) lam.spechtUnitaryRep
              (Perm.finTwoLastStabilizer n) I =
            reducedKSpectrum 3 d (by decide) f₁ (fun _ ↦ Perm.doubleCosetRep n hn r)
              lam.spechtUnitaryRep (Perm.finTwoLastStabilizer n) I)) ∧
    ((∀ (lam : n.Partition) (Gtuple : Fin 1 → Perm (Fin n)) (I : Fin 3 → Fin d),
      kSpectrum 3 d (by decide) f₁ Gtuple lam.spechtUnitaryRep I =
        kSpectrum 3 d (by decide) f₂ Gtuple lam.spechtUnitaryRep I) ↔
      (∀ lam ∈ Nat.Partition.twoLastActiveSet n, ∀ (r : Fin 7) (I : Fin 3 → Fin d),
        kSpectrum 3 d (by decide) f₁ (fun _ ↦ Perm.doubleCosetRep n hn r)
            lam.spechtUnitaryRep I =
          kSpectrum 3 d (by decide) f₂ (fun _ ↦ Perm.doubleCosetRep n hn r)
            lam.spechtUnitaryRep I)) ∧
    ((∀ (lam : n.Partition) (Gtuple : Fin 1 → Perm (Fin n)) (I : Fin 3 → Fin d),
      reducedKSpectrum 3 d (by decide) f₁ Gtuple lam.spechtUnitaryRep
          (Perm.finTwoLastStabilizer n) I =
        reducedKSpectrum 3 d (by decide) f₂ Gtuple lam.spechtUnitaryRep
          (Perm.finTwoLastStabilizer n) I) ↔
      (∀ lam ∈ Nat.Partition.twoLastActiveSet n, ∀ (r : Fin 7) (I : Fin 3 → Fin d),
        reducedKSpectrum 3 d (by decide) f₁ (fun _ ↦ Perm.doubleCosetRep n hn r)
            lam.spechtUnitaryRep (Perm.finTwoLastStabilizer n) I =
          reducedKSpectrum 3 d (by decide) f₂ (fun _ ↦ Perm.doubleCosetRep n hn r)
            lam.spechtUnitaryRep (Perm.finTwoLastStabilizer n) I)) := by
  let H := Perm.finTwoLastStabilizer n
  have hf₁' : ∀ (g : Perm (Fin n)) (h : H) (i : Fin d), f₁ (g * h.1) i = f₁ g i :=
    fun g h i ↦ congrFun (isRightTwoLastInvariant_iff.mp hf₁ g h) i
  have hf₂' : ∀ (g : Perm (Fin n)) (h : H) (i : Fin d), f₂ (g * h.1) i = f₂ g i :=
    fun g h i ↦ congrFun (isRightTwoLastInvariant_iff.mp hf₂ g h) i
  refine ⟨fun g₁ ↦ ?_, ⟨fun hall lam _ r I ↦ hall lam _ I, fun hrep lam Gtuple I ↦ ?_⟩,
    ⟨fun hall lam _ r I ↦ hall lam _ I, fun hrep lam Gtuple I ↦ ?_⟩⟩
  · obtain ⟨r, ⟨h₁, h₂, hg₁⟩, huniq⟩ := Perm.exists_unique_doubleCosetRep n hn g₁
    refine ⟨r, ⟨h₁, h₂, hg₁, fun lam I ↦ ⟨?_, ?_⟩⟩, fun r' ⟨h₁', h₂', hg₁', _⟩ ↦
      huniq r' ⟨h₁', h₂', hg₁'⟩⟩
    · subst hg₁
      exact threeSpectrum_mul_left_mul_right d f₁ H hf₁' (Perm.doubleCosetRep n hn r) h₁ h₂
        lam.spechtUnitaryRep (Nat.Partition.spechtUnitaryRep_isUnitary lam) I
    · exact (reducedThreeSpectrum_eq_of_doubleCoset_eq d f₁ H hf₁' ⟨h₁, h₂, hg₁⟩
        lam.spechtUnitaryRep (Nat.Partition.spechtUnitaryRep_isUnitary lam) I).symm
  · by_cases hlam : lam ∈ Nat.Partition.twoLastActiveSet n
    · have hG : Gtuple = fun _ ↦ Gtuple 0 := funext fun l ↦ congrArg Gtuple (Subsingleton.elim _ _)
      obtain ⟨r, ⟨h₁, h₂, hg⟩, _⟩ := Perm.exists_unique_doubleCosetRep n hn (Gtuple 0)
      rw [hG, hg,
        threeSpectrum_mul_left_mul_right d f₁ H hf₁' (Perm.doubleCosetRep n hn r) h₁ h₂
          lam.spechtUnitaryRep (Nat.Partition.spechtUnitaryRep_isUnitary lam) I,
        threeSpectrum_mul_left_mul_right d f₂ H hf₂' (Perm.doubleCosetRep n hn r) h₁ h₂
          lam.spechtUnitaryRep (Nat.Partition.spechtUnitaryRep_isUnitary lam) I,
        hrep lam hlam r I]
    · rw [kSpectrum_eq_zero_of_not_mem_twoLastActiveSet hn 3 d (by decide) hf₁ Gtuple hlam I,
        kSpectrum_eq_zero_of_not_mem_twoLastActiveSet hn 3 d (by decide) hf₂ Gtuple hlam I]
  · by_cases hlam : lam ∈ Nat.Partition.twoLastActiveSet n
    · have hG : Gtuple = fun _ ↦ Gtuple 0 := funext fun l ↦ congrArg Gtuple (Subsingleton.elim _ _)
      obtain ⟨r, ⟨h₁, h₂, hg⟩, _⟩ := Perm.exists_unique_doubleCosetRep n hn (Gtuple 0)
      rw [hG,
        ← reducedThreeSpectrum_eq_of_doubleCoset_eq d f₁ H hf₁' ⟨h₁, h₂, hg⟩
          lam.spechtUnitaryRep (Nat.Partition.spechtUnitaryRep_isUnitary lam) I,
        ← reducedThreeSpectrum_eq_of_doubleCoset_eq d f₂ H hf₂' ⟨h₁, h₂, hg⟩
          lam.spechtUnitaryRep (Nat.Partition.spechtUnitaryRep_isUnitary lam) I,
        hrep lam hlam r I]
    · rw [reducedKSpectrum_eq_zero_of_not_mem_twoLastActiveSet hn 3 d (by decide) hf₁
          Gtuple hlam H I,
        reducedKSpectrum_eq_zero_of_not_mem_twoLastActiveSet hn 3 d (by decide) hf₂
          Gtuple hlam H I]

end QuotientAndDoubleCosetReduction
end Papers.arxiv_2505_23609
